import OMAStatements.S_mo_94765

/-!
# Separating decimal digit sums before the larger factor

A proof of the digit-sum problem posed in MathOverflow question 94765.
-/

section

namespace DecimalSeparation
open OMA.S_mo_94765

/-- Decimal block lemmas from AlfredMelson’s reduction (PR 25513). -/
lemma ds_split (m : ℕ) : digitSum m = digitSum (m / 10) + m % 10 := by
  by_cases h : m = 0
  · simp [h, digitSum]
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons, add_comm]

lemma ds_block (k u r : ℕ) (hr : r < 10^k) :
    digitSum (10^k*u+r) = digitSum u + digitSum r := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    let p := 10^k*u
    have hd : r/10 < 10^k := by rw [pow_succ] at hr; omega
    have val : 10^(k+1)*u+r = 10*p+r := by dsimp [p]; ring
    rw [val,ds_split (10*p+r), show (10*p+r)/10 = p+r/10 by omega,
      show (10*p+r)%10 = r%10 by omega, ih (r/10) hd, ds_split r]
    omega

lemma ds_complement (k r : ℕ) (hr : r < 10^k) :
    digitSum (10^k-1-r) + digitSum r = 9*k := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hr ⊢
    have hd : r/10 < 10^k := by omega
    have ih' := ih (r/10) hd
    have quot : (10^k * 10 - 1 - r)/10 = 10^k - 1 - r/10 := by omega
    have rem' : (10^k * 10 - 1 - r)%10 + r%10 = 9 := by omega
    rw [ds_split (10^k * 10 - 1 - r), quot, ds_split r]
    omega

lemma ds_small (d : ℕ) (hd : d < 10) : digitSum d = d := by
  by_cases h : d = 0
  · simp [h, digitSum]
  · simp [digitSum, Nat.digits_of_lt 10 d h hd]

/-- Appending zeros leaves the digit sum unchanged. -/
theorem shift_sum (k x : ℕ) : digitSum (10^k*x)=digitSum x := by
  have h := ds_block k x 0 (by positivity)
  simpa [digitSum] using h

theorem positive_sum (x : ℕ) (hx : 0<x) : 0<digitSum x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [ds_split]
    by_cases h : x%10=0
    · have small : x/10<x := by omega
      have pos : 0<x/10 := by omega
      have := ih _ small pos
      omega
    · omega

theorem before_unit (x : ℕ) (hx : x%10≠0) : digitSum (x-1)+1=digitSum x := by
  rw [ds_split (x-1),ds_split x]
  rw [show (x-1)/10=x/10 by omega]
  omega

/-- The decrement measures the exact number of trailing decimal zeros. -/
theorem before_shift (k u : ℕ) (hu : u%10≠0) :
    digitSum (10^k*u-1)+1=digitSum (10^k*u)+9*k := by
  have up : 0<u := by omega
  have qp : 0<10^k := by positivity
  have pu : 1≤10^k*u := Nat.mul_pos qp up
  have id : 10^k*(u-1)+(10^k-1)=10^k*u-1 := by
    zify [show 1≤u by omega,show 1≤10^k by omega,pu]
    ring
  have top := ds_complement k 0 qp
  simp only [Nat.sub_zero,show digitSum 0=0 by rfl,Nat.add_zero] at top
  rw [←id,ds_block k _ _ (by omega),shift_sum]
  have := before_unit u hu
  omega

/-- A product immediately below a power of ten reads the complement of the low block. -/
theorem near_boundary (k m u : ℕ) (hm : 0 < m) (hu : 0<u) (hr : m*u≤10^k) :
    digitSum ((10^k-m)*u)+digitSum (m*u-1)=digitSum (u-1)+9*k := by
  have wm : m ≤ 10^k := (Nat.le_mul_of_pos_right m hu).trans hr
  have hmu : 0< m*u := Nat.mul_pos hm hu
  have split : (10^k-m)*u=10^k*(u-1)+(10^k-m*u) := by
    zify [wm,hr,show 1≤u by omega]
    ring
  rw [split,ds_block k _ _ (by omega)]
  have comp := ds_complement k (m*u-1) (by omega)
  rw [show 10^k-1-(m*u-1)=10^k-m*u by omega] at comp
  omega

/-- Remove the trailing zeros from a nonzero natural number. -/
theorem decimal_part (a : ℕ) (positive : 0<a) :
    ∃ k t : ℕ, a=10^k*t ∧ t%10≠0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases nz : a%10=0
    · obtain ⟨k,t,eq,unit⟩ := ih (a/10) (by omega) (by omega)
      refine ⟨k+1,t,?_,unit⟩
      calc
        a=10*(a/10) := by omega
        _=10^(k+1)*t := by rw [eq,pow_succ]; ring
    · exact ⟨0,a,by simp,nz⟩

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

/-- The complement of the lower field adds to a fixed digit sum. This is the
block/complement identity also used by csjune in reduction 122339. -/
theorem reflected_sum (k w r : ℕ) (wp : 0<w) (rp : 0<r) (room : r≤10^k) :
    digitSum (10^k*w-r)+digitSum (r-1)=digitSum (w-1)+9*k := by
  have full : r≤10^k*w := room.trans (Nat.le_mul_of_pos_right _ wp)
  have split : 10^k*w-r=10^k*(w-1)+(10^k-r) := by
    zify [full,room,show 1≤w by omega]
    ring
  have h := ds_complement k (r-1) (by omega)
  rw [show 10^k-1-(r-1)=10^k-r by omega] at h
  rw [split,ds_block _ _ _ (by omega)]
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def signedSum : ℤ → ℤ
  | .ofNat n => (digitSum n : ℤ)
  | .negSucc n => -(digitSum n : ℤ)

@[simp] theorem signed_nat (n : ℕ) : signedSum (n:ℤ)=digitSum n := rfl
lemma signed_neg_one (n : ℕ) : signedSum (-(n:ℤ)-1)= -(digitSum n:ℤ) := by
  rw [show -(n:ℤ)-1=Int.negSucc n by omega]; rfl

theorem signed_block (k r : ℕ) (h : ℤ) (hr : r<10^k) :
    signedSum ((10^k:ℤ)*h+r) = signedSum h + digitSum r - (if h<0 then 9*(k:ℤ) else 0) := by
  cases h with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,Int.natCast_nonneg,not_lt_of_ge,if_false,sub_zero]
    rw [←show ((10^k*n+r:ℕ):ℤ)=(10^k:ℤ)*n+r by push_cast; rfl,signed_nat,ds_block k n r hr,signed_nat]
    push_cast; rfl
  | negSucc n =>
    let u:=10^k-1-r
    have us : u<10^k := by dsimp [u]; omega
    have e : 10^k=u+r+1 := by dsimp [u]; omega
    have e' : (10^k:ℤ)=(u:ℤ)+r+1 := by exact_mod_cast e
    have neg : (Int.negSucc n:ℤ)= -(n:ℤ)-1 := by omega
    rw [neg,if_pos (by omega),signed_neg_one]
    have form : (10^k:ℤ)*(-(n:ℤ)-1)+r= -((10^k*n+u:ℕ):ℤ)-1 := by push_cast; linear_combination -e'
    rw [form,signed_neg_one,ds_block k n u us]
    have comp:=ds_complement k r hr
    change digitSum u+digitSum r=9*k at comp
    omega

lemma ds_succ_bounded (n : ℕ) : digitSum (n+1)≤digitSum n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n<10
    · interval_cases n <;> decide
    · rw [ds_split (n+1),ds_split n]
      by_cases last : n%10=9
      · rw [show (n+1)/10=n/10+1 by omega,show (n+1)%10=0 by omega,last]
        have e:=ih (n/10) (by omega)
        omega
      · rw [show (n+1)/10=n/10 by omega]; omega

lemma signed_succ_bound (z : ℤ) : signedSum (z+1) ≤ signedSum z+1 := by
  cases z with
  | ofNat n =>
    change (digitSum (n+1):ℤ) ≤ (digitSum n:ℤ)+1
    exact_mod_cast ds_succ_bounded n
  | negSucc n =>
    cases n with
    | zero => decide
    | succ n =>
      change -(digitSum n:ℤ) ≤ -(digitSum (n+1):ℤ)+1
      have h:=ds_succ_bounded n
      omega

lemma signed_units (z : ℤ) :
    signedSum z = signedSum (z/10) + z%10 - (if z<0 then 9 else 0) := by
  have b := signed_block 1 (z%10).toNat (z/10) (by omega)
  have small := ds_small (z%10).toNat (by omega)
  rw [small] at b
  have v : (((z%10).toNat:ℕ):ℤ)=z%10 := by omega
  norm_num only [pow_one,Nat.cast_one,mul_one] at b
  rw [v,show (10:ℤ)*(z/10)+z%10=z by omega] at b
  simpa only [show (z/10<0) ↔ z<0 by omega] using b

/-- Across at most ten consecutive units, a carry strictly lowers the
digit-sum increment at either sign, as long as the interval avoids zero. -/
theorem signed_carry {z w : ℤ} (lo : z≤w) (hi : w≤z+10) (sign : z<0 ↔ w<0) :
    signedSum w-signedSum z≤w-z ∧
    (signedSum w-signedSum z=w-z ↔ z/10=w/10) := by
  have a:=signed_units z
  have b:=signed_units w
  simp only [sign] at a
  by_cases same : z/10=w/10
  · rw [same] at a
    exact ⟨by omega,by omega⟩
  · have step : w/10=z/10+1 := by omega
    have lim:=signed_succ_bound (z/10)
    rw [←step] at lim
    exact ⟨by omega,by omega⟩

theorem negative_multiplier {d m e u : ℕ} (unit : d.Coprime 10) (pos : 0 < m)
    (rep : m=10^e*u) (u0 : u%10≠0) :
    signedSum (-((m*d:ℕ):ℤ))=1-(digitSum (m*d):ℤ)-9*e := by
  have dp : 0 < d := by
    by_contra! h
    have dz : d=0 := by omega
    subst d
    contradiction
  have lu : (u*d)%10≠0 := fun h => u0 (Nat.mod_eq_zero_of_dvd (unit.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)))
  have md : m*d=10^e*(u*d) := by rw [rep,mul_assoc]
  have mpos:=Nat.mul_pos pos dp
  have neg : -((m*d:ℕ):ℤ) = -((m*d-1:ℕ):ℤ)-1 := by omega
  rw [neg,signed_neg_one,md]
  have z:=before_shift e (u*d) lu
  omega

theorem signed_agreement {a b : ℕ} (au : a.Coprime 10) (bu : b.Coprime 10)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b))
    (z : ℤ) (small : z.natAbs<b) : signedSum (z*a)=signedSum (z*b) := by
  cases z with
  | ofNat m =>
    change (digitSum (m*a):ℤ)=(digitSum (m*b):ℤ)
    exact_mod_cast profile m small
  | negSucc m =>
    obtain ⟨e,u,rep,u0⟩:=decimal_part (m+1) (by omega)
    have pa:=negative_multiplier au (by omega : 0 < m+1) rep u0
    have pb:=negative_multiplier bu (by omega : 0 < m+1) rep u0
    have h := profile (m+1) small
    have ea : (Int.negSucc m)*(a:ℤ)= -(((m+1)*a:ℕ):ℤ) := by push_cast; rw [show Int.negSucc m= -(m:ℤ)-1 by omega]; ring
    have eb : (Int.negSucc m)*(b:ℤ)= -(((m+1)*b:ℕ):ℤ) := by push_cast; rw [show Int.negSucc m= -(m:ℤ)-1 by omega]; ring
    rw [ea,eb,pa,pb,h]

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def col (d t Q : ℕ) := (t*d-1)/Q
def adjust (t : ℕ) : ℤ := if t=0 then 0 else 1
def shiftProfile (d u : ℕ) (j : ℤ) := signedSum (j*d+u)-signedSum (u:ℤ)

lemma signed_complement (z : ℤ) : signedSum (-z-1) = -signedSum z := by
  cases z with
  | ofNat n => exact signed_neg_one n
  | negSucc n =>
    rw [show -Int.negSucc n-1=(n:ℤ) by omega,signed_nat]
    change (digitSum n:ℤ) = - -(digitSum n:ℤ)
    ring

lemma adjusted_agreement {a b : ℕ} (au : a.Coprime 10) (bu : b.Coprime 10)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b))
    (z : ℤ) (small : z.natAbs<b) (t : ℕ) :
    signedSum (z*a-adjust t)=signedSum (z*b-adjust t) := by
  unfold adjust
  split_ifs
  · simpa using signed_agreement au bu profile z small
  · have h:=signed_agreement au bu profile (-z) (by simpa using small)
    have v:=congrArg Neg.neg h
    rw [←signed_complement,←signed_complement] at v
    simpa using v

lemma col_hi {d t Q : ℕ} (dp : 0<d) (qp : 0<Q) (tl : t≤Q) : col d t Q < d := by
  apply (Nat.div_lt_iff_lt_mul qp).mpr
  have a:=Nat.mul_le_mul_right d tl
  rw [mul_comm Q d] at a
  have pos:=Nat.mul_pos dp qp
  omega

lemma sign_shift {d u : ℕ} (dp : 0<d) (ul : u<d) (j : ℤ) :
    j*(d:ℤ)+u<0 ↔ j<0 := by
  constructor
  · intro h; by_contra! w
    have n:=mul_nonneg w (show (0:ℤ)≤d by omega); omega
  · intro h
    have v:=mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (show (0:ℤ)≤d by omega)
    linarith

theorem shift_cut {d t k : ℕ} (dp : 0<d) (tl : t≤10^k) (j : ℤ) :
    signedSum ((j*(10^k:ℤ)+t)*d-adjust t) - signedSum ((t:ℤ)*d-adjust t) =
      shiftProfile d (col d t (10^k)) j - (if j<0 then 9*(k:ℤ) else 0) := by
  let Q:=10^k
  let u:=col d t Q
  let r:=(t*d-1)%Q
  have qp : 0<Q := by dsimp [Q]; positivity
  have ul : u<d := col_hi dp qp tl
  have rl : r<10^k := Nat.mod_lt _ qp
  have natbase : Q*u+r=t*d-1 := Nat.div_add_mod _ _
  have val : ((t*d-1:ℕ):ℤ)=(t:ℤ)*d-adjust t := by
    by_cases zero : t=0
    · simp [zero,adjust]
    · have pos:=Nat.mul_pos (by omega : 0<t) dp
      rw [Nat.cast_sub (by omega)]
      simp [adjust,zero]
  have base : (10^k:ℤ)*u+r=(t:ℤ)*d-adjust t := by
    rw [←val]; exact_mod_cast natbase
  have full : (j*(10^k:ℤ)+t)*d-adjust t=(10^k:ℤ)*(j*d+u)+r := by linear_combination -base
  rw [full,←base,signed_block k r (j*d+u) rl,signed_block k r (u:ℤ) rl]
  simp only [sign_shift dp ul,Int.natCast_nonneg,not_lt_of_ge,if_false,sub_zero]
  change _ = (signedSum (j*d+u)-signedSum (u:ℤ)) - _
  ring

theorem window_agrees {a b k t : ℕ} (ap : 0<a) (bp : 0<b) (au : a.Coprime 10) (bu : b.Coprime 10)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) (tl : t≤10^k) (small : t<b)
    (j : ℤ) (lim : (j*(10^k:ℤ)+t).natAbs<b) :
    shiftProfile a (col a t (10^k)) j=shiftProfile b (col b t (10^k)) j := by
  have sa:=shift_cut ap tl j
  have sb:=shift_cut bp tl j
  rw [adjusted_agreement au bu profile _ lim,adjusted_agreement au bu profile (t:ℤ) (by simpa using small)] at sa
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def inWindow (v : ℕ) (j : ℤ) : Prop := -(v:ℤ) ≤ j ∧ j < v

theorem carry_visible {d u w v : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (step : w≤u+10)
    (free : ∃ j : ℤ, inWindow v j ∧ (j*(d:ℤ)+u)/10=(j*(d:ℤ)+w)/10) :
    u/10 < w/10 ↔ ∃ j : ℤ, inWindow v j ∧ shiftProfile d u j < shiftProfile d w j := by
  have base:=signed_carry (z:=(u:ℤ)) (w:=(w:ℤ)) (by omega) (by omega) (by omega)
  have shifted (j : ℤ) := signed_carry (z:=j*d+u) (w:=j*d+w) (by omega) (by omega) (by
    rw [sign_shift dp (uw.trans_lt wd) j,sign_shift dp wd j])
  constructor
  · intro cross
    obtain ⟨j,jw,f⟩:=free
    have dlt : (u:ℤ)/10≠(w:ℤ)/10 := by omega
    have z:=base.2.not.mpr dlt
    have sh:=(shifted j).2.mpr f
    exact ⟨j,jw,by unfold shiftProfile; omega⟩
  · rintro ⟨j,_,dif⟩
    have sh:=(shifted j).1
    unfold shiftProfile at dif
    by_contra! no
    have e : (u:ℤ)/10=(w:ℤ)/10 := by omega
    have ze:=base.2.mpr e
    omega

private theorem free_table : ∀ (v D R : Fin 10), (2 ≤ v.val) → (v.val ≤ 8) → D.val.Coprime 10 →
    ∃ i : Fin 18, i.val < 2*v.val ∧
      ((((i.val:ℤ)-v.val)*D.val+R.val)%10)+(v.val:ℤ)+1<10 := by decide +kernel

theorem middle_free {d u w v : ℕ} (du : d.Coprime 10) (vw : 2≤v) (vh : v≤8) (uw : u≤w)
    (step : w≤u+v+1) : ∃ j : ℤ, inWindow v j ∧ (j*(d:ℤ)+u)/10=(j*(d:ℤ)+w)/10 := by
  have dc : (d%10).Coprime 10 := by
    change Nat.gcd (d%10) 10=1
    rw [←Nat.gcd_rec 10 d,Nat.gcd_comm]; exact du
  obtain ⟨i,lim,free⟩:=free_table ⟨v,by omega⟩ ⟨d%10,by omega⟩ ⟨u%10,by omega⟩ vw vh dc
  change i.val<2*v at lim
  let j:ℤ:=(i.val:ℤ)-v
  have f : (j*(d%10:ℕ)+(u%10:ℕ))%10+(v:ℤ)+1<10 := free
  have dm : (d:ℤ) ≡ ((d%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
  have um : (u:ℤ) ≡ ((u%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
  have shift := (dm.mul_left j).add um
  change (j*(d:ℤ)+u)%10=(j*(d%10:ℕ)+(u%10:ℕ))%10 at shift
  rw [←shift] at f
  refine ⟨j,by dsimp [j,inWindow]; omega,?_⟩
  omega

theorem window_size {Q t v b : ℕ} (qp : 0<Q) (tl : t≤Q) (room : v*Q<b)
    {j : ℤ} (jw : inWindow v j) : (j*(Q:ℤ)+t).natAbs < b := by
  have vlow := mul_le_mul_of_nonneg_right jw.1 (show (0:ℤ)≤Q by omega)
  have vhi := mul_le_mul_of_nonneg_right (show j≤(v:ℤ)-1 by obtain ⟨_,h⟩:=jw; omega) (show (0:ℤ)≤Q by omega)
  have r : (v:ℤ)*Q < b := by exact_mod_cast room
  have low : -(b:ℤ)<j*(Q:ℤ)+t := by linarith
  have high : j*(Q:ℤ)+t<b := by linarith
  cases e : (j*(Q:ℤ)+t) with
  | ofNat n =>
    change n<b
    rw [e] at high
    change (n:ℤ)<(b:ℤ) at high
    exact_mod_cast high
  | negSucc n =>
    change n+1<b
    rw [e,show Int.negSucc n= -(n:ℤ)-1 by omega] at low
    omega

lemma col_step {d t v Q : ℕ} (qp : 0<Q) (size : d≤(v+1)*Q) :
    col d t Q ≤ col d (t+1) Q ∧ col d (t+1) Q ≤ col d t Q+v+1 := by
  have mono : t*d≤(t+1)*d := Nat.mul_le_mul_right _ (by omega)
  refine ⟨Nat.div_le_div_right (Nat.sub_le_sub_right mono 1),?_⟩
  have raw : (t+1)*d-1 ≤ (t*d-1)+(v+1)*Q := by rw [Nat.add_mul,one_mul]; omega
  have bound:=Nat.div_le_div_right (c:=Q) raw
  rw [Nat.add_mul_div_right _ _ qp] at bound
  unfold col
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

lemma last_col {d Q : ℕ} (dp : 0<d) (qp : 0<Q) : col d Q Q=d-1 := by
  have id : Q*d-1=(Q-1)+(d-1)*Q := by
    have v : Q*d=Q+(d-1)*Q := by
      calc Q*d = Q*((d-1)+1) := congrArg (Q*·) (by omega)
           _ = _ := by ring
    omega
  rw [col,id,Nat.add_mul_div_right _ _ qp,Nat.div_eq_of_lt (show Q-1<Q by omega)]
  omega

theorem middle_digit_separator {a b k v : ℕ} (au : a.Coprime 10) (bu : b.Coprime 10)
    (ab : a<b) (vl : 2≤v) (vh : v≤8) (base : v*10^k<b) (top : b<(v+1)*10^k) :
    ∃ n : ℕ, 0 < n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have ap : 0<a := by
    by_contra! w
    have az : a=0 := by omega
    subst a
    contradiction
  have bp : 0<b := by omega
  have QB : Q<b := (Nat.le_mul_of_pos_left Q (by omega : 0<v)).trans_lt base
  have steps {d : ℕ} (sd : d≤b) (t : ℕ) := col_step (Q:=Q) (t:=t) qp (sd.trans top.le)
  have visible {d : ℕ} (unit : d.Coprime 10) (dp : 0<d) (sd : d≤b) (t : ℕ) (s : t<Q) :
      col d t Q/10<col d (t+1) Q/10 ↔ ∃ j : ℤ, inWindow v j ∧
        shiftProfile d (col d t Q) j < shiftProfile d (col d (t+1) Q) j := by
    obtain ⟨mono,step⟩:=steps sd t
    have high:=col_hi dp qp (show t+1≤Q by omega)
    apply carry_visible dp mono high (by omega)
    exact middle_free unit vl vh mono step
  have sig (t : ℕ) (ltq : t≤Q) (j : ℤ) (jw : inWindow v j) :
      shiftProfile a (col a t Q) j = shiftProfile b (col b t Q) j := by
    exact window_agrees ap bp au bu profile ltq (ltq.trans_lt QB) j (window_size qp ltq base jw)
  have track (t : ℕ) (ltq : t≤Q) : col a t Q/10=col b t Q/10 := by
    induction t with
    | zero => simp [col]
    | succ t ih =>
      have prev:=ih (by omega)
      have cross : col a t Q/10<col a (t+1) Q/10 ↔ col b t Q/10<col b (t+1) Q/10 := by
        rw [visible au ap ab.le t (by omega),visible bu bp le_rfl t (by omega)]
        constructor
        · rintro ⟨j,jw,h⟩; exact ⟨j,jw,by rwa [←sig t (by omega) j jw,←sig (t+1) ltq j jw]⟩
        · rintro ⟨j,jw,h⟩; exact ⟨j,jw,by rwa [sig t (by omega) j jw,sig (t+1) ltq j jw]⟩
      obtain ⟨ma,da⟩:=steps ab.le t
      obtain ⟨mb,db⟩:=steps (d:=b) le_rfl t
      omega
  have result:=track Q le_rfl
  rw [last_col ap qp,last_col bp qp] at result
  have sums : digitSum a=digitSum b := by simpa using profile 1 (by omega)
  have am := Nat.modEq_nine_digits_sum a
  have bm := Nat.modEq_nine_digits_sum b
  change a%9=digitSum a%9 at am
  change b%9=digitSum b%9 at bm
  have lastA:=(show a%10≠0 by intro h; have g:=(Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)); have c:=au.gcd_eq_one; omega)
  have lastB:=(show b%10≠0 by intro h; have g:=(Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)); have c:=bu.gcd_eq_one; omega)
  rw [sums] at am
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def shiftStep (d u w : ℕ) (j : ℤ) : ℤ := signedSum (j*d+w) - signedSum (j*d+u)
def peakStep (d u w : ℕ) (j : ℤ) : Prop :=
  ∀ l : ℤ, inWindow 9 l → shiftStep d u w l ≤ shiftStep d u w j
def twoPeaks (d u w : ℕ) : Prop := ∃ j l : ℤ, inWindow 9 j ∧ inWindow 9 l ∧
  j%10≠l%10 ∧ peakStep d u w j ∧ peakStep d u w l

theorem same_peaks {a b u w x y : ℕ}
    (start : ∀ j, inWindow 9 j → shiftProfile a u j=shiftProfile b x j)
    (stop : ∀ j, inWindow 9 j → shiftProfile a w j=shiftProfile b y j) :
    twoPeaks a u w ↔ twoPeaks b x y := by
  have equiv (j : ℤ) (jw : inWindow 9 j) : peakStep a u w j ↔ peakStep b x y j := by
    have ch (h : ℤ) (hw : inWindow 9 h) :
        shiftStep a u w h - (signedSum (w:ℤ)-signedSum (u:ℤ)) =
        shiftStep b x y h - (signedSum (y:ℤ)-signedSum (x:ℤ)) := by
      have a:=start h hw; have b:=stop h hw
      unfold shiftStep; unfold shiftProfile at a b; omega
    constructor <;> intro peak l lw <;> have h:=peak l lw <;> have x:=ch l lw <;> have y:=ch j jw <;> omega
  constructor <;> rintro ⟨j,l,jw,lw,ne,h,k⟩
  · exact ⟨j,l,jw,lw,ne,(equiv j jw).mp h,(equiv l lw).mp k⟩
  · exact ⟨j,l,jw,lw,ne,(equiv j jw).mpr h,(equiv l lw).mpr k⟩

lemma digit_shifts {d u : ℕ} (du : d.Coprime 10) :
    ∃ j l : ℤ, inWindow 9 j ∧ inWindow 9 l ∧ j%10≠l%10 ∧
      (j*d+u)%10=0 ∧ (l*d+u)%10=1 := by
  have tab : ∀ D R : Fin 10, D.val.Coprime 10 →
    ∃ i h : Fin 10, i.val≠h.val ∧
      (((i.val:ℤ)-9)*D.val+R.val)%10=0 ∧ (((h.val:ℤ)-9)*D.val+R.val)%10=1 := by decide +kernel
  have dc : (d%10).Coprime 10 := by change Nat.gcd (d%10) 10=1; rw [←Nat.gcd_rec 10 d,Nat.gcd_comm]; exact du
  obtain ⟨i,h,ih,iz,hz⟩:=tab ⟨d%10,by omega⟩ ⟨u%10,by omega⟩ dc
  have red (j : ℤ) : (j*d+u)%10=(j*(d%10:ℕ)+(u%10:ℕ))%10 := by
    have dm : (d:ℤ) ≡ ((d%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
    have um : (u:ℤ) ≡ ((u%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
    exact (dm.mul_left j).add um
  refine ⟨(i.val:ℤ)-9,(h.val:ℤ)-9,by unfold inWindow; omega,by unfold inWindow; omega,by omega,?_,?_⟩
  · rw [red]; exact iz
  · rw [red]; exact hz

lemma step_bounds {d u w : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (short : w≤u+10) (j : ℤ) :
    shiftStep d u w j≤(w:ℤ)-u ∧
    (shiftStep d u w j=(w:ℤ)-u ↔ (j*(d:ℤ)+u)%10+((w:ℤ)-u)<10) := by
  have h:=signed_carry (z:=j*d+u) (w:=j*d+w) (by omega) (by omega) (by
    rw [sign_shift dp (uw.trans_lt wd) j,sign_shift dp wd j])
  have dif : (j*(d:ℤ)+w)-(j*d+u)=(w:ℤ)-u := by ring
  rw [dif] at h
  exact ⟨h.1,h.2.trans (by omega)⟩

theorem small_two_peaks {d u w : ℕ} (dp : 0<d) (du : d.Coprime 10)
    (uw : u≤w) (wd : w<d) (short : w≤u+8) : twoPeaks d u w := by
  obtain ⟨j,l,jw,lw,ne,j0,l1⟩:=digit_shifts (u:=u) du
  have top (s : ℤ) (low : (s*d+u)%10≤1) : peakStep d u w s := by
    have sx:=step_bounds dp uw wd (by omega) s
    have mx:=sx.2.mpr (by omega)
    intro h _
    exact (step_bounds dp uw wd (by omega) h).1.trans (le_of_eq mx.symm)
  exact ⟨j,l,jw,lw,ne,top j (by omega),top l (by omega)⟩

theorem nine_single_residue {d u w : ℕ} (dp : 0<d) (du : d.Coprime 10)
    (wd : w<d) (nine : w=u+9) : ¬twoPeaks d u w := by
  obtain ⟨s,_,sw,_,_,s0,_⟩:=digit_shifts (u:=u) du
  have eq (h : ℤ) (mx : peakStep d u w h) : (h*d+u)%10=0 := by
    have base:=step_bounds dp (by omega : u≤w) wd (by omega) s
    have hh:=step_bounds dp (by omega : u≤w) wd (by omega) h
    have f:=base.2.mpr (by omega); have v:=mx s sw
    have hit:=hh.2.mp (by omega)
    omega
  rintro ⟨j,l,_,_,ne,a,b⟩
  have jr:=eq j a
  have lr:=eq l b
  have co : j*(d:ℤ) ≡ l*d [ZMOD 10] := Int.ModEq.add_right_cancel' (u:ℤ) (jr.trans lr.symm)
  have ic : IsCoprime (d:ℤ) 10 := by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr du : IsCoprime (d:ℤ) (10:ℤ))
  apply ne
  apply Int.modEq_iff_dvd.mpr
  apply ic.symm.dvd_of_dvd_mul_right
  rw [sub_mul]; exact Int.modEq_iff_dvd.mp co

end DecimalSeparation

end

section

namespace DecimalSeparation

theorem ten_increment {d u w : ℕ} (dp : 0<d) (wd : w<d) (ten : w=u+10) (j : ℤ) :
    shiftStep d u w j≤1 ∧ ((j*(d:ℤ)+u)/10%10≠9 → shiftStep d u w j=1) := by
  let z:=j*(d:ℤ)+u
  let x:=j*(d:ℤ)+w
  have move : x=z+10 := by dsimp [x,z]; omega
  have sign : z<0 ↔ x<0 := (sign_shift dp (by omega : u<d) j).trans (sign_shift dp wd j).symm
  have zm:=signed_units z
  have xm:=signed_units x
  simp only [sign] at zm
  have qmove : x/10=z/10+1 := by omega
  have same : x%10=z%10 := by omega
  have bounds:=signed_carry (z:=z/10) (w:=x/10) (by omega) (by omega) (by omega)
  change signedSum x-signedSum z≤1 ∧ (z/10%10≠9 → signedSum x-signedSum z=1)
  exact ⟨by omega,fun nz => by
    have eq : z/10/10=x/10/10 := by omega
    have hit:=bounds.2.mpr eq
    omega⟩

theorem ten_two_peaks {d u w : ℕ} (dp : 0<d) (du : d.Coprime 10) (wd : w<d)
    (ten : w=u+10) : twoPeaks d u w := by
  have unit : d%10≠0 := by
    intro h; have g:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h); have c:=du.gcd_eq_one; omega
  have pair (j : ℤ) : ∃ l : ℤ, (l=j ∨ l=j+10) ∧ peakStep d u w l := by
    have div : ((j+10)*(d:ℤ)+u)/10=(j*d+u)/10+d := by
      rw [show (j+10)*(d:ℤ)+u=j*d+u+(d:ℤ)*10 by ring,Int.add_mul_ediv_right _ _ (by decide)]
    have peak {l : ℤ} (ok : ((l*(d:ℤ)+u)/10)%10≠9) : peakStep d u w l := by
      have mx:=(ten_increment dp wd ten l).2 ok
      intro a _
      exact (ten_increment dp wd ten a).1.trans (le_of_eq mx.symm)
    by_cases bad : (j*(d:ℤ)+u)/10%10=9
    · refine ⟨j+10,Or.inr rfl,peak ?_⟩
      rw [div]; omega
    · exact ⟨j,Or.inl rfl,peak bad⟩
  obtain ⟨j,sj,mj⟩:=pair (-9)
  obtain ⟨l,sl,ml⟩:=pair (-8)
  exact ⟨j,l,by unfold inWindow; omega,by unfold inWindow; omega,by omega,mj,ml⟩

lemma nine_profile_carry {d u w : ℕ} (du : d.Coprime 10) (dp : 0<d) (wd : w<d)
    (nine : w=u+9) :
    u/10<w/10 ↔ ∃ j : ℤ, inWindow 9 j ∧ shiftProfile d u j<shiftProfile d w j := by
  obtain ⟨j,_,jw,_,_,j0,_⟩:=digit_shifts (u:=u) du
  apply carry_visible dp (by omega) wd (by omega)
  exact ⟨j,jw,by omega⟩

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

private lemma nonzero_last {a : ℕ} (unit : a.Coprime 10) : a%10≠0 := by
  intro h
  have g:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
  have c:=unit.gcd_eq_one
  omega

private lemma high_step {d t Q : ℕ} (qp : 0<Q) (low : 9*Q<d) :
    col d t Q+9≤col d (t+1) Q := by
  have raw : (t*d-1)+9*Q ≤ (t+1)*d-1 := by rw [Nat.add_mul,one_mul]; omega
  have h:=Nat.div_le_div_right (c:=Q) raw
  rwa [Nat.add_mul_div_right _ _ qp] at h

theorem leading_nine_separator {a b k : ℕ} (au : a.Coprime 10) (bu : b.Coprime 10)
    (ab : a<b) (base : 9*10^k<b) (top : b<10*10^k) :
    ∃ n : ℕ, 0 < n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have za:=nonzero_last au
  have zb:=nonzero_last bu
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have QB : Q<b := (Nat.le_mul_of_pos_left Q (by decide : 0<9)).trans_lt base
  have sig (t : ℕ) (ltq : t≤Q) (j : ℤ) (jw : inWindow 9 j) :
      shiftProfile a (col a t Q) j = shiftProfile b (col b t Q) j := by
    exact window_agrees ap bp au bu profile ltq (ltq.trans_lt QB) j (window_size qp ltq base jw)
  have first (d : ℕ) : col d 0 Q=0 := by simp [col]
  have bc : col b 1 Q=9 := by
    change 9*Q<b at base
    change b<10*Q at top
    apply Nat.div_eq_of_lt_le <;> simp only [one_mul] <;> omega
  have asize : 9*Q<a := by
    by_contra! small
    have ac : col a 1 Q≤8 := by
      have short : a-1<9*Q := by omega
      have hi := (Nat.div_lt_iff_lt_mul qp).mpr short
      simpa [col,one_mul] using (show (a-1)/Q≤8 by omega)
    have e:=same_peaks (sig 0 (by omega)) (sig 1 (by omega))
    rw [first,first,bc] at e
    have am := small_two_peaks (u:=0) ap au (by omega) (col_hi ap qp (by omega : 1≤Q)) (by omega : col a 1 Q≤0+8)
    exact nine_single_residue (u:=0) bp bu (by omega) (by decide : 9=0+9) (e.mp am)
  have limA := ab.le.trans top.le
  have track (t : ℕ) (ltq : t≤Q) : col a t Q/10=col b t Q/10 := by
    induction t with
    | zero => simp [col]
    | succ t ih =>
      have prev:=ih (by omega)
      have ax:=high_step (t:=t) qp asize
      have bx:=high_step (t:=t) qp base
      have ay:=(col_step (v:=9) (t:=t) qp limA).2
      have by':=(col_step (v:=9) (t:=t) qp top.le).2
      have ha:=col_hi ap qp ltq
      have hb:=col_hi bp qp ltq
      have eqv:=same_peaks (sig t (by omega)) (sig (t+1) ltq)
      by_cases aa : col a (t+1) Q=col a t Q+9
      · have bb : col b (t+1) Q=col b t Q+9 := by
          by_contra! no
          have diff : col b (t+1) Q=col b t Q+10 := by omega
          exact nine_single_residue ap au ha aa (eqv.mpr (ten_two_peaks bp bu hb diff))
        have cross : col a t Q/10<col a (t+1) Q/10 ↔ col b t Q/10<col b (t+1) Q/10 := by
          rw [nine_profile_carry au ap ha aa,nine_profile_carry bu bp hb bb]
          constructor
          · rintro ⟨j,jw,h⟩; exact ⟨j,jw,by rwa [←sig t (by omega) j jw,←sig (t+1) ltq j jw]⟩
          · rintro ⟨j,jw,h⟩; exact ⟨j,jw,by rwa [sig t (by omega) j jw,sig (t+1) ltq j jw]⟩
        omega
      · have a10 : col a (t+1) Q=col a t Q+10 := by omega
        have b10 : col b (t+1) Q=col b t Q+10 := by
          by_contra! no
          have diff : col b (t+1) Q=col b t Q+9 := by omega
          exact nine_single_residue bp bu hb diff (eqv.mp (ten_two_peaks ap au ha a10))
        omega
  have result:=track Q le_rfl
  rw [last_col ap qp,last_col bp qp] at result
  have sums : digitSum a=digitSum b := by simpa using profile 1 (by omega)
  have am := Nat.modEq_nine_digits_sum a
  have bm := Nat.modEq_nine_digits_sum b
  change a%9=digitSum a%9 at am
  change b%9=digitSum b%9 at bm
  rw [sums] at am
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation

/-- Removing the units digit expresses the loss in a digit increment as the
number of units boundaries crossed, plus any carries in the upper digits. -/
theorem cut_step {d u w : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (short : w≤u+20) (j : ℤ) :
    let z:=j*(d:ℤ)+u
    let x:=j*(d:ℤ)+w
    let h:=x/10-z/10
    shiftStep d u w j ≤ (w:ℤ)-u-9*h ∧
      (z/10%10+h<10 → shiftStep d u w j=(w:ℤ)-u-9*h) := by
  dsimp only
  let z:=j*(d:ℤ)+u
  let x:=j*(d:ℤ)+w
  have move : x-z=(w:ℤ)-u := by dsimp [x,z]; ring
  have sign : z<0 ↔ x<0 := (sign_shift dp (uw.trans_lt wd) j).trans (sign_shift dp wd j).symm
  have zm:=signed_units z
  have xm:=signed_units x
  simp only [sign] at zm
  have h:=signed_carry (z:=z/10) (w:=x/10) (by omega) (by omega) (by omega)
  change signedSum x-signedSum z ≤ (w:ℤ)-u-9*(x/10-z/10) ∧ _
  constructor
  · omega
  · change z/10%10+(x/10-z/10)<10 → signedSum x-signedSum z=(w:ℤ)-u-9*(x/10-z/10)
    intro free
    have same : z/10/10=x/10/10 := by omega
    have exact:=h.2.mpr same
    omega

def capStep (u w : ℕ) : ℤ := ((w:ℤ)-u) - 9*(((w:ℤ)-u)/10)
def freeDigit (d u w : ℕ) (i : ℤ) : Prop :=
  (i*(d:ℤ)+u)%10+((w:ℤ)-u)%10<10

lemma cap_upper {d u w : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (short : w≤u+20) (j : ℤ) :
    shiftStep d u w j ≤ capStep u w ∧ (shiftStep d u w j = capStep u w → freeDigit d u w j) := by
  have lim:=(cut_step dp uw wd short j).1
  unfold capStep freeDigit
  omega

/-- The two representatives of each units residue have different tens
digits. Hence a minimal units carry, of size at most one, propagates at
neither all representatives nor all maximizers. -/
theorem twin_attains {d u w : ℕ} (dp : 0<d) (du : d.Coprime 10) (uw : u≤w) (wd : w<d)
    (short : w≤u+19) {i : ℤ} (il : 0 ≤ i) (ih : i < 10) (free : freeDigit d u w i) :
    ∃ j : ℤ, inWindow 10 j ∧ j%10=i ∧ shiftStep d u w j=capStep u w := by
  let a:=i*(d:ℤ)+u
  let b:=(i-10)*(d:ℤ)+u
  have dif : b=a-(d:ℤ)*10 := by dsimp [b,a]; ring
  have quot : b/10=a/10-d := by rw [dif,Int.sub_mul_ediv_right _ _ (by decide)]
  have modE : b%10=a%10 := by rw [dif,Int.sub_mul_emod_self_right]
  have dz : (d:ℤ)%10≠0 := by
    intro h
    have z : d%10=0 := by exact_mod_cast h
    have g:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero z); have c:=du.gcd_eq_one; omega
  let K:=((w:ℤ)-u)/10
  have ks : 0≤K ∧ K≤1 := by dsimp [K]; omega
  have base : a%10+((w:ℤ)-u)%10<10 := free
  have win (j : ℤ) (r : (j*(d:ℤ)+u)%10=a%10) (clean : (j*d+u)/10%10+K<10) :
      shiftStep d u w j=capStep u w := by
    have h:=cut_step dp uw wd (by omega : w≤u+20) j
    have c : (j*(d:ℤ)+w)/10-(j*d+u)/10=K := by dsimp [K]; omega
    have get:=h.2 (by omega)
    unfold capStep
    dsimp [K] at c
    omega
  by_cases safe : a/10%10+K<10
  · exact ⟨i,by unfold inWindow; omega,by omega,win i rfl safe⟩
  · have clear : b/10%10+K<10 := by rw [quot]; omega
    exact ⟨i-10,by unfold inWindow; omega,by omega,win (i-10) modE clear⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

lemma twenty_attains {d u w : ℕ} (dp : 0<d) (du : d.Coprime 10) (wd : w<d) (twenty : w=u+20)
    {i : ℤ} (il : 0 ≤ i) (ih : i < 10) :
    ∃ j : ℤ, inWindow 15 j ∧ j%10=i ∧ shiftStep d u w j=capStep u w := by
  let h : ℤ:=if i<5 then i else i-10
  have bounds : -5≤h ∧ h<5 ∧ h%10=i := by dsimp [h]; split_ifs <;> omega
  let x:=(h*(d:ℤ)+u)/10
  have gap (j : ℤ) (clean : (j*(d:ℤ)+u)/10%10<8) : shiftStep d u w j=capStep u w := by
    have v:=cut_step dp (by omega : u≤w) wd (by omega) j
    have inc : (j*(d:ℤ)+w)/10-(j*d+u)/10=2 := by omega
    have win:=v.2 (by omega)
    unfold capStep; omega
  have low : ((h-10)*(d:ℤ)+u)/10=x-d := by
    rw [show (h-10)*(d:ℤ)+u=h*d+u-(d:ℤ)*10 by ring,Int.sub_mul_ediv_right _ _ (by decide)]
  have high : ((h+10)*(d:ℤ)+u)/10=x+d := by
    rw [show (h+10)*(d:ℤ)+u=h*d+u+(d:ℤ)*10 by ring,Int.add_mul_ediv_right _ _ (by decide)]
  by_cases good : x%10<8
  · exact ⟨h,by unfold inWindow; omega,bounds.2.2,gap h good⟩
  by_cases good' : (x-(d:ℤ))%10<8
  · exact ⟨h-10,by unfold inWindow; omega,by omega,gap (h-10) (by rwa [low])⟩
  have d5 : d%5≠0 := by
    intro df
    have five : 5∣d.gcd 10 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero df) (by decide)
    rw [du.gcd_eq_one] at five; contradiction
  exact ⟨h+10,by unfold inWindow; omega,by omega,gap (h+10) (by rw [high]; omega)⟩

def peakIn (v d u w : ℕ) (j : ℤ) : Prop :=
  ∀ l : ℤ, inWindow v l → shiftStep d u w l ≤ shiftStep d u w j

def hasPeak (v d u w : ℕ) (i : ℤ) : Prop :=
  ∃ j : ℤ, inWindow v j ∧ j%10=i ∧ peakIn v d u w j

theorem class_decoded {d u w v : ℕ} (dp : 0<d) (du : d.Coprime 10) (uw : u≤w) (wd : w<d)
    (short : w≤u+20) (room : 10≤v) (tw : w=u+20 → 15≤v) {i : ℤ} (il : 0 ≤ i) (ih : i < 10) :
    hasPeak v d u w i ↔ freeDigit d u w i := by
  have obtainMax (r : ℤ) (rl : 0≤r) (rh : r<10) (fr : freeDigit d u w r) :
      ∃ j : ℤ, inWindow v j ∧ j%10=r ∧ shiftStep d u w j=capStep u w := by
    by_cases big : w=u+20
    · obtain ⟨j,jw,ir,e⟩:=twenty_attains dp du wd big rl rh
      exact ⟨j,by have := tw big; obtain ⟨a,b⟩:=jw; unfold inWindow; omega,ir,e⟩
    · obtain ⟨j,jw,ir,e⟩:=twin_attains dp du uw wd (by omega) rl rh fr
      exact ⟨j,by obtain ⟨a,b⟩:=jw; unfold inWindow; omega,ir,e⟩
  constructor
  · rintro ⟨j,jw,ji,peak⟩
    obtain ⟨s,_,_,_,_,s0,_⟩:=digit_shifts (u:=u) du
    have loc (h : ℤ) : (h%10*(d:ℤ)+u)%10=(h*d+u)%10 :=
      ((show h%10 ≡ h [ZMOD 10] by simp [Int.ModEq]).mul_right (d:ℤ)).add_right (u:ℤ)
    have safe : freeDigit d u w (s%10) := by unfold freeDigit; rw [loc,s0]; omega
    obtain ⟨l,lw,_,cap⟩:=obtainMax (s%10) (by omega) (by omega) safe
    have eq : shiftStep d u w j=capStep u w := le_antisymm (cap_upper dp uw wd short j).1 (cap ▸ peak l lw)
    have hit:=(cap_upper dp uw wd short j).2 eq
    unfold freeDigit at hit ⊢
    rwa [←ji,loc]
  · intro fr
    obtain ⟨j,jw,ji,cap⟩:=obtainMax i il ih fr
    exact ⟨j,jw,ji,fun l _ => (cap_upper dp uw wd short l).1.trans (le_of_eq cap.symm)⟩

theorem same_class_peaks {a b u w x y v : ℕ}
    (start : ∀ j, inWindow v j → shiftProfile a u j=shiftProfile b x j)
    (stop : ∀ j, inWindow v j → shiftProfile a w j=shiftProfile b y j) (i : ℤ) :
    hasPeak v a u w i ↔ hasPeak v b x y i := by
  have equiv (j : ℤ) (jw : inWindow v j) : peakIn v a u w j ↔ peakIn v b x y j := by
    have ch (h : ℤ) (hw : inWindow v h) :
        shiftStep a u w h - (signedSum (w:ℤ)-signedSum (u:ℤ)) =
        shiftStep b x y h - (signedSum (y:ℤ)-signedSum (x:ℤ)) := by
      have a:=start h hw; have b:=stop h hw
      unfold shiftStep; unfold shiftProfile at a b; omega
    constructor <;> intro peak l lw <;> have h:=peak l lw <;> have x:=ch l lw <;> have y:=ch j jw <;> omega
  constructor <;> rintro ⟨j,jw,res,p⟩
  · exact ⟨j,jw,res,(equiv j jw).mp p⟩
  · exact ⟨j,jw,res,(equiv j jw).mpr p⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

private def digit (x : ℕ) : Fin 10 := ⟨x%10,by omega⟩
private def bitMask (d u r i : Fin 10) : Bool :=
  decide ((((i.val:ℤ)*d.val+u.val)%10)+(r.val:ℤ)<10)

set_option maxRecDepth 6000 in
private theorem mask_weight : ∀ D U R : Fin 10, D.val.Coprime 10 →
    (List.ofFn (bitMask D U R)).count true=10-R.val := by decide +kernel

private lemma bit_free {d u w : ℕ} (uw : u≤w) (i : Fin 10) :
    bitMask (digit d) (digit u) (digit (w-u)) i = true ↔ freeDigit d u w i.val := by
  have dm : (d:ℤ) ≡ ((d%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
  have um : (u:ℤ) ≡ ((u%10:ℕ):ℤ) [ZMOD 10] := by simp [Int.ModEq]
  have red := (dm.mul_left (i.val:ℤ)).add um
  unfold bitMask digit freeDigit
  simp only [decide_eq_true_eq]
  change ((i.val:ℤ)*(d:ℤ)+u)%10=((i.val:ℤ)*(d%10:ℕ)+(u%10:ℕ))%10 at red
  rw [red]
  omega

theorem same_step_residue {a b u w x y v : ℕ} (ap : 0<a) (bp : 0<b) (au : a.Coprime 10) (bu : b.Coprime 10)
    (uw : u≤w) (wa : w<a) (xy : x≤y) (yb : y<b) (sa : w≤u+20) (sb : y≤x+20)
    (room : 10≤v) (ta : w=u+20 → 15≤v) (tb : y=x+20 → 15≤v)
    (start : ∀ j, inWindow v j → shiftProfile a u j=shiftProfile b x j)
    (stop : ∀ j, inWindow v j → shiftProfile a w j=shiftProfile b y j) :
    (w-u)%10=(y-x)%10 := by
  have dc {d : ℕ} (du : d.Coprime 10) : (digit d).val.Coprime 10 := by
    change Nat.gcd (d%10) 10=1; rw [←Nat.gcd_rec 10 d,Nat.gcd_comm]; exact du
  have masks : bitMask (digit a) (digit u) (digit (w-u)) = bitMask (digit b) (digit x) (digit (y-x)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact (bit_free uw i).trans (((class_decoded ap au uw wa sa room ta (by omega : 0≤(i.val:ℤ)) (by omega)).symm).trans
      ((same_class_peaks start stop _).trans ((class_decoded bp bu xy yb sb room tb (by omega) (by omega)).trans (bit_free xy i).symm)))
  have ca:=mask_weight (digit a) (digit u) (digit (w-u)) (dc au)
  have cb:=mask_weight (digit b) (digit x) (digit (y-x)) (dc bu)
  rw [masks] at ca
  dsimp [digit] at ca cb
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

private lemma slope {d Q : ℕ} (dp : 0<d) (qp : 0<Q) :
    col d 1 Q*Q<d ∧ d≤(col d 1 Q+1)*Q := by
  simp only [col,one_mul]
  have l:=Nat.div_mul_le_self (d-1) Q
  have h:=Nat.lt_mul_div_succ (d-1) qp
  rw [mul_comm Q] at h
  omega

private lemma slope_bounds {d Q t : ℕ} (dp : 0<d) (qp : 0<Q) :
    col d t Q+col d 1 Q≤col d (t+1) Q ∧ col d (t+1) Q≤col d t Q+col d 1 Q+1 := by
  obtain ⟨lo,hi⟩:=slope dp qp
  have raw : (t*d-1)+(col d 1 Q)*Q ≤ (t+1)*d-1 := by rw [Nat.add_mul,one_mul]; omega
  have h:=Nat.div_le_div_right (c:=Q) raw
  rw [Nat.add_mul_div_right _ _ qp] at h
  exact ⟨h,(col_step qp hi).2⟩

theorem leading_one_separator {a b k : ℕ} (au : a.Coprime 10) (bu : b.Coprime 10)
    (ab : a<b) (base : 10*10^k<b) (top : b<20*10^k) :
    ∃ n : ℕ, 0 < n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  change 10*Q<b at base
  change b<20*Q at top
  have ap : 0<a := by
    by_contra! h
    have z : a=0 := by omega
    subst a
    contradiction
  have bp : 0<b := by omega
  let v:ℕ:=if b≤19*Q then 10 else 15
  have vs : 10≤v := by unfold v; split_ifs <;> omega
  have vr : v*Q<b := by unfold v; split_ifs <;> omega
  have sig (t : ℕ) (ltq : t≤Q) (j : ℤ) (jw : inWindow v j) :
      shiftProfile a (col a t Q) j = shiftProfile b (col b t Q) j := by
    exact window_agrees ap bp au bu profile ltq (by omega) j (window_size qp ltq vr jw)
  have props {d : ℕ} (db : d≤b) (t : ℕ) :
      col d t Q≤col d (t+1) Q ∧ col d (t+1) Q≤col d t Q+20 ∧
      (col d (t+1) Q=col d t Q+20 → 15≤v) := by
    obtain ⟨mono,hi⟩:=col_step (v:=19) (d:=d) (t:=t) qp (by omega : d≤(19+1)*Q)
    refine ⟨mono,by omega,?_⟩
    intro large
    dsimp [v]; split_ifs with low
    · have smaller:=(col_step (v:=18) (d:=d) (t:=t) qp (by omega : d≤(18+1)*Q)).2
      omega
    · decide
  have local_mod (t : ℕ) (ltq : t<Q) :
      (col a (t+1) Q-col a t Q)%10=(col b (t+1) Q-col b t Q)%10 := by
    obtain ⟨al,as',at'⟩:=props ab.le t
    obtain ⟨bl,bs,bt⟩:=props (d:=b) le_rfl t
    exact same_step_residue ap bp au bu al (col_hi ap qp (by omega)) bl (col_hi bp qp (by omega))
      as' bs vs at' bt (sig t (by omega)) (sig (t+1) (by omega))
  let A:=col a 1 Q
  let B:=col b 1 Q
  have r0:=local_mod 0 qp
  simp only [zero_add,col,zero_mul,Nat.zero_sub,Nat.zero_div,Nat.sub_zero] at r0
  have mod0 : A%10=B%10 := r0
  have track (t : ℕ) (ltq : t≤Q) : col a t Q+t*B=col b t Q+t*A := by
    induction t with
    | zero => simp [col]
    | succ t ih =>
      have prev:=ih (by omega)
      have r:=local_mod t (by omega)
      obtain ⟨alo,ahi⟩:=slope_bounds (t:=t) ap qp
      obtain ⟨blo,bhi⟩:=slope_bounds (t:=t) bp qp
      change col a t Q+A≤_ at alo
      change _≤col a t Q+A+1 at ahi
      change col b t Q+B≤_ at blo
      change _≤col b t Q+B+1 at bhi
      rw [Nat.succ_mul,Nat.succ_mul]
      omega
  have result:=track Q le_rfl
  rw [last_col ap qp,last_col bp qp] at result
  have bb : B<20 := by
    have d:= (slope bp qp).1
    change B*Q<b at d
    exact Nat.lt_of_mul_lt_mul_right (d.trans top)
  have mono : A≤B := Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left 1 ab.le) 1)
  have delta : B=A+10 := by
    by_contra! wrong
    have e : A=B := by omega
    rw [e] at result
    omega
  rw [delta,Nat.mul_add] at result
  have form : b=10^(k+1)*1+a := by rw [pow_succ,mul_one]; change b=Q*10+a; omega
  have small : a<10^(k+1) := by rw [pow_succ]; change a<Q*10; omega
  have sums : digitSum a=digitSum b := by simpa using profile 1 (by omega)
  rw [form,ds_block (k+1) 1 a small] at sums
  have one : digitSum 1=1 := rfl
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

/-- The strict bound in the MathOverflow question for every pair of
integers both relatively prime to ten. -/
theorem units_separator {a b : ℕ} (ab : a<b) (au : a.Coprime 10) (bu : b.Coprime 10) :
    ∃ n : ℕ, 0 < n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  have al : a%10≠0 := by
    intro h; have d:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h); have c:=au.gcd_eq_one; omega
  have bl : b%10≠0 := by
    intro h; have d:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h); have c:=bu.gcd_eq_one; omega
  by_cases small : b<10
  · exact ⟨1,by decide,by omega,by simp only [one_mul,ds_small a (by omega),ds_small b small]; omega⟩
  let k:=Nat.log 10 b
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have up : b<10*Q := by simpa [Q,k,pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<10) b)
  have low : Q≤b := Nat.pow_log_le_self _ (by omega)
  have kp : k≠0 := by intro z; simp [Q,z] at up; omega
  obtain ⟨h,hh⟩:=Nat.exists_eq_succ_of_ne_zero kp
  have dec : Q=10^h*10 := by change 10^k=_; rw [hh,pow_succ]
  have divQ : 10∣Q := by rw [dec]; exact dvd_mul_left _ _
  have nz : b%Q≠0 := fun bad => bl (Nat.mod_eq_zero_of_dvd (divQ.trans (Nat.dvd_of_mod_eq_zero bad)))
  let v:=b/Q
  have bnd : v*Q<b := by
    have sum:=Nat.div_add_mod b Q
    dsimp only [v]
    rw [Nat.mul_comm Q] at sum
    omega
  have maxB : b<(v+1)*Q := by simpa [v,mul_comm Q] using Nat.lt_mul_div_succ b qp
  have vl : 0<v := (Nat.div_pos low qp)
  have vh : v<10 := Nat.lt_of_mul_lt_mul_right (bnd.trans up)
  by_cases one : v=1
  · apply leading_one_separator (k:=h) au bu ab
    · rw [one,one_mul,dec,mul_comm] at bnd
      exact bnd
    · rw [one,dec] at maxB
      nlinarith
  by_cases nine : v=9
  · apply leading_nine_separator (k:=k) au bu ab _ up
    simpa [nine] using bnd
  · exact middle_digit_separator au bu ab (by omega : 2≤v) (by omega) bnd maxB

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def highPart (d t Q : ℕ) := t*d/Q

def positiveDifference (d u w j : ℕ) : ℤ := (digitSum (j*d+w):ℤ)-digitSum (j*d+u)

lemma positive_cut (k d j t : ℕ) :
    (digitSum ((j*10^k+t)*d):ℤ) - digitSum (t*d) =
      (digitSum (j*d+highPart d t (10^k)):ℤ) - digitSum (highPart d t (10^k)) := by
  let Q:=10^k
  let u:=highPart d t Q
  let r:=(t*d)%Q
  have rl : r<10^k := Nat.mod_lt _ (by dsimp [Q]; positivity)
  have base : Q*u+r=t*d := Nat.div_add_mod _ _
  have full : (j*Q+t)*d=Q*(j*d+u)+r := by rw [add_mul,←base]; ring
  change (digitSum ((j*Q+t)*d):ℤ)-digitSum (t*d)=_
  rw [full,←base,ds_block k (j*d+u) r rl,ds_block k u r rl]
  change _ = (digitSum (j*d+u):ℤ)-digitSum u
  omega

theorem positive_comparison {a b k t M : ℕ} (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b))
    (slot : M*10^k<b) (used : t<10^k) (j l : ℕ) (hj : j<M) (hl : l<M) :
    positiveDifference a (highPart a t (10^k)) (highPart a (t+1) (10^k)) j ≤
      positiveDifference a (highPart a t (10^k)) (highPart a (t+1) (10^k)) l ↔
    positiveDifference b (highPart b t (10^k)) (highPart b (t+1) (10^k)) j ≤
      positiveDifference b (highPart b t (10^k)) (highPart b (t+1) (10^k)) l := by
  let Q:=10^k
  have shift (n i : ℕ) (nl : n≤Q) (il : i<M) :
      (digitSum (i*a+highPart a n Q):ℤ)-digitSum (highPart a n Q) =
      (digitSum (i*b+highPart b n Q):ℤ)-digitSum (highPart b n Q) := by
    have cap:=Nat.mul_le_mul_right Q (show i+1≤M by omega)
    rw [Nat.add_mul,one_mul] at cap
    have low : n<b := by change M*Q<b at slot; omega
    have full : i*Q+n<b := by change M*Q<b at slot; omega
    have fa:=positive_cut k a i n
    have fb:=positive_cut k b i n
    rw [profile _ full,profile _ low] at fa
    exact fa.symm.trans fb
  have a:=shift t j used.le hj
  have b:=shift (t+1) j (by omega) hj
  have c:=shift t l used.le hl
  have e:=shift (t+1) l (by omega) hl
  unfold positiveDifference
  dsimp only [Q] at a b c e
  omega

/-- In the nonnegative part of the input, only the number of tens
boundaries crossed and the digit carry above them affect the maximizers. -/
theorem positive_step {d u w j : ℕ} (uw : u≤w) (short : w≤u+99) :
    let z:=j*d+u
    let x:=j*d+w
    let K:=(x/10-z/10:ℕ)
    positiveDifference d u w j ≤ (w:ℤ)-u-9*K ∧
      (z/10%10+K<10 → positiveDifference d u w j=(w:ℤ)-u-9*K) := by
  let z:=j*d+u
  let x:=j*d+w
  have dx : x+u=z+w := by dsimp [x,z]; omega
  have move : z≤x := by omega
  have cut := signed_carry (z:=(z/10:ℕ)) (w:=(x/10:ℕ)) (by omega) (by omega) (by omega)
  have zp:=ds_split z
  have xp:=ds_split x
  simp only [signed_nat] at cut
  change (digitSum x:ℤ)-digitSum z ≤ (w:ℤ)-u-9*(x/10-z/10:ℕ) ∧ _
  constructor
  · omega
  · change z/10%10+(x/10-z/10)<10 → (digitSum x:ℤ)-digitSum z=(w:ℤ)-u-9*(x/10-z/10:ℕ)
    intro ok
    have same : ((z/10:ℕ):ℤ)/10=((x/10:ℕ):ℤ)/10 := by omega
    have tight:=cut.2.mpr same
    omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def coarseCarry (g h u w : ℕ) := (w/g-u/g)/h
def coarseFree (D g h u w j : ℕ) : Prop := (j*D+u/g)%h + (w/g-u/g)%h<h
def positiveCap (g h u w : ℕ) : ℤ := (w:ℤ)-u-9*(coarseCarry g h u w)
def cleanWindow (D h M K : ℕ) : Prop :=
  ∀ r : Fin 10, ∃ l : ℕ, l<M/h ∧ (r.val+l*D)%10+K<10

lemma coarse_quot {d D g h : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g) (j x : ℕ) :
    (j*d+x)/10=(j*D+x/g)/h := by
  rw [←scale,←Nat.div_div_eq_div_mul,dd,show j*(g*D)+x=x+(j*D)*g by ring,Nat.add_mul_div_right _ _ gp,add_comm]

lemma carry_options {d D g h u w : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g) (hp : 0<h)
    (uw : u≤w) (j : ℕ) :
    (j*d+w)/10-(j*d+u)/10 =
      coarseCarry g h u w + (if h≤(j*D+u/g)%h+(w/g-u/g)%h then 1 else 0) := by
  rw [coarse_quot dd scale gp j w,coarse_quot dd scale gp j u]
  have wo:=Nat.div_le_div_right (c:=g) uw
  have k : j*D+w/g=(j*D+u/g)+(w/g-u/g) := by omega
  rw [k,Nat.add_div hp]
  unfold coarseCarry
  rw [Nat.add_assoc,Nat.add_sub_cancel_left]

lemma coarse_upper {d D g h u w : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g) (hp : 0<h)
    (uw : u≤w) (short : w≤u+99) (j : ℕ) :
    positiveDifference d u w j ≤ positiveCap g h u w ∧
    (positiveDifference d u w j = positiveCap g h u w → coarseFree D g h u w j) := by
  have val:=(positive_step (j:=j) (d:=d) uw short).1
  have cnt:=carry_options dd scale gp hp uw j
  unfold positiveCap coarseFree
  split_ifs at cnt <;> omega

lemma free_at_residue {D g h u w j i : ℕ} (ji : j%h=i) :
    coarseFree D g h u w j ↔ coarseFree D g h u w i := by
  have r : j ≡ i [MOD h] := by rw [←ji]; simp [Nat.ModEq]
  have s:=(r.mul_right D).add_right (u/g)
  unfold coarseFree
  change (j*D+u/g)%h=(i*D+u/g)%h at s
  rw [s]

theorem translated_attains {d D g h u w M K i : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g) (hp : 0<h)
    (uw : u≤w) (short : w≤u+99) (ih : i<h) (free : coarseFree D g h u w i)
    (cap : coarseCarry g h u w ≤ K) (cover : cleanWindow D h M K) :
    ∃ j : ℕ, j<M ∧ j%h=i ∧ positiveDifference d u w j=positiveCap g h u w := by
  let z:=i*d+u
  obtain ⟨l,ll,clean⟩:=cover ⟨z/10%10,by omega⟩
  let j:=i+l*h
  have jr : j%h=i := by simp [j,Nat.mod_eq_of_lt ih]
  have size : j<M := by
    have hi:=Nat.mul_le_mul_right h (show l+1≤M/h by omega)
    have full:=Nat.div_mul_le_self M h
    rw [Nat.add_mul,one_mul] at hi
    dsimp [j]; omega
  have ok:=(free_at_residue jr).mpr free
  unfold coarseFree at ok
  have count := carry_options dd scale gp hp uw j
  rw [if_neg (by omega),Nat.add_zero] at count
  have form : j*d+u=z+(l*D)*10 := by
    dsimp [j,z]; rw [dd,←scale]; ring
  have high : (j*d+u)/10%10+coarseCarry g h u w<10 := by
    rw [form,Nat.add_mul_div_right _ _ (by decide)]
    change (z/10%10+l*D)%10+K<10 at clean
    have same : (z/10+l*D)%10=(z/10%10+l*D)%10 := by simp [Nat.add_mod]
    omega
  have eq:=(positive_step (j:=j) (d:=d) uw short).2 (by omega)
  exact ⟨j,size,jr,by unfold positiveCap; omega⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

def coarseBit (h D U T i : ℕ) : Bool := decide ((i*D+U)%h+T<h)
def coarsePattern (h D U T : ℕ) := (List.range h).map (coarseBit h D U T)

private lemma weight_table {h : ℕ} (typ : h=2 ∨ h=5 ∨ h=10) {D U R : ℕ}
    (dl : D<h) (ul : U<h) (rl : R<h) (unit : D.Coprime h) :
    (coarsePattern h D U R).count true=h-R := by
  rcases typ with rfl|rfl|rfl
  · have tab : ∀ d u r : Fin 2, d.val.Coprime 2 → (coarsePattern 2 d.val u.val r.val).count true=2-r.val := by decide +kernel
    exact tab ⟨D,dl⟩ ⟨U,ul⟩ ⟨R,rl⟩ unit
  · have tab : ∀ d u r : Fin 5, d.val.Coprime 5 → (coarsePattern 5 d.val u.val r.val).count true=5-r.val := by decide +kernel
    exact tab ⟨D,dl⟩ ⟨U,ul⟩ ⟨R,rl⟩ unit
  · have tab : ∀ d u r : Fin 10, d.val.Coprime 10 → (coarsePattern 10 d.val u.val r.val).count true=10-r.val := by decide +kernel
    exact tab ⟨D,dl⟩ ⟨U,ul⟩ ⟨R,rl⟩ unit

lemma coarseBits {h g D u w : ℕ} (i : ℕ) :
    coarseBit h (D%h) (u/g%h) ((w/g-u/g)%h) i = true ↔ coarseFree D g h u w i := by
  unfold coarseBit coarseFree
  simp only [decide_eq_true_eq]
  have r : ((i*(D%h)+u/g%h)%h)=(i*D+u/g)%h := by simp [Nat.add_mod,Nat.mul_mod]
  rw [r]

lemma weight_of_classes {h g D u w : ℕ} (typ : h=2 ∨ h=5 ∨ h=10) (unit : D.Coprime h) :
    (coarsePattern h (D%h) (u/g%h) ((w/g-u/g)%h)).count true = h-(w/g-u/g)%h := by
  have hp : 0<h := by rcases typ with rfl|rfl|rfl <;> decide
  apply weight_table typ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  change Nat.gcd (D%h) h=1
  rw [←Nat.gcd_rec h D,Nat.gcd_comm]; exact unit

lemma exists_clean_class {h g D u w : ℕ} (typ : h=2 ∨ h=5 ∨ h=10) (unit : D.Coprime h) :
    ∃ i : ℕ, i<h ∧ coarseFree D g h u w i := by
  have wt:=weight_of_classes (g:=g) (u:=u) (w:=w) typ unit
  have hp : 0<h := by rcases typ with rfl|rfl|rfl <;> decide
  have pos:=Nat.mod_lt (w/g-u/g) hp
  have mem : true ∈ coarsePattern h (D%h) (u/g%h) ((w/g-u/g)%h) :=
    List.count_pos_iff.mp (by omega)
  obtain ⟨i,hi,bit⟩:=List.mem_map.mp mem
  exact ⟨i,List.mem_range.mp hi,(coarseBits i).mp bit⟩

def maxInClass (d u w M h i : ℕ) : Prop :=
  ∃ j : ℕ, j<M ∧ j%h=i ∧ ∀ l : ℕ, l<M → positiveDifference d u w l ≤ positiveDifference d u w j

theorem decode_class {d D g h u w M K i : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g)
    (typ : h=2 ∨ h=5 ∨ h=10) (unit : D.Coprime h) (uw : u≤w) (short : w≤u+99) (ih : i<h)
    (cap : coarseCarry g h u w ≤ K) (cover : cleanWindow D h M K) :
    maxInClass d u w M h i ↔ coarseFree D g h u w i := by
  have hp : 0<h := by rcases typ with rfl|rfl|rfl <;> decide
  constructor
  · rintro ⟨j,jm,jr,mx⟩
    obtain ⟨r,rb,ok⟩:=exists_clean_class (g:=g) (u:=u) (w:=w) typ unit
    obtain ⟨l,lm,_,win⟩:=translated_attains dd scale gp hp uw short rb ok cap cover
    have full:=coarse_upper dd scale gp hp uw short j
    exact (free_at_residue jr).mp (full.2 (le_antisymm full.1 (win ▸ mx l lm)))
  · intro fr
    obtain ⟨j,jm,jr,hit⟩:=translated_attains dd scale gp hp uw short ih fr cap cover
    exact ⟨j,jm,jr,fun l _ => (coarse_upper dd scale gp hp uw short l).1.trans (le_of_eq hit.symm)⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

def goodSize (M : ℕ) : Prop := (5≤M ∧ M≤7) ∨ (10≤M ∧ M≤49)
private def slots (K : ℕ) := if K=0 then 1 else if K=1 then 2 else 2*K-1

theorem standard_window {g h D M : ℕ} (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (good : goodSize M)
    (unit : D.Coprime h) : cleanWindow D h M ((M+g)/10) := by
  let K:=(M+g)/10
  have dn : D%10≠0 := by
    intro z
    have dv := Nat.dvd_of_mod_eq_zero z
    rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have f : 5∣D.gcd 5 := Nat.dvd_gcd ((show 5∣10 by decide).trans dv) (dvd_refl _)
      rw [unit.gcd_eq_one] at f; contradiction
    · have f : 2∣D.gcd 2 := Nat.dvd_gcd ((show 2∣10 by decide).trans dv) (dvd_refl _)
      rw [unit.gcd_eq_one] at f; contradiction
  have kr : K<6 ∧ slots K≤M/h := by
    unfold goodSize at good
    rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold slots K <;> split_ifs <;> omega
  have tab : ∀ k : Fin 6, ∀ d r : Fin 10, d.val≠0 →
      ∃ z : Fin 10, z.val<slots k.val ∧ (r.val+z.val*d.val)%10+k.val<10 := by decide +kernel
  intro r
  obtain ⟨z,zl,zh⟩:=tab ⟨K,kr.1⟩ ⟨D%10,by omega⟩ r dn
  refine ⟨z.val,zl.trans_le kr.2,?_⟩
  change (r.val+z.val*(D%10))%10+K<10 at zh
  change (r.val+z.val*D)%10+K<10
  have eq : (r.val+z.val*(D%10))%10=(r.val+z.val*D)%10 := by simp [Nat.add_mod,Nat.mul_mod]
  rwa [←eq]

lemma coarse_cap_bound {g h u w M : ℕ} (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (move : w≤u+M+1) :
    coarseCarry g h u w≤(M+g)/10 := by
  rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold coarseCarry <;> omega

theorem equal_coarse_increments {a b A B g h u w x y M : ℕ}
    (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (good : goodSize M) (da : a=g*A) (db : b=g*B)
    (au : A.Coprime h) (bu : B.Coprime h) (uw : u≤w) (xy : x≤y)
    (sa : w≤u+M+1) (sb : y≤x+M+1)
    (cmp : ∀ j l : ℕ, j<M → l<M → (positiveDifference a u w j ≤ positiveDifference a u w l ↔
       positiveDifference b x y j ≤ positiveDifference b x y l)) :
    (w/g-u/g)%h=(y/g-x/g)%h := by
  have help : g*h=10 ∧ 0<g ∧ 0<h ∧ (h=2 ∨ h=5 ∨ h=10) := by rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨scale,gp,hp,typ⟩:=help
  have ml : M≤49 := by rcases good with r|r <;> omega
  have bits (i : ℕ) (ih : i<h) : coarseFree A g h u w i ↔ coarseFree B g h x y i := by
    have ca:=decode_class da scale gp typ au uw (by omega) ih (coarse_cap_bound types sa) (standard_window types good au)
    have cb:=decode_class db scale gp typ bu xy (by omega) ih (coarse_cap_bound types sb) (standard_window types good bu)
    rw [←ca,←cb]
    constructor <;> rintro ⟨j,jm,jr,p⟩
    · exact ⟨j,jm,jr,fun l lm => (cmp l j lm jm).mp (p l lm)⟩
    · exact ⟨j,jm,jr,fun l lm => (cmp l j lm jm).mpr (p l lm)⟩
  have eq : coarsePattern h (A%h) (u/g%h) ((w/g-u/g)%h)=coarsePattern h (B%h) (x/g%h) ((y/g-x/g)%h) := by
    apply List.map_congr_left
    intro i mem
    have bound:=List.mem_range.mp mem
    apply Bool.eq_iff_iff.mpr
    exact (coarseBits i).trans ((bits i bound).trans (coarseBits i).symm)
  have ca:=weight_of_classes (g:=g) (u:=u) (w:=w) typ au
  have cb:=weight_of_classes (g:=g) (u:=x) (w:=y) typ bu
  rw [eq] at ca
  have p:=Nat.mod_lt (w/g-u/g) hp
  have q:=Nat.mod_lt (y/g-x/g) hp
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

lemma high_step_bounds {d t Q : ℕ} (qp : 0<Q) :
    highPart d t Q+d/Q≤highPart d (t+1) Q ∧ highPart d (t+1) Q≤highPart d t Q+d/Q+1 := by
  unfold highPart
  rw [Nat.add_mul,one_mul,Nat.add_div qp]
  split_ifs <;> omega

lemma scaled_high {d D g t Q : ℕ} (dd : d=g*D) (gp : 0<g) : highPart d t Q/g = highPart D t Q := by
  unfold highPart
  rw [Nat.div_div_eq_div_mul,dd,show t*(g*D)=(t*D)*g by ring,Nat.mul_div_mul_right _ _ gp]

theorem final_digit_separates {a b k : ℕ} (less : a<b) (cap : b<10*10^k)
    (cong : a ≡ b [MOD 10^k]) : digitSum a≠digitSum b := by
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have sum (d : ℕ) (size : d<10*Q) : digitSum d=d/Q+digitSum (d%Q) := by
    have l : d/Q<10 := (Nat.div_lt_iff_lt_mul qp).mpr size
    calc digitSum d=digitSum (Q*(d/Q)+d%Q) := congrArg digitSum (Nat.div_add_mod d Q).symm
         _ = _ := by rw [ds_block k (d/Q) (d%Q) (Nat.mod_lt _ qp),ds_small _ l]
  rw [sum a (less.trans cap),sum b cap]
  intro eq
  change a%Q=b%Q at cong
  rw [cong] at eq
  have same : a/Q=b/Q := Nat.add_right_cancel eq
  have av:=Nat.div_add_mod a Q
  have bv:=Nat.div_add_mod b Q
  rw [same,cong] at av
  omega

/-- The original strict bound with equal units-digit gcd in the ranges
where nonnegative translated high blocks determine every coarse step. -/
theorem equal_coarse_separator {a b A B g h k : ℕ} (less : a<b)
    (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (da : a=g*A) (db : b=g*B)
    (au : A.Coprime h) (bu : B.Coprime h) (good : goodSize (b/10^k)) (tail : b%10^k≠0) :
    ∃ n : ℕ, 0 < n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  let Q:=10^k
  let M:=b/Q
  let qa:=A/Q
  let qb:=B/Q
  have qp : 0<Q := by dsimp [Q]; positivity
  have gs : g*h=10 ∧ 0<g ∧ 2≤h := by rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have low : M*Q<b := by
    have e:=Nat.div_add_mod b Q; rw [mul_comm Q] at e
    change b%Q≠0 at tail
    dsimp [M]; omega
  have hi : b<(M+1)*Q := by simpa [M,mul_comm Q] using Nat.lt_mul_div_succ b qp
  have mb : 5≤M ∧ M≤49 := by rcases good with r|r <;> change _ <;> dsimp [M,Q] <;> omega
  have local_mod (t : ℕ) (ts : t<Q) :
      (highPart A (t+1) Q-highPart A t Q)%h=(highPart B (t+1) Q-highPart B t Q)%h := by
    have bounds (d : ℕ) (dl : d≤b) :
        highPart d t Q≤highPart d (t+1) Q ∧ highPart d (t+1) Q≤highPart d t Q+M+1 := by
      have fr:=high_step_bounds (d:=d) (t:=t) qp
      have mx:=Nat.div_le_div_right (c:=Q) dl
      change d/Q≤M at mx
      exact ⟨(Nat.le_add_right _ _).trans fr.1,fr.2.trans (Nat.add_le_add_right (Nat.add_le_add_left mx _) _)⟩
    obtain ⟨al,ar⟩:=bounds a less.le
    obtain ⟨bl,br⟩:=bounds b le_rfl
    have eq:=equal_coarse_increments types good da db au bu al bl ar br
      (fun j l jm lm => positive_comparison profile low ts j l jm lm)
    simpa only [scaled_high da gs.2.1,scaled_high db gs.2.1] using eq
  have first:=local_mod 0 qp
  simp only [highPart,zero_add,zero_mul,one_mul,Nat.zero_div,Nat.sub_zero] at first
  have mod0 : qa%h=qb%h := first
  have track (t : ℕ) (tl : t≤Q) : highPart A t Q+t*qb=highPart B t Q+t*qa := by
    induction t with
    | zero => simp [highPart]
    | succ t ih =>
      have prev:=ih (by omega)
      have modstep:=local_mod t (by omega)
      obtain ⟨la,ha⟩:=high_step_bounds (d:=A) (t:=t) qp
      obtain ⟨lb,hb⟩:=high_step_bounds (d:=B) (t:=t) qp
      change highPart A t Q+qa≤_ at la; change _≤highPart A t Q+qa+1 at ha
      change highPart B t Q+qb≤_ at lb; change _≤highPart B t Q+qb+1 at hb
      rw [Nat.succ_mul,Nat.succ_mul]
      have common (i j o p x y h : ℕ) (ht : h=2 ∨ h=5) (base : x%h=y%h)
          (al : i+x≤j) (ar : j ≤ i+x+1) (bl : o+y≤p) (br : p≤o+y+1)
          (inc : (j-i)%h=(p-o)%h) : j+o+y=p+i+x := by
        rcases ht with rfl|rfl <;> rcases (show j=i+x ∨ j=i+x+1 by omega) with a|a <;>
          rcases (show p=o+y ∨ p=o+y+1 by omega) with b|b <;> rw [a,b] at inc ⊢ <;>
          simp only [Nat.add_assoc,Nat.add_sub_cancel_left] at inc <;> omega
      have htyp : h=2 ∨ h=5 := by rcases types with r|r <;> omega
      have delta:=common _ _ _ _ qa qb h htyp mod0 la ha lb hb modstep
      omega
  have finish:=track Q le_rfl
  simp only [highPart,Nat.mul_div_cancel_left _ qp] at finish
  have ab : A≤B := by
    have l : g*A≤g*B := by simpa only [←da,←db] using less.le
    exact Nat.le_of_mul_le_mul_left l gs.2.1
  have qr : qa≤qb := Nat.div_le_div_right ab
  have gap : h∣qb-qa := (Nat.modEq_iff_dvd' qr).mp mod0
  obtain ⟨z,hz⟩:=gap
  have bqa : qb=qa+h*z := by omega
  rw [bqa,Nat.mul_add] at finish
  have rep : B=A+Q*(h*z) := by omega
  have brep : b=a+10^(k+1)*z := by
    rw [db,da,rep,Nat.mul_add,pow_succ]
    change g*A+g*(Q*(h*z))=g*A+(Q*10)*z
    rw [←gs.1]; ring
  have cong : a ≡ b [MOD 10^(k+1)] := by rw [brep]; simp [Nat.ModEq]
  have cap : b<10*10^(k+1) := by
    have m : (M+1)*Q≤100*Q := Nat.mul_le_mul_right Q (by omega)
    rw [pow_succ]; change b<10*(Q*10)
    nlinarith only [hi,m]
  have two : 1<b := by have l:=Nat.le_mul_of_pos_right M qp; omega
  exact final_digit_separates less cap cong (by simpa using profile 1 two)

end DecimalSeparation

end

section

namespace DecimalSeparation

def equivalentPeaks (a b u w x y M : ℕ) : Prop :=
  ∀ j l : ℕ, j<M → l<M → (positiveDifference a u w j ≤ positiveDifference a u w l ↔
    positiveDifference b x y j ≤ positiveDifference b x y l)

lemma transfer_peak {a b u w x y M h i : ℕ} (cmp : equivalentPeaks a b u w x y M) :
    maxInClass a u w M h i ↔ maxInClass b x y M h i := by
  constructor <;> rintro ⟨j,jm,jr,p⟩
  · exact ⟨j,jm,jr,fun l lm => (cmp l j lm jm).mp (p l lm)⟩
  · exact ⟨j,jm,jr,fun l lm => (cmp l j lm jm).mpr (p l lm)⟩

lemma short_decode {d D g h u w M i : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g)
    (typ : h=2 ∨ h=5) (unit : D.Coprime h) (uw : u≤w) (short : w≤u+99)
    (span : w/g-u/g<h) (hm : h≤M) (ih : i<h) :
    maxInClass d u w M h i ↔ coarseFree D g h u w i := by
  have hp : 0<h := by omega
  have zero : coarseCarry g h u w=0 := Nat.div_eq_of_lt span
  apply decode_class dd scale gp (by omega) unit uw short ih (K:=0) zero.le
  intro r
  exact ⟨0,Nat.div_pos hm hp,by simp; omega⟩

theorem match_short {a b A B g h u w x y M : ℕ} (da : a=g*A) (db : b=g*B)
    (scale : g*h=10) (gp : 0<g) (typ : h=2 ∨ h=5) (au : A.Coprime h) (bu : B.Coprime h)
    (uw : u≤w) (xy : x≤y) (su : w≤u+99) (sx : y≤x+99)
    (sa : w/g-u/g<h) (sb : y/g-x/g<h) (hm : h≤M) (cmp : equivalentPeaks a b u w x y M) :
    w/g-u/g=y/g-x/g := by
  have eq : coarsePattern h (A%h) (u/g%h) ((w/g-u/g)%h)=coarsePattern h (B%h) (x/g%h) ((y/g-x/g)%h) := by
    apply List.map_congr_left
    intro i mem
    have il:=List.mem_range.mp mem
    apply Bool.eq_iff_iff.mpr
    rw [coarseBits,coarseBits,←short_decode da scale gp typ au uw su sa hm il,
        ←short_decode db scale gp typ bu xy sx sb hm il]
    exact transfer_peak cmp
  have ca:=weight_of_classes (g:=g) (u:=u) (w:=w) (by omega : h=2 ∨ h=5 ∨ h=10) au
  have cb:=weight_of_classes (g:=g) (u:=x) (w:=y) (by omega : h=2 ∨ h=5 ∨ h=10) bu
  rw [eq] at ca
  have counts:=ca.symm.trans cb
  rw [Nat.mod_eq_of_lt sa,Nat.mod_eq_of_lt sb] at counts
  omega

lemma full_turn_peak {d D g h u w M i : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g)
    (typ : h=2 ∨ h=5) (unit : D.Coprime h) (uw : u≤w) (short : w≤u+99)
    (span : w/g-u/g=h) (hm : h+2≤M) (il : i<2) : maxInClass d u w M h i := by
  have hp : 0<h := by omega
  have ih : i<h := by omega
  have dn : D%10≠0 := by
    intro z
    have dh : h∣10 := by rcases typ with rfl|rfl <;> decide
    have v:=Nat.gcd_eq_right (dh.trans (Nat.dvd_of_mod_eq_zero z))
    rw [unit.gcd_eq_one] at v
    omega
  have cover : cleanWindow D h (2*h) 1 := by
    intro r
    rw [Nat.mul_div_cancel _ hp]
    by_cases clean : r.val < 9
    · exact ⟨0,by decide,by simp; omega⟩
    · refine ⟨1,by decide,?_⟩
      have rr:=r.isLt
      simp only [one_mul]
      rw [Nat.add_mod]
      omega
  have cap : coarseCarry g h u w≤1 := by simp [coarseCarry,span,Nat.div_self hp]
  have free : coarseFree D g h u w i := by simp [coarseFree,span,Nat.mod_lt _ hp]
  obtain ⟨j,jl,jr,hit⟩:=translated_attains dd scale gp hp uw short ih free cap cover
  have jm : j<M := by rcases typ with rfl|rfl <;> omega
  exact ⟨j,jm,jr,fun l _ => (coarse_upper dd scale gp hp uw short l).1.trans (le_of_eq hit.symm)⟩

lemma almost_turn_not_both {d D g h u w M : ℕ} (dd : d=g*D) (scale : g*h=10) (gp : 0<g)
    (typ : h=2 ∨ h=5) (unit : D.Coprime h) (uw : u≤w) (short : w≤u+99)
    (span : w/g-u/g+1=h) (hm : h≤M) :
    ¬ (maxInClass d u w M h 0 ∧ maxInClass d u w M h 1) := by
  rintro ⟨p,q⟩
  have hp : 0<h := by omega
  have small : w/g-u/g<h := by omega
  have f:=(short_decode dd scale gp typ unit uw short small hm (i:=0) (by omega)).mp p
  have l:=(short_decode dd scale gp typ unit uw short small hm (i:=1) (by omega)).mp q
  simp only [coarseFree,zero_mul,one_mul,zero_add,Nat.mod_eq_of_lt small] at f l
  have z : u/g%h=0 := by omega
  rw [Nat.add_mod,z,add_zero,Nat.mod_mod] at l
  have dz : D%h=0 := by omega
  have dv:=Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero dz)
  rw [unit.gcd_eq_one] at dv
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

theorem upper_digit_separator {a b A B g h k : ℕ} (less : a<b)
    (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (da : a=g*A) (db : b=g*B)
    (au : A.Coprime h) (bu : B.Coprime h) (low : 8*10^k<b) (high : b<10*10^k) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have gs : g*h=10 ∧ 0<g ∧ (h=2 ∨ h=5) := by rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨scale,gp,typ⟩:=gs
  have hm : h+2≤8 := by omega
  have qual {d D : ℕ} (eq : d=g*D) (le : d≤b) : D/Q<h := by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    have lt : g*D<g*(h*Q) := by rw [←eq,←mul_assoc,scale]; exact le.trans_lt high
    exact Nat.lt_of_mul_lt_mul_left lt
  have last : B/Q+1=h := by
    have up:=qual db le_rfl
    have bottom : (h-1)*Q≤B := by
      have v : g*((h-1)*Q)≤g*B := by
        rw [←db,←mul_assoc]
        have bound : g*(h-1)≤8 := by rcases types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        exact (Nat.mul_le_mul_right Q bound).trans low.le
      exact Nat.le_of_mul_le_mul_left v gp
    have lo := (Nat.le_div_iff_mul_le qp).mpr bottom
    omega
  have bounds {d : ℕ} (le : d≤b) (t : ℕ) :
      highPart d t Q≤highPart d (t+1) Q ∧ highPart d (t+1) Q≤highPart d t Q+99 := by
    have v : d/Q<10 := (Nat.div_lt_iff_lt_mul qp).mpr (le.trans_lt high)
    obtain ⟨p,q⟩:=high_step_bounds (d:=d) (t:=t) qp
    exact ⟨(Nat.le_add_right _ _).trans p,by omega⟩
  have comparisons (t : ℕ) (tl : t<Q) :
      equivalentPeaks a b (highPart a t Q) (highPart a (t+1) Q) (highPart b t Q) (highPart b (t+1) Q) 8 :=
    fun j l jm lm => positive_comparison profile low tl j l jm lm
  have aslope : A/Q=B/Q := by
    obtain ⟨al,ar⟩:=bounds less.le 0
    obtain ⟨bl,br⟩:=bounds le_rfl 0
    have get:=match_short (M:=8) da db scale gp typ au bu al bl ar br
    simp only [scaled_high da gp,scaled_high db gp] at get
    simp only [highPart,zero_mul,zero_add,one_mul,Nat.zero_div,Nat.sub_zero] at get
    apply get (qual da less.le) (qual db le_rfl) (by omega)
    simpa [highPart] using comparisons 0 qp
  have track (t : ℕ) (tl : t≤Q) : highPart A t Q=highPart B t Q := by
    induction t with
    | zero => simp [highPart]
    | succ t ih =>
      have tt : t<Q := by omega
      have prev:=ih tt.le
      obtain ⟨al,ar⟩:=bounds less.le t
      obtain ⟨bl,br⟩:=bounds le_rfl t
      have ab:=high_step_bounds (d:=A) (t:=t) qp
      have bb:=high_step_bounds (d:=B) (t:=t) qp
      let x:=highPart A (t+1) Q-highPart A t Q
      let y:=highPart B (t+1) Q-highPart B t Q
      have xr : x+1=h ∨ x=h := by dsimp [x]; omega
      have yr : y+1=h ∨ y=h := by dsimp [y]; omega
      have aeq : highPart a (t+1) Q/g-highPart a t Q/g=x := by simp only [scaled_high da gp,x]
      have beq : highPart b (t+1) Q/g-highPart b t Q/g=y := by simp only [scaled_high db gp,y]
      have both (i : ℕ) := transfer_peak (h:=h) (i:=i) (comparisons t tt)
      have eq : x=y := by
        rcases xr with xa|xa <;> rcases yr with yb|yb
        · omega
        · have no:=almost_turn_not_both da scale gp typ au al ar (by omega) (by omega : h≤8)
          have win (i : ℕ) (il : i<2) := full_turn_peak db scale gp typ bu bl br (beq.trans yb) hm il
          exact False.elim (no ⟨(both 0).mpr (win 0 (by decide)),(both 1).mpr (win 1 (by decide))⟩)
        · have no:=almost_turn_not_both db scale gp typ bu bl br (by omega) (by omega : h≤8)
          have win (i : ℕ) (il : i<2) := full_turn_peak da scale gp typ au al ar (aeq.trans xa) hm il
          exact False.elim (no ⟨(both 0).mp (win 0 (by decide)),(both 1).mp (win 1 (by decide))⟩)
        · omega
      dsimp [x,y] at eq
      omega
  have q:=track Q le_rfl
  simp only [highPart,Nat.mul_div_cancel_left _ qp] at q
  rw [da,db,q] at less
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

private def smallSum (x : ℕ) := x%10+(x/10)%10+x/100

private lemma digits_three {x : ℕ} (bound : x<1000) : digitSum x=smallSum x := by
  rw [ds_split x,ds_split (x/10),ds_small _ (by omega)]
  unfold smallSum
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 500000 in
theorem small_pair_separator {a b : ℕ} (ab : a<b) (bd : b<50) (an : a%10≠0) (bn : b%10≠0) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  have tab : ∀ a b : Fin 50, a.val < b.val → a.val%10≠0 → b.val%10≠0 →
      ∃ n : Fin 17, 0<n.val ∧ n.val<b.val ∧ smallSum (n.val*a.val)≠smallSum (n.val*b.val) := by decide +kernel
  obtain ⟨n,np,nl,sep⟩:=tab ⟨a,by omega⟩ ⟨b,bd⟩ ab an bn
  refine ⟨n.val,np,nl,?_⟩
  have z (x : ℕ) (xl : x<50) : n.val*x<1000 := by
    have p:=Nat.mul_le_mul (show n.val≤16 by have h:=n.isLt; omega) (show x≤49 by omega)
    omega
  rwa [digits_three (z a (by omega)),digits_three (z b bd)]

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

theorem nonunit_pair_separator {a b A B g h : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0)
    (types : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2)) (da : a=g*A) (db : b=g*B)
    (au : A.Coprime h) (bu : B.Coprime h) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_cases small : b<50
  · exact small_pair_separator ab small an bn
  let k:=Nat.log 10 b
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have hi : b<10*Q := by simpa [Q,k,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) b
  have lo : Q≤b := Nat.pow_log_le_self _ (by omega)
  have kn : k≠0 := by intro z; simp [Q,z] at hi; omega
  have tail (m : ℕ) (mn : m≠0) : b%10^m≠0 := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero mn
    rw [pow_succ]
    intro bad
    have d : 10∣10^s*10 := dvd_mul_left _ _
    exact bn (Nat.mod_eq_zero_of_dvd (d.trans (Nat.dvd_of_mod_eq_zero bad)))
  have nz:=tail k kn
  have no (j : ℕ) : b≠j*Q := fun eq => nz (by rw [eq]; exact Nat.mul_mod_left _ _)
  by_cases upper : 8*Q≤b
  · exact upper_digit_separator ab types da db au bu (by have n:=no 8; omega) hi
  by_cases middle : 5*Q≤b
  · apply equal_coarse_separator ab types da db au bu _ nz
    left
    exact ⟨(Nat.le_div_iff_mul_le qp).mpr middle,by have t : b/Q<8 := (Nat.div_lt_iff_lt_mul qp).mpr (by omega); exact Nat.le_of_lt_succ t⟩
  obtain ⟨s,ks⟩:=Nat.exists_eq_succ_of_ne_zero kn
  have rep : Q=10*10^s := by simp [Q,ks,pow_succ,mul_comm]
  have sn : s≠0 := by intro z; simp [rep,z] at middle; omega
  have sp : 0<10^s := by positivity
  apply equal_coarse_separator ab types da db au bu _ (tail s sn)
  right
  constructor
  · apply (Nat.le_div_iff_mul_le sp).mpr
    rwa [←rep]
  · have bound : b<50*10^s := by rw [rep] at middle; omega
    have f:=(Nat.div_lt_iff_lt_mul sp).mpr bound
    omega

/-- Every pair with the same greatest common divisor with the decimal base
satisfies the strict multiplier bound of the original question. -/
theorem same_gcd_separator {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0)
    (same : a.gcd 10=b.gcd 10) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  let g:=a.gcd 10
  have ag : a.gcd 10=g := rfl
  have bg : b.gcd 10=g := same.symm
  have gd : g∣10 := Nat.gcd_dvd_right _ _
  have notTen : g≠10 := by intro z; exact an (Nat.mod_eq_zero_of_dvd (show 10∣a by rw [←z]; exact Nat.gcd_dvd_left _ _))
  have types : g=1 ∨ g=2 ∨ g=5 := by
    have lim:=Nat.le_of_dvd (by decide : 0<10) gd
    interval_cases g <;> norm_num at *
  rcases types with one|ng
  · exact units_separator ab (ag.trans one) (bg.trans one)
  let h:=10/g
  have typ : (g=2 ∧ h=5) ∨ (g=5 ∧ h=2) := by rcases ng with e|e <;> simp [h,e]
  have co (d : ℕ) (eq : d.gcd 10=g) : (d/g).Coprime h := by
    change (d/g).gcd (10/g)=1
    rw [←eq]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_right (by decide)
  have split (d : ℕ) (eq : d.gcd 10=g) : d=g*(d/g) := by
    have dv : g∣d := eq ▸ Nat.gcd_dvd_left d 10
    exact (Nat.mul_div_cancel' dv).symm
  exact nonunit_pair_separator ab an bn typ (split a ag) (split b bg) (co a ag) (co b bg)

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

lemma before_field {x v e : ℕ} (rep : x=10^e*v) (nz : v%10≠0) :
    signedSum ((x:ℤ)-1)=(digitSum x:ℤ)-1+9*e := by
  have vp : 0<v := by omega
  have xp : 0<x := by rw [rep]; positivity
  have val:=before_shift e v nz
  rw [←rep] at val
  rw [show (x:ℤ)-1=((x-1:ℕ):ℤ) by omega,signed_nat]
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

/-- The all-nines multiplier separates a lower block from a number whose
single leading digit sits above a lower block ending in one. -/
theorem nines_low_partner {a b k m r : ℕ} (ap : 0<a) (small : a≤10^k)
    (big : 1<10^k) (mp : 0 < m) (ms : m<10) (rl : r<10^k) (last : r%10=1)
    (form : b=10^k*m+r) :
    ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  let Q:=10^k
  have qp : 1<Q := big
  have rp : 0<r := by omega
  have fm : b=Q*m+r := form
  have qm : m≤Q*m := Nat.le_mul_of_pos_left _ (by omega)
  have mq : Q≤Q*m := Nat.le_mul_of_pos_right _ mp
  have near:=near_boundary k 1 a (by decide) ap (by simpa using small)
  simp only [one_mul] at near
  have ablock : digitSum ((Q-1)*a)=9*k := by change digitSum ((Q-1)*a)+_=_ at near; omega
  have p : 0<b-m := by omega
  have diff : (Q-1)*b=Q*(b-m)-r := by
    have hb : b=m+(b-m) := by omega
    have qt : Q=1+(Q-1) := by omega
    have e : (Q-1)*b+b=Q*b := by
      calc (Q-1)*b+b=(Q-1+1)*b := by rw [add_mul,one_mul]
           _ =Q*b := by rw [Nat.sub_add_cancel (by omega : 1≤Q)]
    apply Nat.eq_sub_of_add_eq
    calc (Q-1)*b+r = (Q-1)*b+b-Q*m := by omega
         _ = Q*b-Q*m := by rw [e]
         _ = Q*(b-m) := (Nat.mul_sub Q b m).symm
  have reflect:=reflected_sum k (b-m) r p rp rl.le
  rw [←diff] at reflect
  have gain : digitSum (r-1)<digitSum (b-m-1) := by
    by_cases one : r=1
    · rw [one]
      have t : 0<b-m-1 := by
        have x:=Nat.mul_le_mul_right m (show 2≤Q by omega)
        omega
      exact positive_sum _ t
    let u:=r/10
    have rep : r=10*u+1 := by dsimp [u]; omega
    have up : 0<u := by omega
    let rest:=10*(u-1)+(10-m)
    have rem : r-1-m=rest := by dsimp [rest]; omega
    have restlt : rest<Q := by change r<Q at rl; omega
    have split : b-m-1=Q*m+rest := by omega
    rw [split,ds_block k m rest restlt,ds_small m ms]
    have rf : r-1=10*u := by omega
    rw [rf,show 10*u=10^1*u by simp,shift_sum]
    have dig : digitSum rest=digitSum (u-1)+(10-m) := by
      rw [show rest=10^1*(u-1)+(10-m) by simp [rest],ds_block,ds_small (10-m) (by omega)]
      omega
    rw [dig]
    have next:=ds_succ_bounded (u-1)
    rw [Nat.sub_add_cancel (by omega : 1≤u)] at next
    omega
  exact ⟨Q-1,by omega,by omega,by omega⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

lemma signed_advance (z : ℤ) (n : ℕ) : signedSum (z+n) ≤ signedSum z+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [←add_assoc]
    have s:=signed_succ_bound (z+n)
    omega

def rowCost (z delta : ℕ) := (z+delta)/10-z/10+(z+delta)/100

/-- A two-digit suffix bounds the loss of a signed digit-sum step. When the
step fits inside this suffix its exact value uses no higher digits. -/
theorem hundred_carry {d u w : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (j : ℤ) :
    let low:=((j*d+u)%100).toNat
    let K:=rowCost low (w-u)
    shiftStep d u w j ≤ (w:ℤ)-u-9*K ∧
      (low+(w-u)<100 → shiftStep d u w j=(w:ℤ)-u-9*K) := by
  let z:=j*(d:ℤ)+u
  let x:=j*(d:ℤ)+w
  have rel : x=z+((w-u:ℕ):ℤ) := by dsimp [x,z]; rw [Nat.cast_sub uw]; ring
  have sg : z<0 ↔ x<0 := (sign_shift dp (uw.trans_lt wd) j).trans (sign_shift dp wd j).symm
  have sg10 : z/10<0 ↔ x/10<0 := by omega
  have a:=signed_units z
  have b:=signed_units x
  have c:=signed_units (z/10)
  have e:=signed_units (x/10)
  rw [show z/10/10=z/100 by omega] at c
  rw [show x/10/10=x/100 by omega] at e
  simp only [sg] at a
  simp only [sg10] at c
  let L:=(z%100).toNat
  let K:=rowCost L (w-u)
  have val : (K:ℤ)=(x/10-z/10)+(x/100-z/100) := by
    have q : z=100*(z/100)+L := by dsimp [L]; omega
    dsimp [K,rowCost,L]
    omega
  have step100 : z/100≤x/100 := by omega
  have top:=signed_advance (z/100) (x/100-z/100).toNat
  rw [show z/100+((x/100-z/100).toNat:ℤ)=x/100 by omega] at top
  change signedSum x-signedSum z≤(w:ℤ)-u-9*K ∧ (L+(w-u)<100 → signedSum x-signedSum z=(w:ℤ)-u-9*K)
  constructor
  · omega
  · intro fit
    have ok : x/100=z/100 := by dsimp [L] at fit; omega
    rw [ok] at e
    omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def prefixCode (d Q : ℕ) := (600*d-1)/Q

lemma before_multiple_div {h x : ℕ} (hp : 0<h) (xp : 0<x) :
    (h*x-1)/h=x-1 := by
  have eq : h*x-1=(x-1)*h+(h-1) := by
    have r : x=x-1+1 := by omega
    conv_lhs => rw [r,mul_add,mul_one,mul_comm h (x-1)]
    omega
  rw [eq,mul_comm (x-1) h,Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega : h-1<h),Nat.add_zero]

/-- A single bounded prefix controls the exact high blocks for every sample
whose multiplier divides six hundred. The right endpoint convention includes
products exactly at a decimal boundary. -/
theorem sample_code {d Q q t s h : ℕ} (dp : 0<d) (tp : 0<t) (sp : 0<s) (hp : 0<h)
    (scale : Q=s*q) (factor : 600=h*(s*t)) :
    col d t q=prefixCode d Q/h := by
  unfold col prefixCode
  rw [Nat.div_div_eq_div_mul,scale,factor]
  have eq : h*(s*t)*d=(h*s)*(t*d) := by ring
  rw [eq,show s*q*h=(h*s)*q by ring,←Nat.div_div_eq_div_mul]
  rw [before_multiple_div (Nat.mul_pos hp sp) (Nat.mul_pos tp dp)]

theorem sample_rows {d Q q t s : ℕ} (dp : 0<d) (scale : Q=s*q)
    (slot : s=1 ∨ s=10) (bound : 1≤t ∧ t≤6) :
    col d t q=prefixCode d Q/(600/(s*t)) := by
  obtain ⟨tl,th⟩:=bound
  apply sample_code dp (by omega) (by omega) _ scale
  · rcases slot with rfl|rfl <;> interval_cases t <;> decide
  · rcases slot with rfl|rfl <;> interval_cases t <;> decide

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

lemma reflected_comparison {a b t k M ea eb : ℕ} (ap : 0<a) (bp : 0<b)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) (tp : 0<t) (tq : t<10^k)
    (mp : 0 < M) (space : M*10^k<b)
    (factors : ∀ i : ℕ, i<M → ∃ va vb : ℕ,
      (i*10^k+t)*a=10^ea*va ∧ va%10≠0 ∧ (i*10^k+t)*b=10^eb*vb ∧ vb%10≠0)
    (j : ℤ) (within : inWindow M j) :
    shiftProfile a (col a t (10^k)) j-shiftProfile b (col b t (10^k)) j =
      if j<0 then -9*((ea:ℤ)-eb) else 0 := by
  let Q:=10^k
  have qp : 0<Q := by dsimp [Q]; positivity
  have room : t<b := by have v:=Nat.le_mul_of_pos_left Q mp; change M*Q<b at space; change t<Q at tq; omega
  have base (i : ℕ) (il : i<M) :
      signedSum (((i:ℤ)*(10^k:ℤ)+t)*a-1)-signedSum (((i:ℤ)*(10^k:ℤ)+t)*b-1)=9*((ea:ℤ)-eb) := by
    obtain ⟨va,vb,ar,az,br,bz⟩:=factors i il
    have al:=before_field ar az
    have bl:=before_field br bz
    push_cast at al bl
    have lt : i*10^k+t<b := by
      have v:=Nat.mul_le_mul_right (10^k) (show i+1≤M by omega)
      rw [add_mul,one_mul] at v; omega
    rw [al,bl,profile _ lt]; ring
  have zero:=base 0 mp
  simp only [Nat.cast_zero,zero_mul,zero_add] at zero
  have sa:=shift_cut (k:=k) ap tq.le j
  have sb:=shift_cut (k:=k) bp tq.le j
  have adj : adjust t=1 := if_neg (by omega)
  rw [adj] at sa sb
  by_cases neg : j<0
  · rw [if_pos neg]
    let m:=(-(j*(10^k:ℤ)+t)).toNat
    have bound : (j*(10^k:ℤ)+t)<0 := by
      have e:=mul_le_mul_of_nonneg_right (show j≤ -1 by omega) (by positivity : (0:ℤ)≤10^k)
      have v : (t:ℤ)<10^k := by exact_mod_cast tq
      linarith
    have eq : j*(10^k:ℤ)+t= -(m:ℤ) := by dsimp [m]; omega
    have ml : m<b := by
      have ll:=(show -(M:ℤ)≤j ∧ j<(M:ℤ) from within).1
      have e:=mul_le_mul_of_nonneg_right ll (by positivity : (0:ℤ)≤10^k)
      have v : (M:ℤ)*10^k<b := by exact_mod_cast space
      rw [neg_mul] at e; omega
    have f (d : ℕ) : signedSum ((j*(10^k:ℤ)+t)*d-1)= -(digitSum (m*d):ℤ) := by
      rw [eq,neg_mul,←Nat.cast_mul,signed_neg_one]
    rw [f a] at sa
    rw [f b,←profile m ml] at sb
    omega
  · rw [if_neg neg]
    have w:=(show -(M:ℤ)≤j ∧ j<(M:ℤ) from within).2
    have get:=base j.toNat (by omega)
    rw [show (j.toNat:ℤ)=j by omega] at get
    omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def sampleExponent (d t : ℕ) := if (t*(d%100))%100=0 then 2 else if (t*(d%100))%10=0 then 1 else 0

theorem finite_valuation {p d t : ℕ} (nz : d%10≠0) (pr : p%1000=t) (tp : 1≤t) (th : t≤6) :
    ∃ v : ℕ, p*d=10^(sampleExponent d t)*v ∧ v%10≠0 := by
  have big : (p*d)%1000≠0 := by
    have eq : (p*d)%1000=(t*d)%1000 := by
      have pp : p ≡ t [MOD 1000] := by change p%1000=t%1000; rwa [Nat.mod_eq_of_lt (by omega : t<1000)]
      exact pp.mul_right d
    rw [eq]
    interval_cases t <;> omega
  have dmod : t*(d%100) ≡ p*d [MOD 100] := by
    have pp : t ≡ p [MOD 100] := by change t%100=p%100; omega
    exact pp.mul (show d%100 ≡ d [MOD 100] by simp [Nat.ModEq])
  have ten := dmod.of_dvd (by decide : 10∣100)
  change _%100=_%100 at dmod
  change _%10=_%10 at ten
  unfold sampleExponent
  rw [dmod,ten]
  split_ifs with z v
  · refine ⟨p*d/100,?_,?_⟩ <;> norm_num <;> omega
  · refine ⟨p*d/10,?_,?_⟩ <;> norm_num <;> omega
  · exact ⟨p*d,by simp,v⟩

def rawRow (d u w : ℕ) (dv j : ℤ) :=
  (w:ℤ)-u-shiftStep d u w j+(if j<0 then 0 else 9*dv)

theorem corrected_step_constant {a b u w x y M ea eb fa fb : ℕ}
    (start : ∀ j : ℤ, inWindow M j → shiftProfile a u j-shiftProfile b x j =
      if j<0 then -9*((ea:ℤ)-eb) else 0)
    (stop : ∀ j : ℤ, inWindow M j → shiftProfile a w j-shiftProfile b y j =
      if j<0 then -9*((fa:ℤ)-fb) else 0) :
    ∃ C : ℤ, ∀ j : ℤ, inWindow M j →
      rawRow a u w ((fa:ℤ)-ea) j-rawRow b x y ((fb:ℤ)-eb) j=C := by
  refine ⟨(w:ℤ)-u-(y:ℤ)+x-(signedSum w-signedSum u)+(signedSum y-signedSum x)+
    9*(((fa:ℤ)-ea)-((fb:ℤ)-eb)),?_⟩
  intro j jw
  have ss:=start j jw
  have tt:=stop j jw
  unfold rawRow shiftStep
  unfold shiftProfile at ss tt
  split_ifs at * <;> omega

theorem raw_range {d u w : ℕ} (dp : 0<d) (uw : u≤w) (wd : w<d) (v j : ℤ) :
    let z:=((j*d+u)%100).toNat
    let L:=(rowCost z (w-u):ℤ) + (if j<0 then 0 else v)
    9*L≤rawRow d u w v j ∧ (z+(w-u)<100 → rawRow d u w v j=9*L) := by
  have got:=hundred_carry dp uw wd j
  dsimp only at got ⊢
  unfold rawRow
  split_ifs <;> constructor <;> omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def exponentChange (d t : ℕ) : ℤ := (sampleExponent d (t+1):ℤ)-sampleExponent d t

def actualRow (d t q : ℕ) (j : ℤ) : ℤ :=
  rawRow d (col d t q) (col d (t+1) q) (exponentChange d t) j

theorem window_values {a b k M t : ℕ} (an : a%10≠0) (bn : b%10≠0)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) (div : 1000∣10^k)
    (tl : 1≤t) (th : t≤5) (mp : 0 < M) (space : M*10^k<b) :
    ∃ C : ℤ, ∀ j : ℤ, inWindow M j → actualRow a t (10^k) j-actualRow b t (10^k) j=C := by
  have qp : 0<10^k := by positivity
  have ql:=Nat.le_of_dvd qp div
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have row (u : ℕ) (ul : 1≤u) (uh : u≤6) (j : ℤ) (jw : inWindow M j) :
      shiftProfile a (col a u (10^k)) j-shiftProfile b (col b u (10^k)) j =
        if j<0 then -9*((sampleExponent a u:ℤ)-sampleExponent b u) else 0 := by
    apply reflected_comparison ap bp profile ul (by omega) mp space _ j jw
    intro i _
    have mod : (i*10^k+u)%1000=u := by
      rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd div,mul_zero,Nat.zero_mod,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨x,xa,xu⟩:=finite_valuation an mod ul uh
    obtain ⟨y,ya,yu⟩:=finite_valuation bn mod ul uh
    exact ⟨x,y,xa,xu,ya,yu⟩
  exact corrected_step_constant (row t tl (by omega)) (row (t+1) (by omega) (by omega))

structure DigitCell where
  code : ℕ
  tail : ℕ
  deriving DecidableEq, Repr

def digitCell (d Q : ℕ) : DigitCell := ⟨prefixCode d Q,d%100⟩
def sampleBlock (c : DigitCell) (s t : ℕ) := c.code/(600/(s*t))
def rowLow (c : DigitCell) (s t : ℕ) (j : ℤ) :=
  ((j*(c.tail:ℤ)+sampleBlock c s t)%100).toNat
def rowSpan (c : DigitCell) (s t : ℕ) := sampleBlock c s (t+1)-sampleBlock c s t
def modelCost (c : DigitCell) (s t : ℕ) (j : ℤ) : ℤ :=
  (rowCost (rowLow c s t j) (rowSpan c s t):ℤ) + if j<0 then 0 else exponentChange c.tail t
def modelExact (c : DigitCell) (s t : ℕ) (j : ℤ) : Bool :=
  decide (rowLow c s t j+rowSpan c s t<100)

theorem model_bounds {d Q q s t : ℕ} (dp : 0<d) (scale : Q=s*q) (slot : s=1 ∨ s=10)
    (tl : 1≤t) (th : t≤5) (tq : t+1≤q) (qp : 0<q) (j : ℤ) :
    9*modelCost (digitCell d Q) s t j ≤ actualRow d t q j ∧
    (modelExact (digitCell d Q) s t j=true → actualRow d t q j=9*modelCost (digitCell d Q) s t j) := by
  have x:=sample_rows dp scale slot ⟨tl,by omega⟩
  have y:=sample_rows dp scale slot (t:=t+1) ⟨by omega,by omega⟩
  have uw : col d t q≤col d (t+1) q := by
    unfold col
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right d (by omega)) _)
  have wd:=col_hi dp qp tq
  have row:=raw_range dp uw wd (exponentChange d t) j
  have id : (j*(d:ℤ)+col d t q)%100=(j*((d%100:ℕ):ℤ)+col d t q)%100 := by
    rw [Int.natCast_mod]; norm_num only [Nat.cast_ofNat]
    simp [Int.add_emod,Int.mul_emod]
  dsimp only at row
  unfold actualRow modelCost modelExact rowSpan rowLow sampleBlock digitCell
  simp only [←x,←y,decide_eq_true_eq]
  have ex : exponentChange (d%100) t=exponentChange d t := by simp [exponentChange,sampleExponent]
  rw [ex,←id]
  exact row

end DecimalSeparation

end

section

namespace DecimalSeparation

structure CostSlice where
  low : ℤ
  high : Option ℤ
  deriving Repr

def CostSlice.Holds (b : CostSlice) (x : ℤ) : Prop :=
  9*b.low≤x ∧ ∀ h, b.high=some h → x≤9*h

def rowSlice (c : DigitCell) (s t : ℕ) (j : ℤ) : CostSlice :=
  let n:=modelCost c s t j
  ⟨n,if modelExact c s t j then some n else none⟩

lemma slice_truth {d Q q s t : ℕ} (dp : 0<d) (scale : Q=s*q) (slot : s=1 ∨ s=10)
    (tl : 1≤t) (th : t≤5) (tq : t+1≤q) (qp : 0<q) (j : ℤ) :
    (rowSlice (digitCell d Q) s t j).Holds (actualRow d t q j) := by
  obtain ⟨lo,hi⟩:=model_bounds dp scale slot tl th tq qp j
  refine ⟨lo,?_⟩
  intro h he
  change (if modelExact (digitCell d Q) s t j then _ else none)=some h at he
  split_ifs at he with ex
  · have v:=hi ex; simp only [Option.some.injEq] at he; omega

def upperMin : Option ℤ → Option ℤ → Option ℤ
  | some x,some y => some (min x y)
  | none,y => y
  | x,none => x

def combine (a b : CostSlice) : CostSlice := ⟨min a.low b.low,upperMin a.high b.high⟩

def minValue (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => min (minValue f n) (f (n+1))
def minSlice (f : ℕ → CostSlice) : ℕ → CostSlice
  | 0 => f 0
  | n+1 => combine (minSlice f n) (f (n+1))

lemma minimum_difference {f g : ℕ → ℤ} {C : ℤ} (n : ℕ)
    (h : ∀ i, i≤n → f i-g i=C) : minValue f n-minValue g n=C := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have p:=ih (fun i il => h i (by omega))
    have q:=h (n+1) le_rfl
    simp only [minValue]
    omega

def negRow (i : ℕ) : ℤ := -(i:ℤ)-1

lemma rel_pos {M i : ℕ} (h : i<M) : inWindow M (i:ℤ) := by unfold inWindow; omega
lemma rel_neg {M i : ℕ} (h : i<M) : inWindow M (negRow i) := by unfold inWindow negRow; omega

inductive Measure where
  | minimumGap
  | rows (first second : ℤ)
  deriving Repr

def scalar (feature : Measure) (M : ℕ) (f : ℤ → ℤ) : ℤ := match feature with
  | .minimumGap => minValue (fun i => f i) (M-1)-minValue (fun i => f (negRow i)) (M-1)
  | .rows p n => f p-f n

def Measure.Within (feature : Measure) (M : ℕ) : Prop := match feature with
  | .minimumGap => True
  | .rows p n => inWindow M p ∧ inWindow M n

theorem same_scalar {f g : ℤ → ℤ} {C : ℤ} {M : ℕ} (mp : 0 < M)
    (constant : ∀ j, inWindow M j → f j-g j=C) (feature : Measure) (ok : feature.Within M) :
    scalar feature M f=scalar feature M g := by
  cases feature with
  | minimumGap =>
    have pos:=minimum_difference (f:=fun i => f i) (g:=fun i => g i) (M-1) (C:=C)
      (fun i il => constant i (rel_pos (by omega)))
    have neg:=minimum_difference (f:=fun i => f (negRow i)) (g:=fun i => g (negRow i)) (M-1) (C:=C)
      (fun i il => constant _ (rel_neg (by omega)))
    simp only [scalar]
    omega
  | rows p n =>
    have hp:=constant p ok.1
    have hn:=constant n ok.2
    simp only [scalar]
    omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def visit (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => visit r n ||| 2^(r n)

lemma visit_iff (r : ℕ → ℕ) (n k : ℕ) :
    (visit r n).testBit k=true ↔ ∃ i, i<n ∧ r i=k := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    simp only [visit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨i,il,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨n,by omega,e⟩
    · rintro ⟨i,il,e⟩
      by_cases eq : i=n
      · exact Or.inr (eq ▸ e)
      · exact Or.inl ⟨i,by omega,e⟩

lemma intersection_hits (r : ℕ → ℕ) (n mask : ℕ) :
    visit r n &&& mask≠0 ↔ ∃ i, i<n ∧ mask.testBit (r i)=true := by
  constructor
  · intro ne
    have bit:=Nat.testBit_log2 ne
    rw [Nat.testBit_and,Bool.and_eq_true] at bit
    obtain ⟨i,il,eq⟩:=(visit_iff r n _).mp bit.1
    exact ⟨i,il,eq ▸ bit.2⟩
  · rintro ⟨i,il,b⟩ bad
    have v:=(visit_iff r n _).mpr ⟨i,il,rfl⟩
    have h:=congrArg (fun x : ℕ => x.testBit (r i)) bad
    simp only [Nat.testBit_and,v,b,Bool.true_and,Nat.zero_testBit] at h
    contradiction

def rotateField (n u : ℕ) := (n ||| (n <<< 100)) >>> u

lemma rotate_iff {n u i : ℕ} (small : n<2^100) (ul : u<100) (il : i<100) :
    (rotateField n u).testBit i=n.testBit ((i+u)%100) := by
  simp only [rotateField,Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases b : u+i<100
  · have s : i+u<100 := by omega
    rw [Nat.mod_eq_of_lt s,add_comm i u]
    simp [show ¬100≤u+i by omega]
  · have high : n.testBit (u+i)=false := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have s : (i+u)%100=u+i-100 := by omega
    simp [high,s,show 100≤u+i by omega]

def initialMask (k : ℕ) := 2^k-1

def tiledMask (k : ℕ) := (2^k-1)*((2^100-1)/(2^10-1))

lemma tiled_bounds {k : ℕ} (kl : k≤10) : tiledMask k<2^100 := by
  have tab : ∀ x : Fin 11, tiledMask x.val<2^100 := by decide +kernel
  exact tab ⟨k,by omega⟩

lemma tiled_bit {k i : ℕ} (kl : k≤10) (il : i<100) :
    (tiledMask k).testBit i=decide (i%10<k) := by
  have tab : ∀ x : Fin 11, ∀ y : Fin 100, (tiledMask x.val).testBit y.val=decide (y.val%10<x.val) := by decide +kernel
  exact tab ⟨k,by omega⟩ ⟨i,il⟩

def withoutWrap (u delta : ℕ) := rotateField (initialMask (100-delta)) (u%100)
def withoutUnit (u delta : ℕ) := rotateField (tiledMask (10-delta % 10)) (u%100)

theorem wrap_bit {u delta i : ℕ} (il : i<100) :
    (withoutWrap u delta).testBit i=true ↔ (i+u)%100+delta<100 := by
  have cap : initialMask (100-delta)<2^100 := by
    have p:=Nat.pow_le_pow_right (n:=2) (by decide) (show 100-delta≤100 by omega)
    have nz : 0<2^(100-delta) := by positivity
    dsimp [initialMask]; omega
  rw [withoutWrap,rotate_iff cap (by omega) il,initialMask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  simp only [Nat.add_mod_mod]
  omega

theorem unit_bit {u delta i : ℕ} (il : i<100) :
    (withoutUnit u delta).testBit i=true ↔ (i+u)%10+delta % 10<10 := by
  rw [withoutUnit,rotate_iff (tiled_bounds (by omega)) (by omega) il,tiled_bit (by omega) (by omega),decide_eq_true_eq]
  simp only [Nat.add_mod_mod]
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation

lemma minimum_lower {f : ℕ → ℤ} {v : ℤ} (n : ℕ) (h : ∀ i, i≤n → v≤f i) : v ≤ minValue f n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    have a:=ih (fun i il => h i (by omega)); have b:=h (n+1) le_rfl
    simpa only [minValue,le_min_iff] using And.intro a b

lemma minimum_le {f : ℕ → ℤ} {i : ℕ} (n : ℕ) (h : i≤n) : minValue f n≤f i := by
  induction n with
  | zero => have z : i=0 := by omega
            subst i; rfl
  | succ n ih =>
    by_cases b : i=n+1
    · exact (min_le_right _ _).trans_eq (congrArg f b.symm)
    · exact (min_le_left _ _).trans (ih (by omega))

def fastSlice (seen u delta : ℕ) (v : ℤ) : CostSlice :=
  let W:=withoutWrap u delta
  let T:=withoutUnit u delta
  let base:=(delta/10:ℕ)+(v:ℤ)
  if seen &&& (W &&& T) ≠ 0 then ⟨base,some base⟩
  else if seen &&& W ≠ 0 then ⟨base+1,some (base+1)⟩
  else if seen &&& T ≠ 0 then ⟨base+1,none⟩
  else ⟨base+2,none⟩

lemma suffix_cost {z delta : ℕ} (small : z<100) (step : delta≤100) :
    rowCost z delta=delta/10+(if z%10+delta % 10<10 then 0 else 1)+(if z+delta<100 then 0 else 1) := by
  unfold rowCost
  split_ifs <;> omega

theorem fast_minimum {r : ℕ → ℕ} {f : ℕ → ℤ} {M u delta : ℕ} {v : ℤ} (mp : 0 < M) (step : delta≤100)
    (suffix : ∀ i, i<M → r i<100)
    (lo : ∀ i, i<M → 9*((rowCost ((r i+u)%100) delta:ℤ)+v)≤f i)
    (hi : ∀ i, i<M → (r i+u)%100+delta<100 → f i=9*((rowCost ((r i+u)%100) delta:ℤ)+v)) :
    (fastSlice (visit r M) u delta v).Holds (minValue f (M-1)) := by
  let W (i : ℕ) : Prop := (r i+u)%100+delta<100
  let T (i : ℕ) : Prop := (r i+u)%10+delta % 10<10
  let K : ℤ := (delta/10:ℕ)+v
  have wr : visit r M &&& withoutWrap u delta≠0 ↔ ∃ i, i<M ∧ W i := by
    rw [intersection_hits]
    exact exists_congr (fun i => and_congr_right (fun il => wrap_bit (suffix i il)))
  have tr : visit r M &&& withoutUnit u delta≠0 ↔ ∃ i, i<M ∧ T i := by
    rw [intersection_hits]
    exact exists_congr (fun i => and_congr_right (fun il => unit_bit (suffix i il)))
  have both : visit r M &&& (withoutWrap u delta &&& withoutUnit u delta)≠0 ↔ ∃ i, i<M ∧ W i ∧ T i := by
    rw [intersection_hits]
    apply exists_congr
    intro i
    apply and_congr_right
    intro il
    rw [Nat.testBit_and,Bool.and_eq_true,wrap_bit (suffix i il),unit_bit (suffix i il)]
  have cost (i : ℕ) [Decidable (W i)] [Decidable (T i)] :
      (rowCost ((r i+u)%100) delta:ℤ)+v=K+(if T i then 0 else 1)+(if W i then 0 else 1) := by
    rw [suffix_cost (by omega) step]
    dsimp [K,W,T]
    have same : (r i+u)%100%10=(r i+u)%10 := by omega
    rw [same]
    split_ifs <;> omega
  classical
  dsimp only [fastSlice]
  split_ifs with a b c
  · obtain ⟨i,il,w,t⟩:=both.mp a
    have eq:=hi i il w
    rw [cost,if_pos w,if_pos t] at eq
    have ub:=minimum_le (f:=f) (M-1) (show i≤M-1 by omega)
    have lb : 9*K ≤ minValue f (M-1) := by
      apply minimum_lower
      intro j jl
      have val:=lo j (by omega); rw [cost] at val
      split_ifs at val <;> omega
    exact ⟨lb,by intro z eqz; change some K=some z at eqz; simp only [Option.some.injEq] at eqz; omega⟩
  · obtain ⟨i,il,w⟩:=wr.mp b
    have no := mt both.mpr a
    have t : ¬T i := fun x => no ⟨i,il,w,x⟩
    have eq:=hi i il w
    rw [cost,if_pos w,if_neg t] at eq
    have ub:=minimum_le (f:=f) (M-1) (show i≤M-1 by omega)
    have lb : 9*(K+1) ≤ minValue f (M-1) := by
      apply minimum_lower
      intro j jl
      have val:=lo j (by omega); rw [cost] at val
      have no' : ¬(W j ∧ T j) := fun x => no ⟨j,by omega,x⟩
      split_ifs at val <;> omega
    exact ⟨lb,by intro z eqz; change some (K+1)=some z at eqz; simp only [Option.some.injEq] at eqz; omega⟩
  · have nw:=mt wr.mpr b
    refine ⟨minimum_lower _ ?_,by intro z eq; contradiction⟩
    intro i il
    have w : ¬ W i := fun x => nw ⟨i,by omega,x⟩
    have val:=lo i (by omega); rw [cost,if_neg w] at val
    change 9*(K+1)≤f i
    split_ifs at val <;> omega
  · have nw:=mt wr.mpr b; have nt:=mt tr.mpr c
    refine ⟨minimum_lower _ ?_,by intro z eq; contradiction⟩
    intro i il
    have w : ¬ W i := fun x => nw ⟨i,by omega,x⟩
    have t : ¬ T i := fun x => nt ⟨i,by omega,x⟩
    have val:=lo i (by omega); rw [cost,if_neg w,if_neg t] at val
    change 9*(K+2)≤f i
    omega

end DecimalSeparation

end

section

namespace DecimalSeparation

def rayIndex (negative : Bool) (i : ℕ) : ℤ := if negative then negRow i else (i:ℤ)
def rayDigit (negative : Bool) (d i : ℕ) : ℕ :=
  if negative then (100-((i+1)*d)%100)%100 else i*d%100
def seenDigits (negative : Bool) (d M : ℕ) := visit (rayDigit negative d) M

lemma ray_exact (c : DigitCell) (s t i : ℕ) (negative : Bool) :
    rowLow c s t (rayIndex negative i)=(rayDigit negative c.tail i+sampleBlock c s t)%100 := by
  cases negative with
  | false =>
    simp only [rowLow,rayIndex,rayDigit,Bool.false_eq_true,if_false]
    have eq : (i:ℤ)*c.tail+sampleBlock c s t=((i*c.tail+sampleBlock c s t:ℕ):ℤ) := by push_cast; rfl
    rw [eq,Nat.mod_add_mod]
    omega
  | true =>
    simp only [rowLow,rayIndex,rayDigit,if_true,negRow]
    have eq : (-(i:ℤ)-1)*c.tail = -(((i+1)*c.tail:ℕ):ℤ) := by push_cast; ring
    rw [eq]
    have jm : (-(((i+1)*c.tail:ℕ):ℤ))%100=(((100-((i+1)*c.tail)%100)%100:ℕ):ℤ) := by omega
    rw [Int.add_emod,jm]
    omega

def leastSlice (negative : Bool) (seen : ℕ) (c : DigitCell) (s t : ℕ) : CostSlice :=
  fastSlice seen (sampleBlock c s t) (rowSpan c s t) (if negative then 0 else exponentChange c.tail t)

theorem ray_minimum {d Q q s t M : ℕ} (dp : 0<d) (scale : Q=s*q) (slot : s=1 ∨ s=10)
    (tl : 1≤t) (th : t≤5) (tq : t+1≤q) (qp : 0<q) (mp : 0 < M)
    (bound : rowSpan (digitCell d Q) s t≤100) (negative : Bool) :
    (leastSlice negative (seenDigits negative (d%100) M) (digitCell d Q) s t).Holds
      (minValue (fun i => actualRow d t q (rayIndex negative i)) (M-1)) := by
  let c:=digitCell d Q
  let v:=if negative then (0:ℤ) else exponentChange c.tail t
  have sign (i : ℕ) : (if rayIndex negative i<0 then 0 else exponentChange c.tail t)=v := by
    cases negative <;> simp [v,rayIndex,negRow,show ∀ x : ℕ, -(x:ℤ)-1<0 by intro x; omega]
  have row (i : ℕ) := model_bounds dp scale slot tl th tq qp (rayIndex negative i)
  change (fastSlice (visit (rayDigit negative c.tail) M) (sampleBlock c s t) (rowSpan c s t) v).Holds _
  apply fast_minimum mp bound
  · intro i _
    unfold rayDigit
    split_ifs <;> omega
  · intro i _
    have h:=(row i).1
    change 9*modelCost c s t (rayIndex negative i)≤_ at h
    unfold modelCost at h
    rwa [ray_exact,sign] at h
  · intro i _ cert
    have ex : modelExact c s t (rayIndex negative i)=true := by
      simpa [modelExact,ray_exact] using cert
    have h:=(row i).2 ex
    change _=9*modelCost c s t (rayIndex negative i) at h
    unfold modelCost at h
    rwa [ray_exact,sign] at h

end DecimalSeparation

end

section

namespace DecimalSeparation

structure Query where
  scale : ℕ
  t : ℕ
  measure : Measure
  threshold : ℤ
  deriving Repr

inductive ClassTree where
  | leaf (label : ℕ)
  | node (q : Query) (left right : ClassTree)
  deriving Repr

structure Rays where
  largePos : ℕ
  largeNeg : ℕ
  smallPos : ℕ
  smallNeg : ℕ
  deriving Repr

def buildRays (m d : ℕ) : Rays :=
  ⟨seenDigits false d (m/10),seenDigits true d (m/10),seenDigits false d m,seenDigits true d m⟩

def slices (r : Rays) (c : DigitCell) (q : Query) : CostSlice × CostSlice :=
  match q.measure with
  | .minimumGap =>
    let pos:=if q.scale=1 then r.largePos else r.smallPos
    let neg:=if q.scale=1 then r.largeNeg else r.smallNeg
    ⟨leastSlice false pos c q.scale q.t,leastSlice true neg c q.scale q.t⟩
  | .rows p n => ⟨rowSlice c q.scale q.t p,rowSlice c q.scale q.t n⟩

def goesLeft (a b : CostSlice) (threshold : ℤ) : Bool :=
  match b.high with
  | none => true
  | some y => decide (a.low-y≤threshold)

def goesRight (a b : CostSlice) (threshold : ℤ) : Bool :=
  match a.high with
  | none => true
  | some x => decide (threshold<x-b.low)

theorem possible_left {a b : CostSlice} {x y k : ℤ} (ax : a.Holds x) (by' : b.Holds y)
    (left : x-y≤9*k) : goesLeft a b k=true := by
  obtain ⟨al,_⟩:=ax; obtain ⟨_,bh⟩:=by'
  unfold goesLeft
  cases h:b.high with
  | none => rfl
  | some v => have hh:=bh v h; simp only [decide_eq_true_eq]; omega

theorem possible_right {a b : CostSlice} {x y k : ℤ} (ax : a.Holds x) (by' : b.Holds y)
    (right : 9*k<x-y) : goesRight a b k=true := by
  obtain ⟨_,ah⟩:=ax; obtain ⟨bl,_⟩:=by'
  unfold goesRight
  cases h:a.high with
  | none => rfl
  | some v => have hh:=ah v h; simp only [decide_eq_true_eq]; omega

def fits (r : Rays) (c : DigitCell) (need : Bool) : ClassTree → Bool
  | .leaf label => if label=0 then !need else c.tail.gcd 10==label
  | .node q left right =>
    let (a,b):=slices r c q
    (!goesLeft a b q.threshold || fits r c need left) &&
    (!goesRight a b q.threshold || fits r c need right)

structure Band where
  low : ℕ
  high : ℕ
  kind : ℕ
  tree : ClassTree
  deriving Repr

def sectorOffsets : List ℕ := [0,10,12,15,20,24,30,36,40,45,48,50]

def isUpper (g : Band) (sector tail : ℕ) : Bool :=
  decide (g.low ≤ sector) && (g.kind==0 || (g.kind==1)==(tail%10==1))

def checkTail (g : Band) (d : ℕ) : Bool :=
  if d%10=0 then true else
  let rays:=buildRays g.low d
  (List.range (g.high+1)).all fun sector =>
    if g.kind=1 ∧ sector<10 then true else
    sectorOffsets.all fun off => fits rays ⟨sector*60+off,d⟩ (isUpper g sector d) g.tree

def treeLabel (left : Query → Bool) : ClassTree → ℕ
  | .leaf label => label
  | .node q a b => if left q then treeLabel left a else treeLabel left b

def branchPossible (r : Rays) (c : DigitCell) (left : Query → Bool) (q : Query) : Prop :=
  let (a,b):=slices r c q
  if left q then goesLeft a b q.threshold=true else goesRight a b q.threshold=true

def ClassTree.All (P : Query → Prop) : ClassTree → Prop
  | .leaf _ => True
  | .node q a b => P q ∧ a.All P ∧ b.All P

theorem fits_label {r : Rays} {c : DigitCell} {need : Bool} (left : Query → Bool) (tree : ClassTree)
    (fit : fits r c need tree=true) (support : tree.All (branchPossible r c left)) :
    (treeLabel left tree=0 → need=false) ∧ (treeLabel left tree≠0 → c.tail.gcd 10=treeLabel left tree) := by
  induction tree with
  | leaf label =>
    change (if label=0 then !need else c.tail.gcd 10==label)=true at fit
    simp only [treeLabel]
    by_cases h : label=0 <;> simp_all
  | node q a b ia ib =>
    obtain ⟨v,sa,sb⟩:=support
    unfold branchPossible at v
    simp only [fits,Bool.and_eq_true] at fit
    cases h : left q
    · simp only [treeLabel,h,Bool.false_eq_true,if_false]
      apply ib _ sb
      have z:=fit.2
      simp_all
    · simp only [treeLabel,h,if_true]
      apply ia _ sa
      have z:=fit.1
      simp_all

end DecimalSeparation

end

section

namespace DecimalSeparation

def wordBase : ℕ := 2^128
def payloadBase : ℕ := 2^100

def words : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1,f => wordBase*words n (fun i => f (i+1))+f 0

def laneBit (x i : ℕ) := x.testBit (128*i+100)

lemma words_add (n : ℕ) (f g : ℕ → ℕ) :
    words n f+words n g=words n (fun i => f i+g i) := by
  induction n generalizing f g with
  | zero => simp [words]
  | succ n ih =>
    simp only [words]
    rw [←ih]
    ring

lemma words_mul (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    words n f*k=words n (fun i => f i*k) := by
  induction n generalizing f with
  | zero => simp [words]
  | succ n ih =>
    simp only [words]
    rw [←ih]
    ring

lemma words_const (n k : ℕ) : words n (fun _ => 1)*k=words n (fun _ => k) := by
  rw [words_mul]; simp

private lemma append_and {a b : ℕ} (al : a<wordBase) (bl : b<wordBase) (u v : ℕ) :
    (wordBase*u+a) &&& (wordBase*v+b)=wordBase*(u &&& v)+(a &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have small := (@Nat.and_le_left a b).trans_lt al
  simp only [wordBase] at al bl small ⊢
  simp only [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ al _,Nat.testBit_two_pow_mul_add _ bl _,
    Nat.testBit_two_pow_mul_add _ small _]
  split_ifs <;> simp [Nat.testBit_and]

lemma words_and (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i, i<n → f i<wordBase) (hg : ∀ i, i<n → g i<wordBase) :
    words n f &&& words n g=words n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [words]
  | succ n ih =>
    simp only [words]
    rw [append_and (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i il => hf _ (by omega)) (fun i il => hg _ (by omega))]

lemma words_lane (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, i<n → f i<wordBase) {i : ℕ} (il : i<n) :
    laneBit (words n f) i=(f i).testBit 100 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have sm:=hf 0 (by omega)
    unfold laneBit
    rw [words,wordBase,Nat.testBit_two_pow_mul_add _ sm _]
    cases i with
    | zero => simp [words]
    | succ i =>
      rw [if_neg (by omega),show 128*(i+1)+100-128=128*i+100 by omega]
      apply ih (fun i => f (i+1)) (fun i v => hf _ (by omega)) (by omega)

def packedHit (ones source mask : ℕ) :=
  ((source &&& (ones*(mask%payloadBase)))+ones*(payloadBase-1)) &&& (ones*payloadBase)

theorem hit_lane {n : ℕ} (f : ℕ → ℕ) (bound : ∀ i, i<n → f i<payloadBase) (mask i : ℕ) (il : i<n) :
    laneBit (packedHit (words n (fun _ => 1)) (words n f) mask) i=true ↔ f i &&& mask≠0 := by
  let pc:=payloadBase
  have p : pc=2^100 := rfl
  have pw : 2*pc<wordBase := by decide
  have bd (j : ℕ) (jl : j<n) : f j<wordBase := by have v:=bound j jl; change f j<pc at v; omega
  have ml : mask%pc<pc := Nat.mod_lt _ (by decide)
  let z (j : ℕ) := f j &&& (mask%pc)
  have zl (j : ℕ) (jl : j<n) : z j<pc := (@Nat.and_le_left _ _).trans_lt (bound j jl)
  have equivalent : z i=f i &&& mask := by
    have h:=@Nat.and_mod_two_pow (f i) mask 100
    have bl:=bound i il
    have vl:=(@Nat.and_le_left (f i) mask).trans_lt bl
    change f i<2^100 at bl
    change f i &&& mask<2^100 at vl
    rw [Nat.mod_eq_of_lt bl,Nat.mod_eq_of_lt vl] at h
    exact h.symm
  unfold packedHit
  rw [words_const,words_const,words_const,words_and n f _ bd (fun _ _ => by change mask%pc<wordBase; omega),words_add]
  change laneBit ((words n (fun j => z j+(pc-1))) &&& (words n (fun _ => pc))) i=true ↔ _
  rw [words_and _ _ _ (fun j jl => by have v:=zl j jl; omega) (fun _ _ => by omega)]
  rw [words_lane _ _ (fun j jl => (@Nat.and_le_left _ _).trans_lt (by have v:=zl j jl; omega)) il]
  rw [Nat.testBit_and,p,Nat.testBit_two_pow_self,Bool.and_true,←p,←equivalent]
  have zi:=zl i il
  by_cases zero : z i=0
  · rw [zero]; decide
  · have flag := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (n:=z i+(pc-1)) (i:=100)
    have lo : 2^100≤z i+(pc-1) := by change pc≤_; omega
    have hi : z i+(pc-1)<2^(100+1) := by rw [pow_succ,←p]; omega
    simp [flag lo hi,zero]

end DecimalSeparation

end

section

namespace DecimalSeparation

structure Evidence (α : Type) where
  both : α
  wrap : α
  unit : α

def bitSlice (k : ℤ) (a b c : Bool) : CostSlice :=
  if a then ⟨k,some k⟩ else if b then ⟨k+1,some (k+1)⟩ else if c then ⟨k+1,none⟩ else ⟨k+2,none⟩

def masksAt (u delta : ℕ) : Evidence ℕ :=
  let w:=withoutWrap u delta
  let t:=withoutUnit u delta
  ⟨w &&& t,w,t⟩

def bitsAt (source : ℕ) (m : Evidence ℕ) : Evidence Bool :=
  ⟨decide (source &&& m.both≠0),decide (source &&& m.wrap≠0),decide (source &&& m.unit≠0)⟩

lemma fast_as_bits (source u delta : ℕ) (dv : ℤ) :
    let b:=bitsAt source (masksAt u delta)
    fastSlice source u delta dv=bitSlice ((delta/10:ℕ)+dv) b.both b.wrap b.unit := by
  by_cases a : source &&& (withoutWrap u delta &&& withoutUnit u delta)=0 <;>
    by_cases b : source &&& withoutWrap u delta=0 <;> by_cases c : source &&& withoutUnit u delta=0 <;>
    simp [bitsAt,masksAt,fastSlice,bitSlice,a,b,c]

def gapBit (k : ℤ) (a b c d e : Bool) : Bool :=
  if k < -1 then !(d || e)
  else if k = -1 then !(d || e) || (!d && a)
  else if k=0 then !(d || e) || a || (!d && (a || b || c))
  else if k=1 then !d || (a || b || c)
  else true

lemma gap_left (k x p n : ℤ) (a b c d e f : Bool) :
    goesLeft (bitSlice (x+p) a b c) (bitSlice (x+n) d e f) k=gapBit (k-p+n) a b c d e := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [goesLeft,bitSlice,gapBit] <;> (try split_ifs) <;> (try simp_all) <;> omega

lemma gap_right (k x p n : ℤ) (a b c d e f : Bool) :
    goesRight (bitSlice (x+p) a b c) (bitSlice (x+n) d e f) k=gapBit (p-n-k-1) d e f a b := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [goesRight,bitSlice,gapBit] <;> (try split_ifs) <;> (try simp_all) <;> omega

def packedEvidence (ones source : ℕ) (m : Evidence ℕ) : Evidence ℕ :=
  ⟨packedHit ones source m.both,packedHit ones source m.wrap,packedHit ones source m.unit⟩

def fullLanes (ones : ℕ) := ones*payloadBase

lemma full_lane (n i : ℕ) (il : i<n) : laneBit (fullLanes (words n (fun _ => 1))) i=true := by
  unfold fullLanes
  rw [words_const,words_lane _ _ (fun _ _ => by decide) il]
  exact Nat.testBit_two_pow_self

def wordGap (head : ℕ) (k : ℤ) (p n : Evidence ℕ) : ℕ :=
  let miss:=head ^^^ (n.both ||| n.wrap)
  let notD:=head ^^^ n.both
  let anyP:=p.both ||| p.wrap ||| p.unit
  if k < -1 then miss
  else if k = -1 then miss ||| (notD &&& p.both)
  else if k=0 then miss ||| p.both ||| (notD &&& anyP)
  else if k=1 then notD ||| anyP
  else head

theorem gap_lane (head i : ℕ) (on : laneBit head i=true) (k : ℤ) (p n : Evidence ℕ) :
    laneBit (wordGap head k p n) i=
    gapBit k (laneBit p.both i) (laneBit p.wrap i) (laneBit p.unit i) (laneBit n.both i) (laneBit n.wrap i) := by
  unfold wordGap gapBit
  dsimp only
  unfold laneBit at *
  split_ifs <;> simp [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,on]

lemma evidence_bit {N : ℕ} (f : ℕ → ℕ) (bound : ∀ i, i<N → f i<payloadBase) (m : Evidence ℕ) (i : ℕ) (il : i<N) :
    let packed:=packedEvidence (words N (fun _ => 1)) (words N f) m
    let bits:=bitsAt (f i) m
    laneBit packed.both i=bits.both ∧ laneBit packed.wrap i=bits.wrap ∧ laneBit packed.unit i=bits.unit := by
  have each (x : ℕ) : laneBit (packedHit (words N (fun _ => 1)) (words N f) x) i=decide (f i &&& x≠0) := by
    apply Bool.eq_iff_iff.mpr
    simpa using hit_lane f bound x i il
  exact ⟨each _,each _,each _⟩

end DecimalSeparation

end

section

namespace DecimalSeparation

def tailCount (family : ℕ) := match family with
  | 0 => 10 | 1 => 30 | 2 => 40 | 3 => 8 | _ => 2

def familyTail (family i : ℕ) := match family with
  | 0 => 10*i+1
  | 1 => 10*(i/3)+(if i%3=0 then 3 else if i%3=1 then 7 else 9)
  | 2 => 10*(i/4)+2*(i%4+1)
  | 3 => 10*(i+(if 2 ≤ i then 1 else 0)+(if 6 ≤ i then 1 else 0))+5
  | _ => 25+50*i

theorem family_agrees {g i t : ℕ} (gl : g<5) (il : i<tailCount g) (tl : 1≤t) (th : t≤5) :
    let x:=familyTail g i
    let y:=familyTail g 0
    x.gcd 10=y.gcd 10 ∧ (x%10=1 ↔ y%10=1) ∧ exponentChange x t=exponentChange y t := by
  have tab : ∀ k : Fin 5, ∀ j : Fin 40, j.val<tailCount k.val → ∀ v : Fin 6, 1≤v.val →
      let x:=familyTail k.val j.val
      let y:=familyTail k.val 0
      x.gcd 10=y.gcd 10 ∧ (x%10=1 ↔ y%10=1) ∧ exponentChange x v.val=exponentChange y v.val := by decide +kernel
  have lim : tailCount g≤40 := by interval_cases g <;> decide
  exact tab ⟨g,gl⟩ ⟨i,by omega⟩ il ⟨t,by omega⟩ tl

theorem all_families {d : ℕ} (bound : d<100) (nz : d%10≠0) :
    ∃ g i, g<5 ∧ i<tailCount g ∧ familyTail g i=d := by
  have tab : ∀ d : Fin 100, d.val%10≠0 → ∃ g : Fin 5, ∃ i : Fin 40, i.val<tailCount g.val ∧ familyTail g.val i.val=d.val := by decide +kernel
  obtain ⟨g,i,il,e⟩:=tab ⟨d,bound⟩ nz
  exact ⟨g.val,i.val,g.isLt,il,e⟩

lemma seen_limit (negative : Bool) (d m : ℕ) : seenDigits negative d m<payloadBase := by
  apply Nat.lt_pow_two_of_testBit
  intro i ih
  cases h : (seenDigits negative d m).testBit i
  · rfl
  · obtain ⟨j,_,eq⟩:=(visit_iff _ _ _).mp h
    unfold rayDigit at eq
    split_ifs at eq <;> omega

def packedRays (m g : ℕ) : Rays :=
  let pack (negative : Bool) (M : ℕ) := words (tailCount g) (fun i => seenDigits negative (familyTail g i) M)
  ⟨pack false (m/10),pack true (m/10),pack false m,pack true m⟩

def packedMinimum (head ones p n u delta : ℕ) (v threshold : ℤ) (right : Bool) :=
  let masks:=masksAt u delta
  let P:=packedEvidence ones p masks
  let N:=packedEvidence ones n masks
  if right then wordGap head (v-threshold-1) N P else wordGap head (threshold-v) P N

lemma packed_minimum_lane {N : ℕ} (f g : ℕ → ℕ) (hf : ∀ i, i<N → f i<payloadBase)
    (hg : ∀ i, i<N → g i<payloadBase) (u delta i : ℕ) (il : i<N) (v threshold : ℤ) (right : Bool) :
    let ones:=words N (fun _ => 1)
    let a:=fastSlice (f i) u delta v
    let b:=fastSlice (g i) u delta 0
    laneBit (packedMinimum (fullLanes ones) ones (words N f) (words N g) u delta v threshold right) i=
      if right then goesRight a b threshold else goesLeft a b threshold := by
  dsimp only
  have all:=full_lane N i il
  obtain ⟨p1,p2,p3⟩:=evidence_bit f hf (masksAt u delta) i il
  obtain ⟨n1,n2,n3⟩:=evidence_bit g hg (masksAt u delta) i il
  cases right <;> simp only [packedMinimum,if_true,Bool.false_eq_true,if_false,gap_lane _ _ all,
    p1,p2,p3,n1,n2,n3,fast_as_bits]
  · rw [gap_left,add_zero]
  · rw [gap_right,sub_zero]

def bitField (n : ℕ) (test : ℕ → Bool) := words n (fun i => if test i then payloadBase else 0)

lemma bitfield_lane {n i : ℕ} (p : ℕ → Bool) (il : i<n) : laneBit (bitField n p) i=p i := by
  rw [bitField,words_lane _ _ (fun j _ => by split_ifs <;> decide) il]
  cases h:p i <;> decide

def packedBranch (r : Rays) (ones family code : ℕ) (query : Query) (right : Bool) :=
  let c:DigitCell:=⟨code,familyTail family 0⟩
  match query.measure with
  | .minimumGap =>
    let pos:=if query.scale=1 then r.largePos else r.smallPos
    let neg:=if query.scale=1 then r.largeNeg else r.smallNeg
    packedMinimum (fullLanes ones) ones pos neg (sampleBlock c query.scale query.t) (rowSpan c query.scale query.t)
      (exponentChange c.tail query.t) query.threshold right
  | .rows p n =>
    bitField (tailCount family) fun i =>
      let d:DigitCell:=⟨code,familyTail family i⟩
      let a:=rowSlice d query.scale query.t p
      let b:=rowSlice d query.scale query.t n
      if right then goesRight a b query.threshold else goesLeft a b query.threshold

lemma branch_lane {m g i : ℕ} (gl : g<5) (il : i<tailCount g) (code : ℕ) (query : Query)
    (tl : 1≤query.t) (th : query.t≤5) (right : Bool) :
    let ones:=words (tailCount g) (fun _ => 1)
    let d:=familyTail g i
    let (a,b):=slices (buildRays m d) ⟨code,d⟩ query
    laneBit (packedBranch (packedRays m g) ones g code query right) i=
      if right then goesRight a b query.threshold else goesLeft a b query.threshold := by
  have ex:=(family_agrees gl il tl th).2.2
  cases query with
  | mk s t feature k =>
    cases feature with
    | rows p n =>
      dsimp only [packedBranch,slices]
      exact bitfield_lane _ il
    | minimumGap =>
      let d:=familyTail g i
      have aux (M : ℕ) :=
        packed_minimum_lane (fun j => seenDigits false (familyTail g j) M) (fun j => seenDigits true (familyTail g j) M)
          (fun j _ => seen_limit ..) (fun j _ => seen_limit ..)
          (sampleBlock ⟨code,d⟩ s t) (rowSpan ⟨code,d⟩ s t) i il (exponentChange d t) k right
      dsimp only at ex
      dsimp only [packedBranch,packedRays,slices,buildRays,leastSlice]
      by_cases one : s=1
      · simp only [one,if_true] at aux ⊢
        rw [←ex]
        exact aux (m/10)
      · simp only [one,if_false] at aux ⊢
        rw [←ex]
        exact aux m

end DecimalSeparation

end

section

namespace DecimalSeparation

def sectorOffset (n : ℕ) :=
  if n<10 then 0 else if n<12 then 10 else if n<15 then 12 else if n<20 then 15
  else if n<24 then 20 else if n<30 then 24 else if n<36 then 30 else if n<40 then 36
  else if n<45 then 40 else if n<48 then 45 else if n<50 then 48 else 50

def normalCell (c : DigitCell) : DigitCell := ⟨c.code/60*60+sectorOffset (c.code%60),c.tail⟩

lemma sectorOffset_mem (u : ℕ) : sectorOffset u ∈ sectorOffsets := by
  unfold sectorOffset
  split_ifs <;> decide

lemma normalized_block (c : DigitCell) {s t : ℕ} (slot : s=1 ∨ s=10) (tl : 1≤t) (th : t≤6) :
    sampleBlock (normalCell c) s t=sampleBlock c s t := by
  let q:=60/t
  have qt : q*t=60 ∧ 0<q := by
    dsimp [q]; interval_cases t <;> decide
  have table : ∀ i : Fin 60, ∀ j : Fin 7, 1≤j.val → sectorOffset i.val/(60/j.val)=i.val/(60/j.val) := by decide +kernel
  have off:=table ⟨c.code%60,by omega⟩ ⟨t,by omega⟩ tl
  change sectorOffset (c.code%60)/q=(c.code%60)/q at off
  have ar : ((normalCell c).code)/q=c.code/q := by
    have v : c.code/60*60=(c.code/60*t)*q := by rw [mul_assoc,mul_comm t q,qt.1]
    have rep : c.code=c.code/60*60+c.code%60 := (Nat.div_add_mod' _ _).symm
    change (c.code/60*60+sectorOffset (c.code%60))/q=c.code/q
    conv_rhs => rw [rep]
    rw [v,mul_comm (c.code/60*t) q,Nat.mul_add_div qt.2,Nat.mul_add_div qt.2,off]
  unfold sampleBlock
  rcases slot with rfl|rfl
  · have div : 600/(1*t)=q*10 := by dsimp [q]; interval_cases t <;> decide
    rw [div,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,ar]
  · have div : 600/(10*t)=q := by dsimp [q]; interval_cases t <;> decide
    rwa [div]

theorem checked_cell {g : Band} (verified : ∀ tail : ℕ, tail<100 → checkTail g tail=true)
    (c : DigitCell) (small : c.tail<100) (nz : c.tail%10≠0) (upper : c.code/60≤g.high)
    (needed : ¬(g.kind=1 ∧ c.code/60<10)) :
    fits (buildRays g.low c.tail) (normalCell c) (isUpper g (c.code/60) c.tail) g.tree=true := by
  have scan:=verified c.tail small
  simp only [checkTail,if_neg nz,List.all_eq_true] at scan
  have row:=scan (c.code/60) (List.mem_range.mpr (by omega))
  simp only [if_neg needed,List.all_eq_true] at row
  exact row (sectorOffset (c.code%60)) (sectorOffset_mem _)

end DecimalSeparation

end

section

namespace DecimalSeparation

def slotCount (m s : ℕ) := if s=1 then m/10 else m
def Query.Valid (q : Query) (m : ℕ) : Prop :=
  (q.scale=1 ∨ q.scale=10) ∧ 1≤q.t ∧ q.t≤5 ∧ q.measure.Within (slotCount m q.scale)

lemma normalized_slices (r : Rays) (c : DigitCell) (q : Query) {m : ℕ} (ok : q.Valid m) :
    slices r (normalCell c) q=slices r c q := by
  obtain ⟨slot,tl,th,_⟩:=ok
  have u:=normalized_block c slot tl (by omega : q.t≤6)
  have w:=normalized_block c slot (t:=q.t+1) (by omega) (by omega)
  have same : (normalCell c).tail=c.tail := rfl
  have low (j : ℤ) : rowLow (normalCell c) q.scale q.t j=rowLow c q.scale q.t j := by
    unfold rowLow; rw [same,u]
  have span : rowSpan (normalCell c) q.scale q.t=rowSpan c q.scale q.t := by
    unfold rowSpan; rw [u,w]
  have eq (j : ℤ) : modelExact (normalCell c) q.scale q.t j=modelExact c q.scale q.t j := by
    unfold modelExact; rw [low,span]
  have cost (j : ℤ) : modelCost (normalCell c) q.scale q.t j=modelCost c q.scale q.t j := by
    unfold modelCost; rw [low,span,same]
  have row (j : ℤ) : rowSlice (normalCell c) q.scale q.t j=rowSlice c q.scale q.t j := by
    unfold rowSlice; rw [eq,cost]
  cases h : q.measure <;> simp only [slices,h,row,leastSlice,u,span,same]

private lemma span_limit {d Q q s t : ℕ} (dp : 0<d) (scale : Q=s*q) (slot : s=1 ∨ s=10)
    (tl : 1≤t) (th : t≤5) (qp : 0<q) (size : d<100*q) : rowSpan (digitCell d Q) s t≤100 := by
  have u:=sample_rows dp scale slot ⟨tl,by omega⟩
  have w:=sample_rows dp scale slot (t:=t+1) ⟨by omega,by omega⟩
  change prefixCode d Q/(600/(s*(t+1)))-prefixCode d Q/(600/(s*t))≤100
  rw [←u,←w]
  have pos:=Nat.mul_pos tl dp
  have e : (t+1)*d-1=(t*d-1)+d := by rw [Nat.add_mul,one_mul]; omega
  unfold col
  rw [e,Nat.add_div qp]
  have dl : d/q<100 := (Nat.div_lt_iff_lt_mul qp).mpr size
  split_ifs <;> omega

theorem local_branch {d Q q m : ℕ} (dp : 0<d) (query : Query) (valid : query.Valid m)
    (scale : Q=query.scale*q) (mlo : 10 ≤ m) (ql : 6≤q) (size : d<100*q) :
    let c:=digitCell d Q
    let v:=scalar query.measure (slotCount m query.scale) (actualRow d query.t q)
    let (a,b):=slices (buildRays m c.tail) (normalCell c) query
    if v≤9*query.threshold then goesLeft a b query.threshold=true else goesRight a b query.threshold=true := by
  dsimp only
  rw [normalized_slices _ _ _ valid]
  obtain ⟨slot,tl,th,_⟩:=valid
  have mp : 0 < slotCount m query.scale := by unfold slotCount; split_ifs <;> omega
  have qp : 0<q := by omega
  have tq : query.t+1≤q := by omega
  have bound:=span_limit dp scale slot tl th qp size
  have ray (neg : Bool) := ray_minimum dp scale slot tl th tq qp mp bound neg
  have direct (j : ℤ) := slice_truth dp scale slot tl th tq qp j
  cases query with
  | mk s t test k =>
    cases test with
    | rows p n =>
      change (if actualRow d t q p-actualRow d t q n≤9*k then goesLeft (rowSlice (digitCell d Q) s t p) (rowSlice (digitCell d Q) s t n) k=true else goesRight (rowSlice (digitCell d Q) s t p) (rowSlice (digitCell d Q) s t n) k=true)
      by_cases cond : actualRow d t q p-actualRow d t q n≤9*k
      · simp only [if_pos cond]
        exact possible_left (direct p) (direct n) cond
      · simp only [if_neg cond]
        exact possible_right (direct p) (direct n) (lt_of_not_ge cond)
    | minimumGap =>
      have P:=ray false
      have N:=ray true
      simp only [rayIndex,Bool.false_eq_true,if_false,if_true] at P N
      simp only [slices,scalar,buildRays]
      change _ at P N
      by_cases one : s=1
      · simp only [one,if_true,slotCount] at P N ⊢
        split_ifs with cond
        · exact possible_left P N cond
        · exact possible_right P N (by omega)
      · simp only [one,if_false,slotCount] at P N ⊢
        split_ifs with cond
        · exact possible_left P N cond
        · exact possible_right P N (by omega)

end DecimalSeparation

end

section

namespace DecimalSeparation

def runWords (r : Rays) (ones family code : ℕ) (need : Bool) : ClassTree → ℕ → Bool
  | .leaf label, live =>
      (if label=0 then !need else (familyTail family 0).gcd 10==label) || live==0
  | .node q a b, live =>
      live==0 ||
        (runWords r ones family code need a (live &&& packedBranch r ones family code q false) &&
         runWords r ones family code need b (live &&& packedBranch r ones family code q true))

private lemma lane_live {w i : ℕ} (on : laneBit w i=true) : w≠0 := by intro z; simp [z,laneBit] at on

theorem packed_fits {m family i : ℕ} (gl : family<5) (il : i<tailCount family) (code : ℕ)
    (need : Bool) (tree : ClassTree) (ok : tree.All (fun q => q.Valid m)) (live : ℕ) (on : laneBit live i=true)
    (pass : runWords (packedRays m family) (words (tailCount family) (fun _ => 1)) family code need tree live=true) :
    fits (buildRays m (familyTail family i)) ⟨code,familyTail family i⟩ need tree=true := by
  let N:=tailCount family
  let ones:=words N (fun _ => 1)
  let rays:=packedRays m family
  have same:=(family_agrees (t:=1) gl il (by decide) (by decide)).1
  induction tree generalizing live with
  | leaf label =>
    have ne:=lane_live on
    simpa [runWords,ne,fits,same] using pass
  | node q a b ia ib =>
    have ne:=lane_live on
    have tests:=ok.1
    have can (right : Bool) := branch_lane (m:=m) gl il code q tests.2.1 tests.2.2.1 right
    let result:=slices (buildRays m (familyTail family i)) ⟨code,familyTail family i⟩ q
    have lh : laneBit (packedBranch rays ones family code q false) i=goesLeft result.1 result.2 q.threshold := by
      simpa only [Bool.false_eq_true,if_false] using can false
    have rh : laneBit (packedBranch rays ones family code q true) i=goesRight result.1 result.2 q.threshold := by
      simpa only [if_true] using can true
    have step (mask : ℕ) (h : laneBit mask i=true) : laneBit (live &&& mask) i=true := by
      unfold laneBit at *; simp [Nat.testBit_and,on,h]
    have branches : runWords rays ones family code need a (live &&& packedBranch rays ones family code q false)=true ∧
        runWords rays ones family code need b (live &&& packedBranch rays ones family code q true)=true := by
      simpa [runWords,ne,rays,ones,N] using pass
    change ((!goesLeft result.1 result.2 q.threshold || _) && (!goesRight result.1 result.2 q.threshold || _))=true
    rw [Bool.and_eq_true]
    constructor
    · cases l:goesLeft result.1 result.2 q.threshold
      · simp
      · simpa using ia ok.2.1 _ (step _ (lh.trans l)) branches.1
    · cases h:goesRight result.1 result.2 q.threshold
      · simp
      · simpa using ib ok.2.2 _ (step _ (rh.trans h)) branches.2

def checkFamily (g : Band) (family : ℕ) : Bool :=
  let ones:=words (tailCount family) (fun _ => 1)
  let r:=packedRays g.low family
  (List.range (g.high+1)).all fun sector =>
    if g.kind=1 ∧ sector<10 then true else
    sectorOffsets.all fun off =>
      runWords r ones family (sector*60+off) (isUpper g sector (familyTail family 0)) g.tree (fullLanes ones)

theorem family_tail_check (g : Band) (valid : g.tree.All (fun q => q.Valid g.low))
    (passed : ∀ family, family<5 → checkFamily g family=true) (d : ℕ) (dl : d<100) :
    checkTail g d=true := by
  by_cases z : d%10=0
  · simp [checkTail,z]
  obtain ⟨f,i,fl,il,eq⟩:=all_families dl z
  have same:=(family_agrees (t:=1) fl il (by decide) (by decide)).2.1
  have run:=passed f fl
  simp only [checkFamily,List.all_eq_true] at run
  simp only [checkTail,if_neg z,List.all_eq_true]
  intro sector mem
  have row:=run sector mem
  by_cases dropSector : g.kind=1 ∧ sector<10
  · simp [dropSector]
  simp only [if_neg dropSector,List.all_eq_true] at row ⊢
  intro off good
  have proof:=packed_fits fl il _ _ _ valid _ (full_lane _ _ il) (row off good)
  have flag : isUpper g sector (familyTail f i)=isUpper g sector (familyTail f 0) := by
    unfold isUpper
    have h : (familyTail f i%10==1)=(familyTail f 0%10==1) := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using same)
    rw [h]
  rw [←flag] at proof
  simpa only [eq] using proof


def coords : ClassTree → List ℕ
  | .leaf _ => []
  | .node q a b => 600/(q.scale*q.t) :: 600/(q.scale*(q.t+1)) :: (coords a ++ coords b)

def sameSlot (ds : List ℕ) (x y : ℕ) : Bool := ds.all fun d => x/d == y/d

theorem branch_same {x y : ℕ} (q : Query)
    (h₁ : x/(600/(q.scale*q.t)) = y/(600/(q.scale*q.t)))
    (h₂ : x/(600/(q.scale*(q.t+1))) = y/(600/(q.scale*(q.t+1))))
    (r : Rays) (ones f : ℕ) (right : Bool) :
    packedBranch r ones f x q right = packedBranch r ones f y q right := by
  cases q with
  | mk scale t measure bound =>
    cases measure <;> simp_all [packedBranch,rowSlice,modelCost,modelExact,rowLow,rowSpan,sampleBlock]

theorem same_run (r : Rays) (ones f x y : ℕ) (need : Bool) (tree : ClassTree)
    (h : ∀ d ∈ coords tree, x/d = y/d) (live : ℕ) :
    runWords r ones f x need tree live = runWords r ones f y need tree live := by
  induction tree generalizing live with
  | leaf l => rfl
  | node q a b ia ib =>
    have eq := branch_same q (h _ (by simp [coords])) (h _ (by simp [coords])) r ones f
    simp only [runWords, eq]
    rw [ia (fun d hd => h d (by simp [coords,hd])),ib (fun d hd => h d (by simp [coords,hd]))]

/-- Consecutive inputs with identical tested quotients have the same verdict. -/
def allSlots {α : Type} (same : α → α → Bool) (valid : α → Bool) : Option α → List α → Bool
  | _, [] => true
  | last, x::xs =>
    ((last.any (same x)) || valid x) && allSlots same valid (some x) xs

theorem allSlots_sound {α : Type} (same : α → α → Bool) (valid : α → Bool)
    (rel : ∀ x y, same x y = true → valid x = valid y) (last : Option α) (xs : List α)
    (prior : ∀ x ∈ last, valid x = true) (pass : allSlots same valid last xs = true) :
    ∀ x ∈ xs, valid x = true := by
  induction xs generalizing last with
  | nil => simp
  | cons x xs ih =>
    simp only [allSlots,Bool.and_eq_true,Bool.or_eq_true] at pass
    obtain ⟨hx,ht⟩ := pass
    have good : valid x = true := by
      rcases hx with hx | hx
      · cases last with
        | none => simp at hx
        | some l =>
          have eq : same x l = true := by simpa using hx
          rw [rel x l eq];exact prior l rfl
      · exact hx
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact good
    · exact ih (some x) (by simpa using good) ht _ hz

def gridCells (g : Band) (family : ℕ) : List (Bool × ℕ) :=
  (List.range (g.high+1)).flatMap fun sector =>
    if g.kind=1 ∧ sector<10 then [] else
      sectorOffsets.map fun off => (isUpper g sector (familyTail family 0),sector*60+off)

def cellCheck (g : Band) (family ones : ℕ) (r : Rays) (ds : List ℕ) : Bool :=
  allSlots (fun a b => a.1 == b.1 && sameSlot ds a.2 b.2)
    (fun v => runWords r ones family v.2 v.1 g.tree (fullLanes ones)) none (gridCells g family)

theorem grid_sound (g : Band) (family : ℕ) (ds : List ℕ)
    (complete : ∀ d ∈ coords g.tree, d ∈ ds)
    (pass : cellCheck g family (words (tailCount family) (fun _ => 1)) (packedRays g.low family) ds = true) :
    checkFamily g family = true := by
  let ones := words (tailCount family) fun _ => 1
  let r := packedRays g.low family
  let valid (v : Bool × ℕ) := runWords r ones family v.2 v.1 g.tree (fullLanes ones)
  let same (a b : Bool × ℕ) := a.1 == b.1 && sameSlot ds a.2 b.2
  have rel (x y) (h : same x y = true) : valid x = valid y := by
    simp only [same,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨he,hs⟩ := h
    have he' : x.1 = y.1 := he
    dsimp [valid];rw [he']
    apply same_run
    intro d hd
    exact beq_iff_eq.mp ((List.all_eq_true.mp hs) d (complete d hd))
  have ok := allSlots_sound same valid rel none (gridCells g family) (by simp) pass
  simp only [checkFamily,List.all_eq_true]
  intro sector hs
  split <;> rename_i h
  · rfl
  apply List.all_eq_true.mpr
  intro off ho
  apply ok (isUpper g sector (familyTail family 0),sector*60+off)
  apply List.mem_flatMap.mpr
  refine ⟨sector,hs,?_⟩
  simp only [if_neg h,List.mem_map]
  exact ⟨off,ho,rfl⟩

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

private lemma all_map {P R : Query → Prop} (tree : ClassTree) (ok : tree.All P) (imp : ∀ q, P q → R q) : tree.All R := by
  induction tree with
  | leaf _ => trivial
  | node q a b ia ib => exact ⟨imp q ok.1,ia ok.2.1,ib ok.2.2⟩

def scalePower (k s : ℕ) := if s=1 then k+1 else k

theorem band_implies_gcd {a b k : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) (kl : 3≤k)
    (start : 10^(k+1)≤b) (stop : b<10*10^(k+1))
    (g : Band) (lo : 10 ≤ g.low) (ll : g.low ≤ b/10^k) (ub : b/10^k≤g.high)
    (kind : g.kind=0 ∨ (g.kind=1 ∧ b%10=1 ∧ 10^(k+1)≤a) ∨ (g.kind=2 ∧ b%10≠1))
    (good : g.tree.All (fun x => x.Valid g.low)) (verified : ∀ i, i<100 → checkTail g i=true) :
    a.gcd 10=b.gcd 10 := by
  let q:=10^k
  let Q:=10^(k+1)
  change g.low≤b/q at ll
  change b/q≤g.high at ub
  have rep : Q=10*q := by simp [Q,q,pow_succ,mul_comm]
  have div : 1000∣q := by
    change 10^3∣10^k
    exact pow_dvd_pow 10 kl
  have divQ : 1000∣Q := div.trans (by rw [rep]; exact dvd_mul_left _ _)
  have qp : 0<q := by dsimp [q]; positivity
  have qbig : 1000≤q := Nat.le_of_dvd qp div
  have qten : 10∣q := (show 10∣1000 by decide).trans div
  have strict (d : ℕ) (nz : d%10≠0) : (d/q)*q<d := by
    have z : d%q≠0 := fun v => nz (Nat.mod_eq_zero_of_dvd (qten.trans (Nat.dvd_of_mod_eq_zero v)))
    have s:=Nat.div_add_mod' d q; omega
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have code (d : ℕ) (nz : d%10≠0) : (digitCell d Q).code/60=d/q := by
    have f:=sample_code (d:=d) (q:=q) (t:=1) (s:=10) (h:=60) (by omega) (by decide) (by decide) (by decide) rep (by decide)
    simp only [col,one_mul] at f
    change prefixCode d Q/60=d/q
    rw [←f]
    have bnd:=strict d nz
    have dv:=Nat.div_add_mod' d q
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.sub_le _ _))
    apply (Nat.le_div_iff_mul_le qp).mpr; omega
  have lowSpace : g.low*q<b := (Nat.mul_le_mul_right q ll).trans_lt (strict b bn)
  have full := stop
  change b<10*Q at full
  have setup (v : Query) (valid : v.Valid g.low) :
      let p:=10^(scalePower k v.scale)
      Q=v.scale*p ∧ 1000∣p ∧ 6≤p ∧ b<100*p ∧ 0<slotCount g.low v.scale ∧ slotCount g.low v.scale*p<b := by
    obtain ⟨slot,_,_,_⟩:=valid
    rcases slot with h|h
    · simp only [h,scalePower,if_true,one_mul,slotCount]
      change Q=Q ∧ 1000∣Q ∧ 6≤Q ∧ b<100*Q ∧ 0<g.low/10 ∧ g.low/10*Q<b
      have prod : g.low/10*Q=(g.low/10*10)*q := by rw [rep]; ring
      have l:=Nat.div_mul_le_self g.low 10
      exact ⟨rfl,divQ,by omega,by omega,by omega,by rw [prod]; exact (Nat.mul_le_mul_right q l).trans_lt lowSpace⟩
    · simp only [h,scalePower,show ¬(10:ℕ)=1 by decide,if_false,slotCount]
      change Q=10*q ∧ 1000∣q ∧ 6≤q ∧ b<100*q ∧ 0<g.low ∧ g.low*q<b
      exact ⟨rep,div,by omega,by omega,by omega,lowSpace⟩
  let observed (d : ℕ) (v : Query) := scalar v.measure (slotCount g.low v.scale) (actualRow d v.t (10^(scalePower k v.scale)))
  let left (v : Query) := decide (observed b v≤9*v.threshold)
  have aligned (v : Query) (ok : v.Valid g.low) : observed a v=observed b v := by
    obtain ⟨_,dvd,_,_,mp,space⟩:=setup v ok
    obtain ⟨C,eq⟩:=window_values an bn profile dvd ok.2.1 ok.2.2.1 mp space
    exact same_scalar mp eq v.measure ok.2.2.2
  have support (d : ℕ) (dp : 0<d) (ds : d≤b) (eq : ∀ v, v.Valid g.low → observed d v=observed b v) :
      g.tree.All (branchPossible (buildRays g.low (d%100)) (normalCell (digitCell d Q)) left) := by
    apply all_map _ good
    intro v valid
    obtain ⟨sc,_,ql,cap,_,_⟩:=setup v valid
    have loc:=local_branch dp v valid sc lo ql (ds.trans_lt cap)
    dsimp only at loc
    unfold branchPossible
    simp only [left,decide_eq_true_eq,←eq v valid]
    exact loc
  have supportA:=support a ap ab.le aligned
  have supportB:=support b bp le_rfl (fun _ _ => rfl)
  have ac:=code a an
  have bc:=code b bn
  have upperA : (digitCell a Q).code/60≤g.high := ac.le.trans ((Nat.div_le_div_right ab.le).trans ub)
  have sideA : ¬(g.kind=1 ∧ (digitCell a Q).code/60<10) := by
    have base : g.kind=1 → Q≤a := by rcases kind with e|e|e <;> dsimp [Q] <;> omega
    rw [ac]; rintro ⟨kind1,small⟩
    have lb : 10*q≤a := rep ▸ (base kind1)
    have divl:=(Nat.le_div_iff_mul_le qp).mpr lb; omega
  have sideB : ¬(g.kind=1 ∧ (digitCell b Q).code/60<10) := by rw [bc]; omega
  have fit (d : ℕ) (nz : d%10≠0) (ub : (digitCell d Q).code/60≤g.high) (sd : ¬(g.kind=1 ∧ (digitCell d Q).code/60<10)) :=
    checked_cell verified (digitCell d Q) (by change d%100<100; omega) (by change d%100%10≠0; omega) ub sd
  have va:=fits_label left _ (fit a an upperA sideA) supportA
  have vb:=fits_label left _ (fit b bn (bc.le.trans ub) sideB) supportB
  have flag : isUpper g ((digitCell b Q).code/60) (digitCell b Q).tail=true := by
    rw [bc]
    have rem : (digitCell b Q).tail%10=b%10 := by change b%100%10=b%10; omega
    unfold isUpper
    rcases kind with e|⟨e,o,_⟩|⟨e,o⟩
    · simp [e,ll]
    · simp [e,ll,rem,o]
    · simp [e,ll,rem,o]
  have ne : treeLabel left g.tree≠0 := by intro bad; have h:=vb.1 bad; rw [flag] at h; contradiction
  have eq:= (va.2 ne).trans (vb.2 ne).symm
  have core (d : ℕ) : (normalCell (digitCell d Q)).tail.gcd 10=d.gcd 10 := by
    change (d%100).gcd 10=d.gcd 10
    rw [Nat.gcd_comm (d%100) 10,Nat.gcd_comm d 10,Nat.gcd_rec 10 (d%100),Nat.gcd_rec 10 d]
    rw [show d%100%10=d%10 by omega]
  simpa only [core] using eq

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

private def shortDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, d => d%10+shortDigits k (d/10)

private lemma shortDigits_eq {k d : ℕ} (small : d<10^k) : shortDigits k d=digitSum d := by
  induction k generalizing d with
  | zero => have h : d=0 := by simpa using small
            subst d; rfl
  | succ k ih =>
    rw [shortDigits,ds_split d,add_comm,ih]
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
    simpa [pow_succ] using small

private def decimalKey (ns : List ℕ) (f : ℕ → ℕ) := ns.foldl (fun acc n => 100*acc+f n) 0

private lemma decimalFold {f g : ℕ → ℕ} (ns : List ℕ) (acc : ℕ) (eq : ∀ n ∈ ns, f n=g n) :
    ns.foldl (fun a n => 100*a+f n) acc=ns.foldl (fun a n => 100*a+g n) acc := by
  induction ns generalizing acc with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons,eq x (List.mem_cons_self ..)]
    exact ih _ (fun n hn => eq n (List.mem_cons_of_mem _ hn))

private def decodeSmall (p n sw salts values key : ℕ) : ℕ :=
  let salt:=(salts >>> (sw*(key%p))) % 2^sw
  (values >>> (3*((key/p+salt)%n))) % 8


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def multipliers152 : List ℕ := [47, 29, 17, 6, 13, 7, 5, 9]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def knownClass152 (f : ℕ → ℕ) := decodeSmall 47 512 2
  0x40200910010000004000021
  0x91000008440000001280000000000000080088000002000028400000000400080080240001200000402001000002200000012000000010000002002241000089000200000028000000200000001000000088200000000400a8040900020000008000800100000904000102800008d008000400140000028000012080a0000046a200010089200011a8014001014000000208800201044a000088201010001400002008000000040000012200200442000000405a00000400000000468000050
  (decimalKey multipliers152 f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart152_0 : ∀ i : Fin 100, let x:=0+i.val
    x%10≠0 → knownClass152 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart152_100 : ∀ i : Fin 52, let x:=100+i.val
    x%10≠0 → knownClass152 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma chart152 {x : ℕ} (xl : x<152) (xn : x%10≠0) :
    knownClass152 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by
  let v:=x/100
  have lim : v<2 := by dsimp [v]; omega
  have get (s : ℕ) (sv : v=s) : x=100*s+x%100 := by dsimp [v] at sv; omega
  by_cases z : v=0
  · have eq:=get 0 z
    have r : x%100<100 := by omega
    have h:=chart152_0 ⟨x%100,r⟩
    change (0+x%100)%10≠0 → _ at h
    have e : 0+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=1
  · have eq:=get 1 z
    have r : x%100<52 := by omega
    have h:=chart152_100 ⟨x%100,r⟩
    change (100+x%100)%10≠0 → _ at h
    have e : 100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma band152 {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0) (lo : 47<b) (hi : b<152)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) : a.gcd 10=b.gcd 10 := by
  rw [←chart152 (ab.trans hi) an,←chart152 hi bn]
  have eq : ∀ n ∈ multipliers152, shortDigits 8 (n*a)=shortDigits 8 (n*b) := by
    intro n nm
    have bound : n≤47 := by simpa [multipliers152] using (show ∀ k ∈ multipliers152, k≤47 by decide) n nm
    have sz (x : ℕ) (xl : x<152) : n*x<10^8 := by
      have v:=Nat.mul_le_mul bound (show x≤151 by omega)
      omega
    rw [shortDigits_eq (sz a (ab.trans hi)),shortDigits_eq (sz b hi)]
    exact profile n (by omega)
  unfold knownClass152 decimalKey
  congr 1
  exact decimalFold _ _ eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def multipliers308 : List ℕ := [61, 41, 37, 49, 31, 151, 79, 29]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def knownClass308 (f : ℕ → ℕ) := decodeSmall 97 1024 2
  0x14800020400121400000000c00400c4000004400104
  0x40068200000280000000080000002a0001034220040009000000000000034000800000000000009000200101044000500000120000008004020041020000000a088002402000081210000000000000200012000008001410012081080001000000000080040482001000000200000000052200a00000001000000005010001050140000080a4021000001200054000000000020200040004d140400240240005410000008080200000000002a0020000000100000048101000000000128028040808200840aa28400000008000040000000091005455142000002010000000400000000048001040000028400000000049201442089028000001040050040040080040001015200011000010040040200080000000001090088000008000000000200000040211080080040000029080080001000200200010000000082140000212a80400050480b4a20104004000015008000042908024041008000001100204140800000000048000000220200a008000200280208040040000400012000
  (decimalKey multipliers308 f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart308_0 : ∀ i : Fin 100, let x:=0+i.val
    x%10≠0 → knownClass308 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart308_100 : ∀ i : Fin 100, let x:=100+i.val
    x%10≠0 → knownClass308 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart308_200 : ∀ i : Fin 100, let x:=200+i.val
    x%10≠0 → knownClass308 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart308_300 : ∀ i : Fin 8, let x:=300+i.val
    x%10≠0 → knownClass308 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma chart308 {x : ℕ} (xl : x<308) (xn : x%10≠0) :
    knownClass308 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by
  let v:=x/100
  have lim : v<4 := by dsimp [v]; omega
  have get (s : ℕ) (sv : v=s) : x=100*s+x%100 := by dsimp [v] at sv; omega
  by_cases z : v=0
  · have eq:=get 0 z
    have r : x%100<100 := by omega
    have h:=chart308_0 ⟨x%100,r⟩
    change (0+x%100)%10≠0 → _ at h
    have e : 0+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=1
  · have eq:=get 1 z
    have r : x%100<100 := by omega
    have h:=chart308_100 ⟨x%100,r⟩
    change (100+x%100)%10≠0 → _ at h
    have e : 100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=2
  · have eq:=get 2 z
    have r : x%100<100 := by omega
    have h:=chart308_200 ⟨x%100,r⟩
    change (200+x%100)%10≠0 → _ at h
    have e : 200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=3
  · have eq:=get 3 z
    have r : x%100<8 := by omega
    have h:=chart308_300 ⟨x%100,r⟩
    change (300+x%100)%10≠0 → _ at h
    have e : 300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma band308 {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0) (lo : 151<b) (hi : b<308)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) : a.gcd 10=b.gcd 10 := by
  rw [←chart308 (ab.trans hi) an,←chart308 hi bn]
  have eq : ∀ n ∈ multipliers308, shortDigits 8 (n*a)=shortDigits 8 (n*b) := by
    intro n nm
    have bound : n≤151 := by simpa [multipliers308] using (show ∀ k ∈ multipliers308, k≤151 by decide) n nm
    have sz (x : ℕ) (xl : x<308) : n*x<10^8 := by
      have v:=Nat.mul_le_mul bound (show x≤307 by omega)
      omega
    rw [shortDigits_eq (sz a (ab.trans hi)),shortDigits_eq (sz b hi)]
    exact profile n (by omega)
  unfold knownClass308 decimalKey
  congr 1
  exact decimalFold _ _ eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def multipliers1007 : List ℕ := [101, 109, 137, 307, 19, 127, 43, 79, 251, 199, 204, 209]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def knownClass1007 (f : ℕ → ℕ) := decodeSmall 311 2048 3
  0x100000000014400000808444022000200402010c00002002084460100490482084010402010682480002000000020000400404020000082400000180002080880010400010000000012400000000000080002004100410010400120404410000c3091011200209040018000140240010200800000
  0x8000041144200000008801140200100000000240840006800140840014940108054000214120228820100041045008814004000000200040801004001122d000081008000a8aa8a08000a08840900041148d211489280a00000002001a9100a000040040040280000088a0100200044008826840014820900004242800000044200000044a045080410052a4140204a04200009200025004008a21120200001040800844020a40008044002a21000048a00008800220040000800820000021000001040800a20d400400080002012288a002104020910120000800420800410510ad2020a80800812020a8010469280008001080000042080a1000020020824008140100a00a202002a9500000024200a001488069001210008201041080a0800100000900545000100100aa08140000201440448010042008200569090000240200a810000000800010024002100000080284014004a8005040200080151a5204500020204208120a040001010005341010000008289488040240008a1528000040200a0080000400002800114000aa0002052504000122010010a800200a010000a00210001002052200048002a01200000a800500000500a8480011140002400228208405000282440001428008088210a8100808941042854009200205145220000000100105104100008800000a010000000240090011080140400008209400200090001140489000400011a29080400010409008242000210202a11400a400084504aa001a08081150480008440000001208000008a0040001046900008144800220a04a000442202a882004000050000080800901501404100114000a8480a08285048082000400081010040005280400400052440a00a40280a8aa080000a900000800a08014a000048401a01a8008020041000008120100000004000844104000102800028200200020000004004040000000840044220041015500001005004220101200108001200945008d01524100d01001248a069211000050010082349241000010050000082008280240480452b400020000aa200011082
  (decimalKey multipliers1007 f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_0 : ∀ i : Fin 100, let x:=0+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_100 : ∀ i : Fin 100, let x:=100+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_200 : ∀ i : Fin 100, let x:=200+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_300 : ∀ i : Fin 100, let x:=300+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_400 : ∀ i : Fin 100, let x:=400+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_500 : ∀ i : Fin 100, let x:=500+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_600 : ∀ i : Fin 100, let x:=600+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_700 : ∀ i : Fin 100, let x:=700+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_800 : ∀ i : Fin 100, let x:=800+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_900 : ∀ i : Fin 100, let x:=900+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart1007_1000 : ∀ i : Fin 7, let x:=1000+i.val
    x%10≠0 → knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma chart1007 {x : ℕ} (xl : x<1007) (xn : x%10≠0) :
    knownClass1007 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by
  let v:=x/100
  have lim : v<11 := by dsimp [v]; omega
  have get (s : ℕ) (sv : v=s) : x=100*s+x%100 := by dsimp [v] at sv; omega
  by_cases z : v=0
  · have eq:=get 0 z
    have r : x%100<100 := by omega
    have h:=chart1007_0 ⟨x%100,r⟩
    change (0+x%100)%10≠0 → _ at h
    have e : 0+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=1
  · have eq:=get 1 z
    have r : x%100<100 := by omega
    have h:=chart1007_100 ⟨x%100,r⟩
    change (100+x%100)%10≠0 → _ at h
    have e : 100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=2
  · have eq:=get 2 z
    have r : x%100<100 := by omega
    have h:=chart1007_200 ⟨x%100,r⟩
    change (200+x%100)%10≠0 → _ at h
    have e : 200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=3
  · have eq:=get 3 z
    have r : x%100<100 := by omega
    have h:=chart1007_300 ⟨x%100,r⟩
    change (300+x%100)%10≠0 → _ at h
    have e : 300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=4
  · have eq:=get 4 z
    have r : x%100<100 := by omega
    have h:=chart1007_400 ⟨x%100,r⟩
    change (400+x%100)%10≠0 → _ at h
    have e : 400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=5
  · have eq:=get 5 z
    have r : x%100<100 := by omega
    have h:=chart1007_500 ⟨x%100,r⟩
    change (500+x%100)%10≠0 → _ at h
    have e : 500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=6
  · have eq:=get 6 z
    have r : x%100<100 := by omega
    have h:=chart1007_600 ⟨x%100,r⟩
    change (600+x%100)%10≠0 → _ at h
    have e : 600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=7
  · have eq:=get 7 z
    have r : x%100<100 := by omega
    have h:=chart1007_700 ⟨x%100,r⟩
    change (700+x%100)%10≠0 → _ at h
    have e : 700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=8
  · have eq:=get 8 z
    have r : x%100<100 := by omega
    have h:=chart1007_800 ⟨x%100,r⟩
    change (800+x%100)%10≠0 → _ at h
    have e : 800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=9
  · have eq:=get 9 z
    have r : x%100<100 := by omega
    have h:=chart1007_900 ⟨x%100,r⟩
    change (900+x%100)%10≠0 → _ at h
    have e : 900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=10
  · have eq:=get 10 z
    have r : x%100<7 := by omega
    have h:=chart1007_1000 ⟨x%100,r⟩
    change (1000+x%100)%10≠0 → _ at h
    have e : 1000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma band1007 {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0) (lo : 307<b) (hi : b<1007)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) : a.gcd 10=b.gcd 10 := by
  rw [←chart1007 (ab.trans hi) an,←chart1007 hi bn]
  have eq : ∀ n ∈ multipliers1007, shortDigits 8 (n*a)=shortDigits 8 (n*b) := by
    intro n nm
    have bound : n≤307 := by simpa [multipliers1007] using (show ∀ k ∈ multipliers1007, k≤307 by decide) n nm
    have sz (x : ℕ) (xl : x<1007) : n*x<10^8 := by
      have v:=Nat.mul_le_mul bound (show x≤1006 by omega)
      omega
    rw [shortDigits_eq (sz a (ab.trans hi)),shortDigits_eq (sz b hi)]
    exact profile n (by omega)
  unfold knownClass1007 decimalKey
  congr 1
  exact decimalFold _ _ eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def multipliers10000 : List ℕ := [991, 907, 809, 501, 773, 137, 499, 211, 123, 29, 17, 73, 6, 5, 1006, 1003]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private def knownClass10000 (f : ℕ → ℕ) := decodeSmall 3019 32768 3
  0x800004100004220000024800a00000004040000100002a00000004104020000100000144024001000005000000040120021000004020040000000000000104020000820000028004000800000828000a0000000000000000000010080802004400000000004010400480010490000400402010000000400090002020000020480002080400000080003000004000000000080010012010180090800880080002180000080000080010404020c00582000000400410080000012400100080010000002c04080002400000000000090000000410800000800002402000800000002000000c8002200000040000000000000001001000001000400040050008001000001001000201001000000000200000040000008240000000000000048208e000000002400400000000010000000102810086002002080000010000000002400000880000010090014014010810c00600400010410000080004020800022000002410000000000000000000090492000000010082016000000000000080004000000000000480000000002082400000c020000024000100000000220000000000000900800800040000004100100100800000004000000000000120204020100000000000104004000004004004040000040000004105800000104000800021200900004004020100808101000900004100000000840000000024000000020200004800000200000104000800000000801020041800040800060008804004340004100004840000100800820000160000000000000820100000001004000000080100004004008804000960008000020828820024020100000140000000144004001060000024000004008000008000000900800040000000100120a0000402000010000000000010000000080010000104010006800400100000000410000002000000000000080c100100800800000005000100000000004900100004905104004000004000000000004300820300040000004020005000000820000000100800100000860000804000004000140000004108824000000020000020804000000064800100000001000000000000040000000820200000000000060104000000800000000000000000021020000100000000040000000800000000020024a0c0000000000000080008000008000001008208400200001040000001008040c800000000404002000000402080480800000002000000000080000020100000000400120080000002000400002000012000400000402000500400114000080000000090000002090010000810020082002000000012400000000000180802010000000080006010000080000002080000800000000000400000100000000000400480000002400110000000090408000480000000010002000010002084400000000000c02000102002400000086000080010000002086000400400090000090080000c10002090000000000000000000080000cc00808120000000000824300100020000000104000824000000000004020024810a089040040000081000010000002000048000008048
  0x200800100240a00040000024100008800220001000004000000040040008020a44000000000800835020800200204040000201000100200a000000088452140000000000000202042210200402090400a28540140000000000002a100000400000294002850800521480000400000280000801402000020680000100002800a8011010400000000a00240008a00000200142440040000342011408000008001000000008000010000202000000000290008010000000000028000092400000200040010010402000410002a80008040040080040000000a0000100200020108200000000000000800115000000000001100000048034100d00000228040844000100000800201000040028008100500001100000500800200008200800000000001008809120008528001100000000005104800022800001000000034004144000a01000000100001120000104800502800000248000008100041044808001004844044101021002a00100524004100000a000008080202282000000a1028000020200029000000008201000200200800004000541000214234900000800044154001008045000d00028008020000005525000041000904000000800040140000001028000000000015000a00000020820000214000000800008001000842d08000035000000000000222840800000000000a000002000000040000405040000000000200240200001041089480040a11002000010140045000000000000010000402001002000010a29028000000001000000000040000a0000000000000001021120034001202800040000000008840014004a00000200000000100100000a4004000400020012010000002000000000900080002000150804000080800084000020400800a8280000001401200001000002080001001000040000448001a8040000000000000040000204020008000004100000000000020000548004a01020020009000801008000040054004014000101004844000000000000041040020800820000000000000220015000002820208d40100000000000200240021008000000000500800200001020104000208000000000101020000001000000001000040808000800254801000200000000a200a000080004050000004000400102100000010804a8a0200000200201108800040044000220100104008028001000800140000000000800004004801040008209008002a20000000000200000000000040000000000000004824208105014804500040000000000000200100108040140000500208008000000549028020228020001204108040000000004800000a400140002200000000088210002140080000000000a05400028010000028011400085200001001011480000000008410002040000148200210080000000000012208080415010440040088480001a50000080000009001448402a49a01000a8800002808049000a00005000024040200500008000140000a00800808825001000100500020221001008800001000208000048020000020000814000020104a010a40400000028208000280011a0048000000800020020504200000000000000000000000200045220100a0000000002110280a800800004000001001020800200001000000014a00500204800200040008a00809104020200020120000000000000004a400200000008200402440200002000400440000000041000010000200440a1048201000800000000004200040000008201020004800002a00000000000108d08000000020000000000000000002a4000000800400000110010400100800000900280890000000022000010800000080402080500aa00000004000800040214d05000000240100108200040040004820000220120008024020240000008800208240000008000800a0001422010a800000000000208000044020022800000000000001000840000000040840000134041000000220240a00800a00041220020840006908100004500100000a01014100000000001214200020000200008509000000a440000040a0000020004008014000041008055140105141100000000014001020a00500200216a200001a08040000000010011088002000010002002400411000000001009400001000400000081011080029200050080000000080040085000011000042011a0004040000000000840000149008800a00144020001000000000000148800004028000008040240200000008048a00000a00004100000208000001204000020200a00041001104000208000000800100000101208001000200020000200200040800020d140210400200000200040000040001000200200001001410000040208000290000041000488280200028000a90400000048002001028082008012000208400008080140140008200001408080001008440002a084aa040000000080040000048202000008000008200009000410000400000b4120100020000840008800008800800008000a000280081a0000100101228114044100001040948a20040000000000020000d28014220014000000200000d00d14015140844101000001100844200800002a00000000208140800001000000005000100000004254020008100000000000004000000800820a40220001229200004a211000a5000514120000020000000800000804100100020204000004000000000000804540000020000100500000000040000501000000034000a48a00040a40800005028120020000008a000000040a80440010400000140201088000000400210340008000202140000000a01000000005010a0044900d200000002028000a0000100000000000040508da0000200000000025000200000100800000008000000000841206800044014000000000900000000840000001000020500200000004014040001040a000010448002008010a0a00000000001000000200100208021001000000000000100100000000000054000000d088000000000002040408008200410000005000400010281002010000400000080000202008280000000040088028000000a00028000a00002002a00010080000088040000010400080001408002200002010000201000240001200a800010000000100802000804850014a800a00008000200000120000800800000a00000021000800800000020000000000000800204005100008a000000010000080480080080012080000400010001000080400001a00000040048401028000040000468208008080202a00a5000020000000500008000041228020140000a01000800020000000040100240040120001000200100100040000900900000004000044000840008100d00000508000548a048000010000041000000055008000040092000010008280000040250000088000000000080208005008000000000200040000280005045000040000000002000a00080080080000000010011008400002000002000a00000000002200408080040410080002000000000082000000a0200200001004004200000004200008000001001000234004000200120100001000004000808000000020000000800800001000109120040a00d08048208a00040000000008000004005000200000808120040000001000000205100045000000004500024000115000800000100800000000204504824000020100020000008505200100a2000000000404010090120004080820690400020a8000009092000340a0000214005044000800800006a009000008000000000000200000000215240080400340009000a000080000020000004102402020020100900400150000002000100100000010080900082a8400012400a0000800000000500504000000000a400012240000005008000481000140480400008a00000008000010000428000041400200012000080001000008468000000400401090000005010040002008001080088210040000400210002000080241000a0009140200004020801000040005509000004000000000000000000000000000002800001120004008004800009000000000100024000100141048000004100008a24000900006a00000000000000100204040005000008000800820100000000000104100035100000800008000048008020000002a40000000000020000d00000000000000000002a000000200080000228200010080405000010012000000000000088080400200000001000002010000050040008028000008010240010400048010290080400011000008400000000000000201400448000202005000040488200000000010008408002008408008a00002008080005010200085010000010440080a1100004201000200000000020000044004008200040800002800114108800800004148000800000d015350291000000000200000000080080000440000400412040000008000008a08008000000010002000000000008400140202200000000401448008080008008088000040008010080000001080000010440002000080041002410080008a08009000080010010001050000088002080080000008051080000002240000000468001200400140140490000088080001000000200002055000000040000008050411202a00080000041002000000000400281000200000040002000148000000280450000000000a00a01000000010410080140140000541040000008000000000000000001200000088000288000001a10080090210a8900000000040100200200500000100800000000002da00008000000001008000000040008041011008002090400000000001400280002000140000400000081000000000001000000001a05240040080400040001000010200400045008000a08005400051400a8200014100000000040000900004008000005000100000000140000014040100000000000008100128000008824000000128001000004000100000041001120000248808000000040000a140002000000088000002001000001410a0108040101208004000800000044000000000000100001128a00040a21001000008044000200004008000021000800014a24100808020000000020000020008d410001001480000288000000040008a00000000000005040000210040400000000000480140000440400000201a0040008029220040a40005115109020040020021044028008800000200000208000200200000200200000000208200020100001000004804040000001040000004a0011510281450000400000800684800000004003412800000410a8000001400000000000028002002088400002000000028000010040089048028280200400a40a000820000000001422002a8412200200001010000000000028000410a02200040200000208010400010002000000008000a0202a010005045005008440010000000050000000000009040009000000a00000011080000000000001000282000000000000000002000028000010000a05000008069040008a28000000008001000000400012005040010000208012a0000014001000020000840a142010000080000001001200000080000200081000400008150040200008000010000010010400000010000280000002340000012080000011a11010280000010000010000410008210000010540005200068002000081000052008000010000000080000148200011000005000088001000010000081000080142002080028280000005450008000008150540000440000a00015000a0d44004001005500a440040002290000000200005000400090201029081400000000205002000002000000400000002000001000008080080000040010002342040408485008000040140008140082200000442280000000010000a09000000140000a00008b4000000000800024801000000100128900029040d40008100000000020001000040000001200140140004820a04208000000014000000008100a20044000040140a002001000052140001009001a00028080200a09001000040000000200080200400010000000000000401000000040028010440000000000a80000148028000045010008000068010000000000080400008540000a8221000000a00005041114004008008800008000000500000020000009000034020100000000000008020001005100000004004840000000840000800502808000000000000000208006808aa4000020004a001000000000200080008000080069000a00200001000000000000400a4001100504000000a002a00040080000001010001080001010410000200400200068001201000000045440400200000240000000000000200002001080a02208a0800020000005014000005040800040000004008d409010a8800000200000020000000020029000a40000800040000008a20200022804244000000000040100001004100002a00020000000101040000000040000840500225200000a0520000a90800000080010880082020000820004280800000400000000020100114400000100022000420000080014000120000001404000000000000000000004002890000000a901220a400200000005400081001200010000228000000200000040200000400400000000002440008008008000200000540000000008288000400000000000001088010000000000a00401000040002400402000000000200402489010000000211000002001010000400000000000001a08a000800080804052800a9200000280050055000201210040490001000008000208201000001001040208000000a1000044808d08201224d000000000200400a0501020200220220008a00a402000290202402002002200010480200080400288400000000001a1000000906800000a000002241081295008450200000000140080228401a08000240002010005400000001001090085a00000008010000001008000000000000008000000010000408000001480000000402a2808824000800000040000041001014800934000024808900500520000001140040000004014000008100000501000800200121109124000000000d000005000000040200010089008000088200250005040068240000140440000001008000080000000000000480001000028050080000280001000001000008000010012a8001500a000000000000000000408050002000005000200a00000040140040080400040400000000002040400080005000200000000009010008001401400400410000340009440a0000041140800000000000001120108020105100000004000108028040000000004100000204009000000000040a080a00441040010000000000088001000080000045000000008000011040010000a550000000880000120800012000800094a8000010042001041200000001400140040002001080a000000000000400802400105480000010500000280104002013510281402404000500000004090000004090080000000404080680000024880800002000404010100004820120000000000000011490014000410000000080280110a904820000828100100800020004004200a080005410050000000089008000000000000000000002000402a00210000010200008002280040000010010002000082405000050008080000008400052a4100000000100201100800200001001000d090000000000010000080000a00001000000000005000000040002000001000442400008400008401200080000000040402048000202010000a0000044501221000509001000000008a20000040200209000000800000000200840001100008220002800140220034000001000800001020000900000854221000000040800128000000a20044841000004220800005020000000800008854000048014004008028801100100220008000100508a01000100000820008840005000004000000000000a000002011042402289201200200000000000410001050000011091200440000000000081268000440410a01000041400000000402008015042000090000400080081008210000088000000008000000000080401400000a8000020100004a400000008a0000200a00000200200000204800800000014a048005000000001280200000050000000040008a82200a0a001001002a40200040000092000000a5014020000220802801120901040000000204004121100004900501000005100a28040001140220000140900040d200010400000a0800200240500800100000000000000000000020108000005009000001200820001000000040a0100020a840200000004000020000200040000000000805000008129000000000024000000008048100000200840000002a000051080000010202340000451080000208009080000080288000010008000a10000000005010201000050042440000040048200001000411000540040000045000008000a40002008000000085412281400048000000028241400400000008000092040200000a0024000000000000045000000201040a001000000082002010011400010200010008005000040000000000000002a01080408088000040000080000000000480a00a10a00000080000000000080080040029a81000000a4000800000000000000000000045501000000000208800100000000000000000001040801000208d20d04002800002800200000040000208040004000005000000040020028800004a002008010001002000000001001a5000040020000800001100808008a410000a00000000000000408449000208005000000000400028001012000002008000408a28002400080040000012000291400000080048002440080428005011240000a00011400200001000040010000011400000a10400429000002000012408008000028008400a80a8000004000240008002a000000002000441400000000000440000001402a00000000208440000000200001000408028028080200200080000442a0000240000040000004201200000820015100001154008548000102a28020040000900142800048000000525504008900001100000201008509144000042804108500000000000001000a00000000040020000000020244000014000224a002200200000010002200200289000040a00268048200040150040000200008000040000000080008a4100000001100000044240000040000200800000000000000804002828008000001108200001008100000100d005a6801200200000000004000020100000100009015000000000008001000000000001200020225504100034000000d00008044000048008a00000001000500100005001000000020145020002849041140000040000000a400010002001480000029041000040002a08008a010010480000081404000000100800810a8080285001005a0501040000000100004000000115120100000046a00808000008800100a15100040840024146940204044000000000804120800008800000024148205001200000004002800d001028000280200208480240040048200000200140410080001040011080040210000200000201040000002042549000008000040200040040001000000480400280a00209082000401040a02208000050000041400aa800000020000000000000008000840000801100000140100040000040200a000000048009000005000028080000200000000a0100514000020044001000000000001000200044000000200848a04000000020134a1400020404804280a9140008048200200000010241008148080200400000015200000028082240080008a8520020009220000800804a202050202148000082400080a004000280282000000a800800000000000000208220021100100000200200008000000008200001040a00028100000220000104000101000801220100004944001020000800102d01220200900501000000001040200008004044000020008800001100000022801000820201048220800008841004924041100040500800800000d0005402400002000000000800080000a8a00200041a00428008015001000000002000000001402a0200000000820020020000100004000040020200000040000200000020840828a001011a40000000280001080228001088550011280a0002a000005000010000028168008008288042040408000480000068440400240a4200000100820000008000001004004208001000800000a000012040000008001000040000040280000000040048a0a04100808220820220000a448068081010a00010008002008000000441410000010a0800000000000008000041208054000a05040200000041001020020000000042840000040021000020000841000100209008140001020120000124000002a2290a8401408045240005050008002000040240000000000000000001000000248000a90002140008480000000a00000440080008000002280010440000202000080041010089000029010010028200008001000000a0001000000000020000204804a001a0000004200000200000840208820100000008000000008004a00000000500000000000009008000004008000040000000100001000120800000a000440005000011000280000080000000000400280200401002080408001002040200080408000a0000008040000040000000104000021501108a20000000040000004006800d00000100040000a001a0140a00020028000005000004000020002800804a000000050000000001000000000001a00000000088000000000000000140000000001082400002000000080000042000200050040080400000000000480040000002008010082a08080002211000000000400008011008000000010000400481041088408200080001200000008000288001010200a02088000005008001010000008480011000080028400200002045002008080080140210441000000088000000050010012400000048000242200040005000148a55410000440001a10010140202000008000a00002000005a40080011001410400000400a0828000a000350088280042a0005101000000004208000000020a401040a4000a40940206808001000000d00a20009008000028202800204000208000014008800000020000000000800200020208520000028014000040a000012400000000000000015080000212000000000001000200001000000000050011010a0204000240100000000008d00000800a000010011000000000005408000002002000000400080001000140155400000048200009011002200002028008200a01200000142400001005442288000000000a0000000201000004a40100000008014000500008041000040000024000000120040520000048000900204520000048040000000000008040006800500800000a008200000000448202200000080001028000000008000040000000000010010080000082000012200002000200000000000000001010140002485000001080240290040142410a4001100000100001048040008200144a00008000000800040208844000040241100000029004a450200280010240a0800801000a06802a041000050000000088001000200000010010040000002368428040080200002200410001001088000045000140000400040a0000000224000200000000a000000028a01440005040028005a000090810000005400000020000012004100000520080100000012a900205001100a00008000048001208924000000500040040d44000000020800000124000000220800a051010002089000010000000000200000000200040000000000400000088440011a0000201108021202800024101000500120004040000000200000500000144000000000048a000000000000080000000000a0000000808100000200000000000202800500a00100800000d00a210040010009002000010000210000000202028002000208010081040008001080a01080005050002280011000050000041000080200000000000010000000408200000052012012000a0044200224004d049002000042001080000000000000008409080a0100240234000000144000800000808a005000200010080002010011050402002080200000000000000010a1000201100000a000001209000a0040000101004008008000005240006840004020000140000000000200800a09008801108104000000024000040002801020800100000021100240000800000800020000040000020954020048204009000001000201000000008a00101041004840001120100a011141400200080008a51001010a0022a000008001005000082008080040010150402080000240000008008000000040008000000200400201042200000001000040000002202080000000a4100008000108144102a00aa00000009000000000001001400002000340410000010000000000052a0001040020000024000001000000008040100100000000001200000900200800208000008008000000000040004000100020044004a04004000208a400080000400010011000000002008140040481a80010410040010200408000000208442400340000001a4008000000008008020000100800d00000000000800000100000008028a010200011000000350010200000012008040082000010048000202202000001200008000200200040008200000002048080000211000080412010040000000040011011000000005400200000000201200201440000009000002041000288040200440000080040050000001a0008008009000002800001015040000001004001100014100000002a20001100000808800000000000020009001000220000000000109000040a20040000000001041020a0052000800010880000800000400000800020400100150010080081480000014500280000400012020000004400080500000400004022004100002800010850a8000000a0000820800208000006a04200004014228040800548140000a000000010001080000202010000080a0021000002800a0000002000000000004404010a8010000208089000068000000000000200a082012000aa000350140000001090001000090002010010400002045400090210000200091000200a8800025001000000040524048108000048800000200000854000000000000100000a010008000000400450400000002000001051002001210000011000010a0200120009000a00120040200020028240840014208000000800000200020d008168002000400050080400009210080000011002480448000480000080088a4000024208840000004054000000200000000d04841000000001049024004a000000028000000000000000450010011081000040401041011402002402005480000028040000000000208080200000400008042000402240000200082050051a4005008a400008010005402249000340282051000340201400080000000400080002001400441200000000010202000005200000202001002000040a00000010401000a88400400200008001000428091000001040240000005010400000400000001080000000000a000280000400820000a8000000400200400280200000000042000080008011200200080000000002401228140002200040a0000000029000004009004000000800828004000100240000240000021000804000200800000040804000000108008144020041025000000214000000000000000008000020000000100000014020100220000001000100000100040100000120100000000800108000000000000001000008000100029000000001108125540000120000240008042900d080010000002140000a0100a400002008008000000201000000040000200000040000a80010028080069002002000010002001200000010002280402000040008000095550001000080002045a00011000150202005001000400040000280010000088080010000008002000000200080080008000029201000000028001000010148440008000a0000814000000004202914204004000000014214008000100000040000000200008000200100001140020100104000800901200000000000020020020200020000000008000000000014002800220000a2000000100004004a80000400000010110520010a800000800008000000000041101005120000200000128008140001500022800800008000008800100a000080a000000020000000800a904200000000000009100100004000540000000200245240100000800005028040054040008000008000d00008100800000040040000800004001000015104000004000000020800809000008d48804000200520141044001200244020000020009008008100000820000000000000204000008200020000808a400008a08200228000000400001028000012a0000004000100a489200a00010402a40000010000048002002000a0000100000222840000000a20200800020000000020000a20225500000000040005200500020040000200040041020029100040000008040008d080080008400001000a4000002800000000000004000a000080000010000000280010002041400400000050008000000000440400000008a00000485400200000088208000400140048040000000080040000000000000005008a0000014000200000008005000208000a140091000000010140001001228040410a0000000014200800040200008840020000101000000000108121008000020040900000200014004009000004000040000029100104000034000001200240200000808008028004815000020100000040000206808000000201020000040100000000000800200220200200009001020100d05000000004800100004040000908000021100000000000000002a08008000800000000500100040034000020001004028020000000104001004a09200004000000a00000004009009000020000008841008000004248000000800028001104000101200004000240a0002000014100100084000000400004420400a804008000044000000008004200500001000204108920005000000208020034004000004024200040000200025000000000000035001000020a000000001440005000001000040000240011000000200040000000080001000008000a00008010000200540001000080001140000400215008002002200a0005124008020105040000000a20000000044500021000800100000000000000000801100040200040800020200540200000000014020200000000a040a0008009000148000200040040848000028000000aa4020800000000208000000040100100140220004000000004020108500020000001000000000020028005104000001008000001000208a000000402011008080000080000002008005240400201000145040008000000010a0000801000040000004000016940820000042800114000820000a480010010000080080000402010200290a8801104800001040008002840001100000240500008005200000021228100004000000000004901100001101100000000040000020500044d000080200000051a10288242040080000141000a00000008008400401002008080000000002008001000012000140010001000001000000000000000000000210000080002050400340408000a0800008808800540840040008200004000140000000a00000000000000001000044100020a000001002a00000000201400050082200000000402000240000450400201000001029001040008010010000085210000a00048000000208000080048400001002a12000000040400002080000000010029000080011002a48140000a0000000100040000029000908805241000001000502800008540000000201200800008004800004a54000148844020020000200a00000102d01000000844000100000200008000008000000000200001000800040042940500500d44000500026820800006800000100000001001020008000808005044040800020a00000000000008040000020800104200115000100a040480480002001000040090028029000002a0500020000000020120844000000000000000008029008024009140240500000000020100040000040140000001034000004a048001080400080081000001000000000000a000400102a8429000080041000010a8028000900240a400081080000052092280200001480000000288a88000000040000008080008000008000000000200000080010000200000001a0008001020000000000800100820001008000a040002040091400080051040000008400a0200000004544024002828100008a002001081000000002149200010000002050402008000000008008000000a0040008814840001140004014001008000108000001002954000001040100800040000024000004000001120008801000104100000124000140500015200800000034000040000004d010000028140008400002440200000000148a68410200280408001408010001000068008000400000410011090210052340000000010a68080a000010010000522002090000900000000000800002000800800000000100000922000000000100000000002000a820000000804200100041001048200208800240000504000008001000020040005008001100000009001000000804002928100001000000001000004208000020200000805000220800500100800201020000000002a00000000508044100000a4aa080000002200000088080000000001000405002040048080a00000081000080202a1100020800000021108800009000000000100000000000000000000000001004008544900a000000000010050011009400200002000400000001482
  (decimalKey multipliers10000 f)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_0 : ∀ i : Fin 100, let x:=0+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_100 : ∀ i : Fin 100, let x:=100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_200 : ∀ i : Fin 100, let x:=200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_300 : ∀ i : Fin 100, let x:=300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_400 : ∀ i : Fin 100, let x:=400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_500 : ∀ i : Fin 100, let x:=500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_600 : ∀ i : Fin 100, let x:=600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_700 : ∀ i : Fin 100, let x:=700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_800 : ∀ i : Fin 100, let x:=800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_900 : ∀ i : Fin 100, let x:=900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1000 : ∀ i : Fin 100, let x:=1000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1100 : ∀ i : Fin 100, let x:=1100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1200 : ∀ i : Fin 100, let x:=1200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1300 : ∀ i : Fin 100, let x:=1300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1400 : ∀ i : Fin 100, let x:=1400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1500 : ∀ i : Fin 100, let x:=1500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1600 : ∀ i : Fin 100, let x:=1600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1700 : ∀ i : Fin 100, let x:=1700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1800 : ∀ i : Fin 100, let x:=1800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_1900 : ∀ i : Fin 100, let x:=1900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2000 : ∀ i : Fin 100, let x:=2000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2100 : ∀ i : Fin 100, let x:=2100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2200 : ∀ i : Fin 100, let x:=2200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2300 : ∀ i : Fin 100, let x:=2300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2400 : ∀ i : Fin 100, let x:=2400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2500 : ∀ i : Fin 100, let x:=2500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2600 : ∀ i : Fin 100, let x:=2600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2700 : ∀ i : Fin 100, let x:=2700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2800 : ∀ i : Fin 100, let x:=2800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_2900 : ∀ i : Fin 100, let x:=2900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3000 : ∀ i : Fin 100, let x:=3000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3100 : ∀ i : Fin 100, let x:=3100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3200 : ∀ i : Fin 100, let x:=3200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3300 : ∀ i : Fin 100, let x:=3300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3400 : ∀ i : Fin 100, let x:=3400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3500 : ∀ i : Fin 100, let x:=3500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3600 : ∀ i : Fin 100, let x:=3600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3700 : ∀ i : Fin 100, let x:=3700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3800 : ∀ i : Fin 100, let x:=3800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_3900 : ∀ i : Fin 100, let x:=3900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4000 : ∀ i : Fin 100, let x:=4000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4100 : ∀ i : Fin 100, let x:=4100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4200 : ∀ i : Fin 100, let x:=4200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4300 : ∀ i : Fin 100, let x:=4300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4400 : ∀ i : Fin 100, let x:=4400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4500 : ∀ i : Fin 100, let x:=4500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4600 : ∀ i : Fin 100, let x:=4600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4700 : ∀ i : Fin 100, let x:=4700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4800 : ∀ i : Fin 100, let x:=4800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_4900 : ∀ i : Fin 100, let x:=4900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5000 : ∀ i : Fin 100, let x:=5000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5100 : ∀ i : Fin 100, let x:=5100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5200 : ∀ i : Fin 100, let x:=5200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5300 : ∀ i : Fin 100, let x:=5300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5400 : ∀ i : Fin 100, let x:=5400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5500 : ∀ i : Fin 100, let x:=5500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5600 : ∀ i : Fin 100, let x:=5600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5700 : ∀ i : Fin 100, let x:=5700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5800 : ∀ i : Fin 100, let x:=5800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_5900 : ∀ i : Fin 100, let x:=5900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6000 : ∀ i : Fin 100, let x:=6000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6100 : ∀ i : Fin 100, let x:=6100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6200 : ∀ i : Fin 100, let x:=6200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6300 : ∀ i : Fin 100, let x:=6300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6400 : ∀ i : Fin 100, let x:=6400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6500 : ∀ i : Fin 100, let x:=6500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6600 : ∀ i : Fin 100, let x:=6600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6700 : ∀ i : Fin 100, let x:=6700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6800 : ∀ i : Fin 100, let x:=6800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_6900 : ∀ i : Fin 100, let x:=6900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7000 : ∀ i : Fin 100, let x:=7000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7100 : ∀ i : Fin 100, let x:=7100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7200 : ∀ i : Fin 100, let x:=7200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7300 : ∀ i : Fin 100, let x:=7300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7400 : ∀ i : Fin 100, let x:=7400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7500 : ∀ i : Fin 100, let x:=7500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7600 : ∀ i : Fin 100, let x:=7600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7700 : ∀ i : Fin 100, let x:=7700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7800 : ∀ i : Fin 100, let x:=7800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_7900 : ∀ i : Fin 100, let x:=7900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8000 : ∀ i : Fin 100, let x:=8000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8100 : ∀ i : Fin 100, let x:=8100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8200 : ∀ i : Fin 100, let x:=8200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8300 : ∀ i : Fin 100, let x:=8300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8400 : ∀ i : Fin 100, let x:=8400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8500 : ∀ i : Fin 100, let x:=8500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8600 : ∀ i : Fin 100, let x:=8600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8700 : ∀ i : Fin 100, let x:=8700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8800 : ∀ i : Fin 100, let x:=8800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_8900 : ∀ i : Fin 100, let x:=8900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9000 : ∀ i : Fin 100, let x:=9000+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9100 : ∀ i : Fin 100, let x:=9100+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9200 : ∀ i : Fin 100, let x:=9200+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9300 : ∀ i : Fin 100, let x:=9300+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9400 : ∀ i : Fin 100, let x:=9400+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9500 : ∀ i : Fin 100, let x:=9500+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9600 : ∀ i : Fin 100, let x:=9600+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9700 : ∀ i : Fin 100, let x:=9700+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9800 : ∀ i : Fin 100, let x:=9800+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem chart10000_9900 : ∀ i : Fin 100, let x:=9900+i.val
    x%10≠0 → knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma chart10000 {x : ℕ} (xl : x<10000) (xn : x%10≠0) :
    knownClass10000 (fun n => shortDigits 8 (n*x))=x.gcd 10 := by
  let v:=x/100
  have lim : v<100 := by dsimp [v]; omega
  have get (s : ℕ) (sv : v=s) : x=100*s+x%100 := by dsimp [v] at sv; omega
  by_cases z : v=0
  · have eq:=get 0 z
    have r : x%100<100 := by omega
    have h:=chart10000_0 ⟨x%100,r⟩
    change (0+x%100)%10≠0 → _ at h
    have e : 0+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=1
  · have eq:=get 1 z
    have r : x%100<100 := by omega
    have h:=chart10000_100 ⟨x%100,r⟩
    change (100+x%100)%10≠0 → _ at h
    have e : 100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=2
  · have eq:=get 2 z
    have r : x%100<100 := by omega
    have h:=chart10000_200 ⟨x%100,r⟩
    change (200+x%100)%10≠0 → _ at h
    have e : 200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=3
  · have eq:=get 3 z
    have r : x%100<100 := by omega
    have h:=chart10000_300 ⟨x%100,r⟩
    change (300+x%100)%10≠0 → _ at h
    have e : 300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=4
  · have eq:=get 4 z
    have r : x%100<100 := by omega
    have h:=chart10000_400 ⟨x%100,r⟩
    change (400+x%100)%10≠0 → _ at h
    have e : 400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=5
  · have eq:=get 5 z
    have r : x%100<100 := by omega
    have h:=chart10000_500 ⟨x%100,r⟩
    change (500+x%100)%10≠0 → _ at h
    have e : 500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=6
  · have eq:=get 6 z
    have r : x%100<100 := by omega
    have h:=chart10000_600 ⟨x%100,r⟩
    change (600+x%100)%10≠0 → _ at h
    have e : 600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=7
  · have eq:=get 7 z
    have r : x%100<100 := by omega
    have h:=chart10000_700 ⟨x%100,r⟩
    change (700+x%100)%10≠0 → _ at h
    have e : 700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=8
  · have eq:=get 8 z
    have r : x%100<100 := by omega
    have h:=chart10000_800 ⟨x%100,r⟩
    change (800+x%100)%10≠0 → _ at h
    have e : 800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=9
  · have eq:=get 9 z
    have r : x%100<100 := by omega
    have h:=chart10000_900 ⟨x%100,r⟩
    change (900+x%100)%10≠0 → _ at h
    have e : 900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=10
  · have eq:=get 10 z
    have r : x%100<100 := by omega
    have h:=chart10000_1000 ⟨x%100,r⟩
    change (1000+x%100)%10≠0 → _ at h
    have e : 1000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=11
  · have eq:=get 11 z
    have r : x%100<100 := by omega
    have h:=chart10000_1100 ⟨x%100,r⟩
    change (1100+x%100)%10≠0 → _ at h
    have e : 1100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=12
  · have eq:=get 12 z
    have r : x%100<100 := by omega
    have h:=chart10000_1200 ⟨x%100,r⟩
    change (1200+x%100)%10≠0 → _ at h
    have e : 1200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=13
  · have eq:=get 13 z
    have r : x%100<100 := by omega
    have h:=chart10000_1300 ⟨x%100,r⟩
    change (1300+x%100)%10≠0 → _ at h
    have e : 1300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=14
  · have eq:=get 14 z
    have r : x%100<100 := by omega
    have h:=chart10000_1400 ⟨x%100,r⟩
    change (1400+x%100)%10≠0 → _ at h
    have e : 1400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=15
  · have eq:=get 15 z
    have r : x%100<100 := by omega
    have h:=chart10000_1500 ⟨x%100,r⟩
    change (1500+x%100)%10≠0 → _ at h
    have e : 1500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=16
  · have eq:=get 16 z
    have r : x%100<100 := by omega
    have h:=chart10000_1600 ⟨x%100,r⟩
    change (1600+x%100)%10≠0 → _ at h
    have e : 1600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=17
  · have eq:=get 17 z
    have r : x%100<100 := by omega
    have h:=chart10000_1700 ⟨x%100,r⟩
    change (1700+x%100)%10≠0 → _ at h
    have e : 1700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=18
  · have eq:=get 18 z
    have r : x%100<100 := by omega
    have h:=chart10000_1800 ⟨x%100,r⟩
    change (1800+x%100)%10≠0 → _ at h
    have e : 1800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=19
  · have eq:=get 19 z
    have r : x%100<100 := by omega
    have h:=chart10000_1900 ⟨x%100,r⟩
    change (1900+x%100)%10≠0 → _ at h
    have e : 1900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=20
  · have eq:=get 20 z
    have r : x%100<100 := by omega
    have h:=chart10000_2000 ⟨x%100,r⟩
    change (2000+x%100)%10≠0 → _ at h
    have e : 2000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=21
  · have eq:=get 21 z
    have r : x%100<100 := by omega
    have h:=chart10000_2100 ⟨x%100,r⟩
    change (2100+x%100)%10≠0 → _ at h
    have e : 2100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=22
  · have eq:=get 22 z
    have r : x%100<100 := by omega
    have h:=chart10000_2200 ⟨x%100,r⟩
    change (2200+x%100)%10≠0 → _ at h
    have e : 2200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=23
  · have eq:=get 23 z
    have r : x%100<100 := by omega
    have h:=chart10000_2300 ⟨x%100,r⟩
    change (2300+x%100)%10≠0 → _ at h
    have e : 2300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=24
  · have eq:=get 24 z
    have r : x%100<100 := by omega
    have h:=chart10000_2400 ⟨x%100,r⟩
    change (2400+x%100)%10≠0 → _ at h
    have e : 2400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=25
  · have eq:=get 25 z
    have r : x%100<100 := by omega
    have h:=chart10000_2500 ⟨x%100,r⟩
    change (2500+x%100)%10≠0 → _ at h
    have e : 2500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=26
  · have eq:=get 26 z
    have r : x%100<100 := by omega
    have h:=chart10000_2600 ⟨x%100,r⟩
    change (2600+x%100)%10≠0 → _ at h
    have e : 2600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=27
  · have eq:=get 27 z
    have r : x%100<100 := by omega
    have h:=chart10000_2700 ⟨x%100,r⟩
    change (2700+x%100)%10≠0 → _ at h
    have e : 2700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=28
  · have eq:=get 28 z
    have r : x%100<100 := by omega
    have h:=chart10000_2800 ⟨x%100,r⟩
    change (2800+x%100)%10≠0 → _ at h
    have e : 2800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=29
  · have eq:=get 29 z
    have r : x%100<100 := by omega
    have h:=chart10000_2900 ⟨x%100,r⟩
    change (2900+x%100)%10≠0 → _ at h
    have e : 2900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=30
  · have eq:=get 30 z
    have r : x%100<100 := by omega
    have h:=chart10000_3000 ⟨x%100,r⟩
    change (3000+x%100)%10≠0 → _ at h
    have e : 3000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=31
  · have eq:=get 31 z
    have r : x%100<100 := by omega
    have h:=chart10000_3100 ⟨x%100,r⟩
    change (3100+x%100)%10≠0 → _ at h
    have e : 3100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=32
  · have eq:=get 32 z
    have r : x%100<100 := by omega
    have h:=chart10000_3200 ⟨x%100,r⟩
    change (3200+x%100)%10≠0 → _ at h
    have e : 3200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=33
  · have eq:=get 33 z
    have r : x%100<100 := by omega
    have h:=chart10000_3300 ⟨x%100,r⟩
    change (3300+x%100)%10≠0 → _ at h
    have e : 3300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=34
  · have eq:=get 34 z
    have r : x%100<100 := by omega
    have h:=chart10000_3400 ⟨x%100,r⟩
    change (3400+x%100)%10≠0 → _ at h
    have e : 3400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=35
  · have eq:=get 35 z
    have r : x%100<100 := by omega
    have h:=chart10000_3500 ⟨x%100,r⟩
    change (3500+x%100)%10≠0 → _ at h
    have e : 3500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=36
  · have eq:=get 36 z
    have r : x%100<100 := by omega
    have h:=chart10000_3600 ⟨x%100,r⟩
    change (3600+x%100)%10≠0 → _ at h
    have e : 3600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=37
  · have eq:=get 37 z
    have r : x%100<100 := by omega
    have h:=chart10000_3700 ⟨x%100,r⟩
    change (3700+x%100)%10≠0 → _ at h
    have e : 3700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=38
  · have eq:=get 38 z
    have r : x%100<100 := by omega
    have h:=chart10000_3800 ⟨x%100,r⟩
    change (3800+x%100)%10≠0 → _ at h
    have e : 3800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=39
  · have eq:=get 39 z
    have r : x%100<100 := by omega
    have h:=chart10000_3900 ⟨x%100,r⟩
    change (3900+x%100)%10≠0 → _ at h
    have e : 3900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=40
  · have eq:=get 40 z
    have r : x%100<100 := by omega
    have h:=chart10000_4000 ⟨x%100,r⟩
    change (4000+x%100)%10≠0 → _ at h
    have e : 4000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=41
  · have eq:=get 41 z
    have r : x%100<100 := by omega
    have h:=chart10000_4100 ⟨x%100,r⟩
    change (4100+x%100)%10≠0 → _ at h
    have e : 4100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=42
  · have eq:=get 42 z
    have r : x%100<100 := by omega
    have h:=chart10000_4200 ⟨x%100,r⟩
    change (4200+x%100)%10≠0 → _ at h
    have e : 4200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=43
  · have eq:=get 43 z
    have r : x%100<100 := by omega
    have h:=chart10000_4300 ⟨x%100,r⟩
    change (4300+x%100)%10≠0 → _ at h
    have e : 4300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=44
  · have eq:=get 44 z
    have r : x%100<100 := by omega
    have h:=chart10000_4400 ⟨x%100,r⟩
    change (4400+x%100)%10≠0 → _ at h
    have e : 4400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=45
  · have eq:=get 45 z
    have r : x%100<100 := by omega
    have h:=chart10000_4500 ⟨x%100,r⟩
    change (4500+x%100)%10≠0 → _ at h
    have e : 4500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=46
  · have eq:=get 46 z
    have r : x%100<100 := by omega
    have h:=chart10000_4600 ⟨x%100,r⟩
    change (4600+x%100)%10≠0 → _ at h
    have e : 4600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=47
  · have eq:=get 47 z
    have r : x%100<100 := by omega
    have h:=chart10000_4700 ⟨x%100,r⟩
    change (4700+x%100)%10≠0 → _ at h
    have e : 4700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=48
  · have eq:=get 48 z
    have r : x%100<100 := by omega
    have h:=chart10000_4800 ⟨x%100,r⟩
    change (4800+x%100)%10≠0 → _ at h
    have e : 4800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=49
  · have eq:=get 49 z
    have r : x%100<100 := by omega
    have h:=chart10000_4900 ⟨x%100,r⟩
    change (4900+x%100)%10≠0 → _ at h
    have e : 4900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=50
  · have eq:=get 50 z
    have r : x%100<100 := by omega
    have h:=chart10000_5000 ⟨x%100,r⟩
    change (5000+x%100)%10≠0 → _ at h
    have e : 5000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=51
  · have eq:=get 51 z
    have r : x%100<100 := by omega
    have h:=chart10000_5100 ⟨x%100,r⟩
    change (5100+x%100)%10≠0 → _ at h
    have e : 5100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=52
  · have eq:=get 52 z
    have r : x%100<100 := by omega
    have h:=chart10000_5200 ⟨x%100,r⟩
    change (5200+x%100)%10≠0 → _ at h
    have e : 5200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=53
  · have eq:=get 53 z
    have r : x%100<100 := by omega
    have h:=chart10000_5300 ⟨x%100,r⟩
    change (5300+x%100)%10≠0 → _ at h
    have e : 5300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=54
  · have eq:=get 54 z
    have r : x%100<100 := by omega
    have h:=chart10000_5400 ⟨x%100,r⟩
    change (5400+x%100)%10≠0 → _ at h
    have e : 5400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=55
  · have eq:=get 55 z
    have r : x%100<100 := by omega
    have h:=chart10000_5500 ⟨x%100,r⟩
    change (5500+x%100)%10≠0 → _ at h
    have e : 5500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=56
  · have eq:=get 56 z
    have r : x%100<100 := by omega
    have h:=chart10000_5600 ⟨x%100,r⟩
    change (5600+x%100)%10≠0 → _ at h
    have e : 5600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=57
  · have eq:=get 57 z
    have r : x%100<100 := by omega
    have h:=chart10000_5700 ⟨x%100,r⟩
    change (5700+x%100)%10≠0 → _ at h
    have e : 5700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=58
  · have eq:=get 58 z
    have r : x%100<100 := by omega
    have h:=chart10000_5800 ⟨x%100,r⟩
    change (5800+x%100)%10≠0 → _ at h
    have e : 5800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=59
  · have eq:=get 59 z
    have r : x%100<100 := by omega
    have h:=chart10000_5900 ⟨x%100,r⟩
    change (5900+x%100)%10≠0 → _ at h
    have e : 5900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=60
  · have eq:=get 60 z
    have r : x%100<100 := by omega
    have h:=chart10000_6000 ⟨x%100,r⟩
    change (6000+x%100)%10≠0 → _ at h
    have e : 6000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=61
  · have eq:=get 61 z
    have r : x%100<100 := by omega
    have h:=chart10000_6100 ⟨x%100,r⟩
    change (6100+x%100)%10≠0 → _ at h
    have e : 6100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=62
  · have eq:=get 62 z
    have r : x%100<100 := by omega
    have h:=chart10000_6200 ⟨x%100,r⟩
    change (6200+x%100)%10≠0 → _ at h
    have e : 6200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=63
  · have eq:=get 63 z
    have r : x%100<100 := by omega
    have h:=chart10000_6300 ⟨x%100,r⟩
    change (6300+x%100)%10≠0 → _ at h
    have e : 6300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=64
  · have eq:=get 64 z
    have r : x%100<100 := by omega
    have h:=chart10000_6400 ⟨x%100,r⟩
    change (6400+x%100)%10≠0 → _ at h
    have e : 6400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=65
  · have eq:=get 65 z
    have r : x%100<100 := by omega
    have h:=chart10000_6500 ⟨x%100,r⟩
    change (6500+x%100)%10≠0 → _ at h
    have e : 6500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=66
  · have eq:=get 66 z
    have r : x%100<100 := by omega
    have h:=chart10000_6600 ⟨x%100,r⟩
    change (6600+x%100)%10≠0 → _ at h
    have e : 6600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=67
  · have eq:=get 67 z
    have r : x%100<100 := by omega
    have h:=chart10000_6700 ⟨x%100,r⟩
    change (6700+x%100)%10≠0 → _ at h
    have e : 6700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=68
  · have eq:=get 68 z
    have r : x%100<100 := by omega
    have h:=chart10000_6800 ⟨x%100,r⟩
    change (6800+x%100)%10≠0 → _ at h
    have e : 6800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=69
  · have eq:=get 69 z
    have r : x%100<100 := by omega
    have h:=chart10000_6900 ⟨x%100,r⟩
    change (6900+x%100)%10≠0 → _ at h
    have e : 6900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=70
  · have eq:=get 70 z
    have r : x%100<100 := by omega
    have h:=chart10000_7000 ⟨x%100,r⟩
    change (7000+x%100)%10≠0 → _ at h
    have e : 7000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=71
  · have eq:=get 71 z
    have r : x%100<100 := by omega
    have h:=chart10000_7100 ⟨x%100,r⟩
    change (7100+x%100)%10≠0 → _ at h
    have e : 7100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=72
  · have eq:=get 72 z
    have r : x%100<100 := by omega
    have h:=chart10000_7200 ⟨x%100,r⟩
    change (7200+x%100)%10≠0 → _ at h
    have e : 7200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=73
  · have eq:=get 73 z
    have r : x%100<100 := by omega
    have h:=chart10000_7300 ⟨x%100,r⟩
    change (7300+x%100)%10≠0 → _ at h
    have e : 7300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=74
  · have eq:=get 74 z
    have r : x%100<100 := by omega
    have h:=chart10000_7400 ⟨x%100,r⟩
    change (7400+x%100)%10≠0 → _ at h
    have e : 7400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=75
  · have eq:=get 75 z
    have r : x%100<100 := by omega
    have h:=chart10000_7500 ⟨x%100,r⟩
    change (7500+x%100)%10≠0 → _ at h
    have e : 7500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=76
  · have eq:=get 76 z
    have r : x%100<100 := by omega
    have h:=chart10000_7600 ⟨x%100,r⟩
    change (7600+x%100)%10≠0 → _ at h
    have e : 7600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=77
  · have eq:=get 77 z
    have r : x%100<100 := by omega
    have h:=chart10000_7700 ⟨x%100,r⟩
    change (7700+x%100)%10≠0 → _ at h
    have e : 7700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=78
  · have eq:=get 78 z
    have r : x%100<100 := by omega
    have h:=chart10000_7800 ⟨x%100,r⟩
    change (7800+x%100)%10≠0 → _ at h
    have e : 7800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=79
  · have eq:=get 79 z
    have r : x%100<100 := by omega
    have h:=chart10000_7900 ⟨x%100,r⟩
    change (7900+x%100)%10≠0 → _ at h
    have e : 7900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=80
  · have eq:=get 80 z
    have r : x%100<100 := by omega
    have h:=chart10000_8000 ⟨x%100,r⟩
    change (8000+x%100)%10≠0 → _ at h
    have e : 8000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=81
  · have eq:=get 81 z
    have r : x%100<100 := by omega
    have h:=chart10000_8100 ⟨x%100,r⟩
    change (8100+x%100)%10≠0 → _ at h
    have e : 8100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=82
  · have eq:=get 82 z
    have r : x%100<100 := by omega
    have h:=chart10000_8200 ⟨x%100,r⟩
    change (8200+x%100)%10≠0 → _ at h
    have e : 8200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=83
  · have eq:=get 83 z
    have r : x%100<100 := by omega
    have h:=chart10000_8300 ⟨x%100,r⟩
    change (8300+x%100)%10≠0 → _ at h
    have e : 8300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=84
  · have eq:=get 84 z
    have r : x%100<100 := by omega
    have h:=chart10000_8400 ⟨x%100,r⟩
    change (8400+x%100)%10≠0 → _ at h
    have e : 8400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=85
  · have eq:=get 85 z
    have r : x%100<100 := by omega
    have h:=chart10000_8500 ⟨x%100,r⟩
    change (8500+x%100)%10≠0 → _ at h
    have e : 8500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=86
  · have eq:=get 86 z
    have r : x%100<100 := by omega
    have h:=chart10000_8600 ⟨x%100,r⟩
    change (8600+x%100)%10≠0 → _ at h
    have e : 8600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=87
  · have eq:=get 87 z
    have r : x%100<100 := by omega
    have h:=chart10000_8700 ⟨x%100,r⟩
    change (8700+x%100)%10≠0 → _ at h
    have e : 8700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=88
  · have eq:=get 88 z
    have r : x%100<100 := by omega
    have h:=chart10000_8800 ⟨x%100,r⟩
    change (8800+x%100)%10≠0 → _ at h
    have e : 8800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=89
  · have eq:=get 89 z
    have r : x%100<100 := by omega
    have h:=chart10000_8900 ⟨x%100,r⟩
    change (8900+x%100)%10≠0 → _ at h
    have e : 8900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=90
  · have eq:=get 90 z
    have r : x%100<100 := by omega
    have h:=chart10000_9000 ⟨x%100,r⟩
    change (9000+x%100)%10≠0 → _ at h
    have e : 9000+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=91
  · have eq:=get 91 z
    have r : x%100<100 := by omega
    have h:=chart10000_9100 ⟨x%100,r⟩
    change (9100+x%100)%10≠0 → _ at h
    have e : 9100+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=92
  · have eq:=get 92 z
    have r : x%100<100 := by omega
    have h:=chart10000_9200 ⟨x%100,r⟩
    change (9200+x%100)%10≠0 → _ at h
    have e : 9200+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=93
  · have eq:=get 93 z
    have r : x%100<100 := by omega
    have h:=chart10000_9300 ⟨x%100,r⟩
    change (9300+x%100)%10≠0 → _ at h
    have e : 9300+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=94
  · have eq:=get 94 z
    have r : x%100<100 := by omega
    have h:=chart10000_9400 ⟨x%100,r⟩
    change (9400+x%100)%10≠0 → _ at h
    have e : 9400+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=95
  · have eq:=get 95 z
    have r : x%100<100 := by omega
    have h:=chart10000_9500 ⟨x%100,r⟩
    change (9500+x%100)%10≠0 → _ at h
    have e : 9500+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=96
  · have eq:=get 96 z
    have r : x%100<100 := by omega
    have h:=chart10000_9600 ⟨x%100,r⟩
    change (9600+x%100)%10≠0 → _ at h
    have e : 9600+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=97
  · have eq:=get 97 z
    have r : x%100<100 := by omega
    have h:=chart10000_9700 ⟨x%100,r⟩
    change (9700+x%100)%10≠0 → _ at h
    have e : 9700+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=98
  · have eq:=get 98 z
    have r : x%100<100 := by omega
    have h:=chart10000_9800 ⟨x%100,r⟩
    change (9800+x%100)%10≠0 → _ at h
    have e : 9800+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  by_cases z : v=99
  · have eq:=get 99 z
    have r : x%100<100 := by omega
    have h:=chart10000_9900 ⟨x%100,r⟩
    change (9900+x%100)%10≠0 → _ at h
    have e : 9900+x%100=x := by omega
    simpa only [e] using h (by simpa only [e] using xn)
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma band10000 {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0) (lo : 1006<b) (hi : b<10000)
    (profile : ∀ n : ℕ, n<b → digitSum (n*a)=digitSum (n*b)) : a.gcd 10=b.gcd 10 := by
  rw [←chart10000 (ab.trans hi) an,←chart10000 hi bn]
  have eq : ∀ n ∈ multipliers10000, shortDigits 8 (n*a)=shortDigits 8 (n*b) := by
    intro n nm
    have bound : n≤1006 := by simpa [multipliers10000] using (show ∀ k ∈ multipliers10000, k≤1006 by decide) n nm
    have sz (x : ℕ) (xl : x<10000) : n*x<10^8 := by
      have v:=Nat.mul_le_mul bound (show x≤9999 by omega)
      omega
    rw [shortDigits_eq (sz a (ab.trans hi)),shortDigits_eq (sz b hi)]
    exact profile n (by omega)
  unfold knownClass10000 decimalKey
  congr 1
  exact decimalFold _ _ eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem bounded_mixed {a b : ℕ} (ab : a<b) (an : a%10≠0) (bn : b%10≠0) (hi : b<10000)
    (different : a.gcd 10≠b.gcd 10) : ∃ n : ℕ, 0<n ∧ n<b ∧ digitSum (n*a)≠digitSum (n*b) := by
  by_cases small : b<50
  · exact small_pair_separator ab small an bn
  by_contra! same
  have profile (n : ℕ) (nl : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact same n (by omega) nl
  by_cases size152 : b<152
  · exact different (band152 ab an bn (by omega) size152 profile)
  by_cases size308 : b<308
  · exact different (band308 ab an bn (by omega) size308 profile)
  by_cases size1007 : b<1007
  · exact different (band1007 ab an bn (by omega) size1007 profile)
  by_cases size10000 : b<10000
  · exact different (band10000 ab an bn (by omega) size10000 profile)
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
open OMA.S_mo_94765

def Band.Certified (g : Band) : Prop :=
  g.tree.All (fun x => x.Valid g.low) ∧ ∀ i, i<100 → checkTail g i=true

def Coverage : Prop :=
  ∀ m : ℕ, 10 ≤ m → m≤99 → ∀ endsOne : Bool, ∃ g : Band,
    g.Certified ∧ 10≤g.low ∧ g.low ≤ m ∧ m≤g.high ∧
    (g.kind=0 ∨ (g.kind=1 ∧ endsOne=true) ∨ (g.kind=2 ∧ endsOne=false))

theorem strict_digit_bound (cover : Coverage) : type_of% @OMA.S_mo_94765.main := by
  intro a b ab an bn
  by_cases same : a.gcd 10=b.gcd 10
  · exact same_gcd_separator ab an bn same
  by_cases small : b<10000
  · exact bounded_mixed ab an bn small same
  let e:=Nat.log 10 b
  have powlo : 10^e≤b := Nat.pow_log_le_self 10 (by omega)
  have powhi : b<10*10^e := by simpa [e,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) b
  have big : 4≤e := by
    by_contra! h
    have cap:=Nat.pow_le_pow_right (n:=10) (by decide) (show e≤3 by omega)
    norm_num at cap; omega
  let k:=e-1
  have ek : e=k+1 := by dsimp [k]; omega
  rw [ek] at powlo powhi
  let q:=10^k
  let Q:=10^(k+1)
  have qp : 0<q := by dsimp [q]; positivity
  have Qp : 0<Q := by dsimp [Q]; positivity
  have Qform : Q=10*q := by simp [Q,q,pow_succ,mul_comm]
  have lo : 10≤b/q := (Nat.le_div_iff_mul_le qp).mpr (Qform ▸ powlo)
  have hi : b/q≤99 := by
    have top : b<100*q := by change b<10*Q at powhi; rw [Qform] at powhi; omega
    have d:=(Nat.div_lt_iff_lt_mul qp).mpr top; omega
  obtain ⟨g,cert,ml,low,high,types⟩:=cover (b/q) lo hi (decide (b%10=1))
  by_cases extra : g.kind=1 ∧ a<Q
  · have ends : b%10=1 := by
      rcases types with z|z|z
      · omega
      · exact of_decide_eq_true z.2
      · omega
    let d:=b/Q
    let r:=b%Q
    have nz : 0<d := Nat.div_pos powlo Qp
    have dl : d<10 := (Nat.div_lt_iff_lt_mul Qp).mpr powhi
    have rl : r<Q := Nat.mod_lt _ Qp
    have rem : r%10=b%10 := by
      change b%Q%10=b%10
      apply Nat.mod_mod_of_dvd
      rw [Qform]; exact dvd_mul_right _ _
    exact nines_low_partner (by omega : 0<a) extra.2.le (by change 1<Q; omega) nz dl rl (rem.trans ends) (Nat.div_add_mod b Q).symm
  by_contra! nope
  have prof (n : ℕ) (size : n<b) : digitSum (n*a)=digitSum (n*b) := by
    by_cases z : n=0
    · simp [z]
    · exact nope n (by omega) size
  have ty : g.kind=0 ∨ (g.kind=1 ∧ b%10=1 ∧ Q≤a) ∨ (g.kind=2 ∧ b%10≠1) := by
    rcases types with z|⟨v,z⟩|⟨v,z⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl ⟨v,of_decide_eq_true z,by omega⟩)
    · exact Or.inr (Or.inr ⟨v,by simpa using z⟩)
  exact same (band_implies_gcd ab an bn prof (by dsimp [k]; omega) powlo powhi g ml low high ty cert.1 cert.2)

end DecimalSeparation

end

section

namespace DecimalSeparation
def fixed_10_0 : Band := ⟨10,17,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.leaf 2))⟩

def fixed_18_0 : Band := ⟨18,18,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,5,.minimumGap,0⟩ (.leaf 2) (.leaf 1)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_19_0 : Band := ⟨19,19,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨10,4,.minimumGap,0⟩ (.leaf 1) (.leaf 2)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_20_1 : Band := ⟨20,20,1,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨10,5,(.rows 4 19),(-1)⟩ (.node ⟨10,5,(.rows 4 9),(-1)⟩ (.node ⟨1,1,(.rows (-2) (-1)),0⟩ (.leaf 1) (.leaf 0)) (.leaf 0)) (.node ⟨10,5,(.rows 0 19),0⟩ (.node ⟨10,5,(.rows (-10) 4),0⟩ (.leaf 0) (.node ⟨10,5,(.rows 0 18),(-1)⟩ (.leaf 0) (.node ⟨10,2,(.rows 0 18),(-1)⟩ (.leaf 0) (.node ⟨10,1,(.rows (-7) 6),0⟩ (.node ⟨10,1,(.rows (-19) 2),0⟩ (.node ⟨10,1,(.rows (-2) 2),(-1)⟩ (.leaf 0) (.node ⟨1,1,(.rows (-2) 1),(-1)⟩ (.leaf 0) (.node ⟨1,1,(.rows (-2) (-1)),0⟩ (.node ⟨1,1,(.rows (-2) (-1)),(-1)⟩ (.leaf 0) (.node ⟨1,3,(.rows (-2) (-1)),(-1)⟩ (.leaf 0) (.leaf 1))) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 0)))⟩

def fixed_20_2 : Band := ⟨20,20,2,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,4,(.rows (-2) 0),(-2)⟩ (.leaf 2) (.leaf 0)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_21_0 : Band := ⟨21,23,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.leaf 2))⟩

def fixed_24_0 : Band := ⟨24,27,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.leaf 2) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_28_0 : Band := ⟨28,32,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,5,.minimumGap,(-1)⟩ (.leaf 2) (.leaf 1)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_33_0 : Band := ⟨33,37,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.leaf 2))⟩

def fixed_38_0 : Band := ⟨38,38,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.leaf 2))⟩

def fixed_39_0 : Band := ⟨39,39,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.node ⟨1,4,.minimumGap,(-1)⟩ (.leaf 1) (.leaf 2)))⟩

def fixed_40_0 : Band := ⟨40,47,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,2,(.rows (-4) 1),(-1)⟩ (.node ⟨1,1,(.rows (-3) 2),(-1)⟩ (.leaf 1) (.leaf 2)) (.leaf 2)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_48_0 : Band := ⟨48,48,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,(-1)⟩ (.leaf 1) (.leaf 2)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_49_0 : Band := ⟨49,49,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,(-1)⟩ (.leaf 1) (.leaf 2)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_50_1 : Band := ⟨50,57,1,
  (.node ⟨1,1,.minimumGap,0⟩ (.leaf 0) (.node ⟨10,5,.minimumGap,0⟩ (.leaf 1) (.node ⟨1,3,.minimumGap,1⟩ (.node ⟨1,1,(.rows (-5) (-4)),0⟩ (.node ⟨1,2,(.rows (-5) (-4)),0⟩ (.node ⟨1,3,(.rows (-5) (-4)),0⟩ (.node ⟨1,4,(.rows (-5) (-4)),0⟩ (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))))⟩

def fixed_50_2 : Band := ⟨50,57,2,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,(-1)⟩ (.leaf 0) (.leaf 2)) (.node ⟨10,5,.minimumGap,0⟩ (.leaf 1) (.node ⟨1,3,.minimumGap,1⟩ (.node ⟨1,1,(.rows (-5) (-4)),(-1)⟩ (.leaf 5) (.leaf 0)) (.leaf 5))))⟩

def fixed_58_0 : Band := ⟨58,58,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨10,2,.minimumGap,(-1)⟩ (.leaf 5) (.leaf 1)) (.leaf 2))⟩

def fixed_59_0 : Band := ⟨59,59,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨10,2,.minimumGap,(-1)⟩ (.leaf 5) (.leaf 1)) (.node ⟨1,4,.minimumGap,(-1)⟩ (.leaf 1) (.leaf 2)))⟩

def fixed_60_0 : Band := ⟨60,74,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,(.rows (-5) 0),(-1)⟩ (.leaf 1) (.leaf 2)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_75_0 : Band := ⟨75,77,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.leaf 2) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_78_0 : Band := ⟨78,78,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.leaf 2))⟩

def fixed_79_0 : Band := ⟨79,79,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.node ⟨1,4,.minimumGap,(-1)⟩ (.leaf 1) (.leaf 2)))⟩

def fixed_80_0 : Band := ⟨80,82,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,0⟩ (.node ⟨1,2,(.rows (-5) 0),(-1)⟩ (.leaf 1) (.leaf 2)) (.leaf 0)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_83_0 : Band := ⟨83,84,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 2) (.leaf 0)))⟩

def fixed_85_0 : Band := ⟨85,85,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 2) (.leaf 0)) (.node ⟨1,2,.minimumGap,(-1)⟩ (.leaf 5) (.leaf 1)))⟩

def fixed_86_0 : Band := ⟨86,86,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 2) (.leaf 0)) (.node ⟨10,1,.minimumGap,0⟩ (.leaf 1) (.leaf 5)))⟩

def fixed_87_0 : Band := ⟨87,87,0,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 2) (.leaf 5)) (.node ⟨1,4,.minimumGap,(-1)⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 0) (.leaf 5)) (.leaf 1)))⟩

def fixed_88_0 : Band := ⟨88,88,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨10,4,.minimumGap,(-1)⟩ (.leaf 5) (.node ⟨1,3,.minimumGap,1⟩ (.leaf 1) (.leaf 0))) (.node ⟨1,4,.minimumGap,0⟩ (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 0)) (.leaf 2)))⟩

def fixed_89_0 : Band := ⟨89,95,0,
  (.node ⟨10,4,.minimumGap,0⟩ (.node ⟨10,4,.minimumGap,(-1)⟩ (.leaf 5) (.node ⟨1,3,.minimumGap,1⟩ (.leaf 1) (.leaf 5))) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 2) (.node ⟨1,2,.minimumGap,(-1)⟩ (.leaf 5) (.leaf 1))))⟩

def fixed_96_0 : Band := ⟨96,99,0,
  (.node ⟨1,5,.minimumGap,(-1)⟩ (.node ⟨1,4,.minimumGap,0⟩ (.leaf 0) (.leaf 2)) (.node ⟨1,2,.minimumGap,(-1)⟩ (.leaf 5) (.leaf 1)))⟩

theorem coordProof_10_0 : ∀ d ∈ coords fixed_10_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_10_0,coords]

theorem coordProof_18_0 : ∀ d ∈ coords fixed_18_0.tree, d ∈ ([10, 12, 100, 120, 300, 600] : List ℕ) := by simp [fixed_18_0,coords]

theorem coordProof_19_0 : ∀ d ∈ coords fixed_19_0.tree, d ∈ ([10, 12, 15, 300, 600] : List ℕ) := by simp [fixed_19_0,coords]

theorem coordProof_20_2 : ∀ d ∈ coords fixed_20_2.tree, d ∈ ([10, 12, 120, 150, 300, 600] : List ℕ) := by simp [fixed_20_2,coords]

theorem coordProof_21_0 : ∀ d ∈ coords fixed_21_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_21_0,coords]

theorem coordProof_24_0 : ∀ d ∈ coords fixed_24_0.tree, d ∈ ([10, 12, 300, 600] : List ℕ) := by simp [fixed_24_0,coords]

theorem coordProof_28_0 : ∀ d ∈ coords fixed_28_0.tree, d ∈ ([10, 12, 100, 120, 300, 600] : List ℕ) := by simp [fixed_28_0,coords]

theorem coordProof_33_0 : ∀ d ∈ coords fixed_33_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_33_0,coords]

theorem coordProof_38_0 : ∀ d ∈ coords fixed_38_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_38_0,coords]

theorem coordProof_39_0 : ∀ d ∈ coords fixed_39_0.tree, d ∈ ([12, 15, 120, 150, 300, 600] : List ℕ) := by simp [fixed_39_0,coords]

theorem coordProof_40_0 : ∀ d ∈ coords fixed_40_0.tree, d ∈ ([10, 12, 200, 300, 600] : List ℕ) := by simp [fixed_40_0,coords]

theorem coordProof_48_0 : ∀ d ∈ coords fixed_48_0.tree, d ∈ ([10, 12, 300, 600] : List ℕ) := by simp [fixed_48_0,coords]

theorem coordProof_49_0 : ∀ d ∈ coords fixed_49_0.tree, d ∈ ([10, 12, 300, 600] : List ℕ) := by simp [fixed_49_0,coords]

theorem coordProof_50_1 : ∀ d ∈ coords fixed_50_1.tree, d ∈ ([10, 12, 120, 150, 200, 300, 600] : List ℕ) := by simp [fixed_50_1,coords]

theorem coordProof_50_2 : ∀ d ∈ coords fixed_50_2.tree, d ∈ ([10, 12, 150, 200, 300, 600] : List ℕ) := by simp [fixed_50_2,coords]

theorem coordProof_58_0 : ∀ d ∈ coords fixed_58_0.tree, d ∈ ([12, 15, 20, 30] : List ℕ) := by simp [fixed_58_0,coords]

theorem coordProof_59_0 : ∀ d ∈ coords fixed_59_0.tree, d ∈ ([12, 15, 20, 30, 120, 150] : List ℕ) := by simp [fixed_59_0,coords]

theorem coordProof_60_0 : ∀ d ∈ coords fixed_60_0.tree, d ∈ ([10, 12, 300, 600] : List ℕ) := by simp [fixed_60_0,coords]

theorem coordProof_75_0 : ∀ d ∈ coords fixed_75_0.tree, d ∈ ([10, 12, 300, 600] : List ℕ) := by simp [fixed_75_0,coords]

theorem coordProof_78_0 : ∀ d ∈ coords fixed_78_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_78_0,coords]

theorem coordProof_79_0 : ∀ d ∈ coords fixed_79_0.tree, d ∈ ([12, 15, 120, 150, 300, 600] : List ℕ) := by simp [fixed_79_0,coords]

theorem coordProof_80_0 : ∀ d ∈ coords fixed_80_0.tree, d ∈ ([10, 12, 200, 300, 600] : List ℕ) := by simp [fixed_80_0,coords]

theorem coordProof_83_0 : ∀ d ∈ coords fixed_83_0.tree, d ∈ ([12, 15, 300, 600] : List ℕ) := by simp [fixed_83_0,coords]

theorem coordProof_85_0 : ∀ d ∈ coords fixed_85_0.tree, d ∈ ([10, 12, 200, 300, 600] : List ℕ) := by simp [fixed_85_0,coords]

theorem coordProof_86_0 : ∀ d ∈ coords fixed_86_0.tree, d ∈ ([10, 12, 30, 60, 300, 600] : List ℕ) := by simp [fixed_86_0,coords]

theorem coordProof_87_0 : ∀ d ∈ coords fixed_87_0.tree, d ∈ ([10, 12, 120, 150, 300, 600] : List ℕ) := by simp [fixed_87_0,coords]

theorem coordProof_88_0 : ∀ d ∈ coords fixed_88_0.tree, d ∈ ([12, 15, 120, 150, 200, 300, 600] : List ℕ) := by simp [fixed_88_0,coords]

theorem coordProof_89_0 : ∀ d ∈ coords fixed_89_0.tree, d ∈ ([12, 15, 150, 200, 300, 600] : List ℕ) := by simp [fixed_89_0,coords]

theorem coordProof_96_0 : ∀ d ∈ coords fixed_96_0.tree, d ∈ ([100, 120, 150, 200, 300] : List ℕ) := by simp [fixed_96_0,coords]

theorem valid_10_0 : (fixed_10_0).tree.All (fun x => x.Valid (fixed_10_0).low) := by
  simp [fixed_10_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_18_0 : (fixed_18_0).tree.All (fun x => x.Valid (fixed_18_0).low) := by
  simp [fixed_18_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_19_0 : (fixed_19_0).tree.All (fun x => x.Valid (fixed_19_0).low) := by
  simp [fixed_19_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_20_1 : (fixed_20_1).tree.All (fun x => x.Valid (fixed_20_1).low) := by
  simp [fixed_20_1,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_20_2 : (fixed_20_2).tree.All (fun x => x.Valid (fixed_20_2).low) := by
  simp [fixed_20_2,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_21_0 : (fixed_21_0).tree.All (fun x => x.Valid (fixed_21_0).low) := by
  simp [fixed_21_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_24_0 : (fixed_24_0).tree.All (fun x => x.Valid (fixed_24_0).low) := by
  simp [fixed_24_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_28_0 : (fixed_28_0).tree.All (fun x => x.Valid (fixed_28_0).low) := by
  simp [fixed_28_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_33_0 : (fixed_33_0).tree.All (fun x => x.Valid (fixed_33_0).low) := by
  simp [fixed_33_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_38_0 : (fixed_38_0).tree.All (fun x => x.Valid (fixed_38_0).low) := by
  simp [fixed_38_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_39_0 : (fixed_39_0).tree.All (fun x => x.Valid (fixed_39_0).low) := by
  simp [fixed_39_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_40_0 : (fixed_40_0).tree.All (fun x => x.Valid (fixed_40_0).low) := by
  simp [fixed_40_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_48_0 : (fixed_48_0).tree.All (fun x => x.Valid (fixed_48_0).low) := by
  simp [fixed_48_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_49_0 : (fixed_49_0).tree.All (fun x => x.Valid (fixed_49_0).low) := by
  simp [fixed_49_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_50_1 : (fixed_50_1).tree.All (fun x => x.Valid (fixed_50_1).low) := by
  simp [fixed_50_1,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_50_2 : (fixed_50_2).tree.All (fun x => x.Valid (fixed_50_2).low) := by
  simp [fixed_50_2,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_58_0 : (fixed_58_0).tree.All (fun x => x.Valid (fixed_58_0).low) := by
  simp [fixed_58_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_59_0 : (fixed_59_0).tree.All (fun x => x.Valid (fixed_59_0).low) := by
  simp [fixed_59_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_60_0 : (fixed_60_0).tree.All (fun x => x.Valid (fixed_60_0).low) := by
  simp [fixed_60_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_75_0 : (fixed_75_0).tree.All (fun x => x.Valid (fixed_75_0).low) := by
  simp [fixed_75_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_78_0 : (fixed_78_0).tree.All (fun x => x.Valid (fixed_78_0).low) := by
  simp [fixed_78_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_79_0 : (fixed_79_0).tree.All (fun x => x.Valid (fixed_79_0).low) := by
  simp [fixed_79_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_80_0 : (fixed_80_0).tree.All (fun x => x.Valid (fixed_80_0).low) := by
  simp [fixed_80_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_83_0 : (fixed_83_0).tree.All (fun x => x.Valid (fixed_83_0).low) := by
  simp [fixed_83_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_85_0 : (fixed_85_0).tree.All (fun x => x.Valid (fixed_85_0).low) := by
  simp [fixed_85_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_86_0 : (fixed_86_0).tree.All (fun x => x.Valid (fixed_86_0).low) := by
  simp [fixed_86_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_87_0 : (fixed_87_0).tree.All (fun x => x.Valid (fixed_87_0).low) := by
  simp [fixed_87_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_88_0 : (fixed_88_0).tree.All (fun x => x.Valid (fixed_88_0).low) := by
  simp [fixed_88_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_89_0 : (fixed_89_0).tree.All (fun x => x.Valid (fixed_89_0).low) := by
  simp [fixed_89_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
theorem valid_96_0 : (fixed_96_0).tree.All (fun x => x.Valid (fixed_96_0).low) := by
  simp [fixed_96_0,ClassTree.All,Query.Valid,Measure.Within,slotCount,inWindow]
def fixedLookup : Fin 30 → Band
  | ⟨0,_⟩ => fixed_10_0
  | ⟨1,_⟩ => fixed_18_0
  | ⟨2,_⟩ => fixed_19_0
  | ⟨3,_⟩ => fixed_20_1
  | ⟨4,_⟩ => fixed_20_2
  | ⟨5,_⟩ => fixed_21_0
  | ⟨6,_⟩ => fixed_24_0
  | ⟨7,_⟩ => fixed_28_0
  | ⟨8,_⟩ => fixed_33_0
  | ⟨9,_⟩ => fixed_38_0
  | ⟨10,_⟩ => fixed_39_0
  | ⟨11,_⟩ => fixed_40_0
  | ⟨12,_⟩ => fixed_48_0
  | ⟨13,_⟩ => fixed_49_0
  | ⟨14,_⟩ => fixed_50_1
  | ⟨15,_⟩ => fixed_50_2
  | ⟨16,_⟩ => fixed_58_0
  | ⟨17,_⟩ => fixed_59_0
  | ⟨18,_⟩ => fixed_60_0
  | ⟨19,_⟩ => fixed_75_0
  | ⟨20,_⟩ => fixed_78_0
  | ⟨21,_⟩ => fixed_79_0
  | ⟨22,_⟩ => fixed_80_0
  | ⟨23,_⟩ => fixed_83_0
  | ⟨24,_⟩ => fixed_85_0
  | ⟨25,_⟩ => fixed_86_0
  | ⟨26,_⟩ => fixed_87_0
  | ⟨27,_⟩ => fixed_88_0
  | ⟨28,_⟩ => fixed_89_0
  | ⟨29,_⟩ => fixed_96_0
  | _ => fixed_96_0
theorem table_coverage (verify : ∀ i : Fin 30, ∀ tail : ℕ, tail<100 → checkTail (fixedLookup i) tail=true) : Coverage := by
  intro m ml mr endOne
  have eligible : ∀ u : Fin 100, 10≤u.val → ∀ e : Bool, ∃ j : Fin 30, let g:=fixedLookup j
      10≤g.low ∧ g.low ≤ u.val ∧ u.val≤g.high ∧ (g.kind=0 ∨ (g.kind=1 ∧ e=true) ∨ (g.kind=2 ∧ e=false)) := by decide +kernel
  obtain ⟨i,conditions⟩:=eligible ⟨m,by omega⟩ ml endOne
  have valid (j : Fin 30) : (fixedLookup j).tree.All (fun v => v.Valid (fixedLookup j).low) := by
    fin_cases j
    · exact valid_10_0
    · exact valid_18_0
    · exact valid_19_0
    · exact valid_20_1
    · exact valid_20_2
    · exact valid_21_0
    · exact valid_24_0
    · exact valid_28_0
    · exact valid_33_0
    · exact valid_38_0
    · exact valid_39_0
    · exact valid_40_0
    · exact valid_48_0
    · exact valid_49_0
    · exact valid_50_1
    · exact valid_50_2
    · exact valid_58_0
    · exact valid_59_0
    · exact valid_60_0
    · exact valid_75_0
    · exact valid_78_0
    · exact valid_79_0
    · exact valid_80_0
    · exact valid_83_0
    · exact valid_85_0
    · exact valid_86_0
    · exact valid_87_0
    · exact valid_88_0
    · exact valid_89_0
    · exact valid_96_0
  exact ⟨fixedLookup i,⟨valid i,verify i⟩,conditions⟩

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_10_0_0 : checkFamily fixed_10_0 0=true := grid_sound _ _ _ coordProof_10_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_10_0_1 : checkFamily fixed_10_0 1=true := grid_sound _ _ _ coordProof_10_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_10_0_2 : checkFamily fixed_10_0 2=true := grid_sound _ _ _ coordProof_10_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_10_0_3 : checkFamily fixed_10_0 3=true := grid_sound _ _ _ coordProof_10_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_10_0_4 : checkFamily fixed_10_0 4=true := grid_sound _ _ _ coordProof_10_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_10_0 (d : ℕ) (dl : d<100) : checkTail fixed_10_0 d=true := by
  refine family_tail_check _ valid_10_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_10_0_0
  · exact family_10_0_1
  · exact family_10_0_2
  · exact family_10_0_3
  · exact family_10_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_18_0_0 : checkFamily fixed_18_0 0=true := grid_sound _ _ _ coordProof_18_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_18_0_1 : checkFamily fixed_18_0 1=true := grid_sound _ _ _ coordProof_18_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_18_0_2 : checkFamily fixed_18_0 2=true := grid_sound _ _ _ coordProof_18_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_18_0_3 : checkFamily fixed_18_0 3=true := grid_sound _ _ _ coordProof_18_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_18_0_4 : checkFamily fixed_18_0 4=true := grid_sound _ _ _ coordProof_18_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_18_0 (d : ℕ) (dl : d<100) : checkTail fixed_18_0 d=true := by
  refine family_tail_check _ valid_18_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_18_0_0
  · exact family_18_0_1
  · exact family_18_0_2
  · exact family_18_0_3
  · exact family_18_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_19_0_0 : checkFamily fixed_19_0 0=true := grid_sound _ _ _ coordProof_19_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_19_0_1 : checkFamily fixed_19_0 1=true := grid_sound _ _ _ coordProof_19_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_19_0_2 : checkFamily fixed_19_0 2=true := grid_sound _ _ _ coordProof_19_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_19_0_3 : checkFamily fixed_19_0 3=true := grid_sound _ _ _ coordProof_19_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_19_0_4 : checkFamily fixed_19_0 4=true := grid_sound _ _ _ coordProof_19_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_19_0 (d : ℕ) (dl : d<100) : checkTail fixed_19_0 d=true := by
  refine family_tail_check _ valid_19_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_19_0_0
  · exact family_19_0_1
  · exact family_19_0_2
  · exact family_19_0_3
  · exact family_19_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation

def band_20_1 : Band := ⟨20,20,1,
  (.node ⟨10,5,.minimumGap,(-1)⟩ (.node ⟨10,5,(.rows 4 19),(-1)⟩ (.node ⟨10,5,(.rows 4 9),(-1)⟩ (.node ⟨1,1,(.rows (-2) (-1)),0⟩ (.leaf 1) (.leaf 0)) (.leaf 0)) (.node ⟨10,5,(.rows 0 19),0⟩ (.node ⟨10,5,(.rows (-10) 4),0⟩ (.leaf 0) (.node ⟨10,5,(.rows 0 18),(-1)⟩ (.leaf 0) (.node ⟨10,2,(.rows 0 18),(-1)⟩ (.leaf 0) (.node ⟨10,1,(.rows (-7) 6),0⟩ (.node ⟨10,1,(.rows (-19) 2),0⟩ (.node ⟨10,1,(.rows (-2) 2),(-1)⟩ (.leaf 0) (.node ⟨1,1,(.rows (-2) 1),(-1)⟩ (.leaf 0) (.node ⟨1,1,(.rows (-2) (-1)),0⟩ (.node ⟨1,1,(.rows (-2) (-1)),(-1)⟩ (.leaf 0) (.node ⟨1,3,(.rows (-2) (-1)),(-1)⟩ (.leaf 0) (.leaf 1))) (.leaf 0)))) (.leaf 0)) (.leaf 0))))) (.leaf 0))) (.node ⟨1,1,.minimumGap,0⟩ (.leaf 1) (.leaf 0)))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_0 : ∀ t : Fin 10, checkTail band_20_1 (0+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_10 : ∀ t : Fin 10, checkTail band_20_1 (10+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_20 : ∀ t : Fin 10, checkTail band_20_1 (20+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_30 : ∀ t : Fin 10, checkTail band_20_1 (30+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_40 : ∀ t : Fin 10, checkTail band_20_1 (40+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_50 : ∀ t : Fin 10, checkTail band_20_1 (50+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_60 : ∀ t : Fin 10, checkTail band_20_1 (60+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_70 : ∀ t : Fin 10, checkTail band_20_1 (70+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_80 : ∀ t : Fin 10, checkTail band_20_1 (80+t.val)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem row20_1_90 : ∀ t : Fin 10, checkTail band_20_1 (90+t.val)=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem chart_20_1 (t : ℕ) (tl : t<100) : checkTail band_20_1 t=true := by
  let v:=t/10
  have lim : v<10 := by dsimp [v]; omega
  by_cases e : v=0
  · have h:=row20_1_0 ⟨t%10,by omega⟩
    have pos : 0+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=1
  · have h:=row20_1_10 ⟨t%10,by omega⟩
    have pos : 10+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=2
  · have h:=row20_1_20 ⟨t%10,by omega⟩
    have pos : 20+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=3
  · have h:=row20_1_30 ⟨t%10,by omega⟩
    have pos : 30+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=4
  · have h:=row20_1_40 ⟨t%10,by omega⟩
    have pos : 40+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=5
  · have h:=row20_1_50 ⟨t%10,by omega⟩
    have pos : 50+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=6
  · have h:=row20_1_60 ⟨t%10,by omega⟩
    have pos : 60+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=7
  · have h:=row20_1_70 ⟨t%10,by omega⟩
    have pos : 70+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=8
  · have h:=row20_1_80 ⟨t%10,by omega⟩
    have pos : 80+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  by_cases e : v=9
  · have h:=row20_1_90 ⟨t%10,by omega⟩
    have pos : 90+t%10=t := by dsimp [v] at e; omega
    exact pos ▸ h
  omega

end DecimalSeparation

end

section

namespace DecimalSeparation
theorem packedChart_20_1 (d : ℕ) (dl : d<100) : checkTail fixed_20_1 d=true := chart_20_1 d dl
end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_20_2_0 : checkFamily fixed_20_2 0=true := grid_sound _ _ _ coordProof_20_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_20_2_1 : checkFamily fixed_20_2 1=true := grid_sound _ _ _ coordProof_20_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_20_2_2 : checkFamily fixed_20_2 2=true := grid_sound _ _ _ coordProof_20_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_20_2_3 : checkFamily fixed_20_2 3=true := grid_sound _ _ _ coordProof_20_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_20_2_4 : checkFamily fixed_20_2 4=true := grid_sound _ _ _ coordProof_20_2 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_20_2 (d : ℕ) (dl : d<100) : checkTail fixed_20_2 d=true := by
  refine family_tail_check _ valid_20_2 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_20_2_0
  · exact family_20_2_1
  · exact family_20_2_2
  · exact family_20_2_3
  · exact family_20_2_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_21_0_0 : checkFamily fixed_21_0 0=true := grid_sound _ _ _ coordProof_21_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_21_0_1 : checkFamily fixed_21_0 1=true := grid_sound _ _ _ coordProof_21_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_21_0_2 : checkFamily fixed_21_0 2=true := grid_sound _ _ _ coordProof_21_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_21_0_3 : checkFamily fixed_21_0 3=true := grid_sound _ _ _ coordProof_21_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_21_0_4 : checkFamily fixed_21_0 4=true := grid_sound _ _ _ coordProof_21_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_21_0 (d : ℕ) (dl : d<100) : checkTail fixed_21_0 d=true := by
  refine family_tail_check _ valid_21_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_21_0_0
  · exact family_21_0_1
  · exact family_21_0_2
  · exact family_21_0_3
  · exact family_21_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_24_0_0 : checkFamily fixed_24_0 0=true := grid_sound _ _ _ coordProof_24_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_24_0_1 : checkFamily fixed_24_0 1=true := grid_sound _ _ _ coordProof_24_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_24_0_2 : checkFamily fixed_24_0 2=true := grid_sound _ _ _ coordProof_24_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_24_0_3 : checkFamily fixed_24_0 3=true := grid_sound _ _ _ coordProof_24_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_24_0_4 : checkFamily fixed_24_0 4=true := grid_sound _ _ _ coordProof_24_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_24_0 (d : ℕ) (dl : d<100) : checkTail fixed_24_0 d=true := by
  refine family_tail_check _ valid_24_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_24_0_0
  · exact family_24_0_1
  · exact family_24_0_2
  · exact family_24_0_3
  · exact family_24_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_28_0_0 : checkFamily fixed_28_0 0=true := grid_sound _ _ _ coordProof_28_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_28_0_1 : checkFamily fixed_28_0 1=true := grid_sound _ _ _ coordProof_28_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_28_0_2 : checkFamily fixed_28_0 2=true := grid_sound _ _ _ coordProof_28_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_28_0_3 : checkFamily fixed_28_0 3=true := grid_sound _ _ _ coordProof_28_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_28_0_4 : checkFamily fixed_28_0 4=true := grid_sound _ _ _ coordProof_28_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_28_0 (d : ℕ) (dl : d<100) : checkTail fixed_28_0 d=true := by
  refine family_tail_check _ valid_28_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_28_0_0
  · exact family_28_0_1
  · exact family_28_0_2
  · exact family_28_0_3
  · exact family_28_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_33_0_0 : checkFamily fixed_33_0 0=true := grid_sound _ _ _ coordProof_33_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_33_0_1 : checkFamily fixed_33_0 1=true := grid_sound _ _ _ coordProof_33_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_33_0_2 : checkFamily fixed_33_0 2=true := grid_sound _ _ _ coordProof_33_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_33_0_3 : checkFamily fixed_33_0 3=true := grid_sound _ _ _ coordProof_33_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_33_0_4 : checkFamily fixed_33_0 4=true := grid_sound _ _ _ coordProof_33_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_33_0 (d : ℕ) (dl : d<100) : checkTail fixed_33_0 d=true := by
  refine family_tail_check _ valid_33_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_33_0_0
  · exact family_33_0_1
  · exact family_33_0_2
  · exact family_33_0_3
  · exact family_33_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_38_0_0 : checkFamily fixed_38_0 0=true := grid_sound _ _ _ coordProof_38_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_38_0_1 : checkFamily fixed_38_0 1=true := grid_sound _ _ _ coordProof_38_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_38_0_2 : checkFamily fixed_38_0 2=true := grid_sound _ _ _ coordProof_38_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_38_0_3 : checkFamily fixed_38_0 3=true := grid_sound _ _ _ coordProof_38_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_38_0_4 : checkFamily fixed_38_0 4=true := grid_sound _ _ _ coordProof_38_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_38_0 (d : ℕ) (dl : d<100) : checkTail fixed_38_0 d=true := by
  refine family_tail_check _ valid_38_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_38_0_0
  · exact family_38_0_1
  · exact family_38_0_2
  · exact family_38_0_3
  · exact family_38_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_39_0_0 : checkFamily fixed_39_0 0=true := grid_sound _ _ _ coordProof_39_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_39_0_1 : checkFamily fixed_39_0 1=true := grid_sound _ _ _ coordProof_39_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_39_0_2 : checkFamily fixed_39_0 2=true := grid_sound _ _ _ coordProof_39_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_39_0_3 : checkFamily fixed_39_0 3=true := grid_sound _ _ _ coordProof_39_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_39_0_4 : checkFamily fixed_39_0 4=true := grid_sound _ _ _ coordProof_39_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_39_0 (d : ℕ) (dl : d<100) : checkTail fixed_39_0 d=true := by
  refine family_tail_check _ valid_39_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_39_0_0
  · exact family_39_0_1
  · exact family_39_0_2
  · exact family_39_0_3
  · exact family_39_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation

def checkBlock (g : Band) (family start width : ℕ) : Bool :=
  let ones:=words (tailCount family) (fun _ => 1)
  let r:=packedRays g.low family
  (List.range width).all fun j =>
    let sector:=start+j
    if g.high<sector ∨ (g.kind=1 ∧ sector<10) then true else
    sectorOffsets.all fun off =>
      runWords r ones family (sector*60+off) (isUpper g sector (familyTail family 0)) g.tree (fullLanes ones)

theorem assembleBlocks (g : Band) (family width : ℕ) (pos : 0<width)
    (checked : ∀ j : Fin (g.high/width+1), checkBlock g family (j.val*width) width=true) :
    checkFamily g family=true := by
  simp only [checkFamily,List.all_eq_true]
  intro sector inside
  have limit : sector ≤ g.high := by have h:=List.mem_range.mp inside; omega
  have jl : sector/width < g.high/width+1 := Nat.lt_succ_of_le (Nat.div_le_div_right limit)
  have sel:=checked ⟨sector/width,jl⟩
  simp only [checkBlock,List.all_eq_true] at sel
  have item:=sel (sector%width) (List.mem_range.mpr (Nat.mod_lt _ pos))
  have recover : sector/width*width+sector%width=sector := Nat.div_add_mod' sector width
  simp only [recover,not_lt.mpr limit,false_or] at item
  by_cases drop : g.kind=1 ∧ sector<10
  · simp [drop]
  simpa only [if_neg drop,List.all_eq_true] using item

def chunkCells (g : Band) (family start width : ℕ) : List (Bool × ℕ) :=
  (List.range width).flatMap fun j =>
    let sector:=start+j
    if g.high<sector ∨ (g.kind=1 ∧ sector<10) then [] else
      sectorOffsets.map fun off => (isUpper g sector (familyTail family 0),sector*60+off)

def chunkCheck (g : Band) (family start width : ℕ) (ds : List ℕ) : Bool :=
  let ones := words (tailCount family) fun _ => 1
  let r := packedRays g.low family
  allSlots (fun a b => a.1 == b.1 && sameSlot ds a.2 b.2)
    (fun v => runWords r ones family v.2 v.1 g.tree (fullLanes ones)) none (chunkCells g family start width)

theorem chunk_sound (g : Band) (family start width : ℕ) (ds : List ℕ)
    (complete : ∀ d ∈ coords g.tree, d ∈ ds)
    (pass : chunkCheck g family start width ds = true) : checkBlock g family start width = true := by
  let ones := words (tailCount family) fun _ => 1
  let r := packedRays g.low family
  let valid (v : Bool × ℕ) := runWords r ones family v.2 v.1 g.tree (fullLanes ones)
  let same (a b : Bool × ℕ) := a.1 == b.1 && sameSlot ds a.2 b.2
  have rel (x y) (h : same x y = true) : valid x = valid y := by
    simp only [same,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨he,hs⟩ := h
    dsimp [valid];rw [he]
    apply same_run
    intro d hd
    exact beq_iff_eq.mp ((List.all_eq_true.mp hs) d (complete d hd))
  have ok := allSlots_sound same valid rel none (chunkCells g family start width) (by simp) pass
  simp only [checkBlock,List.all_eq_true]
  intro j hj
  split <;> rename_i h
  · rfl
  apply List.all_eq_true.mpr
  intro off ho
  apply ok (isUpper g (start+j) (familyTail family 0),(start+j)*60+off)
  apply List.mem_flatMap.mpr
  refine ⟨j,hj,?_⟩
  simp only [if_neg h,List.mem_map]
  exact ⟨off,ho,rfl⟩

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_0 : checkBlock fixed_40_0 0 0 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_1 : checkBlock fixed_40_0 0 8 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_2 : checkBlock fixed_40_0 0 16 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_3 : checkBlock fixed_40_0 0 24 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_4 : checkBlock fixed_40_0 0 32 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_0_5 : checkBlock fixed_40_0 0 40 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_40_0_0 : checkFamily fixed_40_0 0=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 6, _
  intro j
  fin_cases j
  · exact block_40_0_0_0
  · exact block_40_0_0_1
  · exact block_40_0_0_2
  · exact block_40_0_0_3
  · exact block_40_0_0_4
  · exact block_40_0_0_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_0 : checkBlock fixed_40_0 1 0 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_1 : checkBlock fixed_40_0 1 8 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_2 : checkBlock fixed_40_0 1 16 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_3 : checkBlock fixed_40_0 1 24 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_4 : checkBlock fixed_40_0 1 32 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_1_5 : checkBlock fixed_40_0 1 40 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_40_0_1 : checkFamily fixed_40_0 1=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 6, _
  intro j
  fin_cases j
  · exact block_40_0_1_0
  · exact block_40_0_1_1
  · exact block_40_0_1_2
  · exact block_40_0_1_3
  · exact block_40_0_1_4
  · exact block_40_0_1_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_0 : checkBlock fixed_40_0 2 0 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_1 : checkBlock fixed_40_0 2 8 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_2 : checkBlock fixed_40_0 2 16 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_3 : checkBlock fixed_40_0 2 24 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_4 : checkBlock fixed_40_0 2 32 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_2_5 : checkBlock fixed_40_0 2 40 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_40_0_2 : checkFamily fixed_40_0 2=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 6, _
  intro j
  fin_cases j
  · exact block_40_0_2_0
  · exact block_40_0_2_1
  · exact block_40_0_2_2
  · exact block_40_0_2_3
  · exact block_40_0_2_4
  · exact block_40_0_2_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_0 : checkBlock fixed_40_0 3 0 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_1 : checkBlock fixed_40_0 3 8 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_2 : checkBlock fixed_40_0 3 16 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_3 : checkBlock fixed_40_0 3 24 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_4 : checkBlock fixed_40_0 3 32 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_3_5 : checkBlock fixed_40_0 3 40 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_40_0_3 : checkFamily fixed_40_0 3=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 6, _
  intro j
  fin_cases j
  · exact block_40_0_3_0
  · exact block_40_0_3_1
  · exact block_40_0_3_2
  · exact block_40_0_3_3
  · exact block_40_0_3_4
  · exact block_40_0_3_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_0 : checkBlock fixed_40_0 4 0 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_1 : checkBlock fixed_40_0 4 8 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_2 : checkBlock fixed_40_0 4 16 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_3 : checkBlock fixed_40_0 4 24 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_4 : checkBlock fixed_40_0 4 32 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_40_0_4_5 : checkBlock fixed_40_0 4 40 8=true := chunk_sound _ _ _ _ _ coordProof_40_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_40_0_4 : checkFamily fixed_40_0 4=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 6, _
  intro j
  fin_cases j
  · exact block_40_0_4_0
  · exact block_40_0_4_1
  · exact block_40_0_4_2
  · exact block_40_0_4_3
  · exact block_40_0_4_4
  · exact block_40_0_4_5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_40_0 (d : ℕ) (dl : d<100) : checkTail fixed_40_0 d=true := by
  refine family_tail_check _ valid_40_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_40_0_0
  · exact family_40_0_1
  · exact family_40_0_2
  · exact family_40_0_3
  · exact family_40_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_48_0_0 : checkFamily fixed_48_0 0=true := grid_sound _ _ _ coordProof_48_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_48_0_1 : checkFamily fixed_48_0 1=true := grid_sound _ _ _ coordProof_48_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_48_0_2 : checkFamily fixed_48_0 2=true := grid_sound _ _ _ coordProof_48_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_48_0_3 : checkFamily fixed_48_0 3=true := grid_sound _ _ _ coordProof_48_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_48_0_4 : checkFamily fixed_48_0 4=true := grid_sound _ _ _ coordProof_48_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_48_0 (d : ℕ) (dl : d<100) : checkTail fixed_48_0 d=true := by
  refine family_tail_check _ valid_48_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_48_0_0
  · exact family_48_0_1
  · exact family_48_0_2
  · exact family_48_0_3
  · exact family_48_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_49_0_0 : checkFamily fixed_49_0 0=true := grid_sound _ _ _ coordProof_49_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_49_0_1 : checkFamily fixed_49_0 1=true := grid_sound _ _ _ coordProof_49_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_49_0_2 : checkFamily fixed_49_0 2=true := grid_sound _ _ _ coordProof_49_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_49_0_3 : checkFamily fixed_49_0 3=true := grid_sound _ _ _ coordProof_49_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_49_0_4 : checkFamily fixed_49_0 4=true := grid_sound _ _ _ coordProof_49_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_49_0 (d : ℕ) (dl : d<100) : checkTail fixed_49_0 d=true := by
  refine family_tail_check _ valid_49_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_49_0_0
  · exact family_49_0_1
  · exact family_49_0_2
  · exact family_49_0_3
  · exact family_49_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_0 : checkBlock fixed_50_1 0 0 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_1 : checkBlock fixed_50_1 0 6 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_2 : checkBlock fixed_50_1 0 12 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_3 : checkBlock fixed_50_1 0 18 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_4 : checkBlock fixed_50_1 0 24 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_5 : checkBlock fixed_50_1 0 30 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_6 : checkBlock fixed_50_1 0 36 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_7 : checkBlock fixed_50_1 0 42 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_8 : checkBlock fixed_50_1 0 48 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_0_9 : checkBlock fixed_50_1 0 54 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_1_0 : checkFamily fixed_50_1 0=true := by
  apply assembleBlocks _ _ 6 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_50_1_0_0
  · exact block_50_1_0_1
  · exact block_50_1_0_2
  · exact block_50_1_0_3
  · exact block_50_1_0_4
  · exact block_50_1_0_5
  · exact block_50_1_0_6
  · exact block_50_1_0_7
  · exact block_50_1_0_8
  · exact block_50_1_0_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_0 : checkBlock fixed_50_1 1 0 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_1 : checkBlock fixed_50_1 1 6 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_2 : checkBlock fixed_50_1 1 12 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_3 : checkBlock fixed_50_1 1 18 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_4 : checkBlock fixed_50_1 1 24 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_5 : checkBlock fixed_50_1 1 30 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_6 : checkBlock fixed_50_1 1 36 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_7 : checkBlock fixed_50_1 1 42 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_8 : checkBlock fixed_50_1 1 48 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_1_9 : checkBlock fixed_50_1 1 54 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_1_1 : checkFamily fixed_50_1 1=true := by
  apply assembleBlocks _ _ 6 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_50_1_1_0
  · exact block_50_1_1_1
  · exact block_50_1_1_2
  · exact block_50_1_1_3
  · exact block_50_1_1_4
  · exact block_50_1_1_5
  · exact block_50_1_1_6
  · exact block_50_1_1_7
  · exact block_50_1_1_8
  · exact block_50_1_1_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_0 : checkBlock fixed_50_1 2 0 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_1 : checkBlock fixed_50_1 2 6 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_2 : checkBlock fixed_50_1 2 12 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_3 : checkBlock fixed_50_1 2 18 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_4 : checkBlock fixed_50_1 2 24 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_5 : checkBlock fixed_50_1 2 30 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_6 : checkBlock fixed_50_1 2 36 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_7 : checkBlock fixed_50_1 2 42 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_8 : checkBlock fixed_50_1 2 48 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_2_9 : checkBlock fixed_50_1 2 54 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_1_2 : checkFamily fixed_50_1 2=true := by
  apply assembleBlocks _ _ 6 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_50_1_2_0
  · exact block_50_1_2_1
  · exact block_50_1_2_2
  · exact block_50_1_2_3
  · exact block_50_1_2_4
  · exact block_50_1_2_5
  · exact block_50_1_2_6
  · exact block_50_1_2_7
  · exact block_50_1_2_8
  · exact block_50_1_2_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_0 : checkBlock fixed_50_1 3 0 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_1 : checkBlock fixed_50_1 3 6 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_2 : checkBlock fixed_50_1 3 12 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_3 : checkBlock fixed_50_1 3 18 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_4 : checkBlock fixed_50_1 3 24 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_5 : checkBlock fixed_50_1 3 30 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_6 : checkBlock fixed_50_1 3 36 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_7 : checkBlock fixed_50_1 3 42 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_8 : checkBlock fixed_50_1 3 48 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_3_9 : checkBlock fixed_50_1 3 54 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_1_3 : checkFamily fixed_50_1 3=true := by
  apply assembleBlocks _ _ 6 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_50_1_3_0
  · exact block_50_1_3_1
  · exact block_50_1_3_2
  · exact block_50_1_3_3
  · exact block_50_1_3_4
  · exact block_50_1_3_5
  · exact block_50_1_3_6
  · exact block_50_1_3_7
  · exact block_50_1_3_8
  · exact block_50_1_3_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_0 : checkBlock fixed_50_1 4 0 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_1 : checkBlock fixed_50_1 4 6 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_2 : checkBlock fixed_50_1 4 12 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_3 : checkBlock fixed_50_1 4 18 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_4 : checkBlock fixed_50_1 4 24 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_5 : checkBlock fixed_50_1 4 30 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_6 : checkBlock fixed_50_1 4 36 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_7 : checkBlock fixed_50_1 4 42 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_8 : checkBlock fixed_50_1 4 48 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_1_4_9 : checkBlock fixed_50_1 4 54 6=true := chunk_sound _ _ _ _ _ coordProof_50_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_1_4 : checkFamily fixed_50_1 4=true := by
  apply assembleBlocks _ _ 6 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_50_1_4_0
  · exact block_50_1_4_1
  · exact block_50_1_4_2
  · exact block_50_1_4_3
  · exact block_50_1_4_4
  · exact block_50_1_4_5
  · exact block_50_1_4_6
  · exact block_50_1_4_7
  · exact block_50_1_4_8
  · exact block_50_1_4_9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_50_1 (d : ℕ) (dl : d<100) : checkTail fixed_50_1 d=true := by
  refine family_tail_check _ valid_50_1 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_50_1_0
  · exact family_50_1_1
  · exact family_50_1_2
  · exact family_50_1_3
  · exact family_50_1_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_0 : checkBlock fixed_50_2 0 0 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_1 : checkBlock fixed_50_2 0 8 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_2 : checkBlock fixed_50_2 0 16 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_3 : checkBlock fixed_50_2 0 24 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_4 : checkBlock fixed_50_2 0 32 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_5 : checkBlock fixed_50_2 0 40 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_6 : checkBlock fixed_50_2 0 48 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_0_7 : checkBlock fixed_50_2 0 56 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_2_0 : checkFamily fixed_50_2 0=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 8, _
  intro j
  fin_cases j
  · exact block_50_2_0_0
  · exact block_50_2_0_1
  · exact block_50_2_0_2
  · exact block_50_2_0_3
  · exact block_50_2_0_4
  · exact block_50_2_0_5
  · exact block_50_2_0_6
  · exact block_50_2_0_7
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_0 : checkBlock fixed_50_2 1 0 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_1 : checkBlock fixed_50_2 1 8 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_2 : checkBlock fixed_50_2 1 16 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_3 : checkBlock fixed_50_2 1 24 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_4 : checkBlock fixed_50_2 1 32 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_5 : checkBlock fixed_50_2 1 40 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_6 : checkBlock fixed_50_2 1 48 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_1_7 : checkBlock fixed_50_2 1 56 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_2_1 : checkFamily fixed_50_2 1=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 8, _
  intro j
  fin_cases j
  · exact block_50_2_1_0
  · exact block_50_2_1_1
  · exact block_50_2_1_2
  · exact block_50_2_1_3
  · exact block_50_2_1_4
  · exact block_50_2_1_5
  · exact block_50_2_1_6
  · exact block_50_2_1_7
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_0 : checkBlock fixed_50_2 2 0 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_1 : checkBlock fixed_50_2 2 8 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_2 : checkBlock fixed_50_2 2 16 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_3 : checkBlock fixed_50_2 2 24 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_4 : checkBlock fixed_50_2 2 32 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_5 : checkBlock fixed_50_2 2 40 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_6 : checkBlock fixed_50_2 2 48 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_2_7 : checkBlock fixed_50_2 2 56 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_2_2 : checkFamily fixed_50_2 2=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 8, _
  intro j
  fin_cases j
  · exact block_50_2_2_0
  · exact block_50_2_2_1
  · exact block_50_2_2_2
  · exact block_50_2_2_3
  · exact block_50_2_2_4
  · exact block_50_2_2_5
  · exact block_50_2_2_6
  · exact block_50_2_2_7
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_0 : checkBlock fixed_50_2 3 0 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_1 : checkBlock fixed_50_2 3 8 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_2 : checkBlock fixed_50_2 3 16 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_3 : checkBlock fixed_50_2 3 24 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_4 : checkBlock fixed_50_2 3 32 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_5 : checkBlock fixed_50_2 3 40 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_6 : checkBlock fixed_50_2 3 48 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_3_7 : checkBlock fixed_50_2 3 56 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_2_3 : checkFamily fixed_50_2 3=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 8, _
  intro j
  fin_cases j
  · exact block_50_2_3_0
  · exact block_50_2_3_1
  · exact block_50_2_3_2
  · exact block_50_2_3_3
  · exact block_50_2_3_4
  · exact block_50_2_3_5
  · exact block_50_2_3_6
  · exact block_50_2_3_7
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_0 : checkBlock fixed_50_2 4 0 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_1 : checkBlock fixed_50_2 4 8 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_2 : checkBlock fixed_50_2 4 16 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_3 : checkBlock fixed_50_2 4 24 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_4 : checkBlock fixed_50_2 4 32 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_5 : checkBlock fixed_50_2 4 40 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_6 : checkBlock fixed_50_2 4 48 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_50_2_4_7 : checkBlock fixed_50_2 4 56 8=true := chunk_sound _ _ _ _ _ coordProof_50_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_50_2_4 : checkFamily fixed_50_2 4=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 8, _
  intro j
  fin_cases j
  · exact block_50_2_4_0
  · exact block_50_2_4_1
  · exact block_50_2_4_2
  · exact block_50_2_4_3
  · exact block_50_2_4_4
  · exact block_50_2_4_5
  · exact block_50_2_4_6
  · exact block_50_2_4_7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_50_2 (d : ℕ) (dl : d<100) : checkTail fixed_50_2 d=true := by
  refine family_tail_check _ valid_50_2 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_50_2_0
  · exact family_50_2_1
  · exact family_50_2_2
  · exact family_50_2_3
  · exact family_50_2_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_58_0_0 : checkFamily fixed_58_0 0=true := grid_sound _ _ _ coordProof_58_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_58_0_1 : checkFamily fixed_58_0 1=true := grid_sound _ _ _ coordProof_58_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_58_0_2 : checkFamily fixed_58_0 2=true := grid_sound _ _ _ coordProof_58_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_58_0_3 : checkFamily fixed_58_0 3=true := grid_sound _ _ _ coordProof_58_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_58_0_4 : checkFamily fixed_58_0 4=true := grid_sound _ _ _ coordProof_58_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_58_0 (d : ℕ) (dl : d<100) : checkTail fixed_58_0 d=true := by
  refine family_tail_check _ valid_58_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_58_0_0
  · exact family_58_0_1
  · exact family_58_0_2
  · exact family_58_0_3
  · exact family_58_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_59_0_0 : checkFamily fixed_59_0 0=true := grid_sound _ _ _ coordProof_59_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_59_0_1 : checkFamily fixed_59_0 1=true := grid_sound _ _ _ coordProof_59_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_59_0_2 : checkFamily fixed_59_0 2=true := grid_sound _ _ _ coordProof_59_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_59_0_3 : checkFamily fixed_59_0 3=true := grid_sound _ _ _ coordProof_59_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_59_0_4 : checkFamily fixed_59_0 4=true := grid_sound _ _ _ coordProof_59_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_59_0 (d : ℕ) (dl : d<100) : checkTail fixed_59_0 d=true := by
  refine family_tail_check _ valid_59_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_59_0_0
  · exact family_59_0_1
  · exact family_59_0_2
  · exact family_59_0_3
  · exact family_59_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_0 : checkBlock fixed_60_0 0 0 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_1 : checkBlock fixed_60_0 0 8 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_2 : checkBlock fixed_60_0 0 16 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_3 : checkBlock fixed_60_0 0 24 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_4 : checkBlock fixed_60_0 0 32 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_5 : checkBlock fixed_60_0 0 40 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_6 : checkBlock fixed_60_0 0 48 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_7 : checkBlock fixed_60_0 0 56 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_8 : checkBlock fixed_60_0 0 64 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_0_9 : checkBlock fixed_60_0 0 72 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_60_0_0 : checkFamily fixed_60_0 0=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_60_0_0_0
  · exact block_60_0_0_1
  · exact block_60_0_0_2
  · exact block_60_0_0_3
  · exact block_60_0_0_4
  · exact block_60_0_0_5
  · exact block_60_0_0_6
  · exact block_60_0_0_7
  · exact block_60_0_0_8
  · exact block_60_0_0_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_0 : checkBlock fixed_60_0 1 0 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_1 : checkBlock fixed_60_0 1 8 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_2 : checkBlock fixed_60_0 1 16 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_3 : checkBlock fixed_60_0 1 24 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_4 : checkBlock fixed_60_0 1 32 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_5 : checkBlock fixed_60_0 1 40 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_6 : checkBlock fixed_60_0 1 48 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_7 : checkBlock fixed_60_0 1 56 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_8 : checkBlock fixed_60_0 1 64 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_1_9 : checkBlock fixed_60_0 1 72 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_60_0_1 : checkFamily fixed_60_0 1=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_60_0_1_0
  · exact block_60_0_1_1
  · exact block_60_0_1_2
  · exact block_60_0_1_3
  · exact block_60_0_1_4
  · exact block_60_0_1_5
  · exact block_60_0_1_6
  · exact block_60_0_1_7
  · exact block_60_0_1_8
  · exact block_60_0_1_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_0 : checkBlock fixed_60_0 2 0 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_1 : checkBlock fixed_60_0 2 8 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_2 : checkBlock fixed_60_0 2 16 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_3 : checkBlock fixed_60_0 2 24 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_4 : checkBlock fixed_60_0 2 32 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_5 : checkBlock fixed_60_0 2 40 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_6 : checkBlock fixed_60_0 2 48 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_7 : checkBlock fixed_60_0 2 56 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_8 : checkBlock fixed_60_0 2 64 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_2_9 : checkBlock fixed_60_0 2 72 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_60_0_2 : checkFamily fixed_60_0 2=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_60_0_2_0
  · exact block_60_0_2_1
  · exact block_60_0_2_2
  · exact block_60_0_2_3
  · exact block_60_0_2_4
  · exact block_60_0_2_5
  · exact block_60_0_2_6
  · exact block_60_0_2_7
  · exact block_60_0_2_8
  · exact block_60_0_2_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_0 : checkBlock fixed_60_0 3 0 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_1 : checkBlock fixed_60_0 3 8 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_2 : checkBlock fixed_60_0 3 16 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_3 : checkBlock fixed_60_0 3 24 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_4 : checkBlock fixed_60_0 3 32 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_5 : checkBlock fixed_60_0 3 40 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_6 : checkBlock fixed_60_0 3 48 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_7 : checkBlock fixed_60_0 3 56 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_8 : checkBlock fixed_60_0 3 64 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_3_9 : checkBlock fixed_60_0 3 72 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_60_0_3 : checkFamily fixed_60_0 3=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_60_0_3_0
  · exact block_60_0_3_1
  · exact block_60_0_3_2
  · exact block_60_0_3_3
  · exact block_60_0_3_4
  · exact block_60_0_3_5
  · exact block_60_0_3_6
  · exact block_60_0_3_7
  · exact block_60_0_3_8
  · exact block_60_0_3_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_0 : checkBlock fixed_60_0 4 0 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_1 : checkBlock fixed_60_0 4 8 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_2 : checkBlock fixed_60_0 4 16 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_3 : checkBlock fixed_60_0 4 24 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_4 : checkBlock fixed_60_0 4 32 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_5 : checkBlock fixed_60_0 4 40 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_6 : checkBlock fixed_60_0 4 48 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_7 : checkBlock fixed_60_0 4 56 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_8 : checkBlock fixed_60_0 4 64 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_60_0_4_9 : checkBlock fixed_60_0 4 72 8=true := chunk_sound _ _ _ _ _ coordProof_60_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_60_0_4 : checkFamily fixed_60_0 4=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 10, _
  intro j
  fin_cases j
  · exact block_60_0_4_0
  · exact block_60_0_4_1
  · exact block_60_0_4_2
  · exact block_60_0_4_3
  · exact block_60_0_4_4
  · exact block_60_0_4_5
  · exact block_60_0_4_6
  · exact block_60_0_4_7
  · exact block_60_0_4_8
  · exact block_60_0_4_9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_60_0 (d : ℕ) (dl : d<100) : checkTail fixed_60_0 d=true := by
  refine family_tail_check _ valid_60_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_60_0_0
  · exact family_60_0_1
  · exact family_60_0_2
  · exact family_60_0_3
  · exact family_60_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_75_0_0 : checkFamily fixed_75_0 0=true := grid_sound _ _ _ coordProof_75_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_75_0_1 : checkFamily fixed_75_0 1=true := grid_sound _ _ _ coordProof_75_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_75_0_2 : checkFamily fixed_75_0 2=true := grid_sound _ _ _ coordProof_75_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_75_0_3 : checkFamily fixed_75_0 3=true := grid_sound _ _ _ coordProof_75_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_75_0_4 : checkFamily fixed_75_0 4=true := grid_sound _ _ _ coordProof_75_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_75_0 (d : ℕ) (dl : d<100) : checkTail fixed_75_0 d=true := by
  refine family_tail_check _ valid_75_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_75_0_0
  · exact family_75_0_1
  · exact family_75_0_2
  · exact family_75_0_3
  · exact family_75_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_78_0_0 : checkFamily fixed_78_0 0=true := grid_sound _ _ _ coordProof_78_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_78_0_1 : checkFamily fixed_78_0 1=true := grid_sound _ _ _ coordProof_78_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_78_0_2 : checkFamily fixed_78_0 2=true := grid_sound _ _ _ coordProof_78_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_78_0_3 : checkFamily fixed_78_0 3=true := grid_sound _ _ _ coordProof_78_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_78_0_4 : checkFamily fixed_78_0 4=true := grid_sound _ _ _ coordProof_78_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_78_0 (d : ℕ) (dl : d<100) : checkTail fixed_78_0 d=true := by
  refine family_tail_check _ valid_78_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_78_0_0
  · exact family_78_0_1
  · exact family_78_0_2
  · exact family_78_0_3
  · exact family_78_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_79_0_0 : checkFamily fixed_79_0 0=true := grid_sound _ _ _ coordProof_79_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_79_0_1 : checkFamily fixed_79_0 1=true := grid_sound _ _ _ coordProof_79_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_79_0_2 : checkFamily fixed_79_0 2=true := grid_sound _ _ _ coordProof_79_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_79_0_3 : checkFamily fixed_79_0 3=true := grid_sound _ _ _ coordProof_79_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_79_0_4 : checkFamily fixed_79_0 4=true := grid_sound _ _ _ coordProof_79_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_79_0 (d : ℕ) (dl : d<100) : checkTail fixed_79_0 d=true := by
  refine family_tail_check _ valid_79_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_79_0_0
  · exact family_79_0_1
  · exact family_79_0_2
  · exact family_79_0_3
  · exact family_79_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_0 : checkBlock fixed_80_0 0 0 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_1 : checkBlock fixed_80_0 0 8 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_2 : checkBlock fixed_80_0 0 16 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_3 : checkBlock fixed_80_0 0 24 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_4 : checkBlock fixed_80_0 0 32 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_5 : checkBlock fixed_80_0 0 40 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_6 : checkBlock fixed_80_0 0 48 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_7 : checkBlock fixed_80_0 0 56 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_8 : checkBlock fixed_80_0 0 64 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_9 : checkBlock fixed_80_0 0 72 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_0_10 : checkBlock fixed_80_0 0 80 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_80_0_0 : checkFamily fixed_80_0 0=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 11, _
  intro j
  fin_cases j
  · exact block_80_0_0_0
  · exact block_80_0_0_1
  · exact block_80_0_0_2
  · exact block_80_0_0_3
  · exact block_80_0_0_4
  · exact block_80_0_0_5
  · exact block_80_0_0_6
  · exact block_80_0_0_7
  · exact block_80_0_0_8
  · exact block_80_0_0_9
  · exact block_80_0_0_10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_0 : checkBlock fixed_80_0 1 0 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_1 : checkBlock fixed_80_0 1 8 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_2 : checkBlock fixed_80_0 1 16 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_3 : checkBlock fixed_80_0 1 24 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_4 : checkBlock fixed_80_0 1 32 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_5 : checkBlock fixed_80_0 1 40 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_6 : checkBlock fixed_80_0 1 48 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_7 : checkBlock fixed_80_0 1 56 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_8 : checkBlock fixed_80_0 1 64 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_9 : checkBlock fixed_80_0 1 72 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_1_10 : checkBlock fixed_80_0 1 80 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_80_0_1 : checkFamily fixed_80_0 1=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 11, _
  intro j
  fin_cases j
  · exact block_80_0_1_0
  · exact block_80_0_1_1
  · exact block_80_0_1_2
  · exact block_80_0_1_3
  · exact block_80_0_1_4
  · exact block_80_0_1_5
  · exact block_80_0_1_6
  · exact block_80_0_1_7
  · exact block_80_0_1_8
  · exact block_80_0_1_9
  · exact block_80_0_1_10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_0 : checkBlock fixed_80_0 2 0 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_1 : checkBlock fixed_80_0 2 8 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_2 : checkBlock fixed_80_0 2 16 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_3 : checkBlock fixed_80_0 2 24 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_4 : checkBlock fixed_80_0 2 32 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_5 : checkBlock fixed_80_0 2 40 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_6 : checkBlock fixed_80_0 2 48 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_7 : checkBlock fixed_80_0 2 56 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_8 : checkBlock fixed_80_0 2 64 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_9 : checkBlock fixed_80_0 2 72 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_2_10 : checkBlock fixed_80_0 2 80 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_80_0_2 : checkFamily fixed_80_0 2=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 11, _
  intro j
  fin_cases j
  · exact block_80_0_2_0
  · exact block_80_0_2_1
  · exact block_80_0_2_2
  · exact block_80_0_2_3
  · exact block_80_0_2_4
  · exact block_80_0_2_5
  · exact block_80_0_2_6
  · exact block_80_0_2_7
  · exact block_80_0_2_8
  · exact block_80_0_2_9
  · exact block_80_0_2_10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_0 : checkBlock fixed_80_0 3 0 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_1 : checkBlock fixed_80_0 3 8 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_2 : checkBlock fixed_80_0 3 16 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_3 : checkBlock fixed_80_0 3 24 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_4 : checkBlock fixed_80_0 3 32 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_5 : checkBlock fixed_80_0 3 40 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_6 : checkBlock fixed_80_0 3 48 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_7 : checkBlock fixed_80_0 3 56 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_8 : checkBlock fixed_80_0 3 64 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_9 : checkBlock fixed_80_0 3 72 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_3_10 : checkBlock fixed_80_0 3 80 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_80_0_3 : checkFamily fixed_80_0 3=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 11, _
  intro j
  fin_cases j
  · exact block_80_0_3_0
  · exact block_80_0_3_1
  · exact block_80_0_3_2
  · exact block_80_0_3_3
  · exact block_80_0_3_4
  · exact block_80_0_3_5
  · exact block_80_0_3_6
  · exact block_80_0_3_7
  · exact block_80_0_3_8
  · exact block_80_0_3_9
  · exact block_80_0_3_10
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_0 : checkBlock fixed_80_0 4 0 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_1 : checkBlock fixed_80_0 4 8 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_2 : checkBlock fixed_80_0 4 16 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_3 : checkBlock fixed_80_0 4 24 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_4 : checkBlock fixed_80_0 4 32 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_5 : checkBlock fixed_80_0 4 40 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_6 : checkBlock fixed_80_0 4 48 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_7 : checkBlock fixed_80_0 4 56 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_8 : checkBlock fixed_80_0 4 64 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_9 : checkBlock fixed_80_0 4 72 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem block_80_0_4_10 : checkBlock fixed_80_0 4 80 8=true := chunk_sound _ _ _ _ _ coordProof_80_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_80_0_4 : checkFamily fixed_80_0 4=true := by
  apply assembleBlocks _ _ 8 (by decide)
  change ∀ j : Fin 11, _
  intro j
  fin_cases j
  · exact block_80_0_4_0
  · exact block_80_0_4_1
  · exact block_80_0_4_2
  · exact block_80_0_4_3
  · exact block_80_0_4_4
  · exact block_80_0_4_5
  · exact block_80_0_4_6
  · exact block_80_0_4_7
  · exact block_80_0_4_8
  · exact block_80_0_4_9
  · exact block_80_0_4_10

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_80_0 (d : ℕ) (dl : d<100) : checkTail fixed_80_0 d=true := by
  refine family_tail_check _ valid_80_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_80_0_0
  · exact family_80_0_1
  · exact family_80_0_2
  · exact family_80_0_3
  · exact family_80_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_83_0_0 : checkFamily fixed_83_0 0=true := grid_sound _ _ _ coordProof_83_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_83_0_1 : checkFamily fixed_83_0 1=true := grid_sound _ _ _ coordProof_83_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_83_0_2 : checkFamily fixed_83_0 2=true := grid_sound _ _ _ coordProof_83_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_83_0_3 : checkFamily fixed_83_0 3=true := grid_sound _ _ _ coordProof_83_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_83_0_4 : checkFamily fixed_83_0 4=true := grid_sound _ _ _ coordProof_83_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_83_0 (d : ℕ) (dl : d<100) : checkTail fixed_83_0 d=true := by
  refine family_tail_check _ valid_83_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_83_0_0
  · exact family_83_0_1
  · exact family_83_0_2
  · exact family_83_0_3
  · exact family_83_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_85_0_0 : checkFamily fixed_85_0 0=true := grid_sound _ _ _ coordProof_85_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_85_0_1 : checkFamily fixed_85_0 1=true := grid_sound _ _ _ coordProof_85_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_85_0_2 : checkFamily fixed_85_0 2=true := grid_sound _ _ _ coordProof_85_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_85_0_3 : checkFamily fixed_85_0 3=true := grid_sound _ _ _ coordProof_85_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_85_0_4 : checkFamily fixed_85_0 4=true := grid_sound _ _ _ coordProof_85_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_85_0 (d : ℕ) (dl : d<100) : checkTail fixed_85_0 d=true := by
  refine family_tail_check _ valid_85_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_85_0_0
  · exact family_85_0_1
  · exact family_85_0_2
  · exact family_85_0_3
  · exact family_85_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_86_0_0 : checkFamily fixed_86_0 0=true := grid_sound _ _ _ coordProof_86_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_86_0_1 : checkFamily fixed_86_0 1=true := grid_sound _ _ _ coordProof_86_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_86_0_2 : checkFamily fixed_86_0 2=true := grid_sound _ _ _ coordProof_86_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_86_0_3 : checkFamily fixed_86_0 3=true := grid_sound _ _ _ coordProof_86_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_86_0_4 : checkFamily fixed_86_0 4=true := grid_sound _ _ _ coordProof_86_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_86_0 (d : ℕ) (dl : d<100) : checkTail fixed_86_0 d=true := by
  refine family_tail_check _ valid_86_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_86_0_0
  · exact family_86_0_1
  · exact family_86_0_2
  · exact family_86_0_3
  · exact family_86_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_87_0_0 : checkFamily fixed_87_0 0=true := grid_sound _ _ _ coordProof_87_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_87_0_1 : checkFamily fixed_87_0 1=true := grid_sound _ _ _ coordProof_87_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_87_0_2 : checkFamily fixed_87_0 2=true := grid_sound _ _ _ coordProof_87_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_87_0_3 : checkFamily fixed_87_0 3=true := grid_sound _ _ _ coordProof_87_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_87_0_4 : checkFamily fixed_87_0 4=true := grid_sound _ _ _ coordProof_87_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_87_0 (d : ℕ) (dl : d<100) : checkTail fixed_87_0 d=true := by
  refine family_tail_check _ valid_87_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_87_0_0
  · exact family_87_0_1
  · exact family_87_0_2
  · exact family_87_0_3
  · exact family_87_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_88_0_0 : checkFamily fixed_88_0 0=true := grid_sound _ _ _ coordProof_88_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_88_0_1 : checkFamily fixed_88_0 1=true := grid_sound _ _ _ coordProof_88_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_88_0_2 : checkFamily fixed_88_0 2=true := grid_sound _ _ _ coordProof_88_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_88_0_3 : checkFamily fixed_88_0 3=true := grid_sound _ _ _ coordProof_88_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_88_0_4 : checkFamily fixed_88_0 4=true := grid_sound _ _ _ coordProof_88_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_88_0 (d : ℕ) (dl : d<100) : checkTail fixed_88_0 d=true := by
  refine family_tail_check _ valid_88_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_88_0_0
  · exact family_88_0_1
  · exact family_88_0_2
  · exact family_88_0_3
  · exact family_88_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_89_0_0 : checkFamily fixed_89_0 0=true := grid_sound _ _ _ coordProof_89_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_89_0_1 : checkFamily fixed_89_0 1=true := grid_sound _ _ _ coordProof_89_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_89_0_2 : checkFamily fixed_89_0 2=true := grid_sound _ _ _ coordProof_89_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_89_0_3 : checkFamily fixed_89_0 3=true := grid_sound _ _ _ coordProof_89_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_89_0_4 : checkFamily fixed_89_0 4=true := grid_sound _ _ _ coordProof_89_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_89_0 (d : ℕ) (dl : d<100) : checkTail fixed_89_0 d=true := by
  refine family_tail_check _ valid_89_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_89_0_0
  · exact family_89_0_1
  · exact family_89_0_2
  · exact family_89_0_3
  · exact family_89_0_4

end DecimalSeparation

end

section

namespace DecimalSeparation


set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_96_0_0 : checkFamily fixed_96_0 0=true := grid_sound _ _ _ coordProof_96_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_96_0_1 : checkFamily fixed_96_0 1=true := grid_sound _ _ _ coordProof_96_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_96_0_2 : checkFamily fixed_96_0 2=true := grid_sound _ _ _ coordProof_96_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_96_0_3 : checkFamily fixed_96_0 3=true := grid_sound _ _ _ coordProof_96_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem family_96_0_4 : checkFamily fixed_96_0 4=true := grid_sound _ _ _ coordProof_96_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem packedChart_96_0 (d : ℕ) (dl : d<100) : checkTail fixed_96_0 d=true := by
  refine family_tail_check _ valid_96_0 ?_ d dl
  intro f fl
  interval_cases f
  · exact family_96_0_0
  · exact family_96_0_1
  · exact family_96_0_2
  · exact family_96_0_3
  · exact family_96_0_4

end DecimalSeparation

end

section

theorem OMA.solution : type_of% @OMA.S_mo_94765.main := by
  apply DecimalSeparation.strict_digit_bound
  apply DecimalSeparation.table_coverage
  intro i
  fin_cases i
  · exact DecimalSeparation.packedChart_10_0
  · exact DecimalSeparation.packedChart_18_0
  · exact DecimalSeparation.packedChart_19_0
  · exact DecimalSeparation.packedChart_20_1
  · exact DecimalSeparation.packedChart_20_2
  · exact DecimalSeparation.packedChart_21_0
  · exact DecimalSeparation.packedChart_24_0
  · exact DecimalSeparation.packedChart_28_0
  · exact DecimalSeparation.packedChart_33_0
  · exact DecimalSeparation.packedChart_38_0
  · exact DecimalSeparation.packedChart_39_0
  · exact DecimalSeparation.packedChart_40_0
  · exact DecimalSeparation.packedChart_48_0
  · exact DecimalSeparation.packedChart_49_0
  · exact DecimalSeparation.packedChart_50_1
  · exact DecimalSeparation.packedChart_50_2
  · exact DecimalSeparation.packedChart_58_0
  · exact DecimalSeparation.packedChart_59_0
  · exact DecimalSeparation.packedChart_60_0
  · exact DecimalSeparation.packedChart_75_0
  · exact DecimalSeparation.packedChart_78_0
  · exact DecimalSeparation.packedChart_79_0
  · exact DecimalSeparation.packedChart_80_0
  · exact DecimalSeparation.packedChart_83_0
  · exact DecimalSeparation.packedChart_85_0
  · exact DecimalSeparation.packedChart_86_0
  · exact DecimalSeparation.packedChart_87_0
  · exact DecimalSeparation.packedChart_88_0
  · exact DecimalSeparation.packedChart_89_0
  · exact DecimalSeparation.packedChart_96_0

end
