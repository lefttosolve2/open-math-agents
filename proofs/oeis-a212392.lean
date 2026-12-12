import OMAStatements.S_oeis_a212392
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Conjectures.SeriesFixedPoint
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Agree (n : ℕ) (a b : R⟦X⟧) := X^n ∣ a-b

theorem q0 (n : ℕ) (a b : R⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a=coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

def q1 (f : R⟦X⟧ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => f (q1 f n)

def limit (f : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := mk fun n => coeff n (q1 f (n+1))

def q2 (f : R⟦X⟧ → R⟦X⟧) := ∀ n a b, Agree n a b → Agree (n+1) (f a) (f b)

private theorem q3 {f : R⟦X⟧ → R⟦X⟧} (hf : q2 f) (n : ℕ) :
    Agree n (q1 f n) (q1 f (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact hf n _ _ h

private theorem close {f : R⟦X⟧ → R⟦X⟧} (hf : q2 f) (n : ℕ) :
    Agree n (q1 f n) (limit f) := by
  apply (q0 ..).mpr
  intro i hi
  rw [limit,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((q0 ..).mp (q3 hf n)) i hn).symm.trans ih

theorem fixed {f : R⟦X⟧ → R⟦X⟧} (hf : q2 f) : limit f=f (limit f) := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (q0 ..).mp (hf n _ _ (close hf n)) n (by omega)

theorem unique {f : R⟦X⟧ → R⟦X⟧} (hf : q2 f) {a : R⟦X⟧} (ha : a=f a) :
    a=limit f := by
  have h (n : ℕ) : Agree n a (limit f) := by
    induction n with
    | zero => simp [Agree]
    | succ n ih => simpa only [← ha, ← fixed hf] using hf n _ _ ih
  ext n
  exact (q0 ..).mp (h (n+1)) n (by omega)

end
end Conjectures.SeriesFixedPoint

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev q4 (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem q5 (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem q6 (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem q7 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring

theorem q8 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : q4 a) (hg : q4 g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem q9 {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem qa {a : PS R} (h : q4 a) {k : ℕ} (hk : 0<k) : q4 (a^k) := by
  simp only [q4,map_pow,h,zero_pow hk.ne']

theorem qb {n : ℕ} {a b : PS R} (h : Close n a b) (ha : q4 a) (hb : q4 b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact q8 (q9 h j) h (qa ha hj) hb

theorem qc (a f : PS R) (ha : q4 a) (n : ℕ) :
    coeff n (subst a f)=∑ j∈range (n+1),coeff j f*coeff n (a^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  have hb : Function.support (fun j => coeff j f • coeff n (a^j)) ⊆ (range (n+1) : Set ℕ) := by
    intro j hj
    by_contra h
    have lt : n<j := by change j∉range (n+1) at h; simp only [mem_range] at h; omega
    apply hj
    obtain ⟨p,ep⟩ := X_dvd_iff.mpr ha
    change coeff j f • coeff n (a^j)=0
    rw [ep,mul_pow,coeff_X_pow_mul',if_neg (by omega)]
    exact smul_zero _
  rw [finsum_eq_sum_of_support_subset _ hb]
  simp only [smul_eq_mul]

theorem qd {a : PS R} (ha : q4 a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,qc _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem qe {n : ℕ} {a b f g : PS R} (ha : q4 a) (hb : q4 b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (q5 ..).mpr
  intro k hk
  rw [qc _ _ ha,qc _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(q5 ..).mp fg j (by simp only [mem_range] at hj; omega),
    (q5 ..).mp (q9 ab j) k hk]

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def qf (m : ℕ) (c : ZMod m) (f : PS R) : Prop :=
  ∀ n : ℕ,(n:ZMod m)≠c → coeff n f=0

theorem qg (m : ℕ) (c : ZMod m) : qf m c (0:PS R) := by intro n _; simp
theorem qh (m : ℕ) : qf m 1 (X:PS R) := by
  intro n h; rw [coeff_X,if_neg (by rintro rfl; exact h (by simp))]
theorem qi (m : ℕ) : qf m 0 (1:PS R) := by
  intro n h; rw [coeff_one,if_neg (by rintro rfl; exact h (by simp))]
theorem qj {m : ℕ} {c : ZMod m} {a b : PS R} (ha : qf m c a) (hb : qf m c b) :
    qf m c (a+b) := by intro n h; simp [ha n h,hb n h]

theorem qk {m : ℕ} {c d : ZMod m} {a b : PS R} (h : qf m c a) (g : qf m d b) :
    qf m (c+d) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have e : i+j=n := mem_antidiagonal.mp hij
  by_cases h₀ : (i:ZMod m)=c
  · have h₁ : (j:ZMod m)≠d := fun k => hn (by rw [← e,Nat.cast_add,h₀,k])
    simp [g j h₁]
  · simp [h i h₀]

theorem ql {m : ℕ} {c : ZMod m} {a : PS R} (h : qf m c a) (k : ℕ) :
    qf m (c*k) (a^k) := by
  induction k with
  | zero => simpa using (qi (R:=R) m)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using qk ih h

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

theorem qm {a w e : PS R} (ha : q4 a) (hw : q4 w)
    (eq : e=w*subst a e) : e=0 := by
  have small (n : ℕ) : Close n e 0 := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have sub := qe ha ha (q6 n a) ih
      have zs : subst a (0:PS R)=0 := by
        rw [← coe_substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ha)]
        exact map_zero _
      rw [zs] at sub
      have p := q8 (q6 n w) sub hw (by simp [q4] : q4 (0:PS R))
      simpa only [mul_zero,← eq] using p
  ext n
  exact (q5 ..).mp (small (n+1)) n (by omega)

end
end Conjectures.Reversion

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def strip (f : PS R) := f-C (constantCoeff f)
theorem qn (f : PS R) : q4 (strip f) := by simp [strip,q4]
theorem qo {f : PS R} (h : q4 f) : strip f=f := by simp [strip,h]

theorem qp {n : ℕ} {f g : PS R} (h : Close n f g) : Close n (strip f) (strip g) := by
  apply (q5 ..).mpr
  intro j hj
  have a:=(q5 ..).mp h j hj
  have b:=(q5 ..).mp h 0 (by omega)
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at b
  simp [strip,a,b]

def inner (f : PS R) := X+subst f f
def step (b : ℕ) (f : PS R) := (inner (strip f))^b
def qq (b : ℕ) (f : PS R) := q4 f ∧ f=(inner f)^b

theorem qr {f : PS R} (hf : q4 f) : q4 (inner f) := by
  simp [inner,q4,qd hf,hf]

theorem qs {b : ℕ} (hb : 2≤b) : SeriesFixedPoint.q2 (step (R:=R) b) := by
  intro n f g h
  have eq:=qp h
  have a:=qe (qn f) (qn g) eq eq
  have c:=q7 (q6 n (X:PS R)) a
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  exact qb c (qr (qn f)) (qr (qn g)) j (by omega)

def qt (R : Type*) [CommRing R] (b : ℕ) : PS R := SeriesFixedPoint.limit (step b)

theorem qu {b : ℕ} (hb : 2≤b) : qq b (qt R b) := by
  have e:=SeriesFixedPoint.fixed (qs (R:=R) hb)
  change qt R b=step b (qt R b) at e
  have h : q4 (qt R b) := e ▸ qa (qr (qn _)) (by omega : 0<b)
  exact ⟨h,by simpa [step,qo h] using e⟩

theorem qv {b : ℕ} (hb : 2≤b) {f : PS R} (hf : qq b f) : f=qt R b := by
  apply SeriesFixedPoint.unique (qs hb)
  simpa [step,qo hf.1] using hf.2

theorem qw (φ : R →+* S) {b : ℕ} {f : PS R} (hf : qq b f) : qq b (map φ f) := by
  refine ⟨by rw [q4,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hf.1,map_zero],?_⟩
  have eq:=congrArg (map φ) hf.2
  have comp : map φ (subst f f)=subst (map φ f) (map φ f) := map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hf.1) f
  simpa only [inner,map_pow,map_add,map_X,comp] using eq

theorem qx {m : ℕ} {c d : ZMod m} {a f : PS R} (ha : q4 a)
    (sa : qf m c a) (sf : qf m d f) : qf m (c*d) (subst a f) := by
  intro n hn
  rw [qc _ _ ha]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : (j:ZMod m)=d
  · rw [(ql sa j) n (by simpa [e] using hn),mul_zero]
  · rw [sf j e,zero_mul]

theorem qy {b : ℕ} (hb : 2≤b) :
    qf (b*b-1) (b:ZMod (b*b-1)) (qt R b) := by
  let m:=b*b-1
  have mod : (b:ZMod m)*b=1 := by
    have z:=ZMod.natCast_self m
    have h : b*b=m+1 := by dsimp [m]; have := Nat.mul_self_le_mul_self hb; omega
    simpa only [← Nat.cast_mul,h,Nat.cast_add,z,Nat.cast_one,zero_add]
  have hstep (f : PS R) (hf : qf m (b:ZMod m) f) (vz : q4 f) :
      qf m (b:ZMod m) (step b f) := by
    have s:=qx vz hf hf
    rw [mod] at s
    simpa [step,qo vz,inner] using ql (qj (qh m) s) b
  have h (n : ℕ) : qf m (b:ZMod m) (SeriesFixedPoint.q1 (step b) n : PS R) ∧
      q4 (SeriesFixedPoint.q1 (step b) n : PS R) := by
    induction n with
    | zero => exact ⟨qg m (b:ZMod m),by simp [SeriesFixedPoint.q1,q4]⟩
    | succ n ih => exact ⟨hstep _ ih.1 ih.2,qa (qr (qn _)) (by omega : 0<b)⟩
  intro n hn
  simpa only [qt,SeriesFixedPoint.limit,coeff_mk] using (h (n+1)).1 n hn

end
end Conjectures.SelfComposition

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def force (b : ℕ) (a : PS R) : PS R := (inner a)^(b+1)-C ((b+1:ℕ):R)*a*subst a a

def qz (b : ℕ) (a f : PS R) : PS R := force b a + subst a (strip f)

theorem qA {b : ℕ} (hb : 2≤b) {a : PS R} (ha : qq b a) :
    SeriesFixedPoint.q2 (qz b a) := by
  have hs:=HasSubst.of_constantCoeff_zero' ha.1
  have ax : X^2∣a := by
    obtain ⟨p,ep⟩:=X_dvd_iff.mpr (qr ha.1)
    rw [ha.2,ep,mul_pow]
    exact (pow_dvd_pow X hb).trans (dvd_mul_right ..)
  intro n f g hg
  apply q7 (q6 _ _)
  cases n with
  | zero =>
    apply (q5 ..).mpr
    intro i hi
    have hz : i=0:=by omega
    simp only [hz,coeff_zero_eq_constantCoeff_apply,qd ha.1,qn]
  | succ n =>
    obtain ⟨v,hv⟩:=qp hg
    change X^(n+1+1)∣subst a (strip f)-subst a (strip g)
    rw [← subst_sub hs,hv,subst_mul hs,subst_pow hs,subst_X hs]
    have hd : (X^2)^(n+1)∣a^(n+1) := pow_dvd_pow_of_dvd ax _
    rw [← pow_mul] at hd
    exact (pow_dvd_pow X (by omega : n+1+1≤2*(n+1))).trans (hd.trans (dvd_mul_right ..))

theorem qB {b : ℕ} {a : PS R} (ha : q4 a) : q4 (force b a) := by
  simp [force,q4,qr ha,ha]

theorem qC {b : ℕ} (hb : 2≤b) {a : PS R} (ha : qq b a) :
    ∃ h : PS R, q4 h ∧ h=force b a+subst a h := by
  let h:=SeriesFixedPoint.limit (qz b a)
  have e : h=qz b a h := SeriesFixedPoint.fixed (qA hb ha)
  have vh : q4 h := by
    have hc:=congrArg constantCoeff e
    simpa only [qz,map_add,qB ha.1,qd ha.1,qn,add_zero] using hc
  exact ⟨h,vh,by simpa only [qz,qo vh] using e⟩

theorem qD {b : ℕ} (hb : 2≤b) {a h : PS R} (ha : qq b a)
    (eq : h=force b a+subst a h) : derivative R h=C ((b+1:ℕ):R)*a := by
  have hs:=HasSubst.of_constantCoeff_zero' ha.1
  have innerD : derivative R (inner a)=1+subst a (derivative R a)*derivative R a := by
    rw [inner,map_add,derivative_X,derivative_subst hs]
  have d:=congrArg (derivative R) eq
  simp only [force,map_add,map_sub,derivative_pow,derivative_subst hs,Derivation.leibniz,smul_eq_mul,
    derivative_C,mul_zero,add_zero,Nat.add_sub_cancel,innerD] at d
  rw [← ha.2] at d
  have c : C ((b+1:ℕ):R)=((b+1:ℕ):PS R) := by simp
  rw [c] at d ⊢
  apply sub_eq_zero.mp
  apply qm ha.1 (w:=derivative R a)
  · rw [ha.2,derivative_pow]
    simp only [q4,map_mul,map_pow,qr ha.1,zero_pow (by omega : b-1≠0),mul_zero,zero_mul]
  · rw [subst_sub hs,subst_mul hs,← c,subst_C,c]
    simp only [show (MvPowerSeries.C ((b+1:ℕ):R) : PS R)=((b+1:ℕ):PS R) from c]
    linear_combination d

theorem qE {b : ℕ} (hb : 2≤b) {a : PS ℤ} (ha : qq b a) (j : ℕ) :
    (((b-1)*j+1:ℕ):ℤ) ∣ coeff ((b*b-1)*j+b) a := by
  obtain ⟨h,_,eq⟩:=qC hb ha
  let n:=(b*b-1)*j+b
  have d:=congrArg (coeff n) (qD hb ha eq)
  rw [coeff_derivative,coeff_C_mul] at d
  have e : n+1=(b+1)*((b-1)*j+1) := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    dsimp [n]
    rw [show (s+1)*(s+1)=s*s+2*s+1 by ring,Nat.add_sub_cancel]
    ring
  have val : (n:ℤ)+1=((b+1:ℕ):ℤ)*(((b-1)*j+1:ℕ):ℤ) := by exact_mod_cast e
  refine ⟨coeff (n+1) h,?_⟩
  change coeff n a=_
  apply mul_left_cancel₀ (show ((b+1:ℕ):ℤ)≠0 by positivity)
  rw [← d,val];ring

end
end Conjectures.SelfComposition

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries

def degree (b j : ℕ) := (b*b-1)*j+b
def divisor (b j : ℕ) := (b-1)*j+1

def qF (b : ℕ) : Prop :=
  (∃! a : PS ℚ,qq b a) ∧
  ∀ a : PS ℚ,qq b a → ∃ z : PS ℤ,map (Int.castRingHom ℚ) z=a ∧
    (∀ n : ℕ,(n:ZMod (b*b-1))≠b → coeff n z=0) ∧
    ∀ j : ℕ,(divisor b j:ℤ)∣coeff (degree b j) z

theorem qG {b : ℕ} (hb : 2≤b) : qF b := by
  refine ⟨⟨qt ℚ b,qu hb,fun _ h => qv hb h⟩,?_⟩
  intro a ha
  let z:=qt ℤ b
  have hz : qq b z:=qu hb
  exact ⟨z,(qv hb (qw (Int.castRingHom ℚ) hz)).trans (qv hb ha).symm,
    qy hb,fun j => qE hb hz j⟩

end Conjectures.SelfComposition

namespace Conjectures.SelfComposition
open PowerSeries Reversion

theorem qH : (∃! a : PS ℚ,qq 2 a) ∧
    ∀ a : PS ℚ,qq 2 a → ∀ j : ℕ,∃ z : ℤ, coeff (3*j+2) a=((j+1:ℕ):ℚ)*z := by
  refine ⟨(qG (by decide : 2≤2)).1,?_⟩
  intro a ha j
  obtain ⟨s,hs,_,h⟩:=(qG (by decide : 2≤2)).2 a ha
  obtain ⟨z,hz⟩:=h j
  refine ⟨z,?_⟩
  rw [← hs,coeff_map]
  norm_num [degree,divisor] at hz
  simp only [Int.coe_castRingHom]
  exact_mod_cast hz

end Conjectures.SelfComposition

open Conjectures.SelfComposition in
theorem OMA.solution : type_of% @OMA.S_oeis_a212392.main := ⟨qH,fun _ hb => qG hb⟩
