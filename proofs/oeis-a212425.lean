import OMAStatements.S_oeis_a212425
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
theorem q8 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem q9 {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem qc {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : q4 a) (hg : q4 g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem qd {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem qe {a : PS R} (h : q4 a) {k : ℕ} (hk : 0<k) : q4 (a^k) := by
  simp only [q4,map_pow,h,zero_pow hk.ne']

theorem qf {n : ℕ} {a b : PS R} (h : Close n a b) (ha : q4 a) (hb : q4 b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact qc (qd h j) h (qe ha hj) hb

theorem qg (a f : PS R) (ha : q4 a) (n : ℕ) :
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

theorem qh {a : PS R} (ha : q4 a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,qg _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem qi {n : ℕ} {a b f g : PS R} (ha : q4 a) (hb : q4 b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (q5 ..).mpr
  intro k hk
  rw [qg _ _ ha,qg _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(q5 ..).mp fg j (by simp only [mem_range] at hj; omega),
    (q5 ..).mp (qd ab j) k hk]

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pair (R : Type*) [CommRing R] := PS R × PS R
def qj (p : Pair R) := q4 p.1 ∧ q4 p.2
def Near (n : ℕ) (p q : Pair R) := Close n p.1 q.1 ∧ Close n p.2 q.2

def step (k : ℕ) (p : Pair R) : Pair R :=
  let aa := subst p.1 p.1
  let ba := subst p.1 p.2
  (X+C ((k+1:ℕ):R)*(aa*ba^k), X^2-(p.1-X)^2+ba^(k+1))

theorem qk {p : Pair R} (h : qj p) (k : ℕ) : qj (step k p) := by
  obtain ⟨ha,hb⟩ := h
  simp [qj,q4,step,qh ha,ha,hb]

theorem ql {p q : Pair R} (hp : qj p) (hq : qj q) {n : ℕ}
    (a : Near n p q) {k : ℕ} (hk : 0<k) : Near (n+1) (step k p) (step k q) := by
  obtain ⟨pa,pb⟩ := hp
  obtain ⟨qa,qb⟩ := hq
  obtain ⟨h₁,h₂⟩ := a
  have aa:=qi pa qa h₁ h₁
  have ba:=qi pa qa h₁ h₂
  have ca : q4 (subst p.1 p.1) := (qh pa _).trans pa
  have cb : q4 (subst p.1 p.2) := (qh pa _).trans pb
  have db : q4 (subst q.1 q.2) := (qh qa _).trans qb
  constructor
  · exact q7 (q6 _ _) (q9 _ (qc aa (qd ba k) ca (qe db hk)))
  · have sp : q4 (p.1-X) := by simp [q4,pa]
    have sq : q4 (q.1-X) := by simp [q4,qa]
    exact q7 (q8 (q6 _ _) (qf (q8 h₁ (q6 _ _)) sp sq 1 (by decide)))
      (qf ba cb db k hk)

def q1 (R : Type*) [CommRing R] (k : ℕ) : ℕ → Pair R
  | 0 => (0,0)
  | n+1 => step k (q1 R k n)

theorem qm (k n : ℕ) : qj (q1 R k n) := by
  induction n with
  | zero => simp [q1,qj,q4]
  | succ n ih => exact qk ih k

theorem q3 {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (q1 R k n) (q1 R k (n+1)) := by
  induction n with
  | zero => simp [Near,Close]
  | succ n ih => exact ql (qm ..) (qm ..) ih hk

def qn (R : Type*) [CommRing R] (k : ℕ) : Pair R :=
  (mk fun n => coeff n (q1 R k (n+1)).1,mk fun n => coeff n (q1 R k (n+1)).2)

theorem qo (k : ℕ) : qj (qn R k) := by
  have h:=qm (R:=R) k 1
  simpa only [qj,q4,qn,← coeff_zero_eq_constantCoeff_apply,coeff_mk] using h

theorem qp {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (q1 R k n) (qn R k) := by
  constructor <;> apply (q5 ..).mpr <;> intro i hi
  · simp only [qn,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((q5 ..).mp (q3 hk n).1) i (by omega)).symm.trans ih
  · simp only [qn,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((q5 ..).mp (q3 hk n).2) i (by omega)).symm.trans ih

theorem qq {k : ℕ} (hk : 0<k) : qn R k=step k (qn R k) := by
  apply Prod.ext <;> ext n
  · simp only [qn,coeff_mk]
    exact (q5 ..).mp (ql (qm k n) (qo k) (qp hk n) hk).1 n (by omega)
  · simp only [qn,coeff_mk]
    exact (q5 ..).mp (ql (qm k n) (qo k) (qp hk n) hk).2 n (by omega)

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def qr (m : ℕ) (c : ZMod m) (f : PS R) : Prop :=
  ∀ n : ℕ,(n:ZMod m)≠c → coeff n f=0

theorem qs (m : ℕ) (c : ZMod m) : qr m c (0:PS R) := by intro n _; simp
theorem qt (m : ℕ) : qr m 1 (X:PS R) := by
  intro n h; rw [coeff_X,if_neg (by rintro rfl; exact h (by simp))]
theorem qu (m : ℕ) : qr m 0 (1:PS R) := by
  intro n h; rw [coeff_one,if_neg (by rintro rfl; exact h (by simp))]
theorem qv {m : ℕ} {c : ZMod m} {a b : PS R} (ha : qr m c a) (hb : qr m c b) :
    qr m c (a+b) := by intro n h; simp [ha n h,hb n h]
theorem qw {m : ℕ} {c d : ZMod m} {a b : PS R} (h : qr m c a) (g : qr m d b) :
    qr m (c+d) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have e : i+j=n := mem_antidiagonal.mp hij
  by_cases h₀ : (i:ZMod m)=c
  · have h₁ : (j:ZMod m)≠d := fun k => hn (by rw [← e,Nat.cast_add,h₀,k])
    simp [g j h₁]
  · simp [h i h₀]

theorem qx {m : ℕ} {c : ZMod m} {a : PS R} (h : qr m c a) (k : ℕ) :
    qr m (c*k) (a^k) := by
  induction k with
  | zero => simpa using (qu (R:=R) m)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using qw ih h

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def qy (k : ℕ) (a b : PS R) : PS R := X-C ((k+1:ℕ):R)*(a*b^k)

def qz (k : ℕ) (p : Pair R) : Prop :=
  qj p ∧ derivative R p.2=2*p.1 ∧
    subst p.1 (qy k p.1 p.2)=X ∧ subst (qy k p.1 p.2) p.1=X

theorem qA {k : ℕ} {a b : PS R} (ha : q4 a) :
    subst a (qy k a b)=X ↔ a=(step k (a,b)).1 := by
  have h := HasSubst.of_constantCoeff_zero' ha
  simp only [qy,step,subst_sub h,subst_mul h,subst_X h,subst_pow h,subst_C]
  change a-C ((k+1:ℕ):R)*(subst a a*subst a b^k)=X ↔ _
  constructor <;> intro e <;> linear_combination e

theorem qB {a u : PS R} (ha : q4 a) (h₁ : coeff 1 a=1) (e : subst a u=X) :
    subst u a=X := by
  have unit : IsUnit (coeff 1 a) := h₁ ▸ isUnit_one
  let v := a.substInvOfIsUnit unit
  have hvs : HasSubst v := HasSubst.substInvOfIsUnit ..
  have hl : subst v a=X := subst_substInvOfIsUnit_right _ ha _
  have eq := congrArg (subst v) e
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ha) hvs,hl,X_subst,subst_X hvs] at eq
  rw [eq,hl]

theorem qC {k : ℕ} (hk : 0<k) {p : Pair R} (hn : qj p) (f : p=step k p) :
    coeff 1 p.1=1 := by
  have e:=congrArg Prod.fst f
  change p.1=X+C ((k+1:ℕ):R)*(subst p.1 p.1*(subst p.1 p.2)^k) at e
  have ha := (qh hn.1 p.1).trans hn.1
  have hb := qe ((qh hn.1 p.2).trans hn.2) hk
  rw [e,map_add,coeff_C_mul,coeff_one_mul,ha,hb]
  simp

theorem qD {a w e : PS R} (ha : q4 a) (hw : q4 w)
    (eq : e=w*subst a e) : e=0 := by
  have small (n : ℕ) : Close n e 0 := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have sub := qi ha ha (q6 n a) ih
      have zs : subst a (0:PS R)=0 := by
        rw [← coe_substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ha)]
        exact map_zero _
      rw [zs] at sub
      have p := qc (q6 n w) sub hw (by simp [q4] : q4 (0:PS R))
      simpa only [mul_zero,← eq] using p
  ext n
  exact (q5 ..).mp (small (n+1)) n (by omega)

private theorem qE {a : PS R} (h : HasSubst a) : subst a (2:PS R)=2 :=
  by
    rw [← coe_substAlgHom (R:=R) h]
    exact map_ofNat _ 2

theorem qF {k : ℕ} (hk : 0<k) {p : Pair R} (hn : qj p) (f : p=step k p) :
    derivative R p.2=2*p.1 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ha,hb⟩ := hn
  have fa:=congrArg Prod.fst f
  have fb:=congrArg Prod.snd f
  change a=X+C ((k+1:ℕ):R)*(subst a a*(subst a b)^k) at fa
  change b=X^2-(a-X)^2+(subst a b)^(k+1) at fb
  have h := HasSubst.of_constantCoeff_zero' ha
  have der := congrArg (derivative R) fb
  simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst h,Nat.add_sub_cancel,
    Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one] at der
  rw [show (C ((k+1:ℕ):R):PS R)=((k+1:ℕ):PS R) by simp] at fa
  apply sub_eq_zero.mp
  apply qD ha (w:=((k+1:ℕ):PS R)*(subst a b)^k*derivative R a)
  · simp only [q4,map_mul,map_pow,qh ha,hb,zero_pow hk.ne',mul_zero,zero_mul]
  · rw [subst_sub h,subst_mul h,qE h]
    linear_combination der - 2*(derivative R a)*fa

theorem qG {k : ℕ} (hk : 0<k) : qz k (qn R k) := by
  let p := qn R k
  have hn : qj p := qo _
  have f : p=step k p := qq hk
  have harg := (qA hn.1).mpr (congrArg Prod.fst f)
  exact ⟨hn,qF hk hn f,harg,qB hn.1 (qC hk hn f) harg⟩

end
end Conjectures.Reversion

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def strip (f : PS R) := f-C (constantCoeff f)
theorem qH (f : PS R) : q4 (strip f) := by simp [strip,q4]
theorem qI {f : PS R} (h : q4 f) : strip f=f := by simp [strip,h]

theorem qJ {n : ℕ} {f g : PS R} (h : Close n f g) : Close n (strip f) (strip g) := by
  apply (q5 ..).mpr
  intro j hj
  have a:=(q5 ..).mp h j hj
  have b:=(q5 ..).mp h 0 (by omega)
  rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply] at b
  simp [strip,a,b]

def inner (f : PS R) := X+subst f f
def step (b : ℕ) (f : PS R) := (inner (strip f))^b
def qz (b : ℕ) (f : PS R) := q4 f ∧ f=(inner f)^b

theorem qK {f : PS R} (hf : q4 f) : q4 (inner f) := by
  simp [inner,q4,qh hf,hf]

theorem qL {b : ℕ} (hb : 2≤b) : SeriesFixedPoint.q2 (step (R:=R) b) := by
  intro n f g h
  have eq:=qJ h
  have a:=qi (qH f) (qH g) eq eq
  have c:=q7 (q6 n (X:PS R)) a
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  exact qf c (qK (qH f)) (qK (qH g)) j (by omega)

def qn (R : Type*) [CommRing R] (b : ℕ) : PS R := SeriesFixedPoint.limit (step b)

theorem qG {b : ℕ} (hb : 2≤b) : qz b (qn R b) := by
  have e:=SeriesFixedPoint.fixed (qL (R:=R) hb)
  change qn R b=step b (qn R b) at e
  have h : q4 (qn R b) := e ▸ qe (qK (qH _)) (by omega : 0<b)
  exact ⟨h,by simpa [step,qI h] using e⟩

theorem qM {b : ℕ} (hb : 2≤b) {f : PS R} (hf : qz b f) : f=qn R b := by
  apply SeriesFixedPoint.unique (qL hb)
  simpa [step,qI hf.1] using hf.2

theorem qN (φ : R →+* S) {b : ℕ} {f : PS R} (hf : qz b f) : qz b (map φ f) := by
  refine ⟨by rw [q4,← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hf.1,map_zero],?_⟩
  have eq:=congrArg (map φ) hf.2
  have comp : map φ (subst f f)=subst (map φ f) (map φ f) := map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' hf.1) f
  simpa only [inner,map_pow,map_add,map_X,comp] using eq

theorem qO {m : ℕ} {c d : ZMod m} {a f : PS R} (ha : q4 a)
    (sa : qr m c a) (sf : qr m d f) : qr m (c*d) (subst a f) := by
  intro n hn
  rw [qg _ _ ha]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : (j:ZMod m)=d
  · rw [(qx sa j) n (by simpa [e] using hn),mul_zero]
  · rw [sf j e,zero_mul]

theorem qP {b : ℕ} (hb : 2≤b) :
    qr (b*b-1) (b:ZMod (b*b-1)) (qn R b) := by
  let m:=b*b-1
  have mod : (b:ZMod m)*b=1 := by
    have z:=ZMod.natCast_self m
    have h : b*b=m+1 := by dsimp [m]; have := Nat.mul_self_le_mul_self hb; omega
    simpa only [← Nat.cast_mul,h,Nat.cast_add,z,Nat.cast_one,zero_add]
  have hstep (f : PS R) (hf : qr m (b:ZMod m) f) (vz : q4 f) :
      qr m (b:ZMod m) (step b f) := by
    have s:=qO vz hf hf
    rw [mod] at s
    simpa [step,qI vz,inner] using qx (qv (qt m) s) b
  have h (n : ℕ) : qr m (b:ZMod m) (SeriesFixedPoint.q1 (step b) n : PS R) ∧
      q4 (SeriesFixedPoint.q1 (step b) n : PS R) := by
    induction n with
    | zero => exact ⟨qs m (b:ZMod m),by simp [SeriesFixedPoint.q1,q4]⟩
    | succ n ih => exact ⟨hstep _ ih.1 ih.2,qe (qK (qH _)) (by omega : 0<b)⟩
  intro n hn
  simpa only [qn,SeriesFixedPoint.limit,coeff_mk] using (h (n+1)).1 n hn

end
end Conjectures.SelfComposition

namespace Conjectures.SelfComposition
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def force (b : ℕ) (a : PS R) : PS R := (inner a)^(b+1)-C ((b+1:ℕ):R)*a*subst a a

def qQ (b : ℕ) (a f : PS R) : PS R := force b a + subst a (strip f)

theorem qR {b : ℕ} (hb : 2≤b) {a : PS R} (ha : qz b a) :
    SeriesFixedPoint.q2 (qQ b a) := by
  have hs:=HasSubst.of_constantCoeff_zero' ha.1
  have ax : X^2∣a := by
    obtain ⟨p,ep⟩:=X_dvd_iff.mpr (qK ha.1)
    rw [ha.2,ep,mul_pow]
    exact (pow_dvd_pow X hb).trans (dvd_mul_right ..)
  intro n f g hg
  apply q7 (q6 _ _)
  cases n with
  | zero =>
    apply (q5 ..).mpr
    intro i hi
    have hz : i=0:=by omega
    simp only [hz,coeff_zero_eq_constantCoeff_apply,qh ha.1,qH]
  | succ n =>
    obtain ⟨v,hv⟩:=qJ hg
    change X^(n+1+1)∣subst a (strip f)-subst a (strip g)
    rw [← subst_sub hs,hv,subst_mul hs,subst_pow hs,subst_X hs]
    have hd : (X^2)^(n+1)∣a^(n+1) := pow_dvd_pow_of_dvd ax _
    rw [← pow_mul] at hd
    exact (pow_dvd_pow X (by omega : n+1+1≤2*(n+1))).trans (hd.trans (dvd_mul_right ..))

theorem qS {b : ℕ} {a : PS R} (ha : q4 a) : q4 (force b a) := by
  simp [force,q4,qK ha,ha]

theorem qT {b : ℕ} (hb : 2≤b) {a : PS R} (ha : qz b a) :
    ∃ h : PS R, q4 h ∧ h=force b a+subst a h := by
  let h:=SeriesFixedPoint.limit (qQ b a)
  have e : h=qQ b a h := SeriesFixedPoint.fixed (qR hb ha)
  have vh : q4 h := by
    have hc:=congrArg constantCoeff e
    simpa only [qQ,map_add,qS ha.1,qh ha.1,qH,add_zero] using hc
  exact ⟨h,vh,by simpa only [qQ,qI vh] using e⟩

theorem qU {b : ℕ} (hb : 2≤b) {a h : PS R} (ha : qz b a)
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
  apply qD ha.1 (w:=derivative R a)
  · rw [ha.2,derivative_pow]
    simp only [q4,map_mul,map_pow,qK ha.1,zero_pow (by omega : b-1≠0),mul_zero,zero_mul]
  · rw [subst_sub hs,subst_mul hs,← c,subst_C,c]
    simp only [show (MvPowerSeries.C ((b+1:ℕ):R) : PS R)=((b+1:ℕ):PS R) from c]
    linear_combination d

theorem qV {b : ℕ} (hb : 2≤b) {a : PS ℤ} (ha : qz b a) (j : ℕ) :
    (((b-1)*j+1:ℕ):ℤ) ∣ coeff ((b*b-1)*j+b) a := by
  obtain ⟨h,_,eq⟩:=qT hb ha
  let n:=(b*b-1)*j+b
  have d:=congrArg (coeff n) (qU hb ha eq)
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

def qW (b : ℕ) : Prop :=
  (∃! a : PS ℚ,qz b a) ∧
  ∀ a : PS ℚ,qz b a → ∃ z : PS ℤ,map (Int.castRingHom ℚ) z=a ∧
    (∀ n : ℕ,(n:ZMod (b*b-1))≠b → coeff n z=0) ∧
    ∀ j : ℕ,(divisor b j:ℤ)∣coeff (degree b j) z

theorem qX {b : ℕ} (hb : 2≤b) : qW b := by
  refine ⟨⟨qn ℚ b,qG hb,fun _ h => qM hb h⟩,?_⟩
  intro a ha
  let z:=qn ℤ b
  have hz : qz b z:=qG hb
  exact ⟨z,(qM hb (qN (Int.castRingHom ℚ) hz)).trans (qM hb ha).symm,
    qP hb,fun j => qV hb hz j⟩

end Conjectures.SelfComposition

namespace Conjectures.SelfComposition
open PowerSeries Reversion

theorem cubic : (∃! a : PS ℚ,qz 3 a) ∧
    ∀ a : PS ℚ,qz 3 a → ∀ j : ℕ,∃ z : ℤ, coeff (8*j+3) a=((2*j+1:ℕ):ℚ)*z := by
  refine ⟨(qX (by decide : 2≤3)).1,?_⟩
  intro a ha j
  obtain ⟨s,hs,_,h⟩:=(qX (by decide : 2≤3)).2 a ha
  obtain ⟨z,hz⟩:=h j
  refine ⟨z,?_⟩
  rw [← hs,coeff_map]
  norm_num [degree,divisor] at hz
  simp only [Int.coe_castRingHom]
  exact_mod_cast hz

end Conjectures.SelfComposition

open Conjectures.SelfComposition in
theorem OMA.solution : type_of% @OMA.S_oeis_a212425.main := ⟨cubic,fun _ hb => qX hb⟩
