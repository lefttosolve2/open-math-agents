import OMAStatements.S_oeis_a259268
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev q0 (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem q1 (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem q2 (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem q3 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring
theorem q4 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem q5 {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem q6 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : q0 a) (hg : q0 g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem q7 {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem q8 {a : PS R} (h : q0 a) {k : ℕ} (hk : 0<k) : q0 (a^k) := by
  simp only [q0,map_pow,h,zero_pow hk.ne']

theorem q9 {n : ℕ} {a b : PS R} (h : Close n a b) (ha : q0 a) (hb : q0 b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact q6 (q7 h j) h (q8 ha hj) hb

theorem qc (a f : PS R) (ha : q0 a) (n : ℕ) :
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

theorem qd {a : PS R} (ha : q0 a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,qc _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem qe {n : ℕ} {a b f g : PS R} (ha : q0 a) (hb : q0 b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (q1 ..).mpr
  intro k hk
  rw [qc _ _ ha,qc _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(q1 ..).mp fg j (by simp only [mem_range] at hj; omega),
    (q1 ..).mp (q7 ab j) k hk]

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Pair (R : Type*) [CommRing R] := PS R × PS R
def qf (p : Pair R) := q0 p.1 ∧ q0 p.2
def Near (n : ℕ) (p q : Pair R) := Close n p.1 q.1 ∧ Close n p.2 q.2

def step (k : ℕ) (p : Pair R) : Pair R :=
  let aa := subst p.1 p.1
  let ba := subst p.1 p.2
  (X+C ((k+1:ℕ):R)*(aa*ba^k), X^2-(p.1-X)^2+ba^(k+1))

theorem qg {p : Pair R} (h : qf p) (k : ℕ) : qf (step k p) := by
  obtain ⟨ha,hb⟩ := h
  simp [qf,q0,step,qd ha,ha,hb]

theorem qh {p q : Pair R} (hp : qf p) (hq : qf q) {n : ℕ}
    (a : Near n p q) {k : ℕ} (hk : 0<k) : Near (n+1) (step k p) (step k q) := by
  obtain ⟨pa,pb⟩ := hp
  obtain ⟨qa,qb⟩ := hq
  obtain ⟨h₁,h₂⟩ := a
  have aa:=qe pa qa h₁ h₁
  have ba:=qe pa qa h₁ h₂
  have ca : q0 (subst p.1 p.1) := (qd pa _).trans pa
  have cb : q0 (subst p.1 p.2) := (qd pa _).trans pb
  have db : q0 (subst q.1 q.2) := (qd qa _).trans qb
  constructor
  · exact q3 (q2 _ _) (q5 _ (q6 aa (q7 ba k) ca (q8 db hk)))
  · have sp : q0 (p.1-X) := by simp [q0,pa]
    have sq : q0 (q.1-X) := by simp [q0,qa]
    exact q3 (q4 (q2 _ _) (q9 (q4 h₁ (q2 _ _)) sp sq 1 (by decide)))
      (q9 ba cb db k hk)

def qi (R : Type*) [CommRing R] (k : ℕ) : ℕ → Pair R
  | 0 => (0,0)
  | n+1 => step k (qi R k n)

theorem qj (k n : ℕ) : qf (qi R k n) := by
  induction n with
  | zero => simp [qi,qf,q0]
  | succ n ih => exact qg ih k

theorem qk {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (qi R k n) (qi R k (n+1)) := by
  induction n with
  | zero => simp [Near,Close]
  | succ n ih => exact qh (qj ..) (qj ..) ih hk

def ql (R : Type*) [CommRing R] (k : ℕ) : Pair R :=
  (mk fun n => coeff n (qi R k (n+1)).1,mk fun n => coeff n (qi R k (n+1)).2)

theorem qm (k : ℕ) : qf (ql R k) := by
  have h:=qj (R:=R) k 1
  simpa only [qf,q0,ql,← coeff_zero_eq_constantCoeff_apply,coeff_mk] using h

theorem qn {k : ℕ} (hk : 0<k) (n : ℕ) : Near n (qi R k n) (ql R k) := by
  constructor <;> apply (q1 ..).mpr <;> intro i hi
  · simp only [ql,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((q1 ..).mp (qk hk n).1) i (by omega)).symm.trans ih
  · simp only [ql,coeff_mk]
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (((q1 ..).mp (qk hk n).2) i (by omega)).symm.trans ih

theorem qo {k : ℕ} (hk : 0<k) : ql R k=step k (ql R k) := by
  apply Prod.ext <;> ext n
  · simp only [ql,coeff_mk]
    exact (q1 ..).mp (qh (qj k n) (qm k) (qn hk n) hk).1 n (by omega)
  · simp only [ql,coeff_mk]
    exact (q1 ..).mp (qh (qj k n) (qm k) (qn hk n) hk).2 n (by omega)

theorem qp {k : ℕ} (hk : 0<k) {p q : Pair R} (hp : qf p) (hq : qf q)
    (fp : p=step k p) (fq : q=step k q) : p=q := by
  have h (n : ℕ) : Near n p q := by
    induction n with
    | zero => simp [Near,Close]
    | succ n ih => simpa only [← fp,← fq] using qh hp hq ih hk
  apply Prod.ext <;> ext n
  · exact (q1 ..).mp (h (n+1)).1 n (by omega)
  · exact (q1 ..).mp (h (n+1)).2 n (by omega)

def qq (φ : R →+* S) (p : Pair R) : Pair S := (map φ p.1,map φ p.2)

theorem qr (φ : R →+* S) {p : Pair R} (hp : qf p) : qf (qq φ p) := by
  obtain ⟨h₁,h₂⟩ := hp
  simp only [qq,qf,q0,← coeff_zero_eq_constantCoeff_apply,coeff_map]
  simp only [coeff_zero_eq_constantCoeff_apply,h₁,h₂,map_zero,and_self]

theorem qs (φ : R →+* S) {p : Pair R} (hp : qf p) (k : ℕ) :
    qq φ (step k p)=step k (qq φ p) := by
  have h:=HasSubst.of_constantCoeff_zero' hp.1
  have comp (f : PS R) : map φ (subst p.1 f)=subst (map φ p.1) (map φ f) := map_subst (h:=φ) h f
  apply Prod.ext <;> simp [qq,step,comp]

theorem qt (φ : R →+* S) {k : ℕ} (hk : 0<k) :
    qq φ (ql R k)=ql S k := by
  apply qp hk (qr _ (qm k)) (qm k) _ (qo hk)
  exact (congrArg (qq φ) (qo hk)).trans (qs φ (qm k) k)

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def qu (k : ℕ) (a b : PS R) : PS R := X-C ((k+1:ℕ):R)*(a*b^k)

def Defines (k : ℕ) (p : Pair R) : Prop :=
  qf p ∧ derivative R p.2=2*p.1 ∧
    subst p.1 (qu k p.1 p.2)=X ∧ subst (qu k p.1 p.2) p.1=X

theorem qv {k : ℕ} {a b : PS R} (ha : q0 a) :
    subst a (qu k a b)=X ↔ a=(step k (a,b)).1 := by
  have h := HasSubst.of_constantCoeff_zero' ha
  simp only [qu,step,subst_sub h,subst_mul h,subst_X h,subst_pow h,subst_C]
  change a-C ((k+1:ℕ):R)*(subst a a*subst a b^k)=X ↔ _
  constructor <;> intro e <;> linear_combination e

theorem qw {a u : PS R} (ha : q0 a) (h₁ : coeff 1 a=1) (e : subst a u=X) :
    subst u a=X := by
  have unit : IsUnit (coeff 1 a) := h₁ ▸ isUnit_one
  let v := a.substInvOfIsUnit unit
  have hvs : HasSubst v := HasSubst.substInvOfIsUnit ..
  have hl : subst v a=X := subst_substInvOfIsUnit_right _ ha _
  have eq := congrArg (subst v) e
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ha) hvs,hl,X_subst,subst_X hvs] at eq
  rw [eq,hl]

theorem qx {k : ℕ} (hk : 0<k) {p : Pair R} (hn : qf p) (f : p=step k p) :
    coeff 1 p.1=1 := by
  have e:=congrArg Prod.fst f
  change p.1=X+C ((k+1:ℕ):R)*(subst p.1 p.1*(subst p.1 p.2)^k) at e
  have ha := (qd hn.1 p.1).trans hn.1
  have hb := q8 ((qd hn.1 p.2).trans hn.2) hk
  rw [e,map_add,coeff_C_mul,coeff_one_mul,ha,hb]
  simp

theorem qy {a w e : PS R} (ha : q0 a) (hw : q0 w)
    (eq : e=w*subst a e) : e=0 := by
  have small (n : ℕ) : Close n e 0 := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have sub := qe ha ha (q2 n a) ih
      have zs : subst a (0:PS R)=0 := by
        rw [← coe_substAlgHom (R:=R) (HasSubst.of_constantCoeff_zero' ha)]
        exact map_zero _
      rw [zs] at sub
      have p := q6 (q2 n w) sub hw (by simp [q0] : q0 (0:PS R))
      simpa only [mul_zero,← eq] using p
  ext n
  exact (q1 ..).mp (small (n+1)) n (by omega)

private theorem qz {a : PS R} (h : HasSubst a) : subst a (2:PS R)=2 :=
  by
    rw [← coe_substAlgHom (R:=R) h]
    exact map_ofNat _ 2

theorem qA {k : ℕ} (hk : 0<k) {p : Pair R} (hn : qf p) (f : p=step k p) :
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
  apply qy ha (w:=((k+1:ℕ):PS R)*(subst a b)^k*derivative R a)
  · simp only [q0,map_mul,map_pow,qd ha,hb,zero_pow hk.ne',mul_zero,zero_mul]
  · rw [subst_sub h,subst_mul h,qz h]
    linear_combination der - 2*(derivative R a)*fa

theorem qB {k : ℕ} (hk : 0<k) : Defines k (ql R k) := by
  let p := ql R k
  have hn : qf p := qm _
  have f : p=step k p := qo hk
  have harg := (qv hn.1).mpr (congrArg Prod.fst f)
  exact ⟨hn,qA hk hn f,harg,qw hn.1 (qx hk hn f) harg⟩

theorem qC {a b : PS ℚ} (hc : constantCoeff a=constantCoeff b)
    (hd : derivative ℚ a=derivative ℚ b) : a=b := by
  ext n
  cases n with
  | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n =>
    have h:=congrArg (coeff n) hd
    simp only [coeff_derivative] at h
    exact mul_right_cancel₀ (by positivity : (n:ℚ)+1≠0) h

theorem qD {k : ℕ} {p : Pair ℚ} (h : Defines k p) : p=step k p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨⟨ha,hb⟩,hd,hinv,_⟩ := h
  have fa := (qv ha).mp hinv
  change a=X+C ((k+1:ℕ):ℚ)*(subst a a*(subst a b)^k) at fa
  apply Prod.ext fa
  apply qC
  · simp [step,qd ha,ha,hb]
  · have hs:=HasSubst.of_constantCoeff_zero' ha
    change derivative ℚ b=derivative ℚ (X^2-(a-X)^2+(subst a b)^(k+1))
    change derivative ℚ b=2*a at hd
    simp only [map_add,map_sub,derivative_pow,derivative_X,derivative_subst hs,hd,subst_mul hs,qz hs,
      Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_ofNat,pow_one,mul_one]
    rw [show (C ((k+1:ℕ):ℚ):PS ℚ)=((k+1:ℕ):PS ℚ) by simp] at fa
    linear_combination 2*(derivative ℚ a)*fa

theorem qE {k : ℕ} (hk : 0<k) {p : Pair ℚ} (h : Defines k p) :
    p=qq (Int.castRingHom ℚ) (ql ℤ k) := by
  rw [qt _ hk]
  exact qp hk h.1 (qm _) (qD h) (qo hk)

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def qF (m : ℕ) (c : ZMod m) (f : PS R) : Prop :=
  ∀ n : ℕ,(n:ZMod m)≠c → coeff n f=0

theorem qG (m : ℕ) (c : ZMod m) : qF m c (0:PS R) := by intro n _; simp
theorem qH (m : ℕ) : qF m 1 (X:PS R) := by
  intro n h; rw [coeff_X,if_neg (by rintro rfl; exact h (by simp))]
theorem qI (m : ℕ) : qF m 0 (1:PS R) := by
  intro n h; rw [coeff_one,if_neg (by rintro rfl; exact h (by simp))]
theorem qJ {m : ℕ} {c : ZMod m} {a b : PS R} (ha : qF m c a) (hb : qF m c b) :
    qF m c (a+b) := by intro n h; simp [ha n h,hb n h]
theorem qK {m : ℕ} {c : ZMod m} {a b : PS R} (ha : qF m c a) (hb : qF m c b) :
    qF m c (a-b) := by intro n h; simp [ha n h,hb n h]
theorem qL {m : ℕ} {c : ZMod m} {a : PS R} (r : R) (h : qF m c a) :
    qF m c (C r*a) := by intro n hn; rw [coeff_C_mul,h _ hn,mul_zero]

theorem qM {m : ℕ} {c d : ZMod m} {a b : PS R} (h : qF m c a) (g : qF m d b) :
    qF m (c+d) (a*b) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have e : i+j=n := mem_antidiagonal.mp hij
  by_cases h₀ : (i:ZMod m)=c
  · have h₁ : (j:ZMod m)≠d := fun k => hn (by rw [← e,Nat.cast_add,h₀,k])
    simp [g j h₁]
  · simp [h i h₀]

theorem qN {m : ℕ} {c : ZMod m} {a : PS R} (h : qF m c a) (k : ℕ) :
    qF m (c*k) (a^k) := by
  induction k with
  | zero => simpa using (qI (R:=R) m)
  | succ k ih => simpa only [pow_succ,Nat.cast_succ,mul_add,mul_one] using qM ih h

theorem qO {m : ℕ} {c : ZMod m} {a f : PS R} (ha : q0 a)
    (h : qF m 1 a) (g : qF m c f) : qF m c (subst a f) := by
  intro n hn
  rw [qc _ _ ha]
  apply sum_eq_zero
  intro j _
  by_cases hc : (j:ZMod m)=c
  · have hp : (n:ZMod m)≠1*j := by simpa [hc] using hn
    rw [qN h j n hp,mul_zero]
  · rw [g j hc,zero_mul]

theorem qP (k : ℕ) :
    qF (2*k) 1 (ql R k).1 ∧ qF (2*k) 2 (ql R k).2 := by
  let m:=2*k
  have factor : (2:ZMod m)*(k:ZMod m)=0 := by
    change (2:ZMod (2*k))*(k:ZMod (2*k))=0
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*k)
  have h (n : ℕ) : qF m 1 (qi R k n).1 ∧ qF m 2 (qi R k n).2 := by
    induction n with
    | zero => exact ⟨qG _ _,qG _ _⟩
    | succ n h =>
      obtain ⟨ha,hb⟩ := h
      have hz:=(qj (R:=R) k n).1
      have ca:=qO hz ha ha
      have cb:=qO hz ha hb
      constructor
      · apply qJ (qH _)
        apply qL
        simpa only [factor,add_zero] using qM ca (qN cb k)
      · apply qJ
        · apply qK
          · simpa using qN (qH (R:=R) m) 2
          · simpa using qN (qK ha (qH m)) 2
        · simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,factor,zero_add] using qN cb (k+1)
  constructor
  · intro n hn; simp only [ql,coeff_mk]; exact (h (n+1)).1 n hn
  · intro n hn; simp only [ql,coeff_mk]; exact (h (n+1)).2 n hn

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem qQ (k : ℕ) (hk : 0<k) : ∃! p : Pair ℚ, Defines k p := by
  exact ⟨ql ℚ k,qB hk,fun p h => (qE hk h).trans (qt _ hk)⟩

theorem qR (k : ℕ) (hk : 0<k) (j : ℕ) :
    coeff (2*j+1) (ql ℤ k).1=((j:ℤ)+1)*coeff (2*j+2) (ql ℤ k).2 := by
  have e:=congrArg (coeff (2*j+1)) (qA hk (qm (R:=ℤ) k) (qo hk))
  change coeff (2*j+1) (derivative ℤ (ql ℤ k).2)=coeff (2*j+1) (2*(ql ℤ k).1) at e
  rw [coeff_derivative,show (2:PS ℤ)=C (2:ℤ) by simp,coeff_C_mul] at e
  push_cast at e
  linarith

theorem qS (n : ℕ) (hn : 0<n) :
    coeff (2*n-1) (ql ℤ 1).1=(n:ℤ)*coeff (2*n) (ql ℤ 1).2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.mul_succ,Nat.add_sub_cancel,Nat.cast_succ,show 2*j+2-1=2*j+1 by omega] using
    qR 1 (by decide) j

theorem qT (n : ℕ) (hn : 0<n) :
    coeff (4*n-3) (ql ℤ 2).1=((2:ℤ)*n-1)*coeff (4*n-2) (ql ℤ 2).2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e:=qR 2 (by decide) (2*j)
  rw [show 4*(j+1)-3=2*(2*j)+1 by omega,show 4*(j+1)-2=2*(2*j)+2 by omega]
  push_cast at e ⊢
  linear_combination e

end
end Conjectures.Reversion

namespace Conjectures.Reversion
open PowerSeries
open scoped PowerSeries Classical
noncomputable section

theorem hanna259268 : (∃! p : Pair ℚ, Defines 2 p) ∧
    ∀ p : Pair ℚ, Defines 2 p → ∃ a b : ℤ⟦X⟧,
      p.1=map (Int.castRingHom ℚ) a ∧ p.2=map (Int.castRingHom ℚ) b ∧
      (∀ n : ℕ,(n:ZMod 4)≠1 → coeff n a=0) ∧
      (∀ n : ℕ,(n:ZMod 4)≠2 → coeff n b=0) ∧
      ∀ n : ℕ, 0<n → coeff (4*n-3) a=((2:ℤ)*n-1)*coeff (4*n-2) b := by
  refine ⟨qQ 2 (by decide),?_⟩
  intro p hp
  have h:=qE (by decide : 0<2) hp
  let g := ql ℤ 2
  refine ⟨g.1,g.2,congrArg Prod.fst h,congrArg Prod.snd h,(qP 2).1,(qP 2).2,?_⟩
  exact qT

end
end Conjectures.Reversion

theorem OMA.solution : type_of% @OMA.S_oeis_a259268.main := Conjectures.Reversion.hanna259268
