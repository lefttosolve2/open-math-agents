import OMAStatements.S_oeis_a393870
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals


namespace Conjectures.SeriesFixedPoint
open PowerSeries
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

abbrev Agree (n : ℕ) (a b : R⟦X⟧) := X^n ∣ a-b

theorem coefficients (n : ℕ) (a b : R⟦X⟧) :
    Agree n a b ↔ ∀ i<n, coeff i a=coeff i b := by
  simp only [Agree,X_pow_dvd_iff,map_sub,sub_eq_zero]

def qc (f : R⟦X⟧ → R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => 0
  | n+1 => f (qc f n)

def limit (f : R⟦X⟧ → R⟦X⟧) : R⟦X⟧ := mk fun n => coeff n (qc f (n+1))

def qe (f : R⟦X⟧ → R⟦X⟧) := ∀ n a b, Agree n a b → Agree (n+1) (f a) (f b)

private theorem z3 {f : R⟦X⟧ → R⟦X⟧} (hf : qe f) (n : ℕ) :
    Agree n (qc f n) (qc f (n+1)) := by
  induction n with
  | zero => simp [Agree]
  | succ n h => exact hf n _ _ h

private theorem close {f : R⟦X⟧ → R⟦X⟧} (hf : qe f) (n : ℕ) :
    Agree n (qc f n) (limit f) := by
  apply (coefficients ..).mpr
  intro i hi
  rw [limit,coeff_mk]
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (((coefficients ..).mp (z3 hf n)) i hn).symm.trans ih

theorem fixed {f : R⟦X⟧ → R⟦X⟧} (hf : qe f) : limit f=f (limit f) := by
  ext n
  change coeff n (mk _) = _
  rw [coeff_mk]
  exact (coefficients ..).mp (hf n _ _ (close hf n)) n (by omega)

theorem unique {f : R⟦X⟧ → R⟦X⟧} (hf : qe f) {a : R⟦X⟧} (ha : a=f a) :
    a=limit f := by
  have h (n : ℕ) : Agree n a (limit f) := by
    induction n with
    | zero => simp [Agree]
    | succ n ih => simpa only [← ha, ← fixed hf] using hf n _ _ ih
  ext n
  exact (coefficients ..).mp (h (n+1)) n (by omega)

end
end Conjectures.SeriesFixedPoint

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev q8 (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem q2 (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem qz (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem zc {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring
theorem zb {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem qo {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem z7 {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : q8 a) (hg : q8 g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem qF {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem z5 {a : PS R} (h : q8 a) {k : ℕ} (hk : 0<k) : q8 (a^k) := by
  simp only [q8,map_pow,h,zero_pow hk.ne']

theorem qN {n : ℕ} {a b : PS R} (h : Close n a b) (ha : q8 a) (hb : q8 b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact z7 (qF h j) h (z5 ha hj) hb

theorem q9 (a f : PS R) (ha : q8 a) (n : ℕ) :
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

theorem qu {a : PS R} (ha : q8 a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,q9 _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem qP {n : ℕ} {a b f g : PS R} (ha : q8 a) (hb : q8 b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (q2 ..).mpr
  intro k hk
  rw [q9 _ _ ha,q9 _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(q2 ..).mp fg j (by simp only [mem_range] at hj; omega),
    (q2 ..).mp (qF ab j) k hk]

end
end Conjectures.Reversion

namespace Conjectures.TranslationFlow
open PowerSeries Finset
open scoped PowerSeries
open Conjectures.Reversion Conjectures.SeriesFixedPoint
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def q5 (t : R) (v : R⟦X⟧) : R⟦X⟧ := 1+X*(C t*v)

def term (t : R) (v : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  v*((∑ j ∈ range k, (q5 t v)^j)-1)

def step (u : ℕ → R) (t : R) (v : R⟦X⟧) : R⟦X⟧ :=
  q5 t v + mk fun d => ∑ k ∈ Icc 1 d, u k*coeff (d-k) (term t v k)

private theorem qO {n : ℕ} {a b c d : R⟦X⟧}
    (hab : Close n a b) (hcd : Close n c d) : Close n (a*c) (b*d) := by
  have h₁ := qo c hab
  have h₂ := qo b hcd
  convert dvd_add h₁ h₂ using 1 <;> ring

theorem qh {n : ℕ} {v w : R⟦X⟧} (h : Close n v w) (t : R) :
    Close (n+1) (q5 t v) (q5 t w) := by
  unfold q5 Close
  rw [show 1+X*(C t*v)-(1+X*(C t*w))=X*(C t*(v-w)) by ring,pow_succ']
  exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right h _)

theorem qv {n : ℕ} {v w : R⟦X⟧} (h : Close n v w) (t : R) (k : ℕ) :
    Close n (term t v k) (term t w k) := by
  have f : Close n (q5 t v) (q5 t w) :=
    dvd_trans (pow_dvd_pow _ (by omega : n≤n+1)) (qh h t)
  apply qO h
  apply zb _ (qz _ _)
  unfold Close
  rw [← Finset.sum_sub_distrib]
  exact dvd_sum fun j _ => qF f j

theorem qk (u : ℕ → R) (t : R) : qe (step u t) := by
  intro n v w h
  apply zc (qh h t)
  apply (q2 ..).mpr
  intro d hd
  simp only [coeff_mk]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_Icc.mp hk
  rw [(q2 ..).mp (qv h t k) (d-k) (by omega)]

def q0 (u : ℕ → R) (t : R) : R⟦X⟧ := limit (step u t)

theorem qi (u : ℕ → R) (t : R) :
    q0 u t=step u t (q0 u t) := fixed (qk u t)

theorem coefficient (u : ℕ → R) (t : R) (d : ℕ) :
    coeff d (q0 u t)=coeff d (q5 t (q0 u t))+
      ∑ k ∈ Icc 1 d, u k * coeff (d-k) (term t (q0 u t) k) := by
  conv_lhs => rw [qi,step,map_add,coeff_mk]

@[simp] theorem qg (u : ℕ → R) (t : R) : coeff 0 (q0 u t)=1 := by
  rw [coefficient];simp [q5]

@[simp] theorem factor_zero (t : R) (v : R⟦X⟧) : coeff 0 (q5 t v)=1 := by simp [q5]

@[simp] theorem z1 (d : ℕ) (t : R) (v : R⟦X⟧) :
    coeff (d+1) (q5 t v)=t*coeff d v := by simp [q5,coeff_succ_X_mul]

theorem qT (u : ℕ → R) (t : R) (k : ℕ) :
    coeff 0 (term t (q0 u t) k)=(k:R)-1 := by
  have hv : constantCoeff (q0 u t)=1 := by simpa only [←coeff_zero_eq_constantCoeff_apply] using qg u t
  simp [term,coeff_zero_eq_constantCoeff_apply,q5,hv]

private theorem zd (f : R →+* S) (t : R) (v : R⟦X⟧) (k : ℕ) :
    map f (term t v k)=term (f t) (map f v) k := by
  simp [term,q5,map_X,map_C]

theorem ql (f : R →+* S) (u : ℕ → R) (t : R) :
    map f (q0 u t)=q0 (fun k => f (u k)) (f t) := by
  apply unique (qk _ _)
  conv_lhs => rw [qi]
  ext d
  simp only [step,map_add,coeff_map,coeff_mk, map_sum,map_mul]
  simp only [q5,map_add,map_one,map_mul,map_X,map_C] at *
  simp only [←coeff_map, zd,map_one,map_mul,map_X,map_C]

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries Finset
open scoped PowerSeries
open Conjectures.Reversion
noncomputable section
variable {R : Type*} [CommRing R]

theorem qf (u w : ℕ → R) (t : R) (d : ℕ) (h : ∀ i<d,u i=w i) :
    Close d (q0 u t) (q0 w t) := by
  induction d with
  | zero => simp [Close]
  | succ d ih =>
    have low := ih fun i hi => h i (by omega)
    apply (q2 ..).mpr
    intro i hi
    by_cases eq : i=d
    · subst i
      rw [coefficient u,coefficient w]
      apply congrArg₂ (·+·)
      · exact (q2 ..).mp (qh low t) d (by omega)
      · apply sum_congr rfl
        intro k hk
        have hh := mem_Icc.mp hk
        rw [h k (by omega),(q2 ..).mp (qv low t k) (d-k) (by omega)]
    · exact (q2 ..).mp low i (by omega)

theorem qM (u w : ℕ → R) (t : R) (n : ℕ) (hn : 0 < n)
    (h : ∀ k<n, u k=w k) :
    coeff n (q0 u t) = coeff n (q0 w t)+(u n-w n)*((n:R)-1) := by
  have low := qf u w t n h
  have f := (q2 ..).mp (qh low t) n (by omega)
  rw [coefficient u,coefficient w,f]
  have he (k : ℕ) (hk : k∈Icc 1 n) : u k*coeff (n-k) (term t (q0 u t) k) =
      w k*coeff (n-k) (term t (q0 w t) k)+ (if k=n then (u n-w n)*((n:R)-1) else 0) := by
    have hh := mem_Icc.mp hk
    by_cases eq : k=n
    · subst k;simp [qT];ring
    · rw [h k (by omega),(q2 ..).mp (qv low t k) (n-k) (by omega)]
      simp [eq]
  rw [sum_congr rfl he,sum_add_distrib]
  simp [show 1≤n by omega];ring

theorem qt (u : ℕ → R) (t : R) (n : ℕ) :
    t ∣ coeff n (q0 u t)-coeff n (q0 u 0) := by
  let I : Ideal R := Ideal.span {t}
  let f := Ideal.Quotient.mk I
  have ft : f t=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have a := congrArg (coeff n) (ql f u t)
  have b := congrArg (coeff n) (ql f u 0)
  simp only [coeff_map,ft,map_zero] at a b
  apply Ideal.mem_span_singleton.mp
  change _ ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (_-_) = 0
  rw [map_sub,a,b,sub_self]

theorem qE (u : ℕ → R) (d : ℕ) (hd : 0 < d) :
    coeff d (q0 u 0)=∑ k ∈ Icc 1 d, ((k:R)-1)*u k*coeff (d-k) (q0 u 0) := by
  rw [coefficient]
  simp only [q5,map_zero,zero_mul,mul_zero,add_zero,coeff_one,if_neg hd.ne',zero_add]
  apply sum_congr rfl
  intro k _
  have eq : term 0 (q0 u 0) k = q0 u 0 * C ((k:R)-1) := by
    simp [term,q5]
  rw [eq,coeff_mul_C];ring

theorem qI (u : ℕ → R) (d : ℕ)
    (h : ∀ k, 0 < k → k≤d → (2:R)^k ∣ ((k:R)-1)*u k) :
    (2:R)^d ∣ coeff d (q0 u 0) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · simp
    rw [qE _ _ hd]
    apply dvd_sum
    intro k hk
    have hh := mem_Icc.mp hk
    have a := h k hh.1 hh.2
    have b := ih (d-k) (by omega) (fun j hj hl => h j hj (by omega))
    have q := mul_dvd_mul a b
    rwa [←pow_add,Nat.add_sub_of_le hh.2] at q

end
end Conjectures.TranslationFlow

namespace Conjectures.OddDenominators

def qW : Subring ℚ where
  carrier := {q | ∃ b : ℕ, Odd b ∧ ∃ z : ℤ, q*b=z}
  one_mem' := ⟨1,by decide,1,by norm_num⟩
  zero_mem' := ⟨1,by decide,0,by norm_num⟩
  neg_mem' := by
    rintro q ⟨b,h,z,e⟩
    exact ⟨b,h,-z,by push_cast;rw [neg_mul,e]⟩
  add_mem' := by
    rintro q r ⟨a,ha,z,ez⟩ ⟨b,hb,w,ew⟩
    refine ⟨a*b,ha.mul hb,z*b+w*a,?_⟩
    push_cast; rw [←ez,←ew];ring
  mul_mem' := by
    rintro q r ⟨a,ha,z,ez⟩ ⟨b,hb,w,ew⟩
    refine ⟨a*b,ha.mul hb,z*w,?_⟩
    push_cast; rw [←ez,←ew];ring

abbrev Local := qW

theorem qR (n : ℕ) (hn : 2≤n) (r : Local) :
    ∃ u : Local, ((n:Local)-1)*u=2^n*r ∧ 2∣u := by
  obtain ⟨k,m,hm,h⟩ := Nat.exists_eq_two_pow_mul_odd (n:=n-1) (by omega)
  have hm0 : m≠0 := fun e => by subst m;simp at hm
  have hk : k+1≤n := by
    have hp : k < 2^k := Nat.lt_two_pow_self
    have hle : 2^k≤2^k*m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hi : (1/(m:ℚ))∈qW := ⟨m,hm,1,by push_cast;field_simp⟩
  let z : Local := ⟨1/(m:ℚ),hi⟩
  have hz : (m:Local)*z=1 := by
    apply Subtype.ext
    change (m:ℚ)*(1/(m:ℚ))=1
    field_simp
  have he : (n:Local)-1=2^k*(m:Local) := by
    have eq := congrArg (fun a : ℕ => (a:Local)) h
    simpa [Nat.cast_sub (by omega : 1≤n)] using eq
  let v := (2:Local)^(n-(k+1))*r*z
  refine ⟨2*v,?_,dvd_mul_right _ _⟩
  rw [he]
  calc
    _ = (2:Local)^(k+1+(n-(k+1)))*r*((m:Local)*z) := by dsimp [v];rw [pow_add,pow_succ];ring
    _ = _ := by rw [Nat.add_sub_of_le hk,hz,mul_one]

theorem qx (q : Local) (k : ℕ) (z : ℤ) (h : (q:ℚ)*2^k=z) :
    ∃ w : ℤ, (q:ℚ)=w := by
  obtain ⟨b,hb,w,hw⟩ := q.property
  have hc : Nat.Coprime (2^k) b := (Nat.coprime_two_left.mpr hb).pow_left k
  obtain ⟨s,t,hst⟩ := hc.isCoprime
  refine ⟨s*z+t*w,?_⟩
  have eq := congrArg (fun v : ℤ => (v:ℚ)) hst
  push_cast at eq ⊢
  rw [←h,←hw]
  linear_combination -(q:ℚ)*eq

theorem qY (z : ℤ) (q : Local) (h : (z:ℚ)=1+2*(q:ℚ)) : Odd z := by
  obtain ⟨b,hb,w,hw⟩ := q.property
  have e : ((z-1)*b : ℤ)=2*w := by
    apply (Int.cast_injective (α:=ℚ))
    push_cast;linear_combination (b:ℚ)*h+2*hw
  have hev : Even ((z-1)*b : ℤ) := ⟨w,by omega⟩
  have ho : Odd (b:ℤ) := by exact_mod_cast hb
  rcases Int.even_mul.mp hev with h|h
  · obtain ⟨k,hk⟩ := h;exact ⟨k,by omega⟩
  · obtain ⟨s,hs⟩ := ho;obtain ⟨r,hr⟩ := h;omega

end Conjectures.OddDenominators

namespace Conjectures.TranslationFlow
open PowerSeries
open scoped PowerSeries
open Conjectures.Reversion Conjectures.OddDenominators
noncomputable section

def qd {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) : Prop :=
  coeff n (q0 u (2^n))=(n:R)*2^n*coeff (n-1) (q0 u (2^n))

structure Prefix (N : ℕ) (u : ℕ → Local) : Prop where
  tail : ∀ k, N<k → u k=0
  even : ∀ k, 2 ∣ u k
  weight : ∀ k : ℕ, (2:Local)^k ∣ ((k:Local)-1)*u k
  equations : ∀ n, 0 < n → n≤N → qd u n

private theorem eq_one (u : ℕ → Local) : qd u 1 := by
  simp only [qd,pow_one,Nat.cast_one,Nat.sub_self,qg,one_mul,mul_one]
  rw [coefficient]
  simp [qT]

theorem z4 : Prefix 0 (fun _ => 0) where
  tail := by simp
  even := by simp
  weight := by simp
  equations := by intro n h h';omega

private theorem qr {R : Type*} [CommRing R] (u w : ℕ → R) (n : ℕ)
    (h : ∀ k≤n,u k=w k) : qd u n ↔ qd w n := by
  have cl := (q2 ..).mp (qf u w ((2:R)^n) (n+1) (fun i hi => h i (by omega)))
  unfold qd
  rw [cl n (by omega),cl (n-1) (by omega)]

theorem z6 (N : ℕ) (u : ℕ → Local) (good : Prefix N u) :
    ∃ w, Prefix (N+1) w ∧ ∀ k≤N,w k=u k := by
  let n:=N+1
  have hn : 0 < n := by omega
  have un : u n=0 := good.tail n (by omega)
  by_cases one : n=1
  · refine ⟨u,⟨fun k hk => good.tail k (by omega),good.even,good.weight,?_⟩,by simp⟩
    intro j hj hj'
    have : j=1 := by omega
    simpa [this] using eq_one u
  let t : Local := 2^n
  let z := (n:Local)*t*coeff (n-1) (q0 u t)-coeff n (q0 u t)
  have h0 : t ∣ coeff n (q0 u 0) := qI u n fun k _ _ => good.weight k
  have hv : t ∣ coeff n (q0 u t) := by
    have a := qt u t n
    convert dvd_add a h0 using 1 <;> ring
  have hz : t ∣ z := dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hv
  obtain ⟨r,hr⟩ := hz
  obtain ⟨c,hc,ec⟩ := qR n (by omega) r
  let w := Function.update u n c
  have wn : w n=c := Function.update_self ..
  have old (j : ℕ) (hj : j<n) : w j=u j := Function.update_of_ne (by omega) ..
  have target : ((n:Local)-1)*c=z := hc.trans hr.symm
  have wgood : Prefix n w := by
    constructor
    · intro k hk;rw [show w k=u k from Function.update_of_ne (by omega) ..,good.tail k (by omega)]
    · intro k
      by_cases e : k=n
      · simpa [e,wn] using ec
      · rw [show w k=u k from Function.update_of_ne e ..];exact good.even _
    · intro k
      by_cases e : k=n
      · subst k;rw [wn,hc];exact dvd_mul_right _ _
      · rw [show w k=u k from Function.update_of_ne e ..];exact good.weight _
    · intro j hj hj'
      by_cases e : j=n
      · subst j
        have a := qM w u t n hn old
        have b := (q2 ..).mp (qf w u t n old) (n-1) (by omega)
        change coeff n (q0 w t)=(n:Local)*t*coeff (n-1) (q0 w t)
        rw [a,b,wn,un,sub_zero,mul_comm c,target]
        dsimp [z];ring
      · apply (qr w u j fun k hk => old k (by omega)).mpr
        exact good.equations j hj (by omega)
  exact ⟨w,wgood,fun k hk => old k (by omega)⟩

def q3 : (n : ℕ) → {u : ℕ → Local // Prefix n u}
  | 0 => ⟨_,z4⟩
  | n+1 => ⟨(z6 n (q3 n).1 (q3 n).2).choose,(z6 n (q3 n).1 (q3 n).2).choose_spec.1⟩

private theorem qJ (n k : ℕ) (h : k≤n) : (q3 n).1 k=(q3 k).1 k := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n hk ih => exact ((z6 n (q3 n).1 (q3 n).2).choose_spec.2 k hk).trans ih

def q7 (k : ℕ) : Local := (q3 k).1 k

theorem qK (k : ℕ) : 2 ∣ q7 k := (q3 k).2.even k

theorem qs (n : ℕ) (hn : 0 < n) : qd q7 n :=
  (qr (q3 n).1 q7 n fun k hk => qJ n k hk).mp ((q3 n).2.equations n hn le_rfl)

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries Finset
open scoped PowerSeries
open Conjectures.Reversion
noncomputable section
variable {R : Type*} [CommRing R]

def coord (u : ℕ → R) : R⟦X⟧ := mk fun k => if k=0 then 1 else u k
def flow (u : ℕ → R) (t : R) : R⟦X⟧ := X*q5 t (q0 u t)

@[simp] theorem ze (u : ℕ → R) : constantCoeff (coord u)=1 := by
  simp [coord,←coeff_zero_eq_constantCoeff_apply]
@[simp] theorem zg (u : ℕ → R) (t : R) : constantCoeff (flow u t)=0 := by simp [flow]
@[simp] theorem qq (u : ℕ → R) (t : R) : coeff 1 (flow u t)=1 := by
  simpa [flow] using coeff_succ_X_mul 0 (q5 t (q0 u t))
theorem qy (u : ℕ → R) (t : R) (n : ℕ) :
    coeff (n+2) (flow u t)=t*coeff n (q0 u t) := by
  rw [flow,coeff_succ_X_mul,z1]

private def q4 (u : ℕ → R) (family : ℕ → R⟦X⟧) : R⟦X⟧ :=
  mk fun d => ∑ k ∈ Icc 1 d, u k*coeff (d-k) (family k)

private theorem qU (u : ℕ → R) (f g : ℕ → R⟦X⟧) :
    q4 u (fun k => f k-g k)=q4 u f-q4 u g := by
  ext d;simp [q4,mul_sub,sum_sub_distrib]

private theorem qL (u : ℕ → R) (t : R) (f : ℕ → R⟦X⟧) :
    q4 u (fun k => X*(C t*f k))=X*(C t*q4 u f) := by
  ext d
  cases d with
  | zero => simp [q4]
  | succ d =>
    simp only [q4,coeff_mk,coeff_succ_X_mul,coeff_C_mul]
    rw [sum_Icc_succ_top (by omega : 1≤d+1)]
    simp only [Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,mul_zero,add_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_Icc.mp hk
    rw [show d+1-k=(d-k)+1 by omega,coeff_succ_X_mul,coeff_C_mul];ring

private theorem qG {A : Type*} [AddCommMonoid A] (d : ℕ) (f : ℕ → A) :
    ∑ k∈range (d+1), f k=f 0+∑ k∈Icc 1 d, f k := by
  rw [show range (d+1)=insert 0 (Icc 1 d) by ext k;simp;omega, sum_insert (by simp)]

private theorem z2 (u : ℕ → R) (c : R⟦X⟧) :
    subst (X*c) (coord u)=1+q4 u (fun k => c^k) := by
  ext d
  rw [q9 _ _ (by simp [q8]),qG]
  simp only [coord,coeff_mk,if_pos,pow_zero,one_mul,map_add,q4]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hh := mem_Icc.mp hk
  rw [if_neg (by omega),mul_pow,coeff_X_pow_mul',if_pos hh.2]

private theorem za (u : ℕ → R) (c : R⟦X⟧) :
    coord u*c=c+q4 u (fun _ => c) := by
  ext d
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (coord u)*coeff j c),qG]
  simp only [coord,coeff_mk,if_pos,one_mul,Nat.sub_zero,map_add,q4]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hh := mem_Icc.mp hk
  rw [if_neg (by omega)]

theorem qj (u : ℕ → R) (t : R) :
    X * subst (flow u t) (coord u)=(coord u-C t*X)*flow u t := by
  let v := q0 u t
  let c := q5 t v
  have h (k : ℕ) : c^k-c=X*(C t*term t v k) := by
    have e := mul_geom_sum c k
    have hc : c-1=X*(C t*v) := by dsimp [c,q5];ring
    dsimp [term];change c^k-c=X*(C t*(v*((∑ j∈range k,c^j)-1)))
    linear_combination -e+((∑ j∈range k,c^j)-1)*hc
  have hw : q4 u (fun k => c^k)-q4 u (fun _ => c) =
      X*(C t*q4 u (term t v)) := by
    rw [←qU,show (fun k => c^k-c)=(fun k => X*(C t*term t v k)) from funext h,qL]
  have hv : v=c+q4 u (term t v) := qi u t
  have hc : c=1+X*(C t*v) := rfl
  change X*subst (X*c) (coord u)=(coord u-C t*X)*(X*c)
  rw [z2]
  have hprod := za u c
  linear_combination X*hw-X*(X*C t)*hv-X*hc-X*hprod

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries
open scoped PowerSeries
open Conjectures.Reversion
noncomputable section
variable {R : Type*} [CommRing R]

@[simp] theorem qa (u : ℕ → R) (t : R) : q8 (flow u t) := by simp [q8,flow]

private theorem qD (u : ℕ → R) (t : R) {y z : R⟦X⟧}
    (hy : q8 y) (hz : q8 z)
    (e : X*subst y (coord u)=(coord u-C t*X)*y)
    (f : X*subst z (coord u)=(coord u-C t*X)*z) : y=z := by
  have close (n : ℕ) : Close n y z := by
    induction n with
    | zero => simp [Close]
    | succ n ih =>
      have h := qP hy hz ih (qz n (coord u))
      have h₁ := mul_dvd_mul (dvd_rfl : (X:R⟦X⟧) ∣ X) h
      have h₂ := mul_dvd_mul (X_dvd_iff.mpr (show constantCoeff (coord u-C t*X-1)=0 by simp)) ih
      rw [←pow_succ'] at h₁ h₂
      apply dvd_sub h₁ h₂ |>.trans
      have same : X*(subst y (coord u)-subst z (coord u))-(coord u-C t*X-1)*(y-z)=y-z := by
        linear_combination e-f
      rw [same]
  ext n
  exact (q2 ..).mp (close (n+1)) n (by omega)

variable [IsDomain R]

theorem zf (u : ℕ → R) (s t : R) :
    subst (flow u t) (flow u s)=flow u (s+t) := by
  let y := flow u t
  let z := subst y (flow u s)
  have hs : HasSubst (flow u s) := HasSubst.of_constantCoeff_zero' (qa u s)
  have ht : HasSubst y := HasSubst.of_constantCoeff_zero' (qa u t)
  have vz : q8 z := (qu (qa u t) _).trans (qa u s)
  apply qD u (s+t) vz (qa ..) _ (qj ..)
  have e := congrArg (subst (S:=R) y) (qj u s)
  change subst y (X*subst (flow u s) (coord u)) = subst y ((coord u-C s*X)*flow u s) at e
  simp only [subst_mul ht,subst_sub ht,subst_X ht,subst_C,subst_comp_subst_apply hs ht] at e
  change y*subst z (coord u)=(subst y (coord u)-C s*y)*z at e
  have f : X*subst y (coord u)=(coord u-C t*X)*y := qj u t
  have ne : y≠0 := by
    intro h
    have a : coeff 1 y=1 := qq u t
    rw [h,map_zero] at a
    exact zero_ne_one a
  apply mul_left_cancel₀ ne
  rw [map_add]
  linear_combination X*e+z*f

export OMA.S_oeis_a393870 (iterate)

theorem z8 (u : ℕ → R) : flow u 0=X := by simp [flow,q5]

theorem qX (u : ℕ → R) (k : ℕ) : iterate (flow u 1) k=flow u (k:R) := by
  induction k with
  | zero => simp [iterate,z8]
  | succ k ih => rw [iterate,ih,zf,Nat.cast_succ]

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries Finset
open scoped PowerSeries
open Conjectures.Reversion
noncomputable section
variable {R : Type*} [CommRing R] [IsDomain R]

export OMA.S_oeis_a393870 (Tangent)

theorem qH {f : R⟦X⟧} (hf : Tangent f) (d : ℕ) : coeff d (f^d)=1 := by
  obtain ⟨v,hv⟩ := X_dvd_iff.mpr hf.1
  have c : constantCoeff v=1 := by
    have q := hf.2
    rw [hv,show (1:ℕ)=0+1 by rfl,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at q
    exact q
  rw [hv,mul_pow,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_pow,c,one_pow]

theorem qV {f g : R⟦X⟧} (hf : Tangent f) (hg : Tangent g) :
    Tangent (subst f g) := by
  refine ⟨(qu hf.1 g).trans hg.1,?_⟩
  rw [q9 _ _ hf.1]
  simp [sum_range_succ,hf.2,hg.2]

theorem qC {f : R⟦X⟧} (hf : Tangent f) (k : ℕ) : Tangent (iterate f k) := by
  induction k with
  | zero => simp [iterate,Tangent,q8]
  | succ k ih => exact qV hf ih

private theorem qm {a b f g : R⟦X⟧} (ha : Tangent a) (hb : Tangent b)
    (hf : Tangent f) (hg : Tangent g) (d : ℕ) (hd : 2≤d) (ab : Close d a b) (fg : Close d f g) :
    coeff d (subst a f)-coeff d (subst b g)=coeff d a-coeff d b+(coeff d f-coeff d g) := by
  rw [q9 _ _ ha.1,q9 _ _ hb.1,←sum_sub_distrib]
  have eq (j : ℕ) (hj : j∈range (d+1)) :
      coeff j f*coeff d (a^j)-coeff j g*coeff d (b^j) =
      (if j=1 then coeff d a-coeff d b else 0)+(if j=d then coeff d f-coeff d g else 0) := by
    by_cases e : j=1
    · subst j;simp [hf.2,hg.2,show 1≠d by omega]
    by_cases last : j=d
    · subst j;simp [qH ha,qH hb,e]
    have lt : j<d := by have := mem_range.mp hj;omega
    rw [(q2 ..).mp fg j lt]
    have poweq : coeff d (a^j)=coeff d (b^j) := by
      rcases j with _|j
      · simp
      exact (q2 ..).mp (qN ab ha.1 hb.1 j (by omega)) d (by omega)
    simp [poweq,e,last]
  rw [sum_congr rfl eq,sum_add_distrib]
  simp [show 1<d+1 by omega]

theorem qw {a b : R⟦X⟧} (ha : Tangent a) (hb : Tangent b) (d : ℕ)
    (ab : Close d a b) (k : ℕ) : Close d (iterate a k) (iterate b k) := by
  induction k with
  | zero => exact qz .. 
  | succ k ih => exact qP ha.1 hb.1 ab ih

theorem qn {a b : R⟦X⟧} (ha : Tangent a) (hb : Tangent b) (d : ℕ)
    (hd : 2≤d) (ab : Close d a b) (k : ℕ) :
    coeff d (iterate a k)-coeff d (iterate b k)=(k:R)*(coeff d a-coeff d b) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate,iterate,qm ha hb (qC ha k) (qC hb k) d hd ab (qw ha hb d ab k),ih,Nat.cast_succ]
    ring

theorem qZ {S : Type*} [CommRing S] [IsDomain S] (h : R →+* S)
    {f : R⟦X⟧} (hf : q8 f) (k : ℕ) :
    map h (iterate f k)=iterate (map h f) k := by
  induction k with
  | zero => simp [iterate,map_X]
  | succ k ih =>
    change map h (subst f (iterate f k))=subst (map h f) (iterate (map h f) k)
    calc
      _ = subst (map h f) (map h (iterate f k)) := map_subst (h:=h) (HasSubst.of_constantCoeff_zero' hf) _
      _ = _ := by rw [ih]

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries
open scoped PowerSeries
open Conjectures.Reversion Conjectures.OddDenominators
noncomputable section
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]

export OMA.S_oeis_a393870 (Defines)

def q6 : Local⟦X⟧ := flow q7 1
def qb : ℚ⟦X⟧ := map qW.subtype q6

theorem qQ : Defines q6 := by
  refine ⟨⟨qa ..,qq ..⟩,?_,?_⟩
  · change coeff (0+2) (flow q7 1)=1
    simp [qy]
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [q6,qX,Nat.cast_pow,Nat.cast_ofNat,qy]
    have a := qs (m+1) (by omega)
    simp only [qd,Nat.add_sub_cancel] at a
    change (2:Local)^(m+1)*coeff (m+1) (q0 q7 (2^(m+1))) = ((m+1:ℕ):Local)*2^(m+1)*(2^(m+1)*coeff m (q0 q7 (2^(m+1))))
    rw [a];ring

theorem z0 (h : R →+* S) {f : R⟦X⟧} (hf : Defines f) : Defines (map h f) := by
  obtain ⟨⟨h0,h1⟩,h2,eq⟩ := hf
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change constantCoeff (map h f)=0
    simpa only [←coeff_zero_eq_constantCoeff_apply,coeff_map,map_zero] using congrArg h h0
  · simp [coeff_map,h1]
  · simp [coeff_map,h2]
  · intro n hn
    rw [←qZ h h0,coeff_map,coeff_map,eq n hn]
    simp only [map_mul,map_natCast,map_pow,map_ofNat]

theorem q1 : Defines qb := z0 _ qQ

private theorem qB {A : Type*} [CommRing A] (n : ℕ) :
    coeff n (q0 (fun _ => (0:A)) 1)=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [coefficient];simp [ih]

theorem z9 (k : ℕ) : (2:Local) ∣ coeff (k+1) q6-1 := by
  cases k with
  | zero => simp [q6]
  | succ k =>
    change (2:Local) ∣ coeff (k+2) (flow q7 1)-1
    rw [qy,one_mul]
    let I : Ideal Local := Ideal.span {2}
    let f := Ideal.Quotient.mk I
    have z (j : ℕ) : f (q7 j)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (qK j))
    have e := congrArg (coeff k) (ql f q7 1)
    simp only [coeff_map,map_one,funext z,qB] at e
    apply Ideal.mem_span_singleton.mp
    change _ ∈ I
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (_-1)=0
    rw [map_sub,e,map_one,sub_self]

theorem qp {f g : ℚ⟦X⟧} (hf : Defines f) (hg : Defines g) : f=g := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|d
    · simpa only [coeff_zero_eq_constantCoeff_apply] using hf.1.1.trans hg.1.1.symm
    rcases d with _|d
    · exact hf.1.2.trans hg.1.2.symm
    rcases d with _|d
    · exact hf.2.1.trans hg.2.1.symm
    let n := d+1
    have cl : Close (n+2) f g := (q2 ..).mpr ih
    have low := (q2 ..).mp (qw hf.1 hg.1 _ cl (2^n)) (n+1) (by omega)
    have diff := qn hf.1 hg.1 (n+2) (by omega) cl (2^n)
    rw [hf.2.2 n (by omega),hg.2.2 n (by omega),low,sub_self] at diff
    have p : (2:ℚ)^n≠0 := by positivity
    push_cast at diff
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_left p)

end
end Conjectures.TranslationFlow

namespace Conjectures.TranslationFlow
open PowerSeries
open scoped PowerSeries
open Conjectures.Reversion Conjectures.OddDenominators
noncomputable section

theorem qA (d : ℕ) : ∃ z : ℤ, coeff d qb=(z:ℚ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|d
    · exact ⟨0,by simpa [coeff_zero_eq_constantCoeff_apply] using q1.1.1⟩
    rcases d with _|d
    · exact ⟨1,by simpa using q1.1.2⟩
    rcases d with _|d
    · exact ⟨1,by simpa using q1.2.1⟩
    let n := d+1
    let D := n+2
    let z (j : ℕ) : ℤ := if hj : j<D then (ih j hj).choose else 0
    let g : ℤ⟦X⟧ := mk z
    let φ := Int.castRingHom ℚ
    let b := map φ g
    have cl : Close D qb b := by
      apply (q2 ..).mpr
      intro j hj
      change coeff j qb=coeff j (map φ (mk z))
      rw [coeff_map,coeff_mk]
      simpa [φ,z,hj] using (ih j hj).choose_spec
    have b0 : coeff 0 b=0 := by
      rw [←(q2 ..).mp cl 0 (by dsimp [D,n];omega),coeff_zero_eq_constantCoeff_apply]
      exact q1.1.1
    have bt : Tangent b := ⟨by change constantCoeff b=0; rw [←coeff_zero_eq_constantCoeff_apply];exact b0,
      ((q2 ..).mp cl 1 (by dsimp [D,n];omega)).symm.trans q1.1.2⟩
    have gz : q8 g := by
      change (φ (coeff 0 g))=0 at b0
      change ((coeff 0 g : ℤ):ℚ)=0 at b0
      change constantCoeff g=0
      rw [←coeff_zero_eq_constantCoeff_apply];exact_mod_cast b0
    have bD : coeff D b=0 := by simp [b,g,z,coeff_map]
    have it (k : ℕ) : coeff k (iterate b (2^n))=((coeff k (iterate g (2^n)):ℤ):ℚ) := by
      rw [show iterate b (2^n)=map φ (iterate g (2^n)) from (qZ φ gz _).symm,coeff_map]
      rfl
    have low := (q2 ..).mp (qw q1.1 bt D cl (2^n)) (n+1) (by dsimp [D];omega)
    have eq := qn q1.1 bt D (by dsimp [D];omega) cl (2^n)
    rw [bD,sub_zero,q1.2.2 n (by dsimp [n];omega),low,it,it] at eq
    push_cast at eq
    let w : ℤ := (n:ℤ)*2^n*coeff (n+1) (iterate g (2^n))-coeff D (iterate g (2^n))
    have scaled : ((coeff D q6:Local):ℚ)*2^n=(w:ℚ) := by
      change coeff D qb*2^n=(w:ℚ)
      dsimp [w];push_cast;linear_combination -eq
    exact qx (coeff D q6) n w scaled

theorem qS (k : ℕ) : ∃ z : ℤ, Odd z ∧ coeff (k+1) qb=(z:ℚ) := by
  obtain ⟨z,hz⟩ := qA (k+1)
  obtain ⟨q,hq⟩ := z9 k
  refine ⟨z,qY z q ?_,hz⟩
  have h := congrArg qW.subtype hq
  change ((coeff (k+1) q6:Local):ℚ)-1=2*(q:ℚ) at h
  change ((coeff (k+1) q6:Local):ℚ)=(z:ℚ) at hz
  linarith

theorem hanna_iteration : (∃! f : ℚ⟦X⟧, Defines f) ∧
    ∀ f : ℚ⟦X⟧, Defines f → ∀ k : ℕ, ∃ z : ℤ, Odd z ∧ coeff (k+1) f=(z:ℚ) := by
  refine ⟨⟨qb,q1,fun f hf => qp hf q1⟩,?_⟩
  intro f hf k
  rw [qp hf q1]
  exact qS k

end
end Conjectures.TranslationFlow

theorem OMA.solution : type_of% @OMA.S_oeis_a393870.main := Conjectures.TranslationFlow.hanna_iteration
