import OMAStatements.S_oeis_a052870
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Conjectures.SetGrammar
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

abbrev q0 := Finset.equivBitIndices

theorem q1 {t b : ℕ} (hb : b∈q0 t) : (Nat.unpair b).2<t := by
  have h : b∈t.bitIndices := by simpa [q0] using hb
  exact (Nat.unpair_right_le b).trans_lt ((Nat.lt_two_pow_self).trans_le (Nat.two_pow_le_of_mem_bitIndices h))

def mass (t : ℕ) : ℕ :=
  (q0 t).attach.sum (fun b => (Nat.unpair b.val).1+1+mass (Nat.unpair b.val).2)
termination_by t
decreasing_by exact q1 b.property

def q2 (b : ℕ) := (Nat.unpair b).1+1+mass (Nat.unpair b).2
theorem q3 (t : ℕ) : mass t=∑ b∈q0 t,q2 b := by
  rw [mass,← sum_attach (q0 t) q2]
  rfl

theorem q4 (b : ℕ) : 0<q2 b := by unfold q2;omega
theorem q5 (j s : ℕ) : q2 (Nat.pair j s)=j+1+mass s := by simp [q2]

theorem q6 {t b : ℕ} (hb : b∈q0 t) : q2 b≤mass t := by
  rw [q3]
  exact single_le_sum (f:=q2) (fun _ _ => Nat.zero_le _) hb

def bound : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (((range (n+1) ×ˢ bound n).image (fun p => Nat.pair p.1 p.2)).powerset).image q0.symm

theorem q7 (n t : ℕ) (ht : mass t≤n) : t∈bound n := by
  induction n generalizing t with
  | zero =>
    have eq : q0 t=∅ := eq_empty_iff_forall_notMem.mpr (fun b hb => by
      have a:=q6 hb;have h:=q4 b;omega)
    have zero : q0 0=∅ := by decide
    have := q0.injective (eq.trans zero.symm)
    simp [bound,this]
  | succ n ih =>
    apply mem_image.mpr ⟨q0 t,mem_powerset.mpr _,q0.symm_apply_apply t⟩
    intro b hb
    have small:=le_trans (q6 hb) ht
    unfold q2 at small
    apply mem_image.mpr ⟨Nat.unpair b,mem_product.mpr ⟨mem_range.mpr (by omega),ih _ (by omega)⟩,Nat.pair_unpair b⟩

def q8 (k : ℕ) := (bound k).filter fun t => mass t=k
@[simp] theorem q9 {k t : ℕ} : t∈q8 k ↔ mass t=k := by
  simp only [q8,mem_filter,and_iff_right_iff_imp]; exact fun h => q7 _ _ h.le

def qa (n : ℕ) := ((range n ×ˢ bound n).image (fun p => Nat.pair p.1 p.2)).filter
  fun b => q2 b≤n
@[simp] theorem qb {n b : ℕ} : b∈qa n ↔ q2 b≤n := by
  rw [qa,mem_filter,and_iff_right_iff_imp]
  intro h
  unfold q2 at h
  exact mem_image.mpr ⟨Nat.unpair b,mem_product.mpr ⟨mem_range.mpr (by omega),q7 _ _ (by omega)⟩,Nat.pair_unpair b⟩

def qc (n : ℕ) := (q8 n).card
def qd (n : ℕ) := ((qa n).filter (fun b => q2 b=n)).card

theorem qe (n : ℕ) : qd (n+1)=∑ k∈range (n+1),qc k := by
  unfold qd qc
  rw [← card_biUnion (s:=range (n+1)) (t:=q8) (by
    intro i _ j _ ne;apply disjoint_left.mpr;intro t h₁ h₂;exact ne ((q9.mp h₁).symm.trans (q9.mp h₂)))]
  apply card_bij (fun b _ => (Nat.unpair b).2)
  · intro b hb
    have e:=(mem_filter.mp hb).2
    unfold q2 at e
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (by omega),q9.mpr rfl⟩
  · intro a ha b hb eq
    have ea:=(mem_filter.mp ha).2;have eb:=(mem_filter.mp hb).2
    unfold q2 at ea eb
    rw [eq] at ea
    have e : Nat.unpair a=Nat.unpair b := Prod.ext (by omega) eq
    simpa only [Nat.pair_unpair] using congrArg (fun x : ℕ×ℕ => Nat.pair x.1 x.2) e
  · intro t ht
    obtain ⟨k,hk,ht⟩:=mem_biUnion.mp ht
    have le:=mem_range.mp hk
    have e:=q9.mp ht
    let b:=Nat.pair (n-k) t
    have w : q2 b=n+1 := by rw [q5,e];omega
    exact ⟨b,mem_filter.mpr ⟨qb.mpr w.le,w⟩,by simp [b]⟩

theorem qf (n : ℕ) : qd (n+1)-qd n=qc n := by
  rw [qe,sum_range_succ]
  cases n with
  | zero => simp [qd,qa]
  | succ n => rw [qe];omega

end
end Conjectures.SetGrammar

namespace Conjectures.SetGrammar
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
abbrev qg := ℚ⟦X⟧

def A : qg := mk fun n => ((qd (n+1)-qd n:ℕ):ℚ)
def B : qg := mk fun n => (qd n:ℚ)
def qh (N : ℕ) : qg := ∏ b∈qa N,(1+X^(q2 b))
def qi (N : ℕ) : qg := ∏ d∈range N,∏ k∈range (d+1),
  (1+X^(d+1))^(qc k)

@[simp] theorem qj (n : ℕ) : coeff n A=(qc n:ℚ) := by simp [A,qf]
@[simp] theorem qk (n : ℕ) : coeff n B=(qd n:ℚ) := by simp [B]

theorem ql {n N : ℕ} (h : n≤N) :
    (((qa N).powerset).filter (fun s => ∑ b∈s,q2 b=n)).card=qc n := by
  unfold qc
  apply card_bij (fun s _ => q0.symm s)
  · intro s hs
    rw [q9,q3,q0.apply_symm_apply]
    exact (mem_filter.mp hs).2
  · intro _ _ _ _ e;exact q0.symm.injective e
  · intro t ht
    have eq:=q9.mp ht
    refine ⟨q0 t,mem_filter.mpr ⟨mem_powerset.mpr ?_,(q3 t).symm.trans eq⟩,
      q0.symm_apply_apply t⟩
    intro b hb
    exact qb.mpr ((q6 hb).trans (eq ▸ h))

theorem qm {n N : ℕ} (h : n≤N) : coeff n (qh N)=coeff n A := by
  rw [qh,prod_one_add,map_sum]
  simp_rw [prod_pow_eq_pow_sum,coeff_X_pow]
  rw [sum_boole,qj]
  exact_mod_cast (by
    simpa only [eq_comm] using ql h :
    (((qa N).powerset).filter (fun s => n=∑ b∈s,q2 b)).card=qc n)

theorem qn (N w : ℕ) (hw : w≤N) :
    ((qa N).filter fun b => q2 b=w)=((qa w).filter fun b => q2 b=w) := by
  ext b
  simp only [mem_filter,qb]
  omega

theorem qo (N : ℕ) : qh N=∏ w∈range (N+1),(1+(X:qg)^w)^qd w := by
  rw [qh,← prod_fiberwise_of_maps_to (s:=qa N) (t:=range (N+1)) (g:=q2)
    (fun b hb => mem_range.mpr (by have := qb.mp hb;omega)) (fun b => (1+(X:qg)^q2 b))]
  apply prod_congr rfl
  intro w hw
  rw [prod_congr rfl (g:=fun _ => 1+(X:qg)^w) (fun b hb => by rw [(mem_filter.mp hb).2]),
    prod_const,qn _ _ (by simpa using mem_range.mp hw)]
  rfl

theorem qp {n N : ℕ} (h : n≤N) : coeff n (qi N)=coeff n A := by
  rw [← qm h,qo,prod_range_succ',qi]
  have z : qd 0=0 := by simp [qd,qa]
  rw [z,pow_zero,mul_one]
  apply congrArg (coeff n)
  apply prod_congr rfl
  intro d _
  rw [prod_pow_eq_pow_sum,qe]

end
end Conjectures.SetGrammar

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev qq (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem qr (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem qs (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem close_add {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring
theorem close_sub {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem qt {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem qu {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : qq a) (hg : qq g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem qv {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem qw {a : PS R} (h : qq a) {k : ℕ} (hk : 0<k) : qq (a^k) := by
  simp only [qq,map_pow,h,zero_pow hk.ne']

theorem qx {n : ℕ} {a b : PS R} (h : Close n a b) (ha : qq a) (hb : qq b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact qu (qv h j) h (qw ha hj) hb

theorem qy (a f : PS R) (ha : qq a) (n : ℕ) :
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

theorem qz {a : PS R} (ha : qq a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,qy _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem qA {n : ℕ} {a b f g : PS R} (ha : qq a) (hb : qq b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (qr ..).mpr
  intro k hk
  rw [qy _ _ ha,qy _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(qr ..).mp fg j (by simp only [mem_range] at hj; omega),
    (qr ..).mp (qv ab j) k hk]

end
end Conjectures.Reversion

namespace Conjectures.GrammarLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section
abbrev S := ℚ⟦X⟧

def qB (f : S) := subst f (PowerSeries.exp ℚ)
def qC : S := mk fun n => if n=0 then 0 else (-1:ℚ)^(n+1)/(n:ℚ)
def atom (w : ℕ) : S := subst (X^w) qC

theorem qD : qq qC := by rw [qq,← coeff_zero_eq_constantCoeff_apply]; simp [qC]
theorem qE {w : ℕ} (hw : 0<w) : qq (atom w) :=
  (qz (qw (by simp [qq] : qq (X:S)) hw) _).trans qD

theorem qF {f g z : S} (init : constantCoeff f=constantCoeff g)
    (d₁ : derivative ℚ f=f*z) (d₂ : derivative ℚ g=g*z) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using init
  | succ n =>
    apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
    rw [← coeff_derivative,← coeff_derivative,d₁,d₂,coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e:=mem_antidiagonal.mp hij
    change i+j=n at e
    rw [ih i (by omega)]

theorem qG {f : S} (hf : qq f) : constantCoeff (qB f)=1 :=
  (qz hf _).trans constantCoeff_exp

theorem qH {f : S} (hf : qq f) : derivative ℚ (qB f)=qB f*derivative ℚ f := by
  rw [qB,derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp]

theorem qI {f g : S} (hf : qq f) (hg : qq g) :
    qB (f+g)=qB f*qB g := by
  have vs : qq (f+g) := by simp [qq,hf,hg]
  apply qF (z:=derivative ℚ (f+g))
  · rw [qG vs,map_mul,qG hf,qG hg,one_mul]
  · exact qH vs
  · rw [Derivation.leibniz,qH hf,qH hg,map_add];simp only [smul_eq_mul];ring

theorem qJ : qB 0=1 := by
  have vz : qq (0:S) := by simp [qq]
  apply qF (z:=0)
  · simp [qG vz]
  · simpa using qH vz
  · simp

theorem qK (n : ℕ) : coeff n (derivative ℚ qC)=(-1:ℚ)^n := by
  rw [coeff_derivative,qC,coeff_mk,if_neg (Nat.succ_ne_zero _),pow_succ _ (n+1),pow_succ _ n]
  push_cast;field_simp

theorem qL : qB qC=1+X := by
  apply qF (z:=derivative ℚ qC)
  · rw [qG qD];simp
  · exact qH qD
  · rw [map_add,derivative_one,derivative_X,zero_add,add_mul,one_mul]
    ext n
    cases n with
    | zero => rw [map_add,coeff_zero_X_mul,qK];norm_num
    | succ n =>
      rw [map_add,coeff_succ_X_mul,qK,qK,pow_succ,coeff_one,if_neg (by omega)]
      ring

theorem qM {a : S} (h : HasSubst a) : subst a (1:S)=1 := by
  rw [← coe_substAlgHom (R:=ℚ) h,map_one]

theorem qN {w : ℕ} (hw : 0<w) : qB (atom w)=1+X^w := by
  have hx:=(HasSubst.of_constantCoeff_zero' (qw (by simp [qq] : qq (X:S)) hw))
  have h:=congrArg (subst ((X:S)^w) : S → S) qL
  rw [qB,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' qD) hx,
    subst_add hx,qM hx,subst_X hx] at h
  exact h

theorem qO {ι : Type*} (s : Finset ι) (w : ι → ℕ) (h : ∀ i∈s,0<w i) :
    qB (∑ i∈s,atom (w i))=∏ i∈s,(1+X^(w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qJ]
  | insert i s hi ih =>
    have rest : ∀ j∈s,0<w j := fun j hj => h j (mem_insert_of_mem hj)
    have v : qq (∑ j∈s,atom (w j)) := by
      rw [qq,map_sum];exact sum_eq_zero fun j hj => qE (rest j hj)
    rw [sum_insert hi,prod_insert hi,qI (qE (h i (mem_insert_self ..))) v,qN (h i (mem_insert_self ..)),ih rest]

end
end Conjectures.GrammarLog

namespace Conjectures.SetGrammar
open PowerSeries Finset Reversion GrammarLog
open scoped PowerSeries
noncomputable section

def qP (k : ℕ) : ℚ := (-1:ℚ)^(k+1)/(k:ℚ)
def qQ (k : ℕ) : qg := C (qP k)*subst (X^k) A*X^k*(1-X^k)⁻¹
def qR : qg := mk fun n => coeff n (∑ j∈range n,qQ (j+1))

theorem B_eq : B*(1-X)=X*A := by
  ext n
  rw [mul_sub,mul_one,map_sub]
  cases n with
  | zero => simp [qd,qa]
  | succ n =>
    rw [coeff_succ_mul_X,coeff_succ_X_mul,qj,qk,qk]
    have h := qe n
    rw [sum_range_succ] at h
    have old : (∑ k∈range n,qc k)=qd n := by
      cases n with
      | zero => simp [qd,qa]
      | succ n => exact (qe n).symm
    rw [old] at h
    exact (Nat.cast_sub (R:=ℚ) (show qd n≤qd (n+1) by omega)).symm.trans (by rw [qf])

theorem xvan {w : ℕ} (h : 0<w) : qq ((X:qg)^w) :=
  qw (by simp [qq]) h

theorem qS {k : ℕ} (hk : 0<k) : qQ k=C (qP k)*subst (X^k) B := by
  have hx:=HasSubst.of_constantCoeff_zero' (xvan hk)
  have h:=congrArg (subst ((X:qg)^k) : qg → qg) B_eq
  rw [subst_mul hx,subst_sub hx,qM hx,subst_X hx,subst_mul hx,subst_X hx] at h
  have u : constantCoeff (1-(X:qg)^k)≠0 := by simp [zero_pow hk.ne']
  have e : subst (X^k) B=(X:qg)^k*subst (X^k) A*(1-(X:qg)^k)⁻¹ := by
    rw [← h,mul_assoc,PowerSeries.mul_inv_cancel _ u,mul_one]
  rw [qQ,e];ring

def qT (N : ℕ) : qg := ∑ b∈qa N,X^(q2 b)

theorem qU {n N : ℕ} (hn : n≤N) : coeff n (qT N)=coeff n B := by
  rw [qT,map_sum,qk]
  simp_rw [coeff_X_pow]
  rw [sum_boole]
  have eq : ((qa N).filter (fun b => n=q2 b))=((qa n).filter (fun b => q2 b=n)) := by
    rw [← qn N n hn]
    ext b;simp only [mem_filter,eq_comm]
  rw [eq];rfl

theorem qV {k : ℕ} (hk : 0<k) (N : ℕ) : subst ((X:qg)^k) (qT N)=
    ∑ b∈qa N,(X:qg)^(q2 b*k) := by
  let hx:=HasSubst.of_constantCoeff_zero' (xvan hk)
  unfold qT
  rw [← coe_substAlgHom (R:=ℚ) hx,map_sum]
  apply sum_congr rfl
  intro b _
  rw [map_pow,coe_substAlgHom,subst_X hx,← pow_mul,Nat.mul_comm]

theorem qW {w : ℕ} (hw : 0<w) (n : ℕ) : coeff n (atom w)=
    ∑ j∈range n,qP (j+1)*coeff n ((X:qg)^(w*(j+1))) := by
  rw [atom,qy _ _ (xvan hw),sum_range_succ']
  simp only [qC,coeff_mk,if_neg (Nat.succ_ne_zero _),← pow_mul,qP]
  simp

theorem qX {n N : ℕ} (hn : n≤N) :
    coeff n qR=coeff n (∑ b∈qa N,atom (q2 b)) := by
  rw [qR,coeff_mk,map_sum,map_sum]
  simp_rw [qW (q4 _) n]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [qS (Nat.succ_pos _),coeff_C_mul,← mul_sum,← map_sum,← qV (Nat.succ_pos _)]
  apply congrArg (fun v : ℚ => qP (j+1)*v)
  have cp : Close (n+1) B (qT N) := (qr ..).mpr (fun i hi => (qU (by omega : i≤N)).symm)
  exact (qr ..).mp (qA (xvan (Nat.succ_pos j)) (xvan (Nat.succ_pos j)) (qs _ _) cp) n (by omega)

theorem qY {n N : ℕ} (hn : n≤N) :
    coeff n (∑ j∈range N,qQ (j+1))=coeff n qR := by
  rw [qR,coeff_mk,map_sum,map_sum]
  symm
  apply sum_subset (range_mono hn)
  intro j _ hj
  have lt : n<j+1 := by simp only [mem_range] at hj; omega
  apply (X_pow_dvd_iff.mp (show (X:qg)^(j+1)∣qQ (j+1) from
    ⟨C (qP (j+1))*subst (X^(j+1)) A*(1-X^(j+1))⁻¹,by unfold qQ; ring⟩)) n lt

theorem qZ : qq qR := by rw [qq,← coeff_zero_eq_constantCoeff_apply,qR,coeff_mk];simp

theorem z0 : A=qB qR := by
  ext n
  let s:=∑ b∈qa n,atom (q2 b)
  have vs : qq s := by
    rw [qq,map_sum];exact sum_eq_zero fun b _ => qE (q4 b)
  have h : Close (n+1) qR s := (qr ..).mpr (fun i hi => qX (by omega : i≤n))
  have he : coeff n (qB qR)=coeff n (qB s) :=
    (qr ..).mp (qA qZ vs h (qs _ (PowerSeries.exp ℚ))) n (by omega)
  rw [he,show qB s=qh n from qO _ _ (fun b _ => q4 b),qm (le_refl n)]

end
end Conjectures.SetGrammar

namespace Conjectures.SetGrammar
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def grammar (m : ℕ → ℕ) : Prop := ∀ t, m t =
  ∑ b ∈ Finset.equivBitIndices t, ((Nat.unpair b).1+1+m (Nat.unpair b).2)
def branches (m : ℕ → ℕ) (n : ℕ) := Nat.card {b : ℕ //
  (Nat.unpair b).1+1+m (Nat.unpair b).2=n}
def differences (m : ℕ → ℕ) (n : ℕ) := branches m (n+1)-branches m n
def series (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => (differences m n:ℚ)
def partialProduct (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ :=
  ∏ d∈range N,∏ k∈range (d+1),(1+X^(d+1))^differences m k
def partialLog (m : ℕ → ℕ) (N : ℕ) : ℚ⟦X⟧ := ∑ j∈range N,
  C ((-1:ℚ)^((j+1)+1)/((j+1:ℕ):ℚ)) * subst (X^(j+1)) (series m) *
    X^(j+1) * (1-X^(j+1))⁻¹
def logArgument (m : ℕ → ℕ) : ℚ⟦X⟧ := mk fun n => coeff n (partialLog m n)

theorem z1 : ∃! m,grammar m := by
  refine ⟨mass,q3,?_⟩
  intro m hm
  funext t
  induction t using Nat.strong_induction_on with | _ t ih
  rw [hm t,q3]
  exact sum_congr rfl fun b hb => by rw [ih _ (q1 hb)];rfl

theorem z2 (n : ℕ) : branches mass n=qd n := by
  let s:=(qa n).filter fun b => q2 b=n
  have eq : ∀ b : ℕ, q2 b=n ↔ b∈s := by
    intro b
    simp only [s,mem_filter,qb]
    exact ⟨fun h => ⟨h.le,h⟩,And.right⟩
  change Nat.card {b : ℕ // q2 b=n}=s.card
  calc
    _ = Nat.card s := Nat.card_congr (Equiv.subtypeEquivRight eq)
    _ = s.card := by simp [Nat.card_eq_fintype_card]

theorem z3 (n : ℕ) : differences mass n=qc n := by
  simp only [differences,z2,qf]

theorem z4 : series mass=A := by ext n;simp [series,z3]
theorem z5 (N : ℕ) : partialProduct mass N=qi N := by
  simp only [partialProduct,qi,z3]
theorem z6 (N : ℕ) : partialLog mass N=∑ j∈range N,qQ (j+1) := by
  simp only [partialLog,qQ,qP,z4]
theorem z7 : logArgument mass=qR := by
  ext n; simp only [logArgument,qR,coeff_mk,z6]

theorem manyama : (∃! m,grammar m) ∧ ∀ m,grammar m →
    series m=subst (logArgument m) (PowerSeries.exp ℚ) ∧
    ∀ n N : ℕ,n≤N →
      coeff n (partialProduct m N)=coeff n (series m) ∧
      coeff n (partialLog m N)=coeff n (logArgument m) := by
  refine ⟨z1,?_⟩
  intro m hm
  have h := z1.unique hm (show grammar mass from q3)
  subst m
  rw [z4,z7]
  exact ⟨z0,fun n N hn => ⟨by rw [z5];exact qp hn,
    by rw [z6];exact qY hn⟩⟩

end
end Conjectures.SetGrammar

theorem OMA.solution : type_of% @OMA.S_oeis_a052870.main := Conjectures.SetGrammar.manyama
