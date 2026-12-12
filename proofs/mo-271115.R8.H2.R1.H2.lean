import OMAReductions.R_mo_271115_R8_H2_R1
import Mathlib

/-! Eventual one-shuffle column transversals on all cyclic board sides.
Credit: @Katsurado
-/
namespace RoughN55
namespace ToroidalConvexCost
open Finset
variable {I : Type*} [DecidableEq I]
def probability (M : Finset I) (p : I→ℝ) (s : Finset I) : ℝ :=
  ∏i∈M,if i∈s then p i else 1-p i
def mean (M : Finset I) (p : I→ℝ) (f : ℕ→ℝ) (r : ℕ) : ℝ :=
  ∑ s∈M.powerset, f (r+s.card)*probability M p s
theorem insert_mean (M : Finset I) (i : I) (fresh : i∉M) (p : I→ℝ) (f : ℕ→ℝ) (r : ℕ) :
    mean (insert i M) p f r = (1-p i)*mean M p f r + p i*mean M p f (r+1) := by
  classical
  unfold mean
  rw [sum_powerset_insert fresh,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro s hs
    have off : i∉s := fun h=> fresh (mem_powerset.mp hs h)
    simp only [probability,prod_insert fresh,if_neg off]
    ring
  · apply sum_congr rfl
    intro s hs
    have off : i∉s := fun h=> fresh (mem_powerset.mp hs h)
    have old : probability M p (insert i s)=probability M p s := by
      apply prod_congr rfl
      intro j hj
      have ne : j≠i := fun eq=> fresh (eq ▸ hj)
      simp [ne]
    rw [card_insert_of_notMem off]
    have one : probability (insert i M) p (insert i s)=p i*probability M p s := by
      simp only [probability,prod_insert fresh,mem_insert_self,if_true] at old ⊢
      rw [old]
    rw [one,show r+(s.card+1)=(r+1)+s.card by omega]
    ring
theorem total (M : Finset I) (p : I→ℝ) (r : ℕ) : mean M p (fun _=>1) r=1 := by
  induction M using Finset.induction_on generalizing r with
  | empty => simp [mean,probability]
  | insert i M fresh ih => rw [insert_mean M i fresh,ih,ih];ring
theorem mass_prob (M : Finset I) (p : I→ℝ) : (∑s∈M.powerset,probability M p s)=1 := by
  simpa [mean] using total M p 0
theorem nonneg (M : Finset I) (p : I→ℝ) (inside : ∀i,0 ≤ p i ∧ p i ≤ 1) (s : Finset I) :
    0 ≤ probability M p s := by
  apply prod_nonneg
  intro i _
  split <;> first | exact (inside i).1 | exact sub_nonneg.mpr (inside i).2
theorem mean_congr (M : Finset I) {p q : I→ℝ} (agree : ∀i∈M,p i=q i)
    (f : ℕ→ℝ) (r : ℕ) : mean M p f r=mean M q f r := by
  apply sum_congr rfl
  intro s _
  apply congrArg (fun z=> f (r+s.card)*z)
  apply prod_congr rfl
  intro i hi
  rw [agree i hi]
theorem second (M : Finset I) (p : I→ℝ) (inside : ∀i,0 ≤ p i ∧ p i ≤ 1)
    (f : ℕ→ℝ) (convex : ∀r,1+2*f (r+1) ≤ f r+f (r+2)) :
    1+2*mean M p f 1 ≤ mean M p f 0 + mean M p f 2 := by
  have each (s : Finset I) :
      (1+2*f (1+s.card))*probability M p s ≤
        (f (0+s.card)+f (2+s.card))*probability M p s := by
    apply mul_le_mul_of_nonneg_right _ (nonneg M p inside s)
    simpa [Nat.add_comm] using convex s.card
  have bound := sum_le_sum (s:=M.powerset) (fun s _=> each s)
  unfold mean
  simpa only [add_mul,one_mul,mul_assoc,sum_add_distrib,←mul_sum,mass_prob] using bound
noncomputable def midpoint (p : I→ℝ) (i j k : I) : ℝ :=
  if k=i ∨ k=j then (p i+p j)/2 else p k
theorem up [Fintype I] (p : I→ℝ) (inside : ∀i,0 ≤ p i ∧ p i ≤ 1)
    (i j : I) (diff : p i≠p j) (f : ℕ→ℝ) (convex : ∀r,1+2*f (r+1) ≤ f r+f (r+2)) :
    mean univ p f 0 < mean univ (midpoint p i j) f 0 ∧
      (∑k,midpoint p i j k)=(∑k,p k) := by
  classical
  have ij : i≠j := fun eq=> diff (congrArg p eq)
  let M := (univ.erase i).erase j
  have ni : i∉M := fun h=> notMem_erase _ _ (mem_of_mem_erase h)
  have nj : j∉M := notMem_erase _ _
  have ni' : i∉insert j M := by simp [ij,ni]
  have union : univ=insert i (insert j M) := by ext k;simp [M];tauto
  let q := midpoint p i j
  let t := (p i+p j)/2
  have qi : q i=t := by simp [q,midpoint,t]
  have qj : q j=t := by simp [q,midpoint,t]
  have old (k) (hk : k∈M) : q k=p k := by
    have h := mem_erase.mp hk
    have hh := mem_erase.mp h.2
    simp [q,midpoint,h.1,hh.1]
  have core (r) : mean M q f r=mean M p f r := mean_congr M old f r
  have gap := second M p inside f convex
  constructor
  · change mean univ p f 0 < mean univ q f 0
    rw [union,insert_mean _ i ni',insert_mean _ i ni']
    simp only [insert_mean M j nj,qi,qj,core,zero_add]
    have positive : 0<(p i-p j)^2*(mean M p f 0+mean M p f 2-2*mean M p f 1) :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr diff)) (by linarith)
    dsimp [t]
    nlinarith only [positive]
  · change (∑k,q k)=∑k,p k
    rw [union,sum_insert ni',sum_insert ni',sum_insert nj,sum_insert nj,qi,qj,sum_congr rfl old]
    dsimp [t];ring
theorem continuous_mean (M : Finset I) (f : ℕ→ℝ) (r : ℕ) :
    Continuous (fun p : I→ℝ => mean M p f r) := by
  unfold mean probability
  refine continuous_finsetSum _ (fun s _=> continuous_const.mul (continuous_finsetProd _ (fun i _=>?_)))
  by_cases h : i∈s <;> simp only [h,if_true,if_false] <;> fun_prop
theorem uniform (k : ℕ) (pos : 0 < k) (f : ℕ→ℝ) (convex : ∀r,1+2*f (r+1) ≤ f r+f (r+2))
    (a : Fin k→ℝ) (ha : ∀i,0 ≤ a i ∧ a i ≤ 1) (mass : (∑i,a i)=1) :
    mean univ a f 0 ≤ mean univ (fun _ : Fin k=>1/(k:ℝ)) f 0 := by
  let space : Set (Fin k→ℝ) := Set.Icc (fun _=>0) (fun _=>1) ∩ {p | (∑i,p i)=1}
  have compact : IsCompact space := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have belongs : a∈space := ⟨⟨fun i=>(ha i).1,fun i=>(ha i).2⟩,mass⟩
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨a,belongs⟩ (continuous_mean univ f 0).continuousOn
  have range : ∀i,0 ≤ p i ∧ p i ≤ 1 := fun i=>⟨hp.1.1 i,hp.1.2 i⟩
  have equal (i j : Fin k) : p i=p j := by
    by_contra diff
    obtain ⟨strict,same⟩ := up p range i j diff f convex
    have feas : midpoint p i j ∈ space := by
      refine ⟨⟨?_,?_⟩,same.trans hp.2⟩
      · intro l
        dsimp [midpoint]
        split <;> linarith [(range i).1,(range j).1,(range l).1]
      · intro l
        dsimp [midpoint]
        split <;> linarith [(range i).2,(range j).2,(range l).2]
    exact (not_lt_of_ge (best feas)) strict
  have point (i : Fin k) : p i=1/(k:ℝ) := by
    have u : (∑j : Fin k,p j)=(∑_j : Fin k,p i) := sum_congr rfl (fun j _=> equal j i)
    rw [hp.2] at u
    apply (eq_div_iff (show (k:ℝ)≠0 by positivity)).mpr
    simpa [mul_comm] using u.symm
  rw [←show p=(fun _ : Fin k=>1/(k:ℝ)) from funext point]
  exact best belongs
end ToroidalConvexCost
namespace ToroidalConvexCost
open Finset
variable {I : Type*} [DecidableEq I]
def factorialTwo (r : ℕ) : ℝ := (r:ℝ)^2-r
theorem factorial_mean (M : Finset I) (p : I→ℝ) (r : ℕ) :
    mean M p factorialTwo r = ((r:ℝ)+∑i∈M,p i)^2-r-(∑i∈M,(p i)^2) := by
  induction M using Finset.induction_on generalizing r with
  | empty => simp [mean,probability,factorialTwo]
  | insert i M hi ih =>
    rw [insert_mean M i hi,ih,ih,sum_insert hi,sum_insert hi]
    push_cast
    ring
end ToroidalConvexCost
namespace ToroidalMixedPowerCost
open Finset ToroidalConvexCost
open scoped Classical
def HasOrder {n:ℕ} [NeZero n] (S:Finset (Fin n)) (r:ℕ) : Prop :=
  ∃x∈S, ∃y∈S, addOrderOf (x-y)=r
def Exceptional {n:ℕ} [NeZero n] (S:Finset (Fin n)) : Prop :=
  HasOrder S 2 ∧ HasOrder S 3
noncomputable def fee {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  if S.card ≤ 1 then 0 else if S.card=2 then (if HasOrder S 3 then 3 else 9/4)
  else if S.card=3 then (if Exceptional S then 6 else 9/2)
  else factorialTwo S.card+1
theorem fee_two {n:ℕ} [NeZero n] (S:Finset (Fin n)) (h:S.card=2) :
    fee S=if HasOrder S 3 then 3 else 9/4 := by simp [fee,h]
theorem fee_three {n:ℕ} [NeZero n] (S:Finset (Fin n)) (h:S.card=3) :
    fee S=if Exceptional S then 6 else 9/2 := by simp [fee,h]
theorem fee_large {n:ℕ} [NeZero n] (S:Finset (Fin n)) (h:4 ≤ S.card) :
    fee S=factorialTwo S.card+1 := by
  simp only [fee,if_neg (by omega : ¬S.card ≤ 1),if_neg (by omega : S.card≠2),if_neg (by omega : S.card≠3)]
end ToroidalMixedPowerCost
namespace ToroidalSignedPairs
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def steps (G : Type*) [Fintype G] [AddCommGroup G] (r:ℕ) : Finset G :=
  univ.filter (fun d=> addOrderOf d=r)
theorem step_neg {d:G} {r:ℕ} (h:d∈steps G r) : -d∈steps G r :=
  mem_filter.mpr ⟨mem_univ _,by simpa only [addOrderOf_neg] using (mem_filter.mp h).2⟩
theorem step_sum_neg {r:ℕ} (f:G→ℝ) : (∑d∈steps G r,f (-d))=∑d∈steps G r,f d := by
  classical
  refine sum_bij' (fun d _=>-d) (fun d _=>-d) ?_ ?_ ?_ ?_ ?_
  · intro i hi;exact step_neg hi
  · intro i hi;exact step_neg hi
  · intros;simp
  · intros;simp
  · intros;rfl
theorem counts {n:ℕ} [NeZero n] (dv:21∣n) :
    (steps (Fin n) 3).card=2 ∧ (steps (Fin n) 7).card=6 ∧ (steps (Fin n) 21).card=12 := by
  let : IsAddCyclic (Fin n) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact (inferInstance : IsAddCyclic (ZMod (k+1)))
  have h (r:ℕ) (d:r∣21) : (steps (Fin n) r).card=r.totient :=
    IsAddCyclic.card_addOrderOf_eq_totient (α:=Fin n) (by simpa using dvd_trans d dv)
  exact ⟨(h 3 (by decide)).trans (by decide),(h 7 (by decide)).trans (by decide),(h 21 (by decide)).trans (by decide)⟩
theorem cross_steps {n:ℕ} [NeZero n] (dv:21∣n) (f:Fin n→ℝ) :
    (∑c∈steps (Fin n) 21,f c)=∑a∈steps (Fin n) 3,∑b∈steps (Fin n) 7,f (a+b) := by
  classical
  let A:=steps (Fin n) 3
  let B:=steps (Fin n) 7
  let C:=steps (Fin n) 21
  let T:=A×ˢB
  let plus (z:Fin n×Fin n):=z.1+z.2
  have a3 (a) (ha:a∈A) : (3:ℕ)•a=0 := (mem_filter.mp ha).2 ▸ addOrderOf_nsmul_eq_zero a
  have a7 (a) (ha:a∈A) : (7:ℕ)•a=a := by
    rw [show 7=3+3+1 by decide,add_nsmul,add_nsmul,a3 a ha,zero_add,one_nsmul,zero_add]
  have b7 (b) (hb:b∈B) : (7:ℕ)•b=0 := (mem_filter.mp hb).2 ▸ addOrderOf_nsmul_eq_zero b
  have inj : Set.InjOn plus (T:Set _) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    change a+b=c+d at eq
    have l:=congrArg (fun z:Fin n=>(7:ℕ)•z) eq
    simp only [nsmul_add,a7 a (mem_product.mp h).1,a7 c (mem_product.mp k).1,
      b7 b (mem_product.mp h).2,b7 d (mem_product.mp k).2,add_zero] at l
    subst c;exact Prod.ext rfl (add_left_cancel eq)
  have sub:T.image plus⊆C := by
    intro x hx
    obtain ⟨⟨a,b⟩,hs,rfl⟩:=mem_image.mp hx
    have oa:addOrderOf a=3:=(mem_filter.mp (mem_product.mp hs).1).2
    have ob:addOrderOf b=7:=(mem_filter.mp (mem_product.mp hs).2).2
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    change addOrderOf (a+b)=21
    rw [(AddCommute.all a b).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rw [oa,ob];decide),oa,ob]
  have count:=counts dv
  have eq:T.image plus=C := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,show T=A×ˢ B from rfl,card_product]
    change (steps (Fin n) 21).card≤(steps (Fin n) 3).card*(steps (Fin n) 7).card
    rw [count.1,count.2.1,count.2.2]
  change (∑z∈C,f z)=_
  rw [←eq,sum_image inj,show T=A×ˢB from rfl,sum_product]
end ToroidalSignedPairs
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs
variable {n:ℕ} [NeZero n]
theorem count {r:ℕ} (dv:r∣n) : (steps (Fin n) r).card = r.totient := by
  let : IsAddCyclic (Fin n) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact (inferInstance : IsAddCyclic (ZMod (k+1)))
  exact IsAddCyclic.card_addOrderOf_eq_totient (α:=Fin n) (by simpa using dv)
theorem cross {r s u v:ℕ} (dvd:r*s∣n) (cop:r.Coprime s) (bez:u*s=v*r+1)
    (f:Fin n→ℝ) : (∑d∈steps (Fin n) (r*s),f d)=
    ∑a∈steps (Fin n) r,∑b∈steps (Fin n) s,f (a+b) := by
  classical
  let A := steps (Fin n) r
  let B := steps (Fin n) s
  let T := A ×ˢ B
  let plus (z : Fin n × Fin n) := z.1+z.2
  have kill {m:ℕ} {a:Fin n} (h:a∈steps (Fin n) m) : m•a=0 :=
    (mem_filter.mp h).2 ▸ addOrderOf_nsmul_eq_zero a
  have left (a:Fin n) (ha:a∈A) : (u*s)•a=a := by
    rw [bez,add_nsmul,Nat.mul_comm v r,mul_nsmul,kill ha,smul_zero,one_nsmul,zero_add]
  have right (b:Fin n) (hb:b∈B) : (u*s)•b=0 := by
    rw [Nat.mul_comm u s,mul_nsmul,kill hb,smul_zero]
  have inj : Set.InjOn plus (T:Set _) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ k e
    change a+b=c+d at e
    have l:=congrArg (fun z:Fin n=>(u*s)•z) e
    simp only [nsmul_add,left a (mem_product.mp h).1,left c (mem_product.mp k).1,
      right b (mem_product.mp h).2,right d (mem_product.mp k).2,add_zero] at l
    subst c;exact Prod.ext rfl (add_left_cancel e)
  have sub : T.image plus ⊆ steps (Fin n) (r*s) := by
    intro x hx
    obtain ⟨⟨a,b⟩,h,rfl⟩:=mem_image.mp hx
    have oa:addOrderOf a=r:=(mem_filter.mp (mem_product.mp h).1).2
    have ob:addOrderOf b=s:=(mem_filter.mp (mem_product.mp h).2).2
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    change addOrderOf (a+b)=r*s
    rw [(AddCommute.all a b).addOrderOf_add_eq_mul_addOrderOf_of_coprime (by rw [oa,ob];exact cop),oa,ob]
  have eq : T.image plus=steps (Fin n) (r*s) := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,show T=A×ˢ B from rfl,card_product]
    change (steps (Fin n) (r*s)).card≤(steps (Fin n) r).card*(steps (Fin n) s).card
    rw [count dvd,count (dvd_trans (dvd_mul_right r s) dvd),count (dvd_trans (dvd_mul_left s r) dvd),
      Nat.totient_mul cop]
  rw [←eq,sum_image inj,show T=A×ˢB from rfl,sum_product]
end ToroidalUniversalPairs
namespace ToroidalSignedPairs
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def corr (f:G→ℝ) (d:G) := ∑i,f i*f (i+d)
noncomputable def delta (f:G→ℝ) (a i:G) := f i-f (i+a)
theorem shift_sum (d:G) (f:G→ℝ) : (∑i,f (i+d))=∑i,f i := Equiv.sum_comp (Equiv.addRight d) f
theorem corr_le (f:G→ℝ) (d:G) : corr f d ≤ corr f 0 := by
  have s:=sum_le_sum (s:=univ) (fun i _=> show 2*(f i*f (i+d)) ≤ f i^2+f (i+d)^2 by
    nlinarith only [sq_nonneg (f i-f (i+d))])
  rw [←mul_sum,sum_add_distrib,shift_sum d (fun i=> f i^2)] at s
  simp only [corr,add_zero,←sq];linarith only [s]
private theorem corr_diff (f:G→ℝ) (a b:G) :
    corr (delta f a) b=2*corr f b-corr f (b+a)-corr f (b-a) := by
  have eq1 : (∑i,f (i+a)*f (i+b))=corr f (b-a) := by
    have eq:=shift_sum a (fun i=> f i*f (i+(b-a)))
    change (∑i,f (i+a)*f ((i+a)+(b-a)))=corr f (b-a) at eq
    simpa only [show ∀i:G,(i+a)+(b-a)=i+b from fun i=> by abel] using eq
  have eq2 : (∑i,f (i+a)*f ((i+b)+a))=corr f b := by
    have eq:=shift_sum a (fun i=> f i*f (i+b))
    change (∑i,f (i+a)*f ((i+a)+b))=corr f b at eq
    simpa only [add_right_comm _ a b] using eq
  have per (i:G) : delta f a i*delta f a (i+b) =
      f i*f (i+b)-f i*f (i+(b+a))-f (i+a)*f (i+b)+f (i+a)*f ((i+b)+a) := by
    simp only [delta,add_assoc];ring
  change (∑i,delta f a i*delta f a (i+b))=_
  simp_rw [per]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,eq1,eq2]
  change corr f b-corr f (b+a)-corr f (b-a)+corr f b=_
  ring
theorem spectral {n:ℕ} [NeZero n] (dv:21∣n) (x:Fin n→ℝ) :
    (1/2)*(∑a∈steps (Fin n) 3,corr x a)+(1/18)*(∑b∈steps (Fin n) 7,corr x b)-
    (1/36)*(∑c∈steps (Fin n) 21,corr x c) ≤
    corr x 0-(1/6)*(∑a∈steps (Fin n) 3,corr (delta x a) 0) := by
  classical
  let A:=steps (Fin n) 3
  let B:=steps (Fin n) 7
  have ac:A.card=2:=(counts dv).1
  have bc:B.card=6:=(counts dv).2.1
  have translated (b:Fin n) : (∑a∈A,corr x (b-a))=∑a∈A,corr x (b+a) := by
    simpa only [sub_eq_add_neg] using step_sum_neg (r:=3) (fun a=> corr x (b+a))
  have identity (b:Fin n) : (∑a∈A,corr (delta x a) b)=4*corr x b-2*(∑a∈A,corr x (a+b)) := by
    simp_rw [corr_diff]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,ac,translated]
    simp only [add_comm b];norm_num [nsmul_eq_mul];ring
  have all (b:Fin n) : 4*corr x b-2*(∑a∈A,corr x (a+b)) ≤∑a∈A,corr (delta x a) 0 := by
    rw [←identity]
    exact sum_le_sum (fun a _=> corr_le (delta x a) b)
  have estimate:=sum_le_sum (s:=B) (fun b _=> all b)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_const,bc,nsmul_eq_mul] at estimate
  rw [sum_comm (s:=B) (t:=A)] at estimate
  have zero:=identity 0
  simp only [add_zero] at zero
  rw [cross_steps dv]
  change (1/2)*(∑a∈A,corr x a)+(1/18)*(∑b∈B,corr x b)-(1/36)*(∑a∈A,∑b∈B,corr x (a+b)) ≤
    corr x 0-(1/6)*(∑a∈A,corr (delta x a) 0)
  norm_num at estimate
  linarith only [estimate,zero]
end ToroidalSignedPairs
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def scan (r:ℕ) (f:G→ℝ) (d:G) : ℝ := ∑a∈steps G r,f (d+a)
noncomputable def lap (r:ℕ) (f:G→ℝ) (d:G) : ℝ :=
  ((steps G r).card:ℝ)*f d-scan r f d
theorem once (r:ℕ) (x:G→ℝ) (d:G) :
    (∑a∈steps G r,corr (delta x a) d)=2*lap r (corr x) d := by
  have neg : (∑a∈steps G r,corr x (d-a))=scan r (corr x) d := by
    simpa only [sub_eq_add_neg,scan] using step_sum_neg (r:=r) (fun a=> corr x (d+a))
  simp_rw [ToroidalSignedPairs.corr_diff]
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,neg]
  simp only [lap,scan,nsmul_eq_mul]
  ring
private theorem twice (r s:ℕ) (x:G→ℝ) (d:G) :
    (∑a∈steps G r,∑b∈steps G s,corr (delta (delta x a) b) d)=
      4*lap s (lap r (corr x)) d := by
  simp_rw [once s]
  rw [←mul_sum]
  simp only [lap,scan,sum_sub_distrib,←mul_sum]
  rw [sum_comm (s:=steps G r) (t:=steps G s)]
  simp_rw [once r]
  simp only [lap,scan,sum_sub_distrib,←mul_sum]
  ring
theorem double_le (r s:ℕ) (x:G→ℝ) (d:G) :
    lap s (lap r (corr x)) d ≤ lap s (lap r (corr x)) 0 := by
  have h:=sum_le_sum (s:=steps G r) (fun a _=> sum_le_sum (s:=steps G s)
    (fun b _=> corr_le (delta (delta x a) b) d))
  rw [twice,twice] at h
  linarith
theorem double_nonneg (r s:ℕ) (x:G→ℝ) :
    0 ≤ lap s (lap r (corr x)) 0 := by
  have h:=twice r s x 0
  have nn (f:G→ℝ) : 0 ≤ corr f 0 := by
    simpa only [corr,add_zero,←sq] using
      sum_nonneg (s:=univ) (fun (i:G) _=> sq_nonneg (f i))
  have b:=sum_nonneg (s:=steps G r) (fun a _=> sum_nonneg (s:=steps G s)
    (fun b _=> nn (delta (delta x a) b)))
  rw [h] at b;linarith
theorem signed_double {n:ℕ} [NeZero n] (dv:7∣n) (x:Fin n→ℝ) :
    (1/72)*scan 7 (lap 5 (lap 3 (corr x))) 0 ≤
      (1/7)*lap 5 (lap 3 (corr x)) 0 := by
  have cap:=sum_le_sum (s:=steps (Fin n) 7) (fun d _=> double_le 3 5 x d)
  have car : (steps (Fin n) 7).card=6 := (count dv).trans (by decide)
  rw [sum_const,car,nsmul_eq_mul] at cap
  have nn:=double_nonneg 3 5 x
  simpa only [scan,zero_add] using
    (show (1/72:ℝ)*(∑d∈steps (Fin n) 7,lap 5 (lap 3 (corr x)) d) ≤
      (1/7)*lap 5 (lap 3 (corr x)) 0 by norm_num at cap; linarith only [cap,nn])
end ToroidalUniversalPairs
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs
variable {n:ℕ} [NeZero n]
private theorem scans {r s u v:ℕ} (dvd:r*s∣n) (cop:r.Coprime s) (bez:u*s=v*r+1)
    (f:Fin n→ℝ) (d:Fin n) : scan r (scan s f) d=scan (r*s) f d := by
  simpa only [scan,add_assoc] using (cross dvd cop bez (fun z=> f (d+z))).symm
noncomputable def signedForm (x:Fin n→ℝ) : ℝ :=
  (1/2)*scan 3 (corr x) 0+(1/6)*scan 5 (corr x) 0+(1/18)*scan 7 (corr x) 0
  -(1/14)*scan 15 (corr x) 0-(1/36)*scan 21 (corr x) 0
  -(1/72)*scan 35 (corr x) 0+(1/144)*scan 105 (corr x) 0
theorem spectral (dvd:105∣n) (x:Fin n→ℝ) : signedForm x ≤ (23/21)*corr x 0
    -(3/28)*(∑a∈steps (Fin n) 3,corr (delta x a) 0)
    -(1/84)*(∑a∈steps (Fin n) 5,corr (delta x a) 0) := by
  have div (m:ℕ) (h:m∣105) : m∣n := dvd_trans h dvd
  have c3 : (steps (Fin n) 3).card=2 := (count (div 3 (by decide))).trans (by decide)
  have c5 : (steps (Fin n) 5).card=4 := (count (div 5 (by decide))).trans (by decide)
  let f:=corr x
  have s53:=scans (r:=5) (s:=3) (u:=2) (v:=1) (div 15 (by decide)) (by decide) (by decide) f
  have s73:=scans (r:=7) (s:=3) (u:=5) (v:=2) (div 21 (by decide)) (by decide) (by decide) f
  have s75:=scans (r:=7) (s:=5) (u:=3) (v:=2) (div 35 (by decide)) (by decide) (by decide) f
  have s715:=scans (r:=7) (s:=15) (u:=1) (v:=2) (div 105 (by decide)) (by decide) (by decide) f
  have expan (d:Fin n) : lap 5 (lap 3 f) d =
      8*f d-4*scan 3 f d-2*scan 5 f d+scan 15 f d := by
    simp only [lap,c3,c5,Nat.cast_ofNat]
    have e : scan 5 (fun z=>2*f z-scan 3 f z) d=2*scan 5 f d-scan 15 f d := by
      rw [←s53 d]
      simp only [scan,sum_sub_distrib,←mul_sum]
    have convert : lap 3 f = fun z=>2*f z-scan 3 f z := by funext z; simp [lap,c3]
    rw [convert,e];ring
  have sev : scan 7 (lap 5 (lap 3 f)) 0 =
      8*scan 7 f 0-4*scan 21 f 0-2*scan 35 f 0+scan 105 f 0 := by
    rw [←s73 0,←s75 0,←s715 0]
    simp only [scan,expan,sum_add_distrib,sum_sub_distrib,←mul_sum,zero_add]
  have h:=signed_double (div 7 (by decide)) x
  change (1/72)*scan 7 (lap 5 (lap 3 f)) 0 ≤ (1/7)*lap 5 (lap 3 f) 0 at h
  rw [sev,expan] at h
  have diff (r:ℕ) := once r x 0
  rw [diff 3,diff 5]
  change _ ≤ (23/21)*f 0 - (3/28)*(2*lap 3 f 0) - (1/84)*(2*lap 5 f 0)
  simp only [lap,c3,c5,Nat.cast_ofNat]
  change (1/2)*scan 3 f 0+(1/6)*scan 5 f 0+(1/18)*scan 7 f 0
    -(1/14)*scan 15 f 0-(1/36)*scan 21 f 0-(1/72)*scan 35 f 0+(1/144)*scan 105 f 0 ≤ _
  linarith only [h]
end ToroidalUniversalPairs
namespace ToroidalElevenCharge
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private def outside (p:I→ℝ) (s:Finset I) := ∏x∈univ\s, (1-p x)
private theorem split_prob (p:I→ℝ) (M s:Finset I) (inside:s⊆M) :
    probability M p s = (∏x∈s,p x) * ∏x∈M\s,(1-p x) := by
  let f (x:I) := if x∈s then p x else 1-p x
  change (∏x∈M,f x)=_
  rw [←prod_sdiff inside]
  have h₁ : (∏x∈s,f x)=∏x∈s,p x := prod_congr rfl (fun x hx=> if_pos hx)
  have h₂ : (∏x∈M\s,f x)=∏x∈M\s,(1-p x) :=
    prod_congr rfl (fun x hx=> if_neg (mem_sdiff.mp hx).2)
  rw [h₁,h₂,mul_comm]
private theorem omit_one (p:I→ℝ) (s:Finset I) (i j:I) (sz:s.card=3) (hi:i∈s) (hj:j∈s.erase i) :
    p j*outside p s =
    probability (univ.erase i) p {j} + probability (univ.erase i) p (s.erase i) := by
  obtain ⟨ji,js⟩:=mem_erase.mp hj
  have two : (s.erase i).card=2 := by rw [card_erase_of_mem hi,sz]
  obtain ⟨k,hk⟩:=card_eq_one.mp (show ((s.erase i).erase j).card=1 by
    rw [card_erase_of_mem hj,two])
  have vals : s.erase i={j,k} := by rw [←hk,insert_erase hj]
  have jk : j≠k := by
    intro eq;apply notMem_erase j (s.erase i);rw [hk,eq];simp
  have ki : k≠i := (mem_erase.mp (show k∈s.erase i by rw [vals];simp)).1
  have tri : s={i,j,k} := by rw [←vals,insert_erase hi]
  have h1 : ({j}:Finset I)⊆univ.erase i := by simp [ji]
  have h2 : s.erase i⊆univ.erase i := fun x hx=> mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩
  rw [split_prob p _ _ h1,split_prob p _ _ h2]
  have sets : (univ.erase i)\({j}:Finset I)=insert k (univ\s) := by
    ext x; simp [tri]; grind
  have sets' : (univ.erase i)\(s.erase i)=univ\s := by ext x; simp; grind
  have kS : k∈s := by rw [tri];simp
  rw [sets,sets',prod_insert (by simp [kS]),vals,prod_insert (by simp [jk])]
  simp only [prod_singleton,outside];ring
def contribution (p:I→ℝ) (s:Finset I) (i:I) : ℝ :=
  ∑j∈s.erase i, (probability (univ.erase i) p {j} + probability (univ.erase i) p (s.erase i))
theorem pay_triple (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (s:Finset I) (sz:s.card=3) :
    6*probability univ p s ≤ ∑i∈s,(p i)^2 * contribution p s i := by
  have bound : 6*(∏x∈s,p x) ≤ ∑i∈s,(p i)^2*(∑j∈s.erase i,p j) := by
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp sz
    simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
    nlinarith only [mul_nonneg (hp a).1 (sq_nonneg (p b-p c)),
      mul_nonneg (hp b).1 (sq_nonneg (p c-p a)),mul_nonneg (hp c).1 (sq_nonneg (p a-p b))]
  have nn : 0 ≤ outside p s := prod_nonneg (fun x _=> sub_nonneg.mpr (hp x).2)
  have per (i:I) (hi:i∈s) :
      contribution p s i = (∑j∈s.erase i,p j)*outside p s := by
    rw [contribution,sum_mul];exact sum_congr rfl (fun j hj=>(omit_one p s i j sz hi hj).symm)
  rw [split_prob p _ _ (subset_univ _)]
  change 6*((∏x∈s,p x)*outside p s) ≤ _
  calc
    _ ≤ (∑i∈s,(p i)^2*(∑j∈s.erase i,p j))*outside p s := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right bound nn
    _ = _ := by rw [sum_mul];apply sum_congr rfl;intro i hi;rw [per i hi,mul_assoc]
end ToroidalElevenCharge
namespace ToroidalJointCharges
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
omit [Fintype I] in
theorem split_prob (p:I→ℝ) (M S:Finset I) (inside:S⊆M) :
    probability M p S=(∏x∈S,p x)*(∏x∈M\S,(1-p x)) := by
  let f (x:I):=if x∈S then p x else 1-p x
  change (∏x∈M,f x)=_
  rw [←prod_sdiff inside]
  have a : (∏x∈S,f x)=∏x∈S,p x:=prod_congr rfl (fun _ hx=> if_pos hx)
  have b : (∏x∈M\S,f x)=∏x∈M\S,(1-p x):=prod_congr rfl (fun _ hx=> if_neg (mem_sdiff.mp hx).2)
  rw [a,b,mul_comm]
private theorem paid_pair (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (S:Finset I) (sz:S.card=2) :
    2*probability univ p S ≤ ∑i∈S,(p i)^2*(∑j∈S.erase i,
      (probability (univ.erase i) p ∅+probability (univ.erase i) p {j})) := by
  classical
  let out := ∏k∈univ\S,(1-p k)
  have oq (i j:I) (hi:i∈S) (hj:j∈S.erase i) :
      probability (univ.erase i) p ∅+probability (univ.erase i) p {j}=out := by
    obtain ⟨ji,js⟩:=mem_erase.mp hj
    have hpair:S={i,j} := by
      symm
      apply eq_of_subset_of_card_le
      · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi js
      · simp [sz,ji.symm]
    have sub:({j}:Finset I)⊆univ.erase i := by simp [ji]
    have diff:(univ.erase i)\({j}:Finset I)=univ\S := by ext x;simp [hpair]
    have parts:(univ.erase i)=insert j (univ\S) := by ext x;simp [hpair];grind
    have q0:probability (univ.erase i) p ∅=(1-p j)*out := by
      change (∏x∈univ.erase i,if x∈(∅:Finset I) then p x else 1-p x)=_
      simp only [notMem_empty,if_false]
      rw [parts,prod_insert (by simp [js])]
    rw [q0,split_prob p _ _ sub,diff,prod_singleton]
    change (1-p j)*out+p j*out=out
    ring
  have elem (i:I) (hi:i∈S) : (∑j∈S.erase i,(probability (univ.erase i) p ∅+probability (univ.erase i) p {j}))=out := by
    rw [sum_congr rfl (fun j hj=> oq i j hi hj),sum_const,card_erase_of_mem hi,sz];simp
  simp_rw [split_prob p _ _ (subset_univ S)]
  rw [sum_congr rfl (fun i hi=> congrArg (fun t=>(p i)^2*t) (elem i hi)),←sum_mul]
  have nn : 0 ≤ out:=prod_nonneg (fun k _=> sub_nonneg.mpr (hp k).2)
  have bound : 2*(∏i∈S,p i)≤∑i∈S,(p i)^2 := by
    obtain ⟨i,j,ij,rfl⟩:=card_eq_two.mp sz
    simp [ij];nlinarith only [sq_nonneg (p i-p j)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right bound nn
theorem change_site (F:Finset (Finset I)) (a:Finset I→I→ℝ) :
    (∑S∈F,∑i∈S,a S i) = ∑i,∑S∈F.filter (fun S=> i∈S),a S i := by
  have h (S:Finset I) : (∑i∈S,a S i)=∑i:I,if i∈S then a S i else 0 := by rw [←sum_filter];simp
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl (fun i _=>(sum_filter ..).symm)
theorem pairs_paid (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (u:Finset I→ℝ)
    (un:∀S∈(univ:Finset I).powersetCard 2,0 ≤ u S) :
    6*(∑S∈(univ:Finset I).powersetCard 2,u S*probability univ p S) ≤
    ∑i,(p i)^2*(∑j∈univ.erase i,3*u {i,j}*(probability (univ.erase i) p ∅+probability (univ.erase i) p {j})) := by
  classical
  let F:=(univ:Finset I).powersetCard 2
  let q (i:I):=probability (univ.erase i) p
  have per (S:Finset I) (hS:S∈F) :
      6*(u S*probability univ p S) ≤ ∑i∈S,(p i)^2*(3*u S*(∑j∈S.erase i,(q i ∅+q i {j}))) := by
    have h:=mul_le_mul_of_nonneg_left (paid_pair p hp S (mem_powersetCard.mp hS).2)
      (show 0 ≤ 3*u S by exact mul_nonneg (by norm_num) (un S hS))
    rw [mul_sum] at h
    calc
      _ = 3*u S*(2*probability univ p S) := by ring
      _ ≤ _ := h
      _ = _ := by apply sum_congr rfl;intro i _;dsimp only [q];ring
  have h:=sum_le_sum per
  rw [←mul_sum,change_site] at h
  apply h.trans_eq
  apply sum_congr rfl;intro i _
  rw [←mul_sum]
  congr 1
  let M:=(univ:Finset I).erase i
  have eq : F.filter (fun S=> i∈S)=M.image (fun j=>({i,j}:Finset I)) := by
    ext S;constructor
    · intro hS
      obtain ⟨mem,hi⟩:=mem_filter.mp hS
      have hc : (S.erase i).card=1:=by rw [card_erase_of_mem hi,(mem_powersetCard.mp mem).2]
      obtain ⟨j,hj⟩:=card_eq_one.mp hc
      have jj:j∈S.erase i:=hj ▸ mem_singleton_self j
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨(mem_erase.mp jj).1,mem_univ _⟩,by rw [←hj,insert_erase hi]⟩
    · rintro hs;obtain ⟨j,hj,rfl⟩:=mem_image.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair (mem_erase.mp hj).1.symm⟩,mem_insert_self ..⟩
  have inj : Set.InjOn (fun j=>({i,j}:Finset I)) (M:Set I) := by
    intro j hj k hk eq
    have h:=congrArg (fun s:Finset I=> s.erase i) eq
    have ji : j≠i:=(mem_erase.mp hj).1
    have ki : k≠i:=(mem_erase.mp hk).1
    simpa [ji,ji.symm,ki,ki.symm] using h
  rw [eq,sum_image inj]
  apply sum_congr rfl;intro j hj
  have ji: j≠i:=(mem_erase.mp hj).1
  simp [ji.symm,q]
end ToroidalJointCharges
namespace ToroidalSignedPairs
open Finset ToroidalConvexCost ToroidalMixedPowerCost
open scoped Classical
noncomputable def u {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  (if HasOrder S 3 then 1 else 0)+(if HasOrder S 7 then 1/9 else 0)-
  (if HasOrder S 21 then 1/18 else 0)
theorem order_pair {n:ℕ} [NeZero n] (i j:Fin n) {r:ℕ} (large:1 < r) :
    HasOrder ({i,j}:Finset _) r ↔ addOrderOf (j-i)=r := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    have same : (addOrderOf (0:Fin n))≠r := by simp;omega
    have neg : addOrderOf (i-j)=addOrderOf (j-i) := by simpa only [neg_sub] using (addOrderOf_neg (j-i))
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp_all
  · exact fun h=>⟨j,by simp,i,by simp,h⟩
variable {I : Type*} [Fintype I] [DecidableEq I]
theorem pair_twice (g:Finset I→ℝ) :
    2*(∑S∈(univ:Finset I).powersetCard 2,g S)=∑i,∑j∈univ.erase i,g {i,j} := by
  classical
  let P:=(univ:Finset I).powersetCard 2
  have per (S:Finset I) (h:S∈P) : 2*g S=∑_i∈S,g S := by rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2];norm_num
  change 2*(∑S∈P,g S)=_
  rw [mul_sum,sum_congr rfl per,ToroidalJointCharges.change_site]
  apply sum_congr rfl;intro i _
  let M:=(univ:Finset I).erase i
  have eq : P.filter (fun S=> i∈S)=M.image (fun j=>({i,j}:Finset I)) := by
    ext S;constructor
    · intro hS
      obtain ⟨mem,hi⟩:=mem_filter.mp hS
      have hc : (S.erase i).card=1:=by rw [card_erase_of_mem hi,(mem_powersetCard.mp mem).2]
      obtain ⟨j,hj⟩:=card_eq_one.mp hc
      have jj:j∈S.erase i:=hj ▸ mem_singleton_self j
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨(mem_erase.mp jj).1,mem_univ _⟩,by rw [←hj,insert_erase hi]⟩
    · rintro hs;obtain ⟨j,hj,rfl⟩:=mem_image.mp hs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair (mem_erase.mp hj).1.symm⟩,mem_insert_self ..⟩
  have inj : Set.InjOn (fun j=>({i,j}:Finset I)) (M:Set I) := by
    intro j hj k hk eq
    have h:=congrArg (fun s:Finset I=> s.erase i) eq
    have ji : j≠i:=(mem_erase.mp hj).1
    have ki : k≠i:=(mem_erase.mp hk).1
    simpa [ji.symm,ki.symm] using h
  rw [eq,sum_image inj]
theorem step_row {n:ℕ} [NeZero n] (r:ℕ) (large:1 < r) (i:Fin n) (f:Fin n→ℝ) :
    (∑j∈(univ.erase i).filter (fun j=> addOrderOf (j-i)=r),f j)=
    ∑a∈steps (Fin n) r,f (i+a) := by
  classical
  refine sum_bij' (fun j _=> j-i) (fun a _=> i+a) ?_ ?_ ?_ ?_ ?_
  · intro j hj;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  · intro a ha
    have oa:addOrderOf a=r:=(mem_filter.mp ha).2
    have ne:a≠0:=by rintro rfl;simp at oa;omega
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · intro eq;exact ne (by simpa using congrArg (fun t:Fin n=> t-i) eq)
    · simpa using oa
  · intros;abel
  · intros;abel
  · intros;congr 1;abel
theorem pair_form {n:ℕ} [NeZero n] (x:Fin n→ℝ) :
    (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*(∏i∈S,x i)) =
    (1/2)*(∑a∈steps (Fin n) 3,∑i,x i*x (i+a))+
    (1/18)*(∑a∈steps (Fin n) 7,∑i,x i*x (i+a))-
    (1/36)*(∑a∈steps (Fin n) 21,∑i,x i*x (i+a)) := by
  classical
  let score (r:ℕ) (i j:Fin n):=if addOrderOf (j-i)=r then x i*x j else 0
  have total (r:ℕ) (large:1 < r) : (∑i,∑j∈univ.erase i,score r i j)=∑a∈steps (Fin n) r,∑i,x i*x (i+a) := by
    simp only [score,←sum_filter,step_row r large]
    rw [sum_comm]
  have per (i j:Fin n) (hj:j∈univ.erase i) : u {i,j}*(∏y∈({i,j}:Finset _),x y)=
      score 3 i j+(1/9)*score 7 i j-(1/18)*score 21 i j := by
    have ne: i≠j:=(mem_erase.mp hj).1.symm
    simp only [u,order_pair i j (show 1<3 by decide),order_pair i j (show 1<7 by decide),
      order_pair i j (show 1<21 by decide),prod_insert (by simp [ne] : i∉({j}:Finset _)),prod_singleton,score]
    split_ifs <;> ring
  have twice:=pair_twice (fun S:Finset (Fin n)=> u S*(∏i∈S,x i))
  have row (i:Fin n) :=sum_congr rfl (fun j hj=> per i j hj)
  simp_rw [row] at twice
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at twice
  rw [total 3 (by decide),total 7 (by decide),total 21 (by decide)] at twice
  linarith only [twice]
end ToroidalSignedPairs
namespace ToroidalSignedPairs
open Finset
noncomputable def odds (t:ℝ):=t/(1-t)
noncomputable def paid (t:ℝ):=t*odds t
private theorem slope_identity {s t:ℝ} (hs:s<1) (ht:t<1) :
    paid s-paid t=(odds s-odds t)*(s+t-s*t) := by
  unfold paid odds
  field_simp [ne_of_gt (sub_pos.mpr hs),ne_of_gt (sub_pos.mpr ht)]
  <;> ring
private theorem chord_bound {I:Type*} [Fintype I] [DecidableEq I] (p:I→ℝ) (hp:∀i,0 ≤ p i)
    (small:(∑i,(p i)^2)<101/300) (i j:I) (ne:i≠j) : p i+p j-p i*p j ≤ 2/3 := by
  classical
  have total:=sum_le_sum_of_subset_of_nonneg (f:=fun a=>(p a)^2)
    (subset_univ ({i,j}:Finset I)) (fun a _ _=> sq_nonneg (p a))
  simp only [sum_insert (by simp [ne] : i∉({j}:Finset I)),sum_singleton] at total
  have size : p i+p j ≤ 5/6 := by
    by_contra! h
    have t:=mul_self_lt_mul_self (by norm_num : 0≤(5:ℝ)/6) h
    nlinarith only [t,total,small,sq_nonneg (p i-p j)]
  have sq : (1/6:ℝ)^2≤(1-(p i+p j))^2 :=
    sq_le_sq' (by linarith only [size]) (by linarith only [size])
  nlinarith only [sq,total,small]
theorem odds_bound {n:ℕ} [NeZero n] (dv:21∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1)
    (small:(∑i,(p i)^2)<101/300) :
    (1/2)*(∑a∈steps (Fin n) 3,corr (fun i=> odds (p i)) a)
    +(1/18)*(∑b∈steps (Fin n) 7,corr (fun i=> odds (p i)) b)
    -(1/36)*(∑c∈steps (Fin n) 21,corr (fun i=> odds (p i)) c) ≤
    ∑i,paid (p i)*(1+(1/2)*∑a∈steps (Fin n) 3,odds (p (i+a))) := by
  classical
  let x (i:Fin n):=odds (p i)
  let f (i:Fin n):=paid (p i)
  let A:=steps (Fin n) 3
  have card:A.card=2:=(counts dv).1
  have per (i a:Fin n) (ha:a∈A) : (f i-f (i+a))*(x i-x (i+a)) ≤ (2/3)*(x i-x (i+a))^2 := by
    have ne:i≠i+a := by
      intro eq
      have z:a=0:=by simpa using congrArg (fun j:Fin n=> j-i) eq.symm
      have ord:addOrderOf a=3:=(mem_filter.mp ha).2
      simp [z] at ord
    have e:=slope_identity (hp i).2 (hp (i+a)).2
    change f i-f (i+a)=(x i-x (i+a))*(p i+p (i+a)-p i*p (i+a)) at e
    rw [e]
    have h:=mul_le_mul_of_nonneg_left (chord_bound p (fun j=>(hp j).1) small i (i+a) ne) (sq_nonneg (x i-x (i+a)))
    linarith only [show (x i-x (i+a))*(p i+p (i+a)-p i*p (i+a))*(x i-x (i+a)) =
      (x i-x (i+a))^2*(p i+p (i+a)-p i*p (i+a)) by ring,h,
      show 2/3*(x i-x (i+a))^2=(x i-x (i+a))^2*(2/3) by ring]
  let k (a:Fin n):=∑i,f i*x (i+a)
  let base:=∑i,f i*x i
  have mirror (a:Fin n) : (∑i,f (i+a)*x i)=k (-a) := by
    have h:=shift_sum a (fun i=> f i*x (i+(-a)))
    simpa only [add_neg_cancel_right] using h
  have diag (a:Fin n) : (∑i,f (i+a)*x (i+a))=base := shift_sum a (fun i=> f i*x i)
  have row (a:Fin n) : (∑i,(f i-f (i+a))*(x i-x (i+a)))=2*base-k a-k (-a) := by
    have term (i:Fin n) : (f i-f (i+a))*(x i-x (i+a)) =
        f i*x i-f i*x (i+a)-f (i+a)*x i + f (i+a)*x (i+a) := by ring
    simp_rw [term];rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,mirror,diag]
    change base-k a-k (-a)+base=_
    ring
  have whole (a:Fin n) (ha:a∈A) : 2*base-k a-k (-a)≤(2/3)*corr (delta x a) 0 := by
    rw [←row,corr,mul_sum]
    apply sum_le_sum;intro i _
    simpa only [corr,delta,add_zero,sq] using per i a ha
  have h:=sum_le_sum whole
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card,nsmul_eq_mul,←mul_sum,step_sum_neg (r:=3) k] at h
  have id (i:Fin n) : x i^2= f i*(1+x i) := by
    dsimp [x,f,paid,odds]
    field_simp [ne_of_gt (sub_pos.mpr (hp i).2)]
    <;> ring
  have g : corr x 0 = (∑i,f i)+base := by
    simp only [corr,add_zero,←sq,id,mul_add,mul_one,sum_add_distrib,base]
  have final : (∑i,paid (p i)*(1+(1/2)*∑a∈A,odds (p (i+a))))=
      (∑i,f i)+(1/2)*(∑a∈A,k a) := by
    change (∑i,f i*(1+(1/2)*∑a∈A,x (i+a)))=_
    simp only [mul_add,mul_one,sum_add_distrib]
    congr 1
    simp_rw [show ∀i:Fin n,f i*((1/2)*∑a∈A,x (i+a))=(1/2)*∑a∈A,f i*x (i+a) from fun i=> by rw [←mul_sum];ring]
    rw [←mul_sum,sum_comm]
  have b:=spectral dv x
  rw [g] at b
  rw [final]
  linarith only [b,h]
end ToroidalSignedPairs
namespace ToroidalSignedPairs
open Finset ToroidalConvexCost
variable {I:Type*} [Fintype I] [DecidableEq I]
omit [Fintype I] in
private theorem exact_odds (M S:Finset I) (sub:S⊆M) (p:I→ℝ) (hp:∀i,p i<1) :
    probability M p S=(probability M p ∅)*(∏i∈S,odds (p i)) := by
  classical
  rw [ToroidalJointCharges.split_prob p M S sub]
  have b : probability M p ∅=(∏i∈M\S,(1-p i))*(∏i∈S,(1-p i)) := by
    simp only [probability,notMem_empty,if_false,prod_sdiff sub]
  rw [b,mul_assoc,←prod_mul_distrib]
  have e (i:I) : (1-p i)*odds (p i)=p i := by unfold odds;field_simp [ne_of_gt (sub_pos.mpr (hp i))]
  simp_rw [e];ring
theorem bound {n:ℕ} [NeZero n] (dv:21∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (_mass:(∑i,p i)=1) (small:(∑i,(p i)^2)<101/300) :
    (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*probability univ p S) ≤
    ∑i,(p i)^2*(probability (univ.erase i) p ∅+
      (1/2)*∑j∈(univ.erase i).filter (fun j=> addOrderOf (i-j)=3),probability (univ.erase i) p {j}) := by
  classical
  have lt (i:Fin n) : p i<1 := by
    have sq := single_le_sum (s:=univ) (f:=fun j=>(p j)^2) (fun j _=> sq_nonneg _) (mem_univ i)
    exact lt_of_le_of_ne (hp i).2 (fun eq=> by rw [eq] at sq;linarith)
  let Q:=probability univ p ∅
  let x (i:Fin n):=odds (p i)
  have sf := odds_bound dv p (fun i=>⟨(hp i).1,lt i⟩) small
  have form := pair_form x
  have pair : (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*(∏i∈S,x i)) ≤
      ∑i,paid (p i)*(1+(1/2)*∑a∈steps (Fin n) 3,x (i+a)) := form.trans_le sf
  have all := mul_le_mul_of_nonneg_left pair (show 0 ≤ Q from nonneg _ _ hp _)
  rw [mul_sum,mul_sum] at all
  have term (S:Finset (Fin n)) : Q*(u S*(∏i∈S,x i))=u S*probability univ p S := by
    rw [exact_odds univ S (subset_univ _) p lt];change Q*(u S*_) = u S*(Q*_);ring
  simp_rw [term] at all
  apply all.trans_eq
  apply sum_congr rfl
  intro i _
  let M:=(univ:Finset (Fin n)).erase i
  let qi:=probability M p ∅
  have split:Q=(1-p i)*qi := by
    change (∏j:Fin n,if j∈(∅:Finset (Fin n)) then p j else 1-p j)=
      (1-p i)*(∏j∈univ.erase i,if j∈(∅:Finset (Fin n)) then p j else 1-p j)
    simp only [notMem_empty,if_false]
    exact ((univ:Finset (Fin n)).mul_prod_erase (fun j=>1-p j) (mem_univ i)).symm
  have f : Q*paid (p i)=(p i)^2*qi := by
    rw [split];dsimp only [paid,odds]
    field_simp [ne_of_gt (sub_pos.mpr (lt i))]
  let B:=M.filter (fun j=> addOrderOf (i-j)=3)
  have neighbors : B=M.filter (fun j=> addOrderOf (j-i)=3) := by
    ext j;simp only [B,mem_filter];rw [←neg_sub i j,addOrderOf_neg]
  have row : (∑j∈B,probability M p {j})=qi*∑a∈steps (Fin n) 3,x (i+a) := by
    rw [neighbors,←step_row 3 (by decide) i x,mul_sum]
    apply sum_congr rfl;intro j hj
    simpa only [prod_singleton] using exact_odds M {j} (singleton_subset_iff.mpr (mem_filter.mp hj).1) p lt
  change Q*(paid (p i)*(1+(1/2)*∑a∈steps (Fin n) 3,x (i+a)))=
    (p i)^2*(qi+(1/2)*∑j∈B,probability M p {j})
  rw [←mul_assoc,f,row];ring
end ToroidalSignedPairs
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalMixedPowerCost ToroidalConvexCost
open scoped Classical
variable {n:ℕ} [NeZero n]
noncomputable def indicator (r:ℕ) (S:Finset (Fin n)) : ℝ := if HasOrder S r then 1 else 0
noncomputable def u (S:Finset (Fin n)) : ℝ :=
  indicator 3 S+(1/3)*indicator 5 S+(1/9)*indicator 7 S-(1/7)*indicator 15 S
  -(1/18)*indicator 21 S-(1/36)*indicator 35 S+(1/72)*indicator 105 S-(1/3)*indicator 2 S
theorem single_form (x:Fin n→ℝ) (r:ℕ) (big:1 < r) :
    (∑S∈(univ:Finset (Fin n)).powersetCard 2,indicator r S*(∏i∈S,x i))=
      (1/2)*scan r (corr x) 0 := by
  let score (i j:Fin n) := if addOrderOf (j-i)=r then x i*x j else 0
  have per (i j:Fin n) (hj:j∈univ.erase i) :
      indicator r ({i,j}:Finset _)*(∏y∈({i,j}:Finset _),x y)=score i j := by
    have ne:i≠j:=(mem_erase.mp hj).1.symm
    simp only [indicator,order_pair i j big,score,
      prod_insert (by simp [ne] : i∉({j}:Finset _)),prod_singleton,ite_mul,one_mul,zero_mul]
  have all:=pair_twice (fun S:Finset (Fin n)=> indicator r S*(∏i∈S,x i))
  have rows (i:Fin n):=sum_congr rfl (fun j hj=> per i j hj)
  simp_rw [rows] at all
  simp only [score,←sum_filter,step_row r big] at all
  rw [sum_comm] at all
  simp only [scan,corr,zero_add]
  linarith only [all]
theorem form (x:Fin n→ℝ) :
    (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*(∏i∈S,x i))=
      signedForm x-(1/6)*scan 2 (corr x) 0 := by
  simp only [u,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [single_form x 3 (by decide),single_form x 5 (by decide),single_form x 7 (by decide),
    single_form x 15 (by decide),single_form x 21 (by decide),single_form x 35 (by decide),
    single_form x 105 (by decide),single_form x 2 (by decide)]
  unfold signedForm
  ring
theorem expectation (p:Fin n→ℝ) (lt:∀i,p i<1) :
    (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*probability univ p S)=
     probability univ p ∅*(signedForm (fun i=> odds (p i))-
       (1/6)*scan 2 (corr (fun i=> odds (p i))) 0) := by
  rw [←form,mul_sum]
  apply sum_congr rfl;intro S _
  rw [ToroidalSignedPairs.exact_odds _ S (subset_univ _) p lt]
  ring
end ToroidalUniversalPairs
namespace ToroidalWideTripleCost
open Finset ToroidalMixedPowerCost ToroidalConvexCost
open scoped Classical
noncomputable def fee {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  if S.card=3 then (if Exceptional S then 6 else 19/4) else ToroidalMixedPowerCost.fee S
theorem fee_two {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : S.card=2) :
    fee S=if HasOrder S 3 then 3 else 9/4 := by
  rw [ToroidalWideTripleCost.fee,if_neg (by omega),ToroidalMixedPowerCost.fee_two S h]
theorem fee_three {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : S.card=3) :
    fee S=if Exceptional S then 6 else 19/4 := by simp only [ToroidalWideTripleCost.fee,if_pos h]
theorem fee_large {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : 4 ≤ S.card) :
    fee S=factorialTwo S.card+1 := by
  rw [ToroidalWideTripleCost.fee,if_neg (by omega),ToroidalMixedPowerCost.fee_large S h]
end ToroidalWideTripleCost
namespace ToroidalElevenCost
open Finset ToroidalMixedPowerCost
open scoped Classical
def All11 {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀x∈S, ∀y∈S, (11:ℕ) • (x-y)=0
def Progression {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∃x∈S, ∃y∈S, ∃z∈S, x≠z ∧ x+z=y+y
def Bad11 {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  All11 S ∧ ¬Progression S
noncomputable def fee {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  if S.card=3 ∧ Bad11 S then 11/2 else ToroidalWideTripleCost.fee S
end ToroidalElevenCost
namespace ToroidalFiveCost
open Finset ToroidalMixedPowerCost
open scoped Classical
def All5 {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀x∈S,∀y∈S,(5:ℕ) • (x-y)=0
def All10 {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  ∀x∈S,∀y∈S,(10:ℕ) • (x-y)=0
noncomputable def fee {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  if S.card=2 ∧ All5 S then 5/2 else if S.card=3 ∧ All10 S ∧ HasOrder S 5 then 5 else ToroidalElevenCost.fee S
end ToroidalFiveCost
namespace ToroidalSevenCost
open Finset ToroidalMixedPowerCost
open scoped Classical
def Bad (r : ℕ) {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  (∀ x∈S,∀ y∈S,r • (x-y)=0) ∧ ¬ToroidalElevenCost.Progression S
noncomputable def fee {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  if S.card=2 ∧ HasOrder S 7 then 7/3
  else if S.card=3 ∧ Bad 7 S then 7
  else ToroidalElevenCost.fee S
end ToroidalSevenCost
namespace ToroidalThreeFreeCost
open Finset ToroidalFiveCost ToroidalMixedPowerCost
open scoped Classical
noncomputable def fee {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  if S.card=2 ∧ All5 S then 5/2
  else if S.card=3 ∧ All10 S ∧ HasOrder S 5 then 5
  else ToroidalSevenCost.fee S
end ToroidalThreeFreeCost
namespace ToroidalPrimeLane
open Finset
variable {m p:ℕ} [NeZero m] [NeZero p]
def stride : Fin m →+ Fin (m*p) where
  toFun a:=finProdFinEquiv (a,(0:Fin p))
  map_zero' := Fin.ext (by simp [finProdFinEquiv])
  map_add' a b := by
    apply Fin.ext
    change 0+p*((a.val+b.val)%m)=((0+p*a.val)+(0+p*b.val))%(m*p)
    simp only [zero_add,←Nat.mul_add,Nat.mul_comm m p,Nat.mul_mod_mul_left]
def pos (i : Fin p) : Fin (m*p) := finProdFinEquiv ((0:Fin m),i)
theorem code (a:Fin m) (i:Fin p) : finProdFinEquiv (a,i) = stride a + pos i := by
  apply Fin.ext
  have lower: i.val+p*a.val < m*p := (finProdFinEquiv (a,i)).isLt
  change i.val+p*a.val=((0+p*a.val)+(i.val+p*0))%(m*p)
  simp only [Nat.mul_zero,add_zero,zero_add,Nat.add_comm (p*a.val) i.val,Nat.mod_eq_of_lt lower]
abbrev high (x:Fin (m*p)) : Fin m := (finProdFinEquiv.symm x).1
abbrev low (x:Fin (m*p)) : Fin p := (finProdFinEquiv.symm x).2
theorem card_high (S:Finset (Fin (m*p))) (z:Fin p) (all:∀x∈S,low x=z) :
    (S.image high).card=S.card := by
  apply card_image_of_injOn
  intro x hx y hy same
  apply finProdFinEquiv.symm.injective
  exact Prod.ext same ((all x hx).trans (all y hy).symm)
end ToroidalPrimeLane
namespace ToroidalEleven
private theorem nval {n:ℕ} [NeZero n] (k:ℕ) (x:Fin n) : (k • x).val=(k*x.val)%n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,Fin.val_add,ih,Nat.succ_mul k x.val,Nat.mod_add_mod]
theorem kill_iff {n:ℕ} [NeZero n] (k:ℕ) (x y:Fin n) :
    k • (x-y)=0 ↔ k*x.val ≡ k*y.val [MOD n] := by
  rw [nsmul_sub,sub_eq_zero,Fin.ext_iff,nval,nval]
  rfl
end ToroidalEleven
namespace ToroidalElevenCharge
open Finset
def AP (s:Finset (Fin 11)) : Prop := ∃x∈s,∃y∈s,∃z∈s, x≠z ∧ x+z=y+y
instance (s:Finset (Fin 11)) : Decidable (AP s) := by unfold AP;infer_instance
def orbit : Finset (Finset (Fin 11)) :=
  ((univ:Finset (Fin 11)).powersetCard 3).filter (fun s=>¬AP s)
theorem orbit_size {s:Finset (Fin 11)} (hs:s∈orbit) : s.card=3 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2
private theorem count_pairs : ∀i j:Fin 11,i≠j →
    (orbit.filter (fun s=> i∈s ∧ j∈s)).card=6 := by
  decide +kernel
theorem degree (i j:Fin 11) (ne:i≠j) :
    (orbit.filter (fun s=> i∈s ∧ j∈s)).card ≤ 6 := (count_pairs i j ne).le
end ToroidalElevenCharge
namespace ToroidalSolitary
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
private noncomputable def odds (x : ℝ) := x/(1-x)
end ToroidalSolitary
namespace ToroidalSevenCharge
open ToroidalElevenCharge
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem at_site (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (F:Finset (Finset I))
    (trips:∀s∈F,s.card=3) (deg:∀i j:I,i≠j→(F.filter (fun s=> i∈s ∧ j∈s)).card ≤ 2) (i:I) :
    (∑s∈F.filter (fun s=> i∈s),contribution p s i) ≤
    2*(1-∏j∈univ.erase i,(1-p j)) := by
  classical
  let M:=univ.erase i
  let D:=F.filter (fun s=> i∈s)
  let q:=probability M p
  have nn (t:Finset I) : 0 ≤ q t:=nonneg M p hp t
  have two (s:Finset I) (hs:s∈D) : (s.erase i).card=2 := by
    obtain ⟨sF,hi⟩:=mem_filter.mp hs
    rw [card_erase_of_mem hi,trips s sF]
  have projected (s:Finset I) : s.erase i⊆M := fun j h=> mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ _⟩
  have first (s:Finset I) :
      (∑j∈s.erase i,q {j}) = ∑j∈M,if j∈s then q {j} else 0 := by
    rw [←sum_filter]
    congr 1
    ext j;simp [M,and_comm,and_left_comm]
  have oneTotal : (∑s∈D,∑j∈s.erase i,q {j}) ≤ 2*(∑j∈M,q {j}) := by
    simp_rw [first]
    rw [sum_comm,mul_sum];apply sum_le_sum
    intro j hj
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have sets : D.filter (fun s=> j∈s)=F.filter (fun s=> i∈s ∧ j∈s) := by ext s;simp [D,and_assoc]
    rw [sets]
    apply mul_le_mul_of_nonneg_right _ (nn _)
    exact_mod_cast deg i j (Ne.symm (mem_erase.mp hj).1)
  have injective : Set.InjOn (fun s:Finset I=> s.erase i) (D:Set _) := by
    intro s hs t ht h
    change s.erase i=t.erase i at h
    rw [←insert_erase (mem_filter.mp hs).2,←insert_erase (mem_filter.mp ht).2,h]
  have twoTotal : (∑s∈D,q (s.erase i))≤∑t∈M.powersetCard 2,q t := by
    rw [←sum_image injective]
    apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _=> nn t)
    intro t ht
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    exact mem_powersetCard.mpr ⟨projected s,two s hs⟩
  have oneTotal' : (∑j∈M,q {j})≤∑t∈M.powersetCard 1,q t := by
    have hi : Set.InjOn (fun j:I=>({j}:Finset I)) (M:Set I) := fun _ _ _ _ h=> singleton_injective h
    rw [←sum_image (f:=q) hi]
    apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _=> nn t)
    intro t ht
    obtain ⟨j,hj,rfl⟩:=mem_image.mp ht
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hj,card_singleton _⟩
  have all : (∑t∈M.powersetCard 1,q t)+(∑t∈M.powersetCard 2,q t) ≤ 1-∏j∈M,(1-p j) := by
    have sep : Disjoint (M.powersetCard 1) (M.powersetCard 2) := by
      rw [disjoint_left];intro t h1 h2;have:= (mem_powersetCard.mp h1).2;have:= (mem_powersetCard.mp h2).2;omega
    rw [←sum_union sep]
    have cover : M.powersetCard 1 ∪ M.powersetCard 2⊆M.powerset.erase ∅ := by
      intro s hs
      rcases mem_union.mp hs with h|h
      all_goals
        obtain ⟨sub,size⟩:=mem_powersetCard.mp h
        exact mem_erase.mpr ⟨fun z=> by simp [z] at size,mem_powerset.mpr sub⟩
    have empty : (∅:Finset I)∈M.powerset := by simp
    have a:=sum_le_sum_of_subset_of_nonneg (f:=q) cover (fun t _ _=> nn t)
    have b:=M.powerset.add_sum_erase q empty
    have c:=mass_prob M p
    have z : q ∅ = ∏j∈M,(1-p j) := by simp [q,probability]
    change (∑t∈M.powerset,q t)=1 at c
    linarith only [a,b,c,z]
  have per (s:Finset I) (hs:s∈D) : contribution p s i=(∑j∈s.erase i,q {j})+2*q (s.erase i) := by
    simp [contribution,sum_add_distrib,two s hs,q,M]
  change (∑s∈D,contribution p s i) ≤ _
  rw [sum_congr rfl per,sum_add_distrib,←mul_sum]
  have nn2:=sum_nonneg (s:=M.powersetCard 2) (fun t _=> nn t)
  linarith only [oneTotal,oneTotal',twoTotal,all,nn2]
theorem incidence_bound (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (F:Finset (Finset I))
    (trips:∀s∈F,s.card=3) (deg:∀i j:I,i≠j→(F.filter (fun s=> i∈s ∧ j∈s)).card ≤ 2) :
    3*(∑s∈F,probability univ p s) ≤ ∑i,(p i)^2*(1-∏j∈univ.erase i,(1-p j)) := by
  classical
  have paid:=sum_le_sum (s:=F) (fun s hs=> pay_triple p hp s (trips s hs))
  rw [←mul_sum] at paid
  have ex (s:Finset I) : (∑i∈s,(p i)^2*contribution p s i)=
      ∑i:I,if i∈s then (p i)^2*contribution p s i else 0 := by rw [←sum_filter];simp
  simp_rw [ex] at paid
  rw [sum_comm] at paid
  have b:=sum_le_sum (s:=(univ:Finset I)) (fun i _=>
      mul_le_mul_of_nonneg_left (at_site p hp F trips deg i) (sq_nonneg (p i)))
  have point (i:I) : (∑s∈F,if i∈s then (p i)^2*contribution p s i else 0)=
      (p i)^2*(∑s∈F.filter (fun s=> i∈s),contribution p s i) := by rw [←sum_filter,mul_sum]
  simp_rw [point] at paid
  have reorganize (i:I) : (p i)^2*(2*(1-∏j∈univ.erase i,(1-p j)))=
      2*((p i)^2*(1-∏j∈univ.erase i,(1-p j))) := by ring
  simp_rw [reorganize] at b
  rw [←mul_sum] at b
  linarith only [paid,b]
end ToroidalSevenCharge
namespace ToroidalConvexCost
open Finset
def raw {k : ℕ} (n : ℕ) (a : Fin k→ℕ) (w : ℕ→ℕ) : ℕ :=
  ∑s : Finset (Fin k), w s.card*∏i, if i∈s then a i else n-a i
def binomial (k : ℕ) (w : ℕ→ℕ) : ℕ :=
  ∑r∈range (k+1),k.choose r*w r*(k-1)^(k-r)
private theorem scale {k n : ℕ} (hn : 0 < n) (a : Fin k→ℕ) (cap : ∀i,a i ≤ n) (w : ℕ→ℕ) :
    (raw n a w:ℝ)=(n:ℝ)^k*mean univ (fun i=>(a i:ℝ)/n) (fun r=>(w r:ℝ)) 0 := by
  have pos : (n:ℝ)≠0 := by positivity
  have point (s : Finset (Fin k)) :
      (↑(∏ i,if i∈s then a i else n-a i):ℝ)=(n:ℝ)^k*
        probability univ (fun i=>(a i:ℝ)/n) s := by
    rw [show (n:ℝ)^k=(∏_i : Fin k,(n:ℝ)) by simp,probability,←prod_mul_distrib,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    by_cases h : i∈s <;> simp [h,Nat.cast_sub (cap i)] <;> field_simp
  unfold raw mean
  rw [Nat.cast_sum,mul_sum,powerset_univ]
  apply sum_congr rfl
  intro s _
  rw [Nat.cast_mul,point]
  simp only [zero_add]
  ring
private theorem ones {k : ℕ} (w : ℕ→ℕ) : raw k (fun _ : Fin k=>1) w=binomial k w := by
  classical
  have point (s : Finset (Fin k)) :
      (∏i : Fin k, if i∈s then 1 else k-1)=(k-1)^(k-s.card) := by
    rw [←prod_compl_mul_prod s]
    have a : (∏i∈s,if i∈s then 1 else k-1)=1 := prod_eq_one (fun i hi=> by simp [hi])
    have b : (∏i∈sᶜ,if i∈s then 1 else k-1)= (∏_i∈sᶜ,(k-1)) := by
      apply prod_congr rfl
      intro i hi
      exact if_neg (mem_compl.mp hi)
    rw [a,b]
    simp [card_compl]
  calc
    _ = ∑s∈(univ : Finset (Fin k)).powerset, w s.card*(k-1)^(k-s.card) := by
      simp only [raw,powerset_univ,point]
    _ = _ := by
      rw [sum_powerset]
      simp only [card_univ,Fintype.card_fin,binomial]
      apply sum_congr rfl
      intro r _
      simpa [Nat.mul_assoc] using sum_powersetCard r (univ : Finset (Fin k)) (fun z=> w z*(k-1)^(k-z))
theorem integer_bound {k n D B : ℕ} (hk : 0 < k) (hn : 0 < n) (a : Fin k→ℕ)
    (w : ℕ→ℕ) (mass : (∑i,a i)=n) (convex : ∀r,1+2*w (r+1) ≤ w r+w (r+2))
    (bound : binomial k w * D ≤ B*k^k) : raw n a w * D ≤ B*n^k := by
  have each (i : Fin k) : a i ≤ n := by
    rw [←mass]
    exact single_le_sum (fun j _=> Nat.zero_le (a j)) (mem_univ i)
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  let p (i : Fin k) : ℝ := a i/n
  let f (r : ℕ) : ℝ := w r
  have cap (i) : 0 ≤ p i ∧ p i ≤ 1 := by
    dsimp [p]
    refine ⟨by positivity,(div_le_one pos).mpr ?_⟩
    exact_mod_cast each i
  have total : (∑i,p i)=1 := by
    dsimp [p];rw [←sum_div,←Nat.cast_sum,mass,div_self pos.ne']
  have cn (r) : 1+2*f (r+1) ≤ f r+f (r+2) := by dsimp [f];exact_mod_cast convex r
  have avg := uniform k hk f cn p cap total
  have top := scale hn a each w
  have bot := scale (k:=k) hk (fun _=>1) (fun _=> hk) w
  rw [ones] at bot
  have bot' : (binomial k w:ℝ)=(k:ℝ)^k*mean univ (fun _ : Fin k=>1/(k:ℝ)) f 0 := by
    simpa [f] using bot
  have num : (binomial k w:ℝ)*D ≤ (B:ℝ)*(k:ℝ)^k := by exact_mod_cast bound
  rw [bot'] at num
  have max : mean univ (fun _ : Fin k=>1/(k:ℝ)) f 0 * D ≤ B := by
    apply (le_of_mul_le_mul_left ?_ (pow_pos kp k))
    simpa only [mul_assoc,mul_left_comm,mul_comm] using num
  have aa := (mul_le_mul_of_nonneg_right avg (show 0≤(D:ℝ) by positivity)).trans max
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  rw [top]
  change ((n:ℝ)^k*mean univ p f 0)*D ≤ B*(n:ℝ)^k
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left aa (by positivity : 0≤(n:ℝ)^k)
def fee6 (r : ℕ) := if r ≤ 1 then 0 else if r=2 then 5 else 2*(r*(r-1)+1)
def fee13 (r : ℕ) := if r ≤ 1 then 0 else if r=2 then 2 else r*(r-1)+1
private theorem convex6 (r) : 1+2*fee6 (r+1) ≤ fee6 r+fee6 (r+2) := by
  rcases r with _|_|_|r
  · decide
  · decide
  · decide
  · simp [fee6];nlinarith
theorem six (a : Fin 6→ℕ) (n : ℕ) (pos : 0 < n) (mass : (∑i,a i)=n) :
    (∑s : Finset (Fin 6),fee6 s.card*∏i,if i∈s then a i else n-a i)*256 ≤ (2*255)*n^6 :=
  integer_bound (by decide) pos a fee6 mass convex6 (by decide)
end ToroidalConvexCost
namespace ToroidalSixBlock
open Finset
def block (label : Fin 6→Fin 6) (k : Fin 6) : Finset (Fin 6) := univ.filter (fun i=> label i=k)
def repeats (label : Fin 6→Fin 6) (s : Finset (Fin 6)) : Prop :=
  ∃i∈s, ∃j∈s, i≠j ∧ label i=label j
instance (label : Fin 6→Fin 6) (s : Finset (Fin 6)) : Decidable (repeats label s) := by
  unfold repeats
  infer_instance
def price (label : Fin 6→Fin 6) (s : Finset (Fin 6)) : ℕ :=
  if s.card ≤ 1 then 0 else if s.card=2 then (if repeats label s then 6 else 5)
  else if s.card=3 ∧ repeats label s then 12 else 2*(s.card*(s.card-1)+1)
def event {I : Type*} [DecidableEq I] (M : Finset I) (p : I→ℝ) (r : ℕ) : ℝ :=
  ∑s∈M.powerset,if s.card=r then ToroidalConvexCost.probability M p s else 0
end ToroidalSixBlock
namespace ToroidalPrimeMarginal
open Finset ToroidalSixBlock ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem parts (s B : Finset I) : (s∩B)∪(s∩Bᶜ)=s := by ext i;simp;tauto
private theorem parts_of {B u v : Finset I} (hu:u⊆B) (hv:v⊆Bᶜ) :
    (u∪v)∩B=u ∧ (u∪v)∩Bᶜ=v := by
  constructor
  · ext x
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨h,b⟩;exact h.resolve_right (fun hv'=> mem_compl.mp (hv hv') b)
    · exact fun h=>⟨Or.inl h,hu h⟩
  · ext x
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨h,b⟩;exact h.resolve_left (fun hu'=> mem_compl.mp b (hu hu'))
    · exact fun h=>⟨Or.inr h,hv h⟩
private theorem split_sum (B : Finset I) (F : Finset I→ℝ) :
    (∑s,F s)= ∑u∈B.powerset,∑v∈Bᶜ.powerset,F (u∪v) := by
  classical
  rw [←sum_product']
  apply sum_bij' (fun s _=>(s∩B,s∩Bᶜ)) (fun x _=> x.1∪x.2)
  · intro s _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intros;exact mem_univ _
  · intro s _; exact parts s B
  · intro x hx
    obtain ⟨hu,hv⟩:=mem_product.mp hx
    obtain ⟨ea,eb⟩:= parts_of (mem_powerset.mp hu) (mem_powerset.mp hv)
    exact Prod.ext ea eb
  · intro s _;rw [parts]
private theorem split_prob (B u v : Finset I) (hu : u⊆B) (hv : v⊆Bᶜ) (p : I→ℝ) :
    probability univ p (u∪v)=probability B p u*probability Bᶜ p v := by
  unfold probability
  rw [←prod_mul_prod_compl B]
  apply congrArg₂ (·*·)
  · apply prod_congr rfl
    intro i hi
    have off : i∉v := fun h=> mem_compl.mp (hv h) hi
    simp [off]
  · apply prod_congr rfl
    intro i hi
    have off : i∉u := fun h=> mem_compl.mp hi (hu h)
    simp [off]
theorem marginal_mean (B : Finset I) (p : I→ℝ) (f : ℕ→ℝ) :
    (∑s : Finset I,f (B∩s).card*probability univ p s)=mean B p f 0 := by
  classical
  rw [split_sum B]
  unfold mean
  apply sum_congr rfl
  intro u hu
  have inside := mem_powerset.mp hu
  have term (v : Finset I) (hv : v∈Bᶜ.powerset) :
      f (B∩(u∪v)).card*probability univ p (u∪v)=
        (f u.card*probability B p u)*probability Bᶜ p v := by
    rw [inter_comm B, (parts_of inside (mem_powerset.mp hv)).1,split_prob B u v inside (mem_powerset.mp hv) p]
    ring
  rw [sum_congr rfl term,←mul_sum,mass_prob,mul_one,zero_add]
theorem all_event (B : Finset I) (p : I→ℝ) (P : ℕ) (size : B.card ≤ P) :
    event B p P = if B.card=P then ∏i∈B,p i else 0 := by
  classical
  by_cases full : B.card=P
  · rw [if_pos full]
    unfold event
    rw [sum_eq_single B]
    · simp only [full,if_true,probability]
      exact prod_congr rfl (fun i hi=> if_pos hi)
    · intro s hs neq
      have h:=mem_powerset.mp hs
      have strict:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,neq⟩)
      exact if_neg (by omega)
    · simp
  · rw [if_neg full]
    apply sum_eq_zero
    intro s hs
    have h:=card_le_card (mem_powerset.mp hs)
    exact if_neg (by omega)
end ToroidalPrimeMarginal
namespace ToroidalUniformPrice
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
def badCount (E : Finset (I × I)) (s : Finset I) : ℕ :=
  (E.filter (fun e => e.1 ∈ s ∧ e.2 ∈ s)).card
noncomputable def delta (E : Finset (I × I)) (p : I → ℝ) : ℝ :=
  ∑ e ∈ E, p e.1 * p e.2
private theorem hits (p : I → ℝ) (B : Finset I) :
    (∑ s : Finset I, (if B ⊆ s then (1:ℝ) else 0) * probability univ p s) =
      ∏ i ∈ B, p i := by
  classical
  have eqv (s : Finset I) : (B ∩ s).card = B.card ↔ B ⊆ s := by
    constructor
    · intro h
      have h' := Finset.eq_of_subset_of_card_le (inter_subset_left : B ∩ s ⊆ B) h.ge
      rw [← h']
      exact inter_subset_right
    · intro h
      rw [inter_eq_left.mpr h]
  have h := ToroidalPrimeMarginal.marginal_mean B p
    (fun r => if r = B.card then (1:ℝ) else 0)
  simp only [eqv, mean, zero_add, ite_mul, one_mul, zero_mul] at h ⊢
  rw [h]
  exact (ToroidalPrimeMarginal.all_event B p B.card le_rfl).trans (if_pos rfl)
theorem bad_mean (p : I → ℝ) (E : Finset (I × I)) (distinct : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ s : Finset I, (badCount E s : ℝ) * probability univ p s) = delta E p := by
  classical
  simp only [badCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, delta]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have h := hits p {e.1,e.2}
  simpa only [insert_subset_iff, singleton_subset_iff, prod_insert (by simpa using distinct e he :
    e.1 ∉ ({e.2}:Finset I)), prod_singleton] using h
end ToroidalUniformPrice
namespace ToroidalSevenCharge
open Finset ToroidalConvexCost ToroidalUniformPrice
def AP (s:Finset (Fin 7)) : Prop := ∃x∈s,∃y∈s,∃z∈s,x≠z ∧ x+z=y+y
instance (s:Finset (Fin 7)) : Decidable (AP s) := by unfold AP;infer_instance
def orbit : Finset (Finset (Fin 7)) :=
  ((univ:Finset (Fin 7)).powersetCard 3).filter (fun s=>¬AP s)
theorem orbit_size {s:Finset (Fin 7)} (hs:s∈orbit) : s.card=3 :=
  (mem_powersetCard.mp (mem_filter.mp hs).1).2
theorem degree : ∀i j:Fin 7,i≠j → (orbit.filter (fun s=> i∈s ∧ j∈s)).card=2 := by
  decide +kernel
def pairs : Finset (Finset (Fin 7)) := univ.filter (fun S=> S.card=2)
private def E : Finset (Fin 7×Fin 7) := univ.filter (fun z=> z.1 < z.2)
end ToroidalSevenCharge
namespace ToroidalCyclicDegree
open Finset ToroidalElevenCost ToroidalPrimeLane
open scoped Classical
def Bad {G : Type*} [AddCommGroup G] (r:ℕ) (S:Finset G) : Prop :=
  (∀x∈S,∀y∈S,r•(x-y)=0) ∧ ¬Progression S
def triples (n:ℕ) := (univ : Finset (Fin n)).powersetCard 3
noncomputable def weight {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  (if Bad 7 S then 3 else 0) + (if Bad 11 S then 1 else 0)
private def containing {n:ℕ} (x y:Fin n) := (triples n).filter (fun S=> x∈S ∧ y∈S)
private noncomputable def family {n:ℕ} [NeZero n] (r:ℕ) (x y:Fin n) :=
  (containing x y).filter (Bad r)
private theorem ord {G : Type*} [AddCommGroup G] {r:ℕ} (pr:r.Prime)
    {x y:G} (ne:x≠y) (h:r•(x-y)=0) : addOrderOf (x-y)=r :=
  ((Nat.dvd_prime pr).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)).resolve_left
    (fun one=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp one)))
private theorem member_order {n r:ℕ} [NeZero n] (pr:r.Prime) {x y:Fin n} (xy:x≠y)
    {S:Finset (Fin n)} (hm:S∈family r x y) : addOrderOf (x-y)=r := by
  obtain ⟨inBoth,hbad⟩:=mem_filter.mp hm
  obtain ⟨_,hx,hy⟩:=mem_filter.mp inBoth
  exact ord pr xy (hbad.1 x hx y hy)
private def lane {p m:ℕ} (i:Fin m) : Fin p ↪ Fin (p*m) where
  toFun j:=finProdFinEquiv (j,i)
  inj' _ _ h := (Prod.mk.inj (finProdFinEquiv.injective h)).1
private theorem low_eq {p m:ℕ} [NeZero p] [NeZero m]
    {x y:Fin (p*m)} (kill:p•(x-y)=0) : low x=low y :=
  Fin.ext (((ToroidalEleven.kill_iff p x y).mp kill).mul_left_cancel' (NeZero.ne p))
private theorem lift {p m:ℕ} [NeZero p] [NeZero m] {S:Finset (Fin (p*m))}
    (i:Fin m) (same:∀x∈S,low x=i) : (S.image high).map (lane i)=S := by
  have undo (x:Fin (p*m)) : lane (low x) (high x)=x := finProdFinEquiv.apply_symm_apply x
  ext x
  constructor
  · intro hx
    obtain ⟨_,hj,rfl⟩:=mem_map.mp hx
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hj
    rwa [←same z hz,undo]
  · intro hx
    exact mem_map.mpr ⟨high x,mem_image_of_mem _ hx,by rw [←same x hx,undo]⟩
private theorem progression_lift {p m:ℕ} [NeZero p] [NeZero m] {S:Finset (Fin (p*m))}
    {i:Fin m} (same:∀x∈S,low x=i) (h:Progression (S.image high)) : Progression S := by
  obtain ⟨x,hx,y,hy,z,hz,ne,eq⟩:=h
  have mk (a:Fin p) (ha:a∈S.image high) : lane i a∈S := (lift i same) ▸ mem_map_of_mem (lane i) ha
  refine ⟨lane i x,mk x hx,lane i y,mk y hy,lane i z,mk z hz,(lane i).injective.ne ne,?_⟩
  have ex (a:Fin p) : lane i a=stride a+pos i := code a i
  rw [ex,ex,ex]
  have h':=congrArg (stride (m:=p) (p:=m)) eq
  rw [map_add,map_add] at h'
  linear_combination (norm:=abel) h'
private theorem transfer {p m cap:ℕ} [NeZero p] [NeZero m] (O:Finset (Finset (Fin p)))
    (inside:∀T:Finset (Fin p),T.card=3 → ¬Progression T → T∈O)
    (deg:∀a b:Fin p,a≠b → (O.filter (fun T=> a∈T ∧ b∈T)).card ≤ cap)
    (x y:Fin (p*m)) (xy:x≠y) : (family p x y).card ≤ cap := by
  by_cases non:(family p x y).Nonempty
  · obtain ⟨U,hU⟩:=non
    obtain ⟨both,hbad⟩:=mem_filter.mp hU
    obtain ⟨_,hx,hy⟩:=mem_filter.mp both
    have lo : low x=low y:=low_eq (hbad.1 x hx y hy)
    have hi : high x≠high y:=fun h=> xy (finProdFinEquiv.symm.injective (Prod.ext h lo))
    let E:=O.filter (fun T=> high x∈T ∧ high y∈T)
    have sub : family p x y⊆E.image (fun T=> T.map (lane (low x))) := by
      intro S hS
      obtain ⟨both,hbad⟩:=mem_filter.mp hS
      obtain ⟨sz,hx,hy⟩:=mem_filter.mp both
      have same (z) (hz:z∈S) : low z=low x:=low_eq (hbad.1 z hz x hx)
      have card : (S.image high).card=3:=(card_high S (low x) same).trans (mem_powersetCard.mp sz).2
      have inO:=inside (S.image high) card (fun a=> hbad.2 (progression_lift same a))
      refine mem_image.mpr ⟨S.image high,mem_filter.mpr ⟨inO,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,lift _ same⟩
    exact (card_le_card sub).trans (card_image_le.trans (deg _ _ hi))
  · simp [not_nonempty_iff_eq_empty.mp non]
private theorem sizes {p n cap:ℕ} [NeZero p] [NeZero n] (pr:p.Prime) (O:Finset (Finset (Fin p)))
    (inside:∀T:Finset (Fin p),T.card=3 → ¬Progression T → T∈O)
    (deg:∀a b:Fin p,a≠b → (O.filter (fun T=> a∈T ∧ b∈T)).card ≤ cap)
    (x y:Fin n) (xy:x≠y) : (family p x y).card ≤ cap := by
  by_cases non:(family p x y).Nonempty
  · obtain ⟨U,hU⟩:=non
    have order:=member_order pr xy hU
    have d:p∣n:=by simpa only [←order,Fintype.card_fin] using addOrderOf_dvd_card (x:=x-y)
    obtain ⟨m,rfl⟩:=d
    letI : NeZero m:=⟨fun z=>(NeZero.ne (p*m)) (by simp [z])⟩
    exact transfer O inside deg x y xy
  · simp [not_nonempty_iff_eq_empty.mp non]
private theorem card7 {n:ℕ} [NeZero n] (x y:Fin n) (xy:x≠y) : (family 7 x y).card ≤ 2 :=
  sizes (by decide) ToroidalSevenCharge.orbit
    (fun T sz no=> mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,no⟩)
    (fun a b ne=>(ToroidalSevenCharge.degree a b ne).le) x y xy
private theorem card11 {n:ℕ} [NeZero n] (x y:Fin n) (xy:x≠y) : (family 11 x y).card ≤ 6 :=
  sizes (by decide) ToroidalElevenCharge.orbit
    (fun T sz no=> mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,no⟩)
    ToroidalElevenCharge.degree x y xy
theorem weight_bounds {n:ℕ} [NeZero n] (S:Finset (Fin n)) (hs:S∈triples n) :
    0 ≤ weight S ∧ weight S ≤ 3 := by
  obtain ⟨x,y,z,xy,_,_,eq⟩:=card_eq_three.mp (mem_powersetCard.mp hs).2
  have hx:x∈S:=by simp [eq]
  have hy:y∈S:=by simp [eq]
  have apart (a:Bad 7 S) (b:Bad 11 S) : False := by
    have h:=ord (by decide : Nat.Prime 7) xy (a.1 x hx y hy)
    have h':=ord (by decide : Nat.Prime 11) xy (b.1 x hx y hy)
    omega
  unfold weight
  split_ifs <;> norm_num <;> exact apart ‹_› ‹_›
theorem degree {n:ℕ} [NeZero n] (x y:Fin n) (xy:x≠y) :
    (∑S∈(triples n).filter (fun T=> x∈T ∧ y∈T),weight S) ≤ 6 := by
  have one (p:ℕ) (v:ℝ) : (∑S∈containing x y,if Bad p S then v else 0)=(family p x y).card*v := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    rfl
  change (∑S∈containing x y,weight S) ≤ 6
  simp only [weight,sum_add_distrib,one]
  by_cases seven:addOrderOf (x-y)=7
  · have empty : family 11 x y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      have h:=member_order (by decide : Nat.Prime 11) xy hs
      omega
    have a : ((family 7 x y).card:ℝ) ≤ 2 := by exact_mod_cast card7 x y xy
    rw [empty,card_empty];norm_num;linarith
  · have empty : family 7 x y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      exact seven (member_order (by decide : Nat.Prime 7) xy hs)
    have a : ((family 11 x y).card:ℝ) ≤ 6 := by exact_mod_cast card11 x y xy
    simpa only [empty,card_empty,Nat.cast_zero,zero_mul,zero_add,mul_one] using a
end ToroidalCyclicDegree
namespace ToroidalThreeFreeCost
open Finset ToroidalFiveCost ToroidalMixedPowerCost
open ToroidalCyclicDegree (triples weight)
open scoped Classical
noncomputable def u {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  (if All5 S then 1/3 else 0) + (if HasOrder S 7 then 1/9 else 0)
noncomputable def w {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  (if All10 S ∧ HasOrder S 5 then 1/3 else 0) + weight S
private theorem ord_prime {G : Type*} [AddCommGroup G] {r : ℕ} (prime : r.Prime)
    {x y : G} (xy : x≠y) (kill : r • (x-y)=0) : addOrderOf (x-y)=r :=
  ((Nat.dvd_prime prime).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)).resolve_left
    (fun one=> xy (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp one)))
private theorem torsion_cap {n r : ℕ} [NeZero n] (pos : 0 < r) :
    (univ.filter (fun d : Fin n=> r • d=0)).card ≤ r := by
  let : IsAddCyclic (Fin n) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ k => exact (inferInstance : IsAddCyclic (ZMod (k+1)))
  exact IsAddCyclic.card_nsmul_eq_zero_le (α:=Fin n) pos
private theorem order_degree {n r : ℕ} [NeZero n] (pos : 0 < r) (i : Fin n) :
    ((univ.erase i).filter (fun j=> addOrderOf (i-j)=r)).card ≤ r-1 := by
  let D:=univ.filter (fun d : Fin n=> r • d=0)
  have size : D.card ≤ r:=torsion_cap pos
  have z : (0:Fin n)∈D:=by simp [D]
  let f : Fin n ↪ Fin n := ⟨fun j=> i-j,by intro x y h;exact sub_right_inj.mp h⟩
  let F:=(univ.erase i).filter (fun j=> addOrderOf (i-j)=r)
  have sub : F.map f ⊆ D.erase 0 := by
    intro a ha
    obtain ⟨j,hj,rfl⟩:=mem_map.mp ha
    obtain ⟨hj,o⟩:=mem_filter.mp hj
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_erase.mp hj).1.symm,
      mem_filter.mpr ⟨mem_univ _,o ▸ addOrderOf_nsmul_eq_zero (i-j)⟩⟩
  have h:=card_le_card sub
  rw [card_map,card_erase_of_mem z] at h
  exact h.trans (Nat.sub_le_sub_right size 1)
private theorem zero_old {n : ℕ} [NeZero n] {i j : Fin n} (ij : i≠j)
    (kill : addOrderOf (i-j)∣10) (S : Finset (Fin n)) (hi : i∈S) (hj : j∈S) :
    weight S=0 := by
  have no7 : ¬ToroidalCyclicDegree.Bad 7 S := by
    intro h
    have eq:=ord_prime (by decide : Nat.Prime 7) ij (h.1 i hi j hj)
    rw [eq] at kill
    exact (by decide : ¬7∣10) kill
  have no11 : ¬ToroidalCyclicDegree.Bad 11 S := by
    intro h
    have eq:=ord_prime (by decide : Nat.Prime 11) ij (h.1 i hi j hj)
    rw [eq] at kill
    exact (by decide : ¬11∣10) kill
  simp [weight,no7,no11]
theorem w_bounds {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hs : S∈triples n) :
    0 ≤ w S ∧ w S ≤ 3 := by
  by_cases ten : All10 S ∧ HasOrder S 5
  · obtain ⟨i,j,k,ij,_,_,eq⟩:=card_eq_three.mp (mem_powersetCard.mp hs).2
    have hi:i∈S:=by simp [eq]
    have hj:j∈S:=by simp [eq]
    have old:=zero_old ij (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (ten.1 i hi j hj)) S hi hj
    norm_num [w,ten,old]
  · simpa [w,ten] using ToroidalCyclicDegree.weight_bounds S hs
theorem ten_degree {n : ℕ} [NeZero n] (i j : Fin n) (ij : i≠j)
    (kill : addOrderOf (i-j)∣10) :
    (((triples n).filter (fun S=> i∈S ∧ j∈S)).filter (fun S=> All10 S ∧ HasOrder S 5)).card ≤ 8 := by
  let D:=univ.filter (fun d : Fin n=>(10:ℕ) • d=0)
  let V:=(D.erase 0).erase (i-j)
  have a : D.card ≤ 10:=torsion_cap (by decide)
  have z : (0:Fin n)∈D:=by simp [D]
  have m : i-j∈D.erase 0 := mem_erase.mpr ⟨sub_ne_zero.mpr ij,
    mem_filter.mpr ⟨mem_univ _,addOrderOf_dvd_iff_nsmul_eq_zero.mp kill⟩⟩
  have cap : V.card ≤ 8:=by dsimp only [V];rw [card_erase_of_mem m,card_erase_of_mem z];omega
  apply le_trans (card_le_card (t:=V.image (fun d=>({i,j,i-d}:Finset (Fin n)))) ?_) (card_image_le.trans cap)
  intro S hs
  obtain ⟨hc,h10,_⟩:=mem_filter.mp hs
  obtain ⟨hc,hi,hj⟩:=mem_filter.mp hc
  have sz:= (mem_powersetCard.mp hc).2
  have third : ∃k∈S,k≠i ∧ k≠j := by
    by_contra! h
    have sub : S⊆{i,j} := by
      intro k hk
      by_cases q:k=i
      · simp [q]
      · simp [h k hk q]
    have t:=card_le_card sub
    rw [card_pair ij,sz] at t
    omega
  obtain ⟨k,hk,ki,kj⟩:=third
  have v : i-k∈V := mem_erase.mpr ⟨fun e=> kj (sub_right_inj.mp e),
    mem_erase.mpr ⟨sub_ne_zero.mpr ki.symm,mem_filter.mpr ⟨mem_univ _,h10 i hi k hk⟩⟩⟩
  refine mem_image.mpr ⟨i-k,v,?_⟩
  rw [show i-(i-k)=k by abel]
  apply eq_of_subset_of_card_le
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · simp [sz,ij,ki.symm,kj.symm]
end ToroidalThreeFreeCost
namespace ToroidalJointCharges
open Finset ToroidalConvexCost ToroidalElevenCharge
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def completions (F:Finset (Finset I)) (w:Finset I→ℝ) (i j:I) : ℝ :=
  ∑S∈F.filter (fun S=> i∈S ∧ j∈S),w S
theorem triples_paid (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (w:Finset I→ℝ)
    (F:Finset (Finset I)) (sz:∀S∈F,S.card=3) (hw:∀S∈F,0 ≤ w S ∧ w S ≤ 3) :
    6*(∑S∈F,w S*probability univ p S) ≤
    ∑i,(p i)^2*((∑j∈univ.erase i,completions F w i j*probability (univ.erase i) p {j})+
    6*(∑U∈(univ.erase i).powersetCard 2,probability (univ.erase i) p U)) := by
  classical
  have per (S:Finset I) (hs:S∈F) : 6*(w S*probability univ p S) ≤
      ∑i∈S,(p i)^2*(w S*contribution p S i) := by
    have h:=mul_le_mul_of_nonneg_left (pay_triple p hp S (sz S hs)) (hw S hs).1
    rw [mul_sum] at h
    calc
      _ = w S*(6*probability univ p S) := by ring
      _ ≤ _ := h
      _ = _ := by apply sum_congr rfl;intro i _;ring
  have h:=sum_le_sum per
  rw [←mul_sum,change_site] at h
  apply h.trans (sum_le_sum _)
  intro i _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let D:=F.filter (fun S=> i∈S)
  let M:=univ.erase i
  let q:=probability M p
  have two (S:Finset I) (hs:S∈D) : (S.erase i).card=2 := by
    obtain ⟨mem,hi⟩:=mem_filter.mp hs
    rw [card_erase_of_mem hi,sz S mem]
  have one (S:Finset I) : (∑j∈S.erase i,q {j}) = ∑j∈M,if j∈S then q {j} else 0 := by
    rw [←sum_filter];congr 1;ext j;simp [M,and_comm]
  have single : (∑S∈D,w S*(∑j∈S.erase i,q {j}))=∑j∈M,completions F w i j*q {j} := by
    simp_rw [one,mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro j hj
    unfold completions
    have sets : F.filter (fun S=> i∈S ∧ j∈S)=D.filter (fun S=> j∈S) := by ext S;simp [D,and_assoc]
    rw [sets,sum_mul]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl;intro S _;split_ifs <;> simp
  have inj : Set.InjOn (fun S:Finset I=> S.erase i) (D:Set _) := by
    intro S hs T ht eq
    change S.erase i=T.erase i at eq
    rw [←insert_erase (mem_filter.mp hs).2,←insert_erase (mem_filter.mp ht).2,eq]
  have total : (∑S∈D,q (S.erase i))≤∑U∈M.powersetCard 2,q U := by
    rw [←sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun U _ _=> nonneg _ _ hp _)
    intro U hU
    obtain ⟨S,hs,rfl⟩:=mem_image.mp hU
    exact mem_powersetCard.mpr ⟨fun j hj=> mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩,two S hs⟩
  have cap : (∑S∈D,w S*(2*q (S.erase i))) ≤ 6*(∑S∈D,q (S.erase i)) := by
    rw [mul_sum];apply sum_le_sum;intro S hs
    have bound:=mul_le_mul_of_nonneg_right (hw S (mem_filter.mp hs).1).2 (show 0 ≤ q (S.erase i) from nonneg _ _ hp _)
    linarith only [bound]
  have term (S:Finset I) (hs:S∈D) :
      w S*contribution p S i = w S*(∑j∈S.erase i,q {j})+w S*(2*q (S.erase i)) := by
    simp [contribution,sum_add_distrib,two S hs,q,M,mul_add]
  change (∑S∈D,w S*contribution p S i) ≤ _
  rw [sum_congr rfl term,sum_add_distrib,single]
  exact add_le_add le_rfl (cap.trans (mul_le_mul_of_nonneg_left total (by norm_num)))
end ToroidalJointCharges
namespace ToroidalJointCharges
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem low_mass (M:Finset I) (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) :
    probability M p ∅ + (∑j∈M,probability M p {j}) +
    (∑U∈M.powersetCard 2,probability M p U) ≤ 1 := by
  classical
  let q:=probability M p
  have nn (S:Finset I) : 0 ≤ q S:=nonneg _ _ hp _
  have singles : (∑j∈M,q {j})≤∑U∈M.powersetCard 1,q U := by
    have inj : Set.InjOn (fun j:I=>({j}:Finset I)) (M:Set I) := fun _ _ _ _ h=> singleton_injective h
    rw [←sum_image (f:=q) inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun U _ _=> nn U)
    rintro U h;obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hj,card_singleton _⟩
  have sep:Disjoint (M.powersetCard 1) (M.powersetCard 2) := by
    rw [disjoint_left];intro U h1 h2;have:=(mem_powersetCard.mp h1).2;have:=(mem_powersetCard.mp h2).2;omega
  have cover:M.powersetCard 1 ∪ M.powersetCard 2 ⊆ M.powerset.erase ∅ := by
    intro S hS
    rcases mem_union.mp hS with h|h
    all_goals
      obtain ⟨sub,size⟩:=mem_powersetCard.mp h
      exact mem_erase.mpr ⟨fun z=> by simp [z] at size,mem_powerset.mpr sub⟩
  have le:=sum_le_sum_of_subset_of_nonneg (f:=q) cover (fun U _ _=> nn U)
  rw [sum_union sep] at le
  have rest:=M.powerset.add_sum_erase q (show (∅:Finset I)∈M.powerset by simp)
  have all:=mass_prob M p
  change (∑U∈M.powerset,q U)=1 at all
  change q ∅+(∑j∈M,q {j})+(∑U∈M.powersetCard 2,q U) ≤ 1
  linarith only [le,singles,rest,all]
private theorem single_le (M:Finset I) (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (j:I) (hj:j∈M) :
    probability M p {j}≤ p j := by
  rw [split_prob p M {j} (singleton_subset_iff.mpr hj),prod_singleton]
  apply mul_le_of_le_one_right (hp j).1
  exact prod_le_one (fun k _=> sub_nonneg.mpr (hp k).2) (fun k _=> sub_le_self 1 (hp k).1)
theorem incidence_bound (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (u w:Finset I→ℝ) (N:I→Finset I)
    (un:∀S∈(univ:Finset I).powersetCard 2,0 ≤ u S)
    (wn:∀S∈(univ:Finset I).powersetCard 3,0 ≤ w S ∧ w S ≤ 3)
    (emptyCap:∀i,(∑j∈univ.erase i,u {i,j}) ≤ 2)
    (oneCap:∀i j,i≠j→3*u {i,j}+
      (∑S∈((univ:Finset I).powersetCard 3).filter (fun S=> i∈S ∧ j∈S),w S)
      ≤6+(if j∈N i then (1:ℝ)/3 else 0)) :
    (∑S∈(univ:Finset I).powersetCard 2,u S*probability univ p S)+
    (∑S∈(univ:Finset I).powersetCard 3,w S*probability univ p S)
    ≤(∑i,(p i)^2)+(1/18)*(∑i,(p i)^2*(∑j∈N i,p j)) := by
  classical
  let T:=(univ:Finset I).powersetCard 3
  let M (i:I):=univ.erase i
  let q (i:I):=probability (M i) p
  have pair:=pairs_paid p hp u un
  have triple:=triples_paid p hp w T (fun _ h=>(mem_powersetCard.mp h).2) wn
  have joined:=add_le_add pair triple
  rw [←mul_add,←sum_add_distrib] at joined
  have site (i:I) :
    (∑j∈M i,3*u {i,j}*(q i ∅+q i {j}))+
    ((∑j∈M i,completions T w i j*q i {j})+6*(∑U∈(M i).powersetCard 2,q i U))
      ≤6+1/3*(∑j∈N i,p j) := by
    have empty : (∑j∈M i,3*u {i,j}*q i ∅) ≤ 6*q i ∅ := by
      rw [←sum_mul,←mul_sum]
      apply mul_le_mul_of_nonneg_right _ (nonneg _ _ hp _)
      linarith only [emptyCap i]
    have single : (∑j∈M i,(3*u {i,j}+completions T w i j)*q i {j}) ≤
        ∑j∈M i,(6+(if j∈N i then (1:ℝ)/3 else 0))*q i {j} :=
      sum_le_sum (fun j hj=> mul_le_mul_of_nonneg_right (oneCap i j (mem_erase.mp hj).1.symm) (nonneg _ _ hp _))
    have err : (∑j∈M i,(if j∈N i then (1:ℝ)/3 else 0)*q i {j})≤(1/3)*(∑j∈N i,p j) := by
      simp_rw [ite_mul,zero_mul,←sum_filter,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply le_trans (sum_le_sum (g:=p) (fun j hj=> single_le (M i) p hp j (mem_filter.mp hj).1))
      exact sum_le_sum_of_subset_of_nonneg (fun j hj=>(mem_filter.mp hj).2) (fun j _ _=>(hp j).1)
    simp only [add_mul,sum_add_distrib,←mul_sum] at single
    have low:=low_mass (M i) p hp
    change q i ∅+(∑j∈M i,q i {j})+(∑U∈(M i).powersetCard 2,q i U) ≤ 1 at low
    simp only [mul_add,sum_add_distrib]
    linarith only [single,empty,err,low]
  have per:=sum_le_sum (s:=(univ:Finset I)) (fun i _=> mul_le_mul_of_nonneg_left (site i) (sq_nonneg (p i)))
  simp only [←mul_add] at joined
  have rhs : (∑i,(p i)^2*(6+1/3*(∑j∈N i,p j)))=
      6*(∑i,(p i)^2)+(1/3)*(∑i,(p i)^2*(∑j∈N i,p j)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  change _≤∑i,(p i)^2*(6+1/3*(∑j∈N i,p j)) at per
  rw [rhs] at per
  have h:=joined.trans per
  linarith only [h]
end ToroidalJointCharges
namespace ToroidalTripleJoint
open Finset ToroidalMixedPowerCost
open ToroidalCyclicDegree (triples weight)
open scoped Classical
noncomputable def N {n : ℕ} [NeZero n] (r : ℕ) (i : Fin n) :=
  (univ.erase i).filter (fun j=> addOrderOf (i-j)=r)
noncomputable def w {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  weight S + (if Exceptional S then 5/3 else 0)
private theorem flip {G : Type*} [AddCommGroup G] (x y : G) :
    addOrderOf (y-x)=addOrderOf (x-y) := by rw [←neg_sub x y,addOrderOf_neg]
private theorem edge {n r : ℕ} [NeZero n] (big : 1 < r)
    (i j k : Fin n) (hit : HasOrder {i,j,k} r) :
    addOrderOf (i-j)=r ∨ addOrderOf (i-k)=r ∨ addOrderOf (j-k)=r := by
  obtain ⟨a,ha,b,hb,h⟩:=hit
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with h1|h1|h1 <;> rcases hb with h2|h2|h2 <;> rw [h1,h2] at h
  all_goals first | exact Or.inl h | exact Or.inr (Or.inl h) | exact Or.inr (Or.inr h) |
    exact Or.inl ((flip _ _).trans h) | exact Or.inr (Or.inl ((flip _ _).trans h)) |
    exact Or.inr (Or.inr ((flip _ _).trans h)) | (simp at h; omega)
private theorem third {G : Type*} [DecidableEq G] {S : Finset G} {i j : G}
    (ij : i≠j) (sz : S.card=3) (hi : i∈S) (hj : j∈S) :
    ∃ k,k≠i ∧ k≠j ∧ S={i,j,k} := by
  have ex : ∃k∈S,k≠i ∧ k≠j := by
    by_contra! h
    have sub : S⊆{i,j} := by
      intro k hk;by_cases eq:k=i
      · simp [eq]
      · simp [h k hk eq]
    have b:=card_le_card sub
    rw [card_pair ij,sz] at b;omega
  obtain ⟨k,hk,ki,kj⟩:=ex
  refine ⟨k,ki,kj,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hi (And.intro hj hk)
  · simp [sz,ij,ki.symm,kj.symm]
private theorem kill {G : Type*} [AddCommGroup G] {x y : G} {r : ℕ}
    (o : addOrderOf (x-y)=r) (d : r∣6) : (6:ℕ)•x=6•y := by
  rw [←sub_eq_zero,←nsmul_sub]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (o ▸ d)
private theorem six {n : ℕ} [NeZero n] {i j : Fin n} (ij : i≠j) {S : Finset (Fin n)}
    (sz : S.card=3) (hi : i∈S) (hj : j∈S) (ex : Exceptional S) : addOrderOf (i-j)∣6 := by
  obtain ⟨k,_,_,rfl⟩:=third ij sz hi hj
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
  rw [nsmul_sub,sub_eq_zero]
  rcases edge (by decide : 1<2) i j k ex.1 with a|a|a
  all_goals rcases edge (by decide : 1<3) i j k ex.2 with b|b|b
  all_goals first | exact kill a (by decide) | exact kill b (by decide) |
    exact (kill a (by decide)).trans (kill b (by decide)).symm |
    exact (kill b (by decide)).trans (kill a (by decide)).symm | omega
private theorem old_zero {n : ℕ} [NeZero n] {i j:Fin n} (ij:i≠j)
    (d:addOrderOf (i-j)∣6) (S:Finset (Fin n)) (hi:i∈S) (hj:j∈S) : weight S=0 := by
  have no {r : ℕ} (pr:r.Prime) (bad:¬r∣6) (h:ToroidalCyclicDegree.Bad r S) : False:=
    bad ((ToroidalCyclicDegree.ord pr ij (h.1 i hi j hj)) ▸ d)
  rw [weight,if_neg (show ¬ToroidalCyclicDegree.Bad 7 S from no (by decide) (by decide)),
    if_neg (show ¬ToroidalCyclicDegree.Bad 11 S from no (by decide) (by decide)),add_zero]
theorem w_bounds {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hs:S∈triples n) : 0 ≤ w S ∧ w S ≤ 3 := by
  by_cases ex:Exceptional S
  · obtain ⟨i,hi,j,hj,o⟩:=ex.1
    have ij:i≠j:=by rintro rfl;simp at o
    have zero:=old_zero ij (o ▸ (by decide : 2∣6)) S hi hj
    norm_num [w,zero,ex]
  · simpa [w,ex] using ToroidalCyclicDegree.weight_bounds S hs
private theorem count {n r : ℕ} [NeZero n] (big:1 < r) (i j : Fin n) (ij:i≠j)
    (no:addOrderOf (i-j)≠r) (event:∀S:Finset (Fin n),Exceptional S→HasOrder S r) :
    (((triples n).filter (fun S=> i∈S ∧ j∈S)).filter Exceptional).card ≤ 2*(r-1) := by
  let D:=N r i ∪ N r j
  have cap:D.card ≤ 2*(r-1):= by
    have a:=(ToroidalThreeFreeCost.order_degree (by omega : 0 < r) i)
    have b:=(ToroidalThreeFreeCost.order_degree (by omega : 0 < r) j)
    have c:=card_union_le (N r i) (N r j)
    change (N r i).card ≤ _ at a
    change (N r j).card ≤ _ at b
    dsimp only [D];omega
  apply le_trans (card_le_card (t:=D.image (fun k=>({i,j,k}:Finset (Fin n)))) ?_) (card_image_le.trans cap)
  intro S hs
  obtain ⟨hF,ex⟩:=mem_filter.mp hs
  obtain ⟨ht,hi,hj⟩:=mem_filter.mp hF
  obtain ⟨k,ki,kj,rfl⟩:=third ij (mem_powersetCard.mp ht).2 hi hj
  apply mem_image.mpr;refine ⟨k,?_,rfl⟩
  have side:=(edge big i j k (event _ ex)).resolve_left no
  rcases side with a|b
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨ki,mem_univ _⟩,a⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨kj,mem_univ _⟩,b⟩)
theorem degree {n : ℕ} [NeZero n] (i j:Fin n) (ij:i≠j) :
    (if j∈N 3 i then (3:ℝ) else 0)+
      (∑S∈(triples n).filter (fun S=> i∈S ∧ j∈S),w S) ≤ 6+
      (if j∈N 3 i then (1:ℝ)/3 else 0)+(if j∈N 2 i then (2:ℝ)/3 else 0) := by
  let F:=(triples n).filter (fun S=> i∈S ∧ j∈S)
  have sumw : (∑S∈F,w S)=(∑S∈F,weight S)+((F.filter Exceptional).card:ℝ)*(5/3) := by
    simp only [w,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  change _+(∑S∈F,w S) ≤ _
  rw [sumw]
  have test (r:ℕ) : j∈N r i ↔ addOrderOf (i-j)=r := by simp [N,ij.symm]
  simp only [test]
  by_cases d:addOrderOf (i-j)∣6
  · have zero : (∑S∈F,weight S)=0:=sum_eq_zero (fun S h=> old_zero ij d S (mem_filter.mp h).2.1 (mem_filter.mp h).2.2)
    rw [zero,zero_add]
    by_cases two:addOrderOf (i-j)=2
    · have no:addOrderOf (i-j)≠3:=by omega
      have cap:((F.filter Exceptional).card:ℝ) ≤ 4:=by
        exact_mod_cast count (by decide : 1<3) i j ij no (fun _ h=> h.2)
      simp only [if_pos two,if_neg no];linarith only [cap]
    · have cap:((F.filter Exceptional).card:ℝ) ≤ 2:=by
        exact_mod_cast count (by decide : 1<2) i j ij two (fun _ h=> h.1)
      rw [if_neg two];split_ifs <;> linarith only [cap]
  · have empty:F.filter Exceptional=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      obtain ⟨hF,ex⟩:=mem_filter.mp hs
      obtain ⟨ht,hi,hj⟩:=mem_filter.mp hF
      exact d (six ij (mem_powersetCard.mp ht).2 hi hj ex)
    have two:addOrderOf (i-j)≠2:=fun e=> d (e ▸ (by decide : 2∣6))
    have thr:addOrderOf (i-j)≠3:=fun e=> d (e ▸ (by decide : 3∣6))
    simpa [empty,two,thr] using ToroidalCyclicDegree.degree i j ij
end ToroidalTripleJoint
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalTripleJoint
variable {n:ℕ} [NeZero n]
noncomputable def edges (r:ℕ) (f:Fin n→Fin n→ℝ) := ∑i,∑j∈N r i,f i j
theorem memN (r:ℕ) (i j:Fin n) : j∈N r i ↔ (j≠i ∧ addOrderOf (i-j)=r) := by
  simp [N,mem_filter,mem_erase]
theorem symmetric (r:ℕ) (i j:Fin n) : j∈N r i ↔ i∈N r j := by
  rw [memN,memN,ne_comm,←neg_sub i j,addOrderOf_neg]
theorem edges_swap (r:ℕ) (f:Fin n→Fin n→ℝ) : edges r (fun i j=> f j i)=edges r f := by
  classical
  have row (g:Fin n→Fin n→ℝ) (i:Fin n) :
      (∑j∈N r i,g i j)=∑j,if j∈N r i then g i j else 0 := by rw [←sum_filter];simp
  simp only [edges,row]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [row (fun i j=> f j i) i]
  apply sum_congr rfl;intro j _
  by_cases h:j∈N r i
  · simp only [if_pos h,if_pos ((symmetric r i j).mp h)]
  · simp only [if_neg h,if_neg (fun k=>(h ((symmetric r i j).mpr k)))]
theorem edges_step (r:ℕ) (big:1 < r) (f:Fin n→Fin n→ℝ) :
    edges r f=∑a∈steps (Fin n) r,∑i,f i (i+a) := by
  have eq (i:Fin n) : N r i=(univ.erase i).filter (fun j=> addOrderOf (j-i)=r) := by
    ext j; simp only [N,mem_filter];rw [←neg_sub i j,addOrderOf_neg]
  simp only [edges,eq,step_row r big]
  rw [sum_comm]
theorem neighbors_card (r:ℕ) (big:1 < r) (dv:r∣n) (i:Fin n) : (N r i).card=r.totient := by
  have eq : N r i=(univ.erase i).filter (fun j=> addOrderOf (j-i)=r) := by
    ext j;simp only [N,mem_filter];rw [←neg_sub i j,addOrderOf_neg]
  have h:=step_row r big i (fun _=>(1:ℝ))
  rw [←eq] at h
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_inj,count dv] using h
theorem edges_left (r:ℕ) (big:1 < r) (dv:r∣n) (f:Fin n→ℝ) :
    edges r (fun i _=> f i)=(r.totient:ℝ)*∑i,f i := by
  simp only [edges,sum_const,neighbors_card r big dv,nsmul_eq_mul,←mul_sum]
theorem edges_add (r:ℕ) (f g:Fin n→Fin n→ℝ) :
    edges r (fun i j=> f i j+g i j)=edges r f+edges r g := by simp [edges,sum_add_distrib]
theorem edges_sub (r:ℕ) (f g:Fin n→Fin n→ℝ) :
    edges r (fun i j=> f i j-g i j)=edges r f-edges r g := by simp [edges,sum_sub_distrib]
theorem edges_mul (r:ℕ) (c:ℝ) (f:Fin n→Fin n→ℝ) :
    edges r (fun i j=> c*f i j)=c*edges r f := by simp [edges,←mul_sum]
theorem edges_le (r:ℕ) {f g:Fin n→Fin n→ℝ} (le:∀i j,j∈N r i→f i j ≤ g i j) :
    edges r f ≤ edges r g := sum_le_sum (fun i _=> sum_le_sum (fun j hj=> le i j hj))
theorem energy (r:ℕ) (big:1 < r) (x:Fin n→ℝ) :
    (∑a∈steps (Fin n) r,corr (delta x a) 0)=edges r (fun i j=>(x i-x j)^2) := by
  rw [edges_step r big];simp only [corr,delta,add_zero,sq]
theorem prod_scan (r:ℕ) (big:1 < r) (x:Fin n→ℝ) :
    scan r (corr x) 0=edges r (fun i j=> x i*x j) := by
  rw [edges_step r big];simp only [scan,corr,zero_add]
end ToroidalUniversalPairs
namespace ToroidalMeanBox
noncomputable section
def slope (a y : ℝ) : ℝ :=
  max 0 (a+(1-a)*y-3/7) * ((a-y)/(a*(1-y)))^2
def H (a b : ℝ) : ℝ := sSup (slope a '' Set.Icc 0 b)
def t (z : ℝ) : ℝ := max 0 (5*z/9-1/3)
def L5 (x R : ℝ) : ℝ := (2/21)*(x^2+R) - (max 0 (2*x-Real.sqrt R))^2/42
def Ls (a b x R : ℝ) : ℝ := H a b*x^2 + H b b*R
def L3 (a b x R : ℝ) : ℝ :=
  min (a*(x^2+R)/9) ((2*b*R+(a+b)*x*Real.sqrt (2*R))/18)
def L2 (a b x R : ℝ) : ℝ :=
  min (t (2*a)*(x^2+R)/2)
      (t (2*b)*R/2+t (a+b)*x*min (Real.sqrt R) (b/(1-b)))
def gain (a S : ℝ) : ℝ :=
  let b := min a (Real.sqrt (S-a^2))
  let x := a/(1-a)
  let R := (S-a^2)/(1-b)^2
  let Q := (1-a)*Real.exp (a-1-(S-a^2)/2)
  let C := max (S^2) (a^3+(S-a^2)^2/(1-a))
  (1-max a (1/2))*S/4+(1-3*S+2*C)/120-3*Q*(L5 x R+Ls a b x R+L3 a b x R+L2 a b x R)/4
end
end ToroidalMeanBox
namespace ToroidalFullTriple
open Finset ToroidalTripleJoint ToroidalUniversalPairs ToroidalMeanBox
variable {n:ℕ} [NeZero n]
noncomputable def edge3 (p x:Fin n→ℝ) := (1/36)*edges 3 (fun i j=>(p i+p j)*x i*x j)
noncomputable def edge2 (p x:Fin n→ℝ) := (1/2)*edges 2 (fun i j=> t (p i+p j)*x i*x j)
private theorem prod_le (r k:ℕ) (cap:∀i:Fin n,(N r i).card ≤ k) (x:Fin n→ℝ) :
    edges r (fun i j=> x i*x j) ≤ k*(∑i,x i^2) := by
  have h:=edges_le r (f:=fun i j=>2*(x i*x j)) (g:=fun i j=> x i^2+x j^2)
    (fun i j _=> by nlinarith only [sq_nonneg (x i-x j)])
  rw [edges_mul,edges_add,edges_swap r (fun i _=> x i^2)] at h
  have bound:edges r (fun i _=> x i^2) ≤ k*(∑i,x i^2):=by
    simp only [edges,sum_const,nsmul_eq_mul,mul_sum]
    exact sum_le_sum (fun i _=> mul_le_mul_of_nonneg_right (by exact_mod_cast cap i) (sq_nonneg _))
  linarith only [h,bound]
private theorem bounds (r k:ℕ) (cap:∀i:Fin n,(N r i).card ≤ k) (f:ℝ→ℝ) (mono:Monotone f)
    (p x:Fin n→ℝ) (h:Fin n) (a b B R:ℝ)
    (top:p h=a) (all:∀i,p i ≤ a) (other:∀i,i≠h→p i ≤ b)
    (xn:∀i,0 ≤ x i) (xncap:∀i,i≠h→x i ≤ B) (bn:0 ≤ B)
    (rest:(∑i∈univ.erase h,x i^2) ≤ R)
    (fa:0 ≤ f (2*a)) (fb:0 ≤ f (2*b)) (fab:0 ≤ f (a+b)) :
    let E:=edges r (fun i j=> f (p i+p j)*x i*x j)
    E ≤ f (2*a)*(k*(x h^2+R)) ∧ E ≤ f (2*b)*(k*R)+
      2*(f (a+b)*x h*min (Real.sqrt (k*R)) (k*B)) := by
  classical
  let y (i:Fin n):=if i=h then 0 else x i
  have sqrest : (∑i,y i^2)=(∑i∈univ.erase h,x i^2) := by
    rw [←univ.add_sum_erase (fun i=> y i^2) (mem_univ h)]
    simp only [y,if_pos,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
    apply sum_congr rfl;intro i hi;simp [(mem_erase.mp hi).1]
  have total:(∑i,x i^2) ≤ x h^2+R:=by
    rw [←univ.add_sum_erase (fun i=> x i^2) (mem_univ h)]
    exact add_le_add le_rfl rest
  have whole:=edges_le r (f:=fun i j=> f (p i+p j)*x i*x j)
      (g:=fun i j=> f (2*a)*(x i*x j)) (fun i j _=> by
        rw [mul_assoc];exact mul_le_mul_of_nonneg_right (mono (by linarith [all i,all j])) (mul_nonneg (xn i) (xn j)))
  rw [edges_mul] at whole
  refine ⟨whole.trans (mul_le_mul_of_nonneg_left ((prod_le r k cap x).trans
      (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg k))) fa),?_⟩
  let T (i j:Fin n):=if i=h then f (a+b)*x h*x j else 0
  have pulses:=edges_le r (f:=fun i j=> f (p i+p j)*x i*x j)
    (g:=fun i j=> f (2*b)*(y i*y j)+T i j+T j i) (fun i j hj=> by
      have ne: j≠i:=(memN r i j).mp hj |>.1
      by_cases hi:i=h
      · subst i
        simp only [y,T,if_pos,if_neg ne,zero_mul,mul_zero,zero_add,add_zero,top]
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right (mono (by linarith [other j ne])) (mul_nonneg (xn _) (xn _))
      · by_cases hj':j=h
        · subst j
          simp only [y,T,if_pos,if_neg hi,zero_mul,mul_zero,zero_add,add_zero,top]
          rw [mul_assoc,mul_assoc,mul_comm (x h) (x i)]
          exact mul_le_mul_of_nonneg_right (mono (by linarith [other i hi])) (mul_nonneg (xn _) (xn _))
        · simp only [y,T,if_neg hi,if_neg hj',add_zero]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (mono (by linarith [other i hi,other j hj'])) (mul_nonneg (xn _) (xn _)))
  rw [edges_add,edges_add,edges_swap r T,edges_mul] at pulses
  have one:edges r T=f (a+b)*x h*(∑j∈N r h,x j):=by
    simp only [edges,T,←ite_mul,←mul_sum]
    calc
      _ = ∑i:Fin n,if i=h then f (a+b)*x h*(∑j∈N r i,x j) else 0 := by
        apply sum_congr rfl;intro i _;by_cases hi:i=h <;> simp [hi,←mul_sum]
      _ = _ := by simp
  have sub:N r h⊆univ.erase h:=fun j hj=>(mem_filter.mp hj).1
  have sqbound:(∑j∈N r h,x j^2) ≤ R:=(sum_le_sum_of_subset_of_nonneg sub (fun i _ _=> sq_nonneg _)).trans rest
  have bb: (∑j∈N r h,x j)≤ min (Real.sqrt (k*R)) (k*B):=by
    apply le_min
    · apply Real.le_sqrt_of_sq_le
      exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (by exact_mod_cast cap h) sqbound
        (sum_nonneg (fun j _=> sq_nonneg _)) (Nat.cast_nonneg _))
    · calc
        _ ≤ ∑j∈N r h,B:=sum_le_sum (fun j hj=> xncap j ((memN r h j).mp hj).1)
        _ ≤ _:=by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap h) bn
  rw [one] at pulses
  have p0 := prod_le r k cap y
  rw [sqrest] at p0
  have q:=mul_le_mul_of_nonneg_left (p0.trans (mul_le_mul_of_nonneg_left rest (Nat.cast_nonneg _))) fb
  have v:=mul_le_mul_of_nonneg_left bb (mul_nonneg fab (xn h))
  linarith only [pulses,q,v]
theorem edge_small (p x:Fin n→ℝ) (xn:∀i,0 ≤ x i) (cap:∀i,p i ≤ 1/3) :
    edge3 p x≤(1/27)*(∑i,x i^2) ∧ edge2 p x≤(1/54)*(∑i,x i^2) := by
  have cmp (r:ℕ) (f:ℝ→ℝ) (C:ℝ) (cn:0 ≤ C) (bound:∀i j,f (p i+p j) ≤ C) (r0:0 < r) :
      edges r (fun i j=> f (p i+p j)*x i*x j) ≤ C*((r-1:ℕ)*(∑i,x i^2)) := by
    have le:=edges_le r (f:=fun i j=> f (p i+p j)*x i*x j) (g:=fun i j=> C*(x i*x j))
      (fun i j _=> by rw [mul_assoc];exact mul_le_mul_of_nonneg_right (bound i j) (mul_nonneg (xn i) (xn j)))
    rw [edges_mul] at le
    exact le.trans (mul_le_mul_of_nonneg_left (prod_le r (r-1) (ToroidalThreeFreeCost.order_degree r0) x) cn)
  have q:=cmp 3 id (2/3) (by norm_num) (fun i j=> by dsimp;linarith [cap i,cap j]) (by decide)
  have v:=cmp 2 t (1/27) (by norm_num) (fun i j=> by
    apply max_le (by norm_num);linarith [cap i,cap j]) (by decide)
  dsimp only [edge2,edge3,id] at q v ⊢
  norm_num at q v
  constructor <;> linarith only [q,v]
theorem edge_bounds (p x:Fin n→ℝ) (h:Fin n) (a b R:ℝ)
    (top:p h=a) (all:∀i,p i ≤ a) (other:∀i,i≠h→p i ≤ b)
    (xn:∀i,0 ≤ x i) (xncap:∀i,i≠h→x i ≤ b/(1-b)) (ba:0 ≤ b) (al:0 ≤ a) (bl:b<1)
    (rest:(∑i∈univ.erase h,x i^2) ≤ R) :
    edge3 p x ≤ L3 a b (x h) R ∧ edge2 p x ≤ L2 a b (x h) R := by
  have deg (r:ℕ) (hi:0 < r) (i:Fin n) : (N r i).card ≤ r-1 := ToroidalThreeFreeCost.order_degree hi i
  have nn : 0 ≤ b/(1-b):=div_nonneg ba (by linarith)
  have a3:=bounds 3 2 (deg 3 (by decide)) id monotone_id p x h a b _ R top all other xn xncap nn rest
    (by dsimp;linarith) (by dsimp;linarith) (by dsimp;linarith)
  have mt : Monotone t:=fun x y le=> max_le_max le_rfl (by linarith)
  have a2:=bounds 2 1 (deg 2 (by decide)) t mt p x h a b _ R top all other xn xncap nn rest
    (le_max_left ..) (le_max_left ..) (le_max_left ..)
  dsimp only [id,edge3,edge2,L3,L2,Nat.cast_ofNat,Nat.cast_one,one_mul] at a3 a2 ⊢
  norm_num only [Nat.cast_one,one_mul] at a2
  constructor
  · apply le_min
    · linarith only [a3.1]
    · have q:=mul_le_mul_of_nonneg_left (min_le_left (Real.sqrt (2*R)) (2*(b/(1-b))))
          (mul_nonneg (add_nonneg al ba) (xn h))
      linarith only [a3.2,q]
  · apply le_min <;> linarith only [a2.1,a2.2]
end ToroidalFullTriple
namespace ToroidalFullTriple
open Finset ToroidalSignedPairs
variable {n:ℕ} [NeZero n]
theorem top_data (p:Fin n→ℝ) (h:Fin n) (hp:∀i,0 ≤ p i ∧ p i<1) (top:∀i,p i ≤ p h) :
    let a:=p h
    let S:=∑i,(p i)^2
    let b:=min a (Real.sqrt (S-a^2))
    let R:=(S-a^2)/(1-b)^2
    0 ≤ b ∧ b ≤ a ∧ (∀i,i≠h→p i ≤ b) ∧ (∀i,i≠h→ odds (p i) ≤ odds b) ∧
    (∑i∈univ.erase h,odds (p i)^2) ≤ R := by
  classical
  let a:=p h
  let S:=∑i,(p i)^2
  let b:=min a (Real.sqrt (S-a^2))
  have decomp:(∑i∈univ.erase h,(p i)^2)=S-a^2:=by
    have e:=univ.add_sum_erase (fun i=>(p i)^2) (mem_univ h)
    change p h^2+_=S at e
    dsimp only [a];linarith only [e]
  have bn:0 ≤ b:=le_min (hp h).1 (Real.sqrt_nonneg _)
  have ba:b ≤ a:=min_le_left ..
  have pos:0<1-b:=sub_pos.mpr (ba.trans_lt (hp h).2)
  have other (i:Fin n) (off:i≠h): p i ≤ b:=by
    apply le_min (top i)
    apply Real.le_sqrt_of_sq_le
    rw [←decomp]
    exact single_le_sum (fun j _=> sq_nonneg (p j)) (mem_erase.mpr ⟨off,mem_univ _⟩)
  have compare (i:Fin n) (off:i≠h): odds (p i) ≤ p i/(1-b):=by
    apply div_le_div_of_nonneg_left (hp i).1 pos
    linarith [other i off]
  refine ⟨bn,ba,other,fun i off=>(compare i off).trans (div_le_div_of_nonneg_right (other i off) pos.le),?_⟩
  change (∑i∈univ.erase h,odds (p i)^2)≤(S-a^2)/(1-b)^2
  rw [←decomp,sum_div]
  apply sum_le_sum;intro i hi
  rw [←div_pow]
  exact pow_le_pow_left₀ (div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le) (compare i (mem_erase.mp hi).1) 2
end ToroidalFullTriple
namespace ToroidalFifteen
open Finset
def Bad15 {n:ℕ} [NeZero n] (S:Finset (Fin n)) : Prop :=
  ∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3 • d}
end ToroidalFifteen
namespace ToroidalFifteen
open Finset
private theorem fifteen_kills {n:ℕ} [NeZero n] {S:Finset (Fin n)} (bad:Bad15 S) :
    ∀x∈S,∀y∈S,(15:ℕ)•(x-y)=0 := by
  obtain ⟨a,d,ord,rfl⟩:=bad
  have zero:(15:ℕ)•d=0:=ord ▸ addOrderOf_nsmul_eq_zero d
  have zero3:(15:ℕ)•(3•d)=0:=by rw [smul_comm,zero,smul_zero]
  intro x hx y hy
  have common (t:Fin n) (h:t∈({a,a+d,a+3•d}:Finset _)) : (15:ℕ)•t=15•a := by
    rcases mem_insert.mp h with rfl|h
    · rfl
    rcases mem_insert.mp h with rfl|h
    · rw [nsmul_add,zero,add_zero]
    · rw [mem_singleton.mp h,nsmul_add,zero3,add_zero]
  rw [nsmul_sub,common _ hx,common _ hy,sub_self]
end ToroidalFifteen
namespace ToroidalFullTriple
open Finset ToroidalFifteen ToroidalPrimeLane
open ToroidalCyclicDegree (triples)
open scoped Classical
private def orbit : Finset (Finset (Fin 15)) :=
  univ.biUnion fun z:Fin 15=>((univ:Finset (Fin 15)).filter (fun d=> d.val.Coprime 15)).image
    (fun d=>{z,z+d,z+3•d})
private def row (x:Fin 15) : Prop := ∀ y:Fin 15,x≠y →
    (orbit.filter (fun S=> x∈S ∧ y∈S)).card ≤
      (if (x-y).val.Coprime 15 ∨ (x-y).val.gcd 15=3 then 4 else 0)
private instance (x:Fin 15) : Decidable (row x):=by unfold row;infer_instance
private theorem row0 : row 0 := by decide +kernel
private theorem row1 : row 1 := by decide +kernel
private theorem row2 : row 2 := by decide +kernel
private theorem row3 : row 3 := by decide +kernel
private theorem row4 : row 4 := by decide +kernel
private theorem row5 : row 5 := by decide +kernel
private theorem row6 : row 6 := by decide +kernel
private theorem row7 : row 7 := by decide +kernel
private theorem row8 : row 8 := by decide +kernel
private theorem row9 : row 9 := by decide +kernel
private theorem row10 : row 10 := by decide +kernel
private theorem row11 : row 11 := by decide +kernel
private theorem row12 : row 12 := by decide +kernel
private theorem row13 : row 13 := by decide +kernel
private theorem row14 : row 14 := by decide +kernel
private theorem finite_cap (x:Fin 15) : row x:=by
  fin_cases x
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
private theorem gap_order (x : Fin 15) : addOrderOf x=15/(x.val.gcd 15) := by
  have e : (x.val:ZMod 15)=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  calc
    _ = addOrderOf (x.val:ZMod 15) := congrArg (fun z:ZMod 15=> addOrderOf z) e.symm
    _ = _ := by rw [ZMod.addOrderOf_coe _ (by decide),Nat.gcd_comm]
private theorem primeOrder (v:Fin 15) : 15/(v.val.gcd 15)=15 → v.val.Coprime 15 := by
  revert v;decide +kernel
private theorem lift_cap {m:ℕ} [NeZero m] (x y:Fin (15*m)) (xy:x≠y)
    (flat:low x=low y) :
    (((triples (15*m)).filter (fun S=> x∈S ∧ y∈S)).filter Bad15).card ≤
       (if addOrderOf (x-y)=5 ∨ addOrderOf (x-y)=15 then 4 else 0) := by
  let f : Fin 15 →+ Fin (15*m) := stride
  have inj : Function.Injective f:=fun a b h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  let lane : Fin 15 ↪ Fin (15*m) := ⟨fun a=> finProdFinEquiv (a,low x),by
    intro a b h;exact (Prod.mk.inj (finProdFinEquiv.injective h)).1⟩
  have rep (a:Fin (15*m)) (h:low a=low x) : a=f (high a)+pos (low x) := by
    conv_lhs=> rw [←finProdFinEquiv.apply_symm_apply a]
    exact (code (high a) (low a)).trans (by rw [h])
  have distinct : high x≠high y:=fun h=> xy (finProdFinEquiv.symm.injective (Prod.ext h flat))
  have ord : addOrderOf (x-y)=addOrderOf (high x-high y) := by
    conv_lhs=> rw [rep x rfl,rep y flat.symm,add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj]
  let L:=orbit.filter (fun U=> high x∈U ∧ high y∈U)
  have sub : ((triples (15*m)).filter (fun S=> x∈S ∧ y∈S)).filter Bad15 ⊆ L.image (fun U=> U.map lane) := by
    intro S hS
    obtain ⟨hS,bad⟩:=mem_filter.mp hS
    obtain ⟨_,hx,hy⟩:=mem_filter.mp hS
    have same (a) (ha:a∈S) : low a=low x :=
      ToroidalCyclicDegree.low_eq (ToroidalFifteen.fifteen_kills bad a ha x hx)
    obtain ⟨z,d,o,shape⟩:=bad
    let u:=high z
    let g:=high (z+d)-u
    have h0 : low z=low x := same z (by simp [shape])
    have h1 : low (z+d)=low x := same _ (by simp [shape])
    have h3 : low (z+3•d)=low x := same _ (by simp [shape])
    have gEq : f g=d := by
      dsimp only [g,u];rw [map_sub]
      linear_combination (norm:=abel) rep z h0 - rep (z+d) h1
    have go : addOrderOf g=15 := by rw [←addOrderOf_injective f inj,gEq,o]
    have cg : g.val.Coprime 15 := by
      rw [gap_order] at go
      exact primeOrder g go
    have i1:high (z+d)=u+g:=by dsimp only [g,u];abel
    have i3:high (z+3•d)=u+3•g:=by
      apply inj;rw [map_add,map_nsmul,gEq]
      dsimp only [u];linear_combination (norm:=abel) rep z h0 - rep (z+3•d) h3
    have member:S.image high∈orbit := by
      apply mem_biUnion.mpr;refine ⟨u,mem_univ _,mem_image.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,cg⟩,?_⟩⟩
      simp only [shape,image_insert,image_singleton,i1,i3];rfl
    refine mem_image.mpr ⟨S.image high,mem_filter.mpr ⟨member,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,?_⟩
    exact ToroidalCyclicDegree.lift (low x) same
  apply (card_le_card sub).trans (card_image_le.trans ?_)
  have h:=finite_cap (high x) (high y) distinct
  change L.card ≤ _ at h
  rw [ord,gap_order]
  have classify (v:Fin 15) : (v.val.Coprime 15 ∨ v.val.gcd 15=3) ↔
      (15/(v.val.gcd 15)=5 ∨ 15/(v.val.gcd 15)=15) := by revert v;decide +kernel
  simpa only [classify] using h
theorem fifteen_degree {n:ℕ} [NeZero n] (x y:Fin n) (xy:x≠y) :
    (((triples n).filter (fun S=> x∈S ∧ y∈S)).filter Bad15).card ≤
      (if addOrderOf (x-y)=5 ∨ addOrderOf (x-y)=15 then 4 else 0) := by
  by_cases non:(((triples n).filter (fun S=> x∈S ∧ y∈S)).filter Bad15).Nonempty
  · obtain ⟨S,hS⟩:=non
    obtain ⟨both,bad⟩:=mem_filter.mp hS
    obtain ⟨_,hx,hy⟩:=mem_filter.mp both
    have div:15∣n := by
      obtain ⟨_,d,o,_⟩:=bad
      simpa only [←o,Fintype.card_fin] using addOrderOf_dvd_card (x:=d)
    obtain ⟨m,rfl⟩:=div
    letI : NeZero m:=⟨fun e=>(NeZero.ne (15*m)) (by simp [e])⟩
    exact lift_cap x y xy (ToroidalCyclicDegree.low_eq (ToroidalFifteen.fifteen_kills bad x hx y hy))
  · simp [not_nonempty_iff_eq_empty.mp non]
end ToroidalFullTriple
namespace ToroidalFullTriple
open Finset ToroidalMixedPowerCost ToroidalFiveCost ToroidalFifteen
open ToroidalCyclicDegree (triples weight)
open ToroidalTripleJoint (N)
open scoped Classical
noncomputable def w {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  ToroidalTripleJoint.w S + (if All10 S ∧ HasOrder S 5 then 1/3 else 0) +
  (if Bad15 S then 1/3 else 0)
private theorem zero_prime {n:ℕ} [NeZero n] {i j:Fin n} (ij:i≠j) (no7:addOrderOf (i-j)≠7)
    (no11:addOrderOf (i-j)≠11) (T:Finset (Fin n)) (hi:i∈T) (hj:j∈T) : weight T=0 := by
  have a:¬ToroidalCyclicDegree.Bad 7 T:=fun h=> no7 (ToroidalCyclicDegree.ord (by decide) ij (h.1 i hi j hj))
  have b:¬ToroidalCyclicDegree.Bad 11 T:=fun h=> no11 (ToroidalCyclicDegree.ord (by decide) ij (h.1 i hi j hj))
  simp [weight,a,b]
theorem w_bounds {n:ℕ} [NeZero n] (T:Finset (Fin n)) (ht:T∈triples n) : 0 ≤ w T ∧ w T ≤ 3 := by
  by_cases b:Bad15 T
  · obtain ⟨z,d,o,eq⟩:=b
    have h0:z∈T:=by simp [eq]
    have h1:z+d∈T:=by simp [eq]
    have diff:z+d-z=d:=by abel
    have ord:addOrderOf (z+d-z)=15:=by rwa [diff]
    have ne:z+d≠z:=by intro e;rw [e,sub_self,addOrderOf_zero] at ord;omega
    have old:=zero_prime ne (by omega) (by omega) T h1 h0
    have ns:¬Exceptional T:=by
      intro ex
      have q:=ToroidalTripleJoint.six ne (mem_powersetCard.mp ht).2 h1 h0 ex
      rw [ord] at q;exact (by decide : ¬15∣6) q
    have nt:¬(All10 T ∧ HasOrder T 5):=by
      intro h
      have q:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h.1 _ h1 _ h0)
      rw [ord] at q;exact (by decide : ¬15∣10) q
    have yes:Bad15 T:=⟨z,d,o,eq⟩
    norm_num [w,ToroidalTripleJoint.w,old,ns,nt,yes]
  · by_cases ten:All10 T ∧ HasOrder T 5
    · obtain ⟨i,hi,j,hj,ord⟩:=ten.2
      have ne:i≠j:=by rintro rfl;simp at ord
      have old:=zero_prime ne (by omega) (by omega) T hi hj
      have ns:¬Exceptional T:=by
        intro ex
        have q:=ToroidalTripleJoint.six ne (mem_powersetCard.mp ht).2 hi hj ex
        rw [ord] at q;exact (by decide : ¬5∣6) q
      norm_num [w,ToroidalTripleJoint.w,old,ns,ten,b]
    · simpa [w,ten,b] using ToroidalTripleJoint.w_bounds T ht
noncomputable def cap (r:ℕ) : ℝ :=
  if r=2 then 28/3 else if r=3 ∨ r=6 then 10/3 else if r=5 then 4 else
  if r=7 ∨ r=11 then 6 else if r=10 then 8/3 else if r=15 then 4/3 else 0
private theorem numeric (r:ℕ) (a b c d:ℝ)
    (h1:a ≤ if r=7 ∨ r=11 then 6 else 0)
    (h2:b ≤ if r=2 then 4 else if r=3 ∨ r=6 then 2 else 0)
    (h3:c ≤ if r=2 ∨ r=5 ∨ r=10 then 8 else 0)
    (h4:d ≤ if r=5 ∨ r=15 then 4 else 0) :
    a+b*(5/3)+c*(1/3)+d*(1/3) ≤ cap r := by
  by_cases h:r ≤ 15
  · interval_cases r <;> norm_num [cap] at * <;> linarith
  · have ne {v:ℕ} (hv:v ≤ 15) : r≠v:=by omega
    simp only [cap,ne (v:=2) (by decide),ne (v:=3) (by decide),ne (v:=5) (by decide),
      ne (v:=6) (by decide),ne (v:=7) (by decide),ne (v:=10) (by decide),
      ne (v:=11) (by decide),ne (v:=15) (by decide),false_or,if_false] at *
    linarith
theorem table {n:ℕ} [NeZero n] (i j:Fin n) (ij:i≠j) :
    (∑T∈(triples n).filter (fun A=> i∈A ∧ j∈A),w T) ≤ cap (addOrderOf (i-j)) := by
  let F:=(triples n).filter (fun A=> i∈A ∧ j∈A)
  let r:=addOrderOf (i-j)
  have nne:r≠1:=fun h=> ij (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have size {P:Finset (Fin n)→Prop} [DecidablePred P] (a:ℝ) :
      (∑T∈F,if P T then a else 0)=((F.filter P).card:ℝ)*a := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  have old : (∑T∈F,weight T)≤ if r=7 ∨ r=11 then 6 else 0 := by
    split_ifs with h
    · exact ToroidalCyclicDegree.degree i j ij
    · have z : (∑T∈F,weight T)=0:=sum_eq_zero (fun t ht=> zero_prime ij (fun e=> h (Or.inl e))
          (fun e=> h (Or.inr e)) t (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2)
      exact z.le
  have s6 : ((F.filter Exceptional).card:ℝ) ≤ if r=2 then 4 else if r=3 ∨ r=6 then 2 else 0 := by
    by_cases e:r=2
    · rw [if_pos e]
      exact_mod_cast ToroidalTripleJoint.count (by decide : 1<3) i j ij (by change r≠3;omega) (fun _ h=> h.2)
    rw [if_neg e];split_ifs with h
    · exact_mod_cast ToroidalTripleJoint.count (by decide : 1<2) i j ij e (fun _ h=> h.1)
    · have nd:¬r∣6:=by
        intro dv
        have le:=Nat.le_of_dvd (by decide : 0<6) dv
        change ¬(r=3 ∨ r=6) at h
        interval_cases r <;> norm_num at *
      have empty : F.filter Exceptional=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨hF,ex⟩:=mem_filter.mp ht
        obtain ⟨ht,hi,hj⟩:=mem_filter.mp hF
        exact nd (ToroidalTripleJoint.six ij (mem_powersetCard.mp ht).2 hi hj ex)
      simp [empty]
  have s10 : ((F.filter (fun T=> All10 T ∧ HasOrder T 5)).card:ℝ) ≤ if r=2 ∨ r=5 ∨ r=10 then 8 else 0 := by
    split_ifs with h
    · have dv:r∣10:=by rcases h with e|e|e <;> rw [e] <;> decide
      exact_mod_cast ToroidalThreeFreeCost.ten_degree i j ij dv
    · have nd:¬r∣10:=by
        intro dv
        have le:=Nat.le_of_dvd (by decide : 0<10) dv
        interval_cases r <;> norm_num at *
      have empty : F.filter (fun T=> All10 T ∧ HasOrder T 5)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨hF,all,_⟩:=mem_filter.mp ht
        exact nd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (all i (mem_filter.mp hF).2.1 j (mem_filter.mp hF).2.2))
      simp [empty]
  have s15 : ((F.filter Bad15).card:ℝ) ≤ if r=5 ∨ r=15 then 4 else 0 := by
    have q:=fifteen_degree i j ij
    change (F.filter Bad15).card ≤ (if r=5 ∨ r=15 then 4 else 0) at q
    by_cases e:r=5 ∨ r=15
    · rw [if_pos e] at q ⊢
      exact_mod_cast q
    · rw [if_neg e] at q ⊢
      exact_mod_cast q
  change (∑T∈F,w T) ≤ cap r
  simp only [w,ToroidalTripleJoint.w,sum_add_distrib,size]
  exact numeric r _ _ _ _ old s6 s10 s15
theorem degree {n:ℕ} [NeZero n] (i j:Fin n) (ij:i≠j) :
    (if j∈N 3 i then (3:ℝ) else 0)+
      (∑T∈(triples n).filter (fun A=> i∈A ∧ j∈A),w T) ≤ 6+
      (if j∈N 3 i then (1:ℝ)/3 else 0)+(if j∈N 2 i then (10:ℝ)/3 else 0) := by
  have test (r:ℕ) : j∈N r i ↔ addOrderOf (i-j)=r := by simp [N,ij.symm]
  simp only [test]
  apply le_trans (add_le_add le_rfl (table i j ij))
  generalize addOrderOf (i-j)=r
  by_cases h: r ≤ 15
  · interval_cases r <;> norm_num [cap]
  · have ne {v:ℕ} (hv:v ≤ 15) : r≠v:=by omega
    simp [cap,ne (v:=2) (by decide),ne (v:=3) (by decide),ne (v:=5) (by decide),
      ne (v:=6) (by decide),ne (v:=7) (by decide),ne (v:=10) (by decide),
      ne (v:=11) (by decide),ne (v:=15) (by decide)]
end ToroidalFullTriple
namespace ToroidalFullTriple
open ToroidalTripleJoint (N)
open Finset ToroidalConvexCost ToroidalJointCharges
open ToroidalCyclicDegree (triples)
open scoped Classical
theorem budget {n : ℕ} [NeZero n] (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) :
    (∑i,(p i)^2*(probability (univ.erase i) p ∅+
        (1/2)*(∑j∈N 3 i,probability (univ.erase i) p {j})))+
      (∑S∈(triples n),w S*probability univ p S) ≤
      (∑i,(p i)^2)+(1/18)*(∑i,(p i)^2*(∑j∈N 3 i,probability (univ.erase i) p {j}))+
        (5/9)*(∑i,(p i)^2*(∑j∈N 2 i,probability (univ.erase i) p {j})) := by
  classical
  let T:=triples n
  let M (i:Fin n):=univ.erase i
  let q (i:Fin n):=probability (M i) p
  have src:=triples_paid p hp w T (fun _ h=>(mem_powersetCard.mp h).2) w_bounds
  have per (i:Fin n) :
      6*(q i ∅+1/2*(∑j∈N 3 i,q i {j}))+
       ((∑j∈M i,completions T w i j*q i {j})+6*(∑U∈(M i).powersetCard 2,q i U))
      ≤6+1/3*(∑j∈N 3 i,q i {j})+10/3*(∑j∈N 2 i,q i {j}) := by
    have sums (r:ℕ) (a:ℝ) : (∑j∈M i,(if j∈N r i then a else 0)*q i {j})=a*∑j∈N r i,q i {j} := by
      have sets : (M i).filter (fun j=> j∈N r i)=N r i := by
        ext j;simp only [mem_filter];exact and_iff_right_of_imp (fun h=>(mem_filter.mp h).1)
      simp only [ite_mul,zero_mul,←sum_filter,sets,←mul_sum]
    have low:=ToroidalJointCharges.low_mass (M i) p hp
    change q i ∅+(∑j∈M i,q i {j})+(∑U∈(M i).powersetCard 2,q i U) ≤ 1 at low
    have each (j:Fin n) (hj:j∈M i) := mul_le_mul_of_nonneg_right
      (degree i j (mem_erase.mp hj).1.symm) (show 0 ≤ q i {j} from nonneg _ _ hp _)
    have h:=sum_le_sum each
    change (∑j∈M i,((if j∈N 3 i then (3:ℝ) else 0)+completions T w i j)*q i {j})≤
      ∑j∈M i,(6+(if j∈N 3 i then (1:ℝ)/3 else 0)+(if j∈N 2 i then (10:ℝ)/3 else 0))*q i {j} at h
    simp only [add_mul,sum_add_distrib,sums,←mul_sum] at h
    linarith only [h,low]
  let L (i:Fin n):=q i ∅+1/2*(∑j∈N 3 i,q i {j})
  let U (i:Fin n):=(∑j∈M i,completions T w i j*q i {j})+6*(∑A∈(M i).powersetCard 2,q i A)
  have local_le:=sum_le_sum (s:=univ) (fun i _=> mul_le_mul_of_nonneg_left (per i) (sq_nonneg (p i)))
  change (∑i,(p i)^2*(6*L i+U i))≤∑i,(p i)^2*(6+1/3*(∑j∈N 3 i,q i {j})+10/3*(∑j∈N 2 i,q i {j})) at local_le
  have left : (∑i,(p i)^2*(6*L i+U i))=6*(∑i,(p i)^2*L i)+(∑i,(p i)^2*U i) := by
    rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
  have right : (∑i,(p i)^2*(6+1/3*(∑j∈N 3 i,q i {j})+10/3*(∑j∈N 2 i,q i {j})))=
      6*(∑i,(p i)^2)+(1/3)*(∑i,(p i)^2*(∑j∈N 3 i,q i {j}))+(10/3)*(∑i,(p i)^2*(∑j∈N 2 i,q i {j})) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [left,right] at local_le
  change 6*(∑S∈T,w S*probability univ p S)≤∑i,(p i)^2*U i at src
  change (∑i,(p i)^2*L i)+(∑S∈T,w S*probability univ p S) ≤ _
  linarith only [src,local_le]
end ToroidalFullTriple
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalTripleJoint ToroidalConvexCost
variable {n:ℕ} [NeZero n]
noncomputable def slopeLoss (p:Fin n→ℝ) :=
  edges 3 (fun i j=>(odds (p i)-odds (p j))^2 * (p i+p j-p i*p j-3/7))/4
noncomputable def fiveLoss (x:Fin n→ℝ) :=
  (2/21)*(∑i,(x i)^2) - edges 5 (fun i j=>(x i-x j)^2)/84
noncomputable def rowOdds (p:Fin n→ℝ) :=
  ∑i,paid (p i)*(1+(1/2)*∑j∈N 3 i,odds (p j))
noncomputable def paidRows (p:Fin n→ℝ) :=
  ∑i,(p i)^2*(probability (univ.erase i) p ∅+
    (1/2)*∑j∈N 3 i,probability (univ.erase i) p {j})
theorem slope_form (dvd:105∣n) (p:Fin n→ℝ) (lt:∀i,p i<1) :
    signedForm (fun i=> odds (p i)) ≤ rowOdds p+fiveLoss (fun i=> odds (p i))+slopeLoss p := by
  let x (i:Fin n):=odds (p i)
  let F (i:Fin n):=paid (p i)
  have dv:3∣n:=dvd_trans (by decide : 3∣105) dvd
  have diag (i:Fin n) : x i^2=F i*(1+x i) := by
    dsimp [x,F,paid,odds];field_simp [ne_of_gt (sub_pos.mpr (lt i))];ring
  have squares : corr x 0 = ∑i,F i + ∑i,F i*x i := by
    simp only [corr,add_zero,←sq,diag,mul_add,mul_one,sum_add_distrib]
  have src:=ToroidalUniversalPairs.spectral dvd x
  rw [energy 3 (by decide),energy 5 (by decide)] at src
  let D := edges 3 (fun i j=>(F i-F j)*(x i-x j))
  have summ : D=4*(∑i,F i*x i)-2*edges 3 (fun i j=> F i*x j) := by
    have point (i j:Fin n) : (F i-F j)*(x i-x j)=
        (F i*x i+F j*x j)-(F i*x j+F j*x i) := by ring
    simp only [D,point,edges_sub,edges_add]
    rw [edges_swap 3 (fun i _=> F i*x i),edges_swap 3 (fun i j=> F i*x j),
      edges_left 3 (by decide) dv]
    rw [show Nat.totient 3=2 by decide];norm_num;ring
  have loss : 4*slopeLoss p = D-(3/7)*edges 3 (fun i j=>(x i-x j)^2) := by
    have point (i j:Fin n) : (x i-x j)^2*(p i+p j-p i*p j-3/7)=
        (F i-F j)*(x i-x j)-(3/7)*(x i-x j)^2 := by
      have e:=ToroidalSignedPairs.slope_identity (lt i) (lt j)
      change F i-F j=(x i-x j)*(p i+p j-p i*p j) at e
      rw [e];ring
    change 4*(edges 3 (fun i j=>(x i-x j)^2*(p i+p j-p i*p j-3/7))/4)=_
    simp only [point,edges_sub,edges_mul,D];ring
  have row : rowOdds p=(∑i,F i)+(1/2)*edges 3 (fun i j=> F i*x j) := by
    have point (i:Fin n) : F i*(1+(1/2)*∑j∈N 3 i,x j)=F i+(1/2)*(∑j∈N 3 i,F i*x j) := by
      rw [←mul_sum];ring
    change (∑i,F i*(1+(1/2)*∑j∈N 3 i,x j))=_
    simp only [point,sum_add_distrib,←mul_sum,edges]
  have sumsq : (∑i,x i^2)=corr x 0 := by simp only [corr,add_zero,sq]
  change signedForm x ≤ rowOdds p+fiveLoss x+slopeLoss p
  rw [row,fiveLoss,sumsq]
  linarith only [summ,loss,src,squares]
theorem paid_eq (p:Fin n→ℝ) (lt:∀i,p i<1) :
    probability univ p ∅*rowOdds p=paidRows p := by
  unfold rowOdds paidRows
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  let M:=(univ:Finset (Fin n)).erase i
  have split:probability univ p ∅=(1-p i)*probability M p ∅ := by
    simp only [probability,notMem_empty,if_false,M]
    exact ((univ:Finset (Fin n)).mul_prod_erase (fun j=>1-p j) (mem_univ i)).symm
  have one : probability univ p ∅*paid (p i)=(p i)^2*probability M p ∅ := by
    rw [split];unfold paid odds;field_simp [ne_of_gt (sub_pos.mpr (lt i))]
  have second : (∑j∈N 3 i,probability M p {j})=probability M p ∅*(∑j∈N 3 i,odds (p j)) := by
    rw [mul_sum]
    apply sum_congr rfl;intro j hj
    have mem:j∈M:=(mem_filter.mp hj).1
    simpa only [prod_singleton] using ToroidalSignedPairs.exact_odds M {j} (singleton_subset_iff.mpr mem) p lt
  change probability univ p ∅*(paid (p i)*(1+(1/2)*_))=(p i)^2*(probability M p ∅+(1/2)*_)
  rw [←mul_assoc,one,second];ring
end ToroidalUniversalPairs
namespace ToroidalFullTriple
open Finset ToroidalTripleJoint ToroidalUniversalPairs ToroidalMeanBox ToroidalSignedPairs ToroidalConvexCost
variable {n:ℕ} [NeZero n]
private theorem single_edge (r:ℕ) (p:Fin n→ℝ) (lt:∀i,p i<1) :
    (∑i,(p i)^2*(∑j∈N r i,probability (univ.erase i) p {j}))=
    probability univ p ∅*edges r (fun i j=> p i*odds (p i)*odds (p j)) := by
  classical
  rw [edges,mul_sum]
  apply sum_congr rfl;intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl;intro j hj
  have split:probability univ p ∅=(1-p i)*probability (univ.erase i) p ∅ := by
    simp only [probability,notMem_empty,if_false]
    exact ((univ:Finset (Fin n)).mul_prod_erase (fun j=>1-p j) (mem_univ i)).symm
  rw [ToroidalSignedPairs.exact_odds _ _ (singleton_subset_iff.mpr (mem_filter.mp hj).1) p lt,
    prod_singleton,split]
  unfold odds
  field_simp [ne_of_gt (sub_pos.mpr (lt i)),ne_of_gt (sub_pos.mpr (lt j))]
private theorem symmetrize (r:ℕ) (p x:Fin n→ℝ) :
    2*edges r (fun i j=> p i*x i*x j)=edges r (fun i j=>(p i+p j)*x i*x j) := by
  have point (i j:Fin n) : (p i+p j)*x i*x j=p i*x i*x j+p j*x j*x i:=by ring
  simp only [point,edges_add,edges_swap r (fun i j=> p i*x i*x j)]
  ring
theorem rebate (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1) :
    let x:=fun i=> odds (p i)
    let Q:=probability univ p ∅
    paidRows p+(∑S∈ToroidalCyclicDegree.triples n,w S*probability univ p S)-
      Q*((1/6)*edges 2 (fun i j=> x i*x j)) ≤
    (∑i,(p i)^2)+Q*(edge3 p x+edge2 p x) := by
  let x:=fun i=> odds (p i)
  let Q:=probability univ p ∅
  have hn i:0 ≤ x i:=div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le
  have hnQ:0 ≤ Q:=nonneg _ _ (fun i=>⟨(hp i).1,(hp i).2.le⟩) _
  have src:=budget p (fun i=>⟨(hp i).1,(hp i).2.le⟩)
  change paidRows p+_ ≤ _ at src
  rw [single_edge 2 p (fun i=>(hp i).2),single_edge 3 p (fun i=>(hp i).2)] at src
  have conv (r:ℕ): Q*(2*edges r (fun i j=> p i*x i*x j))=Q*edges r (fun i j=>(p i+p j)*x i*x j) :=
    congrArg (Q*·) (symmetrize r p x)
  have bound:=edges_le 2 (f:=fun i j=>(5*(p i+p j)/9-1/3)*(x i*x j))
    (g:=fun i j=> t (p i+p j)*(x i*x j)) (fun i j _=> mul_le_mul_of_nonneg_right
      (le_max_right _ _) (mul_nonneg (hn i) (hn j)))
  have per (i j:Fin n) : (5*(p i+p j)/9-1/3)*(x i*x j)=
      (5/9)*((p i+p j)*x i*x j)-(1/3)*(x i*x j):=by ring
  simp only [per,edges_sub,edges_mul] at bound
  have assoc (i j:Fin n):t (p i+p j)*(x i*x j)=t (p i+p j)*x i*x j:=by ring
  simp only [assoc] at bound
  have pay:=mul_le_mul_of_nonneg_left bound hnQ
  change paidRows p+_≤(∑i,(p i)^2)+(1/18)*(Q*edges 3 (fun i j=> p i*x i*x j))+
    (5/9)*(Q*edges 2 (fun i j=> p i*x i*x j)) at src
  change paidRows p+_-Q*((1/6)*edges 2 (fun i j=> x i*x j))≤(∑i,(p i)^2)+
    Q*((1/36)*edges 3 (fun i j=>(p i+p j)*x i*x j)+(1/2)*edges 2 (fun i j=> t (p i+p j)*x i*x j))
  linarith only [src,conv 2,conv 3,pay]
end ToroidalFullTriple
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalTripleJoint ToroidalMeanBox
variable {n:ℕ} [NeZero n]
private theorem square_root_order {u z:ℝ} (zn:0 ≤ z) (le:u^2 ≤ z^2) : u ≤ z := by
  by_contra! gt
  have e:=mul_self_lt_mul_self zn gt
  nlinarith only [e,le]
theorem five_bound (dv:5∣n) (x:Fin n→ℝ) (h:Fin n) (R:ℝ)
    (rest:(∑i∈univ.erase h,(x i)^2) ≤ R) : fiveLoss x ≤ L5 (x h) R := by
  classical
  let U:=N 5 h
  let E (i j:Fin n):=(x i-x j)^2
  have uc:U.card=4 := (neighbors_card 5 (by decide) dv h).trans (by decide)
  have sub:U⊆univ.erase h:=fun i hi=> (mem_filter.mp hi).1
  have part:(∑i∈U,(x i)^2) ≤ R := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _=> sq_nonneg _)).trans rest
  have Rn:0 ≤ R:=(sum_nonneg (s:=U) (fun i _=> sq_nonneg (x i))).trans part
  have cs:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=x)
  have cs2:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun j=> x h-x j)
  rw [uc] at cs cs2
  have far : (∑j∈U,x j) ≤ 2*Real.sqrt R := by
    apply square_root_order (by positivity)
    norm_num at cs
    nlinarith only [cs,part,Real.sq_sqrt Rn]
  have ds : (∑j∈U,(x h-x j))=4*x h-∑j∈U,x j := by
    rw [sum_sub_distrib,sum_const,uc,nsmul_eq_mul];norm_num
  rw [ds] at cs2
  have en:0≤∑j∈U,E h j:=sum_nonneg (fun j _=> sq_nonneg _)
  have dist : 4*x h-(∑j∈U,x j) ≤ 2*Real.sqrt (∑j∈U,E h j) := by
    apply square_root_order (by positivity)
    change (4*x h-∑j∈U,x j)^2≤((4:ℕ):ℝ)*∑j∈U,E h j at cs2
    norm_num at cs2
    nlinarith only [cs2,Real.sq_sqrt en]
  have low : (max 0 (2*x h-Real.sqrt R))^2 ≤ ∑j∈U,E h j := by
    have bound : max 0 (2*x h-Real.sqrt R) ≤ Real.sqrt (∑j∈U,E h j) :=
      max_le (Real.sqrt_nonneg _) (by linarith only [dist,far])
    exact (pow_le_pow_left₀ (le_max_left ..) bound 2).trans_eq (Real.sq_sqrt en)
  let mark (i j:Fin n):=if i=h then E i j else 0
  have mx : edges 5 mark=∑j∈U,E h j := by
    unfold edges;rw [sum_eq_single h]
    · simp [mark,U]
    · intro i _ ne;simp [mark,ne]
    · simp
  have pair:=edges_le 5 (f:=fun i j=> mark i j+mark j i) (g:=E) (by
    intro i j hj;have ne: j≠i := (memN 5 i j).mp hj |>.1
    by_cases hi:i=h <;> by_cases hnow:j=h
    · exact False.elim (ne (hnow.trans hi.symm))
    · simp [mark,hi,hnow]
    · simp only [mark,if_neg hi,if_pos hnow,zero_add,E];nlinarith only
    · simp only [mark,if_neg hi,if_neg hnow,zero_add,E];exact sq_nonneg _)
  rw [edges_add,edges_swap 5 mark,mx] at pair
  have total := (univ:Finset (Fin n)).sum_erase_add (fun i=>(x i)^2) (mem_univ h)
  change (2/21)*(∑i,(x i)^2)-edges 5 E/84 ≤ (2/21)*((x h)^2+R)-
    (max 0 (2*x h-Real.sqrt R))^2/42
  linarith only [rest,total,pair,low]
end ToroidalUniversalPairs
namespace ToroidalMeanBox
inductive SlopeTree where
  | zero | leaf | split (left right : SlopeTree)
  deriving Repr
structure BoxWitness where
  b : ℕ
  r : ℕ
  r2 : ℕ
  ha : ℕ
  hb : ℕ
  slopeA : SlopeTree
  slopeB : SlopeTree
  deriving Repr
inductive BoxTree where
  | empty | leaf (w : BoxWitness)
  | a (mid : ℕ) (left right : BoxTree)
  | s (mid : ℕ) (left right : BoxTree)
  deriving Repr
section Formulas
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def val (i : ℕ) : K := (i:K)/1000000
def poly (a h y : K) : K :=
  h*a^2*(1-y)^2-(a+(1-a)*y-3/7)*(a-y)^2
def dp (a h y : K) : K :=
  -2*h*a^2*(1-y)-(1-a)*(a-y)^2+2*(a+(1-a)*y-3/7)*(a-y)
def Bernstein (a h l u : K) : Prop :=
  0 ≤ poly a h l ∧ 0 ≤ 3*poly a h l+(u-l)*dp a h l ∧
  0 ≤ 3*poly a h u-(u-l)*dp a h u ∧ 0 ≤ poly a h u
def exp7 (z : K) : K :=
  1+z+z^2/2+z^3/6+z^4/24+z^5/120+z^6/720+z^7/5040
def xBound (a : K) := a/(1-a)
def restLo (au sl : K) := max 0 (sl-au^2)
def restHi (al su : K) := max 0 (su-al^2)
def rBound (al su b : K) := restHi al su/(1-b)^2
def qBound (al au sl : K) := (1-al)/exp7 (1-al+restLo au sl/2)
def cBound (al au sl : K) := max (sl^2) (al^3+(restLo au sl)^2/(1-al))
def tBound (z : K) := max 0 (5*z/9-1/3)
def lossBound (al au su b r r2 ha hb : K) :=
  let x := xBound au
  let R := rBound al su b
  let V := x^2+R
  let Lfive := 2*V/21-(max 0 (2*xBound al-r))^2/42
  let Lslope := ha*x^2+hb*R
  let Lthree := min (au*V/9) ((2*b*R+(au+b)*x*r2)/18)
  let Ltwo := min (tBound (2*au)*V/2) (tBound (2*b)*R/2+tBound (au+b)*x*min r (xBound b))
  Lfive+Lslope+Lthree+Ltwo
def AdmissibleBox (al au sl su b r r2 ha hb : K) : Prop :=
  0 ≤ al ∧ al ≤ au ∧ au < 1 ∧ 0 ≤ sl ∧ sl ≤ su ∧
  0 ≤ b ∧ b ≤ au ∧ (au ≤ b ∨ restHi al su ≤ b^2) ∧
  0 ≤ r ∧ rBound al su b ≤ r^2 ∧ 0 ≤ r2 ∧ 2*rBound al su b ≤ r2^2 ∧
  0 ≤ ha ∧ 0 ≤ hb ∧
  1/200 ≤ (1-max au (1/2))*sl/4+(1-3*su+2*cBound al au sl)/120-
    3*qBound al au sl*lossBound al au su b r r2 ha hb/4
end Formulas
def slopeOK (a h l u : ℚ) : SlopeTree → Bool
  | .zero => decide (a+(1-a)*u ≤ 3/7)
  | .leaf => decide (0 ≤ poly a h l ∧ 0 ≤ 3*poly a h l+(u-l)*dp a h l ∧
      0 ≤ 3*poly a h u-(u-l)*dp a h u ∧ 0 ≤ poly a h u)
  | .split first last =>
      slopeOK a h l ((l+u)/2) first && slopeOK a h ((l+u)/2) u last
instance (al au sl su b r r2 ha hb : ℚ) : Decidable (AdmissibleBox al au sl su b r r2 ha hb) := by
  unfold AdmissibleBox
  infer_instance
def boxOK (al au sl su : ℕ) : BoxTree → Bool
  | .empty => decide ((val su:ℚ)<(val al)^2)
  | .leaf w => decide (AdmissibleBox (val al:ℚ) (val au) (val sl) (val su)
      (val w.b) (val w.r) (val w.r2) (val w.ha) (val w.hb)) &&
      slopeOK (val au) (val w.ha) 0 (val w.b) w.slopeA &&
      slopeOK (val w.b) (val w.hb) 0 (val w.b) w.slopeB
  | .a mid first last =>
      boxOK al mid sl su first && boxOK mid au sl su last
  | .s mid first last =>
      boxOK al au sl mid first && boxOK al au mid su last
end ToroidalMeanBox
namespace ToroidalMeanBox
private theorem bernstein_nonneg {a h l u y:ℝ} (cert : Bernstein a h l u)
    (ly : l ≤ y) (yu : y ≤ u) : 0 ≤ poly a h y := by
  obtain ⟨p₀,p₁,p₂,p₃⟩:=cert
  rcases (ly.trans yu).eq_or_lt with eq|lt
  · have hy:l=y:=le_antisymm ly (yu.trans eq.ge)
    simpa only [←hy] using p₀
  have lx := sub_nonneg.mpr ly
  have ux := sub_nonneg.mpr yu
  have one := mul_nonneg p₀ (pow_nonneg ux 3)
  have two := mul_nonneg (mul_nonneg p₁ (sq_nonneg (u-y))) lx
  have three := mul_nonneg (mul_nonneg p₂ ux) (sq_nonneg (y-l))
  have four := mul_nonneg p₃ (pow_nonneg lx 3)
  have identity : (u-l)^3*poly a h y =
      poly a h l*(u-y)^3+(3*poly a h l+(u-l)*dp a h l)*(u-y)^2*(y-l)+
      (3*poly a h u-(u-l)*dp a h u)*(u-y)*(y-l)^2+poly a h u*(y-l)^3 := by
    unfold poly dp
    ring
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr lt) 3)
  rw [identity]
  linarith only [one,two,three,four]
private theorem slope_of_poly {a h y:ℝ} (ap : 0 < a) (yt : y<1) (hn:0 ≤ h)
    (polyNonneg : 0 ≤ poly a h y) : slope a y ≤ h := by
  unfold slope
  rcases le_total (a+(1-a)*y-3/7) 0 with neg|pos
  · simp only [max_eq_left neg,zero_mul];exact hn
  rw [max_eq_right pos,div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos (mul_pos ap (sub_pos.mpr yt)) 2)]
  unfold poly at polyNonneg
  linarith only [polyNonneg,show h*(a*(1-y))^2=h*a^2*(1-y)^2 by ring]
private theorem slope_up {a A y:ℝ} (yn:0 ≤ y) (ya:y ≤ a) (aA:a ≤ A) (At:A<1) :
    slope a y ≤ slope A y := by
  have an := yn.trans ya
  rcases an.eq_or_lt with eq|ap
  · rw [←eq];simp only [slope,zero_mul,div_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact mul_nonneg (le_max_left ..) (sq_nonneg _)
  have Ap := ap.trans_le aA
  have yp := sub_pos.mpr ((ya.trans aA).trans_lt At)
  have qa := div_nonneg (sub_nonneg.mpr ya) (mul_nonneg an yp.le)
  have er : a+(1-a)*y-3/7 ≤ A+(1-A)*y-3/7 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr aA) yp.le]
  have ra : (a-y)/(a*(1-y)) ≤ (A-y)/(A*(1-y)) := by
    apply (div_le_div_iff₀ (mul_pos ap yp) (mul_pos Ap yp)).mpr
    nlinarith only [mul_nonneg (mul_nonneg yn (sub_nonneg.mpr aA)) yp.le]
  exact mul_le_mul (max_le_max_left 0 er) (pow_le_pow_left₀ qa ra 2)
    (sq_nonneg _) (le_max_left ..)
private theorem cast_bernstein (a h l u : ℚ) (v:Bernstein a h l u) :
    Bernstein (a:ℝ) (h:ℝ) (l:ℝ) (u:ℝ) := by
  have cp (y:ℚ) : ((poly a h y:ℚ):ℝ)=poly (a:ℝ) h y := by unfold poly;push_cast;ring
  have cd (y:ℚ) : ((dp a h y:ℚ):ℝ)=dp (a:ℝ) h y := by unfold dp;push_cast;ring
  unfold Bernstein at v ⊢
  rw [←cp,←cp,←cd,←cd]
  exact_mod_cast v
theorem slopeOK_sound (tr : SlopeTree) (A h l u : ℚ) (ok : slopeOK A h l u tr=true)
    (hn:0 ≤ h) (At:A<1) (y:ℝ) (yn:0 ≤ y) (yA:y ≤ (A:ℝ)) (ly:(l:ℝ) ≤ y) (yu:y ≤ (u:ℝ)) :
    slope (A:ℝ) y ≤ (h:ℝ) := by
  have hr : (0:ℝ) ≤ h := by exact_mod_cast hn
  have At' : (A:ℝ)<1 := by exact_mod_cast At
  induction tr generalizing l u with
  | zero =>
    have c := of_decide_eq_true ok
    change A+(1-A)*u ≤ 3/7 at c
    have cr₀ : ((A+(1-A)*u:ℚ):ℝ) ≤ ((3/7:ℚ):ℝ):=by exact_mod_cast c
    have cr : (A:ℝ)+(1-(A:ℝ))*(u:ℝ) ≤ 3/7:= by push_cast at cr₀;exact cr₀
    have e : (A:ℝ)+(1-(A:ℝ))*y-3/7 ≤ 0 := by
      linarith only [cr,mul_le_mul_of_nonneg_left yu (sub_nonneg.mpr At'.le)]
    simp only [slope,max_eq_left e,zero_mul]
    exact hr
  | leaf =>
    have raw := of_decide_eq_true ok
    have c := cast_bernstein A h l u raw
    rcases (yn.trans yA).eq_or_lt with eq|pos
    · rw [←eq];simpa [slope] using hr
    exact slope_of_poly pos (yA.trans_lt At') hr (bernstein_nonneg c ly yu)
  | split left right ihl ihr =>
    have both : slopeOK A h l ((l+u)/2) left=true ∧ slopeOK A h ((l+u)/2) u right=true := by
      simpa only [slopeOK,Bool.and_eq_true] using ok
    rcases le_total y ((((l+u)/2:ℚ):ℝ)) with lo|hi
    · exact ihl l _ both.1 ly lo
    · exact ihr _ u both.2 hi yu
theorem H_box {a b : ℝ} (A B h : ℚ) (tr : SlopeTree) (ok : slopeOK A h 0 B tr=true)
    (hn:0 ≤ h) (At:A<1) (bn:0 ≤ b) (ba:b ≤ a) (cap:a ≤ (A:ℝ)) (top:b ≤ (B:ℝ)) :
    H a b ≤ (h:ℝ) := by
  apply csSup_le
  · exact ⟨_,⟨0,⟨le_rfl,bn⟩,rfl⟩⟩
  · rintro z ⟨y,hy,rfl⟩
    have yt:=hy.2.trans ba
    exact (slope_up hy.1 yt cap (by exact_mod_cast At)).trans
      (slopeOK_sound tr A h 0 B ok hn At y hy.1 (yt.trans cap) (by simpa using hy.1) (hy.2.trans top))
private theorem H_bdd {a b:ℝ} (ba:b ≤ a) (atop:a<1) :
    BddAbove (slope a '' Set.Icc 0 b) := by
  refine ⟨2,?_⟩
  rintro _ ⟨y,⟨yn,yb⟩,rfl⟩
  have ya := yb.trans ba
  have an := yn.trans ya
  rcases an.eq_or_lt with eq|ap
  · rw [←eq];norm_num [slope]
  have yt := ya.trans_lt atop
  have denom := mul_pos ap (sub_pos.mpr yt)
  have qn := div_nonneg (sub_nonneg.mpr ya) denom.le
  have qt : (a-y)/(a*(1-y)) ≤ 1 := by
    apply (div_le_one denom).mpr
    nlinarith only [mul_nonneg yn (sub_nonneg.mpr atop.le)]
  have maxBound : max 0 (a+(1-a)*y-3/7) ≤ 2 := by
    apply max_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left yt.le (sub_nonneg.mpr atop.le)]
  calc
    slope a y ≤ 2*1^2 := mul_le_mul maxBound (pow_le_pow_left₀ qn qt 2) (sq_nonneg _) (by norm_num)
    _ = 2 := by norm_num
theorem slope_le_H {a b z y:ℝ} (hy:0 ≤ y) (yz:y ≤ z) (za:z ≤ a) (atop:a<1) (yb:y ≤ b) (ba:b ≤ a) :
    slope z y ≤ H a b :=
  (slope_up hy yz za atop).trans (le_csSup (H_bdd ba atop) ⟨y,⟨hy,yb⟩,rfl⟩)
theorem H_nonneg {a b:ℝ} (hb:0 ≤ b) (ba:b ≤ a) (atop:a<1) : 0 ≤ H a b :=
  (mul_nonneg (le_max_left ..) (sq_nonneg _) : 0 ≤ slope a 0).trans
    (slope_le_H le_rfl (hb.trans ba) le_rfl atop hb ba)
end ToroidalMeanBox
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalTripleJoint ToroidalMeanBox
variable {n:ℕ} [NeZero n]
private theorem local_slope {a y:ℝ} (yn:0 ≤ y) (ya:y ≤ a) (lt:a<1) :
    (odds a-odds y)^2*(a+y-a*y-3/7) ≤ ToroidalMeanBox.slope a y*(odds a)^2 := by
  rcases (yn.trans ya).eq_or_lt with eq|ap
  · have ey:y=0:=by linarith
    simp [←eq,ey,odds,ToroidalMeanBox.slope]
  have yt:y<1:=ya.trans_lt lt
  have exact_ratio : (odds a-odds y)^2=((a-y)/(a*(1-y)))^2*(odds a)^2 := by
    unfold odds;field_simp [ap.ne',ne_of_gt (sub_pos.mpr lt),ne_of_gt (sub_pos.mpr yt)];ring
  have up:=mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a+(1-a)*y-3/7))
    (sq_nonneg (odds a-odds y))
  rw [show a+(1-a)*y-3/7=a+y-a*y-3/7 by ring] at up
  apply up.trans_eq
  rw [exact_ratio];unfold ToroidalMeanBox.slope
  rw [show a+(1-a)*y-3/7=a+y-a*y-3/7 by ring];ring
private theorem slope_pay (dv:3∣n) (p K:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1)
    (kn:∀i,0 ≤ K i) (enough:∀i j,j∈N 3 i→p j ≤ p i→ToroidalMeanBox.slope (p i) (p j) ≤ K i) :
    slopeLoss p≤∑i,K i*(odds (p i))^2 := by
  let F (i:Fin n) := K i*(odds (p i))^2
  let g (i j:Fin n) := (odds (p i)-odds (p j))^2*(p i+p j-p i*p j-3/7)
  have fn (i:Fin n) : 0 ≤ F i:=mul_nonneg (kn i) (sq_nonneg _)
  have good (i j:Fin n) (hj:j∈N 3 i) (le:p j ≤ p i) : g i j ≤ F i :=
    (local_slope (hp j).1 le (hp i).2).trans
      (mul_le_mul_of_nonneg_right (enough i j hj le) (sq_nonneg _))
  have per : edges 3 g ≤ edges 3 (fun i j=> F i+F j) := by
    apply edges_le;intro i j hj
    rcases le_total (p j) (p i) with ij|ji
    · linarith only [good i j hj ij,fn j]
    · have e:g i j=g j i:=by simp only [g];ring
      rw [e];linarith only [good j i ((symmetric 3 i j).mp hj) ji,fn i]
  rw [edges_add,edges_swap 3 (fun i _=> F i),edges_left 3 (by decide) dv] at per
  change edges 3 g/4≤∑i,F i
  rw [show Nat.totient 3=2 by decide] at per
  norm_num at per;linarith only [per]
theorem slope_bound (dv:3∣n) (p:Fin n→ℝ) (h:Fin n) (a b R:ℝ)
    (hp:∀i,0 ≤ p i ∧ p i<1) (maxim:p h=a) (atop:a<1) (bn:0 ≤ b) (ba:b ≤ a)
    (other:∀i,i≠h→p i ≤ b) (rest:(∑i∈univ.erase h,(odds (p i))^2) ≤ R) :
    slopeLoss p ≤ Ls a b (odds a) R := by
  classical
  let K (i:Fin n):=if i=h then H a b else H b b
  have one:=H_nonneg bn ba atop
  have two:=H_nonneg bn le_rfl (ba.trans_lt atop)
  have nn (i:Fin n):0 ≤ K i:=by by_cases e:i=h <;> simp [K,e,one,two]
  have src:=slope_pay dv p K hp nn (by
    intro i j hj less
    by_cases e:i=h
    · subst i
      have ne:j≠h:=((memN 3 h j).mp hj).1
      simpa only [K,if_pos rfl,maxim] using
        (slope_le_H (hp j).1 less maxim.le atop (other j ne) ba)
    · have pi:=other i e
      simp only [K,if_neg e]
      exact slope_le_H (hp j).1 less pi (ba.trans_lt atop) (less.trans pi) le_rfl)
  have total: (∑i,K i*(odds (p i))^2)=H a b*(odds a)^2+H b b*(∑i∈univ.erase h,(odds (p i))^2) := by
    rw [←(univ:Finset (Fin n)).sum_erase_add (fun i=> K i*(odds (p i))^2) (mem_univ h)]
    have each (i:Fin n) (hi:i∈univ.erase h): K i*(odds (p i))^2=H b b*(odds (p i))^2 := by
      simp [K,(mem_erase.mp hi).1]
    rw [sum_congr rfl each,←mul_sum];simp only [K,if_pos rfl,maxim];ring
  rw [total] at src
  exact src.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left rest two))
theorem slope_small (dv:3∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1)
    (cap:∀i,p i ≤ 1/3) : slopeLoss p≤(2/63)*(∑i,(odds (p i))^2) := by
  have bound : H (1/3) (1/3) ≤ 2/63 := by
    have e:=H_box (a:=(1/3:ℝ)) (b:=(1/3:ℝ)) (1/3) (1/3) (2/63)
      (.split .leaf .leaf) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at e ⊢;exact e
  have b:=slope_pay dv p (fun _=>2/63) hp (fun _=> by norm_num) (by
    intro i j _ le
    exact (slope_le_H (hp j).1 le (cap i) (by norm_num) (cap j) le_rfl).trans bound)
  simpa only [←mul_sum] using b
end ToroidalUniversalPairs
namespace ToroidalUniversalPairs
open Finset ToroidalSignedPairs ToroidalMeanBox ToroidalConvexCost
variable {n:ℕ} [NeZero n]
noncomputable def pairSpend (p:Fin n→ℝ) : ℝ :=
  ∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*probability univ p S
theorem raw_budget (dv:105∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1)
    (A B:ℝ) (five:fiveLoss (fun i=> odds (p i)) ≤ A) (three:slopeLoss p ≤ B) :
    pairSpend p ≤ paidRows p + probability univ p ∅*
      (A+B-(1/6)*edges 2 (fun i j=> odds (p i)*odds (p j))) := by
  let x (i:Fin n):=odds (p i)
  let Q:=probability univ p ∅
  have nn:0 ≤ Q:=nonneg _ _ (fun i=>⟨(hp i).1,(hp i).2.le⟩) _
  have form:=slope_form dv p (fun i=>(hp i).2)
  have less : signedForm x ≤ rowOdds p+A+B := by linarith only [form,five,three]
  have fin := mul_le_mul_of_nonneg_left
    (sub_le_sub_right less ((1/6)*edges 2 (fun i j=> x i*x j))) nn
  rw [pairSpend,expectation p (fun i=>(hp i).2),prod_scan 2 (by decide)]
  have paid:=paid_eq p (fun i=>(hp i).2)
  change Q*rowOdds p=paidRows p at paid
  rw [←paid]
  change Q*(signedForm x-(1/6)*edges 2 (fun i j=> x i*x j))≤
      Q*rowOdds p+Q*(A+B-(1/6)*edges 2 (fun i j=> x i*x j))
  linarith only [fin,show Q*(rowOdds p+A+B-(1/6)*edges 2 (fun i j=> x i*x j))=
    Q*rowOdds p+Q*(A+B-(1/6)*edges 2 (fun i j=> x i*x j)) by ring]
theorem maximum_budget (dvd:105∣n) (p:Fin n→ℝ) (h:Fin n) (a b R:ℝ)
    (hp:∀i,0 ≤ p i ∧ p i<1) (maxim:p h=a) (atop:a<1) (bn:0 ≤ b) (ba:b ≤ a)
    (other:∀i,i≠h→p i ≤ b) (rest:(∑i∈univ.erase h,(odds (p i))^2) ≤ R) :
    pairSpend p ≤ paidRows p + probability univ p ∅*
      (L5 (odds a) R+Ls a b (odds a) R-(1/6)*edges 2 (fun i j=> odds (p i)*odds (p j))) := by
  apply raw_budget dvd p hp
  · simpa only [maxim] using five_bound (dvd_trans (by decide : 5∣105) dvd)
      (fun i=> odds (p i)) h R rest
  · exact slope_bound (dvd_trans (by decide : 3∣105) dvd) p h a b R hp maxim atop bn ba other rest
theorem small_budget (dvd:105∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1) (cap:∀i,p i ≤ 1/3) :
    pairSpend p ≤ paidRows p + probability univ p ∅*
      ((2/21)*(∑i,(odds (p i))^2)+(2/63)*(∑i,(odds (p i))^2)
          -(1/6)*edges 2 (fun i j=> odds (p i)*odds (p j))) := by
  apply raw_budget dvd p hp
  · unfold fiveLoss
    have nn:0 ≤ edges 5 (fun i j=>(odds (p i)-odds (p j))^2) :=
      sum_nonneg (fun i _=> sum_nonneg (fun j _=> sq_nonneg _))
    linarith only [nn]
  · exact slope_small (dvd_trans (by decide : 3∣105) dvd) p hp cap
end ToroidalUniversalPairs
namespace ToroidalFullTriple
open Finset ToroidalUniversalPairs ToroidalSignedPairs ToroidalMeanBox ToroidalConvexCost
variable {n:ℕ} [NeZero n]
noncomputable def tripleSpend (p:Fin n→ℝ) :=
  ∑S∈ToroidalCyclicDegree.triples n,w S*probability univ p S
private theorem combine (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1) (A B C:ℝ)
    (pair:pairSpend p ≤ paidRows p+probability univ p ∅*(A-(1/6)*edges 2 (fun i j=> odds (p i)*odds (p j))))
    (thr:edge3 p (fun i=> odds (p i)) ≤ B) (two:edge2 p (fun i=> odds (p i)) ≤ C) :
    pairSpend p+tripleSpend p≤(∑i,(p i)^2)+probability univ p ∅*(A+B+C) := by
  let x:=fun i=> odds (p i)
  let Q:=probability univ p ∅
  let W:=edges 2 (fun i j=> x i*x j)
  have nn:0 ≤ Q:=nonneg _ _ (fun i=>⟨(hp i).1,(hp i).2.le⟩) _
  have rep:=rebate p hp
  change paidRows p+tripleSpend p-Q*((1/6)*W)≤(∑i,(p i)^2)+Q*(edge3 p x+edge2 p x) at rep
  change pairSpend p ≤ paidRows p+Q*(A-(1/6)*W) at pair
  have pay:=mul_le_mul_of_nonneg_left (add_le_add thr two) nn
  change Q*(edge3 p x+edge2 p x) ≤ Q*(B+C) at pay
  change pairSpend p+tripleSpend p≤(∑i,(p i)^2)+Q*(A+B+C)
  linarith only [pair,rep,pay]
theorem combined (dvd:105∣n) (p:Fin n→ℝ) (h:Fin n) (hp:∀i,0 ≤ p i ∧ p i<1) (top:∀i,p i ≤ p h) :
    let a:=p h
    let S:=∑i,(p i)^2
    let b:=min a (Real.sqrt (S-a^2))
    let R:=(S-a^2)/(1-b)^2
    let x:=odds a
    pairSpend p+tripleSpend p ≤ S+probability univ p ∅*(L5 x R+Ls a b x R+L3 a b x R+L2 a b x R) := by
  dsimp only
  let a:=p h
  let S:=∑i,(p i)^2
  let b:=min a (Real.sqrt (S-a^2))
  let R:=(S-a^2)/(1-b)^2
  obtain ⟨bn,ba,off,od,rest⟩:=top_data p h hp top
  have one:=maximum_budget dvd p h a b R hp rfl (hp h).2 bn ba off rest
  have res:=edge_bounds p (fun i=> odds (p i)) h a b R rfl top off
    (fun i=> div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le) od bn (hp h).1 (ba.trans_lt (hp h).2) rest
  exact combine p hp _ _ _ one res.1 res.2
theorem combined_small (dvd:105∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1) (cap:∀i,p i ≤ 1/3) :
    pairSpend p+tripleSpend p≤(∑i,(p i)^2)+
      probability univ p ∅*((23/126)*(∑i,(odds (p i))^2)) := by
  let x:=fun i=> odds (p i)
  have one:=small_budget dvd p hp cap
  have res:=edge_small p x (fun i=> div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le) cap
  have bound:=combine p hp _ _ _ one res.1 res.2
  apply bound.trans_eq
  change _=(∑i,(p i)^2)+probability univ p ∅*((23/126)*(∑i,x i^2))
  dsimp only [x];ring
end ToroidalFullTriple
namespace ToroidalMeanBox
theorem xBound_mono {a A:ℝ} (an:0 ≤ a) (lt:a ≤ A) (top:A<1) :
    xBound a ≤ xBound A := by
  unfold xBound
  apply (div_le_div_iff₀ (sub_pos.mpr (lt.trans_lt top)) (sub_pos.mpr top)).mpr
  linarith only [lt,show a*(1-A)-A*(1-a)=a-A by ring]
private theorem t_mono {a b:ℝ} (ab:a ≤ b) : tBound a ≤ tBound b :=
  max_le_max_left _ (by linarith only [ab])
theorem cost_nonneg {a b x R : ℝ} (an:0 ≤ a) (bn:0 ≤ b) (ba:b ≤ a) (atop:a<1)
    (xn:0 ≤ x) (Rn:0 ≤ R) : 0 ≤ L5 x R+Ls a b x R+L3 a b x R+L2 a b x R := by
  have cut : max 0 (2*x-Real.sqrt R) ≤ 2*x :=
    max_le (by positivity) (sub_le_self _ (Real.sqrt_nonneg _))
  have cutSq := pow_le_pow_left₀ (le_max_left ..) cut 2
  have h5 : 0 ≤ L5 x R := by unfold L5;nlinarith only [cutSq,Rn]
  have hS : 0 ≤ Ls a b x R := add_nonneg
    (mul_nonneg (H_nonneg bn ba atop) (sq_nonneg _)) (mul_nonneg (H_nonneg bn le_rfl (ba.trans_lt atop)) Rn)
  have h3 : 0 ≤ L3 a b x R := by unfold L3;apply le_min <;> positivity
  have h2 : 0 ≤ L2 a b x R := by
    unfold L2 t
    have bt:=sub_pos.mpr (ba.trans_lt atop)
    have rm : 0 ≤ min (Real.sqrt R) (b/(1-b)) := le_min (Real.sqrt_nonneg _) (div_nonneg bn bt.le)
    apply le_min <;> positivity
  linarith only [h5,hS,h3,h2]
theorem cost_le {al au su bU r r2 ha hb a b x R : ℝ}
    (aln:0 ≤ al) (alow:al ≤ a) (aup:a ≤ au) (atop:au<1)
    (bn:0 ≤ b) (ba:b ≤ a) (bcap:b ≤ bU) (btop:bU<1)
    (xlo:xBound al ≤ x) (xhi:x ≤ xBound au) (xn:0 ≤ x)
    (Rn:0 ≤ R) (Rhi:R ≤ rBound al su bU)
    (sr:Real.sqrt R ≤ r) (sr2:Real.sqrt (2*R) ≤ r2)
    (hA:H a b ≤ ha) (hB:H b b ≤ hb) :
    L5 x R+Ls a b x R+L3 a b x R+L2 a b x R ≤ lossBound al au su bU r r2 ha hb := by
  let X := xBound au
  let U := rBound al su bU
  have an:=aln.trans alow
  have un : 0 ≤ U := Rn.trans Rhi
  have Xn : 0 ≤ X := xn.trans xhi
  have sq : x^2 ≤ X^2 := pow_le_pow_left₀ xn xhi 2
  have V := add_le_add sq Rhi
  have vn : 0 ≤ x^2+R := add_nonneg (sq_nonneg _) Rn
  have HA:=H_nonneg bn ba (aup.trans_lt atop)
  have HB:=H_nonneg bn le_rfl (ba.trans_lt (aup.trans_lt atop))
  have lossS := add_le_add (mul_le_mul hA sq (sq_nonneg _) (HA.trans hA))
    (mul_le_mul hB Rhi Rn (HB.trans hB))
  have cut : max 0 (2*xBound al-r) ≤ max 0 (2*x-Real.sqrt R) :=
    max_le_max_left _ (by linarith only [xlo,sr])
  have cutSq:=pow_le_pow_left₀ (le_max_left ..) cut 2
  have loss5 : L5 x R ≤ 2*(X^2+U)/21-(max 0 (2*xBound al-r))^2/42 := by
    unfold L5
    linarith only [V,cutSq]
  have bu:=bn.trans bcap
  have aun:=an.trans aup
  have ru:=(Real.sqrt_nonneg _).trans sr
  have loss3 : L3 a b x R ≤ min (au*(X^2+U)/9) ((2*bU*U+(au+bU)*X*r2)/18) := by
    unfold L3
    apply min_le_min
    · exact div_le_div_of_nonneg_right (mul_le_mul aup V vn aun) (by norm_num)
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · exact mul_le_mul (by linarith only [bcap] : 2*b ≤ 2*bU) Rhi Rn (by positivity)
      · apply mul_le_mul _ sr2 (Real.sqrt_nonneg _) (by positivity)
        exact mul_le_mul (add_le_add aup bcap) xhi xn (add_nonneg aun bu)
  have tt (a A:ℝ) (e:a ≤ A) : t a ≤ tBound A:=t_mono e
  have loss2 : L2 a b x R ≤ min (tBound (2*au)*(X^2+U)/2)
      (tBound (2*bU)*U/2+tBound (au+bU)*X*min r (xBound bU)) := by
    unfold L2
    apply min_le_min
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul (tt _ _ (by linarith only [aup])) V vn (le_max_left ..)
    · apply add_le_add
      · apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (tt _ _ (by linarith only [bcap])) Rhi Rn (le_max_left ..)
      · have lower : 0 ≤ min (Real.sqrt R) (b/(1-b)) :=
          le_min (Real.sqrt_nonneg _) (div_nonneg bn (by linarith only [bcap,btop]))
        have mono:=min_le_min sr (xBound_mono bn bcap btop)
        apply mul_le_mul _ mono lower (mul_nonneg (le_max_left ..) Xn)
        exact mul_le_mul (tt _ _ (add_le_add aup bcap)) xhi xn (le_max_left ..)
  exact add_le_add (add_le_add (add_le_add loss5 lossS) loss3) loss2
end ToroidalMeanBox
namespace ToroidalMeanBox
private theorem exp7_le {z:ℝ} (zn:0 ≤ z) : exp7 z ≤ Real.exp z := by
  have h:=Real.sum_le_exp_of_nonneg zn 8
  convert h using 1
  norm_num [exp7, Finset.sum_range_succ,Nat.factorial]
  <;> ring
theorem qBound_pos {al au sl:ℝ} (high:al<1) : 0 < qBound al au sl := by
  have az := sub_pos.mpr high
  have rn : 0 ≤ restLo au sl := le_max_left ..
  have z : 0 ≤ 1-al+restLo au sl/2 := by linarith
  unfold qBound exp7
  positivity
private theorem times_exp {v w:ℝ} (vn:0 ≤ v) (vw:v ≤ w) (wt:w ≤ 1) :
    v*Real.exp (-v) ≤ w*Real.exp (-w) := by
  have wn:=vn.trans vw
  have le₀ : v ≤ w*(v-w+1) := by nlinarith only [mul_nonneg (sub_nonneg.mpr vw) (sub_nonneg.mpr wt)]
  have le₁ := le₀.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v-w)) wn)
  have h:=mul_le_mul_of_nonneg_right le₁ (Real.exp_pos (-v)).le
  rwa [mul_assoc,←Real.exp_add,show v-w+-v=-w by ring] at h
theorem q_le {al au sl a S:ℝ} (aln:0 ≤ al) (alow:al ≤ a) (aup:a ≤ au) (atop:au<1)
    (slow:sl ≤ S) (sqlo:a^2 ≤ S) :
    (1-a)*Real.exp (a-1-(S-a^2)/2) ≤ qBound al au sl := by
  have rates := times_exp (sub_nonneg.mpr (aup.trans_lt atop).le)
    (sub_le_sub_left alow 1) (by linarith only [aln] : 1-al ≤ 1)
  have rest : restLo au sl ≤ S-a^2 := by
    unfold restLo
    exact max_le (sub_nonneg.mpr sqlo) (sub_le_sub slow (pow_le_pow_left₀ (aln.trans alow) aup 2))
  have expRest := Real.exp_le_exp.mpr (show -(S-a^2)/2 ≤ -(restLo au sl)/2 by linarith only [rest])
  have combined := mul_le_mul rates expRest (Real.exp_pos _).le
      (mul_nonneg (sub_nonneg.mpr (alow.trans (aup.trans_lt atop).le)) (Real.exp_pos _).le)
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add] at combined
  let z:=1-al+restLo au sl/2
  have rn : 0 ≤ restLo au sl := le_max_left ..
  have leftPos := sub_pos.mpr (alow.trans_lt (aup.trans_lt atop))
  have zn:0 ≤ z := by dsimp only [z];linarith only [rn,leftPos]
  have pol:0 < exp7 z := by unfold exp7;positivity
  change _ ≤ (1-al)/exp7 z
  calc
    _ ≤ (1-al)*Real.exp (-z) := by
      rw [show a-1-(S-a^2)/2= -(1-a)+ -(S-a^2)/2 by ring,
        show -z= -(1-al)+ -(restLo au sl)/2 by dsimp only [z]; ring]
      exact combined
    _ = (1-al)/Real.exp z := by rw [Real.exp_neg,div_eq_mul_inv]
    _ ≤ (1-al)/exp7 z := by
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr (alow.trans (aup.trans_lt atop).le)) pol
      exact exp7_le zn
end ToroidalMeanBox
namespace ToroidalMeanBox
theorem castBox (al au sl su b r r2 ha hb : ℚ) (ok:AdmissibleBox al au sl su b r r2 ha hb) :
    AdmissibleBox (al:ℝ) (au:ℝ) (sl:ℝ) (su:ℝ) (b:ℝ) (r:ℝ) (r2:ℝ) (ha:ℝ) (hb:ℝ) := by
  obtain ⟨An,AB,At,Sn,ST,bn,bA,bBound,rn,rB,r2n,r2B,hAn,hBn,final⟩:=ok
  refine ⟨by exact_mod_cast An,by exact_mod_cast AB,by exact_mod_cast At,
    by exact_mod_cast Sn,by exact_mod_cast ST,by exact_mod_cast bn,by exact_mod_cast bA,?_,
    by exact_mod_cast rn,?_,by exact_mod_cast r2n,?_,by exact_mod_cast hAn,by exact_mod_cast hBn,?_⟩
  · rcases bBound with yes|yes
    · left;exact_mod_cast yes
    · right
      have v:=Rat.cast_le (K:=ℝ) |>.mpr yes
      unfold restHi at v ⊢
      push_cast [Rat.cast_max] at v
      exact v
  · have v:=Rat.cast_le (K:=ℝ) |>.mpr rB
    unfold rBound restHi at v ⊢
    push_cast [Rat.cast_max] at v
    exact v
  · have v:=Rat.cast_le (K:=ℝ) |>.mpr r2B
    unfold rBound restHi at v ⊢
    push_cast [Rat.cast_max] at v
    exact v
  · have v:=Rat.cast_le (K:=ℝ) |>.mpr final
    unfold lossBound qBound cBound exp7 rBound restHi restLo xBound tBound at v ⊢
    push_cast [Rat.cast_max,Rat.cast_min] at v
    exact v
theorem realLeaf (al au sl su bU r r2 ha hb a S : ℝ)
    (ok:AdmissibleBox al au sl su bU r r2 ha hb)
    (alow:al ≤ a) (aup:a ≤ au) (slow:sl ≤ S) (sup:S ≤ su) (actual:a^2 ≤ S)
    (slopeA : ∀ b, 0 ≤ b → b ≤ a → b ≤ bU → H a b ≤ ha)
    (slopeB : ∀ b, 0 ≤ b → b ≤ bU → H b b ≤ hb) : 1/200 ≤ gain a S := by
  obtain ⟨aln,ord,atop,sln,_,bUn,bUu,bChoice,rn,rcap,r2n,r2cap,_,_,num⟩:=ok
  have an:=aln.trans alow
  have at':=aup.trans_lt atop
  have bUt:=bUu.trans_lt atop
  let b:=min a (Real.sqrt (S-a^2))
  let x:=xBound a
  let R:=(S-a^2)/(1-b)^2
  have bn : 0 ≤ b := le_min an (Real.sqrt_nonneg _)
  have ba : b ≤ a := min_le_left ..
  have btop := ba.trans_lt at'
  have sqA := pow_le_pow_left₀ aln alow 2
  have sqB := pow_le_pow_left₀ an aup 2
  have rest : S-a^2 ≤ restHi al su := (sub_le_sub sup sqA).trans (le_max_right ..)
  have restn := sub_nonneg.mpr actual
  have bc : b ≤ bU := by
    rcases bChoice with top|room
    · exact ba.trans (aup.trans top)
    · exact (min_le_right ..).trans (Real.sqrt_le_iff.mpr ⟨bUn,rest.trans room⟩)
  have denom := sub_pos.mpr bUt
  have denA := sub_pos.mpr at'
  have Rn : 0 ≤ R := div_nonneg restn (sq_nonneg _)
  have room : R ≤ rBound al su bU := by
    apply div_le_div₀ (restn.trans rest) rest (pow_pos denom 2)
    exact pow_le_pow_left₀ denom.le (sub_le_sub_left bc 1) 2
  have sr:=Real.sqrt_le_iff.mpr ⟨rn,room.trans rcap⟩
  have sr2:=Real.sqrt_le_iff.mpr ⟨r2n,(mul_le_mul_of_nonneg_left room (by norm_num : (0:ℝ) ≤ 2)).trans r2cap⟩
  have xn : 0 ≤ x := div_nonneg an denA.le
  have loss:=cost_le aln alow aup atop bn ba bc bUt (xBound_mono aln alow at')
    (xBound_mono an aup atop) xn Rn room sr sr2 (slopeA b bn ba bc) (slopeB b bn bc)
  have q:=q_le aln alow aup atop slow actual
  have qn:0 ≤ qBound al au sl := (qBound_pos (ord.trans_lt atop)).le
  have prod:=mul_le_mul q loss (cost_nonneg an bn ba at' xn Rn) qn
  have restlow:restLo au sl ≤ S-a^2:=max_le restn (sub_le_sub slow sqB)
  have rl:0 ≤ restLo au sl:=le_max_left ..
  have c:cBound al au sl ≤ max (S^2) (a^3+(S-a^2)^2/(1-a)) := by
    apply max_le_max (pow_le_pow_left₀ sln slow 2)
    apply add_le_add (pow_le_pow_left₀ aln alow 3)
    apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ rl restlow 2) denA
    exact sub_le_sub_left alow 1
  have nz:0 ≤ 1-max a (1/2) := sub_nonneg.mpr (max_le at'.le (by norm_num))
  have first:=mul_le_mul (sub_le_sub_left (max_le_max_right (1/2:ℝ) aup) 1) slow sln nz
  change 1/200 ≤ (1-max a (1/2))*S/4+(1-3*S+2*max (S^2) (a^3+(S-a^2)^2/(1-a)))/120-
    3*((1-a)*Real.exp (a-1-(S-a^2)/2))*(L5 x R+Ls a b x R+L3 a b x R+L2 a b x R)/4
  linarith only [num,first,c,prod,sup]
end ToroidalMeanBox
namespace ToroidalMeanBox
def certificate : BoxTree :=
(BoxTree.a 426666
(BoxTree.s 190555
(BoxTree.a 379999
(BoxTree.s 150832
(BoxTree.leaf ⟨199304,248914,352018,26573,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩)
(BoxTree.a 356666
(BoxTree.leaf ⟨281860,392487,555061,17372,1087,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.leaf ⟨251685,336337,475652,26573,14,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)))))⟩)))
(BoxTree.s 150832
(BoxTree.leaf ⟨80206,87201,123321,34765,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.a 403332
(BoxTree.leaf ⟨214840,273626,386966,37798,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩)
(BoxTree.leaf ⟨166971,200440,283465,50424,0,SlopeTree.leaf,SlopeTree.zero⟩))))
(BoxTree.a 379999
(BoxTree.s 230277
(BoxTree.a 356666
(BoxTree.s 210416
(BoxTree.leaf ⟨315129,460130,650722,17372,5703,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.a 344999
(BoxTree.leaf ⟨344999,527032,745335,13326,13326,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨333547,500481,707787,17372,10091,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)))
(BoxTree.s 210416
(BoxTree.leaf ⟨288455,405393,573312,26573,1662,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.a 368332
(BoxTree.leaf ⟨321041,472843,668701,21742,6980,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨307586,444223,628227,26573,4303,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩))))
(BoxTree.a 356666
(BoxTree.s 250138
(BoxTree.a 344999
(BoxTree.leaf ⟨344999,569259,805053,13326,13326,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨356666,562845,795983,17372,17372,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.a 344999
(BoxTree.leaf ⟨344999,608565,860641,13326,13326,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨356666,603974,854148,17372,17372,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)))
(BoxTree.s 250138
(BoxTree.a 368332
(BoxTree.s 240207
(BoxTree.leaf ⟨336151,506367,716111,21742,10786,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨350611,539910,763547,21742,15282,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.s 240207
(BoxTree.leaf ⟨323325,477815,675733,26573,7437,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨338335,511339,723142,26573,11359,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)))
(BoxTree.a 368332
(BoxTree.s 260069
(BoxTree.a 362499
(BoxTree.leaf ⟨362499,571763,808594,19403,19403,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨358698,559329,791010,21742,18098,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.a 362499
(BoxTree.leaf ⟨362499,592747,838270,19403,19403,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨368332,589367,833491,21742,21742,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)))
(BoxTree.s 260069
(BoxTree.a 374165
(BoxTree.leaf ⟨352706,544893,770595,24206,15964,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨346512,530250,749887,26573,13963,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.a 374165
(BoxTree.s 265034
(BoxTree.leaf ⟨359675,561708,794374,24206,18466,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨366514,578567,818217,24206,21145,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.s 265034
(BoxTree.leaf ⟨353603,547038,773628,26573,16311,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.a 377082
(BoxTree.leaf ⟨360557,563861,797420,25484,18838,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨357506,556435,786917,26573,17733,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)))))))))
(BoxTree.s 230277
(BoxTree.a 403332
(BoxTree.s 210416
(BoxTree.leaf ⟨256938,345784,489012,37798,55,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))))⟩)
(BoxTree.leaf ⟨293050,414528,586231,37798,2205,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩))
(BoxTree.s 210416
(BoxTree.leaf ⟨218495,279584,395391,50688,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩)
(BoxTree.leaf ⟨260002,351356,496893,50688,107,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))))⟩)))
(BoxTree.a 403332
(BoxTree.s 250138
(BoxTree.a 391665
(BoxTree.s 240207
(BoxTree.leaf ⟨309529,448287,633974,32085,4655,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨325176,481868,681464,32085,7910,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩))
(BoxTree.leaf ⟨311026,451434,638424,37798,4929,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩))
(BoxTree.a 391665
(BoxTree.s 260069
(BoxTree.a 385832
(BoxTree.leaf ⟨340103,515389,728869,29270,11947,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨333472,500312,707548,32085,9955,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)) SlopeTree.leaf))⟩))
(BoxTree.a 385832
(BoxTree.s 265034
(BoxTree.a 382915
(BoxTree.leaf ⟨347326,532159,752587,27907,14125,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨344109,524644,741959,29270,13169,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.a 382915
(BoxTree.leaf ⟨354403,548954,776338,27907,16485,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.s 267517
(BoxTree.leaf ⟨347699,533034,753824,29270,14287,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨351251,541429,765696,29270,15452,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))))
(BoxTree.s 265034
(BoxTree.leaf ⟨340835,517071,731249,32085,12096,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.a 388748
(BoxTree.s 267517
(BoxTree.leaf ⟨344458,525456,743106,30663,13169,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨348044,533846,754972,30663,14451,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))
(BoxTree.s 267517
(BoxTree.leaf ⟨341163,517827,732317,32085,12247,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨344783,526212,744177,32085,13326,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩))))))
(BoxTree.s 260069
(BoxTree.a 397498
(BoxTree.leaf ⟨326601,485005,685900,34766,8275,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨319477,469458,663913,37798,6539,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩))
(BoxTree.a 397498
(BoxTree.s 265034
(BoxTree.leaf ⟨334116,501763,709600,34766,10228,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.a 394581
(BoxTree.leaf ⟨341466,518525,733305,33536,12247,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨338092,510784,722358,34766,11359,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩)))
(BoxTree.s 265034
(BoxTree.leaf ⟨327155,486227,687628,37798,8398,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨334659,502989,711333,37798,10366,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))⟩))))))
(BoxTree.s 250138
(BoxTree.a 414999
(BoxTree.leaf ⟨295740,419931,593873,43909,2510,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.leaf ⟨279131,387215,547604,50688,904,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩))
(BoxTree.a 414999
(BoxTree.s 260069
(BoxTree.leaf ⟨312079,453656,641566,43909,5117,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.a 409165
(BoxTree.s 265034
(BoxTree.leaf ⟨319935,470448,665314,40938,6648,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨327604,487219,689032,40938,8522,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩))
(BoxTree.leaf ⟨320289,471215,666398,43909,6758,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)))
(BoxTree.s 260069
(BoxTree.leaf ⟨296387,421237,595719,50688,2574,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.a 420832
(BoxTree.leaf ⟨312692,454952,643399,47248,5212,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)
(BoxTree.leaf ⟨304797,438430,620033,50688,3803,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf))⟩)))))))))
(BoxTree.s 190555
(BoxTree.a 473333
(BoxTree.s 150832
BoxTree.empty
(BoxTree.a 449999
(BoxTree.leaf ⟨92261,101642,143743,55506,0,SlopeTree.leaf,SlopeTree.zero⟩)
BoxTree.empty))
BoxTree.empty)
(BoxTree.a 473333
(BoxTree.s 230277
(BoxTree.a 449999
(BoxTree.s 210416
(BoxTree.leaf ⟨168443,202564,286469,64734,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨219623,281433,398006,64746,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩))
(BoxTree.s 210416
(BoxTree.leaf ⟨88978,97673,138131,73040,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.a 461666
(BoxTree.leaf ⟨166668,200003,282847,72594,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨130928,150656,213059,79057,0,SlopeTree.leaf,SlopeTree.zero⟩))))
(BoxTree.a 449999
(BoxTree.s 250138
(BoxTree.a 438332
(BoxTree.leaf ⟨260951,353091,499346,57550,117,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))))⟩)
(BoxTree.leaf ⟨240841,317248,448656,64746,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),SlopeTree.zero⟩))
(BoxTree.a 438332
(BoxTree.s 260069
(BoxTree.leaf ⟨279332,387602,548152,57550,904,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf)))⟩)
(BoxTree.a 432499
(BoxTree.leaf ⟨296576,421618,596257,53926,2639,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.leaf ⟨288002,404499,572048,57550,1662,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩)))
(BoxTree.s 260069
(BoxTree.leaf ⟨260644,352529,498550,64746,117,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))))⟩)
(BoxTree.a 444165
(BoxTree.leaf ⟨279045,387050,547371,61264,904,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)))⟩)
(BoxTree.leaf ⟨269663,369232,522173,64746,384,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)))⟩)))))
(BoxTree.s 250138
(BoxTree.a 461666
(BoxTree.leaf ⟨218264,279205,394855,72594,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨192362,238179,336836,80418,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩))
(BoxTree.a 461666
(BoxTree.s 260069
(BoxTree.leaf ⟨239938,315682,446442,72594,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.a 455832
(BoxTree.leaf ⟨259810,351005,496396,68628,98,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf))))⟩)
(BoxTree.leaf ⟨249436,332332,469988,72594,5,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)))))⟩)))
(BoxTree.s 260069
(BoxTree.leaf ⟨216643,276558,391112,80418,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.a 467499
(BoxTree.leaf ⟨238464,313136,442841,76300,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨226815,293354,414864,80418,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split (SlopeTree.split SlopeTree.leaf SlopeTree.leaf) SlopeTree.leaf)),SlopeTree.zero⟩)))))))
(BoxTree.s 230277
(BoxTree.a 496666
(BoxTree.s 210416
BoxTree.empty
(BoxTree.a 484999
(BoxTree.leaf ⟨78950,85721,121228,80340,0,SlopeTree.leaf,SlopeTree.zero⟩)
BoxTree.empty))
BoxTree.empty)
(BoxTree.a 496666
(BoxTree.s 250138
(BoxTree.a 484999
(BoxTree.s 240207
(BoxTree.leaf ⟨127134,145654,205986,87286,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨161537,192661,272463,88522,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩))
(BoxTree.s 240207
(BoxTree.leaf ⟨70591,75954,107416,88768,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨122123,139116,196739,96043,0,SlopeTree.leaf,SlopeTree.zero⟩)))
(BoxTree.a 484999
(BoxTree.s 260069
(BoxTree.a 479166
(BoxTree.leaf ⟨189803,234270,331307,84613,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨174554,211467,299059,88522,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩))
(BoxTree.a 479166
(BoxTree.leaf ⟨214374,272870,385897,84613,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨200998,251562,355762,88522,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩)))
(BoxTree.s 260069
(BoxTree.a 490832
(BoxTree.leaf ⟨157623,187118,264625,92855,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨138395,160627,227161,96971,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.a 490832
(BoxTree.s 265034
(BoxTree.leaf ⟨172656,208689,295131,92855,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨186484,229232,324183,92855,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf))),SlopeTree.zero⟩))
(BoxTree.s 265034
(BoxTree.leaf ⟨155300,183854,260008,97257,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.a 493749
(BoxTree.leaf ⟨170541,205607,290772,95047,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)
(BoxTree.leaf ⟨161902,193179,273196,97257,0,(SlopeTree.split SlopeTree.leaf (SlopeTree.split SlopeTree.leaf SlopeTree.leaf)),SlopeTree.zero⟩)))))))
(BoxTree.s 250138
(BoxTree.a 508333
(BoxTree.s 240207
BoxTree.empty
(BoxTree.leaf ⟨58831,62514,88409,96238,0,SlopeTree.leaf,SlopeTree.zero⟩))
BoxTree.empty)
(BoxTree.a 508333
(BoxTree.s 260069
(BoxTree.a 502499
(BoxTree.leaf ⟨115724,130871,185079,99803,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨86972,95258,134715,101260,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.a 502499
(BoxTree.s 265034
(BoxTree.leaf ⟨135489,156723,221640,101037,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.a 499582
(BoxTree.leaf ⟨152719,180248,254908,99483,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨142892,166716,235772,101264,0,SlopeTree.leaf,SlopeTree.zero⟩)))
(BoxTree.s 265034
(BoxTree.a 505416
(BoxTree.leaf ⟨111934,126044,178253,101822,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨97924,108555,153519,102741,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.a 505416
(BoxTree.leaf ⟨132269,152434,215574,103221,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨120645,137197,194026,104925,0,SlopeTree.leaf,SlopeTree.zero⟩)))))
(BoxTree.s 260069
(BoxTree.a 514166
(BoxTree.leaf ⟨40829,42568,60200,97573,0,SlopeTree.leaf,SlopeTree.zero⟩)
BoxTree.empty)
(BoxTree.a 514166
(BoxTree.s 265034
(BoxTree.a 511249
(BoxTree.leaf ⟨81438,88663,125388,102949,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨60490,64390,91061,101831,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.a 511249
(BoxTree.s 267517
(BoxTree.leaf ⟨95473,105551,149272,104903,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨107695,120694,170687,106267,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.s 267517
(BoxTree.leaf ⟨78371,85036,120259,105028,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨92871,102382,144790,107079,0,SlopeTree.leaf,SlopeTree.zero⟩))))
(BoxTree.s 265034
(BoxTree.leaf ⟨25846,26533,37524,98951,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.a 517083
(BoxTree.s 267517
(BoxTree.leaf ⟨56134,59473,84108,103694,0,SlopeTree.leaf,SlopeTree.zero⟩)
(BoxTree.leaf ⟨75060,81155,114770,107122,0,SlopeTree.leaf,SlopeTree.zero⟩))
(BoxTree.leaf ⟨51245,54019,76394,104912,0,SlopeTree.leaf,SlopeTree.zero⟩))))))))))))
end ToroidalMeanBox
namespace ToroidalMeanBox
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem certificate_ok : boxOK 333333 520000 111110 270000 certificate = true := by
  decide +kernel
end ToroidalMeanBox
namespace ToroidalMeanBox
private noncomputable def coordinate (i:ℕ) : ℝ := ((val i:ℚ):ℝ)
private theorem certified_tree (tree:BoxTree) (al au sl su : ℕ)
    (ok:boxOK al au sl su tree=true) (a S:ℝ)
    (alow:coordinate al ≤ a) (aup:a ≤ coordinate au)
    (slow:coordinate sl ≤ S) (sup:S ≤ coordinate su) (actual:a^2 ≤ S) :
    1/200 ≤ gain a S := by
  induction tree generalizing al au sl su with
  | empty =>
    have bad:=of_decide_eq_true ok
    change (val su:ℚ)<(val al)^2 at bad
    have r:(coordinate su)<(coordinate al)^2 := by unfold coordinate;exact_mod_cast bad
    have pos: 0 ≤ coordinate al := by unfold coordinate val;positivity
    exact False.elim (not_lt_of_ge ((pow_le_pow_left₀ pos alow 2).trans (actual.trans sup)) r)
  | leaf w =>
    have data : (decide (AdmissibleBox (val al:ℚ) (val au) (val sl) (val su)
      (val w.b) (val w.r) (val w.r2) (val w.ha) (val w.hb))=true ∧
      slopeOK (val au) (val w.ha) 0 (val w.b) w.slopeA=true) ∧
      slopeOK (val w.b) (val w.hb) 0 (val w.b) w.slopeB=true := by
      simpa only [boxOK,Bool.and_eq_true] using ok
    have rat:=of_decide_eq_true data.1.1
    have real:=castBox _ _ _ _ _ _ _ _ _ rat
    obtain ⟨_,_,atop,_,_,_,btop,_,_,_,_,_,han,hbn,_⟩:=rat
    apply realLeaf _ _ _ _ _ _ _ _ _ a S real alow aup slow sup actual
    · intro b bn ba bc
      exact H_box _ _ _ _ data.1.2 han atop bn ba aup bc
    · intro b bn bc
      exact H_box _ _ _ _ data.2 hbn (btop.trans_lt atop) bn le_rfl bc bc
  | a mid first last ihl ihr =>
    have both : boxOK al mid sl su first=true ∧ boxOK mid au sl su last=true := by
      simpa only [boxOK,Bool.and_eq_true] using ok
    rcases le_total a (coordinate mid) with lo|hi
    · exact ihl al mid sl su both.1 alow lo slow sup
    · exact ihr mid au sl su both.2 hi aup slow sup
  | s mid first last ihl ihr =>
    have both : boxOK al au sl mid first=true ∧ boxOK al au mid su last=true := by
      simpa only [boxOK,Bool.and_eq_true] using ok
    rcases le_total S (coordinate mid) with lo|hi
    · exact ihl al au sl mid both.1 alow aup slow lo
    · exact ihr al au mid su both.2 alow aup hi sup
theorem certified (a S:ℝ) (ha:1/3 ≤ a) (atop:a ≤ 52/100) (low:a^2 ≤ S) (top:S ≤ 27/100) :
    1/200 ≤ gain a S := by
  apply certified_tree certificate 333333 520000 111110 270000 certificate_ok a S _ _ _ _ low
  · exact (by norm_num [coordinate,val] : coordinate 333333 ≤ 1/3).trans ha
  · exact atop.trans (by norm_num [coordinate,val])
  · have h : (1/3:ℝ)^2 ≤ a^2 := pow_le_pow_left₀ (by norm_num) ha 2
    exact (by norm_num [coordinate,val] : coordinate 111110 ≤ (1/3:ℝ)^2).trans (h.trans low)
  · exact top.trans (by norm_num [coordinate,val])
end ToroidalMeanBox
namespace ToroidalFifteen
open Finset ToroidalMixedPowerCost ToroidalSevenCost ToroidalElevenCost ToroidalFiveCost
open scoped Classical
noncomputable def pairOrder {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℕ :=
  S.sup (fun a=> S.sup (fun b=> addOrderOf (b-a)))
noncomputable def fee {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  if S.card=2 then (pairOrder S:ℝ)/((pairOrder S/2:ℕ):ℝ)
  else if S.card=3 ∧ (Bad15 S ∨ (All10 S ∧ HasOrder S 5)) then 5
  else ToroidalSevenCost.fee S
theorem pair_order {n:ℕ} [NeZero n] (a b:Fin n) (ne:a≠b) :
    pairOrder ({a,b}:Finset (Fin n))=addOrderOf (b-a) := by
  let q:=addOrderOf (b-a)
  have pos:=addOrderOf_pos (b-a)
  have one:q≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have rev:addOrderOf (a-b)=q:=by dsimp only [q];rw [←neg_sub b a,addOrderOf_neg]
  have size : pairOrder ({a,b}:Finset (Fin n))=q := by
    simp only [pairOrder,sup_insert,sup_singleton,sub_self,addOrderOf_zero,rev]
    change max (max 1 q) (max q 1)=q
    omega
  exact size
end ToroidalFifteen
class ToroidalRowRule where
  charge : {n:ℕ} → [NeZero n] → Finset (Fin n) → ℝ
  small : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card ≤ 1 → charge S=0
  pair : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=2 → 2 ≤ charge S ∧ charge S ≤ 3
  triple : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=3 → 4 ≤ charge S ∧ charge S ≤ 7
  large : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), 4 ≤ S.card → charge S=(S.card:ℝ)^2-S.card+1
namespace ToroidalThreePowerCost
open Finset ToroidalConvexCost
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable def expect (p : I → ℝ) (f : Finset I → ℝ) : ℝ :=
  ∑s, f s * probability univ p s
def wt (p : I→ℝ) (s : Finset I) := ∑i∈s,p i
def hit (j r : ℕ) : ℝ := if r=j then 1 else 0
private theorem balance_coordinate (p : I→ℝ) (w : ℕ→ℝ) (i : I) :
  (∑s : Finset I, (if i∈s then (1-p i)*w s.card else 0)*probability univ p s) =
  ∑s : Finset I, (if i∈s then 0 else p i*w (s.card+1))*probability univ p s := by
  classical
  let B := (univ : Finset I).erase i
  have hi : i ∉ B := notMem_erase i univ
  have split : (univ:Finset I)=insert i B := (insert_erase (mem_univ i)).symm
  rw [←powerset_univ (α:=I),split,sum_powerset_insert hi,sum_powerset_insert hi]
  have on (s : Finset I) (hs : s∈B.powerset) : i∉s := fun m=> hi (mem_powerset.mp hs m)
  have prob (s:Finset I) : probability B p (insert i s)=probability B p s := by
    unfold probability
    apply prod_congr rfl
    intro j hj
    have ne : j ≠ i := fun eq=> hi (eq ▸ hj)
    simp [ne]
  have zero (s : Finset I) (hs:s∈B.powerset) :
      (if i∈s then (1-p i)*w s.card else 0)*probability (insert i B) p s =0 := by simp [on s hs]
  rw [sum_eq_zero zero,zero_add]
  simp only [mem_insert_self,if_true,zero_mul,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro s hs
  have off := on s hs
  have a : probability (insert i B) p (insert i s)=p i*probability B p s := by
    rw [←prob s]; simp [probability,hi]
  have b : probability (insert i B) p s=(1-p i)*probability B p s := by simp [probability,hi,off]
  rw [a,b,card_insert_of_notMem off,if_neg off];ring
theorem balance (p : I→ℝ) (mass : (∑i,p i)=1) (w : ℕ→ℝ) :
    expect p (fun s=>(s.card-wt p s)*w s.card) =
      expect p (fun s=>(1-wt p s)*w (s.card+1)) := by
  classical
  have left' (s:Finset I) : (∑i:I,if i∈s then (1-p i)*w s.card else 0) =
      (s.card-wt p s)*w s.card := by
    rw [←sum_filter]; simp [←sum_mul,sum_sub_distrib,wt]
  have right' (s:Finset I) : (∑i:I,if i∈s then 0 else p i*w (s.card+1)) =
      (1-wt p s)*w (s.card+1) := by
    have eqn (i:I) : (if i∈s then 0 else p i*w (s.card+1)) = (if i∉s then p i*w (s.card+1) else 0) := by by_cases q:i∈s <;> simp [q]
    simp_rw [eqn]
    rw [←sum_filter]
    have filt : univ.filter (fun i=> i∉s)=sᶜ := by ext; simp
    rw [filt,←sum_mul]
    congr 1
    have both := s.sum_add_sum_compl p
    simpa only [wt,←mass] using (eq_sub_iff_add_eq.mpr (by linarith only [both]) :
      (∑i∈sᶜ,p i)=(∑i,p i)-∑i∈s,p i)
  have eq := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _=> balance_coordinate p w i)
  rw [sum_comm] at eq
  conv at eq => rhs; rw [sum_comm]
  simp only [←sum_mul,left',right',expect] at eq ⊢
  exact eq
theorem expect_mono (p : I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) {f g : Finset I→ℝ}
    (le : ∀s,f s ≤ g s) : expect p f ≤ expect p g :=
  sum_le_sum (fun s _=> mul_le_mul_of_nonneg_right (le s) (nonneg univ p hp s))
theorem wt_le (p : I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1) (s:Finset I) : wt p s ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _=>(hp i).1)).trans_eq mass
theorem birth (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1)
    (w:ℕ→ℝ) (nn:∀r,0 ≤ w r) :
    expect p (fun s=>((s.card:ℝ)-1)*w s.card) ≤ expect p (fun s=> w (s.card+1)) := by
  calc
    _ ≤ _ := expect_mono p hp (fun s=> mul_le_mul_of_nonneg_right (sub_le_sub_left (wt_le p hp mass s) _) (nn _))
    _ = _ := balance p mass w
    _ ≤ _ := expect_mono p hp (fun s=> by
      have z:0 ≤ wt p s := sum_nonneg (fun i _=>(hp i).1)
      nlinarith only [mul_nonneg z (nn (s.card+1))])
end ToroidalThreePowerCost
namespace ToroidalThreePowerCost
open Finset ToroidalConvexCost
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
def sqMass (p : I→ℝ) : ℝ := ∑i,(p i)^2
def cubeMass (p : I→ℝ) : ℝ := ∑i,(p i)^3
noncomputable def atRank (p : I→ℝ) (j:ℕ) := expect p (fun s=> hit j s.card)
noncomputable def tail (p : I→ℝ) := expect p (fun s=> if 4 ≤ s.card then 1 else 0)
noncomputable def tailFac (p : I→ℝ) :=
  expect p (fun s=> if 4 ≤ s.card then factorialTwo s.card else 0)
theorem cube_bound (p:I→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1) :
    (sqMass p)^2 ≤ cubeMass p := by
  have lower:=sum_nonneg (s:=(univ:Finset I)) (fun i _=> mul_nonneg (hp i).1 (sq_nonneg (p i-sqMass p)))
  have elem (i:I) : p i*(p i-sqMass p)^2=(p i)^3-2*sqMass p*(p i)^2+(sqMass p)^2*p i := by ring
  simp only [elem,sum_add_distrib,sum_sub_distrib,←mul_sum,mass,mul_one] at lower
  change 0 ≤ cubeMass p - 2*sqMass p*sqMass p + (sqMass p)^2 at lower
  nlinarith only [lower]
theorem weighted_pairs (p:I→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1) :
    expect p (fun s=> wt p s*hit 2 s.card) ≤ sqMass p-cubeMass p := by
  classical
  let E (i:I) := ({i}:Finset I) ×ˢ (univ.erase i)
  have point (s:Finset I) :
      wt p s*hit 2 s.card ≤ ∑i,p i*(ToroidalUniformPrice.badCount (E i) s:ℝ) := by
    by_cases h:s.card=2
    · simp only [hit,if_pos h,mul_one,wt]
      rw [←sum_filter_add_sum_filter_not (univ:Finset I) (fun i=> i∈s)]
      simp only [filter_univ_mem]
      apply le_add_of_le_of_nonneg
      · apply sum_le_sum
        intro i hi
        have non : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi,h]; decide)
        obtain ⟨j,hj⟩:=non
        have inside : (i,j)∈(E i).filter (fun e=> e.1∈s∧e.2∈s) := by
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ _⟩⟩,hi,(mem_erase.mp hj).2⟩
        have size : (1:ℝ)≤(ToroidalUniformPrice.badCount (E i) s:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,inside⟩
        simpa only [mul_one] using mul_le_mul_of_nonneg_left size (hp i).1
      · exact sum_nonneg (fun i _=> mul_nonneg (hp i).1 (Nat.cast_nonneg _))
    · simp only [hit,if_neg h,mul_zero]
      exact sum_nonneg (fun i _=> mul_nonneg (hp i).1 (Nat.cast_nonneg _))
  have bound:=expect_mono p hp point
  have row (i:I) : (∑s:Finset I, (ToroidalUniformPrice.badCount (E i) s:ℝ)*probability univ p s)=
      p i * (1-p i) := by
    have dist (e) (he:e∈E i) : e.1≠e.2 := by
      obtain ⟨a,b⟩:=mem_product.mp he
      exact (mem_singleton.mp a) ▸ (mem_erase.mp b).1.symm
    rw [ToroidalUniformPrice.bad_mean p (E i) dist]
    simp only [ToroidalUniformPrice.delta,E,sum_product,sum_singleton,←mul_sum]
    have all:=(univ.add_sum_erase p (mem_univ i)).trans mass
    congr 1;linarith only [all]
  have evaluate : expect p (fun s=>∑i,p i*(ToroidalUniformPrice.badCount (E i) s:ℝ))=sqMass p-cubeMass p := by
    simp only [expect,sum_mul,mul_assoc];rw [sum_comm];simp only [←mul_sum,row]
    unfold sqMass cubeMass
    rw [←sum_sub_distrib]; apply sum_congr rfl;intros;ring
  exact bound.trans_eq evaluate
theorem rank_two (p:I→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1) :
    atRank p 2 ≤ 3*atRank p 3+sqMass p-cubeMass p := by
  have b := balance p mass (hit 3)
  have bound:=expect_mono p hp (f:=fun s=>(s.card-wt p s)*hit 3 s.card) (g:=fun s=>3*hit 3 s.card) (fun s=> by
    by_cases h:s.card=3
    · have nn:0 ≤ wt p s:=sum_nonneg (fun i _=>(hp i).1)
      simp [hit,h];linarith
    · simp [hit,h])
  have eqn (r:ℕ) : hit 3 (r+1)=hit 2 r := by by_cases h:r=2 <;> simp [hit,h,show (r+1=3) ↔ r=2 by omega]
  rw [b] at bound
  have w:=weighted_pairs p hp mass
  simp only [expect,atRank,eqn,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum] at bound w ⊢
  linarith only [bound,w]
end ToroidalThreePowerCost
namespace ToroidalThreePowerCost
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private def upper (r:ℕ) : ℝ := if 4 ≤ r then 1 else 0
private def scaled (r:ℕ) : ℝ := if 4 ≤ r then r else 0
theorem fac_tail_bound (p:I→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1) :
    tailFac p ≤ 8*atRank p 3 := by
  have lower (r:ℕ) : ((r:ℝ)-1)*scaled r=(if 4 ≤ r then factorialTwo r else 0) := by
    by_cases h:4 ≤ r <;> simp [scaled,h,factorialTwo,mul_comm] <;> ring
  have top (r:ℕ) : scaled (r+1) ≤ 4*hit 3 r + (1/2)*(if 4 ≤ r then factorialTwo r else 0) := by
    by_cases h:4 ≤ r
    · have ge:(4:ℝ) ≤ r:=by exact_mod_cast h
      simp only [scaled,hit,if_pos (by omega : 4 ≤ r+1),if_neg (by omega : r≠3),if_pos h,mul_zero,zero_add,factorialTwo,Nat.cast_add,Nat.cast_one]
      nlinarith only [ge,mul_nonneg (by linarith : (0:ℝ) ≤ r-4) (by linarith : (0:ℝ) ≤ r+1)]
    · interval_cases r <;> norm_num [scaled,hit,factorialTwo]
  have b:=birth p hp mass scaled (fun r=> by dsimp [scaled];split <;> positivity)
  have c:=b.trans (expect_mono p hp (fun s=> top s.card))
  simp only [lower,expect,add_mul,sum_add_distrib,mul_assoc,←mul_sum] at c
  change tailFac p ≤ 4*atRank p 3+(1/2)*tailFac p at c
  linarith only [c]
end ToroidalThreePowerCost
namespace ToroidalWideTripleCost
open Finset ToroidalConvexCost ToroidalThreePowerCost
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
private def top (r:ℕ) : ℝ := if 4 ≤ r then 1 else 0
theorem tail_three (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑i,p i)=1) :
    3*tail p ≤ atRank p 3 := by
  have flow:=balance p mass top
  have point (s:Finset I) : 3*top s.card ≤ hit 3 s.card+
      (s.card-wt p s)*top s.card-(1-wt p s)*top (s.card+1) := by
    by_cases high : 4 ≤ s.card
    · have large : (4:ℝ) ≤ s.card := by exact_mod_cast high
      simp only [top,hit,if_pos high,if_pos (by omega : 4 ≤ s.card+1),if_neg (by omega : s.card≠3)]
      linarith only [large]
    · by_cases three : s.card=3
      · have nn : 0 ≤ wt p s := sum_nonneg (fun i _=>(hp i).1)
        norm_num [top,hit,three]
        linarith only [nn]
      · simp [top,hit,high,three,show ¬4 ≤ s.card+1 by omega]
  have h := expect_mono p hp point
  simp only [ToroidalThreePowerCost.expect,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,←mul_sum,mul_assoc] at flow h
  change 3*(∑s,top s.card*probability univ p s) ≤ _ at h
  change 3*(∑s,top s.card*probability univ p s)≤∑s,hit 3 s.card*probability univ p s
  linarith only [flow,h]
theorem gain (p : I→ℝ) (hp : ∀i,0 ≤ p i∧p i ≤ 1) (mass : (∑i,p i)=1) :
    (119/15360:ℝ) ≤ cubeMass p/4 + atRank p 3/6 := by
  have coeff (r:ℕ) : factorialTwo r=2*hit 2 r+6*hit 3 r+(if 4 ≤ r then factorialTwo r else 0) := by
    by_cases h:4 ≤ r
    · simp [hit,h,show r≠2 by omega,show r≠3 by omega]
    · interval_cases r <;> norm_num [hit,factorialTwo]
  have fac:=factorial_mean (univ:Finset I) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass,one_pow,sub_zero] at fac
  rw [show (∑s:Finset I,factorialTwo s.card*probability univ p s)=
    2*atRank p 2+6*atRank p 3+tailFac p by
      have per (s:Finset I) : factorialTwo s.card*probability univ p s =
          (2*hit 2 s.card+6*hit 3 s.card+(if 4 ≤ s.card then factorialTwo s.card else 0))*probability univ p s :=
        congrArg (·*probability univ p s) (coeff _)
      rw [sum_congr rfl (fun s _=> per s)]
      simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum];rfl] at fac
  change 2*atRank p 2+6*atRank p 3+tailFac p=1-sqMass p at fac
  nlinarith only [rank_two p hp mass,cube_bound p hp mass,fac_tail_bound p hp mass,fac,
    sq_nonneg (sqMass p-3/64)]
end ToroidalWideTripleCost
namespace ToroidalFifteen
open Finset ToroidalConvexCost ToroidalThreePowerCost
open scoped Classical
noncomputable def rule : ToroidalRowRule where
  charge:=fee
  small:=by
    intro n inst S tiny
    simp [fee,ToroidalSevenCost.fee,ToroidalElevenCost.fee,ToroidalWideTripleCost.fee,ToroidalMixedPowerCost.fee,
      tiny,show S.card≠2 by omega,show S.card≠3 by omega]
  pair:=by
    intro n inst S two
    obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp two
    let q:=addOrderOf (b-a)
    have pos:=addOrderOf_pos (b-a)
    have one:q≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
    have ge:2 ≤ q:=by omega
    have kp:0<((q/2:ℕ):ℝ):=by exact_mod_cast (by omega:0 < q/2)
    rw [fee,if_pos two,pair_order a b ne]
    change 2≤(q:ℝ)/((q/2:ℕ):ℝ) ∧ (q:ℝ)/((q/2:ℕ):ℝ) ≤ 3
    rw [le_div_iff₀ kp,div_le_iff₀ kp]
    exact ⟨by exact_mod_cast (by omega:2*(q/2) ≤ q),by exact_mod_cast (by omega:q ≤ 3*(q/2))⟩
  triple:=by
    intro n inst S three
    simp only [fee,ToroidalSevenCost.fee,ToroidalElevenCost.fee,three,
      ToroidalWideTripleCost.fee_three S three] <;> split_ifs <;> norm_num at *
  large:=by
    intro n inst S high
    have nt:S.card≠2:=by omega
    have nh:S.card≠3:=by omega
    simp [fee,ToroidalSevenCost.fee,ToroidalElevenCost.fee,nt,nh,ToroidalWideTripleCost.fee_large S high,factorialTwo]
theorem concentrated {n:ℕ} [NeZero n] (p:Fin n→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1)
    (big:101/300≤ sqMass p) : (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200 := by
  have per (S:Finset (Fin n)) : fee S≤(3/2)*factorialTwo S.card := by
    by_cases small:S.card ≤ 1
    · have z : fee S=0:=rule.small S small
      rcases (by omega:S.card=0 ∨ S.card=1) with h|h <;> norm_num [z,h,factorialTwo]
    by_cases pair:S.card=2
    · have q : fee S ≤ 3:=(rule.pair S pair).2
      simpa only [pair,factorialTwo,Nat.cast_ofNat] using (show fee S ≤ 3/2*((2:ℝ)^2-2) by linarith)
    by_cases tri:S.card=3
    · have q : fee S ≤ 7:=(rule.triple S tri).2
      norm_num [tri,factorialTwo];linarith
    have high:4 ≤ S.card:=by omega
    have eq : fee S=(S.card:ℝ)^2-S.card+1:=rule.large S high
    have h : 4≤(S.card:ℝ):=by exact_mod_cast high
    rw [eq];unfold factorialTwo
    nlinarith only [sq_nonneg ((S.card:ℝ)-2),h]
  have bound:=expect_mono p hp per
  have fac:=factorial_mean (univ:Finset (Fin n)) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass,one_pow,sub_zero] at fac
  simp only [ToroidalThreePowerCost.expect,mul_assoc,←mul_sum] at bound
  unfold sqMass at big
  linarith only [fac,bound,big]
end ToroidalFifteen
namespace ToroidalBernoulliRank
open Finset ToroidalConvexCost ToroidalThreePowerCost
variable {I:Type*} [Fintype I] [DecidableEq I]
private theorem rank_one {v:ℝ} (half:1/2 ≤ v) (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (cap:∀i,p i ≤ v) (M:Finset I) : mean M p (hit 1) 0 ≤ v := by
  classical
  induction M using Finset.induction_on with
  | empty=>
    simp only [mean,powerset_empty,sum_singleton,card_empty,zero_add,hit,zero_ne_one,if_false,zero_mul]
    linarith
  | @insert i M off ih=>
    let A:=mean M p (hit 1) 0
    let B:=mean M p (hit 1) 1
    have both:A+B ≤ 1:=by
      rw [←mass_prob M p]
      simp only [A,B,mean,←sum_add_distrib]
      apply sum_le_sum;intro S _
      have pos:=nonneg M p hp S
      rw [←add_mul]
      apply mul_le_of_le_one_left pos
      by_cases e:S.card=0 <;> by_cases one:S.card=1 <;> simp [hit,e,one] <;> omega
    have nn:0 ≤ A:=by
      apply sum_nonneg;intro S _
      exact mul_nonneg (by unfold hit;split <;> norm_num) (nonneg M p hp S)
    rw [insert_mean M i off]
    change (1-p i)*A+p i*B ≤ v
    by_cases le:p i ≤ 1/2
    · have left:=mul_le_mul_of_nonneg_left (show A ≤ v from ih) (show 0 ≤ 1-2*p i by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left both (hp i).1,left,mul_nonneg (hp i).1 (show 0 ≤ 2*v-1 by linarith)]
    · have compare : 1-p i ≤ p i:=by linarith
      nlinarith only [mul_le_mul_of_nonneg_right compare nn,mul_le_mul_of_nonneg_left both (hp i).1,cap i]
private theorem occupied_two (i:I) (p:I→ℝ) :
    (∑S:Finset I,(if i∈S then hit 2 S.card else 0)*probability univ p S)=
      p i*mean (univ.erase i) p (hit 1) 0 := by
  classical
  let M:=univ.erase i
  have off:i∉M:=notMem_erase i univ
  have ext:(univ:Finset I)=insert i M:=(insert_erase (mem_univ i)).symm
  conv_lhs => rw [←powerset_univ (α:=I),ext,sum_powerset_insert off]
  have notin (S:Finset I) (h:S∈M.powerset) : i∉S:=fun a=> off (mem_powerset.mp h a)
  have z (S:Finset I) (hs:S∈M.powerset) :
      (if i∈S then hit 2 S.card else 0)*probability (insert i M) p S=0:=by simp [notin S hs]
  rw [sum_eq_zero z,zero_add]
  change _=p i*mean M p (hit 1) 0
  simp only [mean,mul_sum,zero_add,mem_insert_self,if_true]
  apply sum_congr rfl;intro S hs
  have pr: probability M p (insert i S)=probability M p S:=by
    unfold probability;apply prod_congr rfl;intro j hj
    have ji:j≠i:=fun eq=> off (eq ▸ hj)
    simp [ji]
  have eq:probability (insert i M) p (insert i S)=p i*probability M p S:=by
    simp only [probability,prod_insert off,mem_insert_self,if_true] at pr ⊢
    rw [pr]
  rw [eq,card_insert_of_notMem (notin S hs)]
  have hits : hit 2 (S.card+1)=hit 1 S.card:=by
    simp only [hit,show (S.card+1=2) ↔ S.card=1 by omega]
  rw [hits];ring
private theorem weighted_bound (p:I→ℝ) {v:ℝ} (hv:1/2 ≤ v) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (cap:∀i,p i ≤ v) : expect p (fun S=> wt p S*hit 2 S.card) ≤ v*sqMass p := by
  classical
  have per (S:Finset I) :
      wt p S*hit 2 S.card=∑i:I,p i*(if i∈S then hit 2 S.card else 0) := by
    simp only [mul_ite,mul_zero,←sum_filter,filter_univ_mem,←sum_mul,wt]
  have eq : expect p (fun S=> wt p S*hit 2 S.card)=∑i,(p i)^2*mean (univ.erase i) p (hit 1) 0 := by
    simp only [ToroidalThreePowerCost.expect,per,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [←mul_sum,occupied_two]
    apply sum_congr rfl;intro i _;ring
  rw [eq,sqMass,mul_sum]
  apply sum_le_sum;intro i _
  rw [mul_comm v]
  exact mul_le_mul_of_nonneg_left (rank_one hv p hp cap _) (sq_nonneg _)
theorem rank_two (p:I→ℝ) {v:ℝ} (hv:1/2 ≤ v) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (cap:∀i,p i ≤ v) (mass:(∑i,p i)=1) : atRank p 2 ≤ 3*atRank p 3+v*sqMass p := by
  have b := balance p mass (hit 3)
  have bound:=expect_mono p hp (f:=fun s=>(s.card-wt p s)*hit 3 s.card) (g:=fun s=>3*hit 3 s.card) (fun s=> by
    by_cases h:s.card=3
    · have nn:0 ≤ wt p s:=sum_nonneg (fun i _=>(hp i).1)
      simp [hit,h];linarith
    · simp [hit,h])
  have eqn (r:ℕ) : hit 3 (r+1)=hit 2 r := by by_cases h:r=2 <;> simp [hit,h,show (r+1=3) ↔ r=2 by omega]
  rw [b] at bound
  have w:=weighted_bound p hv hp cap
  simp only [ToroidalThreePowerCost.expect,atRank,eqn,sub_mul,one_mul,sum_sub_distrib,mul_assoc,←mul_sum] at bound w ⊢
  linarith only [bound,w]
end ToroidalBernoulliRank
namespace ToroidalFifteen
open Finset ToroidalConvexCost ToroidalThreePowerCost
open ToroidalMixedPowerCost (HasOrder Exceptional)
open ToroidalFiveCost (All10)
open ToroidalUniversalPairs (u indicator)
open ToroidalFullTriple (w)
open scoped Classical
theorem pair_price {n:ℕ} [NeZero n] (S:Finset (Fin n)) (two:S.card=2) :
    fee S ≤ 9/4+(3/4)*u S := by
  obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp two
  let q:=addOrderOf (b-a)
  have o:addOrderOf (b-a)=q:=rfl
  have pos:=addOrderOf_pos (b-a)
  have one:q≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have ge:2 ≤ q:=by omega
  have ind (r:ℕ) (big:1 < r) : indicator r ({a,b}:Finset _)=if q=r then 1 else 0:=by
    unfold indicator
    rw [ToroidalSignedPairs.order_pair a b big,o]
    by_cases hf:q=r <;> simp only [hf,if_true,if_false]
  rw [fee,if_pos two,pair_order a b ne,o,u,ind 3 (by decide),ind 5 (by decide),ind 7 (by decide),
    ind 15 (by decide),ind 21 (by decide),ind 35 (by decide),ind 105 (by decide),ind 2 (by decide)]
  by_cases k2:q=2
  · norm_num [k2]
  by_cases k3:q=3
  · norm_num [k3]
  by_cases k5:q=5
  · norm_num [k5]
  by_cases k7:q=7
  · norm_num [k7]
  by_cases k15:q=15
  · norm_num [k15]
  by_cases k21:q=21
  · norm_num [k21]
  by_cases k35:q=35
  · norm_num [k35]
  by_cases k105:q=105
  · norm_num [k105]
  simp only [k2,k3,k5,k7,k15,k21,k35,k105,if_false,mul_zero,sub_zero,add_zero]
  apply (div_le_iff₀ (show (0:ℝ)<(q/2:ℕ) by exact_mod_cast (by omega:0 < q/2))).mpr
  have bound:4*(q:ℝ) ≤ 9*((q/2:ℕ):ℝ):=by exact_mod_cast (by omega:4*q ≤ 9*(q/2))
  linarith only [bound]
private noncomputable def charge {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  (if S.card=2 then u S else 0)+(if S.card=3 then w S else 0)
theorem price_bound {n:ℕ} [NeZero n] (S:Finset (Fin n)) :
    fee S ≤ factorialTwo S.card+(1/4)*hit 2 S.card+(3/4)*charge S-
      (5/4)*hit 3 S.card+(if 4 ≤ S.card then 1 else 0) := by
  by_cases small:S.card ≤ 1
  · have zero:fee S=0:=rule.small S small
    rcases (by omega:S.card=0 ∨ S.card=1) with h|h <;> norm_num [zero,h,charge,hit,factorialTwo]
  by_cases two:S.card=2
  · have h:=pair_price S two
    norm_num [charge,two,hit,factorialTwo]
    linarith only [h]
  by_cases three:S.card=3
  · have se : ToroidalCyclicDegree.Bad 7 S ↔ ToroidalSevenCost.Bad 7 S := Iff.rfl
    have el : ToroidalCyclicDegree.Bad 11 S ↔ ToroidalElevenCost.Bad11 S := Iff.rfl
    by_cases a:Exceptional S <;> by_cases b:ToroidalSevenCost.Bad 7 S <;> by_cases c:ToroidalElevenCost.Bad11 S <;>
      by_cases d:Bad15 S <;> by_cases e:All10 S ∧ HasOrder S 5 <;>
      norm_num [fee,ToroidalSevenCost.fee,ToroidalElevenCost.fee,ToroidalWideTripleCost.fee_three S three,
        charge,ToroidalFullTriple.w,ToroidalTripleJoint.w,ToroidalCyclicDegree.weight,three,se,el,a,b,c,d,e,hit,factorialTwo]
  have large:4 ≤ S.card:=by omega
  have f : fee S=(S.card:ℝ)^2-S.card+1:=rule.large S large
  simp [f,charge,two,three,large,hit,factorialTwo]
noncomputable def spending {n:ℕ} [NeZero n] (p:Fin n→ℝ) : ℝ :=
  (∑S∈(univ:Finset (Fin n)).powersetCard 2,u S*probability univ p S)+
  (∑S∈(univ:Finset (Fin n)).powersetCard 3,w S*probability univ p S)
theorem gap_of_spending {n:ℕ} [NeZero n] (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1)
    (mass:(∑i,p i)=1) (v:ℝ) (half:1/2 ≤ v) (cap:∀i,p i ≤ v) :
    (1-v)*sqMass p/4+(1-3*sqMass p+2*cubeMass p)/120-3*(spending p-sqMass p)/4 ≤
      1-(∑S:Finset (Fin n),fee S*probability univ p S) := by
  classical
  have rank (k:ℕ) : (univ:Finset (Fin n)).powersetCard k =
      (univ:Finset (Finset (Fin n))).filter (fun S=> S.card=k) := by ext S;simp
  have degree : ToroidalThreePowerCost.expect p charge=spending p := by
    unfold spending
    rw [rank,rank,sum_filter,sum_filter,←sum_add_distrib]
    simp only [ToroidalThreePowerCost.expect,charge,add_mul,ite_mul,zero_mul]
  have bound:=expect_mono p hp (fun s=> price_bound s)
  have fac:=factorial_mean (univ:Finset (Fin n)) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass,one_pow,sub_zero] at fac
  have pairs:=ToroidalBernoulliRank.rank_two p half hp cap mass
  have higher:=ToroidalWideTripleCost.tail_three p hp mass
  have rank3:1-3*sqMass p+2*cubeMass p ≤ 20*atRank p 3:=by
    have coeff (r:ℕ) : factorialTwo r=2*hit 2 r+6*hit 3 r+(if 4 ≤ r then factorialTwo r else 0) := by
      by_cases h:4 ≤ r
      · simp [hit,h,show r≠2 by omega,show r≠3 by omega]
      · interval_cases r <;> norm_num [hit,factorialTwo]
    have decomp : (∑s:Finset (Fin n),factorialTwo s.card*probability univ p s)=
      2*atRank p 2+6*atRank p 3+tailFac p := by
        have per (s:Finset (Fin n)) := congrArg (·*probability univ p s) (coeff s.card)
        rw [sum_congr rfl (fun s _=> per s)]
        simp only [add_mul,sum_add_distrib,mul_assoc,←mul_sum];rfl
    change (∑S:Finset (Fin n),factorialTwo S.card*probability univ p S)=1-sqMass p at fac
    linarith only [ToroidalThreePowerCost.rank_two p hp mass,fac_tail_bound p hp mass,fac,decomp]
  simp only [ToroidalThreePowerCost.expect,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum] at bound
  simp only [atRank,tail,ToroidalThreePowerCost.expect,sqMass] at pairs higher rank3 degree ⊢
  linarith only [pairs,higher,rank3,degree,fac,bound]
end ToroidalFifteen
namespace ToroidalBernoulliTail
open Finset Real Set
private noncomputable def ratio (x:ℝ) := (1-x/2)/(1-x)
private noncomputable def entropy (x:ℝ) := x*log (1-x/2)+(1-x)*log (1-x)+x
private theorem increasing {x:ℝ} (h:x<1) :
    HasDerivAt entropy (log (ratio x)-x/(2-x)) x ∧ 0 ≤ log (ratio x)-x/(2-x) := by
  have a:0<1-x/2:=by linarith
  have b:0<1-x:=by linarith
  have c:0<2-x:=by linarith
  have h1:=((hasDerivAt_id x).div_const 2).const_sub 1
  have h2:=(hasDerivAt_id x).const_sub 1
  have hy:=(((hasDerivAt_id x).mul (h1.log a.ne')).add (h2.mul (h2.log b.ne'))).add (hasDerivAt_id x)
  constructor
  · unfold entropy ratio
    rw [Real.log_div a.ne' b.ne']
    apply hy.congr_deriv
    dsimp only [id]
    field_simp [b.ne',a.ne',c.ne'] <;> ring
  · have pos:0 < ratio x:=div_pos a b
    have d:=Real.one_sub_inv_le_log_of_pos pos
    have eq:1-(ratio x)⁻¹=x/(2-x):=by
      unfold ratio
      rw [inv_div]
      field_simp
      ring
    linarith only [eq,d]
private theorem coordinate {p:ℝ} (lo:0 ≤ p) (hi:p<1) :
    -(log (1-p))-p ≤ p*log (ratio p) := by
  have pos:0<1-p:=by linarith
  have pos':0<1-p/2:=by linarith
  have mono:MonotoneOn entropy (Iio 1):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x=> log (ratio x)-x/(2-x)) (convex_Iio 1)
    · exact fun x hx=>(increasing hx).1.continuousAt.continuousWithinAt
    · intro x hx
      exact (increasing (show x<1 from (interior_subset (s:=Set.Iio (1:ℝ)) hx))).1.hasDerivWithinAt
    · intro x hx
      exact (increasing (show x<1 from (interior_subset (s:=Set.Iio (1:ℝ)) hx))).2
  have ge:=mono (show (0:ℝ)∈Set.Iio (1:ℝ) by norm_num) hi lo
  simp only [entropy,zero_div,sub_zero,log_one,mul_zero,zero_add] at ge
  rw [ratio,Real.log_div pos'.ne' pos.ne']
  linarith only [ge]
theorem odds_low {I:Type*} [Fintype I] (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i<1) (mass:(∑i,p i)=1) :
    2*exp (-1)≤(∏i,(1-p i))*(1+∑i,p i/(1-p i)) := by
  classical
  let y (i:I):=ratio (p i)
  let Y:=∑i,p i*y i
  let Q:=∏i,(1-p i)
  have pos (i:I):0<1-p i:=sub_pos.mpr (hp i).2
  have posy (i:I):0 < y i:=by unfold y ratio;exact div_pos (by linarith only [(hp i).2]) (pos i)
  have jp:=strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=univ) (w:=p) (p:=y)
    (fun i _=>(hp i).1) mass (fun i _=> posy i)
  simp only [smul_eq_mul] at jp
  change (∑i,p i*log (y i)) ≤ log Y at jp
  have c:=sum_le_sum (s:=univ) (fun i _=> coordinate (hp i).1 (hp i).2)
  simp only [sum_sub_distrib,sum_neg_distrib,mass] at c
  change -(∑i,log (1-p i))-1≤∑i,p i*log (y i) at c
  have q:0 < Q:=prod_pos fun i _=> pos i
  have qlog: log Q=∑i,log (1-p i):=Real.log_prod (fun i _=>(pos i).ne')
  have tt (i:I):2*(p i*y i)=p i+p i/(1-p i):=by
    dsimp [y,ratio]
    field_simp [(pos i).ne']
    <;> ring
  have val:2*Y=1+∑i,p i/(1-p i):=by
    simp only [Y,mul_sum,tt,sum_add_distrib,mass]
  have nz:0 < Y:=by
    have h:=sum_nonneg (s:=univ) (fun i _=> div_nonneg (hp i).1 (pos i).le)
    linarith only [val,h]
  have logprod:log (Q*Y)=log Q+log Y:=Real.log_mul q.ne' nz.ne'
  have z:exp (-1) ≤ Q*Y:=(Real.le_log_iff_exp_le (mul_pos q nz)).mp (by linarith only [qlog,jp,c,logprod])
  change 2*exp (-1) ≤ Q*(1+∑i,p i/(1-p i))
  rw [←val]
  linarith only [z,show Q*(2*Y)=2*(Q*Y) by ring]
end ToroidalBernoulliTail
namespace ToroidalMaxMass
open Finset Real ToroidalThreePowerCost ToroidalSignedPairs ToroidalConvexCost
variable {n:ℕ} [NeZero n]
private theorem log_coordinate {u:ℝ} (lo:0 ≤ u) (hi:u<1) :
    log (1-u)≤ -u-u^2/2 := by
  let g (u:ℝ):= -u-u^2/2-log (1-u)
  have derivative (u:ℝ) (lt:u<1) : HasDerivAt g (u^2/(1-u)) u := by
    have pos:=sub_pos.mpr lt
    have h:=(((hasDerivAt_id u).neg.sub (((hasDerivAt_id u).pow 2).div_const 2)).sub
      (((hasDerivAt_id u).const_sub 1).log pos.ne'))
    apply h.congr_deriv
    dsimp
    field_simp
    <;> ring
  have mono:MonotoneOn g (Set.Iio 1):=by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun u=> u^2/(1-u)) (convex_Iio 1)
    · exact fun u hu=>(derivative u hu).continuousAt.continuousWithinAt
    · exact fun u hu=>(derivative u (interior_subset (s:=Set.Iio (1:ℝ)) hu)).hasDerivWithinAt
    · exact fun u hu=> div_nonneg (sq_nonneg _) (sub_pos.mpr (show u<1 from interior_subset (s:=Set.Iio (1:ℝ)) hu)).le
  have h:=mono (show (0:ℝ)∈Set.Iio (1:ℝ) by norm_num) hi lo
  simp [g] at h
  linarith
theorem empty_bound (p:Fin n→ℝ) (h:Fin n) (hp:∀i,0 ≤ p i ∧ p i<1) (mass:(∑i,p i)=1) :
    probability univ p ∅ ≤ (1-p h)*exp (p h-1-(sqMass p-(p h)^2)/2) := by
  classical
  let T := (univ:Finset (Fin n)).erase h
  have ppos (i:Fin n):0<1-p i:=sub_pos.mpr (hp i).2
  have qpos:0<(∏i∈T,(1-p i)):=prod_pos fun i _=> ppos i
  have e1:=univ.add_sum_erase p (mem_univ h)
  have e2:=univ.add_sum_erase (fun i=>(p i)^2) (mem_univ h)
  change p h+(∑i∈T,p i)=_ at e1
  rw [mass] at e1
  change (p h)^2+(∑i∈T,(p i)^2)=sqMass p at e2
  have estimate:=sum_le_sum (s:=T) (fun i _=> log_coordinate (hp i).1 (hp i).2)
  simp only [sum_sub_distrib,sum_neg_distrib,←sum_div] at estimate
  have logs:log (∏i∈T,(1-p i))=∑i∈T,log (1-p i):=Real.log_prod (fun i _=>(ppos i).ne')
  have after: (∏i∈T,(1-p i)) ≤ exp (p h-1-(sqMass p-(p h)^2)/2):=by
    rw [←Real.log_le_log_iff qpos (exp_pos _),Real.log_exp,logs]
    linarith only [estimate,e1,e2]
  simp only [probability,notMem_empty,if_false]
  rw [←univ.mul_prod_erase (fun i=>1-p i) (mem_univ h)]
  exact mul_le_mul_of_nonneg_left after (ppos h).le
theorem cube_lower (p:Fin n→ℝ) (h:Fin n) (hp:∀i,0 ≤ p i ∧ p i<1) (mass:(∑i,p i)=1) :
    max ((sqMass p)^2) ((p h)^3+(sqMass p-(p h)^2)^2/(1-p h)) ≤ cubeMass p := by
  classical
  apply max_le (cube_bound p (fun i=>⟨(hp i).1,(hp i).2.le⟩) mass)
  let T := (univ:Finset (Fin n)).erase h
  let d:=1-p h
  let r:=sqMass p-(p h)^2
  have dp:0 < d:=sub_pos.mpr (hp h).2
  have e1: (∑i∈T,p i)=d:=by have e:=(univ.add_sum_erase p (mem_univ h)).trans mass;dsimp [T,d];linarith only [e]
  have e2: (∑i∈T,(p i)^2)=r:=by
    have e:=univ.add_sum_erase (fun i=>(p i)^2) (mem_univ h)
    dsimp [T,r,sqMass];linarith only [e]
  have e3: (∑i∈T,(p i)^3)=cubeMass p-(p h)^3:=by
    have e:=univ.add_sum_erase (fun i=>(p i)^3) (mem_univ h)
    dsimp [T,cubeMass];linarith only [e]
  have lo:=sum_nonneg (s:=T) (fun i _=> mul_nonneg (hp i).1 (sq_nonneg (d*p i-r)))
  have poly (i:Fin n):p i*(d*p i-r)^2=d^2*(p i)^3-2*d*r*(p i)^2+r^2*p i:=by ring
  simp only [poly,sum_add_distrib,sum_sub_distrib,←mul_sum,e1,e2,e3] at lo
  have prod:0 ≤ d*(d*(cubeMass p-(p h)^3)-r^2):=by nlinarith only [lo]
  have lower:0 ≤ d*(cubeMass p-(p h)^3)-r^2:=nonneg_of_mul_nonneg_right prod dp
  change (p h)^3+r^2/d ≤ _
  have hh:r^2/d ≤ cubeMass p-(p h)^3:=(div_le_iff₀ dp).mpr (by linarith only [lower, mul_comm d (cubeMass p-(p h)^3)])
  linarith only [hh]
theorem small_empty (p:Fin n→ℝ) (h:Fin n) (hp:∀i,0 ≤ p i ∧ p i<1)
    (mass:(∑i,p i)=1) (maxim:∀i,p i ≤ p h) (small:p h ≤ 1/3) :
    probability univ p ∅*(∑i,odds (p i)^2) ≤ (7/9)*sqMass p := by
  have pos:=sub_pos.mpr (hp h).2
  have Spos:0≤ sqMass p:=sum_nonneg fun i _=> sq_nonneg _
  have sqle:(p h)^2≤ sqMass p:=single_le_sum (fun i _=> sq_nonneg (p i)) (mem_univ h)
  have enn:=Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at enn
  have expb:exp (p h-1-(sqMass p-(p h)^2)/2) ≤ 14/27:=by
    calc
      _ ≤ exp (-(2/3)):=Real.exp_le_exp.mpr (by linarith only [small,sqle])
      _ = (exp (2/3))⁻¹:=Real.exp_neg _
      _ ≤ 14/27:=by
        rw [inv_eq_one_div,div_le_iff₀ (exp_pos _)]
        linarith only [enn]
  have q:probability univ p ∅≤(1-p h)*(14/27):=(empty_bound p h hp mass).trans (mul_le_mul_of_nonneg_left expb pos.le)
  have odds' (i:Fin n):odds (p i) ≤ p i/(1-p h):=div_le_div_of_nonneg_left (hp i).1 pos (sub_le_sub_left (maxim i) _)
  have os:(∑i,odds (p i)^2)≤ sqMass p/(1-p h)^2:=by
    unfold sqMass;rw [sum_div];apply sum_le_sum;intro i _
    rw [←div_pow]
    exact pow_le_pow_left₀ (div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le) (odds' i) 2
  have est:=mul_le_mul q os (sum_nonneg fun i _=> sq_nonneg _) (mul_nonneg pos.le (by norm_num))
  apply est.trans
  have cancel:(1-p h)*(14/27)*(sqMass p/(1-p h)^2)=(14/27)*sqMass p/(1-p h):=by field_simp [pos.ne']
  rw [cancel,div_le_iff₀ pos]
  nlinarith only [mul_nonneg Spos (sub_nonneg.mpr small)]
end ToroidalMaxMass
namespace ToroidalFifteen
open Finset ToroidalConvexCost ToroidalThreePowerCost
theorem high_mass {n:ℕ} [NeZero n] (p:Fin n→ℝ) (hp:∀i,0 ≤ p i∧p i ≤ 1) (mass:(∑i,p i)=1)
    (high:27/100≤ sqMass p) : (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200 := by
  classical
  by_cases big:101/300≤ sqMass p
  · exact concentrated p hp mass big
  have lt (i:Fin n) : p i<1 := by
    have sq:=single_le_sum (s:=univ) (f:=fun i=>(p i)^2) (fun i _=> sq_nonneg _) (mem_univ i)
    unfold sqMass at big
    exact lt_of_le_of_ne (hp i).2 (fun eq=> by rw [eq] at sq;linarith)
  let q:=probability (univ:Finset (Fin n)) p
  let Q:=q ∅
  have q0:Q=∏i,(1-p i):=by simp [Q,q,probability]
  have s1 (i:Fin n) : q {i}=Q*(p i/(1-p i)) := by
    have eq:=ToroidalSignedPairs.exact_odds (univ:Finset (Fin n)) {i} (subset_univ _) p lt
    simpa only [prod_singleton,ToroidalSignedPairs.odds] using eq
  have lower:=ToroidalBernoulliTail.odds_low p (fun i=>⟨(hp i).1,lt i⟩) mass
  rw [←q0,mul_add,mul_one,mul_sum] at lower
  simp_rw [←s1] at lower
  let U:Finset (Finset (Fin n)):=univ.image (fun i:Fin n=>({i}:Finset (Fin n)))
  have single:(∑S∈U,q S)=∑i,q {i}:=sum_image (fun _ _ _ _ h=> singleton_injective h)
  let L:=insert (∅:Finset (Fin n)) U
  have outside:(∅:Finset (Fin n))∉U:=by simp [U]
  have probLow:(∑S∈L,q S)=Q+∑i,q {i}:=by rw [sum_insert outside,single]
  have score (S:Finset (Fin n)) : fee S ≤ factorialTwo S.card+(if S∈L then 0 else 1) := by
    by_cases tiny:S.card ≤ 1
    · have z:fee S=0:=rule.small S tiny
      rcases (by omega:S.card=0 ∨ S.card=1) with t|t <;> rw [z,t] <;> split_ifs <;> norm_num [factorialTwo]
    have off:S∉L:=by
      intro h
      rcases mem_insert.mp h with emp|si
      · simp [emp] at tiny
      · obtain ⟨i,_,rfl⟩:=mem_image.mp si
        simp at tiny
    rw [if_neg off]
    by_cases two:S.card=2
    · have b:fee S ≤ 3:=(rule.pair S two).2
      norm_num [two,factorialTwo]
      exact b
    by_cases three:S.card=3
    · have b:fee S ≤ 7:=(rule.triple S three).2
      norm_num [three,factorialTwo]
      exact b
    exact (rule.large S (by omega)).le
  have bound:=expect_mono p hp score
  have fac:=factorial_mean (univ:Finset (Fin n)) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass,one_pow,sub_zero] at fac
  have all: (∑S:Finset (Fin n),q S)=1:=by simpa only [powerset_univ] using mass_prob (univ:Finset (Fin n)) p
  have complement:(∑S:Finset (Fin n),(if S∈L then 0 else 1)*q S)=1-(Q+∑i,q {i}):=by
    have split:=sum_filter_add_sum_filter_not (univ:Finset (Finset (Fin n))) (fun S=> S∈L) q
    simp only [filter_univ_mem,all,probLow] at split
    have eq (S:Finset (Fin n)) : (if S∈L then 0 else 1)*q S=(if S∉L then q S else 0):=by by_cases h:S∈L <;> simp [h]
    simp only [eq,←sum_filter]
    linarith only [split]
  have lowerNum : (147/200:ℝ) ≤ 2*Real.exp (-1) := by
    rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos 1)]
    linarith only [Real.exp_one_lt_d9]
  simp only [ToroidalThreePowerCost.expect,add_mul,sum_add_distrib] at bound
  change (∑S:Finset (Fin n),fee S*q S)≤(∑S:Finset (Fin n),factorialTwo S.card*q S)+
      (∑S:Finset (Fin n),(if S∈L then 0 else 1)*q S) at bound
  unfold sqMass at high
  linarith only [bound,complement,fac,lower,lowerNum,high]
end ToroidalFifteen
namespace ToroidalFifteen
open Finset ToroidalConvexCost ToroidalThreePowerCost ToroidalSignedPairs ToroidalMeanBox
variable {n:ℕ} [NeZero n]
theorem rich_mean (dvd:105∣n) (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1) :
    (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200 := by
  classical
  let S:=sqMass p
  by_cases high:27/100 ≤ S
  · exact high_mass p hp mass high
  have slow:S ≤ 27/100:=le_of_lt (lt_of_not_ge high)
  have low (i:Fin n):(p i)^2 ≤ S:=single_le_sum (fun j _=> sq_nonneg (p j)) (mem_univ i)
  have less (i:Fin n):p i<1:=by
    by_contra! bad
    have ge:=pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) bad 2
    linarith only [low i,slow,ge]
  have pp (i:Fin n):0 ≤ p i ∧ p i<1:=⟨(hp i).1,less i⟩
  obtain ⟨h,_,big⟩:=univ.exists_max_image p (univ_nonempty (α:=Fin n))
  have top (i:Fin n):p i ≤ p h:=big i (mem_univ i)
  let a:=p h
  let Q:=probability univ p ∅
  by_cases small:a ≤ 1/3
  · have pair:=ToroidalFullTriple.combined_small dvd p pp (fun i=>(top i).trans small)
    let V:=∑i,odds (p i)^2
    change spending p ≤ S+Q*((23/126)*V) at pair
    have empty:=ToroidalMaxMass.small_empty p h pp mass top small
    change Q*V≤(7/9)*S at empty
    have debit:spending p-S≤(23/162)*S:=by nlinarith only [pair,empty]
    have gap:=gap_of_spending p hp mass (1/2) le_rfl (fun i=>(top i).trans (small.trans (by norm_num)))
    have cube:=cube_bound p hp mass
    change S^2 ≤ cubeMass p at cube
    change (1-1/2)*S/4+(1-3*S+2*cubeMass p)/120-3*(spending p-S)/4 ≤ _ at gap
    nlinarith only [gap,cube,debit,sq_nonneg (S-7/36)]
  · let b:=min a (Real.sqrt (S-a^2))
    let R:=(S-a^2)/(1-b)^2
    let x:=odds a
    let losses:=L5 x R+Ls a b x R+L3 a b x R+L2 a b x R
    let Qmax:=(1-a)*Real.exp (a-1-(S-a^2)/2)
    let Cmin:=max (S^2) (a^3+(S-a^2)^2/(1-a))
    let v:=max a (1/2)
    have an:0 ≤ a:=(hp h).1
    have aup:a ≤ 52/100:=by
      by_contra! bad
      have ge:=pow_le_pow_left₀ (by norm_num : 0≤(52/100:ℝ)) bad.le 2
      change (52/100:ℝ)^2≤(p h)^2 at ge
      linarith only [low h,slow,ge]
    have bn:0 ≤ b:=le_min an (Real.sqrt_nonneg _)
    have ba:b ≤ a:=min_le_left ..
    have rn:0 ≤ R:=div_nonneg (sub_nonneg.mpr (low h)) (sq_nonneg _)
    have xn:0 ≤ x:=div_nonneg an (sub_pos.mpr (less h)).le
    have nn:0 ≤ losses:=cost_nonneg an bn ba (less h) xn rn
    have cube:Cmin ≤ cubeMass p:=ToroidalMaxMass.cube_lower p h pp mass
    have empty:Q ≤ Qmax:=ToroidalMaxMass.empty_bound p h pp mass
    have budget:=ToroidalFullTriple.combined dvd p h pp top
    change spending p ≤ S+Q*losses at budget
    have paid:spending p-S ≤ Qmax*losses:=(show spending p-S ≤ Q*losses by linarith only [budget]).trans (mul_le_mul_of_nonneg_right empty nn)
    have gap:=gap_of_spending p hp mass v (le_max_right ..) (fun i=>(top i).trans (le_max_left ..))
    have cert:=certified a S (le_of_lt (lt_of_not_ge small)) aup (low h) slow
    change 1/200≤(1-v)*S/4+(1-3*S+2*Cmin)/120-3*Qmax*losses/4 at cert
    change (1-v)*S/4+(1-3*S+2*cubeMass p)/120-3*(spending p-S)/4 ≤ _ at gap
    nlinarith only [cube,paid,gap,cert]
end ToroidalFifteen
namespace ToroidalPadding
open Finset ToroidalConvexCost
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
noncomputable def pad (e:I↪J) (p:I→ℝ) : J→ℝ := Function.extend e p (fun _=>0)
private theorem inside (e:I↪J) (p:I→ℝ) (i:I) : pad e p (e i)=p i :=
  e.injective.extend_apply p _ i
private theorem outside (e:I↪J) (p:I→ℝ) (j:J) (h:j∉univ.map e) : pad e p j=0 := by
  apply Function.extend_apply'
  rintro ⟨i,rfl⟩
  exact h (mem_map_of_mem e (mem_univ i))
theorem bounds (e:I↪J) (p:I→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (j:J) : 0 ≤ pad e p j ∧ pad e p j ≤ 1 := by
  by_cases member:j∈univ.map e
  · obtain ⟨i,_,rfl⟩:=mem_map.mp member
    simpa only [inside] using hp i
  · simp [outside e p j member]
theorem total (e:I↪J) (p:I→ℝ) : (∑j,pad e p j)=∑i,p i := by
  have eq:=sum_subset (s₁:=univ.map e) (s₂:=univ) (f:=pad e p) (subset_univ _) (fun j _ hj=> outside e p j hj)
  simpa only [sum_map,inside] using eq.symm
theorem probability_map (e:I↪J) (p:I→ℝ) (S:Finset I) :
    probability univ (pad e p) (S.map e)=probability univ p S := by
  classical
  let f (j:J):=if j∈S.map e then pad e p j else 1-pad e p j
  have eq:=prod_subset (s₁:=univ.map e) (s₂:=univ) (f:=f) (subset_univ _) (fun j _ hj=> by
    have off:j∉S.map e:=fun h=> hj (Finset.map_subset_map.mpr (subset_univ S) h)
    simp only [f,if_neg off,outside e p j hj,sub_zero])
  change (∏j,f j)=_
  rw [←eq,prod_map]
  simp [f,inside,probability]
theorem expectation (e:I↪J) (p:I→ℝ) (v:Finset I→ℝ) (w:Finset J→ℝ) (agree:∀S,w (S.map e)=v S) :
    (∑T:Finset J,w T*probability univ (pad e p) T)=∑S:Finset I,v S*probability univ p S := by
  classical
  let E : Finset I ↪ Finset J:=⟨fun S=> S.map e,map_injective e⟩
  let f (T:Finset J):=w T*probability univ (pad e p) T
  have zero (T:Finset J) (off:T∉univ.map E) : f T=0 := by
    have ex:∃j∈T,j∉univ.map e:=by
      by_contra! all
      let S:Finset I:=univ.filter (fun i=> e i∈T)
      apply off
      refine mem_map.mpr ⟨S,mem_univ _,?_⟩
      change S.map e=T
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩:=mem_map.mp hj
        exact (mem_filter.mp hi).2
      · intro hj
        obtain ⟨i,_,rfl⟩:=mem_map.mp (all j hj)
        exact mem_map_of_mem e (mem_filter.mpr ⟨mem_univ _,hj⟩)
    obtain ⟨j,hj,absent⟩:=ex
    have z:probability univ (pad e p) T=0:=by
      apply prod_eq_zero (mem_univ j)
      simp [hj,outside e p j absent]
    simp [f,z]
  change (∑T:Finset J,f T)=_
  rw [←sum_subset (s₁:=univ.map E) (s₂:=univ) (f:=f) (subset_univ _) (fun T _ h=> zero T h),sum_map]
  apply sum_congr rfl
  intro S _
  change w (S.map e)*probability univ (pad e p) (S.map e)=_
  rw [agree,probability_map]
end ToroidalPadding
namespace ToroidalFifteen
open Finset ToroidalConvexCost ToroidalMixedPowerCost ToroidalElevenCost ToroidalSevenCost ToroidalFiveCost
open scoped Classical
variable {n m:ℕ} [NeZero n] [NeZero m]
private theorem order_map (f:Fin n→+Fin m) (inj:Function.Injective f) (e:Fin n↪Fin m)
    (fe:∀x,e x=f x) (S:Finset (Fin n)) (r:ℕ) : HasOrder (S.map e) r ↔ HasOrder S r := by
  constructor
  · rintro ⟨a,ha,b,hb,eq⟩
    obtain ⟨x,hx,rfl⟩:=mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hb
    exact ⟨x,hx,y,hy,by rwa [fe,fe,←map_sub,addOrderOf_injective f inj] at eq⟩
  · rintro ⟨x,hx,y,hy,ord⟩
    exact ⟨_,mem_map_of_mem e hx,_,mem_map_of_mem e hy,by rw [fe,fe,←map_sub,addOrderOf_injective f inj,ord]⟩
private theorem progression_map (f:Fin n→+Fin m) (inj:Function.Injective f) (e:Fin n↪Fin m)
    (fe:∀x,e x=f x) (S:Finset (Fin n)) : Progression (S.map e) ↔ Progression S := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,neq,eq⟩
    obtain ⟨x,hx,rfl⟩:=mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hb
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hc
    exact ⟨x,hx,y,hy,z,hz,fun h=> neq (congrArg e h),inj (by simp only [map_add]; simpa only [fe] using eq)⟩
  · rintro ⟨x,hx,y,hy,z,hz,neq,eq⟩
    exact ⟨_,mem_map_of_mem e hx,_,mem_map_of_mem e hy,_,mem_map_of_mem e hz,e.injective.ne neq,
      by simpa only [fe,←map_add,eq]⟩
private theorem killed_map (f:Fin n→+Fin m) (inj:Function.Injective f) (e:Fin n↪Fin m)
    (fe:∀x,e x=f x) (S:Finset (Fin n)) (r:ℕ) :
    (∀x∈S.map e,∀y∈S.map e,r•(x-y)=0) ↔ (∀x∈S,∀y∈S,r•(x-y)=0) := by
  simp only [forall_mem_map,fe,←map_sub,←map_nsmul]
  constructor
  · intro h x hx y hy
    apply inj
    simpa using h x hx y hy
  · intro h x hx y hy
    rw [h x hx y hy,map_zero]
private theorem fifteen_map (f:Fin n→+Fin m) (inj:Function.Injective f) (e:Fin n↪Fin m)
    (fe:∀x,e x=f x) (S:Finset (Fin n)) : Bad15 (S.map e) ↔ Bad15 S := by
  constructor
  · rintro ⟨z,d,ord,shape⟩
    have hz:z∈S.map e:=by simp [shape]
    have hd:z+d∈S.map e:=by simp [shape]
    obtain ⟨x,hx,xz⟩:=mem_map.mp hz
    obtain ⟨y,hy,yd⟩:=mem_map.mp hd
    rw [fe] at xz yd
    have diff:f (y-x)=d:=by rw [map_sub,yd,xz,add_sub_cancel_left]
    refine ⟨x,y-x,by rwa [←addOrderOf_injective f inj,diff],?_⟩
    apply (map_injective e)
    rw [shape]
    simp only [map_insert,map_singleton,fe,map_add,map_nsmul,xz,diff]
  · rintro ⟨x,d,ord,rfl⟩
    refine ⟨f x,f d,by rw [addOrderOf_injective f inj,ord],?_⟩
    simp only [map_insert,map_singleton,fe,map_add,map_nsmul]
theorem fee_map (f:Fin n→+Fin m) (inj:Function.Injective f) (S:Finset (Fin n)) :
    fee (S.map (⟨f,inj⟩:Fin n↪Fin m))=fee S := by
  let e:Fin n↪Fin m:=⟨f,inj⟩
  have fe (x:Fin n) : e x=f x:=rfl
  have ord:=order_map f inj e fe S
  have prog:=progression_map f inj e fe S
  have all:=killed_map f inj e fe S
  have bad:=fifteen_map f inj e fe S
  have po:pairOrder (S.map e)=pairOrder S:=by
    simp only [pairOrder,sup_map,Function.comp_def,fe,←map_sub,addOrderOf_injective f inj]
  have exmap : Exceptional (S.map e) ↔ Exceptional S := by simp only [Exceptional,ord]
  change fee (S.map e)=fee S
  simp only [fee,ToroidalSevenCost.fee,ToroidalElevenCost.fee,ToroidalWideTripleCost.fee,ToroidalMixedPowerCost.fee,
    Bad11,All11,ToroidalSevenCost.Bad,All10,exmap,card_map,ord,prog,all,bad,po]
  all_goals split_ifs <;> rfl
theorem unpad (rich:∀k:ℕ,∀[NeZero k], 105∣k → ∀p:Fin k→ℝ,(∀i,0 ≤ p i ∧ p i ≤ 1) → (∑i,p i)=1 →
      (∑S:Finset (Fin k),fee S*probability univ p S) ≤ 199/200)
    (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1) :
    (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200 := by
  let f:Fin n→+Fin (n*105):=ToroidalPrimeLane.stride
  have inj:Function.Injective f:=fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  let e:Fin n↪Fin (n*105):=⟨f,inj⟩
  have h:=rich (n*105) (dvd_mul_left ..) (ToroidalPadding.pad e p) (ToroidalPadding.bounds e p hp)
    ((ToroidalPadding.total e p).trans mass)
  rw [ToroidalPadding.expectation e p fee fee (fee_map f inj)] at h
  exact h
end ToroidalFifteen
namespace ToroidalFifteen
open Finset ToroidalConvexCost
theorem universal_mean {n:ℕ} [NeZero n] (p:Fin n→ℝ) (hp:∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1) :
    (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200 :=
  unpad (fun _ _=> rich_mean) p hp mass
end ToroidalFifteen
end RoughN55
namespace ToroidalR7Price
open Finset
open scoped Classical
noncomputable def value {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  let o:=fun (S:Finset (Fin n)) (k:ℕ) => ∃x∈S,∃y∈S,addOrderOf (x-y)=k
  let c:=fun (S:Finset (Fin n)) (k:ℕ) => ∀x∈S,∀y∈S,k•(x-y)=0
  let ap:=fun (S:Finset (Fin n)) => ∃x∈S,∃y∈S,∃z∈S,x≠z ∧ x+z=y+y
  let f:=fun (S:Finset (Fin n)) => let q:=S.sup (fun x=>S.sup (fun y=>addOrderOf (y-x)))
    if S.card=2 then (q:ℝ)/((q/2:ℕ):ℝ)
    else if S.card=3 ∧ ((∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3•d}) ∨ (c S 10 ∧ o S 5)) then 5
    else if S.card=3 then (if c S 7 ∧ ¬ap S then 7 else if c S 11 ∧ ¬ap S then 11/2 else if o S 2 ∧ o S 3 then 6 else 19/4)
    else if S.card≤1 then 0 else (S.card:ℝ)^2-S.card+1
  f S
private theorem compare_ite {p q : Prop} [Decidable p] [Decidable q] {a b c d:ℝ}
    (eq : p ↔ q) (yes : a=c) (no : b=d) : (if p then a else b) = (if q then c else d) := by
  by_cases h:p
  · simp only [if_pos h,if_pos (eq.mp h),yes]
  · simp only [if_neg h,if_neg (fun hq=>h (eq.mpr hq)),no]

theorem agrees {n:ℕ} [NeZero n] (S:Finset (Fin n)) : value S=RoughN55.ToroidalFifteen.fee S := by
  classical
  simp only [value,RoughN55.ToroidalFifteen.fee,RoughN55.ToroidalFifteen.pairOrder,RoughN55.ToroidalFifteen.Bad15,
    RoughN55.ToroidalSevenCost.fee,RoughN55.ToroidalSevenCost.Bad,RoughN55.ToroidalElevenCost.fee,RoughN55.ToroidalElevenCost.Bad11,
    RoughN55.ToroidalElevenCost.All11,RoughN55.ToroidalElevenCost.Progression,RoughN55.ToroidalWideTripleCost.fee,
    RoughN55.ToroidalMixedPowerCost.fee,RoughN55.ToroidalMixedPowerCost.HasOrder,RoughN55.ToroidalMixedPowerCost.Exceptional,
    RoughN55.ToroidalFiveCost.All10,RoughN55.ToroidalConvexCost.factorialTwo]
  by_cases two : S.card=2 <;> by_cases three : S.card=3 <;>
    simp only [two,three,show ¬(3:ℕ)=2 by decide,show ¬(2:ℕ)=3 by decide,and_false,false_and,true_and,and_true,if_true,if_false]
  all_goals repeat' first | rfl | exact Iff.rfl | apply compare_ite
  all_goals split <;> symm <;> first | (apply if_pos; assumption) | (apply if_neg; assumption)
end ToroidalR7Price

open Finset
theorem OMA.solution : OMA.R_mo_271115_R8_H2_R1.H2 := by
  classical
  intro n inst
  change ∀p:Fin n→ℝ,(∀i,0≤p i ∧ p i≤1) → (∑i,p i)=1 →
    (∑S:Finset (Fin n),ToroidalR7Price.value S*(∏i,if i∈S then p i else 1-p i))≤199/200
  intro p hp mass
  simpa only [ToroidalR7Price.agrees,RoughN55.ToroidalConvexCost.probability] using RoughN55.ToroidalFifteen.universal_mean p hp mass
