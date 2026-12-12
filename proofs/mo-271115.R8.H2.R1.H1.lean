import OMAReductions.R_mo_271115_R8_H2_R1
import Mathlib

/-! Eventual one-shuffle column transversals on all cyclic board sides.
Credit: @Katsurado
-/
namespace RoughN55
namespace ToroidalGapMoment
open Finset
noncomputable def mean {I : Type*} [Fintype I] (f : I→ℝ) : ℝ :=
  (∑i,f i)/(Fintype.card I:ℝ)
theorem mean_const {I : Type*} [Fintype I] [Nonempty I] (a : ℝ) :
    mean (fun _:I=> a)=a := by
  have pos : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  simp [mean,pos.ne']
theorem mean_mono {I : Type*} [Fintype I] {f g : I→ℝ} (h : ∀i,f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _=> h i)) (Nat.cast_nonneg _)
theorem mean_sum {I J : Type*} [Fintype I] [DecidableEq J] (s : Finset J) (f : I→J→ℝ) :
    mean (fun i=>∑j∈s,f i j)=∑j∈s,mean (fun i=> f i j) := by
  dsimp only [mean];rw [sum_comm,sum_div]
theorem mean_mul_right {I : Type*} [Fintype I] (f : I→ℝ) (a : ℝ) :
    mean (fun i=> f i*a)=mean f*a := by
  unfold mean;rw [←sum_mul];ring
private theorem transpose {I J : Type*} [Fintype I] [Fintype J] (f : I→J→ℝ) :
    mean (fun i=> mean (f i))=mean (fun j=> mean (fun i=> f i j)) := by
  dsimp only [mean];rw [←sum_div,←sum_div,sum_comm];ring
def kick {I G : Type*} [DecidableEq I] [Zero G] (i : I) (z : G) (j : I) : G :=
  if j=i then z else 0
theorem factor {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G] [AddCommGroup G]
    (i j : I) (ji : j≠i) (f : G→ℝ) (h : (I→G)→ℝ)
    (off : ∀v a,h (v+kick i a)=h v) :
    mean (fun v : I→G=> f (v j-v i)*h v)=mean f*mean h := by
  classical
  let F (v : I→G):=f (v j-v i)*h v
  have shifted (a : G) : mean F=mean (fun v:I→G=> f ((v j-v i)-a)*h v) := by
    unfold mean
    congr 1
    rw [←Equiv.sum_comp (Equiv.addRight (kick i a)) F]
    apply sum_congr rfl;intro v _
    change f ((v+kick i a) j-(v+kick i a) i)*h (v+kick i a)=_
    rw [off];congr 2
    simp [Pi.add_apply,kick,ji,sub_sub]
  have inner (v : I→G) : mean (fun a:G=> f ((v j-v i)-a)*h v)=mean f*h v := by
    rw [mean_mul_right]
    congr 1
    unfold mean
    congr 1
    exact (Equiv.subLeft (v j-v i)).sum_comp f
  calc
    mean F = mean (fun _:G=> mean F) := (mean_const _).symm
    _ = mean (fun a:G=> mean (fun v:I→G=> f ((v j-v i)-a)*h v)) :=
      congrArg mean (funext shifted)
    _ = mean (fun v:I→G=> mean (fun a:G=> f ((v j-v i)-a)*h v)) := transpose _
    _ = mean (fun v:I→G=> h v*mean f) := congrArg mean (funext fun v=>(inner v).trans (mul_comm ..))
    _ = _ := (mean_mul_right _ _).trans (mul_comm ..)
end ToroidalGapMoment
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
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def rowShape (A : G→Finset G) (v : G→G) (y : G) := univ.filter (fun i=> y-v i∈A i)
noncomputable def density (A : G→Finset G) (i : G) : ℝ := (A i).card/(Fintype.card G:ℝ)
private theorem count_shape (A : G→Finset G) (y : G) (s : Finset G) :
    (univ.filter (fun v:G→G=> rowShape A v y=s)).card =
      ∏i,if i∈s then (A i).card else Fintype.card G-(A i).card := by
  classical
  let yes (i:G):=univ.filter (fun z:G=> y-z∈A i)
  have eqCard (i:G) : (yes i).card=(A i).card := by
    rw [show yes i=univ.filter (fun z:G=> y-z∈A i) from rfl,card_filter]
    change (∑z,(fun x:G=> if x∈A i then 1 else 0) ((Equiv.subLeft y) z))=_
    rw [(Equiv.subLeft y).sum_comp (fun x:G=> if x∈A i then (1:ℕ) else 0)];simp
  let choices (i:G):=if i∈s then yes i else (yes i)ᶜ
  have eq : univ.filter (fun v : G→G=> rowShape A v y=s)=Fintype.piFinset choices := by
    ext v
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,Finset.ext_iff]
    apply forall_congr';intro i
    by_cases hit:i∈s <;> simp [hit,rowShape,choices,yes]
  rw [eq,Fintype.card_piFinset]
  apply prod_congr rfl;intro i _
  by_cases hit:i∈s <;> simp [choices,hit,eqCard,card_compl]
theorem row_law (A : G→Finset G) (y : G) (w : Finset G→ℝ) :
    mean (fun v:G→G=> w (rowShape A v y)) =
      ∑s,w s*ToroidalConvexCost.probability univ (density A) s := by
  classical
  let D : ℝ := Fintype.card (G→G)
  let N : ℝ := Fintype.card G
  have pn : 0 < N := by dsimp [N];exact_mod_cast Fintype.card_pos
  have pd : 0 < D := by dsimp [D];exact_mod_cast Fintype.card_pos
  have prob (s : Finset G) :
      (((univ.filter (fun v:G→G=> rowShape A v y=s)).card:ℝ))=
        D*ToroidalConvexCost.probability univ (density A) s := by
    rw [count_shape]
    have dimension : D=∏_i:G,N := by simp [D,N]
    rw [dimension,ToroidalConvexCost.probability,←prod_mul_distrib,Nat.cast_prod]
    apply prod_congr rfl;intro i _
    by_cases h:i∈s <;> simp [h,density,N,Nat.cast_sub (card_le_univ (A i))] <;> field_simp
  have split (v : G→G) : w (rowShape A v y) = ∑s:Finset G,if rowShape A v y=s then w s else 0 := by simp
  unfold mean
  simp_rw [split]
  rw [sum_comm,sum_div]
  apply sum_congr rfl;intro s _
  have hs : (∑v:G→G,if rowShape A v y=s then w s else 0)=
      ((univ.filter (fun v:G→G=> rowShape A v y=s)).card:ℝ)*w s := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  rw [hs,prob]
  change (D*_*w s)/D=_
  field_simp
theorem all_rows (A : G→Finset G) (w : Finset G→ℝ) :
    mean (fun v:G→G=>∑y,w (rowShape A v y)) =
      (Fintype.card G:ℝ)*∑s,w s*ToroidalConvexCost.probability univ (density A) s := by
  rw [mean_sum];simp only [row_law,sum_const,card_univ,nsmul_eq_mul]
theorem density_range (A : G→Finset G) (i : G) : 0 ≤ density A i ∧ density A i ≤ 1 := by
  have pos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_one pos).mpr (by exact_mod_cast card_le_univ (A i))⟩
theorem density_total (A : G→Finset G) (mass : (∑i,(A i).card)=Fintype.card G) :
    (∑i,density A i)=1 := by
  simp only [density,←sum_div,←Nat.cast_sum,mass]
  have pos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact div_self pos.ne'
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem vacancy (B : Finset I) (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) :
    1-∑i∈B,p i≤∏i∈B,(1-p i) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert i B hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have h:=mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp i).2)
    nlinarith only [h,mul_nonneg (hp i).1 (sum_nonneg (s:=B) (fun j _=>(hp j).1))]
private theorem small_exp (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1/2) :
    Real.exp ((-2*Real.log 2)*z) ≤ 1-z := by
  have h:=convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-Real.log 2))
    (by linarith only [hi] : 0 ≤ 1-2*z) (by positivity : 0 ≤ 2*z) (by ring : 1-2*z+2*z=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  rw [show (-2*Real.log 2)*z=2*z*(-Real.log 2) by ring]
  exact h.trans_eq (by ring)
private theorem single_sum (p : I→ℝ) :
    (∑s : Finset I,(if s.card=1 then (1:ℝ) else 0)*probability univ p s)=
      ∑i,p i*∏j∈univ.erase i,(1-p j) := by
  classical
  have one (i : I) : probability univ p {i}=p i*∏j∈univ.erase i,(1-p j) := by
    unfold probability
    rw [←univ.mul_prod_erase (fun j=> if j∈({i}:Finset I) then p j else 1-p j) (mem_univ i)]
    simp only [mem_singleton];congr 1;exact prod_congr rfl (fun j hj=> if_neg (mem_erase.mp hj).1)
  have term (s : Finset I) : (if s.card=1 then (1:ℝ) else 0)*probability univ p s=
      ∑i:I,if s={i} then probability univ p {i} else 0 := by
    by_cases hs:s.card=1
    · obtain ⟨i,rfl⟩:=card_eq_one.mp hs;simp
    · have ne (i:I) : s≠{i} := fun eq=> hs (by simp [eq])
      simp [hs,ne]
  simp_rw [term]
  rw [sum_comm];simp [one]
theorem singleton_probability (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑i,p i)=1) :
    1/4≤∑s : Finset I,(if s.card=1 then (1:ℝ) else 0)*probability univ p s := by
  classical
  rw [single_sum]
  let q (i:I):=∏j∈univ.erase i,(1-p j)
  have nn (i:I) : 0 ≤ q i := prod_nonneg (fun j _=> sub_nonneg.mpr (hp j).2)
  by_cases big:∃i,1/2 ≤ p i
  · obtain ⟨i,ge⟩:=big
    have h1:=(univ.add_sum_erase p (mem_univ i)).trans mass
    have h2:=vacancy (univ.erase i) p hp
    have vd : p i ≤ q i := by dsimp [q];linarith only [h1,h2]
    have contribution:=(single_le_sum (f:=fun l=> p l*q l) (fun l _=> mul_nonneg (hp l).1 (nn l)) (mem_univ i))
    change 1/4≤∑i,p i*q i
    exact (by nlinarith only [mul_nonneg (by linarith : 0 ≤ p i-1/2) (by linarith only [ge] : 0 ≤ p i+1/2),
      mul_le_mul_of_nonneg_left vd (hp i).1] : (1:ℝ)/4 ≤ p i*q i).trans contribution
  · have localExp (i:I) : Real.exp ((-2*Real.log 2)*p i) ≤ 1-p i :=
      small_exp _ (hp i).1 (le_of_not_ge (fun h=> big ⟨i,h⟩))
    have mult:=(prod_le_prod (s:=(univ:Finset I)) (fun i _=>(Real.exp_pos _).le) (fun i _=> localExp i))
    rw [←Real.exp_sum,←mul_sum,mass,mul_one] at mult
    have expEq : Real.exp (-2*Real.log 2)=1/4 := by
      rw [show -2*Real.log 2 = -(Real.log 2+Real.log 2) by ring, Real.exp_neg,Real.exp_add,
        Real.exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [expEq] at mult
    have all (i:I) : (∏j,(1-p j)) ≤ q i := by
      rw [←univ.mul_prod_erase (fun j=>1-p j) (mem_univ i)]
      change (1-p i)*q i ≤ q i
      nlinarith only [mul_nonneg (hp i).1 (nn i)]
    calc
      _ ≤ ∏j,(1-p j) := mult
      _ = ∑i,p i*(∏j,(1-p j)) := by rw [←sum_mul,mass,one_mul]
      _ ≤ _ := sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (all i) (hp i).1)
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def singletonRows (A : G→Finset G) (v : G→G) : ℕ :=
  (univ.filter (fun y=>(rowShape A v y).card=1)).card
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem generating (M : Finset I) (p : I→ℝ) (r : ℕ) :
    ToroidalConvexCost.mean M p (fun j=>(2:ℝ)^j) r=2^r*∏i∈M,(1+p i) := by
  induction M using Finset.induction_on generalizing r with
  | empty => simp [ToroidalConvexCost.mean,ToroidalConvexCost.probability]
  | insert i M hi ih =>
    rw [ToroidalConvexCost.insert_mean M i hi,ih,ih,prod_insert hi,pow_succ];ring
private theorem tail_power (r : ℕ) (hr : 65 ≤ r) : 3*5120*64*r^2 ≤ 2^r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have sq : (r+1)^2 ≤ 2*r^2 := by
      have h:=Nat.mul_le_mul_right r (show 3 ≤ r by omega)
      nlinarith only [h,hr]
    calc
      _ ≤ 3*5120*64*(2*r^2) := Nat.mul_le_mul_left _ sq
      _ = (3*5120*64*r^2)*2 := by ring
      _ ≤ 2^r*2 := Nat.mul_le_mul_right 2 ih
      _ = _ := (pow_succ ..).symm
theorem large_probability (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑i,p i)=1) :
    (∑s:Finset I,((if 64 < s.card then s.card^2 else 0:ℕ):ℝ)*ToroidalConvexCost.probability univ p s)≤
      1/(5120*64) := by
  have gf:=generating (univ:Finset I) p 0
  simp only [ToroidalConvexCost.mean,powerset_univ,zero_add,pow_zero,one_mul] at gf
  have prod : (∏i,(1+p i))≤∏i,Real.exp (p i) := prod_le_prod
    (fun i _=> by linarith only [(hp i).1]) (fun i _=> by linarith only [Real.add_one_le_exp (p i)])
  rw [←Real.exp_sum,mass] at prod
  let w (s:Finset I) : ℝ := ((if 64 < s.card then s.card^2 else 0:ℕ):ℝ)
  have bound (s : Finset I) : (3*5120*64:ℝ)*w s≤(2:ℝ)^s.card := by
    dsimp only [w]
    by_cases big:64 < s.card
    · rw [if_pos big];exact_mod_cast tail_power s.card big
    · simp only [if_neg big,Nat.cast_zero,mul_zero];exact pow_nonneg (by norm_num) _
  have positive (s:Finset I) : 0 ≤ ToroidalConvexCost.probability univ p s := by
    apply prod_nonneg;intro i _
    split <;> first | exact (hp i).1 | exact sub_nonneg.mpr (hp i).2
  have all:=sum_le_sum (s:=univ) (fun s _=> mul_le_mul_of_nonneg_right (bound s) (positive s))
  simp only [mul_assoc,←mul_sum] at all
  rw [gf] at all
  change (∑s,w s*ToroidalConvexCost.probability univ p s) ≤ _
  linarith only [all,prod,Real.exp_one_lt_d9]
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def largeSquare (A : G→Finset G) (v:G→G) : ℕ :=
  ∑y,if 64<(rowShape A v y).card then (rowShape A v y).card^2 else 0
end ToroidalGapMoment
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
def fee6 (r : ℕ) := if r ≤ 1 then 0 else if r=2 then 5 else 2*(r*(r-1)+1)
def fee13 (r : ℕ) := if r ≤ 1 then 0 else if r=2 then 2 else r*(r-1)+1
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
noncomputable def price (E : Finset (I × I)) (s : Finset I) : ℝ :=
  if s.card ≤ 1 then 0 else if s.card ≤ 64 then
    64/63 * (1 + (s.card.choose 2 : ℝ) + badCount E s)
  else 1 + (s.card : ℝ) * ((s.card : ℝ) - 1)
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
omit [Fintype I] in
private theorem linear (M : Finset I) (p : I → ℝ) (r : ℕ) :
    mean M p (fun k => (k:ℝ)) r = r + ∑ i ∈ M, p i := by
  induction M using Finset.induction_on generalizing r with
  | empty => simp [mean,probability]
  | insert i M hi ih =>
    rw [insert_mean M i hi,ih,ih,sum_insert hi]
    push_cast
    ring
private def multi (k : ℕ) : ℝ := if 2 ≤ k then 1 else 0
private def single (k : ℕ) : ℝ := if k = 1 then 1 else 0
private def tail (k : ℕ) : ℝ := ((if 64 < k then k^2 else 0 : ℕ) : ℝ)
private theorem multi_bound (p : I → ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑ i,p i) = 1) :
    (∑ s : Finset I, multi s.card * probability univ p s) ≤ 3/8 := by
  have point (k:ℕ) : 2 * multi k + single k ≤ k := by
    by_cases lo : 2 ≤ k
    · have ne : k ≠ 1 := by omega
      simp only [multi,single,if_pos lo,if_neg ne,mul_one,add_zero]
      exact_mod_cast lo
    · have h : k ≤ 1 := by omega
      interval_cases k <;> norm_num [multi,single]
  have h := sum_le_sum (s:=(univ:Finset (Finset I))) (fun s _ =>
    mul_le_mul_of_nonneg_right (point s.card) (nonneg univ p hp s))
  simp only [add_mul, mul_assoc, sum_add_distrib, ←mul_sum] at h
  have lm := linear (univ:Finset I) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass] at lm
  have one := ToroidalGapMoment.singleton_probability p hp mass
  change 1/4 ≤ ∑ s : Finset I, single s.card * probability univ p s at one
  linarith only [h,lm,one]
private theorem pairs_exact (p : I → ℝ) (mass : (∑ i,p i) = 1) :
    (∑ s : Finset I, (s.card.choose 2 : ℝ) * probability univ p s) = (1/2)*(1-∑ i,(p i)^2) := by
  have h := factorial_mean (univ:Finset I) p 0
  simp only [mean,powerset_univ,zero_add,Nat.cast_zero,mass,one_pow,sub_zero] at h
  have form (k:ℕ) : (k.choose 2:ℝ) = (1/2) * factorialTwo k := by
    rw [Nat.cast_choose_two]
    unfold factorialTwo
    ring
  simp only [form,mul_assoc,←mul_sum,h]
omit [Fintype I] in
private theorem price_bound (E : Finset (I × I)) (s : Finset I) :
    price E s ≤ 64/63 * (multi s.card + (s.card.choose 2:ℝ) + badCount E s + tail s.card) := by
  unfold price multi tail
  by_cases small : s.card ≤ 1
  · rw [if_pos small]
    positivity
  have two : 2 ≤ s.card := by omega
  rw [if_neg small,if_pos two]
  by_cases medium : s.card ≤ 64
  · simp [medium,not_lt.mpr medium]
  · rw [if_neg medium,if_pos (lt_of_not_ge medium),Nat.cast_pow, Nat.cast_choose_two]
    have b : 0 ≤ (badCount E s:ℝ) := Nat.cast_nonneg _
    have r : 2 ≤ (s.card:ℝ) := by exact_mod_cast two
    nlinarith only [b,r,sq_nonneg (s.card:ℝ)]
theorem expected_refined (p : I → ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑ i,p i) = 1)
    (E : Finset (I × I)) (distinct : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ s : Finset I, price E s * probability univ p s) ≤
      64/63 * (7/8 + delta E p - (∑ i,(p i)^2)/2 + 1/(5120*64)) := by
  have h := sum_le_sum (s := (univ:Finset (Finset I))) (fun s _ =>
    mul_le_mul_of_nonneg_right (price_bound E s) (nonneg univ p hp s))
  simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum,bad_mean p E distinct] at h
  have ht := ToroidalGapMoment.large_probability p hp mass
  change (∑ s : Finset I,tail s.card * probability univ p s) ≤ _ at ht
  linarith only [h,ht,multi_bound p hp mass,pairs_exact p mass]
theorem expected (p : I → ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (mass : (∑ i,p i) = 1)
    (E : Finset (I × I)) (distinct : ∀ e ∈ E, e.1 ≠ e.2) :
    (∑ s : Finset I, price E s * probability univ p s) ≤
      64/63 * (7/8 + delta E p + 1/(5120*64)) := by
  have squares : 0 ≤ ∑ i, (p i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [squares,expected_refined p hp mass E distinct]
end ToroidalUniformPrice
namespace ToroidalUniformPrice
open Finset ToroidalGapMoment
private theorem choose_le {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (b : ℝ)
    (h : ToroidalGapMoment.mean f ≤ b) : ∃ i, f i ≤ b := by
  classical
  have pos : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have h' := (div_le_iff₀ pos).mp h
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le (s := (univ:Finset I)) (f := f)
    (g := fun _ => b) univ_nonempty (by simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm b] using h')
  exact ⟨i,hi⟩
theorem shifts {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] (A : G → Finset G)
    (mass : (∑ i,(A i).card) = Fintype.card G) (E : Finset (G × G))
    (distinct : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ v : G → G, (∑ y, price E (rowShape A v y)) ≤
      Fintype.card G * (64/63 * (7/8 + delta E (density A) + 1/(5120*64))) := by
  apply choose_le
  rw [all_rows]
  exact mul_le_mul_of_nonneg_left (expected (density A) (density_range A)
    (density_total A mass) E distinct) (Nat.cast_nonneg _)
def column {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun y => (y,i) ∈ S)
private theorem column_mass {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (∑ i,(column S i).card) = S.card := by
  classical
  simp only [column,card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
  simp
noncomputable def shortPairs (n cutoff : ℕ) [NeZero n] : Finset (Fin n × Fin n) :=
  univ.filter (fun e => e.1 < e.2 ∧ addOrderOf (e.1-e.2) ≤ cutoff)
theorem board {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (mass : S.card = n)
    (cutoff : ℕ) :
    ∃ v : Fin n → Fin n, (∑ y, price (shortPairs n cutoff)
      (univ.filter (fun i => (y-v i,i) ∈ S))) ≤
      (n:ℝ) * (64/63 * (7/8 + delta (shortPairs n cutoff) (density (column S)) + 1/(5120*64))) := by
  have mass' : (∑ i,(column S i).card) = Fintype.card (Fin n) := by
    rw [column_mass,mass,Fintype.card_fin]
  obtain ⟨v,h⟩ := shifts (column S) mass' (shortPairs n cutoff)
    (fun e he => ne_of_lt (mem_filter.mp he).2.1)
  refine ⟨v,?_⟩
  simpa only [rowShape,column,mem_filter,mem_univ,true_and,Fintype.card_fin] using h
theorem shortPairs_empty {n : ℕ} [NeZero n] (cutoff : ℕ) (rough : cutoff < n.minFac) :
    shortPairs n cutoff = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨lt,low⟩ := (mem_filter.mp he).2
  have nz : e.1-e.2 ≠ (0:Fin n) := sub_ne_zero.mpr lt.ne
  have pos := addOrderOf_pos (e.1-e.2)
  have ne : addOrderOf (e.1-e.2) ≠ 1 := fun h => nz (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have div : addOrderOf (e.1-e.2) ∣ n := by
    simpa using addOrderOf_dvd_card (x:=e.1-e.2)
  have hd := Nat.minFac_le_of_dvd (by omega : 2 ≤ addOrderOf (e.1-e.2)) div
  omega
end ToroidalUniformPrice
namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment
variable {I : Type*} [DecidableEq I]
noncomputable def mixed (H R : Finset I) : ℝ :=
  if R.card ≤ 1 then 0 else if (H ∩ R).card ≤ 1 then R.card
  else price ∅ (H ∩ R) + (R.card - (H ∩ R).card : ℕ)
theorem plain_price_nonneg (R : Finset I) : 0 ≤ price ∅ R := by
  unfold price
  split
  · exact le_rfl
  split
  · positivity
  · have h : 2 ≤ R.card := by omega
    have h' : (2:ℝ) ≤ R.card := by exact_mod_cast h
    exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (by linarith only [h']))
theorem mixed_le (H R : Finset I) (bound : R.card ≤ 64) : mixed H R ≤ price ∅ R := by
  have sub : (H ∩ R).card ≤ R.card := card_le_card inter_subset_right
  unfold mixed
  by_cases small : R.card ≤ 1
  · simp [small,price]
  rw [if_neg small]
  have big : 2 ≤ R.card := by omega
  have br : (2:ℝ) ≤ R.card := by exact_mod_cast big
  have sr : ((H ∩ R).card:ℝ) ≤ R.card := by exact_mod_cast sub
  by_cases little : (H ∩ R).card ≤ 1
  · simp only [little,if_true,price,if_neg small,if_pos bound,badCount,filter_empty,card_empty,
      Nat.cast_zero,add_zero,Nat.cast_choose_two]
    nlinarith only [br,mul_nonneg (by linarith only [br] : 0≤(R.card:ℝ)-2)
      (by linarith only [br] : 0≤(R.card:ℝ)-1)]
  · have h : (H ∩ R).card ≤ 64 := sub.trans bound
    have hh : 2 ≤ (H ∩ R).card := by omega
    have hr : (2:ℝ) ≤ (H ∩ R).card := by exact_mod_cast hh
    simp only [if_neg little,price,if_neg small,if_pos bound,if_pos h,badCount,
      filter_empty,card_empty,Nat.cast_zero,add_zero,Nat.cast_choose_two,Nat.cast_sub sub]
    nlinarith only [sr,mul_nonneg (sub_nonneg.mpr sr)
      (by linarith only [br,hr] : 0 ≤ (R.card:ℝ)+(H ∩ R).card-3)]
def active (M : Finset I) (R : Finset I) : Prop := R.card ≤ 64 ∧ Disjoint R M
open scoped Classical in
noncomputable def mixedTotal {J : Type*} [Fintype J] (H M : Finset I) (R : J → Finset I) : ℝ :=
  ∑ y, if active M (R y) then mixed H (R y) else 0
end ToroidalDust
class ToroidalRowRule where
  charge : {n:ℕ} → [NeZero n] → Finset (Fin n) → ℝ
  small : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card ≤ 1 → charge S=0
  pair : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=2 → 2 ≤ charge S ∧ charge S ≤ 3
  triple : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=3 → 4 ≤ charge S ∧ charge S ≤ 7
  large : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), 4 ≤ S.card → charge S=(S.card:ℝ)^2-S.card+1
namespace ToroidalGeneralRuleCost
variable [ToroidalRowRule]
open Finset
open scoped Classical
variable {n:ℕ} [NeZero n]
noncomputable abbrev fee (S:Finset (Fin n)) : ℝ := ToroidalRowRule.charge S
private theorem two_bounds (S:Finset (Fin n)) (h:S.card=2) : 2 ≤ fee S ∧ fee S ≤ 3 := ToroidalRowRule.pair S h
private theorem three_bounds (S:Finset (Fin n)) (h:S.card=3) : 4 ≤ fee S ∧ fee S ≤ 7 := ToroidalRowRule.triple S h
private theorem quad (S:Finset (Fin n)) (h:4 ≤ S.card) : fee S=(S.card:ℝ)^2-S.card+1 := ToroidalRowRule.large S h
theorem fee_lower (S:Finset (Fin n)) (lo:2 ≤ S.card) : (S.card:ℝ) ≤ fee S := by
  by_cases two:S.card=2
  · simpa only [two,Nat.cast_ofNat] using (two_bounds S two).1
  by_cases three:S.card=3
  · have h:=(three_bounds S three).1;rw [three];norm_num;linarith
  rw [quad S (by omega)]
  nlinarith only [sq_nonneg ((S.card:ℝ)-1)]
theorem fee_nonneg (S:Finset (Fin n)) : 0 ≤ fee S := by
  by_cases lo:2 ≤ S.card
  · exact (Nat.cast_nonneg _).trans (fee_lower S lo)
  have tiny:S.card ≤ 1:=by omega
  rw [fee,ToroidalRowRule.small S tiny]
theorem fee_bounds (S:Finset (Fin n)) (lo:2 ≤ S.card) (hi:S.card ≤ 64) : 1 ≤ fee S ∧ fee S ≤ 4096 := by
  have low:2≤(S.card:ℝ):=by exact_mod_cast lo
  refine ⟨by linarith only [fee_lower S lo,low],?_⟩
  by_cases two:S.card=2
  · linarith only [(two_bounds S two).2]
  by_cases three:S.card=3
  · linarith only [(three_bounds S three).2]
  rw [quad S (by omega)]
  have h:(S.card:ℝ) ≤ 64:=by exact_mod_cast hi
  nlinarith only [mul_le_mul h h (Nat.cast_nonneg _) (by norm_num),Nat.cast_nonneg (α:=ℝ) S.card]
theorem add_marks {S T:Finset (Fin n)} (lo:2 ≤ S.card) (sub:S⊆T) : fee S+((T.card-S.card:ℕ):ℝ) ≤ fee T := by
  by_cases eq:S=T
  · simp [eq]
  have lt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  rw [Nat.cast_sub lt.le]
  have sr:(S.card:ℝ) ≤ T.card := by exact_mod_cast lt.le
  have sl:2≤(S.card:ℝ) := by exact_mod_cast lo
  by_cases three:T.card=3
  · have two:S.card=2:=by omega
    have t:=(three_bounds T three).1
    have s:=(two_bounds S two).2
    rw [two,three];norm_num;linarith
  have tr:4 ≤ T.card:=by omega
  have tr':4≤(T.card:ℝ):=by exact_mod_cast tr
  rw [quad T tr]
  by_cases low:S.card ≤ 3
  · have row:fee S ≤ 7:=by
      rcases (by omega : S.card=2 ∨ S.card=3) with h|h
      · linarith only [(two_bounds S h).2]
      · exact (three_bounds S h).2
    nlinarith only [sq_nonneg ((T.card:ℝ)-2),tr',sl,row]
  · rw [quad S (by omega)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr sr) (by linarith only [sl,tr'] : 0≤(T.card:ℝ)+S.card-2)]
noncomputable def mixed (H U:Finset (Fin n)) : ℝ :=
  if U.card ≤ 1 then 0 else if (H∩U).card ≤ 1 then U.card else fee (H∩U)+((U.card-(H∩U).card:ℕ):ℝ)
noncomputable def mixedTotal (H M:Finset (Fin n)) (R:Fin n→Finset (Fin n)) : ℝ :=
  ∑i, if ToroidalDust.active M (R i) then mixed H (R i) else 0
theorem mixed_le (H U:Finset (Fin n)) : mixed H U ≤ fee U := by
  unfold mixed
  split
  · exact fee_nonneg _
  split
  · exact fee_lower _ (by omega)
  · exact add_marks (by omega) inter_subset_right
end ToroidalGeneralRuleCost
namespace ToroidalTripleSlack
open Finset ToroidalGapMoment
theorem choose_layout {I : Type*} [Fintype I] [Nonempty I]
    (N D : ℕ) (F : I → ℝ) (L Z : I → ℕ) (nn : ∀v,0 ≤ F v)
    (price : mean F ≤ (199/200)*(N:ℝ))
    (tail : mean (fun v => (L v:ℝ)) ≤ (N:ℝ)/10^24)
    (gaps : mean (fun v => (Z v:ℝ)) ≤ (D:ℝ)*N) :
    ∃ v, F v ≤ 997/1000*(N:ℝ) ∧ 10^19*L v ≤ N ∧ Z v ≤ 1000*(D+1)*N := by
  classical
  let K : ℝ := 1000*((D:ℝ)+1)
  let score (v:I) := K*(F v + 10^19*(L v:ℝ)) + Z v
  have kp : 0 < K := by dsimp [K]; positivity
  have nnN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have kn := mul_nonneg kp.le nnN
  have gapBound : (D:ℝ)*N ≤ K*N/1000 := by
    dsimp [K]
    nlinarith only [nnN]
  have split : mean score =
      K*(mean F + 10^19*mean (fun v => (L v:ℝ))) + mean (fun v => (Z v:ℝ)) := by
    dsimp only [mean,score]
    simp only [sum_add_distrib,mul_add,←mul_sum]
    ring
  have upper : mean score ≤ K*(997/1000*(N:ℝ)) := by
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_left price kp.le,
      mul_le_mul_of_nonneg_left tail kp.le,gaps,gapBound,kn]
  obtain ⟨v,_,best⟩ := univ.exists_min_image score (univ_nonempty (α:=I))
  have low : score v ≤ mean score := (mean_const (I:=I) (score v)).symm.le.trans
    (mean_mono (fun u => best u (mem_univ u)))
  have selected := low.trans upper
  dsimp only [score] at selected
  have fc := mul_nonneg kp.le (nn v)
  have lc := mul_nonneg kp.le (Nat.cast_nonneg (α:=ℝ) (L v))
  have zc : (0:ℝ) ≤ Z v := Nat.cast_nonneg _
  have z1 : F v ≤ 997/1000*(N:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    nlinarith only [selected,lc,zc]
  have z2 : 10^19*(L v:ℝ) ≤ N := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    nlinarith only [selected,fc,zc,kn]
  have z3 : (Z v:ℝ) ≤ K*N := by nlinarith only [selected,fc,lc,kn]
  dsimp [K] at z3
  exact ⟨v,z1,by exact_mod_cast z2,by exact_mod_cast z3⟩
end ToroidalTripleSlack
namespace ToroidalGeneralRuleCost
variable [ToroidalRowRule]
open Finset ToroidalConvexCost
def MeanBound (n:ℕ) : Prop := ∀ [NeZero n],∀p:Fin n→ℝ,(∀i,0 ≤ p i ∧ p i ≤ 1) → (∑i,p i)=1 →
  (∑S:Finset (Fin n),fee S*probability univ p S) ≤ 199/200
end ToroidalGeneralRuleCost
namespace ToroidalDust
open Finset ToroidalGapMoment
theorem choose_layout {I : Type*} [Fintype I] [Nonempty I]
    (N D : ℕ) (F : I → ℝ) (L Z : I → ℕ) (nn : ∀v,0 ≤ F v)
    (price : mean F ≤ (286721/322560)*(N:ℝ))
    (tail : mean (fun v => (L v:ℝ)) ≤ (N:ℝ)/10^24)
    (gaps : mean (fun v => (Z v:ℝ)) ≤ (D:ℝ)*N) :
    ∃ v, F v ≤ 91/100*(N:ℝ) ∧ 10^19*L v ≤ N ∧ Z v ≤ 100*(D+1)*N := by
  classical
  let K : ℝ := 100*((D:ℝ)+1)
  let score (v:I) := K*(F v + 10^19*(L v:ℝ)) + Z v
  have kp : 0 < K := by dsimp [K]; positivity
  have nnN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have kn := mul_nonneg kp.le nnN
  have gapBound : (D:ℝ)*N ≤ K*N/100 := by
    dsimp [K]
    nlinarith only [nnN]
  have split : mean score =
      K*(mean F + 10^19*mean (fun v => (L v:ℝ))) + mean (fun v => (Z v:ℝ)) := by
    dsimp only [mean,score]
    simp only [sum_add_distrib,mul_add,←mul_sum]
    ring
  have upper : mean score ≤ K*(91/100*(N:ℝ)) := by
    rw [split]
    nlinarith only [mul_le_mul_of_nonneg_left price kp.le,
      mul_le_mul_of_nonneg_left tail kp.le,gaps,gapBound,kn]
  obtain ⟨v,_,best⟩ := univ.exists_min_image score (univ_nonempty (α:=I))
  have low : score v ≤ mean score := (mean_const (I:=I) (score v)).symm.le.trans
    (mean_mono (fun u => best u (mem_univ u)))
  have selected := low.trans upper
  dsimp only [score] at selected
  have fc := mul_nonneg kp.le (nn v)
  have lc := mul_nonneg kp.le (Nat.cast_nonneg (α:=ℝ) (L v))
  have zc : (0:ℝ) ≤ Z v := Nat.cast_nonneg _
  have z1 : F v ≤ 91/100*(N:ℝ) := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    nlinarith only [selected,lc,zc]
  have z2 : 10^19*(L v:ℝ) ≤ N := by
    apply (mul_le_mul_iff_of_pos_left kp).mp
    nlinarith only [selected,fc,zc,kn]
  have z3 : (Z v:ℝ) ≤ K*N := by nlinarith only [selected,fc,lc,kn]
  dsimp [K] at z3
  exact ⟨v,z1,by exact_mod_cast z2,by exact_mod_cast z3⟩
end ToroidalDust
namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def middleRows (M : Finset G) (R : G → Finset G) : Finset G :=
  univ.filter (fun y => (R y).card ≤ 64 ∧ ¬ Disjoint (R y) M)
noncomputable def removed (M : Finset G) (R : G → Finset G) : Finset G :=
  univ.filter (fun y => ¬ active M (R y))
noncomputable def remaining (M R : Finset G) : Finset G :=
  if active M R then R else ∅
theorem occurrences (A:G → Finset G) (v:G → G) (i:G) :
    (∑ y:G, if i ∈ rowShape A v y then 1 else 0) = (A i).card := by
  calc
    _ = ∑y:G,(fun z => if z ∈ A i then (1:ℕ) else 0) ((Equiv.subRight (v i)) y) := by
      apply sum_congr rfl
      intro y _
      simp [rowShape]
    _ = ∑z:G,if z ∈ A i then (1:ℕ) else 0 := (Equiv.subRight (v i)).sum_comp (fun z => if z ∈ A i then (1:ℕ) else 0)
    _ = _ := by rw [←sum_filter];simp
theorem middle_count (A:G → Finset G) (v:G → G) (M:Finset G) :
    (middleRows M (rowShape A v)).card ≤ ∑ i ∈ M, (A i).card := by
  let R := rowShape A v
  rw [middleRows,card_filter]
  calc
    _ ≤ ∑y:G,∑ i ∈ M,if i ∈ R y then 1 else 0 := by
      apply sum_le_sum
      intro y _
      split
      next hy =>
        obtain ⟨i,hit,im⟩ := Finset.not_disjoint_iff.mp hy.2
        have term := single_le_sum (s:=M) (f:=fun i => if i ∈ R y then 1 else 0)
          (fun _ _ => Nat.zero_le _) im
        simpa only [show i ∈ R y from hit,if_true] using term
      next => exact Nat.zero_le _
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun i _ => occurrences A v i)
theorem removed_squares (A:G → Finset G) (v:G → G) (M : Finset G) :
    (∑y∈removed M (rowShape A v),(rowShape A v y).card^2) ≤
      largeSquare A v + 4096*(∑i∈M,(A i).card) := by
  let R := rowShape A v
  change (∑y∈removed M R,(R y).card^2) ≤ _
  rw [removed,sum_filter]
  have each (y : G) :
      (if ¬active M (R y) then (R y).card^2 else 0) ≤
      (if 64 < (R y).card then (R y).card^2 else 0) +
        4096*(if (R y).card ≤ 64 ∧ ¬Disjoint (R y) M then 1 else 0) := by
    by_cases size : (R y).card ≤ 64
    · by_cases sep : Disjoint (R y) M
      · simp [active,size,sep,not_lt.mpr size]
      · simpa [active,size,sep,not_lt.mpr size] using Nat.pow_le_pow_left size 2
    · simp [active,size,lt_of_not_ge size]
  have h := sum_le_sum (s:=(univ:Finset G)) (fun y _ => each y)
  simp only [sum_add_distrib,←mul_sum] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 (by
    simpa only [middleRows,card_filter] using middle_count A v M)) _)
theorem removed_marks (A:G → Finset G) (v:G → G) (M:Finset G) :
    (∑ y∈removed M (rowShape A v),(rowShape A v y).card) ≤
      largeSquare A v + 64*(∑i∈M,(A i).card) := by
  let R := rowShape A v
  change (∑y∈removed M R,(R y).card) ≤ _
  rw [removed,sum_filter]
  have each (y:G) :
      (if ¬active M (R y) then (R y).card else 0) ≤
      (if 64 < (R y).card then (R y).card^2 else 0) +
        64*(if (R y).card ≤ 64 ∧ ¬Disjoint (R y) M then 1 else 0) := by
    by_cases size : (R y).card ≤ 64
    · by_cases sep : Disjoint (R y) M <;> simp [active,size,sep,not_lt.mpr size]
    · have h : (R y).card ≤ (R y).card^2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left (R y).card (by omega : 1 ≤ (R y).card)
      simpa [active,size,lt_of_not_ge size] using h
  have h := sum_le_sum (s:=(univ:Finset G)) (fun y _ => each y)
  simp only [sum_add_distrib,←mul_sum] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 64 (by
    simpa only [middleRows,card_filter] using middle_count A v M)) _)
end ToroidalDust
namespace ToroidalTwoPalette
open Finset
variable {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G]
theorem sum_overlap (U V : Finset G) :
    (∑z:G,(U ∩ V.map (Equiv.addRight z).toEmbedding).card)=U.card*V.card := by
  classical
  have eq (z : G) : U ∩ V.map (Equiv.addRight z).toEmbedding=U.filter (fun y=> y-z∈V) := by
    ext y
    simp only [mem_inter,mem_map,mem_filter]
    constructor
    · rintro ⟨hu,x,hx,ex⟩
      change x+z=y at ex
      exact ⟨hu,by simpa [←ex] using hx⟩
    · rintro ⟨hu,hv⟩
      exact ⟨hu,y-z,hv,sub_add_cancel y z⟩
  have tally (y : G) : (∑z:G,if y-z∈V then 1 else 0)=V.card := by
    change (∑z:G,(fun t : G=> if t∈V then 1 else 0) ((Equiv.subLeft y) z))=V.card
    rw [(Equiv.subLeft y).sum_comp (fun t : G=> if t∈V then (1:ℕ) else 0),←card_filter]
    simp
  simp only [eq,card_filter]
  rw [sum_comm]
  simp [tally]
end ToroidalTwoPalette
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def overlap (A : G→Finset G) (i j z : G) : ℕ :=
  ((A i)∩(A j).map (Equiv.addRight z).toEmbedding).card
def count (A : G→Finset G) (v : G→G) (d : G) : ℕ :=
  ∑i,overlap A i (i+d) (v (i+d)-v i)
noncomputable def pop (A : G→Finset G) (i : G) : ℝ := (A i).card
noncomputable def mu (A : G→Finset G) (i d : G) : ℝ := pop A i*pop A (i+d)/(Fintype.card G:ℝ)
private theorem apart (i d : G) (d0 : d≠0) : i+d≠i :=
  fun eq=> d0 (add_left_cancel (eq.trans (add_zero i).symm))
private theorem overlap_mean (A : G→Finset G) (i d : G) :
    mean (fun z:G=>(overlap A i (i+d) z:ℝ))=mu A i d := by
  unfold mean mu pop
  congr 1
  dsimp only [overlap]
  exact_mod_cast ToroidalTwoPalette.sum_overlap (A i) (A (i+d))
private theorem edge_mean (A : G→Finset G) (i d : G) (d0 : d≠0) :
    mean (fun v:G→G=>(overlap A i (i+d) (v (i+d)-v i):ℝ))=mu A i d := by
  have eq:=factor i (i+d) (apart i d d0) (fun z=>(overlap A i (i+d) z:ℝ))
    (fun _ : G→G=>(1:ℝ)) (fun _ _=> rfl)
  simpa only [mean_const,mul_one,overlap_mean] using eq
private theorem edge_factor (A : G→Finset G) (i j d : G) (d0 : d≠0) (ji : j≠i) (jdi : j+d≠i) :
    mean (fun v:G→G=>(overlap A i (i+d) (v (i+d)-v i):ℝ)*(overlap A j (j+d) (v (j+d)-v j):ℝ))=
      mu A i d*mu A j d := by
  have eq:=factor i (i+d) (apart i d d0) (fun z=>(overlap A i (i+d) z:ℝ))
    (fun v:G→G=>(overlap A j (j+d) (v (j+d)-v j):ℝ)) (by
      intro v z;simp [Pi.add_apply,kick,ji,jdi])
  simpa only [overlap_mean,edge_mean A j d d0] using eq
private theorem cap (A : G→Finset G) (m : G) (s : ℕ) (light : ∀i,i≠m→(A i).card ≤ s)
    (i d z : G) (d0 : d≠0) : overlap A i (i+d) z ≤ s := by
  by_cases im : i=m
  · exact (by simpa [overlap] using (card_le_card (inter_subset_right :
        (A i)∩(A (i+d)).map (Equiv.addRight z).toEmbedding⊆_)) :
        overlap A i (i+d) z≤(A (i+d)).card).trans (light _ (im ▸ apart i d d0))
  · exact (card_le_card inter_subset_left).trans (light i im)
private theorem posmu (A : G→Finset G) (i d : G) : 0 ≤ mu A i d := by unfold mu pop;positivity
theorem per_gap (A : G→Finset G) (m : G) (s : ℕ) (light : ∀i,i≠m→(A i).card ≤ s) (d : G) (d0 : d≠0) :
    mean (fun v:G→G=>(count A v d:ℝ)^2) ≤ (∑i,mu A i d)^2+2*s*(∑i,mu A i d) := by
  classical
  let J (v:G→G) (i:G) : ℝ := overlap A i (i+d) (v (i+d)-v i)
  let u (i:G):=mu A i d
  have bound (i j:G) : mean (fun v=> J v i*J v j) ≤
      u i*u j+(if j=i then u i*s else 0)+(if j+d=i then u i*s else 0) := by
    have b : mean (fun v=> J v i*J v j) ≤ u i*s := calc
      _ ≤ mean (fun v=> J v i*(s:ℝ)) := mean_mono fun v=> mul_le_mul_of_nonneg_left
        (by dsimp only [J];exact_mod_cast cap A m s light j d (v (j+d)-v j) d0) (Nat.cast_nonneg _)
      _ = _ := by rw [mean_mul_right];exact congrArg (·*(s:ℝ)) (edge_mean A i d d0)
    have non:=mul_nonneg (posmu A i d) (posmu A j d)
    have src : 0 ≤ u i*s := mul_nonneg (posmu A i d) (Nat.cast_nonneg _)
    change 0 ≤ u i*u j at non
    by_cases same : j=i
    · rw [if_pos same];split <;> linarith only [b,non,src]
    by_cases rev : j+d=i
    · rw [if_neg same,if_pos rev];linarith only [b,non]
    rw [if_neg same,if_neg rev,add_zero,add_zero]
    exact (edge_factor A i j d d0 same rev).le
  have convert_count (v:G→G) : (count A v d:ℝ)^2=∑i,∑j,J v i*J v j := by
    simp only [count,Nat.cast_sum,J,←mul_sum,←sum_mul,pow_two]
  have second (i:G) : (∑j:G,if j+d=i then u i*s else 0)=u i*s := by
    change (∑j:G,(fun z:G=> if z=i then u i*s else 0) ((Equiv.addRight d) j))=_
    rw [Equiv.sum_comp (Equiv.addRight d) (fun z:G=> if z=i then u i*s else 0)];simp
  calc
    _ = ∑i,∑j,mean (fun v=> J v i*J v j) := by
      simp_rw [convert_count];rw [mean_sum];simp_rw [mean_sum]
    _ ≤ ∑i,∑j,(u i*u j+(if j=i then u i*s else 0)+(if j+d=i then u i*s else 0)) :=
      sum_le_sum fun i _=> sum_le_sum fun j _=> bound i j
    _ = _ := by simp only [sum_add_distrib,←mul_sum,second,sum_ite_eq',mem_univ,if_true,←sum_mul];dsimp only [u];ring
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem sum_squares (A : G→Finset G) (m : G) (s : ℕ)
    (light : ∀i,i≠m→(A i).card ≤ s) (mass : (∑i,(A i).card)=Fintype.card G) :
    mean (fun v:G→G=>∑d∈univ.erase 0,(count A v d:ℝ)^2) ≤ 4*(s:ℝ)*Fintype.card G := by
  classical
  let N:ℝ:=Fintype.card G
  have np : 0 < N := by dsimp only [N];exact_mod_cast (Fintype.card_pos (α:=G))
  let a:=pop A
  let M (d:G):=∑i,mu A i d
  have total : (∑i,a i)=N := by dsimp [a,pop,N];exact_mod_cast mass
  have ap (i:G) : 0 ≤ a i := Nat.cast_nonneg _
  have al (i:G) (ne : i≠m) : a i ≤ s := by dsimp only [a,pop];exact_mod_cast light i ne
  have sz (d:G) : (∑i,a (i+d))=N := (Equiv.sum_comp (Equiv.addRight d) a).trans total
  have m0 (d:G) : 0 ≤ M d := sum_nonneg fun i _=> div_nonneg (mul_nonneg (ap _) (ap _)) np.le
  have principal (d:G) : M d=(∑i,a i*a (i+d))/N := by dsimp [M,mu,a,N];rw [sum_div]
  have capM (d:G) (d0 : d≠0) : M d ≤ 2*s := by
    rw [principal,div_le_iff₀ np]
    calc
      _ ≤ ∑i,(s:ℝ)*(a i+a (i+d)) := by
        apply sum_le_sum;intro i _
        by_cases im : i=m
        · have nd : i+d≠m := fun eq=> d0 (add_left_cancel ((eq.trans im.symm).trans (add_zero i).symm))
          nlinarith only [mul_le_mul_of_nonneg_left (al (i+d) nd) (ap i),mul_nonneg (Nat.cast_nonneg s) (ap (i+d))]
        · nlinarith only [mul_le_mul_of_nonneg_right (al i im) (ap (i+d)),mul_nonneg (Nat.cast_nonneg s) (ap i)]
      _ = _ := by rw [←mul_sum,sum_add_distrib,total,sz];ring
  have sumM : (∑d,M d)=N := by
    simp only [principal,←sum_div]
    rw [sum_comm]
    have each (i:G) : (∑d,a (i+d))=N := (Equiv.sum_comp (Equiv.addLeft i) a).trans total
    simp_rw [←mul_sum,each]
    rw [←sum_mul,total,mul_div_cancel_right₀ _ np.ne']
  have small : (∑d∈univ.erase 0,M d) ≤ N := (sum_le_univ_sum_of_nonneg m0).trans_eq sumM
  rw [mean_sum]
  calc
    _ ≤ ∑d∈univ.erase 0, (4*s)*M d := by
      apply sum_le_sum;intro d hd
      have d0:= (mem_erase.mp hd).1
      have edge:=per_gap A m s light d d0
      change _ ≤ M d^2+2*s*M d at edge
      nlinarith only [edge,mul_le_mul_of_nonneg_right (capM d d0) (m0 d)]
    _ = 4*s*(∑d∈univ.erase 0,M d) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left small (by positivity)
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem sparse_sum_squares (Q : G→Finset G) (s : ℕ) (small : ∀i,(Q i).card ≤ s)
    (mass : (∑i,(Q i).card) ≤ Fintype.card G) :
    mean (fun v:G→G=>∑d∈univ.erase 0,(count Q v d:ℝ)^2) ≤ 4*(s:ℝ)*Fintype.card G := by
  classical
  let m:G:=0
  let k:=(Q m).card+(Fintype.card G-(∑i,(Q i).card))
  have part : (Q m).card≤∑i,(Q i).card := single_le_sum (f:=fun i=>(Q i).card) (fun i _=> Nat.zero_le _) (mem_univ m)
  obtain ⟨B,sub,_,size⟩:=exists_subsuperset_card_eq (subset_univ (Q m))
    (show (Q m).card ≤ k by dsimp [k];omega)
    (show k≤(univ : Finset G).card by rw [card_univ];dsimp [k];omega)
  let P:=Function.update Q m B
  have incl (i) : Q i⊆P i := by by_cases eq:i=m <;> simp_all [P]
  have light (i) (ne:i≠m) : (P i).card ≤ s := by simpa [P,Function.update_of_ne ne] using small i
  have total : (∑i,(P i).card)=Fintype.card G := by
    have split := univ.add_sum_erase (fun i=>(Q i).card) (mem_univ m)
    rw [←univ.add_sum_erase (fun i=>(P i).card) (mem_univ m)]
    have off : (∑i∈univ.erase m,(P i).card)=∑i∈univ.erase m,(Q i).card :=
      sum_congr rfl fun i hi=> by simp [P,Function.update_of_ne (mem_erase.mp hi).1]
    rw [off,show (P m).card=k by simpa [P] using size]
    dsimp [k];omega
  apply le_trans _ (sum_squares P m s light total)
  apply mean_mono;intro v
  apply sum_le_sum;intro d _
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast (show count Q v d ≤ count P v d from sum_le_sum (fun i _=> card_le_card (by
    intro x hx
    obtain ⟨left,right⟩:=mem_inter.mp hx
    obtain ⟨a,ha,e⟩:=mem_map.mp right
    exact mem_inter.mpr ⟨incl _ left,mem_map.mpr ⟨a,incl _ ha,e⟩⟩)))
def crossCount (H : Finset G) (B Q : G→Finset G) (v : G→G) (d : G) :=
  (∑i∈H,((B i)∩(Q (i+d)).map (Equiv.addRight (v (i+d))).toEmbedding).card)+
  (∑i∈H,((B i)∩(Q (i-d)).map (Equiv.addRight (v (i-d))).toEmbedding).card)
private theorem cross_bounds (H : Finset G) (B Q : G→Finset G) (v : G→G) (s : ℕ)
    (small : ∀i,(Q i).card ≤ s) :
    (∀d,crossCount H B Q v d ≤ 2*H.card*s) ∧
    (∑d,crossCount H B Q v d) ≤ 2*H.card*(∑i,(Q i).card) := by
  let F (i j : G):=((B i)∩(Q j).map (Equiv.addRight (v j)).toEmbedding).card
  have low (i j) : F i j ≤ (Q j).card := by
    have h : (B i ∩ (Q j).map (Equiv.addRight (v j)).toEmbedding).card ≤ ((Q j).map (Equiv.addRight (v j)).toEmbedding).card := card_le_card inter_subset_right
    simpa only [F,card_map] using h
  have per (g:G→G) : (∑i∈H,F i (g i)) ≤ H.card*s := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=H) (fun i _=>(low i (g i)).trans (small _))
  have one (e : G→G≃G) : (∑d,∑i∈H,F i (e i d)) ≤ H.card*(∑i,(Q i).card) := by
    rw [sum_comm]
    have upper (i:G) : (∑d,F i (e i d))≤∑j,(Q j).card := by
      apply (sum_le_sum (fun d _=> low i (e i d))).trans
      exact ((e i).sum_comp (fun j=>(Q j).card)).le
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=H) (fun i _=> upper i)
  constructor
  · intro d;dsimp only [crossCount]
    nlinarith only [per (fun i=> i+d),per (fun i=> i-d)]
  · simp only [crossCount,sum_add_distrib]
    have u := one (fun i=> Equiv.addLeft i)
    have l := one (fun i=> Equiv.subLeft i)
    change (∑d,∑i∈H,F i (i+d))+(∑d,∑i∈H,F i (i-d)) ≤ _
    change (∑d,∑i∈H,F i (i+d)) ≤ _ at u
    change (∑d,∑i∈H,F i (i-d)) ≤ _ at l
    nlinarith only [u,l]
theorem residual_pairs (H : Finset G) (B Q : G→Finset G) (s : ℕ)
    (small : ∀i,(Q i).card ≤ s) (mass : (∑i,(Q i).card) ≤ Fintype.card G) :
    mean (fun v:G→G=>∑d∈univ.erase 0,((count Q v d:ℝ)+crossCount H B Q v d)^2)
      ≤ (8+8*(H.card:ℝ)^2)*s*Fintype.card G := by
  have cross (v:G→G) : (∑d∈univ.erase 0,(crossCount H B Q v d:ℝ)^2)
      ≤4*(H.card:ℝ)^2*s*Fintype.card G := by
    obtain ⟨per,sum⟩:=cross_bounds H B Q v s small
    have tot := (sum_le_sum_of_subset (s:=univ.erase (0:G)) (t:=univ) (f:=fun d=> crossCount H B Q v d)
      (subset_univ _)).trans (sum.trans (Nat.mul_le_mul_left _ mass))
    have b : (∑d∈univ.erase 0,(crossCount H B Q v d)^2)≤(2*H.card*s)*(2*H.card*Fintype.card G) := calc
      _ ≤ ∑d∈univ.erase 0,(2*H.card*s)*crossCount H B Q v d := sum_le_sum
        fun d _=> by rw [pow_two];exact Nat.mul_le_mul_right _ (per d)
      _ ≤ _ := by rw [←mul_sum];exact Nat.mul_le_mul_left _ tot
    have bc : (∑d∈univ.erase 0,(crossCount H B Q v d:ℝ)^2)≤(2*H.card*s:ℝ)*(2*H.card*Fintype.card G) := by exact_mod_cast b
    nlinarith only [bc]
  let LL (v:G→G):=∑d∈univ.erase 0,(count Q v d:ℝ)^2
  let C:ℝ:=4*(H.card:ℝ)^2*s*Fintype.card G
  have step (v:G→G) : (∑d∈univ.erase 0,((count Q v d:ℝ)+crossCount H B Q v d)^2) ≤ LL v*2+C*2 := calc
    _ ≤ ∑d∈univ.erase 0,((count Q v d:ℝ)^2*2+(crossCount H B Q v d:ℝ)^2*2) :=
      sum_le_sum (fun d _=> by nlinarith only [sq_nonneg ((count Q v d:ℝ)-crossCount H B Q v d)])
    _ ≤ _ := by simp only [sum_add_distrib,←sum_mul,LL,C];linarith only [cross v]
  have foo:=mean_mono step
  have eq : mean (fun v:G→G=> LL v*2+C*2)=mean LL*2+C*2 := by
    unfold mean
    simp only [sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_pos (α:=G→G)).ne']
    <;> ring
  rw [eq] at foo
  have light : mean LL ≤ 4*(s:ℝ)*Fintype.card G:=sparse_sum_squares Q s small mass
  dsimp only [C] at foo
  nlinarith only [foo,light]
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem by_rows (A : G→Finset G) (v : G→G) (d : G) :
    count A v d=∑y:G,(univ.filter (fun i=> i∈rowShape A v y ∧ i+d∈rowShape A v y)).card := by
  classical
  let E (i y:G) := i∈rowShape A v y ∧ i+d∈rowShape A v y
  have one (i:G) : overlap A i (i+d) (v (i+d)-v i)=(univ.filter (E i)).card := by
    let z:=v (i+d)-v i
    let T:=(A i)∩(A (i+d)).map (Equiv.addRight z).toEmbedding
    have eq : T.map (Equiv.addRight (v i)).toEmbedding=univ.filter (E i) := by
      ext y
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro h
        obtain ⟨b,bt,by'⟩:=mem_map.mp h
        change b+v i=y at by'
        obtain ⟨bi,bj⟩:=mem_inter.mp bt
        obtain ⟨a,aj,ab⟩:=mem_map.mp bj
        change a+z=b at ab
        have ci : y-v i=b := by rw [←by'];abel
        have cj : y-v (i+d)=a := by rw [←by',←ab];dsimp only [z];abel
        simp only [E,rowShape,mem_filter,mem_univ,true_and,ci,cj];exact ⟨bi,aj⟩
      · rintro ⟨hi,hj⟩
        refine mem_map.mpr ⟨y-v i,mem_inter.mpr ⟨(mem_filter.mp hi).2,?_⟩,sub_add_cancel ..⟩
        apply mem_map.mpr
        refine ⟨y-v (i+d),(mem_filter.mp hj).2,?_⟩
        change y-v (i+d)+(v (i+d)-v i)=y-v i
        abel
    simpa only [card_map,T,z,overlap] using congrArg Finset.card eq
  simp only [count,one,card_filter]
  rw [sum_comm]
end ToroidalGapMoment
namespace ToroidalTwoGiant
open Finset ToroidalGapMoment
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def sourcePairs (H R:Finset G) (e:G) : Finset G :=
  univ.filter (fun i=> i∈R ∧ i+e∈R ∧ (i∉H ∨ i+e∉H))
end ToroidalTwoGiant
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalTwoGiant
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def resGap (H:Finset G) (A:G→Finset G) (v:G→G) (e:G) :=
  ∑y:G,(sourcePairs H (rowShape A v y) e).card
private def lightCols (H:Finset G) (A:G→Finset G) (i:G) : Finset G :=
  if i∈H then ∅ else A i
private theorem row_mem (A:G→Finset G) (v:G→G) (i y:G) :
    i∈rowShape A v y ↔ y-v i∈A i :=
  ⟨fun h=>(mem_filter.mp h).2,fun h=> mem_filter.mpr ⟨mem_univ _,h⟩⟩
private theorem only_light (H:Finset G) (A:G→Finset G) (v:G→G) (y:G) :
    rowShape (lightCols H A) v y=rowShape A v y\H := by
  apply Finset.ext;intro i
  rw [row_mem,mem_sdiff,row_mem]
  by_cases h:i∈H <;> simp [lightCols,h]
private theorem split_at_row (H R:Finset G) (e:G) :
    (sourcePairs H R e).card=
      (univ.filter (fun i=> i∈R\H ∧ i+e∈R\H)).card+
      ((∑i∈H,if i∈R ∧ i+e∈R\H then 1 else 0)+
       (∑i∈H,if i∈R ∧ i-e∈R\H then 1 else 0)) := by
  have restrict (f:G→ℕ) : (∑i∈H,f i)=∑i,if i∈H then f i else 0 := by
    rw [←sum_filter];simp
  let g (i:G):=if i∈H then (if i∈R ∧ i-e∈R\H then 1 else 0:ℕ) else 0
  have shift : (∑i,g i)=(∑i,g (i+e)) := (Equiv.sum_comp (Equiv.addRight e) g).symm
  rw [restrict (fun i=> if i∈R ∧ i+e∈R\H then 1 else 0),
    restrict (fun i=> if i∈R ∧ i-e∈R\H then 1 else 0)]
  change _=_+(_+∑i,g i)
  rw [shift]
  simp only [sourcePairs,card_filter,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  by_cases h:i∈H <;> by_cases k:i+e∈H <;>
    simp [g,h,k,mem_sdiff,and_comm,and_left_comm]
private theorem occurrences (A:G→Finset G) (v:G→G) (i:G) :
    (∑y:G,if i∈rowShape A v y then 1 else 0)=(A i).card := by
  calc
    _ = ∑y:G,(fun z=> if z∈A i then (1:ℕ) else 0) ((Equiv.subRight (v i)) y) := by
      apply sum_congr rfl;intro y _;simp [rowShape]
    _ = ∑z:G,if z∈A i then (1:ℕ) else 0 := (Equiv.subRight (v i)).sum_comp (fun z=> if z∈A i then (1:ℕ) else 0)
    _ = _ := by rw [←sum_filter];simp
private theorem dominate (H:Finset G) (A:G→Finset G) (v:G→G) (e:G) :
    resGap H A v e ≤ count (lightCols H A) v e+crossCount H (fun _=> univ) (lightCols H A) v e := by
  let Q:=lightCols H A
  let R:=rowShape A v
  have bound (f:G→G) : (∑y:G,∑i∈H,if i∈R y ∧ f i∈R y\H then 1 else 0)≤
      ∑i∈H,(Q (f i)).card := by
    rw [sum_comm]
    apply sum_le_sum;intro i _
    apply le_trans _ (occurrences Q v (f i)).le
    apply sum_le_sum;intro y _
    have eqR : rowShape Q v y=R y\H := only_light H A v y
    rw [eqR]
    by_cases yes : f i∈R y\H <;> by_cases center:i∈R y <;> simp [yes,center]
  change (∑y:G,(sourcePairs H (R y) e).card) ≤ count Q v e+crossCount H (fun _=> univ) Q v e
  simp_rw [split_at_row]
  rw [by_rows]
  simp only [sum_add_distrib,crossCount,univ_inter,card_map]
  have ll :
      (∑y:G,(univ.filter (fun i=> i∈R y\H ∧ i+e∈R y\H)).card)=
      ∑y:G,(univ.filter (fun i=> i∈rowShape Q v y ∧ i+e∈rowShape Q v y)).card := by
    apply sum_congr rfl;intro y _
    rw [show rowShape Q v y=R y\H from only_light H A v y]
  rw [ll]
  exact Nat.add_le_add_left (Nat.add_le_add (bound (fun i=> i+e)) (bound (fun i=> i-e))) _
theorem gap_mean (A:G→Finset G) (H:Finset G) (s:ℕ) (small:∀i∉H,(A i).card ≤ s)
    (mass:(∑i,(A i).card) ≤ Fintype.card G) :
    mean (fun v:G→G=>∑e∈univ.erase 0,(resGap H A v e:ℝ)^2)≤
      (8+8*(H.card:ℝ)^2)*s*Fintype.card G := by
  let Q:=lightCols H A
  have cap (i:G) : (Q i).card ≤ s := by by_cases h:i∈H <;> simp [Q,lightCols,h,small]
  have total : (∑i,(Q i).card) ≤ Fintype.card G := le_trans (sum_le_sum
    (g:=fun i=>(A i).card) (fun i _=> by by_cases h:i∈H <;> simp [Q,lightCols,h])) mass
  apply le_trans _ (residual_pairs H (fun _=> univ) Q s cap total)
  apply mean_mono;intro v
  apply sum_le_sum;intro e _
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast dominate H A v e
end ToroidalFourLarge
namespace ToroidalSixNamed
open Finset ToroidalGapMoment
variable {I:Type*} [Fintype I] [DecidableEq I]
private theorem fourth_generator (M:Finset I) (p:I→ℝ) (r:ℕ) :
    ToroidalConvexCost.mean M p (fun j=>(4:ℝ)^j) r=4^r*∏i∈M,(1+3*p i) := by
  induction M using Finset.induction_on generalizing r with
  | empty => simp [ToroidalConvexCost.mean,ToroidalConvexCost.probability]
  | insert i M fresh ih =>
    rw [ToroidalConvexCost.insert_mean M i fresh,ih,ih,prod_insert fresh,pow_succ];ring
private theorem large_power (r:ℕ) (big:65 ≤ r) : 27*10^24*r^2 ≤ 4^r := by
  induction r,big using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    calc
      27*10^24*(r+1)^2 ≤ 27*10^24*(2*r)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = (27*10^24*r^2)*4 := by ring
      _ ≤ 4^r*4 := Nat.mul_le_mul_right 4 ih
      _ = 4^(r+1) := (pow_succ ..).symm
private theorem exp_three : Real.exp 3 ≤ 27 := by
  have e:Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  calc
    Real.exp 3 = Real.exp ((1+1)+1) := by norm_num
    _ = (Real.exp 1)^3 := by rw [Real.exp_add,Real.exp_add];ring
    _ ≤ (3:ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos 1).le e 3
    _ = _ := by norm_num
private theorem mask_tail (p:I→ℝ) (range:∀i,0 ≤ p i ∧ p i ≤ 1) (mass:(∑i,p i)=1) :
    (∑s:Finset I,((if 64 < s.card then s.card^2 else 0:ℕ):ℝ)*ToroidalConvexCost.probability univ p s) ≤ 1/10^24 := by
  have gf:=fourth_generator (univ:Finset I) p 0
  simp only [ToroidalConvexCost.mean,powerset_univ,zero_add,pow_zero,one_mul] at gf
  have prod:(∏i,(1+3*p i))≤∏i,Real.exp (3*p i) := prod_le_prod
    (fun i _=> by linarith only [(range i).1]) (fun i _=> by linarith only [Real.add_one_le_exp (3*p i)])
  rw [←Real.exp_sum,←mul_sum,mass,mul_one] at prod
  let w (s:Finset I):ℝ:=((if 64 < s.card then s.card^2 else 0:ℕ):ℝ)
  have bound (s:Finset I) : (27*10^24:ℝ)*w s≤(4:ℝ)^s.card := by
    dsimp only [w]
    by_cases big:64 < s.card
    · rw [if_pos big];exact_mod_cast large_power s.card big
    · rw [if_neg big,Nat.cast_zero,mul_zero];exact pow_nonneg (by norm_num) _
  have summed:=sum_le_sum (s:=univ) (fun s _=> mul_le_mul_of_nonneg_right (bound s)
      (ToroidalConvexCost.nonneg univ p range s))
  simp only [mul_assoc,←mul_sum] at summed
  rw [gf] at summed
  change (∑s,w s*ToroidalConvexCost.probability univ p s) ≤ _
  linarith only [summed,prod.trans exp_three]
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem tail_mean_strong (A:G→Finset G) (mass:(∑i,(A i).card)=Fintype.card G) :
    mean (fun v:G→G=>(largeSquare A v:ℝ))≤(Fintype.card G:ℝ)/10^24 := by
  let w (s:Finset G):ℝ:=((if 64 < s.card then s.card^2 else 0:ℕ):ℝ)
  have eq (v:G→G) : (largeSquare A v:ℝ)=∑y,w (rowShape A v y) := by
    simp only [largeSquare,Nat.cast_sum,w]
  simp_rw [eq]
  rw [all_rows]
  have one:=mask_tail (density A) (density_range A) (density_total A mass)
  exact (mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) (Fintype.card G))).trans_eq (by ring)
end ToroidalSixNamed
namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment ToroidalFourLarge ToroidalTwoGiant
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def eraseMiddle (M : Finset G) (A : G → Finset G) (i : G) : Finset G :=
  if i ∈ M then ∅ else A i
noncomputable def dustGap (H M : Finset G) (R : G → Finset G) (d : G) : ℕ :=
  ∑ y, (sourcePairs H (remaining M (R y)) d).card
private theorem gap_dominated (H M : Finset G) (A : G → Finset G) (v : G → G) (d : G) :
    dustGap H M (rowShape A v) d ≤ resGap H (eraseMiddle M A) v d := by
  apply sum_le_sum
  intro y _
  apply card_le_card
  intro i hi
  obtain ⟨_,hit,next,light⟩ := mem_filter.mp hi
  have keep : remaining M (rowShape A v y) ⊆ rowShape (eraseMiddle M A) v y := by
    intro j hj
    by_cases activeRow : active M (rowShape A v y)
    · have member : j ∈ rowShape A v y := by simpa [remaining,activeRow] using hj
      have off := (disjoint_left.mp activeRow.2) member
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [eraseMiddle,if_neg off] using (mem_filter.mp member).2⟩
    · simp [remaining,activeRow] at hj
  exact mem_filter.mpr ⟨mem_univ _,keep hit,keep next,light⟩
theorem joint {n:ℕ} [NeZero n] (A : Fin n → Finset (Fin n)) (mass : (∑i,(A i).card)=n)
    (H M : Finset (Fin n)) (s:ℕ) (small : ∀i, i∉H → i∉M → (A i).card ≤ s) :
    ∃v : Fin n → Fin n,
      mixedTotal H M (rowShape A v) ≤ 91/100*(n:ℝ) ∧ 10^19*largeSquare A v ≤ n ∧
      (∑d∈univ.erase 0,(dustGap H M (rowShape A v) d)^2) ≤
        100*((8+8*H.card^2)*s+1)*n := by
  let D := (8+8*H.card^2)*s
  let F (v : Fin n → Fin n) := ∑y, price ∅ (rowShape A v y)
  let Z (v : Fin n → Fin n) := ∑d∈univ.erase 0,(dustGap H M (rowShape A v) d)^2
  have size : (∑i,(A i).card)=Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using mass
  have m0 (v) : 0 ≤ F v := sum_nonneg (fun y _ => plain_price_nonneg _)
  have expPrice : mean F ≤ (286721/322560)*(n:ℝ) := by
    rw [show mean F = _ from all_rows A (price ∅)]
    have h := expected (density A) (density_range A) (density_total A size) ∅ (by simp)
    simp only [delta,sum_empty,add_zero] at h
    simp only [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)
  have cap (i) (hi:i∉H) : (eraseMiddle M A i).card ≤ s := by
    by_cases hm : i∈M
    · simp [eraseMiddle,hm]
    · simpa [eraseMiddle,hm] using small i hi hm
  have total : (∑i,(eraseMiddle M A i).card) ≤ Fintype.card (Fin n) := by
    rw [←size]
    exact sum_le_sum (fun i _ => by by_cases hm : i∈M <;> simp [eraseMiddle,hm])
  have expGap : mean (fun v => (Z v:ℝ)) ≤ (D:ℝ)*n := by
    have h := gap_mean (eraseMiddle M A) H s cap total
    apply le_trans ?_ (by simpa only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Fintype.card_fin] using h)
    apply mean_mono
    intro v
    simp only [Z,Nat.cast_sum,Nat.cast_pow]
    exact sum_le_sum fun d _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast gap_dominated H M A v d) 2
  have tail := ToroidalSixNamed.tail_mean_strong A size
  rw [Fintype.card_fin] at tail
  obtain ⟨v,priceBound,ltail,gaps⟩ := choose_layout n D F (largeSquare A) Z m0 expPrice tail expGap
  refine ⟨v, le_trans ?_ priceBound,ltail,gaps⟩
  apply sum_le_sum
  intro y _
  by_cases act : active M (rowShape A v y)
  · simpa only [if_pos act] using mixed_le H (rowShape A v y) act.1
  · simpa only [if_neg act] using plain_price_nonneg (rowShape A v y)
theorem prepared {n:ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (mass : S.card=n)
    (rough : 128^63 < n.minFac) (H M : Finset (Fin n)) (s:ℕ)
    (small : ∀i, i∉H → i∉M → (column S i).card ≤ s) :
    ∃v : Fin n → Fin n,
      let A := column S
      let R := rowShape A v
      shortPairs n (128^63) = ∅ ∧ mixedTotal H M R ≤ 91/100*(n:ℝ) ∧
      10^19*largeSquare A v ≤ n ∧
      (∑d∈univ.erase 0,(dustGap H M R d)^2) ≤ 100*((8+8*H.card^2)*s+1)*n ∧
      (∑y∈removed M R,(R y).card^2) ≤ largeSquare A v + 4096*(∑i∈M,(A i).card) ∧
      (∑y∈removed M R,(R y).card) ≤ largeSquare A v + 64*(∑i∈M,(A i).card) := by
  have size : (∑i,(column S i).card)=n := by
    apply Eq.trans _ mass
    simp only [column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  obtain ⟨v,mc,ltail,gaps⟩ := joint (column S) size H M s small
  exact ⟨v,shortPairs_empty _ rough,mc,ltail,gaps,removed_squares _ v M,removed_marks _ v M⟩
end ToroidalDust
namespace ToroidalGeneralRuleCost
variable [ToroidalRowRule]
open ToroidalUniformPrice (column)
open Finset ToroidalGapMoment ToroidalFourLarge ToroidalTwoGiant
open ToroidalDust (eraseMiddle dustGap remaining active removed removed_squares removed_marks)
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
private theorem gap_dominated (H M : Finset G) (A : G → Finset G) (v : G → G) (d : G) :
    dustGap H M (rowShape A v) d ≤ resGap H (eraseMiddle M A) v d := by
  apply sum_le_sum
  intro y _
  apply card_le_card
  intro i hi
  obtain ⟨_,hit,next,light⟩ := mem_filter.mp hi
  have keep : remaining M (rowShape A v y) ⊆ rowShape (eraseMiddle M A) v y := by
    intro j hj
    by_cases activeRow : active M (rowShape A v y)
    · have member : j ∈ rowShape A v y := by simpa [remaining,activeRow] using hj
      have off := (disjoint_left.mp activeRow.2) member
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simpa only [eraseMiddle,if_neg off] using (mem_filter.mp member).2⟩
    · simp [remaining,activeRow] at hj
  exact mem_filter.mpr ⟨mem_univ _,keep hit,keep next,light⟩
theorem joint {n:ℕ} [NeZero n] (A : Fin n → Finset (Fin n)) (mass : (∑i,(A i).card)=n)
    (meanBound : ToroidalGeneralRuleCost.MeanBound n)
    (H M : Finset (Fin n)) (s:ℕ) (small : ∀i, i∉H → i∉M → (A i).card ≤ s) :
    ∃v : Fin n → Fin n,
      mixedTotal H M (rowShape A v) ≤ 997/1000*(n:ℝ) ∧ 10^19*largeSquare A v ≤ n ∧
      (∑d∈univ.erase 0,(dustGap H M (rowShape A v) d)^2) ≤
        1000*((8+8*H.card^2)*s+1)*n := by
  let D := (8+8*H.card^2)*s
  let F (v : Fin n → Fin n) := ∑ y, fee (rowShape A v y)
  let Z (v : Fin n → Fin n) := ∑d∈univ.erase 0,(dustGap H M (rowShape A v) d)^2
  have size : (∑i,(A i).card)=Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using mass
  have m0 (v) : 0 ≤ F v := sum_nonneg (fun y _ => fee_nonneg _)
  have expPrice : mean F ≤ (199/200)*(n:ℝ) := by
    rw [show mean F = _ from all_rows A (fee)]
    have h := meanBound (density A) (density_range A) (density_total A size)
    simp only [Fintype.card_fin]
    have loosen := h
    exact (mul_le_mul_of_nonneg_left loosen (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (by ring)
  have cap (i) (hi:i∉H) : (eraseMiddle M A i).card ≤ s := by
    by_cases hm : i∈M
    · simp [eraseMiddle,hm]
    · simpa [eraseMiddle,hm] using small i hi hm
  have total : (∑i,(eraseMiddle M A i).card) ≤ Fintype.card (Fin n) := by
    rw [←size]
    exact sum_le_sum (fun i _ => by by_cases hm : i∈M <;> simp [eraseMiddle,hm])
  have expGap : mean (fun v => (Z v:ℝ)) ≤ (D:ℝ)*n := by
    have h := gap_mean (eraseMiddle M A) H s cap total
    apply le_trans ?_ (by simpa only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Fintype.card_fin] using h)
    apply mean_mono
    intro v
    simp only [Z,Nat.cast_sum,Nat.cast_pow]
    exact sum_le_sum fun d _ => pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast gap_dominated H M A v d) 2
  have tail := ToroidalSixNamed.tail_mean_strong A size
  rw [Fintype.card_fin] at tail
  obtain ⟨v,priceBound,ltail,gaps⟩ := ToroidalTripleSlack.choose_layout n D F (largeSquare A) Z m0 expPrice tail expGap
  refine ⟨v, le_trans ?_ priceBound,ltail,gaps⟩
  apply sum_le_sum
  intro y _
  by_cases act : active M (rowShape A v y)
  · simpa only [if_pos act] using mixed_le H (rowShape A v y)
  · simpa only [if_neg act] using fee_nonneg (rowShape A v y)
theorem prepared {n:ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (mass : S.card=n)
    (meanBound : ToroidalGeneralRuleCost.MeanBound n)
    (H M : Finset (Fin n)) (s:ℕ)
    (small : ∀i, i∉H → i∉M → (column S i).card ≤ s) :
    ∃v : Fin n → Fin n,
      let A := column S
      let R := rowShape A v
      mixedTotal H M R ≤ 997/1000*(n:ℝ) ∧
      10^19*largeSquare A v ≤ n ∧
      (∑d∈univ.erase 0,(dustGap H M R d)^2) ≤ 1000*((8+8*H.card^2)*s+1)*n ∧
      (∑y∈removed M R,(R y).card^2) ≤ largeSquare A v + 4096*(∑i∈M,(A i).card) ∧
      (∑y∈removed M R,(R y).card) ≤ largeSquare A v + 64*(∑i∈M,(A i).card) := by
  have size : (∑i,(column S i).card)=n := by
    apply Eq.trans _ mass
    simp only [column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  obtain ⟨v,mc,ltail,gaps⟩ := joint (column S) size meanBound H M s small
  exact ⟨v,mc,ltail,gaps,removed_squares _ v M,removed_marks _ v M⟩
end ToroidalGeneralRuleCost
namespace N54MassCut
open Finset
def band (n a b : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => a ≤ i.val ∧ i.val < b)
private def before (n a : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < a)
private theorem sum_band {n a b : ℕ} (ab : a ≤ b) (p : Fin n → ℝ) :
    (∑i ∈ before n b,p i) = (∑i ∈ before n a,p i) + ∑i ∈ band n a b,p i := by
  have eq : before n b=before n a ∪ band n a b := by
    ext i
    simp only [before,band,mem_filter,mem_univ,true_and,mem_union]
    omega
  have dis : Disjoint (before n a) (band n a b) := by
    apply disjoint_left.mpr
    intro i x y
    exact (Nat.not_le_of_gt (mem_filter.mp x).2) (mem_filter.mp y).2.1
  rw [eq,sum_union dis]
private theorem rank_bound {n : ℕ} (p : Fin n → ℝ) (positive : ∀i,0 ≤ p i)
    (sorted : Antitone p) (mass : (∑i,p i) ≤ 1) (i : Fin n) :
    ((i.val+1:ℕ):ℝ)*p i ≤ 1 := by
  calc
    _ = ∑j ∈ Iic i,p i := by simp [Fin.card_Iic,nsmul_eq_mul]
    _ ≤ ∑j ∈ Iic i,p j := sum_le_sum (fun j mem => sorted (mem_Iic.mp mem))
    _ ≤ ∑j,p j := sum_le_univ_sum_of_nonneg positive
    _ ≤ _ := mass
theorem select (start : ℕ) (η : ℝ) (eta_pos : 0 < η)
    (ε : ℕ → ℝ) (eps_pos : ∀h,0 < ε h) :
    ∃K : ℕ, ∃cut : ℕ → ℕ, cut 0=start ∧ StrictMono cut ∧ 1 < (K:ℝ)*η ∧
      (∀j,1/ε (cut j) < (cut (j+1):ℝ)) ∧
      ∀n : ℕ, ∀p : Fin n → ℝ, (∀i,0 ≤ p i) → Antitone p → (∑i,p i) ≤ 1 →
        ∃j < K, (∑i ∈ band n (cut j) (cut (j+1)),p i) ≤ η ∧
          ∀i : Fin n,cut (j+1) ≤ i.val → p i < ε (cut j) := by
  choose next hnext using (fun h : ℕ => exists_nat_gt (1/ε h))
  obtain ⟨K,hK⟩:=exists_nat_gt (1/η)
  let cut : ℕ → ℕ := Nat.rec start (fun _ h => max (h+1) (next h))
  have step (j : ℕ) : cut j < cut (j+1) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have mono := strictMono_nat_of_lt_succ step
  have large (j : ℕ) : 1/ε (cut j) < (cut (j+1):ℝ) := by
    apply (hnext (cut j)).trans_le
    exact_mod_cast (Nat.le_max_right (cut j+1) (next (cut j)))
  have Keta := (div_lt_iff₀ eta_pos).mp hK
  refine ⟨K,cut,rfl,mono,Keta,large,?_⟩
  intro n p positive sorted mass
  have middle : ∃j < K, (∑i ∈ band n (cut j) (cut (j+1)),p i) ≤ η := by
    by_contra! big
    have grows (j : ℕ) (hj : j ≤ K) : (j:ℝ)*η ≤ ∑i ∈ before n (cut j),p i := by
      induction j with
      | zero => simpa only [Nat.cast_zero,zero_mul] using
          (sum_nonneg (s:=before n (cut 0)) (fun i _ => positive i))
      | succ j ih =>
        have low:=ih (by omega)
        have gain:=big j (by omega)
        rw [sum_band (step j).le p,Nat.cast_succ,add_mul,one_mul]
        linarith
    exact (not_lt_of_ge ((grows K le_rfl).trans ((sum_le_univ_sum_of_nonneg positive).trans mass))) Keta
  obtain ⟨j,hj,cap⟩:=middle
  refine ⟨j,hj,cap,?_⟩
  intro i tailpos
  by_contra! high
  have lim : 1 < (cut (j+1):ℝ)*ε (cut j) := (div_lt_iff₀ (eps_pos _)).mp (large j)
  have top : (cut (j+1):ℝ)*ε (cut j) ≤ ((i.val+1:ℕ):ℝ)*p i :=
    mul_le_mul (by exact_mod_cast (Nat.le_succ_of_le tailpos)) high (eps_pos _).le (by positivity)
  exact (not_lt_of_ge (top.trans (rank_bound p positive sorted mass i))) lim
theorem uniform (η : ℝ) (eta_pos : 0 < η) (ε : ℕ → ℝ) (eps_pos : ∀h,0 < ε h)
    (onset : ℕ → ℕ) :
    ∃N : ℕ, ∀n ≥ N, ∀p : Fin n → ℝ, (∀i,0 ≤ p i) → Antitone p → (∑i,p i) ≤ 1 →
      ∃h k : ℕ, 1 ≤ h ∧ h < k ∧ k ≤ n ∧ onset h ≤ n ∧
        (∑i ∈ band n h k,p i) ≤ η ∧ ∀i : Fin n,k ≤ i.val → p i < ε h := by
  obtain ⟨K,cut,first,inc,_,_,works⟩:=select 1 η eta_pos ε eps_pos
  let threshold := (range K).sup (fun j => onset (cut j))
  refine ⟨max (cut K) threshold,?_⟩
  intro n big p pos sorted mass
  obtain ⟨j,jK,mid,dust⟩:=works n p pos sorted mass
  have left : 1 ≤ cut j := first ▸ inc.monotone (Nat.zero_le j)
  have right : cut (j+1) ≤ n :=
    (inc.monotone (Nat.succ_le_of_lt jK)).trans ((Nat.le_max_left _ _).trans big)
  have size : onset (cut j) ≤ threshold :=
    Finset.le_sup (f:=fun z=> onset (cut z)) (mem_range.mpr jK)
  exact ⟨cut j,cut (j+1),left,inc (Nat.lt_succ_self _),right,
    size.trans ((Nat.le_max_right _ _).trans big),mid,dust⟩
end N54MassCut
namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment
theorem physical_cut (B onset : ℕ → ℕ) :
    ∃N:ℕ,∀n ≥ N,∀ [NeZero n],∀ A:Fin n → Finset (Fin n), (∑i,(A i).card)=n →
      ∃ (H M : Finset (Fin n)) (s:ℕ), H.Nonempty ∧ Disjoint H M ∧
      onset H.card ≤ n ∧ B H.card*(s+1) ≤ n ∧
      10^22*(∑i∈M,(A i).card) ≤ n ∧ ∀i, i∉H → i∉M → (A i).card ≤ s := by
  classical
  let den (h:ℕ) := 2*(B h+1)
  obtain ⟨N,works⟩ := N54MassCut.uniform (1/10^22) (by norm_num)
    (fun h=>1/(den h:ℝ)) (fun h=> by dsimp [den]; positivity)
    (fun h=> max (onset h) (den h))
  refine ⟨N,?_⟩
  intro n large inst A mass
  let pp := density A
  let rev (i:Fin n) : ℝᵒᵈ := OrderDual.toDual (pp i)
  let e := Tuple.sort rev
  let p (i:Fin n) := pp (e i)
  have sorted : Antitone p := Tuple.monotone_sort rev
  have total : (∑i,p i)=1 := (Equiv.sum_comp e pp).trans (density_total A (by simpa using mass))
  obtain ⟨h,k,h1,hk,kn,large',middle,dust⟩ := works n large p (fun i=>(density_range A (e i)).1) sorted total.le
  have hn : h ≤ n := hk.le.trans kn
  let head : Fin h ↪ Fin n := (Fin.castLEEmb hn).trans e.toEmbedding
  let H := (univ:Finset (Fin h)).map head
  let M := (N54MassCut.band n h k).map e.toEmbedding
  have cardH : H.card=h := by simp [H]
  have inH (i:Fin n) : e i ∈ H ↔ i.val < h := by
    constructor
    · intro hi
      obtain ⟨j,_,eq⟩ := mem_map.mp hi
      have je : Fin.castLE hn j = i := e.injective eq
      exact je ▸ j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val,hi⟩,mem_univ _,congrArg e (Fin.ext rfl)⟩
  have inM (i:Fin n) : e i ∈ M ↔ h ≤ i.val ∧ i.val < k := by
    simp [M,N54MassCut.band]
  have dj : Disjoint H M := by
    apply disjoint_left.mpr
    intro x hx mx
    have he := inH (e.symm x)
    have me := inM (e.symm x)
    rw [e.apply_symm_apply] at he me
    exact (Nat.not_le_of_gt (he.mp hx)) (me.mp mx).1
  have npos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have on := (Nat.le_max_left (onset h) (den h)).trans large'
  have lim := (Nat.le_max_right (onset h) (den h)).trans large'
  let s := n / den h
  have ds : den h*s ≤ n := by
    rw [mul_comm]
    exact Nat.div_mul_le_self n (den h)
  have room : B h*(s+1) ≤ n := by
    dsimp only [den] at ds lim
    nlinarith only [lim,ds]
  have wsum : (∑i∈M,(A i).card:ℕ)/(n:ℝ) = ∑i∈N54MassCut.band n h k,p i := by
    dsimp only [p,pp,density]
    simp only [M,sum_map,Function.Embedding.coeFn_mk,
      Nat.cast_sum,Fintype.card_fin,Finset.sum_div]
  have mid : (10^22:ℕ)*(∑i∈M,(A i).card) ≤ n := by
    rw [←wsum] at middle
    have h' := (div_le_iff₀ npos).mp middle
    exact_mod_cast (by linarith only [h'] : (10^22:ℝ)*((∑i∈M,(A i).card:ℕ):ℝ) ≤ n)
  refine ⟨H,M,s,card_pos.mp (by rw [cardH]; omega),dj,by simpa only [cardH] using on,by simpa only [cardH] using room,mid,?_⟩
  intro x hx mx
  let j := e.symm x
  have back : e j=x := e.apply_symm_apply _
  have tail : k ≤ j.val := by
    have he:=inH j
    have me:=inM j
    rw [back] at he me
    have hj : h ≤ j.val := le_of_not_gt (fun hj => hx (he.mpr hj))
    exact le_of_not_gt (fun hjk => mx (me.mpr ⟨hj,hjk⟩))
  have cap := dust j tail
  change density A (e j)<1/(den h:ℝ) at cap
  simp only [density,Fintype.card_fin,back] at cap
  have dp : 0< den h := by dsimp [den]; omega
  have dr : 0<(den h:ℝ) := by exact_mod_cast dp
  have cap' := (div_lt_div_iff₀ npos dr).mp cap
  apply (Nat.le_div_iff_mul_le dp).mpr
  exact_mod_cast (by linarith only [cap'] : ((A x).card:ℝ)*(den h:ℝ) ≤ n)
end ToroidalDust
namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
def height (v : K → K) (P : K × K) := P.2 + v P.1
def fiber (S : Finset (K × K)) (v : K → K) (y : K) :=
  S.filter (fun P => height v P = y)
def weight (S : Finset (K × K)) (v : K → K) :=
  ∑ y : K, (fiber S v y).card * ((fiber S v y).card - 1)
private theorem pair_bound (P Q : K × K) (hne : P ≠ Q) :
    Fintype.card K * ((univ : Finset (K → K)).filter (fun v => height v P = height v Q)).card
      ≤ Fintype.card (K → K) := by
  classical
  let T := (univ : Finset (K → K)).filter (fun v => height v P = height v Q)
  let encode : K × T → (K → K) := fun z => Function.update z.2.val P.1 z.1
  have inj : Function.Injective encode := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Function.update v.val P.1 x = Function.update w.val P.1 y at h
    have hxy : x = y := by simpa using congrFun h P.1
    have hv := (mem_filter.mp v.property).2
    have hw := (mem_filter.mp w.property).2
    change P.2 + v.val P.1 = Q.2 + v.val Q.1 at hv
    change P.2 + w.val P.1 = Q.2 + w.val Q.1 at hw
    have different : Q.1 ≠ P.1 := by
      intro eq
      rw [eq] at hv
      exact hne (Prod.ext eq.symm (add_right_cancel hv))
    have agree (k : K) (hk : k ≠ P.1) : v.val k = w.val k := by
      simpa [Function.update_of_ne hk] using congrFun h k
    apply Prod.ext hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = P.1
    · subst k
      exact add_left_cancel (hv.trans ((congrArg (fun z => Q.2 + z) (agree Q.1 different)).trans hw.symm))
    · exact agree k hk
  simpa only [Fintype.card_prod, Fintype.card_coe, T] using Fintype.card_le_of_injective encode inj
def across (S : Finset (K × K)) := S.offDiag.filter (fun e => e.1.1 ≠ e.2.1)
private theorem weight_le_clashes (S : Finset (K × K)) (v : K → K) :
    weight S v ≤ ((across S).filter (fun e => height v e.1 = height v e.2)).card := by
  classical
  let part := fun y => (fiber S v y).offDiag
  have dis : (↑(univ : Finset K) : Set K).PairwiseDisjoint part := by
    intro u _ z _ huz
    apply disjoint_left.mpr
    intro e he hf
    exact huz (((mem_filter.mp (mem_offDiag.mp he).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp hf).1).2)
  have incl : univ.biUnion part ⊆ (across S).filter (fun e => height v e.1 = height v e.2) := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hy
    obtain ⟨p,ep⟩ := mem_filter.mp hp
    obtain ⟨q,eq⟩ := mem_filter.mp hq
    have equalRows := ep.trans eq.symm
    have different : e.1.1 ≠ e.2.1 := by
      intro ex
      unfold height at equalRows
      rw [ex] at equalRows
      exact ne (Prod.ext ex (add_right_cancel equalRows))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨p,q,ne⟩,different⟩, equalRows⟩
  have hc := card_le_card incl
  rw [card_biUnion dis] at hc
  simpa only [weight, part, offDiag_card, Nat.mul_sub, Nat.mul_one] using hc
theorem light_vertical (S : Finset (K × K)) :
    ∃ v : K → K, Fintype.card K * weight S v ≤ (across S).card := by
  classical
  let clash (v : K → K) (e : (K×K) × (K×K)) : Nat := if height v e.1 = height v e.2 then 1 else 0
  have pair (e) (he : e ∈ across S) :
      Fintype.card K * (∑ v : K → K, clash v e) ≤ Fintype.card (K→K) := by
    simpa only [clash, Finset.card_filter] using pair_bound e.1 e.2 (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have point (v : K → K) : weight S v ≤ ∑ e ∈ across S, clash v e := by
    simpa only [clash, Finset.card_filter] using weight_le_clashes S v
  have all : (∑ v : K → K, Fintype.card K * weight S v) ≤ (across S).card * Fintype.card (K→K) := calc
    _ ≤ ∑ v : K → K, Fintype.card K * (∑ e ∈ across S, clash v e) :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (point v))
    _ = ∑ e ∈ across S, Fintype.card K * (∑ v : K → K, clash v e) := by
      simp only [Finset.mul_sum]; rw [sum_comm]
    _ ≤ ∑ _e ∈ across S, Fintype.card (K→K) := sum_le_sum pair
    _ = _ := by simp
  by_contra! bad
  have gt : (∑ _v : K → K, (across S).card) < ∑ v : K→K, Fintype.card K * weight S v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun v _ => bad v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at gt
  rw [Nat.mul_comm (across S).card] at all
  exact (Nat.not_lt_of_ge all) (by simpa using gt)
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim
theorem sparse_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (size : ∑ i ∈ s, (R i).card ≤ Fintype.card K)
    (light : 2 * (∑ i ∈ s, (R i).card*((R i).card-1)) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R s
  intro u incl i hi small
  let t := u.erase i
  have size' : (∑ j ∈ u, (R j).card) ≤ Fintype.card K :=
    (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega)).trans size
  have light' : 2*(∑ j ∈ u, (R j).card*((R j).card-1)) < Fintype.card K :=
    (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega))).trans_lt light
  have sz := u.sum_erase_add (fun j => (R j).card) hi
  have wt := u.sum_erase_add (fun j => (R j).card*((R j).card-1)) hi
  change (∑ j ∈ t, (R j).card) + _ = _ at sz
  change (∑ j ∈ t, (R j).card*((R j).card-1)) + _ = _ at wt
  change (∑ j ∈ t, (R i).card*(R j).card) < Fintype.card K
  by_cases smallrow : (R i).card ≤ 1
  · by_cases zero : (R i).card = 0
    · simp only [zero, zero_mul, Finset.sum_const_zero]
      omega
    · have one : (R i).card = 1 := by omega
      simp only [one, one_mul]
      omega
  · have individual (j) (hj : j ∈ t) :
        (R i).card*(R j).card ≤ 2*((R j).card*((R j).card-1)) := by
      have m := small j (Finset.mem_of_mem_erase hj)
      have v : (R i).card ≤ 2*((R j).card-1) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card] using
        Nat.mul_le_mul_right (R j).card v
    have total : (∑ j ∈ t, (R i).card*(R j).card) ≤ 2*(∑ j ∈ t, (R j).card*((R j).card-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum individual
    omega
theorem transversal_of_across (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(across S).card < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  obtain ⟨v,hv⟩ := light_vertical S
  have bound : 2*weight S v < Fintype.card K := by
    by_contra! nh
    have lower := Nat.mul_le_mul_left (Fintype.card K) nh
    have upper := Nat.mul_le_mul_left 2 hv
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card K) 2, Nat.mul_assoc] at lower
    omega
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have card (y : K) : (R y).card=(fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have total : ∑ y : K, (R y).card = S.card := by
    simp_rw [card]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  obtain ⟨h,hh⟩ := sparse_pack R univ (total.trans_le size) (by simpa only [card,weight] using bound)
  refine ⟨v,h,?_⟩
  intro P Q eq
  change P.val.1 + h (height v P.val) = Q.val.1 + h (height v Q.val) at eq
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq
    exact Subtype.ext (unique (add_right_cancel eq) same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (hh _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq).elim
theorem partial_transversal (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(S.card*(S.card-1)) < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  apply transversal_of_across S size
  have sub : (across S).card ≤ S.offDiag.card := card_le_card (filter_subset _ _)
  have exactCount : S.offDiag.card = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [exactCount] at sub
  exact (Nat.mul_le_mul_left 2 sub).trans_lt density
theorem board {n : Nat} [NeZero n] (S : Finset (Fin n × Fin n)) (size : S.card ≤ n)
    (density : 2*(S.card*(S.card-1)) < n*n) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  let T := S.image Prod.swap
  have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨v,h,hh⟩ := partial_transversal T (by simpa only [card,Fintype.card_fin] using size)
    (by simpa only [card,Fintype.card_fin] using density)
  refine ⟨v,h,?_⟩
  intro P Q eq
  let swapCell (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
  have e : swapCell P = swapCell Q := hh (a₁:=swapCell P) (a₂:=swapCell Q) eq
  exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))
end ToroidalPartial
namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def occupied (R : G → Finset G) (rows : Finset G) (old : G → G) : Finset G :=
  rows.biUnion (fun y => (R y).map (Equiv.addRight (old y)).toEmbedding)
theorem place_selected (R : G → Finset G) (I : Finset G)
    (cost : (∑y∈I,(R y).card^2) < Fintype.card G) :
    ∃ old : G → G, ∀ y ∈ I, ∀ z ∈ I, y ≠ z → ∀ a ∈ R y, ∀ b ∈ R z,
      a+old y ≠ b+old z := by
  apply ToroidalPartial.ordered_pack R I
  intro J sub i hi least
  apply lt_of_le_of_lt _ cost
  calc
    _ ≤ ∑j∈J.erase i,(R j).card^2 := by
      apply sum_le_sum
      intro j hj
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (least j (mem_erase.mp hj).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans sub) (fun _ _ _ => Nat.zero_le _)
theorem residual_size (M R : Finset G) : (remaining M R).card ≤ 64 ∧ Disjoint (remaining M R) M := by
  by_cases h : active M R
  · simpa only [remaining,if_pos h] using (show R.card ≤ 64 ∧ Disjoint R M from h)
  · simp [remaining,h]
theorem board {B onset : ℕ → ℕ} :
    ∃N:ℕ,∀ n ≥ N,∀ [NeZero n],128^63 < n.minFac →
      ∀ S:Finset (Fin n × Fin n),S.card=n →
      ∃ (H M : Finset (Fin n)) (s:ℕ) (v old : Fin n → Fin n),
        let A := column S
        let R := rowShape A v
        let J := removed M R
        let U := occupied R J old
        H.Nonempty ∧ Disjoint H M ∧ onset H.card ≤ n ∧ B H.card*(s+1) ≤ n ∧
        10^22*(∑i∈M,(A i).card) ≤ n ∧ (∀i, i∉H → i∉M → (A i).card ≤ s) ∧
        (∀ y ∈ J, ∀ z ∈ J, y ≠ z → ∀ a ∈ R y, ∀ b ∈ R z, a+old y ≠ b+old z) ∧
        10^18*U.card ≤ n ∧ shortPairs n (128^63) = ∅ ∧
        mixedTotal H M R ≤ 91/100*(n:ℝ) ∧ 10^19*largeSquare A v ≤ n ∧
        (∑d∈univ.erase 0,(dustGap H M R d)^2) ≤ 100*((8+8*H.card^2)*s+1)*n ∧
        ∀ y, (remaining M (R y)).card ≤ 64 ∧ Disjoint (remaining M (R y)) M := by
  obtain ⟨N,works⟩ := physical_cut B onset
  refine ⟨N,?_⟩
  intro n big inst rough S mass
  let A := column S
  have size : (∑i,(A i).card)=n := by
    apply Eq.trans _ mass
    simp only [A,column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  obtain ⟨H,M,s,non,dis,on,room,mid,small⟩ := works n big A size
  obtain ⟨v,empty,cost,tail,gap,squares,marks⟩ := prepared S mass rough H M s small
  let R := rowShape A v
  let J := removed M R
  have sq : (∑y∈J,(R y).card^2) < Fintype.card (Fin n) := by
    change (∑y∈J,(R y).card^2) ≤ largeSquare A v + 4096*(∑i∈M,(A i).card) at squares
    apply squares.trans_lt
    rw [Fintype.card_fin]
    change 10^19*largeSquare A v ≤ n at tail
    have np := NeZero.pos n
    omega
  obtain ⟨old,sep⟩ := place_selected R J sq
  have h : (occupied R J old).card ≤ ∑y∈J,(R y).card := by
    simpa only [occupied,card_map] using card_biUnion_le (s:=J) (t:=fun y=>(R y).map (Equiv.addRight (old y)).toEmbedding)
  have cap : 10^18*(occupied R J old).card ≤ n := by
    change (∑y∈J,(R y).card) ≤ largeSquare A v + 64*(∑i∈M,(A i).card) at marks
    change 10^19*largeSquare A v ≤ n at tail
    omega
  exact ⟨H,M,s,v,old,non,dis,on,room,mid,small,sep,cap,empty,cost,tail,gap,
    fun y => residual_size M (R y)⟩
end ToroidalDust
namespace ToroidalDust
open Finset ToroidalTwoGiant
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def rawRow (M R : Finset G) : Finset G :=
  if 2 ≤ R.card then remaining M R else ∅
theorem raw_sub (M R : Finset G) : rawRow M R ⊆ remaining M R := by
  by_cases h : 2 ≤ R.card <;> simp [rawRow,h]
theorem remaining_sub (M R : Finset G) : remaining M R ⊆ R := by
  by_cases h : active M R <;> simp [remaining,h]
theorem raw_card (M R : Finset G) : (rawRow M R).card ≤ 64 :=
  (card_le_card (raw_sub M R)).trans (residual_size M R).1
theorem raw_gap (H M : Finset G) (R : G → Finset G) :
    (∑ d∈univ.erase 0,(∑y,(sourcePairs H (rawRow M (R y)) d).card)^2) ≤
      ∑ d∈univ.erase 0,(dustGap H M R d)^2 := by
  apply sum_le_sum
  intro d _
  apply Nat.pow_le_pow_left _ 2
  apply sum_le_sum
  intro y _
  apply card_le_card
  intro i hi
  obtain ⟨_,ia,ib,off⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,raw_sub _ _ ia,raw_sub _ _ ib,off⟩
end ToroidalDust
namespace ToroidalGeneralRuleBoard
variable [ToroidalRowRule]
open Finset ToroidalUniformPrice ToroidalGapMoment ToroidalDust
open scoped Classical
variable {n:ℕ} [NeZero n]
theorem medium_empty_cost (H : Finset (Fin n)) : ToroidalGeneralRuleCost.mixed H ∅ = 0 := by simp [ToroidalGeneralRuleCost.mixed]
theorem medium_raw_cost (H M : Finset (Fin n)) (R : (Fin n) → Finset (Fin n)) :
    ToroidalGeneralRuleCost.mixedTotal H ∅ (fun y => rawRow M (R y)) = ToroidalGeneralRuleCost.mixedTotal H M R := by
  unfold ToroidalGeneralRuleCost.mixedTotal
  apply sum_congr rfl
  intro y _
  have on : active ∅ (rawRow M (R y)) := ⟨raw_card _ _,disjoint_empty_right _⟩
  rw [if_pos on]
  by_cases a : active M (R y)
  · rw [if_pos a]
    by_cases b : 2 ≤ (R y).card
    · simp only [rawRow,remaining,if_pos a,if_pos b]
    · have tiny : (R y).card ≤ 1 := by omega
      simp [rawRow,b,ToroidalGeneralRuleCost.mixed,tiny]
  · by_cases b : 2 ≤ (R y).card <;> simp [rawRow,remaining,a,b,medium_empty_cost]
theorem vertical_board {B onset : ℕ → ℕ} :
    ∃N:ℕ,∀ n ≥ N,∀ [NeZero n],
      ∀ S:Finset (Fin n × Fin n),S.card=n → ToroidalGeneralRuleCost.MeanBound n →
      ∃ (H M : Finset (Fin n)) (s:ℕ) (v old : Fin n → Fin n),
        let A := column S
        let R := rowShape A v
        let J := removed M R
        let U := occupied R J old
        H.Nonempty ∧ Disjoint H M ∧ onset H.card ≤ n ∧ B H.card*(s+1) ≤ n ∧
        10^22*(∑i∈M,(A i).card) ≤ n ∧ (∀i, i∉H → i∉M → (A i).card ≤ s) ∧
        (∀ y ∈ J, ∀ z ∈ J, y ≠ z → ∀ a ∈ R y, ∀ b ∈ R z, a+old y ≠ b+old z) ∧
        10^18*U.card ≤ n ∧
        ToroidalGeneralRuleCost.mixedTotal H M R ≤ 997/1000*(n:ℝ) ∧ 10^19*largeSquare A v ≤ n ∧
        (∑d∈univ.erase 0,(dustGap H M R d)^2) ≤ 1000*((8+8*H.card^2)*s+1)*n ∧
        ∀ y, (remaining M (R y)).card ≤ 64 ∧ Disjoint (remaining M (R y)) M := by
  obtain ⟨N,works⟩ := physical_cut B onset
  refine ⟨N,?_⟩
  intro n big inst S mass meanBound
  let A := column S
  have size : (∑i,(A i).card)=n := by
    apply Eq.trans _ mass
    simp only [A,column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  obtain ⟨H,M,s,non,dis,on,room,mid,small⟩ := works n big A size
  obtain ⟨v,cost,tail,gap,squares,marks⟩ := ToroidalGeneralRuleCost.prepared S mass meanBound H M s small
  let R := rowShape A v
  let J := removed M R
  have sq : (∑y∈J,(R y).card^2) < Fintype.card (Fin n) := by
    change (∑y∈J,(R y).card^2) ≤ largeSquare A v + 4096*(∑i∈M,(A i).card) at squares
    apply squares.trans_lt
    rw [Fintype.card_fin]
    change 10^19*largeSquare A v ≤ n at tail
    have np := NeZero.pos n
    omega
  obtain ⟨old,sep⟩ := place_selected R J sq
  have h : (occupied R J old).card ≤ ∑y∈J,(R y).card := by
    simpa only [occupied,card_map] using card_biUnion_le (s:=J) (t:=fun y=>(R y).map (Equiv.addRight (old y)).toEmbedding)
  have cap : 10^18*(occupied R J old).card ≤ n := by
    change (∑y∈J,(R y).card) ≤ largeSquare A v + 64*(∑i∈M,(A i).card) at marks
    change 10^19*largeSquare A v ≤ n at tail
    omega
  exact ⟨H,M,s,v,old,non,dis,on,room,mid,small,sep,cap,cost,tail,gap,
    fun y => residual_size M (R y)⟩
end ToroidalGeneralRuleBoard
namespace ToroidalFourLarge
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (J : Type*) [Fintype J] [LinearOrder J]
def StrictMinimum (B : Finset I) (f : I→J) (x : I) : Prop :=
  x∈B ∧ ∀ y∈B, y≠x → f x < f y
noncomputable def firstAt (B : Finset I) (x : I) : Finset (I→J) := by
  classical exact univ.filter (fun f=> StrictMinimum J B f x)
noncomputable def firstIn (B C : Finset I) : Finset (I→J) := by
  classical exact C.biUnion (firstAt J B)
noncomputable def distinctOn (B : Finset I) : Finset (I→J) := by
  classical exact univ.filter (fun f=> Set.InjOn f (↑B : Set I))
theorem firstAt_card (B : Finset I) {x y : I} (hx : x∈B) (hy : y∈B) :
    (firstAt J B x).card = (firstAt J B y).card := by
  classical
  suffices leq : ∀ u∈B, ∀ v∈B, (firstAt J B u).card ≤ (firstAt J B v).card from
    le_antisymm (leq x hx y hy) (leq y hy x hx)
  intro u hu v hv
  let τ := Equiv.swap u v
  have move : τ v = u := Equiv.swap_apply_right ..
  have preserved {z : I} (hz : z∈B) : τ z∈B := by
    by_cases zu : z=u
    · simpa [τ,zu] using hv
    by_cases zv : z=v
    · simpa [zv,move] using hu
    rwa [show τ z=z from Equiv.swap_apply_of_ne_of_ne zu zv]
  let flip (f : I→J) := f ∘ τ
  have inj : Function.Injective flip := by
    intro f g eq
    funext z
    obtain ⟨w,rfl⟩ := τ.surjective z
    exact congrFun eq w
  have sub : (firstAt J B u).image flip ⊆ firstAt J B v := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    have win : StrictMinimum J B f u := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    refine ⟨hv,?_⟩
    intro z hz zv
    have zu : τ z ≠ u := fun e=> zv (τ.injective (e.trans move.symm))
    change f (τ v) < f (τ z)
    rw [move]
    exact win.2 _ (preserved hz) zu
  exact (card_image_of_injective _ inj).symm.le.trans (card_le_card sub)
theorem firstIn_card (B C : Finset I) (sub : C⊆B) {x : I} (hx : x∈B) :
    (firstIn J B C).card = C.card*(firstAt J B x).card := by
  classical
  have dis : (C : Set I).PairwiseDisjoint (firstAt J B) := by
    intro u _ v _ uv
    apply disjoint_left.mpr
    intro f h1 h2
    have one : StrictMinimum J B f u := (mem_filter.mp h1).2
    have two : StrictMinimum J B f v := (mem_filter.mp h2).2
    exact (lt_asymm (one.2 _ two.1 uv.symm)) (two.2 _ one.1 uv)
  calc
    (firstIn J B C).card = ∑u∈C,(firstAt J B u).card := card_biUnion dis
    _ = ∑_u∈C,(firstAt J B x).card := sum_congr rfl (fun u hu=> firstAt_card J B (sub hu) hx)
    _ = _ := by simp
theorem distinct_subset_first (B : Finset I) (nonempty : B.Nonempty) :
    distinctOn J B ⊆ firstIn J B B := by
  classical
  intro f hf
  have inject : Set.InjOn f (↑B : Set I) := (mem_filter.mp hf).2
  obtain ⟨x,hx,low⟩ := B.exists_min_image f nonempty
  refine mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  refine ⟨hx,?_⟩
  intro y hy ne
  exact lt_of_le_of_ne (low y hy) (fun eq=> ne (inject hx hy eq).symm)
theorem core_lower (B C : Finset I) (nonempty : B.Nonempty) (sub : C⊆B) (e : ℝ)
    (small : e ≤ 1) (size : (1-e)*B.card ≤ C.card)
    (ties : (1-e)*Fintype.card (I→J) ≤ (distinctOn J B).card) :
    (1-e)^2*Fintype.card (I→J) ≤ (firstIn J B C).card := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  have dist : ((distinctOn J B).card:ℝ) ≤ (firstIn J B B).card := by
    exact_mod_cast card_le_card (distinct_subset_first J B ⟨x,hx⟩)
  rw [firstIn_card J B B (fun _ h=> h) hx,Nat.cast_mul] at dist
  rw [firstIn_card J B C sub hx,Nat.cast_mul]
  calc
    (1-e)^2*Fintype.card (I→J) = (1-e)*((1-e)*Fintype.card (I→J)) := by ring
    _ ≤ (1-e)*((B.card:ℝ)*(firstAt J B x).card) :=
      mul_le_mul_of_nonneg_left (ties.trans dist) (by linarith)
    _ = ((1-e)*(B.card:ℝ))*(firstAt J B x).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right size (Nat.cast_nonneg _)
theorem common_minimum {K : Type*} (B C : Finset I) (R : K→Finset I)
    (inside : ∀j,C⊆R j) (outside : ∀j,R j⊆B) {f : I→J} (win : f∈firstIn J B C) :
    ∃ x∈C, ∀j,StrictMinimum J (R j) f x := by
  classical
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp win
  have low : StrictMinimum J B f x := (mem_filter.mp h).2
  exact ⟨x,hx,fun j=>⟨inside j hx,fun y hy ne=> low.2 y (outside j hy) ne⟩⟩
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (J : Type*) [Fintype J] [LinearOrder J]
private noncomputable def collision (u v : I) : Finset (I→J) := by
  classical exact univ.filter (fun f=> f u=f v)
private theorem collision_count {u v : I} (ne : u≠v) :
    (collision J u v).card * Fintype.card J ≤ Fintype.card (I→J) := by
  classical
  let record (p : ↥(collision J u v) × J) := Function.update p.1.val v p.2
  have keep (p : ↥(collision J u v) × J) {z : I} (nz : z≠v) : record p z=p.1.val z :=
    Function.update_of_ne nz ..
  have tied (p : ↥(collision J u v) × J) : p.1.val u=p.1.val v := (mem_filter.mp p.1.property).2
  have inj : Function.Injective record := by
    intro a b eq
    have old {z : I} (nz : z≠v) : a.1.val z=b.1.val z :=
      (keep a nz).symm.trans ((congrFun eq z).trans (keep b nz))
    apply Prod.ext
    · apply Subtype.ext
      funext z
      by_cases zv : z=v
      · rw [zv]
        exact (tied a).symm.trans ((old ne).trans (tied b))
      · exact old zv
    · simpa [record] using congrFun eq v
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective record inj
theorem ties_count (B : Finset I) :
    (distinctOn J B)ᶜ.card*Fintype.card J ≤ B.card*(B.card-1)*Fintype.card (I→J) := by
  classical
  let tie (p : I×I) := collision J p.1 p.2
  have sub : (distinctOn J B)ᶜ ⊆ B.offDiag.biUnion tie := by
    intro f hf
    by_contra outside
    refine (mem_compl.mp hf) (mem_filter.mpr ⟨mem_univ _,?_⟩)
    intro u hu v hv eq
    by_contra ne
    apply outside
    exact mem_biUnion.mpr ⟨(u,v),mem_offDiag.mpr ⟨hu,hv,ne⟩,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  calc
    (distinctOn J B)ᶜ.card*Fintype.card J ≤ (∑p∈B.offDiag,(tie p).card)*Fintype.card J :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑p∈B.offDiag, (tie p).card*Fintype.card J := sum_mul ..
    _ ≤ ∑_p∈B.offDiag,Fintype.card (I→J) := sum_le_sum (fun p hp=> collision_count J (mem_offDiag.mp hp).2.2)
    _ = _ := by simp [offDiag_card,Nat.mul_sub_left_distrib]
theorem distinct_lower [Nonempty J] (B : Finset I) (e : ℝ)
    (alphabet : ((B.card*(B.card-1):ℕ):ℝ) ≤ e*Fintype.card J) :
    (1-e)*(Fintype.card (I→J):ℝ) ≤ (distinctOn J B).card := by
  classical
  have raw : (((distinctOn J B)ᶜ.card:ℝ)*Fintype.card J) ≤
      ((B.card*(B.card-1):ℕ):ℝ)*Fintype.card (I→J) := by exact_mod_cast ties_count J B
  have cap := raw.trans (mul_le_mul_of_nonneg_right alphabet (Nat.cast_nonneg (Fintype.card (I→J))))
  have pos : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  have bad : ((distinctOn J B)ᶜ.card:ℝ) ≤ e*Fintype.card (I→J) := by
    by_contra! h
    nlinarith only [cap,mul_lt_mul_of_pos_right h pos]
  have allNat : (distinctOn J B)ᶜ.card+(distinctOn J B).card=Fintype.card (I→J) := by
    rw [card_compl]
    exact Nat.sub_add_cancel (card_le_univ _)
  have total : ((distinctOn J B)ᶜ.card:ℝ)+(distinctOn J B).card=Fintype.card (I→J) := by exact_mod_cast allNat
  linarith only [total,bad]
noncomputable def sharedFields {K : Type*} (C : Finset I) (R : K→Finset I) : Finset (I→J) := by
  classical exact univ.filter (fun f : I→J => ∃x∈C,∀j,StrictMinimum J (R j) f x)
end ToroidalFourLarge
namespace ToroidalFourLarge
open Filter
theorem radius (q : ℝ) (qp : 0 < q) (small : q < 1) :
    ∃ M : ℕ, ∀ v : ℕ → ℝ, 1 ≤ v 0 → (∀ j : ℕ, v j ≤ (2*(j:ℝ)+1)^3) →
      ∃ i : ℕ, 2*i+1 ≤ M ∧ q*v (2*i+2) ≤ v (2*i) := by
  let t := 1/q
  have tp : 1 < t := (lt_div_iff₀ qp).mpr (by simpa using small)
  have pos : 0 < t := zero_lt_one.trans tp
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 3 tp
  obtain ⟨K,large⟩ := eventually_atTop.1 ((tendsto_order.mp lim).2 (1/125) (by norm_num))
  let k := K+1
  have bound := (div_lt_div_iff₀ (pow_pos pos k) (show (0:ℝ)<125 by norm_num)).mp (large k (by dsimp [k]; omega))
  refine ⟨2*k,?_⟩
  intro v initial growth
  by_contra! bad
  have lb (i : ℕ) (h : i ≤ k) : t^i ≤ v (2*i) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      have step := bad i (by omega)
      have increase : t*v (2*i) ≤ v (2*i+2) := by
        dsimp [t];rw [one_div,←div_eq_inv_mul];exact (div_le_iff₀ qp).mpr (by linarith only [step])
      rw [pow_succ, mul_comm (t^i) t, show 2*(i+1)=2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le).trans increase
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k];omega)
  have base : (2:ℝ)*(2*(k:ℝ))+1 ≤ 5*k := by linarith
  have cap := pow_le_pow_left₀ (by positivity) base 3
  have ub := growth (2*k)
  push_cast at ub
  nlinarith only [lb k le_rfl,cap,ub,bound]
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable def box (a b : G) (m : ℕ) : Finset G :=
  (((Icc (-(m:ℤ)) m) ×ˢ (Icc (-(m:ℤ)) m))).image (fun p : ℤ × ℤ => p.1 • a+p.2 • b)
theorem mem_box (a b x : G) (m : ℕ) : x∈box a b m ↔
    ∃ i j : ℤ, -(m:ℤ) ≤ i ∧ i ≤ m ∧ -(m:ℤ) ≤ j ∧ j ≤ m ∧ i • a+j • b=x := by
  constructor
  · rintro h
    obtain ⟨⟨i,j⟩,ij,eq⟩:=mem_image.mp h
    obtain ⟨hi,hj⟩:=mem_product.mp ij
    exact ⟨i,j,(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,eq⟩
  · rintro ⟨i,j,il,ir,jl,jr,eq⟩
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_Icc.mpr ⟨il,ir⟩,mem_Icc.mpr ⟨jl,jr⟩⟩,eq⟩
theorem box_zero (a b : G) (m : ℕ) : 0∈box a b m :=
  (mem_box ..).mpr ⟨0,0,by omega,by omega,by omega,by omega,by simp [add_comm]⟩
theorem box_size (a b : G) (m : ℕ) : (box a b m).card ≤ (2*m+1)^2 := by
  apply card_image_le.trans
  rw [card_product,Int.card_Icc]
  have side : ((m:ℤ)+1 - -(m:ℤ)).toNat=2*m+1 := by omega
  simp only [side,pow_two,le_refl]
theorem box_add {a b x y : G} {m k : ℕ} (hx : x∈box a b m) (hy : y∈box a b k) : x+y∈box a b (m+k) := by
  obtain ⟨i,j,il,ir,jl,jr,rfl⟩:=(mem_box ..).mp hx
  obtain ⟨u,v,ul,ur,vl,vr,rfl⟩:=(mem_box ..).mp hy
  exact (mem_box ..).mpr ⟨i+u,j+v,by omega,by omega,by omega,by omega,by rw [add_zsmul,add_zsmul];abel⟩
theorem box_neg {a b x : G} {m : ℕ} (hx : x∈box a b m) : -x∈box a b m := by
  obtain ⟨i,j,il,ir,jl,jr,rfl⟩:=(mem_box ..).mp hx
  exact (mem_box ..).mpr ⟨-i,-j,by omega,by omega,by omega,by omega,by simp [add_comm]⟩
theorem box_patch {a b u : G} (hu : u∈box a b 1) (m : ℕ) :
    (∀z∈box a b m,z-u∈box a b (m+1)) ∧
    (∀z∈box a b (m+1),z+u∈box a b (m+2)) := by
  exact ⟨fun z hz => by simpa only [sub_eq_add_neg] using box_add hz (box_neg hu),
    fun z hz => box_add (m:=m+1) (k:=1) hz hu⟩
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def shiftBox (a b x : G) (m : ℕ) := (box a b m).map (Equiv.addRight x).toEmbedding
theorem owner_probability (a b x:G) (S:Finset G) (offsets:S⊆box a b 1) (m:ℕ)
    (e:ℝ) (small:e ≤ 1) (ratio:(1-e)*(box a b (m+2)).card ≤ (box a b m).card)
    (J:Type*) [Fintype J] [LinearOrder J] [Nonempty J]
    (alphabet:(((box a b (m+2)).card * ((box a b (m+2)).card - 1) : ℕ) : ℝ) ≤ e*Fintype.card J) :
    (1-e)^2*Fintype.card (G→J) ≤
      ((univ:Finset (G→J)).filter (fun f=>∃v:G,∀u∈S,StrictMinimum J (shiftBox a b (x+u) (m+1)) f v)).card := by
  classical
  let B:=shiftBox a b x (m+2)
  let C:=shiftBox a b x m
  let H (u:S):=shiftBox a b (x+u.1) (m+1)
  have lower (u:S): C⊆H u := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    apply mem_map.mpr
    refine ⟨v-u.1,(box_patch (offsets u.2) m).1 _ hv,?_⟩
    change v-u.1+(x+u.1)=v+x; abel
  have upper (u:S): H u⊆B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    refine mem_map.mpr ⟨v+u.1,(box_patch (offsets u.2) m).2 _ hv,?_⟩
    change v+u.1+x=v+(x+u.1);abel
  have sub : C⊆B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    have bound := box_add (m:=m) (k:=2) hv (box_zero a b 2)
    exact mem_map.mpr ⟨v,by simpa only [add_zero] using bound,rfl⟩
  have non : B.Nonempty := ⟨0+x,mem_map.mpr ⟨0,box_zero ..,rfl⟩⟩
  have ties:=distinct_lower J B e (by simpa only [B,shiftBox,card_map] using alphabet)
  apply le_trans (core_lower J B C non sub e small (by simpa only [B,C,shiftBox,card_map] using ratio) ties)
  exact_mod_cast (card_le_card (show firstIn J B C ⊆ univ.filter (fun f=>∃v:G,∀u∈S,StrictMinimum J (shiftBox a b (x+u) (m+1)) f v) from by
    intro f hf
    obtain ⟨v,_,win⟩:=common_minimum J B C H lower upper hf
    exact mem_filter.mpr ⟨mem_univ _,v,fun u hu=> win ⟨u,hu⟩⟩))
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def Packed (S P : Finset G) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ a ∈ S, ∀ b ∈ S, x+a=y+b → x=y
def Admits {I : Type*} (S P : I→Finset G) (owner : G→Option G) (kind : G→I)
    (phase : G→G) (i : I) (x : G) : Prop :=
  ∃ o, (∀ a∈S i, owner (x+a)=some o) ∧ kind o=i ∧ x-phase o∈P i
end ToroidalFourLarge
namespace ToroidalDominoProduct
open Finset ToroidalGapMoment
variable {I J C A B R : Type*}
theorem pair_mean [Fintype I] [Fintype J] (F : I→J→ℝ) :
    mean (fun z:I×J=> F z.1 z.2)=mean (fun i=> mean (F i)) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,←sum_div]
  push_cast
  ring
theorem equiv_mean [Fintype I] [Fintype J] (e : I≃J) (F : J→ℝ) :
    mean (fun i=> F (e i))=mean F := by
  unfold mean;rw [e.sum_comp F,Fintype.card_congr e]
theorem pair_factors [Fintype I] [Fintype J] (F:I→ℝ) (H:J→ℝ) :
    mean (fun z:I×J=> F z.1*H z.2)=mean F*mean H := by
  rw [pair_mean (fun i j=> F i*H j)]
  have aux (i:I) : mean (fun j=> F i*H j)=F i*mean H := by
    simpa only [mul_comm] using mean_mul_right H (F i)
  simp_rw [aux];exact mean_mul_right F (mean H)
def Local (S:Finset I) (F:(I→C)→ℝ) : Prop :=
  ∀f g,(∀i∈S,f i=g i)→F f=F g
private def swapSettings [DecidableEq I] (S:Finset I) :
    ((I→C)×(I→C))≃((I→C)×(I→C)) where
  toFun p := (fun i=> if i∈S then p.2 i else p.1 i,fun i=> if i∈S then p.1 i else p.2 i)
  invFun p := (fun i=> if i∈S then p.2 i else p.1 i,fun i=> if i∈S then p.1 i else p.2 i)
  left_inv p := by apply Prod.ext <;> funext i <;> by_cases h:i∈S <;> simp [h]
  right_inv p := by apply Prod.ext <;> funext i <;> by_cases h:i∈S <;> simp [h]
theorem factor [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] (S T:Finset I)
    (F H:(I→C)→ℝ) (apart:Disjoint S T) (fl:Local S F) (hl:Local T H) :
    mean (fun f=> F f*H f)=mean F*mean H := by
  let e:=swapSettings (C:=C) T
  let V (p:(I→C)×(I→C)):=F p.1*H p.1
  have aux : mean V=mean (fun f=> F f*H f) := by
    rw [show mean V=mean (fun f=> mean (fun _:I→C=> F f*H f)) from pair_mean (fun (f _ : I→C)=> F f*H f)]
    simp_rw [mean_const]
  have v (p:(I→C)×(I→C)) : V (e p)=F p.1*H p.2 := by
    apply congrArg₂ (·*·)
    · apply fl
      intro i hi
      have off : i∉T:=fun h=> disjoint_left.mp apart hi h
      simp [e,swapSettings,off]
    · apply hl
      intro i hi;simp [e,swapSettings,hi]
  calc
    _ = mean V := aux.symm
    _ = mean (fun p=> V (e p)) := (equiv_mean e V).symm
    _ = _ := by simp_rw [v];exact pair_factors F H
theorem product [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] [DecidableEq J]
    (T:Finset J) (support:J→Finset I) (F:J→(I→C)→ℝ)
    (loc:∀j∈T,Local (support j) (F j))
    (apart:∀i∈T,∀j∈T,i≠j→Disjoint (support i) (support j)) :
    mean (fun f=>∏j∈T,F j f)=∏j∈T,mean (F j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [mean_const]
  | insert j T fresh ih =>
    have prior (i:J) (hi:i∈T) := loc i (mem_insert_of_mem hi)
    have sep : Disjoint (support j) (T.biUnion support) := by
      apply disjoint_left.mpr
      intro x hx h
      obtain ⟨i,hi,hit⟩:=mem_biUnion.mp h
      exact disjoint_left.mp (apart j (mem_insert_self ..) i (mem_insert_of_mem hi)
        (fun eq=> fresh (eq ▸ hi))) hx hit
    have rest : Local (T.biUnion support) (fun f=>∏i∈T,F i f) := by
      intro f g eq
      exact prod_congr rfl (fun i hi=> prior i hi f g (fun x hx=> eq x (mem_biUnion.mpr ⟨i,hi,hx⟩)))
    simp only [prod_insert fresh]
    rw [factor (support j) (T.biUnion support) (F j) _ sep (loc j (mem_insert_self ..)) rest,
      ih prior (fun i hi k hk=> apart i (mem_insert_of_mem hi) k (mem_insert_of_mem hk))]
private def splitSettings : (I→A×B)≃((I→A)×(I→B)) where
  toFun f := (fun i=>(f i).1,fun i=>(f i).2)
  invFun p := fun i=>(p.1 i,p.2 i)
  left_inv f := rfl
  right_inv p := rfl
theorem channels [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] (F:(I→A)→ℝ) (H:(I→B)→ℝ) :
    mean (fun f:I→A×B=> F (fun i=>(f i).1)*H (fun i=>(f i).2))=mean F*mean H := by
  exact (equiv_mean splitSettings (fun z=> F z.1*H z.2)).trans (pair_factors F H)
theorem triple [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype R]
    (F:(I→A)→ℝ) (H:(I→B)→ℝ) (K:(I→R)→ℝ) :
    mean (fun f:I→A×B×R=> F (fun i=>(f i).1)*(H (fun i=>(f i).2.1)*K (fun i=>(f i).2.2)))=
      mean F*(mean H*mean K) := by
  exact (channels F (fun g:I→B×R=> H (fun i=>(g i).1)*K (fun i=>(g i).2))).trans
    (congrArg (fun x=> mean F*x) (channels H K))
open scoped Classical
noncomputable def bit (P:Prop) : ℝ := if P then 1 else 0
theorem mask [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] [DecidableEq C]
    (D:Finset C) (S:Finset I) :
    mean (fun f:I→C=> bit (∀i∈S,f i∈D))=((D.card:ℝ)/(Fintype.card C:ℝ))^S.card := by
  classical
  let F (i:I):=if i∈S then D else univ
  have eq : univ.filter (fun f:I→C=>∀z∈S,f z∈D)=Fintype.piFinset F := by
    ext f;simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun arg z=> by by_cases h:z∈S <;> simp [F,h,arg],fun arg z h=> by simpa [F,h] using arg z⟩
  have d : (Fintype.card (I→C):ℝ) = ∏_i:I,(Fintype.card C:ℝ) := by simp
  have num : (∑f:I→C,bit (∀z∈S,f z∈D))=∏i:I,((F i).card:ℝ) := by
    calc
      _ = ((univ.filter (fun f:I→C=>∀z∈S,f z∈D)).card:ℝ) := by
        rw [card_filter,Nat.cast_sum]
        apply sum_congr rfl;intro f _
        by_cases hit : ∀z∈S,f z∈D <;> simp [bit,hit]
      _ = _ := by rw [eq,Fintype.card_piFinset,Nat.cast_prod]
  have pos : (Fintype.card C:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have one (i:I) : ((F i).card:ℝ)/(Fintype.card C:ℝ)=if i∈S then (D.card:ℝ)/(Fintype.card C:ℝ) else 1 := by
    by_cases hi:i∈S <;> simp [F,hi,pos]
  unfold mean;rw [num,d,←prod_div_distrib]
  simp_rw [one];rw [←prod_filter];simp [div_pow]
end ToroidalDominoProduct
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G J T C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
abbrev PaletteLabel (G J T C : Type*) := J × T × G × C
def Common (R : G→Finset G) (S : Finset G) (p : G→J) (x o : G) : Prop :=
  ∀u∈S,StrictMinimum J (R (x+u)) p o
def SlotRest (S P : Finset G) (tags : Finset T) (clear : Finset C)
    (g : G→T×G×C) (x o : G) : Prop :=
  (g o).1∈tags ∧ x-(g o).2.1∈P ∧ ∀u∈S,(g (x+u)).2.2∈clear
def SlotPass (R : G→Finset G) (S P : Finset G) (tags : Finset T) (clear : Finset C)
    (f : G→PaletteLabel G J T C) (x : G) : Prop :=
  ∃o,Common R S (fun i=>(f i).1) x o ∧ SlotRest S P tags clear (fun i=>(f i).2) x o
noncomputable def paletteRate (S P : Finset G) (tags : Finset T) (clear : Finset C) : ℝ :=
  ((tags.card:ℝ)/Fintype.card T)*(((P.card:ℝ)/Fintype.card G)*(((clear.card:ℝ)/Fintype.card C)^S.card))
private theorem unique_low {B : Finset G} {p : G→J} {u v : G}
    (hu : StrictMinimum J B p u) (hv : StrictMinimum J B p v) : u=v := by
  by_contra ne
  exact (lt_asymm (hu.2 _ hv.1 (Ne.symm ne))) (hv.2 _ hu.1 ne)
private theorem common_unique {R : G→Finset G} {S : Finset G} {p : G→J} {x u v : G}
    (non : S.Nonempty) (one : Common R S p x u) (two : Common R S p x v) : u=v := by
  obtain ⟨a,ha⟩ := non
  exact unique_low (one a ha) (two a ha)
private theorem bit_conj (P Q : Prop) : bit (P∧Q)=bit P*bit Q := by
  by_cases p:P <;> by_cases q:Q <;> simp [bit,p,q]
private theorem channel_mean {A B : Type*} [Fintype A] [Fintype B]
    (F : (G→A)→(G→B)→ℝ) :
    mean (fun f:G→A×B=> F (fun i=>(f i).1) (fun i=>(f i).2))=mean (fun p=> mean (F p)) := by
  let split : (G→A×B)≃((G→A)×(G→B)) :=
    {toFun := fun f=>(fun i=>(f i).1,fun i=>(f i).2),invFun := fun z i=>(z.1 i,z.2 i),
     left_inv := fun _=> rfl,right_inv := fun _=> rfl}
  exact (equiv_mean split (fun z=> F z.1 z.2)).trans (pair_mean F)
theorem rest_mean (S P : Finset G) (tags : Finset T) (clear : Finset C) (x o : G) :
    mean (fun g=> bit (SlotRest S P tags clear g x o))=paletteRate S P tags clear := by
  classical
  let H (f:G→T) := bit (f o∈tags)
  let K (f:G→G) := bit (x-f o∈P)
  let L (f:G→C) := bit (∀u∈S,f (x+u)∈clear)
  have hm : mean H=(tags.card:ℝ)/Fintype.card T := by simpa [H] using mask tags ({o}:Finset G)
  let phases := P.map (Equiv.subLeft x).toEmbedding
  have phase (y:G) : y∈phases ↔ x-y∈P := by
    constructor
    · intro hy
      obtain ⟨p,hp,h⟩ := mem_map.mp hy
      change x-p=y at h
      simpa [←h] using hp
    · intro hp
      refine mem_map.mpr ⟨x-y,hp,?_⟩
      change x-(x-y)=y; abel
  have km : mean K=(P.card:ℝ)/Fintype.card G := by
    simpa [K,phase,phases,sub_eq_add_neg,add_comm] using mask phases ({o}:Finset G)
  let sites := S.map (Equiv.addLeft x).toEmbedding
  have foot (f:G→C) : (∀z∈sites,f z∈clear) ↔ (∀u∈S,f (x+u)∈clear) := by
    constructor
    · intro h u hu;exact h _ (mem_map.mpr ⟨u,hu,rfl⟩)
    · intro h z hz;obtain ⟨u,hu,rfl⟩:=mem_map.mp hz;exact h u hu
  have lm : mean L=((clear.card:ℝ)/Fintype.card C)^S.card := by
    simpa only [foot,sites,card_map,L] using mask clear sites
  change mean (fun g:G→T×G×C=> bit (_ ∧ _ ∧ _))=_
  simp_rw [bit_conj]
  exact (triple H K L).trans (by rw [hm,km,lm];rfl)
theorem slot_mean (R : G→Finset G) (S P : Finset G) (tags : Finset T) (clear : Finset C)
    (x : G) (non : S.Nonempty) :
    mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass R S P tags clear f x))=
      mean (fun p:G→J=> bit (∃o,Common R S p x o))*paletteRate S P tags clear := by
  let F (p:G→J) (g:G→T×G×C) := bit (∃o,Common R S p x o ∧ SlotRest S P tags clear g x o)
  have cond (p:G→J) : mean (F p)=bit (∃o,Common R S p x o)*paletteRate S P tags clear := by
    by_cases h : ∃o,Common R S p x o
    · obtain ⟨o,yes⟩ := h
      have eq (g:G→T×G×C) : (∃v,Common R S p x v ∧ SlotRest S P tags clear g x v) ↔
          SlotRest S P tags clear g x o := by
        constructor
        · rintro ⟨v,win,rest⟩
          exact common_unique non win yes ▸ rest
        · exact fun rest=>⟨o,yes,rest⟩
      have cert : ∃v,Common R S p x v := ⟨o,yes⟩
      simp only [F,eq,bit,if_pos cert,one_mul]
      exact rest_mean S P tags clear x o
    · have none (g:G→T×G×C) : ¬∃v,Common R S p x v ∧ SlotRest S P tags clear g x v :=
        fun ⟨v,win,_⟩=> h ⟨v,win⟩
      simp only [F,bit,if_neg h,if_neg (none _),zero_mul,mean_const]
  calc
    _ = mean (fun p=> mean (F p)) := channel_mean F
    _ = _ := by simp_rw [cond];exact mean_mul_right ..
private theorem bit_density {A : Type*} [Fintype A] (Q : A→Prop) :
    mean (fun x=> bit (Q x))=((univ.filter Q).card:ℝ)/Fintype.card A := by
  unfold mean;congr 1
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl;intro f _;by_cases h:Q f <;> simp [bit,h]
theorem slot_lower (a b x:G) (S P:Finset G) (tags:Finset T) (clear:Finset C)
    (non:S.Nonempty) (offsets:S⊆box a b 1) (m:ℕ) (e:ℝ) (small:e ≤ 1)
    (ratio:(1-e)*(box a b (m+2)).card ≤ (box a b m).card)
    (alphabet:(((box a b (m+2)).card*((box a b (m+2)).card-1):ℕ):ℝ) ≤ e*Fintype.card J) :
    (1-e)^2*paletteRate S P tags clear ≤ mean (fun f:G→PaletteLabel G J T C=>
      bit (SlotPass (fun z=> shiftBox a b z (m+1)) S P tags clear f x)) := by
  rw [slot_mean _ S P tags clear x non]
  apply mul_le_mul_of_nonneg_right _ (by unfold paletteRate;positivity)
  rw [bit_density]
  apply (le_div_iff₀ (show 0<(Fintype.card (G→J):ℝ) by exact_mod_cast Fintype.card_pos)).mpr
  apply (owner_probability a b x S offsets m e small ratio J alphabet).trans
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  simp only [mem_filter,mem_univ,true_and] at hp ⊢
  exact hp
theorem slot_overlap {K : Type*} [DecidableEq K] (R : G→Finset G) (S P : K→Finset G)
    (packed : ∀i,Packed (S i) (P i)) (kind : T→K) (clear:Finset C)
    (f : G→PaletteLabel G J T C) {i j : K} {x y u v : G}
    (one : SlotPass R (S i) (P i) (univ.filter (fun z=> kind z=i)) clear f x)
    (two : SlotPass R (S j) (P j) (univ.filter (fun z=> kind z=j)) clear f y)
    (hu : u∈S i) (hv : v∈S j) (collide : x+u=y+v) : i=j ∧ x=y := by
  obtain ⟨o,ow,tag,phase,_⟩:=one
  obtain ⟨q,qw,tg,ph,_⟩:=two
  have same : o=q := unique_low (ow u hu) (collide.symm ▸ qw v hv)
  subst q
  have ij : i=j := (mem_filter.mp tag).2.symm.trans (mem_filter.mp tg).2
  cases ij
  refine ⟨rfl,?_⟩
  apply sub_left_inj.mp (packed i _ phase _ ph u hu v hv ?_)
  calc
    _=(x+u)-(f o).2.2.1 := by abel
    _=_ := by rw [collide];abel
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G J T C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
theorem slot_local (R : G→Finset G) (S P : Finset G) (tags:Finset T) (clear:Finset C) (x:G)
    (D:Finset G) (non:S.Nonempty) (windows:∀u∈S,R (x+u)⊆D) (physical:∀u∈S,x+u∈D) :
    Local D (fun f:G→PaletteLabel G J T C=> bit (SlotPass R S P tags clear f x)) := by
  have transfer (f g:G→PaletteLabel G J T C) (agree:∀i∈D,f i=g i)
      (win:SlotPass R S P tags clear f x) : SlotPass R S P tags clear g x := by
    obtain ⟨o,ow,tag,phase,res⟩:=win
    obtain ⟨w,hw⟩:=non
    have atOwner := agree o (windows w hw (ow w hw).1)
    refine ⟨o,?_,?_,?_,?_⟩
    · intro u hu
      have h:=ow u hu
      refine ⟨h.1,?_⟩
      intro z hz ne
      change (g o).1 < (g z).1
      rw [←atOwner,←agree z (windows u hu hz)]
      exact h.2 z hz ne
    · simpa only [atOwner] using tag
    · simpa only [atOwner] using phase
    · intro u hu
      simpa only [agree (x+u) (physical u hu)] using res u hu
  intro f g agree
  exact congrArg bit (propext ⟨transfer f g agree,transfer g f (fun i hi=>(agree i hi).symm)⟩)
theorem slot_box_local (a b x:G) (S P:Finset G) (tags:Finset T) (clear:Finset C) (m:ℕ)
    (non:S.Nonempty) (offsets:S⊆box a b 1) :
    Local (shiftBox a b x (m+2)) (fun f:G→PaletteLabel G J T C=>
      bit (SlotPass (fun z=> shiftBox a b z (m+1)) S P tags clear f x)) := by
  have window (u:G) (hu:u∈S) : shiftBox a b (x+u) (m+1)⊆shiftBox a b x (m+2) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
    refine mem_map.mpr ⟨z+u,(box_patch (offsets hu) m).2 _ hz,?_⟩
    change z+u+x=z+(x+u);abel
  apply slot_local _ S P tags clear x _ non window
  intro u hu
  apply window u hu
  exact mem_map.mpr ⟨0,box_zero ..,by change 0+(x+u)=x+u;simp⟩
private theorem shiftBox_add (a b z h w:G) (m:ℕ) :
    w+h∈shiftBox a b (z+h) m ↔ w∈shiftBox a b z m := by
  constructor
  · intro hw
    obtain ⟨k,hk,eq⟩:=mem_map.mp hw
    change k+(z+h)=w+h at eq
    exact mem_map.mpr ⟨k,hk,add_right_cancel (by simpa only [add_assoc] using eq : (k+z)+h=w+h)⟩
  · intro hw
    obtain ⟨k,hk,eq⟩:=mem_map.mp hw
    change k+z=w at eq
    exact mem_map.mpr ⟨k,hk,by change k+(z+h)=w+h;rw [←add_assoc,eq]⟩
private theorem min_translate (a b z h o:G) (m:ℕ) (p:G→J) :
    StrictMinimum J (shiftBox a b (z+h) m) p (o+h) ↔
      StrictMinimum J (shiftBox a b z m) (fun i=> p (i+h)) o := by
  constructor
  · rintro ⟨whereAt,low⟩
    refine ⟨(shiftBox_add ..).mp whereAt,?_⟩
    intro v hv vo
    exact low (v+h) ((shiftBox_add ..).mpr hv) (fun eq=> vo (add_right_cancel eq))
  · rintro ⟨whereAt,low⟩
    refine ⟨(shiftBox_add ..).mpr whereAt,?_⟩
    intro w hw wo
    obtain ⟨v,rfl⟩ := (Equiv.addRight h).surjective w
    exact low v ((shiftBox_add ..).mp hw) (fun eq=> wo (congrArg (fun y=> y+h) eq))
private theorem common_translate (a b x:G) (m:ℕ) (S:Finset G) (p:G→J) :
    (∃o,Common (fun z=> shiftBox a b z m) S p x o) ↔
    (∃o,Common (fun z=> shiftBox a b z m) S (fun i=> p (i+x)) 0 o) := by
  constructor
  · rintro ⟨w,ow⟩
    obtain ⟨v,rfl⟩:=(Equiv.addRight x).surjective w
    refine ⟨v,?_⟩;intro u hu
    have h := ow u hu
    change StrictMinimum J (shiftBox a b (x+u) m) p (v+x) at h
    rw [add_comm x u] at h
    simpa only [zero_add] using (min_translate a b u x v m p).mp h
  · rintro ⟨v,ow⟩
    refine ⟨v+x,?_⟩;intro u hu
    have h:= (min_translate a b u x v m p).mpr (by simpa only [zero_add] using ow u hu)
    simpa only [add_comm u x] using h
theorem slot_stationary (a b x:G) (m:ℕ) (S P:Finset G) (tags:Finset T) (clear:Finset C)
    (non:S.Nonempty) :
    mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox a b z m) S P tags clear f x))=
    mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox a b z m) S P tags clear f 0)) := by
  rw [slot_mean _ S P tags clear x non,slot_mean _ S P tags clear 0 non]
  congr 1
  let F (f:G→J) := bit (∃o,Common (fun z=> shiftBox a b z m) S f 0 o)
  let shift : (G→J)≃(G→J) :=
    {toFun:=fun p i=> p (i+x),invFun:=fun p i=> p (i-x),
     left_inv:=fun p=> by funext i;simp,right_inv:=fun p=> by funext i;simp}
  calc
    _ = mean (fun p=> F (shift p)) := by
      apply congrArg mean;funext p;exact congrArg bit (propext (common_translate a b x m S p))
    _ = _ := equiv_mean shift F
end ToroidalFourLarge
namespace ToroidalReserveLoad
open Finset ToroidalGapMoment
open scoped Classical
variable {G : Type*} [Fintype G] [DecidableEq G]
noncomputable def accepted (C : Finset (Fin 64)) (f : G→Fin 64) (B : Finset G) : ℝ :=
  if ∀z∈B,f z∈C then 1 else 0
theorem mean_accepted (C : Finset (Fin 64)) (B : Finset G) :
    mean (fun f=> accepted C f B)=((C.card:ℝ)/64)^B.card := by
  classical
  let F (i:G):=if i∈B then C else univ
  have eq : univ.filter (fun f:G→Fin 64=>∀z∈B,f z∈C)=Fintype.piFinset F := by
    ext f;simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun arg z=> by by_cases h:z∈B <;> simp [F,h,arg],fun arg z h=> by simpa [F,h] using arg z⟩
  have d : (Fintype.card (G→Fin 64):ℝ) = ∏_i:G,(64:ℝ) := by simp
  have numerator : (∑f:G→Fin 64,accepted C f B)=∏i:G,((F i).card:ℝ) := by
    simp only [accepted,←sum_filter,sum_const,nsmul_eq_mul,mul_one,eq,Fintype.card_piFinset,Nat.cast_prod]
  have factor (i:G) : ((F i).card:ℝ)/64=if i∈B then (C.card:ℝ)/64 else 1 := by
    by_cases h:i∈B <;> simp [F,h]
  unfold mean
  rw [numerator,d,←prod_div_distrib]
  simp_rw [factor]
  rw [←prod_filter]
  simp [div_pow]
def ordinary : Finset (Fin 64) := univ.erase 0
noncomputable def w : ℝ := 63/64
theorem mean_ordinary (B : Finset G) : mean (fun f=> accepted ordinary f B)=w^B.card := by
  have h : ordinary.card=63 := by decide
  simpa only [h,Nat.cast_ofNat,w] using mean_accepted ordinary B
theorem accepted_union (C : Finset (Fin 64)) (f : G→Fin 64) (A B : Finset G) :
    accepted C f A * accepted C f B = accepted C f (A∪B) := by
  have eq : (∀z∈A∪B,f z∈C) ↔ (∀z∈A,f z∈C) ∧ (∀z∈B,f z∈C) := by
    refine ⟨fun h=>⟨fun z hz=> h z (mem_union_left _ hz),fun z hz=> h z (mem_union_right _ hz)⟩,?_⟩
    rintro ⟨a,b⟩ z h
    exact (mem_union.mp h).elim (a z) (b z)
  simp only [accepted,eq]
  split <;> split <;> simp_all
theorem product_ordinary (A B : Finset G) :
    mean (fun f=> accepted ordinary f A*accepted ordinary f B)=w^(A∪B).card := by
  simp_rw [accepted_union];exact mean_ordinary _
end ToroidalReserveLoad
namespace ToroidalReserveLoad
open Finset ToroidalGapMoment
open scoped Classical
variable {G I : Type*} [Fintype G] [DecidableEq G] [DecidableEq I]
private theorem minus {X : Type*} [Fintype X] (f g : X→ℝ) :
    mean (fun v=> f v-g v)=mean f-mean g := by simp only [mean,sum_sub_distrib,sub_div]
private theorem plus {X : Type*} [Fintype X] (f g : X→ℝ) :
    mean (fun v=> f v+g v)=mean f+mean g := by simp only [mean,sum_add_distrib,add_div]
private theorem centered (A B : Finset G) :
    mean (fun f=>(accepted ordinary f A-w^A.card)*(accepted ordinary f B-w^B.card))≤((A∩B).card:ℝ) := by
  have form (f:G→Fin 64) :
      (accepted ordinary f A-w^A.card)*(accepted ordinary f B-w^B.card)=
      accepted ordinary f A*accepted ordinary f B-accepted ordinary f A*w^B.card-
      accepted ordinary f B*w^A.card+w^A.card*w^B.card := by ring
  simp_rw [form]
  rw [plus,minus,minus,mean_const,mean_mul_right,mean_mul_right,mean_ordinary,mean_ordinary,product_ordinary]
  by_cases empty : A∩B=∅
  · rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr empty),pow_add,empty];simp;ring_nf;exact le_rfl
  have hi : 1≤((A∩B).card:ℝ) := by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr empty))
  have wp : 0 ≤ w := by norm_num [w]
  have lo:=mul_nonneg (pow_nonneg wp A.card) (pow_nonneg wp B.card)
  have small : w^(A∪B).card ≤ 1 := pow_le_one₀ wp (by norm_num [w])
  nlinarith only [hi,lo,small]
def hits (T : Finset I) (A : I→Finset G) (z : G) : ℕ := (T.filter (fun i=> z∈A i)).card
theorem variance (T : Finset I) (A : I→Finset G) (q : I→ℝ)
    (weight : ∀i∈T,0 ≤ q i ∧ q i ≤ 1) :
    mean (fun f:G→Fin 64=>((∑i∈T,q i*accepted ordinary f (A i))-(∑i∈T,q i*w^(A i).card))^2) ≤
      ∑z:G,(hits T A z:ℝ)^2 := by
  let V (i:I) (f:G→Fin 64):=q i*(accepted ordinary f (A i)-w^(A i).card)
  have expand (f:G→Fin 64) : ((∑i∈T,q i*accepted ordinary f (A i))-(∑i∈T,q i*w^(A i).card))^2=
      ∑i∈T,∑j∈T,V i f*V j f := by
    simp only [←mul_sum,←sum_mul,pow_two]
    simp only [V,mul_sub,sum_sub_distrib]
  have terms (i:I) (hi:i∈T) (j:I) (hj:j∈T) :
      mean (fun f=> V i f*V j f)≤((A i∩A j).card:ℝ) := by
    let b:=(q i*q j)
    have bp : 0 ≤ b := mul_nonneg (weight i hi).1 (weight j hj).1
    have b1 : b ≤ 1 := mul_le_one₀ (weight i hi).2 (weight j hj).1 (weight j hj).2
    have factor (f:G→Fin 64) : V i f*V j f=
        ((accepted ordinary f (A i)-w^(A i).card)*(accepted ordinary f (A j)-w^(A j).card))*b := by dsimp only [V,b];ring
    simp_rw [factor]
    rw [mean_mul_right]
    exact (mul_le_mul_of_nonneg_right (centered (A i) (A j)) bp).trans
      (by simpa using mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) (A i∩A j).card))
  let mark (i:I) (z:G) : ℝ := if z∈A i then 1 else 0
  have intersection (i j:I) : ((A i∩A j).card:ℝ)=∑z:G,mark i z*mark j z := by
    have eq : univ.filter (fun z:G=> z∈A i ∧ z∈A j)=A i∩A j := by ext;simp
    rw [←eq]
    have f (z:G) : mark i z*mark j z=if z∈A i ∧ z∈A j then (1:ℝ) else 0 := by
      by_cases a:z∈A i <;> by_cases b:z∈A j <;> simp [mark,a,b]
    simp_rw [f,←sum_filter];simp
  have deg (z:G) : (∑i∈T,mark i z)=(hits T A z:ℝ) := by dsimp only [mark,hits];rw [←sum_filter];simp
  calc
    _ = ∑i∈T,∑j∈T,mean (fun f=> V i f*V j f) := by simp_rw [expand];rw [mean_sum];simp_rw [mean_sum]
    _ ≤ ∑i∈T,∑j∈T,((A i∩A j).card:ℝ) := sum_le_sum fun i hi=> sum_le_sum fun j hj=> terms i hi j hj
    _ = ∑i∈T,∑z:G,∑j∈T,mark i z*mark j z := by
      apply sum_congr rfl;intro i _;simp_rw [intersection];rw [sum_comm]
    _ = _ := by rw [sum_comm];simp_rw [←mul_sum,←sum_mul,deg,pow_two]
end ToroidalReserveLoad
namespace ToroidalDominoLoad
open Finset ToroidalGapMoment ToroidalReserveLoad
open scoped Classical
variable {I G Ω : Type*} [DecidableEq I] [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Fintype Ω] [Nonempty Ω]
def wide (K A : Finset G) : Finset G := K.biUnion (fun e=> A.map (Equiv.addRight e).toEmbedding)
theorem wide_mem (K A : Finset G) (z : G) :
    z∈wide K A ↔ ∃e∈K,z-e∈A := by
  simp only [wide,mem_biUnion,mem_map]
  constructor
  · rintro ⟨e,he,a,ha,eq⟩
    change a+e=z at eq
    exact ⟨e,he,by simpa [←eq] using ha⟩
  · rintro ⟨e,he,ha⟩
    exact ⟨e,he,z-e,ha,sub_add_cancel ..⟩
theorem wide_hits (T : Finset I) (A : I→Finset G) (K : Finset G) (z : G) :
    hits T (fun i=> wide K (A i)) z≤ ∑e∈K,hits T A (z-e) := by
  let J (e:G):=T.filter (fun i=> z-e∈A i)
  have sub : T.filter (fun i=> z∈wide K (A i))⊆K.biUnion J := by
    intro i hi
    obtain ⟨ht,hw⟩:=mem_filter.mp hi
    obtain ⟨e,he,ha⟩:=(wide_mem ..).mp hw
    exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨ht,ha⟩⟩
  exact (card_le_card sub).trans card_biUnion_le
theorem convolution (K : Finset G) (u : G→ℝ) :
    (∑z:G,(∑e∈K,u (z-e))^2)≤(K.card:ℝ)^2*∑z:G,(u z)^2 := by
  calc
    _ ≤ ∑z:G,(K.card:ℝ)*∑e∈K,(u (z-e))^2 :=
      sum_le_sum (fun z _=> sq_sum_le_card_mul_sum_sq)
    _ = _ := by
      rw [←mul_sum,sum_comm]
      have tr (e:G) : (∑z:G,(u (z-e))^2)=∑z:G,(u z)^2 :=
        (Equiv.subRight e).sum_comp (fun z=>(u z)^2)
      simp_rw [tr];simp only [sum_const,nsmul_eq_mul];ring
theorem variance (T : Finset I) (A : I→Finset G) (X : I→Ω→ℝ)
    (unit : ∀i∈T,∀f,0 ≤ X i f ∧ X i f ≤ 1)
    (indep : ∀i∈T,∀j∈T,Disjoint (A i) (A j) →
      mean (fun f=> X i f*X j f)=mean (X i)*mean (X j)) :
    mean (fun f=>((∑i∈T,X i f)-(∑i∈T,mean (X i)))^2)≤∑z:G,(hits T A z:ℝ)^2 := by
  let V (i:I) (f:Ω):=X i f-mean (X i)
  have expand (f:Ω) : ((∑i∈T,X i f)-(∑i∈T,mean (X i)))^2=∑i∈T,∑j∈T,V i f*V j f := by
    simp only [←mul_sum,←sum_mul,pow_two,V,sum_sub_distrib]
  have terms (i:I) (hi:i∈T) (j:I) (hj:j∈T) :
      mean (fun f=> V i f*V j f)≤((A i∩A j).card:ℝ) := by
    have center : mean (fun f=> V i f*V j f)=mean (fun f=> X i f*X j f)-mean (X i)*mean (X j) := by
      have eq (f:Ω) : V i f*V j f=(X i f*X j f-X i f*mean (X j))-
          X j f*mean (X i)+mean (X i)*mean (X j) := by dsimp only [V];ring
      have plus (a b:Ω→ℝ) : mean (fun f=> a f+b f)=mean a+mean b := by
        simp only [mean,sum_add_distrib,add_div]
      have minus (a b:Ω→ℝ) : mean (fun f=> a f-b f)=mean a-mean b := by
        simp only [mean,sum_sub_distrib,sub_div]
      simp_rw [eq];rw [plus,minus,minus,mean_mul_right,mean_mul_right,mean_const];ring
    rw [center]
    by_cases h:Disjoint (A i) (A j)
    · rw [indep i hi j hj h,sub_self];positivity
    have one : (1:ℝ)≤(A i∩A j).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr (fun he=> h (disjoint_iff_inter_eq_empty.mpr he)))
    have lo (k:I) (hk:k∈T) : 0 ≤ mean (X k) := by
      rw [←mean_const (I:=Ω) 0];apply mean_mono;intro f;exact (unit k hk f).1
    have bounded : mean (fun f=> X i f*X j f) ≤ 1 := by
      rw [←mean_const (I:=Ω) 1];apply mean_mono;intro f
      exact mul_le_one₀ (unit i hi f).2 (unit j hj f).1 (unit j hj f).2
    linarith only [one,bounded,mul_nonneg (lo i hi) (lo j hj)]
  let mark (i:I) (z:G) : ℝ := if z∈A i then 1 else 0
  have intersection (i j:I) : ((A i∩A j).card:ℝ)=∑z:G,mark i z*mark j z := by
    have eq : univ.filter (fun z:G=> z∈A i ∧ z∈A j)=A i∩A j := by ext;simp
    rw [←eq]
    have f (z:G) : mark i z*mark j z=if z∈A i ∧ z∈A j then (1:ℝ) else 0 := by
      by_cases a:z∈A i <;> by_cases b:z∈A j <;> simp [mark,a,b]
    simp_rw [f,←sum_filter];simp
  have deg (z:G) : (∑i∈T,mark i z)=(hits T A z:ℝ) := by dsimp only [mark,hits];rw [←sum_filter];simp
  calc
    _ = ∑i∈T,∑j∈T,mean (fun f=> V i f*V j f) := by simp_rw [expand];rw [mean_sum];simp_rw [mean_sum]
    _ ≤ ∑i∈T,∑j∈T,((A i∩A j).card:ℝ) := sum_le_sum fun i hi=> sum_le_sum fun j hj=> terms i hi j hj
    _ = ∑i∈T,∑z:G,∑j∈T,mark i z*mark j z := by
      apply sum_congr rfl;intro i _;simp_rw [intersection];rw [sum_comm]
    _ = _ := by rw [sum_comm];simp_rw [←mul_sum,←sum_mul,deg,pow_two]
theorem shifted_variance (T : Finset I) (A : I→Finset G) (K : Finset G) (X : I→Ω→ℝ)
    (B : G→ℕ) (bound : ∀z,hits T A z ≤ B z) (unit : ∀i∈T,∀f,0 ≤ X i f ∧ X i f ≤ 1)
    (indep : ∀i∈T,∀j∈T,Disjoint (wide K (A i)) (wide K (A j)) →
      mean (fun f=> X i f*X j f)=mean (X i)*mean (X j)) :
    mean (fun f=>((∑i∈T,X i f)-(∑i∈T,mean (X i)))^2)≤(K.card:ℝ)^2*∑z:G,(B z:ℝ)^2 := by
  apply (variance T (fun i=> wide K (A i)) X unit indep).trans
  apply le_trans _ (convolution K (fun z=>(B z:ℝ)))
  apply sum_le_sum;intro z _
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast (wide_hits T A K z).trans (sum_le_sum (fun e _=> bound (z-e)))
end ToroidalDominoLoad
namespace ToroidalReserveConcentration
open Finset ToroidalGapMoment
def BoundedChanges {I C : Type*} (F : (I→C)→ℝ) (D : ℝ) :=
  ∀i (v u : I→C), (∀j,j≠i→v j=u j) → abs (F v-F u) ≤ D
private theorem shift_mean {I : Type*} [Fintype I] [Nonempty I] (f : I→ℝ) (a:ℝ) :
    mean (fun i=> f i+a)=mean f+a := by
  have h:=mean_const (I:=I) a
  unfold mean at h ⊢
  rw [sum_add_distrib,add_div,h]
private theorem equiv_mean {I J : Type*} [Fintype I] [Fintype J] (e : I≃J) (f:J→ℝ) :
    mean (fun i=> f (e i))=mean f := by
  unfold mean
  rw [e.sum_comp f,Fintype.card_congr e]
private theorem diff_means {I : Type*} [Fintype I] [Nonempty I] (f g : I→ℝ) (D:ℝ)
    (diff:∀i,abs (f i-g i) ≤ D) : abs (mean f-mean g) ≤ D := by
  have up:mean f ≤ mean g+D := (mean_mono (g:=fun i=> g i+D)
    (fun i=> by have:= (abs_le.mp (diff i)).2;linarith)).trans_eq (shift_mean g D)
  have dn:mean g ≤ mean f+D := (mean_mono (g:=fun i=> f i+D)
    (fun i=> by have:= (abs_le.mp (diff i)).1;linarith)).trans_eq (shift_mean f D)
  exact abs_le.mpr ⟨by linarith,by linarith⟩
private theorem one {I : Type*} [Fintype I] [Nonempty I] (u : I→ℝ) (s D:ℝ)
    (sp:0 ≤ s) (small:s*D ≤ 1) (range:∀x y,abs (u x-u y) ≤ D) :
    mean (fun x=> Real.exp (s*(u x-mean u))) ≤ Real.exp ((s*D)^2) := by
  let d (x:I):=s*(u x-mean u)
  have centered : mean d=0 := by
    have split := mean_mul_right (fun x=> u x+-mean u) s
    have eq : d=fun x=>(u x+-mean u)*s := funext fun x=> by dsimp [d];ring
    rw [eq,split,shift_mean];ring
  have term (x:I) : Real.exp (d x) ≤ d x+(1+(s*D)^2) := by
    have dev:=diff_means (fun _:I=> u x) u D (range x)
    rw [mean_const] at dev
    have mag : abs (d x) ≤ s*D := by
      dsimp [d];rw [abs_mul,abs_of_nonneg sp];exact mul_le_mul_of_nonneg_left dev sp
    have err := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (mag.trans small))
    have sq : (d x)^2≤(s*D)^2 := by
      rw [←sq_abs (d x)];exact pow_le_pow_left₀ (abs_nonneg _) mag 2
    linarith only [err,sq]
  calc
    _ ≤ mean (fun x=> d x+(1+(s*D)^2)) := mean_mono term
    _ = 1+(s*D)^2 := by rw [shift_mean,centered,zero_add]
    _ ≤ _ := by linarith only [Real.add_one_le_exp ((s*D)^2)]
private theorem split_mean {C : Type*} [Fintype C] {n : ℕ} (F : (Fin (n+1)→C)→ℝ) :
    mean F=mean (fun z:C=> mean (fun v:Fin n→C=> F (Fin.cons z v))) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1)=> C)
  rw [←equiv_mean e F]
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,←sum_div]
  have eval (z:C) (v:Fin n→C) : e (z,v)=Fin.cons z v := rfl
  simp_rw [eval]
  push_cast;ring
private theorem fin_bound {C : Type*} [Fintype C] [Nonempty C] (n : ℕ)
    (D s : ℝ) (sp : 0 ≤ s) (small : s*D ≤ 1) (F : (Fin n→C)→ℝ) (lip : BoundedChanges F D) :
    mean (fun v=> Real.exp (s*(F v-mean F))) ≤ Real.exp (n*(s*D)^2) := by
  classical
  induction n with
  | zero =>
    let e:Fin 0→C:=Fin.elim0
    have constant : F=fun _=> F e := funext fun v=> congrArg F (Subsingleton.elim _ _)
    rw [constant,mean_const]
    simp [mean_const]
  | succ n ih =>
    let f (z:C) (v:Fin n→C):=F (Fin.cons z v)
    let u (z:C):=mean (f z)
    have avg : mean F=mean u := split_mean F
    have tail (z:C) : BoundedChanges (f z) D := by
      intro i v w equal
      apply lip i.succ
      intro j ne
      refine Fin.cases ?_ (fun l h=>?_) j ne
      · intro _;rfl
      · simpa only [Fin.cons_succ] using equal l (fun eq=> h (congrArg Fin.succ eq))
    have head (z z':C) : abs (u z-u z') ≤ D := by
      apply diff_means;intro v
      apply lip 0
      intro j ne
      refine Fin.cases ?_ (fun _ _=> rfl) j ne
      exact fun h=>(h rfl).elim
    have first (z:C) : mean (fun v:Fin n→C=> Real.exp (s*(F (Fin.cons z v)-mean F)))≤
        Real.exp ((n:ℝ)*(s*D)^2)*Real.exp (s*(u z-mean u)) := by
      have eq (v:Fin n→C) : Real.exp (s*(F (Fin.cons z v)-mean F))=
          Real.exp (s*(f z v-u z))*Real.exp (s*(u z-mean u)) := by
        rw [←Real.exp_add,avg];congr 1;dsimp [f];ring
      simp_rw [eq];rw [mean_mul_right]
      exact mul_le_mul_of_nonneg_right (ih (f z) (tail z)) (Real.exp_pos _).le
    rw [split_mean (fun v=> Real.exp (s*(F v-mean F)))]
    calc
      _ ≤ mean (fun z=> Real.exp ((n:ℝ)*(s*D)^2)*Real.exp (s*(u z-mean u))) := mean_mono first
      _ = (mean (fun z=> Real.exp (s*(u z-mean u))))*Real.exp ((n:ℝ)*(s*D)^2) := by
        simp_rw [mul_comm (Real.exp ((n:ℝ)*(s*D)^2))];rw [mean_mul_right]
      _ ≤ Real.exp ((s*D)^2)*Real.exp ((n:ℝ)*(s*D)^2) :=
        mul_le_mul_of_nonneg_right (one u s D sp small head) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add];congr 1;push_cast;ring
theorem mgf {I C : Type*} [DecidableEq I] [Fintype I] [Fintype C] [Nonempty C] (F : (I→C)→ℝ)
    (D s : ℝ) (sp:0 ≤ s) (small:s*D ≤ 1) (lip:BoundedChanges F D) :
    mean (fun v=> Real.exp (s*(F v-mean F))) ≤ Real.exp (Fintype.card I*(s*D)^2) := by
  classical
  let e:=Fintype.equivFin I
  let g: (Fin (Fintype.card I)→C)≃(I→C):=e.symm.arrowCongr (Equiv.refl C)
  have l : BoundedChanges (fun v=> F (g v)) D := by
    intro i v w equal
    apply lip (e.symm i)
    intro j ne
    change v (e j)=w (e j)
    exact equal (e j) (fun eq=> ne (e.apply_eq_iff_eq.mp (eq.trans (e.apply_symm_apply i).symm)))
  have h:=fin_bound (Fintype.card I) D s sp small (fun v=> F (g v)) l
  rw [equiv_mean g F] at h
  exact (equiv_mean g (fun v=> Real.exp (s*(F v-mean F)))).symm.le.trans h
end ToroidalReserveConcentration
namespace ToroidalReserveConcentration
open Finset ToroidalGapMoment
theorem lower_tail {I C : Type*} [DecidableEq I] [Fintype I] [Fintype C] [Nonempty C]
    (F : (I→C)→ℝ) (D s a : ℝ) (sp:0 ≤ s) (small:s*D ≤ 1) (lip:BoundedChanges F D) :
    mean (fun v=> if F v+a ≤ mean F then (1:ℝ) else 0) ≤ Real.exp (Fintype.card I*(s*D)^2-s*a) := by
  classical
  let g v := -F v
  have neg : mean g= -mean F := by unfold mean;dsimp only [g];rw [sum_neg_distrib,neg_div]
  have lips : BoundedChanges g D := by
    intro i v w h
    simpa only [g,neg_sub_neg,abs_sub_comm (F w) (F v)] using lip i v w h
  have powBound:=mgf g D s sp small lips
  have compare (v:I→C) :
      (if F v+a ≤ mean F then (1:ℝ) else 0)*Real.exp (s*a) ≤ Real.exp (s*(g v-mean g)) := by
    rw [neg];dsimp only [g]
    split
    · rename_i h;rw [one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h]) sp)
    · rw [zero_mul];exact (Real.exp_pos _).le
  have scaled:=(mean_mono compare).trans powBound
  rw [mean_mul_right] at scaled
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  exact scaled
end ToroidalReserveConcentration
namespace ToroidalDominoLoad
open Finset ToroidalGapMoment ToroidalReserveConcentration ToroidalDominoProduct
open scoped Classical
variable {G C I : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype C] [Nonempty C] [DecidableEq I]
def around (A K : Finset G) (s:G) := wide K (A.map (Equiv.addRight s).toEmbedding)
theorem changes (A K S:Finset G) (X:G→(G→C)→ℝ)
    (loc : ∀s∈S,Local (around A K s) (X s))
    (range : ∀s∈S,∀f,0 ≤ X s f ∧ X s f ≤ 1) :
    BoundedChanges (fun f=>∑s∈S,X s f) (A.card*K.card) := by
  intro z f g agree
  let P:=(A×ˢK).image (fun p=> z-p.1-p.2)
  have rc : P.card ≤ A.card*K.card := card_image_le.trans_eq (card_product A K)
  have step (s:G) (hs:s∈S) : abs (X s f-X s g) ≤ if s∈P then (1:ℝ) else 0 := by
    by_cases h:s∈P
    · rw [if_pos h];apply abs_le.mpr
      constructor <;> linarith only [(range s hs f).1,(range s hs f).2,(range s hs g).1,(range s hs g).2]
    · rw [if_neg h]
      have eq:X s f=X s g := by
        apply loc s hs;intro x hx
        apply agree x;intro ez
        have h' : z∈wide K (A.map (Equiv.addRight s).toEmbedding) := ez ▸ hx
        obtain ⟨k,hk,u⟩:=(wide_mem ..).mp h'
        obtain ⟨a,ha,shift⟩:=mem_map.mp u
        change a+s=z-k at shift
        apply h
        refine mem_image.mpr ⟨(a,k),mem_product.mpr ⟨ha,hk⟩,?_⟩
        change z-a-k=s
        calc
          _ = (z-k)-a := by abel
          _ = _ := by rw [←shift];abel
      simp [eq]
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans _)
  have cnt : (∑s∈S,if s∈P then (1:ℝ) else 0)=((S.filter (·∈P)).card:ℝ) := by rw [←sum_filter];simp
  rw [cnt]
  exact_mod_cast (card_le_card (show S.filter (·∈P)⊆P from fun i h=>(mem_filter.mp h).2)).trans rc
theorem simultaneous (J:Finset I) (A K S:I→Finset G) (X:I→G→(G→C)→ℝ)
    (R e:ℝ) (rp:0 < R) (ep:0 ≤ e) (etop:e ≤ 2*R)
    (bound:∀i∈J,((A i).card:ℝ)*(K i).card ≤ R)
    (loc:∀i∈J,∀s∈S i,Local (around (A i) (K i) s) (X i s))
    (range:∀i∈J,∀s∈S i,∀f,0 ≤ X i s f ∧ X i s f ≤ 1) :
    let F i (f:G→C):=∑s∈S i,X i s f
    mean (fun f=> if ∃i∈J,F i f+e*Fintype.card G ≤ mean (F i) then (1:ℝ) else 0)≤
      J.card*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*R^2)) := by
  let F i (f:G→C):=∑s∈S i,X i s f
  let t:=e/(2*R^2)
  let margin:=e*Fintype.card G
  let B i (f:G→C):=if F i f+margin ≤ mean (F i) then (1:ℝ) else 0
  have tp:0 ≤ t := by dsimp [t];positivity
  have ex:t*R=e/(2*R) := by dsimp [t];field_simp
  have small:t*R ≤ 1 := by rw [ex];exact (div_le_one (by positivity)).mpr etop
  have expo : (Fintype.card G:ℝ)*(t*R)^2-t*margin= -(Fintype.card G:ℝ)*e^2/(4*R^2) := by
    dsimp [t,margin];field_simp;ring
  have one (i:I) (hi:i∈J) : mean (B i) ≤ Real.exp (-(Fintype.card G:ℝ)*e^2/(4*R^2)) := by
    have lip : BoundedChanges (F i) R :=
      fun z f g eq=>(changes _ _ _ _ (loc i hi) (range i hi) z f g eq).trans (bound i hi)
    have h:=lower_tail (F i) R t margin tp small lip
    rwa [expo] at h
  have dom (f:G→C) : (if ∃i∈J,F i f+margin ≤ mean (F i) then (1:ℝ) else 0)≤ ∑i∈J,B i f := by
    have non (i:I) : 0 ≤ B i f := by dsimp only [B];split <;> norm_num
    split
    · rename_i witness
      obtain ⟨i,hi,fail⟩:=witness
      have yes:B i f=1 := if_pos fail
      exact yes ▸ (single_le_sum (fun j _=> non j) hi)
    · exact sum_nonneg (fun i _=> non i)
  have h:=mean_mono dom
  rw [mean_sum] at h
  exact h.trans ((sum_le_sum one).trans_eq (by simp))
end ToroidalDominoLoad
namespace ToroidalDomino
open Finset
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
def pair (d a : G) : Finset G := {a,a+d}
theorem pair_card {d : G} (non : d≠0) (a : G) : (pair d a).card=2 := by
  have ne : a≠a+d := by intro eq;apply non;simpa using (add_left_cancel (a:=a) (by simpa using eq.symm : a+d=a+0))
  simp [pair,ne]
theorem pair_disjoint (d : G) (starts : Finset G) (separated : ∀a∈starts,a+d∉starts)
    {a b : G} (ha : a∈starts) (hb : b∈starts) (ne : a≠b) : Disjoint (pair d a) (pair d b) := by
  have ab : a≠b+d := fun eq=> separated b hb (eq ▸ ha)
  have ba : a+d≠b := fun eq=> separated a ha (eq.symm ▸ hb)
  apply disjoint_left.mpr
  intro x hx hy
  simp only [pair,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl
  · exact hy.elim ne ab
  · exact hy.elim ba (fun eq=> ne (add_right_cancel eq))
def outputs (d : G) : G⊕G → Finset G
  | .inl x => {x}
  | .inr a => pair d a
def legal (d : G) (starts : Finset G) : G⊕G → Prop
  | .inl x => ∀a∈starts,x∉pair d a
  | .inr a => a∈starts
theorem outputs_disjoint (d : G) (starts : Finset G) (separated : ∀a∈starts,a+d∉starts)
    {u v : G⊕G} (hu : legal d starts u) (hv : legal d starts v) (ne : u≠v) :
    Disjoint (outputs d u) (outputs d v) := by
  cases u with
  | inl x =>
    cases v with
    | inl y => exact disjoint_singleton.mpr (fun eq=> ne (congrArg Sum.inl eq))
    | inr b => exact disjoint_singleton_left.mpr (hu b hv)
  | inr a =>
    cases v with
    | inl y => exact disjoint_singleton_right.mpr (hv a hu)
    | inr b => exact pair_disjoint d starts separated hu hv (fun eq=> ne (congrArg Sum.inr eq))
def components (A : Finset G) (g d h : G) : Finset (G⊕G) :=
  if g∈A ∧ g+d∈A then
    insert (.inr (g+h)) ((A\pair d g).image (fun x=>.inl (x+h)))
  else A.image (fun x=>.inl (x+h))
theorem cover (A : Finset G) (g d h : G) {x : G} (hx : x∈A) :
    ∃w∈components A g d h,x+h∈outputs d w := by
  by_cases has : g∈A ∧ g+d∈A
  · rw [components,if_pos has]
    by_cases part : x∈pair d g
    · refine ⟨.inr (g+h),mem_insert_self ..,?_⟩
      simp only [pair,mem_insert,mem_singleton] at part
      rcases part with rfl|rfl
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_singleton.mpr (by abel))
    · exact ⟨.inl (x+h),mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨hx,part⟩)),mem_singleton_self _⟩
  · exact ⟨.inl (x+h),by rw [components,if_neg has];exact mem_image_of_mem _ hx,mem_singleton_self _⟩
theorem expand {I : Type*} (A : I→Finset G) (rows : Finset I) (g d : G)
    (starts : Finset G) (separated : ∀a∈starts,a+d∉starts) (h : I→G)
    (admissible : ∀i∈rows,∀w∈components (A i) g d (h i),legal d starts w)
    (matchRows : ∀i∈rows,∀j∈rows,i≠j →
      Disjoint (components (A i) g d (h i)) (components (A j) g d (h j))) :
    ∀i∈rows,∀j∈rows,i≠j → ∀x∈A i,∀y∈A j,x+h i≠y+h j := by
  intro i hi j hj ne x hx y hy eq
  obtain ⟨w,hw,wx⟩:=cover (A i) g d (h i) hx
  obtain ⟨v,hv,vy⟩:=cover (A j) g d (h j) hy
  have diff : w≠v := fun same=> disjoint_left.mp (matchRows i hi j hj ne) hw (same ▸ hv)
  exact disjoint_left.mp (outputs_disjoint d starts separated (admissible i hi w hw)
    (admissible j hj v hv) diff) wx (eq ▸ vy)
variable [Fintype G]
def minima {P : Type*} [LinearOrder P] (d : G) (priority : G→P) :=
  univ.filter (fun x=> priority x < priority (x-d) ∧ priority x < priority (x+d))
end ToroidalDomino
namespace ToroidalDomino
open Finset ToroidalGapMoment
open scoped Classical
variable {G : Type*} [Fintype G] [DecidableEq G]
private def above (v : Fin 8) := univ.filter (fun t:Fin 8=> v < t)
private noncomputable def box (x : G) (B : Finset G) (v : Fin 8) (i : G) :=
  if i=x then {v} else if i∈B then above v else univ
private theorem box_event (x : G) (B : Finset G) (fresh : x∉B) (v : Fin 8) (f : G→Fin 8) :
    (∀i,f i∈box x B v i) ↔ f x=v ∧ ∀j∈B,v < f j := by
  constructor
  · intro h;refine ⟨by simpa [box] using h x,?_⟩
    intro j hj;have ne:j≠x := fun eq=> fresh (eq ▸ hj)
    simpa [box,ne,hj,above] using h j
  · rintro ⟨eq,less⟩ i
    by_cases ix:i=x
    · simp [box,ix,eq]
    by_cases ib:i∈B
    · simpa [box,ix,ib,above] using less i ib
    · simp [box,ix,ib]
private theorem fixed_priority (x : G) (B : Finset G) (fresh : x∉B) (v : Fin 8) :
    mean (fun f:G→Fin 8=> if f x=v ∧ ∀j∈B,v < f j then (1:ℝ) else 0)=
      (1/8:ℝ)*(((above v).card:ℝ)/8)^B.card := by
  classical
  let F:=box x B v
  have mask : univ.filter (fun f:G→Fin 8=> f x=v ∧ ∀j∈B,v < f j)=Fintype.piFinset F := by
    ext f;simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact (box_event x B fresh v f).symm
  have d : (Fintype.card (G→Fin 8):ℝ)=∏_i:G,(8:ℝ) := by simp
  have num : (∑f:G→Fin 8,if f x=v ∧ ∀j∈B,v < f j then (1:ℝ) else 0)=∏i:G,((F i).card:ℝ) := by
    simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mask,Fintype.card_piFinset,Nat.cast_prod]
  have factor (i:G) : ((F i).card:ℝ)/8=
      (if i∈({x}:Finset G) then (1/8:ℝ) else 1)*(if i∈B then ((above v).card:ℝ)/8 else 1) := by
    by_cases eq:i=x
    · subst i;simp [F,box,fresh]
    · by_cases h:i∈B <;> simp [F,box,eq,h]
  unfold mean;rw [num,d,←prod_div_distrib]
  have one : (univ.filter (fun i:G=> i=x))=({x}:Finset G) := by ext i;simp
  simp_rw [factor];rw [prod_mul_distrib,←prod_filter,←prod_filter];simp [one,div_pow]
private theorem priority_law (x : G) (B : Finset G) (fresh : x∉B) :
    mean (fun f:G→Fin 8=> if ∀j∈B,f x < f j then (1:ℝ) else 0)=
      ∑v : Fin 8,(1/8:ℝ)*(((above v).card:ℝ)/8)^B.card := by
  classical
  have part (f:G→Fin 8) : (if ∀j∈B,f x < f j then (1:ℝ) else 0)=
      ∑v:Fin 8,if f x=v ∧ ∀j∈B,v < f j then 1 else 0 := by
    rw [sum_eq_single (f x)]
    · simp
    · intro v _ ne;simp [Ne.symm ne]
    · simp
  simp_rw [part];rw [mean_sum];exact sum_congr rfl (fun v _=> fixed_priority x B fresh v)
private theorem table_one : (∑v:Fin 8,(above v).card)=28 := by decide
private theorem table_two : (∑v:Fin 8,(above v).card^2)=140 := by decide
variable [AddCommGroup G]
theorem minima_density (d x : G) (non : d≠0) :
    mean (fun f:G→Fin 8=> if x∈minima d f then (1:ℝ) else 0)=
      if x-d=x+d then 7/16 else 35/128 := by
  classical
  let B:Finset G:={x-d,x+d}
  have fresh : x∉B := by
    have a : x≠x-d := by intro eq;apply non;exact (sub_eq_self.mp eq.symm)
    have b : x≠x+d := by intro eq;apply non;exact add_left_cancel (a:=x) (by simpa using eq.symm : x+d=x+0)
    simp [B,a,b]
  have test (f:G→Fin 8) : x∈minima d f ↔ ∀j∈B,f x < f j := by simp [minima,B]
  simp_rw [test];rw [priority_law x B fresh]
  by_cases eq:x-d=x+d
  · have size:B.card=1 := by simp [B,eq]
    rw [if_pos eq,size]
    simp only [pow_one,←mul_sum,←sum_div,←Nat.cast_sum,table_one];norm_num
  · have size:B.card=2 := by simp [B,eq]
    rw [if_neg eq,size]
    simp only [div_pow,←mul_sum,←sum_div,←Nat.cast_pow,←Nat.cast_sum,table_two];norm_num
end ToroidalDomino
namespace ToroidalDominoLaw
open Finset ToroidalGapMoment ToroidalDominoProduct ToroidalDomino
open scoped Classical
variable {G J : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype J] [Nonempty J] [DecidableEq J]
abbrev Label (J:Type*) := Fin 8 × J × Fin 2048
noncomputable def theta (d:G) : ℝ := if -d=d then 7/16 else 35/128
noncomputable def h (d:G) (thin:Finset J) : ℝ := theta d*((thin.card:ℝ)/(Fintype.card J:ℝ))
noncomputable def clearRate : ℝ := 2047/2048
noncomputable def Start (d:G) (thin:Finset J) (f:G→Label J) (x:G) : Prop :=
  x∈minima d (fun i=>(f i).1) ∧ (f x).2.1∈thin
def Clear (f:G→Label J) (x:G) : Prop := (f x).2.2≠0
noncomputable def Pass (d:G) (thin:Finset J) (f:G→Label J) : G⊕G→Prop
  | .inl x => ¬Start d thin f x ∧ ¬Start d thin f (x-d) ∧ Clear f x
  | .inr x => Start d thin f x ∧ Clear f x ∧ Clear f (x+d)
noncomputable def a (d:G) (thin:Finset J) := h d thin * clearRate^2
noncomputable def b (d:G) (thin:Finset J) := (1-2*h d thin)*clearRate
noncomputable def weight (d:G) (thin:Finset J) : G⊕G→ℝ := Sum.elim (fun _=> b d thin) (fun _=> a d thin)
theorem priority (d x:G) (non:d≠0) :
    mean (fun f:G→Fin 8=> bit (x∈minima d f))=theta d := by
  have eq : x-d=x+d ↔ -d=d := by rw [sub_eq_add_neg,add_right_inj]
  calc
    _ = mean (fun f:G→Fin 8=> if x∈minima d f then (1:ℝ) else 0) := by
      apply congrArg mean;funext f;by_cases yes:x∈minima d f <;> simp [bit,yes]
    _ = _ := by simpa only [theta,eq] using minima_density d x non
theorem separated (d:G) (thin:Finset J) (f:G→Label J) (x:G)
    (yes:Start d thin f x) : ¬Start d thin f (x-d) := by
  intro both
  have u:=(mem_filter.mp yes.1).2.1
  have v:=(mem_filter.mp both.1).2.2
  exact (not_lt_of_ge (le_of_lt u)) (by simpa using v)
theorem bit_and (P Q:Prop) : bit (P ∧ Q)=bit P*bit Q := by
  by_cases p:P <;> by_cases q:Q <;> simp [bit,p,q]
private theorem cleanMask (S:Finset G) :
    mean (fun f:G→Fin 2048=> bit (∀x∈S,f x≠0))=clearRate^S.card := by
  let C:Finset (Fin 2048):=univ.erase 0
  have size:C.card=2047 := by simp [C]
  have eq (f:G→Fin 2048) : (∀x∈S,f x∈C)↔(∀x∈S,f x≠0) := by simp [C]
  simpa only [eq,size,Fintype.card_fin,Nat.cast_ofNat,clearRate] using mask C S
theorem start_clean (d:G) (thin:Finset J) (x:G) (S:Finset G) (non:d≠0) :
    mean (fun f:G→Label J=> bit (Start d thin f x ∧ ∀z∈S,Clear f z))=h d thin * clearRate^S.card := by
  let F (t:G→Fin 8):=bit (x∈minima d t)
  let H (t:G→J):=bit (t x∈thin)
  let K (t:G→Fin 2048):=bit (∀z∈S,t z≠0)
  have eq (f:G→Label J) : bit (Start d thin f x ∧ ∀z∈S,Clear f z)=
      F (fun z=>(f z).1)*(H (fun z=>(f z).2.1)*K (fun z=>(f z).2.2)) := by
    simp only [Start,Clear,F,H,K,bit_and,mul_assoc]
  have hf : mean F=theta d := priority d x non
  have hh : mean H=(thin.card:ℝ)/(Fintype.card J:ℝ) := by
    simpa [H] using mask thin ({x}:Finset G)
  have hk : mean K=clearRate^S.card := cleanMask S
  simp_rw [eq];rw [triple F H K,hf,hh,hk,h,mul_assoc]
theorem clear_all (S:Finset G) :
    mean (fun f:G→Label J=> bit (∀z∈S,Clear f z))=clearRate^S.card := by
  let K (t:G→Fin 2048):=bit (∀z∈S,t z≠0)
  simpa only [one_mul,mean_const,one_mul,K,cleanMask,Clear] using
    triple (fun _:G→Fin 8=>(1:ℝ)) (fun _:G→J=>(1:ℝ)) K
theorem mean_sub {I:Type*} [Fintype I] (f g:I→ℝ) :
    mean (fun i=> f i-g i)=mean f-mean g := by
  unfold mean;rw [sum_sub_distrib,sub_div]
theorem marginal (d:G) (thin:Finset J) (non:d≠0) (z:G⊕G) :
    mean (fun f:G→Label J=> bit (Pass d thin f z))=weight d thin z := by
  cases z with
  | inr x =>
    have conv (f:G→Label J) : (∀z∈pair d x,Clear f z)↔Clear f x ∧ Clear f (x+d) := by simp [pair]
    simpa only [conv,Pass,weight,Sum.elim_inr,pair_card non,a] using start_clean d thin x (pair d x) non
  | inl x =>
    let clean (f:G→Label J):=bit (Clear f x)
    let both (y:G) (f:G→Label J):=bit (Start d thin f y ∧ Clear f x)
    have union (f:G→Label J) : bit (Pass d thin f (.inl x))=clean f-both x f-both (x-d) f := by
      by_cases hx:Start d thin f x
      · have hy:=separated d thin f x hx
        by_cases c:Clear f x <;> simp [Pass,bit,clean,both,hx,hy,c]
      · by_cases hy:Start d thin f (x-d) <;> by_cases c:Clear f x <;> simp [Pass,bit,clean,both,hx,hy,c]
    have mc : mean clean=clearRate := by simpa [clean] using clear_all (J:=J) ({x}:Finset G)
    have mh (y:G) : mean (both y)=h d thin*clearRate := by
      simpa [both] using start_clean d thin y ({x}:Finset G) non
    simp_rw [union];rw [mean_sub,mean_sub,mc,mh,mh]
    change _=(1-2*h d thin)*clearRate
    ring
end ToroidalDominoLaw
namespace ToroidalDominoLaw
open Finset ToroidalGapMoment ToroidalDominoProduct ToroidalDomino
open scoped Classical
variable {G J : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype J] [Nonempty J] [DecidableEq J]
def anchor : G⊕G→G := Sum.elim id id
noncomputable def support (d:G) (z:G⊕G) : Finset G :=
  (Icc (-2:ℤ) 2).image (fun k=> anchor z+k•d)
theorem mem_support (d:G) (z:G⊕G) (k:ℤ) (low:-2 ≤ k) (high:k ≤ 2) :
    anchor z+k•d∈support d z := mem_image_of_mem _ (mem_Icc.mpr ⟨low,high⟩)
private theorem change_start (d:G) (thin:Finset J) (f g:G→Label J) (x:G)
    (a:f x=g x) (b:f (x-d)=g (x-d)) (c:f (x+d)=g (x+d)) :
    Start d thin f x ↔ Start d thin g x := by simp only [Start,minima,mem_filter,mem_univ,true_and,a,b,c]
theorem pass_local (d:G) (thin:Finset J) (z:G⊕G) :
    Local (support d z) (fun f=> bit (Pass d thin f z)) := by
  intro f g agree
  let x:=anchor z
  have coord (k:ℤ) (lo:-2 ≤ k) (hi:k ≤ 2) : f (x+k•d)=g (x+k•d) :=
    agree _ (mem_support d z k lo hi)
  have e0 : f x=g x := by simpa using coord 0 (by decide) (by decide)
  have e1 : f (x+d)=g (x+d) := by simpa using coord 1 (by decide) (by decide)
  have m1 : f (x-d)=g (x-d) := by simpa [sub_eq_add_neg] using coord (-1) (by decide) (by decide)
  have two : x+(-2:ℤ)•d=x-d-d := by abel
  have m2 : f (x-d-d)=g (x-d-d) := by simpa only [two] using coord (-2) (by decide) (by decide)
  have start:=change_start d thin f g x e0 m1 e1
  have back:=change_start d thin f g (x-d) m1 m2 (by simpa using e0)
  cases z with
  | inl y =>
    change bit (¬Start d thin f x ∧ ¬Start d thin f (x-d) ∧ Clear f x)=
      bit (¬Start d thin g x ∧ ¬Start d thin g (x-d) ∧ Clear g x)
    simp only [start,back,Clear,e0]
  | inr y =>
    change bit (Start d thin f x ∧ Clear f x ∧ Clear f (x+d))=
      bit (Start d thin g x ∧ Clear g x ∧ Clear g (x+d))
    simp only [start,Clear,e0,e1]
theorem all_bits {I:Type*} [DecidableEq I] (T:Finset I) (P:I→Prop) :
    bit (∀i∈T,P i)=∏i∈T,bit (P i) := by
  induction T using Finset.induction_on with
  | empty => simp [bit]
  | insert j T fresh ih => simp only [forall_mem_insert,bit_and,prod_insert fresh,ih]
theorem row_local (d:G) (thin:Finset J) (T:Finset (G⊕G)) :
    Local (T.biUnion (support d)) (fun f=> bit (∀z∈T,Pass d thin f z)) := by
  intro f g agree
  change bit (∀z∈T,Pass d thin f z)=bit (∀z∈T,Pass d thin g z)
  rw [all_bits T (Pass d thin f),all_bits T (Pass d thin g)]
  exact prod_congr rfl (fun z hz=> pass_local d thin z f g
    (fun i hi=> agree i (mem_biUnion.mpr ⟨z,hz,hi⟩)))
theorem row (d:G) (thin:Finset J) (non:d≠0) (T:Finset (G⊕G))
    (apart:∀i∈T,∀j∈T,i≠j→Disjoint (support d i) (support d j)) :
    mean (fun f=> bit (∀z∈T,Pass d thin f z))=∏z∈T,weight d thin z := by
  simp_rw [all_bits T]
  rw [product T (support d) (fun z f=> bit (Pass d thin f z)) (fun z _=> pass_local d thin z) apart]
  exact prod_congr rfl (fun z _=> marginal d thin non z)
def isSlot : G⊕G→Prop
  | .inl _ => False
  | .inr _ => True
theorem weights (d:G) (thin:Finset J) (T:Finset (G⊕G)) :
    (∏z∈T,weight d thin z)=a d thin^(T.filter isSlot).card*b d thin^(T.filter (fun z=>¬isSlot z)).card := by
  classical
  have each (z:G⊕G) : weight d thin z=(if isSlot z then a d thin else 1)*
      (if ¬isSlot z then b d thin else 1) := by cases z <;> simp [weight,isSlot]
  simp_rw [each];rw [prod_mul_distrib,←prod_filter,←prod_filter];simp
theorem admissible (d:G) (thin:Finset J) (f:G→Label J) (z:G⊕G) (yes:Pass d thin f z) :
    legal d (univ.filter (Start d thin f)) z ∧ ∀x∈outputs d z,Clear f x := by
  cases z with
  | inl x =>
    refine ⟨?_,?_⟩
    · intro a ha hit
      rcases (show x=a ∨ x=a+d from by simpa [pair] using hit) with eq|eq
      · exact yes.1 (eq.symm ▸ (mem_filter.mp ha).2)
      · have diff : x-d=a := by rw [eq,add_sub_cancel_right]
        exact yes.2.1 (diff.symm ▸ (mem_filter.mp ha).2)
    · intro a ha
      obtain rfl:=mem_singleton.mp ha
      exact yes.2.2
  | inr x =>
    refine ⟨mem_filter.mpr ⟨mem_univ _,yes.1⟩,?_⟩
    intro a ha
    rcases (show a=x ∨ a=x+d from by simpa [outputs,pair] using ha) with rfl|rfl
    · exact yes.2.1
    · exact yes.2.2
end ToroidalDominoLaw
namespace ToroidalFourLoad
open Finset ToroidalGapMoment ToroidalDominoLoad ToroidalDominoProduct
open scoped Classical
variable {G C T : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype C] [Nonempty C]
variable (B : Finset G) (kind : G→T) (pass : T→G→(G→C)→Prop)
noncomputable def rowTest (a:G) (f:G→C) : ℝ := ∏z∈B,bit (pass (kind z) (z+a) f)
theorem row_bit (a:G) (f:G→C) :
    rowTest B kind pass a f = bit (∀z∈B,pass (kind z) (z+a) f) :=
  (ToroidalDominoLaw.all_bits B _).symm
theorem row_range (a:G) (f:G→C) :
    0 ≤ rowTest B kind pass a f ∧ rowTest B kind pass a f ≤ 1 := by
  rw [row_bit];unfold bit;split <;> norm_num
theorem row_local (K:Finset G) (a:G)
    (loc:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f))) :
    Local (around B K a) (rowTest B kind pass a) := by
  intro f g agree
  apply prod_congr rfl
  intro z hz
  apply loc (kind z) (z+a)
  intro v hv
  obtain ⟨e,he,eq⟩:=mem_map.mp hv
  change e+(z+a)=v at eq
  apply agree v
  apply (wide_mem ..).mpr
  refine ⟨e,he,mem_map.mpr ⟨z,hz,?_⟩⟩
  change z+a=v-e
  rw [←eq];abel
theorem row_mean (K:Finset G) (a:G) (rate:T→ℝ)
    (loc:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f)))
    (stationary:∀t x,mean (fun f=> bit (pass t x f))=rate t)
    (apart:∀z∈B,∀u∈B,z≠u→Disjoint (K.map (Equiv.addRight (z+a)).toEmbedding)
      (K.map (Equiv.addRight (u+a)).toEmbedding)) :
    mean (rowTest B kind pass a)=∏z∈B,rate (kind z) := by
  unfold rowTest
  rw [product B (fun z=> K.map (Equiv.addRight (z+a)).toEmbedding)
    (fun z f=> bit (pass (kind z) (z+a) f)) (fun z _=> loc _ _) apart]
  exact prod_congr rfl (fun z _=> stationary _ _)
end ToroidalFourLoad
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G J T C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
noncomputable def slotWeight (a b:G) (m:ℕ) (S P:Finset G) (tags:Finset T) (clear:Finset C) : ℝ :=
  mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox a b z (m+1)) S P tags clear f 0))
private theorem bit_all {I : Type*} [DecidableEq I] (U:Finset I) (Q:I→Prop) :
    bit (∀i∈U,Q i)=∏i∈U,bit (Q i) := by
  have step (A B:Prop) : bit (A∧B)=bit A*bit B := by
    by_cases ha:A <;> by_cases hb:B <;> simp [bit,ha,hb]
  induction U using Finset.induction_on with
  | empty => simp [bit]
  | insert i U ni ih => simp only [forall_mem_insert,step,prod_insert ni,ih]
theorem row_probability (a b t:G) (m:ℕ) (U:Finset G) (S P:G→Finset G) (tags:G→Finset T)
    (clear:Finset C) (non:∀i∈U,(S i).Nonempty) (offsets:∀i∈U,S i⊆box a b 1)
    (apart:∀i∈U,∀j∈U,i≠j→Disjoint (shiftBox a b (i+t) (m+2)) (shiftBox a b (j+t) (m+2))) :
    mean (fun f:G→PaletteLabel G J T C=> bit (∀i∈U,
      SlotPass (fun z=> shiftBox a b z (m+1)) (S i) (P i) (tags i) clear f (i+t)))=
    ∏i∈U,slotWeight (J:=J) a b m (S i) (P i) (tags i) clear := by
  let F (i:G) (f:G→PaletteLabel G J T C) :=
    bit (SlotPass (fun z=> shiftBox a b z (m+1)) (S i) (P i) (tags i) clear f (i+t))
  simp_rw [bit_all]
  exact (product U (fun i=> shiftBox a b (i+t) (m+2)) F
    (fun i hi=> slot_box_local a b (i+t) (S i) (P i) (tags i) clear m (non i hi) (offsets i hi)) apart).trans
    (prod_congr rfl (fun i hi=> slot_stationary a b (i+t) (m+1) (S i) (P i) (tags i) clear (non i hi)))
private theorem ignore_first {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    (K:(G→B)→ℝ) : mean (fun f:G→A×B=> K (fun i=>(f i).2))=mean K := by
  simpa only [one_mul,mean_const] using (channels (fun _:G→A=>(1:ℝ)) K)
theorem reserve_probability (D : Finset C) (S : Finset G) :
    mean (fun f:G→PaletteLabel G J T C=> bit (∀z∈S,(f z).2.2.2∈D))=
      ((D.card:ℝ)/Fintype.card C)^S.card := by
  let H (g:G→C):=bit (∀z∈S,g z∈D)
  let K (g:G→G×C):=H (fun i=>(g i).2)
  let L (g:G→T×G×C):=K (fun i=>(g i).2)
  exact (ignore_first (A:=J) L).trans ((ignore_first (A:=T) K).trans ((ignore_first (A:=G) H).trans (mask D S)))
end ToroidalFourLarge
namespace ToroidalReserveCounts
open Finset ToroidalGapMoment ToroidalReserveLoad ToroidalReserveConcentration
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def footprint (A : Finset G) (d:G) := A.map (Equiv.addRight d).toEmbedding
def allowed (A H : Finset G) := univ.filter (fun d=>∀a∈A,a+d∉H)
noncomputable def shifts (A H : Finset G) (C : Finset (Fin 64)) (f:G→Fin 64) :=
  (allowed A H).filter (fun d=>∀z∈footprint A d,f z∈C)
noncomputable def target (A H : Finset G) (C:Finset (Fin 64)) : ℝ :=
  (allowed A H).card*((C.card:ℝ)/64)^A.card
theorem available (A H : Finset G) :
    Fintype.card G≤(allowed A H).card+A.card*H.card := by
  classical
  let P:=(H×ˢA).image (fun z=> z.1-z.2)
  have sub : (allowed A H)ᶜ⊆P := by
    intro d hd
    have h:¬∀a∈A,a+d∉H:=fun all=> mem_compl.mp hd (mem_filter.mpr ⟨mem_univ _,all⟩)
    push_neg at h
    obtain ⟨a,ha,hit⟩:=h
    exact mem_image.mpr ⟨(a+d,a),mem_product.mpr ⟨hit,ha⟩,by dsimp;abel⟩
  have count : P.card ≤ A.card*H.card := by
    exact card_image_le.trans (by rw [card_product,mul_comm])
  have upper := (card_le_card sub).trans count
  have total := card_compl_add_card (allowed A H)
  omega
theorem row_mean (A H : Finset G) (C:Finset (Fin 64)) :
    mean (fun f:G→Fin 64=>((shifts A H C f).card:ℝ))=target A H C := by
  classical
  have split (f:G→Fin 64) : ((shifts A H C f).card:ℝ)=
      ∑d∈allowed A H,accepted C f (footprint A d) := by
    simp only [shifts,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,accepted]
  simp_rw [split]
  rw [mean_sum]
  simp only [mean_accepted,footprint,card_map,sum_const,nsmul_eq_mul,target]
end ToroidalReserveCounts
namespace ToroidalFourLarge
open Finset ToroidalFourLoad ToroidalGapMoment ToroidalDominoProduct ToroidalDominoLoad
open scoped Classical
variable {G I Z V : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype V] [Nonempty V]
noncomputable def rowOptions (raw H B:Finset G) (kind:G→Z) (pass:Z→G→(G→V)→Prop)
    (f:G→V) : Finset G :=
  (ToroidalReserveCounts.allowed raw H).filter (fun s=>∀z∈B,pass (kind z) (z+s) f)
theorem short_lists [DecidableEq I] (rows:Finset I) (raw B:I→Finset G) (H K:Finset G)
    (kind:I→G→Z) (pass:Z→G→(G→V)→Prop) (rate:Z→ℝ) (L e:ℝ)
    (lp:0 < L) (ep:0 ≤ e) (top:e ≤ 2*L)
    (sensitivity:∀i∈rows,((B i).card:ℝ)*K.card ≤ L)
    (locality:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f)))
    (stationary:∀t x,mean (fun f=> bit (pass t x f))=rate t)
    (apart:∀i∈rows,∀s:G,∀z∈B i,∀w∈B i,z≠w→Disjoint
      (K.map (Equiv.addRight (z+s)).toEmbedding) (K.map (Equiv.addRight (w+s)).toEmbedding)) :
    mean (fun f:G→V=> bit (∃i∈rows,
      ((rowOptions (raw i) H (B i) (kind i) pass f).card:ℝ)+e*Fintype.card G ≤
      ((ToroidalReserveCounts.allowed (raw i) H).card:ℝ)*(∏z∈B i,rate (kind i z)))) ≤
    rows.card*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*L^2)) := by
  let S i:=ToroidalReserveCounts.allowed (raw i) H
  let X i:=rowTest (B i) (kind i) pass
  let F i (f:G→V):=∑s∈S i,X i s f
  have dev:=simultaneous rows B (fun _=> K) S X L e lp ep top sensitivity
    (fun i _ s _=> row_local (B i) (kind i) pass K s locality)
    (fun i _ s _ f=> row_range (B i) (kind i) pass s f)
  have count (i:I) (f:G→V) : F i f=((rowOptions (raw i) H (B i) (kind i) pass f).card:ℝ) := by
    dsimp only [F,S,X,rowOptions]
    rw [card_filter,Nat.cast_sum]
    apply sum_congr rfl;intro s _
    rw [row_bit];by_cases h:∀z∈B i,pass (kind i z) (z+s) f <;> simp [bit,h]
  have expected (i:I) (hi:i∈rows) : mean (F i)=((S i).card:ℝ)*(∏z∈B i,rate (kind i z)) := by
    change mean (fun f=>∑s∈S i,X i s f)=_
    rw [mean_sum]
    have val (s:G) : mean (X i s)=∏z∈B i,rate (kind i z) :=
      row_mean (B i) (kind i) pass K s rate locality stationary (apart i hi s)
    simp_rw [val];rw [sum_const,nsmul_eq_mul]
  apply le_trans _ dev
  apply mean_mono;intro f
  change bit _ ≤ ite (∃i∈rows,F i f+e*Fintype.card G ≤ mean (F i)) _ _
  unfold bit
  split
  · rename_i hit
    obtain ⟨i,hi,bad⟩:=hit
    have cert : ∃i∈rows,F i f+e*Fintype.card G ≤ mean (F i) :=
      ⟨i,hi,by rw [count i f,expected i hi];exact bad⟩
    simp [cert]
  · split <;> norm_num
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G J T C K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
def paletteTest (a b:G) (m:ℕ) (S P:K→Finset G) (tags:K→Finset T) (clear:Finset C)
    (k:K) (x:G) (f:G→PaletteLabel G J T C) :=
  SlotPass (fun z=> shiftBox a b z (m+1)) (S k) (P k) (tags k) clear f x
def reserveTest (D:Finset C) (_:Unit) (x:G) (f:G→PaletteLabel G J T C) := (f x).2.2.2∈D
private theorem failure_union {V:Type*} [Fintype V] (A B:V→Prop) :
    mean (fun f=> bit (A f ∨ B f)) ≤ mean (fun f=> bit (A f))+mean (fun f=> bit (B f)) := by
  have h := mean_mono (f:=fun f=> bit (A f ∨ B f)) (g:=fun f=> bit (A f)+bit (B f))
    (fun f=> by by_cases a:A f <;> by_cases b:B f <;> simp [bit,a,b])
  unfold mean at h ⊢;rwa [sum_add_distrib,add_div] at h
theorem palette_row_failure {I : Type*} [DecidableEq I] (good medium:Finset I)
    (raw B:I→Finset G) (kind:I→G→K) (H:Finset G) (a b:G) (m:ℕ)
    (S P:K→Finset G) (tags:K→Finset T) (clear reserved:Finset C)
    (non:∀k,(S k).Nonempty) (offsets:∀k,S k⊆box a b 1)
    (L e:ℝ) (lp:0 < L) (ep:0 ≤ e) (top:e ≤ 2*L)
    (size:∀i∈good,((B i).card:ℝ)*(box a b (m+2)).card ≤ L)
    (rsize:∀i∈medium,((raw i).card:ℝ) ≤ L)
    (apart:∀i∈good,∀s:G,∀z∈B i,∀w∈B i,z≠w→Disjoint
      (shiftBox a b (z+s) (m+2)) (shiftBox a b (w+s) (m+2))) :
    let pass:=paletteTest (J:=J) a b m S P tags clear
    let rate k:=slotWeight (J:=J) a b m (S k) (P k) (tags k) clear
    let delta:ℝ:=(reserved.card:ℝ)/Fintype.card C
    mean (fun f:G→PaletteLabel G J T C=> bit ((∃i∈good,
      ((rowOptions (raw i) H (B i) (kind i) pass f).card:ℝ)+e*Fintype.card G ≤
      ((ToroidalReserveCounts.allowed (raw i) H).card:ℝ)*(∏z∈B i,rate (kind i z))) ∨
      (∃i∈medium,((rowOptions (raw i) H (raw i) (fun _=>()) (reserveTest reserved) f).card:ℝ)+e*Fintype.card G ≤
      ((ToroidalReserveCounts.allowed (raw i) H).card:ℝ)*delta^(raw i).card))) ≤
    ((good.card:ℝ)+medium.card)*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*L^2)) := by
  intro pass rate delta
  let K0:=({0}:Finset G)
  have loc (k:K) (x:G) : Local ((box a b (m+2)).map (Equiv.addRight x).toEmbedding)
      (fun f=> bit (pass k x f)) := slot_box_local a b x (S k) (P k) (tags k) clear m (non k) (offsets k)
  have st (k:K) (x:G) : mean (fun f=> bit (pass k x f))=rate k :=
    slot_stationary a b x (m+1) (S k) (P k) (tags k) clear (non k)
  have ord:=short_lists good raw B H (box a b (m+2)) kind pass rate L e lp ep top size loc st apart
  have single (x:G) : K0.map (Equiv.addRight x).toEmbedding={x} := by
    rw [show K0=({0}:Finset G) from rfl,map_singleton]
    congr 1;change 0+x=x;simp
  let rp:=reserveTest (G:=G) (J:=J) (T:=T) reserved
  have rl (k:Unit) (x:G) : Local (K0.map (Equiv.addRight x).toEmbedding) (fun f=> bit (rp k x f)) := by
    intro f g eq
    have h:=eq x (by rw [single];exact mem_singleton_self _)
    change bit ((f x).2.2.2∈reserved)=bit ((g x).2.2.2∈reserved)
    rw [h]
  have rs (k:Unit) (x:G) : mean (fun f=> bit (rp k x f))=delta := by
    simpa [rp,reserveTest,delta] using reserve_probability (G:=G) (J:=J) (T:=T) reserved ({x}:Finset G)
  have sep (i:I) (_:i∈medium) (s z:G) (_:z∈raw i) (w:G) (_:w∈raw i) (ne:z≠w) :
      Disjoint (K0.map (Equiv.addRight (z+s)).toEmbedding) (K0.map (Equiv.addRight (w+s)).toEmbedding) := by
    rw [single,single];apply disjoint_left.mpr
    intro u h1 h2;exact ne (add_right_cancel ((mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)))
  have res:=short_lists medium raw raw H K0 (fun _ _=>()) rp (fun _=> delta) L e lp ep top
    (fun i hi=> by simpa [K0] using rsize i hi) rl rs sep
  simp only [prod_const] at res
  rw [add_mul]
  exact (failure_union _ _).trans (add_le_add ord res)
end ToroidalFourLarge
namespace ToroidalReserveCounts
open Finset ToroidalGapMoment
open scoped Classical
theorem both_good {T : Type*} [Fintype T] [Nonempty T] (P : T→Prop) (B:T→ℕ)
    (budget:ℝ) (few : mean (fun x=> if P x then (1:ℝ) else 0) ≤ 1/4)
    (avg : 4*mean (fun x=>(B x:ℝ)) ≤ budget) : ∃x,¬P x ∧ (B x:ℝ) ≤ budget := by
  classical
  by_contra! none
  let w (x:T):ℝ:=if P x then 1 else 0
  let U:=max 1 budget
  have nn:0 ≤ mean (fun x=>(B x:ℝ)) := by
    unfold mean;exact div_nonneg (sum_nonneg (fun _ _=> Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have bp:0 ≤ budget := by linarith only [avg,nn]
  have up:0 < U := (show (0:ℝ)<1 by norm_num).trans_le (le_max_left _ _)
  have per (x:T) : (1-w x)*U≤(B x:ℝ) := by
    by_cases bad:P x
    · simp [w,bad]
    · have big:=none x bad
      have pos : 0 < B x := by exact_mod_cast bp.trans_lt big
      simpa only [w,if_neg bad,sub_zero,one_mul] using
        (max_le (by exact_mod_cast pos : (1:ℝ) ≤ B x) big.le)
  have me := (mean_mono per)
  rw [mean_mul_right] at me
  have complement : mean (fun x=>1-w x)=1-mean w := by
    have unit:=mean_const (I:=T) (1:ℝ)
    unfold mean at unit ⊢
    rw [sum_sub_distrib,sub_div,unit]
  rw [complement] at me
  change mean w ≤ 1/4 at few
  have constant: (3/4:ℝ)*U ≤ mean (fun x=>(B x:ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith only [few]) up.le).trans me
  have upper:budget ≤ U:=le_max_right _ _
  linarith only [constant,avg,upper,up]
end ToroidalReserveCounts
namespace ToroidalTwoLarge
open Finset
theorem rate_eventually (e:ℝ) (positive:0 < e) : ∃N:ℕ,∀n ≥ N,
    2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*64^2)) ≤ 1/4 := by
  let c:=e^2/(4*64^2)
  have cp : 0 < c := by dsimp [c];positivity
  obtain ⟨N,lower⟩:=exists_nat_ge (32/c^2)
  refine ⟨N,fun n hn=>?_⟩
  have low : 32≤(n:ℝ)*c^2 := (div_le_iff₀ (sq_pos_of_pos cp)).mp
    (lower.trans (by exact_mod_cast hn))
  have q : 0≤(n:ℝ)*c/2 := by positivity
  have bound : (n:ℝ)*c/2 ≤ Real.exp (n*c/2) := by linarith only [Real.add_one_le_exp ((n:ℝ)*c/2)]
  have big := mul_self_le_mul_self q bound
  rw [←Real.exp_add,show (n:ℝ)*c/2+n*c/2=n*c by ring] at big
  have target : 8*(n:ℝ) ≤ Real.exp (n*c) := by
    nlinarith only [big,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) n)]
  rw [show -(n:ℝ)*e^2/(4*64^2)=-(n*c) by dsimp only [c];ring,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr;linarith
end ToroidalTwoLarge
namespace ToroidalFourLarge
open Finset ToroidalGapMoment ToroidalTwoGiant
open scoped Classical
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def pivot (S:Finset G) : G := if h:S.Nonempty then h.choose else 0
theorem pivot_mem {S:Finset G} (h:S.Nonempty) : pivot S∈S := by simp only [pivot,dif_pos h]; exact h.choose_spec
noncomputable def anchorSet (H R:Finset G) := R.filter (fun a=> a∉H ∨ a=pivot (H∩R))
theorem anchor_sub (H R:Finset G) : anchorSet H R ⊆ R := filter_subset ..
theorem anchor_light (H R:Finset G) {a b:G} (ha:a∈anchorSet H R) (hb:b∈anchorSet H R)
    (ne:a≠b) : a∉H ∨ b∉H := by
  by_cases x:a∈H
  · right;intro y;exact ne (((mem_filter.mp ha).2.resolve_left (not_not.mpr x)).trans
        (((mem_filter.mp hb).2.resolve_left (not_not.mpr y)).symm))
  · exact Or.inl x
theorem anchor_gap (H:Finset G) (R:G→Finset G) (x y:G) (ne:x≠y) :
    (∑i:G,(univ.filter (fun a=> x-a∈anchorSet H (R i) ∧ y-a∈anchorSet H (R i))).card) ≤
    ∑i:G,(sourcePairs H (R i) (y-x)).card := by
  apply sum_le_sum;intro i _
  apply card_le_card_of_injOn (fun a=> x-a)
  · intro a ha
    obtain ⟨hx,hy⟩:=(mem_filter.mp ha).2
    have eq:x-a+(y-x)=y-a := by abel
    exact mem_filter.mpr ⟨mem_univ _,anchor_sub _ _ hx,eq ▸ anchor_sub _ _ hy,
      by rw [eq];exact anchor_light _ _ hx hy (fun q=> ne (sub_left_inj.mp q))⟩
  · exact (Equiv.subLeft x).injective.injOn
noncomputable def nearRows (H E:Finset G) (R:G→Finset G) := (E.erase 0).biUnion
    (fun e=> univ.filter (fun i=>(sourcePairs H (R i) e).Nonempty))
theorem near_count (H E:Finset G) (R:G→Finset G) :
    (nearRows H E R).card^2 ≤ E.card*∑e∈univ.erase 0,(∑i:G,(sourcePairs H (R i) e).card)^2 := by
  let D:=E.erase 0
  let f (e:G) := ∑i:G,(sourcePairs H (R i) e).card
  have bound (e:G) : (univ.filter (fun i=>(sourcePairs H (R i) e).Nonempty)).card ≤ f e := by
    rw [card_filter];apply sum_le_sum;intro i _
    by_cases hit:(sourcePairs H (R i) e).Nonempty
    · rw [if_pos hit];exact card_pos.mpr hit
    · rw [if_neg hit];exact Nat.zero_le _
  have sumBound : (nearRows H E R).card ≤ ∑e∈D,f e := card_biUnion_le.trans (sum_le_sum (fun e _=> bound e))
  have sub : D⊆univ.erase (0:G) := fun e he=> mem_erase.mpr ⟨(mem_erase.mp he).1,mem_univ _⟩
  exact (Nat.pow_le_pow_left sumBound 2).trans (sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul
    (card_le_card (erase_subset ..)) (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _))))
theorem disjoint_boxes (H:Finset G) (R:G→Finset G) (a b i:G) (m:ℕ)
    (good:i∉nearRows H (box a b (m+m)) R) (z w:G) (hz:z∈anchorSet H (R i))
    (hw:w∈anchorSet H (R i)) (ne:z≠w) (t:G) :
    Disjoint (shiftBox a b (z+t) m) (shiftBox a b (w+t) m) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,eu⟩:=mem_map.mp hx
  obtain ⟨v,hv,ev⟩:=mem_map.mp hy
  change u+(z+t)=x at eu
  change v+(w+t)=x at ev
  have gap : w-z=u+(-v) := by
    calc
      w-z = (v+(w+t))-(v+(z+t)) := by abel
      _ = (u+(z+t))-(v+(z+t)) := by rw [ev,eu]
      _ = u+-v := by abel
  have mem : w-z∈box a b (m+m) := gap ▸ box_add hu (box_neg hv)
  apply good
  refine mem_biUnion.mpr ⟨w-z,mem_erase.mpr ⟨sub_ne_zero.mpr ne.symm,mem⟩,mem_filter.mpr ⟨mem_univ _,z,?_⟩⟩
  have xy : z+(w-z)=w := by abel
  exact mem_filter.mpr ⟨mem_univ _,anchor_sub _ _ hz,by rw [xy];exact anchor_sub _ _ hw,
    by rw [xy];exact anchor_light _ _ hz hw ne⟩
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset
open scoped Classical
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
noncomputable def template : Option (Finset G)→Finset G
  | none => {0}
  | some S => S.map (Equiv.subRight (pivot S)).toEmbedding
noncomputable def anchorType (H R:Finset G) (z:G) : Option (Finset G) :=
  if z∈H ∧ 2≤(H∩R).card then some (H∩R) else none
theorem physical_cover (H R:Finset G) {x:G} (hx:x∈R) :
    ∃z∈anchorSet H R,x-z∈template (anchorType H R z) := by
  by_cases heavy:x∈H
  · let S:=H∩R
    have inS:x∈S:=mem_inter.mpr ⟨heavy,hx⟩
    have ap:=pivot_mem (show S.Nonempty from ⟨x,inS⟩)
    have zH:= (mem_inter.mp ap).1
    have zR:= (mem_inter.mp ap).2
    refine ⟨pivot S,mem_filter.mpr ⟨zR,.inr rfl⟩,?_⟩
    by_cases big:2 ≤ S.card
    · have kind : anchorType H R (pivot S)=some S := if_pos ⟨zH,big⟩
      rw [kind];exact mem_map.mpr ⟨x,inS,rfl⟩
    · have one:S.card=1 := by have h:=card_pos.mpr (show S.Nonempty from ⟨x,inS⟩);omega
      have same:x=pivot S:= (card_le_one.mp one.le) x inS (pivot S) ap
      have kind : anchorType H R (pivot S)=none := if_neg (fun h=> big h.2)
      rw [kind,same,sub_self];exact mem_singleton_self _
  · refine ⟨x,mem_filter.mpr ⟨hx,.inl heavy⟩,?_⟩
    rw [show anchorType H R x=none from if_neg (fun h=> heavy h.1),sub_self]
    exact mem_singleton_self _
private theorem named_difference (i j k:G) {x y:G}
    (hx:x∈({i,j,k}:Finset G)) (hy:y∈({i,j,k}:Finset G)) :
    x-y∈box (j-i) (k-i) 1 := by
  have repr (z:G) (hz:z∈({i,j,k}:Finset G)) : ∃u v:ℤ,0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧ u•(j-i)+v•(k-i)=z-i := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨0,0,by decide,by decide,by decide,by decide,by simp⟩
    · exact ⟨1,0,by decide,by decide,by decide,by decide,by simp⟩
    · exact ⟨0,1,by decide,by decide,by decide,by decide,by simp⟩
  obtain ⟨a,b,al,ar,bl,br,one⟩:=repr x hx
  obtain ⟨c,d,cl,cr,dl,dr,two⟩:=repr y hy
  refine (mem_box ..).mpr ⟨a-c,b-d,by omega,by omega,by omega,by omega,?_⟩
  calc
    _ = (a•(j-i)+b•(k-i))-(c•(j-i)+d•(k-i)) := by rw [sub_zsmul,sub_zsmul]; abel
    _ = x-y := by rw [one,two];abel
theorem template_box (i j k:G) (R:Finset G) (z:G) :
    template (anchorType {i,j,k} R z)⊆box (j-i) (k-i) 1 := by
  let H:Finset G:={i,j,k}
  by_cases t:z∈H ∧ 2≤(H∩R).card
  · change template (anchorType H R z)⊆_
    rw [show anchorType H R z=some (H∩R) from if_pos t]
    intro x hx
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hx
    have ne:(H∩R).Nonempty:=card_pos.mp (by omega)
    exact named_difference i j k (mem_inter.mp hv).1 (mem_inter.mp (pivot_mem ne)).1
  · change template (anchorType H R z)⊆_
    rw [show anchorType H R z=none from if_neg t]
    exact singleton_subset_iff.mpr (box_zero ..)
end ToroidalFourLarge
namespace ToroidalFourLarge
open Finset ToroidalDominoProduct
open scoped Classical
variable {G J T C K:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C] [Fintype K] [DecidableEq K]
noncomputable def footprint (S:K→Finset G) (pass:K→G→Prop) (x:G) : Finset G :=
  (univ.filter (fun k=> pass k x)).biUnion (fun k=>(S k).map (Equiv.addLeft x).toEmbedding)
theorem mem_footprint {S:K→Finset G} {pass:K→G→Prop} {x z:G} :
    z∈footprint S pass x ↔ ∃k,pass k x ∧ ∃u∈S k,x+u=z := by
  constructor
  · intro hz;obtain ⟨k,hk,hit⟩:=mem_biUnion.mp hz
    obtain ⟨u,hu,eq⟩:=mem_map.mp hit
    exact ⟨k,(mem_filter.mp hk).2,u,hu,eq⟩
  · rintro ⟨k,hk,u,hu,eq⟩
    exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,mem_map.mpr ⟨u,hu,eq⟩⟩
theorem disjoint_footprints (S:K→Finset G) (pass:K→G→Prop)
    (distinct:∀k l x y u v,pass k x→pass l y→u∈S k→v∈S l→x+u=y+v→k=l ∧ x=y)
    (x y:G) (diff:x≠y) : Disjoint (footprint S pass x) (footprint S pass y) := by
  apply disjoint_left.mpr
  intro z zx zy
  obtain ⟨k,hk,u,hu,one⟩:=mem_footprint.mp zx
  obtain ⟨l,hl,v,hv,two⟩:=mem_footprint.mp zy
  exact diff (distinct _ _ _ _ _ _ hk hl hu hv (one.trans two.symm)).2
theorem physical_data (a b:G) (m:ℕ) (S P:K→Finset G) (packed:∀k,Packed (S k) (P k))
    (zero:∀k,0∈S k) (classifier:T→K) (clear:Finset C) (f:G→PaletteLabel G J T C) :
    let tags (k:K):=univ.filter (fun u=> classifier u=k)
    let pass (k:K) (x:G):=paletteTest a b m S P tags clear k x f
    (∀x y:G,x≠y→Disjoint (footprint S pass x) (footprint S pass y)) ∧
    (∀k l x,pass k x→pass l x→k=l) ∧
    ∀x z,z∈footprint S pass x→(f z).2.2.2∈clear := by
  dsimp only
  let R (z:G):=shiftBox a b z (m+1)
  let pass (k:K) (x:G):=SlotPass R (S k) (P k) (univ.filter (fun u=> classifier u=k)) clear f x
  have sep (k l:K) (x y u v:G) (one:pass k x) (two:pass l y) (hu:u∈S k) (hv:v∈S l) (eq:x+u=y+v) :
      k=l ∧ x=y := slot_overlap R S P packed classifier clear f one two hu hv eq
  refine ⟨disjoint_footprints S pass sep,fun k l x one two=>(sep k l x x 0 0 one two (zero k) (zero l) rfl).1,?_⟩
  intro x z hz
  obtain ⟨k,hit,u,hu,rfl⟩:=mem_footprint.mp hz
  obtain ⟨_,_,_,_,all⟩:=hit
  exact all u hu
theorem row_footprint (H R:Finset G) (S:K→Finset G) (kind:G→K) (pass:K→G→Prop)
    (shapes:∀z∈anchorSet H R,S (kind z)=template (anchorType H R z)) (t:G)
    (good:∀z∈anchorSet H R,pass (kind z) (z+t)) :
    ∀x∈R,∃z∈anchorSet H R,x+t∈footprint S pass (z+t) := by
  intro x hx
  obtain ⟨z,hz,h⟩:=physical_cover H R hx
  exact ⟨z,hz,mem_footprint.mpr ⟨kind z,good z hz,x-z,(shapes z hz).symm ▸ h,by abel⟩⟩
end ToroidalFourLarge
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset Filter
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
noncomputable def box (g : Fin dim → G) (m : ℕ) : Finset G :=
  (Fintype.piFinset (fun _ : Fin dim => Icc (-(m : ℤ)) (m : ℤ))).image
    (fun v => ∑ i, v i • g i)
theorem mem_box (g : Fin dim → G) (x : G) (m : ℕ) : x ∈ box g m ↔
    ∃ v : Fin dim → ℤ, (∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ m) ∧ (∑ i, v i • g i) = x := by
  simp only [box, mem_image, Fintype.mem_piFinset, mem_Icc]
theorem box_zero (g : Fin dim → G) (m : ℕ) : 0 ∈ box g m := by
  apply (mem_box ..).mpr
  exact ⟨fun _ => 0, fun _ => ⟨by change -(m:ℤ) ≤ 0; omega, by change (0:ℤ) ≤ m; omega⟩, by simp⟩
theorem box_size (g : Fin dim → G) (m : ℕ) : (box g m).card ≤ (2*m+1)^dim := by
  unfold box
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  have side : ((m : ℤ)+1 + (m : ℤ)).toNat = 2*m+1 := by omega
  simp [Int.card_Icc, side]
theorem box_add {g : Fin dim → G} {x y : G} {m k : ℕ}
    (hx : x ∈ box g m) (hy : y ∈ box g k) : x+y ∈ box g (m+k) := by
  obtain ⟨v,hv,rfl⟩ := (mem_box ..).mp hx
  obtain ⟨w,hw,rfl⟩ := (mem_box ..).mp hy
  refine (mem_box ..).mpr ⟨fun i => v i+w i, ?_, ?_⟩
  · intro i
    change -((m+k:ℕ):ℤ) ≤ v i+w i ∧ v i+w i ≤ (m+k:ℕ)
    have h := hv i
    have h' := hw i
    exact ⟨by omega, by omega⟩
  · simp only [add_zsmul, sum_add_distrib]
theorem box_neg {g : Fin dim → G} {x : G} {m : ℕ}
    (hx : x ∈ box g m) : -x ∈ box g m := by
  obtain ⟨v,hv,rfl⟩ := (mem_box ..).mp hx
  refine (mem_box ..).mpr ⟨fun i => -v i, ?_, ?_⟩
  · intro i
    change -(m:ℤ) ≤ -v i ∧ -v i ≤ m
    have h := hv i
    exact ⟨by omega, by omega⟩
  · simp
theorem box_patch {g : Fin dim → G} {u : G} (hu : u ∈ box g 1) (m : ℕ) :
    (∀z∈box g m, z-u ∈ box g (m+1)) ∧
    (∀z∈box g (m+1), z+u ∈ box g (m+2)) :=
  ⟨fun _ hz => by simpa only [sub_eq_add_neg] using box_add hz (box_neg hu),
    fun _ hz => box_add (m:=m+1) (k:=1) hz hu⟩
def generators (c : Fin (dim+1) → G) (i : Fin dim) : G := c i.succ-c 0
private def coordinate (s : Fin (dim+1)) (i : Fin dim) : ℤ := if i.succ = s then 1 else 0
omit [DecidableEq G] in
private theorem reconstruct (c : Fin (dim+1) → G) (s : Fin (dim+1)) :
    (∑ i, coordinate s i • generators c i) = c s-c 0 := by
  refine Fin.cases ?_ (fun j => ?_) s
  · simp [coordinate]
  · simp [coordinate, ite_smul, generators]
theorem named_difference (c : Fin (dim+1) → G) (s t : Fin (dim+1)) :
    c s-c t ∈ box (generators c) 1 := by
  refine (mem_box ..).mpr ⟨fun i => coordinate s i-coordinate t i, ?_, ?_⟩
  · intro i
    simp only [coordinate]
    split_ifs <;> norm_num
  · calc
      _ = ∑ i, (coordinate s i • generators c i - coordinate t i • generators c i) := by
        apply sum_congr rfl
        intro i _
        rw [sub_zsmul] <;> abel
      _ = _ := by rw [sum_sub_distrib, reconstruct, reconstruct]; abel
def named (c : Fin (dim+1) → G) : Finset G := univ.image c
theorem point_difference (c : Fin (dim+1) → G) {x y : G} (hx : x ∈ named c) (hy : y ∈ named c) :
    x-y ∈ box (generators c) 1 := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  exact named_difference c s t
theorem offsets (c : Fin (dim+1) → G) (S : Finset G) (sub : S ⊆ named c) {pivot : G}
    (hp : pivot ∈ S) : S.map (Equiv.subRight pivot).toEmbedding ⊆ box (generators c) 1 := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  exact point_difference c (sub hz) (sub hp)
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Filter
theorem radius (q : ℝ) (qp : 0 < q) (small : q < 1) :
    ∃ M : ℕ, ∀ v : ℕ → ℝ, 1 ≤ v 0 → (∀ j : ℕ, v j ≤ (2*(j:ℝ)+1)^dim) →
      ∃ i : ℕ, 2*i+1 ≤ M ∧ q*v (2*i+2) ≤ v (2*i) := by
  let t := 1/q
  have tp : 1 < t := (lt_div_iff₀ qp).mpr (by simpa using small)
  have pos : 0 < t := zero_lt_one.trans tp
  have lim := tendsto_pow_const_div_const_pow_of_one_lt dim tp
  obtain ⟨K,large⟩ := eventually_atTop.1 ((tendsto_order.mp lim).2 (1/(5:ℝ)^dim) (by positivity))
  let k := K+1
  have bound := (div_lt_div_iff₀ (pow_pos pos k) (show (0:ℝ)<5^dim by positivity)).mp (large k (by dsimp [k]; omega))
  refine ⟨2*k,?_⟩
  intro v initial growth
  by_contra! bad
  have lb (i : ℕ) (h : i ≤ k) : t^i ≤ v (2*i) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      have step := bad i (by omega)
      have increase : t*v (2*i) ≤ v (2*i+2) := by
        dsimp [t];rw [one_div,←div_eq_inv_mul];exact (div_le_iff₀ qp).mpr (by linarith only [step])
      rw [pow_succ, mul_comm (t^i) t, show 2*(i+1)=2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le).trans increase
  have one : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by dsimp [k];omega)
  have base : (2:ℝ)*(2*(k:ℝ))+1 ≤ 5*k := by linarith
  have cap := pow_le_pow_left₀ (by positivity) base dim
  have ub := growth (2*k)
  push_cast at ub
  rw [mul_pow] at cap
  linarith only [lb k le_rfl,cap,ub,bound]
theorem uniform_radius (q : ℝ) (qp : 0 < q) (qs : q < 1) :
    ∃ M : ℕ, ∀ {G : Type} [AddCommGroup G] [DecidableEq G] (g : Fin dim → G),
      ∃ i : ℕ, 2*i+1 ≤ M ∧ q*(box g (2*i+2)).card ≤ (box g (2*i)).card := by
  obtain ⟨M,choose⟩ := radius q qp qs
  refine ⟨M,fun {G} _ _ g => choose (fun i => (box g i).card) ?_ ?_⟩
  · exact_mod_cast Finset.card_pos.mpr ⟨0,box_zero g 0⟩
  · intro j
    exact_mod_cast box_size g j
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset
open ToroidalFourLarge (StrictMinimum firstIn distinct_lower common_minimum core_lower)
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
noncomputable def shiftBox (g : Fin dim → G) (x : G) (m : ℕ) := (box g m).map (Equiv.addRight x).toEmbedding
set_option maxHeartbeats 900000 in
theorem owner_probability (g : Fin dim → G) (x : G) (S:Finset G) (offsets:S⊆box g 1) (m:ℕ)
    (e:ℝ) (small:e ≤ 1) (ratio:(1-e)*(box g (m+2)).card ≤ (box g m).card)
    (J:Type*) [Fintype J] [LinearOrder J] [Nonempty J]
    (alphabet:(((box g (m+2)).card * ((box g (m+2)).card - 1) : ℕ) : ℝ) ≤ e*Fintype.card J) :
    (1-e)^2*Fintype.card (G→J) ≤
      ((univ:Finset (G→J)).filter (fun f=>∃v:G,∀u∈S,StrictMinimum J (shiftBox g (x+u) (m+1)) f v)).card := by
  classical
  let B:=shiftBox g x (m+2)
  let C:=shiftBox g x m
  let H (u:S):=shiftBox g (x+u.1) (m+1)
  have lower (u:S): C⊆H u := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    apply mem_map.mpr
    refine ⟨v-u.1,(box_patch (offsets u.2) m).1 _ hv,?_⟩
    change v-u.1+(x+u.1)=v+x; abel
  have upper (u:S): H u⊆B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    refine mem_map.mpr ⟨v+u.1,(box_patch (offsets u.2) m).2 _ hv,?_⟩
    change v+u.1+x=v+(x+u.1);abel
  have sub : C⊆B := by
    intro z hz
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hz
    have bound := box_add (m:=m) (k:=2) hv (box_zero g 2)
    exact mem_map.mpr ⟨v,by simpa only [add_zero] using bound,rfl⟩
  have non : B.Nonempty := ⟨0+x,mem_map.mpr ⟨0,box_zero ..,rfl⟩⟩
  have ties:=distinct_lower J B e (by simpa only [B,shiftBox,card_map] using alphabet)
  apply le_trans (core_lower J B C non sub e small (by simpa only [B,C,shiftBox,card_map] using ratio) ties)
  exact_mod_cast (card_le_card (show firstIn J B C ⊆ univ.filter (fun f=>∃v:G,∀u∈S,StrictMinimum J (shiftBox g (x+u) (m+1)) f v) from by
    intro f hf
    obtain ⟨v,_,win⟩:=common_minimum J B C H lower upper hf
    exact mem_filter.mpr ⟨mem_univ _,v,fun u hu=> win ⟨u,hu⟩⟩))
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset ToroidalGapMoment ToroidalDominoProduct
open ToroidalFourLarge (SlotPass Common PaletteLabel paletteRate StrictMinimum slot_mean slot_local)
open scoped Classical
variable {G J T C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
private theorem bit_density {A : Type*} [Fintype A] (Q : A→Prop) :
    mean (fun x=> bit (Q x))=((univ.filter Q).card:ℝ)/Fintype.card A := by
  unfold mean;congr 1
  rw [card_filter,Nat.cast_sum]
  apply sum_congr rfl;intro f _;by_cases h:Q f <;> simp [bit,h]
theorem slot_lower (g : Fin dim → G) (x : G) (S P:Finset G) (tags:Finset T) (clear:Finset C)
    (non:S.Nonempty) (offsets:S⊆box g 1) (m:ℕ) (e:ℝ) (small:e ≤ 1)
    (ratio:(1-e)*(box g (m+2)).card ≤ (box g m).card)
    (alphabet:(((box g (m+2)).card*((box g (m+2)).card-1):ℕ):ℝ) ≤ e*Fintype.card J) :
    (1-e)^2*paletteRate S P tags clear ≤ mean (fun f:G→PaletteLabel G J T C=>
      bit (SlotPass (fun z=> shiftBox g z (m+1)) S P tags clear f x)) := by
  rw [slot_mean _ S P tags clear x non]
  apply mul_le_mul_of_nonneg_right _ (by unfold paletteRate;positivity)
  rw [bit_density]
  apply (le_div_iff₀ (show 0<(Fintype.card (G→J):ℝ) by exact_mod_cast Fintype.card_pos)).mpr
  apply (owner_probability g x S offsets m e small ratio J alphabet).trans
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro p hp
  simp only [mem_filter,mem_univ,true_and] at hp ⊢
  exact hp
theorem slot_box_local (g : Fin dim → G) (x : G) (S P:Finset G) (tags:Finset T) (clear:Finset C) (m:ℕ)
    (non:S.Nonempty) (offsets:S⊆box g 1) :
    Local (shiftBox g x (m+2)) (fun f:G→PaletteLabel G J T C=>
      bit (SlotPass (fun z=> shiftBox g z (m+1)) S P tags clear f x)) := by
  have window (u:G) (hu:u∈S) : shiftBox g (x+u) (m+1)⊆shiftBox g x (m+2) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
    refine mem_map.mpr ⟨z+u,(box_patch (offsets hu) m).2 _ hz,?_⟩
    change z+u+x=z+(x+u);abel
  apply slot_local _ S P tags clear x _ non window
  intro u hu
  apply window u hu
  exact mem_map.mpr ⟨0,box_zero ..,by change 0+(x+u)=x+u;simp⟩
private theorem shiftBox_add (g : Fin dim → G) (z h w:G) (m:ℕ) :
    w+h∈shiftBox g (z+h) m ↔ w∈shiftBox g z m := by
  constructor
  · intro hw
    obtain ⟨k,hk,eq⟩:=mem_map.mp hw
    change k+(z+h)=w+h at eq
    exact mem_map.mpr ⟨k,hk,add_right_cancel (by simpa only [add_assoc] using eq : (k+z)+h=w+h)⟩
  · intro hw
    obtain ⟨k,hk,eq⟩:=mem_map.mp hw
    change k+z=w at eq
    exact mem_map.mpr ⟨k,hk,by change k+(z+h)=w+h;rw [←add_assoc,eq]⟩
private theorem min_translate (g : Fin dim → G) (z h o:G) (m:ℕ) (p:G→J) :
    StrictMinimum J (shiftBox g (z+h) m) p (o+h) ↔
      StrictMinimum J (shiftBox g z m) (fun i=> p (i+h)) o := by
  constructor
  · rintro ⟨whereAt,low⟩
    refine ⟨(shiftBox_add ..).mp whereAt,?_⟩
    intro v hv vo
    exact low (v+h) ((shiftBox_add ..).mpr hv) (fun eq=> vo (add_right_cancel eq))
  · rintro ⟨whereAt,low⟩
    refine ⟨(shiftBox_add ..).mpr whereAt,?_⟩
    intro w hw wo
    obtain ⟨v,rfl⟩ := (Equiv.addRight h).surjective w
    exact low v ((shiftBox_add ..).mp hw) (fun eq=> wo (congrArg (fun y=> y+h) eq))
private theorem common_translate (g : Fin dim → G) (x : G) (m:ℕ) (S:Finset G) (p:G→J) :
    (∃o,Common (fun z=> shiftBox g z m) S p x o) ↔
    (∃o,Common (fun z=> shiftBox g z m) S (fun i=> p (i+x)) 0 o) := by
  constructor
  · rintro ⟨w,ow⟩
    obtain ⟨v,rfl⟩:=(Equiv.addRight x).surjective w
    refine ⟨v,?_⟩;intro u hu
    have h := ow u hu
    change StrictMinimum J (shiftBox g (x+u) m) p (v+x) at h
    rw [add_comm x u] at h
    simpa only [zero_add] using (min_translate g u x v m p).mp h
  · rintro ⟨v,ow⟩
    refine ⟨v+x,?_⟩;intro u hu
    have h:= (min_translate g u x v m p).mpr (by simpa only [zero_add] using ow u hu)
    simpa only [add_comm u x] using h
theorem slot_stationary (g : Fin dim → G) (x : G) (m:ℕ) (S P:Finset G) (tags:Finset T) (clear:Finset C)
    (non:S.Nonempty) :
    mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox g z m) S P tags clear f x))=
    mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox g z m) S P tags clear f 0)) := by
  rw [slot_mean _ S P tags clear x non,slot_mean _ S P tags clear 0 non]
  congr 1
  let F (f:G→J) := bit (∃o,Common (fun z=> shiftBox g z m) S f 0 o)
  let shift : (G→J)≃(G→J) :=
    {toFun:=fun p i=> p (i+x),invFun:=fun p i=> p (i-x),
     left_inv:=fun p=> by funext i;simp,right_inv:=fun p=> by funext i;simp}
  calc
    _ = mean (fun p=> F (shift p)) := by
      apply congrArg mean;funext p;exact congrArg bit (propext (common_translate g x m S p))
    _ = _ := equiv_mean shift F
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset ToroidalGapMoment ToroidalDominoProduct
open ToroidalFourLarge (PaletteLabel SlotPass)
open scoped Classical
variable {G J T C : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
noncomputable def slotWeight (g : Fin dim → G) (m:ℕ) (S P:Finset G) (tags:Finset T) (clear:Finset C) : ℝ :=
  mean (fun f:G→PaletteLabel G J T C=> bit (SlotPass (fun z=> shiftBox g z (m+1)) S P tags clear f 0))
private theorem bit_all {I : Type*} [DecidableEq I] (U:Finset I) (Q:I→Prop) :
    bit (∀i∈U,Q i)=∏i∈U,bit (Q i) := by
  have step (A B:Prop) : bit (A∧B)=bit A*bit B := by
    by_cases ha:A <;> by_cases hb:B <;> simp [bit,ha,hb]
  induction U using Finset.induction_on with
  | empty => simp [bit]
  | insert i U ni ih => simp only [forall_mem_insert,step,prod_insert ni,ih]
theorem row_probability (g : Fin dim → G) (t:G) (m:ℕ) (U:Finset G) (S P:G→Finset G) (tags:G→Finset T)
    (clear:Finset C) (non:∀i∈U,(S i).Nonempty) (offsets:∀i∈U,S i⊆box g 1)
    (apart:∀i∈U,∀j∈U,i≠j→Disjoint (shiftBox g (i+t) (m+2)) (shiftBox g (j+t) (m+2))) :
    mean (fun f:G→PaletteLabel G J T C=> bit (∀i∈U,
      SlotPass (fun z=> shiftBox g z (m+1)) (S i) (P i) (tags i) clear f (i+t)))=
    ∏i∈U,slotWeight (J:=J) g m (S i) (P i) (tags i) clear := by
  let F (i:G) (f:G→PaletteLabel G J T C) :=
    bit (SlotPass (fun z=> shiftBox g z (m+1)) (S i) (P i) (tags i) clear f (i+t))
  simp_rw [bit_all]
  exact (product U (fun i=> shiftBox g (i+t) (m+2)) F
    (fun i hi=> slot_box_local g (i+t) (S i) (P i) (tags i) clear m (non i hi) (offsets i hi)) apart).trans
    (prod_congr rfl (fun i hi=> slot_stationary g (i+t) (m+1) (S i) (P i) (tags i) clear (non i hi)))
def priorityBound (dim den m : ℕ) := den*((2*(m+2)+1)^dim)^2+1
abbrev Priority (dim den m : ℕ) := Fin (priorityBound dim den m)
instance priorityNonempty (den m : ℕ) : Nonempty (Priority dim den m) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩
theorem priority_room (g : Fin dim → G) (den m : ℕ) (positive : 0 < den) :
    (((box g (m+2)).card*((box g (m+2)).card-1):ℕ):ℝ) ≤
      (1/(den:ℝ))*Fintype.card (Priority dim den m) := by
  let count := (box g (m+2)).card
  let top := (2*(m+2)+1)^dim
  have small : count ≤ top := box_size g (m+2)
  have pairs : count*(count-1) ≤ top^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul small ((Nat.sub_le count 1).trans small)
  have denPos : 0 < (den : ℝ) := by exact_mod_cast positive
  rw [Fintype.card_fin, one_div, ←div_eq_inv_mul]
  apply (le_div_iff₀ denPos).mpr
  change ((count*(count-1):ℕ):ℝ)*den ≤ ((den*top^2+1:ℕ):ℝ)
  exact_mod_cast (show count*(count-1)*den ≤ den*top^2+1 by
    rw [mul_comm den]
    exact (Nat.mul_le_mul_right den pairs).trans (Nat.le_succ _))
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset ToroidalGapMoment ToroidalDominoProduct
open ToroidalFourLarge (PaletteLabel SlotPass reserveTest short_lists reserve_probability rowOptions)
open scoped Classical
variable {G J T C K : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
def paletteTest (gens:Fin dim→G) (m:ℕ) (S P:K→Finset G) (tags:K→Finset T) (clear:Finset C)
    (k:K) (x:G) (f:G→PaletteLabel G J T C) :=
  SlotPass (fun z=> shiftBox gens z (m+1)) (S k) (P k) (tags k) clear f x
private theorem failure_union {V:Type*} [Fintype V] (A B:V→Prop) :
    mean (fun f=> bit (A f ∨ B f)) ≤ mean (fun f=> bit (A f))+mean (fun f=> bit (B f)) := by
  have h := mean_mono (f:=fun f=> bit (A f ∨ B f)) (g:=fun f=> bit (A f)+bit (B f))
    (fun f=> by by_cases a:A f <;> by_cases b:B f <;> simp [bit,a,b])
  unfold mean at h ⊢;rwa [sum_add_distrib,add_div] at h
theorem palette_row_failure {I : Type*} [DecidableEq I] (good medium:Finset I)
    (raw B:I→Finset G) (kind:I→G→K) (H:Finset G) (gens:Fin dim→G) (m:ℕ)
    (S P:K→Finset G) (tags:K→Finset T) (clear reserved:Finset C)
    (non:∀k,(S k).Nonempty) (offsets:∀k,S k⊆box gens 1)
    (L e:ℝ) (lp:0 < L) (ep:0 ≤ e) (top:e ≤ 2*L)
    (size:∀i∈good,((B i).card:ℝ)*(box gens (m+2)).card ≤ L)
    (rsize:∀i∈medium,((raw i).card:ℝ) ≤ L)
    (apart:∀i∈good,∀s:G,∀z∈B i,∀w∈B i,z≠w→Disjoint
      (shiftBox gens (z+s) (m+2)) (shiftBox gens (w+s) (m+2))) :
    let pass:=paletteTest (J:=J) gens m S P tags clear
    let rate k:=slotWeight (J:=J) gens m (S k) (P k) (tags k) clear
    let delta:ℝ:=(reserved.card:ℝ)/Fintype.card C
    mean (fun f:G→PaletteLabel G J T C=> bit ((∃i∈good,
      ((rowOptions (raw i) H (B i) (kind i) pass f).card:ℝ)+e*Fintype.card G ≤
      ((ToroidalReserveCounts.allowed (raw i) H).card:ℝ)*(∏z∈B i,rate (kind i z))) ∨
      (∃i∈medium,((rowOptions (raw i) H (raw i) (fun _=>()) (reserveTest reserved) f).card:ℝ)+e*Fintype.card G ≤
      ((ToroidalReserveCounts.allowed (raw i) H).card:ℝ)*delta^(raw i).card))) ≤
    ((good.card:ℝ)+medium.card)*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*L^2)) := by
  intro pass rate delta
  let K0:=({0}:Finset G)
  have loc (k:K) (x:G) : Local ((box gens (m+2)).map (Equiv.addRight x).toEmbedding)
      (fun f=> bit (pass k x f)) := slot_box_local gens x (S k) (P k) (tags k) clear m (non k) (offsets k)
  have st (k:K) (x:G) : mean (fun f=> bit (pass k x f))=rate k :=
    slot_stationary gens x (m+1) (S k) (P k) (tags k) clear (non k)
  have ord:=short_lists good raw B H (box gens (m+2)) kind pass rate L e lp ep top size loc st apart
  have single (x:G) : K0.map (Equiv.addRight x).toEmbedding={x} := by
    rw [show K0=({0}:Finset G) from rfl,map_singleton]
    congr 1;change 0+x=x;simp
  let rp:=reserveTest (G:=G) (J:=J) (T:=T) reserved
  have rl (k:Unit) (x:G) : Local (K0.map (Equiv.addRight x).toEmbedding) (fun f=> bit (rp k x f)) := by
    intro f g eq
    have h:=eq x (by rw [single];exact mem_singleton_self _)
    change bit ((f x).2.2.2∈reserved)=bit ((g x).2.2.2∈reserved)
    rw [h]
  have rs (k:Unit) (x:G) : mean (fun f=> bit (rp k x f))=delta := by
    simpa [rp,reserveTest,delta] using reserve_probability (G:=G) (J:=J) (T:=T) reserved ({x}:Finset G)
  have sep (i:I) (_:i∈medium) (s z:G) (_:z∈raw i) (w:G) (_:w∈raw i) (ne:z≠w) :
      Disjoint (K0.map (Equiv.addRight (z+s)).toEmbedding) (K0.map (Equiv.addRight (w+s)).toEmbedding) := by
    rw [single,single];apply disjoint_left.mpr
    intro u h1 h2;exact ne (add_right_cancel ((mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)))
  have res:=short_lists medium raw raw H K0 (fun _ _=>()) rp (fun _=> delta) L e lp ep top
    (fun i hi=> by simpa [K0] using rsize i hi) rl rs sep
  simp only [prod_const] at res
  rw [add_mul]
  exact (failure_union _ _).trans (add_le_add ord res)
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset ToroidalGapMoment ToroidalDominoProduct
open ToroidalFourLarge (PaletteLabel rowOptions reserveTest)
open scoped Classical
noncomputable def freeFraction : ℝ := 1-1/(17179869184)
theorem allowed_fraction {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (A H:Finset G) (size:A.card ≤ 64) (holes:10^18*H.card ≤ Fintype.card G) :
    freeFraction*Fintype.card G ≤ (ToroidalReserveCounts.allowed A H).card := by
  have upper : 17179869184*(A.card*H.card) ≤ Fintype.card G := calc
    _ = (17179869184*A.card)*H.card := by ring
    _ ≤ (17179869184*64)*H.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ size)
    _ ≤ 10^18*H.card := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := holes
  have u : (17179869184)*((A.card:ℝ)*H.card) ≤ Fintype.card G := by exact_mod_cast upper
  have avail : (Fintype.card G:ℝ) ≤ (ToroidalReserveCounts.allowed A H).card+(A.card:ℝ)*H.card := by
    exact_mod_cast ToroidalReserveCounts.available A H
  dsimp [freeFraction];linarith only [avail,u]
theorem palette_tail_eventually (L e:ℝ) (lp:0 < L) (ep:0 < e) :
    ∃N:ℕ,∀n ≥ N,2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*L^2)) ≤ 1/4 := by
  obtain ⟨N,rate⟩:=ToroidalTwoLarge.rate_eventually (64*e/L) (by positivity)
  refine ⟨N,fun n hn=>?_⟩
  have eq : -(n:ℝ)*(64*e/L)^2/(4*64^2)= -(n:ℝ)*e^2/(4*L^2) := by
    field_simp <;> ring
  simpa only [eq] using rate n hn
variable {G J T C K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C]
theorem choose_palette (good medium:Finset G) (incl:good⊆medium) (raw B:G→Finset G)
    (kind:G→G→K) (H:Finset G) (gens:Fin dim→G) (m:ℕ) (S P:K→Finset G) (tags:K→Finset T)
    (clear reserved:Finset C) (non:∀k,(S k).Nonempty) (offsets:∀k,S k⊆box gens 1)
    (L e:ℝ) (lp:0 < L) (ep:0 ≤ e) (top:e ≤ 2*L)
    (size:∀i∈good,((B i).card:ℝ)*(box gens (m+2)).card ≤ L)
    (rsize:∀i∈medium,((raw i).card:ℝ) ≤ L) (cap:∀i∈medium,(raw i).card ≤ 64)
    (holes:10^18*H.card ≤ Fintype.card G)
    (apart:∀i∈good,∀s:G,∀z∈B i,∀w∈B i,z≠w→Disjoint
      (shiftBox gens (z+s) (m+2)) (shiftBox gens (w+s) (m+2)))
    (tail:2*(Fintype.card G:ℝ)*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*L^2)) ≤ 1/4)
    (hot:(G→PaletteLabel G J T C)→Finset G) (budget:ℝ)
    (average:4*mean (fun f=>((hot f).card:ℝ)) ≤ budget) :
    let pass:=paletteTest (J:=J) gens m S P tags clear
    let rate k:=slotWeight (J:=J) gens m (S k) (P k) (tags k) clear
    let delta:ℝ:=(reserved.card:ℝ)/Fintype.card C
    ∃f:G→PaletteLabel G J T C, ((hot f).card:ℝ) ≤ budget ∧
      (∀i∈good,freeFraction*Fintype.card G*(∏z∈B i,rate (kind i z))-e*Fintype.card G <
        (rowOptions (raw i) H (B i) (kind i) pass f).card) ∧
      (∀i∈medium,freeFraction*Fintype.card G*delta^(raw i).card-e*Fintype.card G <
        (rowOptions (raw i) H (raw i) (fun _=>()) (reserveTest reserved) f).card) := by
  intro pass rate delta
  let O i f:=rowOptions (raw i) H (B i) (kind i) pass f
  let U i (f:G→PaletteLabel G J T C):=rowOptions (raw i) H (raw i) (fun _=>()) (reserveTest reserved) f
  let count i:ℝ:=(ToroidalReserveCounts.allowed (raw i) H).card
  let F (f:G→PaletteLabel G J T C):= (∃i∈good, ((O i f).card:ℝ)+e*Fintype.card G ≤
    count i*(∏z∈B i,rate (kind i z))) ∨ (∃i∈medium,((U i f).card:ℝ)+e*Fintype.card G ≤ count i*delta^(raw i).card)
  have dev:=palette_row_failure (J:=J) good medium raw B kind H gens m S P tags clear reserved non offsets L e lp ep top size rsize apart
  have many : (good.card:ℝ)+medium.card ≤ 2*Fintype.card G := by
    have g: (good.card:ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ good
    have v: (medium.card:ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ medium
    linarith
  have few : mean (fun f=> bit (F f)) ≤ 1/4 :=
    dev.trans ((mul_le_mul_of_nonneg_right many (Real.exp_pos _).le).trans tail)
  obtain ⟨f,ok,limit⟩:=ToroidalReserveCounts.both_good F (fun f=>(hot f).card) budget few average
  have low (k:K) : 0 ≤ rate k := by
    dsimp only [rate,slotWeight,mean]
    refine div_nonneg (sum_nonneg (fun f _=>?_)) (Nat.cast_nonneg _)
    unfold bit;split <;> norm_num
  refine ⟨f,limit,?_,?_⟩
  · intro i hi
    have h : ¬ ((O i f).card:ℝ)+e*Fintype.card G ≤ count i*(∏z∈B i,rate (kind i z)) :=
      fun bad=> ok (Or.inl ⟨i,hi,bad⟩)
    exact sub_lt_iff_lt_add.mpr ((mul_le_mul_of_nonneg_right
      (allowed_fraction (raw i) H (cap i (incl hi)) holes) (prod_nonneg (fun z _=> low (kind i z)))).trans_lt (lt_of_not_ge h))
  · intro i hi
    have h : ¬ ((U i f).card:ℝ)+e*Fintype.card G ≤ count i*delta^(raw i).card :=
      fun bad=> ok (Or.inr ⟨i,hi,bad⟩)
    have dp:0 ≤ delta := by dsimp only [delta];positivity
    exact sub_lt_iff_lt_add.mpr ((mul_le_mul_of_nonneg_right
      (allowed_fraction (raw i) H (cap i hi) holes) (pow_nonneg dp _)).trans_lt (lt_of_not_ge h))
end ToroidalFiniteWindow
namespace ToroidalFiniteWindow
variable {dim : ℕ}
open Finset ToroidalDominoProduct
open ToroidalFourLarge (Packed SlotPass PaletteLabel footprint slot_overlap disjoint_footprints mem_footprint)
open scoped Classical
variable {G J T C K:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C] [Fintype K] [DecidableEq K]
theorem physical_data (gens:Fin dim→G) (m:ℕ) (S P:K→Finset G) (packed:∀k,Packed (S k) (P k))
    (zero:∀k,0∈S k) (classifier:T→K) (clear:Finset C) (f:G→PaletteLabel G J T C) :
    let tags (k:K):=univ.filter (fun u=> classifier u=k)
    let pass (k:K) (x:G):=paletteTest gens m S P tags clear k x f
    (∀x y:G,x≠y→Disjoint (footprint S pass x) (footprint S pass y)) ∧
    (∀k l x,pass k x→pass l x→k=l) ∧
    ∀x z,z∈footprint S pass x→(f z).2.2.2∈clear := by
  dsimp only
  let R (z:G):=shiftBox gens z (m+1)
  let pass (k:K) (x:G):=SlotPass R (S k) (P k) (univ.filter (fun u=> classifier u=k)) clear f x
  have sep (k l:K) (x y u v:G) (one:pass k x) (two:pass l y) (hu:u∈S k) (hv:v∈S l) (eq:x+u=y+v) :
      k=l ∧ x=y := slot_overlap R S P packed classifier clear f one two hu hv eq
  refine ⟨disjoint_footprints S pass sep,fun k l x one two=>(sep k l x x 0 0 one two (zero k) (zero l) rfl).1,?_⟩
  intro x z hz
  obtain ⟨k,hit,u,hu,rfl⟩:=mem_footprint.mp hz
  obtain ⟨_,_,_,_,all⟩:=hit
  exact all u hu
end ToroidalFiniteWindow
namespace ToroidalMixedExpansion
open Finset
open scoped Classical Pointwise
def population {n : ℕ} (S : Finset (Fin n × Fin n)) (c : Fin n) : ℕ :=
  (S.filter (fun z => z.2=c)).card
end ToroidalMixedExpansion
namespace ToroidalTailShuffle
open Finset
private abbrev translate {G : Type*} [AddGroup G] (A : Finset G) (x : G) :=
  A.map (Equiv.addRight x).toEmbedding
theorem reserve {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : ι → Finset G) (I : Finset ι) (budget : (∑j∈I,(A j).card^2) < Fintype.card G) :
    ∃a : ι→G, ∀i∈I,∀j∈I,i≠j → Disjoint (translate (A i) (a i)) (translate (A j) (a j)) := by
  classical
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl|non
    · exact ⟨fun _=>0,by simp⟩
    obtain ⟨i,hi,small⟩ := exists_min_image I (fun j=>(A j).card) non
    let J := I.erase i
    have within : J⊆I := erase_subset ..
    have saved : (∑j∈J,(A j).card^2)≤∑j∈I,(A j).card^2 :=
      sum_le_sum_of_subset_of_nonneg within (fun _ _ _=> Nat.zero_le _)
    obtain ⟨a,apart⟩ := ih J (erase_ssubset hi) (saved.trans_lt budget)
    let W := J.biUnion (fun j=> translate (A j) (a j))
    have size : W.card≤∑j∈J,(A j).card := by
      simpa only [translate,card_map] using (card_biUnion_le (s:=J) (t:=fun j=> translate (A j) (a j)))
    let D := (W ×ˢ A i).image (fun x=> x.1-x.2)
    have room : D.card < Fintype.card G := calc
      _ ≤ W.card*(A i).card := card_image_le.trans_eq (card_product ..)
      _ ≤ (∑j∈J,(A j).card)*(A i).card := Nat.mul_le_mul_right _ size
      _ = ∑j∈J,(A j).card*(A i).card := sum_mul ..
      _ ≤ ∑j∈J,(A j).card^2 := sum_le_sum (fun j hj=> by
        rw [pow_two];exact Nat.mul_le_mul_left _ (small j (within hj)))
      _ < _ := saved.trans_lt budget
    obtain ⟨u,_,free⟩ := exists_mem_notMem_of_card_lt_card (by simpa using room : D.card<(univ:Finset G).card)
    have sep (j : ι) (hj : j∈J) : Disjoint (translate (A i) u) (translate (A j) (a j)) := by
      apply disjoint_left.mpr
      intro z hz zj
      obtain ⟨x,hx,ex⟩ := mem_map.mp hz
      change x+u=z at ex
      have eq : z-x=u := by rw [←ex];abel
      exact free (mem_image.mpr ⟨(z,x),mem_product.mpr ⟨mem_biUnion.mpr ⟨j,hj,zj⟩,hx⟩,eq⟩)
    let b (j : ι) := if j=i then u else a j
    refine ⟨b,?_⟩
    intro x hx y hy ne
    by_cases xi : x=i
    · subst x
      simpa [b,ne.symm] using sep y (mem_erase.mpr ⟨ne.symm,hy⟩)
    by_cases yi : y=i
    · subst y
      simpa [b,xi] using (sep x (mem_erase.mpr ⟨xi,hx⟩)).symm
    simpa [b,xi,yi] using apart x (mem_erase.mpr ⟨xi,hx⟩) y (mem_erase.mpr ⟨yi,hy⟩) ne
end ToroidalTailShuffle
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
end ToroidalGapMoment
namespace ToroidalReserve
open Finset
theorem complete {I G : Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G]
    (rows : Finset I) (A D : I → Finset G) (R : ℕ)
    (small : ∀ i ∈ rows, (A i).card ≤ R)
    (enough : ∀ i ∈ rows, (rows.card-1)*R^2 < (D i).card) :
    ∃ h : I → G, (∀ i ∈ rows, h i ∈ D i) ∧
      ∀ i ∈ rows, ∀ j ∈ rows, i≠j → ∀ x ∈ A i, ∀ y ∈ A j, x+h i≠y+h j := by
  classical
  induction rows using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i rows fresh ih =>
    have len : (insert i rows).card = rows.card+1 := card_insert_of_notMem fresh
    obtain ⟨h, permitted, separate⟩ := ih
      (fun j hj => small j (mem_insert_of_mem hj))
      (fun j hj => lt_of_le_of_lt
        (Nat.mul_le_mul_right _ (show rows.card-1 ≤ (insert i rows).card-1 by omega))
        (enough j (mem_insert_of_mem hj)))
    let bad := rows.biUnion (fun j => ((A i) ×ˢ (A j)).image (fun z => z.2+h j-z.1))
    have bound : bad.card ≤ rows.card*R^2 := calc
      _ ≤ ∑ j∈rows, (((A i) ×ˢ (A j)).image (fun z => z.2+h j-z.1)).card := card_biUnion_le
      _ ≤ ∑ _j∈rows, R^2 := by
        apply sum_le_sum
        intro j hj
        apply card_image_le.trans
        rw [card_product,pow_two]
        exact Nat.mul_le_mul (small i (mem_insert_self ..)) (small j (mem_insert_of_mem hj))
      _ = _ := by simp
    have gap : rows.card*R^2 < (D i).card := by simpa only [len,Nat.add_sub_cancel] using enough i (mem_insert_self ..)
    obtain ⟨v, good, outside⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt gap)
    have apart {j : I} (hj : j∈rows) {x y : G} (hx : x∈A i) (hy : y∈A j) :
        x+v ≠ y+h j := by
      intro eq
      apply outside
      apply mem_biUnion.mpr
      refine ⟨j,hj,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩⟩
      change y+h j-x=v
      rw [←eq];abel
    let h' := Function.update h i v
    refine ⟨h',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|old
      · simpa [h'] using good
      · have ji : j ≠ i := fun e => fresh (e ▸ old)
        simpa [h',Function.update_of_ne ji] using permitted j old
    · intro j hj k hk ne x hx y hy
      rcases mem_insert.mp hj with rfl|jold
      · have kold := (mem_insert.mp hk).resolve_left ne.symm
        simpa [h',Function.update_of_ne ne.symm] using apart kold hx hy
      · have ji : j ≠ i := fun e => fresh (e ▸ jold)
        rcases mem_insert.mp hk with rfl|kold
        · simpa [h',Function.update_of_ne ji] using (apart jold hy hx).symm
        · have ki : k ≠ i := fun e => fresh (e ▸ kold)
          simpa [h',Function.update_of_ne ji,Function.update_of_ne ki] using separate j jold k kold ne x hx y hy
end ToroidalReserve
namespace ToroidalReserve
open Finset
theorem colorClass {I : Type*} [DecidableEq I] {k : ℕ} (kp : 0 < k)
    (rows : Finset I) (C : I → Finset (Fin k)) (D : ℕ) (width : D ≤ k)
    (regular : ∀ i ∈ rows, (C i).card = D) :
    ∃ c : Fin k, k*(rows.filter (fun i => c ∉ C i)).card ≤ rows.card*(k-D) := by
  classical
  let _ : NeZero k := ⟨kp.ne'⟩
  let missing (c : Fin k) := (rows.filter (fun i => c ∉ C i)).card
  have per (i : I) (hi : i∈rows) :
      (∑c : Fin k, if c ∉ C i then 1 else 0)=k-D := by
    calc
      _ = (univ.filter (fun c : Fin k => c ∉ C i)).card := by rw [card_filter]
      _ = ((C i)ᶜ).card := by congr 1;ext c;simp
      _ = _ := by rw [card_compl,regular i hi,Fintype.card_fin]
  have total : ∑c,missing c=rows.card*(k-D) := calc
    _ = ∑i∈rows,∑c : Fin k, if c ∉ C i then 1 else 0 := by
      simp only [missing,card_filter]
      rw [sum_comm]
    _ = _ := by rw [sum_congr rfl per];simp
  obtain ⟨c,_,least⟩ := exists_min_image (univ : Finset (Fin k)) missing univ_nonempty
  refine ⟨c,?_⟩
  have bound := sum_le_sum least
  simpa [total] using bound
theorem placeColored {I G : Type*} [DecidableEq I] [DecidableEq G] [AddCommGroup G]
    {k D R : ℕ} (kp : 0 < k) (width : D ≤ k)
    (rows : Finset I) (A O V : I → Finset G) (U : Finset G) (color : I → G → Fin k)
    (small : ∀ i∈rows, (A i).card ≤ R)
    (regular : ∀ i∈rows, (O i).card = D)
    (properRow : ∀ i∈rows, Set.InjOn (color i) (O i : Set G))
    (properOut : ∀ i∈rows, ∀ j∈rows, i≠j → ∀ a∈O i, ∀ b∈O j, color i a=color j b →
      ∀x∈A i, ∀y∈A j, x+a≠y+b)
    (ordinary : ∀ i∈rows, ∀ a∈O i, ∀ x∈A i, x+a∉U)
    (reserved : ∀ i∈rows, ∀ a∈V i, ∀ x∈A i, x+a∈U)
    (room : ∀ i∈rows, ∀ m : ℕ, k*m ≤ rows.card*(k-D) → m*R^2 < (V i).card) :
    ∃ h : I → G, (∀ i∈rows, h i ∈ O i ∨ h i ∈ V i) ∧
      ∀ i∈rows, ∀ j∈rows, i≠j → ∀ x∈A i, ∀ y∈A j, x+h i≠y+h j := by
  classical
  let C (i : I) := (O i).image (color i)
  obtain ⟨c,miss⟩ := colorClass kp rows C D width (fun i hi =>
    (card_image_of_injOn (properRow i hi)).trans (regular i hi))
  let left := rows.filter (fun i => c ∉ C i)
  have leftRow {i} (hi : i∈left) := (mem_filter.mp hi).1
  obtain ⟨b,avail,apart⟩ := complete left A V R
    (fun i hi => small i (leftRow hi))
    (fun i hi => (Nat.mul_le_mul_right _ (Nat.sub_le left.card 1)).trans_lt (room i (leftRow hi) left.card miss))
  have get {i} (hi : i∈rows) (old : i∉left) : ∃ a∈O i, color i a=c := by
    apply mem_image.mp
    by_contra no
    exact old (mem_filter.mpr ⟨hi,no⟩)
  let a (i : I) := if p : ∃ v∈O i, color i v=c then p.choose else 0
  have selected {i} (hi : i∈rows) (old : i∉left) : a i ∈ O i ∧ color i (a i)=c := by
    dsimp [a];rw [dif_pos (get hi old)];exact (get hi old).choose_spec
  let h (i : I) := if i∈left then b i else a i
  refine ⟨h,?_,?_⟩
  · intro i hi
    by_cases l : i∈left
    · exact Or.inr (by simpa [h,l] using avail i l)
    · exact Or.inl (by simpa [h,l] using (selected hi l).1)
  · intro i hi j hj ne x hx y hy
    by_cases li : i∈left <;> by_cases lj : j∈left
    · simpa [h,li,lj] using apart i li j lj ne x hx y hy
    · simp only [h,if_pos li,if_neg lj];intro eq
      exact ordinary j hj _ (selected hj lj).1 y hy (eq ▸ reserved i hi _ (avail i li) x hx)
    · simp only [h,if_neg li,if_pos lj];intro eq
      exact ordinary i hi _ (selected hi li).1 x hx (eq.symm ▸ reserved j hj _ (avail j lj) y hy)
    · obtain ⟨ai,ci⟩:=selected hi li
      obtain ⟨aj,cj⟩:=selected hj lj
      simpa [h,li,lj] using properOut i hi j hj ne _ ai _ aj (ci.trans cj.symm) x hx y hy
end ToroidalReserve
namespace ToroidalReservedRows
open Finset
theorem finish {n : ℕ} [NeZero n] (S H : Finset (Fin n × Fin n)) (mass : S.card=n)
    (hs : H⊆S) (v h0 : Fin n → Fin n)
    (privateRows : Set.InjOn (fun z : Fin n × Fin n=> z.1+v z.2) (H : Set _))
    (separated : ∀x∈H,∀y∈S\H, x.1+v x.2 ≠ y.1+v y.2)
    (distinct : Set.InjOn (fun z : Fin n × Fin n=> z.2+h0 (z.1+v z.2)) (S\H : Finset _)) :
    ∃ h : Fin n→Fin n, ∀ j, ∃! z : Fin n × Fin n, z∈S ∧ z.2+h (z.1+v z.2)=j := by
  classical
  let row (z : Fin n × Fin n) := z.1 + v z.2
  let out (z : Fin n × Fin n) := z.2 + h0 (row z)
  let K := S\H
  let used := K.image out
  let D := (univ : Finset (Fin n))\used
  have usedSize : used.card=K.card := card_image_of_injOn distinct
  have dc : D.card=H.card := by
    have kp := card_sdiff_add_card_eq_card hs
    have dp := card_sdiff_add_card_eq_card (subset_univ used)
    change K.card+H.card=S.card at kp
    change D.card+used.card=(univ : Finset (Fin n)).card at dp
    rw [usedSize,card_univ,Fintype.card_fin] at dp
    omega
  let e := Fintype.equivOfCardEq (α:=H) (β:=D) (by simpa using dc.symm)
  let h (y : Fin n) := if hy : ∃x : H,row x.val=y then
      (e hy.choose).val - hy.choose.val.2 else h0 y
  have heavy (x : H) : x.val.2+h (row x.val)=(e x).val := by
    have existsRow : ∃a:H,row a.val=row x.val := ⟨x,rfl⟩
    have eq : existsRow.choose=x := Subtype.ext (privateRows existsRow.choose.property x.property existsRow.choose_spec)
    simp only [h,dif_pos existsRow,eq]
    abel
  have light (z : Fin n × Fin n) (hz : z∈K) : z.2+h (row z)=out z := by
    have absent : ¬ ∃ a:H,row a.val=row z := fun ⟨a,eq⟩ => separated a.val a.property z hz eq
    simp only [h,dif_neg absent,out]
  have light_mem (z : Fin n × Fin n) (hz : z∈K) : z.2+h (row z)∈used := by
    rw [light z hz]
    exact mem_image_of_mem _ hz
  have heavy_not (x : H) : x.val.2+h (row x.val)∉used := by
    rw [heavy]
    exact (mem_sdiff.mp (e x).property).2
  let target (z : S) := z.val.2+h (row z.val)
  have inj : Function.Injective target := by
    intro x y eq
    change x.val.2+h (row x.val)=y.val.2+h (row y.val) at eq
    by_cases hx : x.val∈H <;> by_cases hy : y.val∈H
    · let a : H := ⟨x.val,hx⟩
      let b : H := ⟨y.val,hy⟩
      have same : (e a).val=(e b).val := (heavy a).symm.trans (eq.trans (heavy b))
      exact Subtype.ext (congrArg (fun z : H => z.val) (e.injective (Subtype.ext same)))
    · exact ((heavy_not ⟨x.val,hx⟩) (eq ▸ light_mem y.val (mem_sdiff.mpr ⟨y.property,hy⟩))).elim
    · exact ((heavy_not ⟨y.val,hy⟩) (eq.symm ▸ light_mem x.val (mem_sdiff.mpr ⟨x.property,hx⟩))).elim
    · have xx : x.val∈K := mem_sdiff.mpr ⟨x.property,hx⟩
      have yy : y.val∈K := mem_sdiff.mpr ⟨y.property,hy⟩
      rw [light x.val xx,light y.val yy] at eq
      exact Subtype.ext (distinct xx yy eq)
  have bij := (Fintype.bijective_iff_injective_and_card target).mpr ⟨inj,by simpa using mass⟩
  refine ⟨h,fun j=>?_⟩
  obtain ⟨x,hx⟩ := bij.surjective j
  exact ⟨x.val,⟨x.property,hx⟩,fun y hy=> congrArg Subtype.val (inj (a₁:=⟨y,hy.1⟩) (a₂:=x) (hy.2.trans hx.symm))⟩
end ToroidalReservedRows
namespace ToroidalReserve
open Finset
structure ColoredOptions {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A : G → Finset G) (medium H : Finset G) where
  k : ℕ
  D : ℕ
  R : ℕ
  positive : 0 < k
  width : D ≤ k
  reserve : Finset G
  O : G → Finset G
  V : G → Finset G
  color : G → G → Fin k
  small : ∀ i∈medium, (A i).card ≤ R
  regular : ∀ i∈medium, (O i).card = D
  properRow : ∀ i∈medium, Set.InjOn (color i) (O i : Set G)
  properOut : ∀ i∈medium, ∀ j∈medium, i≠j → ∀ a∈O i, ∀ b∈O j, color i a=color j b →
    ∀x∈A i, ∀y∈A j, x+a≠y+b
  ordinary : ∀ i∈medium, ∀ a∈O i, ∀ x∈A i, x+a∉reserve
  reserved : ∀ i∈medium, ∀ a∈V i, ∀ x∈A i, x+a∈reserve
  avoids : ∀ i∈medium, ∀a, a∈O i ∨ a∈V i → ∀ x∈A i, x+a∉H
  room : ∀ i∈medium, ∀ m : ℕ, k*m ≤ medium.card*(k-D) → m*R^2 < (V i).card
theorem coloredRows {G : Type*} [DecidableEq G] [AddCommGroup G] (A : G → Finset G)
    (large medium H : Finset G) (old : G→G)
    (preplaced : ∀ i∈large, ∀ j∈large, i≠j → ∀x∈A i, ∀y∈A j, x+old i≠y+old j)
    (inside : ∀ i∈large, ∀x∈A i, x+old i∈H)
    (options : ColoredOptions A medium H) :
    ∃ h : G→G, (∀i∈large,h i=old i) ∧ ∀i∈large∪medium,∀j∈large∪medium,
      i≠j → ∀x∈A i,∀y∈A j,x+h i≠y+h j := by
  classical
  obtain ⟨g,choice,apart⟩:=placeColored options.positive options.width medium A options.O options.V
    options.reserve options.color options.small options.regular options.properRow options.properOut
    options.ordinary options.reserved options.room
  let h (i:G):=if i∈large then old i else g i
  refine ⟨h,fun i hi=> by simp [h,hi],?_⟩
  intro i hi j hj ne x hx y hy
  by_cases li:i∈large <;> by_cases lj:j∈large
  · simpa only [h,if_pos li,if_pos lj] using preplaced i li j lj ne x hx y hy
  · have mj: j∈medium := (mem_union.mp hj).resolve_left lj
    simp only [h,if_pos li,if_neg lj]
    exact fun eq=> options.avoids j mj (g j) (choice j mj) y hy (eq ▸ inside i li x hx)
  · have mi: i∈medium := (mem_union.mp hi).resolve_left li
    simp only [h,if_neg li,if_pos lj]
    exact fun eq=> options.avoids i mi (g i) (choice i mi) x hx (eq.symm ▸ inside j lj y hy)
  · simpa only [h,if_neg li,if_neg lj] using
      apart i ((mem_union.mp hi).resolve_left li) j ((mem_union.mp hj).resolve_left lj) ne x hx y hy
theorem board {n : ℕ} [NeZero n] (S : Finset (Fin n × Fin n)) (mass : S.card=n)
    (v : Fin n→Fin n) (A : Fin n→Finset (Fin n))
    (covers : ∀z∈S,z.2∈A (z.1+v z.2))
    (large medium H : Finset (Fin n)) (old : Fin n→Fin n)
    (preplaced : ∀ i∈large, ∀ j∈large, i≠j → ∀x∈A i, ∀y∈A j, x+old i≠y+old j)
    (inside : ∀ i∈large, ∀x∈A i, x+old i∈H)
    (single : ∀i∉large∪medium,(A i).card ≤ 1) (options : ColoredOptions A medium H) :
    ∃h : Fin n→Fin n, ∀j,∃!z : Fin n × Fin n, z∈S ∧ z.2+h (z.1+v z.2)=j := by
  classical
  obtain ⟨g,_,apart⟩:=coloredRows A large medium H old preplaced inside options
  let row (z : Fin n × Fin n):=z.1+v z.2
  let L:=large∪medium
  let T:=S.filter (fun z=> row z∉L)
  have recover {x y : Fin n × Fin n} (same : row x=row y) (xy : x.2=y.2) : x=y := by
    apply Prod.ext _ xy
    change x.1+v x.2=y.1+v y.2 at same
    rw [xy] at same
    exact add_right_cancel same
  have active {z : Fin n × Fin n} (hz : z∈S\T) : row z∈L := by
    have both:=mem_sdiff.mp hz
    by_contra no
    exact both.2 (mem_filter.mpr ⟨both.1,no⟩)
  apply ToroidalReservedRows.finish S T mass (filter_subset _ _) v g
  · intro x hx y hy eq
    have px:=mem_filter.mp hx
    have py:=mem_filter.mp hy
    apply recover eq
    apply card_le_one.mp (single (row x) px.2) _ (covers x px.1) _
    change row x=row y at eq
    rw [eq];exact covers y py.1
  · intro x hx y hy eq
    change row x=row y at eq
    exact (mem_filter.mp hx).2 (eq.symm ▸ active hy)
  · intro x hx y hy eq
    change x.2+g (row x)=y.2+g (row y) at eq
    by_cases same:row x=row y
    · rw [same] at eq
      exact recover same (add_right_cancel eq)
    · exact (apart _ (active hx) _ (active hy) same _ (covers x (mem_sdiff.mp hx).1)
        _ (covers y (mem_sdiff.mp hy).1) eq).elim
end ToroidalReserve
namespace ToroidalTwoLarge
open Finset
def columns {n : ℕ} (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter (fun y => (y,i)∈S)
def mediumRows {n : ℕ} (P : Fin n→Finset (Fin n)) :=
  univ.filter (fun y => 2≤(P y).card ∧ (P y).card ≤ 64)
end ToroidalTwoLarge
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open Finset ToroidalFiniteWindow
def Admissible (n : ℕ) : Prop :=
  ∀ [NeZero n], ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ 64 →
    ∃ P : Finset (Fin n), ToroidalFourLarge.Packed S P ∧
      (n:ℝ) ≤ ToroidalGeneralRuleCost.fee S*P.card
def FixedHead : Prop :=
  ∀dim:ℕ,∃F N:ℕ,0 < F ∧ ∀ {n:ℕ} [NeZero n] (s:ℕ), N ≤ n → F*(s+1) ≤ n → Admissible n →
    ∀c:Fin (dim+1)→Fin n, ∀raw:Fin n→Finset (Fin n),
    (∑i,(raw i).card) ≤ n → (∀i,(raw i).card ≤ 64) →
    ToroidalGeneralRuleCost.mixedTotal (named c) ∅ raw ≤ 997/1000*(n:ℝ) →
    (∑g∈univ.erase 0,(∑i:Fin n,(ToroidalTwoGiant.sourcePairs (named c) (raw i) g).card)^2) ≤
      1000*((8+8*(dim+1)^2)*s+1)*n →
    ∀holes:Finset (Fin n),10^18*holes.card ≤ n →
    ∃f:Fin n→Fin n,
      (∀i∈ToroidalTwoLarge.mediumRows raw,∀x∈raw i,x+f i∉holes) ∧
      ∀i∈ToroidalTwoLarge.mediumRows raw,∀j∈ToroidalTwoLarge.mediumRows raw,
        i≠j→∀x∈raw i,∀y∈raw j,x+f i≠y+f j
end ToroidalGeneralRuleCriterion
namespace ToroidalDominoBoard
open Finset
theorem board_of_medium {n : ℕ} [NeZero n] (S : Finset (Fin n×Fin n)) (mass : S.card=n)
    (v : Fin n→Fin n) (A : Fin n→Finset (Fin n))
    (covers : ∀z∈S,z.2∈A (z.1+v z.2))
    (large medium H : Finset (Fin n)) (old f : Fin n→Fin n)
    (preplaced : ∀i∈large,∀j∈large,i≠j→∀x∈A i,∀y∈A j,x+old i≠y+old j)
    (inside : ∀i∈large,∀x∈A i,x+old i∈H)
    (clear : ∀i∈medium,∀x∈A i,x+f i∉H)
    (placed : ∀i∈medium,∀j∈medium,i≠j→∀x∈A i,∀y∈A j,x+f i≠y+f j)
    (single : ∀i∉large∪medium,(A i).card ≤ 1) :
    ∃h : Fin n→Fin n,∀j,∃!z:Fin n×Fin n,z∈S ∧ z.2+h (z.1+v z.2)=j := by
  classical
  let h (i : Fin n):=if i∈large then old i else f i
  have emptyOptions : ToroidalReserve.ColoredOptions A ∅ univ :=
    ⟨1,1,0,by decide,le_rfl,∅,fun _=>∅,fun _=>∅,fun _ _=>0,
      by simp,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩
  apply ToroidalReserve.board S mass v A covers (large∪medium) ∅ univ h _
    (fun _ _ _ _=> mem_univ _) (by simpa using single) emptyOptions
  intro i hi j hj ne x hx y hy
  by_cases li:i∈large <;> by_cases lj:j∈large
  · simpa [h,li,lj] using preplaced i li j lj ne x hx y hy
  · simp only [h,if_pos li,if_neg lj];intro clash
    exact clear j ((mem_union.mp hj).resolve_left lj) y hy (clash ▸ inside i li x hx)
  · simp only [h,if_neg li,if_pos lj];intro clash
    exact clear i ((mem_union.mp hi).resolve_left li) x hx (clash.symm ▸ inside j lj y hy)
  · simpa [h,li,lj] using placed i ((mem_union.mp hi).resolve_left li)
      j ((mem_union.mp hj).resolve_left lj) ne x hx y hy
end ToroidalDominoBoard
namespace ToroidalTwoGiant
open Finset ToroidalGapMoment
variable {G:Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem shape_mass (C:G→Finset G) (v:G→G) : (∑y,(rowShape C v y).card)=∑i,(C i).card := by
  simp only [rowShape,card_filter];rw [sum_comm]
  apply sum_congr rfl;intro i _
  change (∑y:G,(fun z=> if z∈C i then 1 else 0) ((Equiv.subRight (v i)) y))=_
  rw [Equiv.sum_comp (Equiv.subRight (v i)) (fun z=> if z∈C i then (1:ℕ) else 0)];simp
end ToroidalTwoGiant
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalGeneralRuleBoard
open Finset ToroidalDust ToroidalUniformPrice ToroidalGapMoment ToroidalFiniteWindow ToroidalTwoLarge
open scoped Classical
theorem of_horizontal (horizontal : ToroidalGeneralRuleCriterion.FixedHead) :
    ∃N:ℕ, ∀n ≥ N,ToroidalGeneralRuleCost.MeanBound n → Admissible n → OMA.S_mo_271115.hasColumnTransversal n := by
  choose F threshold Fpos pack using horizontal
  let B (h:ℕ) := F (h-1)
  let onset (h:ℕ) := threshold (h-1)
  obtain ⟨N,layout⟩ := vertical_board (B:=B) (onset:=onset)
  refine ⟨max N 1,?_⟩
  intro n big meanBound admissible
  have nbig := (Nat.le_max_left N 1).trans big
  letI : NeZero n := ⟨by have := (Nat.le_max_right N 1).trans big; omega⟩
  intro S mass
  obtain ⟨H,M,s,v,old,head,dis,large,room,mid,small,pre,cap,cost,tail,gap,sizes⟩ :=
    layout n nbig S mass meanBound
  let A := column S
  let R := rowShape A v
  let raw (y:Fin n) := rawRow M (R y)
  let J := removed M R
  let U := occupied R J old
  let dim := H.card-1
  have hpos := card_pos.mpr head
  have hs : H.card = dim+1 := by dsimp [dim]; omega
  let c : Fin (dim+1) → Fin n := H.orderEmbOfFin hs
  have im : named c=H := H.image_orderEmbOfFin_univ hs
  have atom : (∑i,(A i).card)=n := by
    apply Eq.trans _ mass
    simp only [A,column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  have wm : (∑y,(raw y).card) ≤ n := by
    exact (sum_le_sum (fun y _=> card_le_card ((raw_sub M (R y)).trans (remaining_sub ..)))).trans_eq
      ((ToroidalTwoGiant.shape_mass A v).trans atom)
  have mc : ToroidalGeneralRuleCost.mixedTotal (named c) ∅ raw ≤ 997/1000*(n:ℝ) := by
    rw [im,show ToroidalGeneralRuleCost.mixedTotal H ∅ raw=ToroidalGeneralRuleCost.mixedTotal H M R from medium_raw_cost H M R]
    exact cost
  have gap' : (∑g∈univ.erase 0,(∑i,(ToroidalTwoGiant.sourcePairs (named c) (raw i) g).card)^2)
      ≤1000*((8+8*(dim+1)^2)*s+1)*n := by
    rw [im,←hs]
    exact (raw_gap H M R).trans gap
  obtain ⟨f,away,apart⟩ := pack dim s large room admissible c raw wm (fun i=> raw_card M (R i)) mc gap' U cap
  let good := mediumRows raw
  have row_eq (i : Fin n) (hi:i∈good) : raw i=R i := by
    have t := (mem_filter.mp hi).2.1
    by_cases a : active M (R i)
    · by_cases b : 2 ≤ (R i).card
      · simp only [raw,rawRow,if_pos b,remaining,if_pos a]
      · simp [raw,rawRow,b] at t
    · by_cases b : 2 ≤ (R i).card <;> simp [raw,rawRow,b,remaining,a] at t
  have single (i) (off:i∉J∪good) : (R i).card ≤ 1 := by
    have act : active M (R i) := by
      by_contra h
      exact off (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    by_contra! b
    have eq : raw i=R i := by simp [raw,rawRow,show 2≤(R i).card by omega,remaining,act]
    exact off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [eq]; omega,by rw [eq]; exact act.1⟩))
  obtain ⟨h,verified⟩ := ToroidalDominoBoard.board_of_medium S mass v R
    (fun z hz=> mem_filter.mpr ⟨mem_univ _,by simpa only [A,column,mem_filter,mem_univ,true_and,add_sub_cancel_right] using hz⟩)
    J good U old f pre
    (fun i hi x hx=> mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨x,hx,rfl⟩⟩)
    (fun i hi x hx=> away i hi x ((row_eq i hi).symm ▸ hx))
    (fun i hi j hj ne x hx y hy=> apart i hi j hj ne x ((row_eq i hi).symm ▸ hx) y ((row_eq j hj).symm ▸ hy))
    single
  exact ⟨v,h,verified⟩
end ToroidalGeneralRuleCriterion
namespace ToroidalPlacementGraph
open Finset
inductive Vertex (G : Type*) where
  | row (i : G)
  | out (x : G)
  | tag (e : G × G)
deriving DecidableEq
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def choices (rows : Finset G) (O : G → Finset G) : Finset (G×G) :=
  univ.filter (fun e => e.1∈rows ∧ e.2∈O e.1)
def edge (A : G → Finset G) (e : G × G) : Finset (Vertex G) :=
  insert (.row e.1) (insert (.tag e) ((A e.1).image (fun y => Vertex.out (y+e.2))))
def degree {I V : Type*} [DecidableEq V] (E : Finset I) (F : I → Finset V) (x : V) :=
  (E.filter (fun e => x∈F e)).card
def codegree {I V : Type*} [DecidableEq V] (E : Finset I) (F : I → Finset V) (x y : V) :=
  (E.filter (fun e => x∈F e ∧ y∈F e)).card
@[simp] theorem mem_row (A : G → Finset G) (e : G×G) (i : G) :
    Vertex.row i∈edge A e ↔ i=e.1 := by simp [edge]
@[simp] theorem mem_tag (A : G → Finset G) (e f : G×G) :
    Vertex.tag f∈edge A e ↔ f=e := by simp [edge]
@[simp] theorem mem_out (A : G → Finset G) (e : G×G) (x : G) :
    Vertex.out x∈edge A e ↔ x-e.2∈A e.1 := by
  simp only [edge,mem_insert,reduceCtorEq,false_or,mem_image,Vertex.out.injEq]
  constructor
  · rintro ⟨a,ha,equal⟩
    simpa [←equal] using ha
  · intro hit
    exact ⟨x-e.2,hit,sub_add_cancel ..⟩
theorem rank (A : G → Finset G) (e : G×G) : (edge A e).card≤(A e.1).card+2 := by
  calc
    _ ≤ (insert (Vertex.tag e) ((A e.1).image (fun y => Vertex.out (y+e.2)))).card+1 := card_insert_le ..
    _ ≤ _ := by have b:=card_insert_le (Vertex.tag e) ((A e.1).image (fun y=> Vertex.out (y+e.2)))
                have c : ((A e.1).image (fun y=> Vertex.out (y+e.2))).card≤(A e.1).card := card_image_le
                omega
theorem fiber_count (rows : Finset G) (O : G → Finset G) (p : G×G → Prop) [DecidablePred p] :
    ((choices rows O).filter p).card = ∑ i∈rows, ((O i).filter (fun a => p (i,a))).card := by
  classical
  have expand (S : Finset G) (f : G→ℕ) :
      (∑x:G, if x∈S then f x else 0)=∑x∈S,f x := by rw [←sum_filter];simp
  simp only [choices,card_filter,sum_filter,Fintype.sum_prod_type]
  rw [←expand rows];apply sum_congr rfl;intro i _
  by_cases hi : i∈rows
  · simpa only [hi,true_and,if_true] using expand (O i) (fun a=> if p (i,a) then 1 else 0)
  · simp [hi]
theorem row_degree (A O : G→Finset G) (rows : Finset G) (i : G) :
    degree (choices rows O) (edge A) (.row i)=if i∈rows then (O i).card else 0 := by
  rw [degree,fiber_count]
  by_cases hi : i∈rows
  · rw [if_pos hi,sum_eq_single_of_mem i hi]
    · simp
    · intro j _ diff;simp [Ne.symm diff]
  · rw [if_neg hi]
    apply sum_eq_zero;intro j hj
    have diff : i≠j := fun e=> hi (e ▸ hj)
    simp [diff]
theorem out_degree (A O : G→Finset G) (rows : Finset G) (x : G) :
    degree (choices rows O) (edge A) (.out x)=∑i∈rows,((O i).filter (fun a=> x-a∈A i)).card := by
  rw [degree,fiber_count];simp
theorem tag_degree (A O : G→Finset G) (rows : Finset G) (e : G×G) :
    degree (choices rows O) (edge A) (.tag e) ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact ((mem_tag A i e).mp (mem_filter.mp hi).2).symm.trans ((mem_tag A j e).mp (mem_filter.mp hj).2)
theorem codegree_le_degree {I V : Type*} [DecidableEq V] (E : Finset I) (F : I→Finset V) (x y : V) :
    codegree E F x y ≤ degree E F x :=
  card_le_card (fun _ h=> mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
theorem codegree_comm {I V : Type*} [DecidableEq V] (E : Finset I) (F : I→Finset V) (x y : V) :
    codegree E F x y=codegree E F y x := by simp [codegree,and_comm]
theorem rows_codegree (A O : G→Finset G) (rows : Finset G) {i j : G} (neq : i≠j) :
    codegree (choices rows O) (edge A) (.row i) (.row j)=0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro e _ h
  exact neq (((mem_row A e i).mp h.1).trans ((mem_row A e j).mp h.2).symm)
theorem mixed_codegree (A O : G→Finset G) (rows : Finset G) (i x : G) :
    codegree (choices rows O) (edge A) (.row i) (.out x)≤(if i∈rows then (A i).card else 0) := by
  rw [codegree,fiber_count]
  simp only [mem_row,mem_out]
  by_cases hi : i∈rows
  · rw [if_pos hi,sum_eq_single_of_mem i hi]
    · apply card_le_card_of_injOn (fun a => x-a)
      · intro a ha;exact (mem_filter.mp ha).2.2
      · exact (Equiv.subLeft x).injective.injOn
    · intro j _ diff;simp [Ne.symm diff]
  · rw [if_neg hi,Nat.le_zero]
    apply sum_eq_zero;intro j hj
    have diff : i≠j := fun e=> hi (e ▸ hj)
    simp [diff]
theorem out_codegree (A O : G→Finset G) (rows : Finset G) (x y : G) :
    codegree (choices rows O) (edge A) (.out x) (.out y) ≤
      ∑i:G,(univ.filter (fun a=> x-a∈A i ∧ y-a∈A i)).card := by
  rw [codegree,fiber_count]
  simp only [mem_out]
  calc
    _ ≤ ∑i∈rows,(univ.filter (fun a=> x-a∈A i ∧ y-a∈A i)).card :=
      sum_le_sum (fun _ _=> card_le_card (filter_subset_filter _ (subset_univ _)))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
end ToroidalPlacementGraph
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
structure Frontier (I V : Type*) where
  edges : Finset I
  rows : Finset V
structure Segment (owner : I→V) (F : I→Finset V) (S T : Frontier I V) (M : Finset I) : Prop where
  edges : T.edges⊆S.edges
  rows : T.rows⊆S.rows
  chosen : M⊆S.edges
  covers : M.image owner⊆S.rows
  removes : Disjoint (M.image owner) T.rows
  apart : ∀i∈M,∀j∈M,i≠j→Disjoint (F i) (F j)
  safe : ∀i∈M,∀j∈T.edges,Disjoint (F i) (F j)
def dropped (owner : I→V) (S T : Frontier I V) (M : Finset I) :=
  S.rows.card-(T.rows.card+(M.image owner).card)
private theorem room {owner : I→V} {F : I→Finset V} {S T : Frontier I V} {M : Finset I}
    (step : Segment owner F S T M) : T.rows.card+(M.image owner).card ≤ S.rows.card := by
  rw [←card_union_of_disjoint step.removes.symm]
  exact card_le_card (union_subset step.rows step.covers)
theorem append {owner : I→V} {F : I→Finset V} {S T U : Frontier I V} {M L : Finset I}
    (a : Segment owner F S T M) (b : Segment owner F T U L) : Segment owner F S U (M∪L) := by
  have sep:=a.removes.mono_right b.covers
  refine ⟨b.edges.trans a.edges,b.rows.trans a.rows,union_subset a.chosen (b.chosen.trans a.edges),?_,?_,?_,?_⟩
  · rw [image_union];exact union_subset a.covers (b.covers.trans a.rows)
  · rw [image_union,disjoint_union_left]
    exact ⟨a.removes.mono_right b.rows,b.removes⟩
  · intro i hi j hj ne
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with g|g
    · exact a.apart i h j g ne
    · exact a.safe i h j (b.chosen g)
    · exact (a.safe j g i (b.chosen h)).symm
    · exact b.apart i h j g ne
  · intro i hi j hj
    exact (mem_union.mp hi).elim (fun h=> a.safe i h j (b.edges hj)) (fun h=> b.safe i h j hj)
theorem dropped_add {owner : I→V} {F : I→Finset V} {S T U : Frontier I V} {M L : Finset I}
    (a : Segment owner F S T M) (b : Segment owner F T U L) :
    dropped owner S U (M∪L)=dropped owner S T M+dropped owner T U L := by
  unfold dropped
  rw [image_union,card_union_of_disjoint (a.removes.mono_right b.covers)]
  have ra:=room a
  have rb:=room b
  omega
theorem missed {owner : I→V} {F : I→Finset V} {S T : Frontier I V} {M : Finset I}
    (seg : Segment owner F S T M) :
    (S.rows\M.image owner).card=T.rows.card+dropped owner S T M := by
  have eq:=card_sdiff_add_card_eq_card seg.covers
  have good:=room seg
  unfold dropped
  omega
def degrees (F : I→Finset V) (S : Frontier I V) (D e : ℝ) :=
  (∀v,(degree S.edges F v:ℝ) ≤ D+e) ∧ (∀v∈S.rows,D-e ≤ degree S.edges F v)
end ToroidalNibble
namespace ToroidalNibbleBoard
open Finset ToroidalPlacementGraph ToroidalNibble
abbrev Site (G : Type*) := Vertex G ⊕ ((G×G)×ℕ)
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
def rowV (i : G) : Site G := .inl (.row i)
def outV (x : G) : Site G := .inl (.out x)
def owner (e : G×G) := rowV e.1
def pad (r : ℕ) (A : G→Finset G) (e : G×G) : Finset (Site G) :=
  (edge A e).disjSum ({e} ×ˢ range (r-(edge A e).card))
@[simp] theorem left_mem (r : ℕ) (A : G→Finset G) (e : G×G) (z : Vertex G) :
    Sum.inl z ∈ pad r A e ↔ z ∈ edge A e := inl_mem_disjSum
@[simp] theorem right_mem (r : ℕ) (A : G→Finset G) (e f : G×G) (j : ℕ) :
    Sum.inr (f,j) ∈ pad r A e ↔ f=e ∧ j < r-(edge A e).card := by simp [pad,and_comm,eq_comm]
theorem pad_card (r : ℕ) (A : G→Finset G) (e : G×G) (le : (edge A e).card ≤ r) :
    (pad r A e).card = r := by
  simp only [pad,card_disjSum,card_product,card_singleton,card_range,one_mul]
  omega
def front (rows : Finset G) (O : G→Finset G) : Frontier (G×G) (Site G) :=
  ⟨choices rows O,rows.image rowV⟩
def watch (rows : Finset G) := rows.image rowV ∪ (univ : Finset G).image outV
def allSites (r : ℕ) (A O : G→Finset G) (rows : Finset G) :=
  watch rows ∪ (choices rows O).biUnion (pad r A)
theorem watch_card (rows : Finset G) : (watch rows).card ≤ 2*Fintype.card G := by
  refine (card_union_le ..).trans ?_
  have h : (rows.image rowV).card ≤ Fintype.card G := card_image_le.trans (card_le_univ rows)
  have t : ((univ : Finset G).image outV).card ≤ Fintype.card G := card_image_le.trans (card_le_univ _)
  omega
theorem pad_degree (r : ℕ) (A : G→Finset G) (E : Finset (G×G)) (z : Vertex G) :
    degree E (pad r A) (.inl z)=degree E (edge A) z := by simp [degree]
theorem pad_code (r : ℕ) (A : G→Finset G) (E : Finset (G×G)) (z w : Vertex G) :
    codegree E (pad r A) (.inl z) (.inl w)=codegree E (edge A) z w := by simp [codegree]
theorem private_degree (r : ℕ) (A : G→Finset G) (E : Finset (G×G)) (p : (G×G)×ℕ) :
    degree E (pad r A) (.inr p) ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  exact ((right_mem ..).mp (mem_filter.mp he).2).1.symm.trans
    ((right_mem ..).mp (mem_filter.mp hf).2).1
theorem tiny (r : ℕ) (A O : G→Finset G) (rows : Finset G) (z : Site G) (outside : z∉watch rows) :
    degree (choices rows O) (pad r A) z ≤ 1 := by
  cases z with
  | inr p => exact private_degree ..
  | inl v =>
    rw [pad_degree]
    cases v with
    | row i =>
      have hi : i∉rows := fun h=> outside (mem_union_left _ (mem_image_of_mem rowV h))
      simp [row_degree,hi]
    | out x => exact (outside (mem_union_right _ (mem_image_of_mem outV (mem_univ x)))).elim
    | tag e => exact tag_degree ..
theorem mixed_bound (r : ℕ) (A O : G→Finset G) (rows : Finset G) (C : ℕ) (cp:0 < C)
    (small : ∀i∈rows,(A i).card ≤ C) (i : G) (z : Site G) (ne : rowV i≠z) :
    codegree (choices rows O) (pad r A) (rowV i) z ≤ C := by
  cases z with
  | inr p =>
    rw [codegree_comm];exact (codegree_le_degree ..).trans ((private_degree ..).trans cp)
  | inl v =>
    change codegree (choices rows O) (pad r A) (.inl (.row i)) (.inl v) ≤ C
    rw [pad_code]
    cases v with
    | row j =>
      have diff : i≠j := fun h=> ne (h ▸ rfl)
      simp [rows_codegree A O rows diff]
    | out x =>
      apply (mixed_codegree A O rows i x).trans
      split <;> simp_all
    | tag e =>
      rw [codegree_comm];exact (codegree_le_degree ..).trans ((tag_degree ..).trans cp)
theorem bounds (r : ℕ) (A O : G→Finset G) (rows : Finset G) (D C L : ℕ)
    (dp : 0 < D) (cp : 0 < C) (cl : C ≤ L) (small : ∀i∈rows,(A i).card ≤ C)
    (regular : ∀i∈rows,(O i).card=D)
    (capacity : ∀x,(∑i∈rows,((O i).filter (fun a=> x-a∈A i)).card) ≤ D)
    (gaps : ∀x y:G,x≠y → (∑i:G,(univ.filter (fun a=> x-a∈A i ∧ y-a∈A i)).card) ≤ L) :
    (∀z,degree (choices rows O) (pad r A) z ≤ D) ∧
    (∀z w,z≠w→codegree (choices rows O) (pad r A) z w ≤ L) := by
  let E:=choices rows O
  let F:=pad r A
  have cheap (z : Site G) (h : degree E F z ≤ 1) (w : Site G) :
      codegree E F z w ≤ L := (codegree_le_degree ..).trans (h.trans (cp.trans_le cl))
  have tag (e : G×G) : degree E F (.inl (.tag e)) ≤ 1 := by
    rw [show degree E F (.inl (.tag e))=degree E (edge A) (.tag e) from pad_degree ..]
    exact tag_degree ..
  constructor
  · intro z
    cases z with
    | inr p => exact (private_degree ..).trans dp
    | inl v =>
      rw [pad_degree]
      cases v with
      | row i => rw [row_degree];split <;> simp_all
      | out x => rw [out_degree];exact capacity x
      | tag e => exact (tag_degree ..).trans dp
  · intro z w ne
    change codegree E F z w ≤ L
    cases z with
    | inr p => exact cheap _ (private_degree ..) _
    | inl v =>
      cases v with
      | row i => exact (mixed_bound r A O rows C cp small i w ne).trans cl
      | tag e => exact cheap _ (tag e) _
      | out x =>
        cases w with
        | inr p => rw [codegree_comm];exact cheap _ (private_degree ..) _
        | inl v =>
          cases v with
          | row i => rw [codegree_comm];exact (mixed_bound r A O rows C cp small i _ ne.symm).trans cl
          | tag e => rw [codegree_comm];exact cheap _ (tag e) _
          | out y =>
            rw [show codegree E F (.inl (.out x)) (.inl (.out y))=codegree E (edge A) (.out x) (.out y) from pad_code ..]
            exact (out_codegree A O rows x y).trans (gaps x y (fun h=> ne (h ▸ rfl)))
end ToroidalNibbleBoard
namespace ToroidalNibbleBoard
open Finset ToroidalPlacementGraph ToroidalNibble
structure Ready {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Frontier I V) (F : I→Finset V) (o : I→V) (U W : Finset V)
    (n D r C L : ℕ) : Prop where
  tracked : W.card ≤ 2*n
  size : S.rows.card ≤ n
  rows : S.rows⊆W
  track : W⊆U
  inside : ∀i∈S.edges,F i⊆U
  owned : ∀i∈S.edges,o i∈S.rows
  own : ∀i∈S.edges,∀x∈S.rows,x∈F i↔x=o i
  rank : ∀i∈S.edges,(F i).card=r
  cap : ∀x,degree S.edges F x ≤ D
  start : ∀x∈S.rows,degree S.edges F x=D
  tiny : ∀x∉W,degree S.edges F x ≤ 1
  mixed : ∀x∈S.rows,∀z,x≠z→codegree S.edges F x z ≤ C
  code : ∀x y:V,x≠y→codegree S.edges F x y ≤ L
theorem prepare {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A O : G→Finset G) (rows : Finset G) (D R L : ℕ) (dp:0 < D) (rp:0 < R) (rl:R ≤ L)
    (small : ∀i∈rows,(A i).card ≤ R) (regular : ∀i∈rows,(O i).card=D)
    (capacity : ∀x,(∑i∈rows,((O i).filter (fun a=> x-a∈A i)).card) ≤ D)
    (gaps : ∀x y:G,x≠y → (∑i:G,(univ.filter (fun a=> x-a∈A i ∧ y-a∈A i)).card) ≤ L) :
    Ready (front rows O) (pad (R+2) A) owner (allSites (R+2) A O rows) (watch rows)
      (Fintype.card G) D (R+2) R L := by
  obtain ⟨cap,code⟩:=bounds (R+2) A O rows D R L dp rp rl small regular capacity gaps
  refine ⟨watch_card rows,card_image_le.trans (card_le_univ rows),subset_union_left,subset_union_left,
    ?_,?_,?_,?_,cap,?_,tiny (R+2) A O rows,?_,code⟩
  · intro e he z hz;exact mem_union_right _ (mem_biUnion.mpr ⟨e,he,hz⟩)
  · intro e he;exact mem_image_of_mem rowV (mem_filter.mp he).2.1
  · intro e _ z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    simp [rowV,owner]
  · intro e he
    exact pad_card _ _ _ ((ToroidalPlacementGraph.rank A e).trans
      (Nat.add_le_add_right (small e.1 (mem_filter.mp he).2.1) 2))
  · intro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    change degree (choices rows O) (pad (R+2) A) (.inl (.row i))=D
    rw [pad_degree,row_degree,if_pos hi,regular i hi]
  · intro z hz w ne
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mixed_bound _ A O rows R rp small i w ne
end ToroidalNibbleBoard
namespace ToroidalDominoBoard
open Finset ToroidalDomino
variable {G : Type*} [DecidableEq G] [AddCommGroup G]
def pos : G⊕G → G := Sum.elim id id
def typed (starts : Finset G) (x : G) : G⊕G :=
  if x∈starts then .inr x else .inl x
theorem legal_typed (starts : Finset G) (d : G) (w : G⊕G) (ok : legal d starts w) :
    typed starts (pos w)=w := by
  cases w with
  | inr x => simp [typed,pos,show x∈starts from ok]
  | inl x =>
    have absent : x∉starts := fun hx=> ok x hx (mem_insert_self ..)
    simp [typed,pos,absent]
def anchors (A : Finset G) (g d : G) : Finset G :=
  if g∈A ∧ g+d∈A then insert g (A\pair d g) else A
theorem anchors_subset (A : Finset G) (g d : G) : anchors A g d⊆A := by
  unfold anchors;split
  · rename_i both;exact insert_subset both.1 sdiff_subset
  · exact Subset.rfl
theorem locate (A : Finset G) (g d a x : G) :
    x-a∈anchors A g d ↔ ∃w∈components A g d a,pos w=x := by
  classical
  by_cases both:g∈A ∧ g+d∈A
  · simp only [anchors,components,if_pos both,mem_insert]
    constructor
    · rintro (eq|hx)
      · exact ⟨.inr (g+a),.inl rfl,by change g+a=x;rw [←eq,sub_add_cancel]⟩
      · exact ⟨.inl ((x-a)+a),.inr (mem_image_of_mem _ hx),sub_add_cancel ..⟩
    · rintro ⟨w,eq|hw,hit⟩
      · subst w;change g+a=x at hit;exact .inl (by simp [←hit])
      · obtain ⟨z,hz,rfl⟩:=mem_image.mp hw
        change z+a=x at hit
        exact .inr (by simpa [←hit] using hz)
  · simp only [anchors,components,if_neg both]
    constructor
    · intro hx;exact ⟨.inl ((x-a)+a),mem_image_of_mem _ hx,sub_add_cancel ..⟩
    · rintro ⟨w,hw,hit⟩
      obtain ⟨z,hz,rfl⟩:=mem_image.mp hw
      change z+a=x at hit;simpa [←hit] using hz
theorem one_named (A : Finset G) (g d : G) {x y : G} (hx:x∈anchors A g d)
    (hy:y∈anchors A g d) (diff:x≠y) : ¬(x∈pair d g ∧ y∈pair d g) := by
  intro h
  by_cases both:g∈A ∧ g+d∈A
  · simp only [anchors,if_pos both,mem_insert] at hx hy
    have ex:=hx.resolve_right (fun k=>(mem_sdiff.mp k).2 h.1)
    have ey:=hy.resolve_right (fun k=>(mem_sdiff.mp k).2 h.2)
    exact diff (ex.trans ey.symm)
  · have ax:=anchors_subset A g d hx
    have ay:=anchors_subset A g d hy
    rcases h with ⟨lx,ly⟩
    simp only [pair,mem_insert,mem_singleton] at lx ly
    rcases lx with rfl|rfl <;> rcases ly with rfl|rfl
    · exact diff rfl
    · exact both ⟨ax,ay⟩
    · exact both ⟨ay,ax⟩
    · exact diff rfl
variable [Fintype G]
def residual (A : G→Finset G) (g d e : G) :=
  ∑i:G,(univ.filter (fun z=> z∈A i ∧ z+e∈A i ∧ ¬(z∈pair d g ∧ z+e∈pair d g))).card
theorem gap_bound (A : G→Finset G) (g d x y : G) (diff:x≠y) :
    (∑i:G,(univ.filter (fun a=> x-a∈anchors (A i) g d ∧ y-a∈anchors (A i) g d)).card)≤
      residual A g d (y-x) := by
  apply sum_le_sum;intro i _
  apply card_le_card_of_injOn (fun a=> x-a)
  · intro a ha
    obtain ⟨hx,hy⟩:=(mem_filter.mp ha).2
    have eq : x-a+(y-x)=y-a := by abel
    exact mem_filter.mpr ⟨mem_univ _,anchors_subset _ _ _ hx,eq ▸ anchors_subset _ _ _ hy,
      by rw [eq];exact one_named _ _ _ hx hy (fun q=> diff (sub_left_inj.mp q))⟩
  · exact (Equiv.subLeft x).injective.injOn
theorem capacity (A O : G→Finset G) (rows starts : Finset G) (g d : G) (D : ℕ)
    (allowed : ∀i∈rows,∀a∈O i,∀w∈components (A i) g d a,legal d starts w)
    (cap : ∀w:G⊕G,(∑i∈rows,((O i).filter (fun a=> w∈components (A i) g d a)).card) ≤ D) (x : G) :
    (∑i∈rows,((O i).filter (fun a=> x-a∈anchors (A i) g d)).card) ≤ D := by
  apply le_trans _ (cap (typed starts x))
  apply sum_le_sum;intro i hi
  apply card_le_card;intro a ha
  obtain ⟨av,ax⟩:=mem_filter.mp ha
  obtain ⟨w,hw,place⟩:=(locate _ _ _ _ _).mp ax
  have tw:=legal_typed starts d w (allowed i hi a av w hw)
  rw [place] at tw
  exact mem_filter.mpr ⟨av,tw.symm ▸ hw⟩
end ToroidalDominoBoard
namespace ToroidalNibbleBoard
open Finset ToroidalPlacementGraph ToroidalNibble
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
theorem missed_card (rows : Finset G) (O : G→Finset G) (M : Finset (G×G)) :
    ((front rows O).rows \ M.image owner).card=(rows \ M.image Prod.fst).card := by
  classical
  have inj : Function.Injective (rowV (G:=G)) := by intro x y h;simpa [rowV] using h
  have eq : (front rows O).rows \ M.image owner = (rows \ M.image Prod.fst).image rowV := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp (mem_sdiff.mp h).1
      apply mem_image_of_mem
      refine mem_sdiff.mpr ⟨hi,?_⟩
      rintro hp
      obtain ⟨e,he,rfl⟩:=mem_image.mp hp
      exact (mem_sdiff.mp h).2 (mem_image_of_mem owner he)
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      refine mem_sdiff.mpr ⟨mem_image_of_mem rowV (mem_sdiff.mp hi).1,?_⟩
      rintro hp
      obtain ⟨e,he,hp⟩:=mem_image.mp hp
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨e,he,inj hp⟩)
  rw [eq,card_image_of_injective _ inj]
end ToroidalNibbleBoard
namespace ToroidalNibble
theorem factor_bounds (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * (1-q) ≤ q^m ∧ q^m ≤ 1/(1+(m : ℝ)*(1-q)) := by
  have upper (i : ℕ) : (1+(i : ℝ)*(1-q))*q^i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.cast_succ]
      calc
        _ = (1+(i : ℝ)*(1-q))*q^i - (((i : ℝ)+1)*(1-q)^2*q^i) := by ring
        _ ≤ _ := (sub_le_self _ (by positivity)).trans ih
  have h := one_add_mul_sub_le_pow (a:=q) (by linarith only [lo]) m
  refine ⟨by linarith only [h],?_⟩
  apply (le_div_iff₀ (show 0 < 1+(m : ℝ)*(1-q) by
    have z := mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)) (sub_nonneg.mpr hi)
    linarith only [z])).mpr
  simpa only [mul_comm] using upper m
theorem round_factors (D r : ℕ) (q ξ : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1)
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 1) (mass : (D : ℝ)*(1-q)=ξ) :
    (1-ξ ≤ q^D ∧ q^D ≤ 1-ξ/2) ∧
    1-((r-1 : ℕ) : ℝ)*ξ ≤ q^(D*(r-1)) := by
  have h := factor_bounds q q0 q1 D
  rw [mass] at h
  refine ⟨⟨h.1,h.2.trans ?_⟩,?_⟩
  · apply (div_le_iff₀ (show 0 < 1+ξ by linarith only [ξ0])).mpr
    nlinarith only [mul_nonneg ξ0 (sub_nonneg.mpr ξ1)]
  · have hd := (factor_bounds q q0 q1 (D*(r-1))).1
    rw [Nat.cast_mul] at hd
    have eq := congrArg (fun y : ℝ => ((r-1 : ℕ) : ℝ)*y) mass
    nlinarith only [hd,eq]
theorem activate (D : ℕ) (ξ : ℝ) (dp : 0 < D) (ξ0 : 0 ≤ ξ) (small : ξ<(D : ℝ)) :
    let q := 1-ξ/D
    0 < q ∧ q ≤ 1 ∧ (D : ℝ)*(1-q)=ξ := by
  have d : 0 < (D : ℝ) := by exact_mod_cast dp
  refine ⟨sub_pos.mpr ((div_lt_one d).mpr small), sub_le_self _ (div_nonneg ξ0 d.le),?_⟩
  rw [sub_sub_cancel,mul_div_cancel₀ _ d.ne']
end ToroidalNibble
namespace ToroidalNibble
theorem accuracy (b r : ℕ) (bp : 0 < b) :
    ∃ B A it : ℕ, ∃ ξ : ℝ, 0 < B ∧ 0 < A ∧ 0<ξ ∧ ξ ≤ 1 ∧
      (r:ℝ)*ξ ≤ 1/2 ∧ 8*(B:ℝ)*r*ξ ≤ 1 ∧
      ∀ n m : ℕ, m ≤ n →
        let a : ℝ := (n:ℝ)/A
        0 ≤ a ∧ a ≤ n ∧ (b:ℝ)*((1-ξ/4)^it*m+it*a+(m+it*a)/B) ≤ n := by
  let B := 8*b
  have Bpos : 0 < B := Nat.mul_pos (by decide) bp
  have Bp : 0<(B:ℝ) := by exact_mod_cast Bpos
  have B1 : 1≤(B:ℝ) := by exact_mod_cast (show 1 ≤ B from Bpos)
  let ξ : ℝ := 1/(8*(B:ℝ)*(r+1))
  have den : 0<8*(B:ℝ)*(r+1) := by positivity
  have base : (r:ℝ)+1≤(B:ℝ)*(r+1) :=
    le_mul_of_one_le_left (by positivity) B1
  have xp : 0<ξ := one_div_pos.mpr den
  have x1 : ξ ≤ 1 := (div_le_one den).mpr (by nlinarith only [base,Nat.cast_nonneg (α:=ℝ) r])
  have slow : (r:ℝ)*ξ ≤ 1/2 := by
    change (r:ℝ)*(1/(8*(B:ℝ)*(r+1))) ≤ 1/2
    rw [←div_eq_mul_one_div]
    apply (div_le_iff₀ den).mpr
    nlinarith only [base,Nat.cast_nonneg (α:=ℝ) r]
  have coll : 8*(B:ℝ)*r*ξ ≤ 1 := by
    change 8*(B:ℝ)*r*(1/(8*(B:ℝ)*(r+1))) ≤ 1
    rw [←div_eq_mul_one_div]
    apply (div_le_one den).mpr
    nlinarith only [Bp]
  let q := 1-ξ/4
  have q1 : q<1 := by dsimp only [q];linarith only [xp]
  obtain ⟨it,hit⟩:=exists_pow_lt_of_lt_one (one_div_pos.mpr Bp) q1
  let A := B*(it+1)
  have Apos : 0 < A := Nat.mul_pos Bpos (Nat.succ_pos _)
  have Ap : 0<(A:ℝ) := by exact_mod_cast Apos
  have A1 : 1≤(A:ℝ) := by exact_mod_cast (show 1 ≤ A from Apos)
  refine ⟨B,A,it,ξ,Bpos,Apos,xp,x1,slow,coll,?_⟩
  intro n m hmn
  let a : ℝ := (n:ℝ)/A
  have np := Nat.cast_nonneg (α:=ℝ) n
  have mp := Nat.cast_nonneg (α:=ℝ) m
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have ap : 0 ≤ a := div_nonneg np Ap.le
  have an : a ≤ n := (div_le_iff₀ Ap).mpr (le_mul_of_one_le_right np A1)
  refine ⟨ap,an,?_⟩
  have first : (B:ℝ)*q^it*m ≤ n := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ Bp).mp hit.le) mp
    nlinarith only [h,mn]
  have scale : (B:ℝ)*it ≤ A := by
    have h : B*it ≤ A := Nat.mul_le_mul_left B (Nat.le_succ _)
    exact_mod_cast h
  have second : (B:ℝ)*it*a ≤ n :=
    (mul_le_mul_of_nonneg_right scale ap).trans_eq (mul_div_cancel₀ _ Ap.ne')
  have third : (it:ℝ)*a ≤ n := by
    have h:=le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) it) ap) B1
    linarith only [h,show (B:ℝ)*(it*a) ≤ n by simpa only [mul_assoc] using second]
  have fourth : (B:ℝ)*((m+it*a)/B) ≤ 2*n := by
    rw [mul_div_cancel₀ _ Bp.ne']
    linarith only [mn,third]
  have norm : (B:ℝ)=8*(b:ℝ) := by simp [B]
  change (b:ℝ)*(q^it*m+it*a+(m+it*a)/B) ≤ n
  calc
    _ ≤ 4*(n:ℝ)/8 := by
      let z : ℝ := (m+it*a)/B
      change (B:ℝ)*z ≤ 2*n at fourth
      change (b:ℝ)*(q^it*m+it*a+z) ≤ 4*(n:ℝ)/8
      rw [norm] at first second fourth
      nlinarith only [first,second,fourth]
    _ ≤ _ := by linarith only [np]
end ToroidalNibble
namespace ToroidalNibble
theorem scales (r C c it A B : ℕ) (cp : 0 < c) (ap : 0 < A) (bp : 0 < B) :
    ∃P N K : ℕ, 0 < P ∧ 0 < K ∧ ∀n D L W : ℕ, N ≤ n → n ≤ c*D → D ≤ n → W ≤ 2*n → P*L ≤ n →
    ∃u d : ℕ, 0 < u ∧ 4 ≤ d ∧ d*2^it ≤ D ∧
      ∀e:ℕ,e ≤ 2^it*(4*u+1) →
      8*B*e ≤ d ∧ 8*L*r^2 ≤ d ∧ 2*C*n ≤ K*u ∧
      A*(B+K)*W*(D+e)*L*(r+8*r^2) ≤ n*u^2 := by
  let H:=c*2^it
  let M:=40*B*2^it*H
  let K:=4*(C+1)*M
  let X:=r+8*r^2
  let P:=1+8*r^2*H+16*A*(B+K)*X*M^2
  have hp : 0 < H := by dsimp [H];positivity
  have mp : 0 < M := by dsimp [M];positivity
  refine ⟨P,4*H+M,K,by dsimp [P];omega,by dsimp [K];positivity,?_⟩
  intro n D L W large den cap tracked sparse
  let u:=n/M
  let d:=n/H
  have up : 0 < u := (Nat.le_div_iff_mul_le mp).mpr (by simpa using (show M ≤ n by omega))
  have minD : 4 ≤ d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have dH : d*H ≤ n := Nat.div_mul_le_self ..
  have uM : u*M ≤ n := Nat.div_mul_le_self ..
  have nu : n ≤ 2*M*u := calc
    n ≤ (u+1)*M := (Nat.lt_mul_div_succ n mp).le.trans (by dsimp [u];rw [Nat.mul_comm])
    _ ≤ (u+u)*M := Nat.mul_le_mul_right M (by omega)
    _ = _ := by ring
  have floor : d*2^it ≤ D := by
    apply Nat.le_of_mul_le_mul_left (c:=c) _ cp
    calc
      _ = d*H := by dsimp [H];ring
      _ ≤ _ := dH.trans den
  refine ⟨u,d,up,minD,floor,?_⟩
  intro e er
  have five : e ≤ 5*2^it*u := er.trans (by
    calc
      _ ≤ 2^it*(5*u) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  have veto : 8*B*e ≤ d := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      _ ≤ (8*B*(5*2^it*u))*H := Nat.mul_le_mul_right H (Nat.mul_le_mul_left _ five)
      _ = u*M := by dsimp [M];ring
      _ ≤ _ := uM
  have rare : 8*L*r^2 ≤ d := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      _ = (8*r^2*H)*L := by ring
      _ ≤ P*L := Nat.mul_le_mul_right _ (by dsimp [P];omega)
      _ ≤ _ := sparse
  have remove : 2*C*n ≤ K*u := calc
    _ ≤ 2*C*(2*M*u) := Nat.mul_le_mul_left _ nu
    _ ≤ 2*(C+1)*(2*M*u) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [K];ring
  have en : e ≤ n := calc
    _ ≤ 8*B*e := by exact Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d := veto
    _ ≤ n := Nat.div_le_self ..
  have budget : 4*A*(B+K)*X*n*L ≤ u^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=4*M^2) _ (by positivity)
    calc
      _ = n*((16*A*(B+K)*X*M^2)*L) := by ring
      _ ≤ n*(P*L) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (by dsimp [P];omega))
      _ ≤ n*n := Nat.mul_le_mul_left n sparse
      _ ≤ (2*M*u)*(2*M*u) := Nat.mul_le_mul nu nu
      _ = _ := by ring
  refine ⟨veto,rare,remove,?_⟩
  change A*(B+K)*W*(D+e)*L*X ≤ _
  calc
    _ ≤ A*(B+K)*(2*n)*(2*n)*L*X := by gcongr <;> omega
    _ = n*(4*A*(B+K)*X*n*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n budget
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph ToroidalGapMoment
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
def conflicts (E : Finset I) (F : I→Finset V) : Finset (I×I) :=
  (E×ˢE).filter (fun c=> c.1≠c.2 ∧ ¬Disjoint (F c.1) (F c.2))
def isolated (P : Finset I) (F : I→Finset V) :=
  P.filter (fun i=>∀j∈P,i≠j→Disjoint (F i) (F j))
theorem isolated_apart (P : Finset I) (F : I→Finset V) : ∀i∈isolated P F,
    ∀j∈isolated P F,i≠j→Disjoint (F i) (F j) :=
  fun _ hi j hj ne=>(mem_filter.mp hi).2 j (mem_filter.mp hj).1 ne
theorem rejected_card (P : Finset I) (F : I→Finset V) (owner : I→V) :
    (P.image owner\(isolated P F).image owner).card≤(conflicts P F).card := by
  have sub : P.image owner\(isolated P F).image owner⊆(conflicts P F).image (fun z=> owner z.1) := by
    intro v hv
    obtain ⟨hit,no⟩:=mem_sdiff.mp hv
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hit
    have bad : ¬∀j∈P,i≠j→Disjoint (F i) (F j) :=
      fun h=> no (mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩))
    push_neg at bad
    obtain ⟨j,hj,ne,common⟩:=bad
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ne,common⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le
theorem conflicts_bound (E : Finset I) (F : I→Finset V) (r D : ℕ)
    (rank : ∀i∈E,(F i).card ≤ r) (deg : ∀v,degree E F v ≤ D) :
    (conflicts E F).card ≤ E.card*(r*D) := by
  let adj (i:I):=E.filter (fun j=> i≠j ∧ ¬Disjoint (F i) (F j))
  have eq : (conflicts E F).card=∑i∈E,(adj i).card := by simp only [conflicts,card_filter,sum_product,adj]
  have sub (i:I) : adj i⊆(F i).biUnion (fun z=> E.filter (fun j=> z∈F j)) := by
    intro j hj
    obtain ⟨he,_,bad⟩:=mem_filter.mp hj
    obtain ⟨x,hx,hj'⟩:=not_disjoint_iff.mp bad
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨he,hj'⟩⟩
  rw [eq]
  calc
    _ ≤ ∑i∈E,r*D := by
      apply sum_le_sum;intro i hi
      calc
        _ ≤ _ := card_le_card (sub i)
        _ ≤ ∑z∈F i,degree E F z := card_biUnion_le
        _ ≤ ∑_z∈F i,D := sum_le_sum (fun z _=> deg z)
        _ ≤ _ := by simpa using Nat.mul_le_mul_right D (rank i hi)
    _ = _ := by simp
theorem expected_rejected {Ω : Type*} (space : Finset Ω) (law : Ω→ℝ) (non : ∀ω∈space,0 ≤ law ω)
    (E : Finset I) (F : I→Finset V) (owner : I→V)
    (sample : Ω→Finset I) (sub : ∀ω∈space,sample ω⊆E) (p : ℝ)
    (pairs : ∀i∈E,∀j∈E,i≠j→(∑ω∈space,law ω*(if i∈sample ω ∧ j∈sample ω then (1:ℝ) else 0)) ≤ p^2)
    (r D : ℕ) (rank : ∀i∈E,(F i).card ≤ r) (deg : ∀v,degree E F v ≤ D) :
    (∑ω∈space,law ω*(((sample ω).image owner\(isolated (sample ω) F).image owner).card:ℝ))≤
      (E.card:ℝ)*(r:ℝ)*D*p^2 := by
  classical
  let C:=conflicts E F
  have eq (ω:Ω) (h:ω∈space) : conflicts (sample ω) F=C.filter (fun c=> c.1∈sample ω ∧ c.2∈sample ω) := by
    ext c
    simp only [C,conflicts,mem_filter,mem_product]
    exact ⟨fun x=>⟨⟨⟨sub ω h x.1.1,sub ω h x.1.2⟩,x.2⟩,x.1⟩,fun x=>⟨x.2,x.1.2⟩⟩
  calc
    _ ≤ ∑ω∈space,law ω*((conflicts (sample ω) F).card:ℝ) :=
      sum_le_sum fun ω h=> mul_le_mul_of_nonneg_left (by exact_mod_cast rejected_card (sample ω) F owner) (non ω h)
    _ = ∑c∈C,∑ω∈space,law ω*(if c.1∈sample ω ∧ c.2∈sample ω then (1:ℝ) else 0) := by
      rw [sum_comm (s:=C)]
      apply sum_congr rfl;intro ω h
      rw [eq ω h,card_filter,Nat.cast_sum,mul_sum]
      simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    _ ≤ ∑_c∈C,p^2 := by
      apply sum_le_sum;intro c hc
      obtain ⟨mem,ne,_⟩:=mem_filter.mp hc
      exact pairs _ (mem_product.mp mem).1 _ (mem_product.mp mem).2 ne
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have upper : (C.card:ℝ)≤(E.card:ℝ)*(r*D) := by dsimp only [C];exact_mod_cast conflicts_bound E F r D rank deg
      nlinarith only [mul_le_mul_of_nonneg_right upper (sq_nonneg p)]
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
noncomputable def bit (P:Prop) : ℝ := if P then 1 else 0
theorem bit_and (P Q:Prop) : bit (P ∧ Q)=bit P*bit Q := by
  by_cases p:P <;> by_cases q:Q <;> simp [bit,p,q]
noncomputable def bern {J : Type*} [DecidableEq J] (M : Finset J) (p:J→ℝ) (a:Finset J) :=
  (∏i∈a,p i)*∏i∈M\a,(1-p i)
theorem bern_avoids {J : Type*} [DecidableEq J] (M B : Finset J) (sub:B⊆M) (p:J→ℝ) :
    (∑a∈M.powerset,bern M p a*bit (Disjoint a B)) = ∏i∈B,(1-p i) := by
  classical
  let f (i:J):=if i∈B then 0 else p i
  have point (a:Finset J) : bern M p a*bit (Disjoint a B)=
      (∏i∈a,f i)*∏i∈M\a,(1-p i) := by
    by_cases dis:Disjoint a B
    · simp only [bit,if_pos dis,mul_one,bern]
      congr 1
      exact prod_congr rfl (fun i hi=>(if_neg (Finset.disjoint_left.mp dis hi)).symm)
    · obtain ⟨i,hia,hib⟩:=Finset.not_disjoint_iff.mp dis
      have nil : (∏j∈a,f j)=0 := prod_eq_zero hia (if_pos hib)
      simp [bit,dis,nil]
  simp_rw [point]
  rw [←prod_add f (fun i=>1-p i) M]
  have term (i:J) : f i+(1-p i)=if i∈B then 1-p i else 1 := by
    by_cases h:i∈B <;> simp [f,h]
  simp_rw [term]
  rw [←prod_filter]
  have eq : M.filter (fun i=> i∈B)=B := by
    ext i;simp only [mem_filter];exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
  rw [eq]
def inc (E:Finset I) (F:I→Finset V) (x:V) := E.filter (fun a=> x∈F a)
def touch (E:Finset I) (F:I→Finset V) (S:Finset V) := S.biUnion (inc E F)
def exponent (E:Finset I) (F:I→Finset V) (D:ℕ) (S:Finset V) :=
  (touch E F S).card+∑x∈S,(D-(inc E F x).card)
def survives (E:Finset I) (F:I→Finset V) (S:Finset V) (a:Finset I) (b:Finset V) : Prop :=
  Disjoint a (touch E F S) ∧ Disjoint b S
noncomputable def step (E : Finset I) (F : I→Finset V) (U : Finset V) (D:ℕ) (q:ℝ)
    (h:Finset I→Finset V→ℝ) : ℝ :=
  ∑a∈E.powerset,∑b∈U.powerset,bern E (fun _=>1-q) a*
      bern U (fun x=>1-q^(D-(inc E F x).card)) b*h a b
private theorem factor (E : Finset I) (F : I→Finset V) (U : Finset V) (D:ℕ) (q:ℝ)
    (h:Finset I→ℝ) (g:Finset V→ℝ) :
    step E F U D q (fun a b=> h a*g b)=
      (∑a∈E.powerset,bern E (fun _=>1-q) a*h a)*
      ∑b∈U.powerset,bern U (fun x=>1-q^(D-(inc E F x).card)) b*g b := by
  unfold step
  rw [sum_mul]
  apply sum_congr rfl;intro a _
  rw [mul_sum]
  apply sum_congr rfl;intro b _;ring
theorem survive_law (E : Finset I) (F : I→Finset V) (U S : Finset V) (D:ℕ) (q:ℝ) (sub:S⊆U) :
    step E F U D q (fun a b=> bit (survives E F S a b))=q^exponent E F D S := by
  have inside : touch E F S⊆E := by
    intro a ha;obtain ⟨x,_,h⟩:=mem_biUnion.mp ha;exact (mem_filter.mp h).1
  simp only [survives,bit_and]
  rw [factor,bern_avoids E _ inside,bern_avoids U S sub]
  simp only [sub_sub_cancel,prod_const]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [←pow_add];rfl
theorem single_exp (E : Finset I) (F : I→Finset V) (D:ℕ) (x:V) (cap:(inc E F x).card ≤ D) :
    exponent E F D {x}=D := by simp only [exponent,touch,singleton_biUnion,sum_singleton];omega
theorem veto_range (q:ℝ) (q0:0 ≤ q) (q1:q ≤ 1) (D d:ℕ) : 0 ≤ 1-q^(D-d) ∧ 1-q^(D-d) ≤ 1 :=
  ⟨sub_nonneg.mpr (pow_le_one₀ q0 q1),by linarith only [pow_nonneg q0 (D-d)]⟩
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem mass_bern {J : Type*} [DecidableEq J] (M : Finset J) (p:J→ℝ) :
    (∑s∈M.powerset,bern M p s)=1 := by simpa [bit] using bern_avoids M ∅ (empty_subset M) p
theorem nonneg_bern {J : Type*} [DecidableEq J] (M : Finset J) (p:J→ℝ)
    (hp : ∀z,0 ≤ p z ∧ p z ≤ 1) (s:Finset J) : 0 ≤ bern M p s :=
  mul_nonneg (prod_nonneg fun x _=>(hp x).1) (prod_nonneg fun x _=> sub_nonneg.mpr (hp x).2)
theorem edge_marginal (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (h:Finset I→ℝ) :
    step E F U D q (fun a _=> h a)=∑a∈E.powerset,bern E (fun _=>1-q) a*h a := by
  unfold step
  apply sum_congr rfl;intro a _
  rw [←sum_mul,←mul_sum,mass_bern,mul_one]
theorem veto_marginal (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (h:Finset V→ℝ) :
    step E F U D q (fun _ b=> h b)=∑b∈U.powerset,bern U (fun x=>1-q^(D-(inc E F x).card)) b*h b := by
  unfold step
  simp_rw [mul_assoc]
  rw [sum_comm];apply sum_congr rfl;intro b _
  rw [←sum_mul,mass_bern,one_mul]
theorem bern_single {J : Type*} [DecidableEq J] (M:Finset J) (p:J→ℝ) (i:J) (hi:i∈M) :
    (∑a∈M.powerset,bern M p a*bit (i∈a))=p i := by
  have eq (a : Finset J) : bit (i∈a)=1-bit (Disjoint a {i}) := by
    by_cases h:i∈a <;> simp [bit,h]
  simp_rw [eq,mul_sub,mul_one];rw [sum_sub_distrib,mass_bern,bern_avoids _ _ (singleton_subset_iff.mpr hi)]
  simp
theorem bern_pair {J : Type*} [DecidableEq J] (M:Finset J) (p:J→ℝ) (i j:J) (hi:i∈M) (hj:j∈M) (ne:i≠j) :
    (∑a∈M.powerset,bern M p a*bit (i∈a ∧ j∈a))=p i*p j := by
  have eq (a:Finset J) : bit (i∈a ∧ j∈a)=
      1-bit (Disjoint a {i})-bit (Disjoint a {j})+bit (Disjoint a {i,j}) := by
    by_cases x:i∈a <;> by_cases y:j∈a <;> simp [bit,x,y]
  simp_rw [eq,mul_add,mul_sub,mul_one]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,mass_bern,
    bern_avoids _ _ (singleton_subset_iff.mpr hi),bern_avoids _ _ (singleton_subset_iff.mpr hj),
    bern_avoids _ _ (insert_subset hi (singleton_subset_iff.mpr hj))]
  simp [ne];ring
theorem collisions (E:Finset I) (F:I→Finset V) (U:Finset V) (D r:ℕ) (q:ℝ) (q0:0 ≤ q) (q1:q ≤ 1)
    (owner : I→V) (rank : ∀i∈E,(F i).card ≤ r) (deg : ∀v,degree E F v ≤ D) :
    step E F U D q (fun a _=>((a.image owner\(isolated a F).image owner).card:ℝ))≤
      (E.card:ℝ)*(r:ℝ)*D*(1-q)^2 := by
  rw [edge_marginal]
  exact expected_rejected E.powerset (bern E (fun _=>1-q))
    (fun a _=> nonneg_bern E _ (fun _=>⟨sub_nonneg.mpr q1,by linarith only [q0]⟩) a)
    E F owner id (fun a ha=> mem_powerset.mp ha) (1-q)
    (fun i hi j hj ne=> by
      have diff (a:Finset I) : (if i∈id a ∧ j∈id a then (1:ℝ) else 0)=bit (i∈a ∧ j∈a) := by
        by_cases h:i∈a ∧ j∈a <;> simp only [id_eq,bit,if_pos,if_neg,h]
      simp_rw [diff]
      simpa only [pow_two] using (bern_pair E (fun _=>1-q) i j hi hj ne).le)
    r D rank deg
theorem veto_loss (E:Finset I) (F:I→Finset V) (U rows:Finset V) (D e:ℕ) (q:ℝ) (q0:0 ≤ q) (q1:q ≤ 1)
    (inside : rows⊆U) (close : ∀v∈rows,D-(inc E F v).card ≤ e) :
    step E F U D q (fun _ b=>((rows∩b).card:ℝ))≤(rows.card:ℝ)*e*(1-q) := by
  rw [veto_marginal]
  let p (x:V):=1-q^(D-(inc E F x).card)
  have count (b:Finset V) : ((rows∩b).card:ℝ)=∑x∈rows,bit (x∈b) := by
    have eq : rows∩b=rows.filter (fun x=> x∈b) := by ext;simp
    rw [eq,card_filter,Nat.cast_sum]
    apply sum_congr rfl;intro x _
    by_cases hx:x∈b <;> simp only [bit,hx,if_true,if_false,Nat.cast_one,Nat.cast_zero]
  simp_rw [count,mul_sum]
  rw [sum_comm]
  change (∑x∈rows,∑b∈U.powerset,bern U p b*bit (x∈b)) ≤ _
  calc
    _ ≤ ∑_x∈rows,(e:ℝ)*(1-q) := by
      apply sum_le_sum;intro x hx
      rw [bern_single U p x (inside hx)]
      have lin (k:ℕ) : 1-q^k ≤ k*(1-q) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ,Nat.cast_succ]
          have a:=mul_nonneg (sub_nonneg.mpr q1) (sub_nonneg.mpr (pow_le_one₀ q0 q1 : q^k ≤ 1))
          nlinarith only [ih,a]
      exact (lin _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast close x hx) (sub_nonneg.mpr q1))
    _ = _ := by simp [mul_assoc]
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
def avoid (E : Finset I) (F : I→Finset V) (bad : Finset V) := E.filter (fun e=> Disjoint (F e) bad)
theorem prune_bound (E : Finset I) (F : I→Finset V) (bad : Finset V) (x : V) :
    degree E F x ≤ degree (avoid E F bad) F x+∑z∈bad,codegree E F x z := by
  let A:=E.filter (fun e=> x∈F e)
  let B:=(avoid E F bad).filter (fun e=> x∈F e)
  have inc : B⊆A := by
    intro i hi;exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have drop : A\B⊆bad.biUnion (fun z=> E.filter (fun e=> x∈F e ∧ z∈F e)) := by
    intro i hi
    obtain ⟨ai,no⟩:=mem_sdiff.mp hi
    obtain ⟨ei,xi⟩:=mem_filter.mp ai
    have fail : ¬Disjoint (F i) bad := fun h=> no (mem_filter.mpr ⟨mem_filter.mpr ⟨ei,h⟩,xi⟩)
    obtain ⟨z,zi,zb⟩:=not_disjoint_iff.mp fail
    exact mem_biUnion.mpr ⟨z,zb,mem_filter.mpr ⟨ei,xi,zi⟩⟩
  have cap : (A\B).card≤∑z∈bad,codegree E F x z := (card_le_card drop).trans card_biUnion_le
  have eq:=card_sdiff_add_card_eq_card inc
  change A.card ≤ B.card+_
  omega
theorem prune_degrees (S : Frontier I V) (F : I→Finset V) (bad : Finset V) (D a : ℝ) (C : ℕ)
    (upper : ∀x∉bad,(degree S.edges F x:ℝ) ≤ D+a)
    (lower : ∀x∈S.rows,x∉bad → D-a ≤ degree S.edges F x)
    (mixed : ∀x∈S.rows,∀z∈bad,x≠z→codegree S.edges F x z ≤ C)
    (positive : 0 ≤ D+a) :
    degrees F ⟨avoid S.edges F bad,S.rows\bad⟩ D (a+C*bad.card) := by
  constructor
  · intro z
    have small : degree (avoid S.edges F bad) F z ≤ degree S.edges F z :=
      card_le_card (filter_subset_filter _ (filter_subset ..))
    have error : 0≤(C:ℝ)*bad.card := by positivity
    by_cases hz:z∈bad
    · have nil : (avoid S.edges F bad).filter (fun e=> z∈F e)=∅ := filter_eq_empty_iff.mpr
        (fun e he ze=> disjoint_left.mp (mem_filter.mp he).2 ze hz)
      change (((avoid S.edges F bad).filter (fun e=> z∈F e)).card:ℝ) ≤ _
      rw [nil,card_empty,Nat.cast_zero]
      linarith only [positive,error]
    · have rhs:=upper z hz
      exact (by exact_mod_cast small : (degree (avoid S.edges F bad) F z:ℝ) ≤ degree S.edges F z).trans
        (by linarith only [rhs,error])
  · intro z hz
    obtain ⟨row,good⟩:=mem_sdiff.mp hz
    have lost : (∑w∈bad,codegree S.edges F z w) ≤ C*bad.card := calc
      _ ≤ ∑_w∈bad,C := sum_le_sum (fun w hw=> mixed z row w hw (fun eq=> good (eq ▸ hw)))
      _ = _ := by simp [Nat.mul_comm]
    have nn : degree S.edges F z ≤ degree (avoid S.edges F bad) F z+C*bad.card :=
      (prune_bound _ _ _ _).trans (Nat.add_le_add_left lost _)
    have cast : (degree S.edges F z:ℝ) ≤ degree (avoid S.edges F bad) F z+(C:ℝ)*bad.card := by exact_mod_cast nn
    change D-(a+(C:ℝ)*bad.card) ≤ _
    linarith only [lower z row good,cast]
def raw (S : Frontier I V) (F : I→Finset V) (owner : I→V) (a : Finset I) (b : Finset V) : Frontier I V :=
  ⟨avoid S.edges F (a.biUnion F∪b),S.rows\(a.image owner∪b)⟩
def pruned (S : Frontier I V) (F : I→Finset V) (owner : I→V) (a : Finset I) (b Z : Finset V) : Frontier I V :=
  let T:=raw S F owner a b
  ⟨avoid T.edges F Z,T.rows\Z⟩
theorem sampled_step (S : Frontier I V) (F : I→Finset V) (owner : I→V) (a : Finset I) (b Z : Finset V)
    (sub : a⊆S.edges) (owned : ∀i∈S.edges,owner i∈S.rows) :
    Segment owner F S (pruned S F owner a b Z) (isolated a F) := by
  let T:=raw S F owner a b
  have small : isolated a F⊆a := filter_subset ..
  have subset : (pruned S F owner a b Z).edges⊆S.edges :=
    (filter_subset ..).trans (filter_subset ..)
  have subsetR : (pruned S F owner a b Z).rows⊆S.rows := sdiff_subset.trans sdiff_subset
  refine ⟨subset,subsetR,small.trans sub,?_,?_,isolated_apart a F,?_⟩
  · intro x hx;obtain ⟨i,hi,rfl⟩:=mem_image.mp hx;exact owned i (sub (small hi))
  · apply disjoint_left.mpr
    intro x hx hx'
    have live:=(mem_sdiff.mp (mem_sdiff.mp hx').1).2
    exact live (mem_union_left _ (image_subset_image small hx))
  · intro i hi j hj
    have safe:=(mem_filter.mp (mem_filter.mp hj).1).2
    apply disjoint_left.mpr;intro z zi zj
    exact disjoint_left.mp safe zj (mem_union_left _ (mem_biUnion.mpr ⟨i,small hi,zi⟩))
theorem sampled_waste (S : Frontier I V) (F : I→Finset V) (owner : I→V) (a : Finset I) (b Z : Finset V)
    (sub : a⊆S.edges) (owned : ∀i∈S.edges,owner i∈S.rows) :
    dropped owner S (pruned S F owner a b Z) (isolated a F)≤
      (a.image owner\(isolated a F).image owner).card+(S.rows∩b).card+(S.rows∩Z).card := by
  let T:=pruned S F owner a b Z
  let M:=(isolated a F).image owner
  have seg:=sampled_step S F owner a b Z sub owned
  have good : T.rows∪M⊆S.rows := union_subset seg.rows seg.covers
  have total:=card_sdiff_add_card_eq_card good
  rw [card_union_of_disjoint seg.removes.symm] at total
  have cover : S.rows\(T.rows∪M)⊆(a.image owner\M)∪(S.rows∩b)∪(S.rows∩Z) := by
    intro z hz
    obtain ⟨row,away⟩:=mem_sdiff.mp hz
    have no : z∉M := fun h=> away (mem_union_right _ h)
    by_cases hit:z∈a.image owner
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hit,no⟩))
    by_cases veto:z∈b
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨row,veto⟩))
    by_cases bad:z∈Z
    · exact mem_union_right _ (mem_inter.mpr ⟨row,bad⟩)
    exact (away (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨row,by simp [hit,veto]⟩,bad⟩))).elim
  change (S.rows\(T.rows∪M)).card+(T.rows.card+M.card)=S.rows.card at total
  have bd:= (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  change S.rows.card-(T.rows.card+M.card)≤(a.image owner\M).card+_+_
  omega
end ToroidalNibble
namespace ToroidalNibble
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem minimum_bound {Ω : Type*} (space : Finset Ω) (μ φ Z : Ω→ℝ) (K u : ℝ)
    (unit : (∑a∈space,μ a)=1) (prob : ∀a∈space,0 ≤ μ a)
    (non : ∀a∈space,0 ≤ φ a ∧ 0 ≤ Z a) (K0 : 0 ≤ K)
    (avg : (∑a∈space,μ a*(φ a+K*Z a)) ≤ u) :
    ∃a∈space,φ a ≤ u ∧ K*Z a ≤ u := by
  classical
  have ne : space.Nonempty := by
    by_contra! empty
    have nil : space=∅ := by simpa using empty
    simp [nil] at unit
  obtain ⟨a,ha,minimal⟩:=space.exists_min_image (fun x=>φ x+K*Z x) ne
  have best : φ a+K*Z a ≤ u := calc
    _ = (∑x∈space,μ x)*(φ a+K*Z a) := by rw [unit,one_mul]
    _ = _ := sum_mul ..
    _ ≤ _ := sum_le_sum (fun x hx=> mul_le_mul_of_nonneg_left (minimal x hx) (prob x hx))
    _ ≤ _ := avg
  exact ⟨a,ha,by linarith only [best,mul_nonneg K0 (non a ha).2],by linarith only [best,(non a ha).1]⟩
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem inter_inc (E:Finset I) (F:I→Finset V) (x y:V) :
    ((inc E F x)∩inc E F y).card=ToroidalPlacementGraph.codegree E F x y := by
  unfold ToroidalPlacementGraph.codegree
  congr 1;ext e;simp [inc];tauto
theorem touch_union (E:Finset I) (F:I→Finset V) (S T:Finset V) :
    touch E F (S∪T)=touch E F S∪touch E F T := by
  ext e;simp [touch];aesop
theorem survive_union (E:Finset I) (F:I→Finset V) (S T:Finset V) (a:Finset I) (b:Finset V) :
    survives E F (S∪T) a b ↔ survives E F S a b ∧ survives E F T a b := by
  simp only [survives,touch_union,Finset.disjoint_union_right];tauto
theorem exponent_mono (E:Finset I) (F:I→Finset V) (D:ℕ) {S T:Finset V} (sub:S⊆T) :
    exponent E F D S ≤ exponent E F D T := by
  unfold exponent
  apply Nat.add_le_add
  · apply card_le_card;intro e he;obtain ⟨x,hx,hit⟩:=mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨x,sub hx,hit⟩
  · exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=> Nat.zero_le _)
private theorem excess (E:Finset I) (F:I→Finset V) (L:ℕ)
    (code:∀x y:V,x≠y→ToroidalPlacementGraph.codegree E F x y ≤ L) (S:Finset V) :
    (∑x∈S,(inc E F x).card)≤(touch E F S).card+L*S.card^2 := by
  induction S using Finset.induction_on with
  | empty => simp [touch]
  | @insert x S fresh ih =>
    have sub : inc E F x ∩ touch E F S ⊆ S.biUnion (fun y=> inc E F x ∩ inc E F y) := by
      intro e he
      obtain ⟨left,r⟩:=mem_inter.mp he
      obtain ⟨y,hy,right⟩:=mem_biUnion.mp r
      exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨left,right⟩⟩
    have collisions : (inc E F x ∩ touch E F S).card ≤ S.card*L := calc
      _ ≤ _ := card_le_card sub
      _ ≤ ∑y∈S,(inc E F x ∩ inc E F y).card := card_biUnion_le
      _ ≤ ∑_y∈S,L := sum_le_sum (fun y hy=> by rw [inter_inc];exact code x y (fun h=> fresh (h ▸ hy)))
      _ = _ := by simp
    have union:=card_union_add_card_inter (inc E F x) (touch E F S)
    rw [sum_insert fresh,card_insert_of_notMem fresh]
    have add : touch E F (insert x S)=inc E F x∪touch E F S := by simp [touch]
    rw [add]
    nlinarith only [ih,collisions,union,Nat.zero_le (L*S.card),Nat.zero_le L]
theorem exponent_bounds (E:Finset I) (F:I→Finset V) (D L:ℕ) (S:Finset V)
    (cap:∀x∈S,(inc E F x).card ≤ D) (code:∀x y:V,x≠y→ToroidalPlacementGraph.codegree E F x y ≤ L) :
    exponent E F D S ≤ D*S.card ∧ D*S.card ≤ exponent E F D S+L*S.card^2 := by
  have total : (∑x∈S,(D-(inc E F x).card))+(∑x∈S,(inc E F x).card)=D*S.card := by
    rw [←sum_add_distrib]
    calc
      _ = ∑_x∈S,D := sum_congr rfl (fun x hx=> Nat.sub_add_cancel (cap x hx))
      _ = _ := by simp [Nat.mul_comm]
  have low : (touch E F S).card≤∑x∈S,(inc E F x).card := card_biUnion_le
  have high:=excess E F L code S
  dsimp only [exponent];omega
theorem conditional_set (E:Finset I) (F:I→Finset V) (D L:ℕ) (q:ℝ) (qp:0 < q) (q1:q ≤ 1)
    (S:Finset V) (has:S.Nonempty) (cap:∀x∈S,(inc E F x).card ≤ D)
    (code:∀x y:V,x≠y→ToroidalPlacementGraph.codegree E F x y ≤ L) :
    q^(D*(S.card-1)) ≤ q^exponent E F D S/q^D ∧
    q^exponent E F D S/q^D ≤ q^(D*(S.card-1))/q^(L*S.card^2) := by
  have h:=exponent_bounds E F D L S cap code
  have id : D*(S.card-1)+D=D*S.card := by
    rw [←Nat.mul_succ];congr 1;have:=card_pos.mpr has;omega
  constructor
  · apply (le_div_iff₀ (pow_pos qp _)).mpr
    rw [←pow_add,id]
    exact pow_le_pow_of_le_one qp.le q1 h.1
  · apply (div_le_div_iff₀ (pow_pos qp _) (pow_pos qp _)).mpr
    rw [←pow_add,←pow_add,id]
    exact pow_le_pow_of_le_one qp.le q1 h.2
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V J : Type*} [DecidableEq I] [DecidableEq V]
noncomputable def given (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (x:V)
    (h:Finset I→Finset V→ℝ) : ℝ :=
  step E F U D q (fun a b=> bit (survives E F {x} a b)*h a b)/q^D
noncomputable def residual (E:Finset I) (F:I→Finset V) (x:V) (a:Finset I) (b:Finset V) :=
  ((inc E F x).filter (fun e=> survives E F (F e) a b)).card
theorem step_sum (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ)
    (T:Finset J) (h:J→Finset I→Finset V→ℝ) :
    step E F U D q (fun a b=>∑j∈T,h j a b)=∑j∈T,step E F U D q (h j) := by
  simp only [step,mul_sum]
  rw [sum_comm (s:=T) (t:=E.powerset)]
  apply sum_congr rfl;intro a _;rw [sum_comm]
theorem given_sum (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (x:V)
    (T:Finset J) (h:J→Finset I→Finset V→ℝ) :
    given E F U D q x (fun a b=>∑j∈T,h j a b)=∑j∈T,given E F U D q x (h j) := by
  simp only [given,mul_sum];rw [step_sum,sum_div]
theorem given_set (E:Finset I) (F:I→Finset V) (U S:Finset V) (D:ℕ) (q:ℝ) (x:V)
    (hx:x∈S) (sub:S⊆U) :
    given E F U D q x (fun a b=> bit (survives E F S a b))=q^exponent E F D S/q^D := by
  unfold given
  have term (a b) : bit (survives E F {x} a b)*bit (survives E F S a b)=bit (survives E F S a b) := by
    rw [←bit_and,←survive_union,singleton_union,insert_eq_of_mem hx]
  simp_rw [term];rw [survive_law E F U S D q sub]
theorem residual_sum (E:Finset I) (F:I→Finset V) (x:V) (a:Finset I) (b:Finset V) :
    (residual E F x a b:ℝ)=∑e∈inc E F x,bit (survives E F (F e) a b) := by
  simp only [residual,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,bit]
theorem degree_bounds (E:Finset I) (F:I→Finset V) (U:Finset V) (D L r:ℕ) (q:ℝ)
    (qp:0 < q) (q1:q ≤ 1) (x:V) (inside:∀e∈E,F e⊆U) (rank:∀e∈E,(F e).card=r)
    (cap:∀y∈U,(inc E F y).card ≤ D) (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L) :
    let d : ℝ := (inc E F x).card
    let u:=q^(D*(r-1))
    let m:=given E F U D q x (fun a b=>(residual E F x a b:ℝ))
    d*u ≤ m ∧ m ≤ d*(u/q^(L*r^2)) := by
  let J:=inc E F x
  let u:=q^(D*(r-1))
  let h (e:I):=given E F U D q x (fun a b=> bit (survives E F (F e) a b))
  have bounds (e:I) (he:e∈J) : u ≤ h e ∧ h e ≤ u/q^(L*r^2) := by
    obtain ⟨mem,hit⟩:=mem_filter.mp he
    have inU:=inside e mem
    have per:=conditional_set E F D L q qp q1 (F e) ⟨x,hit⟩ (fun y hy=> cap y (inU hy)) code
    rw [rank e mem] at per
    dsimp only [h];rw [given_set E F U (F e) D q x hit inU];exact per
  have ev : given E F U D q x (fun a b=>(residual E F x a b:ℝ))=∑e∈J,h e := by
    simp_rw [residual_sum];exact given_sum ..
  rw [ev]
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=J) (fun e he=>(bounds e he).1)
  · simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=J) (fun e he=>(bounds e he).2)
theorem degree_sq (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (x:V) :
    given E F U D q x (fun a b=>(residual E F x a b:ℝ)^2)=
    ∑e∈inc E F x,∑f∈inc E F x,given E F U D q x (fun a b=> bit (survives E F (F e∪F f) a b)) := by
  have term (a b) : (residual E F x a b:ℝ)^2=
      ∑e∈inc E F x,∑f∈inc E F x,bit (survives E F (F e∪F f) a b) := by
    rw [residual_sum,pow_two,sum_mul]
    apply sum_congr rfl;intro e _
    rw [mul_sum]
    apply sum_congr rfl;intro f _;rw [survive_union,bit_and]
  simp_rw [term,given_sum]
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem law_congr (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ)
    {f g : Finset I→Finset V→ℝ} (eq : ∀a⊆E,∀b⊆U,f a b=g a b) :
    step E F U D q f=step E F U D q g := by
  unfold step
  apply sum_congr rfl;intro a ha
  apply sum_congr rfl;intro b hb
  rw [eq a (mem_powerset.mp ha) b (mem_powerset.mp hb)]
theorem alive_owner (S : Frontier I V) (F : I→Finset V) (owner : I→V)
    (ownership : ∀i∈S.edges,∀x∈S.rows,x∈F i ↔ x=owner i)
    {a : Finset I} (sub : a⊆S.edges) (b : Finset V) {x : V} (hx:x∈S.rows) :
    x∈(raw S F owner a b).rows ↔ survives S.edges F {x} a b := by
  have miss : x∉a.image owner ↔ Disjoint a (inc S.edges F x) := by
    rw [disjoint_left]
    constructor
    · intro no i hi hit
      exact no (mem_image.mpr ⟨i,hi,((ownership i (sub hi) x hx).mp (mem_filter.mp hit).2).symm⟩)
    · intro no hit
      obtain ⟨i,hi,e⟩:=mem_image.mp hit
      exact no hi (mem_filter.mpr ⟨sub hi,(ownership i (sub hi) x hx).mpr e.symm⟩)
  simp only [raw,mem_sdiff,mem_union,not_or,hx,true_and,survives,touch,singleton_biUnion,
    disjoint_singleton_right,miss]
theorem expected_rows (S : Frontier I V) (F : I→Finset V) (owner : I→V) (U : Finset V) (D : ℕ) (q : ℝ)
    (within : S.rows⊆U) (cap : ∀x,degree S.edges F x ≤ D)
    (ownership : ∀i∈S.edges,∀x∈S.rows,x∈F i ↔ x=owner i) :
    step S.edges F U D q (fun a b=>((raw S F owner a b).rows.card:ℝ))=(S.rows.card:ℝ)*q^D := by
  have term (a:Finset I) (sub:a⊆S.edges) (b:Finset V) :
      ((raw S F owner a b).rows.card:ℝ)=∑x∈S.rows,bit (survives S.edges F {x} a b) := by
    have eq : (raw S F owner a b).rows=S.rows.filter (fun x=> survives S.edges F {x} a b) := by
      ext x;by_cases h:x∈S.rows
      · simpa only [mem_filter,h,true_and] using alive_owner S F owner ownership sub b h
      · change (x∈S.rows\(a.image owner∪b)) ↔ _
        simp [h]
    rw [eq,card_filter,Nat.cast_sum]
    simp only [bit,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [law_congr S.edges F U D q (fun a ha b _=> term a ha b),step_sum]
  have one (x:V) (hx:x∈S.rows) :
      step S.edges F U D q (fun a b=> bit (survives S.edges F {x} a b))=q^D := by
    rw [survive_law _ _ _ _ _ _ (singleton_subset_iff.mpr (within hx)),single_exp _ _ _ _ (cap x)]
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul]
theorem choose_outcome (E : Finset I) (F : I→Finset V) (U : Finset V) (D : ℕ) (q K t : ℝ)
    (q0:0 ≤ q) (q1:q ≤ 1) (K0:0 ≤ K) (φ Z : Finset I→Finset V→ℝ)
    (non : ∀a⊆E,∀b⊆U,0 ≤ φ a b ∧ 0 ≤ Z a b)
    (avg : step E F U D q (fun a b=>φ a b+K*Z a b) ≤ t) :
    ∃a⊆E,∃b⊆U,φ a b ≤ t ∧ K*Z a b ≤ t := by
  let space:=E.powerset×ˢU.powerset
  let law (z:Finset I×Finset V):=bern E (fun _=>1-q) z.1 * bern U (fun x=>1-q^(D-(inc E F x).card)) z.2
  have one : (∑z∈space,law z)=1 := by
    simp only [space,law,sum_product,←mul_sum,mass_bern,mul_one]
  have pos (z) (_hz:z∈space) : 0 ≤ law z := mul_nonneg
    (nonneg_bern E _ (fun _=>⟨sub_nonneg.mpr q1,by linarith only [q0]⟩) _)
    (nonneg_bern U _ (fun x=> veto_range q q0 q1 D _) _)
  have get:=minimum_bound space law (fun z=>φ z.1 z.2) (fun z=> Z z.1 z.2) K t one pos
    (fun z hz=> non z.1 (mem_powerset.mp (mem_product.mp hz).1) z.2 (mem_powerset.mp (mem_product.mp hz).2)) K0
    (by simpa only [space,law,sum_product,step] using avg)
  obtain ⟨⟨a,b⟩,mem,good⟩:=get
  exact ⟨a,mem_powerset.mp (mem_product.mp mem).1,b,mem_powerset.mp (mem_product.mp mem).2,good⟩
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
private theorem add_law (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ)
    (f g : Finset I→Finset V→ℝ) :
    step E F U D q (fun a b=> f a b+g a b)=step E F U D q f+step E F U D q g := by
  simp only [step,mul_add,sum_add_distrib]
private theorem scale_law (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q c:ℝ)
    (f : Finset I→Finset V→ℝ) :
    step E F U D q (fun a b=> c*f a b)=c*step E F U D q f := by
  unfold step
  rw [mul_sum];apply sum_congr rfl;intro a _
  rw [mul_sum];apply sum_congr rfl;intro b _;ring
theorem select_round (S:Frontier I V) (F:I→Finset V) (owner:I→V) (U:Finset V)
    (Z:Finset I→Finset V→Finset V) (D r e:ℕ) (q B K Φ:ℝ)
    (q0:0 ≤ q) (q1:q ≤ 1) (B0:0 ≤ B) (K0:0 ≤ K) (tracked:S.rows⊆U)
    (owned : ∀i∈S.edges,owner i∈S.rows) (own : ∀i∈S.edges,∀x∈S.rows,x∈F i ↔ x=owner i)
    (rank : ∀i∈S.edges,(F i).card ≤ r) (cap : ∀v,degree S.edges F v ≤ D)
    (lower : ∀x∈S.rows,D-(inc S.edges F x).card ≤ e)
    (exceptional : step S.edges F U D q (fun a b=>((Z a b).card:ℝ)) ≤ Φ) :
    let cost:=(S.rows.card:ℝ)*q^D + B*((S.edges.card:ℝ)*r*D*(1-q)^2+(S.rows.card:ℝ)*e*(1-q))+(B+K)*Φ
    ∃a⊆S.edges,∃b⊆U,let T:=pruned S F owner a b (Z a b);let M:=isolated a F
      Segment owner F S T M ∧ (T.rows.card:ℝ)+B*dropped owner S T M ≤ cost ∧ K*(Z a b).card ≤ cost := by
  let L (f:Finset I→Finset V→ℝ):=step S.edges F U D q f
  let z (a:Finset I) (b:Finset V):ℝ:=(Z a b).card
  let kept (a:Finset I) (b:Finset V):ℝ:=(raw S F owner a b).rows.card
  let c (a:Finset I) (_b:Finset V):ℝ:=(a.image owner\(isolated a F).image owner).card
  let v (_a:Finset I) (b:Finset V):ℝ:=(S.rows∩b).card
  let φ (a:Finset I) (b:Finset V):=kept a b+B*(c a b+v a b+z a b)
  let cost:=(S.rows.card:ℝ)*q^D + B*((S.edges.card:ℝ)*r*D*(1-q)^2+(S.rows.card:ℝ)*e*(1-q))+(B+K)*Φ
  have leK : L kept=(S.rows.card:ℝ)*q^D := expected_rows S F owner U D q tracked cap own
  have leC : L c≤(S.edges.card:ℝ)*r*D*(1-q)^2 := collisions S.edges F U D r q q0 q1 owner rank cap
  have leV : L v≤(S.rows.card:ℝ)*e*(1-q) := veto_loss S.edges F U S.rows D e q q0 q1 tracked lower
  have leZ : L z ≤ Φ := exceptional
  have avg : L (fun a b=>φ a b+K*z a b) ≤ cost := by
    have split : L (fun a b=>φ a b+K*z a b)=L kept+B*(L c+L v+L z)+K*L z := by
      dsimp only [L,φ];rw [add_law,add_law,scale_law,add_law,add_law,scale_law]
    rw [split,leK]
    dsimp only [cost]
    nlinarith only [mul_le_mul_of_nonneg_left leC B0,mul_le_mul_of_nonneg_left leV B0,
      mul_le_mul_of_nonneg_left leZ B0,mul_le_mul_of_nonneg_left leZ K0]
  obtain ⟨a,ha,b,hb,progress,number⟩:=choose_outcome S.edges F U D q K cost q0 q1 K0 φ z
    (fun a _ b _=> by dsimp only [φ,kept,c,v,z];exact ⟨by positivity,by positivity⟩) avg
  let T:=pruned S F owner a b (Z a b)
  let M:=isolated a F
  refine ⟨a,ha,b,hb,sampled_step S F owner a b (Z a b) ha owned,?_,number⟩
  have lessN : T.rows.card≤(raw S F owner a b).rows.card := card_le_card sdiff_subset
  have less : (T.rows.card:ℝ) ≤ kept a b := by dsimp only [kept];exact_mod_cast lessN
  have ww:=sampled_waste S F owner a b (Z a b) ha owned
  have wz:=(card_le_card (inter_subset_right : S.rows∩Z a b⊆Z a b))
  have waste : (dropped owner S T M:ℝ) ≤ c a b+v a b+z a b := by
    dsimp only [T,M,c,v,z]
    exact_mod_cast ww.trans (Nat.add_le_add_left wz _)
  dsimp only [φ] at progress
  change (T.rows.card:ℝ)+B*dropped owner S T M ≤ cost
  nlinarith only [progress,less,mul_le_mul_of_nonneg_left waste B0]
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
private def overlaps (E:Finset I) (F:I→Finset V) (x:V) (e:I) :=
  (inc E F x).filter (fun f=>∃y∈(F e).erase x,y∈F f)
private theorem overlaps_cap (E:Finset I) (F:I→Finset V) (x:V) (e:I) (L:ℕ)
    (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L) :
    (overlaps E F x e).card≤(F e).card*L := by
  let T:=(F e).erase x
  have sub : overlaps E F x e ⊆ T.biUnion (fun y=> inc E F x∩inc E F y) := by
    intro f hf
    obtain ⟨atX,y,hy,atY⟩:=mem_filter.mp hf
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨atX,mem_filter.mpr ⟨(mem_filter.mp atX).1,atY⟩⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑y∈T,(inc E F x∩inc E F y).card := card_biUnion_le
    _ ≤ ∑_y∈T,L := sum_le_sum (fun y hy=> by rw [inter_inc];exact code x y (mem_erase.mp hy).1.symm)
    _ = T.card*L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L (card_le_card (erase_subset ..))
private theorem regular_pair (E:Finset I) (F:I→Finset V) (x:V) (e f:I)
    (xe:x∈F e) (xf:f∈inc E F x) (off:f∉overlaps E F x e) :
    (F e∩F f)={x} := by
  ext y
  constructor
  · intro h;apply mem_singleton.mpr
    by_contra ne
    exact off (mem_filter.mpr ⟨xf,y,mem_erase.mpr ⟨ne,(mem_inter.mp h).1⟩,(mem_inter.mp h).2⟩)
  · intro h
    have eq:=mem_singleton.mp h
    simpa only [eq,mem_inter] using And.intro xe (mem_filter.mp xf).2
theorem degree_sq_excess (E:Finset I) (F:I→Finset V) (U:Finset V) (D L r:ℕ) (q:ℝ)
    (qp:0 < q) (q1:q ≤ 1) (x:V) (hx:x∈U) (inside:∀e∈E,F e⊆U) (rank:∀e∈E,(F e).card=r)
    (cap:∀y∈U,(inc E F y).card ≤ D) (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L) :
    let d:ℝ:=(inc E F x).card
    let base:=d*q^(D*(r-1))
    given E F U D q x (fun a b=>(residual E F x a b:ℝ)^2)-base^2≤
      d*r*L+d^2*(1/q^(4*L*r^2)-1) := by
  let J:=inc E F x
  let d:ℝ:=J.card
  let u:=q^(D*(r-1))
  let g:=u^2/q^(4*L*r^2)
  let P (e f:I):=given E F U D q x (fun a b=> bit (survives E F (F e∪F f) a b))
  have gp:0 ≤ g:=div_nonneg (sq_nonneg _) (pow_nonneg qp.le _)
  have cmp (e:I) (he:e∈J) (f:I) (hf:f∈J) :
      P e f≤(if f∈overlaps E F x e then 1 else 0)+g := by
    let S:=F e∪F f
    obtain ⟨em,xe⟩:=mem_filter.mp he
    obtain ⟨fm,xf⟩:=mem_filter.mp hf
    have anchor:x∈S:=mem_union_left _ xe
    have covers:S⊆U:=union_subset (inside e em) (inside f fm)
    have prob : P e f=q^exponent E F D S/q^D := given_set E F U S D q x anchor covers
    rw [prob]
    by_cases bad:f∈overlaps E F x e
    · rw [if_pos bad]
      have low:=exponent_mono E F D (singleton_subset_iff.mpr anchor)
      rw [single_exp E F D x (cap x hx)] at low
      have one: q^exponent E F D S/q^D ≤ 1 := (div_le_one (pow_pos qp _)).mpr
        (pow_le_pow_of_le_one qp.le q1 low)
      linarith only [gp,one]
    · rw [if_neg bad,zero_add]
      have counts:=card_union_add_card_inter (F e) (F f)
      rw [regular_pair E F x e f xe hf bad,card_singleton,rank e em,rank f fm] at counts
      change S.card+1=r+r at counts
      have rp:0 < r := (card_pos.mpr ⟨x,xe⟩).trans_eq (rank e em)
      have expId:D*(S.card-1)=(D*(r-1))*2 := by
        rw [show S.card-1=(r-1)*2 by omega];ring
      have maxExp:L*S.card^2 ≤ 4*L*r^2 := calc
        _ ≤ L*((2*r)^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        _ = _ := by ring
      have high:=(conditional_set E F D L q qp q1 S ⟨x,anchor⟩ (fun y hy=> cap y (covers hy)) code).2
      rw [expId,pow_mul] at high
      exact high.trans (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos qp _) (pow_le_pow_of_le_one qp.le q1 maxExp))
  have row (e:I) (he:e∈J) : (∑f∈J,P e f)≤(r:ℝ)*L+d*g := by
    have total:=sum_le_sum (s:=J) (fun f hf=> cmp e he f hf)
    have sub : overlaps E F x e⊆J := filter_subset ..
    have eq : J.filter (fun f=> f∈overlaps E F x e)=overlaps E F x e := by
      ext f;simp only [mem_filter];exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
    rw [sum_add_distrib,←sum_filter,eq,sum_const,sum_const] at total
    simp only [nsmul_eq_mul,mul_one] at total
    have ob:((overlaps E F x e).card:ℝ)≤(r:ℝ)*L := by
      have h:=overlaps_cap E F x e L code
      rw [rank e (mem_filter.mp he).1] at h;exact_mod_cast h
    exact total.trans (add_le_add ob le_rfl)
  have all:=sum_le_sum (s:=J) (fun e he=> row e he)
  simp only [sum_const,nsmul_eq_mul] at all
  have dp:0 ≤ d:=Nat.cast_nonneg _
  have up:0 ≤ u:=pow_nonneg qp.le _
  have usq:u^2 ≤ 1 := pow_le_one₀ up (pow_le_one₀ qp.le q1)
  have coeff:0 ≤ 1/q^(4*L*r^2)-1 :=
    sub_nonneg.mpr ((one_le_div (pow_pos qp _)).mpr (pow_le_one₀ qp.le q1))
  have scal := mul_le_mul_of_nonneg_right usq coeff
  have error:g-u^2 ≤ 1/q^(4*L*r^2)-1 := by
    simpa only [g,div_eq_mul_inv,mul_sub,mul_one,one_mul] using scal
  rw [degree_sq]
  change (∑e∈J,∑f∈J,P e f)-(d*u)^2 ≤ d*r*L+d^2*(1/q^(4*L*r^2)-1)
  change (∑e∈J,∑f∈J,P e f) ≤ d*((r:ℝ)*L+d*g) at all
  nlinarith only [all,mul_le_mul_of_nonneg_left error (sq_nonneg d)]
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
private theorem given_add (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (x:V)
    (f g:Finset I→Finset V→ℝ) :
    given E F U D q x (fun a b=> f a b+g a b)=given E F U D q x f+given E F U D q x g := by
  simp only [given,step,mul_add,sum_add_distrib,add_div]
private theorem given_mul (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (x:V)
    (f:Finset I→Finset V→ℝ) (c:ℝ) :
    given E F U D q x (fun a b=> f a b*c)=given E F U D q x f*c := by
  simp only [given,step,←mul_assoc,←sum_mul];ring
private theorem given_const (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ) (qp:0 < q)
    (x:V) (hx:x∈U) (cap:(inc E F x).card ≤ D) (c:ℝ) :
    given E F U D q x (fun _ _=> c)=c := by
  have unit : given E F U D q x (fun _ _=>1)=1 := by
    simp only [given,mul_one]
    rw [survive_law E F U {x} D q (singleton_subset_iff.mpr hx),single_exp E F D x cap,div_self (pow_pos qp _).ne']
  simpa only [one_mul,unit] using given_mul E F U D q x (fun _ _=>1) c
private theorem given_mono (E:Finset I) (F:I→Finset V) (U:Finset V) (D:ℕ) (q:ℝ)
    (qp:0 ≤ q) (q1:q ≤ 1) (x:V) (f g:Finset I→Finset V→ℝ) (le:∀a b,f a b ≤ g a b) :
    given E F U D q x f ≤ given E F U D q x g := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg qp _)
  apply sum_le_sum;intro a _;apply sum_le_sum;intro b _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ?_ ?_)
  · apply mul_le_mul_of_nonneg_left (le a b)
    unfold bit;split <;> norm_num
  · apply mul_nonneg <;> apply prod_nonneg <;> intro j _
    · exact sub_nonneg.mpr q1
    · linarith only [qp]
  · apply mul_nonneg <;> apply prod_nonneg <;> intro y _
    · exact (veto_range q qp q1 D _).1
    · exact sub_nonneg.mpr (veto_range q qp q1 D _).2
def badDegree (E:Finset I) (F:I→Finset V) (D r:ℕ) (q t:ℝ) (x:V) (a:Finset I) (b:Finset V) : Prop :=
  survives E F {x} a b ∧ t≤|(residual E F x a b:ℝ)-(inc E F x).card*q^(D*(r-1))|
noncomputable def badVertices (E:Finset I) (F:I→Finset V) (W:Finset V) (D r:ℕ) (q t:ℝ)
    (a:Finset I) (b:Finset V) := W.filter (fun x=> badDegree E F D r q t x a b)
theorem bad_one (E:Finset I) (F:I→Finset V) (U:Finset V) (D L r:ℕ) (q t:ℝ)
    (qp:0 < q) (q1:q ≤ 1) (tp:0 < t) (x:V) (hx:x∈U) (inside:∀e∈E,F e⊆U) (rank:∀e∈E,(F e).card=r)
    (cap:∀y∈U,(inc E F y).card ≤ D) (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L) :
    step E F U D q (fun a b=> bit (badDegree E F D r q t x a b))≤
      ((D:ℝ)*r*L+D^2*(1/q^(4*L*r^2)-1))/t^2 := by
  let d:ℝ:=(inc E F x).card
  let k:=d*q^(D*(r-1))
  let X (a:Finset I) (b:Finset V):ℝ:=residual E F x a b
  let G:=given E F U D q x
  let bad (a:Finset I) (b:Finset V):=bit (t≤|X a b-k|)
  have kp:0 ≤ k:=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg qp.le _)
  have kmean : k ≤ G X := (degree_bounds E F U D L r q qp q1 x inside rank cap code).1
  have mom := degree_sq_excess E F U D L r q qp q1 x hx inside rank cap code
  let g:=1/q^(4*L*r^2)-1
  have g0:0 ≤ g:=sub_nonneg.mpr ((one_le_div (pow_pos qp _)).mpr (pow_le_one₀ qp.le q1))
  change G (fun a b=> X a b^2)-k^2 ≤ d*r*L+d^2*g at mom
  have center : G (fun a b=>(X a b-k)^2) ≤ d*r*L+d^2*g := by
    have expand (a b) : (X a b-k)^2=X a b^2+X a b*(-2*k)+k^2 := by ring
    dsimp only [G]
    simp_rw [expand,given_add,given_mul,given_const E F U D q qp x hx (cap x hx)]
    nlinarith only [mom,mul_le_mul_of_nonneg_left kmean kp]
  have per (a b) : bad a b*t^2≤(X a b-k)^2 := by
    by_cases h:t≤|X a b-k|
    · dsimp only [bad,bit];rw [if_pos h,one_mul,←sq_abs (X a b-k)]
      exact pow_le_pow_left₀ tp.le h 2
    · simp only [bad,bit,if_neg h,zero_mul];exact sq_nonneg _
  have cost := (given_mono E F U D q qp.le q1 x _ _ per).trans center
  rw [given_mul] at cost
  have dD : d ≤ D := by dsimp only [d];exact_mod_cast cap x hx
  have Dp : 0 ≤ d:=Nat.cast_nonneg _
  have up := add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dD (Nat.cast_nonneg r)) (Nat.cast_nonneg L))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Dp dD 2) g0)
  have prob : G bad≤((D:ℝ)*r*L+D^2*g)/t^2 := (le_div_iff₀ (pow_pos tp 2)).mpr (cost.trans up)
  have raw : step E F U D q (fun a b=> bit (badDegree E F D r q t x a b))=G bad*q^D := by
    dsimp only [G,given];rw [div_mul_cancel₀ _ (pow_pos qp _).ne']
    simp only [badDegree,bit_and,bad,X,k,d]
  have nn : 0 ≤ G bad := by
    have z:=given_mono E F U D q qp.le q1 x (fun _ _=>0) bad (fun a b=> by dsimp [bad,bit];split <;> norm_num)
    simpa only [given_const E F U D q qp x hx (cap x hx)] using z
  rw [raw]
  exact (mul_le_of_le_one_right nn (pow_le_one₀ qp.le q1)).trans prob
theorem bad_vertex_count (E:Finset I) (F:I→Finset V) (U W:Finset V) (D L r:ℕ) (q t:ℝ)
    (qp:0 < q) (q1:q ≤ 1) (tp:0 < t) (tracked:W⊆U) (inside:∀e∈E,F e⊆U) (rank:∀e∈E,(F e).card=r)
    (cap:∀y∈U,(inc E F y).card ≤ D) (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L) :
    step E F U D q (fun a b=>((badVertices E F W D r q t a b).card:ℝ))≤
      (W.card:ℝ)*(((D:ℝ)*r*L+D^2*(1/q^(4*L*r^2)-1))/t^2) := by
  have tally (a b) : ((badVertices E F W D r q t a b).card:ℝ)=∑x∈W,bit (badDegree E F D r q t x a b) := by
    simp only [badVertices,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,bit]
  simp_rw [tally];rw [step_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=W)
    (fun x hx=> bad_one E F U D L r q t qp q1 tp x (tracked hx) inside rank cap code)
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem survive_avoid (E a : Finset I) (F : I→Finset V) (sub : a⊆E) (b T : Finset V) :
    survives E F T a b ↔ Disjoint T (a.biUnion F∪b) := by
  constructor
  · rintro ⟨edge,veto⟩
    apply disjoint_left.mpr
    intro z tz hz
    rcases mem_union.mp hz with he|hb
    · obtain ⟨i,hi,zi⟩:=mem_biUnion.mp he
      exact disjoint_left.mp edge hi (mem_biUnion.mpr ⟨z,tz,mem_filter.mpr ⟨sub hi,zi⟩⟩)
    · exact disjoint_left.mp veto hb tz
  · intro ok
    constructor
    · apply disjoint_left.mpr
      intro i hi incT
      obtain ⟨z,tz,hz⟩:=mem_biUnion.mp incT
      exact disjoint_left.mp ok tz (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hz).2⟩))
    · exact (ok.mono_right subset_union_right).symm
theorem raw_degree (S : Frontier I V) (F:I→Finset V) (owner:I→V) (x:V) (a:Finset I) (b:Finset V) (sub:a⊆S.edges) :
    degree (raw S F owner a b).edges F x=residual S.edges F x a b := by
  unfold degree residual
  congr 1;ext i
  simp only [raw,avoid,inc,mem_filter,survive_avoid _ a F sub];tauto
theorem next_degrees (S : Frontier I V) (F:I→Finset V) (owner:I→V) (W:Finset V) (D r e C:ℕ) (q t:ℝ)
    (qp:0 < q) (tp:0 < t) (big:1≤(D:ℝ)*q^(D*(r-1))) (tracked:S.rows⊆W)
    (cap:∀x,degree S.edges F x ≤ D) (lower:∀x∈S.rows,D-(inc S.edges F x).card ≤ e)
    (tiny:∀x∉W,degree S.edges F x ≤ 1)
    (mixed:∀x∈S.rows,∀z,x≠z→codegree S.edges F x z ≤ C)
    (ownership:∀i∈S.edges,∀x∈S.rows,x∈F i ↔ x=owner i)
    (a:Finset I) (b:Finset V) (sub:a⊆S.edges) :
    let h:=q^(D*(r-1))
    let Z:=badVertices S.edges F W D r q t a b
    degrees F (pruned S F owner a b Z) ((D:ℝ)*h) (t+e*h+C*Z.card) := by
  let h:=q^(D*(r-1))
  let Z:=badVertices S.edges F W D r q t a b
  let T:=raw S F owner a b
  have hp : 0 ≤ h := pow_nonneg qp.le _
  have e0 : 0≤(e:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hp
  have orig (x:V) : degree T.edges F x ≤ degree S.edges F x := card_le_card (filter_subset_filter _ (filter_subset ..))
  have normal (x:V) (hw:x∈W) (hz:x∉Z) (alive:survives S.edges F {x} a b) :
      |(degree T.edges F x:ℝ)-(degree S.edges F x:ℝ)*h|< t := by
    have no : ¬badDegree S.edges F D r q t x a b := fun n=> hz (mem_filter.mpr ⟨hw,n⟩)
    change |(degree (raw S F owner a b).edges F x:ℝ)-((inc S.edges F x).card:ℝ)*h|< t
    rw [raw_degree S F owner x a b sub]
    exact lt_of_not_ge (fun n=> no ⟨alive,n⟩)
  change degrees F ⟨avoid T.edges F Z,T.rows\Z⟩ _ _
  apply prune_degrees T F Z ((D:ℝ)*h) (t+e*h) C
  · intro x nz
    have d : (degree S.edges F x:ℝ) ≤ D := by exact_mod_cast cap x
    by_cases hw:x∈W
    · by_cases live:survives S.edges F {x} a b
      · have fit:=(abs_lt.mp (normal x hw nz live)).2
        nlinarith only [fit,mul_le_mul_of_nonneg_right d hp,e0]
      · have blocked : x∈a.biUnion F∪b := by
          by_contra no
          exact live ((survive_avoid _ _ F sub _ _).mpr (by simpa using no))
        have nil : T.edges.filter (fun i=> x∈F i)=∅ := filter_eq_empty_iff.mpr
          (fun i hi xi=> disjoint_left.mp (mem_filter.mp hi).2 xi blocked)
        change ((T.edges.filter _).card:ℝ) ≤ _
        rw [nil,card_empty,Nat.cast_zero]
        linarith only [big,tp,e0]
    · have one : (degree T.edges F x:ℝ) ≤ 1 := by exact_mod_cast (orig x).trans (tiny x hw)
      linarith only [one,big,tp,e0]
  · intro x hx good
    have src:x∈S.rows:=(mem_sdiff.mp hx).1
    have alive := (alive_owner S F owner ownership sub b src).mp hx
    have low := (abs_lt.mp (normal x (tracked src) good alive)).1
    have v : D ≤ degree S.edges F x+e := by
      have := lower x src;change D-degree S.edges F x ≤ e at this;omega
    have dhi : (D:ℝ) ≤ degree S.edges F x+e := by exact_mod_cast v
    nlinarith only [low,mul_le_mul_of_nonneg_right dhi hp]
  · intro x hx z _ ne
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (mixed x (mem_sdiff.mp hx).1 z ne)
  · change 0≤(D:ℝ)*h+(t+(e:ℝ)*h)
    linarith only [big,tp,e0]
end ToroidalNibble
namespace ToroidalNibble
open Finset
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem power_loss (q:ℝ) (q0:0 ≤ q) (q1:q ≤ 1) (m:ℕ) : 1-q^m≤(m:ℝ)*(1-q) := by
  induction m with
  | zero=> simp
  | succ m ih=>
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_le_mul_of_nonneg_right (pow_le_one₀ q0 q1 (n:=m)) (sub_nonneg.mpr q1)]
theorem reciprocal_loss (q:ℝ) (qp:0 < q) (q1:q ≤ 1) (m:ℕ) (small:2*(m:ℝ)*(1-q) ≤ 1) :
    1/q^m-1 ≤ 2*(m:ℝ)*(1-q) := by
  let b:=(m:ℝ)*(1-q)
  have bpos:0 ≤ b:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr q1)
  have gap:=power_loss q qp.le q1 m
  change 1-q^m ≤ b at gap
  have half : (1/2:ℝ) ≤ q^m := by dsimp only [b] at gap;linarith only [small,gap]
  have h : 1/q^m ≤ 1+2*b := (div_le_iff₀ (pow_pos qp _)).mpr (by
    nlinarith only [gap,mul_le_mul_of_nonneg_left half bpos])
  dsimp only [b] at h;linarith only [h]
theorem bad_vertex_rate (E:Finset I) (F:I→Finset V) (U W:Finset V) (D L r:ℕ) (q t ξ:ℝ)
    (qp:0 < q) (q1:q ≤ 1) (tp:0 < t) (tracked:W⊆U) (inside:∀e∈E,F e⊆U) (rank:∀e∈E,(F e).card=r)
    (cap:∀y∈U,(inc E F y).card ≤ D) (code:∀y z:V,y≠z→ToroidalPlacementGraph.codegree E F y z ≤ L)
    (small:8*(L:ℝ)*r^2*(1-q) ≤ 1) (activation:(D:ℝ)*(1-q) ≤ ξ) :
    step E F U D q (fun a b=>((badVertices E F W D r q t a b).card:ℝ))≤
      (W.card:ℝ)*((D:ℝ)*L*((r:ℝ)+8*r^2*ξ)/t^2) := by
  have base:=bad_vertex_count E F U W D L r q t qp q1 tp tracked inside rank cap code
  have m : 2*((4*L*r^2:ℕ):ℝ)*(1-q) ≤ 1 := by push_cast;linarith only [small]
  have loss:=reciprocal_loss q qp q1 (4*L*r^2) m
  push_cast at loss
  apply base.trans;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  nlinarith only [mul_le_mul_of_nonneg_left loss (sq_nonneg (D:ℝ)),
    mul_le_mul_of_nonneg_left activation (show 0 ≤ 8*(D:ℝ)*L*r^2 by positivity)]
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem pruned_owners (S:Frontier I V) (F:I→Finset V) (owner:I→V) (a:Finset I) (b Z:Finset V)
    (sub : a⊆S.edges) (inside : ∀i∈S.edges,owner i∈S.rows ∧ owner i∈F i) :
    ∀i∈(pruned S F owner a b Z).edges,owner i∈(pruned S F owner a b Z).rows := by
  intro i hi
  obtain ⟨rawE,fresh⟩:=mem_filter.mp hi
  obtain ⟨orig,clear⟩:=mem_filter.mp rawE
  obtain ⟨row,hit⟩:=inside i orig
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨row,?_⟩,fun z=> disjoint_left.mp fresh hit z⟩
  intro old
  apply disjoint_left.mp clear hit
  rcases mem_union.mp old with covered|veto
  · obtain ⟨j,hj,same⟩:=mem_image.mp covered
    exact mem_union_left _ (mem_biUnion.mpr ⟨j,hj,same ▸ (inside j (sub hj)).2⟩)
  · exact mem_union_right _ veto
theorem round (S:Frontier I V) (F:I→Finset V) (owner:I→V) (U W:Finset V)
    (D r e L C:ℕ) (q t ξ B K:ℝ) (qp:0 < q) (q1:q ≤ 1) (tp:0 < t) (B0:0 ≤ B) (Kp:0 < K)
    (big:1≤(D:ℝ)*q^(D*(r-1))) (rows:S.rows⊆W) (tracked:W⊆U) (inside:∀i∈S.edges,F i⊆U)
    (owned:∀i∈S.edges,owner i∈S.rows) (own:∀i∈S.edges,∀x∈S.rows,x∈F i↔x=owner i)
    (rank:∀i∈S.edges,(F i).card=r) (cap:∀x,degree S.edges F x ≤ D)
    (lower:∀x∈S.rows,D-(inc S.edges F x).card ≤ e) (tiny:∀x∉W,degree S.edges F x ≤ 1)
    (mixed:∀x∈S.rows,∀z,x≠z→codegree S.edges F x z ≤ C)
    (code:∀x y:V,x≠y→codegree S.edges F x y ≤ L)
    (sparse:8*(L:ℝ)*r^2*(1-q) ≤ 1) (activation:(D:ℝ)*(1-q) ≤ ξ) :
    let h:=q^(D*(r-1))
    let Φ:=(W.card:ℝ)*((D:ℝ)*L*((r:ℝ)+8*r^2*ξ)/t^2)
    let cost:=(S.rows.card:ℝ)*q^D+B*((S.edges.card:ℝ)*r*D*(1-q)^2+(S.rows.card:ℝ)*e*(1-q))+(B+K)*Φ
    ∃T M,Segment owner F S T M ∧ (∀i∈T.edges,owner i∈T.rows) ∧
      (T.rows.card:ℝ)+B*dropped owner S T M ≤ cost ∧
      degrees F T ((D:ℝ)*h) (t+e*h+C*(cost/K)) := by
  let Z:=badVertices S.edges F W D r q t
  let h:=q^(D*(r-1))
  let Φ:=(W.card:ℝ)*((D:ℝ)*L*((r:ℝ)+8*r^2*ξ)/t^2)
  let cost:=(S.rows.card:ℝ)*q^D+B*((S.edges.card:ℝ)*r*D*(1-q)^2+(S.rows.card:ℝ)*e*(1-q))+(B+K)*Φ
  have exceptional:=bad_vertex_rate S.edges F U W D L r q t ξ qp q1 tp tracked inside rank (fun x _=> cap x) code sparse activation
  obtain ⟨a,ha,b,_,pack,progress,exc⟩:=
    select_round S F owner U Z D r e q B K Φ qp.le q1 B0 Kp.le (rows.trans tracked) owned own
      (fun i hi=>(rank i hi).le) cap lower exceptional
  let T:=pruned S F owner a b (Z a b)
  let M:=isolated a F
  refine ⟨T,M,pack,pruned_owners S F owner a b (Z a b) ha (fun i hi=>⟨owned i hi,(own i hi _ (owned i hi)).mpr rfl⟩),progress,?_⟩
  change K*((Z a b).card:ℝ) ≤ cost at exc
  have bnd : ((Z a b).card:ℝ) ≤ cost/K := (le_div_iff₀ Kp).mpr (by rw [mul_comm ((Z a b).card:ℝ) K];exact exc)
  have degs:=next_degrees S F owner W D r e C q t qp tp big rows cap lower tiny mixed own a b ha
  have weak:=mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg C)
  change degrees F T ((D:ℝ)*h) (t+e*h+C*(cost/K))
  change degrees F T ((D:ℝ)*h) (t+e*h+C*(Z a b).card) at degs
  constructor
  · intro z;linarith only [degs.1 z,weak]
  · intro z hz;linarith only [degs.2 z hz,weak]
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
theorem owned_edge_count {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S:Frontier I V) (F:I→Finset V) (owner:I→V) (D:ℕ)
    (owned:∀i∈S.edges,owner i∈S.rows ∧ owner i∈F i) (cap:∀x,degree S.edges F x ≤ D) :
    S.edges.card ≤ S.rows.card*D := by
  classical
  have cnt : S.edges.card=∑v∈S.rows,(S.edges.filter (fun i=> owner i=v)).card := by
    simp only [card_filter];rw [sum_comm]
    calc
      S.edges.card=∑_i∈S.edges,1 := by simp
      _ = _ := by apply sum_congr rfl;intro i hi;simp [(owned i hi).1]
  rw [cnt]
  calc
    _ ≤ ∑_x∈S.rows,D := by
      apply sum_le_sum;intro x _
      apply (card_le_card _).trans (cap x)
      intro i hi;obtain ⟨mem,e⟩:=mem_filter.mp hi
      exact mem_filter.mpr ⟨mem,e ▸ (owned i mem).2⟩
    _ = _ := by simp
theorem round_cost (m edges D r e : ℕ) (q ξ B K Φ a : ℝ) (dp:0 < D)
    (q0:0 ≤ q) (q1:q ≤ 1) (ξ0:0 ≤ ξ) (ξ1:ξ ≤ 1) (B0:0 ≤ B)
    (mass:(D:ℝ)*(1-q)=ξ) (count:edges≤ m*D)
    (marks:8*B*r*ξ ≤ 1) (deficit:8*B*e ≤ D) (few:(B+K)*Φ ≤ a) :
    (m:ℝ)*q^D+B*((edges:ℝ)*r*D*(1-q)^2+(m:ℝ)*e*(1-q))+(B+K)*Φ≤(1-ξ/4)*m+a := by
  have bound:=(round_factors D r q ξ q0 q1 ξ0 ξ1 mass).1.2
  have edges' : (edges:ℝ)≤(m:ℝ)*D := by exact_mod_cast count
  have ar : B*(edges:ℝ)*r*D*(1-q)^2≤ m*(B*r*ξ)*ξ := by
    calc
      _ ≤ B*((m:ℝ)*D)*r*D*(1-q)^2 := by
        have h:=mul_le_mul_of_nonneg_right edges' (show 0 ≤ B*(r:ℝ)*D*(1-q)^2 by positivity)
        nlinarith only [h]
      _ = _ := by rw [←mass];ring
  have br := mul_le_mul_of_nonneg_right deficit (show 0≤(m:ℝ)*(1-q) by exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr q1))
  have cr:=mul_le_mul_of_nonneg_right marks (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ξ0)
  have dr:=congrArg ((m:ℝ)*·) mass
  have low:=mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith only [ar,br,cr,dr,low,few]
theorem rebase {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S:Frontier I V) (F:I→Finset V) (D e u : ℕ) (h t:ℝ) (h0:0 ≤ h) (h1:h ≤ 1)
    (fit:degrees F S ((D:ℝ)*h) t) (error:t ≤ e+2*(u:ℝ)) :
    ∃D':ℕ,(D:ℝ)*h ≤ D' ∧ D'≤ D+e+2*u ∧
      (∀x,degree S.edges F x ≤ D') ∧ (∀x∈S.rows,D'-degree S.edges F x ≤ 2*e+4*u+1) := by
  let H:=⌈(D:ℝ)*h⌉₊
  have ceil : (D:ℝ)*h ≤ H := Nat.le_ceil _
  have round : (H:ℝ)<(D:ℝ)*h+1 := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) h0)
  have bound : H ≤ D := Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) D))
  refine ⟨H+e+2*u,?_,by omega,?_,?_⟩
  · exact ceil.trans (by exact_mod_cast (show H ≤ H+e+2*u by omega))
  · intro x
    have upper:=(fit.1 x).trans (add_le_add le_rfl error)
    have ub : (degree S.edges F x:ℝ) ≤ H+e+2*(u:ℝ) := by linarith only [upper,ceil]
    exact_mod_cast ub
  · intro x hx
    have lb:=fit.2 x hx
    have ub : (H:ℝ)+e+2*u ≤ degree S.edges F x+(2*e+4*(u:ℝ)+1) := by linarith only [round,lb,error]
    have nn : H+e+2*u ≤ degree S.edges F x+(2*e+4*u+1) := by exact_mod_cast ub
    omega
end ToroidalNibble
namespace ToroidalNibble
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
theorem iterate_bounded (owner : I→V) (F : I→Finset V) (P : ℕ→Frontier I V→Prop)
    (q a B : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (a0 : 0 ≤ a) (B0 : 0 ≤ B)
    (rounds : ℕ) (step : ∀ j,j < rounds→∀S,P j S→∃T M,P (j+1) T ∧ Segment owner F S T M ∧
      (T.rows.card:ℝ)+B*dropped owner S T M ≤ q*S.rows.card+a)
    (S : Frontier I V) (initial : P 0 S) :
    ∃T M,P rounds T ∧ Segment owner F S T M ∧
      (T.rows.card:ℝ) ≤ q^rounds*S.rows.card+rounds*a ∧
      (T.rows.card:ℝ)+B*dropped owner S T M ≤ S.rows.card+rounds*a := by
  induction rounds with
  | zero =>
    refine ⟨S,∅,initial,⟨Subset.rfl,Subset.rfl,empty_subset _,by simp,by simp,by simp,by simp⟩,?_,?_⟩
    · simp
    · simp [dropped]
  | succ k ih =>
    obtain ⟨T,M,hP,prev,small,loss⟩:=ih (fun j hj=> step j (Nat.lt_succ_of_lt hj))
    obtain ⟨U,L,next,seg,progress⟩:=step k (Nat.lt_succ_self k) T hP
    have ul : 0 ≤ B*(dropped owner T U L :ℝ) := mul_nonneg B0 (Nat.cast_nonneg _)
    refine ⟨U,M∪L,next,append prev seg,?_,?_⟩
    · push_cast;rw [pow_succ]
      have x:=mul_le_mul_of_nonneg_left small q0
      have y:=mul_le_mul_of_nonneg_right q1 (mul_nonneg (Nat.cast_nonneg k) a0)
      nlinarith only [progress,ul,x,y]
    · rw [dropped_add prev seg,Nat.cast_add,Nat.cast_succ]
      nlinarith only [progress,loss,mul_le_mul_of_nonneg_right q1 (Nat.cast_nonneg (α:=ℝ) T.rows.card)]
theorem cover_bounded (owner : I→V) (F : I→Finset V) (P : ℕ→Frontier I V→Prop)
    (q a B : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1) (a0 : 0 ≤ a) (Bp : 0 < B)
    (rounds : ℕ) (step : ∀ j,j < rounds→∀S,P j S→∃T M,P (j+1) T ∧ Segment owner F S T M ∧
      (T.rows.card:ℝ)+B*dropped owner S T M ≤ q*S.rows.card+a)
    (S : Frontier I V) (initial : P 0 S) :
    ∃T M,P rounds T ∧ Segment owner F S T M ∧
      ((S.rows\M.image owner).card:ℝ) ≤ q^rounds*S.rows.card+rounds*a+(S.rows.card+rounds*a)/B := by
  obtain ⟨T,M,hP,seg,shrink,loss⟩:=iterate_bounded owner F P q a B q0 q1 a0 Bp.le rounds step S initial
  refine ⟨T,M,hP,seg,?_⟩
  rw [missed seg,Nat.cast_add]
  apply add_le_add shrink
  apply (le_div_iff₀ Bp).mpr
  nlinarith only [loss,Nat.cast_nonneg (α:=ℝ) T.rows.card]
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
def deficitAt (u : ℕ) : ℕ→ℕ
  | 0=>0
  | j+1=>2*deficitAt u j+4*u+1
theorem deficit_mono (u : ℕ) : Monotone (deficitAt u) :=
  monotone_nat_of_le_succ fun j=> by rw [deficitAt];omega
theorem deficit_size (u j : ℕ) : deficitAt u j+(4*u+1)=2^j*(4*u+1) := by
  induction j with
  | zero=> simp [deficitAt]
  | succ j ih=> rw [deficitAt,pow_succ];nlinarith only [ih]
theorem scheduled (S₀:Frontier I V) (F:I→Finset V) (owner:I→V) (U W:Finset V)
    (n D₀ r L C u it d:ℕ) (ξ B K a:ℝ)
    (xp:0<ξ) (x1:ξ ≤ 1) (B0:0 < B) (Kp:0 < K) (ap:0 ≤ a) (an:a ≤ n) (up:0 < u)
    (minimum:4 ≤ d) (floor:d*2^it ≤ D₀) (slow:(r:ℝ)*ξ ≤ 1/2)
    (coll:8*B*r*ξ ≤ 1) (veto:8*B*(deficitAt u it) ≤ d)
    (rare:8*(L:ℝ)*r^2*ξ ≤ d)
    (remove:2*(C:ℝ)*n ≤ K*u)
    (tail:(B+K)*(W.card:ℝ)*(D₀+deficitAt u it)*L*((r:ℝ)+8*r^2*ξ) ≤ a*(u:ℝ)^2)
    (size:S₀.rows.card ≤ n) (rows:S₀.rows⊆W) (track:W⊆U)
    (inside:∀i∈S₀.edges,F i⊆U) (owned:∀i∈S₀.edges,owner i∈S₀.rows)
    (own:∀i∈S₀.edges,∀x∈S₀.rows,x∈F i↔x=owner i)
    (rank:∀i∈S₀.edges,(F i).card=r) (cap:∀x,degree S₀.edges F x ≤ D₀)
    (start:∀x∈S₀.rows,degree S₀.edges F x=D₀) (tiny:∀x∉W,degree S₀.edges F x ≤ 1)
    (mixed:∀x∈S₀.rows,∀z,x≠z→codegree S₀.edges F x z ≤ C)
    (code:∀x y:V,x≠y→codegree S₀.edges F x y ≤ L) :
    ∃T M,Segment owner F S₀ T M ∧
      ((S₀.rows\M.image owner).card:ℝ)≤(1-ξ/4)^it*S₀.rows.card+it*a+(S₀.rows.card+it*a)/B := by
  let P (j:ℕ) (S:Frontier I V) := S.edges⊆S₀.edges ∧ S.rows⊆S₀.rows ∧
      (∀i∈S.edges,owner i∈S.rows) ∧ ∃D:ℕ,D₀ ≤ 2^j*D ∧ D ≤ D₀+deficitAt u j ∧
        (∀x,degree S.edges F x ≤ D) ∧ (∀x∈S.rows,D-degree S.edges F x ≤ deficitAt u j)
  have initial : P 0 S₀ := by
    refine ⟨Subset.rfl,Subset.rfl,owned,D₀,by simp,by simp [deficitAt],cap,?_⟩
    intro x hx;rw [start x hx];simp [deficitAt]
  have advance : ∀j:ℕ,j < it → ∀S,P j S→∃T M,P (j+1) T ∧ Segment owner F S T M ∧
      (T.rows.card:ℝ)+B*dropped owner S T M≤(1-ξ/4)*S.rows.card+a := by
    intro j hj S inv
    obtain ⟨edges,subrows,parent,D,dmin,dmax,deg,low⟩:=inv
    let e:=deficitAt u j
    have dk : d ≤ D := by
      apply Nat.le_of_mul_le_mul_right (c:=2^j) _ (by positivity)
      calc
        d*2^j ≤ d*2^it := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj.le)
        _ ≤ D₀ := floor
        _ ≤ _ := by simpa only [Nat.mul_comm] using dmin
    have dp : 0 < D := by omega
    have dp' : (4:ℝ) ≤ D := by exact_mod_cast minimum.trans dk
    have de : e ≤ deficitAt u it := deficit_mono u hj.le
    let q:=1-ξ/D
    obtain ⟨qp,q1,act⟩:=activate D ξ dp xp.le (by linarith only [dp',x1])
    let h:=q^(D*(r-1))
    have factors:=round_factors D r q ξ qp.le q1 xp.le x1 act
    have half : 1/2 ≤ h := by
      have r1 : (((r-1:ℕ):ℝ)) ≤ r := by exact_mod_cast Nat.sub_le r 1
      linarith only [factors.2,mul_le_mul_of_nonneg_right r1 xp.le,slow]
    have hp : 0 ≤ h := pow_nonneg qp.le _
    have h1 : h ≤ 1 := pow_le_one₀ qp.le q1
    have big : 1≤(D:ℝ)*h := by nlinarith only [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg D),dp']
    have sD : (d:ℝ) ≤ D := by exact_mod_cast dk
    have eD : (D:ℝ) ≤ D₀+(deficitAt u it:ℕ) := by exact_mod_cast dmax.trans (Nat.add_le_add_left de D₀)
    have sp : 8*(L:ℝ)*r^2*(1-q) ≤ 1 := by
      apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < D by exact_mod_cast dp)).mp
      nlinarith only [rare,sD,congrArg (fun z:ℝ=>8*(L:ℝ)*r^2*z) act]
    have ownS : ∀i∈S.edges,∀x∈S.rows,x∈F i↔x=owner i := fun i hi x hx=> own i (edges hi) x (subrows hx)
    have dec (x y:V) : codegree S.edges F x y ≤ codegree S₀.edges F x y := card_le_card (filter_subset_filter _ edges)
    let Φ:=(W.card:ℝ)*((D:ℝ)*L*((r:ℝ)+8*r^2*ξ)/(u:ℝ)^2)
    let cost:=(S.rows.card:ℝ)*q^D+B*((S.edges.card:ℝ)*r*D*(1-q)^2+(S.rows.card:ℝ)*e*(1-q))+(B+K)*Φ
    have tailD : (B+K)*Φ ≤ a := by
      dsimp only [Φ];rw [←mul_div_assoc,←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0<(u:ℝ)^2)).mpr
      have non : 0≤(B+K)*(W.card:ℝ)*L*((r:ℝ)+8*r^2*ξ) := by positivity
      have mult:=mul_le_mul_of_nonneg_right eD non
      push_cast at mult tail
      nlinarith only [tail,mult]
    have costBound : cost≤(1-ξ/4)*S.rows.card+a := by
      apply round_cost _ _ _ _ _ _ _ _ _ _ _ dp qp.le q1 xp.le x1 B0.le act _ coll _ tailD
      · exact owned_edge_count S F owner D (fun i hi=>⟨parent i hi,(ownS i hi _ (parent i hi)).mpr rfl⟩) deg
      · have ed : (e:ℝ) ≤ deficitAt u it := by exact_mod_cast de
        exact (mul_le_mul_of_nonneg_left ed (by linarith only [B0] : 0 ≤ 8*B)).trans (veto.trans sD)
    obtain ⟨T,M,seg,ownT,progress,good⟩:=
      round S F owner U W D r e L C q u ξ B K qp q1 (by exact_mod_cast up) B0.le Kp big
        (subrows.trans rows) track (fun i hi=> inside i (edges hi)) parent ownS (fun i hi=> rank i (edges hi)) deg low
        (fun x hx=>(card_le_card (filter_subset_filter _ edges)).trans (tiny x hx))
        (fun x hx z ne=>(dec x z).trans (mixed x (subrows hx) z ne))
        (fun x y ne=>(dec x y).trans (code x y ne)) sp act.le
    have countR : (S.rows.card:ℝ) ≤ n := by exact_mod_cast (card_le_card subrows).trans size
    have high : cost ≤ 2*n := by
      nlinarith only [costBound,countR,an,mul_nonneg xp.le (Nat.cast_nonneg (α:=ℝ) S.rows.card)]
    have clean : (C:ℝ)*(cost/K) ≤ u := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ Kp).mpr
      nlinarith only [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) C),remove]
    obtain ⟨D',newFloor,newCap,ub,lb⟩:=rebase T F D e u h _ hp h1 good
      (by nlinarith only [clean,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) e)])
    refine ⟨T,M,⟨seg.edges.trans edges,seg.rows.trans subrows,ownT,D',?_,?_,ub,lb⟩,seg,progress.trans costBound⟩
    · have prev : D ≤ 2*D' := by
        have a : (D:ℝ) ≤ 2*D' := by nlinarith only [newFloor,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg D)]
        exact_mod_cast a
      exact dmin.trans (by simpa only [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left (2^j) prev)
    · change D'≤ D₀+(2*e+4*u+1)
      change D ≤ D₀+e at dmax
      omega
  obtain ⟨T,M,_,pack,fit⟩:=cover_bounded owner F P (1-ξ/4) a B (by linarith only [x1]) (by linarith only [xp])
    ap B0 it advance S₀ initial
  exact ⟨T,M,pack,fit⟩
end ToroidalNibble
namespace ToroidalNibble
open Finset ToroidalPlacementGraph
universe u v
theorem near_cover_ratio (r C b c : ℕ) (bp : 0 < b) (cp : 0 < c) :
    ∃P N : ℕ, 0 < P ∧ ∀{I : Type u} {V : Type v} [DecidableEq I] [DecidableEq V] (S : Frontier I V) (F : I→Finset V) (owner:I→V) (U W : Finset V)
      (n D L : ℕ), N ≤ n → n ≤ c*D → D ≤ n → P*L ≤ n → W.card ≤ 2*n →
      S.rows.card ≤ n → S.rows⊆W → W⊆U → (∀i∈S.edges,F i⊆U) →
      (∀i∈S.edges,owner i∈S.rows) →
      (∀i∈S.edges,∀x∈S.rows,x∈F i↔x=owner i) →
      (∀i∈S.edges,(F i).card=r) → (∀x,degree S.edges F x ≤ D) →
      (∀x∈S.rows,degree S.edges F x=D) → (∀x∉W,degree S.edges F x ≤ 1) →
      (∀x∈S.rows,∀z,x≠z→codegree S.edges F x z ≤ C) →
      (∀x y:V,x≠y→codegree S.edges F x y ≤ L) →
      ∃T M,Segment owner F S T M ∧ b*(S.rows\M.image owner).card ≤ n := by
  obtain ⟨B,A,it,ξ,Bp,Ap,xp,x1,slow,coll,acc⟩:=accuracy b r bp
  obtain ⟨P,N,K,Pp,Kp,params⟩:=scales r C c it A B cp Ap Bp
  refine ⟨P,N,Pp,?_⟩
  intro I V _ _ S F owner U W n D L large den cap rare watch size rows track inside owned own rank deg start tiny mixed code
  obtain ⟨u,d,up,minimum,floor,fits⟩:=params n D L W.card large den cap watch rare
  let e:=deficitAt u it
  have emax : e ≤ 2^it*(4*u+1) := by have eq:=deficit_size u it;dsimp [e];omega
  obtain ⟨veto,gaps,remove,tail⟩:=fits e emax
  obtain ⟨a0,an,budget⟩:=acc n S.rows.card size
  have Kn : (0:ℝ) < K := by exact_mod_cast Kp
  have An : (0:ℝ) < A := by exact_mod_cast Ap
  have bpos : (0:ℝ) < B := by exact_mod_cast Bp
  have rare' : 8*(L:ℝ)*r^2*ξ ≤ d := calc
    _ ≤ 8*(L:ℝ)*r^2 := by simpa using mul_le_mul_of_nonneg_left x1 (show (0:ℝ) ≤ 8*L*r^2 by positivity)
    _ ≤ _ := by exact_mod_cast gaps
  have rhs : (B+K:ℝ)*W.card*(D+e)*L*((r:ℝ)+8*r^2*ξ)≤(n:ℝ)/A*(u:ℝ)^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ An).mpr
    have mono : (r:ℝ)+8*r^2*ξ ≤ r+8*r^2 := by
      linarith only [mul_le_mul_of_nonneg_left x1 (show 0 ≤ 8*(r:ℝ)^2 by positivity)]
    have h : (A:ℝ)*(B+K)*W.card*(D+e)*L*(r+8*r^2) ≤ (n:ℝ)*u^2 := by exact_mod_cast tail
    calc
      _ = (A:ℝ)*(B+K)*W.card*(D+e)*L*((r:ℝ)+8*r^2*ξ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left mono (by positivity)).trans h
  obtain ⟨T,M,pack,miss⟩:=scheduled S F owner U W n D r L C u it d ξ B K ((n:ℝ)/A)
    xp x1 bpos Kn a0 an up minimum floor slow coll (by exact_mod_cast veto) rare' (by exact_mod_cast remove) rhs
    size rows track inside owned own rank deg start tiny mixed code
  refine ⟨T,M,pack,?_⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left miss (Nat.cast_nonneg (α:=ℝ) b)).trans budget
end ToroidalNibble
namespace ToroidalDominoBoard
open Finset ToroidalDomino ToroidalNibble ToroidalNibbleBoard ToroidalPlacementGraph
variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
theorem expand_anchors (A : G→Finset G) (g d : G) (starts rows : Finset G) (h : G→G)
    (separated : ∀a∈starts,a+d∉starts)
    (allowed : ∀i∈rows,∀w∈components (A i) g d (h i),legal d starts w)
    (apart : ∀i∈rows,∀j∈rows,i≠j→∀x:G,
      x-h i∈anchors (A i) g d → x-h j∉anchors (A j) g d) :
    ∀i∈rows,∀j∈rows,i≠j→∀x∈A i,∀y∈A j,x+h i≠y+h j := by
  apply ToroidalDomino.expand A rows g d starts separated h allowed
  intro i hi j hj ne
  apply disjoint_left.mpr;intro w wi wj
  exact apart i hi j hj ne (pos w) ((locate ..).mpr ⟨w,wi,rfl⟩) ((locate ..).mpr ⟨w,wj,rfl⟩)
theorem matchGood (R b c : ℕ) (rp:0 < R) (bp:0 < b) (cp:0 < c) :
    ∃P N:ℕ,0 < P ∧ ∀{G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
      (A O : G→Finset G) (good starts : Finset G) (g d : G) (D : ℕ),
      N ≤ Fintype.card G → Fintype.card G ≤ c*D → D ≤ Fintype.card G →
      (∀i∈good,(A i).card ≤ R) → (∀i∈good,(O i).card=D) →
      (∀a∈starts,a+d∉starts) →
      (∀i∈good,∀a∈O i,∀w∈components (A i) g d a,legal d starts w) →
      (∀w:G⊕G,(∑i∈good,((O i).filter (fun a=> w∈components (A i) g d a)).card) ≤ D) →
      (∀e:G,e≠0→P*residual A g d e ≤ Fintype.card G) →
      ∃kept⊆good,∃h:G→G, b*(good\kept).card ≤ Fintype.card G ∧
      (∀i∈kept,h i∈O i) ∧ ∀i∈kept,∀j∈kept,i≠j→∀x∈A i,∀y∈A j,x+h i≠y+h j := by
  classical
  obtain ⟨P,N,pp,get⟩:=near_cover_ratio.{0,0} (R+2) R b c bp cp
  refine ⟨P,N+R*P,pp,?_⟩
  intro G _ _ _ A O good starts g d D big den high small regular separated allowed cap rare
  let n:=Fintype.card G
  let L:=n/P
  let B (i:G):=anchors (A i) g d
  have rl : R ≤ L := (Nat.le_div_iff_mul_le pp).mpr (by dsimp [n];omega)
  have gap (x y:G) (ne:x≠y) : (∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ L := by
    apply (gap_bound A g d x y ne).trans
    apply (Nat.le_div_iff_mul_le pp).mpr
    rw [Nat.mul_comm];exact rare _ (sub_ne_zero.mpr ne.symm)
  have dp : 0 < D := by
    by_contra! co
    have hd : D=0 := by omega
    have impossible:=Fintype.card_pos (α:=G)
    simp [hd] at den
  have facts:=prepare B O good D R L dp rp rl
    (fun i hi=>(card_le_card (anchors_subset (A i) g d)).trans (small i hi)) regular
    (capacity A O good starts g d D allowed cap) gap
  obtain ⟨T,M,step,miss⟩:=get (front good O) (pad (R+2) B) owner (allSites (R+2) B O good)
    (watch good) n D L (by dsimp [n];omega) den high
    (by simpa only [L,Nat.mul_comm P] using Nat.div_mul_le_self n P)
    facts.tracked facts.size facts.rows facts.track facts.inside facts.owned facts.own facts.rank
    facts.cap facts.start facts.tiny facts.mixed facts.code
  rw [missed_card] at miss
  let kept:=M.image Prod.fst
  have getA (i:G) (hi:i∈kept) : ∃a,(i,a)∈M := by
    obtain ⟨⟨j,a⟩,ha,eq⟩:=mem_image.mp hi
    exact ⟨a,by simpa [←eq] using ha⟩
  let h (i:G):=if v:∃a,(i,a)∈M then v.choose else 0
  have chosen (i:G) (hi:i∈kept) : (i,h i)∈M := by
    dsimp [h];rw [dif_pos (getA i hi)];exact (getA i hi).choose_spec
  have goodH (i:G) (hi:i∈kept) : i∈good ∧ h i∈O i := (mem_filter.mp (step.chosen (chosen i hi))).2
  refine ⟨kept,fun i hi=>(goodH i hi).1,h,miss,fun i hi=>(goodH i hi).2,?_⟩
  apply expand_anchors A g d starts kept h separated
    (fun i hi=> allowed i (goodH i hi).1 (h i) (goodH i hi).2)
  intro i hi j hj ne x hx hy
  have first : outV x∈pad (R+2) B (i,h i) := (left_mem ..).mpr ((mem_out ..).mpr hx)
  have second : outV x∈pad (R+2) B (j,h j) := (left_mem ..).mpr ((mem_out ..).mpr hy)
  exact disjoint_left.mp (step.apart _ (chosen i hi) _ (chosen j hj) (fun eq=> ne (congrArg Prod.fst eq))) first second
end ToroidalDominoBoard
namespace ToroidalDominoBoard
open Finset ToroidalDomino
variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
theorem finishReserved (A O V : G→Finset G) (medium good kept H U : Finset G)
    (R b : ℕ) (bp : 0 < b) (kg : kept⊆good) (gm : good⊆medium) (h : G→G)
    (miss : b*(good\kept).card ≤ Fintype.card G)
    (small : ∀i∈medium,(A i).card ≤ R) (chosen : ∀i∈kept,h i∈O i)
    (apart : ∀i∈kept,∀j∈kept,i≠j→∀x∈A i,∀y∈A j,x+h i≠y+h j)
    (outside : ∀i∈good,∀a∈O i,∀x∈A i,x+a∉U∪H)
    (inside : ∀i∈medium,∀a∈V i,∀x∈A i,x+a∈U\H)
    (room : ∀i∈medium,((medium\good).card+Fintype.card G/b)*R^2<(V i).card) :
    ∃f:G→G,(∀i∈kept,f i=h i) ∧ (∀i∈medium,∀x∈A i,x+f i∉H) ∧
      ∀i∈medium,∀j∈medium,i≠j→∀x∈A i,∀y∈A j,x+f i≠y+f j := by
  classical
  let left:=medium\kept
  have sub : left⊆medium := sdiff_subset
  have cnt : (good\kept).card ≤ Fintype.card G/b :=
    (Nat.le_div_iff_mul_le bp).mpr (by simpa only [Nat.mul_comm b] using miss)
  have bound : left.card≤(medium\good).card+Fintype.card G/b := calc
    _ ≤ ((medium\good)∪(good\kept)).card := by
      apply card_le_card;intro i hi
      by_cases yes:i∈good
      · exact mem_union_right _ (mem_sdiff.mpr ⟨yes,(mem_sdiff.mp hi).2⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨sub hi,yes⟩)
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_left cnt _)
  obtain ⟨a,av,sep⟩:=ToroidalReserve.complete left A V R (fun i hi=> small i (sub hi)) (fun i hi=>
    (Nat.mul_le_mul_right _ ((Nat.sub_le left.card 1).trans bound)).trans_lt (room i (sub hi)))
  let f (i:G):=if i∈kept then h i else a i
  refine ⟨f,fun i hi=> by simp [f,hi],?_,?_⟩
  · intro i hi x hx
    by_cases which:i∈kept
    · rw [show f i=h i by simp [f,which]]
      exact fun clash=> outside i (kg which) _ (chosen i which) x hx (mem_union_right _ clash)
    · rw [show f i=a i by simp [f,which]]
      exact (mem_sdiff.mp (inside i hi _ (av i (mem_sdiff.mpr ⟨hi,which⟩)) x hx)).2
  · intro i hi j hj ne x hx y hy
    by_cases ki:i∈kept <;> by_cases kj:j∈kept
    · simpa [f,ki,kj] using apart i ki j kj ne x hx y hy
    · simp only [f,if_pos ki,if_neg kj];intro eq
      apply outside i (kg ki) _ (chosen i ki) x hx
      exact mem_union_left _ (eq.symm ▸ (mem_sdiff.mp (inside j hj _ (av j (mem_sdiff.mpr ⟨hj,kj⟩)) y hy)).1)
    · simp only [f,if_neg ki,if_pos kj];intro eq
      apply outside j (kg kj) _ (chosen j kj) y hy
      exact mem_union_left _ (eq ▸ (mem_sdiff.mp (inside i hi _ (av i (mem_sdiff.mpr ⟨hi,ki⟩)) x hx)).1)
    · simpa [f,ki,kj] using sep i (mem_sdiff.mpr ⟨hi,ki⟩) j (mem_sdiff.mpr ⟨hj,kj⟩) ne x hx y hy
theorem place (R b c : ℕ) (rp:0 < R) (bp:0 < b) (cp:0 < c) :
    ∃P N:ℕ,0 < P ∧ ∀{G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
      (A O V : G→Finset G) (medium good starts H U : Finset G) (g d : G) (D : ℕ),
      N ≤ Fintype.card G → Fintype.card G ≤ c*D → D ≤ Fintype.card G → good⊆medium →
      (∀i∈medium,(A i).card ≤ R) → (∀i∈good,(O i).card=D) → (∀a∈starts,a+d∉starts) →
      (∀i∈good,∀a∈O i,∀w∈components (A i) g d a,legal d starts w) →
      (∀w:G⊕G,(∑i∈good,((O i).filter (fun a=> w∈components (A i) g d a)).card) ≤ D) →
      (∀e:G,e≠0→P*residual A g d e ≤ Fintype.card G) →
      (∀i∈good,∀a∈O i,∀x∈A i,x+a∉U∪H) →
      (∀i∈medium,∀a∈V i,∀x∈A i,x+a∈U\H) →
      (∀i∈medium,((medium\good).card+Fintype.card G/b)*R^2<(V i).card) →
      ∃f:G→G,(∀i∈medium,∀x∈A i,x+f i∉H) ∧
      ∀i∈medium,∀j∈medium,i≠j→∀x∈A i,∀y∈A j,x+f i≠y+f j := by
  obtain ⟨P,N,pp,pack⟩:=matchGood R b c rp bp cp
  refine ⟨P,N,pp,?_⟩
  intro G _ _ _ A O V medium good starts H U g d D big dense cap sub small widths sep ok
    degree gaps outside inside room
  obtain ⟨kept,kg,h,miss,cho,apart⟩:=pack A O good starts g d D big dense cap
    (fun i hi=> small i (sub hi)) widths sep ok degree gaps
  obtain ⟨f,_,clear,distinct⟩:=finishReserved A O V medium good kept H U R b bp kg sub h
    miss small cho apart outside inside room
  exact ⟨f,clear,distinct⟩
end ToroidalDominoBoard
namespace ToroidalNibbleExplicit
noncomputable def activation (r B : ℕ) : ℝ := 1/(8*(B:ℝ)*(r+1))
def H (c it : ℕ) := c*2^it
def M (c it B : ℕ) := 40*B*2^it*H c it
def K (C c it B : ℕ) := 4*(C+1)*M c it B
def P (r C c it A B : ℕ) := 1+8*r^2*H c it+16*A*(B+K C c it B)*(r+8*r^2)*(M c it B)^2
def N (c it B : ℕ) := 4*H c it+M c it B
def B (b : ℕ) := 8*b
def A (b it : ℕ) := B b*(it+1)
noncomputable def Enough (b r it : ℕ) : Prop :=
  (1-activation r (B b)/4)^it < 1/(B b:ℝ)
def factor (r C c b it : ℕ) := P r C c it (A b it) (B b)
def onset (c b it : ℕ) := N c it (B b)
end ToroidalNibbleExplicit
namespace ToroidalNibbleExplicit
theorem accuracy_at (b r it : ℕ) (bp : 0 < b) (givenRound : Enough b r it) :
    let B := ToroidalNibbleExplicit.B b
    let A := ToroidalNibbleExplicit.A b it
    let ξ := activation r B
    0 < B ∧ 0 < A ∧ 0<ξ ∧ ξ ≤ 1 ∧
      (r:ℝ)*ξ ≤ 1/2 ∧ 8*(B:ℝ)*r*ξ ≤ 1 ∧
      ∀ n m : ℕ, m ≤ n →
        let a : ℝ := (n:ℝ)/A
        0 ≤ a ∧ a ≤ n ∧ (b:ℝ)*((1-ξ/4)^it*m+it*a+(m+it*a)/B) ≤ n := by
  let B := 8*b
  have Bpos : 0 < B := Nat.mul_pos (by decide) bp
  have Bp : 0<(B:ℝ) := by exact_mod_cast Bpos
  have B1 : 1≤(B:ℝ) := by exact_mod_cast (show 1 ≤ B from Bpos)
  let ξ : ℝ := 1/(8*(B:ℝ)*(r+1))
  have den : 0<8*(B:ℝ)*(r+1) := by positivity
  have base : (r:ℝ)+1≤(B:ℝ)*(r+1) :=
    le_mul_of_one_le_left (by positivity) B1
  have xp : 0<ξ := one_div_pos.mpr den
  have x1 : ξ ≤ 1 := (div_le_one den).mpr (by nlinarith only [base,Nat.cast_nonneg (α:=ℝ) r])
  have slow : (r:ℝ)*ξ ≤ 1/2 := by
    change (r:ℝ)*(1/(8*(B:ℝ)*(r+1))) ≤ 1/2
    rw [←div_eq_mul_one_div]
    apply (div_le_iff₀ den).mpr
    nlinarith only [base,Nat.cast_nonneg (α:=ℝ) r]
  have coll : 8*(B:ℝ)*r*ξ ≤ 1 := by
    change 8*(B:ℝ)*r*(1/(8*(B:ℝ)*(r+1))) ≤ 1
    rw [←div_eq_mul_one_div]
    apply (div_le_one den).mpr
    nlinarith only [Bp]
  let q := 1-ξ/4
  have q1 : q<1 := by dsimp only [q];linarith only [xp]
  have hit : q^it<1/(B:ℝ) := givenRound
  let A := B*(it+1)
  have Apos : 0 < A := Nat.mul_pos Bpos (Nat.succ_pos _)
  have Ap : 0<(A:ℝ) := by exact_mod_cast Apos
  have A1 : 1≤(A:ℝ) := by exact_mod_cast (show 1 ≤ A from Apos)
  refine ⟨Bpos,Apos,xp,x1,slow,coll,?_⟩
  intro n m hmn
  let a : ℝ := (n:ℝ)/A
  have np := Nat.cast_nonneg (α:=ℝ) n
  have mp := Nat.cast_nonneg (α:=ℝ) m
  have mn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have ap : 0 ≤ a := div_nonneg np Ap.le
  have an : a ≤ n := (div_le_iff₀ Ap).mpr (le_mul_of_one_le_right np A1)
  refine ⟨ap,an,?_⟩
  have first : (B:ℝ)*q^it*m ≤ n := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ Bp).mp hit.le) mp
    nlinarith only [h,mn]
  have scale : (B:ℝ)*it ≤ A := by
    have h : B*it ≤ A := Nat.mul_le_mul_left B (Nat.le_succ _)
    exact_mod_cast h
  have second : (B:ℝ)*it*a ≤ n :=
    (mul_le_mul_of_nonneg_right scale ap).trans_eq (mul_div_cancel₀ _ Ap.ne')
  have third : (it:ℝ)*a ≤ n := by
    have h:=le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) it) ap) B1
    linarith only [h,show (B:ℝ)*(it*a) ≤ n by simpa only [mul_assoc] using second]
  have fourth : (B:ℝ)*((m+it*a)/B) ≤ 2*n := by
    rw [mul_div_cancel₀ _ Bp.ne']
    linarith only [mn,third]
  have norm : (B:ℝ)=8*(b:ℝ) := by simp [B]
  change (b:ℝ)*(q^it*m+it*a+(m+it*a)/B) ≤ n
  calc
    _ ≤ 4*(n:ℝ)/8 := by
      let z : ℝ := (m+it*a)/B
      change (B:ℝ)*z ≤ 2*n at fourth
      change (b:ℝ)*(q^it*m+it*a+z) ≤ 4*(n:ℝ)/8
      rw [norm] at first second fourth
      nlinarith only [first,second,fourth]
    _ ≤ _ := by linarith only [np]
end ToroidalNibbleExplicit
namespace ToroidalNibbleExplicit
theorem scales_at (r C c it A B : ℕ) (cp : 0 < c) (ap : 0 < A) (bp : 0 < B) :
    let P := ToroidalNibbleExplicit.P r C c it A B
    let N := ToroidalNibbleExplicit.N c it B
    let K := ToroidalNibbleExplicit.K C c it B
    0 < P ∧ 0 < K ∧ ∀n D L W : ℕ, N ≤ n → n ≤ c*D → D ≤ n → W ≤ 2*n → P*L ≤ n →
    ∃u d : ℕ, 0 < u ∧ 4 ≤ d ∧ d*2^it ≤ D ∧
      ∀e:ℕ,e ≤ 2^it*(4*u+1) →
      8*B*e ≤ d ∧ 8*L*r^2 ≤ d ∧ 2*C*n ≤ K*u ∧
      A*(B+K)*W*(D+e)*L*(r+8*r^2) ≤ n*u^2 := by
  let H:=c*2^it
  let M:=40*B*2^it*H
  let K:=4*(C+1)*M
  let X:=r+8*r^2
  let P:=1+8*r^2*H+16*A*(B+K)*X*M^2
  have hp : 0 < H := by dsimp [H];positivity
  have mp : 0 < M := by dsimp [M];positivity
  have posP : 0 < P := by dsimp only [P];omega
  have posK : 0 < K := by dsimp only [K];positivity
  refine ⟨posP,posK,?_⟩
  intro n D L W large den cap tracked sparse
  change 4*H+M ≤ n at large
  change P*L ≤ n at sparse
  let u:=n/M
  let d:=n/H
  have up : 0 < u := (Nat.le_div_iff_mul_le mp).mpr (by simpa using (show M ≤ n by omega))
  have minD : 4 ≤ d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have dH : d*H ≤ n := Nat.div_mul_le_self ..
  have uM : u*M ≤ n := Nat.div_mul_le_self ..
  have nu : n ≤ 2*M*u := calc
    n ≤ (u+1)*M := (Nat.lt_mul_div_succ n mp).le.trans (by dsimp [u];rw [Nat.mul_comm])
    _ ≤ (u+u)*M := Nat.mul_le_mul_right M (by omega)
    _ = _ := by ring
  have floor : d*2^it ≤ D := by
    apply Nat.le_of_mul_le_mul_left (c:=c) _ cp
    calc
      _ = d*H := by dsimp [H];ring
      _ ≤ _ := dH.trans den
  refine ⟨u,d,up,minD,floor,?_⟩
  intro e er
  have five : e ≤ 5*2^it*u := er.trans (by
    calc
      _ ≤ 2^it*(5*u) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring)
  have veto : 8*B*e ≤ d := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      _ ≤ (8*B*(5*2^it*u))*H := Nat.mul_le_mul_right H (Nat.mul_le_mul_left _ five)
      _ = u*M := by dsimp [M];ring
      _ ≤ _ := uM
  have rare : 8*L*r^2 ≤ d := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    calc
      _ = (8*r^2*H)*L := by ring
      _ ≤ P*L := Nat.mul_le_mul_right _ (by dsimp [P];omega)
      _ ≤ _ := sparse
  have remove : 2*C*n ≤ K*u := calc
    _ ≤ 2*C*(2*M*u) := Nat.mul_le_mul_left _ nu
    _ ≤ 2*(C+1)*(2*M*u) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp [K];ring
  have en : e ≤ n := calc
    _ ≤ 8*B*e := by exact Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ d := veto
    _ ≤ n := Nat.div_le_self ..
  have budget : 4*A*(B+K)*X*n*L ≤ u^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=4*M^2) _ (by positivity)
    calc
      _ = n*((16*A*(B+K)*X*M^2)*L) := by ring
      _ ≤ n*(P*L) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (by dsimp [P];omega))
      _ ≤ n*n := Nat.mul_le_mul_left n sparse
      _ ≤ (2*M*u)*(2*M*u) := Nat.mul_le_mul nu nu
      _ = _ := by ring
  refine ⟨veto,rare,remove,?_⟩
  change A*(B+K)*W*(D+e)*L*X ≤ _
  calc
    _ ≤ A*(B+K)*(2*n)*(2*n)*L*X := by gcongr <;> omega
    _ = n*(4*A*(B+K)*X*n*L) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n budget
end ToroidalNibbleExplicit
namespace ToroidalNibbleExplicit
open Finset ToroidalPlacementGraph ToroidalNibble
universe u v
theorem cover (r C b c it : ℕ) (bp : 0 < b) (cp : 0 < c) (givenRound : Enough b r it) :
    let P := factor r C c b it
    let N := onset c b it
    0 < P ∧ ∀{I : Type u} {V : Type v} [DecidableEq I] [DecidableEq V] (S : Frontier I V) (F : I→Finset V) (owner:I→V) (U W : Finset V)
      (n D L : ℕ), N ≤ n → n ≤ c*D → D ≤ n → P*L ≤ n → W.card ≤ 2*n →
      S.rows.card ≤ n → S.rows⊆W → W⊆U → (∀i∈S.edges,F i⊆U) →
      (∀i∈S.edges,owner i∈S.rows) →
      (∀i∈S.edges,∀x∈S.rows,x∈F i↔x=owner i) →
      (∀i∈S.edges,(F i).card=r) → (∀x,degree S.edges F x ≤ D) →
      (∀x∈S.rows,degree S.edges F x=D) → (∀x∉W,degree S.edges F x ≤ 1) →
      (∀x∈S.rows,∀z,x≠z→codegree S.edges F x z ≤ C) →
      (∀x y:V,x≠y→codegree S.edges F x y ≤ L) →
      ∃T M,Segment owner F S T M ∧ b*(S.rows\M.image owner).card ≤ n := by
  let B := ToroidalNibbleExplicit.B b
  let A := ToroidalNibbleExplicit.A b it
  let ξ := activation r B
  let K := ToroidalNibbleExplicit.K C c it B
  obtain ⟨Bp,Ap,xp,x1,slow,coll,acc⟩:=accuracy_at b r it bp givenRound
  obtain ⟨Pp,Kp,params⟩:=scales_at r C c it A B cp Ap Bp
  refine ⟨Pp,?_⟩
  intro I V _ _ S F owner U W n D L large den cap rare watch size rows track inside owned own rank deg start tiny mixed code
  obtain ⟨u,d,up,minimum,floor,fits⟩:=params n D L W.card large den cap watch rare
  let e:=deficitAt u it
  have emax : e ≤ 2^it*(4*u+1) := by have eq:=deficit_size u it;dsimp [e];omega
  obtain ⟨veto,gaps,remove,tail⟩:=fits e emax
  obtain ⟨a0,an,budget⟩:=acc n S.rows.card size
  have Kn : (0:ℝ) < K := by exact_mod_cast Kp
  have An : (0:ℝ) < A := by exact_mod_cast Ap
  have bpos : (0:ℝ) < B := by exact_mod_cast Bp
  have rare' : 8*(L:ℝ)*r^2*ξ ≤ d := calc
    _ ≤ 8*(L:ℝ)*r^2 := by simpa using mul_le_mul_of_nonneg_left x1 (show (0:ℝ) ≤ 8*L*r^2 by positivity)
    _ ≤ _ := by exact_mod_cast gaps
  have rhs : (B+K:ℝ)*W.card*(D+e)*L*((r:ℝ)+8*r^2*ξ)≤(n:ℝ)/A*(u:ℝ)^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ An).mpr
    have mono : (r:ℝ)+8*r^2*ξ ≤ r+8*r^2 := by
      linarith only [mul_le_mul_of_nonneg_left x1 (show 0 ≤ 8*(r:ℝ)^2 by positivity)]
    have h : (A:ℝ)*(B+K)*W.card*(D+e)*L*(r+8*r^2) ≤ (n:ℝ)*u^2 := by exact_mod_cast tail
    calc
      _ = (A:ℝ)*(B+K)*W.card*(D+e)*L*((r:ℝ)+8*r^2*ξ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left mono (by positivity)).trans h
  obtain ⟨T,M,pack,miss⟩:=scheduled S F owner U W n D r L C u it d ξ B K ((n:ℝ)/A)
    xp x1 bpos Kn a0 an up minimum floor slow coll (by exact_mod_cast veto) rare' (by exact_mod_cast remove) rhs
    size rows track inside owned own rank deg start tiny mixed code
  refine ⟨T,M,pack,?_⟩
  exact_mod_cast (mul_le_mul_of_nonneg_left miss (Nat.cast_nonneg (α:=ℝ) b)).trans budget
end ToroidalNibbleExplicit
namespace ToroidalFourLarge
open Finset ToroidalNibble ToroidalNibbleBoard ToroidalPlacementGraph ToroidalNibbleExplicit
theorem match_at (R b c it : ℕ) (rp:0 < R) (bp:0 < b) (cp:0 < c) (rounds:Enough b (R+2) it) :
    let P:=factor (R+2) R c b it
    let N:=onset c b it+R*P
    0 < P ∧ ∀{G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
      (A B O F : G→Finset G) (good : Finset G) (D : ℕ),
      N ≤ Fintype.card G → Fintype.card G ≤ c*D → D ≤ Fintype.card G →
      (∀i∈good,(A i).card ≤ R) → (∀i∈good,(O i).card=D) →
      (∀i∈good,B i⊆A i) →
      (∀p q:G,p≠q→Disjoint (F p) (F q)) →
      (∀i∈good,∀a∈O i,∀x∈A i,∃z∈B i,x+a∈F (z+a)) →
      (∀x:G,(∑i∈good,((O i).filter (fun a=> x-a∈B i)).card) ≤ D) →
      (∀x y:G,x≠y→P*(∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ Fintype.card G) →
      ∃kept⊆good,∃h:G→G, b*(good\kept).card ≤ Fintype.card G ∧
      (∀i∈kept,h i∈O i) ∧ ∀i∈kept,∀j∈kept,i≠j→∀x∈A i,∀y∈A j,x+h i≠y+h j := by
  classical
  let P:=factor (R+2) R c b it
  let N:=onset c b it
  obtain ⟨pp,get⟩:=ToroidalNibbleExplicit.cover.{0,0} (R+2) R b c it bp cp rounds
  refine ⟨pp,?_⟩
  intro G _ _ _ A B O F good D big den high small regular sub separated covers cap rare
  change N+R*P ≤ Fintype.card G at big
  let n:=Fintype.card G
  let L:=n/P
  have posP : 0 < P := pp
  have rl : R ≤ L := (Nat.le_div_iff_mul_le posP).mpr (by change R*P ≤ Fintype.card G;omega)
  have gap (x y:G) (ne:x≠y) : (∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ L := by
    apply (Nat.le_div_iff_mul_le pp).mpr
    rw [Nat.mul_comm];exact rare x y ne
  have dp : 0 < D := by
    by_contra! co
    have hd : D=0 := by omega
    have impossible:=Fintype.card_pos (α:=G)
    simp [hd] at den
  have facts:=prepare B O good D R L dp rp rl
    (fun i hi=>(card_le_card (sub i hi)).trans (small i hi)) regular cap gap
  obtain ⟨T,M,step,miss⟩:=get (front good O) (pad (R+2) B) owner (allSites (R+2) B O good)
    (watch good) n D L (by dsimp [n];omega) den high
    (by change P*(n/P) ≤ n;rw [Nat.mul_comm];exact Nat.div_mul_le_self n P)
    facts.tracked facts.size facts.rows facts.track facts.inside facts.owned facts.own facts.rank
    facts.cap facts.start facts.tiny facts.mixed facts.code
  rw [missed_card] at miss
  let kept:=M.image Prod.fst
  have getA (i:G) (hi:i∈kept) : ∃a,(i,a)∈M := by
    obtain ⟨⟨j,a⟩,ha,eq⟩:=mem_image.mp hi
    exact ⟨a,by simpa [←eq] using ha⟩
  let h (i:G):=if v:∃a,(i,a)∈M then v.choose else 0
  have chosen (i:G) (hi:i∈kept) : (i,h i)∈M := by
    dsimp [h];rw [dif_pos (getA i hi)];exact (getA i hi).choose_spec
  have goodH (i:G) (hi:i∈kept) : i∈good ∧ h i∈O i := (mem_filter.mp (step.chosen (chosen i hi))).2
  refine ⟨kept,fun i hi=>(goodH i hi).1,h,miss,fun i hi=>(goodH i hi).2,?_⟩
  intro i hi j hj ne x hx y hy collision
  obtain ⟨u,hu,hux⟩:=covers i (goodH i hi).1 _ (goodH i hi).2 x hx
  obtain ⟨v,hv,hvy⟩:=covers j (goodH j hj).1 _ (goodH j hj).2 y hy
  have centers : u+h i=v+h j := by
    by_contra different
    exact disjoint_left.mp (separated _ _ different) hux (collision.symm ▸ hvy)
  have atI : outV (u+h i)∈pad (R+2) B (i,h i) :=
    (left_mem ..).mpr ((mem_out ..).mpr (by simpa using hu))
  have atJ : outV (u+h i)∈pad (R+2) B (j,h j) := by
    rw [centers]
    exact (left_mem ..).mpr ((mem_out ..).mpr (by simpa using hv))
  exact disjoint_left.mp (step.apart _ (chosen i hi) _ (chosen j hj)
    (fun eq=> ne (congrArg Prod.fst eq))) atI atJ
theorem place_at (R b c it : ℕ) (rp:0 < R) (bp:0 < b) (cp:0 < c) (rounds:Enough b (R+2) it) :
    let P:=factor (R+2) R c b it
    let N:=onset c b it+R*P
    0 < P ∧ ∀{G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
      (A B O V F : G→Finset G) (medium good H U : Finset G) (D : ℕ),
      N ≤ Fintype.card G → Fintype.card G ≤ c*D → D ≤ Fintype.card G → good⊆medium →
      (∀i∈medium,(A i).card ≤ R) → (∀i∈good,(O i).card=D) → (∀i∈good,B i⊆A i) →
      (∀p q:G,p≠q→Disjoint (F p) (F q)) →
      (∀i∈good,∀a∈O i,∀x∈A i,∃z∈B i,x+a∈F (z+a)) →
      (∀x:G,(∑i∈good,((O i).filter (fun a=> x-a∈B i)).card) ≤ D) →
      (∀x y:G,x≠y→P*(∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ Fintype.card G) →
      (∀i∈good,∀a∈O i,∀x∈A i,x+a∉U∪H) →
      (∀i∈medium,∀a∈V i,∀x∈A i,x+a∈U\H) →
      (∀i∈medium,((medium\good).card+Fintype.card G/b)*R^2<(V i).card) →
      ∃f:G→G,(∀i∈medium,∀x∈A i,x+f i∉H) ∧
      ∀i∈medium,∀j∈medium,i≠j→∀x∈A i,∀y∈A j,x+f i≠y+f j := by
  obtain ⟨pp,pack⟩:=match_at R b c it rp bp cp rounds
  refine ⟨pp,?_⟩
  intro G _ _ _ A B O V F medium good H U D big dense cap sub small widths bs sep covers
    degree gaps outside inside room
  obtain ⟨kept,kg,h,miss,cho,apart⟩:=pack A B O F good D big dense cap
    (fun i hi=> small i (sub hi)) widths bs sep covers degree gaps
  obtain ⟨f,_,clear,distinct⟩:=ToroidalDominoBoard.finishReserved A O V medium good kept H U R b bp kg sub h
    miss small cho apart outside inside room
  exact ⟨f,clear,distinct⟩
end ToroidalFourLarge
namespace ToroidalArbitraryRoute
open ToroidalNibbleExplicit
noncomputable def tol (σ κ : ℝ) : ℝ := σ*κ/8
noncomputable def degree (σ κ : ℝ) (n : ℕ) : ℕ := ⌊(1-σ)*κ*n⌋₊
theorem width_of_rate {σ κ : ℝ} (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ)
    (n old : ℕ) (π q : ℝ) (balance : q*π = κ) (prob : 0 ≤ q ∧ q ≤ 1)
    (count : (1-σ/4)*(n:ℝ)*π-tol σ κ*n ≤ old) :
    (degree σ κ n:ℝ)+2*(tol σ κ*n) ≤ old*q := by
  have nn := Nat.cast_nonneg (α := ℝ) n
  have ep : 0 < tol σ κ := by unfold tol; positivity
  have dk : (degree σ κ n:ℝ) ≤ (1-σ)*κ*n := Nat.floor_le
    (mul_nonneg (mul_nonneg (by linarith only [sl]) kp.le) nn)
  have weighted := mul_le_mul_of_nonneg_right count prob.1
  have error := mul_le_mul_of_nonneg_left prob.2 (mul_nonneg ep.le nn)
  have id := congrArg (fun z : ℝ => (1-σ/4)*n*z) balance
  dsimp only [tol] at *
  nlinarith only [weighted,error,dk,id,mul_nonneg (mul_nonneg sp.le kp.le) nn]
theorem cap_of_rate {σ κ : ℝ} (n : ℕ) (big : 1 ≤ tol σ κ*n) :
    (1-2*σ)*κ*n ≤ (degree σ κ n:ℝ)-tol σ κ*n := by
  have floor : (1-σ)*κ*n < (degree σ κ n:ℝ)+1 := Nat.lt_floor_add_one _
  dsimp only [tol] at *
  nlinarith only [big,floor]
theorem reserve_of_rate {σ κ : ℝ} (sl : σ ≤ 1/8) (kp : 0 < κ)
    (m n : ℕ) (π : ℝ) (count : (1-σ/4)*(n:ℝ)*π-tol σ κ*n ≤ m) (low : κ ≤ π) :
    κ*(n:ℝ)/2 ≤ m := by
  have nn := Nat.cast_nonneg (α := ℝ) n
  have h := mul_le_mul_of_nonneg_left low
    (mul_nonneg (show 0 ≤ 1-σ/4 by linarith only [sl]) nn)
  have z := mul_le_mul_of_nonneg_right sl (mul_nonneg kp.le nn)
  dsimp only [tol] at *
  nlinarith only [h,z,count,mul_nonneg kp.le nn]
theorem reserve_room {κ : ℝ} (n b R j v : ℕ) (np : 0 < n)
    (br : 4*(R:ℝ)^2 < (b:ℝ)*κ) (lost : b*j ≤ n) (free : κ*(n:ℝ)/2 ≤ v) :
    (j+n/b)*R^2 < v := by
  have lt := mul_lt_mul_of_pos_right br (show 0 < (n:ℝ) by exact_mod_cast np)
  have up := mul_le_mul_of_nonneg_left free (Nat.cast_nonneg (α:=ℝ) b)
  have strict : 2*(R:ℝ)^2*n < (b:ℝ)*v := by nlinarith only [lt,up]
  have natStrict : 2*R^2*n < b*v := by exact_mod_cast strict
  have part : b*(n/b) ≤ n := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self n b
  apply Nat.lt_of_mul_lt_mul_left (a:=b)
  calc
    b*((j+n/b)*R^2) = (b*j+b*(n/b))*R^2 := by ring
    _ ≤ (n+n)*R^2 := Nat.mul_le_mul_right _ (Nat.add_le_add lost part)
    _ = 2*R^2*n := by ring
    _ < b*v := natStrict
private theorem degree_bounds {σ κ : ℝ} (sl : σ ≤ 1/8) (sp : 0 < σ) (kp : 0 < κ)
    (k1 : κ ≤ 1) (b n : ℕ) (bk : 4 ≤ (b:ℝ)*κ) (side : 4 ≤ κ*n) :
    n ≤ b*degree σ κ n ∧ degree σ κ n ≤ n := by
  have nn := Nat.cast_nonneg (α:=ℝ) n
  have fup : (degree σ κ n : ℝ) ≤ (1-σ)*κ*n := Nat.floor_le
    (mul_nonneg (mul_nonneg (by linarith only [sl]) kp.le) nn)
  have fdown : (1-σ)*κ*n < (degree σ κ n : ℝ)+1 := Nat.lt_floor_add_one _
  have small := mul_le_mul_of_nonneg_right sl (mul_nonneg kp.le nn)
  have low : κ*n/2 ≤ (degree σ κ n : ℝ) := by nlinarith only [fdown,small,side]
  have up : (degree σ κ n : ℝ) ≤ n := by
    nlinarith only [fup,mul_nonneg (mul_nonneg sp.le kp.le) nn,mul_le_mul_of_nonneg_right k1 nn]
  have scaled := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) b)
  have gain := mul_le_mul_of_nonneg_right bk nn
  have dense : (n:ℝ) ≤ (b:ℝ)*degree σ κ n := by nlinarith only [scaled,gain,nn]
  exact ⟨by exact_mod_cast dense, by exact_mod_cast up⟩
theorem parameters (R : ℕ) (σ κ : ℝ) (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) :
    ∃ b it N : ℕ, 0 < b ∧ Enough b (R+2) it ∧ 4*(R:ℝ)^2 < (b:ℝ)*κ ∧
    ∀ n ≥ N, 0 < n ∧ onset b b it + R*factor (R+2) R b b it ≤ n ∧
      n ≤ b*degree σ κ n ∧ degree σ κ n ≤ n ∧ 1 ≤ tol σ κ*n ∧
      tol σ κ*n ≤ (degree σ κ n:ℝ) ∧ 6*(n:ℝ)^3 < (tol σ κ*n)^4 := by
  have ep : 0 < tol σ κ := by unfold tol; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt ((4*(R:ℝ)^2+4)/κ)
  have enough := (div_lt_iff₀ kp).mp hb
  have bpos : 0 < (b:ℝ) := (show 0 < (4*(R:ℝ)^2+4)/κ by positivity).trans hb
  have bp : 0 < b := by exact_mod_cast bpos
  have bB : 0 < B b := Nat.mul_pos (by decide : 0 < 8) bp
  have realB : 0 < (B b:ℝ) := by exact_mod_cast bB
  have xp : 0 < activation (R+2) (B b) := by unfold activation; positivity
  obtain ⟨it,rounds⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr realB)
    (show 1-activation (R+2) (B b)/4 < 1 by linarith only [xp])
  let Nmatch := onset b b it + R*factor (R+2) R b b it
  obtain ⟨m,hm⟩ := exists_nat_gt (6/(tol σ κ)^4 + 1/(tol σ κ) + 4/κ)
  refine ⟨b,it,Nmatch+m+1,bp,rounds,by linarith only [enough],?_⟩
  intro n hn
  have np : 0 < n := by omega
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have high := hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega))
  have non1 : 0 ≤ 6/(tol σ κ)^4 := by positivity
  have non2 : 0 ≤ 1/(tol σ κ) := by positivity
  have non3 : 0 ≤ 4/κ := by positivity
  have big : 1 ≤ tol σ κ*n := by
    rw [mul_comm]; exact (div_le_iff₀ ep).mp (by linarith only [high,non1,non3])
  have sk : 4 ≤ κ*n := by
    rw [mul_comm]; exact (div_le_iff₀ kp).mp (by linarith only [high,non1,non2])
  have deg := degree_bounds sl sp kp k1 b n (by nlinarith only [enough,sq_nonneg (R:ℝ)]) sk
  have margin : 0 ≤ (1-2*σ)*κ*n := mul_nonneg
    (mul_nonneg (by linarith only [sl]) kp.le) nr.le
  have low := cap_of_rate n big
  have lev : tol σ κ*n ≤ (degree σ κ n:ℝ) := by linarith only [low,margin]
  have mom : 6 < n*(tol σ κ)^4 := (div_lt_iff₀ (pow_pos ep 4)).mp
    (by linarith only [high,non2,non3])
  have scaled := mul_lt_mul_of_pos_right mom (pow_pos nr 3)
  exact ⟨np,show Nmatch ≤ n by omega,deg.1,deg.2,big,lev,by nlinarith only [scaled]⟩
end ToroidalArbitraryRoute
namespace ToroidalTwoGiant
theorem from_square (w a C s n:ℕ) (mass:a^2 ≤ C*(s+1)*n) (room:C*w^2*(s+1) ≤ n) : w*a ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    (w*a)^2 = w^2*a^2 := mul_pow ..
    _ ≤ w^2*(C*(s+1)*n) := Nat.mul_le_mul_left _ mass
    _ = (C*w^2*(s+1))*n := by ring
    _ ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n room
end ToroidalTwoGiant
namespace ToroidalArbitraryRoute
theorem limits_of_constants (E W T C b P : ℕ) (wp : 0 < W) (σ κ e : ℝ)
    (sp : 0 < σ) (kp : 0 < κ) (ep : 0 < e) :
    ∃ F N : ℕ, 0 < F ∧ ∀ n s : ℕ, N ≤ n → F*(s+1) ≤ n →
    2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*(64*(W:ℝ))^2)) ≤ 1/4 ∧
    ∀ V : ℕ, V ≤ C*(s+1)*n →
      (∀ j : ℕ, j^2 ≤ E*V → b*j ≤ n) ∧
      (∀ g : ℕ, g^2 ≤ V → P*g ≤ n) ∧
      ∀ v : ℝ, v*(σ*κ*n)^2 ≤ (n:ℝ)*T*((W:ℝ)^2)*V → 4*v ≤ e*n/64 := by
  let u := σ*κ
  have up : 0 < u := mul_pos sp kp
  have den : 0 < e*u^2 := mul_pos ep (pow_pos up 2)
  obtain ⟨f,hf⟩ := exists_nat_gt ((256*(T:ℝ)*(W:ℝ)^2*C)/(e*u^2))
  obtain ⟨N,tail⟩ := ToroidalFiniteWindow.palette_tail_eventually (64*(W:ℝ)) e
    (by exact mul_pos (by norm_num) (by exact_mod_cast wp)) ep
  let F := 1+f+E*C*b^2+C*P^2
  refine ⟨F,N+1,by dsimp only [F]; omega,?_⟩
  intro n s hn hs
  have np : 0 < n := by omega
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have budget (a : ℕ) (ha : a ≤ F) : a*(s+1) ≤ n := (Nat.mul_le_mul_right _ ha).trans hs
  refine ⟨tail n (by omega),?_⟩
  intro V hV
  refine ⟨?_,?_,?_⟩
  · intro j hj
    apply ToroidalTwoGiant.from_square b j (E*C) s n
    · simpa only [Nat.mul_assoc] using hj.trans (Nat.mul_le_mul_left E hV)
    · exact budget _ (by dsimp only [F]; omega)
  · intro g hg
    exact ToroidalTwoGiant.from_square P g C s n (hg.trans hV) (budget _ (by dsimp only [F]; omega))
  · intro v var
    have cap : (V:ℝ) ≤ (C:ℝ)*((s:ℝ)+1)*n := by exact_mod_cast hV
    have scaled := mul_le_mul_of_nonneg_left cap
      (show 0 ≤ (n:ℝ)*T*(W:ℝ)^2 by positivity)
    change v*(u*n)^2 ≤ (n:ℝ)*T*(W:ℝ)^2*V at var
    have reduced : v*u^2 ≤ (T:ℝ)*(W:ℝ)^2*C*((s:ℝ)+1) := by
      apply le_of_mul_le_mul_right (a:=(n:ℝ)^2) _ (pow_pos nr 2)
      nlinarith only [var,scaled]
    have coeff := (div_lt_iff₀ den).mp hf
    have amplify := mul_le_mul_of_nonneg_right coeff.le (show 0 ≤ (s:ℝ)+1 by positivity)
    have paid : (f:ℝ)*((s:ℝ)+1) ≤ n := by exact_mod_cast budget f (by dsimp only [F]; omega)
    have pay := mul_le_mul_of_nonneg_right paid den.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
    apply le_of_mul_le_mul_right (a:=u^2) _ (pow_pos up 2)
    nlinarith only [reduced,amplify,pay]
end ToroidalArbitraryRoute
namespace ToroidalCirclePrice
open Finset
def gaps (A : Finset ℕ) := A.offDiag.image (fun p=> Nat.dist p.1 p.2)
end ToroidalCirclePrice
namespace ToroidalUnitCompression
open Finset Fin.NatCast Fin.CommRing
private theorem centered {n : ℕ} [NeZero n] (x y : Fin n) (R : ℕ) (pos : 0 < R)
    (same : x.val/R=y.val/R) : (x-y+((R-1:ℕ):Fin n)).val < 2*R-1 := by
  let d := x.val%R+(R-1)-y.val%R
  have xsum := Nat.mod_add_div x.val R
  have ysum := Nat.mod_add_div y.val R
  have xm := Nat.mod_lt x.val pos
  have ym := Nat.mod_lt y.val pos
  rw [same] at xsum
  have total : x.val+(R-1)=y.val+d := by dsimp only [d]; omega
  have eq : x+((R-1:ℕ):Fin n)=y+(d:Fin n) := by
    simpa only [Nat.cast_add,Fin.cast_val_eq_self] using congrArg (fun k:ℕ=>(k:Fin n)) total
  have move : x-y+((R-1:ℕ):Fin n)=(d:Fin n) := by
    calc x-y+((R-1:ℕ):Fin n)=x+((R-1:ℕ):Fin n)-y := by abel
         _=(d:Fin n) := by rw [eq]; abel
  rw [move,Fin.val_natCast]
  apply (Nat.mod_le _ _).trans_lt
  dsimp only [d]; omega
end ToroidalUnitCompression
namespace ToroidalCirclePrice
open Finset
end ToroidalCirclePrice
namespace ToroidalCirclePrice
open Finset ToroidalUniformPrice
end ToroidalCirclePrice
namespace ToroidalFiniteWindow
open Finset
open ToroidalFourLarge (anchorSet pivot pivot_mem template anchorType Packed)
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def masks (H : Finset G) := H.powerset.filter (fun S => 2 ≤ S.card ∧ S.card ≤ 64)
abbrev Mask (H : Finset G) := {S : Finset G // S ∈ masks H}
abbrev Kind (H : Finset G) := Option (Mask H)
theorem mask_spec {H : Finset G} (t : Mask H) : t.val ⊆ H ∧ 2 ≤ t.val.card ∧ t.val.card ≤ 64 := by
  simpa only [masks, mem_filter, mem_powerset] using t.property
theorem kind_card (H : Finset G) : Fintype.card (Kind H) ≤ 2^H.card+1 := by
  rw [Fintype.card_option, Fintype.card_coe]
  exact Nat.add_le_add_right ((Finset.card_le_card (filter_subset ..)).trans_eq (card_powerset H)) _
noncomputable def kind (H U : Finset G) (a:G) : Kind H :=
  if h : a ∈ H ∧ 2 ≤ (H ∩ U).card ∧ (H ∩ U).card ≤ 64 then
    some ⟨H∩U,mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left,h.2⟩⟩
  else none
noncomputable def shape {H : Finset G} (k : Kind H) := template (k.map Subtype.val)
theorem kind_original (H U : Finset G) (a:G) (cap:U.card ≤ 64) :
    (kind H U a).map Subtype.val = anchorType H U a := by
  have lim := (card_le_card (inter_subset_right (s₁:=H) (s₂:=U))).trans cap
  simp only [kind,anchorType,lim,and_true]
  split <;> rfl
theorem geometry {dim : ℕ} (c : Fin (dim+1) → G) (t : Kind (named c)) :
    0 ∈ shape t ∧ shape t ⊆ box (generators c) 1 ∧ (shape t).card ≤ 64 := by
  cases t with
  | none => exact ⟨mem_singleton_self _,singleton_subset_iff.mpr (box_zero ..),by simp [shape,template]⟩
  | some t =>
    obtain ⟨sub,lo,hi⟩ := mask_spec t
    have ne:t.val.Nonempty := card_pos.mp (by omega)
    exact ⟨mem_map.mpr ⟨pivot t.val,pivot_mem ne,sub_self _⟩,offsets c t.val sub (pivot_mem ne),
      by simpa [shape,template] using hi⟩
noncomputable def charge {H:Finset G} : Kind H → ℝ
  | none => 1
  | some t => ToroidalUniformPrice.price ∅ t.val
end ToroidalFiniteWindow
namespace ToroidalArbitraryRoute
open Finset
open ToroidalFiniteWindow (box generators named Kind)
open ToroidalFourLarge (nearRows anchorSet)
open ToroidalTwoGiant (sourcePairs)
open scoped Classical
noncomputable def windowGood {n dim : ℕ} [NeZero n] (c : Fin (dim+1) → Fin n)
    (raw : Fin n → Finset (Fin n)) (m : ℕ) : Finset (Fin n) :=
  ToroidalTwoLarge.mediumRows raw \ nearRows (named c) (box (generators c) ((m+2)+(m+2))) raw
noncomputable def windowL (dim M : ℕ) : ℝ := 64*((2*(M+2)+1 : ℕ)^dim : ℕ)
structure WindowBounds {n dim : ℕ} [NeZero n] (c : Fin (dim+1) → Fin n)
    (raw : Fin n → Finset (Fin n)) (m M b P : ℕ) (κ : ℝ) : Prop where
  near : b*(ToroidalTwoLarge.mediumRows raw \ windowGood c raw m).card ≤ n
  gap : ∀ d : Fin n, d ≠ 0 → P*(∑ i ∈ windowGood c raw m, (sourcePairs (named c) (raw i) d).card) ≤ n
  hot : ∀ v : ℝ, v*((1/1024:ℝ)*κ*n)^2 ≤ (n:ℝ)*Fintype.card (Kind (named c))*
      ((((box (generators c) (m+2)).card:ℝ)^2)*
      (∑ d ∈ univ.erase 0, ((∑ i : Fin n, (sourcePairs (named c) (raw i) d).card : ℕ) : ℝ)^2)) →
      4*v ≤ tol (1/1024) κ*n/64
  size : ∀ i ∈ windowGood c raw m,
      ((anchorSet (named c) (raw i)).card:ℝ)*(box (generators c) (m+2)).card ≤ windowL dim M
  rsize : ∀ i ∈ ToroidalTwoLarge.mediumRows raw, ((raw i).card:ℝ) ≤ windowL dim M
  tail : 2*(n:ℝ)*Real.exp (-(n:ℝ)*(tol (1/1024) κ)^2/(4*(windowL dim M)^2)) ≤ 1/4
end ToroidalArbitraryRoute
namespace ToroidalArbitraryRoute
theorem third_limits (dim M b P : ℕ) (κ : ℝ) (kp : 0 < κ) :
    let σ : ℝ := 1/65536
    let e := tol σ κ
    let W := (2*(M+2)+1)^dim
    let E := (2*(2*(M+2))+1)^dim
    let T : ℕ := 2^(dim+1)+1
    ∃ F N : ℕ, 0 < F ∧ ∀ n s : ℕ, N ≤ n → F*(s+1) ≤ n →
    2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*(64*(W:ℝ))^2)) ≤ 1/4 ∧
    ∀ V : ℕ, V ≤ 1000*((8+8*(dim+1)^2)*s+1)*n →
      (∀ j : ℕ, j^2 ≤ E*V → b*j ≤ n) ∧
      (∀ g : ℕ, g^2 ≤ V → P*g ≤ n) ∧
      ∀ v : ℝ, v*(σ*κ*n)^2 ≤ (n:ℝ)*T*((W:ℝ)^2)*V → 4*v ≤ e*n/64 := by
  intro σ e W E T
  let U := 8+8*(dim+1)^2
  have scale : 0 < σ := by norm_num [σ]
  have per : 0 < e := by dsimp only [e,tol]; positivity
  have wp : 0 < W := by dsimp only [W]; positivity
  obtain ⟨F,N,fp,take⟩ := limits_of_constants E W T (1000*(U+1)) b P wp σ κ e scale kp per
  refine ⟨F,N,fp,?_⟩
  intro n s hn hs
  obtain ⟨tail,rest⟩ := take n s hn hs
  refine ⟨tail,?_⟩
  intro V hV
  apply rest V
  change V ≤ 1000*(U*s+1)*n at hV
  apply hV.trans
  apply Nat.mul_le_mul_right
  calc
    1000*(U*s+1) ≤ 1000*((U+1)*(s+1)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = 1000*(U+1)*(s+1) := by ring
end ToroidalArbitraryRoute
namespace ToroidalArbitraryRoute
open Finset
open ToroidalFiniteWindow (box generators named Kind)
open ToroidalFourLarge (nearRows anchorSet)
open ToroidalTwoGiant (sourcePairs)
open scoped Classical
structure ThirdWindowBounds {n dim : ℕ} [NeZero n] (c : Fin (dim+1) → Fin n)
    (raw : Fin n → Finset (Fin n)) (m M b P : ℕ) (κ : ℝ) : Prop where
  near : b*(ToroidalTwoLarge.mediumRows raw \ windowGood c raw m).card ≤ n
  gap : ∀ d : Fin n, d ≠ 0 → P*(∑ i ∈ windowGood c raw m, (sourcePairs (named c) (raw i) d).card) ≤ n
  hot : ∀ v : ℝ, v*((1/65536:ℝ)*κ*n)^2 ≤ (n:ℝ)*Fintype.card (Kind (named c))*
      ((((box (generators c) (m+2)).card:ℝ)^2)*
      (∑ d ∈ univ.erase 0, ((∑ i : Fin n, (sourcePairs (named c) (raw i) d).card : ℕ) : ℝ)^2)) →
      4*v ≤ tol (1/65536) κ*n/64
  size : ∀ i ∈ windowGood c raw m,
      ((anchorSet (named c) (raw i)).card:ℝ)*(box (generators c) (m+2)).card ≤ windowL dim M
  rsize : ∀ i ∈ ToroidalTwoLarge.mediumRows raw, ((raw i).card:ℝ) ≤ windowL dim M
  tail : 2*(n:ℝ)*Real.exp (-(n:ℝ)*(tol (1/65536) κ)^2/(4*(windowL dim M)^2)) ≤ 1/4
theorem third_window_limits (dim M b P : ℕ) (κ : ℝ) (kp : 0 < κ) :
    ∃ F N : ℕ, 0 < F ∧ ∀ {n : ℕ} [NeZero n] (s m : ℕ),
      N ≤ n → F*(s+1) ≤ n → m ≤ M →
      ∀ (c : Fin (dim+1) → Fin n) (raw : Fin n → Finset (Fin n)),
      (∀ i, (raw i).card ≤ 64) →
      (∑ d ∈ univ.erase 0, (∑ i : Fin n, (sourcePairs (named c) (raw i) d).card)^2) ≤
        1000*((8+8*(dim+1)^2)*s+1)*n → ThirdWindowBounds c raw m M b P κ := by
  obtain ⟨F,N,fp,take⟩ := third_limits dim M b P κ kp
  refine ⟨F,N,fp,?_⟩
  intro n _ s m hn hs hm c raw width gapBound
  let H := named c
  let g := generators c
  let W := (2*(M+2)+1)^dim
  let E := (2*(2*(M+2))+1)^dim
  let T : ℕ := 2^(dim+1)+1
  let e (d : Fin n) := ∑ i : Fin n, (sourcePairs H (raw i) d).card
  let V := ∑ d ∈ univ.erase 0, (e d)^2
  let medium := ToroidalTwoLarge.mediumRows raw
  let good := windowGood c raw m
  let near := nearRows H (box g ((m+2)+(m+2))) raw
  obtain ⟨tail,finish⟩ := take n s hn hs
  obtain ⟨boundNear,boundGap,boundHot⟩ := finish V gapBound
  have win : (box g (m+2)).card ≤ W := (ToroidalFiniteWindow.box_size ..).trans
    (Nat.pow_le_pow_left (by omega) dim)
  have zone : (box g ((m+2)+(m+2))).card ≤ E := (ToroidalFiniteWindow.box_size ..).trans
    (Nat.pow_le_pow_left (by omega) dim)
  have Wp : 0 < W := by dsimp only [W]; positivity
  have hw : H.card ≤ dim+1 := by
    simpa only [H,named,card_univ,Fintype.card_fin] using (card_image_le (f:=c) (s:=univ))
  have types : Fintype.card (Kind H) ≤ T := (ToroidalFiniteWindow.kind_card H).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hw) 1)
  have lw : windowL dim M = 64*(W:ℝ) := rfl
  refine ⟨?_,?_,?_,?_,?_,by simpa only [lw] using tail⟩
  · have sub : medium \ good ⊆ near := by
      intro i hi
      by_contra off
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,off⟩)
    apply (Nat.mul_le_mul_left b (card_le_card sub)).trans
    apply boundNear
    exact (ToroidalFourLarge.near_count H (box g ((m+2)+(m+2))) raw).trans (Nat.mul_le_mul_right V zone)
  · intro d hd
    have summed : (∑ i ∈ good, (sourcePairs H (raw i) d).card) ≤ e d :=
      sum_le_sum_of_subset (subset_univ good)
    have one : (e d)^2 ≤ V := single_le_sum (f:=fun x : Fin n => (e x)^2) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hd,mem_univ d⟩)
    exact (Nat.mul_le_mul_left P summed).trans (boundGap (e d) one)
  · intro v hyp
    apply boundHot v
    have castV : (∑ d ∈ univ.erase 0, (e d:ℝ)^2) = (V:ℝ) := by simp [V]
    change v*((1/65536:ℝ)*κ*n)^2 ≤ (n:ℝ)*Fintype.card (Kind H)*
        ((((box g (m+2)).card:ℝ)^2)*(∑ d ∈ univ.erase 0, (e d:ℝ)^2)) at hyp
    rw [castV] at hyp
    have typeUp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr types : (Fintype.card (Kind H):ℝ) ≤ T)
      (Nat.cast_nonneg (α:=ℝ) n)
    have boxUp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr win) 2
    have all := mul_le_mul typeUp boxUp (sq_nonneg _) (by positivity)
    exact hyp.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right all (Nat.cast_nonneg (α:=ℝ) V))
  · intro i _
    have cap := (card_le_card (ToroidalFourLarge.anchor_sub H (raw i))).trans (width i)
    rw [lw]
    exact_mod_cast Nat.mul_le_mul cap win
  · intro i _
    rw [lw]
    have ok : (raw i).card ≤ 64*W := (width i).trans (by nlinarith only [Wp])
    exact_mod_cast ok
end ToroidalArbitraryRoute
namespace ToroidalFiniteWindow
open Finset
open ToroidalFourLarge (anchorSet pivot pivot_mem)
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
private theorem nonneg_mixed (H U : Finset G) : 0 ≤ ToroidalDust.mixed H U := by
  unfold ToroidalDust.mixed
  split
  · exact le_rfl
  split
  · positivity
  · exact add_nonneg (ToroidalDust.plain_price_nonneg _) (Nat.cast_nonneg _)
noncomputable def demand (H : Finset G) (raw : G→Finset G) (good : Finset G) (t:Kind H) : ℕ :=
  ∑i∈good,((anchorSet H (raw i)).filter (fun z=> kind H (raw i) z=t)).card
end ToroidalFiniteWindow
namespace ToroidalGeneralRuleWindow
variable [ToroidalRowRule]
open Finset ToroidalFiniteWindow
open scoped Classical
variable {n:ℕ} [NeZero n]
noncomputable def fee {H:Finset (Fin n)} : Kind H → ℝ
  | none => 1
  | some t => ToroidalGeneralRuleCost.fee t.val
theorem fee_bounds {H:Finset (Fin n)} (t:Kind H) : 1 ≤ fee t ∧ fee t ≤ 4096 := by
  cases t with
  | none => norm_num [fee]
  | some t =>
    obtain ⟨_,lo,hi⟩ := mask_spec t
    exact ToroidalGeneralRuleCost.fee_bounds _ lo hi
end ToroidalGeneralRuleWindow
namespace ToroidalGeneralRuleWindow
variable [ToroidalRowRule]
open Finset ToroidalFiniteWindow
open ToroidalFourLarge (anchorSet pivot pivot_mem)
open scoped Classical
variable {n:ℕ} [NeZero n]
private theorem nonneg_mixed (H U : Finset (Fin n)) : 0 ≤ ToroidalGeneralRuleCost.mixed H U := by
  unfold ToroidalGeneralRuleCost.mixed
  split
  · exact le_rfl
  split
  · positivity
  · exact add_nonneg (ToroidalGeneralRuleCost.fee_nonneg _) (Nat.cast_nonneg _)
theorem rough_anchor_cost (H U : Finset (Fin n)) (lo:2 ≤ U.card) (hi:U.card ≤ 64) :
    ∑a∈anchorSet H U, fee (kind H U a) ≤ ToroidalGeneralRuleCost.mixed H U := by
  classical
  have large : ¬U.card ≤ 1 := by omega
  have sz : (H∩U).card ≤ 64 := (card_le_card inter_subset_right).trans hi
  by_cases small : (H∩U).card ≤ 1
  · have fail : ¬2≤(H∩U).card := by omega
    have unit (a:(Fin n)) : fee (kind H U a)=1 := by simp [kind,fail,fee]
    simp only [ToroidalGeneralRuleCost.mixed,if_neg large,if_pos small,unit,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (ToroidalFourLarge.anchor_sub H U)
  · have two:2≤(H∩U).card := by omega
    have ne:(H∩U).Nonempty := card_pos.mp (by omega)
    have pv:=mem_inter.mp (pivot_mem ne)
    have eq : anchorSet H U = insert (pivot (H∩U)) (U\H) := by
      ext a
      simp only [anchorSet, mem_filter,mem_insert,mem_sdiff]
      grind
    have outside : pivot (H∩U) ∉ U\H := by simp [pv.1]
    have unused (a:(Fin n)) (ha:a∈U\H) : fee (kind H U a)=1 := by
      simp [kind,(mem_sdiff.mp ha).2,fee]
    rw [eq,sum_insert outside,sum_congr rfl unused]
    simp only [ToroidalGeneralRuleCost.mixed,if_neg large,if_neg small,sum_const,nsmul_eq_mul,mul_one]
    rw [show (U\H).card=U.card-(H∩U).card by have h:=card_sdiff_add_card_inter U H; rw [inter_comm U H] at h; omega] <;>
      simp [kind,pv.1,two,sz,fee]
theorem rough_total_demand (H M:Finset (Fin n)) (raw:(Fin n)→Finset (Fin n)) (good:Finset (Fin n))
    (elig:∀i∈good, 2≤(raw i).card ∧ ToroidalDust.active M (raw i)) :
    ∑t:Kind H,fee t*demand H raw good t ≤ ToroidalGeneralRuleCost.mixedTotal H M raw := by
  classical
  have interchange : (∑t:Kind H,fee t*demand H raw good t) =
      ∑i∈good,∑z∈anchorSet H (raw i),fee (kind H (raw i) z) := by
    simp only [demand,Nat.cast_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,mul_ite,
      mul_one,mul_zero]
    rw [sum_comm]
    simp
  rw [interchange]
  let f (i:(Fin n)):ℝ := if ToroidalDust.active M (raw i) then ToroidalGeneralRuleCost.mixed H (raw i) else 0
  calc
    _ ≤ ∑i∈good,f i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨lo,ac⟩:=elig i hi
      rw [show f i=ToroidalGeneralRuleCost.mixed H (raw i) from if_pos ac]
      exact rough_anchor_cost H _ lo ac.1
    _ ≤ ∑i:(Fin n),f i := sum_le_univ_sum_of_nonneg (fun i=> by
      dsimp [f];split
      · exact nonneg_mixed ..
      · exact le_rfl)
    _ = _ := rfl
end ToroidalGeneralRuleWindow
namespace ToroidalTickets
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
theorem fibers (m : I → ℕ) (D : ℕ) (total : ∑ i, m i = D) :
    ∃ name : Fin D → I, ∀ i, (univ.filter (fun a => name a = i)).card = m i := by
  classical
  have cnt : Fintype.card (Σ i, Fin (m i)) = D := by simpa [Fintype.card_sigma] using total
  let e := (Fintype.equivFinOfCardEq cnt).symm
  let name : Fin D → I := fun a => (e a).1
  refine ⟨name,?_⟩
  intro i
  let f : Fin (m i) ↪ Fin D := ⟨fun x => e.symm ⟨i,x⟩, fun a b h => by
    simpa using e.symm.injective h⟩
  have seteq : univ.filter (fun a => name a = i) = univ.map f := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h
      change (e a).1 = i at h
      generalize w : e a = s at h
      rcases s with ⟨j,k⟩
      change j = i at h
      subst j
      exact ⟨k,e.symm_apply_eq.mpr w.symm⟩
    · rintro ⟨k,rfl⟩
      change (e (e.symm ⟨i,k⟩)).1 = i
      rw [e.apply_symm_apply]
  rw [seteq,card_map,card_univ,Fintype.card_fin]
theorem allocate (c q : I → ℝ) (β : ℝ) (bp : 0<β) (_b1 : β ≤ 1)
    (cost : ∀ i, 0 ≤ c i) (demand : ∀ i, 0 ≤ q i) (budget : (∑i,c i*q i) ≤ 1-β) :
    let K : ℝ := Fintype.card I
    let D := ⌈4*K/β⌉₊
    0 < D ∧ ∃ name : Fin D → I, ∀ i,
      (1+β/4)*(c i*q i)+β/(4*K) ≤ ((univ.filter (fun a => name a=i)).card : ℝ)/D := by
  classical
  let K : ℝ := Fintype.card I
  let D := ⌈4*K/β⌉₊
  let w := fun i => (1+β/4)*(c i*q i)+β/(4*K)
  let m := fun i => ⌈(D:ℝ)*w i⌉₊
  have kp : 0 < K := by dsimp [K]; exact_mod_cast Fintype.card_pos (α:=I)
  have dsize : 4*K ≤ (D:ℝ)*β := (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have dpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq,Nat.cast_zero,zero_mul] at dsize
    linarith
  have wn (i:I) : 0 ≤ w i := by dsimp [w]; positivity [cost i,demand i]
  have wsum : (∑i,w i) ≤ 1-β/2 := by
    have eq : (∑i,w i) = (1+β/4)*(∑i,c i*q i)+β/4 := by
      simp only [w,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
      dsimp only [K] at *
      field_simp
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_left budget (show 0 ≤ 1+β/4 by linarith),sq_nonneg β]
  have fits : (∑i,m i) ≤ D := by
    have round : (∑i,(m i:ℝ)) ≤ ∑i,((D:ℝ)*w i+1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (wn i))).le
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at round
    change (∑i,(m i:ℝ)) ≤ (D:ℝ)*(∑i,w i)+K at round
    have scaled := mul_le_mul_of_nonneg_left wsum (Nat.cast_nonneg D (α:=ℝ))
    have key : (∑i,(m i:ℝ)) ≤ D := by linarith only [round,scaled,dsize,kp]
    exact_mod_cast key
  let j : I := Classical.choice ‹Nonempty I›
  let t := fun i => m i + if i=j then D-(∑k,m k) else 0
  have total : ∑ i,t i = D := by simp [t,sum_add_distrib,Nat.add_sub_of_le fits]
  obtain ⟨name,fib⟩ := fibers t D total
  refine ⟨dpos,name,?_⟩
  intro i
  rw [fib]
  apply (le_div_iff₀ (by exact_mod_cast dpos : 0<(D:ℝ))).mpr
  have more : m i ≤ t i := Nat.le_add_right ..
  have low : (D:ℝ)*w i ≤ m i := Nat.le_ceil _
  change w i * D ≤ (t i:ℝ)
  rw [mul_comm]
  exact low.trans (Nat.cast_le.mpr more)
end ToroidalTickets
namespace ToroidalTickets
open Finset
theorem keep (β owner clear : ℝ) (r R : ℕ) (rank : r ≤ R) (bp : 0<β) (b1 : β ≤ 1)
    (own : (1-β/(16*((R:ℝ)+2)))^2 ≤ owner)
    (clr : 1-β/(16*((R:ℝ)+2)) ≤ clear) :
    1-β/16 ≤ owner*clear^r := by
  let d := β/(16*((R:ℝ)+2))
  have den : 0 < 16*((R:ℝ)+2) := by positivity
  have dn : 0 ≤ d := div_nonneg bp.le den.le
  have d1 : d ≤ 1 := (div_le_one den).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) R])
  have bn : 0 ≤ 1-d := sub_nonneg.mpr d1
  have bup : 1-d ≤ 1 := by linarith
  have bern := one_add_mul_le_pow (a := -d) (show -2 ≤ -d by linarith) (R+2)
  have identity : ((R:ℝ)+2)*d=β/16 := by dsimp [d];field_simp
  have lp : 1-β/16 ≤ (1-d)^(R+2) := by
    simp only [Nat.cast_add,Nat.cast_ofNat,← sub_eq_add_neg] at bern
    linarith only [bern,identity]
  calc
    _ ≤ (1-d)^(R+2) := lp
    _ = (1-d)^2*(1-d)^R := by rw [pow_add,mul_comm]
    _ ≤ owner*clear^r := mul_le_mul own
      ((pow_le_pow_of_le_one bn bup rank).trans (pow_le_pow_left₀ bn clr _))
      (pow_nonneg bn _) ((sq_nonneg _).trans own)
theorem rate (β K M c q tag phase loss : ℝ) (bp : 0<β) (b1 : β ≤ 1)
    (kp : 0 < K) (mp : 0 < M) (cn : 0 ≤ c) (cap : c ≤ M) (qn : 0 ≤ q)
    (ticket : (1+β/4)*(c*q)+β/(4*K) ≤ tag)
    (pn : 0 ≤ phase) (packed : 1 ≤ c*phase) (retained : 1-β/16 ≤ loss) :
    (1+β/8)*q+β/(8*K*M) ≤ loss*(tag*phase) := by
  let a := β/(4*K*M)
  have ap : 0 ≤ a := by dsimp [a];positivity
  have top : a*M=β/(4*K) := by dsimp [a];field_simp
  let u := (1+β/4)*q+a
  have un : 0 ≤ u := by dsimp [u];positivity
  have tags : u*c ≤ tag := by
    have := mul_le_mul_of_nonneg_left cap ap
    dsimp [u]
    nlinarith only [this,top,ticket]
  have phase_bound : u ≤ tag*phase := calc
    u = u*1 := (mul_one _).symm
    _ ≤ u*(c*phase) := mul_le_mul_of_nonneg_left packed un
    _ = (u*c)*phase := (mul_assoc ..).symm
    _ ≤ tag*phase := mul_le_mul_of_nonneg_right tags pn
  have relative : 1+β/8 ≤ (1-β/16)*(1+β/4) := by
    nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr b1),bp.le]
  have half : 1/2 ≤ 1-β/16 := by linarith
  have floor_eq : β/(8*K*M)=(1/2)*a := by dsimp [a];ring
  rw [floor_eq]
  calc
    _ ≤ (1-β/16)*(1+β/4)*q+(1-β/16)*a := add_le_add
      (mul_le_mul_of_nonneg_right relative qn) (mul_le_mul_of_nonneg_right half ap)
    _ = (1-β/16)*u := by dsimp [u];ring
    _ ≤ loss*(tag*phase) := mul_le_mul retained phase_bound un (by linarith)
theorem load_fraction (β q a : ℝ) (bp : 0<β) (b1 : β ≤ 1) (qn : 0 ≤ q)
    (supply : (1+β/8)*q ≤ a) : q ≤ (1-β/16)*a := by
  have gain : 1 ≤ (1-β/16)*(1+β/8) := by
    nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr b1),bp.le]
  calc
    q = 1*q := (one_mul _).symm
    _ ≤ (1-β/16)*(1+β/8)*q := mul_le_mul_of_nonneg_right gain qn
    _ = (1-β/16)*((1+β/8)*q) := mul_assoc ..
    _ ≤ (1-β/16)*a := mul_le_mul_of_nonneg_left supply (by linarith)
end ToroidalTickets
namespace ToroidalTickets
open Finset ToroidalFiniteWindow ToroidalFourLarge ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G I C : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype C] [DecidableEq C] [Nonempty C]
variable {dim : ℕ}
noncomputable abbrev ticketCount (I : Type*) [Fintype I] (β : ℝ) : ℕ := ⌈4*(Fintype.card I:ℝ)/β⌉₊
def WindowRates (g : Fin dim → G) (m den : ℕ) (S P : I → Finset G)
    (q : I → ℝ) (β M : ℝ) (clear : Finset C) : Prop :=
  ∃ name : Fin (ticketCount I β) → I, ∀i,
    let w := ToroidalFiniteWindow.slotWeight (J:=Priority dim den m) g m (S i) (P i)
      (univ.filter (fun a => name a=i)) clear
    (1+β/8)*q i + β/(8*(Fintype.card I:ℝ)*M) ≤ w ∧ w ≤ 1
theorem window_rates (g : Fin dim → G) (m den R : ℕ) (S P : I → Finset G) (c q : I → ℝ)
    (β M : ℝ) (clear : Finset C) (bp : 0<β) (b1 : β ≤ 1) (mp : 0 < M) (dp : 1 < den)
    (cost : ∀i, 0 ≤ c i) (cap : ∀i, c i ≤ M) (demand : ∀i, 0 ≤ q i) (budget : (∑i,c i*q i) ≤ 1-β)
    (non : ∀i, (S i).Nonempty) (offsets : ∀i, S i⊆ToroidalFiniteWindow.box g 1)
    (rank : ∀i, (S i).card ≤ R) (centers : ∀i, (Fintype.card G:ℝ) ≤ c i*(P i).card)
    (tolerance : 1/(den:ℝ) ≤ β/(16*((R:ℝ)+2)))
    (clearance : 1-β/(16*((R:ℝ)+2)) ≤ (clear.card:ℝ)/Fintype.card C)
    (ratio : (1-1/(den:ℝ))*(ToroidalFiniteWindow.box g (m+2)).card ≤
      (ToroidalFiniteWindow.box g m).card) :
    WindowRates g m den S P q β M clear := by
  classical
  obtain ⟨positive,name,tickets⟩ := allocate c q β bp b1 cost demand budget
  let D := ticketCount I β
  change 0 < D at positive
  letI : NeZero D := ⟨positive.ne'⟩
  let tags (i:I) : Finset (Fin D) := univ.filter (fun a => name a=i)
  let δ := β/(16*((R:ℝ)+2))
  let e := 1/(den:ℝ)
  have en : 0 ≤ e := by dsimp [e]; positivity
  have de : e ≤ δ := tolerance
  have small : e ≤ 1 := by
    change 1/(den:ℝ) ≤ 1
    apply (div_le_one (by exact_mod_cast (show 0 < den by omega) : 0<(den:ℝ))).mpr
    exact_mod_cast (show 1 ≤ den by omega)
  have dn : δ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) R])
  have loss : (1-δ)^2 ≤ (1-e)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have gp : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ip : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨name,?_⟩
  intro i
  let phase := ((P i).card:ℝ)/Fintype.card G
  have pn : 0 ≤ phase := by dsimp [phase];positivity
  have packed : 1 ≤ c i*phase := by
    dsimp [phase]
    rw [←mul_div_assoc]
    exact (one_le_div gp).mpr (centers i)
  have retained := keep β ((1-e)^2) ((clear.card:ℝ)/Fintype.card C) _ R
    (rank i) bp b1 loss clearance
  have raw := rate β (Fintype.card I) M (c i) (q i) (((tags i).card:ℝ)/D) phase
    ((1-e)^2*((clear.card:ℝ)/Fintype.card C)^(S i).card)
    bp b1 ip mp (cost i) (cap i) (demand i) (tickets i) pn packed retained
  have owner := slot_lower (J:=Priority dim den m) g 0 (S i) (P i) (tags i) clear
    (non i) (offsets i) m e small ratio (priority_room g den m (by omega))
  constructor
  · apply raw.trans
    apply le_of_eq_of_le _ owner
    simp only [paletteRate,Fintype.card_fin]
    dsimp only [phase]
    ring
  · unfold ToroidalFiniteWindow.slotWeight
    rw [←mean_const (I:=G → PaletteLabel G (Priority dim den m) (Fin D) C) 1]
    apply mean_mono
    intro f
    unfold bit
    split <;> norm_num
end ToroidalTickets
namespace ToroidalRoughDesign
open Finset ToroidalFiniteWindow ToroidalTickets
open ToroidalFourLarge (Packed anchorSet anchor_sub anchorType template)
open scoped Classical
abbrev Color := Fin (2^20)
def reserved : Finset Color := {0}
def clear : Finset Color := reservedᶜ
theorem reserve_density : (reserved.card:ℝ)/Fintype.card Color = 1/(2:ℝ)^20 := by
  norm_num [reserved,Color]
theorem clear_density : (clear.card:ℝ)/Fintype.card Color = 1-1/(2:ℝ)^20 := by
  norm_num [clear,reserved,card_compl,Color]
noncomputable def z (dim : ℕ) : ℝ := 1/((2:ℝ)^20*(2^(dim+1)+1))
noncomputable def kappa (dim : ℕ) : ℝ := (z dim)^64
noncomputable abbrev Tag {n:ℕ} (H : Finset (Fin n)) :=
  Fin (ticketCount (Kind H) (1/16))
noncomputable instance tagNonempty {n:ℕ} (H:Finset (Fin n)) : Nonempty (Tag H) := by
  exact ⟨⟨0,Nat.one_le_ceil_iff.mpr (by have := Fintype.card_pos (α:=Kind H); positivity)⟩⟩
theorem shape_match {n : ℕ} [NeZero n] (H U : Finset (Fin n)) (a : Fin n) (size : U.card ≤ 64) :
    shape (kind H U a) = template (anchorType H U a) :=
  congrArg template (kind_original H U a size)
end ToroidalRoughDesign
namespace ToroidalTripleSlack
open Finset ToroidalFiniteWindow ToroidalTickets ToroidalRoughDesign
open scoped Classical
noncomputable def thirdZ (dim : ℕ) : ℝ := 1/((2:ℝ)^25*(2^(dim+1)+1))
noncomputable def thirdKappa (dim : ℕ) : ℝ := (thirdZ dim)^64
theorem thirdZ_bounds (dim : ℕ) : 0 < thirdZ dim ∧ thirdZ dim ≤ 1/(2:ℝ)^20 := by
  have gt : (0:ℝ)<2^(dim+1) := by positivity
  constructor
  · dsimp [thirdZ];positivity
  · dsimp only [thirdZ]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [gt]
noncomputable abbrev ThirdTag {n:ℕ} (H : Finset (Fin n)) :=
  Fin (ticketCount (Kind H) (1/512))
noncomputable instance thirdTagNonempty {n:ℕ} (H:Finset (Fin n)) : Nonempty (ThirdTag H) := by
  exact ⟨⟨0,Nat.one_le_ceil_iff.mpr (by have := Fintype.card_pos (α:=Kind H); positivity)⟩⟩
theorem thirdReserve_floor (dim r : ℕ) (size : r ≤ 64) :
    thirdKappa dim ≤ ((reserved.card:ℝ)/Fintype.card Color)^r := by
  rw [reserve_density]
  exact (pow_le_pow_left₀ (thirdZ_bounds dim).1.le (thirdZ_bounds dim).2 64).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) size)
theorem thirdKappa_pos (dim : ℕ) : 0 < thirdKappa dim := pow_pos (thirdZ_bounds dim).1 _
theorem thirdKappa_le_reserve (dim : ℕ) : thirdKappa dim ≤ (1/(2:ℝ)^20)^64 :=
  pow_le_pow_left₀ (thirdZ_bounds dim).1.le (thirdZ_bounds dim).2 _
theorem thirdKappa_le_one (dim : ℕ) : thirdKappa dim ≤ 1 :=
  (thirdKappa_le_reserve dim).trans (by norm_num)
end ToroidalTripleSlack
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalTripleSlack
open ToroidalGeneralRuleWindow
open Finset ToroidalFiniteWindow ToroidalTickets ToroidalRoughDesign
open ToroidalFourLarge (Packed anchorSet anchor_sub template)
open scoped Classical
theorem mask_packing {n : ℕ} [NeZero n] (side : Admissible n)
    (H:Finset (Fin n)) (t:Kind H) :
    ∃ P:Finset (Fin n), Packed (shape t) P ∧ (n:ℝ) ≤ fee t*P.card := by
  cases t with
  | none =>
    refine ⟨univ,?_,by simp [fee]⟩
    intro x _ y _ a ha b hb equal
    have za : a=0 := mem_singleton.mp ha
    have zb : b=0 := mem_singleton.mp hb
    simpa [za,zb] using equal
  | some t =>
    obtain ⟨_,lo,hi⟩ := mask_spec t
    obtain ⟨P,apart,bound⟩:=side t.val lo hi
    refine ⟨P,?_,bound⟩
    intro x hx y hy a ha b hb collision
    obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
    change x+(u-ToroidalFourLarge.pivot t.val)=y+(v-ToroidalFourLarge.pivot t.val) at collision
    exact apart _ hx _ hy _ hu _ hv (by linear_combination (norm := abel) collision)
theorem rough_design {n dim : ℕ} [NeZero n] (side : Admissible n)
    (c : Fin (dim+1) → Fin n) (m : ℕ) (M good : Finset (Fin n)) (raw : Fin n → Finset (Fin n))
    (elig : ∀i∈good, 2≤(raw i).card ∧ ToroidalDust.active M (raw i))
    (budget : ToroidalGeneralRuleCost.mixedTotal (named c) M raw ≤ (997/1000:ℝ)*n)
    (ratio : (1-1/(2:ℝ)^20)*(box (generators c) (m+2)).card ≤ (box (generators c) m).card) :
    let H := named c
    ∃ (P : Kind H → Finset (Fin n)) (name : ThirdTag H → Kind H),
      let tags (k:Kind H) := univ.filter (fun a => name a=k)
      let w (k:Kind H) := slotWeight (J:=Priority dim (2^20) m) (generators c) m (shape k) (P k) (tags k) clear
      (∀k, Packed (shape k) (P k)) ∧
      (∀k, 0 < w k) ∧
      (∀i∈good,thirdKappa dim ≤ ∏a∈anchorSet H (raw i),w (kind H (raw i) a)) ∧
      (∀k, (demand H raw good k:ℝ) ≤ (1-3*(1/65536:ℝ))*(n:ℝ)*w k) := by
  classical
  let H := named c
  let q (k:Kind H) := (demand H raw good k:ℝ)/n
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have qn (k:Kind H) : 0 ≤ q k := by dsimp [q];positivity
  have sum : (∑k:Kind H,fee k*q k) ≤ 1-(1/512:ℝ) := by
    simp only [q,←mul_div_assoc,←sum_div]
    apply (div_le_iff₀ np).mpr
    have h := (rough_total_demand H M raw good elig).trans budget
    exact h.trans (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  choose P packed enough using mask_packing side H
  have rates := window_rates (generators c) m (2^20) 64 (shape (H:=H)) P fee q
    (1/512) 4096 clear (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k => zero_le_one.trans (fee_bounds k).1) (fun k => (fee_bounds k).2) qn sum
    (fun k => ⟨0,(geometry c k).1⟩) (fun k => (geometry c k).2.1) (fun k => (geometry c k).2.2)
    (fun k => by simpa only [Fintype.card_fin] using enough k)
    (by norm_num) (by rw [clear_density];norm_num) (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ratio)
  obtain ⟨name,ws⟩ := rates
  let tags (k:Kind H) := univ.filter (fun a => name a=k)
  let w (k:Kind H) := slotWeight (J:=Priority dim (2^20) m) (generators c) m (shape k) (P k) (tags k) clear
  have headcard : H.card ≤ dim+1 := card_image_le.trans_eq (by simp)
  have kinds : (Fintype.card (Kind H):ℝ) ≤ (2:ℝ)^(dim+1)+1 := by
    exact_mod_cast (kind_card H).trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) headcard) 1)
  have ip : (0:ℝ) < Fintype.card (Kind H) := by exact_mod_cast Fintype.card_pos
  have floor : thirdZ dim ≤ (1/512:ℝ)/(8*(Fintype.card (Kind H):ℝ)*4096) := by
    dsimp [thirdZ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [kinds,ip]
  have low (k:Kind H) : thirdZ dim ≤ w k ∧ w k ≤ 1 := by
    obtain ⟨h,up⟩ := ws k
    refine ⟨floor.trans ?_,up⟩
    exact (le_add_of_nonneg_left (mul_nonneg (by norm_num) (qn k))).trans h
  refine ⟨P,name,packed,fun k=>(thirdZ_bounds dim).1.trans_le (low k).1,?_,?_⟩
  · intro i hi
    have size := (card_le_card (anchor_sub H (raw i))).trans (elig i hi).2.1
    have z1 := (thirdZ_bounds dim).2.trans (by norm_num : 1/(2:ℝ)^20 ≤ 1)
    calc
      thirdKappa dim ≤ (thirdZ dim)^(anchorSet H (raw i)).card := pow_le_pow_of_le_one (thirdZ_bounds dim).1.le z1 size
      _ = ∏_a∈anchorSet H (raw i),thirdZ dim := by simp
      _ ≤ _ := prod_le_prod (fun _ _=>(thirdZ_bounds dim).1.le) (fun a _=>(low _).1)
  · intro k
    have h := (ws k).1
    have fpos := (thirdZ_bounds dim).1.trans_le (low k).1
    have add : 0 ≤ (1/512:ℝ)/(8*(Fintype.card (Kind H):ℝ)*4096) := by positivity
    have paid := load_fraction (1/512) (q k) (w k) (by norm_num) (by norm_num) (qn k)
      ((le_add_of_nonneg_right add).trans h)
    have slack : q k ≤ (1-3*(1/65536:ℝ))*w k := by linarith only [paid,fpos]
    exact (div_le_iff₀ np).mp slack |>.trans_eq (by ring)
end ToroidalGeneralRuleCriterion
namespace ToroidalFourLoad
open Finset ToroidalGapMoment ToroidalDominoLoad ToroidalDominoProduct ToroidalReserveLoad
open scoped Classical
variable {G C T : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype C] [Nonempty C]
variable [DecidableEq T]
def site (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (t:T) (x:G) : Finset (G×G) :=
  (rows×ˢuniv).filter (fun p=> x-p.2∈B p.1 ∧ kind p.1 (x-p.2)=t)
theorem site_card (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (t:T) (x:G) :
    (site rows B kind t x).card=∑i∈rows,((B i).filter (fun z=> kind i z=t)).card := by
  have single (i:G) : (∑a:G,if x-a∈B i ∧ kind i (x-a)=t then (1:ℕ) else 0)=
      ((B i).filter (fun z=> kind i z=t)).card := by
    change (∑a:G,(fun z=> if z∈B i ∧ kind i z=t then (1:ℕ) else 0) ((Equiv.subLeft x) a))=_
    rw [Equiv.sum_comp (Equiv.subLeft x) (fun z=> if z∈B i ∧ kind i z=t then (1:ℕ) else 0),←card_filter]
    congr 1;ext z;simp
  simp only [site,card_filter,sum_product]
  apply sum_congr rfl;intro i _;simpa only [card_filter] using single i
noncomputable def scoreTerm (B:G→Finset G) (kind:G→G→T) (pass:T→G→(G→C)→Prop) (q:G→ℝ)
    (x:G) (p:G×G) (f:G→C) : ℝ :=
  rowTest ((B p.1).erase (x-p.2)) (kind p.1) pass p.2 f*q p.1
noncomputable def score (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (pass:T→G→(G→C)→Prop)
    (q:G→ℝ) (t:T) (x:G) (f:G→C) : ℝ :=
  ∑p∈site rows B kind t x,scoreTerm B kind pass q x p f
theorem score_mean (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (pass:T→G→(G→C)→Prop)
    (K:Finset G) (rate:T→ℝ) (q:G→ℝ) (k:ℝ) (t:T) (x:G)
    (loc:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f)))
    (stat:∀t x,mean (fun f=> bit (pass t x f))=rate t)
    (apart:∀i∈rows,∀a:G,∀z∈B i,∀u∈B i,z≠u→Disjoint
      (K.map (Equiv.addRight (z+a)).toEmbedding) (K.map (Equiv.addRight (u+a)).toEmbedding))
    (scale:∀i∈rows,q i*(∏z∈B i,rate (kind i z))=k) :
    mean (score rows B kind pass q t x)*rate t=k*(site rows B kind t x).card := by
  have one (p:G×G) (hp:p∈site rows B kind t x) : mean (scoreTerm B kind pass q x p)*rate t=k := by
    obtain ⟨both,hz,kt⟩:=mem_filter.mp hp
    have hi:=(mem_product.mp both).1
    let A:=(B p.1).erase (x-p.2)
    have m:=row_mean A (kind p.1) pass K p.2 rate loc stat
      (fun z h u hu=> apart _ hi _ _ (mem_of_mem_erase h) _ (mem_of_mem_erase hu))
    change mean (fun f=> rowTest A (kind p.1) pass p.2 f*q p.1)*rate t=k
    rw [mean_mul_right,m,←kt]
    calc
      _ = q p.1*((∏z∈A,rate (kind p.1 z))*rate (kind p.1 (x-p.2))) := by ring
      _ = _ := by rw [show (∏z∈A,rate (kind p.1 z))*rate (kind p.1 (x-p.2))=
                    ∏z∈B p.1,rate (kind p.1 z) from prod_erase_mul _ _ hz,scale _ hi]
  unfold score
  rw [mean_sum,sum_mul,sum_congr rfl one,sum_const,nsmul_eq_mul,mul_comm]
private def otherSites (B:G→Finset G) (x:G) (p:G×G) :=
  ((B p.1).erase (x-p.2)).map (Equiv.addRight p.2).toEmbedding
private theorem hit_le (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (t:T) (x z:G) (gap:G→ℕ)
    (pairs:∀x y:G,x≠y→(∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ gap (y-x)) :
    hits (site rows B kind t x) (otherSites B x) z ≤ if z=x then 0 else gap (z-x) := by
  have info {p:G×G} (hy:z∈otherSites B x p) : z≠x ∧ z-p.2∈B p.1 := by
    obtain ⟨u,hu,eq⟩:=mem_map.mp hy
    change u+p.2=z at eq
    have hu':u=z-p.2 := by rw [←eq,add_sub_cancel_right]
    have v:=mem_erase.mp hu
    exact ⟨fun zx=> v.1 (zx ▸ hu'),hu' ▸ v.2⟩
  by_cases same:z=x
  · rw [if_pos same]
    apply le_of_eq
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    exact fun p hp=>(info (mem_filter.mp hp).2).1 same
  rw [if_neg same]
  let E:=((univ:Finset G)×ˢ(univ:Finset G)).filter (fun p=> x-p.2∈B p.1 ∧ z-p.2∈B p.1)
  have sub : (site rows B kind t x).filter (fun p=> z∈otherSites B x p)⊆E := by
    intro p hp
    obtain ⟨base,other⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp base).2.1,(info other).2⟩
  apply (card_le_card sub).trans
  have count:E.card=∑i:G,(univ.filter (fun a=> x-a∈B i ∧ z-a∈B i)).card := by
    simp only [E,card_filter,sum_product]
  rw [count];exact pairs x z (Ne.symm same)
theorem score_variance (rows:Finset G) (B:G→Finset G) (kind:G→G→T) (pass:T→G→(G→C)→Prop)
    (K:Finset G) (q:G→ℝ) (t:T) (x:G) (gap:G→ℕ)
    (weights:∀i∈rows,0 ≤ q i ∧ q i ≤ 1)
    (loc:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f)))
    (pairs:∀x y:G,x≠y→(∑i:G,(univ.filter (fun a=> x-a∈B i ∧ y-a∈B i)).card) ≤ gap (y-x)) :
    mean (fun f=>(score rows B kind pass q t x f-mean (score rows B kind pass q t x))^2) ≤
      (K.card:ℝ)^2*∑e∈univ.erase 0,(gap e:ℝ)^2 := by
  let sites:=site rows B kind t x
  let X:=scoreTerm B kind pass q x
  let H (z:G):=if z=x then 0 else gap (z-x)
  have unit (p:G×G) (hp:p∈sites) (f:G→C) : 0 ≤ X p f ∧ X p f ≤ 1 := by
    have a:=row_range ((B p.1).erase (x-p.2)) (kind p.1) pass p.2 f
    have w:=weights p.1 (mem_product.mp (mem_filter.mp hp).1).1
    exact ⟨mul_nonneg a.1 w.1,mul_le_one₀ a.2 w.1 w.2⟩
  have depends (p:G×G) : Local (wide K (otherSites B x p)) (X p) := by
    intro f g agree
    exact congrArg (·*q p.1) (row_local _ _ pass K p.2 loc f g agree)
  have indep (p:G×G) (_:p∈sites) (v:G×G) (_:v∈sites) (apart:Disjoint
      (wide K (otherSites B x p)) (wide K (otherSites B x v))) :
      mean (fun f=> X p f*X v f)=mean (X p)*mean (X v) :=
    ToroidalDominoProduct.factor _ _ _ _ apart (depends _) (depends _)
  have bound:=shifted_variance sites (otherSites B x) K X H (hit_le rows B kind t x · gap pairs) unit indep
  have eqsum : (∑z:G,(H z:ℝ)^2)=∑e∈univ.erase 0,(gap e:ℝ)^2 := by
    rw [←Equiv.sum_comp (Equiv.addLeft x) (fun z=>(H z:ℝ)^2)]
    rw [←sum_erase_add _ _ (mem_univ (0:G))]
    simp only [Equiv.coe_addLeft,add_zero,H,if_pos rfl,Nat.cast_zero,zero_pow (by decide : 2≠0),add_zero]
    apply sum_congr rfl;intro e he
    have hn : x+e≠x := fun eq=>(mem_erase.mp he).1 (add_left_cancel (a:=x) (by simpa using eq : x+e=x+0))
    rw [if_neg hn,add_sub_cancel_left]
  rw [eqsum] at bound
  change mean (fun f=>((∑p∈sites,X p f)-mean (fun w=>∑p∈sites,X p w))^2) ≤ _
  rw [mean_sum];exact bound
end ToroidalFourLoad
namespace ToroidalFourLoad
open Finset ToroidalGapMoment ToroidalDominoProduct
open scoped Classical
variable {G T C Ω : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [DecidableEq T]
  [Fintype C] [Nonempty C] [Fintype Ω] [Nonempty Ω]
theorem score_incidence (rows:Finset G) (B O:G→Finset G) (kind:G→G→T)
    (pass:T→G→(G→C)→Prop) (q:G→ℝ) (t:T) (x:G) (f:G→C)
    (nonneg:∀i∈rows,0 ≤ q i)
    (ok:∀i∈rows,∀a∈O i,∀z∈B i,pass (kind i z) (z+a) f) :
    (∑i∈rows,((O i).filter (fun a=> x-a∈B i ∧ kind i (x-a)=t)).card*q i) ≤
      score rows B kind pass q t x f := by
  let X (i a:G):=if x-a∈B i ∧ kind i (x-a)=t then scoreTerm B kind pass q x (i,a) f else 0
  have pos (i:G) (hi:i∈rows) (a:G): 0 ≤ X i a := by
    dsimp only [X]
    split
    · exact mul_nonneg (row_range _ (kind i) pass a f).1 (nonneg i hi)
    · exact le_rfl
  have expand : score rows B kind pass q t x f = ∑i∈rows,∑a:G,X i a := by
    simp only [score,site,sum_filter,sum_product,X]
  rw [expand]
  apply sum_le_sum;intro i hi
  let E:=(O i).filter (fun a=> x-a∈B i ∧ kind i (x-a)=t)
  calc
    _ = ∑_a∈E,q i := by simp only [sum_const,nsmul_eq_mul,E]
    _ ≤ ∑a∈E,X i a := by
      apply sum_le_sum;intro a ha
      obtain ⟨allowed,hit⟩:=mem_filter.mp ha
      have yes : ∀z∈(B i).erase (x-a),pass (kind i z) (z+a) f :=
        fun z hz=> ok i hi a allowed z (mem_of_mem_erase hz)
      simp only [X,if_pos hit,scoreTerm,row_bit,bit,if_pos yes,one_mul,le_rfl]
    _ ≤ _ := sum_le_univ_sum_of_nonneg (pos i hi)
theorem physical_incidence (rows:Finset G) (B O:G→Finset G) (kind:G→G→T) (types:Finset T)
    (pass:T→G→(G→C)→Prop) (q:G→ℝ) (x:G) (f:G→C) (cut:ℝ) (cp:0 ≤ cut)
    (nn:∀i∈rows,0 ≤ q i) (active:∀i∈rows,∀z∈B i,kind i z∈types)
    (ok:∀i∈rows,∀a∈O i,∀z∈B i,pass (kind i z) (z+a) f)
    (unique:∀t u:T,pass t x f→pass u x f→t=u)
    (cool:∀t∈types,score rows B kind pass q t x f ≤ cut) :
    (∑i∈rows,((O i).filter (fun a=> x-a∈B i)).card*q i) ≤ cut := by
  by_cases existsPass:∃t∈types,pass t x f
  · obtain ⟨t,ht,on⟩:=existsPass
    have eq (i:G) (hi:i∈rows) : (O i).filter (fun a=> x-a∈B i)=
        (O i).filter (fun a=> x-a∈B i ∧ kind i (x-a)=t) := by
      ext a
      simp only [mem_filter]
      exact ⟨fun ⟨ha,hb⟩=>⟨ha,hb,unique _ t (by simpa only [sub_add_cancel] using ok i hi a ha _ hb) on⟩,
        fun ⟨ha,hb,_⟩=>⟨ha,hb⟩⟩
    calc
      _ = ∑i∈rows,((O i).filter (fun a=> x-a∈B i ∧ kind i (x-a)=t)).card*q i :=
        sum_congr rfl (fun i hi=> by rw [eq i hi])
      _ ≤ _ := (score_incidence rows B O kind pass q t x f nn ok).trans (cool t ht)
  · have empty (i:G) (hi:i∈rows) : (O i).filter (fun a=> x-a∈B i)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro a ha
      obtain ⟨oa,anchor⟩:=mem_filter.mp ha
      apply existsPass
      exact ⟨kind i (x-a),active i hi _ anchor,by simpa only [sub_add_cancel] using ok i hi a oa _ anchor⟩
    have zero : (∑i∈rows,((O i).filter (fun a=> x-a∈B i)).card*q i)=0 := by
      apply sum_eq_zero;intro i hi;rw [empty i hi];simp
    rwa [zero]
noncomputable def hot (types:Finset T) (Y:T→G→Ω→ℝ) (cut:ℝ) (f:Ω) : Finset G :=
  univ.filter (fun x=>∃t∈types,cut < Y t x f)
theorem hot_bound (types:Finset T) (Y:T→G→Ω→ℝ) (cut u V:ℝ) (up:0 ≤ u)
    (gap:∀t∈types,∀x,mean (Y t x)+u ≤ cut)
    (variance:∀t∈types,∀x,mean (fun f=>(Y t x f-mean (Y t x))^2) ≤ V) :
    mean (fun f=>((hot types Y cut f).card:ℝ))*u^2 ≤ (Fintype.card G:ℝ)*types.card*V := by
  let E (t:T) (x:G) (f:Ω):=(Y t x f-mean (Y t x))^2
  have per (f:Ω) (x:G) (t:T) (ht:t∈types) (bad:cut < Y t x f):u^2 ≤ E t x f := by
    apply pow_le_pow_left₀ up
    linarith only [gap t ht x,bad]
  have cmp (f:Ω) : ((hot types Y cut f).card:ℝ)*u^2 ≤ ∑x:G,∑t∈types,E t x f := calc
    _ = ∑_x∈hot types Y cut f,u^2 := by simp
    _ ≤ ∑x∈hot types Y cut f,∑t∈types,E t x f := by
      apply sum_le_sum;intro x hx
      obtain ⟨t,ht,bad⟩:=(mem_filter.mp hx).2
      exact (per f x t ht bad).trans (single_le_sum (fun i _=> sq_nonneg (Y i x f-mean (Y i x))) ht)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun x=> sum_nonneg (fun t _=> sq_nonneg (Y t x f-mean (Y t x)))
  have h:=mean_mono cmp
  rw [mean_mul_right,mean_sum] at h
  apply h.trans
  calc
    _ = ∑x:G,∑t∈types,mean (E t x) := by simp_rw [mean_sum]
    _ ≤ ∑_x:G,∑_t∈types,V := sum_le_sum (fun x _=> sum_le_sum (fun t ht=> variance t ht x))
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul];ring
end ToroidalFourLoad
namespace ToroidalFourLoad
open Finset ToroidalGapMoment ToroidalDominoProduct ToroidalTwoGiant ToroidalFourLarge
open scoped Classical
variable {G C T : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype C] [Nonempty C] [DecidableEq T]
theorem physical_hot (rows H:Finset G) (R:G→Finset G) (kind:G→G→T) (types:Finset T)
    (pass:T→G→(G→C)→Prop) (K:Finset G) (q:G→ℝ) (cut u:ℝ) (up:0 ≤ u)
    (weights:∀i∈rows,0 ≤ q i ∧ q i ≤ 1)
    (loc:∀t x,Local (K.map (Equiv.addRight x).toEmbedding) (fun f=> bit (pass t x f)))
    (margin:∀t∈types,∀x,mean (score rows (fun i=> anchorSet H (R i)) kind pass q t x)+u ≤ cut) :
    let Y:=score rows (fun i=> anchorSet H (R i)) kind pass q
    mean (fun f=>((hot types Y cut f).card:ℝ))*u^2 ≤ (Fintype.card G:ℝ)*types.card*
      ((K.card:ℝ)^2*∑e∈univ.erase 0,((∑i:G,(sourcePairs H (R i) e).card : ℕ):ℝ)^2) := by
  apply hot_bound types _ cut u _ up margin
  intro t _ x
  exact score_variance rows (fun i=> anchorSet H (R i)) kind pass K q t x
    (fun e=>∑i:G,(sourcePairs H (R i) e).card) weights loc (anchor_gap H R)
end ToroidalFourLoad
namespace ToroidalFiniteWindow
open Finset ToroidalGapMoment ToroidalDominoProduct ToroidalFourLoad ToroidalTwoGiant
open ToroidalFourLarge (PaletteLabel anchorSet anchor_sub rowOptions reserveTest)
open scoped Classical
variable {dim:ℕ} {G J T C K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
variable [Fintype J] [LinearOrder J] [Nonempty J] [Fintype T] [Nonempty T] [DecidableEq T]
variable [Fintype C] [Nonempty C] [DecidableEq C] [Fintype K] [DecidableEq K]
noncomputable def thin (good : Finset G) (B:G→Finset G) (kind:G→G→K) (rate:K→ℝ)
    (κ:ℝ) (i:G) : ℝ := if i∈good then κ/(∏z∈B i,rate (kind i z)) else 0
theorem thin_spec (good:Finset G) (B:G→Finset G) (kind:G→G→K) (rate:K→ℝ) (κ:ℝ)
    (kp:0<κ) (enough:∀i∈good,κ≤∏z∈B i,rate (kind i z)) :
    (∀i,0 ≤ thin good B kind rate κ i ∧ thin good B kind rate κ i ≤ 1) ∧
    ∀i∈good,thin good B kind rate κ i*(∏z∈B i,rate (kind i z))=κ := by
  constructor
  · intro i
    by_cases hi:i∈good
    · rw [thin,if_pos hi]
      exact ⟨div_nonneg kp.le (kp.trans_le (enough i hi)).le,
        (div_le_one (kp.trans_le (enough i hi))).mpr (enough i hi)⟩
    · simp [thin,hi]
  · intro i hi
    rw [thin,if_pos hi,div_mul_cancel₀ _ (kp.trans_le (enough i hi)).ne']
theorem select (good medium named H:Finset G) (incl:good⊆medium)
    (raw:G→Finset G) (kind:G→G→K) (gens:Fin dim→G) (m:ℕ) (S P:K→Finset G)
    (tags:K→Finset T) (clear reserved:Finset C)
    (non:∀k,(S k).Nonempty) (offsets:∀k,S k⊆box gens 1)
    (L e σ κ budget:ℝ) (lp:0 < L) (ep:0 ≤ e) (top:e ≤ 2*L) (sp:0<σ) (kp:0<κ)
    (size:∀i∈good,((anchorSet named (raw i)).card:ℝ)*(box gens (m+2)).card ≤ L)
    (rsize:∀i∈medium,((raw i).card:ℝ) ≤ L) (cap:∀i∈medium,(raw i).card ≤ 64)
    (holes:10^18*H.card ≤ Fintype.card G)
    (apart:∀i∈good,∀s:G,∀z∈anchorSet named (raw i),∀w∈anchorSet named (raw i),z≠w→Disjoint
      (shiftBox gens (z+s) (m+2)) (shiftBox gens (w+s) (m+2)))
    (tail:2*(Fintype.card G:ℝ)*Real.exp (-(Fintype.card G:ℝ)*e^2/(4*L^2)) ≤ 1/4) :
    let n:ℝ:=Fintype.card G
    let B i:=anchorSet named (raw i)
    let pass:=paletteTest (J:=J) gens m S P tags clear
    let rate k:=slotWeight (J:=J) gens m (S k) (P k) (tags k) clear
    let q:=thin good B kind rate κ
    let Y:=score good B kind pass q
    let delta:ℝ:=(reserved.card:ℝ)/Fintype.card C
    (∀k,0 < rate k) → (∀i∈good,κ≤∏z∈B i,rate (kind i z)) →
    (∀k,((∑i∈good,((B i).filter (fun z=> kind i z=k)).card:ℕ):ℝ)≤(1-3*σ)*n*rate k) →
    (∀v:ℝ,v*(σ*κ*n)^2 ≤ n*Fintype.card K*((((box gens (m+2)).card:ℝ)^2)*
      ∑g∈univ.erase 0,((∑i:G,(sourcePairs named (raw i) g).card:ℕ):ℝ)^2) → 4*v ≤ budget) →
    ∃f:G→PaletteLabel G J T C, ((hot univ Y ((1-2*σ)*κ*n) f).card:ℝ) ≤ budget ∧
      (∀i∈good,freeFraction*n*(∏z∈B i,rate (kind i z))-e*n <
        (rowOptions (raw i) H (B i) (kind i) pass f).card) ∧
      (∀i∈medium,freeFraction*n*delta^(raw i).card-e*n <
        (rowOptions (raw i) H (raw i) (fun _=>()) (reserveTest reserved) f).card) := by
  intro n B pass rate q Y delta rp enough relative room
  obtain ⟨qok,scale⟩:=thin_spec good B kind rate κ kp enough
  have loc (k:K) (x:G) : Local ((box gens (m+2)).map (Equiv.addRight x).toEmbedding)
      (fun f=> bit (pass k x f)) := slot_box_local gens x (S k) (P k) (tags k) clear m (non k) (offsets k)
  have st (k:K) (x:G):mean (fun f=> bit (pass k x f))=rate k :=
    slot_stationary gens x (m+1) (S k) (P k) (tags k) clear (non k)
  have step (k:K) (x:G) : mean (Y k x)+σ*κ*n ≤ (1-2*σ)*κ*n := by
    have form:=score_mean good B kind pass (box gens (m+2)) rate q κ k x loc st apart scale
    rw [site_card] at form
    have paid:=mul_le_mul_of_nonneg_left (relative k) kp.le
    have enoughScore:mean (Y k x) ≤ (1-3*σ)*κ*n := by
      apply le_of_mul_le_mul_right (a:=rate k) _ (rp k)
      nlinarith only [form,paid]
    linarith only [enoughScore]
  have var:=physical_hot good named raw kind univ pass (box gens (m+2)) q ((1-2*σ)*κ*n) (σ*κ*n)
    (mul_nonneg (mul_nonneg sp.le kp.le) (Nat.cast_nonneg _))
    (fun i _=> qok i) loc (fun t _ x=> step t x)
  exact choose_palette good medium incl raw B kind H gens m S P tags clear reserved non offsets L e lp ep
    top size rsize cap holes apart tail (hot univ Y ((1-2*σ)*κ*n)) budget
    (room _ (by simpa only [card_univ] using var))
end ToroidalFiniteWindow
namespace ToroidalThin
open Finset ToroidalConvexCost
variable {I : Type*} [DecidableEq I]
private noncomputable def center (M : Finset I) (p : I→ℝ) (r : ℕ) :=
  mean M p (fun k=>((k:ℝ)-∑i∈M,p i)^r) 0
private theorem step (M : Finset I) (p : I→ℝ) (i : I) (fresh : i∉M) (r : ℕ) :
    center (insert i M) p r=∑s∈M.powerset,
    ((1-p i)*(((s.card:ℝ)-(∑j∈M,p j))-p i)^r+
      p i*(((s.card:ℝ)-(∑j∈M,p j))+1-p i)^r)*probability M p s := by
  unfold center
  rw [insert_mean M i fresh,sum_insert fresh]
  simp only [mean,zero_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  push_cast
  ring
private theorem increments (q t : ℝ) :
    (1-q)*(t-q)^1+q*(t+1-q)^1=t^1 ∧
    (1-q)*(t-q)^2+q*(t+1-q)^2=t^2+q*(1-q) ∧
    (1-q)*(t-q)^4+q*(t+1-q)^4=t^4+6*(q*(1-q))*t^2+
      4*(q*(1-q))*(1-2*q)*t^1+q*(1-q)*(1-3*q*(1-q)) := by
  constructor
  · ring
  constructor <;> ring
private theorem centered (M : Finset I) (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) :
    center M p 1=0 ∧ center M p 2 ≤ M.card ∧ center M p 4 ≤ 3*(M.card:ℝ)^2 := by
  induction M using Finset.induction_on with
  | empty => simp [center,mean,probability]
  | insert i M fresh ih =>
    let v:=p i*(1-p i)
    have v0 : 0 ≤ v := mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)
    have v1 : v ≤ 1 := by dsimp only [v];nlinarith only [(hp i).2,sq_nonneg (p i)]
    have one : center (insert i M) p 1=center M p 1 := by
      rw [step M p i fresh];simp_rw [(increments (p i) _).1];simp only [center,mean,zero_add]
    have two : center (insert i M) p 2=center M p 2+v := by
      rw [step M p i fresh];simp_rw [(increments (p i) _).2.1]
      simp only [add_mul,sum_add_distrib,←mul_sum,mass_prob,mul_one]
      simp only [center,mean,zero_add,v]
    have four : center (insert i M) p 4=center M p 4+
        6*v*center M p 2+4*v*(1-2*p i)*center M p 1+v*(1-3*v) := by
      rw [step M p i fresh];simp_rw [(increments (p i) _).2.2]
      simp only [add_mul,mul_assoc,sum_add_distrib,←mul_sum,mass_prob,mul_one]
      simp only [center,mean,zero_add,v,mul_assoc]
    rw [one,two,four,card_insert_of_notMem fresh,ih.1]
    push_cast
    have bound:=mul_le_mul_of_nonneg_left ih.2.1 v0
    have boost:=mul_le_mul_of_nonneg_right v1 (Nat.cast_nonneg (α:=ℝ) M.card)
    exact ⟨rfl,by linarith only [ih.2.1,v1],by nlinarith only [ih.2.2,bound,boost,v1,sq_nonneg v]⟩
theorem fourth [Fintype I] (F : Finset I) (p : I→ℝ) (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) :
    (∑s : Finset I,(((F∩s).card:ℝ)-(∑i∈F,p i))^4*probability univ p s) ≤ 3*(F.card:ℝ)^2 := by
  rw [ToroidalPrimeMarginal.marginal_mean F p (fun r=>((r:ℝ)-(∑i∈F,p i))^4)]
  exact (centered F p hp).2.2
theorem sample [Fintype I] {J : Type*} [Fintype J] (F : J→Finset I) (p : I→ℝ)
    (hp : ∀i,0 ≤ p i ∧ p i ≤ 1) (B : ℕ) (cap : ∀j,(F j).card ≤ B)
    (e : ℝ) (ep : 0 < e) (room : 3*(Fintype.card J:ℝ)*(B:ℝ)^2 < e^4) :
    ∃s : Finset I,∀j, |(((F j)∩s).card:ℝ)-(∑i∈F j,p i)|< e := by
  classical
  let val (s : Finset I) (j : J) := (((F j)∩s).card:ℝ)-(∑i∈F j,p i)
  let cost (s : Finset I) := ∑j,(val s j)^4
  have localBound (j:J) : (∑s : Finset I,(val s j)^4*probability univ p s) ≤ 3*(B:ℝ)^2 := by
    have c : ((F j).card:ℝ) ≤ B := by exact_mod_cast cap j
    exact (fourth (F j) p hp).trans (mul_le_mul_of_nonneg_left (by gcongr) (by norm_num))
  have all:=sum_le_sum (s:=univ) (fun j _=> localBound j)
  rw [sum_comm] at all
  simp only [←sum_mul,sum_const,card_univ,nsmul_eq_mul] at all
  obtain ⟨s,_,best⟩:=exists_min_image univ cost (univ_nonempty (α:=Finset I))
  have avg:=sum_le_sum (s:=univ) (fun u hu=> mul_le_mul_of_nonneg_right (best u hu) (nonneg univ p hp u))
  have total : (∑u : Finset I,probability univ p u)=1 := by simpa using mass_prob (univ:Finset I) p
  rw [←mul_sum,total,mul_one] at avg
  have bound : cost s < e^4 := by
    change (∑u,cost u*probability univ p u) ≤ _ at all
    nlinarith only [avg,all,room]
  refine ⟨s,fun j=>?_⟩
  have one : val s j^4 ≤ cost s := single_le_sum (f:=fun j=>(val s j)^4) (fun i _=> by positivity) (mem_univ j)
  change |val s j|< e
  by_contra! bad
  have comp:=pow_le_pow_left₀ ep.le bad 4
  rw [←abs_pow,abs_of_nonneg (show 0 ≤ val s j^4 by positivity)] at comp
  linarith only [one,bound,comp]
end ToroidalThin
namespace ToroidalThin
open Finset ToroidalPlacementGraph
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem fiberWeight (rows : Finset G) (O : G→Finset G) (f : G×G→Prop) [DecidablePred f] (w:G→ℝ) :
    (∑e∈(choices rows O).filter f,w e.1) = ∑i∈rows,((O i).filter (fun a=> f (i,a))).card*w i := by
  classical
  have expand (S : Finset G) (g : G→ℝ) :
      (∑x:G,if x∈S then g x else 0)=∑x∈S,g x := by rw [←sum_filter];simp
  simp only [choices,sum_filter,Fintype.sum_prod_type]
  rw [←expand rows]
  apply sum_congr rfl;intro i _
  by_cases hi : i∈rows
  · simp only [hi,true_and,if_true]
    rw [expand]
    rw [←sum_filter]
    simp
  · simp [hi]
theorem thin (rows : Finset G) (A O : G→Finset G) (w : G→ℝ)
    (hp : ∀i,0 ≤ w i ∧ w i ≤ 1) (D : ℕ) (e : ℝ) (ep : 0 < e)
    (room : 6*(Fintype.card G:ℝ)^3 < e^4)
    (mass : (∑i∈rows,(A i).card) ≤ Fintype.card G)
    (enough : ∀i∈rows,(D:ℝ)+e≤(O i).card*w i)
    (load : ∀x:G,(∑i∈rows,((O i).filter (fun a=> x-a∈A i)).card*w i)≤(D:ℝ)-e) :
    ∃P : G→Finset G,(∀i,P i⊆O i) ∧ (∀i∈rows,(P i).card=D) ∧
      ∀x:G,(∑i∈rows,((P i).filter (fun a=> x-a∈A i)).card) ≤ D := by
  classical
  let E:=choices rows O
  let vertex (t : Bool×G) := if t.1 then Vertex.out t.2 else Vertex.row t.2
  let F (t : Bool×G) := E.filter (fun a=> vertex t∈edge A a)
  have cap (t : Bool×G) : (F t).card ≤ Fintype.card G := by
    rcases t with ⟨b,x⟩
    cases b with
    | false =>
      change degree E (edge A) (.row x) ≤ _
      rw [row_degree];split
      · exact card_le_univ _
      · exact Nat.zero_le _
    | true =>
      change degree E (edge A) (.out x) ≤ _
      rw [out_degree]
      apply le_trans _ mass
      apply sum_le_sum;intro i _
      have sub : (O i).filter (fun a=> x-a∈A i)⊆(A i).image (fun y=> x-y) := by
        intro a ha;exact mem_image.mpr ⟨x-a,(mem_filter.mp ha).2,by abel⟩
      exact (card_le_card sub).trans card_image_le
  have condition : 3*(Fintype.card (Bool×G):ℝ)*(Fintype.card G:ℝ)^2 < e^4 := by
    simp only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [room]
  obtain ⟨s,close⟩:=sample F (fun a:G×G=> w a.1) (fun a=> hp a.1) (Fintype.card G) cap e ep condition
  let C (i:G):=(O i).filter (fun a=>(i,a)∈s)
  have graph : choices rows C=E∩s := by
    ext a
    simp only [C,E,choices,mem_filter,mem_inter,mem_univ,true_and]
    tauto
  have countEq (t : Bool×G) : degree (choices rows C) (edge A) (vertex t)=((F t)∩s).card := by
    unfold degree F
    rw [graph]
    congr 1
    ext a
    simp [and_assoc,and_left_comm,and_comm]
  have rowEnough (i:G) (hi:i∈rows) : D≤(C i).card := by
    have dev:=(abs_lt.mp (close (false,i))).1
    have pop : ((F (false,i)∩s).card)=(C i).card := (countEq _).symm.trans
      (by simpa only [vertex,Bool.false_eq_true,if_false,hi,if_true] using row_degree A C rows i)
    have exp : (∑a∈F (false,i),w a.1)=(O i).card*w i := by
      have each (a : G×G) (ha:a∈F (false,i)) : w a.1=w i :=
        congrArg w ((mem_row A a i).mp (mem_filter.mp ha).2).symm
      have deg : (F (false,i)).card=(O i).card := by
        change degree E (edge A) (.row i)=_
        rw [row_degree,if_pos hi]
      rw [sum_congr rfl each,sum_const,deg,nsmul_eq_mul]
    rw [pop,exp] at dev
    exact_mod_cast (by linarith only [dev,enough i hi] : (D:ℝ)≤(C i).card)
  have below (x:G) : (∑i∈rows,((C i).filter (fun a=> x-a∈A i)).card) ≤ D := by
    have dev:=(abs_lt.mp (close (true,x))).2
    have num : ((F (true,x)∩s).card)=∑i∈rows,((C i).filter (fun a=> x-a∈A i)).card :=
      (countEq _).symm.trans (out_degree A C rows x)
    have exp : (∑a∈F (true,x),w a.1)=(∑i∈rows,((O i).filter (fun a=> x-a∈A i)).card*w i) := by
      change (∑a∈(choices rows O).filter (fun a=> Vertex.out x∈edge A a),w a.1)=_
      rw [fiberWeight];simp
    rw [num,exp,Nat.cast_sum] at dev
    exact_mod_cast (by linarith only [dev,load x] :
      ((∑i∈rows,((C i).filter (fun a=> x-a∈A i)).card):ℝ) ≤ D)
  have get (i:G) : ∃P⊆C i,i∈rows → P.card=D := by
    by_cases h:i∈rows
    · obtain ⟨P,sub,size⟩:=exists_subset_card_eq (rowEnough i h)
      exact ⟨P,sub,fun _=> size⟩
    · exact ⟨∅,empty_subset _,fun bad=>(h bad).elim⟩
  choose P sub size using get
  refine ⟨P,fun i=>(sub i).trans (filter_subset _ _),size,fun x=>?_⟩
  apply le_trans _ (below x)
  apply sum_le_sum;intro i _
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨sub i (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
end ToroidalThin
namespace ToroidalFourLoad
open Finset ToroidalReserveCounts
variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
theorem lost_candidates (O B bad:Finset G) :
    O.card ≤ (O∩allowed B bad).card+B.card*bad.card := by
  let U:=allowed B bad
  have all:=available B bad
  have total:=card_compl_add_card U
  have sub:O\(O∩U)⊆Uᶜ := fun _ ha=> mem_compl.mpr fun h=>
    (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  have loss:=card_le_card sub
  have split:(O\(O∩U)).card+(O∩U).card=O.card := card_sdiff_add_card_eq_card inter_subset_left
  change Fintype.card G ≤ U.card+B.card*bad.card at all
  change O.card ≤ (O∩U).card+B.card*bad.card
  omega
theorem prune_thin (rows bad:Finset G) (B O:G→Finset G) (q:G→ℝ) (R D:ℕ) (e:ℝ)
    (ep:0 < e) (leD:e ≤ D) (moment:6*(Fintype.card G:ℝ)^3 < e^4)
    (mass:(∑i∈rows,(B i).card) ≤ Fintype.card G)
    (small:∀i∈rows,(B i).card ≤ R) (prob:∀i,0 ≤ q i ∧ q i ≤ 1)
    (loss:(R:ℝ)*bad.card ≤ e)
    (enough:∀i∈rows,(D:ℝ)+2*e ≤ (O i).card*q i)
    (cool:∀x:G,x∉bad→(∑i∈rows,((O i).filter (fun a=> x-a∈B i)).card*q i) ≤ (D:ℝ)-e) :
    ∃P:G→Finset G,(∀i,P i⊆O i) ∧ (∀i∈rows,(P i).card=D) ∧
      (∀x:G,(∑i∈rows,((P i).filter (fun a=> x-a∈B i)).card) ≤ D) ∧
      ∀i:G,∀a∈P i,∀z∈B i,z+a∉bad := by
  let C (i:G):=O i ∩ allowed (B i) bad
  have inside (i:G) : C i⊆O i := inter_subset_left
  have off (i a:G) (ha:a∈C i) (z:G) (hz:z∈B i) : z+a∉bad :=
    (mem_filter.mp (mem_inter.mp ha).2).2 z hz
  have width (i:G) (hi:i∈rows) : (D:ℝ)+e ≤ (C i).card*q i := by
    have sub:(O i).card ≤ (C i).card+R*bad.card :=
      (lost_candidates (O i) (B i) bad).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (small i hi)) _)
    have cast:((O i).card:ℝ) ≤ (C i).card+(R:ℝ)*bad.card := by exact_mod_cast sub
    have increased:((O i).card:ℝ) ≤ (C i).card+e := by linarith only [cast,loss]
    have lose:=mul_le_mul_of_nonneg_right increased (prob i).1
    have eq:=mul_le_mul_of_nonneg_left (prob i).2 ep.le
    nlinarith only [lose,eq,enough i hi]
  have capacity (x:G) : (∑i∈rows,((C i).filter (fun a=> x-a∈B i)).card*q i) ≤ (D:ℝ)-e := by
    by_cases bx:x∈bad
    · have none (i:G) : (C i).filter (fun a=> x-a∈B i)=∅ := by
        apply filter_eq_empty_iff.mpr; intro a ha anchor
        exact off i a ha (x-a) anchor (by simpa only [sub_add_cancel] using bx)
      simpa only [none,card_empty,Nat.cast_zero,zero_mul,sum_const_zero] using sub_nonneg.mpr leD
    · apply le_trans _ (cool x bx)
      apply sum_le_sum;intro i _
      apply mul_le_mul_of_nonneg_right _ (prob i).1
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (inside i))
  obtain ⟨P,sub,regular,bounded⟩:=ToroidalThin.thin rows B C q prob D e ep moment mass width capacity
  exact ⟨P,fun i=>(sub i).trans (inside i),regular,bounded,fun i a ha=> off i a (sub i ha)⟩
end ToroidalFourLoad
namespace ToroidalArbitraryRoute
open Finset ToroidalFourLarge ToroidalNibbleExplicit
open scoped Classical
variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
def activeRow (good : Finset G) (A : G → Finset G) (i : G) : Finset G :=
  if i ∈ good then A i else ∅
theorem active_gap (named good : Finset G) (A : G → Finset G) (x y : G) (ne : x ≠ y) :
    (∑ i : G, (univ.filter (fun a => x-a ∈ anchorSet named (activeRow good A i) ∧
          y-a ∈ anchorSet named (activeRow good A i))).card) ≤
      ∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) (y-x)).card := by
  apply (anchor_gap named (activeRow good A) x y ne).trans
  apply le_of_eq
  have one (i : G) : (ToroidalTwoGiant.sourcePairs named (activeRow good A i) (y-x)).card =
      if i ∈ good then (ToroidalTwoGiant.sourcePairs named (A i) (y-x)).card else 0 := by
    by_cases hi : i ∈ good
    · simp [activeRow, hi]
    · simp [activeRow, hi, ToroidalTwoGiant.sourcePairs]
  simp only [one, ← sum_filter]
  simp
theorem allowed_fraction (A holes : Finset G) (R : ℕ) (θ : ℝ) (width : A.card ≤ R)
    (loss : (R : ℝ)*holes.card ≤ θ*Fintype.card G) :
    (1-θ)*Fintype.card G ≤ (ToroidalReserveCounts.allowed A holes).card := by
  have available : (Fintype.card G : ℝ) ≤
      (ToroidalReserveCounts.allowed A holes).card + (A.card : ℝ)*holes.card := by
    exact_mod_cast ToroidalReserveCounts.available A holes
  have hw : (A.card : ℝ) ≤ R := by exact_mod_cast width
  have spent := (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) holes.card)).trans loss
  linarith only [available, spent]
structure Sample {K : Type} [Fintype K] [DecidableEq K]
    (A : G → Finset G) (named medium good holes : Finset G) where
  saved : Finset G
  ordinary : G → Finset G
  reserve : G → Finset G
  tile : K → Finset G
  kind : G → G → K
  pass : K → G → Prop
  templates : ∀ i ∈ good, ∀ z ∈ anchorSet named (A i),
    tile (kind i z) = template (anchorType named (A i) z)
  separate : ∀ x y : G, x ≠ y → Disjoint (footprint tile pass x) (footprint tile pass y)
  unsaved : ∀ x z : G, z ∈ footprint tile pass x → z ∉ saved
  legal : ∀ i ∈ good, ordinary i ⊆ ToroidalReserveCounts.allowed (A i) holes
  accepted : ∀ i ∈ good, ∀ a ∈ ordinary i, ∀ z ∈ anchorSet named (A i), pass (kind i z) (z+a)
  reserved : ∀ i ∈ medium, ∀ a ∈ reserve i, ∀ x ∈ A i, x+a ∈ saved \ holes
theorem route {K : Type} [Fintype K] [DecidableEq K] (A : G → Finset G)
    (named medium good holes bad : Finset G) (S : Sample (K := K) A named medium good holes)
    (R b c it D : ℕ) (q : G → ℝ) (e : ℝ)
    (rp : 0 < R) (bp : 0 < b) (cp : 0 < c) (en : Enough b (R+2) it)
    (big : onset c b it + R*factor (R+2) R c b it ≤ Fintype.card G)
    (dense : Fintype.card G ≤ c*D) (cap : D ≤ Fintype.card G)
    (gm : good ⊆ medium) (width : ∀ i ∈ medium, (A i).card ≤ R)
    (mass : (∑ i ∈ good, (A i).card) ≤ Fintype.card G)
    (gap : ∀ d : G, d ≠ 0 → factor (R+2) R c b it *
      (∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) d).card) ≤ Fintype.card G)
    (ep : 0 < e) (leD : e ≤ D) (moment : 6*(Fintype.card G : ℝ)^3 < e^4)
    (prob : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (loss : (R : ℝ)*bad.card ≤ e)
    (enough : ∀ i ∈ good, (D : ℝ)+2*e ≤ (S.ordinary i).card*q i)
    (cool : ∀ x : G, x ∉ bad →
      (∑ i ∈ good, ((S.ordinary i).filter (fun a => x-a ∈ anchorSet named (A i))).card*q i)
        ≤ (D : ℝ)-e)
    (room : ∀ i ∈ medium, ((medium \ good).card + Fintype.card G / b)*R^2 < (S.reserve i).card) :
    ∃ f : G → G, (∀ i ∈ medium, ∀ x ∈ A i, x+f i ∉ holes) ∧
      ∀ i ∈ medium, ∀ j ∈ medium, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x+f i ≠ y+f j := by
  let B (i : G) := anchorSet named (activeRow good A i)
  have eqB (i : G) (hi : i ∈ good) : B i = anchorSet named (A i) := by
    simp [B, activeRow, hi]
  have sub (i : G) (hi : i ∈ good) : B i ⊆ A i := (eqB i hi) ▸ anchor_sub named (A i)
  have small (i : G) (hi : i ∈ good) := (card_le_card (sub i hi)).trans (width i (gm hi))
  have bm := (sum_le_sum (fun i hi => card_le_card (sub i hi))).trans mass
  have coolB (x : G) (hx : x ∉ bad) :
      (∑ i ∈ good, ((S.ordinary i).filter (fun a => x-a ∈ B i)).card*q i) ≤ (D : ℝ)-e := by
    apply le_trans _ (cool x hx)
    exact le_of_eq (sum_congr rfl (fun i hi => by rw [eqB i hi]))
  obtain ⟨W,subW,regular,load,_⟩ := ToroidalFourLoad.prune_thin good bad B S.ordinary q R D e
    ep leD moment bm small prob loss enough coolB
  have covering (i : G) (hi : i ∈ good) (a : G) (ha : a ∈ W i) :
      ∀ x ∈ A i, ∃ z ∈ B i, x+a ∈ footprint S.tile S.pass (z+a) := by
    rw [eqB i hi]
    exact row_footprint named (A i) S.tile (S.kind i) S.pass (S.templates i hi) a
      (S.accepted i hi a (subW i ha))
  obtain ⟨_,place⟩ := place_at R b c it rp bp cp en
  apply place A B W S.reserve (footprint S.tile S.pass) medium good holes S.saved D big dense cap gm
    width regular sub S.separate covering load _ _ S.reserved room
  · intro x y ne
    exact (Nat.mul_le_mul_left _ (active_gap named good A x y ne)).trans (gap (y-x) (sub_ne_zero.mpr ne.symm))
  · intro i hi a ha x hx
    obtain ⟨z,_,hit⟩ := covering i hi a ha x hx
    exact fun hu => (mem_union.mp hu).elim (S.unsaved _ _ hit)
      ((mem_filter.mp (S.legal i hi (subW i ha))).2 x hx)
end ToroidalArbitraryRoute
namespace ToroidalArbitraryRoute
open Finset ToroidalFourLarge ToroidalNibbleExplicit
open scoped Classical
variable {G K : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]
  [Fintype K] [DecidableEq K]
noncomputable def rowSample {V : Type*} [Fintype V] [Nonempty V]
    (A : G → Finset G) (named medium good holes saved : Finset G)
    (tile : K → Finset G) (kind : G → G → K)
    (pass : K → G → (G → V) → Prop) (useReserve : Unit → G → (G → V) → Prop) (f : G → V)
    (shapes : ∀ i ∈ good, ∀ z ∈ anchorSet named (A i), tile (kind i z) = template (anchorType named (A i) z))
    (apart : ∀ x y : G, x ≠ y →
      Disjoint (footprint tile (fun k z => pass k z f) x) (footprint tile (fun k z => pass k z f) y))
    (clear : ∀ x z : G, z ∈ footprint tile (fun k u => pass k u f) x → z ∉ saved)
    (inc : ∀ z, useReserve () z f → z ∈ saved) : Sample (K := K) A named medium good holes where
  saved := saved
  ordinary i := rowOptions (A i) holes (anchorSet named (A i)) (kind i) pass f
  reserve i := rowOptions (A i) holes (A i) (fun _ => ()) useReserve f
  tile := tile
  kind := kind
  pass k x := pass k x f
  templates := shapes
  separate := apart
  unsaved := clear
  legal _ _ := filter_subset ..
  accepted _ _ _ ha := (mem_filter.mp ha).2
  reserved i _ a ha x hx :=
    mem_sdiff.mpr ⟨inc (x+a) ((mem_filter.mp ha).2 x hx),
      (mem_filter.mp (mem_filter.mp ha).1).2 x hx⟩
theorem route_of_rates (R : ℕ) (rp : 0 < R) (σ κ : ℝ)
    (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) :
    ∃ b P N : ℕ, 0 < b ∧ 0 < P ∧
    ∀ {G K : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype K] [DecidableEq K]
      (A : G → Finset G) (named medium good holes bad : Finset G) (S : Sample (K := K) A named medium good holes)
      (q π : G → ℝ),
      N ≤ Fintype.card G → good ⊆ medium → (∀ i ∈ medium, (A i).card ≤ R) →
      (∑ i ∈ good, (A i).card) ≤ Fintype.card G →
      (∀ d : G, d ≠ 0 → P*(∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) d).card) ≤ Fintype.card G) →
      b*(medium \ good).card ≤ Fintype.card G →
      (R : ℝ)*bad.card ≤ tol σ κ*Fintype.card G →
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) → (∀ i ∈ good, q i*π i = κ) →
      (∀ i ∈ good, (1-σ/4)*Fintype.card G*π i-tol σ κ*Fintype.card G ≤ (S.ordinary i).card) →
      (∀ x : G, x ∉ bad → (∑ i ∈ good,
        ((S.ordinary i).filter (fun a => x-a ∈ anchorSet named (A i))).card*q i)
        ≤ (1-2*σ)*κ*Fintype.card G) →
      (∀ i ∈ medium, κ*Fintype.card G/2 ≤ (S.reserve i).card) →
      ∃ f : G → G, (∀ i ∈ medium, ∀ x ∈ A i, x+f i ∉ holes) ∧
        ∀ i ∈ medium, ∀ j ∈ medium, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x+f i ≠ y+f j := by
  obtain ⟨b,it,N,bp,en,br,large⟩ := parameters R σ κ sp sl kp k1
  have pp := (place_at R b b it rp bp bp en).1
  refine ⟨b,factor (R+2) R b b it,N,bp,pp,?_⟩
  intro G K _ _ _ _ _ A named medium good holes bad S q π side gm width mass gaps few loss prob balance old cool free
  let n := Fintype.card G
  obtain ⟨np,big,dense,cap,unit,leD,moment⟩ := large n side
  have ep : 0 < tol σ κ*n := mul_pos (by unfold tol; positivity) (by exact_mod_cast np)
  apply route A named medium good holes bad S R b b it (degree σ κ n) q (tol σ κ*n)
    rp bp bp en big dense cap gm width mass gaps ep leD moment prob loss
  · intro i hi
    exact width_of_rate sp sl kp n (S.ordinary i).card (π i) (q i) (balance i hi) (prob i) (old i hi)
  · intro x hx
    exact (cool x hx).trans (cap_of_rate n unit)
  · intro i hi
    exact reserve_room n b R (medium \ good).card (S.reserve i).card np br few (free i hi)
end ToroidalArbitraryRoute
namespace ToroidalArbitraryRoute
open Finset ToroidalFourLoad
open ToroidalFourLarge (Packed PaletteLabel rowOptions anchorSet template anchorType footprint reserveTest)
open ToroidalFiniteWindow (paletteTest slotWeight)
open scoped Classical
variable {G K : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] [Fintype K] [DecidableEq K]
variable {J T C : Type*} [Fintype J] [LinearOrder J] [Nonempty J]
  [Fintype T] [Nonempty T] [DecidableEq T] [Fintype C] [Nonempty C] [DecidableEq C]
structure DrawResult (A : G → Finset G) (named medium good holes : Finset G)
    (q π : G → ℝ) (R : ℕ) (σ κ : ℝ) where
  sample : Sample (K := K) A named medium good holes
  bad : Finset G
  loss : (R : ℝ)*bad.card ≤ tol σ κ*Fintype.card G
  count : ∀ i ∈ good, (1-σ/4)*Fintype.card G*π i-tol σ κ*Fintype.card G ≤ (sample.ordinary i).card
  cool : ∀ x : G, x ∉ bad → (∑ i ∈ good,
    ((sample.ordinary i).filter (fun a => x-a ∈ anchorSet named (A i))).card*q i)
      ≤ (1-2*σ)*κ*Fintype.card G
  reserve : ∀ i ∈ medium, κ*Fintype.card G/2 ≤ (sample.reserve i).card
theorem from_draw {dim : ℕ} (A : G → Finset G) (named medium good holes : Finset G)
    (gens : Fin dim → G) (m : ℕ) (tile centers : K → Finset G) (kind : G → G → K)
    (classifier : T → K) (clear reserved : Finset C)
    (packed : ∀ k, Packed (tile k) (centers k)) (zero : ∀ k, 0 ∈ tile k)
    (sep : Disjoint clear reserved)
    (shapes : ∀ i ∈ good, ∀ z ∈ anchorSet named (A i), tile (kind i z) = template (anchorType named (A i) z))
    (R : ℕ) (σ κ : ℝ) (q : G → ℝ) (f : G → PaletteLabel G J T C)
    (sl : σ ≤ 1/8) (kp : 0 < κ) :
    let B i := anchorSet named (A i)
    let tags k := univ.filter (fun u => classifier u = k)
    let pass := paletteTest (J:=J) gens m tile centers tags clear
    let rate k := slotWeight (J:=J) gens m (tile k) (centers k) (tags k) clear
    let π i := ∏ z ∈ B i, rate (kind i z)
    let δ : ℝ := (reserved.card:ℝ)/Fintype.card C
    let cut := (1-2*σ)*κ*Fintype.card G
    let bad := hot univ (score good B kind pass q) cut f
    (∀ i ∈ good, 0 ≤ q i) →
    (R : ℝ)*bad.card ≤ tol σ κ*Fintype.card G →
    (∀ i ∈ good, (1-σ/4)*Fintype.card G*π i-tol σ κ*Fintype.card G ≤
      (rowOptions (A i) holes (B i) (kind i) pass f).card) →
    (∀ i ∈ medium, (1-σ/4)*Fintype.card G*δ^(A i).card-tol σ κ*Fintype.card G ≤
      (rowOptions (A i) holes (A i) (fun _ => ()) (reserveTest reserved) f).card) →
    (∀ i ∈ medium, κ ≤ δ^(A i).card) →
    Nonempty (DrawResult (K:=K) A named medium good holes q π R σ κ) := by
  intro B tags pass rate π δ cut bad qnon loss count save low
  let pool : Finset G := univ.filter (fun z => (f z).2.2.2 ∈ reserved)
  obtain ⟨sepF,unique,clean⟩ := ToroidalFiniteWindow.physical_data gens m tile centers packed zero classifier clear f
  have unsaved (x z : G) (hit : z ∈ footprint tile (fun k u => pass k u f) x) : z ∉ pool :=
    fun hz => disjoint_left.mp sep (clean x z hit) (mem_filter.mp hz).2
  let S := rowSample A named medium good holes pool tile kind pass (reserveTest reserved) f shapes
    sepF unsaved (fun z hz => mem_filter.mpr ⟨mem_univ _,hz⟩)
  let O i := rowOptions (A i) holes (B i) (kind i) pass f
  have accepts (i : G) (_ : i ∈ good) (a : G) (ha : a ∈ O i) :
      ∀ z ∈ B i, pass (kind i z) (z+a) f := (mem_filter.mp ha).2
  have cutpos : 0 ≤ cut := mul_nonneg (mul_nonneg (by linarith only [sl]) kp.le) (Nat.cast_nonneg _)
  refine ⟨⟨S,bad,loss,count,?_,?_⟩⟩
  · intro x hx
    have each (k : K) (hk : k ∈ (univ : Finset K)) : score good B kind pass q k x f ≤ cut :=
      le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,k,hk,h⟩))
    exact physical_incidence good B O kind univ pass q x f cut cutpos qnon
      (fun _ _ _ _ => mem_univ _) accepts (fun k l => unique k l x) each
  · intro i hi
    exact reserve_of_rate sl kp _ _ _ (save i hi) (low i hi)
theorem place_draw (R : ℕ) (rp : 0 < R) (σ κ : ℝ)
    (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) :
    ∃ b P N : ℕ, 0 < b ∧ 0 < P ∧
    ∀ {G K : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype K] [DecidableEq K]
      (A : G → Finset G) (named medium good holes : Finset G) (q π : G → ℝ),
      N ≤ Fintype.card G → good ⊆ medium → (∀ i ∈ medium, (A i).card ≤ R) →
      (∑ i ∈ good, (A i).card) ≤ Fintype.card G →
      (∀ d : G, d ≠ 0 → P*(∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) d).card) ≤ Fintype.card G) →
      b*(medium \ good).card ≤ Fintype.card G →
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) → (∀ i ∈ good, q i*π i=κ) →
      Nonempty (DrawResult (K:=K) A named medium good holes q π R σ κ) →
      ∃ f : G → G, (∀ i ∈ medium, ∀ x ∈ A i, x+f i ∉ holes) ∧
        ∀ i ∈ medium, ∀ j ∈ medium, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x+f i ≠ y+f j := by
  obtain ⟨b,P,N,bp,pp,take⟩ := route_of_rates R rp σ κ sp sl kp k1
  refine ⟨b,P,N,bp,pp,?_⟩
  intro G K _ _ _ _ _ A named medium good holes q π side gm width mass gap few prob balance draw
  obtain ⟨D⟩ := draw
  exact take A named medium good holes D.bad D.sample q π side gm width mass gap few D.loss prob
    balance D.count D.cool D.reserve
end ToroidalArbitraryRoute
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalTripleSlack
open ToroidalGeneralRuleWindow
open Finset ToroidalFiniteWindow ToroidalGapMoment ToroidalRoughDesign
open ToroidalFourLarge (anchorSet PaletteLabel)
open ToroidalArbitraryRoute (DrawResult from_draw tol)
open scoped Classical
theorem rough_draw {n dim:ℕ} [NeZero n] (side : Admissible n) (c:Fin (dim+1)→Fin n)
    (raw:Fin n→Finset (Fin n)) (medium good holes:Finset (Fin n)) (m:ℕ) (L:ℝ)
    (incl:good⊆medium) (cap:∀i∈medium,(raw i).card ≤ 64) (two:∀i∈good,2≤(raw i).card)
    (budget:ToroidalGeneralRuleCost.mixedTotal (named c) ∅ raw ≤ 997/1000*(n:ℝ))
    (ratio:(1-1/(2:ℝ)^20)*(box (generators c) (m+2)).card≤(box (generators c) m).card)
    (blocked:10^18*holes.card ≤ n) (lp:0 < L) :
    let σ:ℝ:=1/65536
    let κ:=thirdKappa dim
    let e:=tol σ κ
    let H:=named c
    let g:=generators c
    let B i:=anchorSet H (raw i)
    e ≤ 2*L →
    (∀i∈good,((B i).card:ℝ)*(box g (m+2)).card ≤ L) →
    (∀i∈medium,((raw i).card:ℝ) ≤ L) →
    (∀i∈good,∀s:Fin n,∀thirdZ∈B i,∀w∈B i,thirdZ≠w→Disjoint
      (shiftBox g (thirdZ+s) (m+2)) (shiftBox g (w+s) (m+2))) →
    2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*L^2)) ≤ 1/4 →
    (∀v:ℝ,v*(σ*κ*n)^2 ≤ (n:ℝ)*Fintype.card (Kind H)*((((box g (m+2)).card:ℝ)^2)*
      ∑d∈univ.erase 0,((∑i:Fin n,(ToroidalTwoGiant.sourcePairs H (raw i) d).card:ℕ):ℝ)^2) →
      4*v ≤ e*n/64) →
    ∃ q π : Fin n→ℝ, (∀i,0 ≤ q i ∧ q i ≤ 1) ∧ (∀i∈good,q i*π i=κ) ∧
      Nonempty (DrawResult (K:=Kind H) raw H medium good holes q π 64 σ κ) := by
  classical
  intro σ κ e H g B top size rsize apart tail room
  have kp:0<κ:=thirdKappa_pos dim
  have ep:0 < e:=by dsimp only [e,tol,σ];positivity
  obtain ⟨P,name,packed,rp,enough,relative⟩ := rough_design side c m ∅ good raw
    (fun i hi=>⟨two i hi,cap i (incl hi),Finset.disjoint_empty_right _⟩) budget ratio
  let J:=Priority dim (2^20) m
  let who i thirdZ:=kind H (raw i) thirdZ
  let tags (k:Kind H):Finset (ThirdTag H):=univ.filter (fun a=> name a=k)
  let rate (k:Kind H):=slotWeight (J:=J) g m (shape k) (P k) (tags k) clear
  let π i:=∏a∈B i,rate (who i a)
  let q:=thin good B who rate κ
  have balance:=thin_spec good B who rate κ kp enough
  have room' (v:ℝ) : v*(σ*κ*(Fintype.card (Fin n):ℝ))^2 ≤ (Fintype.card (Fin n):ℝ)*Fintype.card (Kind H)*
      ((((box g (m+2)).card:ℝ)^2)*∑d∈univ.erase 0,((∑i:Fin n,(ToroidalTwoGiant.sourcePairs H (raw i) d).card:ℕ):ℝ)^2) →
      4*v ≤ e*n/64 := by simpa only [Fintype.card_fin] using room v
  obtain ⟨f,hot,ordinary,save⟩ := select (J:=J) good medium H holes incl raw who g m shape P tags clear reserved
    (fun k=>⟨0,(geometry c k).1⟩) (fun k=>(geometry c k).2.1) L e σ κ (e*n/64)
    lp ep.le top (by norm_num [σ]) kp size rsize cap (by simpa only [Fintype.card_fin] using blocked)
    apart (by simpa only [Fintype.card_fin] using tail) rp enough
    (by simpa only [Fintype.card_fin,demand] using relative) room'
  refine ⟨q,π,balance.1,balance.2,?_⟩
  apply from_draw raw H medium good holes g m shape P who name clear reserved packed (fun k=>(geometry c k).1)
    (Finset.disjoint_left.mpr (fun _ hz occupied => (Finset.mem_compl.mp hz) occupied)) (fun i hi thirdZ _=> shape_match H (raw i) thirdZ (cap i (incl hi))) 64 σ κ q f
    (by norm_num [σ]) kp (fun i _=>(balance.1 i).1)
  · apply (le_div_iff₀' (by norm_num : (0:ℝ)<64)).mp
    simpa only [Fintype.card_fin] using hot
  · intro i hi
    have frac:1-σ/4 ≤ freeFraction := by norm_num [σ,freeFraction]
    apply le_trans _ (ordinary i hi).le
    gcongr
    · exact Finset.prod_nonneg (fun thirdZ _=>(rp _).le)
  · intro i hi
    have frac:1-σ/4 ≤ freeFraction := by norm_num [σ,freeFraction]
    apply le_trans _ (save i hi).le
    gcongr
  · exact fun i hi=> thirdReserve_floor dim _ (cap i hi)
end ToroidalGeneralRuleCriterion
namespace ToroidalFiniteWindow
open Finset
open ToroidalFourLarge (template anchorType pivot_mem anchorSet nearRows anchor_sub anchor_light)
open scoped Classical
variable {dim : ℕ}
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem template_box (c : Fin (dim+1) → G) (R : Finset G) (z : G) :
    template (anchorType (named c) R z) ⊆ box (generators c) 1 := by
  let S := named c ∩ R
  by_cases useNamed : z ∈ named c ∧ 2 ≤ S.card
  · rw [show anchorType (named c) R z = some S from if_pos useNamed]
    have occupied : S.Nonempty := card_pos.mp (by omega)
    exact offsets c S inter_subset_left (pivot_mem occupied)
  · rw [show anchorType (named c) R z = none from if_neg useNamed]
    exact singleton_subset_iff.mpr (box_zero ..)
theorem disjoint_boxes (H:Finset G) (R:G→Finset G) (g : Fin dim → G) (i:G) (m:ℕ)
    (good:i∉nearRows H (box g (m+m)) R) (z w:G) (hz:z∈anchorSet H (R i))
    (hw:w∈anchorSet H (R i)) (ne:z≠w) (t:G) :
    Disjoint (shiftBox g (z+t) m) (shiftBox g (w+t) m) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,eu⟩:=mem_map.mp hx
  obtain ⟨v,hv,ev⟩:=mem_map.mp hy
  change u+(z+t)=x at eu
  change v+(w+t)=x at ev
  have gap : w-z=u+(-v) := by
    calc
      w-z = (v+(w+t))-(v+(z+t)) := by abel
      _ = (u+(z+t))-(v+(z+t)) := by rw [ev,eu]
      _ = u+-v := by abel
  have mem : w-z∈box g (m+m) := gap ▸ box_add hu (box_neg hv)
  apply good
  refine mem_biUnion.mpr ⟨w-z,mem_erase.mpr ⟨sub_ne_zero.mpr ne.symm,mem⟩,mem_filter.mpr ⟨mem_univ _,z,?_⟩⟩
  have xy : z+(w-z)=w := by abel
  exact mem_filter.mpr ⟨mem_univ _,anchor_sub _ _ hz,by rw [xy];exact anchor_sub _ _ hw,
    by rw [xy];exact anchor_light _ _ hz hw ne⟩
end ToroidalFiniteWindow
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalTripleSlack
open ToroidalGeneralRuleWindow
open Finset ToroidalFiniteWindow ToroidalRoughDesign ToroidalArbitraryRoute
open scoped Classical
theorem fixed_head : ToroidalGeneralRuleCriterion.FixedHead := by
  intro dim
  let σ:ℝ:=1/65536
  let κ:=thirdKappa dim
  have sp:0<σ:=by norm_num [σ]
  have sl:σ ≤ 1/8:=by norm_num [σ]
  have kp:0<κ:=thirdKappa_pos dim
  have k1:κ ≤ 1:=thirdKappa_le_one dim
  obtain ⟨M,radius⟩:=uniform_radius (dim:=dim) (1-1/(2:ℝ)^20) (by norm_num) (by norm_num)
  obtain ⟨b,P,N,bp,pp,place⟩:=place_draw 64 (by decide) σ κ sp sl kp k1
  obtain ⟨F,N',fp,check⟩:=third_window_limits dim M b P κ kp
  refine ⟨F,max N N',fp,?_⟩
  intro n inst s big sparse side c raw mass cap budget gaps holes blocked
  let medium:=ToroidalTwoLarge.mediumRows raw
  let H:=named c
  let g:=generators c
  obtain ⟨i,im,ratio⟩:=radius g
  let m:=2*i
  let good:=windowGood c raw m
  let L:=windowL dim M
  have nd:N ≤ n:=(Nat.le_max_left ..).trans big
  have nc:N'≤ n:=(Nat.le_max_right ..).trans big
  have bds:=check s m nc sparse (show m ≤ M by dsimp only [m];omega) c raw cap gaps
  have gm:good⊆medium:=sdiff_subset
  have two (j:Fin n) (hj:j∈good):2≤(raw j).card:=(mem_filter.mp (gm hj)).2.1
  have width (j:Fin n) (_:j∈medium):(raw j).card ≤ 64:=cap j
  have one : 1≤((2*(M+2)+1)^dim:ℕ) := Nat.one_le_pow _ _ (by omega)
  have L64 : 64 ≤ L := by
    have h : (1:ℝ) ≤ ((2*(M+2)+1 : ℕ)^dim : ℕ) := by exact_mod_cast one
    dsimp [L,windowL]
    exact le_trans (by norm_num : (64:ℝ) ≤ 64*1) (mul_le_mul_of_nonneg_left h (by norm_num))
  have top:tol σ κ ≤ 2*L := by dsimp only [tol,σ];linarith only [k1,L64]
  have aside (j:Fin n) (hj:j∈good) (u thirdZ:Fin n) (hz:thirdZ∈ToroidalFourLarge.anchorSet H (raw j))
      (w:Fin n) (hw:w∈ToroidalFourLarge.anchorSet H (raw j)) (ne:thirdZ≠w) :=
    disjoint_boxes H raw g j (m+2) (mem_sdiff.mp hj).2 thirdZ w hz hw ne u
  obtain ⟨q,π,prob,scale,draw⟩:=rough_draw side c raw medium good holes m L gm width two budget
    ratio blocked (lt_of_lt_of_le (by norm_num : (0:ℝ)<64) L64) top bds.size bds.rsize aside bds.tail bds.hot
  exact place (K:=Kind H) raw H medium good holes q π (by simpa only [Fintype.card_fin] using nd)
    gm width
    (by simpa only [Fintype.card_fin] using ((sum_le_sum_of_subset (subset_univ good)).trans mass))
    (by simpa only [Fintype.card_fin] using bds.gap)
    (by simpa only [Fintype.card_fin] using bds.near) prob scale draw
end ToroidalGeneralRuleCriterion
namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
theorem all_boards : ∃N:ℕ, ∀n ≥ N, ToroidalGeneralRuleCost.MeanBound n → Admissible n → OMA.S_mo_271115.hasColumnTransversal n :=
  of_horizontal fixed_head
end ToroidalGeneralRuleCriterion

namespace ToroidalEffective
open ToroidalNibbleExplicit ToroidalArbitraryRoute ToroidalTripleSlack


def invRate (dim:ℕ) : ℕ := (2^25*(2^(dim+1)+1))^64

theorem invRate_pos (dim:ℕ) : 0 < invRate dim := by unfold invRate;positivity

theorem rate_eq (dim:ℕ) : thirdKappa dim=1/(invRate dim:ℝ) := by
  unfold thirdKappa thirdZ invRate
  push_cast
  rw [div_pow,one_pow]
  norm_num

def matchB (R K:ℕ) : ℕ := (4*R^2+4)*K+1

def matchRounds (R b:ℕ) : ℕ := 32*(B b)^2*(R+3)

def matchFactor (R K:ℕ) : ℕ :=
  factor (R+2) R (matchB R K) (matchB R K) (matchRounds R (matchB R K))

def matchN (R K:ℕ) : ℕ :=
  let b:=matchB R K
  let t:=matchRounds R b
  let E:=524288*K
  onset b b t+R*matchFactor R K+(6*E^4+E+4*K+1)+1

theorem enough (R b:ℕ) (bp:0 < b) : Enough b (R+2) (matchRounds R b) := by
  let C:ℝ:=B b
  let u:ℝ:=1/(32*C*(R+3))
  have one:1 ≤ C:=by dsimp [C];exact_mod_cast (by dsimp [B];omega:1 ≤ B b)
  have cp:0 < C:=lt_of_lt_of_le zero_lt_one one
  have rp:0<(R:ℝ)+3:=by positivity
  have up:0 < u:=by dsimp [u];positivity
  have u1:u ≤ 1:=by unfold u;apply (div_le_one (by positivity)).mpr;nlinarith only [one,Nat.cast_nonneg (α:=ℝ) R,mul_nonneg cp.le (Nat.cast_nonneg (α:=ℝ) R)]
  let j:=matchRounds R b
  have size:(j:ℝ)*u=C:=by
    simp only [j,matchRounds,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add]
    change 32*C^2*((R:ℝ)+3)*(1/(32*C*((R:ℝ)+3)))=C
    field_simp <;> ring
  have grow:=one_add_mul_le_pow (show -(2:ℝ) ≤ u by linarith only [up]) j
  rw [size] at grow
  have bound:(1-u)*(1+u) ≤ 1:=by nlinarith only [sq_nonneg u]
  have pp:0<1+u:=by linarith only [up]
  have product:(1-u)^j*(1+u)^j ≤ 1:=by
    rw [←mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr u1) pp.le) bound j
  have gt:C<(1+u)^j:=by linarith only [grow]
  have loss:1-activation (R+2) (B b)/4=1-u:=by
    dsimp [activation,u,C]
    push_cast
    rw [div_div]
    congr 2 <;> ring
  unfold Enough
  rw [loss]
  have bnd:(1-u)^j ≤ 1/((1+u)^j):=(le_div_iff₀ (pow_pos pp j)).mpr product
  exact bnd.trans_lt (one_div_lt_one_div_of_lt cp gt)
end ToroidalEffective

namespace ToroidalEffective
open ToroidalArbitraryRoute ToroidalNibbleExplicit
theorem rates (R : ℕ) (σ κ : ℝ) (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) (K:ℕ) (kP:0 < K) (hs:σ=1/65536) (hk:κ=1/(K:ℝ)) :
    let b:=matchB R K; let it:=matchRounds R b; let N:=matchN R K; 0 < b ∧ Enough b (R+2) it ∧ 4*(R:ℝ)^2 < (b:ℝ)*κ ∧
    ∀ n ≥ N, 0 < n ∧ onset b b it + R*factor (R+2) R b b it ≤ n ∧
      n ≤ b*degree σ κ n ∧ degree σ κ n ≤ n ∧ 1 ≤ tol σ κ*n ∧
      tol σ κ*n ≤ (degree σ κ n:ℝ) ∧ 6*(n:ℝ)^3 < (tol σ κ*n)^4 := by
  let b:=matchB R K
  have ep : 0 < tol σ κ := by unfold tol; positivity
  have kpos:0<(K:ℝ):=by exact_mod_cast kP
  have hb:(4*(R:ℝ)^2+4)/κ<(b:ℝ):=by
    simp only [b,matchB,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [hk,div_div_eq_mul_div,div_one];linarith
  have enough := (div_lt_iff₀ kp).mp hb
  have bpos : 0 < (b:ℝ) := (show 0 < (4*(R:ℝ)^2+4)/κ by positivity).trans hb
  have bp : 0 < b := by exact_mod_cast bpos
  let it:=matchRounds R b
  let Nmatch:=onset b b it+R*factor (R+2) R b b it
  let E:=524288*K
  let m:=6*E^4+E+4*K+1
  have et:tol σ κ=1/(E:ℝ):=by
    rw [hs,hk];dsimp [tol,E];push_cast;field_simp <;> ring
  have hm:6/(tol σ κ)^4+1/(tol σ κ)+4/κ<(m:ℝ):=by
    rw [et,hk]
    simp only [div_pow,one_pow,div_div_eq_mul_div,div_one,one_mul]
    dsimp only [m]
    push_cast
    linarith
  change 0 < b ∧ Enough b (R+2) it ∧ _ ∧ ∀ n ≥ Nmatch+m+1,_
  refine ⟨bp,ToroidalEffective.enough R b bp,by linarith only [enough],?_⟩
  intro n hn
  have np : 0 < n := by omega
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have high := hm.trans_le (Nat.cast_le.mpr (show m ≤ n by omega))
  have non1 : 0 ≤ 6/(tol σ κ)^4 := by positivity
  have non2 : 0 ≤ 1/(tol σ κ) := by positivity
  have non3 : 0 ≤ 4/κ := by positivity
  have big : 1 ≤ tol σ κ*n := by
    rw [mul_comm]; exact (div_le_iff₀ ep).mp (by linarith only [high,non1,non3])
  have sk : 4 ≤ κ*n := by
    rw [mul_comm]; exact (div_le_iff₀ kp).mp (by linarith only [high,non1,non2])
  have deg := ToroidalArbitraryRoute.degree_bounds sl sp kp k1 b n (by nlinarith only [enough,sq_nonneg (R:ℝ)]) sk
  have margin : 0 ≤ (1-2*σ)*κ*n := mul_nonneg
    (mul_nonneg (by linarith only [sl]) kp.le) nr.le
  have low := cap_of_rate n big
  have lev : tol σ κ*n ≤ (degree σ κ n:ℝ) := by linarith only [low,margin]
  have mom : 6 < n*(tol σ κ)^4 := (div_lt_iff₀ (pow_pos ep 4)).mp
    (by linarith only [high,non2,non3])
  have scaled := mul_lt_mul_of_pos_right mom (pow_pos nr 3)
  exact ⟨np,show Nmatch ≤ n by omega,deg.1,deg.2,big,lev,by nlinarith only [scaled]⟩

end ToroidalEffective

namespace ToroidalEffective
open Finset ToroidalFourLoad ToroidalFourLarge ToroidalNibbleExplicit ToroidalArbitraryRoute
open scoped Classical
theorem concrete_route (R : ℕ) (rp : 0 < R) (σ κ : ℝ)
    (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) (K₀:ℕ) (kP:0 < K₀) (hs:σ=1/65536) (hk:κ=1/(K₀:ℝ)) :
    let b:=matchB R K₀; let P:=matchFactor R K₀; let N:=matchN R K₀; 0 < b ∧ 0 < P ∧
    ∀ {G K : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype K] [DecidableEq K]
      (A : G → Finset G) (named medium good holes bad : Finset G) (S : Sample (K := K) A named medium good holes)
      (q π : G → ℝ),
      N ≤ Fintype.card G → good ⊆ medium → (∀ i ∈ medium, (A i).card ≤ R) →
      (∑ i ∈ good, (A i).card) ≤ Fintype.card G →
      (∀ d : G, d ≠ 0 → P*(∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) d).card) ≤ Fintype.card G) →
      b*(medium \ good).card ≤ Fintype.card G →
      (R : ℝ)*bad.card ≤ tol σ κ*Fintype.card G →
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) → (∀ i ∈ good, q i*π i = κ) →
      (∀ i ∈ good, (1-σ/4)*Fintype.card G*π i-tol σ κ*Fintype.card G ≤ (S.ordinary i).card) →
      (∀ x : G, x ∉ bad → (∑ i ∈ good,
        ((S.ordinary i).filter (fun a => x-a ∈ anchorSet named (A i))).card*q i)
        ≤ (1-2*σ)*κ*Fintype.card G) →
      (∀ i ∈ medium, κ*Fintype.card G/2 ≤ (S.reserve i).card) →
      ∃ f : G → G, (∀ i ∈ medium, ∀ x ∈ A i, x+f i ∉ holes) ∧
        ∀ i ∈ medium, ∀ j ∈ medium, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x+f i ≠ y+f j := by
  let b:=matchB R K₀
  let it:=matchRounds R b
  obtain ⟨bp,en,br,large⟩ := rates R σ κ sp sl kp k1 K₀ kP hs hk
  have pp := (place_at R b b it rp bp bp en).1
  refine ⟨bp,pp,?_⟩
  intro G K _ _ _ _ _ A named medium good holes bad S q π side gm width mass gaps few loss prob balance old cool free
  let n := Fintype.card G
  obtain ⟨np,big,dense,cap,unit,leD,moment⟩ := large n side
  have ep : 0 < tol σ κ*n := mul_pos (by unfold tol; positivity) (by exact_mod_cast np)
  apply route A named medium good holes bad S R b b it (degree σ κ n) q (tol σ κ*n)
    rp bp bp en big dense cap gm width mass gaps ep leD moment prob loss
  · intro i hi
    exact width_of_rate sp sl kp n (S.ordinary i).card (π i) (q i) (balance i hi) (prob i) (old i hi)
  · intro x hx
    exact (cool x hx).trans (cap_of_rate n unit)
  · intro i hi
    exact reserve_room n b R (medium \ good).card (S.reserve i).card np br few (free i hi)

theorem concrete_draw (R : ℕ) (rp : 0 < R) (σ κ : ℝ)
    (sp : 0 < σ) (sl : σ ≤ 1/8) (kp : 0 < κ) (k1 : κ ≤ 1) (K₀:ℕ) (kP:0 < K₀) (hs:σ=1/65536) (hk:κ=1/(K₀:ℝ)) :
    let b:=matchB R K₀; let P:=matchFactor R K₀; let N:=matchN R K₀; 0 < b ∧ 0 < P ∧
    ∀ {G K : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype K] [DecidableEq K]
      (A : G → Finset G) (named medium good holes : Finset G) (q π : G → ℝ),
      N ≤ Fintype.card G → good ⊆ medium → (∀ i ∈ medium, (A i).card ≤ R) →
      (∑ i ∈ good, (A i).card) ≤ Fintype.card G →
      (∀ d : G, d ≠ 0 → P*(∑ i ∈ good, (ToroidalTwoGiant.sourcePairs named (A i) d).card) ≤ Fintype.card G) →
      b*(medium \ good).card ≤ Fintype.card G →
      (∀ i, 0 ≤ q i ∧ q i ≤ 1) → (∀ i ∈ good, q i*π i=κ) →
      Nonempty (DrawResult (K:=K) A named medium good holes q π R σ κ) →
      ∃ f : G → G, (∀ i ∈ medium, ∀ x ∈ A i, x+f i ∉ holes) ∧
        ∀ i ∈ medium, ∀ j ∈ medium, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x+f i ≠ y+f j := by
  obtain ⟨bp,pp,take⟩ := concrete_route R rp σ κ sp sl kp k1 K₀ kP hs hk
  refine ⟨bp,pp,?_⟩
  intro G K _ _ _ _ _ A named medium good holes q π side gm width mass gap few prob balance draw
  obtain ⟨D⟩ := draw
  exact take A named medium good holes D.bad D.sample q π side gm width mass gap few D.loss prob
    balance D.count D.cool D.reserve

end ToroidalEffective


namespace E70Window
open Filter ToroidalFiniteWindow
private def growthRatio : ℚ := 1048576 / 1048575
private def Fast (d k : ℕ) : Prop :=
  1 ≤ k ∧ (k:ℚ)^d * 5^d < growthRatio^k
private instance (d k : ℕ) : Decidable (Fast d k) := by unfold Fast; infer_instance

private theorem exists_fast (d : ℕ) : ∃ k, Fast d k := by
  have gt : 1 < (growthRatio:ℝ) := by norm_num [growthRatio]
  have lim := tendsto_pow_const_div_const_pow_of_one_lt d gt
  obtain ⟨K,large⟩ := eventually_atTop.1 ((tendsto_order.mp lim).2 (1/(5:ℝ)^d) (by positivity))
  let k:=K+1
  have result := (div_lt_div_iff₀ (pow_pos (zero_lt_one.trans gt) k)
    (show (0:ℝ)<5^d by positivity)).mp (large k (by dsimp [k]; omega))
  refine ⟨k,by dsimp [k]; omega,?_⟩
  exact_mod_cast (show (k:ℝ)^d*5^d < (growthRatio:ℝ)^k by simpa only [one_mul] using result)


def radius (d : ℕ) : ℕ := 2 * Nat.find (exists_fast d)

theorem radius_le_of (d k:ℕ) (kp:1 ≤ k) (ge:(k:ℚ)^d*5^d < (1048576/1048575:ℚ)^k) :
    radius d ≤ 2*k :=
  Nat.mul_le_mul_left 2 (Nat.find_min' (exists_fast d) (show Fast d k from ⟨kp,ge⟩))

theorem radius_spec {d:ℕ} {G:Type*} [AddCommGroup G] [DecidableEq G] (g:Fin d→G) :
    ∃ i:ℕ, 2*i+1 ≤ radius d ∧ (1-1/(2:ℝ)^20)*(box g (2*i+2)).card ≤ (box g (2*i)).card := by
  let k:=Nat.find (exists_fast d)
  let t:ℝ:=(growthRatio:ℝ)
  let q:ℝ:=1-1/(2:ℝ)^20
  have good:Fast d k:=Nat.find_spec (exists_fast d)
  have bound : (k:ℝ)^d*5^d < t^k := by
    dsimp only [t]
    exact_mod_cast good.2
  have pos : 0 < t := by norm_num [t,growthRatio]
  have qp : 0 < q := by norm_num [q]
  have inv : t=1/q := by norm_num [t,q,growthRatio]
  let v (i:ℕ) : ℝ := (box g i).card
  have initial : 1 ≤ v 0 := by
    dsimp only [v]
    exact_mod_cast (show 1≤(box g 0).card from Finset.card_pos.mpr ⟨0,box_zero g 0⟩)
  have growth (i:ℕ) : v i ≤ (2*(i:ℝ)+1)^d := by dsimp only [v];exact_mod_cast box_size g i
  change ∃i:ℕ,2*i+1 ≤ 2*k ∧ q*v (2*i+2) ≤ v (2*i)
  by_contra! bad
  have lb (i:ℕ) (h:i ≤ k) : t^i ≤ v (2*i) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      have step := bad i (by omega)
      have increase : t*v (2*i) ≤ v (2*i+2) := by
        rw [inv,one_div,←div_eq_inv_mul]
        exact (div_le_iff₀ qp).mpr (by linarith only [step])
      rw [pow_succ,mul_comm (t^i) t,show 2*(i+1)=2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) pos.le).trans increase
  have one : (1:ℝ) ≤ k := by exact_mod_cast good.1
  have base : 2*(2*(k:ℝ))+1 ≤ 5*k := by linarith only [one]
  have cap:=pow_le_pow_left₀ (by positivity) base d
  have ub:=growth (2*k)
  push_cast at ub
  rw [mul_pow] at cap
  linarith only [lb k le_rfl,cap,ub,bound]
end E70Window


namespace E70Window
open ToroidalFiniteWindow
def closedRadius (d:ℕ) : ℕ := 2^26*(d+1)^2

private theorem polynomial_growth (d:ℕ) :
    let j:ℕ:=32*(d+1)^2
    let k:ℕ:=2^20*j
    (k:ℚ)^d * 5^d < (1048576/1048575:ℚ)^k := by
  intro j k
  have dim_bound : d+1 ≤ 2^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ];omega
  have bound1 : 5*k ≤ 2^(28+2*d) := by
    calc
      5*k ≤ 5*2^20*(32*(2^d)^2) := by
        dsimp only [k,j]
        rw [←Nat.mul_assoc 5]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim_bound 2))
      _ ≤ 2^(28+2*d) := by
        rw [pow_add,show 2*d=d*2 by omega,pow_mul]
        nlinarith only [Nat.zero_le ((2^d)^2)]
  have exp_lt : (28+2*d)*d < j := by dsimp [j];nlinarith
  have binom:=one_add_mul_le_pow (show -(2:ℚ) ≤ 1/1048575 by norm_num) (2^20)
  have core : (2:ℚ) ≤ (1048576/1048575:ℚ)^(2^20:ℕ) := by
    rw [show (1048576/1048575:ℚ) = 1+(1/1048575) by norm_num]
    apply le_trans _ binom
    norm_num
  calc
    (k:ℚ)^d*5^d = ((5*k:ℕ):ℚ)^d := by push_cast;rw [mul_pow];ring
    _ ≤ ((2^(28+2*d):ℕ):ℚ)^d := pow_le_pow_left₀ (by positivity) (by exact_mod_cast bound1) d
    _ = (2:ℚ)^((28+2*d)*d) := by push_cast;rw [pow_mul]
    _ < (2:ℚ)^j := pow_lt_pow_right₀ (by norm_num) exp_lt
    _ ≤ ((1048576/1048575:ℚ)^(2^20:ℕ))^j := pow_le_pow_left₀ (by norm_num) core j
    _ = (1048576/1048575:ℚ)^k := (pow_mul (1048576/1048575:ℚ) (2^20:ℕ) j).symm

theorem radius_le_closed (d:ℕ) : radius d ≤ closedRadius d := by
  let j:ℕ:=32*(d+1)^2
  let k:ℕ:=2^20*j
  have kp : 1 ≤ k := by change 0 < k;dsimp [k,j];positivity
  have le := radius_le_of d k kp (polynomial_growth d)
  convert le using 1 <;> dsimp [closedRadius,k,j] <;> ring

theorem closedRadius_spec {d:ℕ} {G:Type*} [AddCommGroup G] [DecidableEq G] (g:Fin d→G) :
    ∃ i:ℕ, 2*i+1 ≤ closedRadius d ∧ (1-1/(2:ℝ)^20)*(box g (2*i+2)).card ≤ (box g (2*i)).card := by
  obtain ⟨i,hi,work⟩:=radius_spec g
  exact ⟨i,hi.trans (radius_le_closed d),work⟩
end E70Window


namespace E70Window
open ToroidalArbitraryRoute

def win (d M:ℕ) := (2*(M+2)+1)^d
def zone (d M:ℕ) := (2*(2*(M+2))+1)^d
def types (d:ℕ) := 2^(d+1)+1
def vertical (d:ℕ) := 1000*((8+8*(d+1)^2)+1)
def denU (K:ℕ) := 65536*K
def denE (K:ℕ) := 8*denU K
def coeff (W T C K:ℕ) := 256*T*W^2*C*denE K*(denU K)^2 + 1
def tailDen (W K:ℕ) := 4*(64*W*denE K)^2
def factor (d M b P K:ℕ) := 1+coeff (win d M) (types d) (vertical d) K+
  zone d M*vertical d*b^2 + vertical d*P^2
def onset (d M K:ℕ) := 16*(tailDen (win d M) K)^2+1

private theorem exp_quadratic {z:ℝ} (zn:0 ≤ z) : z^2/2 ≤ Real.exp z := by
  have h:=Real.sum_le_exp_of_nonneg zn 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h,zn]

private theorem tail_at (W K n:ℕ) (wp:0 < W) (kp:0 < K)
    (hn:16*(tailDen W K)^2+1 ≤ n) :
    2*(n:ℝ)*Real.exp (-(n:ℝ)*(tol (1/65536) (1/(K:ℝ)))^2/(4*(64*(W:ℝ))^2)) ≤ 1/4 := by
  let D:ℝ:=(tailDen W K:ℕ)
  have dp:0 < D := by dsimp [D,tailDen,denE,denU];positivity
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have wr:0<(W:ℝ):=by exact_mod_cast wp
  have e : -(n:ℝ)*(tol (1/65536) (1/(K:ℝ)))^2/(4*(64*(W:ℝ))^2)= -((n:ℝ)/D) := by
    dsimp [D,tol,tailDen,denE,denU];push_cast;field_simp <;> ring
  have bound : 16*D^2 ≤ n := by dsimp only [D];exact_mod_cast (show 16*(tailDen W K)^2 ≤ n by omega)
  have mult:=mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) n)
  have sq : 8*(n:ℝ) ≤ ((n:ℝ)/D)^2/2 := by
    rw [div_pow,div_div,le_div_iff₀ (by positivity)]
    nlinarith only [mult]
  have ex:=sq.trans (exp_quadratic (div_nonneg (Nat.cast_nonneg _) dp.le))
  rw [e,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ex]

private theorem coeff_gt (W T C K:ℕ) (kp:0 < K) :
    (256*(T:ℝ)*(W:ℝ)^2*C)/(tol (1/65536) (1/(K:ℝ))*((1/65536:ℝ)*(1/(K:ℝ)))^2) <
      (coeff W T C K:ℝ) := by
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have e : (256*(T:ℝ)*(W:ℝ)^2*C)/(tol (1/65536) (1/(K:ℝ))*((1/65536:ℝ)*(1/(K:ℝ)))^2)=
      ((256*T*W^2*C*denE K*(denU K)^2:ℕ):ℝ) := by
    dsimp [tol,denE,denU];push_cast;field_simp <;> ring
  rw [e];unfold coeff;push_cast;linarith

theorem arithmetic (E W T C b P K:ℕ) (wp:0 < W) (kp:0 < K) :
    let κ:ℝ:=1/(K:ℝ)
    let σ:ℝ:=1/65536
    let e:=tol σ κ
    let F:=1+coeff W T C K+E*C*b^2+C*P^2
    let N:=16*(tailDen W K)^2+1
    0 < F ∧ ∀ n s:ℕ, N ≤ n → F*(s+1) ≤ n →
    2*(n:ℝ)*Real.exp (-(n:ℝ)*e^2/(4*(64*(W:ℝ))^2)) ≤ 1/4 ∧
    ∀V:ℕ,V ≤ C*(s+1)*n →
      (∀j:ℕ,j^2 ≤ E*V → b*j ≤ n) ∧ (∀g:ℕ,g^2 ≤ V → P*g ≤ n) ∧
      ∀v:ℝ,v*(σ*κ*n)^2 ≤ (n:ℝ)*T*(W:ℝ)^2*V → 4*v ≤ e*n/64 := by
  intro κ σ e F N
  let f:=coeff W T C K
  let u:=σ*κ
  have up:0 < u:=by dsimp [u,σ,κ];positivity
  have ep:0 < e:=by dsimp [e,tol,σ,κ];positivity
  have den : 0 < e*u^2 := mul_pos ep (pow_pos up 2)
  have hf : (256*(T:ℝ)*(W:ℝ)^2*C)/(e*u^2)<(f:ℝ) := coeff_gt W T C K kp
  refine ⟨by dsimp only [F];omega,?_⟩
  intro n s hn hs
  have np : 0 < n := Nat.lt_of_lt_of_le (by dsimp only [N];omega) hn
  have nr : 0 < (n:ℝ) := by exact_mod_cast np
  have budget (a : ℕ) (ha : a ≤ F) : a*(s+1) ≤ n := (Nat.mul_le_mul_right _ ha).trans hs
  refine ⟨tail_at W K n wp kp hn,?_⟩
  intro V hV
  refine ⟨?_,?_,?_⟩
  · intro j hj
    apply ToroidalTwoGiant.from_square b j (E*C) s n
    · simpa only [Nat.mul_assoc] using hj.trans (Nat.mul_le_mul_left E hV)
    · exact budget _ (by dsimp only [F]; omega)
  · intro g hg
    exact ToroidalTwoGiant.from_square P g C s n (hg.trans hV) (budget _ (by dsimp only [F]; omega))
  · intro v var
    have cap : (V:ℝ) ≤ (C:ℝ)*((s:ℝ)+1)*n := by exact_mod_cast hV
    have scaled := mul_le_mul_of_nonneg_left cap
      (show 0 ≤ (n:ℝ)*T*(W:ℝ)^2 by positivity)
    change v*(u*n)^2 ≤ (n:ℝ)*T*(W:ℝ)^2*V at var
    have reduced : v*u^2 ≤ (T:ℝ)*(W:ℝ)^2*C*((s:ℝ)+1) := by
      apply le_of_mul_le_mul_right (a:=(n:ℝ)^2) _ (pow_pos nr 2)
      nlinarith only [var,scaled]
    have coeff := (div_lt_iff₀ den).mp hf
    have amplify := mul_le_mul_of_nonneg_right coeff.le (show 0 ≤ (s:ℝ)+1 by positivity)
    have paid : (f:ℝ)*((s:ℝ)+1) ≤ n := by exact_mod_cast budget f (by dsimp only [F,f]; omega)
    have pay := mul_le_mul_of_nonneg_right paid den.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
    apply le_of_mul_le_mul_right (a:=u^2) _ (pow_pos up 2)
    nlinarith only [reduced,amplify,pay]

end E70Window

namespace E70Window
open Finset ToroidalArbitraryRoute
open ToroidalFiniteWindow (box generators named Kind)
open ToroidalFourLarge (nearRows anchorSet)
open ToroidalTwoGiant (sourcePairs)
open scoped Classical

def kappaDen (dim:ℕ) : ℕ := (2^25*(2^(dim+1)+1))^64
theorem kappaDen_pos (dim:ℕ) : 0 < kappaDen dim := by unfold kappaDen; positivity
theorem kappaDen_spec (dim:ℕ) : ToroidalTripleSlack.thirdKappa dim=1/(kappaDen dim:ℝ) := by
  simp only [ToroidalTripleSlack.thirdKappa,ToroidalTripleSlack.thirdZ,kappaDen,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,div_pow,one_pow]

theorem positive (dim M b P K:ℕ) : 0 < factor dim M b P K := by unfold factor; omega

theorem sample_spec (dim M b P K:ℕ) (kp:0 < K) :
    ∀ {n : ℕ} [NeZero n] (s m : ℕ),
      onset dim M K ≤ n → factor dim M b P K*(s+1) ≤ n → m ≤ M →
      ∀ (c : Fin (dim+1) → Fin n) (raw : Fin n → Finset (Fin n)),
      (∀ i, (raw i).card ≤ 64) →
      (∑ d ∈ univ.erase 0, (∑ i : Fin n, (sourcePairs (named c) (raw i) d).card)^2) ≤
        1000*((8+8*(dim+1)^2)*s+1)*n → ThirdWindowBounds c raw m M b P (1/(K:ℝ)) := by
  intro n _ s m hn hs hm c raw width gapBound
  let H := named c
  let g := generators c
  let W := (2*(M+2)+1)^dim
  let E := (2*(2*(M+2))+1)^dim
  let T : ℕ := 2^(dim+1)+1
  let e (d : Fin n) := ∑ i : Fin n, (sourcePairs H (raw i) d).card
  let V := ∑ d ∈ univ.erase 0, (e d)^2
  let medium := ToroidalTwoLarge.mediumRows raw
  let good := windowGood c raw m
  let near := nearRows H (box g ((m+2)+(m+2))) raw
  obtain ⟨_,take⟩ := arithmetic E W T (vertical dim) b P K (by dsimp only [W]; positivity) kp
  obtain ⟨tail,finish⟩ := take n s hn hs
  have gu : V ≤ vertical dim*(s+1)*n := by
    apply gapBound.trans
    apply Nat.mul_le_mul_right
    calc
      1000*((8+8*(dim+1)^2)*s+1) ≤ 1000*(((8+8*(dim+1)^2)+1)*(s+1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = vertical dim*(s+1) := by unfold vertical;ring
  obtain ⟨boundNear,boundGap,boundHot⟩ := finish V gu
  have win : (box g (m+2)).card ≤ W := (ToroidalFiniteWindow.box_size ..).trans
    (Nat.pow_le_pow_left (by omega) dim)
  have zone : (box g ((m+2)+(m+2))).card ≤ E := (ToroidalFiniteWindow.box_size ..).trans
    (Nat.pow_le_pow_left (by omega) dim)
  have Wp : 0 < W := by dsimp only [W]; positivity
  have hw : H.card ≤ dim+1 := by
    simpa only [H,named,card_univ,Fintype.card_fin] using (card_image_le (f:=c) (s:=univ))
  have types : Fintype.card (Kind H) ≤ T := (ToroidalFiniteWindow.kind_card H).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hw) 1)
  have lw : windowL dim M = 64*(W:ℝ) := rfl
  refine ⟨?_,?_,?_,?_,?_,by simpa only [lw] using tail⟩
  · have sub : medium \ good ⊆ near := by
      intro i hi
      by_contra off
      exact (mem_sdiff.mp hi).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,off⟩)
    apply (Nat.mul_le_mul_left b (card_le_card sub)).trans
    apply boundNear
    exact (ToroidalFourLarge.near_count H (box g ((m+2)+(m+2))) raw).trans (Nat.mul_le_mul_right V zone)
  · intro d hd
    have summed : (∑ i ∈ good, (sourcePairs H (raw i) d).card) ≤ e d :=
      sum_le_sum_of_subset (subset_univ good)
    have one : (e d)^2 ≤ V := single_le_sum (f:=fun x : Fin n => (e x)^2) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hd,mem_univ d⟩)
    exact (Nat.mul_le_mul_left P summed).trans (boundGap (e d) one)
  · intro v hyp
    apply boundHot v
    have castV : (∑ d ∈ univ.erase 0, (e d:ℝ)^2) = (V:ℝ) := by simp [V]
    change v*((1/65536:ℝ)*(1/(K:ℝ))*n)^2 ≤ (n:ℝ)*Fintype.card (Kind H)*
        ((((box g (m+2)).card:ℝ)^2)*(∑ d ∈ univ.erase 0, (e d:ℝ)^2)) at hyp
    rw [castV] at hyp
    have typeUp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr types : (Fintype.card (Kind H):ℝ) ≤ T)
      (Nat.cast_nonneg (α:=ℝ) n)
    have boxUp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr win) 2
    have all := mul_le_mul typeUp boxUp (sq_nonneg _) (by positivity)
    exact hyp.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right all (Nat.cast_nonneg (α:=ℝ) V))
  · intro i _
    have cap := (card_le_card (ToroidalFourLarge.anchor_sub H (raw i))).trans (width i)
    rw [lw]
    exact_mod_cast Nat.mul_le_mul cap win
  · intro i _
    rw [lw]
    have ok : (raw i).card ≤ 64*W := (width i).trans (by nlinarith only [Wp])
    exact_mod_cast ok

end E70Window

namespace ToroidalExplicitCut
open Finset N54MassCut

def bands : ℕ:=10^22+1
def cut (den:ℕ→ℕ) : ℕ→ℕ := Nat.rec 1 (fun _ h=> max (h+1) (den h+1))

theorem step (den:ℕ→ℕ) (j:ℕ) : cut den j < cut den (j+1):=
  lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)

theorem small_band (den:ℕ→ℕ) (pos:∀h,0 < den h) :
    let cut:=cut den
    let K:=bands
    let η:ℝ:=1/10^22
    let ε:=fun h=>1/(den h:ℝ)
    ∀n : ℕ, ∀p : Fin n → ℝ, (∀i,0 ≤ p i) → Antitone p → (∑i,p i) ≤ 1 →
        ∃j < K, (∑i ∈ band n (cut j) (cut (j+1)),p i) ≤ η ∧
          ∀i : Fin n,cut (j+1) ≤ i.val → p i < ε (cut j) := by
  intro cut K η ε
  have Keta:1<(K:ℝ)*η:=by norm_num [K,bands,η]
  have epsPos (h:ℕ):0<ε h:=one_div_pos.mpr (by exact_mod_cast pos h)
  have step (j:ℕ):cut j < cut (j+1):=ToroidalExplicitCut.step den j
  have large (j:ℕ):1/ε (cut j)<(cut (j+1):ℝ):=by
    simp only [ε,one_div,inv_inv]
    exact_mod_cast (show den (cut j) < cut (j+1) from lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..))
  intro n p positive sorted mass
  have middle : ∃j < K, (∑i ∈ band n (cut j) (cut (j+1)),p i) ≤ η := by
    by_contra! big
    have grows (j : ℕ) (hj : j ≤ K) : (j:ℝ)*η ≤ ∑i ∈ N54MassCut.before n (cut j),p i := by
      induction j with
      | zero => simpa only [Nat.cast_zero,zero_mul] using
          (sum_nonneg (s:=N54MassCut.before n (cut 0)) (fun i _ => positive i))
      | succ j ih =>
        have low:=ih (by omega)
        have gain:=big j (by omega)
        rw [N54MassCut.sum_band (step j).le p,Nat.cast_succ,add_mul,one_mul]
        linarith
    exact (not_lt_of_ge ((grows K le_rfl).trans ((sum_le_univ_sum_of_nonneg positive).trans mass))) Keta
  obtain ⟨j,hj,cap⟩:=middle
  refine ⟨j,hj,cap,?_⟩
  intro i tailpos
  by_contra! high
  have lim : 1 < (cut (j+1):ℝ)*ε (cut j) := (div_lt_iff₀ (epsPos _)).mp (large j)
  have top : (cut (j+1):ℝ)*ε (cut j) ≤ ((i.val+1:ℕ):ℝ)*p i :=
    mul_le_mul (by exact_mod_cast (Nat.le_succ_of_le tailpos)) high (epsPos _).le (by positivity)
  exact (not_lt_of_ge (top.trans (N54MassCut.rank_bound p positive sorted mass i))) lim

def limit (B onset:ℕ→ℕ):ℕ:=
  let den h:=2*(B h+1)
  max (cut den bands) ((range bands).sup (fun j=> max (onset (cut den j)) (den (cut den j))))

theorem uniform (B onset:ℕ→ℕ) :
    let den:=fun h=>2*(B h+1)
    ∀n ≥ limit B onset,∀p:Fin n→ℝ,(∀i,0 ≤ p i)→Antitone p→(∑i,p i) ≤ 1 →
      ∃ h k : ℕ, 1 ≤ h ∧ h < k ∧ k ≤ n ∧ max (onset h) (den h) ≤ n ∧
        (∑i∈band n h k,p i) ≤ 1/10^22 ∧ ∀ i : Fin n, k ≤ i.val → p i < 1/(den h:ℝ) := by
  intro den n big p pos sorted mass
  have inc:=strictMono_nat_of_lt_succ (step den)
  obtain ⟨j,jK,mid,dust⟩:=small_band den (fun h=> by dsimp [den];omega) n p pos sorted mass
  have left:1 ≤ cut den j:=inc.monotone (Nat.zero_le j)
  have right:cut den (j+1) ≤ n:=(inc.monotone (Nat.succ_le_of_lt jK)).trans ((Nat.le_max_left ..).trans big)
  have sz:=Finset.le_sup (f:=fun z=> max (onset (cut den z)) (den (cut den z))) (mem_range.mpr jK)
  exact ⟨cut den j,cut den (j+1),left,step den j,right,sz.trans ((Nat.le_max_right ..).trans big),mid,dust⟩
end ToroidalExplicitCut


namespace ToroidalDust
open Finset ToroidalUniformPrice ToroidalGapMoment


theorem explicit_physical_cut (B onset : ℕ → ℕ) :
    ∀n ≥ ToroidalExplicitCut.limit B onset,∀ [NeZero n],∀ A:Fin n → Finset (Fin n), (∑i,(A i).card)=n →
      ∃ (H M : Finset (Fin n)) (s:ℕ), H.Nonempty ∧ Disjoint H M ∧
      onset H.card ≤ n ∧ B H.card*(s+1) ≤ n ∧
      10^22*(∑i∈M,(A i).card) ≤ n ∧ ∀i, i∉H → i∉M → (A i).card ≤ s := by
  classical
  let den (h:ℕ) := 2*(B h+1)
  have works:=ToroidalExplicitCut.uniform B onset
  intro n large inst A mass
  let pp := density A
  let rev (i:Fin n) : ℝᵒᵈ := OrderDual.toDual (pp i)
  let e := Tuple.sort rev
  let p (i:Fin n) := pp (e i)
  have sorted : Antitone p := Tuple.monotone_sort rev
  have total : (∑i,p i)=1 := (Equiv.sum_comp e pp).trans (density_total A (by simpa using mass))
  obtain ⟨h,k,h1,hk,kn,large',middle,dust⟩ := works n large p (fun i=>(density_range A (e i)).1) sorted total.le
  have hn : h ≤ n := hk.le.trans kn
  let head : Fin h ↪ Fin n := (Fin.castLEEmb hn).trans e.toEmbedding
  let H := (univ:Finset (Fin h)).map head
  let M := (N54MassCut.band n h k).map e.toEmbedding
  have cardH : H.card=h := by simp [H]
  have inH (i:Fin n) : e i ∈ H ↔ i.val < h := by
    constructor
    · intro hi
      obtain ⟨j,_,eq⟩ := mem_map.mp hi
      have je : Fin.castLE hn j = i := e.injective eq
      exact je ▸ j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val,hi⟩,mem_univ _,congrArg e (Fin.ext rfl)⟩
  have inM (i:Fin n) : e i ∈ M ↔ h ≤ i.val ∧ i.val < k := by
    simp [M,N54MassCut.band]
  have dj : Disjoint H M := by
    apply disjoint_left.mpr
    intro x hx mx
    have he := inH (e.symm x)
    have me := inM (e.symm x)
    rw [e.apply_symm_apply] at he me
    exact (Nat.not_le_of_gt (he.mp hx)) (me.mp mx).1
  have npos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have on := (Nat.le_max_left (onset h) (den h)).trans large'
  have lim := (Nat.le_max_right (onset h) (den h)).trans large'
  let s := n / den h
  have ds : den h*s ≤ n := by
    rw [mul_comm]
    exact Nat.div_mul_le_self n (den h)
  have room : B h*(s+1) ≤ n := by
    dsimp only [den] at ds lim
    nlinarith only [lim,ds]
  have wsum : (∑i∈M,(A i).card:ℕ)/(n:ℝ) = ∑i∈N54MassCut.band n h k,p i := by
    dsimp only [p,pp,density]
    simp only [M,sum_map,Function.Embedding.coeFn_mk,
      Nat.cast_sum,Fintype.card_fin,Finset.sum_div]
  have mid : (10^22:ℕ)*(∑i∈M,(A i).card) ≤ n := by
    rw [←wsum] at middle
    have h' := (div_le_iff₀ npos).mp middle
    exact_mod_cast (by linarith only [h'] : (10^22:ℝ)*((∑i∈M,(A i).card:ℕ):ℝ) ≤ n)
  refine ⟨H,M,s,card_pos.mp (by rw [cardH]; omega),dj,by simpa only [cardH] using on,by simpa only [cardH] using room,mid,?_⟩
  intro x hx mx
  let j := e.symm x
  have back : e j=x := e.apply_symm_apply _
  have tail : k ≤ j.val := by
    have he:=inH j
    have me:=inM j
    rw [back] at he me
    have hj : h ≤ j.val := le_of_not_gt (fun hj => hx (he.mpr hj))
    exact le_of_not_gt (fun hjk => mx (me.mpr ⟨hj,hjk⟩))
  have cap := dust j tail
  change density A (e j)<1/(den h:ℝ) at cap
  simp only [density,Fintype.card_fin,back] at cap
  have dp : 0< den h := by dsimp [den]; omega
  have dr : 0<(den h:ℝ) := by exact_mod_cast dp
  have cap' := (div_lt_div_iff₀ npos dr).mp cap
  apply (Nat.le_div_iff_mul_le dp).mpr
  exact_mod_cast (by linarith only [cap'] : ((A x).card:ℝ)*(den h:ℝ) ≤ n)

end ToroidalDust

namespace ToroidalGeneralRuleBoard
variable [ToroidalRowRule]
open Finset ToroidalUniformPrice ToroidalGapMoment ToroidalDust
open scoped Classical
theorem explicit_vertical {B onset : ℕ → ℕ} :
    ∀ n ≥ ToroidalExplicitCut.limit B onset,∀ [NeZero n],
      ∀ S:Finset (Fin n × Fin n),S.card=n → ToroidalGeneralRuleCost.MeanBound n →
      ∃ (H M : Finset (Fin n)) (s:ℕ) (v old : Fin n → Fin n),
        let A := column S
        let R := rowShape A v
        let J := removed M R
        let U := occupied R J old
        H.Nonempty ∧ Disjoint H M ∧ onset H.card ≤ n ∧ B H.card*(s+1) ≤ n ∧
        10^22*(∑i∈M,(A i).card) ≤ n ∧ (∀i, i∉H → i∉M → (A i).card ≤ s) ∧
        (∀ y ∈ J, ∀ z ∈ J, y ≠ z → ∀ a ∈ R y, ∀ b ∈ R z, a+old y ≠ b+old z) ∧
        10^18*U.card ≤ n ∧
        ToroidalGeneralRuleCost.mixedTotal H M R ≤ 997/1000*(n:ℝ) ∧ 10^19*largeSquare A v ≤ n ∧
        (∑d∈univ.erase 0,(dustGap H M R d)^2) ≤ 1000*((8+8*H.card^2)*s+1)*n ∧
        ∀ y, (remaining M (R y)).card ≤ 64 ∧ Disjoint (remaining M (R y)) M := by
  have works:=explicit_physical_cut B onset
  intro n big inst S mass meanBound
  let A := column S
  have size : (∑i,(A i).card)=n := by
    apply Eq.trans _ mass
    simp only [A,column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  obtain ⟨H,M,s,non,dis,on,room,mid,small⟩ := works n big A size
  obtain ⟨v,cost,tail,gap,squares,marks⟩ := ToroidalGeneralRuleCost.prepared S mass meanBound H M s small
  let R := rowShape A v
  let J := removed M R
  have sq : (∑y∈J,(R y).card^2) < Fintype.card (Fin n) := by
    change (∑y∈J,(R y).card^2) ≤ largeSquare A v + 4096*(∑i∈M,(A i).card) at squares
    apply squares.trans_lt
    rw [Fintype.card_fin]
    change 10^19*largeSquare A v ≤ n at tail
    have np := NeZero.pos n
    omega
  obtain ⟨old,sep⟩ := place_selected R J sq
  have h : (occupied R J old).card ≤ ∑y∈J,(R y).card := by
    simpa only [occupied,card_map] using card_biUnion_le (s:=J) (t:=fun y=>(R y).map (Equiv.addRight (old y)).toEmbedding)
  have cap : 10^18*(occupied R J old).card ≤ n := by
    change (∑y∈J,(R y).card) ≤ largeSquare A v + 64*(∑i∈M,(A i).card) at marks
    change 10^19*largeSquare A v ≤ n at tail
    omega
  exact ⟨H,M,s,v,old,non,dis,on,room,mid,small,sep,cap,cost,tail,gap,
    fun y => residual_size M (R y)⟩

end ToroidalGeneralRuleBoard


namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalTripleSlack
open ToroidalGeneralRuleWindow
open Finset ToroidalFiniteWindow ToroidalRoughDesign ToroidalArbitraryRoute
open scoped Classical

def FixedHeadAt (factor threshold:ℕ→ℕ) : Prop :=
  ∀dim:ℕ,let F:=factor dim;let N:=threshold dim;0 < F ∧ ∀ {n:ℕ} [NeZero n] (s:ℕ), N ≤ n → F*(s+1) ≤ n → Admissible n →
    ∀c:Fin (dim+1)→Fin n, ∀raw:Fin n→Finset (Fin n),
    (∑i,(raw i).card) ≤ n → (∀i,(raw i).card ≤ 64) →
    ToroidalGeneralRuleCost.mixedTotal (named c) ∅ raw ≤ 997/1000*(n:ℝ) →
    (∑g∈univ.erase 0,(∑i:Fin n,(ToroidalTwoGiant.sourcePairs (named c) (raw i) g).card)^2) ≤
      1000*((8+8*(dim+1)^2)*s+1)*n →
    ∀holes:Finset (Fin n),10^18*holes.card ≤ n →
    ∃f:Fin n→Fin n,
      (∀i∈ToroidalTwoLarge.mediumRows raw,∀x∈raw i,x+f i∉holes) ∧
      ∀i∈ToroidalTwoLarge.mediumRows raw,∀j∈ToroidalTwoLarge.mediumRows raw,
        i≠j→∀x∈raw i,∀y∈raw j,x+f i≠y+f j

def fixedFactor (d:ℕ):ℕ :=
  E70Window.factor d (E70Window.closedRadius d) (ToroidalEffective.matchB 64 (ToroidalEffective.invRate d))
    (ToroidalEffective.matchFactor 64 (ToroidalEffective.invRate d)) (ToroidalEffective.invRate d)
def fixedThreshold (d:ℕ):ℕ :=
  max (ToroidalEffective.matchN 64 (ToroidalEffective.invRate d))
    (E70Window.onset d (E70Window.closedRadius d) (ToroidalEffective.invRate d))

set_option maxHeartbeats 1500000 in
theorem fixed_at : ToroidalGeneralRuleCriterion.FixedHeadAt fixedFactor fixedThreshold := by
  intro dim
  let σ:ℝ:=1/65536
  let κ:=thirdKappa dim
  have sp:0<σ:=by norm_num [σ]
  have sl:σ ≤ 1/8:=by norm_num [σ]
  have kp:0<κ:=thirdKappa_pos dim
  have k1:κ ≤ 1:=thirdKappa_le_one dim
  let K:=ToroidalEffective.invRate dim
  let M:=E70Window.closedRadius dim
  let b:=ToroidalEffective.matchB 64 K
  let P:=ToroidalEffective.matchFactor 64 K
  let N:=ToroidalEffective.matchN 64 K
  let N':=E70Window.onset dim M K
  have Kpos:0 < K:=ToroidalEffective.invRate_pos dim
  have rate:κ=1/(K:ℝ):=ToroidalEffective.rate_eq dim
  obtain ⟨bp,pp,place⟩:=ToroidalEffective.concrete_draw 64 (by decide) σ κ sp sl kp k1 K Kpos rfl rate
  refine ⟨E70Window.positive dim M b P K,?_⟩
  intro n inst s big sparse side c raw mass cap budget gaps holes blocked
  let medium:=ToroidalTwoLarge.mediumRows raw
  let H:=named c
  let g:=generators c
  obtain ⟨i,im,ratio⟩:=E70Window.closedRadius_spec g
  let m:=2*i
  let good:=windowGood c raw m
  let L:=windowL dim M
  have nd:N ≤ n:=(Nat.le_max_left ..).trans big
  have nc:N'≤ n:=(Nat.le_max_right ..).trans big
  have bds : ThirdWindowBounds c raw m M b P κ := (congrArg (ThirdWindowBounds c raw m M b P) rate).mpr
    (E70Window.sample_spec dim M b P K Kpos s m nc sparse (show m ≤ M from (Nat.le_succ _).trans im) c raw cap gaps)
  have gm:good⊆medium:=sdiff_subset
  have two (j:Fin n) (hj:j∈good):2≤(raw j).card:=(mem_filter.mp (gm hj)).2.1
  have width (j:Fin n) (_:j∈medium):(raw j).card ≤ 64:=cap j
  have one : 1≤((2*(M+2)+1)^dim:ℕ) := Nat.one_le_pow _ _ (by omega)
  have L64 : 64 ≤ L := by
    have h : (1:ℝ) ≤ ((2*(M+2)+1 : ℕ)^dim : ℕ) := by exact_mod_cast one
    dsimp [L,windowL]
    exact le_trans (by norm_num : (64:ℝ) ≤ 64*1) (mul_le_mul_of_nonneg_left h (by norm_num))
  have top:tol σ κ ≤ 2*L := by dsimp only [tol,σ];linarith only [k1,L64]
  have aside (j:Fin n) (hj:j∈good) (u thirdZ:Fin n) (hz:thirdZ∈ToroidalFourLarge.anchorSet H (raw j))
      (w:Fin n) (hw:w∈ToroidalFourLarge.anchorSet H (raw j)) (ne:thirdZ≠w) :=
    disjoint_boxes H raw g j (m+2) (mem_sdiff.mp hj).2 thirdZ w hz hw ne u
  obtain ⟨q,π,prob,scale,draw⟩:=rough_draw side c raw medium good holes m L gm width two budget
    ratio blocked (lt_of_lt_of_le (by norm_num : (0:ℝ)<64) L64) top bds.size bds.rsize aside bds.tail bds.hot
  exact place (K:=Kind H) raw H medium good holes q π (by simpa only [Fintype.card_fin] using nd)
    gm width
    (by simpa only [Fintype.card_fin] using ((sum_le_sum_of_subset (subset_univ good)).trans mass))
    (by simpa only [Fintype.card_fin] using bds.gap)
    (by simpa only [Fintype.card_fin] using bds.near) prob scale draw

end ToroidalGeneralRuleCriterion


namespace ToroidalGeneralRuleCriterion
variable [ToroidalRowRule]
open ToroidalGeneralRuleBoard
open Finset ToroidalDust ToroidalUniformPrice ToroidalGapMoment ToroidalFiniteWindow ToroidalTwoLarge
open scoped Classical


def boardCutoff:ℕ :=
  max (ToroidalExplicitCut.limit (fun h=> fixedFactor (h-1)) (fun h=> fixedThreshold (h-1))) 1

set_option maxHeartbeats 1000000 in
theorem at_cutoff : ∀n ≥ boardCutoff,ToroidalGeneralRuleCost.MeanBound n → Admissible n →
    OMA.S_mo_271115.hasColumnTransversal n := by
  let B h:=fixedFactor (h-1)
  let onset h:=fixedThreshold (h-1)
  let N:=ToroidalExplicitCut.limit B onset
  have layout:=explicit_vertical (B:=B) (onset:=onset)
  intro n big meanBound admissible
  have nbig := (Nat.le_max_left N 1).trans big
  letI : NeZero n := ⟨by have := (Nat.le_max_right N 1).trans big; omega⟩
  intro S mass
  obtain ⟨H,M,s,v,old,head,dis,large,room,mid,small,pre,cap,cost,tail,gap,sizes⟩ :=
    layout n nbig S mass meanBound
  let A := column S
  let R := rowShape A v
  let raw (y:Fin n) := rawRow M (R y)
  let J := removed M R
  let U := occupied R J old
  let dim := H.card-1
  have hpos := card_pos.mpr head
  have hs : H.card = dim+1 := by dsimp [dim]; omega
  let c : Fin (dim+1) → Fin n := H.orderEmbOfFin hs
  have im : named c=H := H.image_orderEmbOfFin_univ hs
  have atom : (∑i,(A i).card)=n := by
    apply Eq.trans _ mass
    simp only [A,column,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin n × Fin n => if z ∈ S then 1 else 0)]
    simp
  have wm : (∑y,(raw y).card) ≤ n := by
    exact (sum_le_sum (fun y _=> card_le_card ((raw_sub M (R y)).trans (remaining_sub ..)))).trans_eq
      ((ToroidalTwoGiant.shape_mass A v).trans atom)
  have mc : ToroidalGeneralRuleCost.mixedTotal (named c) ∅ raw ≤ 997/1000*(n:ℝ) := by
    rw [im,show ToroidalGeneralRuleCost.mixedTotal H ∅ raw=ToroidalGeneralRuleCost.mixedTotal H M R from medium_raw_cost H M R]
    exact cost
  have gap' : (∑g∈univ.erase 0,(∑i,(ToroidalTwoGiant.sourcePairs (named c) (raw i) g).card)^2)
      ≤1000*((8+8*(dim+1)^2)*s+1)*n := by
    rw [im,←hs]
    exact (raw_gap H M R).trans gap
  obtain ⟨f,away,apart⟩ := (fixed_at dim).2 s large room admissible c raw wm (fun i=> raw_card M (R i)) mc gap' U cap
  let good := mediumRows raw
  have row_eq (i : Fin n) (hi:i∈good) : raw i=R i := by
    have t := (mem_filter.mp hi).2.1
    by_cases a : active M (R i)
    · by_cases b : 2 ≤ (R i).card
      · simp only [raw,rawRow,if_pos b,remaining,if_pos a]
      · simp [raw,rawRow,b] at t
    · by_cases b : 2 ≤ (R i).card <;> simp [raw,rawRow,b,remaining,a] at t
  have single (i) (off:i∉J∪good) : (R i).card ≤ 1 := by
    have act : active M (R i) := by
      by_contra h
      exact off (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    by_contra! b
    have eq : raw i=R i := by simp [raw,rawRow,show 2≤(R i).card by omega,remaining,act]
    exact off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [eq]; omega,by rw [eq]; exact act.1⟩))
  obtain ⟨h,verified⟩ := ToroidalDominoBoard.board_of_medium S mass v R
    (fun z hz=> mem_filter.mpr ⟨mem_univ _,by simpa only [A,column,mem_filter,mem_univ,true_and,add_sub_cancel_right] using hz⟩)
    J good U old f pre
    (fun i hi x hx=> mem_biUnion.mpr ⟨i,hi,mem_map.mpr ⟨x,hx,rfl⟩⟩)
    (fun i hi x hx=> away i hi x ((row_eq i hi).symm ▸ hx))
    (fun i hi j hj ne x hx y hy=> apart i hi j hj ne x ((row_eq i hi).symm ▸ hx) y ((row_eq j hj).symm ▸ hy))
    single
  exact ⟨v,h,verified⟩

end ToroidalGeneralRuleCriterion


namespace ToroidalR8Formula
def publicScale (h:ℕ) : ℕ×ℕ :=
    let d:=h-1
    let radius:=2^26*(d+1)^2
    let types:=2^(d+1)+1
    let K:=(2^25*types)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(radius+2)+1)^d
    let Z:=(2*(2*(radius+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*types*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
theorem factor_eq (h:ℕ) : (publicScale h).1=2*(ToroidalGeneralRuleCriterion.fixedFactor (h-1)+1) := by rfl
theorem threshold_eq (h:ℕ) : (publicScale h).2=ToroidalGeneralRuleCriterion.fixedThreshold (h-1) := by rfl

def evaluate (k:ℕ) (den onset:ℕ→ℕ) : ℕ :=
  let c:=ToroidalExplicitCut.cut den
  max (max (c k) ((Finset.range k).sup (fun j=> max (onset (c j)) (den (c j))))) 1

theorem literal (k:ℕ) (scale:ℕ→ℕ×ℕ) :
    (let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=> max (h+1) ((scale h).1+1))
     max (max (cut k) ((Finset.range k).sup
       (fun j=> max (scale (cut j)).2 (scale (cut j)).1))) 1) =
      evaluate k (fun h=>(scale h).1) (fun h=>(scale h).2) := by rfl

theorem canonical (B T:ℕ→ℕ) :
    evaluate ToroidalExplicitCut.bands (fun h=>2*(B h+1)) T =
      max (ToroidalExplicitCut.limit B T) 1 := by rfl

theorem at_scale (scale:ℕ→ℕ×ℕ)
    (first:∀h,(scale h).1=2*(ToroidalGeneralRuleCriterion.fixedFactor (h-1)+1))
    (second:∀h,(scale h).2=ToroidalGeneralRuleCriterion.fixedThreshold (h-1)) :
    evaluate ToroidalExplicitCut.bands (fun h=>(scale h).1) (fun h=>(scale h).2) =
      ToroidalGeneralRuleCriterion.boardCutoff := by
  let B (h:ℕ):=ToroidalGeneralRuleCriterion.fixedFactor (h-1)
  let T (h:ℕ):=ToroidalGeneralRuleCriterion.fixedThreshold (h-1)
  have den : (fun h=>(scale h).1)=(fun h=>2*(B h+1)) := funext first
  have onset : (fun h=>(scale h).2)=T := funext second
  exact (congrArg₂ (evaluate ToroidalExplicitCut.bands) den onset).trans (canonical B T)

end ToroidalR8Formula


end RoughN55

open Finset
theorem OMA.solution : OMA.R_mo_271115_R8_H2_R1.H1 := by
  classical
  intro fee bounds mean packing
  letI : RoughN55.ToroidalRowRule := {
    charge := fun {n} _ => fee n
    small := fun {n} _ S => (bounds n S).1
    pair := fun {n} _ S => (bounds n S).2.1
    triple := fun {n} _ S => (bounds n S).2.2.1
    large := fun {n} _ S => (bounds n S).2.2.2 }
  intro scale cut bands N n hn
  have first (h:ℕ) : (scale h).1=2*(RoughN55.ToroidalGeneralRuleCriterion.fixedFactor (h-1)+1) :=
    RoughN55.ToroidalR8Formula.factor_eq h
  have second (h:ℕ) : (scale h).2=RoughN55.ToroidalGeneralRuleCriterion.fixedThreshold (h-1) :=
    RoughN55.ToroidalR8Formula.threshold_eq h
  have literal : N=RoughN55.ToroidalR8Formula.evaluate bands (fun h=>(scale h).1) (fun h=>(scale h).2) :=
    RoughN55.ToroidalR8Formula.literal bands scale
  have eq : N=RoughN55.ToroidalGeneralRuleCriterion.boardCutoff :=
    literal.trans (RoughN55.ToroidalR8Formula.at_scale scale first second)
  apply RoughN55.ToroidalGeneralRuleCriterion.at_cutoff n (eq ▸ hn)
  · intro inst p hp mass
    change (∑S:Finset (Fin n),fee n S*RoughN55.ToroidalConvexCost.probability univ p S)≤199/200
    simpa only [RoughN55.ToroidalConvexCost.probability] using mean n p hp mass
  · intro inst S lo hi
    obtain ⟨P,pk,cap⟩:=packing n S lo hi
    exact ⟨P,pk,cap⟩
