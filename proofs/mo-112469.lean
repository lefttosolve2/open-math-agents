import OMAStatements.S_mo_112469
import Mathlib

namespace OMA.Aux112469
open OMA.S_mo_112469
abbrev Perm := Equiv.Perm ℤ
abbrev N := classTranspositionGroup

structure Cell where
  r : ℤ
  m : ℤ
  lo : 0 ≤ r
  hi : r < m

namespace Cell
def run (a : Cell) (k : ℤ) := a.r+k*a.m
def carrier (a : Cell) := Set.range a.run
lemma pos (a : Cell) : 0<a.m := lt_of_le_of_lt a.lo a.hi
lemma inj (a : Cell) : Function.Injective a.run := by
  intro i j h
  have eq : i*a.m=j*a.m := by simpa [run] using h
  exact (mul_right_cancel₀ a.pos.ne' eq)
lemma mem (a : Cell) (i : ℤ) : a.run i ∈ a.carrier := ⟨i,rfl⟩
lemma sign (a : Cell) (k : ℤ) : 0≤a.run k ↔ 0≤k := by
  constructor
  · intro h; by_contra! bad
    have q : k≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right q a.pos.le
    unfold run at h; linarith [a.hi]
  · intro h; exact add_nonneg a.lo (mul_nonneg h a.pos.le)
def sub (a b : Cell) : Cell where
  r := a.run b.r
  m := b.m*a.m
  lo := (a.sign _).mpr b.lo
  hi := by
    have := mul_le_mul_of_nonneg_right (show b.r+1≤b.m by linarith [b.hi]) a.pos.le
    unfold run; nlinarith [a.hi]
lemma sub_run (a b : Cell) (k : ℤ) : (a.sub b).run k = a.run (b.run k) := by
  dsimp [sub,run];ring
def index (a : Cell) (x : ℤ) := (x-a.r)/a.m
lemma index_run (a : Cell) (k : ℤ) : a.index (a.run k) = k := by
  simp [index,run,a.pos.ne']
def std (m : ℕ) (r : Fin m) : Cell := ⟨r.val,m,by positivity,by exact_mod_cast r.isLt⟩
def rem (m : ℕ) (hm : 0 < m) (z : ℤ) : Fin m :=
  ⟨(z%(m:ℤ)).toNat,by
    have hp : (0:ℤ) < m := by exact_mod_cast hm
    have h := Int.emod_lt_of_pos z hp; omega⟩
lemma rem_val (m : ℕ) (hm : 0 < m) (z : ℤ) : ((rem m hm z).val : ℤ) = z%m := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hm.ne')
lemma decompose (m : ℕ) (hm : 0 < m) (z : ℤ) :
    (std m (rem m hm z)).run (z/m)=z := by
  change ((rem m hm z).val : ℤ)+z/m*m=z
  rw [rem_val,mul_comm];exact Int.emod_add_mul_ediv ..
lemma rem_run (m : ℕ) (hm : 0 < m) (r : Fin m) (k : ℤ) :
    rem m hm ((std m r).run k) = r := by
  apply Fin.ext
  exact_mod_cast (show (((rem m hm ((std m r).run k)).val:ℕ):ℤ)=r.val by
    rw [rem_val];change ((r.val:ℤ)+k*m)%m=r.val
    rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt)])
lemma std_disj {m : ℕ} (hm : 0 < m) {i j : Fin m} (h : i≠j) :
    Disjoint (std m i).carrier (std m j).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,rfl⟩ ⟨l,e⟩
  exact h (by simpa only [rem_run] using (congrArg (rem m hm) e).symm)

noncomputable def localFun (a : Cell) (f : Perm) (x : ℤ) : ℤ := by
  classical
  exact if x ∈ a.carrier then a.run (f (a.index x)) else x
lemma local_in (a : Cell) (f : Perm) (k : ℤ) : a.localFun f (a.run k) = a.run (f k) := by
  classical
  simp [localFun,a.mem,a.index_run]
lemma local_out (a : Cell) (f : Perm) (x : ℤ) (hx : x∉a.carrier) : a.localFun f x=x := by
  classical
  simp [localFun,hx]
noncomputable def lift (a : Cell) (f : Perm) : Perm where
  toFun := a.localFun f
  invFun := a.localFun f.symm
  left_inv x := by
    by_cases h : x∈a.carrier
    · obtain ⟨k,rfl⟩ := h;simp only [local_in,Equiv.symm_apply_apply]
    · rw [local_out _ _ _ h,local_out _ _ _ h]
  right_inv x := by
    by_cases h : x∈a.carrier
    · obtain ⟨k,rfl⟩ := h;simp only [local_in,Equiv.apply_symm_apply]
    · rw [local_out _ _ _ h,local_out _ _ _ h]
lemma lift_in (a : Cell) (f : Perm) (k : ℤ) : a.lift f (a.run k)=a.run (f k) := a.local_in f k
lemma lift_out (a : Cell) (f : Perm) (x : ℤ) (hx : x∉a.carrier) : a.lift f x=x := a.local_out f x hx
lemma lift_inv (a : Cell) (f : Perm) : (a.lift f)⁻¹=a.lift f⁻¹ := rfl
lemma lift_mul (a : Cell) (f g : Perm) : a.lift (f*g) = a.lift f*a.lift g := by
  ext x;by_cases h : x∈a.carrier
  · obtain ⟨k,rfl⟩ := h;simp only [Equiv.Perm.mul_apply,lift_in]
  · simp only [Equiv.Perm.mul_apply,lift_out _ _ _ h]
lemma sub_mem (a b : Cell) {x : ℤ} (h : x∈(a.sub b).carrier) : x∈a.carrier := by
  obtain ⟨k,rfl⟩ := h;rw [sub_run];apply mem
lemma sub_iff (a b : Cell) (k : ℤ) : a.run k∈(a.sub b).carrier ↔ k∈b.carrier := by
  constructor
  · rintro ⟨i,e⟩;exact ⟨i,a.inj ((sub_run ..).symm.trans e)⟩
  · rintro ⟨i,rfl⟩;exact ⟨i,sub_run ..⟩
lemma lift_sub (a b : Cell) (f : Perm) : a.lift (b.lift f)=(a.sub b).lift f := by
  ext x;by_cases h : x∈a.carrier
  · obtain ⟨k,rfl⟩ := h;rw [lift_in]
    by_cases j : k∈b.carrier
    · obtain ⟨i,rfl⟩ := j;rw [lift_in,← sub_run a b i,lift_in,sub_run]
    · rw [lift_out _ _ _ j,lift_out _ _ _ (fun h => j ((sub_iff ..).mp h))]
  · rw [lift_out _ _ _ h,lift_out _ _ _ (fun q => h (sub_mem _ _ q))]
end Cell
lemma lift_nested (a b : Cell) (f : Perm) : a.lift (b.lift f)=(a.sub b).lift f := a.lift_sub b f
end OMA.Aux112469
namespace OMA.Aux112469
open OMA.S_mo_112469
open Cell
noncomputable def exchangeFn (a b : Cell) (x : ℤ) : ℤ := by
  classical
  exact if x ∈ a.carrier then b.run (a.index x) else
    if x ∈ b.carrier then a.run (b.index x) else x
lemma ex_left (a b : Cell) (k : ℤ) : exchangeFn a b (a.run k)=b.run k := by
  classical
  simp [exchangeFn,a.mem,a.index_run]
lemma ex_right (a b : Cell) (h : Disjoint a.carrier b.carrier) (k : ℤ) :
    exchangeFn a b (b.run k)=a.run k := by
  classical
  have hn : b.run k∉a.carrier := fun hx => Set.disjoint_left.mp h hx (b.mem k)
  simp [exchangeFn,hn,b.mem,b.index_run]
lemma ex_out (a b : Cell) (x : ℤ) (ha : x∉a.carrier) (hb : x∉b.carrier) :
    exchangeFn a b x=x := by classical simp [exchangeFn,ha,hb]
noncomputable def exchange (a b : Cell) (h : Disjoint a.carrier b.carrier) : Perm :=
  let left : Function.Involutive (exchangeFn a b) := by
    intro x
    by_cases ha : x∈a.carrier
    · obtain ⟨k,rfl⟩ := ha; rw [ex_left,ex_right a b h]
    by_cases hb : x∈b.carrier
    · obtain ⟨k,rfl⟩ := hb; rw [ex_right a b h,ex_left]
    rw [ex_out a b x ha hb,ex_out a b x ha hb]
  ⟨_,_,left,left⟩
lemma exchange_mem (a b : Cell) (h : Disjoint a.carrier b.carrier) : exchange a b h∈N :=
  Subgroup.subset_closure (show IsClassTransposition _ from
    ⟨a.r,b.r,a.m,b.m,a.lo,a.hi,b.lo,b.hi,h,
      fun k => ⟨ex_left a b k,ex_right a b h k⟩,ex_out a b⟩)

def cellwise (f : Perm) : Prop := ∃ m : ℕ, ∃ hm : 0 < m, ∃ b : Fin m → Cell,
  ∀ i k, f ((std m i).run k)=(b i).run k

lemma norm_cellwise (f : Perm) (hp : IsResidueClassWiseAffine f) (hs : ∀ x, 0≤f x ↔ 0≤x) :
    cellwise f := by
  obtain ⟨m,hm,h⟩ := hp
  lift m to ℕ using hm.le
  have hp' : 0 < m := by exact_mod_cast hm
  have piece (i : Fin m) : ∃ a : Cell, ∀ k, f ((std m i).run k)=a.run k := by
    obtain ⟨u,v,e⟩ := h i.val (by positivity) (by exact_mod_cast i.isLt)
    have hv : 0≤v := by
      have eq:=e 0; simp at eq
      exact eq ▸ (hs _).mpr (by positivity)
    have hu : v<u := by
      have eq:=e (-1)
      have hi : (i.val:ℤ) < m := by exact_mod_cast i.isLt
      have H : ¬ 0≤f ((i.val:ℤ)+(-1)*m) := fun w => by have := (hs _).mp w; linarith
      rw [eq] at H; linarith
    exact ⟨⟨v,u,hv,hu⟩,fun k => by simpa [std,run,mul_comm,add_comm] using e k⟩
  choose b hb using piece
  exact ⟨m,hp',b,hb⟩

def periodicSteps (f : Perm) : Prop := ∃ m : ℤ, 0 < m ∧
  ∀ x : ℤ, ∃ d : ℤ, ∀ k : ℤ, f (x+k*m)=f x+k*d
lemma steps_affine {f : Perm} (h : periodicSteps f) : IsResidueClassWiseAffine f := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,fun r _ _ => by obtain ⟨d,e⟩ := h r;exact ⟨d,f r,fun k => by rw [e];ring⟩⟩
lemma steps_mul {f g : Perm} (hf : periodicSteps f) (hg : periodicSteps g) :
    periodicSteps (f*g) := by
  obtain ⟨m,hm,h⟩ := hf
  obtain ⟨n,hn,j⟩ := hg
  refine ⟨m*n,mul_pos hm hn,fun x => ?_⟩
  obtain ⟨e,he⟩ := j x
  obtain ⟨d,hd⟩ := h (g x)
  refine ⟨e*d,fun k => ?_⟩
  simp only [Equiv.Perm.mul_apply]
  rw [show x+k*(m*n)=x+(k*m)*n by ring,he,
    show g x+k*m*e=g x+(k*e)*m by ring,hd];ring

lemma trans_data {f : Perm} (hf : IsClassTransposition f) :
    ∃ a b : Cell, Disjoint a.carrier b.carrier ∧
      (∀ k, f (a.run k)=b.run k ∧ f (b.run k)=a.run k) ∧
      (∀ x, x∉a.carrier → x∉b.carrier → f x=x) := by
  obtain ⟨r,s,m,n,hr,hm,hs,hn,h,e,o⟩ := hf
  exact ⟨⟨r,m,hr,hm⟩,⟨s,n,hs,hn⟩,h,e,o⟩
lemma cell_shift (a : Cell) (x t : ℤ) : x+t*a.m∈a.carrier ↔ x∈a.carrier := by
  constructor
  · rintro ⟨k,h⟩; refine ⟨k-t,?_⟩;unfold run at *;linear_combination h
  · rintro ⟨k,rfl⟩;refine ⟨k+t,?_⟩;unfold run;ring
lemma trans_properties {f : Perm} (hf : IsClassTransposition f) :
    periodicSteps f ∧ (∀ x, 0≤f x ↔ 0≤x) ∧ f⁻¹=f := by
  obtain ⟨a,b,_,e,o⟩ := trans_data hf
  have inv (x : ℤ) : f (f x)=x := by
    by_cases h : x∈a.carrier
    · obtain ⟨k,rfl⟩ := h;rw [(e k).1,(e k).2]
    by_cases j : x∈b.carrier
    · obtain ⟨k,rfl⟩ := j;rw [(e k).2,(e k).1]
    rw [o x h j,o x h j]
  refine ⟨⟨a.m*b.m,mul_pos a.pos b.pos,fun x => ?_⟩,fun x => ?_,?_⟩
  · by_cases h : x∈a.carrier
    · obtain ⟨j,rfl⟩ := h
      refine ⟨b.m*b.m,fun k => ?_⟩
      rw [show a.run j+k*(a.m*b.m)=a.run (j+k*b.m) by unfold run;ring,(e _).1,(e _).1]
      unfold run;ring
    by_cases h' : x∈b.carrier
    · obtain ⟨j,rfl⟩ := h'
      refine ⟨a.m*a.m,fun k => ?_⟩
      rw [show b.run j+k*(a.m*b.m)=b.run (j+k*a.m) by unfold run;ring,(e _).2,(e _).2]
      unfold run;ring
    refine ⟨a.m*b.m,fun k => ?_⟩
    rw [o x h h',o _ (by rw [show k*(a.m*b.m)=k*b.m*a.m by ring,cell_shift];exact h)
      (by rw [← mul_assoc,cell_shift];exact h')]
  · by_cases ha : x∈a.carrier
    · obtain ⟨k,rfl⟩ := ha;rw [(e k).1,a.sign,b.sign]
    by_cases hb : x∈b.carrier
    · obtain ⟨k,rfl⟩ := hb;rw [(e k).2,a.sign,b.sign]
    rw [o x ha hb]
  · ext x;apply f.injective;simpa using (inv x).symm
lemma forward (f : Perm) (hf : f∈N) :
    IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0≤f x ↔ 0≤x := by
  have H : periodicSteps f ∧ ∀ x : ℤ, 0≤f x ↔ 0≤x := by
    apply Subgroup.closure_induction'' (p := fun g _ => periodicSteps g ∧ ∀ x : ℤ, 0≤g x ↔ 0≤x) (x:=f) (h:=hf)
    · intro g hg;exact ⟨(trans_properties hg).1,(trans_properties hg).2.1⟩
    · intro g hg;rw [(trans_properties hg).2.2];exact ⟨(trans_properties hg).1,(trans_properties hg).2.1⟩
    · exact ⟨⟨1,by decide,fun _ => ⟨1,fun _ => rfl⟩⟩,fun _ => Iff.rfl⟩
    · intro x y _ _ hx hy;exact ⟨steps_mul hx.1 hy.1,fun k => (hx.2 (y k)).trans (hy.2 k)⟩
  exact ⟨steps_affine H.1,H.2⟩
end OMA.Aux112469
namespace OMA.Aux112469
open OMA.S_mo_112469 Cell
structure Family (I : Type) where
  c : I → Cell
  chart : I × ℤ ≃ ℤ
  ev : ∀ i k, chart (i,k)=(c i).run k
namespace Family
lemma cover {I : Type} (a : Family I) (x : ℤ) : ∃ i k, x=(a.c i).run k := by
  obtain ⟨⟨i,k⟩,h⟩ := a.chart.surjective x;exact ⟨i,k,h.symm.trans (a.ev i k)⟩
lemma sep {I : Type} (a : Family I) {i j : I} (h : i≠j) : Disjoint (a.c i).carrier (a.c j).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,rfl⟩ ⟨l,he⟩
  apply h
  exact (congrArg Prod.fst (a.chart.injective <| (a.ev i k).trans (he.symm.trans (a.ev j l).symm)))
def uniform (m : ℕ) (hm : 0 < m) : Family (Fin m) where
  c := std m
  chart := {
    toFun := fun p => (std m p.1).run p.2
    invFun := fun z => (rem m hm z,z/m)
    left_inv := by
      rintro ⟨i,k⟩; apply Prod.ext
      · exact rem_run m hm i k
      · change ((i.val:ℤ)+k*m)/m=k
        rw [Int.add_mul_ediv_right _ _ (by exact_mod_cast hm.ne'),Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast i.isLt),zero_add]
    right_inv := decompose m hm }
  ev _ _ := rfl
def cross {I J : Type} (a : Family I) (b : Family J) : Family (I×J) where
  c := fun p => (a.c p.1).sub (b.c p.2)
  chart := (Equiv.prodAssoc I J ℤ).trans (((Equiv.refl I).prodCongr b.chart).trans a.chart)
  ev := by rintro ⟨i,j⟩ k;change a.chart (i,b.chart (j,k))=_;rw [b.ev,a.ev,sub_run]
def reindex {I J : Type} (a : Family I) (e : J ≃ I) : Family J where
  c j := a.c (e j)
  chart := (e.prodCongr (Equiv.refl ℤ)).trans a.chart
  ev j k := a.ev (e j) k
def arrow {I : Type} (a b : Family I) : Perm := a.chart.symm.trans b.chart
lemma arr_run {I : Type} (a b : Family I) (i : I) (k : ℤ) :
    a.arrow b ((a.c i).run k)=(b.c i).run k := by
  rw [← a.ev];change b.chart (a.chart.symm (a.chart (i,k)))=_
  rw [Equiv.symm_apply_apply,b.ev]
def permute {I : Type} (a : Family I) (e : Equiv.Perm I) : Perm := a.arrow (a.reindex e)
lemma perm_run {I : Type} (a : Family I) (e : Equiv.Perm I) (i : I) (k : ℤ) :
    a.permute e ((a.c i).run k)=(a.c (e i)).run k := a.arr_run _ _ _
lemma perm_mem {I : Type} [Finite I] (a : Family I) (e : Equiv.Perm I) : a.permute e∈N := by
  classical
  induction e using Equiv.Perm.swap_induction_on with
  | one =>
    convert N.one_mem using 1
    ext x;obtain ⟨i,k,rfl⟩ := a.cover x;rw [perm_run];rfl
  | swap_mul f x y h ih =>
    have hs : IsClassTransposition (a.permute (Equiv.swap x y)) := by
      refine ⟨(a.c x).r,(a.c y).r,(a.c x).m,(a.c y).m,(a.c x).lo,(a.c x).hi,(a.c y).lo,(a.c y).hi,a.sep h,?_,?_⟩
      · intro k;change a.permute (Equiv.swap x y) ((a.c x).run k)=(a.c y).run k ∧ a.permute (Equiv.swap x y) ((a.c y).run k)=(a.c x).run k
        simp [perm_run]
      · intro z hx hy;obtain ⟨i,k,rfl⟩ := a.cover z
        have hi : i≠x := by rintro rfl;exact hx ((a.c i).mem _)
        have hj : i≠y := by rintro rfl;exact hy ((a.c i).mem _)
        rw [perm_run,Equiv.swap_apply_of_ne_of_ne hi hj]
    have eq : a.permute (Equiv.swap x y*f)=a.permute (Equiv.swap x y)*a.permute f := by
      ext z;obtain ⟨i,k,rfl⟩ := a.cover z
      simp only [Equiv.Perm.mul_apply,perm_run]
    exact eq ▸ N.mul_mem (Subgroup.subset_closure hs) ih
end Family

lemma translation_mem (f : Perm) (m : ℕ) (hm : 0 < m)
    (step : ∀ x k : ℤ, f (x+k*m)=f x+k*m) (sign : ∀ x, 0≤f x ↔ 0≤x) : f∈N := by
  let a := Family.uniform m hm
  have bound (i : Fin m) : f i.val < (m:ℤ) := by
    have hi : (i.val:ℤ) < m := by exact_mod_cast i.isLt
    have : ¬ 0 ≤ f ((i.val:ℤ)+(-1)*m) := fun h => by have := (sign _).mp h;linarith
    rw [step] at this;linarith
  let d : Fin m → Fin m := fun i => rem m hm (f i.val)
  have hd (i : Fin m) : ((d i).val:ℤ)=f i.val := by
    rw [show ((d i).val:ℤ)=(f i.val)%m from rem_val ..]
    exact Int.emod_eq_of_lt ((sign _).mpr (by positivity)) (bound i)
  have hdi : Function.Injective d := by
    intro i j h;have e := congrArg (fun v : Fin m => (v.val:ℤ)) h
    simp only [hd] at e
    exact Fin.ext (by exact_mod_cast f.injective e)
  let e := Equiv.ofBijective d ⟨hdi,Finite.surjective_of_injective hdi⟩
  have hfe : f=a.permute e := by
    ext z;obtain ⟨i,k,rfl⟩ := a.cover z;rw [Family.perm_run]
    change f ((i.val:ℤ)+k*m)=((d i).val:ℤ)+k*m
    rw [hd,step]
  exact hfe ▸ a.perm_mem e

lemma slope_one {I : Type} [Fintype I] (a b : Family I) (same : ∀ i,(a.c i).m=(b.c i).m) :
    a.arrow b∈N := by
  classical
  let M : ℤ := ∏ i,(a.c i).m
  have hp : 0<M := Finset.prod_pos (fun i _ => (a.c i).pos)
  apply translation_mem _ M.toNat (by omega)
  · intro x k;obtain ⟨i,j,rfl⟩ := a.cover x
    obtain ⟨l,hl⟩ : (a.c i).m ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have e : (a.c i).run j+k*M.toNat=(a.c i).run (j+k*l) := by
      rw [Int.toNat_of_nonneg hp.le,hl];unfold run;ring
    rw [e,Family.arr_run,Family.arr_run,Int.toNat_of_nonneg hp.le,hl,same]
    unfold run;ring
  · intro x;obtain ⟨i,j,rfl⟩ := a.cover x
    rw [Family.arr_run,Cell.sign,Cell.sign]

def two := Family.uniform 2 (by decide)
def doubled {I : Type} (t : Family I) : Perm :=
  (t.cross two).arrow ((two.cross t).reindex (Equiv.prodComm I (Fin 2)))
lemma doubled_mem {I : Type} [Fintype I] (t : Family I) : doubled t ∈ N :=
  slope_one _ _ (fun i => by change (two.c i.2).m*(t.c i.1).m=(t.c i.1).m*(two.c i.2).m;ring)
lemma doubled_run {I : Type} (t : Family I) (i : I) (e : Fin 2) (k : ℤ) :
    doubled t ((t.c i).run ((two.c e).run k))=(two.c e).run ((t.c i).run k) := by
  rw [← sub_run,← sub_run (two.c e) (t.c i)]
  exact (t.cross two).arr_run ((two.cross t).reindex (Equiv.prodComm I (Fin 2))) (i,e) k
end OMA.Aux112469
namespace OMA.Aux112469
open OMA.S_mo_112469 Cell
lemma assemble {I : Type} [Fintype I] (K : I → Set ℤ) (g : I → Perm)
    (hg : ∀ i, g i∈N) (sep : Pairwise (fun i j => Disjoint (K i) (K j)))
    (keep : ∀ i, Set.MapsTo (g i) (K i) (K i))
    (fix : ∀ i z, z∉K i → g i z=z) :
    ∃ t∈N, (∀ i z, z∈K i → t z=g i z) ∧ (∀ z, (∀ i, z∉K i) → t z=z) := by
  classical
  have aux (s : Finset I) : ∃ t∈N, (∀ i∈s, ∀ z∈K i, t z=g i z) ∧
      (∀ z, (∀ i∈s,z∉K i) → t z=z) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,N.one_mem,by simp,fun _ _ => rfl⟩
    | @insert i s hi ih =>
      obtain ⟨t,ht,he,ho⟩ := ih
      refine ⟨t*g i,N.mul_mem ht (hg i),?_,?_⟩
      · intro j hj z hz
        rw [Equiv.Perm.mul_apply]
        rcases Finset.mem_insert.mp hj with hji|hj
        · subst j;exact ho _ (fun k hk hmem => Set.disjoint_left.mp (sep (show i≠k from fun e => hi (e ▸ hk)))
            (keep i hz) hmem)
        · rw [fix i z (fun hmem => Set.disjoint_left.mp (sep (show i≠j from fun e => hi (e ▸ hj))) hmem hz)]
          exact he j hj z hz
      · intro z hz
        rw [Equiv.Perm.mul_apply,fix i z (hz _ (by simp))]
        exact ho z (fun j hj => hz j (by simp [hj]))
  simpa using aux Finset.univ

lemma sub_sep (a : Cell) {c d : Cell} (h : Disjoint c.carrier d.carrier) :
    Disjoint (a.sub c).carrier (a.sub d).carrier := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨k,rfl⟩ ⟨l,e⟩
  rw [sub_run,sub_run] at e
  exact Set.disjoint_left.mp h (c.mem k) (a.inj e ▸ d.mem l)
lemma outer_sep {a b : Cell} (h : Disjoint a.carrier b.carrier) (c d : Cell) :
    Disjoint (a.sub c).carrier (b.sub d).carrier :=
  h.mono (fun _ hx => sub_mem _ _ hx) (fun _ hx => sub_mem _ _ hx)

lemma pair_difference {I : Type} [Fintype I] (P Q : Family I) (a b : Cell)
    (h : Disjoint a.carrier b.carrier) :
    a.lift (P.arrow Q) * (b.lift (P.arrow Q))⁻¹∈N := by
  classical
  let L (i : I) := a.sub (Q.c i)
  let R (i : I) := b.sub (P.c i)
  let K (i : I) := (L i).carrier ∪ (R i).carrier
  have crossD (i j : I) : Disjoint (L i).carrier (R j).carrier := outer_sep h _ _
  let g (i : I) := exchange (L i) (R i) (crossD i i)
  have sep : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i j hij
    exact (disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨sub_sep a (Q.sep hij),crossD i j⟩,
      disjoint_sup_right.mpr ⟨(crossD j i).symm,sub_sep b (P.sep hij)⟩⟩)
  obtain ⟨t,ht,he,ho⟩ := assemble K g (fun i => exchange_mem (L i) (R i) (crossD i i)) sep
    (by intro i z hz;rcases hz with ⟨k,rfl⟩|⟨k,rfl⟩
        · apply Or.inr;change exchangeFn _ _ _ ∈ _;rw [ex_left];apply mem
        · apply Or.inl;change exchangeFn _ _ _ ∈ _;rw [ex_right _ _ (crossD i i)];apply mem)
    (by intro i z hz;exact ex_out _ _ _ (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)))
  have E (i : I) (k : ℤ) : t (a.run ((Q.c i).run k))=b.run ((P.c i).run k) ∧
      t (b.run ((P.c i).run k))=a.run ((Q.c i).run k) := by
    rw [← sub_run,← sub_run]
    constructor
    · exact (he i _ (Or.inl ((L i).mem k))).trans (ex_left ..)
    · exact (he i _ (Or.inr ((R i).mem k))).trans (ex_right _ _ (crossD i i) _)
  have eq : a.lift (P.arrow Q)*(b.lift (P.arrow Q))⁻¹ = t*exchange a b h := by
    ext z
    rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,lift_inv]
    by_cases ha : z∈a.carrier
    · obtain ⟨x,rfl⟩ := ha;obtain ⟨i,k,rfl⟩ := P.cover x
      rw [lift_out _ _ _ (fun hx => Set.disjoint_left.mp h (a.mem _) hx),lift_in,Family.arr_run]
      change _=t (exchangeFn a b _)
      rw [ex_left,(E i k).2]
    by_cases hb : z∈b.carrier
    · obtain ⟨x,rfl⟩ := hb;obtain ⟨i,k,rfl⟩ := Q.cover x
      have ei : (P.arrow Q)⁻¹ ((Q.c i).run k)=(P.c i).run k :=
        (P.arrow Q).symm_apply_eq.mpr (P.arr_run Q i k).symm
      rw [lift_in,ei,lift_out _ _ _ (fun hx => Set.disjoint_left.mp h hx (b.mem _))]
      change _=t (exchangeFn a b _)
      rw [ex_right _ _ h,(E i k).1]
    rw [lift_out _ _ _ hb,lift_out _ _ _ ha]
    change _=t (exchangeFn a b _)
    rw [ex_out a b z ha hb,ho z (by intro j; rintro (hj|hj);exact ha (sub_mem _ _ hj);exact hb (sub_mem _ _ hj))]
  exact eq ▸ N.mul_mem ht (exchange_mem _ _ h)
end OMA.Aux112469
namespace OMA.Aux112469
open OMA.S_mo_112469 Cell
noncomputable def liftHom (c : Cell) : Perm →* Perm where
  toFun := c.lift
  map_one' := by
    ext x;by_cases h : x∈c.carrier
    · obtain ⟨k,rfl⟩ := h;rw [lift_in];rfl
    · exact lift_out _ _ _ h
  map_mul' := c.lift_mul

lemma lift_mem (c : Cell) {f : Perm} (hf : f∈N) : c.lift f∈N := by
  have H : N ≤ N.comap (liftHom c) := by
    change Subgroup.closure {g : Perm | IsClassTransposition g} ≤ _
    rw [Subgroup.closure_le]
    intro g hg;change c.lift g ∈ N
    obtain ⟨a,b,h,he,ho⟩ := trans_data hg
    apply Subgroup.subset_closure
    change IsClassTransposition (c.lift g)
    let u := c.sub a
    let v := c.sub b
    refine ⟨u.r,v.r,u.m,v.m,u.lo,u.hi,v.lo,v.hi,sub_sep c h,?_,?_⟩
    · intro k;change c.lift g ((c.sub a).run k)=(c.sub b).run k ∧
        c.lift g ((c.sub b).run k)=(c.sub a).run k
      simp only [sub_run,lift_in];exact ⟨congrArg c.run (he k).1,congrArg c.run (he k).2⟩
    · intro x hu hv
      by_cases h' : x∈c.carrier
      · obtain ⟨k,rfl⟩ := h';rw [lift_in,ho k (fun w => hu ((sub_iff ..).mpr w)) (fun w => hv ((sub_iff ..).mpr w))]
      · exact lift_out _ _ _ h'
  exact H hf

lemma cross_comm {a b : Cell} (h : Disjoint a.carrier b.carrier) (f g : Perm) :
    Commute (a.lift f) (b.lift g) := by
  unfold Commute SemiconjBy
  ext x;simp only [Equiv.Perm.mul_apply]
  by_cases ha : x∈a.carrier
  · obtain ⟨k,rfl⟩ := ha
    rw [lift_out _ _ _ (fun hx => Set.disjoint_left.mp h (mem _ _) hx),lift_in,
      lift_out _ _ _ (fun hx => Set.disjoint_left.mp h (mem _ _) hx)]
  by_cases hb : x∈b.carrier
  · obtain ⟨k,rfl⟩ := hb
    rw [lift_in,lift_out _ _ _ (fun hx => Set.disjoint_left.mp h hx (mem _ _)),lift_out _ _ _ ha,lift_in]
  rw [lift_out _ _ _ hb,lift_out _ _ _ ha,lift_out _ _ _ hb]

def evenC := two.c 0
def oddC := two.c 1
lemma half_sep : Disjoint evenC.carrier oddC.carrier := two.sep (by decide : (0:Fin 2)≠1)
noncomputable def splitPerm (f : Perm) := evenC.lift f * oddC.lift f
lemma split_in (f : Perm) (e : Fin 2) (k : ℤ) :
    splitPerm f ((two.c e).run k)=(two.c e).run (f k) := by
  fin_cases e
  · change evenC.lift f (oddC.lift f (evenC.run k))=evenC.run _
    rw [lift_out _ _ _ (fun hx => Set.disjoint_left.mp half_sep (mem _ _) hx),lift_in]
  · change evenC.lift f (oddC.lift f (oddC.run k))=oddC.run _
    rw [lift_in,lift_out _ _ _ (fun hx => Set.disjoint_left.mp half_sep hx (mem _ _))]

lemma split_eq {I : Type} (P Q : Family I) :
    splitPerm (P.arrow Q)=doubled Q * P.arrow Q * (doubled P)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  ext x
  obtain ⟨i,j,rfl⟩ := P.cover x
  obtain ⟨e,k,rfl⟩ := two.cover j
  simp only [Equiv.Perm.mul_apply,Family.arr_run,doubled_run,split_in]

lemma arrow_mem {I : Type} [Fintype I] (P Q : Family I) : P.arrow Q∈N := by
  let f := P.arrow Q
  let a := evenC
  let b := oddC
  let w := b.lift f
  let d := a.lift (splitPerm f)
  have hdiff : a.lift f * w⁻¹∈N := pair_difference P Q a b half_sep
  have hsub (c : Cell) : Disjoint (a.sub c).carrier b.carrier :=
    half_sep.mono_left (fun _ hx => sub_mem _ _ hx)
  have j (c : Cell) : (a.sub c).lift f*w⁻¹∈N := pair_difference P Q _ _ (hsub c)
  have E : d=(a.sub evenC).lift f*(a.sub oddC).lift f := by
    change a.lift (evenC.lift f*oddC.lift f)=_;rw [lift_mul,lift_sub,lift_sub]
  have J : d*w⁻¹*w⁻¹∈N := by
    have e : Commute w⁻¹ ((a.sub oddC).lift f) := (cross_comm (hsub oddC) f f).symm.inv_left
    have eq : (a.sub evenC).lift f*w⁻¹*((a.sub oddC).lift f*w⁻¹)=d*w⁻¹*w⁻¹ := by
      rw [E];simp only [mul_assoc];rw [e.left_comm]
    exact eq ▸ N.mul_mem (j evenC) (j oddC)
  have K : d*w⁻¹∈N := by
    have e := (cross_comm (a:=a) (b:=b) half_sep (doubled P)⁻¹ f).inv_right
    have eq : a.lift (doubled Q)*(a.lift f*w⁻¹)*a.lift (doubled P)⁻¹ = d*w⁻¹ := by
      change _=a.lift (splitPerm (P.arrow Q))*w⁻¹
      rw [split_eq,lift_mul,lift_mul]
      change _=a.lift (doubled Q)*a.lift f*a.lift (doubled P)⁻¹*w⁻¹
      have he : a.lift (doubled P)⁻¹*w⁻¹=w⁻¹*a.lift (doubled P)⁻¹ := e.eq
      simp only [mul_assoc,he]
    exact eq ▸ N.mul_mem (N.mul_mem (lift_mem a (doubled_mem Q)) hdiff)
      (lift_mem a (N.inv_mem (doubled_mem P)))
  have hw : w∈N := by
    have e : (d*w⁻¹*w⁻¹)⁻¹*(d*w⁻¹)=w := by group
    exact e ▸ N.mul_mem (N.inv_mem J) K
  have ha : a.lift f∈N := by
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using N.mul_mem hdiff hw
  have hs : splitPerm f∈N := N.mul_mem ha hw
  have h := N.mul_mem (N.inv_mem (doubled_mem Q)) (N.mul_mem hs (doubled_mem P))
  rw [show splitPerm f=doubled Q*f*(doubled P)⁻¹ from split_eq P Q] at h
  simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using h

lemma backward (f : Perm) (h : cellwise f) : f∈N := by
  obtain ⟨m,hm,b,hb⟩ := h
  let P := Family.uniform m hm
  let Q : Family (Fin m) := ⟨b,P.chart.trans f,fun i k => hb i k⟩
  have he : P.arrow Q=f := by
    ext x; obtain ⟨i,k,rfl⟩ := P.cover x
    exact (P.arr_run Q i k).trans (hb i k).symm
  exact he ▸ arrow_mem P Q

end OMA.Aux112469

theorem OMA.solution : type_of% @OMA.S_mo_112469.main := by
  intro f
  exact ⟨OMA.Aux112469.forward f, fun h => OMA.Aux112469.backward f
    (OMA.Aux112469.norm_cellwise f h.1 h.2)⟩
