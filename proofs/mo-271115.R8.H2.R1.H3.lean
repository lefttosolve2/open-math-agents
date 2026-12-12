import OMAReductions.R_mo_271115_R8_H2_R1
import Mathlib

/-! Eventual one-shuffle column transversals on all cyclic board sides.
Credit: @Katsurado
-/
namespace RoughN55
namespace ToroidalLocalOrder
open Finset Fin.NatCast Fin.CommRing
private theorem width_cover {n Q : ℕ} (hq : 0 < Q) : n ≤ Q*((n+Q-1)/Q) := by
  have decomp := Nat.mod_add_div (n+Q-1) Q
  have small := Nat.mod_lt (n+Q-1) hq
  omega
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
theorem compress {n Q k : ℕ} [NeZero n] (C : Finset (Fin n)) (hc : C.card=k) (hk : 2 ≤ k)
    (hq : 2 ≤ Q) (long : ∀a∈C,∀b∈C,a≠b → Q^(k-1) < addOrderOf (a-b)) :
    ∃ (e : Fin n →+ Fin n) (t : Fin n), Set.InjOn e (C : Set (Fin n)) ∧
      ∀x∈C, (e x-t).val<2*((n+Q-1)/Q)-1 := by
  classical
  let R := (n+Q-1)/Q
  have cover : n ≤ Q*R := width_cover (by omega)
  have np : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have pos : 0 < R := by
    by_contra! h
    have z : R=0 := Nat.le_zero.mp h
    rw [z,Nat.mul_zero] at cover
    omega
  let b (x : Fin n) : Fin Q := ⟨x.val/R,(Nat.div_lt_iff_lt_mul pos).mpr (x.isLt.trans_le cover)⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < C.card)
  let D := C.erase a
  let M := Q^(k-1)
  let code (j : Fin (M+1)) (x : D) : Fin Q := b ((j.val:Fin n)*(x.val-a))
  have possible : Fintype.card (D→Fin Q)=M := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    change Q^(C.erase a).card=Q^(k-1)
    rw [card_erase_of_mem ha,hc]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by rw [possible,Fintype.card_fin]; omega)
  have increasing : ∃i j : Fin (M+1), i.val < j.val ∧ code i=code j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,gt,eq.symm⟩
  obtain ⟨i,j,lt,eq⟩ := increasing
  let u := j.val-i.val
  have nonzero : u≠0 := by dsimp only [u]; omega
  have lim : u ≤ M := by have h := j.isLt; dsimp only [u]; omega
  let e : Fin n →+ Fin n := {
    toFun := fun x => (u:Fin n)*x
    map_zero' := mul_zero _
    map_add' := fun _ _ => mul_add .. }
  have mul (x : Fin n) : e x=(u:Fin n)*x := rfl
  refine ⟨e,e a-((R-1:ℕ):Fin n),?_,?_⟩
  · intro x hx y hy eq
    by_contra ne
    have bound := long x hx y hy ne
    have kill : u • (x-y)=0 := by
      rw [nsmul_eq_mul,mul_sub]
      exact sub_eq_zero.mpr eq
    have divides := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr kill
    have lower := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides
    change M < addOrderOf (x-y) at bound
    omega
  intro x hx
  have rewrite : e x-(e a-((R-1:ℕ):Fin n))=(u:Fin n)*(x-a)+((R-1:ℕ):Fin n) := by rw [mul,mul,mul_sub]; abel
  rw [rewrite]
  by_cases same : x=a
  · rw [same,sub_self,mul_zero,zero_add,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by change R-1<2*R-1; omega)
  · let v : D := ⟨x,mem_erase.mpr ⟨same,hx⟩⟩
    have eqb := congrArg Fin.val (congrFun eq v)
    change (((i.val:Fin n)*(x-a)).val/R)=(((j.val:Fin n)*(x-a)).val/R) at eqb
    have form : (u:Fin n)*(x-a)=(j.val:Fin n)*(x-a)-(i.val:Fin n)*(x-a) := by
      change ((j.val-i.val:ℕ):Fin n)*(x-a)=_
      rw [Nat.cast_sub (Nat.le_of_lt lt),sub_mul]
    rw [form]
    exact centered _ _ R pos eqb.symm
end ToroidalLocalOrder
namespace ToroidalCirclePrice
open Finset
def gaps (A : Finset ℕ) := A.offDiag.image (fun p=> Nat.dist p.1 p.2)
theorem gap_count (A : Finset ℕ) : (gaps A).card ≤ A.card.choose 2 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [gaps]
  | @insert a A fresh ih =>
    have sub : gaps (insert a A) ⊆ gaps A ∪ A.image (Nat.dist a) := by
      intro d hd
      obtain ⟨⟨x,y⟩,xy,rfl⟩:=mem_image.mp hd
      obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp xy
      change x∈insert a A at hx
      change y∈insert a A at hy
      change x≠y at ne
      change Nat.dist x y∈_
      rcases mem_insert.mp hx with h|hx <;> rcases mem_insert.mp hy with h'|hy
      · exact (ne (h.trans h'.symm)).elim
      · subst x; exact mem_union_right _ (mem_image_of_mem _ hy)
      · subst y; rw [Nat.dist_comm]; exact mem_union_right _ (mem_image_of_mem _ hx)
      · exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩)
    have h := (card_le_card sub).trans (card_union_le ..)
    have d : (A.image (Nat.dist a)).card ≤ A.card := card_image_le
    rw [card_insert_of_notMem fresh,Nat.choose_succ_succ,Nat.choose_one_right]
    have natural : A.card.choose (Nat.succ 1)=A.card.choose 2 := rfl
    omega
private theorem independent (D R : Finset ℕ) :
    ∃P⊆R,R.card≤(D.card+1)*P.card ∧ ∀x∈P,∀y∈P,x < y → y-x∉D := by
  classical
  induction R using Finset.strongInductionOn
  rename_i R ih
  by_cases non : R.Nonempty
  · let x:=R.min' non
    have hx : x∈R := R.min'_mem non
    let B:=insert x (D.image (fun d=> x+d))
    let Z:=R ∩ B
    have xz:x∈Z := mem_inter.mpr ⟨hx,mem_insert_self ..⟩
    have smaller : R \ Z ⊂ R := by
      refine Finset.ssubset_of_subset_of_ssubset ?_ (erase_ssubset hx)
      intro y hy
      obtain ⟨yr,ny⟩:=mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun eq=> ny (eq ▸ xz),yr⟩
    obtain ⟨P,sub,cap,apart⟩:=ih _ smaller
    have no : x∉P := fun h=>(mem_sdiff.mp (sub h)).2 xz
    refine ⟨insert x P,insert_subset hx (sub.trans sdiff_subset),?_,?_⟩
    · have lost : Z.card ≤ D.card+1 := calc
        _ ≤ B.card := card_le_card inter_subset_right
        _ ≤ (D.image (fun d=> x+d)).card+1 := card_insert_le ..
        _ ≤ _ := Nat.add_le_add_right card_image_le _
      have zinc : Z⊆R := inter_subset_left
      have tot:=card_sdiff_add_card_eq_card zinc
      change (R \ Z).card+Z.card=R.card at tot
      rw [card_insert_of_notMem no,Nat.mul_succ]
      omega
    · intro u hu v hv uv hit
      rcases mem_insert.mp hu with rfl|hu
      · have vP: v∈P := (mem_insert.mp hv).resolve_left (Nat.ne_of_gt uv)
        have vs:=mem_sdiff.mp (sub vP)
        apply vs.2
        apply mem_inter.mpr
        exact ⟨vs.1,mem_insert_of_mem (mem_image.mpr ⟨v-x,hit,by omega⟩)⟩
      · rcases mem_insert.mp hv with rfl|hv
        · exact (Nat.not_lt.mpr (R.min'_le _ (mem_sdiff.mp (sub hu)).1)) uv
        · exact apart u hu v hv uv hit
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp non],by simp⟩
theorem line (A R : Finset ℕ) :
    ∃P⊆R,R.card≤(A.card.choose 2+1)*P.card ∧
      ∀x∈P,∀y∈P,∀a∈A,∀b∈A,x+a=y+b → x=y := by
  obtain ⟨P,sub,cap,apart⟩:=independent (gaps A) R
  refine ⟨P,sub,cap.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (gap_count A) _)),?_⟩
  have earlier (x y a b : ℕ) (hx:x∈P) (hy:y∈P) (ha:a∈A) (hb:b∈A) (lt:x < y) (eq:x+a=y+b) : False := by
    apply apart x hx y hy lt
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,by omega⟩,
      by change Nat.dist a b=y-x;rw [Nat.dist_eq_sub_of_le_right (by omega)];omega⟩
  intro x hx y hy a ha b hb eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact (earlier x y a b hx hy ha hb lt eq).elim
  · exact same
  · exact (earlier y x b a hy hx hb ha gt eq.symm).elim
end ToroidalCirclePrice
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
theorem overlap_shift (U V : Finset G) :
    ∃z:G,(U ∩ V.map (Equiv.addRight z).toEmbedding).card ≤ U.card*V.card/Fintype.card G := by
  classical
  let f (z : G) := (U ∩ V.map (Equiv.addRight z).toEmbedding).card
  obtain ⟨z,_,small⟩:=univ.exists_min_image f (univ_nonempty (α:=G))
  refine ⟨z,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  calc
    f z*Fintype.card G = ∑_w:G,f z := by simp [Nat.mul_comm]
    _ ≤ ∑w:G,f w := sum_le_sum (fun w hw=> small w hw)
    _ = U.card*V.card := sum_overlap U V
end ToroidalTwoPalette
namespace ToroidalUnitCompression
open Finset Fin.NatCast Fin.CommRing
private theorem width_cover {n Q : ℕ} (hq : 0 < Q) : n ≤ Q*((n+Q-1)/Q) := by
  have decomp := Nat.mod_add_div (n+Q-1) Q
  have small := Nat.mod_lt (n+Q-1) hq
  omega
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
private theorem multiplier {n : ℕ} [NeZero n] (u : ℕ) (hu : Nat.Coprime u n) :
    ∃e : Fin n ≃+ Fin n, ∀x, e x=(u:Fin n)*x := by
  have unit : IsUnit (u:Fin n) := by
    apply (isUnit_map_iff (ZMod.finEquiv n) _).mp
    rw [map_natCast]
    exact ⟨ZMod.unitOfCoprime u hu,rfl⟩
  obtain ⟨z,hz⟩ := unit
  let e : Fin n ≃+ Fin n := {
    toFun := fun x => (z:Fin n)*x
    invFun := fun x => (↑(z⁻¹):Fin n)*x
    left_inv := fun x => by dsimp; rw [←mul_assoc,Units.inv_mul,one_mul]
    right_inv := fun x => by dsimp; rw [←mul_assoc,Units.mul_inv,one_mul]
    map_add' := fun x y => mul_add .. }
  exact ⟨e,fun x => by change (z:Fin n)*x=(u:Fin n)*x; rw [hz]⟩
theorem compress {n Q k : ℕ} [NeZero n] (C : Finset (Fin n)) (hc : C.card=k) (hk : 2 ≤ k)
    (hq : 2 ≤ Q) (_qn : Q ≤ n) (small : Q^(k-1) < n.minFac) :
    ∃ (e : Fin n ≃+ Fin n) (t : Fin n), ∀x∈C, (e x-t).val<2*((n+Q-1)/Q)-1 := by
  classical
  let R := (n+Q-1)/Q
  have cover : n ≤ Q*R := width_cover (by omega)
  have np : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have pos : 0 < R := by
    by_contra! h
    have z : R=0 := Nat.le_zero.mp h
    rw [z,Nat.mul_zero] at cover
    omega
  let b (x : Fin n) : Fin Q := ⟨x.val/R,(Nat.div_lt_iff_lt_mul pos).mpr (x.isLt.trans_le cover)⟩
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < C.card)
  let D := C.erase a
  let M := Q^(k-1)
  let code (j : Fin (M+1)) (x : D) : Fin Q := b ((j.val:Fin n)*(x.val-a))
  have possible : Fintype.card (D→Fin Q)=M := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    change Q^(C.erase a).card=Q^(k-1)
    rw [card_erase_of_mem ha,hc]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by rw [possible,Fintype.card_fin]; omega)
  have increasing : ∃i j : Fin (M+1), i.val < j.val ∧ code i=code j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨i,j,lt,eq⟩
    · exact ⟨j,i,gt,eq.symm⟩
  obtain ⟨i,j,lt,eq⟩ := increasing
  let u := j.val-i.val
  have nonzero : u≠0 := by dsimp only [u]; omega
  have lim : u < n.minFac := by have jlim := j.isLt; change M < n.minFac at small; dsimp only [u]; omega
  obtain ⟨e,mul⟩ := multiplier u (Nat.coprime_of_lt_minFac nonzero lim).symm
  refine ⟨e,e a-((R-1:ℕ):Fin n),?_⟩
  intro x hx
  have rewrite : e x-(e a-((R-1:ℕ):Fin n))=(u:Fin n)*(x-a)+((R-1:ℕ):Fin n) := by rw [mul,mul,mul_sub]; abel
  rw [rewrite]
  by_cases same : x=a
  · rw [same,sub_self,mul_zero,zero_add,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (by change R-1<2*R-1; omega)
  · let v : D := ⟨x,mem_erase.mpr ⟨same,hx⟩⟩
    have eqb := congrArg Fin.val (congrFun eq v)
    change (((i.val:Fin n)*(x-a)).val/R)=(((j.val:Fin n)*(x-a)).val/R) at eqb
    have form : (u:Fin n)*(x-a)=(j.val:Fin n)*(x-a)-(i.val:Fin n)*(x-a) := by
      change ((j.val-i.val:ℕ):Fin n)*(x-a)=_
      rw [Nat.cast_sub (Nat.le_of_lt lt),sub_mul]
    rw [form]
    exact centered _ _ R pos eqb.symm
end ToroidalUnitCompression
namespace ToroidalMediumPrimeCost
open Finset ToroidalCirclePrice
theorem strip {n : ℕ} [NeZero n] (S R : Finset (Fin n)) (w keep scale : ℕ)
    (wp : 0 < w) (wn : w ≤ n) (cutBound : scale*w + keep*n ≤ scale*n)
    (e : Fin n ≃+ Fin n) (t : Fin n) (short : ∀a∈S,(e a-t).val ≤ w) :
    ∃P⊆R,keep*R.card ≤ scale*(S.card.choose 2+1)*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y := by
  classical
  let cut : Fin n := ⟨n-w,by omega⟩
  let B:=Ici cut
  have cb : B.card=w := by rw [Fin.card_Ici]; dsimp [cut]; omega
  let V:=R.image e
  have cv : V.card=R.card := card_image_of_injective _ e.injective
  obtain ⟨z,loss⟩:=ToroidalTwoPalette.overlap_shift V B
  let Z:=V ∩ B.map (Equiv.addRight z).toEmbedding
  let D:=V \ Z
  have raw : Z.card*n ≤ R.card*B.card := by
    rw [cv,Fintype.card_fin] at loss
    exact (Nat.le_div_iff_mul_le (by omega)).mp loss
  have zinc : Z⊆V := inter_subset_left
  have sumD : D.card+Z.card=R.card := (card_sdiff_add_card_eq_card zinc).trans cv
  have saved : keep*R.card ≤ scale*D.card := by
    apply (Nat.le_of_mul_le_mul_right · (NeZero.pos n))
    have reduced := Nat.mul_le_mul_left scale raw
    rw [cb] at reduced
    have cut := Nat.mul_le_mul_right R.card cutBound
    have total := congrArg (fun x => scale*n*x) sumD
    nlinarith only [reduced,cut,total]
  let f (x : Fin n):= (x-z).val
  have injF : Function.Injective f := fun x y eq=> sub_left_inj.mp (Fin.ext eq)
  let C:=D.image f
  have safe (k : ℕ) (hk:k∈C) : k < n-w := by
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hk
    obtain ⟨hv,out⟩:=mem_sdiff.mp hu
    by_contra! high
    apply out
    apply mem_inter.mpr
    refine ⟨hv,mem_map.mpr ⟨u-z,?_,sub_add_cancel ..⟩⟩
    exact mem_Ici.mpr (show cut ≤ u-z from high)
  let g (a : Fin n):=(e a-t).val
  have injG : Function.Injective g := fun a b eq=> e.injective (sub_left_inj.mp (Fin.ext eq))
  let A:=S.image g
  obtain ⟨Q,sub,cap,apart⟩:=line A C
  let P:=R.filter (fun x=> f (e x)∈Q)
  have pQ : P.image (fun x=> f (e x))=Q := by
    ext k
    constructor
    · rintro hk
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hk
      exact (mem_filter.mp hx).2
    · intro hk
      obtain ⟨u,hu,eu⟩:=mem_image.mp (sub hk)
      obtain ⟨x,hx,ex⟩:=mem_image.mp (mem_sdiff.mp hu).1
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by simpa [ex,eu] using hk⟩,by rw [ex,eu]⟩
  have cc : C.card=D.card := card_image_of_injective _ injF
  have ca : A.card=S.card := card_image_of_injective _ injG
  have cp : P.card=Q.card := (card_image_of_injective _ (injF.comp e.injective)).symm.trans (congrArg Finset.card pQ)
  rw [cc,ca,←cp] at cap
  refine ⟨P,filter_subset _ _,saved.trans ?_,?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left scale cap
  · intro x hx y hy a ha b hb eq
    have hxq:= (mem_filter.mp hx).2
    have hyq:= (mem_filter.mp hy).2
    have sx:=safe _ (sub hxq)
    have sy:=safe _ (sub hyq)
    have sa:=short a ha
    have sb:=short b hb
    have e' : (e x-z)+(e a-t)=(e y-z)+(e b-t) := by
      calc
        _ = e (x+a)-(z+t) := by rw [map_add];abel
        _ = e (y+b)-(z+t) := by rw [eq]
        _ = _ := by rw [map_add];abel
    have natEq:=congrArg Fin.val e'
    change (f (e x)+g a)%n=(f (e y)+g b)%n at natEq
    change g a ≤ w at sa
    change g b ≤ w at sb
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at natEq
    exact e.injective (injF (apart _ hxq _ hyq _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) natEq))
private theorem least_side {n : ℕ} [NeZero n] (rough : 343 < n.minFac) :
    343 < n := rough.trans_le (Nat.minFac_le (NeZero.pos n))
theorem triples {n : ℕ} [NeZero n] (rough : 343 < n.minFac)
    (S R:Finset (Fin n)) (sz:S.card=3) :
    ∃P⊆R, 2*R.card ≤ 9*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y := by
  have big := least_side rough
  have fac : 18^(3-1) < n.minFac := (by decide : 18^(3-1) ≤ 343).trans_lt rough
  obtain ⟨e,t,small⟩ := ToroidalUnitCompression.compress S sz (by decide) (by decide) (by omega) fac
  obtain ⟨P,sub,bound,apart⟩ := strip S R (n/9) 8 9 (by omega) (by omega) (by omega)
    e t (fun a ha => by have h:=small a ha; omega)
  rw [sz] at bound
  norm_num [Nat.choose] at bound
  exact ⟨P,sub,by omega,apart⟩
theorem quads {n : ℕ} [NeZero n] (rough : 343 < n.minFac)
    (S R:Finset (Fin n)) (sz:S.card=4) :
    ∃P⊆R, 5*R.card ≤ 49*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y := by
  have big := least_side rough
  have fac : 7^(4-1) < n.minFac := by simpa using rough
  obtain ⟨e,t,small⟩ := ToroidalUnitCompression.compress S sz (by decide) (by decide) (by omega) fac
  obtain ⟨P,sub,bound,apart⟩ := strip S R (2*n/7) 5 7 (by omega) (by omega) (by omega)
    e t (fun a ha => by have h:=small a ha; omega)
  rw [sz] at bound
  norm_num [Nat.choose] at bound
  exact ⟨P,sub,bound,apart⟩
end ToroidalMediumPrimeCost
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
private theorem convex13 (r) : 1+2*fee13 (r+1) ≤ fee13 r+fee13 (r+2) := by
  rcases r with _|_|_|r
  · decide
  · decide
  · decide
  · simp [fee13];nlinarith
theorem six (a : Fin 6→ℕ) (n : ℕ) (pos : 0 < n) (mass : (∑i,a i)=n) :
    (∑s : Finset (Fin 6),fee6 s.card*∏i,if i∈s then a i else n-a i)*256 ≤ (2*255)*n^6 :=
  integer_bound (by decide) pos a fee6 mass convex6 (by decide)
theorem thirteen (a : Fin 13→ℕ) (n : ℕ) (pos : 0 < n) (mass : (∑i,a i)=n) :
    (∑s : Finset (Fin 13),fee13 s.card*∏i,if i∈s then a i else n-a i)*256 ≤ 255*n^13 :=
  integer_bound (by decide) pos a fee13 mass convex13 (by decide)
end ToroidalConvexCost
namespace ToroidalConvexCost
open Finset
variable {I : Type*} [DecidableEq I]
def factorialTwo (r : ℕ) : ℝ := (r:ℝ)^2-r
end ToroidalConvexCost
namespace ToroidalMediumPrimeCost
noncomputable def price : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 257/128
  | 3 => 9/2
  | 4 => 10
  | 5 => 21
  | 6 => 32
  | r+7 => 1+ToroidalConvexCost.factorialTwo (r+7)
theorem convex (r : ℕ) : 2*price (r+1) ≤ price r + price (r+2) := by
  by_cases h : r ≤ 6
  · interval_cases r <;> norm_num [price,ToroidalConvexCost.factorialTwo]
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ r)
    rw [Nat.add_comm 7 s]
    change 2*(1+ToroidalConvexCost.factorialTwo (s+8)) ≤
      (1+ToroidalConvexCost.factorialTwo (s+7))+(1+ToroidalConvexCost.factorialTwo (s+9))
    unfold ToroidalConvexCost.factorialTwo
    push_cast; nlinarith
end ToroidalMediumPrimeCost
namespace ToroidalFourLarge
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def Packed (S P : Finset G) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ a ∈ S, ∀ b ∈ S, x+a=y+b → x=y
theorem differences_card (S : Finset G) : (S-S).card ≤ S.card*(S.card-1)+1 := by
  classical
  let E := S.offDiag.image (fun p : G×G => p.1-p.2)
  have sub : S-S ⊆ insert 0 E := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hz
    by_cases h : a=b
    · simp [h]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,h⟩,rfl⟩)
  have count : E.card ≤ S.card*(S.card-1) := by
    have bound : E.card ≤ S.offDiag.card := card_image_le
    simpa [offDiag_card,Nat.mul_sub_left_distrib] using bound
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right count 1))
def Admits {I : Type*} (S P : I→Finset G) (owner : G→Option G) (kind : G→I)
    (phase : G→G) (i : I) (x : G) : Prop :=
  ∃ o, (∀ a∈S i, owner (x+a)=some o) ∧ kind o=i ∧ x-phase o∈P i
end ToroidalFourLarge
namespace ToroidalGeneralDifference
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem peel (q : ℕ) (D : Finset G) (zero : 0∈D) (sym : ∀d∈D,-d∈D)
    (bound : D.card ≤ q+1)
    (save : q < D.card → ∃a∈D, ∃b∈D, a≠b ∧ a+b∉D) (R : Finset G) :
    ∃ P ⊆ R, R.card ≤ q*P.card ∧ ∀u∈P,∀v∈P,u≠v → v-u∉D := by
  classical
  let B (x : G) := D.map (Equiv.addRight x).toEmbedding
  have hit (v x : G) : v∈B x ↔ v-x∈D := by
    constructor
    · intro h
      obtain ⟨b,hb,eq⟩ := mem_map.mp h
      change b+x=v at eq
      simpa [←eq] using hb
    · intro h
      exact mem_map.mpr ⟨v-x,h,sub_add_cancel ..⟩
  have own (x : G) : x∈B x := (hit x x).mpr (by simpa using zero)
  have cardB (x : G) : (B x).card=D.card := card_map ..
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    have step (Q K : Finset G) (non : Q.Nonempty) (inside : Q⊆R)
        (sep : ∀u∈Q,∀v∈Q,u≠v → v-u∉D) (block : ∀q∈Q,B q⊆K)
        (ratio : (R∩K).card ≤ q*Q.card) :
        ∃ P⊆R,R.card ≤ q*P.card ∧ ∀u∈P,∀v∈P,u≠v → v-u∉D := by
      have subQ : Q⊆K := fun q h=> block q h (own q)
      have smaller : R\K ⊂ R := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro eq
        obtain ⟨q,hq⟩ := non
        exact (mem_sdiff.mp (eq.symm ▸ inside hq : q∈R\K)).2 (subQ hq)
      obtain ⟨V,sub,sz,apart⟩ := ih (R\K) smaller
      have dis : Disjoint Q V := disjoint_left.mpr (fun q hq hv=>(mem_sdiff.mp (sub hv)).2 (subQ hq))
      have cross {q v : G} (hq:q∈Q) (hv:v∈V) : v-q∉D :=
        fun bad=>(mem_sdiff.mp (sub hv)).2 (block q hq ((hit v q).mpr bad))
      refine ⟨Q∪V,union_subset inside (sub.trans sdiff_subset),?_,?_⟩
      · rw [card_union_of_disjoint dis,Nat.mul_add]
        have := card_sdiff_add_card_inter R K
        omega
      · intro u hu v hv ne
        rcases mem_union.mp hu with h1|h1 <;> rcases mem_union.mp hv with h2|h2
        · exact sep u h1 v h2 ne
        · exact cross h1 h2
        · exact fun bad=> cross h2 h1 (by simpa using sym _ bad)
        · exact apart u h1 v h2 ne
    by_cases small : ∃v∈R,(R∩B v).card ≤ q
    · obtain ⟨v,hv,room⟩ := small
      exact step {v} (B v) (singleton_nonempty _) (by simpa using hv)
        (by simp) (by simp) (by simpa using room)
    have closed (v : G) (hv : v∈R) : B v ⊆ R := by
      have big : q<(R∩B v).card := Nat.lt_of_not_ge (fun h=> small ⟨v,hv,h⟩)
      have eq : R∩B v=B v := eq_of_subset_of_card_le inter_subset_right
        (by rw [cardB];omega)
      exact eq ▸ inter_subset_left
    have big : q < D.card := by
      have eq : R∩B x=B x := inter_eq_right.mpr (closed x hx)
      exact lt_of_not_ge (fun h=> small ⟨x,hx,by rwa [eq,cardB]⟩)
    obtain ⟨a,ha,b,hb,ab,free⟩ := save big
    let z := a+b+x
    have zx : z≠x := by
      intro eq
      have h : a+b=0 := by simpa [z] using congrArg (fun t=> t-x) eq
      exact free (h ▸ zero)
    have ax : a+x∈B x := (hit ..).mpr (by simpa using ha)
    have bx : b+x∈B x := (hit ..).mpr (by simpa using hb)
    have az : a+x∈B z := (hit ..).mpr (by rw [show a+x-z = -b by dsimp[z];abel];exact sym b hb)
    have bz : b+x∈B z := (hit ..).mpr (by rw [show b+x-z = -a by dsimp[z];abel];exact sym a ha)
    have zh : z∈R := closed (a+x) (closed x hx ax) ((hit ..).mpr (by
      rw [show z-(a+x)=b by dsimp[z];abel];exact hb))
    let K := B x∪B z
    have diff : a+x≠b+x := fun eq=> ab (add_right_cancel eq)
    have two : 2 ≤ (B x∩B z).card := by
      have sub : ({a+x,b+x}:Finset G)⊆B x∩B z := by
        intro y h
        rcases mem_insert.mp h with rfl|one
        · exact mem_inter.mpr ⟨ax,az⟩
        · rw [mem_singleton.mp one]; exact mem_inter.mpr ⟨bx,bz⟩
      simpa [diff] using card_le_card sub
    apply step {x,z} K (by simp) (insert_subset hx (singleton_subset_iff.mpr zh))
    · intro u hu v hv ne
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact (ne rfl).elim
      · simpa [z] using free
      · intro h
        exact free (by simpa [z] using sym _ h)
      · exact (ne rfl).elim
    · intro q h
      rcases mem_insert.mp h with rfl|one
      · exact subset_union_left
      · rw [mem_singleton.mp one];exact subset_union_right
    · have u := card_union_add_card_inter (B x) (B z)
      rw [cardB,cardB] at u
      have boundK : K.card ≤ q*2 := by dsimp [K]; omega
      have bnd := (card_le_card (inter_subset_right (s₁:=R) (s₂:=K))).trans boundK
      simpa [zx.symm] using bnd
end ToroidalGeneralDifference
namespace ToroidalFixedLong
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem pairRegion (K : ℕ) (pos : 0 < K) (d : G) (long : 2*K < addOrderOf d) (R : Finset G) :
    ∃ P⊆R,K*R.card≤(2*K+1)*P.card ∧ ∀x∈P,x+d∉P := by
  classical
  have nz : d≠0 := by rintro rfl; simp at long;omega
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    have step (T Z : Finset G) (non : T.Nonempty) (inside : T ⊆ R) (tk : T ⊆ Z)
        (ratio : K*(R∩Z).card ≤ (2*K+1)*T.card) (ind : ∀ y ∈ T, y+d ∉ T)
        (block : ∀ y ∈ T, y+d ∈ Z ∧ y-d ∈ Z) :
        ∃ P ⊆ R, K*R.card ≤ (2*K+1)*P.card ∧ ∀ y ∈ P, y+d ∉ P := by
      have strict : R\Z ⊂ R := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro eq
        obtain ⟨y,hy⟩:=non
        exact (mem_sdiff.mp (eq.symm ▸ inside hy : y∈R\Z)).2 (tk hy)
      obtain ⟨V,sub,sz,dis⟩ := ih (R\Z) strict
      have split := card_sdiff_add_card_inter R Z
      have span : Disjoint T V := by
        refine disjoint_left.mpr (fun y ht hv => ?_)
        exact (mem_sdiff.mp (sub hv)).2 (tk ht)
      refine ⟨T∪V,union_subset inside (sub.trans sdiff_subset),?_,?_⟩
      · rw [card_union_of_disjoint span,Nat.mul_add]
        have partition := congrArg (fun t : ℕ => K*t) split
        change K*((R\Z).card+(R∩Z).card)=K*R.card at partition
        rw [Nat.mul_add] at partition
        omega
      · intro y hy hnext
        rcases mem_union.mp hy with ht|hv <;> rcases mem_union.mp hnext with nt|nv
        · exact ind y ht nt
        · exact (mem_sdiff.mp (sub nv)).2 (block y ht).1
        · exact (mem_sdiff.mp (sub hv)).2 (by simpa using (block (y+d) nt).2)
        · exact dis y hv nv
    by_cases closed : ∀v∈R,v+d∈R
    · let z (i : ℕ) := x+i•d
      have next (i : ℕ) : z i+d=z (i+1) := by simp [z,add_nsmul,add_assoc]
      have inside (i : ℕ) : z i∈R := by
        induction i with
        | zero => simpa [z] using hx
        | succ i ih => rw [←next]; exact closed _ ih
      have distinct {i j : ℕ} (hi : i < addOrderOf d) (hj : j < addOrderOf d) (eq : z i=z j) : i=j :=
        nsmul_injOn_Iio_addOrderOf hi hj (add_left_cancel eq)
      let T := (range K).image (fun j=> z (2*j))
      let Z := insert (x-d) ((range (2*K)).image z)
      have count : T.card=K := by
        have inj : Set.InjOn (fun j : ℕ=> z (2*j)) (range K) := by
          intro i hi j hj eq
          have a:=mem_range.mp hi
          have b:=mem_range.mp hj
          have := distinct (by omega : 2*i < addOrderOf d) (by omega : 2*j < addOrderOf d) eq
          omega
        exact (card_image_of_injOn inj).trans (card_range K)
      have entry {j : ℕ} (bound : j<2*K) : z j∈Z :=
        mem_insert_of_mem (mem_image.mpr ⟨j,mem_range.mpr bound,rfl⟩)
      apply step T Z (card_pos.mp (by omega)) (by
        intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv;exact inside _)
        (by intro v hv; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
            exact entry (by have := mem_range.mp hj;omega))
      · have extra := card_insert_le (x-d) ((range (2*K)).image z)
        have im : ((range (2*K)).image z).card ≤ 2*K := card_image_le.trans_eq (card_range _)
        have sub := card_le_card (inter_subset_right (s₁:=R) (s₂:=Z))
        have small : (R∩Z).card ≤ 2*K+1 := sub.trans (extra.trans (Nat.add_le_add_right im 1))
        rw [count,Nat.mul_comm (2*K+1) K]
        exact Nat.mul_le_mul_left K small
      · intro v hv hit
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        obtain ⟨j,hj,eq⟩ := mem_image.mp hit
        have a:=mem_range.mp hi
        have b:=mem_range.mp hj
        rw [next] at eq
        have := distinct (by omega : 2*j < addOrderOf d) (by omega : 2*i+1 < addOrderOf d) eq
        omega
      · intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        have hj' := mem_range.mp hj
        constructor
        · rw [next]; exact entry (by omega)
        · cases j with
          | zero => simpa [z,Z] using (mem_insert_self (x-d) ((range (2*K)).image z))
          | succ j =>
            have eq : z (2*(j+1))-d=z (2*j+1) := by
              apply sub_eq_iff_eq_add.mpr
              rw [next,show 2*(j+1)=2*j+1+1 by omega]
            rw [eq]; exact entry (by omega)
    · push Not at closed
      obtain ⟨v,hv,missing⟩:=closed
      let Z : Finset G := {v,v-d,v+d}
      apply step {v} Z (singleton_nonempty _) (singleton_subset_iff.mpr hv) (by simp [Z])
      · have ss : R∩Z⊆({v,v-d}:Finset G) := by
          intro w hw; simp [Z] at hw ⊢; grind
        have c1 := card_le_card ss
        have c2 := card_insert_le v ({v-d}:Finset G)
        rw [card_singleton] at c2
        have bound:=Nat.mul_le_mul_left K (show (R∩Z).card ≤ 2 by omega)
        rw [card_singleton,Nat.mul_one];omega
      · simp [nz]
      · simp [Z]
end ToroidalFixedLong
namespace ToroidalMediumPrimeCost
open Finset ToroidalFourLarge
open scoped Pointwise
theorem pairs {n:ℕ} [NeZero n] (rough:343 < n.minFac) (S R:Finset (Fin n)) (sz:S.card=2) :
    ∃P⊆R,128*R.card ≤ 257*P.card ∧ Packed S P := by
  obtain ⟨a,b,ab,same⟩:=card_eq_two.mp sz
  have nz : b-a ≠ 0 := sub_ne_zero.mpr ab.symm
  have div : addOrderOf (b-a)∣n := by simpa using addOrderOf_dvd_card (x:=b-a)
  have ne : addOrderOf (b-a)≠1 := fun h=> nz (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have pos := addOrderOf_pos (b-a)
  have fac := Nat.minFac_le_of_dvd (by omega : 2 ≤ addOrderOf (b-a)) div
  obtain ⟨P,sub,bound,apart⟩:=ToroidalFixedLong.pairRegion 128 (by decide) (b-a) (by omega) R
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  rw [same] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+(b-a)=x by linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+(b-a)=y by linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
private theorem greedy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S R:Finset G) (non:S.Nonempty) :
    ∃ P⊆R, R.card ≤ (S.card*(S.card-1)+1)*P.card ∧ Packed S P := by
  obtain ⟨x,hx⟩ := non
  have zero : 0 ∈ S-S := mem_image₂.mpr ⟨x,hx,x,hx,sub_self _⟩
  have rev {d : G} (h : d∈S-S) : -d∈S-S := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp h
    exact mem_image₂.mpr ⟨b,hb,a,ha,(neg_sub a b).symm⟩
  have size := differences_card S
  obtain ⟨P,sub,bound,apart⟩ := ToroidalGeneralDifference.peel (S.card*(S.card-1)+1)
    (S-S) zero (fun _ h=> rev h) (by omega) (fun h=>(Nat.not_lt_of_le size h).elim) R
  refine ⟨P,sub,bound,?_⟩
  intro u hu v hv a ha b hb hit
  by_contra ne
  apply apart u hu v hv ne
  exact mem_image₂.mpr ⟨a,ha,b,hb,by linear_combination (norm := abel) hit⟩
private theorem large_price (r:ℕ) (lo:5 ≤ r) : ((r*(r-1)+1:ℕ):ℝ) ≤ price r := by
  by_cases small:r ≤ 6
  · interval_cases r <;> norm_num [price]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 7 ≤ r)
  rw [Nat.add_comm 7 j]
  simp only [price,ToroidalConvexCost.factorialTwo,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ j+7),Nat.cast_ofNat,Nat.cast_one]
  nlinarith
theorem packing_region {n:ℕ} [NeZero n] (rough:343 < n.minFac) (S R:Finset (Fin n)) (lo:2 ≤ S.card) :
    ∃P⊆R,Packed S P ∧ (R.card:ℝ) ≤ price S.card*P.card := by
  by_cases two:S.card=2
  · obtain ⟨P,sub,bound,apart⟩ := pairs rough S R two
    have rr : 128*(R.card:ℝ) ≤ 257*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [two]; norm_num [price]; linarith⟩
  by_cases three:S.card=3
  · obtain ⟨P,sub,bound,apart⟩ := triples rough S R three
    have rr : 2*(R.card:ℝ) ≤ 9*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [three]; norm_num [price]; linarith⟩
  by_cases four:S.card=4
  · obtain ⟨P,sub,bound,apart⟩ := quads rough S R four
    have rr : 5*(R.card:ℝ) ≤ 49*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [four];norm_num [price];linarith [Nat.cast_nonneg (α:=ℝ) P.card]⟩
  obtain ⟨P,sub,bound,apart⟩ := greedy S R (card_pos.mp (by omega))
  have b : (R.card:ℝ) ≤ ((S.card*(S.card-1)+1:ℕ):ℝ)*P.card := by exact_mod_cast bound
  exact ⟨P,sub,apart,b.trans (mul_le_mul_of_nonneg_right (large_price S.card (by omega)) (Nat.cast_nonneg _))⟩
theorem packing {n:ℕ} [NeZero n] (rough:343 < n.minFac) (S:Finset (Fin n)) (lo:2 ≤ S.card) (_hi:S.card ≤ 64) :
    ∃P:Finset (Fin n), Packed S P ∧ (n:ℝ) ≤ price S.card*P.card := by
  obtain ⟨P,_,apart,bound⟩ := packing_region rough S univ lo
  exact ⟨P,apart,by simpa only [card_univ,Fintype.card_fin] using bound⟩
end ToroidalMediumPrimeCost
namespace ToroidalLocalOrder
open Finset ToroidalFourLarge
theorem choose_pullback {X G : Type*} [DecidableEq X] [Fintype G] [AddGroup G] [DecidableEq G]
    (e:X→G) (R : Finset X) (Q : Finset G) :
    ∃ z:G, R.card*Q.card ≤ Fintype.card G*(R.filter (fun x=> e x-z∈Q)).card := by
  classical
  let f (z:G):=(R.filter (fun x=> e x-z∈Q)).card
  obtain ⟨z,_,best⟩:=univ.exists_max_image f (univ_nonempty (α:=G))
  refine ⟨z,?_⟩
  have tally (x:X) : (∑u:G,if e x-u∈Q then 1 else 0)=Q.card := by
    change (∑u:G,(fun t:G=> if t∈Q then 1 else 0) ((Equiv.subLeft (e x)) u))=Q.card
    rw [(Equiv.subLeft (e x)).sum_comp (fun t:G=> if t∈Q then (1:ℕ) else 0),←card_filter]
    simp
  calc
    R.card*Q.card = ∑u:G,f u := by simp only [f,card_filter];rw [sum_comm];simp [tally]
    _ ≤ ∑_u:G,f z := sum_le_sum (fun u hu=> best u hu)
    _ = _ := by simp [f]
theorem pullback {G H : Type*} [AddCommGroup G] [DecidableEq G]
    [Fintype H] [AddCommGroup H] [DecidableEq H]
    (e:G→+H) (S R : Finset G) (Q : Finset H)
    (inj : Set.InjOn e (S : Set G)) (packed : Packed (S.image e) Q) :
    ∃ P⊆R, R.card*Q.card ≤ Fintype.card H*P.card ∧ Packed S P := by
  classical
  obtain ⟨z,width⟩:=choose_pullback e R Q
  refine ⟨_,filter_subset _ _,width,?_⟩
  intro x hx y hy a ha b hb collision
  have same : e x-z=e y-z := packed _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    _ (mem_image_of_mem e ha) _ (mem_image_of_mem e hb) (by
      have h := congrArg e collision
      rw [map_add,map_add] at h
      linear_combination (norm := abel) h)
  have c : e x=e y := sub_left_inj.mp same
  have h := congrArg e collision
  rw [map_add,map_add,c] at h
  have ab := inj ha hb (add_left_cancel h)
  exact add_right_cancel (ab ▸ collision)
end ToroidalLocalOrder
namespace ToroidalLocalOrder
open Finset ToroidalFourLarge
def Long {G : Type*} [AddGroup G] (d:ℕ) (S : Finset G) : Prop :=
  ∀ a∈S,∀ b∈S,a≠b → d < addOrderOf (a-b)
private theorem side_gt {n d:ℕ} [NeZero n] (S:Finset (Fin n)) (lo:2 ≤ S.card) (long:Long d S) :
    d < n := by
  obtain ⟨a,ha,b,hb,ne⟩:=one_lt_card.mp lo
  have div : addOrderOf (a-b)∣n := by simpa using addOrderOf_dvd_card (x:=a-b)
  exact (long a ha b hb ne).trans_le (Nat.le_of_dvd (NeZero.pos n) div)
theorem compressed_strip {n Q k:ℕ} [NeZero n] (S R:Finset (Fin n)) (sz:S.card=k)
    (hk:2 ≤ k) (hq:2 ≤ Q) (long:Long (Q^(k-1)) S) (w keep scale:ℕ)
    (wp : 0 < w) (wn : w ≤ n) (cb:scale*w+keep*n ≤ scale*n)
    (rounding:∀v:ℕ,v<2*((n+Q-1)/Q)-1 → v ≤ w) :
    ∃ P⊆R,keep*R.card ≤ (scale*(k.choose 2+1))*P.card ∧ Packed S P := by
  classical
  obtain ⟨e,t,inj,small⟩:=compress S sz hk hq long
  let A:=S.image e
  have size : A.card=k := (card_image_of_injOn inj).trans sz
  obtain ⟨U,_,cap,ok⟩:=ToroidalMediumPrimeCost.strip A univ w keep scale wp wn cb
    (AddEquiv.refl (Fin n)) t (by
      intro a ha
      obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
      exact rounding _ (small x hx))
  simp only [card_univ,Fintype.card_fin,size] at cap
  obtain ⟨P,sub,bound,pack⟩:=pullback e S R U inj ok
  rw [Fintype.card_fin] at bound
  refine ⟨P,sub,?_,pack⟩
  apply (Nat.le_of_mul_le_mul_right · (NeZero.pos n))
  calc
    keep*R.card*n = R.card*(keep*n) := by ring
    _ ≤ R.card*((scale*(k.choose 2+1))*U.card) := Nat.mul_le_mul_left _ cap
    _ = (scale*(k.choose 2+1))*(R.card*U.card) := by ring
    _ ≤ (scale*(k.choose 2+1))*(n*P.card) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring
theorem triples {n:ℕ} [NeZero n] (S R:Finset (Fin n)) (sz:S.card=3) (long:Long 324 S) :
    ∃ P⊆R,2*R.card ≤ 9*P.card ∧ Packed S P := by
  have big := side_gt S (by omega) long
  obtain ⟨P,sub,bound,pack⟩:=compressed_strip (Q:=18) S R sz (by decide) (by decide)
    long (n/9) 8 9 (by omega) (by omega) (by omega) (by intro x hx;omega)
  norm_num [Nat.choose] at bound
  exact ⟨P,sub,by omega,pack⟩
theorem quads {n:ℕ} [NeZero n] (S R:Finset (Fin n)) (sz:S.card=4) (long:Long 343 S) :
    ∃ P⊆R,5*R.card ≤ 49*P.card ∧ Packed S P := by
  have big := side_gt S (by omega) long
  obtain ⟨P,sub,bound,pack⟩:=compressed_strip (Q:=7) S R sz (by decide) (by decide)
    long (2*n/7) 5 7 (by omega) (by omega) (by omega) (by intro x hx;omega)
  norm_num [Nat.choose] at bound
  exact ⟨P,sub,bound,pack⟩
theorem pairs {n:ℕ} [NeZero n] (S R:Finset (Fin n)) (sz:S.card=2) (long:Long 256 S) :
    ∃P⊆R,128*R.card ≤ 257*P.card ∧ Packed S P := by
  obtain ⟨a,b,ab,same⟩:=card_eq_two.mp sz
  have lb := long b (same ▸ mem_insert_of_mem (mem_singleton_self b)) a
    (same ▸ mem_insert_self ..) ab.symm
  obtain ⟨P,sub,bound,apart⟩:=ToroidalFixedLong.pairRegion 128 (by decide) (b-a) (by omega) R
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  rw [same] at hu hv
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+(b-a)=x by linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+(b-a)=y by linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
open scoped Pointwise
private theorem greedy {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S R:Finset G) (non:S.Nonempty) :
    ∃ P⊆R, R.card ≤ (S.card*(S.card-1)+1)*P.card ∧ Packed S P := by
  obtain ⟨x,hx⟩ := non
  have zero : 0 ∈ S-S := mem_image₂.mpr ⟨x,hx,x,hx,sub_self _⟩
  have rev {d : G} (h : d∈S-S) : -d∈S-S := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp h
    exact mem_image₂.mpr ⟨b,hb,a,ha,(neg_sub a b).symm⟩
  have size := differences_card S
  obtain ⟨P,sub,bound,apart⟩ := ToroidalGeneralDifference.peel (S.card*(S.card-1)+1)
    (S-S) zero (fun _ h=> rev h) (by omega) (fun h=>(Nat.not_lt_of_le size h).elim) R
  refine ⟨P,sub,bound,?_⟩
  intro u hu v hv a ha b hb hit
  by_contra ne
  apply apart u hu v hv ne
  exact mem_image₂.mpr ⟨a,ha,b,hb,by linear_combination (norm := abel) hit⟩
open ToroidalMediumPrimeCost (price)
private theorem large_price (r:ℕ) (lo:5 ≤ r) : ((r*(r-1)+1:ℕ):ℝ) ≤ price r := by
  by_cases small:r ≤ 6
  · interval_cases r <;> norm_num [price]
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 7 ≤ r)
  rw [Nat.add_comm 7 j]
  simp only [price,ToroidalConvexCost.factorialTwo,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ j+7),Nat.cast_ofNat,Nat.cast_one]
  nlinarith
theorem packing_region {n:ℕ} [NeZero n] (S R:Finset (Fin n)) (lo:2 ≤ S.card) (long:Long 343 S) :
    ∃P⊆R,Packed S P ∧ (R.card:ℝ) ≤ ToroidalMediumPrimeCost.price S.card*P.card := by
  by_cases two:S.card=2
  · obtain ⟨P,sub,bound,apart⟩ := pairs S R two (fun a ha b hb ne => (by decide : 256 ≤ 343).trans_lt (long a ha b hb ne))
    have rr : 128*(R.card:ℝ) ≤ 257*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [two]; norm_num [ToroidalMediumPrimeCost.price]; linarith⟩
  by_cases three:S.card=3
  · obtain ⟨P,sub,bound,apart⟩ := triples S R three (fun a ha b hb ne => (by decide : 324 ≤ 343).trans_lt (long a ha b hb ne))
    have rr : 2*(R.card:ℝ) ≤ 9*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [three]; norm_num [ToroidalMediumPrimeCost.price]; linarith⟩
  by_cases four:S.card=4
  · obtain ⟨P,sub,bound,apart⟩ := quads S R four long
    have rr : 5*(R.card:ℝ) ≤ 49*P.card := by exact_mod_cast bound
    exact ⟨P,sub,apart,by rw [four];norm_num [ToroidalMediumPrimeCost.price];linarith [Nat.cast_nonneg (α:=ℝ) P.card]⟩
  obtain ⟨P,sub,bound,apart⟩ := greedy S R (card_pos.mp (by omega))
  have b : (R.card:ℝ) ≤ ((S.card*(S.card-1)+1:ℕ):ℝ)*P.card := by exact_mod_cast bound
  exact ⟨P,sub,apart,b.trans (mul_le_mul_of_nonneg_right (large_price S.card (by omega)) (Nat.cast_nonneg _))⟩
noncomputable def shortPairs {n:ℕ} [NeZero n] (d:ℕ) (S:Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter (fun p=> p.1 < p.2 ∧ addOrderOf (p.1-p.2) ≤ d)
theorem shortPairs_eq_empty {n:ℕ} [NeZero n] (d:ℕ) (S:Finset (Fin n)) :
    shortPairs d S=∅ ↔ Long d S := by
  constructor
  · intro h a ha b hb ne
    by_contra! short
    have forbid (x y:Fin n) (hx:x∈S) (hy:y∈S) (xy:x < y) (t:addOrderOf (x-y) ≤ d) : False := by
      have mem : (x,y)∈shortPairs d S := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,xy,t⟩
      rw [h] at mem
      exact notMem_empty _ mem
    rcases lt_or_gt_of_ne ne with ab|ba
    · exact forbid _ _ ha hb ab short
    · exact forbid _ _ hb ha ba (by rwa [←neg_sub a b,addOrderOf_neg])
  · intro long
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ab,lt,order⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp ab
    exact (long p.1 a p.2 b lt.ne).not_ge order
end ToroidalLocalOrder
namespace ToroidalThreePowerCost
open Finset ToroidalLocalOrder ToroidalConvexCost
open scoped Classical
noncomputable def fee {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then
    (if (shortPairs 3 S).Nonempty then 3 else 9/4)
  else if S.card = 3 then 9/2 else factorialTwo S.card + 1
theorem fee_two {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : S.card = 2) :
    fee S = if (shortPairs 3 S).Nonempty then 3 else 9/4 := by simp [fee,h]
theorem fee_three {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : S.card = 3) :
    fee S = 9/2 := by simp [fee,h]
theorem fee_large {n : ℕ} [NeZero n] (S : Finset (Fin n)) (h : 4 ≤ S.card) :
    fee S = factorialTwo S.card+1 := by
  simp only [fee,if_neg (by omega : ¬S.card ≤ 1),if_neg (by omega : S.card≠2),if_neg (by omega : S.card≠3)]
end ToroidalThreePowerCost
namespace ToroidalMixedPowerCost
open Finset ToroidalConvexCost
open scoped Classical
def HasOrder {n:ℕ} [NeZero n] (S:Finset (Fin n)) (r:ℕ) : Prop :=
  ∃x∈S, ∃y∈S, addOrderOf (x-y)=r
def Exceptional {n:ℕ} [NeZero n] (S:Finset (Fin n)) : Prop :=
  HasOrder S 2 ∧ HasOrder S 3
def Side (n:ℕ) : Prop :=
  ∃ a b m : ℕ, n=2^a*3^b*m ∧ (m=1 ∨ 343 < m.minFac)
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
namespace ToroidalSixSparse
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem pairHalf (d : G) (even : 2∣addOrderOf d) (R : Finset G) :
    ∃ P ⊆ R, R.card ≤ 2*P.card ∧ ∀y∈P,y+d∉P := by
  classical
  let H := AddSubgroup.zmultiples ((2:ℤ)•d)
  have twice : (2:ℤ)•d∈H := AddSubgroup.mem_zmultiples _
  have outside : d∉H := by
    intro hd
    obtain ⟨z,eq⟩ := AddSubgroup.mem_zmultiples_iff.mp hd
    have annih : (z*2-1)•d=0 := by rw [sub_zsmul,mul_zsmul,one_zsmul,eq]; simp
    have dvd : (2:ℤ)∣(addOrderOf d:ℤ) := by exact_mod_cast even
    have bad := dvd.trans (addOrderOf_dvd_iff_zsmul_eq_zero.mpr annih)
    omega
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    let E (y : G) := y-x∈H
    let O (y : G) := y-x-d∈H
    have flipE (y : G) : E (y+d) ↔ O y := by
      change y+d-x∈H ↔ y-x-d∈H
      rw [show y+d-x = (y-x-d)+(2:ℤ)•d by abel]
      exact H.add_mem_cancel_right twice
    have flipO (y : G) : O (y+d) ↔ E y := by
      change y+d-x-d∈H ↔ y-x∈H
      rw [show y+d-x-d=y-x by abel]
    have diff (y : G) (e : E y) (o : O y) : False := by
      apply outside
      rw [show d=(y-x)-(y-x-d) by abel]
      exact H.sub_mem e o
    let A := R.filter E
    let B := R.filter O
    let U := A∪B
    have us : U⊆R := union_subset (filter_subset ..) (filter_subset ..)
    have haveX : x∈U := mem_union_left _ (mem_filter.mpr ⟨hx,by simp [E]⟩)
    have strict : R\U ⊂ R := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq=>?_⟩
      exact (mem_sdiff.mp (eq.symm ▸ hx : x∈R\U)).2 haveX
    obtain ⟨V,vs,sz,apart⟩ := ih (R\U) strict
    have split := card_sdiff_add_card_eq_card us
    have dis : Disjoint A B := disjoint_left.mpr (fun y ha hb =>
      diff y (mem_filter.mp ha).2 (mem_filter.mp hb).2)
    have total : U.card=A.card+B.card := card_union_of_disjoint dis
    have select (T : Finset G) (ts : T⊆U) (count : U.card ≤ 2*T.card)
        (ind : ∀y∈T,y+d∉T) (next : ∀y∈U,y+d∈R → y+d∈U)
        (prev : ∀y∈R,y+d∈U → y∈U) : ∃ P⊆R,R.card ≤ 2*P.card ∧ ∀y∈P,y+d∉P := by
      have sep : Disjoint T V := disjoint_left.mpr
        (fun _ ht hv => (mem_sdiff.mp (vs hv)).2 (ts ht))
      refine ⟨T∪V,union_subset (ts.trans us) (vs.trans sdiff_subset),?_,?_⟩
      · rw [card_union_of_disjoint sep]; omega
      · intro y hy hit
        rcases mem_union.mp hy with yt|yv <;> rcases mem_union.mp hit with nt|nv
        · exact ind _ yt nt
        · exact (mem_sdiff.mp (vs nv)).2 (next y (ts yt) (mem_sdiff.mp (vs nv)).1)
        · exact (mem_sdiff.mp (vs yv)).2 (prev y (mem_sdiff.mp (vs yv)).1 (ts nt))
        · exact apart _ yv nv
    have next (y) (hy : y∈U) (rem : y+d∈R) : y+d∈U := by
      rcases mem_union.mp hy with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨rem,(flipO y).mpr (mem_filter.mp h).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨rem,(flipE y).mpr (mem_filter.mp h).2⟩)
    have prev (y) (rem : y∈R) (hy : y+d∈U) : y∈U := by
      rcases mem_union.mp hy with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨rem,(flipE y).mp (mem_filter.mp h).2⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨rem,(flipO y).mp (mem_filter.mp h).2⟩)
    by_cases bigger : B.card ≤ A.card
    · apply select A subset_union_left (by omega) _ next prev
      intro y hy hit
      exact diff y (mem_filter.mp hy).2 ((flipE y).mp (mem_filter.mp hit).2)
    · apply select B subset_union_right (by omega) _ next prev
      intro y hy hit
      exact diff y ((flipO y).mp (mem_filter.mp hit).2) (mem_filter.mp hy).2
end ToroidalSixSparse
namespace ToroidalTripleRough
theorem small_prime {n q:ℕ} (side:∃a m:ℕ,n=3^a*m ∧ (m=1 ∨ 343 < m.minFac))
    (qp:q.Prime) (small:q ≤ 343) (div:q∣n) : q=3 := by
  obtain ⟨a,m,rfl,rough⟩:=side
  rcases qp.dvd_mul.mp div with pow|tail
  · exact (Nat.prime_dvd_prime_iff_eq qp (by decide)).mp (qp.dvd_of_dvd_pow pow)
  · rcases rough with one|high
    · rw [one] at tail
      exact False.elim (qp.not_dvd_one tail)
    · exact False.elim ((Nat.not_lt_of_ge ((Nat.minFac_le_of_dvd qp.two_le tail).trans small)) high)
theorem order_cases {n q:ℕ} (side:∃a m:ℕ,n=3^a*m ∧ (m=1 ∨ 343 < m.minFac)) (div:q∣n) (lo:2 ≤ q) :
    q=3 ∨ 8 < q := by
  by_contra! bad
  obtain ⟨ne,hi⟩:=bad
  have two : ¬2∣q := fun d=> by have := small_prime side (by decide : Nat.Prime 2) (by decide) (d.trans div); omega
  have five : ¬5∣q := fun d=> by have := small_prime side (by decide : Nat.Prime 5) (by decide) (d.trans div); omega
  have seven : ¬7∣q := fun d=> by have := small_prime side (by decide : Nat.Prime 7) (by decide) (d.trans div); omega
  interval_cases q <;> norm_num at *
end ToroidalTripleRough
namespace ToroidalTripleRough
open Finset ToroidalFourLarge ToroidalThreePowerCost ToroidalLocalOrder
open scoped Classical
theorem pairs {n:ℕ} [NeZero n] (side:∃a m:ℕ,n=3^a*m ∧ (m=1 ∨ 343 < m.minFac))
    (S:Finset (Fin n)) (size:S.card=2) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ fee S*P.card := by
  rw [fee_two S size]
  by_cases short : (shortPairs 3 S).Nonempty
  · rw [if_pos short]
    obtain ⟨P,_,cap,apart⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
    simp only [card_univ,Fintype.card_fin,size] at cap
    refine ⟨P,apart,?_⟩
    exact_mod_cast (by simpa using cap : n ≤ 3*P.card)
  · rw [if_neg short]
    have large:= (shortPairs_eq_empty 3 S).mp (not_nonempty_iff_eq_empty.mp short)
    obtain ⟨a,b,ab,same⟩:=card_eq_two.mp size
    have order := large b (same ▸ mem_insert_of_mem (mem_singleton_self b)) a
      (same ▸ mem_insert_self ..) ab.symm
    have div:addOrderOf (b-a)∣n:=by simpa using addOrderOf_dvd_card (x:=b-a)
    have good:=order_cases side div (by omega)
    obtain ⟨P,_,cap,apart⟩:=ToroidalFixedLong.pairRegion 4 (by decide) (b-a) (by omega) univ
    simp only [card_univ,Fintype.card_fin] at cap
    have bound:4*(n:ℝ) ≤ 9*(P.card:ℝ):=by exact_mod_cast cap
    refine ⟨P,?_,by linarith only [bound]⟩
    intro x hx y hy u hu v hv hit
    rw [same] at hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
    · exact add_right_cancel hit
    · exfalso;apply apart y hy
      rwa [show y+(b-a)=x by linear_combination (norm := abel) -hit]
    · exfalso;apply apart x hx
      rwa [show x+(b-a)=y by linear_combination (norm := abel) hit]
    · exact add_right_cancel hit
end ToroidalTripleRough
namespace ToroidalMixedGeometry
open Finset ToroidalFourLarge ToroidalMixedPowerCost
open scoped Classical
private theorem small_prime {n q:ℕ} (side:Side n) (qp:q.Prime) (small:q ≤ 343) (div:q∣n) : q=2 ∨ q=3 := by
  obtain ⟨a,b,m,rfl,rough⟩:=side
  rw [Nat.mul_assoc] at div
  rcases qp.dvd_mul.mp div with two|odd
  · exact .inl ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp (qp.dvd_of_dvd_pow two))
  · exact .inr (ToroidalTripleRough.small_prime ⟨b,m,rfl,rough⟩ qp small odd)
theorem order_cases {n q:ℕ} (side:Side n) (div:q∣n) (lo:2 ≤ q) (three:q≠3) : 2∣q ∨ 8 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have five : ¬5∣q := fun d=> by have := small_prime side (by decide : Nat.Prime 5) (by decide) (d.trans div); omega
  have seven : ¬7∣q := fun d=> by have := small_prime side (by decide : Nat.Prime 7) (by decide) (d.trans div); omega
  interval_cases q <;> norm_num at *
theorem pair_region {n:ℕ} [NeZero n] (side:Side n) {a b:Fin n} (ne:a≠b)
    (three:addOrderOf (b-a)≠3) (R:Finset (Fin n)) :
    ∃ P⊆R,4*R.card ≤ 9*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div : addOrderOf d∣n := by simpa using addOrderOf_dvd_card (x:=d)
  have one : addOrderOf d≠1 := fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have pos:=addOrderOf_pos d
  have either := order_cases side div (by omega) three
  have select : ∃P⊆R,4*R.card ≤ 9*P.card ∧ ∀x∈P,x+d∉P := by
    rcases either with even|long
    · obtain ⟨P,sub,bound,ok⟩:=ToroidalSixSparse.pairHalf d even R
      exact ⟨P,sub,by omega,ok⟩
    · exact ToroidalFixedLong.pairRegion 4 (by decide) d long R
  obtain ⟨P,sub,bound,apart⟩:=select
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
theorem pairs {n:ℕ} [NeZero n] (side:Side n) (S:Finset (Fin n)) (size:S.card=2) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ fee S*P.card := by
  rw [fee_two S size]
  by_cases short:HasOrder S 3
  · rw [if_pos short]
    obtain ⟨P,_,cap,apart⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
    simp only [card_univ,Fintype.card_fin,size] at cap
    exact ⟨P,apart,by exact_mod_cast (by simpa using cap : n ≤ 3*P.card)⟩
  · rw [if_neg short]
    obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp size
    have no : addOrderOf (b-a)≠3 := fun h=> short ⟨b,mem_insert_of_mem (mem_singleton_self _),a,mem_insert_self ..,h⟩
    obtain ⟨P,_,bound,ok⟩:=pair_region side ne no univ
    simp only [card_univ,Fintype.card_fin] at bound
    have r:4*(n:ℝ) ≤ 9*(P.card:ℝ):=by exact_mod_cast bound
    exact ⟨P,ok,by linarith only [r]⟩
end ToroidalMixedGeometry
namespace ToroidalDyadicTriple
open Finset
private theorem half {X:Type*} [DecidableEq X] (P : Finset X) (f : X → ℕ) (two : ∀x, f x<2) :
    ∃Q⊆P,P.card ≤ 2*Q.card ∧ ∀x∈Q,∀y∈Q,f x=f y := by
  classical
  let A := P.filter (fun x=> f x=0)
  let B := P \ A
  have count : B.card + A.card = P.card := card_sdiff_add_card_eq_card (filter_subset ..)
  by_cases le : B.card ≤ A.card
  · exact ⟨A,filter_subset ..,by omega,fun _ hx _ hy=>(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
  · refine ⟨B,sdiff_subset,by omega,?_⟩
    have one (x:X) (hx:x∈B) : f x=1 := by
      have h:=mem_sdiff.mp hx
      have nz : f x ≠ 0 := fun z=> h.2 (mem_filter.mpr ⟨h.1,z⟩)
      have := two x
      omega
    exact fun _ hx _ hy=>(one _ hx).trans (one _ hy).symm
theorem power_pack {k : ℕ} (S R : Finset (Fin (2^k))) (non : S.Nonempty) :
    ∃ P ⊆ R, R.card ≤ 2^(S.card-1)*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y := by
  classical
  let F (j:ℕ) := S.image (fun a => a.val % 2^j)
  have pos (j:ℕ) : 0 < (F j).card := card_pos.mpr (non.image _)
  have step (j:ℕ) : (F (j+1)).image (fun v=> v%2^j)=F j := by
    simp [F,image_image,Function.comp_def,pow_succ,Nat.mod_mul_right_mod]
  have blocks (j:ℕ) (bound:j ≤ k) : ∃P⊆R, R.card ≤ 2^((F j).card-1)*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x.val ≡ y.val [MOD 2^j] := by
    induction j with
    | zero => exact ⟨R,Subset.rfl,by exact (one_mul R.card).symm.le.trans (Nat.mul_le_mul_right _ (Nat.one_le_two_pow)),by simp [Nat.ModEq,Nat.mod_one]⟩
    | succ j ih =>
      obtain ⟨P,sub,cap,old⟩ := ih (by omega)
      let red := fun v:ℕ => v%2^j
      have same : (F (j+1)).image red = F j := step j
      have inc : (F j).card ≤ (F (j+1)).card := by rw [←same];exact card_image_le
      have lift {x y a b : Fin (2^k)} (hit : x+a=y+b) {d:ℕ} (h:d ≤ k) :
          x.val+a.val ≡ y.val+b.val [MOD 2^d] := by
        have eq : x.val+a.val ≡ y.val+b.val [MOD 2^k] := congrArg Fin.val hit
        exact eq.of_dvd (pow_dvd_pow _ h)
      by_cases eq : (F j).card=(F (j+1)).card
      · have inj : Set.InjOn red (F (j+1)) := card_image_iff.mp (same ▸ eq)
        refine ⟨P,sub,by simpa only [←eq] using cap,?_⟩
        intro x hx y hy a ha b hb hit
        have co := (old x hx y hy a ha b hb hit).add_left_cancel (lift hit (by omega : j ≤ k))
        have ab : a.val ≡ b.val [MOD 2^(j+1)] := by
          apply inj (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
          simpa only [Nat.ModEq,red,pow_succ,Nat.mod_mul_right_mod] using co
        exact ab.add_right_cancel (lift hit bound)
      · obtain ⟨Q,qp,small,color⟩ := half P (fun x=> x.val / 2^j % 2) (fun _=> Nat.mod_lt _ (by decide))
        have power : 2^((F j).card-1)*2 ≤ 2^((F (j+1)).card-1) := by
          rw [←pow_succ]
          exact Nat.pow_le_pow_right (by decide) (by have := pos j; omega)
        refine ⟨Q,qp.trans sub,cap.trans ?_,?_⟩
        · calc
            _ ≤ 2^((F j).card-1)*(2*Q.card) := Nat.mul_le_mul_left _ small
            _ = (2^((F j).card-1)*2)*Q.card := (Nat.mul_assoc ..).symm
            _ ≤ _ := Nat.mul_le_mul_right _ power
        · intro x hx y hy a ha b hb hit
          have co := old x (qp hx) y (qp hy) a ha b hb hit
          have bit := color x hx y hy
          change x.val % 2^(j+1) = y.val % 2^(j+1)
          rw [pow_succ,Nat.mod_mul,Nat.mod_mul]
          rw [show x.val % 2^j=y.val % 2^j from co,bit]
  obtain ⟨P,sub,cap,apart⟩ := blocks k le_rfl
  have lim : (F k).card ≤ S.card := card_image_le
  refine ⟨P,sub,cap.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))),?_⟩
  intro x hx y hy a ha b hb eq
  exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using apart x hx y hy a ha b hb eq)
theorem triple {k:ℕ} (S R : Finset (Fin (2^k))) (three : S.card=3) :
    ∃ P ⊆ R, R.card ≤ 4*P.card ∧
      ∀x∈P,∀y∈P,∀a∈S,∀b∈S,x+a=y+b → x=y := by
  simpa [three] using power_pack S R (card_pos.mp (by omega))
end ToroidalDyadicTriple
namespace ToroidalTripleRough
open Finset ToroidalFourLarge
variable {G Q : Type*} [Fintype G] [Fintype Q] [AddCommGroup G] [AddCommGroup Q]
  [DecidableEq G] [DecidableEq Q]
theorem path_pack {I : Type*} [Fintype I] [DecidableEq I]
    (π : G →+ Q) (onto : Function.Surjective π) (w : G)
    (row : I → ℕ) (narrow : ∀ i, row i ≤ 1) (letter : I → G)
    (ker : ∀ i, π (letter i) = 0) (diff : Function.Injective letter)
    (pos : 1 < addOrderOf (π w)) :
    ∃ C : Finset G, Packed (univ.image (fun i => row i • w + letter i)) C ∧
      addOrderOf (π w)*C.card = (addOrderOf (π w)-1)*Fintype.card Q := by
  classical
  let d := π w
  let L := addOrderOf d
  let H := AddSubgroup.zmultiples d
  let Z := Q ⧸ H
  let q : Q →+ Z := QuotientAddGroup.mk' H
  letI : Fintype Z := Fintype.ofFinite _
  letI : Fintype H := Fintype.ofFinite _
  let rep (z : Z) : G := (onto z.out).choose
  have hr (z : Z) : π (rep z) = z.out := (onto z.out).choose_spec
  have hq (z : Z) : q z.out=z := Quotient.out_eq' z
  have zero : q d=0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples d)
  have coord {z z' : Z} {i j : ℕ} (hi : i < L) (hj : j < L)
      (eq : z.out+i•d=z'.out+j•d) : z=z' ∧ i=j := by
    have c:=congrArg q eq
    simp only [map_add,map_nsmul,hq,zero,nsmul_zero,add_zero] at c
    subst z'
    exact ⟨rfl,nsmul_injOn_Iio_addOrderOf hi hj (add_left_cancel eq)⟩
  let loc (z : Z×Fin (L-1)) := rep z.1+z.2.val•w
  have hl (z : Z×Fin (L-1)) : π (loc z)=z.1.out+z.2.val•d := by
    simp [loc,hr,d]
  have inj : Function.Injective loc := by
    rintro ⟨z,i⟩ ⟨y,j⟩ h
    have eq:=congrArg π h
    rw [hl,hl] at eq
    have ip:=i.isLt
    have jp:=j.isLt
    obtain ⟨c,h⟩:=coord (by dsimp;omega) (by dsimp;omega) eq
    exact Prod.ext c (Fin.ext h)
  let centers := univ.image loc
  have card : centers.card = Fintype.card Z*(L-1) := by
    rw [show centers.card=(univ.image loc).card from rfl,card_image_of_injective _ inj,
      card_univ,Fintype.card_prod,Fintype.card_fin]
  have groupCard : Fintype.card Q = Fintype.card Z*L := by
    rw [Fintype.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s:=H)),
      Fintype.card_prod]
    congr 1
    change Fintype.card (AddSubgroup.zmultiples d) = addOrderOf d
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_zmultiples d
  refine ⟨centers,?_,?_⟩
  · intro x hx y hy a ha b hb eq
    obtain ⟨z,_,rfl⟩:=mem_image.mp hx
    obtain ⟨v,_,rfl⟩:=mem_image.mp hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp ha
    obtain ⟨j,_,rfl⟩:=mem_image.mp hb
    have shifted (u : Z×Fin (L-1)) (e : I) :
        loc u+(row e•w+letter e) = rep u.1+(u.2.val+row e)•w+letter e := by
      simp [loc,add_nsmul,add_assoc]
    rw [shifted,shifted] at eq
    have ce:=congrArg π eq
    simp only [map_add,map_nsmul,hr,ker,add_zero] at ce
    have zlt:=z.2.isLt
    have vlt:=v.2.isLt
    obtain ⟨same,idx⟩:=coord (by have := narrow i; omega) (by have := narrow j; omega) ce
    rw [same,idx] at eq
    have sameLetter:=diff (add_left_cancel eq)
    have zn : z.2.val=v.2.val := by rw [sameLetter] at idx;omega
    exact congrArg loc (Prod.ext same (Fin.ext zn))
  · rw [card,groupCard]
    change L*(Fintype.card Z*(L-1))=(L-1)*(Fintype.card Z*L)
    ring
theorem split_triple (π : G →+ Q) (onto : Function.Surjective π)
    (g t : G) (zero : π g=0) (different : g≠0) (asym : g≠-g)
    (pos : 1 < addOrderOf (π t)) :
    ∃C : Finset G, Packed ({0,g,t}:Finset G) C ∧
      addOrderOf (π t)*C.card=(addOrderOf (π t)-1)*Fintype.card Q := by
  classical
  let w := t+g
  let row : Fin 3→ℕ := ![0,0,1]
  let letter : Fin 3→G := ![0,g,-g]
  have hstep : π w=π t := by simp [w,zero]
  have inject : Function.Injective letter := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [letter]
  have ker (i : Fin 3) : π (letter i)=0 := by fin_cases i <;> simp [letter,zero]
  have narrow (i : Fin 3) : row i ≤ 1 := by fin_cases i <;> decide
  obtain ⟨C,hp,hc⟩:=path_pack π onto w row narrow letter ker inject (by simpa only [hstep] using pos)
  have same : univ.image (fun i=> row i•w+letter i)=({0,g,t}:Finset G) := by
    ext z
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,eq⟩; fin_cases i <;> simp_all [row,letter,w]
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,by simp [row,letter]⟩
      · exact ⟨1,by simp [row,letter]⟩
      · exact ⟨2,by simp [row,letter,w]⟩
  exact ⟨C,by simpa only [same] using hp,by simpa only [hstep] using hc⟩
end ToroidalTripleRough
namespace ToroidalTripleRough
open Finset ToroidalFourLarge
private def proj (m : ℕ) [NeZero m] : Fin (m+m+m) →+ Fin m where
  toFun x := ⟨x.val%m,Nat.mod_lt _ (NeZero.pos m)⟩
  map_zero' := Fin.ext (by simp)
  map_add' x y := by
    apply Fin.ext
    change ((x.val+y.val)%(m+m+m))%m=(x.val%m+y.val%m)%m
    rw [Nat.mod_mod_of_dvd _ (dvd_add (dvd_add (dvd_refl m) (dvd_refl m)) (dvd_refl m)),←Nat.add_mod]
private theorem displace {G : Type*} [AddCommGroup G] [DecidableEq G]
    (a b t : G) (P : Finset G) (packed : Packed ({0,b-a,t-a}:Finset G) P) :
    Packed ({a,b,t}:Finset G) P := by
  intro x hx y hy i hi j hj eq
  have mem (v : G) (hv : v∈({a,b,t}:Finset G)) : v-a∈({0,b-a,t-a}:Finset G) := by
    simp only [mem_insert,mem_singleton] at hv ⊢
    rcases hv with rfl|rfl|rfl <;> simp
  exact packed x hx y hy _ (mem _ hi) _ (mem _ hj) (by linear_combination (norm := abel) eq)
private def Good (m : ℕ) [NeZero m] := ∀ S : Finset (Fin m), S.card=3 →
    ∃P : Finset (Fin m),Packed S P ∧ 2*m ≤ 9*P.card
end ToroidalTripleRough
namespace ToroidalMixedGeometry
open Finset ToroidalFourLarge ToroidalMixedPowerCost
private def reduction {n d : ℕ} [NeZero n] [NeZero d] (div:d∣n) : Fin n →+ Fin d where
  toFun x := ⟨x.val%d,Nat.mod_lt _ (NeZero.pos d)⟩
  map_zero' := Fin.ext (by simp)
  map_add' x y := by
    apply Fin.ext
    change ((x.val+y.val)%n)%d=(x.val%d+y.val%d)%d
    rw [Nat.mod_mod_of_dvd _ div,←Nat.add_mod]
private theorem density {n d u v c s : ℕ} (pos:0 < d) (weight:u*d ≤ v*c) (pull:n*c ≤ d*s) :
    u*n ≤ v*s := by
  apply Nat.le_of_mul_le_mul_left (c:=d) _ pos
  calc
    d*(u*n)=(u*d)*n := by ring
    _ ≤ (v*c)*n := Nat.mul_le_mul_right _ weight
    _ = v*(n*c) := by ring
    _ ≤ v*(d*s) := Nat.mul_le_mul_left _ pull
    _ = d*(v*s) := by ring
private theorem double_case {n a : ℕ} [NeZero n] (side:Side n) (π:Fin n→+Fin (2^a))
    (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) (no:¬ HasOrder S 3) :
    ∃ P : Finset (Fin n),Packed S P ∧ 2*n ≤ 9*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨C,_,cap,pk⟩:=ToroidalDyadicTriple.power_pack (S.image π) univ (card_pos.mp (by omega))
  simp only [two,card_univ,Fintype.card_fin] at cap
  have cap2 : 1*2^a ≤ 2*C.card := by simpa using cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ 2^a*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have half : n ≤ 2*V.card := by simpa using density (by positivity) cap2 vp
  have bad : addOrderOf (v-u)≠3 := fun h=> no ⟨v,hv,u,hu,h⟩
  obtain ⟨P,inV,room,pair⟩:=pair_region side ne bad V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
end ToroidalMixedGeometry
namespace ToroidalPrimeLane
open Finset ToroidalFourLarge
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
private theorem low_add (x y:Fin (m*p)) : low (x+y)=low x+low y := by
  apply Fin.ext
  change ((x.val+y.val)%(m*p))%p=(x.val%p+y.val%p)%p
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left ..),←Nat.add_mod]
theorem card_high (S:Finset (Fin (m*p))) (z:Fin p) (all:∀x∈S,low x=z) :
    (S.image high).card=S.card := by
  apply card_image_of_injOn
  intro x hx y hy same
  apply finProdFinEquiv.symm.injective
  exact Prod.ext same ((all x hx).trans (all y hy).symm)
theorem equal_lane (S:Finset (Fin (m*p))) (z:Fin p) (all:∀x∈S,low x=z)
    (C:Finset (Fin m)) (pk:Packed (S.image high) C) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ P.card=C.card*p := by
  classical
  let P:=(C ×ˢ (univ:Finset (Fin p))).map finProdFinEquiv.toEmbedding
  refine ⟨P,?_,by simp [P]⟩
  intro x hx y hy s hs t ht equal
  obtain ⟨⟨a,i⟩,ha,rfl⟩:=mem_map.mp hx
  obtain ⟨⟨b,j⟩,hb,rfl⟩:=mem_map.mp hy
  change finProdFinEquiv (a,i)+s=finProdFinEquiv (b,j)+t at equal
  have L:=congrArg low equal
  rw [low_add,low_add,all s hs,all t ht] at L
  have ij:i=j:=by simpa only [low,Equiv.symm_apply_apply] using add_right_cancel L
  subst j
  have norm (u:Fin (m*p)) (hu:u∈S) : u=stride (high u)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply u]
    change finProdFinEquiv (high u,low u)=_
    rw [all u hu,code]
  rw [code,code,norm s hs,norm t ht] at equal
  have mapped:stride (p:=p) (a+high s)=stride (p:=p) (b+high t) := by
    rw [map_add,map_add]
    linear_combination (norm:=abel) equal
  have inv:Function.Injective (stride (m:=m) (p:=p)) := fun a b e =>
    (Prod.mk.inj (finProdFinEquiv.injective e)).1
  have c:=pk a (mem_product.mp ha).1 b (mem_product.mp hb).1 _ (mem_image_of_mem high hs)
    _ (mem_image_of_mem high ht) (inv mapped)
  change finProdFinEquiv (a,i)=finProdFinEquiv (b,i)
  rw [c]
end ToroidalPrimeLane
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost
open ToroidalPrimeLane (stride pos code high low)
def Sharp (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬HasOrder S 3 → ¬Bad11 S →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Sharp m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (no3:¬ HasOrder S 3) (good:¬ Bad11 S) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no3' : ¬HasOrder A 3 := by
    rintro ⟨u,hu,v,hv,edge⟩
    apply no3
    refine ⟨_,mem u hu,_,mem v hv,?_⟩
    rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) no3' good'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
end ToroidalEleven
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost
def Primitive {n:ℕ} (S:Finset (Fin n)) : Prop :=
  ∀d:ℕ,d∣n → 1 < d → ¬(∀x∈S,∀y∈S,x.val ≡ y.val [MOD d])
private theorem nval {n:ℕ} [NeZero n] (k:ℕ) (x:Fin n) : (k • x).val=(k*x.val)%n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,Fin.val_add,ih,Nat.succ_mul k x.val,Nat.mod_add_mod]
theorem kill_iff {n:ℕ} [NeZero n] (k:ℕ) (x y:Fin n) :
    k • (x-y)=0 ↔ k*x.val ≡ k*y.val [MOD n] := by
  rw [nsmul_sub,sub_eq_zero,Fin.ext_iff,nval,nval]
  rfl
theorem exponent_dvd {n:ℕ} [NeZero n] {S:Finset (Fin n)} (prim:Primitive S) (k:ℕ)
    (kill:∀x∈S,∀y∈S,k • (x-y)=0) : n∣k := by
  let g:=n.gcd k
  have pos:=NeZero.pos n
  have gp:0 < g:=Nat.gcd_pos_of_pos_left _ pos
  have gd:g∣n:=Nat.gcd_dvd_left ..
  have eq : n/g*g=n := Nat.div_mul_cancel gd
  have upper : n/g ≤ 1 := by
    by_contra! bad
    apply prim (n/g) (Nat.div_dvd_of_dvd gd) bad
    intro x hx y hy
    exact ((kill_iff k x y).mp (kill x hx y hy)).cancel_left_div_gcd pos
  have ge : 0 < n/g := Nat.div_pos (Nat.le_of_dvd pos gd) gp
  have one:n/g=1 := Nat.le_antisymm upper ge
  rw [one,one_mul] at eq
  exact eq ▸ Nat.gcd_dvd_right n k
theorem lift_kill {q m:ℕ} [NeZero q] [NeZero m] (k:ℕ) (x y:Fin (q*m))
    (h:k • (ToroidalMixedGeometry.reduction (dvd_mul_left m q) x-
      ToroidalMixedGeometry.reduction (dvd_mul_left m q) y)=0) : (q*k) • (x-y)=0 := by
  apply (kill_iff _ _ _).mpr
  have mod:= (kill_iff k _ _).mp h
  change (k*(x.val%m))%m=(k*(y.val%m))%m at mod
  simp only [Nat.mul_mod_mod] at mod
  simpa only [Nat.mul_assoc] using (Nat.ModEq.mul_left' q (show k*x.val ≡ k*y.val [MOD m] from mod))
theorem by_primitive
    (caseP:∀n:ℕ, n.Coprime 35 → (∀m < n,m.Coprime 35 → Sharp m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬HasOrder S 3 → ¬Bad11 S →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,n.Coprime 35 → Sharp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst S size no bad
    by_cases prim:Primitive S
    · exact caseP n good ih S prim size no bad
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    have inherited : m.Coprime 35 := good.coprime_dvd_left (eq ▸ dvd_mul_right m d)
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small inherited) S size no bad (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalEleven
namespace ToroidalFifteen
open Finset
def Bad15 {n:ℕ} [NeZero n] (S:Finset (Fin n)) : Prop :=
  ∃z d:Fin n,addOrderOf d=15 ∧ S={z,z+d,z+3 • d}
end ToroidalFifteen
namespace ToroidalFifteen
open Finset ToroidalFourLarge
abbrev Rule := List ℕ × ℕ
def pt (n:ℕ) [NeZero n] (x:ℕ) : Fin n := ⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩
def C (n:ℕ) [NeZero n] (r:Rule) : Finset (Fin n) := (r.1.map (pt n)).toFinset
def valid (n:ℕ) [NeZero n] (r:Rule) : Bool :=
  decide (4*n ≤ 19*(C n r).card) && r.1.all fun x=> r.1.all fun y=>
    !(r.2.testBit ((pt n x)-(pt n y)).val)
def sites {n:ℕ} [NeZero n] (a b:Fin n) : List (Fin n) := [0,a,b]
def accepts {n:ℕ} [NeZero n] (a b:Fin n) (r:Rule) : Bool :=
  (sites a b).all fun x=>(sites a b).all fun y=> decide (x=y) || r.2.testBit (x-y).val
def flagged {n:ℕ} [NeZero n] (a b:Fin n) : Bool :=
  (sites a b).any fun z=>(sites a b).any fun y=>
    let d:=y-z
    decide ((15:ℕ)•d=0 ∧ (3:ℕ)•d≠0 ∧ (5:ℕ)•d≠0 ∧ ({0,a,b}:Finset _)={z,z+d,z+3•d})
def test {n:ℕ} [NeZero n] (menu:List Rule) (a b:Fin n) : Bool :=
  decide (a=0 ∨ b=0 ∨ a=b ∨ 1 < n.gcd (a.val.gcd b.val)) ||
  menu.any (accepts a b) || flagged a b
private theorem flag_sound {n:ℕ} [NeZero n] (a b:Fin n) (hit:flagged a b=true) : Bad15 {0,a,b} := by
  obtain ⟨z,hz,yes⟩:=List.any_eq_true.mp hit
  obtain ⟨y,hy,yes⟩:=List.any_eq_true.mp yes
  dsimp only at yes
  obtain ⟨zero,three,five,form⟩:=of_decide_eq_true yes
  let d:=y-z
  have dvd:addOrderOf d∣15:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
  have small:=Nat.le_of_dvd (by decide : 0<15) dvd
  have nt:¬addOrderOf d∣3:=fun h=> three (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have nf:¬addOrderOf d∣5:=fun h=> five (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  refine ⟨z,d,?_,form⟩
  generalize addOrderOf d=k at *
  interval_cases k <;> norm_num at *
private theorem place {n:ℕ} [NeZero n] (a b:Fin n) (r:Rule) (v:valid n r=true)
    (yes:accepts a b r=true) : Packed {0,a,b} (C n r) ∧ 4*n ≤ 19*(C n r).card := by
  obtain ⟨size,legal⟩:=Bool.and_eq_true_iff.mp v
  have centers (x:Fin n) (hx:x∈C n r) (y:Fin n) (hy:y∈C n r) : r.2.testBit (x-y).val=false := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hy)
    simpa using List.all_eq_true.mp (List.all_eq_true.mp legal q hq) s hs
  refine ⟨?_,of_decide_eq_true size⟩
  intro x hx y hy i hi j hj hit
  by_contra ne
  have ij:i≠j:=by rintro rfl;exact ne (add_right_cancel hit)
  have pi:i∈sites a b:=by simpa [sites] using hi
  have pj:j∈sites a b:=by simpa [sites] using hj
  have ok:=List.all_eq_true.mp (List.all_eq_true.mp yes j pj) i pi
  have eq:x-y=j-i:=by linear_combination (norm:=abel) hit
  simp [ij.symm,←eq,centers x hx y hy] at ok
private theorem bad_move {n:ℕ} [NeZero n] (x a b:Fin n) (bad:Bad15 {0,a,b}) :
    Bad15 {x,x+a,x+b} := by
  obtain ⟨z,d,o,eq⟩:=bad
  have img:=congrArg (Finset.image (x+·)) eq
  refine ⟨x+z,d,o,?_⟩
  simpa [add_assoc] using img
private theorem normalized {n:ℕ} [NeZero n] (x y z:Fin n) (xy:x≠y) (xz:x≠z) (yz:y≠z)
    (prim:ToroidalEleven.Primitive {x,y,z}) (good:¬Bad15 {x,y,z}) (menu:List Rule)
    (cert:∀a b:Fin n,test menu a b=true) (valids:∀r∈menu,valid n r=true) :
    ∃P:Finset (Fin n),Packed {x,y,z} P ∧ 4*n ≤ 19*P.card := by
  let a:=y-x
  let b:=z-x
  have xa:x+a=y:=by dsimp [a];abel
  have xb:x+b=z:=by dsimp [b];abel
  have small : ¬1 < n.gcd (a.val.gcd b.val) := by
    intro big
    let d:=n.gcd (a.val.gcd b.val)
    have dn:d∣n:=Nat.gcd_dvd_left ..
    have dd:d∣a.val.gcd b.val:=Nat.gcd_dvd_right ..
    letI : NeZero d:=⟨by change n.gcd (a.val.gcd b.val)≠0;omega⟩
    let π:=ToroidalMixedGeometry.reduction dn
    have ay:π a=0:=Fin.ext (Nat.mod_eq_zero_of_dvd (dd.trans (Nat.gcd_dvd_left ..)))
    have bz:π b=0:=Fin.ext (Nat.mod_eq_zero_of_dvd (dd.trans (Nat.gcd_dvd_right ..)))
    have ry:π y=π x:=sub_eq_zero.mp ((map_sub π y x).symm.trans ay)
    have rz:π z=π x:=sub_eq_zero.mp ((map_sub π z x).symm.trans bz)
    apply prim d dn big
    have same (v:Fin n) (hv:v∈({x,y,z}:Finset _)) : π v=π x := by
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> first | rfl | exact ry | exact rz
    intro i hi j hj;exact congrArg Fin.val ((same _ hi).trans (same _ hj).symm)
  have facts:¬(a=0 ∨ b=0 ∨ a=b ∨ 1 < n.gcd (a.val.gcd b.val)) := by
    rintro (e|e|e|e)
    · exact xy (sub_eq_zero.mp e).symm
    · exact xz (sub_eq_zero.mp e).symm
    · exact yz (sub_left_inj.mp e)
    · exact small e
  have notBad:flagged a b≠true:=by
    intro h
    have bad:=bad_move x a b (flag_sound a b h)
    exact good (by simpa [xa,xb] using bad)
  have res:=cert a b
  have hit : menu.any (accepts a b)=true ∨ flagged a b=true := by
    simpa [test,facts] using res
  obtain ⟨r,hr,ar⟩:=List.any_eq_true.mp (hit.resolve_right notBad)
  obtain ⟨ok,num⟩:=place a b r (valids r hr) ar
  refine ⟨C n r,?_,num⟩
  intro i hi j hj v hv t ht eq
  have collapse (s:Fin n) (hs:s∈({x,y,z}:Finset _)) : s-x∈({0,a,b}:Finset _) := by
    simp only [mem_insert,mem_singleton] at hs ⊢
    rcases hs with rfl|rfl|rfl <;> simp [a,b]
  exact ok i hi j hj _ (collapse _ hv) _ (collapse _ ht) (by
    linear_combination (norm:=abel) eq)
theorem of_menu {n:ℕ} [NeZero n] (menu:List Rule) (cert:∀a b:Fin n,test menu a b=true)
    (valids:∀r∈menu,valid n r=true) (S:Finset (Fin n)) (sz:S.card=3)
    (prim:ToroidalEleven.Primitive S) (good:¬Bad15 S) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩:=card_eq_three.mp sz
  exact normalized x y z xy xz yz prim good menu cert valids
end ToroidalFifteen
namespace ToroidalFifteen
private def menu_15 : List Rule := [([0, 3, 6, 9], 28086),
  ([0, 2, 7, 9], 22554),
  ([0, 3, 4, 14], 9156),
  ([0, 3, 7, 11], 26214),
  ([0, 6, 7, 14], 15420),
  ([0, 12, 13, 14], 4080),
  ([0, 2, 4, 6], 21930)]
private theorem valid_menu_15 : menu_15.all (valid 15)=true := by decide +kernel
private theorem line0_15 : ∀b:Fin 15,test menu_15 0 b=true := by decide +kernel
private theorem line1_15 : ∀b:Fin 15,test menu_15 1 b=true := by decide +kernel
private theorem line2_15 : ∀b:Fin 15,test menu_15 2 b=true := by decide +kernel
private theorem line3_15 : ∀b:Fin 15,test menu_15 3 b=true := by decide +kernel
private theorem line4_15 : ∀b:Fin 15,test menu_15 4 b=true := by decide +kernel
private theorem line5_15 : ∀b:Fin 15,test menu_15 5 b=true := by decide +kernel
private theorem line6_15 : ∀b:Fin 15,test menu_15 6 b=true := by decide +kernel
private theorem line7_15 : ∀b:Fin 15,test menu_15 7 b=true := by decide +kernel
private theorem line8_15 : ∀b:Fin 15,test menu_15 8 b=true := by decide +kernel
private theorem line9_15 : ∀b:Fin 15,test menu_15 9 b=true := by decide +kernel
private theorem line10_15 : ∀b:Fin 15,test menu_15 10 b=true := by decide +kernel
private theorem line11_15 : ∀b:Fin 15,test menu_15 11 b=true := by decide +kernel
private theorem line12_15 : ∀b:Fin 15,test menu_15 12 b=true := by decide +kernel
private theorem line13_15 : ∀b:Fin 15,test menu_15 13 b=true := by decide +kernel
private theorem line14_15 : ∀b:Fin 15,test menu_15 14 b=true := by decide +kernel
private theorem covers_15 (a b:Fin 15) : test menu_15 a b=true := by
  fin_cases a
  · exact line0_15 b
  · exact line1_15 b
  · exact line2_15 b
  · exact line3_15 b
  · exact line4_15 b
  · exact line5_15 b
  · exact line6_15 b
  · exact line7_15 b
  · exact line8_15 b
  · exact line9_15 b
  · exact line10_15 b
  · exact line11_15 b
  · exact line12_15 b
  · exact line13_15 b
  · exact line14_15 b
theorem small15 (S:Finset (Fin 15)) (sz:S.card=3) (prim:ToroidalEleven.Primitive S) (good:¬Bad15 S) :
    ∃P:Finset (Fin 15),ToroidalFourLarge.Packed S P ∧ 4*15 ≤ 19*P.card :=
  of_menu menu_15 covers_15 (List.all_eq_true.mp valid_menu_15) S sz prim good
end ToroidalFifteen
namespace ToroidalFifteen
private def menu_30 : List Rule := [([0, 3, 6, 9, 12, 15, 18], 920350134),
  ([0, 4, 8, 12, 16, 20, 24], 984263342),
  ([0, 18, 20, 22, 24, 26, 28], 715909802),
  ([0, 10, 12, 14, 24, 26, 28], 720022442),
  ([0, 6, 12, 14, 20, 22, 28], 782936762),
  ([0, 2, 4, 6, 15, 17, 19], 718624170),
  ([0, 12, 13, 14, 15, 28, 29], 133697520),
  ([0, 6, 7, 14, 15, 22, 29], 505297980),
  ([0, 7, 11, 15, 18, 22, 26], 859006566),
  ([0, 2, 4, 12, 14, 17, 22], 564660930),
  ([0, 4, 8, 14, 24, 28, 29], 143538312),
  ([0, 2, 4, 7, 12, 14, 22], 556411458),
  ([0, 2, 6, 11, 16, 22, 26], 679882890),
  ([0, 2, 4, 7, 9, 17, 24], 537745410),
  ([0, 3, 14, 18, 19, 28, 29], 29499840)]
private theorem valid_menu_30 : menu_30.all (valid 30)=true := by decide +kernel
private theorem line0_30 : ∀b:Fin 30,test menu_30 0 b=true := by decide +kernel
private theorem line1_30 : ∀b:Fin 30,test menu_30 1 b=true := by decide +kernel
private theorem line2_30 : ∀b:Fin 30,test menu_30 2 b=true := by decide +kernel
private theorem line3_30 : ∀b:Fin 30,test menu_30 3 b=true := by decide +kernel
private theorem line4_30 : ∀b:Fin 30,test menu_30 4 b=true := by decide +kernel
private theorem line5_30 : ∀b:Fin 30,test menu_30 5 b=true := by decide +kernel
private theorem line6_30 : ∀b:Fin 30,test menu_30 6 b=true := by decide +kernel
private theorem line7_30 : ∀b:Fin 30,test menu_30 7 b=true := by decide +kernel
private theorem line8_30 : ∀b:Fin 30,test menu_30 8 b=true := by decide +kernel
private theorem line9_30 : ∀b:Fin 30,test menu_30 9 b=true := by decide +kernel
private theorem line10_30 : ∀b:Fin 30,test menu_30 10 b=true := by decide +kernel
private theorem line11_30 : ∀b:Fin 30,test menu_30 11 b=true := by decide +kernel
private theorem line12_30 : ∀b:Fin 30,test menu_30 12 b=true := by decide +kernel
private theorem line13_30 : ∀b:Fin 30,test menu_30 13 b=true := by decide +kernel
private theorem line14_30 : ∀b:Fin 30,test menu_30 14 b=true := by decide +kernel
private theorem line15_30 : ∀b:Fin 30,test menu_30 15 b=true := by decide +kernel
private theorem line16_30 : ∀b:Fin 30,test menu_30 16 b=true := by decide +kernel
private theorem line17_30 : ∀b:Fin 30,test menu_30 17 b=true := by decide +kernel
private theorem line18_30 : ∀b:Fin 30,test menu_30 18 b=true := by decide +kernel
private theorem line19_30 : ∀b:Fin 30,test menu_30 19 b=true := by decide +kernel
private theorem line20_30 : ∀b:Fin 30,test menu_30 20 b=true := by decide +kernel
private theorem line21_30 : ∀b:Fin 30,test menu_30 21 b=true := by decide +kernel
private theorem line22_30 : ∀b:Fin 30,test menu_30 22 b=true := by decide +kernel
private theorem line23_30 : ∀b:Fin 30,test menu_30 23 b=true := by decide +kernel
private theorem line24_30 : ∀b:Fin 30,test menu_30 24 b=true := by decide +kernel
private theorem line25_30 : ∀b:Fin 30,test menu_30 25 b=true := by decide +kernel
private theorem line26_30 : ∀b:Fin 30,test menu_30 26 b=true := by decide +kernel
private theorem line27_30 : ∀b:Fin 30,test menu_30 27 b=true := by decide +kernel
private theorem line28_30 : ∀b:Fin 30,test menu_30 28 b=true := by decide +kernel
private theorem line29_30 : ∀b:Fin 30,test menu_30 29 b=true := by decide +kernel
private theorem covers_30 (a b:Fin 30) : test menu_30 a b=true := by
  fin_cases a
  · exact line0_30 b
  · exact line1_30 b
  · exact line2_30 b
  · exact line3_30 b
  · exact line4_30 b
  · exact line5_30 b
  · exact line6_30 b
  · exact line7_30 b
  · exact line8_30 b
  · exact line9_30 b
  · exact line10_30 b
  · exact line11_30 b
  · exact line12_30 b
  · exact line13_30 b
  · exact line14_30 b
  · exact line15_30 b
  · exact line16_30 b
  · exact line17_30 b
  · exact line18_30 b
  · exact line19_30 b
  · exact line20_30 b
  · exact line21_30 b
  · exact line22_30 b
  · exact line23_30 b
  · exact line24_30 b
  · exact line25_30 b
  · exact line26_30 b
  · exact line27_30 b
  · exact line28_30 b
  · exact line29_30 b
theorem small30 (S:Finset (Fin 30)) (sz:S.card=3) (prim:ToroidalEleven.Primitive S) (good:¬Bad15 S) :
    ∃P:Finset (Fin 30),ToroidalFourLarge.Packed S P ∧ 4*30 ≤ 19*P.card :=
  of_menu menu_30 covers_30 (List.all_eq_true.mp valid_menu_30) S sz prim good
end ToroidalFifteen
namespace ToroidalFifteen
private def menu_45 : List Rule := [([0, 3, 6, 9, 12, 15, 18, 21, 24, 27], 30158033218998),
  ([0, 4, 8, 12, 16, 20, 24, 28, 32, 36], 32765446507758),
  ([0, 9, 10, 11, 21, 22, 32, 33, 43, 44], 8662917562872),
  ([0, 5, 12, 17, 19, 24, 31, 36, 38, 43], 24934077541722),
  ([0, 3, 6, 9, 16, 19, 22, 32, 35, 38], 29853700512054),
  ([0, 36, 37, 38, 39, 40, 41, 42, 43, 44], 68719475712),
  ([0, 3, 6, 9, 17, 20, 23, 31, 34, 37], 30010768209078),
  ([0, 3, 8, 11, 16, 19, 24, 27, 32, 40], 29527142225622),
  ([0, 6, 12, 18, 19, 25, 31, 32, 38, 44], 16752283193148),
  ([0, 4, 7, 11, 14, 18, 21, 28, 35, 42], 28258315383654),
  ([0, 5, 11, 16, 22, 27, 28, 33, 39, 44], 15916196226972),
  ([0, 1, 2, 3, 4, 23, 24, 25, 26, 27], 2198755082208),
  ([0, 27, 29, 31, 33, 35, 37, 39, 41, 43], 23456292448938)]
private theorem valid_menu_45 : menu_45.all (valid 45)=true := by decide +kernel
private theorem line0_45 : ∀b:Fin 45,test menu_45 0 b=true := by decide +kernel
private theorem line1_45 : ∀b:Fin 45,test menu_45 1 b=true := by decide +kernel
private theorem line2_45 : ∀b:Fin 45,test menu_45 2 b=true := by decide +kernel
private theorem line3_45 : ∀b:Fin 45,test menu_45 3 b=true := by decide +kernel
private theorem line4_45 : ∀b:Fin 45,test menu_45 4 b=true := by decide +kernel
private theorem line5_45 : ∀b:Fin 45,test menu_45 5 b=true := by decide +kernel
private theorem line6_45 : ∀b:Fin 45,test menu_45 6 b=true := by decide +kernel
private theorem line7_45 : ∀b:Fin 45,test menu_45 7 b=true := by decide +kernel
private theorem line8_45 : ∀b:Fin 45,test menu_45 8 b=true := by decide +kernel
private theorem line9_45 : ∀b:Fin 45,test menu_45 9 b=true := by decide +kernel
private theorem line10_45 : ∀b:Fin 45,test menu_45 10 b=true := by decide +kernel
private theorem line11_45 : ∀b:Fin 45,test menu_45 11 b=true := by decide +kernel
private theorem line12_45 : ∀b:Fin 45,test menu_45 12 b=true := by decide +kernel
private theorem line13_45 : ∀b:Fin 45,test menu_45 13 b=true := by decide +kernel
private theorem line14_45 : ∀b:Fin 45,test menu_45 14 b=true := by decide +kernel
private theorem line15_45 : ∀b:Fin 45,test menu_45 15 b=true := by decide +kernel
private theorem line16_45 : ∀b:Fin 45,test menu_45 16 b=true := by decide +kernel
private theorem line17_45 : ∀b:Fin 45,test menu_45 17 b=true := by decide +kernel
private theorem line18_45 : ∀b:Fin 45,test menu_45 18 b=true := by decide +kernel
private theorem line19_45 : ∀b:Fin 45,test menu_45 19 b=true := by decide +kernel
private theorem line20_45 : ∀b:Fin 45,test menu_45 20 b=true := by decide +kernel
private theorem line21_45 : ∀b:Fin 45,test menu_45 21 b=true := by decide +kernel
private theorem line22_45 : ∀b:Fin 45,test menu_45 22 b=true := by decide +kernel
private theorem line23_45 : ∀b:Fin 45,test menu_45 23 b=true := by decide +kernel
private theorem line24_45 : ∀b:Fin 45,test menu_45 24 b=true := by decide +kernel
private theorem line25_45 : ∀b:Fin 45,test menu_45 25 b=true := by decide +kernel
private theorem line26_45 : ∀b:Fin 45,test menu_45 26 b=true := by decide +kernel
private theorem line27_45 : ∀b:Fin 45,test menu_45 27 b=true := by decide +kernel
private theorem line28_45 : ∀b:Fin 45,test menu_45 28 b=true := by decide +kernel
private theorem line29_45 : ∀b:Fin 45,test menu_45 29 b=true := by decide +kernel
private theorem line30_45 : ∀b:Fin 45,test menu_45 30 b=true := by decide +kernel
private theorem line31_45 : ∀b:Fin 45,test menu_45 31 b=true := by decide +kernel
private theorem line32_45 : ∀b:Fin 45,test menu_45 32 b=true := by decide +kernel
private theorem line33_45 : ∀b:Fin 45,test menu_45 33 b=true := by decide +kernel
private theorem line34_45 : ∀b:Fin 45,test menu_45 34 b=true := by decide +kernel
private theorem line35_45 : ∀b:Fin 45,test menu_45 35 b=true := by decide +kernel
private theorem line36_45 : ∀b:Fin 45,test menu_45 36 b=true := by decide +kernel
private theorem line37_45 : ∀b:Fin 45,test menu_45 37 b=true := by decide +kernel
private theorem line38_45 : ∀b:Fin 45,test menu_45 38 b=true := by decide +kernel
private theorem line39_45 : ∀b:Fin 45,test menu_45 39 b=true := by decide +kernel
private theorem line40_45 : ∀b:Fin 45,test menu_45 40 b=true := by decide +kernel
private theorem line41_45 : ∀b:Fin 45,test menu_45 41 b=true := by decide +kernel
private theorem line42_45 : ∀b:Fin 45,test menu_45 42 b=true := by decide +kernel
private theorem line43_45 : ∀b:Fin 45,test menu_45 43 b=true := by decide +kernel
private theorem line44_45 : ∀b:Fin 45,test menu_45 44 b=true := by decide +kernel
private theorem covers_45 (a b:Fin 45) : test menu_45 a b=true := by
  fin_cases a
  · exact line0_45 b
  · exact line1_45 b
  · exact line2_45 b
  · exact line3_45 b
  · exact line4_45 b
  · exact line5_45 b
  · exact line6_45 b
  · exact line7_45 b
  · exact line8_45 b
  · exact line9_45 b
  · exact line10_45 b
  · exact line11_45 b
  · exact line12_45 b
  · exact line13_45 b
  · exact line14_45 b
  · exact line15_45 b
  · exact line16_45 b
  · exact line17_45 b
  · exact line18_45 b
  · exact line19_45 b
  · exact line20_45 b
  · exact line21_45 b
  · exact line22_45 b
  · exact line23_45 b
  · exact line24_45 b
  · exact line25_45 b
  · exact line26_45 b
  · exact line27_45 b
  · exact line28_45 b
  · exact line29_45 b
  · exact line30_45 b
  · exact line31_45 b
  · exact line32_45 b
  · exact line33_45 b
  · exact line34_45 b
  · exact line35_45 b
  · exact line36_45 b
  · exact line37_45 b
  · exact line38_45 b
  · exact line39_45 b
  · exact line40_45 b
  · exact line41_45 b
  · exact line42_45 b
  · exact line43_45 b
  · exact line44_45 b
theorem small45 (S:Finset (Fin 45)) (sz:S.card=3) (prim:ToroidalEleven.Primitive S) (good:¬Bad15 S) :
    ∃P:Finset (Fin 45),ToroidalFourLarge.Packed S P ∧ 4*45 ≤ 19*P.card :=
  of_menu menu_45 covers_45 (List.all_eq_true.mp valid_menu_45) S sz prim good
end ToroidalFifteen
namespace ToroidalFifteen
theorem small (n:ℕ) [NeZero n] (side:n=15 ∨ n=30 ∨ n=45) (S:Finset (Fin n))
    (three:S.card=3) (prim:ToroidalEleven.Primitive S) (good:¬Bad15 S) :
    ∃P:Finset (Fin n),ToroidalFourLarge.Packed S P ∧ 4*n ≤ 19*P.card := by
  rcases side with rfl|rfl|rfl
  · exact small15 S three prim good
  · exact small30 S three prim good
  · exact small45 S three prim good
end ToroidalFifteen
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
namespace ToroidalFifteen
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalFiveCost (All10)
open ToroidalEleven (Primitive)
open ToroidalPrimeLane (stride pos code high low)
def Strict (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬(All10 S ∧ HasOrder S 5) → ¬HasOrder S 3 → ¬Bad15 S →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Strict m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (good:¬ Bad11 S) (no7:¬Bad 7 S) (no5:¬(All10 S ∧ HasOrder S 5)) (no3:¬HasOrder S 3) (no15:¬Bad15 S) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no7' : ¬ Bad 7 A := by
    rintro ⟨all,no⟩
    apply no7
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  have no5' : ¬(All10 A ∧ HasOrder A 5) := by
    rintro ⟨all,u,hu,v,hv,edge⟩
    apply no5
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · refine ⟨_,mem u hu,_,mem v hv,?_⟩
      rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have no3' : ¬HasOrder A 3 := by
    rintro ⟨u,hu,v,hv,edge⟩
    apply no3
    refine ⟨_,mem u hu,_,mem v hv,?_⟩
    rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have no15' : ¬Bad15 A := by
    rintro ⟨u,d,ord,shape⟩
    apply no15
    refine ⟨f u+pos z,f d,by rw [addOrderOf_injective f inj,ord],?_⟩
    have forward : S=A.image (fun x=> f x+pos z) := by
      ext x
      constructor
      · intro hx
        exact mem_image.mpr ⟨high x,mem_image_of_mem high hx,(code' x hx).symm⟩
      · rintro hx
        obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
        exact mem a ha
    rw [forward,shape]
    simp only [image_insert,image_singleton,map_add,map_nsmul]
    congr 2 <;> first | rfl | abel | congr 1 <;> abel
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) good' no7' no5' no3' no15'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
theorem by_primitive
    (caseP:∀n:ℕ, (∀m < n,Strict m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬(All10 S ∧ HasOrder S 5) → ¬HasOrder S 3 → ¬Bad15 S →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,Strict n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro inst S size no bad noten no3 no15
    by_cases prim:Primitive S
    · exact caseP n ih S prim size no bad noten no3 no15
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small) S size no bad noten no3 no15 (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalFifteen
namespace ToroidalThreeFree
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalFiveCost (All10)
open ToroidalEleven (Primitive)
open ToroidalPrimeLane (stride pos code high low)
def Strict (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬(All10 S ∧ HasOrder S 5) →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Strict m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (good:¬ Bad11 S) (no7:¬Bad 7 S) (no5:¬(All10 S ∧ HasOrder S 5)) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no7' : ¬ Bad 7 A := by
    rintro ⟨all,no⟩
    apply no7
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  have no5' : ¬(All10 A ∧ HasOrder A 5) := by
    rintro ⟨all,u,hu,v,hv,edge⟩
    apply no5
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · refine ⟨_,mem u hu,_,mem v hv,?_⟩
      rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) good' no7' no5'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
theorem by_primitive
    (caseP:∀n:ℕ, n.Coprime 3 → (∀m < n,m.Coprime 3 → Strict m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬(All10 S ∧ HasOrder S 5) →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,n.Coprime 3 → Strict n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst S size no bad noten
    by_cases prim:Primitive S
    · exact caseP n good ih S prim size no bad noten
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    have inherited : m.Coprime 3 := good.coprime_dvd_left (eq ▸ dvd_mul_right m d)
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small inherited) S size no bad noten (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalThreeFree
namespace ToroidalThreeFree
open Finset ToroidalFourLarge
open ToroidalEleven (Primitive)
open ToroidalMixedPowerCost (HasOrder)
open scoped Classical
theorem order_cases {n q:ℕ} (side:n.Coprime 3) (div:q∣n) (lo:2 ≤ q) (five:q≠5) (seven:q≠7) : 2∣q ∨ 8 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have three : ¬3∣q := fun d=>(by decide : ¬ Nat.Coprime 3 3) (side.coprime_dvd_left (d.trans div))
  interval_cases q <;> norm_num at *
theorem pair_region {n:ℕ} [NeZero n] (side:n.Coprime 3) {a b:Fin n} (ne:a≠b)
    (five:addOrderOf (b-a)≠5) (seven:addOrderOf (b-a)≠7) (R:Finset (Fin n)) :
    ∃ P⊆R,4*R.card ≤ 9*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div : addOrderOf d∣n := by simpa using addOrderOf_dvd_card (x:=d)
  have one : addOrderOf d≠1 := fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have pos:=addOrderOf_pos d
  have either := order_cases side div (by omega) five seven
  have select : ∃P⊆R,4*R.card ≤ 9*P.card ∧ ∀x∈P,x+d∉P := by
    rcases either with even|long
    · obtain ⟨P,sub,bound,ok⟩:=ToroidalSixSparse.pairHalf d even R
      exact ⟨P,sub,by omega,ok⟩
    · exact ToroidalFixedLong.pairRegion 4 (by decide) d long R
  obtain ⟨P,sub,bound,apart⟩:=select
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
private theorem double_case {n a : ℕ} [NeZero n] (side:n.Coprime 3) (π:Fin n→+Fin (2^a))
    (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) (no:¬ HasOrder S 5) (no7:¬ HasOrder S 7) :
    ∃ P : Finset (Fin n),Packed S P ∧ 2*n ≤ 9*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨C,_,cap,pk⟩:=ToroidalDyadicTriple.power_pack (S.image π) univ (card_pos.mp (by omega))
  simp only [two,card_univ,Fintype.card_fin] at cap
  have cap2 : 1*2^a ≤ 2*C.card := by simpa using cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ 2^a*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have half : n ≤ 2*V.card := by simpa using ToroidalMixedGeometry.density (by positivity) cap2 vp
  have bad : addOrderOf (v-u)≠5 := fun h=> no ⟨v,hv,u,hu,h⟩
  have other : addOrderOf (v-u)≠7 := fun h=> no7 ⟨v,hv,u,hu,h⟩
  obtain ⟨P,inV,room,pair⟩:=pair_region side ne bad other V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
theorem primitive_even {n:ℕ} [NeZero n] (good:n.Coprime 3) (even:2∣n)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) (no:¬HasOrder S 5) (no7:¬HasOrder S 7) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  let π:=ToroidalMixedGeometry.reduction (n:=n) (d:=2) even
  have lower : 1<(S.image π).card := by
    by_contra! one
    apply prim 2 even (by decide)
    intro x hx y hy
    exact congrArg Fin.val (card_le_one.mp one _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy))
  have upper: (S.image π).card ≤ 2 := by simpa using card_le_univ (S.image π)
  obtain ⟨P,ok,room⟩:=double_case (a:=1) good π S size (by omega) no no7
  exact ⟨P,ok,by omega⟩
end ToroidalThreeFree
namespace ToroidalPrimeTriples
open Finset ToroidalFourLarge Fin.NatCast Fin.CommRing
def width (p : ℕ) := (2*p+8)/9
def safe (p v : ℕ) : Prop := width p ≤ v%p ∧ v%p+width p ≤ p
def works (p t v : ℕ) : Prop := safe p v ∧ safe p (v*t) ∧ safe p (v*(t-1))
instance (p v : ℕ) : Decidable (safe p v) := by unfold safe;infer_instance
instance (p t v : ℕ) : Decidable (works p t v) := by unfold works;infer_instance
theorem from_scale {p : ℕ} [NeZero p] (big : 29 ≤ p) (t : Fin p) (v : ℕ)
    (ht : 2 ≤ t.val) (cert : works p t.val v) :
    ∃P : Finset (Fin p),Packed ({0,1,t}:Finset (Fin p)) P ∧ 2*p ≤ 9*P.card := by
  have kw : width p < p := by dsimp [width];omega
  let endPt : Fin p := ⟨width p,kw⟩
  let U : Finset (Fin p) := Finset.Iio endPt
  let e : Fin p→+Fin p := {
    toFun := fun x=>(v:Fin p)*x
    map_zero' := mul_zero _
    map_add' := fun _ _=> mul_add .. }
  obtain ⟨z,hi⟩:=ToroidalLocalOrder.choose_pullback e univ U
  let P := (univ:Finset (Fin p)).filter (fun x=> e x-z∈U)
  have card : U.card=width p := Fin.card_Iio endPt
  have count : width p ≤ P.card := by
    simp only [card_univ,Fintype.card_fin,card] at hi
    exact Nat.le_of_mul_le_mul_left hi (by omega)
  have fp (i : Fin p) : (e i).val=(v*i.val)%p := by
    change ((v:Fin p)*i).val=_
    simp only [Fin.val_mul,Fin.val_natCast,Nat.mod_mul_mod]
  have one : (1:Fin p).val=1 := by change 1%p=1;exact Nat.mod_eq_of_lt (by omega)
  have tsub : (t-1).val=t.val-1 := by
    rw [Fin.sub_val_of_le (show (1:Fin p) ≤ t from by change (1:Fin p).val ≤ t.val;omega),one]
  let F (x:Fin p) := width p ≤ x.val ∧ x.val+width p ≤ p
  have f1 : F (e 1) := by simpa only [F,fp,one,Nat.mul_one,safe] using cert.1
  have ft : F (e t) := by simpa only [F,fp,safe] using cert.2.1
  have fd : F (e (t-1)) := by simpa only [F,fp,tsub,safe] using cert.2.2
  have reject {x y a b:Fin p} (hx:x∈P) (hy:y∈P) (far:F (e (a-b))) (hit:x+a=y+b) : False := by
    have smallX : (e x-z).val < width p := by
      change e x-z < endPt
      exact Finset.mem_Iio.mp (mem_filter.mp hx).2
    have smallY : (e y-z).val < width p := by
      change e y-z < endPt
      exact Finset.mem_Iio.mp (mem_filter.mp hy).2
    have prop :=congrArg e hit
    rw [map_add,map_add] at prop
    have eq : (e x-z)+e (a-b)=e y-z := by
      rw [map_sub];linear_combination (norm:=abel) prop
    have vals:=congrArg Fin.val eq
    rw [Fin.val_add,Nat.mod_eq_of_lt (by change (e x-z).val+(e (a-b)).val < p;dsimp only [F] at far;omega)] at vals
    dsimp only [F] at far
    omega
  refine ⟨P,?_,by dsimp only [width] at count;omega⟩
  intro x hx y hy a ha b hb hit
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
  all_goals first
    | exact add_right_cancel hit
    | exact (reject hx hy (by simpa only [sub_zero] using f1) hit).elim
    | exact (reject hx hy (by simpa only [sub_zero] using ft) hit).elim
    | exact (reject hx hy fd hit).elim
    | exact (reject hy hx (by simpa only [sub_zero] using f1) hit.symm).elim
    | exact (reject hy hx (by simpa only [sub_zero] using ft) hit.symm).elim
    | exact (reject hy hx fd hit.symm).elim
end ToroidalPrimeTriples
namespace ToroidalPrimeTriples
open Finset ToroidalFourLarge
theorem from_normalized {p : ℕ} [NeZero p] (prime:p.Prime) (_large:2 ≤ p) (a b:ℕ)
    (good:∀t:Fin p,t≠0 → t≠1 → ∃C:Finset (Fin p),Packed ({0,1,t}:Finset (Fin p)) C ∧ a*p ≤ b*C.card)
    (S:Finset (Fin p)) (size:S.card=3) :
    ∃C:Finset (Fin p),Packed S C ∧ a*p ≤ b*C.card := by
  classical
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩:=card_eq_three.mp size
  have nz:y-x≠0:=sub_ne_zero.mpr xy.symm
  have hu:IsUnit (y-x) := by
    apply (isUnit_map_iff (ZMod.finEquiv p) _).mp
    exact isUnit_iff_ne_zero.mpr (fun h=> nz ((ZMod.finEquiv p).injective (h.trans (map_zero _).symm)))
  obtain ⟨u,unit⟩:=hu
  let e : Fin p ≃+ Fin p := {
    toFun := fun i=>(u:Fin p)*i
    invFun := fun i=>(↑(u⁻¹):Fin p)*i
    left_inv := fun i=> by dsimp;rw [←mul_assoc,Units.inv_mul,one_mul]
    right_inv := fun i=> by dsimp;rw [←mul_assoc,Units.mul_inv,one_mul]
    map_add' := fun i j=> mul_add .. }
  have e1 : e 1=y-x := by change (u:Fin p)*1=_;rwa [mul_one]
  let t:=e.symm (z-x)
  have et:e t=z-x:=e.apply_symm_apply _
  have tn:t≠0:=by
    intro h
    exact xz.symm (sub_eq_zero.mp (et.symm.trans ((congrArg e h).trans (map_zero e))))
  have t1:t≠1:=by
    intro h
    exact yz.symm (sub_left_inj.mp (et.symm.trans ((congrArg e h).trans e1)))
  obtain ⟨C,ok,room⟩:=good t tn t1
  refine ⟨C.map e.toEmbedding,?_,by simpa only [card_map] using room⟩
  have normalize (s:Fin p) (hs:s∈({x,y,z}:Finset _)) : e.symm (s-x)∈({0,1,t}:Finset _) := by
    rcases mem_insert.mp hs with rfl|hs
    · simp
    rcases mem_insert.mp hs with rfl|hs
    · rw [←e1,e.symm_apply_apply]
      simp
    · rw [mem_singleton.mp hs]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  intro X hX Y hY s hs v hv meet
  obtain ⟨i,hi,rfl⟩:=mem_map.mp hX
  obtain ⟨j,hj,rfl⟩:=mem_map.mp hY
  change e i+s=e j+v at meet
  have same : e i+(s-x)=e j+(v-x) := by linear_combination (norm:=abel) meet
  have pull:=congrArg e.symm same
  simp only [map_add,e.symm_apply_apply] at pull
  exact congrArg e (ok i hi j hj _ (normalize s hs) _ (normalize v hv) pull)
end ToroidalPrimeTriples
namespace ToroidalPrimeTriples
open Finset ToroidalFourLarge
private def checkRow (p : ℕ) (vs : List ℕ) : Bool :=
  (List.range p).all (fun t=> decide (t<2) || vs.any (fun v=> decide (works p t v)))
private def GoodRow (p : ℕ) := ∀t < p,2 ≤ t → ∃v,works p t v
private theorem row_sound (p : ℕ) (vs : List ℕ) (h : checkRow p vs=true) : GoodRow p := by
  intro t ht lower
  have get:=List.all_eq_true.mp h t (List.mem_range.mpr ht)
  have hit : vs.any (fun v=> decide (works p t v))=true := by
    simpa [show ¬ t<2 by omega] using get
  obtain ⟨v,_,ok⟩:=List.any_eq_true.mp hit
  exact ⟨v,of_decide_eq_true ok⟩
private theorem r29 : GoodRow 29 := row_sound 29 [7, 8, 12, 10, 14, 9] (by decide +kernel)
private theorem r31 : GoodRow 31 := row_sound 31 [7, 9, 15, 10, 13, 8] (by decide +kernel)
private theorem r37 : GoodRow 37 := row_sound 37 [9, 10, 11, 12, 18, 16, 15] (by decide +kernel)
private theorem r41 : GoodRow 41 := row_sound 41 [10, 11, 18, 14, 12, 20, 16, 13] (by decide +kernel)
private theorem r43 : GoodRow 43 := row_sound 43 [10, 11, 13, 20, 19, 17, 15] (by decide +kernel)
private theorem r47 : GoodRow 47 := row_sound 47 [11, 12, 15, 14, 13, 23, 20] (by decide +kernel)
private theorem r53 : GoodRow 53 := row_sound 53 [12, 14, 16, 17, 15, 26, 23] (by decide +kernel)
private theorem r59 : GoodRow 59 := row_sound 59 [14, 15, 19, 17, 23, 29, 26] (by decide +kernel)
private theorem r61 : GoodRow 61 := row_sound 61 [14, 16, 17, 21, 15, 25, 30] (by decide +kernel)
private theorem r67 : GoodRow 67 := row_sound 67 [15, 18, 21, 20, 30, 29, 22] (by decide +kernel)
private theorem r71 : GoodRow 71 := row_sound 71 [16, 17, 18, 29, 25, 24, 35] (by decide +kernel)
private theorem r73 : GoodRow 73 := row_sound 73 [17, 22, 24, 27, 21, 36, 30] (by decide +kernel)
private theorem r79 : GoodRow 79 := row_sound 79 [18, 23, 21, 35, 25, 36, 37, 31] (by decide +kernel)
private theorem r83 : GoodRow 83 := row_sound 83 [19, 20, 21, 30, 28, 41, 34] (by decide +kernel)
private theorem r89 : GoodRow 89 := row_sound 89 [20, 23, 27, 25, 30, 44, 39, 37] (by decide +kernel)
private theorem r97 : GoodRow 97 := row_sound 97 [22, 25, 27, 23, 48, 32, 44, 43] (by decide +kernel)
private theorem r101 : GoodRow 101 := row_sound 101 [23, 26, 25, 27, 35, 44, 50, 42] (by decide +kernel)
private theorem r103 : GoodRow 103 := row_sound 103 [23, 28, 27, 25, 31, 34, 51, 45] (by decide +kernel)
private theorem r107 : GoodRow 107 := row_sound 107 [24, 31, 34, 29, 28, 45, 52, 51] (by decide +kernel)
private theorem r109 : GoodRow 109 := row_sound 109 [25, 28, 27, 29, 37, 48, 54, 45, 38] (by decide +kernel)
private theorem r113 : GoodRow 113 := row_sound 113 [26, 29, 28, 30, 39, 32, 56, 50] (by decide +kernel)
private theorem r127 : GoodRow 127 := row_sound 127 [29, 30, 31, 32, 43, 53, 63, 61] (by decide +kernel)
private theorem r131 : GoodRow 131 := row_sound 131 [30, 31, 36, 33, 32, 45, 54, 65] (by decide +kernel)
private theorem r137 : GoodRow 137 := row_sound 137 [31, 35, 39, 34, 47, 37, 67, 60] (by decide +kernel)
private theorem r139 : GoodRow 139 := row_sound 139 [31, 36, 37, 45, 38, 34, 58, 69] (by decide +kernel)
private theorem r149 : GoodRow 149 := row_sound 149 [34, 36, 39, 35, 61, 58, 51, 41, 74] (by decide +kernel)
private theorem r151 : GoodRow 151 := row_sound 151 [34, 39, 41, 48, 47, 44, 65, 75] (by decide +kernel)
private theorem r157 : GoodRow 157 := row_sound 157 [35, 40, 38, 45, 51, 44, 78, 64] (by decide +kernel)
private theorem r163 : GoodRow 163 := row_sound 163 [37, 42, 38, 46, 57, 54, 72, 81] (by decide +kernel)
private theorem r167 : GoodRow 167 := row_sound 167 [38, 43, 40, 46, 53, 47, 74, 78, 67] (by decide +kernel)
private theorem r173 : GoodRow 173 := row_sound 173 [39, 41, 43, 40, 53, 58, 76, 86] (by decide +kernel)
private theorem r179 : GoodRow 179 := row_sound 179 [40, 43, 44, 45, 52, 60, 89, 79, 66] (by decide +kernel)
private theorem r181 : GoodRow 181 := row_sound 181 [41, 46, 44, 51, 50, 61, 90, 77, 89] (by decide +kernel)
private theorem r191 : GoodRow 191 := row_sound 191 [43, 47, 45, 46, 48, 63, 55, 95, 84] (by decide +kernel)
private theorem r193 : GoodRow 193 := row_sound 193 [43, 50, 47, 45, 63, 55, 86, 85] (by decide +kernel)
private theorem r197 : GoodRow 197 := row_sound 197 [44, 51, 52, 50, 60, 63, 87, 96, 92] (by decide +kernel)
private theorem r199 : GoodRow 199 := row_sound 199 [45, 46, 51, 48, 47, 65, 98, 88, 83] (by decide +kernel)
private theorem r211 : GoodRow 211 := row_sound 211 [47, 50, 53, 52, 51, 75, 99, 96, 93] (by decide +kernel)
private theorem r223 : GoodRow 223 := row_sound 223 [50, 53, 51, 62, 56, 71, 55, 100, 99] (by decide +kernel)
private theorem r227 : GoodRow 227 := row_sound 227 [51, 55, 59, 53, 60, 78, 112, 95, 109] (by decide +kernel)
private theorem r229 : GoodRow 229 := row_sound 229 [51, 57, 54, 53, 55, 75, 110, 96] (by decide +kernel)
private theorem r233 : GoodRow 233 := row_sound 233 [52, 53, 58, 55, 54, 79, 110, 103, 106] (by decide +kernel)
private theorem r239 : GoodRow 239 := row_sound 239 [54, 57, 59, 60, 58, 68, 81, 119, 106] (by decide +kernel)
private theorem r241 : GoodRow 241 := row_sound 241 [54, 55, 56, 60, 57, 81, 69, 120, 107] (by decide +kernel)
private theorem r251 : GoodRow 251 := row_sound 251 [56, 65, 62, 68, 80, 73, 72, 106, 125] (by decide +kernel)
private theorem r257 : GoodRow 257 := row_sound 257 [58, 59, 64, 61, 60, 85, 74, 127, 114] (by decide +kernel)
private theorem r263 : GoodRow 263 := row_sound 263 [59, 68, 65, 71, 84, 79, 94, 129, 112] (by decide +kernel)
private theorem r269 : GoodRow 269 := row_sound 269 [60, 63, 67, 74, 65, 92, 112, 134, 129] (by decide +kernel)
private theorem r271 : GoodRow 271 := row_sound 271 [61, 70, 67, 73, 87, 72, 112, 74, 135] (by decide +kernel)
private theorem r277 : GoodRow 277 := row_sound 277 [62, 67, 72, 63, 65, 121, 94, 138, 113] (by decide +kernel)
private theorem r281 : GoodRow 281 := row_sound 281 [63, 65, 64, 70, 67, 95, 123, 80, 140] (by decide +kernel)
private theorem r283 : GoodRow 283 := row_sound 283 [63, 69, 66, 70, 71, 97, 84, 137, 125] (by decide +kernel)
private theorem r293 : GoodRow 293 := row_sound 293 [66, 67, 68, 75, 71, 96, 88, 146, 130] (by decide +kernel)
private theorem r307 : GoodRow 307 := row_sound 307 [69, 72, 75, 70, 79, 86, 99, 151, 129] (by decide +kernel)
private theorem r311 : GoodRow 311 := row_sound 311 [70, 76, 77, 73, 75, 104, 93, 155, 138, 151] (by decide +kernel)
private theorem r313 : GoodRow 313 := row_sound 313 [70, 81, 75, 87, 83, 79, 156, 108, 139] (by decide +kernel)
private theorem r317 : GoodRow 317 := row_sound 317 [71, 82, 75, 89, 107, 81, 142, 97, 139] (by decide +kernel)
private theorem r331 : GoodRow 331 := row_sound 331 [74, 77, 80, 82, 83, 92, 113, 148, 140] (by decide +kernel)
private theorem r337 : GoodRow 337 := row_sound 337 [75, 81, 78, 84, 82, 80, 111, 162, 141] (by decide +kernel)
private theorem small_primes : ∀x:Fin 344,29 ≤ x.val → x.val.Prime → x.val∈([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337]:List ℕ) := by decide +kernel
private theorem finite_good {p : ℕ} (prime : p.Prime) (lo : 29 ≤ p) (hi : p ≤ 343) : GoodRow p := by
  have mem:=small_primes (⟨p,by omega⟩:Fin 344) lo prime
  change p∈([29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337]:List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r29
  · exact r31
  · exact r37
  · exact r41
  · exact r43
  · exact r47
  · exact r53
  · exact r59
  · exact r61
  · exact r67
  · exact r71
  · exact r73
  · exact r79
  · exact r83
  · exact r89
  · exact r97
  · exact r101
  · exact r103
  · exact r107
  · exact r109
  · exact r113
  · exact r127
  · exact r131
  · exact r137
  · exact r139
  · exact r149
  · exact r151
  · exact r157
  · exact r163
  · exact r167
  · exact r173
  · exact r179
  · exact r181
  · exact r191
  · exact r193
  · exact r197
  · exact r199
  · exact r211
  · exact r223
  · exact r227
  · exact r229
  · exact r233
  · exact r239
  · exact r241
  · exact r251
  · exact r257
  · exact r263
  · exact r269
  · exact r271
  · exact r277
  · exact r281
  · exact r283
  · exact r293
  · exact r307
  · exact r311
  · exact r313
  · exact r317
  · exact r331
  · exact r337
theorem finite_primes {p : ℕ} [NeZero p] (prime : p.Prime) (lo : 29 ≤ p) (hi : p ≤ 343)
    (S : Finset (Fin p)) (size : S.card=3) :
    ∃C:Finset (Fin p),Packed S C ∧ 2*p ≤ 9*C.card := by
  apply from_normalized prime (by omega) 2 9 _ S size
  intro t nz nonOne
  have zero : (0:Fin p).val=0 := rfl
  have one : (1:Fin p).val=1 := by change 1%p=1;exact Nat.mod_eq_of_lt (by omega)
  have t0 : t.val≠0 := fun h=> nz (Fin.ext (by omega))
  have t1 : t.val≠1 := fun h=> nonOne (Fin.ext (by omega))
  have large:2 ≤ t.val:=by omega
  obtain ⟨v,test⟩:=finite_good prime lo hi t.val t.isLt large
  exact from_scale lo t v large test
end ToroidalPrimeTriples
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalPrimeTriples
theorem from_unit {p : ℕ} [NeZero p] (a b : ℕ)
    (good:∀t:Fin p,t≠0 → t≠1 → ∃C:Finset (Fin p),Packed ({0,1,t}:Finset (Fin p)) C ∧ a*p ≤ b*C.card)
    (x y z:Fin p) (xz:x≠z) (yz:y≠z) (hu:IsUnit (y-x)) :
    ∃C:Finset (Fin p),Packed ({x,y,z}:Finset (Fin p)) C ∧ a*p ≤ b*C.card := by
  classical
  obtain ⟨u,unit⟩:=hu
  let e : Fin p ≃+ Fin p := {
    toFun := fun i=>(u:Fin p)*i
    invFun := fun i=>(↑(u⁻¹):Fin p)*i
    left_inv := fun i=> by dsimp;rw [←mul_assoc,Units.inv_mul,one_mul]
    right_inv := fun i=> by dsimp;rw [←mul_assoc,Units.mul_inv,one_mul]
    map_add' := fun i j=> mul_add .. }
  have e1 : e 1=y-x := by change (u:Fin p)*1=_;rwa [mul_one]
  let t:=e.symm (z-x)
  have et:e t=z-x:=e.apply_symm_apply _
  have tn:t≠0:=by
    intro h
    exact xz.symm (sub_eq_zero.mp (et.symm.trans ((congrArg e h).trans (map_zero e))))
  have t1:t≠1:=by
    intro h
    exact yz.symm (sub_left_inj.mp (et.symm.trans ((congrArg e h).trans e1)))
  obtain ⟨C,ok,room⟩:=good t tn t1
  refine ⟨C.map e.toEmbedding,?_,by simpa only [card_map] using room⟩
  have normalize (s:Fin p) (hs:s∈({x,y,z}:Finset _)) : e.symm (s-x)∈({0,1,t}:Finset _) := by
    rcases mem_insert.mp hs with rfl|hs
    · simp
    rcases mem_insert.mp hs with rfl|hs
    · rw [←e1,e.symm_apply_apply]
      simp
    · rw [mem_singleton.mp hs]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  intro X hX Y hY s hs v hv meet
  obtain ⟨i,hi,rfl⟩:=mem_map.mp hX
  obtain ⟨j,hj,rfl⟩:=mem_map.mp hY
  change e i+s=e j+v at meet
  have same : e i+(s-x)=e j+(v-x) := by linear_combination (norm:=abel) meet
  have pull:=congrArg e.symm same
  simp only [map_add,e.symm_apply_apply] at pull
  exact congrArg e (ok i hi j hj _ (normalize s hs) _ (normalize v hv) pull)
private def multipliers : ℕ → List ℕ
  | 33 => [22, 25, 24, 23, 19, 17]
  | 121 => [94, 93, 92, 90, 84, 87, 65, 71]
  | 143 => [110, 111, 109, 107, 103, 96, 83, 79]
  | _ => []
private def covers (p:ℕ) : Bool :=
  (List.range p).all (fun t => decide (t<2) || (multipliers p).any (fun v => decide (works p t v)))
private theorem masks (p:ℕ) (cases:p=33 ∨ p=121 ∨ p=143) : covers p=true := by
  rcases cases with rfl|rfl|rfl <;> decide +kernel
theorem small_unit {p:ℕ} [NeZero p] (cases:p=33 ∨ p=121 ∨ p=143)
    (x y z:Fin p) (xz:x≠z) (yz:y≠z) (hu:IsUnit (y-x)) :
    ∃C:Finset (Fin p),Packed ({x,y,z}:Finset (Fin p)) C ∧ 2*p ≤ 9*C.card := by
  have large : 29 ≤ p := by omega
  apply from_unit 2 9 _ x y z xz yz hu
  intro t zero one
  have zval : (0:Fin p).val=0 := rfl
  have oval : (1:Fin p).val=1 := by change 1%p=1; exact Nat.mod_eq_of_lt (by omega)
  have h0 : t.val≠0 := fun e=> zero (Fin.ext (by omega))
  have h1 : t.val≠1 := fun e=> one (Fin.ext (by omega))
  have ht:2 ≤ t.val:=by omega
  have cert := List.all_eq_true.mp (masks p cases) t.val (List.mem_range.mpr t.isLt)
  have hit : (multipliers p).any (fun v=> decide (works p t.val v))=true := by simpa [show ¬t.val<2 by omega] using cert
  obtain ⟨v,_,hv⟩:=List.any_eq_true.mp hit
  exact from_scale large t v ht (of_decide_eq_true hv)
end ToroidalEleven
namespace ToroidalEleven
open Finset ToroidalFourLarge
open Fin.NatCast Fin.CommRing
private theorem unit_if {p q:ℕ} [NeZero p] [NeZero q] (pp:p.Prime) (pq:q.Prime)
    (x y:Fin (p*q)) (a:¬x.val≡y.val [MOD p]) (b:¬x.val≡y.val [MOD q]) : IsUnit (y-x) := by
  let d:=y-x
  have indiv (t:ℕ) [NeZero t] (dvd:t∣p*q) (ne:¬x.val≡y.val [MOD t]) : ¬t∣d.val := by
    intro hit
    let π:=ToroidalMixedGeometry.reduction (n:=p*q) (d:=t) dvd
    have z:π d=0:=Fin.ext (Nat.mod_eq_zero_of_dvd hit)
    have eq:π y=π x:=sub_eq_zero.mp ((map_sub π y x).symm.trans z)
    exact ne (congrArg Fin.val eq.symm)
  have cop : d.val.Coprime (p*q) :=
    (pp.coprime_iff_not_dvd.mpr (indiv p (dvd_mul_right p q) a)).symm.mul_right
      (pq.coprime_iff_not_dvd.mpr (indiv q (dvd_mul_left q p) b)).symm
  apply (isUnit_map_iff (ZMod.finEquiv (p*q)) _).mp
  have e : ((d.val:ℕ):Fin (p*q))=d := Fin.ext (Nat.mod_eq_of_lt d.isLt)
  change IsUnit ((ZMod.finEquiv (p*q)) d)
  rw [←e,map_natCast]
  exact (ZMod.isUnit_iff_coprime _ _).mpr cop
theorem unit_edge {p q:ℕ} [NeZero p] [NeZero q] (pp:p.Prime) (pq:q.Prime)
    {S:Finset (Fin (p*q))} (prim:Primitive S) :
    ∃x∈S,∃y∈S,IsUnit (y-x) := by
  have d1:=prim p (dvd_mul_right p q) pp.one_lt
  push_neg at d1
  obtain ⟨x,hx,y,hy,diff⟩:=d1
  by_contra! no
  have force (i:Fin (p*q)) (hi:i∈S) (j:Fin (p*q)) (hj:j∈S)
      (ne:¬i.val≡j.val [MOD p]) : i.val≡j.val [MOD q] := by
    by_contra other
    exact no i hi j hj (unit_if pp pq i j ne other)
  have same:=force x hx y hy diff
  have all (i:Fin (p*q)) (hi:i∈S) : i.val≡x.val [MOD q] := by
    by_cases ne:i.val≡x.val [MOD p]
    · have d:¬i.val≡y.val [MOD p]:=fun h=> diff (ne.symm.trans h)
      exact (force i hi y hy d).trans same.symm
    · exact force i hi x hx ne
  exact prim q (dvd_mul_left q p) pq.one_lt (fun i hi j hj=>(all i hi).trans (all j hj).symm)
theorem small_primitive {n:ℕ} [NeZero n] (small:n=33 ∨ n=121 ∨ n=143)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) :
    ∃C:Finset (Fin n),Packed S C ∧ 4*n ≤ 19*C.card := by
  have edge : ∃x∈S,∃y∈S,IsUnit (y-x) := by
    rcases small with rfl|rfl|rfl
    · exact unit_edge (p:=3) (q:=11) (by decide) (by decide) prim
    · exact unit_edge (p:=11) (q:=11) (by decide) (by decide) prim
    · exact unit_edge (p:=11) (q:=13) (by decide) (by decide) prim
  obtain ⟨x,hx,y,hy,unit⟩:=edge
  have np:1 < n:=by omega
  letI : Nontrivial (Fin n) := by rcases small with rfl|rfl|rfl <;> infer_instance
  have xy : x≠y := fun h=> unit.ne_zero (sub_eq_zero.mpr h.symm)
  have third : ∃z∈S,z≠x ∧ z≠y := by
    by_contra! no
    have sub:S⊆({x,y}:Finset _):=by
      intro z hz
      by_cases eq:z=x
      · simp [eq]
      · simp [no z hz eq]
    have le:=card_le_card sub
    simp [size,xy] at le
  obtain ⟨z,hz,zx,zy⟩:=third
  have eq:S=({x,y,z}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl <;> assumption
    · simp [size,xy,zx.symm,zy.symm]
  obtain ⟨C,ok,room⟩:=small_unit small x y z zx.symm zy.symm unit
  exact ⟨C,eq ▸ ok,by omega⟩
end ToroidalEleven
namespace ToroidalThreeFree
open Finset ToroidalFourLarge ToroidalEleven
open Fin.NatCast Fin.CommRing
private def layout (n t : ℕ) : List ℕ × ℕ × ℕ :=
  match n with
  | 35 =>
    if t∈([2, 34]:List ℕ) then ([0, 3, 6, 9, 12, 15, 18, 21], 2396745, 4793490)
    else if t∈([3, 33]:List ℕ) then ([0, 4, 8, 12, 16, 20, 24, 28], 286331153, 572662306)
    else if t∈([4, 32]:List ℕ) then ([0, 2, 7, 9, 14, 16, 21, 23], 10568325, 21136650)
    else if t∈([5, 31]:List ℕ) then ([0, 2, 8, 10, 16, 18, 24, 26], 84215045, 168430090)
    else if t∈([6, 30]:List ℕ) then ([0, 2, 4, 11, 13, 15, 22, 24], 21014549, 42029098)
    else if t∈([7, 29]:List ℕ) then ([0, 2, 4, 12, 14, 16, 24, 26], 83972117, 167944234)
    else if t∈([8, 28]:List ℕ) then ([0, 2, 4, 6, 15, 17, 19, 21], 2785365, 5570730)
    else if t∈([9, 27]:List ℕ) then ([0, 2, 4, 6, 16, 18, 20, 22], 5570645, 11141290)
    else if t∈([10, 26]:List ℕ) then ([0, 2, 4, 6, 8, 19, 21, 23], 11010389, 22020778)
    else if t∈([11, 25]:List ℕ) then ([0, 2, 4, 6, 9, 18, 21, 23], 10748501, 21497002)
    else if t∈([12, 24]:List ℕ) then ([0, 2, 5, 9, 15, 18, 22, 31], 2151973413, 4303946826)
    else if t∈([13, 23]:List ℕ) then ([0, 2, 4, 6, 9, 11, 20, 30], 1074793045, 2149586090)
    else if t∈([14, 22]:List ℕ) then ([0, 2, 4, 6, 9, 12, 29, 32], 4831842901, 9663685802)
    else if t∈([15, 21]:List ℕ) then ([0, 2, 4, 6, 8, 10, 13, 32], 4294976853, 8589953706)
    else ([0, 2, 4, 6, 8, 10, 12, 14], 21845, 43690)
  | _ => ([], 0, 0)
private abbrev starts (n t : ℕ) : List ℕ := (layout n t).1
private def centers {n:ℕ} [NeZero n] (t:Fin n) : Finset (Fin n) :=
  ((starts n t.val).map (fun x:ℕ=>(⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩:Fin n))).toFinset
private def shade {n:ℕ} (t x:Fin n) : ℕ :=
  let m := (layout n t.val).2
  if m.1.testBit x.val then 0 else if m.2.testBit x.val then 1 else 2
private def tested {n:ℕ} [NeZero n] (t:Fin n) : Prop :=
  (starts n t.val).all (fun q =>
    let x:Fin n := ⟨q%n,Nat.mod_lt _ (NeZero.pos n)⟩
    (shade t x == 0) && ((shade t (x+1) == 1) && (shade t (x+t) == 2))) = true ∧
  4*n ≤ 19*(centers t).card
private instance {n:ℕ} [NeZero n] (t:Fin n) : Decidable (tested t) := by
  unfold tested
  infer_instance
private theorem sound {n:ℕ} [NeZero n] (t:Fin n) (ok:tested t) :
    Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card := by
  have good {x:Fin n} (hx:x∈centers t) :
      shade t x=0 ∧ shade t (x+1)=1 ∧ shade t (x+t)=2 := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    have test:=(List.all_eq_true.mp ok.1) q hq
    simpa only [Bool.and_eq_true,beq_iff_eq] using test
  refine ⟨?_,ok.2⟩
  intro x hx y hy a ha b hb eq
  have left:=good hx
  have right:=good hy
  have same:=congrArg (shade t) eq
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact add_right_cancel eq | simp only [add_zero,left.1,left.2.1,left.2.2,right.1,right.2.1,right.2.2] at same <;> omega
private def certificate (n:ℕ) [NeZero n] : Prop :=
  ∀t:Fin n,t≠0 → t≠1 → Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card
private theorem at35 : certificate 35 := by
  intro t nt0 nt1
  apply sound
  revert nt0 nt1
  fin_cases t <;> decide +kernel
theorem small35 (S:Finset (Fin 35)) (size:S.card=3) (prim:Primitive S) :
    ∃C:Finset (Fin 35),Packed S C ∧ 4*35 ≤ 19*C.card := by
  obtain ⟨x,hx,y,hy,unit⟩:=unit_edge (p:=5) (q:=7) (by decide) (by decide) prim
  have xy : x≠y := fun h=> unit.ne_zero (sub_eq_zero.mpr h.symm)
  have third : ∃z∈S,z≠x ∧ z≠y := by
    by_contra! no
    have sub:S⊆({x,y}:Finset _):=by
      intro z hz
      by_cases eq:z=x
      · simp [eq]
      · simp [no z hz eq]
    have le:=card_le_card sub
    simp [size,xy] at le
  obtain ⟨z,hz,zx,zy⟩:=third
  have eq:S=({x,y,z}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> assumption
    · simp [size,xy,zx.symm,zy.symm]
  obtain ⟨C,ok,room⟩:=from_unit 4 19 (fun t h0 h1=>⟨centers t,at35 t h0 h1⟩) x y z zx.symm zy.symm unit
  exact ⟨C,eq ▸ ok,room⟩
end ToroidalThreeFree
namespace ToroidalFive
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost ToroidalFiveCost
open ToroidalEleven (Primitive)
open ToroidalPrimeLane (stride pos code high low)
def Strict (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬Bad11 S → ¬(All10 S ∧ HasOrder S 5) →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Strict m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (good:¬ Bad11 S) (no5:¬(All10 S ∧ HasOrder S 5)) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no5' : ¬(All10 A ∧ HasOrder A 5) := by
    rintro ⟨all,u,hu,v,hv,edge⟩
    apply no5
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · refine ⟨_,mem u hu,_,mem v hv,?_⟩
      rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) good' no5'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
theorem by_primitive
    (caseP:∀n:ℕ, n.Coprime 21 → (∀m < n,m.Coprime 21 → Strict m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬Bad11 S → ¬(All10 S ∧ HasOrder S 5) →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,n.Coprime 21 → Strict n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst S size no bad
    by_cases prim:Primitive S
    · exact caseP n good ih S prim size no bad
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    have inherited : m.Coprime 21 := good.coprime_dvd_left (eq ▸ dvd_mul_right m d)
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small inherited) S size no bad (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalFive
namespace ToroidalFive
open Finset ToroidalFourLarge
variable {G Q:Type*} [Fintype G] [Fintype Q] [AddCommGroup G] [AddCommGroup Q] [DecidableEq G] [DecidableEq Q]
private abbrev Idx (L:ℕ) := Fin (L-1) ⊕ Fin (L/2)
private def layer {L:ℕ} : Idx L → ℕ
  | .inl i => i.val
  | .inr i => 2*i.val
private def kind {L:ℕ} : Idx L → Fin 3
  | .inl i => if i.val%2=0 then 0 else 2
  | .inr _ => 1
private def parity (k:Fin 3) : ℕ := ![0,0,1] k
private def offs (k:Fin 3) : ℕ := ![0,2,1] k
private def adv (j:Fin 3) : ℕ := ![0,0,1] j
private def digit (k j:Fin 3) : ℕ := ![(![0,1,3] : Fin 3→ℕ), ![2,3,0], ![1,2,4]] k j
private theorem nine :
    Function.Injective (fun ij:Fin 3×Fin 3=>
      ((parity ij.1+adv ij.2)%2,digit ij.1 ij.2)) := by decide +kernel
private theorem bounded (k j:Fin 3) : digit k j<5 := by revert k j;decide
private theorem par {L:ℕ} (i:Idx L) : (layer i)%2=parity (kind i) := by
  rcases i with i|i
  · by_cases h:i.val%2=0 <;> simp [layer,kind,parity,h] <;> omega
  · simp [layer,kind,parity]
private theorem restore {L:ℕ} (i j:Idx L) (idx:layer i=layer j) (typ:kind i=kind j) : i=j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (Fin.ext idx)
  · simp only [kind] at typ
    split at typ <;> contradiction
  · simp only [kind] at typ
    split at typ <;> contradiction
  · apply congrArg Sum.inr
    apply Fin.ext
    change 2*i.val=2*j.val at idx
    omega
theorem five_path (π:G→+Q) (onto:Function.Surjective π) (g t:G) (ker:π g=0)
    (ord:addOrderOf g=5) (long:4 ≤ addOrderOf (π t)) :
    ∃P:Finset G,Packed ({0,g,t}:Finset G) P ∧ 4*(5*Fintype.card Q) ≤ 19*P.card := by
  classical
  let d:=π t
  let L:=addOrderOf d
  let H:=AddSubgroup.zmultiples d
  let Z:=Q ⧸ H
  let q:Q→+Z:=QuotientAddGroup.mk' H
  letI:Fintype Z:=Fintype.ofFinite _
  letI:Fintype H:=Fintype.ofFinite _
  let rep (z:Z):G:=(onto z.out).choose
  have hr (z:Z):π (rep z)=z.out:=(onto z.out).choose_spec
  have hq (z:Z):q z.out=z:=Quotient.out_eq' z
  have zero:q d=0:=(QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples d)
  have coord {z z':Z} {i j:ℕ} (hi:i < L) (hj:j < L) (eq:z.out+i•d=z'.out+j•d) : z=z' ∧ i=j := by
    have h:=congrArg q eq
    simp only [map_add,map_nsmul,hq,zero,nsmul_zero,add_zero] at h
    subst z'
    exact ⟨rfl,nsmul_injOn_Iio_addOrderOf hi hj (add_left_cancel eq)⟩
  let w:=t-3•g
  have pw:π w=d:=by simp [w,d,ker]
  let mark : Fin 3→G := ![0,g,t]
  let loc (z:Z×Idx L):G:=rep z.1+layer z.2 • w+offs (kind z.2) • g
  have digits (k j:Fin 3) : offs k • g+mark j = adv j • w + digit k j • g := by
    have fifth : (5:ℕ)•g=0:=addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
    fin_cases k <;> fin_cases j <;> simp [offs,mark,adv,digit,w] <;>
      first | (abel <;> done) |
        calc _ = (5:ℕ) • g + (t-3•g) := by abel
             _ = _ := by rw [fifth,zero_add]
  have repr (z:Z×Idx L) (j:Fin 3) :
      loc z+mark j = rep z.1+(layer z.2+adv j) • w+digit (kind z.2) j • g := by
    rw [add_nsmul]
    dsimp only [loc]
    rw [add_assoc (rep z.1+layer z.2 • w),digits]
    abel
  have step (i:Idx L) (j:Fin 3) : layer i+adv j < L := by
    have cap:adv j ≤ 1:=by revert j;decide
    rcases i with i|i <;> have h:=i.isLt <;> dsimp only [layer] <;> omega
  have unique (x y:Z×Idx L) (j h:Fin 3) (hit:loc x+mark j=loc y+mark h) : x=y := by
    rw [repr,repr] at hit
    have eq:=congrArg π hit
    simp only [map_add,map_nsmul,hr,pw,ker,nsmul_zero,add_zero] at eq
    obtain ⟨rz,idx⟩:=coord (step ..) (step ..) eq
    rw [rz,idx] at hit
    have digitEq := nsmul_injOn_Iio_addOrderOf (by rw [ord];exact bounded (kind x.2) j)
      (by rw [ord];exact bounded (kind y.2) h) (add_left_cancel hit)
    have pm : (parity (kind x.2)+adv j)%2=(parity (kind y.2)+adv h)%2 := by
      rw [←par,←par,Nat.mod_add_mod,Nat.mod_add_mod,idx]
    have both : (kind x.2,j)=(kind y.2,h) := nine (Prod.ext pm digitEq)
    have jj := congrArg Prod.snd both
    have kk := congrArg Prod.fst both
    have layerEq : layer x.2=layer y.2 := by change j=h at jj;rw [jj] at idx;omega
    exact Prod.ext rz (restore _ _ layerEq kk)
  let C:=univ.image loc
  have inj : Function.Injective loc := fun x y e=> unique x y 0 0 (congrArg (·+mark 0) e)
  have sites (x:G) (hx:x∈({0,g,t}:Finset G)) : ∃j,mark j=x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  refine ⟨C,?_,?_⟩
  · intro a ha b hb u hu v hv hit
    obtain ⟨x,_,rfl⟩:=mem_image.mp ha
    obtain ⟨y,_,rfl⟩:=mem_image.mp hb
    obtain ⟨j,rfl⟩:=sites u hu
    obtain ⟨h,rfl⟩:=sites v hv
    exact congrArg loc (unique x y j h hit)
  · have card : C.card=Fintype.card Z*((L-1)+L/2) := by
      simp only [C,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Idx]
    have total:Fintype.card Q=Fintype.card Z*L := by
      rw [Fintype.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s:=H)),Fintype.card_prod]
      congr 1
      change Fintype.card (AddSubgroup.zmultiples d)=addOrderOf d
      rw [←Nat.card_eq_fintype_card,Nat.card_zmultiples]
    have Lbig:4 ≤ L:=long
    have bound:20*L ≤ 19*((L-1)+L/2):=by omega
    rw [card,total]
    calc 4*(5*(Fintype.card Z*L))=Fintype.card Z*(20*L) := by ring
         _ ≤ Fintype.card Z*(19*((L-1)+L/2)) := Nat.mul_le_mul_left _ bound
         _ = _ := by ring
end ToroidalFive
namespace ToroidalFive
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalFiveCost
theorem five_edge {n:ℕ} [NeZero n] (three:¬3∣n) (S:Finset (Fin n)) (size:S.card=3)
    (edge:HasOrder S 5) (outside:¬ All10 S) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  classical
  obtain ⟨v,hv,u,hu,ord⟩:=edge
  have dvd:5∣n:=by simpa only [ord,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=v-u)
  obtain ⟨m,rfl⟩:=dvd
  have nz:=NeZero.pos (5*m)
  letI : NeZero m:=⟨by omega⟩
  let π:=ToroidalMixedGeometry.reduction (n:=5*m) (d:=m) (dvd_mul_left ..)
  have uv:u≠v:=by rintro rfl;rw [sub_self,addOrderOf_zero] at ord;omega
  have kill:(5:ℕ)•(v-u)=0:=addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
  have eq:π v=π u:=Fin.ext (((ToroidalEleven.kill_iff 5 v u).mp kill).mul_left_cancel' (by decide : (5:ℕ)≠0))
  have third : ∃t∈S,t≠u ∧ t≠v := by
    by_contra! no
    have sub:S⊆({u,v}:Finset _) := by
      intro z hz
      by_cases h:z=u
      · simp [h]
      · simp [no z hz h]
    have room:=card_le_card sub
    simp [size,uv] at room
  obtain ⟨t,ht,tu,tv⟩:=third
  have shape : ({u,v,t}:Finset _)=S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [size,uv,tu.symm,tv.symm])
  have far : (2:ℕ) • π (t-u)≠0 := by
    intro hit
    rw [map_sub,nsmul_sub,sub_eq_zero] at hit
    have same (z:Fin (5*m)) (hz:z∈S) : (2:ℕ) • π z=2 • π u := by
      rw [←shape] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · rfl
      · rw [eq]
      · exact hit
    apply outside
    intro x hx y hy
    exact ToroidalEleven.lift_kill (q:=5) (m:=m) 2 x y (by
      change (2:ℕ)•(π x-π y)=0
      rw [nsmul_sub,sub_eq_zero,same x hx,same y hy])
  let L:=addOrderOf (π (t-u))
  have pos:0 < L:=addOrderOf_pos _
  have div:L∣m:=by simpa only [L,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=π (t-u))
  have notwo:¬L∣2:=fun h=> far (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have no3:L≠3:=fun h=> three ((h ▸ div).trans (dvd_mul_left m 5))
  have long:4 ≤ L:=by
    by_contra! small
    interval_cases L <;> first | omega | exact notwo (by decide)
  have onto:Function.Surjective π:=by
    intro z
    exact ⟨⟨z.val,by have := z.isLt;omega⟩,Fin.ext (Nat.mod_eq_of_lt z.isLt)⟩
  obtain ⟨P,pk,room⟩:=five_path π onto (v-u) (t-u) (by rw [map_sub,eq,sub_self]) ord long
  exact ⟨P,shape ▸ ToroidalTripleRough.displace u v t P pk,by simpa using room⟩
end ToroidalFive
namespace ToroidalFive
open Finset ToroidalFourLarge
open ToroidalEleven (Primitive)
open ToroidalMixedPowerCost (HasOrder)
open scoped Classical
theorem order_cases {n q:ℕ} (side:n.Coprime 21) (div:q∣n) (lo:2 ≤ q) (five:q≠5) : 2∣q ∨ 8 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have three : ¬3∣q := fun d=>(by decide : ¬ Nat.Coprime 3 21) (side.coprime_dvd_left (d.trans div))
  have seven : ¬7∣q := fun d=>(by decide : ¬ Nat.Coprime 7 21) (side.coprime_dvd_left (d.trans div))
  interval_cases q <;> norm_num at *
theorem pair_region {n:ℕ} [NeZero n] (side:n.Coprime 21) {a b:Fin n} (ne:a≠b)
    (five:addOrderOf (b-a)≠5) (R:Finset (Fin n)) :
    ∃ P⊆R,4*R.card ≤ 9*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div : addOrderOf d∣n := by simpa using addOrderOf_dvd_card (x:=d)
  have one : addOrderOf d≠1 := fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have pos:=addOrderOf_pos d
  have either := order_cases side div (by omega) five
  have select : ∃P⊆R,4*R.card ≤ 9*P.card ∧ ∀x∈P,x+d∉P := by
    rcases either with even|long
    · obtain ⟨P,sub,bound,ok⟩:=ToroidalSixSparse.pairHalf d even R
      exact ⟨P,sub,by omega,ok⟩
    · exact ToroidalFixedLong.pairRegion 4 (by decide) d long R
  obtain ⟨P,sub,bound,apart⟩:=select
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
private theorem double_case {n a : ℕ} [NeZero n] (side:n.Coprime 21) (π:Fin n→+Fin (2^a))
    (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) (no:¬ HasOrder S 5) :
    ∃ P : Finset (Fin n),Packed S P ∧ 2*n ≤ 9*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨C,_,cap,pk⟩:=ToroidalDyadicTriple.power_pack (S.image π) univ (card_pos.mp (by omega))
  simp only [two,card_univ,Fintype.card_fin] at cap
  have cap2 : 1*2^a ≤ 2*C.card := by simpa using cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ 2^a*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have half : n ≤ 2*V.card := by simpa using ToroidalMixedGeometry.density (by positivity) cap2 vp
  have bad : addOrderOf (v-u)≠5 := fun h=> no ⟨v,hv,u,hu,h⟩
  obtain ⟨P,inV,room,pair⟩:=pair_region side ne bad V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
theorem primitive_even_no5 {n:ℕ} [NeZero n] (good:n.Coprime 21) (even:2∣n)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) (no:¬HasOrder S 5) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  let π:=ToroidalMixedGeometry.reduction (n:=n) (d:=2) even
  have lower : 1<(S.image π).card := by
    by_contra! one
    apply prim 2 even (by decide)
    intro x hx y hy
    exact congrArg Fin.val (card_le_one.mp one _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy))
  have upper: (S.image π).card ≤ 2 := by simpa using card_le_univ (S.image π)
  obtain ⟨P,ok,room⟩:=double_case (a:=1) good π S size (by omega) no
  exact ⟨P,ok,by omega⟩
end ToroidalFive
namespace ToroidalFive
open Finset ToroidalFourLarge ToroidalEleven
open Fin.NatCast Fin.CommRing
private def starts (n t : ℕ) : List ℕ :=
  match n with
  | 25 =>
    if t ∈ ([2, 3, 7, 11, 15, 19, 23, 24] : List ℕ) then [0, 4, 8, 12, 16, 20]
    else if t ∈ ([4, 5, 13, 21, 22] : List ℕ) then [0, 2, 8, 10, 16, 18]
    else if t ∈ ([6, 9, 17, 20] : List ℕ) then [0, 3, 7, 10, 14, 21]
    else if t ∈ ([12, 14] : List ℕ) then [0, 2, 4, 6, 8, 10]
    else if t ∈ ([10, 16] : List ℕ) then [0, 2, 5, 7, 13, 19]
    else [0, 2, 5, 11, 14, 16]
  | 55 =>
    if t ∈ ([2, 3, 7, 8, 12, 16, 17, 21, 25, 26, 30, 31, 35, 39, 40, 44, 48, 49, 53, 54] : List ℕ) then [0, 4, 9, 13, 18, 22, 27, 32, 36, 41, 45, 50]
    else if t ∈ ([11, 15, 19, 20, 24, 28, 32, 36, 37, 41, 45] : List ℕ) then [0, 4, 8, 12, 21, 25, 29, 33, 38, 42, 46, 50]
    else if t ∈ ([6, 10, 14, 18, 22, 34, 38, 42, 46, 50] : List ℕ) then [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44]
    else if t ∈ ([4, 13, 27, 29, 43, 52] : List ℕ) then [0, 2, 9, 11, 16, 18, 25, 32, 34, 41, 48, 50]
    else if t ∈ ([5, 9, 47, 51] : List ℕ) then [0, 3, 6, 16, 19, 22, 29, 32, 35, 42, 45, 48]
    else [0, 3, 8, 11, 16, 21, 24, 29, 37, 42, 45, 50]
  | _ => []
private def centers {n:ℕ} [NeZero n] (t:Fin n) : Finset (Fin n) :=
  ((starts n t.val).map (fun x:ℕ=>(⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩:Fin n))).toFinset
private def tested {n:ℕ} [NeZero n] (t:Fin n) : Prop :=
  let U:Finset (Fin n × Fin n):= centers t ×ˢ ({0,1,t}:Finset (Fin n))
  (U.image (fun q=> q.1+q.2)).card=U.card ∧ 4*n ≤ 19*(centers t).card
private instance {n:ℕ} [NeZero n] (t:Fin n) : Decidable (tested t) := by
  unfold tested
  infer_instance
private theorem sound {n:ℕ} [NeZero n] (t:Fin n) (ok:tested t) :
    Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card := by
  refine ⟨?_,ok.2⟩
  intro x hx y hy a ha b hb e
  have eq : (x,a)=(y,b) := (card_image_iff.mp ok.1)
    (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hy,hb⟩) e
  exact congrArg Prod.fst eq
private def certificate (n:ℕ) [NeZero n] : Prop :=
  ∀t:Fin n,t≠0 → t≠1 → Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card
private theorem v25_2 : tested (2:Fin 25) := by decide +kernel
private theorem v25_3 : tested (3:Fin 25) := by decide +kernel
private theorem v25_4 : tested (4:Fin 25) := by decide +kernel
private theorem v25_5 : tested (5:Fin 25) := by decide +kernel
private theorem v25_6 : tested (6:Fin 25) := by decide +kernel
private theorem v25_7 : tested (7:Fin 25) := by decide +kernel
private theorem v25_8 : tested (8:Fin 25) := by decide +kernel
private theorem v25_9 : tested (9:Fin 25) := by decide +kernel
private theorem v25_10 : tested (10:Fin 25) := by decide +kernel
private theorem v25_11 : tested (11:Fin 25) := by decide +kernel
private theorem v25_12 : tested (12:Fin 25) := by decide +kernel
private theorem v25_13 : tested (13:Fin 25) := by decide +kernel
private theorem v25_14 : tested (14:Fin 25) := by decide +kernel
private theorem v25_15 : tested (15:Fin 25) := by decide +kernel
private theorem v25_16 : tested (16:Fin 25) := by decide +kernel
private theorem v25_17 : tested (17:Fin 25) := by decide +kernel
private theorem v25_18 : tested (18:Fin 25) := by decide +kernel
private theorem v25_19 : tested (19:Fin 25) := by decide +kernel
private theorem v25_20 : tested (20:Fin 25) := by decide +kernel
private theorem v25_21 : tested (21:Fin 25) := by decide +kernel
private theorem v25_22 : tested (22:Fin 25) := by decide +kernel
private theorem v25_23 : tested (23:Fin 25) := by decide +kernel
private theorem v25_24 : tested (24:Fin 25) := by decide +kernel
private theorem at25 : certificate 25 := by
  intro t nt0 nt1
  apply sound
  fin_cases t
  · exact (nt0 rfl).elim
  · exact (nt1 rfl).elim
  · exact v25_2
  · exact v25_3
  · exact v25_4
  · exact v25_5
  · exact v25_6
  · exact v25_7
  · exact v25_8
  · exact v25_9
  · exact v25_10
  · exact v25_11
  · exact v25_12
  · exact v25_13
  · exact v25_14
  · exact v25_15
  · exact v25_16
  · exact v25_17
  · exact v25_18
  · exact v25_19
  · exact v25_20
  · exact v25_21
  · exact v25_22
  · exact v25_23
  · exact v25_24
private theorem v55_2 : tested (2:Fin 55) := by decide +kernel
private theorem v55_3 : tested (3:Fin 55) := by decide +kernel
private theorem v55_4 : tested (4:Fin 55) := by decide +kernel
private theorem v55_5 : tested (5:Fin 55) := by decide +kernel
private theorem v55_6 : tested (6:Fin 55) := by decide +kernel
private theorem v55_7 : tested (7:Fin 55) := by decide +kernel
private theorem v55_8 : tested (8:Fin 55) := by decide +kernel
private theorem v55_9 : tested (9:Fin 55) := by decide +kernel
private theorem v55_10 : tested (10:Fin 55) := by decide +kernel
private theorem v55_11 : tested (11:Fin 55) := by decide +kernel
private theorem v55_12 : tested (12:Fin 55) := by decide +kernel
private theorem v55_13 : tested (13:Fin 55) := by decide +kernel
private theorem v55_14 : tested (14:Fin 55) := by decide +kernel
private theorem v55_15 : tested (15:Fin 55) := by decide +kernel
private theorem v55_16 : tested (16:Fin 55) := by decide +kernel
private theorem v55_17 : tested (17:Fin 55) := by decide +kernel
private theorem v55_18 : tested (18:Fin 55) := by decide +kernel
private theorem v55_19 : tested (19:Fin 55) := by decide +kernel
private theorem v55_20 : tested (20:Fin 55) := by decide +kernel
private theorem v55_21 : tested (21:Fin 55) := by decide +kernel
private theorem v55_22 : tested (22:Fin 55) := by decide +kernel
private theorem v55_23 : tested (23:Fin 55) := by decide +kernel
private theorem v55_24 : tested (24:Fin 55) := by decide +kernel
private theorem v55_25 : tested (25:Fin 55) := by decide +kernel
private theorem v55_26 : tested (26:Fin 55) := by decide +kernel
private theorem v55_27 : tested (27:Fin 55) := by decide +kernel
private theorem v55_28 : tested (28:Fin 55) := by decide +kernel
private theorem v55_29 : tested (29:Fin 55) := by decide +kernel
private theorem v55_30 : tested (30:Fin 55) := by decide +kernel
private theorem v55_31 : tested (31:Fin 55) := by decide +kernel
private theorem v55_32 : tested (32:Fin 55) := by decide +kernel
private theorem v55_33 : tested (33:Fin 55) := by decide +kernel
private theorem v55_34 : tested (34:Fin 55) := by decide +kernel
private theorem v55_35 : tested (35:Fin 55) := by decide +kernel
private theorem v55_36 : tested (36:Fin 55) := by decide +kernel
private theorem v55_37 : tested (37:Fin 55) := by decide +kernel
private theorem v55_38 : tested (38:Fin 55) := by decide +kernel
private theorem v55_39 : tested (39:Fin 55) := by decide +kernel
private theorem v55_40 : tested (40:Fin 55) := by decide +kernel
private theorem v55_41 : tested (41:Fin 55) := by decide +kernel
private theorem v55_42 : tested (42:Fin 55) := by decide +kernel
private theorem v55_43 : tested (43:Fin 55) := by decide +kernel
private theorem v55_44 : tested (44:Fin 55) := by decide +kernel
private theorem v55_45 : tested (45:Fin 55) := by decide +kernel
private theorem v55_46 : tested (46:Fin 55) := by decide +kernel
private theorem v55_47 : tested (47:Fin 55) := by decide +kernel
private theorem v55_48 : tested (48:Fin 55) := by decide +kernel
private theorem v55_49 : tested (49:Fin 55) := by decide +kernel
private theorem v55_50 : tested (50:Fin 55) := by decide +kernel
private theorem v55_51 : tested (51:Fin 55) := by decide +kernel
private theorem v55_52 : tested (52:Fin 55) := by decide +kernel
private theorem v55_53 : tested (53:Fin 55) := by decide +kernel
private theorem v55_54 : tested (54:Fin 55) := by decide +kernel
private theorem at55 : certificate 55 := by
  intro t nt0 nt1
  apply sound
  fin_cases t
  · exact (nt0 rfl).elim
  · exact (nt1 rfl).elim
  · exact v55_2
  · exact v55_3
  · exact v55_4
  · exact v55_5
  · exact v55_6
  · exact v55_7
  · exact v55_8
  · exact v55_9
  · exact v55_10
  · exact v55_11
  · exact v55_12
  · exact v55_13
  · exact v55_14
  · exact v55_15
  · exact v55_16
  · exact v55_17
  · exact v55_18
  · exact v55_19
  · exact v55_20
  · exact v55_21
  · exact v55_22
  · exact v55_23
  · exact v55_24
  · exact v55_25
  · exact v55_26
  · exact v55_27
  · exact v55_28
  · exact v55_29
  · exact v55_30
  · exact v55_31
  · exact v55_32
  · exact v55_33
  · exact v55_34
  · exact v55_35
  · exact v55_36
  · exact v55_37
  · exact v55_38
  · exact v55_39
  · exact v55_40
  · exact v55_41
  · exact v55_42
  · exact v55_43
  · exact v55_44
  · exact v55_45
  · exact v55_46
  · exact v55_47
  · exact v55_48
  · exact v55_49
  · exact v55_50
  · exact v55_51
  · exact v55_52
  · exact v55_53
  · exact v55_54
theorem small {n:ℕ} [NeZero n] (cases:n=25 ∨ n=55)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) :
    ∃C:Finset (Fin n),Packed S C ∧ 4*n ≤ 19*C.card := by
  have edge : ∃x∈S,∃y∈S,IsUnit (y-x) := by
    rcases cases with rfl|rfl
    · exact unit_edge (p:=5) (q:=5) (by decide) (by decide) prim
    · exact unit_edge (p:=5) (q:=11) (by decide) (by decide) prim
  obtain ⟨x,hx,y,hy,unit⟩:=edge
  have np:1 < n:=by omega
  letI : Nontrivial (Fin n) := by rcases cases with rfl|rfl <;> infer_instance
  have xy : x≠y := fun h=> unit.ne_zero (sub_eq_zero.mpr h.symm)
  have third : ∃z∈S,z≠x ∧ z≠y := by
    by_contra! no
    have sub:S⊆({x,y}:Finset _):=by
      intro z hz
      by_cases eq:z=x
      · simp [eq]
      · simp [no z hz eq]
    have le:=card_le_card sub
    simp [size,xy] at le
  obtain ⟨z,hz,zx,zy⟩:=third
  have eq:S=({x,y,z}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl <;> assumption
    · simp [size,xy,zx.symm,zy.symm]
  have cert : certificate n := by rcases cases with rfl|rfl; exact at25; exact at55
  obtain ⟨C,ok,room⟩:=from_unit 4 19 (fun t h0 h1=>⟨centers t,cert t h0 h1⟩) x y z zx.symm zy.symm unit
  exact ⟨C,eq ▸ ok,room⟩
end ToroidalFive
namespace ToroidalThirteen
open Finset ToroidalFourLarge
def Side (n:ℕ) : Prop :=
  ∃a b m:ℕ,n=2^a*3^b*m ∧ (m=1 ∨ 13 ≤ m.minFac)
def Base : Prop :=
  ∀ {m:ℕ} [NeZero m], Odd m → 13 ≤ m.minFac → ∀S:Finset (Fin m), S.card=3 →
    ∃P:Finset (Fin m),Packed S P ∧ 4*m ≤ 19*P.card
theorem small_prime {n q:ℕ} (side:Side n) (pr:q.Prime) (small:q<13) (div:q∣n) :
    q=2 ∨ q=3 := by
  obtain ⟨a,b,m,rfl,rough⟩:=side
  rcases pr.dvd_mul.mp div with head|base
  · rcases pr.dvd_mul.mp head with two|three
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow two))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow three))
  · rcases rough with rfl|ge
    · exact (pr.not_dvd_one base).elim
    · have le := Nat.minFac_le_of_dvd pr.two_le base
      omega
end ToroidalThirteen
namespace ToroidalPrismPacking
open Finset ToroidalFourLarge
variable {G Q : Type*} [Fintype G] [Fintype Q] [AddCommGroup G] [AddCommGroup Q]
  [DecidableEq G] [DecidableEq Q]
theorem replicate (q:G→+Q) (onto:Function.Surjective q) (S T:Finset G)
    (s0:∀x∈S,q x=0) (t0:∀x∈T,q x=0) (base:Packed S T) :
    ∃P:Finset G,Packed S P ∧ P.card=Fintype.card Q*T.card := by
  classical
  let lift (a:Q):= (onto a).choose
  have section' (a:Q): q (lift a)=a := (onto a).choose_spec
  let site (z:Q×T):=lift z.1+z.2.val
  have proj (z:Q×T):q (site z)=z.1 := by simp [site,section',t0 z.2 z.2.property]
  have inj: Function.Injective site := by
    rintro ⟨i,u⟩ ⟨j,v⟩ eq
    have labs:=congrArg q eq
    simp only [proj] at labs
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
  refine ⟨univ.image site,?_,by simp [card_image_of_injective _ inj]⟩
  intro x hx y hy a ha b hb eq
  obtain ⟨⟨i,u⟩,_,rfl⟩:=mem_image.mp hx
  obtain ⟨⟨j,v⟩,_,rfl⟩:=mem_image.mp hy
  have labs:=congrArg q eq
  simp only [map_add,proj,s0 a ha,s0 b hb,add_zero] at labs
  subst j
  change lift i+u.val+a=lift i+v.val+b at eq
  rw [add_assoc,add_assoc] at eq
  have same := base u u.property v v.property a ha b hb (add_left_cancel eq)
  exact congrArg (fun w=> lift i+w) same
theorem antipodes {d:G} (ord:addOrderOf d=2) (S:Finset G)
    (none : ¬∃x∈S,∃y∈S,addOrderOf (x-y)=2) : Packed S ({0,d}:Finset G) := by
  intro x hx y hy a ha b hb eq
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact False.elim (none ⟨a,ha,b,hb,by
      rw [show a-b=y by linear_combination (norm:=abel) eq]; exact ord⟩)
  · exact False.elim (none ⟨b,hb,a,ha,by
      rw [show b-a=x by linear_combination (norm:=abel) -eq]; exact ord⟩)
  · rfl
theorem quotient_card (g:G) :
    let H:=AddSubgroup.zmultiples g
    Nat.card G=Nat.card (G ⧸ H)*addOrderOf g := by
  classical
  let H:=AddSubgroup.zmultiples g
  rw [←Nat.card_zmultiples g]
  simpa only [Nat.card_prod] using Nat.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s:=H))
end ToroidalPrismPacking
namespace ToroidalPrismPacking
open Finset ToroidalFourLarge
open scoped Classical
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
theorem with_three_normalized (g t:G) (ord:addOrderOf g=3) :
    let S : Finset G := {0,g,t}
    ∃P:Finset G,Packed S P ∧ (if (∃x∈S,∃y∈S,addOrderOf (x-y)=2)
      then 2*Fintype.card G ≤ 12*P.card else 2*Fintype.card G ≤ 9*P.card) := by
  classical
  let S:Finset G:={0,g,t}
  let H:=AddSubgroup.zmultiples g
  let Q:=G ⧸ H
  letI : Fintype Q := Fintype.ofFinite _
  let π:G→+Q:=QuotientAddGroup.mk' H
  have onto:Function.Surjective π:=QuotientAddGroup.mk'_surjective H
  have qg:π g=0:=(QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples g)
  have countG : Fintype.card G=Fintype.card Q*3 := by
    simpa only [Nat.card_eq_fintype_card,ord] using quotient_card g
  have non:g≠0:=fun h=> by simpa [h] using ord
  have asym:g≠-g:=by
    intro eq
    have kill:(2:ℕ)•g=0:=by rw [two_nsmul];linear_combination (norm:=abel) eq
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    rw [ord] at dvd
    omega
  let L:=addOrderOf (π t)
  have lp:0 < L:=addOrderOf_pos _
  change ∃P:Finset G,Packed S P ∧ _
  by_cases one:L=1
  · have qt:π t=0:=AddMonoid.addOrderOf_eq_one_iff.mp one
    have flat (x) (hx:x∈S) : π x=0 := by
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [qg,qt]
    obtain ⟨P,pk,ct⟩:=replicate π onto S {0} flat (by simp) (by
      intro x hx y hy _ _ _ _ _;simp only [mem_singleton] at hx hy;exact hx.trans hy.symm)
    simp only [card_singleton,mul_one] at ct
    exact ⟨P,pk,by split <;> omega⟩
  obtain ⟨P,pk,count⟩:=ToroidalTripleRough.split_triple π onto g t qg non asym (by change 1 < L;omega)
  change L*P.card=(L-1)*Fintype.card Q at count
  by_cases two:L=2
  · rw [two] at count
    simp only [Nat.reduceSub,one_mul] at count
    by_cases anti:∃x∈S,∃y∈S,addOrderOf (x-y)=2
    · exact ⟨P,pk,by rw [if_pos anti];omega⟩
    let J:=AddSubgroup.zmultiples (π t)
    let Z:=Q ⧸ J
    letI : Fintype Z := Fintype.ofFinite _
    let q:Q→+Z:=QuotientAddGroup.mk' J
    let e:G→+Z:=q.comp π
    have full:Function.Surjective e:=(QuotientAddGroup.mk'_surjective J).comp onto
    have order2 : addOrderOf (π t)=2 := two
    have countQ:Fintype.card Q=Fintype.card Z*2:=by
      simpa only [Nat.card_eq_fintype_card,order2] using quotient_card (π t)
    have et:e t=0:=(QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
    have eg:e g=0:=by change q (π g)=0;rw [qg,map_zero]
    let d := (3:ℕ)•t
    have twice : (2:ℕ)•π t=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [order2])
    have inH : (2:ℕ)•t∈H:=(QuotientAddGroup.eq_zero_iff _).mp (by rw [←twice];exact map_nsmul π 2 t)
    obtain ⟨k,hk⟩:=AddSubgroup.mem_zmultiples_iff.mp inH
    have tors:(3:ℕ)•g=0:=addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ord])
    have killed:(2:ℕ)•d=0:=by
      change (2:ℕ)•((3:ℕ)•t)=0
      rw [smul_comm,←hk,smul_comm,tors,smul_zero]
    have step:π d=π t:=by
      change π ((2+1:ℕ)•t)=π t
      rw [map_nsmul,add_nsmul,twice,one_nsmul,zero_add]
    have dn:d≠0:=by
      intro eq;rw [eq,map_zero] at step
      have o:=AddMonoid.addOrderOf_eq_one_iff.mpr step.symm
      exact one o
    have ordD:addOrderOf d=2:=by
      have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed
      have le := Nat.le_of_dvd (by decide : 0<2) dvd
      have pos:=addOrderOf_pos d
      have ne:addOrderOf d≠1:=fun h=> dn (AddMonoid.addOrderOf_eq_one_iff.mp h)
      omega
    have sf (x) (hx:x∈S) : e x=0:=by
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [et,eg]
    have tf (x) (hx:x∈({0,d}:Finset G)) : e x=0:=by
      rcases mem_insert.mp hx with rfl|hd
      · exact map_zero _
      · rw [mem_singleton.mp hd];change e ((3:ℕ)•t)=0;rw [map_nsmul,et,nsmul_zero]
    obtain ⟨C,ok,ct⟩:=replicate e full S {0,d} sf tf (antipodes ordD S anti)
    have card2 : ({0,d}:Finset G).card=2 := by simp [dn.symm]
    rw [card2] at ct
    exact ⟨C,ok,by rw [if_neg anti];omega⟩
  · have high:3 ≤ L:=by omega
    have arith:2*L ≤ 3*(L-1):=by omega
    have mul:=Nat.mul_le_mul_right (Fintype.card Q) arith
    have scaled:L*(2*Fintype.card Q) ≤ L*(3*P.card):=by nlinarith only [count,mul]
    have cap:=Nat.le_of_mul_le_mul_left scaled lp
    exact ⟨P,pk,by split <;> omega⟩
end ToroidalPrismPacking
namespace ToroidalPrismPacking
open Finset ToroidalFourLarge ToroidalMixedPowerCost
open scoped Classical
theorem with_three {n:ℕ} [NeZero n] (S:Finset (Fin n)) (sz:S.card=3)
    (edge:HasOrder S 3) :
    ∃P:Finset (Fin n),Packed S P ∧ (if HasOrder S 2 then 2*n ≤ 12*P.card else 2*n ≤ 9*P.card) := by
  classical
  obtain ⟨b,hb,a,ha,ord⟩:=edge
  have ab:a≠b:=by intro eq;rw [eq,sub_self,addOrderOf_zero] at ord;omega
  have third:∃t∈S,t≠a ∧ t≠b := by
    by_contra! no
    have sub:S⊆({a,b}:Finset _) := by
      intro x hx
      by_cases eq:x=a
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (no x hx eq)))
    have le:=card_le_card sub
    simp [ab,sz] at le
  obtain ⟨t,ht,ta,tb⟩:=third
  have shaped:S=({a,b,t}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp [sz,ab,ta.symm,tb.symm]
  let U : Finset (Fin n) := {0,b-a,t-a}
  have take (x:Fin n) (hx:x∈S) : x-a∈U := by
    rw [shaped] at hx
    simp only [U,mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl <;> simp
  have give (x:Fin n) (hx:x∈U) : x+a∈S := by
    rw [shaped]
    simp only [U,mem_insert,mem_singleton] at hx ⊢
    rcases hx with rfl|rfl|rfl <;> simp
  have equiv : (∃x∈U,∃y∈U,addOrderOf (x-y)=2) ↔ HasOrder S 2 := by
    constructor
    · rintro ⟨x,hx,y,hy,ord⟩
      exact ⟨x+a,give x hx,y+a,give y hy,by rwa [add_sub_add_right_eq_sub]⟩
    · rintro ⟨x,hx,y,hy,ord⟩
      exact ⟨x-a,take x hx,y-a,take y hy,by simpa only [sub_sub_sub_cancel_right] using ord⟩
  obtain ⟨P,ok,cap⟩:=with_three_normalized (b-a) (t-a) ord
  have enough : (if HasOrder S 2 then 2*n ≤ 12*P.card else 2*n ≤ 9*P.card) := by
    split at cap
    · rename_i h
      simpa only [if_pos (equiv.mp h),Fintype.card_fin] using cap
    · rename_i no
      simpa only [if_neg (fun h=> no (equiv.mpr h)),Fintype.card_fin] using cap
  refine ⟨P,?_,enough⟩
  intro x hx y hy s hs v hv eq
  exact ok x hx y hy _ (take s hs) _ (take v hv) (by linear_combination (norm:=abel) eq)
end ToroidalPrismPacking
namespace ToroidalThirteen
open Finset ToroidalFourLarge ToroidalMixedPowerCost
theorem pull_ratio {n d u v:ℕ} [NeZero n] [NeZero d] (π:Fin n→+Fin d) (S:Finset (Fin n))
    (inj:Set.InjOn π S) (C:Finset (Fin d)) (pk:Packed (S.image π) C) (cap:u*d ≤ v*C.card) :
    ∃P:Finset (Fin n),Packed S P ∧ u*n ≤ v*P.card := by
  obtain ⟨P,_,count,clean⟩:=ToroidalLocalOrder.pullback π S univ C inj pk
  simp only [card_univ,Fintype.card_fin] at count
  exact ⟨P,clean,ToroidalMixedGeometry.density (NeZero.pos d) cap count⟩
private def TripleBound (m:ℕ) [NeZero m] : Prop := ∀S:Finset (Fin m),S.card=3 →
    ∃P:Finset (Fin m),Packed S P ∧ 4*m ≤ 19*P.card
end ToroidalThirteen
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost
theorem odd_three {n:ℕ} [NeZero n] (odd:Odd n) (S:Finset (Fin n)) (size:S.card=3)
    (edge:HasOrder S 3) : ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  obtain ⟨P,ok,room⟩:=ToroidalPrismPacking.with_three S size edge
  have no : ¬HasOrder S 2 := by
    rintro ⟨u,_,v,_,h⟩
    have dvd : addOrderOf (u-v)∣n := by simpa using addOrderOf_dvd_card (x:=u-v)
    exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr (h ▸ dvd))
  rw [if_neg no] at room
  exact ⟨P,ok,by omega⟩
theorem drop_prime {m q:ℕ} [NeZero m] [NeZero q] (prime:q.Prime) (cases:q=3 ∨ q=11)
    (odd:Odd m) (sharp:Sharp m) (S:Finset (Fin (q*m))) (size:S.card=3)
    (prim:Primitive S) (no:¬HasOrder S q) :
    ∃P:Finset (Fin (q*m)),Packed S P ∧ 4*(q*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=q*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra diff
    have kill := lift_kill (q:=q) (m:=m) 1 x y (by change (1:ℕ) • (π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have div:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have one : addOrderOf (x-y)≠1 := fun h=> diff (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime prime).mp div).resolve_left one⟩
  have card: (S.image π).card=3 := (card_image_of_injOn inj).trans size
  by_cases bad:Bad11 (S.image π)
  · have all (x:Fin (q*m)) (hx:x∈S) (y:Fin (q*m)) (hy:y∈S) : (q*11) • (x-y)=0 :=
      lift_kill 11 x y (bad.1 _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy))
    have div:=exponent_dvd prim _ all
    have small : m∣11:=Nat.dvd_of_mul_dvd_mul_left (NeZero.pos q) div
    have le:=card_le_univ (S.image π)
    rw [Fintype.card_fin,card] at le
    have m11:m=11 := ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp small).resolve_left (by omega)
    apply small_primitive _ S size prim
    rcases cases with h|h <;> rw [h,m11] <;> decide
  · have pack : ∃C:Finset (Fin m), Packed (S.image π) C ∧ 4*m ≤ 19*C.card := by
      by_cases edge:HasOrder (S.image π) 3
      · exact odd_three odd _ card edge
      · exact sharp _ card edge bad
    obtain ⟨C,clean,cap⟩:=pack
    exact ToroidalThirteen.pull_ratio π S inj C clean cap
end ToroidalEleven
namespace ToroidalEleven
open Finset ToroidalFourLarge
open ToroidalMixedPowerCost (HasOrder)
open scoped Classical
theorem order_cases {n q:ℕ} (side:n.Coprime 35) (div:q∣n) (lo:2 ≤ q) (three:q≠3) : 2∣q ∨ 8 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have five : ¬5∣q := fun d=>(by decide : ¬ Nat.Coprime 5 35) (side.coprime_dvd_left (d.trans div))
  have seven : ¬7∣q := fun d=>(by decide : ¬ Nat.Coprime 7 35) (side.coprime_dvd_left (d.trans div))
  interval_cases q <;> norm_num at *
theorem pair_region {n:ℕ} [NeZero n] (side:n.Coprime 35) {a b:Fin n} (ne:a≠b)
    (three:addOrderOf (b-a)≠3) (R:Finset (Fin n)) :
    ∃ P⊆R,4*R.card ≤ 9*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div : addOrderOf d∣n := by simpa using addOrderOf_dvd_card (x:=d)
  have one : addOrderOf d≠1 := fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have pos:=addOrderOf_pos d
  have either := order_cases side div (by omega) three
  have select : ∃P⊆R,4*R.card ≤ 9*P.card ∧ ∀x∈P,x+d∉P := by
    rcases either with even|long
    · obtain ⟨P,sub,bound,ok⟩:=ToroidalSixSparse.pairHalf d even R
      exact ⟨P,sub,by omega,ok⟩
    · exact ToroidalFixedLong.pairRegion 4 (by decide) d long R
  obtain ⟨P,sub,bound,apart⟩:=select
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
private theorem double_case {n a : ℕ} [NeZero n] (side:n.Coprime 35) (π:Fin n→+Fin (2^a))
    (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) (no:¬ HasOrder S 3) :
    ∃ P : Finset (Fin n),Packed S P ∧ 2*n ≤ 9*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨C,_,cap,pk⟩:=ToroidalDyadicTriple.power_pack (S.image π) univ (card_pos.mp (by omega))
  simp only [two,card_univ,Fintype.card_fin] at cap
  have cap2 : 1*2^a ≤ 2*C.card := by simpa using cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ 2^a*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have half : n ≤ 2*V.card := by simpa using ToroidalMixedGeometry.density (by positivity) cap2 vp
  have bad : addOrderOf (v-u)≠3 := fun h=> no ⟨v,hv,u,hu,h⟩
  obtain ⟨P,inV,room,pair⟩:=pair_region side ne bad V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
theorem primitive_even {n:ℕ} [NeZero n] (good:n.Coprime 35) (even:2∣n)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) (no:¬HasOrder S 3) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  let π:=ToroidalMixedGeometry.reduction (n:=n) (d:=2) even
  have lower : 1<(S.image π).card := by
    by_contra! one
    apply prim 2 even (by decide)
    intro x hx y hy
    exact congrArg Fin.val (card_le_one.mp one _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy))
  have upper: (S.image π).card ≤ 2 := by simpa using card_le_univ (S.image π)
  obtain ⟨P,ok,room⟩:=double_case (a:=1) good π S size (by omega) no
  exact ⟨P,ok,by omega⟩
end ToroidalEleven
namespace ToroidalEleven
open Finset ToroidalFourLarge
variable {G Q:Type*} [Fintype G] [Fintype Q] [AddCommGroup G] [AddCommGroup Q]
  [DecidableEq G] [DecidableEq Q]
private def digit (z:Fin 3×Fin 3) : ℕ := 2*z.1.val + ![0,1,6] z.2
private theorem digit_inj : Function.Injective digit := by decide +kernel
private theorem digit_lt (z:Fin 3×Fin 3) : digit z<11 := by revert z;decide +kernel
theorem thick_path (π:G→+Q) (onto:Function.Surjective π) (g t:G) (ker:π g=0)
    (ord:addOrderOf g=11) (long:5 ≤ addOrderOf (π t)) :
    ∃P:Finset G,Packed ({0,g,t}:Finset G) P ∧ 4*(11*Fintype.card Q) ≤ 19*P.card := by
  classical
  let w:=t-6•g
  let row (z:Fin 3×Fin 3) : ℕ := if z.2=2 then 1 else 0
  let letter (z:Fin 3×Fin 3) := digit z • g
  let phase (i:Fin 3) := (2*i.val)•g
  let mark : Fin 3→G := ![0,g,t]
  let site (z:Fin 3×Fin 3) := row z • w+letter z
  have narrow (z) : row z ≤ 1 := by dsimp [row];split <;> decide
  have zero (z) : π (letter z)=0 := by simp [letter,map_nsmul,ker]
  have inject : Function.Injective letter := by
    intro i j eq
    apply digit_inj
    exact nsmul_injOn_Iio_addOrderOf (by rw [ord];exact digit_lt i) (by rw [ord];exact digit_lt j) eq
  have pw : π w=π t := by simp [w,ker]
  have order : 1< addOrderOf (π w) := by rw [pw];omega
  obtain ⟨C,packed,count⟩:=ToroidalTripleRough.path_pack π onto w row narrow letter zero inject order
  rw [pw] at count
  have formula (i j:Fin 3) : site (i,j)=phase i + mark j := by
    fin_cases j <;> simp [site,row,letter,digit,phase,mark,w,add_nsmul] <;> abel
  have site_inj : Function.Injective site := by
    intro u v eq
    change row u • w+letter u=row v • w+letter v at eq
    have proj:=congrArg π eq
    simp only [map_add,map_nsmul,zero,add_zero] at proj
    have rowEq : row u=row v := nsmul_injOn_Iio_addOrderOf (lt_of_le_of_lt (narrow u) order)
      (lt_of_le_of_lt (narrow v) order) proj
    rw [rowEq] at eq
    exact inject (add_left_cancel eq)
  let place (z:G×Fin 3) := z.1+phase z.2
  let D:=C ×ˢ (univ:Finset (Fin 3))
  have member (i j:Fin 3) : site (i,j)∈univ.image site := mem_image_of_mem _ (mem_univ _)
  have eqCenter {c d:G} (hc:c∈C) (hd:d∈C) (i j k l:Fin 3)
      (eq:(c+phase i)+mark j=(d+phase k)+mark l) : c=d ∧ i=k := by
    have eq':c+site (i,j)=d+site (k,l) := by simpa only [formula,←add_assoc] using eq
    have same:=packed c hc d hd _ (member i j) _ (member k l) eq'
    subst d
    exact ⟨rfl,congrArg Prod.fst (site_inj (add_left_cancel eq'))⟩
  have pinj : Set.InjOn place (D:Set _) := by
    rintro ⟨c,i⟩ hci ⟨d,k⟩ hdk eq
    have h:=eqCenter (mem_product.mp hci).1 (mem_product.mp hdk).1 i 0 k 0
      (congrArg (·+mark 0) eq)
    exact Prod.ext h.1 h.2
  have inside (x:G) (hx:x∈({0,g,t}:Finset G)) : ∃j,mark j=x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  refine ⟨D.image place,?_,?_⟩
  · intro x hx y hy a ha b hb eq
    obtain ⟨⟨c,i⟩,hci,rfl⟩:=mem_image.mp hx
    obtain ⟨⟨d,k⟩,hdk,rfl⟩:=mem_image.mp hy
    obtain ⟨j,rfl⟩:=inside a ha
    obtain ⟨l,rfl⟩:=inside b hb
    obtain ⟨rfl,rfl⟩:=eqCenter (mem_product.mp hci).1 (mem_product.mp hdk).1 i j k l eq
    rfl
  · rw [card_image_of_injOn pinj,show D.card=C.card*3 by simp [D]]
    have step : 44*addOrderOf (π t) ≤ 57*(addOrderOf (π t)-1) := by omega
    have h:=Nat.mul_le_mul_right (Fintype.card Q) step
    have eq:57*((addOrderOf (π t)-1)*Fintype.card Q)=57*(addOrderOf (π t)*C.card) :=
      congrArg (57*·) count.symm
    have scale : addOrderOf (π t)*(4*(11*Fintype.card Q)) ≤ addOrderOf (π t)*(19*(C.card*3)) := by
      calc
        _ = 44*addOrderOf (π t)*Fintype.card Q := by ring
        _ ≤ _ := h
        _ = 57*((addOrderOf (π t)-1)*Fintype.card Q) := by ring
        _ = _ := eq
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left scale (by omega)
end ToroidalEleven
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalMixedPowerCost
theorem eleven_edge {m:ℕ} [NeZero m] (large : 1 < m) (odd:Odd m) (three:¬3∣m)
    (S:Finset (Fin (11*m))) (size:S.card=3) (prim:Primitive S) (edge:HasOrder S 11) :
    ∃P:Finset (Fin (11*m)),Packed S P ∧ 4*(11*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=11*m) (d:=m) (dvd_mul_left ..)
  obtain ⟨y,hy,x,hx,order⟩:=edge
  have xy:x≠y:=by rintro rfl;rw [sub_self,addOrderOf_zero] at order;omega
  have kill:(11:ℕ) • (y-x)=0:=addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq order)
  have same : π y=π x := Fin.ext (((kill_iff 11 y x).mp kill).mul_left_cancel' (by decide : (11:ℕ)≠0))
  have ext : ∃t∈S,π t≠π x := by
    by_contra! flat
    exact prim m (dvd_mul_left ..) large (fun u hu v hv=> congrArg Fin.val ((flat u hu).trans (flat v hv).symm))
  obtain ⟨t,ht,neq⟩:=ext
  have xt:x≠t:=fun e=> neq (e ▸ rfl)
  have yt:y≠t:=fun e=> neq (e ▸ same)
  have shape : ({x,y,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> assumption) (by simp [size,xy,xt,yt])
  have gap:π (t-x)≠0 := by rw [map_sub];exact sub_ne_zero.mpr neq
  let L:=addOrderOf (π (t-x))
  have dvd:L∣m:=by simpa [L] using addOrderOf_dvd_card (x:=π (t-x))
  have ne1:L≠1:=fun h=> gap (AddMonoid.addOrderOf_eq_one_iff.mp h)
  have even:¬2∣m:=Nat.not_even_iff_odd.mpr odd ∘ even_iff_two_dvd.mpr
  have pos:0 < L:=addOrderOf_pos _
  have long : 5 ≤ L := by
    by_contra! top
    interval_cases L <;> first | omega | exact even dvd | exact three dvd | exact even ((by decide : 2∣4).trans dvd)
  have onto : Function.Surjective π := by
    intro v
    exact ⟨⟨v.val,by have := v.isLt;omega⟩,Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩
  obtain ⟨C,ok,room⟩:=thick_path π onto (y-x) (t-x) (by rw [map_sub,same,sub_self]) order long
  exact ⟨C,shape ▸ ToroidalTripleRough.displace x y t C ok,by simpa using room⟩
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
namespace ToroidalElevenFiber
open Finset ToroidalElevenCost
open scoped Classical
abbrev Board (m:ℕ) := Fin (11*m)
variable {m:ℕ} [NeZero m]
abbrev digit (x:Board m) : Fin 11 := (finProdFinEquiv.symm x).1
abbrev residue (x:Board m) : Fin m := (finProdFinEquiv.symm x).2
def lane (i:Fin m) : Fin 11 ↪ Board m where
  toFun j := finProdFinEquiv (j,i)
  inj' x y h := (Prod.mk.inj (finProdFinEquiv.injective h)).1
theorem undo (x:Board m) : lane (residue x) (digit x)=x :=
  finProdFinEquiv.apply_symm_apply x
private theorem base_eq {x y:Board m} (kill:(11:ℕ) • (x-y)=0) : residue x=residue y := by
  rw [nsmul_sub,sub_eq_zero] at kill
  have nval (k:ℕ) (z:Board m) : (k • z).val=(k*z.val)%(11*m) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,Fin.val_add,ih,Nat.succ_mul k z.val,Nat.mod_add_mod]
  have mod : 11*x.val ≡ 11*y.val [MOD 11*m] :=
    (nval 11 x).symm.trans ((congrArg Fin.val kill).trans (nval 11 y))
  exact Fin.ext (mod.mul_left_cancel' (by decide : 11≠0))
theorem common {S:Finset (Board m)} (non:S.Nonempty) (all:All11 S) :
    ∃i:Fin m,∀x∈S,residue x=i := by
  obtain ⟨z,hz⟩:=non
  exact ⟨residue z,fun x hx=> base_eq (all x hx z hz)⟩
theorem images {S:Finset (Board m)} {i:Fin m} (same:∀z∈S,residue z=i) :
    (S.image digit).map (lane i)=S ∧ (S.image digit).card=S.card := by
  have e:(S.image digit).map (lane i)=S := by
    ext z
    constructor
    · intro hz
      obtain ⟨_,ht,rfl⟩:=mem_map.mp hz
      obtain ⟨y,hy,rfl⟩:=mem_image.mp ht
      rwa [←same y hy,undo]
    · intro hz
      exact mem_map.mpr ⟨digit z,mem_image_of_mem _ hz,by rw [←same z hz,undo]⟩
  exact ⟨e,by simpa only [card_map] using congrArg Finset.card e⟩
end ToroidalElevenFiber
namespace ToroidalElevenCost
open Finset
theorem dvd_of_all11 {n:ℕ} [NeZero n] (S:Finset (Fin n)) (all:All11 S) (sz:2 ≤ S.card) :
    11∣n := by
  obtain ⟨x,hx,y,hy,ne⟩:=one_lt_card.mp (by omega : 1 < S.card)
  have div:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr (all x hx y hy)
  have nz:addOrderOf (x-y)≠1 := fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
  have eq:=((Nat.dvd_prime (by decide : Nat.Prime 11)).mp div).resolve_left nz
  simpa only [←eq,Fintype.card_fin,Nat.card_eq_fintype_card] using (addOrderOf_dvd_card (x:=x-y))
end ToroidalElevenCost
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalElevenCost
private def starts (d:Fin 11) : Finset (Fin 11) := {0,3*d,6*d}
private def test (S:Finset (Fin 11)) (d:Fin 11) : Prop :=
  Packed S (starts d) ∧ 3≤(starts d).card
private instance (S:Finset (Fin 11)) (d:Fin 11) : Decidable (test S d) := by
  unfold test Packed
  infer_instance
private theorem steps : ∀d:Fin 11,d≠0 → test ({0,d,d+d}:Finset (Fin 11)) d := by decide +kernel
theorem good_eleven (S:Finset (Fin 11)) (three:S.card=3) (good:¬Bad11 S) :
    ∃P:Finset (Fin 11),Packed S P ∧ 4*11 ≤ 19*P.card := by
  have all : All11 S := by
    intro x hx y hy
    simpa using (card_nsmul_eq_zero' (x:=x-y))
  have ap : Progression S := by
    by_contra no
    exact good ⟨all,no⟩
  obtain ⟨x,hx,y,hy,z,hz,ne,e⟩:=ap
  have xy:x≠y:=by rintro rfl;exact ne (add_left_cancel e).symm
  have yz:y≠z:=by rintro rfl;exact ne (add_right_cancel e)
  let d:=y-x
  have mapped:z-x=d+d:=by dsimp only [d];linear_combination (norm:=abel) e
  have shape : ({x,y,z}:Finset (Fin 11))=S :=
    eq_of_subset_of_card_le (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hx
      rcases mem_insert.mp hw with rfl|hw
      · exact hy
      · exact mem_singleton.mp hw ▸ hz) (by simp [three,xy,ne,yz])
  have normed (w:Fin 11) (hw:w∈S) : w-x∈({0,d,d+d}:Finset (Fin 11)) := by
    rw [←shape] at hw
    rcases mem_insert.mp hw with rfl|hw
    · simp
    rcases mem_insert.mp hw with rfl|hw
    · simp [d]
    · rw [mem_singleton.mp hw,mapped];simp
  obtain ⟨ok,sz⟩:=steps d (sub_ne_zero.mpr xy.symm)
  refine ⟨starts d,?_,by omega⟩
  intro a ha b hb s hs t ht hit
  exact ok a ha b hb _ (normed s hs) _ (normed t ht) (by linear_combination (norm:=abel) hit)
theorem bad_pack {n:ℕ} [NeZero n] (S:Finset (Fin n)) (three:S.card=3) (bad:Bad11 S) :
    ∃P:Finset (Fin n),Packed S P ∧ 2*n ≤ 11*P.card := by
  obtain ⟨m,rfl⟩:=dvd_of_all11 S bad.1 (by omega)
  have nz:m≠0 := fun h=> by have := NeZero.ne (11*m);simp [h] at this
  let : NeZero m := ⟨nz⟩
  obtain ⟨i,same⟩:=ToroidalElevenFiber.common (card_pos.mp (show 0 < S.card by omega)) bad.1
  have card := (ToroidalElevenFiber.images same).2.trans three
  obtain ⟨C,_,room,pack⟩:=ToroidalMediumPrimeCost.greedy (S.image ToroidalElevenFiber.digit) univ
    (card_pos.mp (show 0<(S.image ToroidalElevenFiber.digit).card by omega))
  simp only [card_univ,Fintype.card_fin,card] at room
  obtain ⟨P,ok,eq⟩:=ToroidalPrimeLane.equal_lane S i same C pack
  refine ⟨P,ok,?_⟩
  rw [eq]
  have low:2 ≤ C.card:=by omega
  calc 2*(11*m)=11*(2*m) := by ring
       _ ≤ 11*(C.card*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ low)
end ToroidalEleven
namespace ToroidalThirteenLane
open Finset ToroidalFourLarge
def Rough (n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q∣n → 13 ≤ q
theorem hereditary {m n:ℕ} (good:Rough n) (div:m∣n) : Rough m :=
  fun q prime small=> good q prime (small.trans div)
theorem pair_region {n:ℕ} [NeZero n] (good:Rough n) {a b:Fin n} (ne:a≠b)
    (R:Finset (Fin n)) : ∃P⊆R,6*R.card ≤ 13*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div:addOrderOf d∣n:=by simpa using addOrderOf_dvd_card (x:=d)
  have one:addOrderOf d≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have low:=good _ (Nat.minFac_prime one) ((Nat.minFac_dvd _).trans div)
  have pos:=addOrderOf_pos d
  have bound:13 ≤ addOrderOf d:=low.trans (Nat.minFac_le (by omega))
  obtain ⟨P,sub,card,apart⟩:=ToroidalFixedLong.pairRegion 6 (by decide) d (by omega) R
  refine ⟨P,sub,by simpa using card,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm:=abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm:=abel) hit]
  · exact add_right_cancel hit
theorem pair_projection {n p:ℕ} [NeZero n] [NeZero p] (gn:Rough n) (gp:Rough p)
    (π:Fin n→+Fin p) (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨i,j,ij,pairEq⟩:=card_eq_two.mp two
  obtain ⟨C,_,cap,pk'⟩:=pair_region gp ij (univ:Finset (Fin p))
  have pk:Packed (S.image π) C := pairEq ▸ pk'
  simp only [card_univ,Fintype.card_fin] at cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ p*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have first:=ToroidalMixedGeometry.density (NeZero.pos p) cap vp
  obtain ⟨P,inV,room,pair⟩:=pair_region gn ne V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
end ToroidalThirteenLane
namespace ToroidalThirteen
open Finset ToroidalFourLarge
private def menus : ℕ → List (List ℕ)
  | 13 => [[0,4,8],[0,2,4],[0,2,7],[0,3,6]]
  | 17 => [[0,4,8,12],[0,2,8,10],[0,2,4,6],[0,3,7,10]]
  | 19 => [[0,4,9,14],[0,2,9,11],[0,2,4,6]]
  | 23 => [[0,4,9,13,18],[0,2,4,6,8],[0,2,7,12,18],[0,2,4,11,13],[0,2,8,10,16]]
  | _ => []
private def centers (p:ℕ) [NeZero p] (L:List ℕ) : Finset (Fin p) :=
  (L.map (fun x:ℕ=>(⟨x%p,Nat.mod_lt _ (NeZero.pos p)⟩:Fin p))).toFinset
private def test {p:ℕ} [NeZero p] (t:Fin p) (L:List ℕ) : Prop :=
  let C:=centers p L
  Packed ({0,1,t}:Finset (Fin p)) C ∧ 4*p ≤ 19*C.card
private instance {p:ℕ} [NeZero p] (t:Fin p) (L:List ℕ) : Decidable (test t L) := by
  unfold test Packed
  infer_instance
private def covered (p:ℕ) [NeZero p] : Prop :=
  ∀t:Fin p,t≠0 → t≠1 → (menus p).any (fun L=> decide (test t L))=true
private instance (p:ℕ) [NeZero p] : Decidable (covered p) := by unfold covered;infer_instance
private theorem thirteen : covered 13 := by decide +kernel
private theorem seventeen : covered 17 := by decide +kernel
private theorem nineteen : covered 19 := by decide +kernel
private theorem twenty_three : covered 23 := by decide +kernel
theorem small_triples {p:ℕ} [NeZero p] (prime:p.Prime) (lo:13 ≤ p) (hi:p<29)
    (S:Finset (Fin p)) (size:S.card=3) : ∃C:Finset (Fin p),Packed S C ∧ 4*p ≤ 19*C.card := by
  have h : covered p := by
    interval_cases p <;> first | exact thirteen | exact seventeen | exact nineteen | exact twenty_three | norm_num at prime
  apply ToroidalPrimeTriples.from_normalized prime (by omega) 4 19 _ S size
  intro t t0 t1
  obtain ⟨L,_,ok⟩:=List.any_eq_true.mp (h t t0 t1)
  have verified : test t L := of_decide_eq_true ok
  exact ⟨centers p L,verified⟩
end ToroidalThirteen
namespace ToroidalThirteenLane
open Finset ToroidalFourLarge
open ToroidalPrimeLane (low high card_high equal_lane)
def Good (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀ S:Finset (Fin n),S.card=3 → ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem step {m p:ℕ} [NeZero m] [NeZero p] (g:Rough (m*p)) (gp:Rough p)
    (atPrime:Good p) (smaller:Good m) : Good (m*p) := by
  intro inst S size
  let π:=ToroidalMixedGeometry.reduction (n:=m*p) (d:=p) (dvd_mul_left p m)
  have ident (x:Fin (m*p)) : π x=low x := rfl
  by_cases inj:Set.InjOn π S
  · obtain ⟨C,pack,bound⟩:=atPrime (S.image π) ((card_image_of_injOn inj).trans size)
    obtain ⟨P,_,cap,ok⟩:=ToroidalLocalOrder.pullback π S univ C inj pack
    simp only [card_univ,Fintype.card_fin] at cap
    exact ⟨P,ok,ToroidalMixedGeometry.density (NeZero.pos p) bound cap⟩
  by_cases one:(S.image π).card ≤ 1
  · obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    have flat (y:Fin (m*p)) (hy:y∈S):low y=low x:=card_le_one.mp one _ (mem_image_of_mem π hy) _ (mem_image_of_mem π hx)
    have card: (S.image high).card=3 := (card_high S (low x) flat).trans size
    obtain ⟨C,ok,room⟩:=smaller (S.image high) card
    obtain ⟨P,clean,count⟩:=equal_lane S (low x) flat C ok
    refine ⟨P,clean,?_⟩
    rw [count]
    simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room
  have ne:(S.image π).card≠S.card := fun e=> inj (card_image_iff.mp e)
  have le:(S.image π).card ≤ S.card := card_image_le
  exact pair_projection g gp π S size (by omega)
theorem from_primes (prime:∀p:ℕ,p.Prime→13 ≤ p→Good p) : ∀n:ℕ,Rough n → Good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst
    by_cases zero:n=0
    · exact False.elim (NeZero.ne n zero)
    by_cases unit:n=1
    · subst n
      intro S size
      have h:=card_le_univ S
      rw [Fintype.card_fin,size] at h
      omega
    obtain ⟨p,hp,d⟩:=Nat.exists_prime_and_dvd unit
    obtain ⟨m,fact⟩:=d
    have eq:n=m*p:=fact.trans (Nat.mul_comm p m)
    have mp : 0 < m :=by
      by_contra! bad
      have m0 : m=0 := by omega
      exact zero (by simp [eq,m0])
    have lt : m < n :=by rw [fact];nlinarith only [hp.two_le,mp]
    have gprime:=hereditary good (fact ▸ dvd_mul_right p m)
    letI : NeZero m:=⟨by omega⟩
    letI : NeZero p:=⟨hp.ne_zero⟩
    have gsmall : Good m := ih m lt (hereditary good (eq ▸ dvd_mul_right m p))
    have high:=good p hp (fact ▸ dvd_mul_right p m)
    exact eq ▸ step (eq ▸ good) gprime (prime p hp high) gsmall
theorem rough_min {n:ℕ} (h:13 ≤ n.minFac) : Rough n :=
  fun _ p dvd => h.trans (Nat.minFac_le_of_dvd p.two_le dvd)
end ToroidalThirteenLane
namespace ToroidalThirteen
open Finset ToroidalFourLarge
private theorem prime_good (p:ℕ) (hp:p.Prime) (lo:13 ≤ p) : ToroidalThirteenLane.Good p := by
  intro inst S size
  by_cases hi:p<29
  · exact small_triples hp lo hi S size
  have old : ∃P:Finset (Fin p),Packed S P ∧ 2*p ≤ 9*P.card := by
    by_cases modest:p ≤ 343
    · exact ToroidalPrimeTriples.finite_primes hp (by omega) modest S size
    · have rough : 343 < p.minFac:=by rw [hp.minFac_eq];omega
      obtain ⟨P,_,room,clean⟩:=ToroidalMediumPrimeCost.triples rough S univ size
      exact ⟨P,clean,by simpa using room⟩
  obtain ⟨P,ok,room⟩:=old
  exact ⟨P,ok,by omega⟩
theorem rough_triplets {m:ℕ} [NeZero m] (rough:13 ≤ m.minFac) (S:Finset (Fin m)) (size:S.card=3) :
    ∃P:Finset (Fin m),Packed S P ∧ 4*m ≤ 19*P.card :=
  ToroidalThirteenLane.from_primes prime_good m (ToroidalThirteenLane.rough_min rough) S size
end ToroidalThirteen
namespace ToroidalEleven
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalElevenCost
private theorem odd_div {m n:ℕ} (odd:¬2∣n) (div:m∣n) : Odd m :=
  Nat.not_even_iff_odd.mp (fun h=> odd ((even_iff_two_dvd.mp h).trans div))
theorem sharp_all : ∀n:ℕ,n.Coprime 35 → Sharp n := by
  apply by_primitive
  intro n cop ih inst S prim size no3 good
  by_cases ev:2∣n
  · exact primitive_even cop ev S size prim no3
  have nz:=NeZero.pos n
  by_cases three:3∣n
  · obtain ⟨m,rfl⟩:=three
    have mp : 0 < m :=by omega
    letI : NeZero m:=⟨by omega⟩
    have dv:m∣3*m:=dvd_mul_left ..
    exact drop_prime (by decide : Nat.Prime 3) (Or.inl rfl) (odd_div ev dv)
      (ih m (by omega) (cop.coprime_dvd_left dv)) S size prim no3
  by_cases eleven:11∣n
  · obtain ⟨m,rfl⟩:=eleven
    have mp : 0 < m := by omega
    letI : NeZero m:=⟨by omega⟩
    have dv:m∣11*m:=dvd_mul_left ..
    have odd:=odd_div ev dv
    by_cases one:m=1
    · subst m
      exact good_eleven S size good
    by_cases edge:HasOrder S 11
    · exact eleven_edge (by omega) odd (fun h=> three (h.trans dv)) S size prim edge
    · exact drop_prime (by decide : Nat.Prime 11) (Or.inr rfl) odd
        (ih m (by omega) (cop.coprime_dvd_left dv)) S size prim edge
  have card:=card_le_univ S
  rw [Fintype.card_fin,size] at card
  have five : ¬5∣n := fun h=>(by decide : ¬Nat.Coprime 5 35) (cop.coprime_dvd_left h)
  have seven : ¬7∣n := fun h=>(by decide : ¬Nat.Coprime 7 35) (cop.coprime_dvd_left h)
  have lower : 13 ≤ n.minFac := by
    by_contra! top
    let q:=n.minFac
    have prime:q.Prime:=Nat.minFac_prime (by omega)
    have dvd:q∣n:=Nat.minFac_dvd n
    have hi : q<13 := top
    interval_cases q <;> first | exact ev dvd | exact three dvd | exact five dvd | exact seven dvd | exact eleven dvd | norm_num at prime
  exact ToroidalThirteen.rough_triplets lower S size
end ToroidalEleven
namespace ToroidalFive
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalFiveCost ToroidalMixedPowerCost
open ToroidalEleven (Primitive)
private theorem ten_divisor {m:ℕ} (odd:¬2∣m) (dv:m∣10) (low : 3 ≤ m) : m=5 := by
  have cap:=Nat.le_of_dvd (by decide : 0<10) dv
  interval_cases m <;> norm_num at *
private theorem drop_five {m:ℕ} [NeZero m] (odd:¬2∣m) (ind:Strict m) (S:Finset (Fin (5*m)))
    (sz:S.card=3) (prim:Primitive S) (no:¬HasOrder S 5) :
    ∃P:Finset (Fin (5*m)),Packed S P ∧ 4*(5*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=5*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra ne
    have kill:=ToroidalEleven.lift_kill (q:=5) (m:=m) 1 x y (by change (1:ℕ)•(π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have notone : addOrderOf (x-y)≠1:=fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd).resolve_left notone⟩
  have size:(S.image π).card=3:=(card_image_of_injOn inj).trans sz
  have lower:=card_le_univ (S.image π)
  rw [Fintype.card_fin,size] at lower
  have bound (k:ℕ) (all:∀ x∈S.image π,∀ y∈S.image π,k • (x-y)=0) : m∣k := by
    have dv:=ToroidalEleven.exponent_dvd prim (5*k) (fun x hx y hy=>
      ToroidalEleven.lift_kill k x y (all _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy)))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) dv
  by_cases b:Bad11 (S.image π)
  · have dm: m∣11:=bound 11 b.1
    have m11:m=11:=((Nat.dvd_prime (by decide : Nat.Prime 11)).mp dm).resolve_left (by omega)
    exact small (Or.inr (by simp [m11])) S sz prim
  by_cases e:All10 (S.image π) ∧ HasOrder (S.image π) 5
  · have m5:=ten_divisor odd (bound 10 e.1) lower
    exact small (Or.inl (by simp [m5])) S sz prim
  obtain ⟨C,pk,cap⟩:=ind (S.image π) size b e
  exact ToroidalThirteen.pull_ratio π S inj C pk cap
theorem sharp_all : ∀n:ℕ,n.Coprime 21 → Strict n := by
  apply by_primitive
  intro n cop ih inst S prim size bad exclude
  have three:¬3∣n:=fun h=>(by decide : ¬Nat.Coprime 3 21) (cop.coprime_dvd_left h)
  by_cases five:HasOrder S 5
  · exact five_edge three S size five (fun all=> exclude ⟨all,five⟩)
  by_cases ev:2∣n
  · exact primitive_even_no5 cop ev S size prim five
  by_cases dv:5∣n
  · obtain ⟨m,rfl⟩:=dv
    have nz:=NeZero.pos (5*m)
    have mp : 0 < m := by omega
    letI : NeZero m:=⟨by omega⟩
    have sub:m∣5*m:=dvd_mul_left ..
    exact drop_five (fun h=> ev (h.trans sub)) (ih m (by omega) (cop.coprime_dvd_left sub)) S size prim five
  have p5:=((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr dv).symm
  have p7:=cop.coprime_dvd_right (by decide : 7∣21)
  have part:n.Coprime 35:=p5.mul_right p7
  have no3 : ¬HasOrder S 3:=by
    rintro ⟨x,_,y,_,o⟩
    apply three
    simpa only [o,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=x-y)
  exact ToroidalEleven.sharp_all n part S size no3 bad
end ToroidalFive
namespace ToroidalSeven
open Finset ToroidalFourLarge
variable {G Q:Type*} [Fintype G] [Fintype Q] [AddCommGroup G] [AddCommGroup Q]
  [DecidableEq G] [DecidableEq Q]
private def digit (z:Fin 2×Fin 3) : ℕ := 2*z.1.val + ![0,1,4] z.2
private theorem digit_inj : Function.Injective digit := by decide +kernel
private theorem digit_lt (z:Fin 2×Fin 3) : digit z<7 := by revert z;decide +kernel
theorem seven_path (π:G→+Q) (onto:Function.Surjective π) (g t:G) (ker:π g=0)
    (ord:addOrderOf g=7) (long:4 ≤ addOrderOf (π t)) :
    ∃P:Finset G,Packed ({0,g,t}:Finset G) P ∧ 4*(7*Fintype.card Q) ≤ 19*P.card := by
  classical
  let w:=t-4•g
  let row (z:Fin 2×Fin 3) : ℕ := if z.2=2 then 1 else 0
  let letter (z:Fin 2×Fin 3) := digit z • g
  let phase (i:Fin 2) := (2*i.val)•g
  let mark : Fin 3→G := ![0,g,t]
  let site (z:Fin 2×Fin 3) := row z • w+letter z
  have narrow (z) : row z ≤ 1 := by dsimp [row];split <;> decide
  have zero (z) : π (letter z)=0 := by simp [letter,map_nsmul,ker]
  have inject : Function.Injective letter := by
    intro i j eq
    apply digit_inj
    exact nsmul_injOn_Iio_addOrderOf (by rw [ord];exact digit_lt i) (by rw [ord];exact digit_lt j) eq
  have pw : π w=π t := by simp [w,ker]
  have order : 1< addOrderOf (π w) := by rw [pw];omega
  obtain ⟨C,packed,count⟩:=ToroidalTripleRough.path_pack π onto w row narrow letter zero inject order
  rw [pw] at count
  have formula (i:Fin 2) (j:Fin 3) : site (i,j)=phase i + mark j := by
    fin_cases j <;> simp [site,row,letter,digit,phase,mark,w,add_nsmul] <;> abel
  have site_inj : Function.Injective site := by
    intro u v eq
    change row u • w+letter u=row v • w+letter v at eq
    have proj:=congrArg π eq
    simp only [map_add,map_nsmul,zero,add_zero] at proj
    have rowEq : row u=row v := nsmul_injOn_Iio_addOrderOf (lt_of_le_of_lt (narrow u) order)
      (lt_of_le_of_lt (narrow v) order) proj
    rw [rowEq] at eq
    exact inject (add_left_cancel eq)
  let place (z:G×Fin 2) := z.1+phase z.2
  let D:=C ×ˢ (univ:Finset (Fin 2))
  have member (i:Fin 2) (j:Fin 3) : site (i,j)∈univ.image site := mem_image_of_mem _ (mem_univ _)
  have eqCenter {c d:G} (hc:c∈C) (hd:d∈C) (i:Fin 2) (j:Fin 3) (k:Fin 2) (l:Fin 3)
      (eq:(c+phase i)+mark j=(d+phase k)+mark l) : c=d ∧ i=k := by
    have eq':c+site (i,j)=d+site (k,l) := by simpa only [formula,←add_assoc] using eq
    have same:=packed c hc d hd _ (member i j) _ (member k l) eq'
    subst d
    exact ⟨rfl,congrArg Prod.fst (site_inj (add_left_cancel eq'))⟩
  have pinj : Set.InjOn place (D:Set _) := by
    rintro ⟨c,i⟩ hci ⟨d,k⟩ hdk eq
    have h:=eqCenter (mem_product.mp hci).1 (mem_product.mp hdk).1 i 0 k 0
      (congrArg (·+mark 0) eq)
    exact Prod.ext h.1 h.2
  have inside (x:G) (hx:x∈({0,g,t}:Finset G)) : ∃j,mark j=x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  refine ⟨D.image place,?_,?_⟩
  · intro x hx y hy a ha b hb eq
    obtain ⟨⟨c,i⟩,hci,rfl⟩:=mem_image.mp hx
    obtain ⟨⟨d,k⟩,hdk,rfl⟩:=mem_image.mp hy
    obtain ⟨j,rfl⟩:=inside a ha
    obtain ⟨l,rfl⟩:=inside b hb
    obtain ⟨rfl,rfl⟩:=eqCenter (mem_product.mp hci).1 (mem_product.mp hdk).1 i j k l eq
    rfl
  · rw [card_image_of_injOn pinj,show D.card=C.card*2 by simp [D]]
    have step : 28*addOrderOf (π t) ≤ 38*(addOrderOf (π t)-1) := by omega
    have h:=Nat.mul_le_mul_right (Fintype.card Q) step
    have eq:38*((addOrderOf (π t)-1)*Fintype.card Q)=38*(addOrderOf (π t)*C.card) :=
      congrArg (38*·) count.symm
    have scale : addOrderOf (π t)*(4*(7*Fintype.card Q)) ≤ addOrderOf (π t)*(19*(C.card*2)) := by
      calc
        _ = 28*addOrderOf (π t)*Fintype.card Q := by ring
        _ ≤ _ := h
        _ = 38*((addOrderOf (π t)-1)*Fintype.card Q) := by ring
        _ = _ := eq
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left scale (by omega)
end ToroidalSeven
namespace ToroidalSeven
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalSevenCost
theorem seven_edge {n:ℕ} [NeZero n] (three:¬3∣n) (S:Finset (Fin n)) (size:S.card=3)
    (edge:HasOrder S 7) (outside:¬ (∀x∈S,∀y∈S,(14:ℕ) • (x-y)=0)) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  classical
  obtain ⟨v,hv,u,hu,ord⟩:=edge
  have dvd:7∣n:=by simpa only [ord,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=v-u)
  obtain ⟨m,rfl⟩:=dvd
  have nz:=NeZero.pos (7*m)
  letI : NeZero m:=⟨by omega⟩
  let π:=ToroidalMixedGeometry.reduction (n:=7*m) (d:=m) (dvd_mul_left ..)
  have uv:u≠v:=by rintro rfl;rw [sub_self,addOrderOf_zero] at ord;omega
  have kill:(7:ℕ)•(v-u)=0:=addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
  have eq:π v=π u:=Fin.ext (((ToroidalEleven.kill_iff 7 v u).mp kill).mul_left_cancel' (by decide : (7:ℕ)≠0))
  have third : ∃t∈S,t≠u ∧ t≠v := by
    by_contra! no
    have sub:S⊆({u,v}:Finset _) := by
      intro z hz
      by_cases h:z=u
      · simp [h]
      · simp [no z hz h]
    have room:=card_le_card sub
    simp [size,uv] at room
  obtain ⟨t,ht,tu,tv⟩:=third
  have shape : ({u,v,t}:Finset _)=S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [size,uv,tu.symm,tv.symm])
  have far : (2:ℕ) • π (t-u)≠0 := by
    intro hit
    rw [map_sub,nsmul_sub,sub_eq_zero] at hit
    have same (z:Fin (7*m)) (hz:z∈S) : (2:ℕ) • π z=2 • π u := by
      rw [←shape] at hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · rfl
      · rw [eq]
      · exact hit
    apply outside
    intro x hx y hy
    exact ToroidalEleven.lift_kill (q:=7) (m:=m) 2 x y (by
      change (2:ℕ)•(π x-π y)=0
      rw [nsmul_sub,sub_eq_zero,same x hx,same y hy])
  let L:=addOrderOf (π (t-u))
  have pos:0 < L:=addOrderOf_pos _
  have div:L∣m:=by simpa only [L,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=π (t-u))
  have notwo:¬L∣2:=fun h=> far (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have no3:L≠3:=fun h=> three ((h ▸ div).trans (dvd_mul_left m 7))
  have long:4 ≤ L:=by
    by_contra! small
    interval_cases L <;> first | omega | exact notwo (by decide)
  have onto:Function.Surjective π:=by
    intro z
    exact ⟨⟨z.val,by have := z.isLt;omega⟩,Fin.ext (Nat.mod_eq_of_lt z.isLt)⟩
  obtain ⟨P,pk,room⟩:=seven_path π onto (v-u) (t-u) (by rw [map_sub,eq,sub_self]) ord long
  exact ⟨P,shape ▸ ToroidalTripleRough.displace u v t P pk,by simpa using room⟩
end ToroidalSeven
namespace ToroidalSeven
open Finset ToroidalFourLarge ToroidalElevenCost
private def progression_starts (d:Fin 7) : Finset (Fin 7) := {0,3*d}
private def test (S:Finset (Fin 7)) (d:Fin 7) : Prop :=
  Packed S (progression_starts d) ∧ 2≤(progression_starts d).card
private instance (S:Finset (Fin 7)) (d:Fin 7) : Decidable (test S d) := by
  unfold test Packed
  infer_instance
private theorem steps : ∀d:Fin 7,d≠0 → test ({0,d,d+d}:Finset (Fin 7)) d := by decide +kernel
theorem good_seven (S:Finset (Fin 7)) (three:S.card=3) (good:¬ToroidalSevenCost.Bad 7 S) :
    ∃P:Finset (Fin 7),Packed S P ∧ 4*7 ≤ 19*P.card := by
  have all : ∀x∈S,∀y∈S,(7:ℕ) • (x-y)=0 := by
    intro x hx y hy
    simpa using (card_nsmul_eq_zero' (x:=x-y))
  have ap : Progression S := by
    by_contra no
    exact good ⟨all,no⟩
  obtain ⟨x,hx,y,hy,z,hz,ne,e⟩:=ap
  have xy:x≠y:=by rintro rfl;exact ne (add_left_cancel e).symm
  have yz:y≠z:=by rintro rfl;exact ne (add_right_cancel e)
  let d:=y-x
  have mapped:z-x=d+d:=by dsimp only [d];linear_combination (norm:=abel) e
  have shape : ({x,y,z}:Finset (Fin 7))=S :=
    eq_of_subset_of_card_le (by
      intro w hw
      rcases mem_insert.mp hw with rfl|hw
      · exact hx
      rcases mem_insert.mp hw with rfl|hw
      · exact hy
      · exact mem_singleton.mp hw ▸ hz) (by simp [three,xy,ne,yz])
  have normed (w:Fin 7) (hw:w∈S) : w-x∈({0,d,d+d}:Finset (Fin 7)) := by
    rw [←shape] at hw
    rcases mem_insert.mp hw with rfl|hw
    · simp
    rcases mem_insert.mp hw with rfl|hw
    · simp [d]
    · rw [mem_singleton.mp hw,mapped];simp
  obtain ⟨ok,sz⟩:=steps d (sub_ne_zero.mpr xy.symm)
  refine ⟨progression_starts d,?_,by omega⟩
  intro a ha b hb s hs t ht hit
  exact ok a ha b hb _ (normed s hs) _ (normed t ht) (by linear_combination (norm:=abel) hit)
end ToroidalSeven
namespace ToroidalSeven
open Finset ToroidalFourLarge ToroidalEleven
open Fin.NatCast Fin.CommRing
private def layout (n t : ℕ) : List ℕ × ℕ × ℕ :=
  match n with
  | 14 =>
    if t∈([2, 3, 7, 8, 12, 13]:List ℕ) then ([0, 5, 10], 1057, 2114)
    else if t∈([6, 9]:List ℕ) then ([0, 4, 7], 145, 290)
    else if t∈([5, 10]:List ℕ) then ([0, 3, 6], 73, 146)
    else ([0, 5, 7], 161, 322)
  | 49 =>
    if t∈([2, 3, 7, 11, 12, 16, 20, 21, 25, 29, 30, 34, 38, 39, 43, 47, 48]:List ℕ) then ([0, 5, 9, 14, 18, 23, 27, 32, 36, 41, 45], 37456552673825, 74913105347650)
    else if t∈([6, 10, 14, 17, 18, 32, 33, 36, 40, 44]:List ℕ) then ([0, 4, 8, 12, 19, 23, 27, 34, 38, 42, 46], 75058991599889, 150117983199778)
    else if t∈([5, 9, 15, 22, 28, 35, 41, 45]:List ℕ) then ([0, 7, 10, 17, 20, 23, 30, 33, 36, 43, 46], 79243229922433, 158486459844866)
    else if t∈([19, 23, 27, 31]:List ℕ) then ([0, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45], 37529996894721, 75059993789442)
    else if t∈([13, 37]:List ℕ) then ([0, 4, 7, 11, 14, 18, 21, 25, 28, 32, 35], 38959073425, 77918146850)
    else if t∈([8, 42]:List ℕ) then ([0, 19, 22, 25, 28, 31, 34, 37, 40, 43, 46], 80421421842433, 160842843684866)
    else if t∈([4, 46]:List ℕ) then ([0, 5, 10, 15, 20, 25, 27, 32, 37, 42, 47], 145277437641761, 290554875283522)
    else ([0, 7, 9, 16, 18, 27, 29, 36, 38, 45, 47], 176266129244801, 352532258489602)
  | 77 =>
    if t∈([2, 3, 7, 8, 12, 16, 17, 21, 25, 26, 30, 34, 35, 39, 43, 44, 48, 52, 53, 57, 61, 62, 66, 70, 71, 75, 76]:List ℕ) then ([0, 5, 10, 14, 19, 23, 28, 32, 37, 41, 46, 50, 55, 59, 64, 68, 73], 9758941303151360754721, 19517882606302721509442)
    else if t∈([11, 15, 20, 24, 28, 29, 32, 33, 37, 41, 45, 46, 49, 50, 54, 58, 63, 67]:List ℕ) then ([0, 5, 9, 13, 18, 22, 26, 30, 35, 39, 43, 52, 56, 60, 65, 69, 73], 10073151756325041218081, 20146303512650082436162)
    else if t∈([6, 10, 19, 23, 27, 31, 47, 51, 55, 59, 68, 72]:List ℕ) then ([0, 13, 17, 21, 25, 29, 33, 37, 41, 45, 49, 53, 57, 61, 65, 69, 73], 10074381830121909788673, 20148763660243819577346)
    else if t∈([4, 13, 22, 38, 40, 56, 65, 74]:List ℕ) then ([0, 5, 7, 14, 16, 23, 25, 32, 34, 41, 48, 50, 57, 59, 66, 68, 75], 38148588729967155691681, 76297177459934311383362)
    else if t∈([5, 14, 36, 42, 64, 73]:List ℕ) then ([0, 16, 19, 22, 25, 28, 31, 34, 37, 53, 56, 59, 62, 65, 68, 71, 74], 21587959777961271951361, 43175919555922543902722)
    else if t∈([18, 60]:List ℕ) then ([0, 4, 8, 12, 16, 20, 27, 31, 35, 39, 43, 47, 54, 58, 62, 66, 70], 1259296677925317841169, 2518593355850635682338)
    else ([0, 4, 7, 11, 14, 18, 21, 25, 28, 32, 35, 39, 42, 46, 49, 53, 56], 81703098751666321, 163406197503332642)
  | _ => ([], 0, 0)
private abbrev starts (n t : ℕ) : List ℕ := (layout n t).1
private def centers {n:ℕ} [NeZero n] (t:Fin n) : Finset (Fin n) :=
  ((starts n t.val).map (fun x:ℕ=>(⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩:Fin n))).toFinset
private def shade {n:ℕ} (t x:Fin n) : ℕ :=
  let m := (layout n t.val).2
  if m.1.testBit x.val then 0 else if m.2.testBit x.val then 1 else 2
private def tested {n:ℕ} [NeZero n] (t:Fin n) : Prop :=
  (starts n t.val).all (fun q =>
    let x:Fin n := ⟨q%n,Nat.mod_lt _ (NeZero.pos n)⟩
    (shade t x == 0) && ((shade t (x+1) == 1) && (shade t (x+t) == 2))) = true ∧
  4*n ≤ 19*(centers t).card
private instance {n:ℕ} [NeZero n] (t:Fin n) : Decidable (tested t) := by
  unfold tested
  infer_instance
private theorem sound {n:ℕ} [NeZero n] (t:Fin n) (ok:tested t) :
    Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card := by
  have good {x:Fin n} (hx:x∈centers t) :
      shade t x=0 ∧ shade t (x+1)=1 ∧ shade t (x+t)=2 := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    have test:=(List.all_eq_true.mp ok.1) q hq
    simpa only [Bool.and_eq_true,beq_iff_eq] using test
  refine ⟨?_,ok.2⟩
  intro x hx y hy a ha b hb eq
  have left:=good hx
  have right:=good hy
  have same:=congrArg (shade t) eq
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact add_right_cancel eq | simp only [add_zero,left.1,left.2.1,left.2.2,right.1,right.2.1,right.2.2] at same <;> omega
private def certificate (n:ℕ) [NeZero n] : Prop :=
  ∀t:Fin n,t≠0 → t≠1 → Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card
private theorem v14_2 : tested (2:Fin 14) := by decide +kernel
private theorem v14_3 : tested (3:Fin 14) := by decide +kernel
private theorem v14_4 : tested (4:Fin 14) := by decide +kernel
private theorem v14_5 : tested (5:Fin 14) := by decide +kernel
private theorem v14_6 : tested (6:Fin 14) := by decide +kernel
private theorem v14_7 : tested (7:Fin 14) := by decide +kernel
private theorem v14_8 : tested (8:Fin 14) := by decide +kernel
private theorem v14_9 : tested (9:Fin 14) := by decide +kernel
private theorem v14_10 : tested (10:Fin 14) := by decide +kernel
private theorem v14_11 : tested (11:Fin 14) := by decide +kernel
private theorem v14_12 : tested (12:Fin 14) := by decide +kernel
private theorem v14_13 : tested (13:Fin 14) := by decide +kernel
private theorem at14 : certificate 14 := by
  intro t nt0 nt1
  apply sound
  fin_cases t
  · exact (nt0 rfl).elim
  · exact (nt1 rfl).elim
  · exact v14_2
  · exact v14_3
  · exact v14_4
  · exact v14_5
  · exact v14_6
  · exact v14_7
  · exact v14_8
  · exact v14_9
  · exact v14_10
  · exact v14_11
  · exact v14_12
  · exact v14_13
private theorem v49_2 : tested (2:Fin 49) := by decide +kernel
private theorem v49_3 : tested (3:Fin 49) := by decide +kernel
private theorem v49_4 : tested (4:Fin 49) := by decide +kernel
private theorem v49_5 : tested (5:Fin 49) := by decide +kernel
private theorem v49_6 : tested (6:Fin 49) := by decide +kernel
private theorem v49_7 : tested (7:Fin 49) := by decide +kernel
private theorem v49_8 : tested (8:Fin 49) := by decide +kernel
private theorem v49_9 : tested (9:Fin 49) := by decide +kernel
private theorem v49_10 : tested (10:Fin 49) := by decide +kernel
private theorem v49_11 : tested (11:Fin 49) := by decide +kernel
private theorem v49_12 : tested (12:Fin 49) := by decide +kernel
private theorem v49_13 : tested (13:Fin 49) := by decide +kernel
private theorem v49_14 : tested (14:Fin 49) := by decide +kernel
private theorem v49_15 : tested (15:Fin 49) := by decide +kernel
private theorem v49_16 : tested (16:Fin 49) := by decide +kernel
private theorem v49_17 : tested (17:Fin 49) := by decide +kernel
private theorem v49_18 : tested (18:Fin 49) := by decide +kernel
private theorem v49_19 : tested (19:Fin 49) := by decide +kernel
private theorem v49_20 : tested (20:Fin 49) := by decide +kernel
private theorem v49_21 : tested (21:Fin 49) := by decide +kernel
private theorem v49_22 : tested (22:Fin 49) := by decide +kernel
private theorem v49_23 : tested (23:Fin 49) := by decide +kernel
private theorem v49_24 : tested (24:Fin 49) := by decide +kernel
private theorem v49_25 : tested (25:Fin 49) := by decide +kernel
private theorem v49_26 : tested (26:Fin 49) := by decide +kernel
private theorem v49_27 : tested (27:Fin 49) := by decide +kernel
private theorem v49_28 : tested (28:Fin 49) := by decide +kernel
private theorem v49_29 : tested (29:Fin 49) := by decide +kernel
private theorem v49_30 : tested (30:Fin 49) := by decide +kernel
private theorem v49_31 : tested (31:Fin 49) := by decide +kernel
private theorem v49_32 : tested (32:Fin 49) := by decide +kernel
private theorem v49_33 : tested (33:Fin 49) := by decide +kernel
private theorem v49_34 : tested (34:Fin 49) := by decide +kernel
private theorem v49_35 : tested (35:Fin 49) := by decide +kernel
private theorem v49_36 : tested (36:Fin 49) := by decide +kernel
private theorem v49_37 : tested (37:Fin 49) := by decide +kernel
private theorem v49_38 : tested (38:Fin 49) := by decide +kernel
private theorem v49_39 : tested (39:Fin 49) := by decide +kernel
private theorem v49_40 : tested (40:Fin 49) := by decide +kernel
private theorem v49_41 : tested (41:Fin 49) := by decide +kernel
private theorem v49_42 : tested (42:Fin 49) := by decide +kernel
private theorem v49_43 : tested (43:Fin 49) := by decide +kernel
private theorem v49_44 : tested (44:Fin 49) := by decide +kernel
private theorem v49_45 : tested (45:Fin 49) := by decide +kernel
private theorem v49_46 : tested (46:Fin 49) := by decide +kernel
private theorem v49_47 : tested (47:Fin 49) := by decide +kernel
private theorem v49_48 : tested (48:Fin 49) := by decide +kernel
private theorem at49 : certificate 49 := by
  intro t nt0 nt1
  apply sound
  fin_cases t
  · exact (nt0 rfl).elim
  · exact (nt1 rfl).elim
  · exact v49_2
  · exact v49_3
  · exact v49_4
  · exact v49_5
  · exact v49_6
  · exact v49_7
  · exact v49_8
  · exact v49_9
  · exact v49_10
  · exact v49_11
  · exact v49_12
  · exact v49_13
  · exact v49_14
  · exact v49_15
  · exact v49_16
  · exact v49_17
  · exact v49_18
  · exact v49_19
  · exact v49_20
  · exact v49_21
  · exact v49_22
  · exact v49_23
  · exact v49_24
  · exact v49_25
  · exact v49_26
  · exact v49_27
  · exact v49_28
  · exact v49_29
  · exact v49_30
  · exact v49_31
  · exact v49_32
  · exact v49_33
  · exact v49_34
  · exact v49_35
  · exact v49_36
  · exact v49_37
  · exact v49_38
  · exact v49_39
  · exact v49_40
  · exact v49_41
  · exact v49_42
  · exact v49_43
  · exact v49_44
  · exact v49_45
  · exact v49_46
  · exact v49_47
  · exact v49_48
private theorem v77_2 : tested (2:Fin 77) := by decide +kernel
private theorem v77_3 : tested (3:Fin 77) := by decide +kernel
private theorem v77_4 : tested (4:Fin 77) := by decide +kernel
private theorem v77_5 : tested (5:Fin 77) := by decide +kernel
private theorem v77_6 : tested (6:Fin 77) := by decide +kernel
private theorem v77_7 : tested (7:Fin 77) := by decide +kernel
private theorem v77_8 : tested (8:Fin 77) := by decide +kernel
private theorem v77_9 : tested (9:Fin 77) := by decide +kernel
private theorem v77_10 : tested (10:Fin 77) := by decide +kernel
private theorem v77_11 : tested (11:Fin 77) := by decide +kernel
private theorem v77_12 : tested (12:Fin 77) := by decide +kernel
private theorem v77_13 : tested (13:Fin 77) := by decide +kernel
private theorem v77_14 : tested (14:Fin 77) := by decide +kernel
private theorem v77_15 : tested (15:Fin 77) := by decide +kernel
private theorem v77_16 : tested (16:Fin 77) := by decide +kernel
private theorem v77_17 : tested (17:Fin 77) := by decide +kernel
private theorem v77_18 : tested (18:Fin 77) := by decide +kernel
private theorem v77_19 : tested (19:Fin 77) := by decide +kernel
private theorem v77_20 : tested (20:Fin 77) := by decide +kernel
private theorem v77_21 : tested (21:Fin 77) := by decide +kernel
private theorem v77_22 : tested (22:Fin 77) := by decide +kernel
private theorem v77_23 : tested (23:Fin 77) := by decide +kernel
private theorem v77_24 : tested (24:Fin 77) := by decide +kernel
private theorem v77_25 : tested (25:Fin 77) := by decide +kernel
private theorem v77_26 : tested (26:Fin 77) := by decide +kernel
private theorem v77_27 : tested (27:Fin 77) := by decide +kernel
private theorem v77_28 : tested (28:Fin 77) := by decide +kernel
private theorem v77_29 : tested (29:Fin 77) := by decide +kernel
private theorem v77_30 : tested (30:Fin 77) := by decide +kernel
private theorem v77_31 : tested (31:Fin 77) := by decide +kernel
private theorem v77_32 : tested (32:Fin 77) := by decide +kernel
private theorem v77_33 : tested (33:Fin 77) := by decide +kernel
private theorem v77_34 : tested (34:Fin 77) := by decide +kernel
private theorem v77_35 : tested (35:Fin 77) := by decide +kernel
private theorem v77_36 : tested (36:Fin 77) := by decide +kernel
private theorem v77_37 : tested (37:Fin 77) := by decide +kernel
private theorem v77_38 : tested (38:Fin 77) := by decide +kernel
private theorem v77_39 : tested (39:Fin 77) := by decide +kernel
private theorem v77_40 : tested (40:Fin 77) := by decide +kernel
private theorem v77_41 : tested (41:Fin 77) := by decide +kernel
private theorem v77_42 : tested (42:Fin 77) := by decide +kernel
private theorem v77_43 : tested (43:Fin 77) := by decide +kernel
private theorem v77_44 : tested (44:Fin 77) := by decide +kernel
private theorem v77_45 : tested (45:Fin 77) := by decide +kernel
private theorem v77_46 : tested (46:Fin 77) := by decide +kernel
private theorem v77_47 : tested (47:Fin 77) := by decide +kernel
private theorem v77_48 : tested (48:Fin 77) := by decide +kernel
private theorem v77_49 : tested (49:Fin 77) := by decide +kernel
private theorem v77_50 : tested (50:Fin 77) := by decide +kernel
private theorem v77_51 : tested (51:Fin 77) := by decide +kernel
private theorem v77_52 : tested (52:Fin 77) := by decide +kernel
private theorem v77_53 : tested (53:Fin 77) := by decide +kernel
private theorem v77_54 : tested (54:Fin 77) := by decide +kernel
private theorem v77_55 : tested (55:Fin 77) := by decide +kernel
private theorem v77_56 : tested (56:Fin 77) := by decide +kernel
private theorem v77_57 : tested (57:Fin 77) := by decide +kernel
private theorem v77_58 : tested (58:Fin 77) := by decide +kernel
private theorem v77_59 : tested (59:Fin 77) := by decide +kernel
private theorem v77_60 : tested (60:Fin 77) := by decide +kernel
private theorem v77_61 : tested (61:Fin 77) := by decide +kernel
private theorem v77_62 : tested (62:Fin 77) := by decide +kernel
private theorem v77_63 : tested (63:Fin 77) := by decide +kernel
private theorem v77_64 : tested (64:Fin 77) := by decide +kernel
private theorem v77_65 : tested (65:Fin 77) := by decide +kernel
private theorem v77_66 : tested (66:Fin 77) := by decide +kernel
private theorem v77_67 : tested (67:Fin 77) := by decide +kernel
private theorem v77_68 : tested (68:Fin 77) := by decide +kernel
private theorem v77_69 : tested (69:Fin 77) := by decide +kernel
private theorem v77_70 : tested (70:Fin 77) := by decide +kernel
private theorem v77_71 : tested (71:Fin 77) := by decide +kernel
private theorem v77_72 : tested (72:Fin 77) := by decide +kernel
private theorem v77_73 : tested (73:Fin 77) := by decide +kernel
private theorem v77_74 : tested (74:Fin 77) := by decide +kernel
private theorem v77_75 : tested (75:Fin 77) := by decide +kernel
private theorem v77_76 : tested (76:Fin 77) := by decide +kernel
private theorem at77 : certificate 77 := by
  intro t nt0 nt1
  apply sound
  fin_cases t
  · exact (nt0 rfl).elim
  · exact (nt1 rfl).elim
  · exact v77_2
  · exact v77_3
  · exact v77_4
  · exact v77_5
  · exact v77_6
  · exact v77_7
  · exact v77_8
  · exact v77_9
  · exact v77_10
  · exact v77_11
  · exact v77_12
  · exact v77_13
  · exact v77_14
  · exact v77_15
  · exact v77_16
  · exact v77_17
  · exact v77_18
  · exact v77_19
  · exact v77_20
  · exact v77_21
  · exact v77_22
  · exact v77_23
  · exact v77_24
  · exact v77_25
  · exact v77_26
  · exact v77_27
  · exact v77_28
  · exact v77_29
  · exact v77_30
  · exact v77_31
  · exact v77_32
  · exact v77_33
  · exact v77_34
  · exact v77_35
  · exact v77_36
  · exact v77_37
  · exact v77_38
  · exact v77_39
  · exact v77_40
  · exact v77_41
  · exact v77_42
  · exact v77_43
  · exact v77_44
  · exact v77_45
  · exact v77_46
  · exact v77_47
  · exact v77_48
  · exact v77_49
  · exact v77_50
  · exact v77_51
  · exact v77_52
  · exact v77_53
  · exact v77_54
  · exact v77_55
  · exact v77_56
  · exact v77_57
  · exact v77_58
  · exact v77_59
  · exact v77_60
  · exact v77_61
  · exact v77_62
  · exact v77_63
  · exact v77_64
  · exact v77_65
  · exact v77_66
  · exact v77_67
  · exact v77_68
  · exact v77_69
  · exact v77_70
  · exact v77_71
  · exact v77_72
  · exact v77_73
  · exact v77_74
  · exact v77_75
  · exact v77_76
theorem small {n:ℕ} [NeZero n] (cases:n=14 ∨ n=49 ∨ n=77)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) :
    ∃C:Finset (Fin n),Packed S C ∧ 4*n ≤ 19*C.card := by
  have edge : ∃x∈S,∃y∈S,IsUnit (y-x) := by
    rcases cases with rfl|rfl|rfl
    · exact unit_edge (p:=2) (q:=7) (by decide) (by decide) prim
    · exact unit_edge (p:=7) (q:=7) (by decide) (by decide) prim
    · exact unit_edge (p:=7) (q:=11) (by decide) (by decide) prim
  obtain ⟨x,hx,y,hy,unit⟩:=edge
  have np:1 < n:=by omega
  letI : Nontrivial (Fin n) := by rcases cases with rfl|rfl|rfl <;> infer_instance
  have xy : x≠y := fun h=> unit.ne_zero (sub_eq_zero.mpr h.symm)
  have third : ∃z∈S,z≠x ∧ z≠y := by
    by_contra! no
    have sub:S⊆({x,y}:Finset _):=by
      intro z hz
      by_cases eq:z=x
      · simp [eq]
      · simp [no z hz eq]
    have le:=card_le_card sub
    simp [size,xy] at le
  obtain ⟨z,hz,zx,zy⟩:=third
  have eq:S=({x,y,z}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> assumption
    · simp [size,xy,zx.symm,zy.symm]
  have cert : certificate n := by rcases cases with rfl|rfl|rfl; exact at14; exact at49; exact at77
  obtain ⟨C,ok,room⟩:=from_unit 4 19 (fun t h0 h1=>⟨centers t,cert t h0 h1⟩) x y z zx.symm zy.symm unit
  exact ⟨C,eq ▸ ok,room⟩
end ToroidalSeven
namespace ToroidalThreeFree
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalSevenCost ToroidalMixedPowerCost
open ToroidalFiveCost (All10)
open ToroidalEleven (Primitive)
private theorem drop_seven {m:ℕ} [NeZero m] (odd:¬2∣m) (ind:Strict m) (S:Finset (Fin (7*m)))
    (sz:S.card=3) (prim:Primitive S) (no:¬HasOrder S 7) :
    ∃P:Finset (Fin (7*m)),Packed S P ∧ 4*(7*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=7*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra ne
    have kill:=ToroidalEleven.lift_kill (q:=7) (m:=m) 1 x y (by change (1:ℕ)•(π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have notone : addOrderOf (x-y)≠1:=fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dvd).resolve_left notone⟩
  have size:(S.image π).card=3:=(card_image_of_injOn inj).trans sz
  have lower:=card_le_univ (S.image π)
  rw [Fintype.card_fin,size] at lower
  have bound (k:ℕ) (all:∀ x∈S.image π,∀ y∈S.image π,k • (x-y)=0) : m∣k := by
    have dv:=ToroidalEleven.exponent_dvd prim (7*k) (fun x hx y hy=>
      ToroidalEleven.lift_kill k x y (all _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy)))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) dv
  by_cases b:Bad11 (S.image π)
  · have dm: m∣11:=bound 11 b.1
    have m11:m=11:=((Nat.dvd_prime (by decide : Nat.Prime 11)).mp dm).resolve_left (by omega)
    exact ToroidalSeven.small (Or.inr (Or.inr (by simp [m11]))) S sz prim
  by_cases e:Bad 7 (S.image π)
  · have dm:m∣7:=bound 7 e.1
    have m7:m=7:=((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dm).resolve_left (by omega)
    exact ToroidalSeven.small (Or.inr (Or.inl (by simp [m7]))) S sz prim
  by_cases ten:All10 (S.image π) ∧ HasOrder (S.image π) 5
  · have dm:m∣10:=bound 10 ten.1
    have hi:=Nat.le_of_dvd (by decide : 0<10) dm
    have five:m=5:=by interval_cases m <;> norm_num at *
    subst m
    exact small35 S sz prim
  obtain ⟨C,pk,cap⟩:=ind (S.image π) size b e ten
  exact ToroidalThirteen.pull_ratio π S inj C pk cap
theorem sharp_all : ∀n:ℕ,n.Coprime 3 → Strict n := by
  apply by_primitive
  intro n cop ih inst S prim size bad exclude no10
  have three:¬3∣n:=fun h=>(by decide : ¬Nat.Coprime 3 3) (cop.coprime_dvd_left h)
  by_cases seven:HasOrder S 7
  · by_cases tiny:∀x∈S,∀y∈S,(14:ℕ) • (x-y)=0
    · have dm:=ToroidalEleven.exponent_dvd prim 14 tiny
      have lo : 3 ≤ n:=by have h:=card_le_univ S; simpa only [size,Fintype.card_fin] using h
      have cut (k:ℕ) (dv:k∣14) (lo:3 ≤ k) : k=7 ∨ k=14 := by
        have hi:=Nat.le_of_dvd (by decide : 0<14) dv
        interval_cases k <;> norm_num at *
      rcases cut n dm lo with rfl|rfl
      · exact ToroidalSeven.good_seven S size exclude
      · exact ToroidalSeven.small (Or.inl rfl) S size prim
    · exact ToroidalSeven.seven_edge three S size seven tiny
  by_cases five:HasOrder S 5
  · exact ToroidalFive.five_edge three S size five (fun h=> no10 ⟨h,five⟩)
  by_cases even:2∣n
  · exact primitive_even cop even S size prim five seven
  by_cases dv:7∣n
  · obtain ⟨m,rfl⟩:=dv
    have nz:=NeZero.pos (7*m)
    letI : NeZero m:=⟨by omega⟩
    have sub:m∣7*m:=dvd_mul_left ..
    exact drop_seven (fun h=> even (h.trans sub)) (ih m (by omega) (cop.coprime_dvd_left sub)) S size prim seven
  have p7:=((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr dv).symm
  have part:n.Coprime 21:=cop.mul_right p7
  exact ToroidalFive.sharp_all n part S size bad no10
end ToroidalThreeFree
namespace ToroidalFiveFree
open Finset ToroidalFourLarge ToroidalEleven
open Fin.NatCast Fin.CommRing
private def layout (n t : ℕ) : List ℕ × ℕ × ℕ :=
  match n with
  | 21 =>
    if t∈([2, 20]:List ℕ) then ([0, 3, 6, 9, 12], 4681, 9362)
    else if t∈([3, 19]:List ℕ) then ([0, 4, 8, 12, 16], 69905, 139810)
    else if t∈([4, 18]:List ℕ) then ([0, 2, 7, 9, 14], 17029, 34058)
    else if t∈([5, 17]:List ℕ) then ([0, 2, 8, 11, 14], 18693, 37386)
    else if t∈([6, 16]:List ℕ) then ([0, 2, 4, 11, 13], 10261, 20522)
    else if t∈([7, 15]:List ℕ) then ([0, 2, 5, 10, 13], 9253, 18506)
    else if t∈([8, 14]:List ℕ) then ([0, 2, 5, 11, 17], 133157, 266314)
    else if t∈([9, 13]:List ℕ) then ([0, 2, 4, 7, 18], 262293, 524586)
    else ([0, 2, 4, 6, 8], 341, 682)
  | _ => ([], 0, 0)
private abbrev starts (n t : ℕ) : List ℕ := (layout n t).1
private def centers {n:ℕ} [NeZero n] (t:Fin n) : Finset (Fin n) :=
  ((starts n t.val).map (fun x:ℕ=>(⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩:Fin n))).toFinset
private def shade {n:ℕ} (t x:Fin n) : ℕ :=
  let m := (layout n t.val).2
  if m.1.testBit x.val then 0 else if m.2.testBit x.val then 1 else 2
private def tested {n:ℕ} [NeZero n] (t:Fin n) : Prop :=
  (starts n t.val).all (fun q =>
    let x:Fin n := ⟨q%n,Nat.mod_lt _ (NeZero.pos n)⟩
    (shade t x == 0) && ((shade t (x+1) == 1) && (shade t (x+t) == 2))) = true ∧
  4*n ≤ 19*(centers t).card
private instance {n:ℕ} [NeZero n] (t:Fin n) : Decidable (tested t) := by
  unfold tested
  infer_instance
private theorem sound {n:ℕ} [NeZero n] (t:Fin n) (ok:tested t) :
    Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card := by
  have good {x:Fin n} (hx:x∈centers t) :
      shade t x=0 ∧ shade t (x+1)=1 ∧ shade t (x+t)=2 := by
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    have test:=(List.all_eq_true.mp ok.1) q hq
    simpa only [Bool.and_eq_true,beq_iff_eq] using test
  refine ⟨?_,ok.2⟩
  intro x hx y hy a ha b hb eq
  have left:=good hx
  have right:=good hy
  have same:=congrArg (shade t) eq
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact add_right_cancel eq | simp only [add_zero,left.1,left.2.1,left.2.2,right.1,right.2.1,right.2.2] at same <;> omega
private def certificate (n:ℕ) [NeZero n] : Prop :=
  ∀t:Fin n,t≠0 → t≠1 → Packed ({0,1,t}:Finset (Fin n)) (centers t) ∧ 4*n ≤ 19*(centers t).card
private theorem at21 : certificate 21 := by
  intro t nt0 nt1
  apply sound
  revert nt0 nt1
  fin_cases t <;> decide +kernel
theorem small21 (S:Finset (Fin 21)) (size:S.card=3) (prim:Primitive S) :
    ∃C:Finset (Fin 21),Packed S C ∧ 4*21 ≤ 19*C.card := by
  obtain ⟨x,hx,y,hy,unit⟩:=unit_edge (p:=3) (q:=7) (by decide) (by decide) prim
  have xy : x≠y := fun h=> unit.ne_zero (sub_eq_zero.mpr h.symm)
  have third : ∃z∈S,z≠x ∧ z≠y := by
    by_contra! no
    have sub:S⊆({x,y}:Finset _):=by
      intro z hz
      by_cases eq:z=x
      · simp [eq]
      · simp [no z hz eq]
    have le:=card_le_card sub
    simp [size,xy] at le
  obtain ⟨z,hz,zx,zy⟩:=third
  have eq:S=({x,y,z}:Finset _) := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl <;> assumption
    · simp [size,xy,zx.symm,zy.symm]
  obtain ⟨C,ok,room⟩:=from_unit 4 19 (fun t h0 h1=>⟨centers t,at21 t h0 h1⟩) x y z zx.symm zy.symm unit
  exact ⟨C,eq ▸ ok,room⟩
end ToroidalFiveFree
namespace ToroidalFiveFree
open Finset ToroidalFourLarge
open ToroidalEleven (Primitive)
open ToroidalMixedPowerCost (HasOrder)
open scoped Classical
theorem order_cases {n q:ℕ} (side:n.Coprime 5) (div:q∣n) (lo:2 ≤ q) (three:q≠3) : 2∣q ∨ 6 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have five : ¬5∣q := fun d=>(by decide : ¬ Nat.Coprime 5 5) (side.coprime_dvd_left (d.trans div))
  interval_cases q <;> norm_num at *
theorem pair_region {n:ℕ} [NeZero n] (side:n.Coprime 5) {a b:Fin n} (ne:a≠b)
    (three:addOrderOf (b-a)≠3) (R:Finset (Fin n)) :
    ∃ P⊆R,3*R.card ≤ 7*P.card ∧ Packed {a,b} P := by
  let d:=b-a
  have div : addOrderOf d∣n := by simpa using addOrderOf_dvd_card (x:=d)
  have one : addOrderOf d≠1 := fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have pos:=addOrderOf_pos d
  have either := order_cases side div (by omega) three
  have select : ∃P⊆R,3*R.card ≤ 7*P.card ∧ ∀x∈P,x+d∉P := by
    rcases either with even|long
    · obtain ⟨P,sub,bound,ok⟩:=ToroidalSixSparse.pairHalf d even R
      exact ⟨P,sub,by omega,ok⟩
    · exact ToroidalFixedLong.pairRegion 3 (by decide) d long R
  obtain ⟨P,sub,bound,apart⟩:=select
  refine ⟨P,sub,bound,?_⟩
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+d=x by dsimp [d];linear_combination (norm := abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+d=y by dsimp [d];linear_combination (norm := abel) hit]
  · exact add_right_cancel hit
private theorem double_case {n a : ℕ} [NeZero n] (side:n.Coprime 5) (π:Fin n→+Fin (2^a))
    (S:Finset (Fin n)) (sz:S.card=3) (two:(S.image π).card=2) (no:¬ HasOrder S 3) :
    ∃ P : Finset (Fin n),Packed S P ∧ 3*n ≤ 14*P.card := by
  classical
  have hit : ∃u∈S,∃v∈S,π u=π v ∧ u≠v := by
    by_contra! all
    have h:=card_image_of_injOn (show Set.InjOn π S from fun i hi j hj e=> all i hi j hj e)
    omega
  obtain ⟨u,hu,v,hv,eq,ne⟩:=hit
  have third : ∃t∈S,π t≠π u := by
    by_contra! all
    have h : S.image π⊆{π u} := by
      rintro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      simpa only [mem_singleton] using all i hi
    have cap:=card_le_card h
    simp [two] at cap
  obtain ⟨t,ht,diff⟩:=third
  have ut:u≠t:=fun h=> diff (h ▸ rfl)
  have vt:v≠t:=fun h=> diff (h ▸ eq.symm)
  have shaped : ({u,v,t}:Finset _) = S := eq_of_subset_of_card_le (by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption) (by simp [sz,ne,ut,vt])
  obtain ⟨C,_,cap,pk⟩:=ToroidalDyadicTriple.power_pack (S.image π) univ (card_pos.mp (by omega))
  simp only [two,card_univ,Fintype.card_fin] at cap
  have cap2 : 1*2^a ≤ 2*C.card := by simpa using cap
  obtain ⟨z,score⟩:=ToroidalLocalOrder.choose_pullback π (univ:Finset (Fin n)) C
  let V:Finset (Fin n):=univ.filter (fun x=>π x-z∈C)
  have vp:n*C.card ≤ 2^a*V.card := by simpa only [V,card_univ,Fintype.card_fin] using score
  have half : n ≤ 2*V.card := by simpa using ToroidalMixedGeometry.density (by positivity) cap2 vp
  have bad : addOrderOf (v-u)≠3 := fun h=> no ⟨v,hv,u,hu,h⟩
  obtain ⟨P,inV,room,pair⟩:=pair_region side ne bad V
  refine ⟨P,?_,by omega⟩
  intro x hx y hy s hs s' hs' meet
  have h:=congrArg π meet
  rw [map_add,map_add] at h
  have xy: π x-z=π y-z := pk _ (mem_filter.mp (inV hx)).2 _ (mem_filter.mp (inV hy)).2
    _ (mem_image_of_mem π hs) _ (mem_image_of_mem π hs') (by linear_combination (norm:=abel) h)
  rw [sub_left_inj.mp xy] at h
  have ss:=add_left_cancel h
  have cases (w:Fin n) (hw:w∈S) : w∈({u,v}:Finset _) ∨ w=t := by
    rw [←shaped] at hw
    simpa only [mem_insert,mem_singleton,or_assoc] using hw
  have proj (w:Fin n) (hw:w∈({u,v}:Finset _)) : π w=π u := by
    rcases mem_insert.mp hw with rfl|h
    · rfl
    · rw [mem_singleton.mp h,eq]
  rcases cases s hs with one|rfl <;> rcases cases s' hs' with other|rfl
  · exact pair x hx y hy s one s' other meet
  · exact False.elim (diff (ss.symm.trans (proj _ one)))
  · exact False.elim (diff (ss.trans (proj _ other)))
  · exact add_right_cancel meet
theorem primitive_even {n:ℕ} [NeZero n] (good:n.Coprime 5) (even:2∣n)
    (S:Finset (Fin n)) (size:S.card=3) (prim:Primitive S) (no:¬HasOrder S 3) :
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card := by
  let π:=ToroidalMixedGeometry.reduction (n:=n) (d:=2) even
  have lower : 1<(S.image π).card := by
    by_contra! one
    apply prim 2 even (by decide)
    intro x hx y hy
    exact congrArg Fin.val (card_le_one.mp one _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy))
  have upper: (S.image π).card ≤ 2 := by simpa using card_le_univ (S.image π)
  obtain ⟨P,ok,room⟩:=double_case (a:=1) good π S size (by omega) no
  exact ⟨P,ok,by omega⟩
end ToroidalFiveFree
namespace ToroidalFiveFree
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalEleven (Primitive)
open ToroidalPrimeLane (stride pos code high low)
def Strict (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬HasOrder S 3 →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Strict m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (good:¬ Bad11 S) (no5:¬Bad 7 S) (no3:¬HasOrder S 3) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no5' : ¬ Bad 7 A := by
    rintro ⟨all,no⟩
    apply no5
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  have no3' : ¬HasOrder A 3 := by
    rintro ⟨u,hu,v,hv,edge⟩
    apply no3
    refine ⟨_,mem u hu,_,mem v hv,?_⟩
    rw [add_sub_add_right_eq_sub,←map_sub,addOrderOf_injective f inj,edge]
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) good' no5' no3'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
theorem by_primitive
    (caseP:∀n:ℕ, n.Coprime 5 → (∀m < n,m.Coprime 5 → Strict m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬Bad11 S → ¬Bad 7 S → ¬HasOrder S 3 →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,n.Coprime 5 → Strict n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst S size no bad no3
    by_cases prim:Primitive S
    · exact caseP n good ih S prim size no bad no3
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    have inherited : m.Coprime 5 := good.coprime_dvd_left (eq ▸ dvd_mul_right m d)
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small inherited) S size no bad no3 (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalFiveFree
namespace ToroidalSeven
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalEleven (Primitive)
open ToroidalPrimeLane (stride pos code high low)
def Strict (n:ℕ) : Prop :=
  ∀ [NeZero n], ∀S:Finset (Fin n), S.card=3 → ¬Bad11 S → ¬Bad 7 S →
    ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card
theorem flat_lift {m p:ℕ} [NeZero m] [NeZero p] (smaller:Strict m) (S:Finset (Fin (m*p)))
    (sz:S.card=3) (good:¬ Bad11 S) (no5:¬Bad 7 S) (z:Fin p) (flat:∀u∈S,low u=z) :
    ∃P:Finset (Fin (m*p)),Packed S P ∧ 4*(m*p) ≤ 19*P.card := by
  classical
  let A:=S.image high
  let f : Fin m →+ Fin (m*p) := stride
  have inj:Function.Injective f := fun x y h=>(Prod.mk.inj (finProdFinEquiv.injective h)).1
  have code' (x:Fin (m*p)) (hx:x∈S) : x=f (high x)+pos z := by
    conv_lhs => rw [←finProdFinEquiv.apply_symm_apply x]
    change finProdFinEquiv (high x,low x)=_
    rw [flat x hx,code]
  have mem (x:Fin m) (hx:x∈A) : f x+pos z∈S := by
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hx
    rwa [←code' w hw]
  have no5' : ¬ Bad 7 A := by
    rintro ⟨all,no⟩
    apply no5
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  have good' : ¬ Bad11 A := by
    rintro ⟨all,no⟩
    apply good
    constructor
    · intro x hx y hy
      rw [code' x hx,code' y hy,add_sub_add_right_eq_sub,←map_sub,←map_nsmul,
        all _ (mem_image_of_mem high hx) _ (mem_image_of_mem high hy),map_zero]
    · rintro ⟨x,hx,y,hy,w,hw,xw,line⟩
      apply no
      refine ⟨_,mem_image_of_mem high hx,_,mem_image_of_mem high hy,_,mem_image_of_mem high hw,?_,?_⟩
      · exact fun eq=> xw ((code' x hx).trans ((congrArg (fun t=> f t+pos z) eq).trans (code' w hw).symm))
      · apply inj
        rw [map_add,map_add]
        rw [code' x hx,code' y hy,code' w hw] at line
        linear_combination (norm:=abel) line
  obtain ⟨C,packed,room⟩:=smaller A ((ToroidalPrimeLane.card_high S z flat).trans sz) good' no5'
  obtain ⟨P,ok,num⟩:=ToroidalPrimeLane.equal_lane S z flat C packed
  exact ⟨P,ok,by rw [num]; simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right p room⟩
theorem by_primitive
    (caseP:∀n:ℕ, n.Coprime 15 → (∀m < n,m.Coprime 15 → Strict m) → ∀ [NeZero n],∀S:Finset (Fin n),
      Primitive S → S.card=3 → ¬Bad11 S → ¬Bad 7 S →
      ∃P:Finset (Fin n),Packed S P ∧ 4*n ≤ 19*P.card) :
    ∀n:ℕ,n.Coprime 15 → Strict n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro good inst S size no bad
    by_cases prim:Primitive S
    · exact caseP n good ih S prim size no bad
    unfold Primitive at prim
    push_neg at prim
    obtain ⟨d,div,large,flat⟩:=prim
    obtain ⟨m,hm⟩:=div
    have eq:n=m*d:=hm.trans (Nat.mul_comm _ _)
    have nz:=NeZero.pos n
    have mp : 0 < m := by
      by_contra! h
      have z : m=0 := by omega
      rw [eq,z,zero_mul] at nz
      exact (Nat.lt_irrefl _ nz)
    letI : NeZero d:=⟨by omega⟩
    letI : NeZero m:=⟨by omega⟩
    have small : m < n := by rw [hm];nlinarith
    have inherited : m.Coprime 15 := good.coprime_dvd_left (eq ▸ dvd_mul_right m d)
    clear hm
    subst n
    obtain ⟨x,hx⟩:=card_pos.mp (by omega : 0 < S.card)
    apply flat_lift (ih m small inherited) S size no bad (ToroidalPrimeLane.low x)
    intro y hy
    exact Fin.ext (flat y hy x hx)
end ToroidalSeven
namespace ToroidalSeven
open Finset ToroidalFourLarge ToroidalElevenCost ToroidalSevenCost ToroidalMixedPowerCost
open ToroidalEleven (Primitive)
private theorem drop_seven {m:ℕ} [NeZero m] (ind:Strict m) (S:Finset (Fin (7*m)))
    (sz:S.card=3) (prim:Primitive S) (no:¬HasOrder S 7) :
    ∃P:Finset (Fin (7*m)),Packed S P ∧ 4*(7*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=7*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra ne
    have kill:=ToroidalEleven.lift_kill (q:=7) (m:=m) 1 x y (by change (1:ℕ)•(π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have notone : addOrderOf (x-y)≠1:=fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dvd).resolve_left notone⟩
  have size:(S.image π).card=3:=(card_image_of_injOn inj).trans sz
  have lower:=card_le_univ (S.image π)
  rw [Fintype.card_fin,size] at lower
  have bound (k:ℕ) (all:∀ x∈S.image π,∀ y∈S.image π,k • (x-y)=0) : m∣k := by
    have dv:=ToroidalEleven.exponent_dvd prim (7*k) (fun x hx y hy=>
      ToroidalEleven.lift_kill k x y (all _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy)))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<7) dv
  by_cases b:Bad11 (S.image π)
  · have dm: m∣11:=bound 11 b.1
    have m11:m=11:=((Nat.dvd_prime (by decide : Nat.Prime 11)).mp dm).resolve_left (by omega)
    exact small (Or.inr (Or.inr (by simp [m11]))) S sz prim
  by_cases e:Bad 7 (S.image π)
  · have dm:m∣7:=bound 7 e.1
    have m7:m=7:=((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dm).resolve_left (by omega)
    exact small (Or.inr (Or.inl (by simp [m7]))) S sz prim
  obtain ⟨C,pk,cap⟩:=ind (S.image π) size b e
  exact ToroidalThirteen.pull_ratio π S inj C pk cap
theorem sharp_all : ∀n:ℕ,n.Coprime 15 → Strict n := by
  apply by_primitive
  intro n cop ih inst S prim size bad exclude
  have three:¬3∣n:=fun h=>(by decide : ¬Nat.Coprime 3 15) (cop.coprime_dvd_left h)
  have five:¬5∣n:=fun h=>(by decide : ¬Nat.Coprime 5 15) (cop.coprime_dvd_left h)
  by_cases seven:HasOrder S 7
  · by_cases tiny:∀x∈S,∀y∈S,(14:ℕ) • (x-y)=0
    · have dm:=ToroidalEleven.exponent_dvd prim 14 tiny
      have lo : 3 ≤ n:=by have h:=card_le_univ S; simpa only [size,Fintype.card_fin] using h
      have cut (k:ℕ) (dv:k∣14) (lo:3 ≤ k) : k=7 ∨ k=14 := by
        have hi:=Nat.le_of_dvd (by decide : 0<14) dv
        interval_cases k <;> norm_num at *
      rcases cut n dm lo with rfl|rfl
      · exact good_seven S size exclude
      · exact small (Or.inl rfl) S size prim
    · exact seven_edge three S size seven tiny
  by_cases dv:7∣n
  · obtain ⟨m,rfl⟩:=dv
    have nz:=NeZero.pos (7*m)
    letI : NeZero m:=⟨by omega⟩
    have sub:m∣7*m:=dvd_mul_left ..
    exact drop_seven (ih m (by omega) (cop.coprime_dvd_left sub)) S size prim seven
  have p5:=((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr five).symm
  have p7:=((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr dv).symm
  have part:n.Coprime 35:=p5.mul_right p7
  have no3 : ¬HasOrder S 3:=by
    rintro ⟨x,_,y,_,o⟩
    apply three
    simpa only [o,Nat.card_eq_fintype_card,Fintype.card_fin] using addOrderOf_dvd_card (x:=x-y)
  exact ToroidalEleven.sharp_all n part S size no3 bad
end ToroidalSeven
namespace ToroidalFiveFree
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalSevenCost ToroidalElevenCost
open ToroidalEleven (Primitive)
private theorem drop_three {m:ℕ} [NeZero m] (odd:Odd m) (ind:Strict m) (S:Finset (Fin (3*m)))
    (sz:S.card=3) (prim:Primitive S) (no:¬HasOrder S 3) :
    ∃P:Finset (Fin (3*m)),Packed S P ∧ 4*(3*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=3*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra ne
    have kill:=ToroidalEleven.lift_kill (q:=3) (m:=m) 1 x y (by change (1:ℕ)•(π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have notone : addOrderOf (x-y)≠1:=fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd).resolve_left notone⟩
  have size:(S.image π).card=3:=(card_image_of_injOn inj).trans sz
  have lower:=card_le_univ (S.image π)
  rw [Fintype.card_fin,size] at lower
  have bound (k:ℕ) (all:∀ x∈S.image π,∀ y∈S.image π,k • (x-y)=0) : m∣k := by
    have dv:=ToroidalEleven.exponent_dvd prim (3*k) (fun x hx y hy=>
      ToroidalEleven.lift_kill k x y (all _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy)))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) dv
  by_cases b:Bad11 (S.image π)
  · have dm: m∣11:=bound 11 b.1
    have m11:m=11:=((Nat.dvd_prime (by decide : Nat.Prime 11)).mp dm).resolve_left (by omega)
    exact ToroidalEleven.small_primitive (Or.inl (by simp [m11])) S sz prim
  by_cases e:Bad 7 (S.image π)
  · have dm:m∣7:=bound 7 e.1
    have m7:m=7:=((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dm).resolve_left (by omega)
    subst m;exact small21 S sz prim
  have room : ∃C:Finset (Fin m),Packed (S.image π) C ∧ 4*m ≤ 19*C.card := by
    by_cases gap:HasOrder (S.image π) 3
    · exact ToroidalEleven.odd_three odd _ size gap
    · exact ind _ size b e gap
  obtain ⟨C,pk,cap⟩:=room
  exact ToroidalThirteen.pull_ratio π S inj C pk cap
theorem sharp_all : ∀n:ℕ,n.Coprime 5 → Strict n := by
  apply by_primitive
  intro n cop ih inst S prim size no11 no7 no3
  by_cases even:2∣n
  · exact primitive_even cop even S size prim no3
  by_cases d:3∣n
  · obtain ⟨m,rfl⟩:=d
    have nz:=NeZero.pos (3*m)
    letI : NeZero m:=⟨by omega⟩
    have sub:m∣3*m:=dvd_mul_left ..
    have odd:Odd m:=Nat.not_even_iff_odd.mp (fun e=> even ((even_iff_two_dvd.mp e).trans sub))
    exact drop_three odd (ih m (by omega) (cop.coprime_dvd_left sub)) S size prim no3
  have cop3:=((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr d).symm
  exact ToroidalSeven.sharp_all n (cop3.mul_right cop) S size no11 no7
end ToroidalFiveFree
namespace ToroidalThreeFreeCost
open Finset ToroidalFiveCost ToroidalMixedPowerCost
open scoped Classical
noncomputable def fee {n:ℕ} [NeZero n] (S:Finset (Fin n)) : ℝ :=
  if S.card=2 ∧ All5 S then 5/2
  else if S.card=3 ∧ All10 S ∧ HasOrder S 5 then 5
  else ToroidalSevenCost.fee S
end ToroidalThreeFreeCost
namespace ToroidalSolitary
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
private noncomputable def odds (x : ℝ) := x/(1-x)
end ToroidalSolitary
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
namespace ToroidalGapMoment
open Finset
noncomputable def mean {I : Type*} [Fintype I] (f : I→ℝ) : ℝ :=
  (∑i,f i)/(Fintype.card I:ℝ)
def kick {I G : Type*} [DecidableEq I] [Zero G] (i : I) (z : G) (j : I) : G :=
  if j=i then z else 0
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def rowShape (A : G→Finset G) (v : G→G) (y : G) := univ.filter (fun i=> y-v i∈A i)
noncomputable def density (A : G→Finset G) (i : G) : ℝ := (A i).card/(Fintype.card G:ℝ)
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset ToroidalConvexCost
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def singletonRows (A : G→Finset G) (v : G→G) : ℕ :=
  (univ.filter (fun y=>(rowShape A v y).card=1)).card
end ToroidalGapMoment
namespace ToroidalGapMoment
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
def largeSquare (A : G→Finset G) (v:G→G) : ℕ :=
  ∑y,if 64<(rowShape A v y).card then (rowShape A v y).card^2 else 0
end ToroidalGapMoment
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
end ToroidalThreeFreeCost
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
namespace ToroidalFifteen
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalSevenCost ToroidalElevenCost
open ToroidalFiveCost (All10)
open ToroidalEleven (Primitive)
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
private theorem drop_three {m:ℕ} [NeZero m] (five:5∣m) (ind:Strict m) (S:Finset (Fin (3*m)))
    (sz:S.card=3) (prim:Primitive S) (no:¬HasOrder S 3) (no15:¬Bad15 S) :
    ∃P:Finset (Fin (3*m)),Packed S P ∧ 4*(3*m) ≤ 19*P.card := by
  classical
  let π:=ToroidalMixedGeometry.reduction (n:=3*m) (d:=m) (dvd_mul_left ..)
  have inj : Set.InjOn π S := by
    intro x hx y hy eq
    by_contra ne
    have kill:=ToroidalEleven.lift_kill (q:=3) (m:=m) 1 x y (by change (1:ℕ)•(π x-π y)=0;rw [eq,sub_self,smul_zero])
    rw [mul_one] at kill
    have dvd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have notone : addOrderOf (x-y)≠1:=fun h=> ne (sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h))
    exact no ⟨x,hx,y,hy,((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd).resolve_left notone⟩
  have size:(S.image π).card=3:=(card_image_of_injOn inj).trans sz
  have lower:=card_le_univ (S.image π)
  rw [Fintype.card_fin,size] at lower
  have bound (k:ℕ) (all:∀ x∈S.image π,∀ y∈S.image π,k • (x-y)=0) : m∣k := by
    have dv:=ToroidalEleven.exponent_dvd prim (3*k) (fun x hx y hy=>
      ToroidalEleven.lift_kill k x y (all _ (mem_image_of_mem π hx) _ (mem_image_of_mem π hy)))
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) dv
  have no11 : ¬Bad11 (S.image π) := fun h=>(by decide : ¬5∣11) (five.trans (bound 11 h.1))
  have no7 : ¬Bad 7 (S.image π) := fun h=>(by decide : ¬5∣7) (five.trans (bound 7 h.1))
  have local_small (h:m∣10 ∨ m∣15) : ∃P:Finset (Fin (3*m)),Packed S P ∧ 4*(3*m) ≤ 19*P.card := by
    have hi:m ≤ 15:=by
      rcases h with d|d
      · exact (Nat.le_of_dvd (by decide:0<10) d).trans (by decide)
      · exact Nat.le_of_dvd (by decide:0<15) d
    have cut : m=5 ∨ m=10 ∨ m=15 := by
      obtain ⟨k,eq⟩:=five
      omega
    apply small _ _ S sz prim no15
    rcases cut with h|h|h <;> omega
  by_cases ten:All10 (S.image π) ∧ HasOrder (S.image π) 5
  · exact local_small (Or.inl (bound 10 ten.1))
  by_cases fifteen:Bad15 (S.image π)
  · exact local_small (Or.inr (bound 15 (fifteen_kills fifteen)))
  have room : ∃C:Finset (Fin m),Packed (S.image π) C ∧ 4*m ≤ 19*C.card := by
    by_cases gap:HasOrder (S.image π) 3
    · have nt : ¬HasOrder (S.image π) 2 := by
        intro two
        apply (by decide:¬5∣6)
        apply five.trans (bound 6 ?_)
        intro x hx y hy
        by_cases same:x=y
        · simp [same]
        · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (ToroidalTripleJoint.six same size hx hy ⟨two,gap⟩)
      obtain ⟨C,ok,cap⟩:=ToroidalPrismPacking.with_three (S.image π) size gap
      rw [if_neg nt] at cap
      exact ⟨C,ok,by omega⟩
    · exact ind _ size no11 no7 ten gap fifteen
  obtain ⟨C,ok,cap⟩:=room
  exact ToroidalThirteen.pull_ratio π S inj C ok cap
theorem sharp_all : ∀n:ℕ,Strict n := by
  apply by_primitive
  intro n ih inst S prim size no11 no7 no10 no3 no15
  by_cases d3:3∣n
  · by_cases d5:5∣n
    · obtain ⟨m,rfl⟩:=d3
      have nz:=NeZero.pos (3*m)
      letI : NeZero m:=⟨by omega⟩
      have five:5∣m:=((by decide:Nat.Prime 5).dvd_mul.mp d5).resolve_left (by decide)
      exact drop_three five (ih m (by omega)) S size prim no3 no15
    · exact ToroidalFiveFree.sharp_all n ((by decide:Nat.Prime 5).coprime_iff_not_dvd.mpr d5).symm S size no11 no7 no3
  · exact ToroidalThreeFree.sharp_all n ((by decide:Nat.Prime 3).coprime_iff_not_dvd.mpr d3).symm S size no11 no7 no10
end ToroidalFifteen
namespace ToroidalFiveFree
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalElevenCost (Bad11)
private theorem packed_pair {n:ℕ} [NeZero n] (a b:Fin n) (P:Finset (Fin n))
    (apart:∀x∈P,x+(b-a)∉P) : Packed {a,b} P := by
  intro x hx y hy u hu v hv hit
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rw [hu,hv] at hit
  · exact add_right_cancel hit
  · exfalso;apply apart y hy
    rwa [show y+(b-a)=x by linear_combination (norm:=abel) -hit]
  · exfalso;apply apart x hx
    rwa [show x+(b-a)=y by linear_combination (norm:=abel) hit]
  · exact add_right_cancel hit
private theorem standard_order {n q:ℕ} (side:n.Coprime 5) (div:q∣n) (lo:2 ≤ q) (seven:q≠7) (three:q≠3) :
    2∣q ∨ 8 < q := by
  by_contra! h
  obtain ⟨odd,hi⟩:=h
  have five : ¬5∣q := fun d=>(by decide : ¬ Nat.Coprime 5 5) (side.coprime_dvd_left (d.trans div))
  interval_cases q <;> norm_num at *
private theorem pairs {n:ℕ} [NeZero n] (side:n.Coprime 5) (S:Finset (Fin n)) (two:S.card=2) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ ToroidalSevenCost.fee S*P.card := by
  classical
  obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp two
  let d:=b-a
  by_cases ord:addOrderOf d=7
  · have hit : HasOrder ({a,b}:Finset _) 7 := ⟨b,by simp,a,by simp,ord⟩
    obtain ⟨P,_,cap,apart⟩:=ToroidalFixedLong.pairRegion 3 (by decide) d (by omega) univ
    simp only [card_univ,Fintype.card_fin] at cap
    have r:3*(n:ℝ) ≤ 7*(P.card:ℝ):=by exact_mod_cast cap
    refine ⟨P,packed_pair a b P apart,?_⟩
    rw [ToroidalSevenCost.fee,if_pos ⟨two,hit⟩]
    linarith only [r]
  · have div : addOrderOf d∣n:=by simpa using addOrderOf_dvd_card (x:=d)
    have one:addOrderOf d≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
    have no7 : ¬HasOrder ({a,b}:Finset _) 7 := by
      rintro ⟨x,hx,y,hy,hxy⟩
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · simp at hxy
      · exact ord (by rwa [←neg_sub y x,addOrderOf_neg] at hxy)
      · exact ord hxy
      · simp at hxy
    by_cases gap:addOrderOf d=3
    · have hit : HasOrder ({a,b}:Finset _) 3:=⟨b,by simp,a,by simp,gap⟩
      obtain ⟨P,_,cap,ok⟩:=ToroidalMediumPrimeCost.greedy ({a,b}:Finset _) univ (card_pos.mp (by omega))
      simp only [card_univ,Fintype.card_fin,two] at cap
      rw [ToroidalSevenCost.fee,if_neg (fun h=> no7 h.2),if_neg (by omega),
        ToroidalElevenCost.fee,if_neg (by omega),ToroidalWideTripleCost.fee_two _ two,if_pos hit]
      exact ⟨P,ok,by exact_mod_cast (by simpa using cap : n ≤ 3*P.card)⟩
    have pos:=addOrderOf_pos d
    have sel : ∃P:Finset (Fin n),4*n ≤ 9*P.card ∧ ∀x∈P,x+d∉P := by
      rcases standard_order side div (by omega) ord gap with even|large
      · obtain ⟨P,_,bound,apart⟩:=ToroidalSixSparse.pairHalf d even univ
        simp only [card_univ,Fintype.card_fin] at bound
        exact ⟨P,by omega,apart⟩
      · obtain ⟨P,_,bound,apart⟩:=ToroidalFixedLong.pairRegion 4 (by decide) d large univ
        exact ⟨P,by simpa using bound,apart⟩
    obtain ⟨P,cap,apart⟩:=sel
    have r:4*(n:ℝ) ≤ 9*(P.card:ℝ):=by exact_mod_cast cap
    refine ⟨P,packed_pair a b P apart,?_⟩
    rw [ToroidalSevenCost.fee]
    split_ifs with short three
    · linarith only [r,show (0:ℝ) ≤ P.card from Nat.cast_nonneg _]
    · omega
    · rw [ToroidalElevenCost.fee,if_neg (by omega),ToroidalWideTripleCost.fee_two _ two]
      split_ifs <;> linarith only [r,show (0:ℝ) ≤ P.card from Nat.cast_nonneg _]
theorem packing {n:ℕ} [NeZero n] (side:n.Coprime 5) (S:Finset (Fin n)) (lo:2 ≤ S.card) (_hi:S.card ≤ 64) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ ToroidalSevenCost.fee S*P.card := by
  classical
  by_cases two:S.card=2
  · exact pairs side S two
  rw [ToroidalSevenCost.fee,if_neg (fun h=> two h.1)]
  by_cases bad7:S.card=3 ∧ Bad 7 S
  · obtain ⟨P,_,cap,ok⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
    simp only [card_univ,Fintype.card_fin,bad7.1] at cap
    rw [if_pos bad7]
    exact ⟨P,ok,by exact_mod_cast (by simpa using cap : n ≤ 7*P.card)⟩
  rw [if_neg bad7]
  by_cases bad:S.card=3 ∧ Bad11 S
  · obtain ⟨P,ok,cap⟩:=ToroidalEleven.bad_pack S bad.1 bad.2
    rw [ToroidalElevenCost.fee,if_pos bad]
    have r:2*(n:ℝ) ≤ 11*(P.card:ℝ):=by exact_mod_cast cap
    exact ⟨P,ok,by linarith only [r]⟩
  rw [ToroidalElevenCost.fee,if_neg bad]
  by_cases three:S.card=3
  · rw [ToroidalWideTripleCost.fee_three S three]
    by_cases ord:HasOrder S 3
    · obtain ⟨P,pk,bound⟩:=ToroidalPrismPacking.with_three S three ord
      by_cases tiny:HasOrder S 2
      · rw [if_pos tiny] at bound
        rw [if_pos (show Exceptional S from ⟨tiny,ord⟩)]
        exact ⟨P,pk,by exact_mod_cast (by omega : n ≤ 6*P.card)⟩
      · rw [if_neg tiny] at bound
        rw [if_neg (show ¬ Exceptional S from fun h=> tiny h.1)]
        have r : 2*(n:ℝ) ≤ 9*(P.card:ℝ):=by exact_mod_cast bound
        exact ⟨P,pk,by linarith only [r, (by positivity : (0:ℝ) ≤ P.card)]⟩
    · obtain ⟨P,pk,bound⟩:=sharp_all n side S three (fun h=> bad ⟨three,h⟩) (fun h=> bad7 ⟨three,h⟩) ord
      rw [if_neg (show ¬ Exceptional S from fun h=> ord h.2)]
      have r : 4*(n:ℝ) ≤ 19*(P.card:ℝ):=by exact_mod_cast bound
      exact ⟨P,pk,by linarith only [r]⟩
  obtain ⟨P,_,cost,pack⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
  simp only [card_univ,Fintype.card_fin] at cost
  have cv : (n:ℝ) ≤ ((S.card:ℝ)*((S.card:ℝ)-1)+1)*(P.card:ℝ) := by
    have h : (n:ℝ) ≤ (((S.card*(S.card-1)+1:ℕ):ℝ))*P.card := by exact_mod_cast cost
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] using h
  refine ⟨P,pack,?_⟩
  rw [ToroidalWideTripleCost.fee_large S (by omega)]
  dsimp only [ToroidalConvexCost.factorialTwo]
  convert cv using 1 <;> ring
end ToroidalFiveFree
namespace ToroidalFiveDiscount
open Finset ToroidalFourLarge ToroidalMixedPowerCost
open scoped Classical
noncomputable def fee {n : ℕ} [NeZero n] (S : Finset (Fin n)) : ℝ :=
  if S.card = 2 ∧ HasOrder S 21 then 21/10
  else if S.card = 2 ∧ (HasOrder S 2 ∨ HasOrder S 6) then 2
  else ToroidalSevenCost.fee S
private theorem shape_of_order {n r : ℕ} [NeZero n] (S : Finset (Fin n))
    (two : S.card = 2) (gt : 1 < r) (hit : HasOrder S r) :
    ∃ a b : Fin n, ({a,b} : Finset _) = S ∧ addOrderOf (b-a) = r := by
  obtain ⟨b,hb,a,ha,ord⟩ := hit
  have ne : a ≠ b := by
    rintro rfl
    simp at ord
    omega
  refine ⟨a,b,eq_of_subset_of_card_le ?_ ?_,ord⟩
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · simp [two,ne]
theorem pair21 {n : ℕ} [NeZero n] (S R : Finset (Fin n)) (two : S.card = 2)
    (hit : HasOrder S 21) :
    ∃ P ⊆ R, 10*R.card ≤ 21*P.card ∧ Packed S P := by
  obtain ⟨a,b,shape,ord⟩ := shape_of_order S two (by decide : 1 < 21) hit
  obtain ⟨P,sub,cap,apart⟩ := ToroidalFixedLong.pairRegion 10 (by decide) (b-a) (by omega) R
  exact ⟨P,sub,cap,shape ▸ ToroidalFiveFree.packed_pair a b P apart⟩
theorem pair_even {n r : ℕ} [NeZero n] (S R : Finset (Fin n)) (two : S.card = 2)
    (gt : 1 < r) (even : 2 ∣ r) (hit : HasOrder S r) :
    ∃ P ⊆ R, R.card ≤ 2*P.card ∧ Packed S P := by
  obtain ⟨a,b,shape,ord⟩ := shape_of_order S two gt hit
  obtain ⟨P,sub,cap,apart⟩ := ToroidalSixSparse.pairHalf (b-a) (ord.symm ▸ even) R
  exact ⟨P,sub,cap,shape ▸ ToroidalFiveFree.packed_pair a b P apart⟩
theorem packing {n : ℕ} [NeZero n] (side : n.Coprime 5) (S : Finset (Fin n))
    (lo : 2 ≤ S.card) (hi : S.card ≤ 64) :
    ∃ P : Finset (Fin n), Packed S P ∧ (n : ℝ) ≤ fee S * P.card := by
  classical
  by_cases oddGap : S.card = 2 ∧ HasOrder S 21
  · obtain ⟨P,_,cap,packed⟩ := pair21 S univ oddGap.1 oddGap.2
    simp only [card_univ,Fintype.card_fin] at cap
    have realCap : 10*(n:ℝ) ≤ 21*(P.card:ℝ) := by exact_mod_cast cap
    refine ⟨P,packed,?_⟩
    rw [fee,if_pos oddGap]
    linarith only [realCap]
  by_cases evenGap : S.card = 2 ∧ (HasOrder S 2 ∨ HasOrder S 6)
  · have place : ∃ P ⊆ (univ : Finset (Fin n)), (univ : Finset (Fin n)).card ≤ 2*P.card ∧ Packed S P := by
      rcases evenGap.2 with hit | hit
      · exact pair_even S univ evenGap.1 (by decide : 1 < 2) (by decide) hit
      · exact pair_even S univ evenGap.1 (by decide : 1 < 6) (by decide) hit
    obtain ⟨P,_,cap,packed⟩ := place
    simp only [card_univ,Fintype.card_fin] at cap
    refine ⟨P,packed,?_⟩
    rw [fee,if_neg oddGap,if_pos evenGap]
    exact_mod_cast cap
  simpa only [fee,if_neg oddGap,if_neg evenGap] using ToroidalFiveFree.packing side S lo hi
end ToroidalFiveDiscount
namespace ToroidalFive
open Finset ToroidalFourLarge ToroidalFiveCost
open ToroidalPrimeLane (low high)
private theorem local_ten {d n:ℕ} [NeZero n] (div:d∣n) (ten:d∣10)
    (S:Finset (Fin n)) (sz:S.card=3) (all:∀x∈S,∀y∈S,d•(x-y)=0) :
    ∃P:Finset (Fin n),Packed S P ∧ n ≤ 5*P.card := by
  classical
  obtain ⟨m,rfl⟩:=div
  letI : NeZero d := ⟨fun e=>(NeZero.ne (d*m)) (by simp [e])⟩
  letI : NeZero m := ⟨fun e=>(NeZero.ne (d*m)) (by simp [e])⟩
  obtain ⟨z,hz⟩:=card_pos.mp (show 0 < S.card by omega)
  have flat (x:Fin (d*m)) (hx:x∈S) : low x=low z := Fin.ext
    (((ToroidalEleven.kill_iff d x z).mp (all x hx z hz)).mul_left_cancel' (NeZero.ne d))
  have card: (S.image high).card=3 := (ToroidalPrimeLane.card_high S (low z) flat).trans sz
  obtain ⟨C,_,room,pack⟩:=ToroidalMediumPrimeCost.greedy (S.image high) univ (card_pos.mp (show 0<(S.image high).card by omega))
  simp only [card_univ,Fintype.card_fin,card] at room
  have cut (u:ℕ) (ub:u ≤ 10) (dv:u∣10) : u ≤ 5 ∨ u=10 := by
    interval_cases u <;> norm_num at *
  have cap:d ≤ 7*C.card:=room
  have pos:=NeZero.pos d
  have count : d ≤ 5*C.card := by
    rcases cut d (Nat.le_of_dvd (by decide : 0<10) ten) ten with le|eq <;> omega
  obtain ⟨P,ok,eq⟩:=ToroidalPrimeLane.equal_lane S (low z) flat C pack
  exact ⟨P,ok,by rw [eq,←Nat.mul_assoc];exact Nat.mul_le_mul_right m count⟩
theorem ten_pack {n:ℕ} [NeZero n] (S:Finset (Fin n)) (size:S.card=3) (all:All10 S) :
    ∃P:Finset (Fin n),Packed S P ∧ n ≤ 5*P.card := by
  apply local_ten (Nat.gcd_dvd_left n 10) (Nat.gcd_dvd_right n 10) S size
  intro x hx y hy
  apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
  have div:addOrderOf (x-y)∣n:=by simpa using addOrderOf_dvd_card (x:=x-y)
  exact Nat.dvd_gcd div (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (all x hx y hy))
end ToroidalFive
namespace ToroidalFifteen
open Finset ToroidalFourLarge ToroidalMixedPowerCost ToroidalSevenCost
open ToroidalElevenCost (Bad11)
open ToroidalFiveCost (All10)
open ToroidalPrimeLane (low high)
open scoped Classical
private theorem fifteen_pack {n:ℕ} [NeZero n] (S:Finset (Fin n)) (sz:S.card=3) (bad:Bad15 S) :
    ∃P:Finset (Fin n),Packed S P ∧ n ≤ 5*P.card := by
  have kills:=ToroidalFifteen.fifteen_kills bad
  obtain ⟨_,d,ord,_⟩:=bad
  have div:15∣n:=by simpa only [←ord,Fintype.card_fin] using addOrderOf_dvd_card (x:=d)
  obtain ⟨m,rfl⟩:=div
  letI : NeZero m:=⟨fun e=>(NeZero.ne (15*m)) (by simp [e])⟩
  obtain ⟨z,hz⟩:=card_pos.mp (show 0 < S.card by omega)
  have flat (x:Fin (15*m)) (hx:x∈S) : low x=low z := Fin.ext
    (((ToroidalEleven.kill_iff 15 x z).mp (kills x hx z hz)).mul_left_cancel' (by decide : 15≠0))
  have card: (S.image high).card=3 := (ToroidalPrimeLane.card_high S (low z) flat).trans sz
  obtain ⟨C,_,room,pk⟩:=ToroidalMediumPrimeCost.greedy (S.image high) univ (card_pos.mp (show 0<(S.image high).card by omega))
  simp only [card_univ,Fintype.card_fin,card] at room
  have count : 15 ≤ 5*C.card:=by omega
  obtain ⟨P,ok,eq⟩:=ToroidalPrimeLane.equal_lane S (low z) flat C pk
  exact ⟨P,ok,by rw [eq,←Nat.mul_assoc];exact Nat.mul_le_mul_right m count⟩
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
private theorem pair_packing {n:ℕ} [NeZero n] (S:Finset (Fin n)) (two:S.card=2) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ fee S*P.card := by
  obtain ⟨a,b,ne,rfl⟩:=card_eq_two.mp two
  let q:=addOrderOf (b-a)
  have pos:=addOrderOf_pos (b-a)
  have one:q≠1:=fun h=> ne ((sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp h)).symm)
  have ge:2 ≤ q:=by omega
  have size:=pair_order a b ne
  have k:0 < q/2:=by omega
  obtain ⟨P,cap,apart⟩ : ∃P:Finset (Fin n),(q/2)*n ≤ q*P.card ∧ ∀x∈P,x+(b-a)∉P := by
    by_cases even:2∣q
    · obtain ⟨P,_,room,ok⟩:=ToroidalSixSparse.pairHalf (b-a) even univ
      simp only [card_univ,Fintype.card_fin] at room
      refine ⟨P,?_,ok⟩
      calc (q/2)*n≤(q/2)*(2*P.card):=Nat.mul_le_mul_left _ room
           _=q*P.card:=by rw [←Nat.mul_assoc,Nat.div_mul_cancel even]
    · have odd:q=2*(q/2)+1:=by omega
      obtain ⟨P,_,room,ok⟩:=ToroidalFixedLong.pairRegion (q/2) k (b-a) (by change 2*(q/2) < q;omega) univ
      simp only [card_univ,Fintype.card_fin] at room
      exact ⟨P,by simpa only [←odd] using room,ok⟩
  have kp:0<((q/2:ℕ):ℝ):=by exact_mod_cast k
  have val:((q/2:ℕ):ℝ)*(n:ℝ)≤(q:ℝ)*(P.card:ℝ):=by exact_mod_cast cap
  refine ⟨P,ToroidalFiveFree.packed_pair a b P apart,?_⟩
  rw [fee,if_pos two,size,div_mul_eq_mul_div,le_div_iff₀ kp]
  linarith only [val]
theorem packing {n:ℕ} [NeZero n] (S:Finset (Fin n)) (lo:2 ≤ S.card) (hi:S.card ≤ 64) :
    ∃P:Finset (Fin n),Packed S P ∧ (n:ℝ) ≤ fee S*P.card := by
  classical
  by_cases two:S.card=2
  · exact pair_packing S two
  rw [fee,if_neg two]
  by_cases small:S.card=3 ∧ (Bad15 S ∨ (All10 S ∧ HasOrder S 5))
  · have wins : ∃P:Finset (Fin n),Packed S P ∧ n ≤ 5*P.card := by
      rcases small.2 with fifteen|ten
      · exact fifteen_pack S small.1 fifteen
      · exact ToroidalFive.ten_pack S small.1 ten.1
    obtain ⟨P,ok,cap⟩:=wins
    rw [if_pos small]
    exact ⟨P,ok,by exact_mod_cast cap⟩
  rw [if_neg small]
  rw [ToroidalSevenCost.fee,if_neg (fun h=> two h.1)]
  by_cases bad7:S.card=3 ∧ Bad 7 S
  · obtain ⟨P,_,cap,ok⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
    simp only [card_univ,Fintype.card_fin,bad7.1] at cap
    rw [if_pos bad7]
    exact ⟨P,ok,by exact_mod_cast (by simpa using cap : n ≤ 7*P.card)⟩
  rw [if_neg bad7]
  by_cases bad:S.card=3 ∧ Bad11 S
  · obtain ⟨P,ok,cap⟩:=ToroidalEleven.bad_pack S bad.1 bad.2
    rw [ToroidalElevenCost.fee,if_pos bad]
    have r:2*(n:ℝ) ≤ 11*(P.card:ℝ):=by exact_mod_cast cap
    exact ⟨P,ok,by linarith only [r]⟩
  rw [ToroidalElevenCost.fee,if_neg bad]
  by_cases three:S.card=3
  · rw [ToroidalWideTripleCost.fee_three S three]
    by_cases ord:HasOrder S 3
    · obtain ⟨P,pk,bound⟩:=ToroidalPrismPacking.with_three S three ord
      by_cases tiny:HasOrder S 2
      · rw [if_pos tiny] at bound
        rw [if_pos (show Exceptional S from ⟨tiny,ord⟩)]
        exact ⟨P,pk,by exact_mod_cast (by omega : n ≤ 6*P.card)⟩
      · rw [if_neg tiny] at bound
        rw [if_neg (show ¬ Exceptional S from fun h=> tiny h.1)]
        have r : 2*(n:ℝ) ≤ 9*(P.card:ℝ):=by exact_mod_cast bound
        exact ⟨P,pk,by linarith only [r, (by positivity : (0:ℝ) ≤ P.card)]⟩
    · obtain ⟨P,pk,bound⟩:=sharp_all n S three (fun h=> bad ⟨three,h⟩) (fun h=> bad7 ⟨three,h⟩) (fun h=> small ⟨three,Or.inr h⟩) ord (fun h=> small ⟨three,Or.inl h⟩)
      rw [if_neg (show ¬ Exceptional S from fun h=> ord h.2)]
      have r : 4*(n:ℝ) ≤ 19*(P.card:ℝ):=by exact_mod_cast bound
      exact ⟨P,pk,by linarith only [r]⟩
  obtain ⟨P,_,cost,pack⟩:=ToroidalMediumPrimeCost.greedy S univ (card_pos.mp (by omega))
  simp only [card_univ,Fintype.card_fin] at cost
  have cv : (n:ℝ) ≤ ((S.card:ℝ)*((S.card:ℝ)-1)+1)*(P.card:ℝ) := by
    have h : (n:ℝ) ≤ (((S.card*(S.card-1)+1:ℕ):ℝ))*P.card := by exact_mod_cast cost
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] using h
  refine ⟨P,pack,?_⟩
  rw [ToroidalWideTripleCost.fee_large S (by omega)]
  dsimp only [ToroidalConvexCost.factorialTwo]
  convert cv using 1 <;> ring
end ToroidalFifteen
class ToroidalRowRule where
  charge : {n:ℕ} → [NeZero n] → Finset (Fin n) → ℝ
  small : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card ≤ 1 → charge S=0
  pair : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=2 → 2 ≤ charge S ∧ charge S ≤ 3
  triple : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), S.card=3 → 4 ≤ charge S ∧ charge S ≤ 7
  large : ∀{n:ℕ} [NeZero n] (S:Finset (Fin n)), 4 ≤ S.card → charge S=(S.card:ℝ)^2-S.card+1
namespace ToroidalFifteen
open Finset ToroidalConvexCost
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
theorem OMA.solution : OMA.R_mo_271115_R8_H2_R1.H3 := by
  classical
  intro n inst
  constructor
  · intro S
    change (S.card≤1 → ToroidalR7Price.value S=0) ∧
      (S.card=2 → 2≤ToroidalR7Price.value S ∧ ToroidalR7Price.value S≤3) ∧
      (S.card=3 → 4≤ToroidalR7Price.value S ∧ ToroidalR7Price.value S≤7) ∧
      (4≤S.card → ToroidalR7Price.value S=(S.card:ℝ)^2-S.card+1)
    rw [ToroidalR7Price.agrees]
    exact ⟨RoughN55.ToroidalFifteen.rule.small S,RoughN55.ToroidalFifteen.rule.pair S,
      RoughN55.ToroidalFifteen.rule.triple S,RoughN55.ToroidalFifteen.rule.large S⟩
  · intro S lo hi
    obtain ⟨P,ok,cap⟩:=RoughN55.ToroidalFifteen.packing S lo hi
    refine ⟨P,ok,?_⟩
    change (n:ℝ)≤ToroidalR7Price.value S*P.card
    rwa [ToroidalR7Price.agrees]
