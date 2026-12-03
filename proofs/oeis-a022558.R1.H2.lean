import OMAReductions.R_oeis_a022558_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
namespace A022558Comb
open List (length_append length_singleton append_assoc getElem_mem getElem_take getElem_drop getElem_map nodup_append map_congr_left mem_append mem_singleton getElem_of_mem length_take length_drop length_map take_append_of_le_length take_of_length_le drop_append drop_eq_nil_of_le nil_append drop_zero cons_append singleton_append drop_succ_cons length_cons length_nil map_map map_id' mem_map nodup_cons filter_append filter_map filter_congr mem_reverse reverse_reverse length_reverse drop_drop take_zero append_nil mem_cons nodup_iff_injective_getElem getElem_reverse getElem_range length_range mem_toFinset filter_eq_self filter_eq_nil_iff)
open Finset (mem_image mem_biUnion mem_product sum_congr card_image_of_injOn card_range card_biUnion sum_const)
open OMA.S_oeis_a022558 OMA.R_oeis_a022558_R1
section PermList
def _b0 (l:List ℕ):Prop :=
  ∀ i j k t:ℕ,i < j→j < k→k < t→t < l.length →
    ¬ (l[j]! < l[i]!∧l[i]! < l[t]!∧l[t]! < l[k]!)
def _br (l:List ℕ):Prop :=
  ∀ i₁ i₂ i₃ i₄ i₅ i₆:ℕ,
    i₁ < i₂→i₂ < i₃→i₃ < i₄→i₄ < i₅→i₅ < i₆→i₆ < l.length →
    ¬ (l[i₄]! < l[i₁]!∧l[i₁]! < l[i₅]!∧l[i₅]! < l[i₂]! ∧
       l[i₂]! < l[i₆]!∧l[i₆]! < l[i₃]!)
def InD (l:List ℕ):Prop:=_b0 l∧_br l
instance (l:List ℕ):Decidable (_b0 l):=by
  unfold _b0
  have hiff:(∀ i j k t:ℕ,i < j→j < k→k < t→t < l.length →
      ¬ (l[j]! < l[i]!∧l[i]! < l[t]!∧l[t]! < l[k]!)) ↔
      (∀ i ∈ Finset.range l.length,∀ j ∈ Finset.range l.length,
        ∀ k ∈ Finset.range l.length,∀ t ∈ Finset.range l.length,
        i < j→j < k→k < t→¬ (l[j]! < l[i]!∧l[i]! < l[t]!∧l[t]! < l[k]!)):=by
    constructor
    · intro h i _ j _ k _ t ht hij hjk hkt;exact h i j k t hij hjk hkt (Finset.mem_range.mp ht)
    · intro h i j k t hij hjk hkt ht;exact h i (Finset.mem_range.mpr (by omega)) j (Finset.mem_range.mpr (by omega))
        k (Finset.mem_range.mpr (by omega)) t (Finset.mem_range.mpr ht) hij hjk hkt
  exact decidable_of_iff _ hiff.symm
instance (l:List ℕ):Decidable (_br l):=by
  unfold _br
  have hiff:(∀ i₁ i₂ i₃ i₄ i₅ i₆:ℕ,
      i₁ < i₂→i₂ < i₃→i₃ < i₄→i₄ < i₅→i₅ < i₆→i₆ < l.length →
      ¬ (l[i₄]! < l[i₁]!∧l[i₁]! < l[i₅]!∧l[i₅]! < l[i₂]! ∧
         l[i₂]! < l[i₆]!∧l[i₆]! < l[i₃]!)) ↔
      (∀ i₁ ∈ Finset.range l.length,∀ i₂ ∈ Finset.range l.length,
        ∀ i₃ ∈ Finset.range l.length,∀ i₄ ∈ Finset.range l.length,
        ∀ i₅ ∈ Finset.range l.length,∀ i₆ ∈ Finset.range l.length,
        i₁ < i₂→i₂ < i₃→i₃ < i₄→i₄ < i₅→i₅ < i₆ →
        ¬ (l[i₄]! < l[i₁]!∧l[i₁]! < l[i₅]!∧l[i₅]! < l[i₂]! ∧
           l[i₂]! < l[i₆]!∧l[i₆]! < l[i₃]!)):=by
    constructor
    · intro h i₁ _ i₂ _ i₃ _ i₄ _ i₅ _ i₆ hi₆ h12 h23 h34 h45 h56;exact h i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 (Finset.mem_range.mp hi₆)
    · intro h i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆;exact h i₁ (Finset.mem_range.mpr (by omega)) i₂ (Finset.mem_range.mpr (by omega))
        i₃ (Finset.mem_range.mpr (by omega)) i₄ (Finset.mem_range.mpr (by omega))
        i₅ (Finset.mem_range.mpr (by omega)) i₆ (Finset.mem_range.mpr hi₆) h12 h23 h34 h45 h56
  exact decidable_of_iff _ hiff.symm
instance (l:List ℕ):Decidable (InD l):=inferInstanceAs (Decidable (_∧_))
lemma _bq {n:ℕ} (p:Equiv.Perm (Fin n)) :
    AvoidsPattern p ![2,1,4,3]↔AvoidsPattern p⁻¹ ![2,1,4,3]:=by
  suffices h:∀ q:Equiv.Perm (Fin n),
      AvoidsPattern q ![2,1,4,3]→AvoidsPattern q⁻¹ ![2,1,4,3] by
    exact ⟨h p,fun hinv=>by simpa using h p⁻¹ hinv⟩
  intro q hq ⟨pos,hpos⟩;apply hq;have h10:q⁻¹ (pos 1) < q⁻¹ (pos 0):=(hpos 1 0).mpr (by decide);have h03:q⁻¹ (pos 0) < q⁻¹ (pos 3):=(hpos 0 3).mpr (by decide);have h32:q⁻¹ (pos 3) < q⁻¹ (pos 2):=(hpos 3 2).mpr (by decide);have hp01:pos 0 < pos 1:=pos.strictMono (by decide);have hp12:pos 1 < pos 2:=pos.strictMono (by decide);have hp23:pos 2 < pos 3:=pos.strictMono (by decide);let f:Fin 4→Fin n:=![q⁻¹ (pos 1),q⁻¹ (pos 0),q⁻¹ (pos 3),q⁻¹ (pos 2)];have hf:StrictMono f:=by
    intro a b hab;fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;>
      first | exact h10 | exact h03 | exact h32 | exact h10.trans h03 | exact h03.trans h32 | exact (h10.trans h03).trans h32
  refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩;fin_cases a <;> fin_cases b <;> simp [f,Equiv.apply_symm_apply]
lemma _bd {n:ℕ} (p:Equiv.Perm (Fin n)) :
    AvoidsPattern p ![4,1,5,2,6,3]↔AvoidsPattern p⁻¹ ![2,4,6,1,3,5]:=by
  constructor
  · intro hp ⟨pos,hpos⟩;apply hp;have h30:(p.symm (pos 3)).1 < (p.symm (pos 0)).1:=(hpos 3 0).mpr (by decide);have h04:(p.symm (pos 0)).1 < (p.symm (pos 4)).1:=(hpos 0 4).mpr (by decide);have h41:(p.symm (pos 4)).1 < (p.symm (pos 1)).1:=(hpos 4 1).mpr (by decide);have h15:(p.symm (pos 1)).1 < (p.symm (pos 5)).1:=(hpos 1 5).mpr (by decide);have h52:(p.symm (pos 5)).1 < (p.symm (pos 2)).1:=(hpos 5 2).mpr (by decide);have hp01:(pos 0).1 < (pos 1).1:=pos.strictMono (by decide);have hp12:(pos 1).1 < (pos 2).1:=pos.strictMono (by decide);have hp23:(pos 2).1 < (pos 3).1:=pos.strictMono (by decide);have hp34:(pos 3).1 < (pos 4).1:=pos.strictMono (by decide);have hp45:(pos 4).1 < (pos 5).1:=pos.strictMono (by decide);let f:Fin 6→Fin n :=
      ![p.symm (pos 3),p.symm (pos 0),p.symm (pos 4),p.symm (pos 1),p.symm (pos 5),p.symm (pos 2)]
    have hf:StrictMono f:=by
      intro a b hab;fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩;fin_cases a <;> fin_cases b <;> simp [f,Equiv.apply_symm_apply]
  · intro hp ⟨pos,hpos⟩;apply hp;have h13:(p (pos 1)).1 < (p (pos 3)).1:=(hpos 1 3).mpr (by decide);have h35:(p (pos 3)).1 < (p (pos 5)).1:=(hpos 3 5).mpr (by decide);have h50:(p (pos 5)).1 < (p (pos 0)).1:=(hpos 5 0).mpr (by decide);have h02:(p (pos 0)).1 < (p (pos 2)).1:=(hpos 0 2).mpr (by decide);have h24:(p (pos 2)).1 < (p (pos 4)).1:=(hpos 2 4).mpr (by decide);have hp01:(pos 0).1 < (pos 1).1:=pos.strictMono (by decide);have hp12:(pos 1).1 < (pos 2).1:=pos.strictMono (by decide);have hp23:(pos 2).1 < (pos 3).1:=pos.strictMono (by decide);have hp34:(pos 3).1 < (pos 4).1:=pos.strictMono (by decide);have hp45:(pos 4).1 < (pos 5).1:=pos.strictMono (by decide);let f:Fin 6→Fin n :=
      ![p (pos 1),p (pos 3),p (pos 5),p (pos 0),p (pos 2),p (pos 4)]
    have hf:StrictMono f:=by
      intro a b hab;fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩;fin_cases a <;> fin_cases b <;> simp [f,Equiv.symm_apply_apply]
lemma _bm {n:ℕ} (p:Equiv.Perm (Fin n)) :
    AvoidsPattern p ![2,1,4,3]↔_b0 (List.ofFn (fun i:Fin n=>(p i).1)):=by
  set l:=List.ofFn (fun i:Fin n=>(p i).1);have hlen:l.length=n:=List.length_ofFn;have hget:∀ (x:ℕ) (hx:x < n),l[x]! =(p ⟨x,hx⟩).1:=fun x hx=>by simp [l,hx]
  constructor
  · intro hp i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;apply hp;have hi:i < n:=by omega
    have hj:j < n:=by omega
    have hk:k < n:=by omega
    have htn:t < n:=by omega
    rw [hget j hj,hget i hi] at h1;rw [hget i hi,hget t htn] at h2;rw [hget t htn,hget k hk] at h3;let f:Fin 4→Fin n:=![⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨t,htn⟩];have hf:StrictMono f:=by
      intro a b hab;fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩;fin_cases a <;> fin_cases b <;> simp [f] <;> omega
  · rintro hl ⟨pos,hpos⟩;have hi0:(pos 0).1 < (pos 1).1:=pos.strictMono (by decide);have hi1:(pos 1).1 < (pos 2).1:=pos.strictMono (by decide);have hi2:(pos 2).1 < (pos 3).1:=pos.strictMono (by decide);have h10:(p (pos 1)).1 < (p (pos 0)).1:=(hpos 1 0).mpr (by decide);have h03:(p (pos 0)).1 < (p (pos 3)).1:=(hpos 0 3).mpr (by decide);have h32:(p (pos 3)).1 < (p (pos 2)).1:=(hpos 3 2).mpr (by decide);apply hl (pos 0).1 (pos 1).1 (pos 2).1 (pos 3).1 hi0 hi1 hi2 (by rw [hlen];exact (pos 3).isLt);rw [hget _ (pos 1).isLt,hget _ (pos 0).isLt,hget _ (pos 3).isLt,hget _ (pos 2).isLt];exact ⟨h10,h03,h32⟩
lemma _a7 {n:ℕ} (p:Equiv.Perm (Fin n)) :
    AvoidsPattern p ![2,4,6,1,3,5]↔_br (List.ofFn (fun i:Fin n=>(p i).1)):=by
  set l:=List.ofFn (fun i:Fin n=>(p i).1);have hlen:l.length=n:=List.length_ofFn;have hget:∀ (x:ℕ) (hx:x < n),l[x]! =(p ⟨x,hx⟩).1:=fun x hx=>by simp [l,hx]
  constructor
  · intro hp i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;apply hp;have hi1:i₁ < n:=by omega
    have hi2:i₂ < n:=by omega
    have hi3:i₃ < n:=by omega
    have hi4:i₄ < n:=by omega
    have hi5:i₅ < n:=by omega
    have hi6:i₆ < n:=by omega
    rw [hget i₄ hi4,hget i₁ hi1] at h1;rw [hget i₁ hi1,hget i₅ hi5] at h2;rw [hget i₅ hi5,hget i₂ hi2] at h3;rw [hget i₂ hi2,hget i₆ hi6] at h4;rw [hget i₆ hi6,hget i₃ hi3] at h5;let f:Fin 6→Fin n:=![⟨i₁,hi1⟩,⟨i₂,hi2⟩,⟨i₃,hi3⟩,⟨i₄,hi4⟩,⟨i₅,hi5⟩,⟨i₆,hi6⟩];have hf:StrictMono f:=by
      intro a b hab;fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono f hf,fun a b=>?_⟩;fin_cases a <;> fin_cases b <;> simp [f] <;> omega
  · rintro hl ⟨pos,hpos⟩;have hi0:(pos 0).1 < (pos 1).1:=pos.strictMono (by decide);have hi1:(pos 1).1 < (pos 2).1:=pos.strictMono (by decide);have hi2:(pos 2).1 < (pos 3).1:=pos.strictMono (by decide);have hi3:(pos 3).1 < (pos 4).1:=pos.strictMono (by decide);have hi4:(pos 4).1 < (pos 5).1:=pos.strictMono (by decide);have h30:(p (pos 3)).1 < (p (pos 0)).1:=(hpos 3 0).mpr (by decide);have h04:(p (pos 0)).1 < (p (pos 4)).1:=(hpos 0 4).mpr (by decide);have h41:(p (pos 4)).1 < (p (pos 1)).1:=(hpos 4 1).mpr (by decide);have h15:(p (pos 1)).1 < (p (pos 5)).1:=(hpos 1 5).mpr (by decide);have h52:(p (pos 5)).1 < (p (pos 2)).1:=(hpos 5 2).mpr (by decide);apply hl (pos 0).1 (pos 1).1 (pos 2).1 (pos 3).1 (pos 4).1 (pos 5).1
      hi0 hi1 hi2 hi3 hi4 (by rw [hlen];exact (pos 5).isLt)
    rw [hget _ (pos 3).isLt,hget _ (pos 0).isLt,hget _ (pos 4).isLt,
      hget _ (pos 1).isLt,hget _ (pos 5).isLt,hget _ (pos 2).isLt]
    exact ⟨h30,h04,h41,h15,h52⟩
lemma _c {n:ℕ} (l:List ℕ) :
    l.Perm (List.range n)↔l.length=n∧l.Nodup∧∀ x ∈ l,x < n:=by
  constructor
  · intro hp
    exact ⟨hp.length_eq.trans length_range,hp.nodup_iff.mpr List.nodup_range,
      fun x hx=>List.mem_range.mp (hp.mem_iff.mp hx)⟩
  · rintro ⟨hlen,hnd,hlt⟩;refine List.perm_ext_iff_of_nodup hnd List.nodup_range |>.mpr ?_;have hsub:l.toFinset ⊆ Finset.range n:=fun x hx =>
      Finset.mem_range.mpr (hlt x (mem_toFinset.mp hx))
    have qa:(Finset.range n).card ≤ l.toFinset.card:=by
      rw [List.toFinset_card_of_nodup hnd,card_range,hlen]
    have hset:l.toFinset=Finset.range n:=Finset.eq_of_subset_of_card_le hsub qa;intro x;rw [← mem_toFinset,hset,Finset.mem_range,List.mem_range]
noncomputable def _al (n:ℕ) :
    Equiv.Perm (Fin n) ≃ {l:List ℕ // l.Perm (List.range n)} where
  toFun:=fun p =>
    ⟨List.ofFn (fun i:Fin n=>(p i).1),(_c _).mpr
      ⟨List.length_ofFn,
       List.nodup_ofFn.mpr (fun a b h=>p.injective (Fin.ext h)),
       fun x hx=>by
         rcases List.mem_ofFn.mp hx with ⟨i,rfl⟩
         exact (p i).isLt⟩⟩
  invFun:=fun ⟨l,hl⟩ =>
    have hpr:=(_c l).mp hl
    let f:Fin n→Fin n:=fun i=>⟨l[i.1]'(by omega),hpr.2.2 _ (getElem_mem _)⟩
    have hf_inj:Function.Injective f:=fun i j hij=>by
      have:l[i.1]'(by omega)=l[j.1]'(by omega):=congrArg Fin.val hij
      exact Fin.ext (hpr.2.1.getElem_inj_iff.mp this)
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj,rfl⟩)
  left_inv:=fun p=>by
    ext i:1
    simp [Equiv.ofBijective]
  right_inv:=fun ⟨l,hl⟩=>by
    apply Subtype.ext
    have hpr:=(_c l).mp hl
    apply List.ext_getElem
    · simp [hpr.1]
    · intro k hk1 hk2
      simp [Equiv.ofBijective]
abbrev DList (n:ℕ):={l:List ℕ // l.Perm (List.range n)∧InD l}
noncomputable def _cA (n:ℕ) :
    {perm:Equiv.Perm (Fin n) //
      AvoidsPattern perm ![2,1,4,3]∧AvoidsPattern perm ![4,1,5,2,6,3]} ≃
    DList n where
  toFun:=fun ⟨p,h1,h2⟩ =>
    ⟨(_al n p⁻¹).1,(_al n p⁻¹).2,
      (_bm p⁻¹).mp ((_bq p).mp h1),
      (_a7 p⁻¹).mp ((_bd p).mp h2)⟩
  invFun:=fun ⟨l,hperm,h1,h2⟩ =>
    let q:=(_al n).symm ⟨l,hperm⟩
    have hql:(_al n q).1=l :=
      congrArg Subtype.val ((_al n).apply_symm_apply ⟨l,hperm⟩)
    ⟨q⁻¹,
      (_bq q⁻¹).mpr (by
        rw [inv_inv,_bm];dsimp [_al] at hql;rwa [hql]),
      (_bd q⁻¹).mpr (by
        rw [inv_inv,_a7];dsimp [_al] at hql;rwa [hql])⟩
  left_inv:=fun ⟨p,_,_⟩=>by
    apply Subtype.ext
    simp
  right_inv:=fun ⟨l,hperm,_,_⟩=>by
    apply Subtype.ext
    dsimp only
    rw [inv_inv]
    exact congrArg Subtype.val ((_al n).apply_symm_apply ⟨l,hperm⟩)
lemma _aS (n:ℕ) :
    Nat.card {perm:Equiv.Perm (Fin n) //
      AvoidsPattern perm ![2,1,4,3]∧AvoidsPattern perm ![4,1,5,2,6,3]} =
    Nat.card (DList n) :=
  Nat.card_congr (_cA n)
end PermList
section OrderIsoStd
lemma _a {l:List ℕ} {i:ℕ} (hi:i < l.length) :
    l[i]! =l[i]:=by
  simp [getElem!_pos,hi]
lemma InD.of_order_equiv {l₁ l₂:List ℕ} (hlen:l₁.length=l₂.length)
    (hord:∀ i j:ℕ,i < l₁.length→j < l₁.length→(l₁[i]! < l₁[j]!↔l₂[i]! < l₂[j]!)) :
    InD l₁↔InD l₂:=by
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨fun i j k t hij hjk hkt ht ⟨a,b,c⟩=>?_,
            fun i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨a,b,c,d,e⟩=>?_⟩
    · apply h1 i j k t hij hjk hkt (by omega)
      exact ⟨(hord j i (by omega) (by omega)).mpr a,
             (hord i t (by omega) (by omega)).mpr b,
             (hord t k (by omega) (by omega)).mpr c⟩
    · apply h2 i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 (by omega)
      exact ⟨(hord i₄ i₁ (by omega) (by omega)).mpr a,
             (hord i₁ i₅ (by omega) (by omega)).mpr b,
             (hord i₅ i₂ (by omega) (by omega)).mpr c,
             (hord i₂ i₆ (by omega) (by omega)).mpr d,
             (hord i₆ i₃ (by omega) (by omega)).mpr e⟩
  · rintro ⟨h1,h2⟩
    refine ⟨fun i j k t hij hjk hkt ht ⟨a,b,c⟩=>?_,
            fun i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨a,b,c,d,e⟩=>?_⟩
    · apply h1 i j k t hij hjk hkt (by omega)
      exact ⟨(hord j i (by omega) (by omega)).mp a,
             (hord i t (by omega) (by omega)).mp b,
             (hord t k (by omega) (by omega)).mp c⟩
    · apply h2 i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 (by omega)
      exact ⟨(hord i₄ i₁ (by omega) (by omega)).mp a,
             (hord i₁ i₅ (by omega) (by omega)).mp b,
             (hord i₅ i₂ (by omega) (by omega)).mp c,
             (hord i₂ i₆ (by omega) (by omega)).mp d,
             (hord i₆ i₃ (by omega) (by omega)).mp e⟩
lemma _K {l:List ℕ} {f:ℕ→ℕ}
    (hf:∀ x ∈ l,∀ y ∈ l,f x < f y↔x < y) :
    InD (l.map f)↔InD l:=by
  apply InD.of_order_equiv (length_map ..);intro i j hi hj;rw [length_map] at hi hj
  rw [_a (by simp [hi]),_a (by simp [hj]),
    getElem_map,getElem_map,_a hi,_a hj]
  exact hf _ (getElem_mem hi) _ (getElem_mem hj)
lemma _P {l₁ l₂:List ℕ} (h:l₁.Sublist l₂) :
    ∃ g:ℕ→ℕ,(∀ i j,i < j→j < l₁.length→g i < g j) ∧
      (∀ i,i < l₁.length→g i < l₂.length∧l₂[g i]! =l₁[i]!):=by
  induction h with
  | slnil =>
    exact ⟨fun _=>0,fun _ _ _ h=>by simp at h,fun _ h=>by simp at h⟩
  | @cons l₁ l₂ a _ ih =>
    rcases ih with ⟨g,hmono,hget⟩;refine ⟨fun i=>g i+1,fun i j hij hj=>Nat.succ_lt_succ (hmono i j hij hj),fun i hi=>?_⟩;rcases hget i hi with ⟨hlt,heq⟩;refine ⟨Nat.succ_lt_succ hlt,?_⟩;rw [_a (Nat.succ_lt_succ hlt),List.getElem_cons_succ,← _a hlt,heq]
  | @cons_cons l₁ l₂ a _ ih =>
    rcases ih with ⟨g,hmono,hget⟩;refine ⟨fun i=>match i with | 0=>0 | k+1=>g k+1,?_,?_⟩
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero=>omega
        | succ j'=>exact Nat.zero_lt_succ _
      | succ i' =>
        cases j with
        | zero=>omega
        | succ j' =>
          simp only [length_cons] at hj;exact Nat.succ_lt_succ (hmono i' j' (by omega) (by omega))
    · intro i hi
      cases i with
      | zero=>simp
      | succ i' =>
        simp only [length_cons] at hi;rcases hget i' (by omega) with ⟨hlt,heq⟩;refine ⟨Nat.succ_lt_succ hlt,?_⟩
        rw [_a (Nat.succ_lt_succ hlt),List.getElem_cons_succ,
          _a (Nat.succ_lt_succ (by omega:i' < l₁.length)),
          List.getElem_cons_succ,← _a hlt,← _a (by omega:i' < l₁.length),heq]
lemma InD.sublist {l₁ l₂:List ℕ} (h:l₁.Sublist l₂) (hD:InD l₂):InD l₁:=by
  rcases _P h with ⟨g,hmono,hget⟩
  refine ⟨fun i j k t hij hjk hkt ht ⟨a,b,c⟩=>?_,
          fun i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨a,b,c,d,e⟩=>?_⟩
  · apply hD.1 (g i) (g j) (g k) (g t)
      (hmono i j hij (by omega)) (hmono j k hjk (by omega)) (hmono k t hkt ht) (hget t ht).1
    rw [(hget j (by omega)).2,(hget i (by omega)).2,(hget t ht).2,(hget k (by omega)).2];exact ⟨a,b,c⟩
  · apply hD.2 (g i₁) (g i₂) (g i₃) (g i₄) (g i₅) (g i₆)
      (hmono i₁ i₂ h12 (by omega)) (hmono i₂ i₃ h23 (by omega))
      (hmono i₃ i₄ h34 (by omega)) (hmono i₄ i₅ h45 (by omega))
      (hmono i₅ i₆ h56 hi₆) (hget i₆ hi₆).1
    rw [(hget i₄ (by omega)).2,(hget i₁ (by omega)).2,(hget i₅ (by omega)).2,
      (hget i₂ (by omega)).2,(hget i₆ hi₆).2,(hget i₃ (by omega)).2]
    exact ⟨a,b,c,d,e⟩
lemma InD.filter {l:List ℕ} (p:ℕ→Bool) (hD:InD l):InD (l.filter p) :=
  hD.sublist (List.filter_sublist)
def _H (l:List ℕ) (x:ℕ):ℕ:=(l.filter (· < x)).length
def std (l:List ℕ):List ℕ:=l.map (_H l)
lemma _m {l:List ℕ} (hnd:l.Nodup) (x:ℕ) :
    _H l x=(l.toFinset.filter (· < x)).card:=by
  unfold _H;rw [← List.toFinset_card_of_nodup (hnd.filter _)];congr 1;ext y;simp
lemma _aG {l:List ℕ} (hnd:l.Nodup) {x y:ℕ} (hx:x ∈ l) (_hy:y ∈ l) :
    _H l x < _H l y↔x < y:=by
  rw [_m hnd,_m hnd];constructor
  · intro hlt;by_contra hge;have hle:y ≤ x:=Nat.le_of_not_lt hge;have hsub:l.toFinset.filter (· < y) ⊆ l.toFinset.filter (· < x):=fun z hz=>by
      simp only [Finset.mem_filter] at hz ⊢;exact ⟨hz.1,lt_of_lt_of_le hz.2 hle⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  · intro hxy;refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
    · intro z hz;simp only [Finset.mem_filter] at hz ⊢;exact ⟨hz.1,hz.2.trans hxy⟩
    · intro heq;have hmem:x ∈ l.toFinset.filter (· < y):=by simp [hx,hxy]
      rw [← heq] at hmem;simp at hmem
lemma _cB {l:List ℕ} (hnd:l.Nodup) {x:ℕ} (hx:x ∈ l) :
    _H l x < l.length:=by
  rw [_m hnd,← List.toFinset_card_of_nodup hnd];refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩);intro heq;have:x ∈ l.toFinset.filter (· < x):=by rw [heq];simp [hx]
  simp at this
lemma _aK {l:List ℕ} (hnd:l.Nodup) :
    (std l).Perm (List.range l.length):=by
  rw [_c];refine ⟨length_map ..,?_,?_⟩
  · refine List.Nodup.map_on ?_ hnd;intro x hx y hy heq;rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd ((_aG hnd hx hy).mpr hlt) (by omega)
    · rfl
    · exact absurd ((_aG hnd hy hx).mpr hgt) (by omega)
  · intro y hy;rcases mem_map.mp hy with ⟨x,hx,rfl⟩;exact _cB hnd hx
lemma _a2 {l:List ℕ} (hnd:l.Nodup):InD (std l)↔InD l :=
  _K fun _ hx _ hy=>_aG hnd hx hy
lemma _bs {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n)) :
    std l=l:=by
  have hpr:=(_c l).mp hp;have qa:∀ x ∈ l,_H l x=x:=by
    intro x hx;rw [_m hpr.2.1];have hto:l.toFinset=Finset.range n:=by
      ext y;simp [hp.mem_iff]
    rw [hto];have hxf:(Finset.range n).filter (· < x)=Finset.range x:=by
      ext y;simp only [Finset.mem_filter,Finset.mem_range];have:=hpr.2.2 x hx;omega
    rw [hxf,card_range]
  unfold std
  conv_rhs=>rw [← List.map_id l]
  exact map_congr_left qa
def _cz (S:Finset ℕ) (p:List ℕ):List ℕ :=
  p.map (fun i=>(S.sort (· ≤ ·))[i]!)
lemma _Q (S:Finset ℕ) {i j:ℕ}
    (hi:i < (S.sort (· ≤ ·)).length) (hj:j < (S.sort (· ≤ ·)).length) :
    (S.sort (· ≤ ·))[i]! < (S.sort (· ≤ ·))[j]!↔i < j:=by
  rw [_a hi,_a hj];have hpw:=S.pairwise_sort (· ≤ ·);have hnd:=S.sort_nodup (· ≤ ·);constructor
  · intro hlt;rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · omega
    · have hle:(S.sort (· ≤ ·))[j] ≤ (S.sort (· ≤ ·))[i] :=
        List.pairwise_iff_getElem.mp hpw j i hj hi h
      omega
  · intro hij;have hle:(S.sort (· ≤ ·))[i] ≤ (S.sort (· ≤ ·))[j] :=
      List.pairwise_iff_getElem.mp hpw i j hi hj hij
    have hne:(S.sort (· ≤ ·))[i]≠(S.sort (· ≤ ·))[j]:=by
      intro heq;exact absurd (hnd.getElem_inj_iff.mp heq) (by omega)
    omega
lemma _cS {S:Finset ℕ} {p:List ℕ} (hp:p.Perm (List.range S.card)) :
    (_cz S p).toFinset=S:=by
  have hpr:=(_c p).mp hp;have qa:(S.sort (· ≤ ·)).length=S.card:=S.length_sort (· ≤ ·);ext x;simp only [_cz,mem_toFinset,mem_map];constructor
  · rintro ⟨i,hi,rfl⟩;have hil:i < (S.sort (· ≤ ·)).length:=by rw [qa];exact hpr.2.2 i hi
    rw [_a hil];exact (S.mem_sort (· ≤ ·)).mp (getElem_mem hil)
  · intro hx;have hx':x ∈ S.sort (· ≤ ·):=(S.mem_sort (· ≤ ·)).mpr hx;rcases getElem_of_mem hx' with ⟨i,hi,rfl⟩;refine ⟨i,hp.mem_iff.mpr (List.mem_range.mpr (by omega)),?_⟩;rw [_a hi]
lemma _cI {S:Finset ℕ} {p:List ℕ} (hp:p.Perm (List.range S.card)) :
    (_cz S p).Nodup:=by
  have hpr:=(_c p).mp hp;have qa:(S.sort (· ≤ ·)).length=S.card:=S.length_sort (· ≤ ·);refine List.Nodup.map_on ?_ hpr.2.1;intro i hi j hj heq;have hi':i < (S.sort (· ≤ ·)).length:=by rw [qa];exact hpr.2.2 i hi
  have hj':j < (S.sort (· ≤ ·)).length:=by rw [qa];exact hpr.2.2 j hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd ((_Q S hi' hj').mpr hlt) (by omega)
  · rfl
  · exact absurd ((_Q S hj' hi').mpr hgt) (by omega)
lemma _dL {S:Finset ℕ} {p:List ℕ} (hp:p.Perm (List.range S.card)) :
    std (_cz S p)=p:=by
  have hpr:=(_c p).mp hp;have qa:(S.sort (· ≤ ·)).length=S.card:=S.length_sort (· ≤ ·);have hnd:=_cI hp;have htf:=_cS hp;apply List.ext_getElem
  · simp [std,_cz]
  · intro k hk1 hk2;simp only [std,getElem_map];set i:=p[k];have hi:i < (S.sort (· ≤ ·)).length:=by rw [qa];exact hpr.2.2 i (getElem_mem hk2)
    have hunk:(_cz S p)[k]'(by simp [_cz,hk2])=(S.sort (· ≤ ·))[i]!:=by
      simp [_cz,i]
    rw [hunk,_m hnd,htf];have hbij:(S.filter (· < (S.sort (· ≤ ·))[i]!)).card=i:=by
      have hset:S.filter (· < (S.sort (· ≤ ·))[i]!) =
          (Finset.range i).image (fun j=>(S.sort (· ≤ ·))[j]!):=by
        ext y;simp only [Finset.mem_filter,mem_image,Finset.mem_range];constructor
        · rintro ⟨hyS,hylt⟩;rcases getElem_of_mem ((S.mem_sort (· ≤ ·)).mpr hyS) with ⟨j,hj,rfl⟩;refine ⟨j,?_,_a hj⟩;rw [← _Q S hj hi,_a hj];exact hylt
        · rintro ⟨j,hji,rfl⟩;have hj:j < (S.sort (· ≤ ·)).length:=by omega
          refine ⟨?_,(_Q S hj hi).mpr hji⟩;rw [_a hj];exact (S.mem_sort (· ≤ ·)).mp (getElem_mem hj)
      rw [hset,card_image_of_injOn]
      · exact card_range i
      · intro a ha b hb heq;dsimp only at heq;have ha':a < (S.sort (· ≤ ·)).length:=by have:=Finset.mem_range.mp ha;omega
        have hb':b < (S.sort (· ≤ ·)).length:=by have:=Finset.mem_range.mp hb;omega
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd ((_Q S ha' hb').mpr hlt) (by omega)
        · rfl
        · exact absurd ((_Q S hb' ha').mpr hgt) (by omega)
    exact hbij
lemma unstd_std {l:List ℕ} (hnd:l.Nodup) :
    _cz l.toFinset (std l)=l:=by
  have qa:l.toFinset.card=l.length:=List.toFinset_card_of_nodup hnd;have hp:(std l).Perm (List.range l.toFinset.card):=by rw [qa];exact _aK hnd
  have hslen:(l.toFinset.sort (· ≤ ·)).length=l.length:=by
    rw [Finset.length_sort,qa]
  apply List.ext_getElem
  · simp [_cz,std]
  · intro k hk1 hk2;simp only [_cz,std,getElem_map];set x:=l[k];have hx:x ∈ l:=getElem_mem hk2;have hxs:x ∈ l.toFinset.sort (· ≤ ·):=(l.toFinset.mem_sort (· ≤ ·)).mpr (mem_toFinset.mpr hx);rcases getElem_of_mem hxs with ⟨i,hi,hxi⟩;have hri:_H l x=i:=by
      rw [_m hnd];have hset:l.toFinset.filter (· < x) =
          (Finset.range i).image (fun j=>(l.toFinset.sort (· ≤ ·))[j]!):=by
        ext y;simp only [Finset.mem_filter,mem_image,Finset.mem_range];constructor
        · rintro ⟨hy,hylt⟩;rcases getElem_of_mem ((l.toFinset.mem_sort (· ≤ ·)).mpr hy) with ⟨j,hj,rfl⟩;refine ⟨j,?_,_a hj⟩;rw [← _Q l.toFinset hj hi,_a hj,_a hi,hxi];exact hylt
        · rintro ⟨j,hji,rfl⟩;have hj:j < (l.toFinset.sort (· ≤ ·)).length:=by omega
          refine ⟨?_,?_⟩
          · rw [_a hj];exact (l.toFinset.mem_sort (· ≤ ·)).mp (getElem_mem hj)
          · rw [← hxi,← _a hi];exact (_Q l.toFinset hj hi).mpr hji
      rw [hset,card_image_of_injOn]
      · exact card_range i
      · intro a ha b hb heq;dsimp only at heq;have ha':a < (l.toFinset.sort (· ≤ ·)).length:=by have:=Finset.mem_range.mp ha;omega
        have hb':b < (l.toFinset.sort (· ≤ ·)).length:=by have:=Finset.mem_range.mp hb;omega
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact absurd ((_Q l.toFinset ha' hb').mpr hlt) (by omega)
        · rfl
        · exact absurd ((_Q l.toFinset hb' ha').mpr hgt) (by omega)
    rw [hri,_a hi,hxi]
lemma InD_unstd_iff {S:Finset ℕ} {p:List ℕ} (hp:p.Perm (List.range S.card)) :
    InD (_cz S p)↔InD p:=by
  rw [← _a2 (_cI hp),_dL hp]
end OrderIsoStd
section LowAndGluing
def _ar (l:List ℕ):Prop:=l.Pairwise (· < ·)
instance (l:List ℕ):Decidable (_ar l):=inferInstanceAs (Decidable (l.Pairwise (· < ·)))
lemma _ar.getElem_lt {l:List ℕ} (h:_ar l) {i j:ℕ} (hij:i < j) (hj:j < l.length) :
    l[i] < l[j] :=
  List.pairwise_iff_getElem.mp h i j (by omega) hj hij
lemma _ar.getElem_bang_lt {l:List ℕ} (h:_ar l) {i j:ℕ} (hij:i < j) (hj:j < l.length) :
    l[i]! < l[j]!:=by
  rw [_a (by omega),_a hj];exact h.getElem_lt hij hj
lemma _j {l:List ℕ} :
    _ar l↔∀ i j:ℕ,i < j→j < l.length→l[i]! < l[j]!:=by
  constructor
  · intro h i j hij hj;exact h.getElem_bang_lt hij hj
  · intro h;refine List.pairwise_iff_getElem.mpr fun i j hi hj hij=>?_;have:=h i j hij hj
    rwa [_a hi,_a hj] at this
lemma _ar.eq_range {l:List ℕ} {n:ℕ} (h:_ar l) (hp:l.Perm (List.range n)) :
    l=List.range n:=by
  have hpr:=(_c l).mp hp;have hge:∀ i:ℕ,(hi:i < n)→i ≤ l[i]'(by omega):=by
    intro i
    induction i with
    | zero=>intro _;exact Nat.zero_le _
    | succ k ih =>
      intro hk;have h1:=ih (by omega);have h2:=h.getElem_lt (i:=k) (j:=k+1) (by omega) (by omega);omega
  have hle:∀ d:ℕ,∀ i:ℕ,(hi:i < n)→n - 1 - i=d→l[i]'(by omega) ≤ i:=by
    intro d
    induction d with
    | zero =>
      intro i hi hd;have hlt:=hpr.2.2 (l[i]'(by omega)) (getElem_mem _);omega
    | succ d' ih =>
      intro i hi hd;have hi1:i+1 < n:=by omega
      have h1:=ih (i+1) hi1 (by omega);have h2:=h.getElem_lt (i:=i) (j:=i+1) (by omega) (by omega);omega
  apply List.ext_getElem
  · simp [hpr.1]
  · intro i hi1 hi2;rw [getElem_range];have hi:i < n:=by omega
    have h1:=hge i hi;have h2:=hle (n - 1 - i) i hi rfl;omega
def _bJ (l:List ℕ) (x:ℕ):Prop :=
  ∃ i j:ℕ,i < j∧j < l.length∧l[i]! =x∧l[j]! < x
instance (l:List ℕ) (x:ℕ):Decidable (_bJ l x):=by
  unfold _bJ;have hiff:(∃ i j:ℕ,i < j∧j < l.length∧l[i]! =x∧l[j]! < x) ↔
      (∃ i ∈ Finset.range l.length,∃ j ∈ Finset.range l.length,
        i < j∧l[i]! =x∧l[j]! < x):=by
    constructor
    · rintro ⟨i,j,hij,hj,h1,h2⟩;exact ⟨i,Finset.mem_range.mpr (by omega),j,Finset.mem_range.mpr hj,hij,h1,h2⟩
    · rintro ⟨i,_,j,hj,hij,h1,h2⟩;exact ⟨i,j,hij,Finset.mem_range.mp hj,h1,h2⟩
  exact decidable_of_iff _ hiff.symm
def _r (l:List ℕ):Finset ℕ:=l.toFinset.filter (_bJ l)
def low (l:List ℕ):ℕ :=
  if h:(_r l).Nonempty then (_r l).min' h else l.length
lemma _t {l:List ℕ} {x:ℕ} :
    x ∈ _r l↔_bJ l x:=by
  simp only [_r,Finset.mem_filter,mem_toFinset];refine ⟨fun h=>h.2,fun h=>⟨?_,h⟩⟩;rcases h with ⟨i,j,hij,hj,hix,_⟩;rw [← hix,_a (by omega)];exact getElem_mem (by omega)
lemma _aU {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n)):low l ≤ n:=by
  have hpr:=(_c l).mp hp;unfold low;split_ifs with h
  · have hmem:(_r l).min' h ∈ _r l:=Finset.min'_mem _ h;have hlt:=hpr.2.2 _ (mem_toFinset.mp (Finset.mem_filter.mp hmem).1);omega
  · omega
lemma _dU {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n)) (hn:0 < n):1 ≤ low l:=by
  have hpr:=(_c l).mp hp;unfold low;split_ifs with h
  · have hmem:(_r l).min' h ∈ _r l:=Finset.min'_mem _ h;rcases _t.mp hmem with ⟨_,_,_,_,_,hlt⟩;omega
  · omega
lemma _ai {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n)) :
    _r l=∅↔l=List.range n:=by
  have hpr:=(_c l).mp hp;constructor
  · intro hemp;apply _ar.eq_range _ hp;rw [_j];intro i j hij hj;by_contra hge;have hne:l[i]!≠l[j]!:=by
      rw [_a (by omega),_a hj];intro heq;exact absurd (hpr.2.1.getElem_inj_iff.mp heq) (by omega)
    have hlt:l[j]! < l[i]!:=by omega
    have hmem:l[i]! ∈ _r l:=_t.mpr ⟨i,j,hij,hj,rfl,hlt⟩;rw [hemp] at hmem;simp at hmem
  · rintro rfl;rw [Finset.eq_empty_iff_forall_notMem];intro x hx;rcases _t.mp hx with ⟨i,j,hij,hj,h1,h2⟩;simp only [length_range] at hj;rw [_a (by simp;omega),getElem_range] at h1;rw [_a (by simp;omega),getElem_range] at h2;omega
lemma _az {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n))
    (h:(_r l).Nonempty):low l < n:=by
  have hpr:=(_c l).mp hp;unfold low;rw [dif_pos h];have hmem:=Finset.min'_mem _ h;exact hpr.2.2 _ (mem_toFinset.mp (Finset.mem_filter.mp hmem).1)
lemma _ap {l:List ℕ} {n:ℕ} (hp:l.Perm (List.range n)) :
    low l=n↔l=List.range n:=by
  have hpr:=(_c l).mp hp;constructor
  · intro hlow;by_contra hne;have hne':(_r l).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt (_ai hp).mp hne)
    have:=_az hp hne';omega
  · intro heq;have hemp:_r l=∅:=(_ai hp).mpr heq;unfold low;rw [dif_neg (by simp [hemp]),hpr.1]
lemma _bb {l:List ℕ} {x:ℕ} (hx:x < low l):¬ _bJ l x:=by
  intro hit;have hmem:x ∈ _r l:=_t.mpr hit;have hne:(_r l).Nonempty:=⟨x,hmem⟩;have hmin:(_r l).min' hne ≤ x:=Finset.min'_le _ x hmem;unfold low at hx;rw [dif_pos hne] at hx;omega
lemma _cT {A:List ℕ} {n:ℕ} (hp:A.Perm (List.range n)) :
    low (A++[n])=if A=List.range n then n+1 else low A:=by
  have hpr:=(_c A).mp hp;have hinv:_r (A++[n])=_r A:=by
    ext x;rw [_t,_t];constructor
    · rintro ⟨i,j,hij,hj,hix,hjx⟩;simp only [length_append,length_singleton] at hj;have hiA:i < A.length:=by omega
      rw [_a (by simp;omega),List.getElem_append_left hiA] at hix;rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjA | rfl
      · rw [_a (by simp;omega),List.getElem_append_left hjA] at hjx
        exact ⟨i,j,hij,hjA,by rw [_a hiA];exact hix,
          by rw [_a hjA];exact hjx⟩
      · rw [_a (by simp),List.getElem_append_right (le_refl A.length)] at hjx;simp only [Nat.sub_self,List.getElem_singleton] at hjx;have hxlt:=hpr.2.2 x (by rw [← hix];exact getElem_mem hiA);omega
    · rintro ⟨i,j,hij,hj,hix,hjx⟩;refine ⟨i,j,hij,by simp;omega,?_,?_⟩
      · rw [_a (by simp;omega),List.getElem_append_left (by omega),
          ← _a (by omega)];exact hix
      · rw [_a (by simp;omega),List.getElem_append_left hj,
          ← _a hj];exact hjx
  split_ifs with hA
  · have hp':(A++[n]).Perm (List.range (n+1)):=by
      rw [hA,← List.range_succ]
    rw [_ap hp',hA,List.range_succ]
  · have hne:(_r A).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt (_ai hp).mp hA)
    have hne':(_r (A++[n])).Nonempty:=by rwa [hinv]
    unfold low;rw [dif_pos hne',dif_pos hne];simp [hinv]
lemma _8 {l:List ℕ} {n m:ℕ}
    (hp:l.Perm (List.range n)) (hm:m ≤ low l) :
    l.filter (· < m)=List.range m:=by
  have hpr:=(_c l).mp hp;have hmn:m ≤ n:=hm.trans (_aU hp);have qa:(l.filter (· < m)).Perm (List.range m):=by
    rw [_c];refine ⟨?_,hpr.2.1.filter _,fun x hx=>by simpa using (List.mem_filter.mp hx).2⟩;rw [← List.toFinset_card_of_nodup (hpr.2.1.filter _)];have hset:(l.filter (· < m)).toFinset=Finset.range m:=by
      ext x;simp only [mem_toFinset,List.mem_filter,decide_eq_true_eq,Finset.mem_range];constructor
      · exact fun h=>h.2
      · intro hxm;exact ⟨hp.mem_iff.mpr (List.mem_range.mpr (by omega)),hxm⟩
    rw [hset,card_range]
  apply _ar.eq_range _ qa;rw [_j];intro i j hij hj;rcases _P (List.filter_sublist (p:=fun x=>decide (x < m)) (l:=l)) with
    ⟨g,hmono,hget⟩
  have hgi:=hget i (by omega);have hgj:=hget j hj;have hltm:(l.filter (· < m))[i]! < m:=by
    rw [_a (by omega)];exact of_decide_eq_true (List.mem_filter.mp (getElem_mem (l:=l.filter (· < m)) (n:=i) (by omega))).2
  have hnot:=_bb (l:=l) (by omega:l[g i]! < low l);have hne:l[g i]!≠l[g j]!:=by
    rw [_a hgi.1,_a hgj.1];intro heq;have:=hpr.2.1.getElem_inj_iff.mp heq;have:=hmono i j hij hj;omega
  by_contra hge;apply hnot;exact ⟨g i,g j,hmono i j hij hj,hgj.1,rfl,by omega⟩
def _A (n:ℕ):Finset (List ℕ) :=
  (List.range n).permutations.toFinset.filter InD
lemma _k {n:ℕ} {l:List ℕ} :
    l ∈ _A n↔l.Perm (List.range n)∧InD l:=by
  simp [_A,List.mem_permutations]
noncomputable def _cv (n:ℕ):DList n ≃ _A n where
  toFun:=fun ⟨l,h1,h2⟩=>⟨l,_k.mpr ⟨h1,h2⟩⟩
  invFun:=fun ⟨l,hl⟩=>⟨l,(_k.mp hl).1,(_k.mp hl).2⟩
  left_inv:=fun ⟨_,_,_⟩=>rfl
  right_inv:=fun ⟨_,_⟩=>rfl
lemma _1 (n:ℕ):Nat.card (DList n)=(_A n).card:=by
  rw [Nat.card_congr (_cv n),Nat.card_eq_fintype_card,Fintype.card_coe]
def _aj (l b:ℕ):Finset (List ℕ) :=
  (_A (l+b+1)).filter fun G=>G[l]! =l+b∧_ar (G.take l)
def _bS (l b:ℕ):Finset (List ℕ) :=
  (_aj l b).filter fun G=>0 ∈ G.drop (l+1)
lemma _w {l b:ℕ} {G:List ℕ} :
    G ∈ _aj l b↔G.Perm (List.range (l+b+1))∧InD G∧G[l]! =l+b∧_ar (G.take l):=by
  simp [_aj,_k,and_assoc]
lemma _5 {l b:ℕ} {G:List ℕ} :
    G ∈ _bS l b↔G ∈ _aj l b∧0 ∈ G.drop (l+1):=by
  simp [_bS]
lemma _e {l:List ℕ} {k:ℕ} (hk:k < l.length) :
    l=l.take k++[l[k]!]++l.drop (k+1):=by
  rw [_a hk]
  conv_lhs=>rw [← List.take_append_drop k l,List.drop_eq_getElem_cons hk]
  simp
lemma _cG {A:List ℕ} {n:ℕ} (hA:A ∈ _A n) :
    A++[n] ∈ _A (n+1):=by
  rcases _k.mp hA with ⟨hperm,hD⟩;rw [_k];refine ⟨?_,?_,?_⟩
  · rw [List.range_succ];exact hperm.append_right [n]
  · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;have hpr:=(_c A).mp hperm;simp only [length_append,length_singleton] at ht;have hkt':t < A.length:=by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact hlt
      · rw [_a (by simp),List.getElem_append_right (le_refl A.length)] at h3;simp only [Nat.sub_self,List.getElem_singleton] at h3;rw [_a (by simp;omega),List.getElem_append_left (by omega)] at h3;have hklt:=hpr.2.2 _ (getElem_mem (by omega:k < A.length));omega
    apply hD.1 i j k t hij hjk hkt hkt';have qa:∀ u,u < A.length→(A++[n])[u]! =A[u]!:=fun u hu=>by
      rw [_a (by simp;omega),List.getElem_append_left hu,_a hu]
    rw [qa j (by omega),qa i (by omega)] at h1;rw [qa i (by omega),qa t hkt'] at h2;rw [qa t hkt',qa k (by omega)] at h3;exact ⟨h1,h2,h3⟩
  · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;have hpr:=(_c A).mp hperm;simp only [length_append,length_singleton] at hi₆;have hi6':i₆ < A.length:=by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₆) with hlt | rfl
      · exact hlt
      · rw [_a (by simp),List.getElem_append_right (le_refl A.length)] at h5;simp only [Nat.sub_self,List.getElem_singleton] at h5;rw [_a (by simp;omega),List.getElem_append_left (by omega)] at h5;have h3lt:=hpr.2.2 _ (getElem_mem (by omega:i₃ < A.length));omega
    apply hD.2 i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi6';have qa:∀ u,u < A.length→(A++[n])[u]! =A[u]!:=fun u hu=>by
      rw [_a (by simp;omega),List.getElem_append_left hu,_a hu]
    rw [qa i₄ (by omega),qa i₁ (by omega)] at h1;rw [qa i₁ (by omega),qa i₅ (by omega)] at h2;rw [qa i₅ (by omega),qa i₂ (by omega)] at h3;rw [qa i₂ (by omega),qa i₆ hi6'] at h4;rw [qa i₆ hi6',qa i₃ (by omega)] at h5;exact ⟨h1,h2,h3,h4,h5⟩
def _a4 (a b:ℕ) (A G:List ℕ):List ℕ :=
  let l:=low A
  let P:=G.take l
  let B:=G.drop (l+1)
  A.map (fun x=>if x < l then P[x]! else x+b)++[a+b]++B
lemma _b {l₁ l₂:List ℕ} {i:ℕ} (hi:i < l₁.length) :
    (l₁++l₂)[i]! =l₁[i]!:=by
  rw [_a (by simp;omega),List.getElem_append_left hi,_a hi]
lemma _d {l₁ l₂:List ℕ} {i:ℕ} (hi:l₁.length ≤ i) (hi2:i < (l₁++l₂).length) :
    (l₁++l₂)[i]! =l₂[i - l₁.length]!:=by
  rw [_a hi2,List.getElem_append_right hi,_a (by simp at hi2;omega)]
lemma _R {l₁ l₂:List ℕ} {x:ℕ} :
    (l₁++[x]++l₂)[l₁.length]! =x:=by
  rw [_b (by simp),_d (le_refl _) (by simp)];simp
lemma _l {l:List ℕ} {q:ℕ→Bool} {u:ℕ}
    (hu:u < l.length) (hqu:q l[u]! =true) :
    ((l.take u).filter q).length < (l.filter q).length ∧
      (l.filter q)[((l.take u).filter q).length]! =l[u]!:=by
  have qa:=_e hu;have hfl:l.filter q=(l.take u).filter q++[l[u]!]++(l.drop (u+1)).filter q:=by
    conv_lhs=>rw [qa]
    rw [filter_append,filter_append,List.filter_cons,hqu,List.filter_nil];simp
  refine ⟨by rw [hfl];simp,?_⟩;rw [hfl];exact _R
lemma _u {l:List ℕ} {q:ℕ→Bool} {u v:ℕ}
    (huv:u < v) (hv:v < l.length) (hqu:q l[u]! =true) :
    ((l.take u).filter q).length < ((l.take v).filter q).length:=by
  have htv:l.take v=l.take u++[l[u]!]++(l.drop (u+1)).take (v - (u+1)):=by
    have h1:l.take v=(l.take v).take u++[(l.take v)[u]!]++(l.take v).drop (u+1) :=
      _e (by simp;omega)
    rw [List.take_take,Nat.min_eq_left (by omega)] at h1;have hget:(l.take v)[u]! =l[u]!:=by
      rw [_a (by simp;omega),getElem_take,_a (by omega)]
    rw [hget,List.drop_take] at h1;exact h1
  rw [htv,filter_append,filter_append,List.filter_cons,hqu,List.filter_nil];simp
lemma _7 {α:Type*} (q:α→Bool) (l:List α) :
    l.Perm (l.filter q++l.filter (fun x=>!q x)):=by
  induction l with
  | nil=>simp
  | cons a t ih =>
    cases h:q a <;> simp [h]
    · exact (ih.cons a).trans List.perm_middle.symm
    · exact ih
lemma _cd {a b:ℕ} (hb:1 ≤ b) {A G:List ℕ}
    (hA:A ∈ _A a) (hG:G ∈ _aj (low A) b) :
    let p:=_a4 a b A G
    p ∈ _A (a+b+1) ∧
    low p=low G ∧
    p[a]! =a+b ∧
    std (p.take a)=A ∧
    (p.take a).filter (· < low A+b)++[low A+b]++p.drop (a+1)=G:=by
  rcases _k.mp hA with ⟨hAperm,hAD⟩;rcases _w.mp hG with ⟨hGperm,hGD,hGmax,hPinc⟩;set l:=low A;set P:=G.take l;set B:=G.drop (l+1);set f:ℕ→ℕ:=fun x=>if x < l then P[x]! else x+b;set A_rec:=A.map f;have hApr:=(_c A).mp hAperm;have hGpr:=(_c G).mp hGperm;have hla:l ≤ a:=_aU hAperm;have qt:P.length=l:=by simp [P,hGpr.1];omega
  have qy:B.length=b:=by simp [B,hGpr.1]
  have qh:G=P++[l+b]++B:=by
    have h:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at h;exact h
  have ql:∀ x ∈ P,x < l+b:=by
    intro x hx;have qG:x ∈ G:=List.mem_of_mem_take hx;have hlt:=hGpr.2.2 x qG;have hne:x≠l+b:=by
      intro heq;subst heq;have hnd:=hGpr.2.1;rw [qh] at hnd;have:=nodup_append.mp hnd;have:=nodup_append.mp this.1;exact this.2.2 (l+b) hx (l+b) (List.mem_singleton_self _) rfl
    omega
  have qi:∀ x ∈ B,x < l+b:=by
    intro x hx;have qG:x ∈ G:=List.mem_of_mem_drop hx;have hlt:=hGpr.2.2 x qG;have hne:x≠l+b:=by
      intro heq;subst heq;have hnd:=hGpr.2.1;rw [qh,append_assoc] at hnd;have:=nodup_append.mp hnd;have:=nodup_cons.mp this.2.1;exact this.1 hx
    omega
  have qf:∀ x < a,∀ y < a,f x < f y↔x < y:=by
    intro x hx y hy;dsimp only [f];split_ifs with hxl hyl hyl
    · exact ⟨fun h=>by
        by_contra hge;rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
        · omega
        · have:=hPinc.getElem_bang_lt hlt (by omega:x < P.length);omega,
        fun h=>hPinc.getElem_bang_lt h (by omega:y < P.length)⟩
    · have hPx:P[x]! < l+b:=by
        rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
      exact ⟨fun _=>by omega,fun _=>by omega⟩
    · have hPy:P[y]! < l+b:=by
        rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
      exact ⟨fun h=>by omega,fun h=>by omega⟩
    · exact ⟨fun h=>by omega,fun h=>by omega⟩
  have qe:A_rec.length=a:=by simp [A_rec,hApr.1]
  have qq:A_rec.Nodup:=by
    refine List.Nodup.map_on ?_ hApr.2.1;intro x hx y hy heq;have hx':=hApr.2.2 x hx;have hy':=hApr.2.2 y hy;rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd ((qf x hx' y hy').mpr hlt) (by omega)
    · rfl
    · exact absurd ((qf y hy' x hx').mpr hgt) (by omega)
  have qd:A_rec.filter (· < l+b)=P:=by
    have h1:A_rec.filter (· < l+b)=(A.filter (· < l)).map f:=by
      dsimp only [A_rec];rw [filter_map];congr 1;refine filter_congr fun x hx=>?_;have hx':=hApr.2.2 x hx;simp only [Function.comp_apply,decide_eq_decide];dsimp only [f];split_ifs with hxl
      · have:P[x]! < l+b:=by rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
        exact iff_of_true this hxl
      · exact iff_of_false (by omega) hxl
    rw [h1,_8 hAperm le_rfl];apply List.ext_getElem
    · simp [qt,l]
    · intro k hk1 hk2;simp only [length_map,length_range] at hk1;simp only [getElem_map,getElem_range,f];rw [if_pos (by exact hk1),_a (by omega:k < P.length)]
  set p:=A_rec++[a+b]++B;have qW:_a4 a b A G=p:=rfl;have qv:p.length=a+b+1:=by simp [p,qe,qy];omega
  have qz:p.take a=A_rec:=by
    simp [p,append_assoc,List.take_left' qe]
  have qL:p.drop (a+1)=B:=by
    have qE:(A_rec++[a+b]).length=a+1:=by simp [qe]
    exact List.drop_left' qE
  have qb:p[a]! =a+b:=by
    dsimp only [p];rw [← qe];exact _R
  have qm:p.Perm (List.range (a+b+1)):=by
    rw [_c];have qH:(P++B).Perm (List.range (l+b)):=by
      have hGnd:=hGpr.2.1;rw [qh] at hGnd;rw [_c];refine ⟨by simp [qt,qy],?_,fun x hx=>?_⟩
      · have h1:=nodup_append.mp hGnd;have h2:=nodup_append.mp h1.1;refine nodup_append.mpr ⟨h2.1,h1.2.1,fun x hx y hy=>?_⟩;exact h1.2.2 x (List.mem_append_left _ hx) y hy
      · rcases mem_append.mp hx with hxP | hxB
        · exact ql x hxP
        · exact qi x hxB
    have qK:(A_rec.filter (fun x=>!(decide (x < l+b)))).Perm ((List.range (a - l)).map (·+(l+b))):=by
      rw [List.perm_ext_iff_of_nodup (qq.filter _) ((List.nodup_range).map (fun _ _ h=>by omega))];intro x
      simp only [List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,not_lt,
        mem_map,List.mem_range,A_rec]
      constructor
      · rintro ⟨⟨y,hyA,rfl⟩,hge⟩;have hy':=hApr.2.2 y hyA;dsimp only [f] at hge ⊢;split_ifs at hge ⊢ with hyl
        · have:P[y]! < l+b:=by rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
          omega
        · exact ⟨y - l,by omega,by omega⟩
      · rintro ⟨k,hk,rfl⟩;refine ⟨⟨l+k,hAperm.mem_iff.mpr (List.mem_range.mpr (by omega)),?_⟩,by omega⟩;dsimp only [f];rw [if_neg (by omega)];omega
    have qw:A_rec.Perm (A_rec.filter (· < l+b)++A_rec.filter (fun x=>!(decide (x < l+b)))) :=
      _7 (fun x=>decide (x < l+b)) A_rec
    have qx:A_rec.Perm (P++(List.range (a - l)).map (·+(l+b))):=by
      rw [← qd];exact qw.trans (List.Perm.append_left _ qK)
    have qD:(A_rec++B).Nodup:=by
      set hi:=(List.range (a - l)).map (·+(l+b));have h1a:(A_rec++B).Perm ((P++hi)++B):=qx.append_right B;have h1b:((P++hi)++B).Perm ((P++B)++hi):=by
        rw [append_assoc,append_assoc];exact List.Perm.append_left P List.perm_append_comm
      have h1:(A_rec++B).Perm ((P++B)++hi):=h1a.trans h1b;have h2:((P++B)++hi).Perm (List.range (a+b)):=by
        have qS:List.range (a+b)=List.range (l+b)++hi:=by
          have:a+b=(l+b)+(a - l):=by omega
          rw [this,List.range_add];congr 1;apply map_congr_left;intro k _;omega
        rw [qS];exact qH.append_right _
      exact (h1.trans h2).nodup_iff.mpr List.nodup_range
    refine ⟨qv,?_,?_⟩
    · have qJ:p.Perm ((A_rec++B)++[a+b]):=by
        dsimp only [p];rw [append_assoc,append_assoc];exact List.Perm.append_left A_rec List.perm_append_comm
      rw [qJ.nodup_iff,nodup_append];refine ⟨qD,List.nodup_singleton _,fun x hx y hy=>?_⟩;rw [mem_singleton.mp hy];rcases mem_append.mp hx with hxA | hxB
      · rcases mem_map.mp hxA with ⟨z,hzA,rfl⟩;have hz':=hApr.2.2 z hzA;dsimp only [f];split_ifs with hzl
        · have:P[z]! < l+b:=by rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
          omega
        · omega
      · have:=qi x hxB;omega
    · intro x hx;dsimp only [p] at hx;rcases mem_append.mp hx with hx1 | hxB
      · rcases mem_append.mp hx1 with hxA | hxm
        · rcases mem_map.mp hxA with ⟨z,hzA,rfl⟩;have hz':=hApr.2.2 z hzA;dsimp only [f];split_ifs with hzl
          · have:P[z]! < l+b:=by rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
            omega
          · omega
        · rw [mem_singleton.mp hxm];omega
      · have:=qi x hxB;omega
  have qs:std A_rec=A:=by
    have h1:std A_rec=std A:=by
      unfold std;rw [map_map];refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply];rw [_m qq,_m hApr.2.1];have hset:A_rec.toFinset.filter (· < f x)=(A.toFinset.filter (· < x)).image f:=by
        ext z;simp only [mem_toFinset,Finset.mem_filter,mem_image,A_rec,mem_map];constructor
        · rintro ⟨⟨y,hyA,rfl⟩,hlt⟩;exact ⟨y,⟨hyA,(qf y (hApr.2.2 y hyA) x (hApr.2.2 x hx)).mp hlt⟩,rfl⟩
        · rintro ⟨y,⟨hyA,hlt⟩,rfl⟩;exact ⟨⟨y,hyA,rfl⟩,(qf y (hApr.2.2 y hyA) x (hApr.2.2 x hx)).mpr hlt⟩
      rw [hset,card_image_of_injOn];intro y₁ hy₁ y₂ hy₂ heq;have h1':=hApr.2.2 y₁ (mem_toFinset.mp (Finset.mem_filter.mp hy₁).1);have h2':=hApr.2.2 y₂ (mem_toFinset.mp (Finset.mem_filter.mp hy₂).1);rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · exact absurd ((qf y₁ h1' y₂ h2').mpr hlt) (by omega)
      · rfl
      · exact absurd ((qf y₂ h2' y₁ h1').mpr hgt) (by omega)
    rw [h1,_bs hAperm]
  have qa:∀ i,i < a→p[i]! =A_rec[i]!:=fun i hi=>by
    dsimp only [p]
    rw [_b (by simp [qe];omega),
      _b (by omega)]
  have qc:∀ i,a < i→i < a+b+1→p[i]! =B[i - (a+1)]!:=fun i hai hi=>by
    dsimp only [p];have qE:(A_rec++[a+b]).length=a+1:=by simp [qe]
    rw [_d (by omega) (by simp [qe,qy];omega),qE]
  have qj:∀ i j,i < j→j < a→p[i]! < l+b→p[j]! < l+b→p[i]! < p[j]!:=by
    intro i j hij hj hi_lt hj_lt;rw [qa i (by omega)] at hi_lt ⊢;rw [qa j hj] at hj_lt ⊢;rw [_a (by omega),getElem_map] at hi_lt ⊢;rw [_a (by omega),getElem_map] at hj_lt ⊢;have hAi:A[i]'(by omega) < l:=by
      dsimp only [f] at hi_lt;by_cases h:A[i]'(by omega) < l
      · exact h
      · rw [if_neg h] at hi_lt;omega
    have hAj:A[j]'(by omega) < l:=by
      dsimp only [f] at hj_lt;by_cases h:A[j]'(by omega) < l
      · exact h
      · rw [if_neg h] at hj_lt;omega
    have hltA:A[i]'(by omega) < A[j]'(by omega):=by
      have hnot:=_bb (l:=A) hAi;have hne:A[i]'(by omega)≠A[j]'(by omega):=fun heq =>
        absurd (hApr.2.1.getElem_inj_iff.mp heq) (by omega)
      by_contra hge;apply hnot;exact ⟨i,j,hij,by omega,_a (by omega),by rw [_a (by omega)];omega⟩
    exact (qf _ (hApr.2.2 _ (getElem_mem _)) _ (hApr.2.2 _ (getElem_mem _))).mpr hltA
  have qA:InD A_rec:=by
    rw [← _a2 qq,qs];exact hAD
  have qU:InD (P++[a+b]++B):=by
    have qR:P++[a+b]++B=G.map (fun x=>if x=l+b then a+b else x):=by
      rw [qh];simp only [List.map_append,List.map_singleton,↓reduceIte];congr 1
      · congr 1
        conv_lhs=>rw [← List.map_id P]
        exact (map_congr_left fun x hx=>by simp [ne_of_lt (ql x hx)]).symm
      · conv_lhs=>rw [← List.map_id B]
        exact (map_congr_left fun x hx=>by simp [ne_of_lt (qi x hx)]).symm
    rw [qR,_K]
    · exact hGD
    · intro x hx y hy;have hxlt:=hGpr.2.2 x hx;have hylt:=hGpr.2.2 y hy;split_ifs with h1' h2' h2' <;> omega
  set q:=fun x:ℕ=>decide (x < l+b∨x=a+b);have qF:p.filter q=P++[a+b]++B:=by
    dsimp only [p,q];rw [filter_append,filter_append];congr 1;congr 1
    · rw [← qd];refine filter_congr fun x hx=>?_;simp only [decide_eq_decide];have hxlt:x < a+b:=by
        rcases mem_map.mp hx with ⟨z,hzA,rfl⟩;have hz':=hApr.2.2 z hzA;dsimp only [f];split_ifs with hzl
        · have:P[z]! < l+b:=by rw [_a (by omega)];exact ql _ (getElem_mem (by omega))
          omega
        · omega
      omega
    · simp
    · exact filter_eq_self.mpr fun x hx=>decide_eq_true (Or.inl (qi x hx))
  have qI:InD (p.filter q):=by rw [qF];exact qU
  have hp_D:InD p:=by
    refine ⟨?_,?_⟩
    · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qv] at ht;rcases lt_or_ge t a with hta | hta
      · apply qA.1 i j k t hij hjk hkt (by omega);rw [qa j (by omega),qa i (by omega)] at h1;rw [qa i (by omega),qa t hta] at h2;rw [qa t hta,qa k (by omega)] at h3;exact ⟨h1,h2,h3⟩
      · rcases eq_or_lt_of_le hta with rfl | hat
        · rw [qb] at h3;have hklt:p[k]! < a+b:=by
            have qo:k < p.length:=by omega
            have hmem:p[k]! ∈ List.range (a+b+1) :=
              qm.mem_iff.mp (by rw [_a qo];exact getElem_mem qo)
            have hne:p[k]!≠a+b:=by
              intro heq;have h1':p[k]'qo=p[a]'(by omega):=by
                rw [← _a qo,← _a (by omega),heq,qb]
              exact absurd (((_c p).mp qm).2.1.getElem_inj_iff.mp h1') (by omega)
            have:=List.mem_range.mp hmem;omega
          omega
        · have hvt:p[t]! < l+b:=by
            rw [qc t hat ht,_a (by omega)];exact qi _ (getElem_mem (by omega))
          have hvi:p[i]! < l+b:=by omega
          have hvj:p[j]! < l+b:=by omega
          rcases lt_or_ge k a with hka | hka
          · have:=qj i j hij (by omega) hvi hvj;omega
          · have qV:p[k]! < l+b∨p[k]! =a+b:=by
              rcases eq_or_lt_of_le hka with rfl | hak
              · right;exact qb
              · left;rw [qc k hak (by omega),_a (by omega)];exact qi _ (getElem_mem (by omega))
            have hqi:q (p[i]!)=true:=decide_eq_true (Or.inl hvi);have hqj:q (p[j]!)=true:=decide_eq_true (Or.inl hvj);have hqk:q (p[k]!)=true:=decide_eq_true qV;have hqt:q (p[t]!)=true:=decide_eq_true (Or.inl hvt);have hii:=_l (by omega:i < p.length) hqi;have hjj:=_l (by omega:j < p.length) hqj;have hkk:=_l (by omega:k < p.length) hqk;have htt:=_l (by omega:t < p.length) hqt;apply qI.1 _ _ _ _
              (_u hij (by omega) hqi)
              (_u hjk (by omega) hqj)
              (_u hkt (by omega) hqk) htt.1
            rw [hjj.2,hii.2,htt.2,hkk.2];exact ⟨h1,h2,h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qv] at hi₆;rcases lt_or_ge i₆ a with hi6a | hi6a
      · apply qA.2 i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 (by omega);rw [qa i₄ (by omega),qa i₁ (by omega)] at h1;rw [qa i₁ (by omega),qa i₅ (by omega)] at h2;rw [qa i₅ (by omega),qa i₂ (by omega)] at h3;rw [qa i₂ (by omega),qa i₆ hi6a] at h4;rw [qa i₆ hi6a,qa i₃ (by omega)] at h5;exact ⟨h1,h2,h3,h4,h5⟩
      · rcases eq_or_lt_of_le hi6a with rfl | hai6
        · rw [qb] at h5;have h3lt:p[i₃]! < a+b:=by
            have qn:i₃ < p.length:=by omega
            have hmem:p[i₃]! ∈ List.range (a+b+1) :=
              qm.mem_iff.mp (by rw [_a qn];exact getElem_mem qn)
            have hne:p[i₃]!≠a+b:=by
              intro heq;have h1':p[i₃]'qn=p[a]'(by omega):=by
                rw [← _a qn,← _a (by omega),heq,qb]
              exact absurd (((_c p).mp qm).2.1.getElem_inj_iff.mp h1') (by omega)
            have:=List.mem_range.mp hmem;omega
          omega
        · have hv6:p[i₆]! < l+b:=by
            rw [qc i₆ hai6 hi₆,_a (by omega)];exact qi _ (getElem_mem (by omega))
          have hv1:p[i₁]! < l+b:=by omega
          have hv2:p[i₂]! < l+b:=by omega
          have hv4:p[i₄]! < l+b:=by omega
          have hv5:p[i₅]! < l+b:=by omega
          have qQ:i₃ < a→a < i₄:=by
            intro hi3a;by_contra hle;rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hi4a | rfl
            · have:=qj i₁ i₄ (by omega) hi4a hv1 hv4;omega
            · rw [qb] at hv4;omega
          set i₃':=if i₃ < a∧l+b ≤ p[i₃]! then a else i₃;have h23':i₂ < i₃':=by
            dsimp only [i₃'];split_ifs with h
            · have:=h.1;omega
            · exact h23
          have h34':i₃' < i₄:=by
            dsimp only [i₃'];split_ifs with h
            · exact qQ h.1
            · exact h34
          have h5':p[i₆]! < p[i₃']!:=by
            dsimp only [i₃'];split_ifs with h
            · rw [qb];omega
            · exact h5
          have qO:p[i₃']! < l+b∨p[i₃']! =a+b:=by
            dsimp only [i₃'];split_ifs with h
            · right;exact qb
            · rcases lt_or_ge i₃ a with hi3a | hi3a
              · left;by_contra hge;exact h ⟨hi3a,Nat.le_of_not_lt hge⟩
              · rcases eq_or_lt_of_le hi3a with rfl | hai3
                · right;exact qb
                · left;rw [qc i₃ hai3 (by omega),_a (by omega)];exact qi _ (getElem_mem (by omega))
          have hq1:q (p[i₁]!)=true:=decide_eq_true (Or.inl hv1);have hq2:q (p[i₂]!)=true:=decide_eq_true (Or.inl hv2);have hq3:q (p[i₃']!)=true:=decide_eq_true qO;have hq4:q (p[i₄]!)=true:=decide_eq_true (Or.inl hv4);have hq5:q (p[i₅]!)=true:=decide_eq_true (Or.inl hv5);have hq6:q (p[i₆]!)=true:=decide_eq_true (Or.inl hv6);have hj₁:=_l (by omega:i₁ < p.length) hq1;have hj₂:=_l (by omega:i₂ < p.length) hq2;have hj₃:=_l (by omega:i₃' < p.length) hq3;have hj₄:=_l (by omega:i₄ < p.length) hq4;have hj₅:=_l (by omega:i₅ < p.length) hq5;have hj₆:=_l (by omega:i₆ < p.length) hq6;apply qI.2 _ _ _ _ _ _
            (_u h12 (by omega) hq1)
            (_u h23' (by omega) hq2)
            (_u h34' (by omega) hq3)
            (_u h45 (by omega) hq4)
            (_u h56 (by omega) hq5) hj₆.1
          rw [hj₄.2,hj₁.2,hj₅.2,hj₂.2,hj₆.2,hj₃.2];exact ⟨h1,h2,h3,h4,h5'⟩
  have qp:∀ i,i < l→G[i]! =P[i]!:=fun i hi=>by
    rw [qh,_b (by simp [qt];omega),_b (by omega)]
  have qg:∀ i,l < i→i < l+b+1→G[i]! =B[i - (l+1)]!:=fun i hli hi=>by
    rw [qh,_d (by simp [qt];omega) (by simp [qt,qy];omega)];simp [qt]
  have qP:low p=low G:=by
    have hBne:0 < B.length:=by omega
    have qk:l+b ∈ _r G:=by
      rw [_t];refine ⟨l,l+1,by omega,by omega,hGmax,?_⟩;rw [qg (l+1) (by omega) (by omega),Nat.sub_self,_a hBne];exact qi _ (getElem_mem (n:=0) hBne)
    have hGne:(_r G).Nonempty:=⟨l+b,qk⟩;have qC:low G ≤ l+b:=by
      unfold low;rw [dif_pos hGne];exact Finset.min'_le _ _ qk
    have qr:a+b ∈ _r p:=by
      rw [_t];refine ⟨a,a+1,by omega,by omega,qb,?_⟩;rw [qc (a+1) (by omega) (by omega),Nat.sub_self,_a hBne];have:=qi _ (getElem_mem (n:=0) hBne);omega
    have hpne:(_r p).Nonempty:=⟨a+b,qr⟩;have qB:∀ x < l+b,x ∈ _r p↔x ∈ _r G:=by
      intro x hx;rw [_t,_t];constructor
      · rintro ⟨i,j,hij,hj,hix,hjx⟩;rw [qv] at hj;have qM:i≠a:=by intro rfl;rw [qb] at hix;omega
        have hj_ne_a:j≠a:=by intro rfl;rw [qb] at hjx;omega
        rcases lt_or_gt_of_ne qM with hia | hai
        · have hja:a < j:=by
            by_contra hle;have hjlt:j < a:=by omega
            have:=qj i j hij hjlt (by omega) (by omega);omega
          have hxP:x ∈ P:=by
            rw [← qd,List.mem_filter];refine ⟨?_,decide_eq_true hx⟩;rw [qa i hia,_a (by omega)] at hix;rw [← hix];exact getElem_mem (by omega)
          rcases getElem_of_mem hxP with ⟨i',hi',hi'x⟩;refine ⟨i',l+1+(j - (a+1)),by omega,by omega,?_,?_⟩
          · rw [qp i' (by omega),_a hi',hi'x]
          · rw [qg (l+1+(j - (a+1))) (by omega) (by omega)];have hsub:l+1+(j - (a+1)) - (l+1)=j - (a+1):=by omega
            rw [hsub,← qc j hja hj];exact hjx
        · refine ⟨l+1+(i - (a+1)),l+1+(j - (a+1)),by omega,by omega,?_,?_⟩
          · rw [qg (l+1+(i - (a+1))) (by omega) (by omega)];have hsub:l+1+(i - (a+1)) - (l+1)=i - (a+1):=by omega
            rw [hsub,← qc i hai (by omega)];exact hix
          · rw [qg (l+1+(j - (a+1))) (by omega) (by omega)];have hsub:l+1+(j - (a+1)) - (l+1)=j - (a+1):=by omega
            rw [hsub,← qc j (by omega) hj];exact hjx
      · rintro ⟨i,j,hij,hj,hix,hjx⟩;rw [hGpr.1] at hj;have qN:i≠l:=by intro rfl;rw [hGmax] at hix;omega
        have hj_ne_l:j≠l:=by intro rfl;rw [hGmax] at hjx;omega
        rcases lt_or_gt_of_ne qN with hil | hli
        · have hjl:l < j:=by
            by_contra hle;have hjlt:j < l:=by omega
            have hPi:=qp i hil;have hPj:=qp j hjlt;have:=hPinc.getElem_bang_lt hij (by omega:j < P.length);omega
          have qT:x ∈ A_rec:=by
            have hxP:x ∈ P:=by
              rw [← hix,qp i hil,_a (by omega)];exact getElem_mem (by omega)
            rw [← qd] at hxP;exact (List.mem_filter.mp hxP).1
          rcases getElem_of_mem qT with ⟨i',hi',hi'x⟩;refine ⟨i',a+1+(j - (l+1)),by omega,by omega,?_,?_⟩
          · rw [qa i' (by omega),_a hi',hi'x]
          · rw [qc (a+1+(j - (l+1))) (by omega) (by omega)];have hsub:a+1+(j - (l+1)) - (a+1)=j - (l+1):=by omega
            rw [hsub,← qg j hjl hj];exact hjx
        · refine ⟨a+1+(i - (l+1)),a+1+(j - (l+1)),by omega,by omega,?_,?_⟩
          · rw [qc (a+1+(i - (l+1))) (by omega) (by omega)];have hsub:a+1+(i - (l+1)) - (a+1)=i - (l+1):=by omega
            rw [hsub,← qg i hli (by omega)];exact hix
          · rw [qc (a+1+(j - (l+1))) (by omega) (by omega)];have hsub:a+1+(j - (l+1)) - (a+1)=j - (l+1):=by omega
            rw [hsub,← qg j (by omega) hj];exact hjx
    have qu:l+b ∈ _r p:=by
      rcases eq_or_lt_of_le hla with rfl | hlt
      · exact qr
      · have hmem:l+b ∈ A_rec:=by
          refine mem_map.mpr ⟨l,hAperm.mem_iff.mpr (List.mem_range.mpr hlt),?_⟩;dsimp only [f];rw [if_neg (by omega)]
        rcases getElem_of_mem hmem with ⟨i',hi',hi'val⟩;rw [_t];refine ⟨i',a+1,by omega,by omega,?_,?_⟩
        · rw [qa i' (by omega),_a hi',hi'val]
        · rw [qc (a+1) (by omega) (by omega),Nat.sub_self,_a hBne];exact qi _ (getElem_mem (n:=0) hBne)
    unfold low;rw [dif_pos hpne,dif_pos hGne];apply le_antisymm
    · rcases lt_or_eq_of_le qC with hlt | heq
      · unfold low at hlt;rw [dif_pos hGne] at hlt;exact Finset.min'_le _ _ ((qB _ hlt).mpr (Finset.min'_mem _ hGne))
      · unfold low at heq;rw [dif_pos hGne] at heq;rw [heq];exact Finset.min'_le _ _ qu
    · have qX:(_r p).min' hpne ≤ l+b:=Finset.min'_le _ _ qu;rcases lt_or_eq_of_le qX with hlt | heq
      · exact Finset.min'_le _ _ ((qB _ hlt).mp (Finset.min'_mem _ hpne))
      · rw [heq];exact Finset.min'_le _ _ qk
  dsimp only;rw [qW];refine ⟨_k.mpr ⟨qm,hp_D⟩,qP,qb,?_,?_⟩
  · rw [qz];exact qs
  · rw [qz,qL,qd,← qh]
lemma _bj {n a:ℕ} (ha:a < n) {p:List ℕ}
    (hp:p ∈ _A (n+1)) (hpmax:p[a]! =n) :
    let b:=n - a
    let A:=std (p.take a)
    let l:=low A
    let G:=(p.take a).filter (· < l+b)++[l+b]++p.drop (a+1)
    A ∈ _A a∧G ∈ _aj l b∧_a4 a b A G=p:=by
  rcases _k.mp hp with ⟨hpperm,hpD⟩;have hpr:=(_c p).mp hpperm;set b:=n - a;have hab:a+b=n:=by omega
  set A_raw:=p.take a;set B:=p.drop (a+1);have qf:p=A_raw++[n]++B:=by
    have h:=_e (l:=p) (k:=a) (by omega);rw [hpmax] at h;exact h
  have qk:A_raw.length=a:=by simp [A_raw,hpr.1];omega
  have qi:B.length=b:=by simp [B,hpr.1];omega
  have hAnd:A_raw.Nodup:=hpr.2.1.sublist (List.take_sublist a p);have hBnd:B.Nodup:=hpr.2.1.sublist (List.drop_sublist (a+1) p);have qB:InD A_raw:=hpD.sublist (List.take_sublist a p);set A:=std A_raw;have qg:A.Perm (List.range a):=by
    simpa [qk] using _aK hAnd
  have hAD:InD A:=(_a2 hAnd).mpr qB;have qM:A ∈ _A a:=_k.mpr ⟨qg,hAD⟩;set l:=low A;have hla:l ≤ a:=_aU qg;have qb:(A_raw++B).Perm (List.range n):=by
    have h1:p.Perm ((A_raw++B)++[n]):=by
      conv_lhs=>rw [qf]
      rw [append_assoc,append_assoc];exact List.Perm.append_left A_raw List.perm_append_comm
    have h2:((A_raw++B)++[n]).Perm (List.range n++[n]):=by
      rw [← List.range_succ];exact h1.symm.trans hpperm
    exact (List.perm_append_right_iff [n]).mp h2
  have qa:∀ x ∈ A_raw,x ∉ B:=by
    have hnd:=qb.nodup_iff.mpr List.nodup_range;intro x hxA hxB;exact (nodup_append.mp hnd).2.2 x hxA x hxB rfl
  have qe:∀ x ∈ A_raw,x < n:=fun x hx =>
    List.mem_range.mp (qb.mem_iff.mp (List.mem_append_left B hx))
  have qm:∀ x ∈ B,x < n:=fun x hx =>
    List.mem_range.mp (qb.mem_iff.mp (List.mem_append_right A_raw hx))
  have qt:∀ i,i < a→p[i]! =A_raw[i]!:=fun i hi=>by
    rw [qf,_b (by simp [qk];omega),
      _b (by omega)]
  have qF:∀ i,a < i→i < n+1→p[i]! =B[i - (a+1)]!:=fun i hai hi=>by
    rw [qf,_d (by simp [qk];omega) (by simp [qk,qi];omega)];simp [qk]
  have qd:∀ y ∈ B,y < l+b:=by
    rcases eq_or_lt_of_le hla with hle | hlt
    · intro y hy;have:=qm y hy;omega
    · have hne:(_r A).Nonempty:=by
        by_contra hemp;have heq:l=a:=by unfold l low;rw [dif_neg hemp,(_c A).mp qg |>.1]
        omega
      have qP:l ∈ _r A:=by unfold l low;rw [dif_pos hne];exact Finset.min'_mem _ hne
      rcases _t.mp qP with ⟨i,j,hij,hj,hAi,hAj⟩;have hjA:j < a:=by rw [((_c A).mp qg).1] at hj;exact hj
      have hiA:i < a:=by omega
      have hAi':_H A_raw (A_raw[i]!)=l:=by
        rw [← hAi,_a (l:=A) (by simp [A,std,qk];omega),_a (by omega)];simp [A,std]
      have hAj':_H A_raw (A_raw[j]!) < l:=by
        have h1:A[j]! =_H A_raw (A_raw[j]!):=by
          rw [_a (by simp [A,std,qk];omega),_a (by omega)];simp [A,std]
        omega
      set m_raw:=A_raw[i]!;have qr:m_raw ∈ A_raw:=by
        dsimp only [m_raw];rw [_a (by omega)];exact getElem_mem (by omega)
      have qy:A_raw[j]! ∈ A_raw:=by rw [_a (by omega)];exact getElem_mem (by omega)
      have qv:A_raw[j]! < m_raw :=
        (_aG hAnd qy qr).mp (by omega)
      have qs:∀ y ∈ B,y < m_raw:=by
        intro y hy;by_contra hge;have hne_ym:y≠m_raw:=fun heq=>qa m_raw qr (heq ▸ hy);have qE:m_raw < y:=by omega
        rcases getElem_of_mem hy with ⟨t,ht,hty⟩;apply hpD.1 i j a (a+1+t) hij (by omega) (by omega) (by omega);rw [qt j hjA,qt i hiA,hpmax,qF (a+1+t) (by omega) (by omega)];have hsub:a+1+t - (a+1)=t:=by omega
        rw [hsub,_a ht,hty];exact ⟨qv,qE,qm y hy⟩
      have qW:m_raw=l+b:=by
        have hm_lt_n:m_raw < n:=qe m_raw qr;have qj:(Finset.range n).filter (· < m_raw) =
            (A_raw.toFinset.filter (· < m_raw)) ∪ (B.toFinset.filter (· < m_raw)):=by
          ext x;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_union,mem_toFinset];have qw:x < n↔x ∈ A_raw∨x ∈ B:=by
            rw [← List.mem_range,← qb.mem_iff,mem_append]
          tauto
        have ql:Disjoint (A_raw.toFinset.filter (· < m_raw)) (B.toFinset.filter (· < m_raw)):=by
          rw [Finset.disjoint_left];intro x hxA hxB;exact qa x (mem_toFinset.mp (Finset.mem_filter.mp hxA).1)
            (mem_toFinset.mp (Finset.mem_filter.mp hxB).1)
        have qh:((Finset.range n).filter (· < m_raw)).card=m_raw:=by
          have:(Finset.range n).filter (· < m_raw)=Finset.range m_raw:=by
            ext x;simp only [Finset.mem_filter,Finset.mem_range];omega
          rw [this,card_range]
        have qz:(A_raw.toFinset.filter (· < m_raw)).card=l:=by
          rw [← _m hAnd,hAi']
        have qJ:(B.toFinset.filter (· < m_raw)).card=b:=by
          have:B.toFinset.filter (· < m_raw)=B.toFinset :=
            Finset.filter_true_of_mem fun y hy=>qs y (mem_toFinset.mp hy)
          rw [this,List.toFinset_card_of_nodup hBnd,qi]
        have:=congrArg Finset.card qj;rw [qh,Finset.card_union_of_disjoint ql,qz,qJ] at this;exact this
      intro y hy;rw [← qW];exact qs y hy
  have qc:∀ x ∈ A_raw,_H A_raw x < l↔x < l+b:=by
    intro x hx;have qG:x < n:=qe x hx;have qV:x=_H A_raw x+(B.toFinset.filter (· < x)).card:=by
      have qj:(Finset.range n).filter (· < x) =
          (A_raw.toFinset.filter (· < x)) ∪ (B.toFinset.filter (· < x)):=by
        ext z;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_union,mem_toFinset];have qw:z < n↔z ∈ A_raw∨z ∈ B:=by
          rw [← List.mem_range,← qb.mem_iff,mem_append]
        tauto
      have ql:Disjoint (A_raw.toFinset.filter (· < x)) (B.toFinset.filter (· < x)):=by
        rw [Finset.disjoint_left];intro z hzA hzB;exact qa z (mem_toFinset.mp (Finset.mem_filter.mp hzA).1)
          (mem_toFinset.mp (Finset.mem_filter.mp hzB).1)
      have qh:((Finset.range n).filter (· < x)).card=x:=by
        have:(Finset.range n).filter (· < x)=Finset.range x:=by
          ext z;simp only [Finset.mem_filter,Finset.mem_range];omega
        rw [this,card_range]
      have:=congrArg Finset.card qj;rw [qh,Finset.card_union_of_disjoint ql,← _m hAnd] at this;exact this
    have qS:(B.toFinset.filter (· < x)).card ≤ b:=by
      calc (B.toFinset.filter (· < x)).card ≤ B.toFinset.card:=Finset.card_filter_le _ _
        _=b:=by rw [List.toFinset_card_of_nodup hBnd,qi]
    constructor
    · intro hr;omega
    · intro hxlt;by_contra hge;have qq:(A_raw.toFinset.filter (fun z=>_H A_raw z < l)).card=l:=by
        have hbij:A_raw.toFinset.filter (fun z=>_H A_raw z < l) =
            (A_raw.filter (fun z=>decide (_H A_raw z < l))).toFinset:=by
          ext z;simp
        rw [hbij,List.toFinset_card_of_nodup (hAnd.filter _)];have hmap:(A_raw.filter (fun z=>decide (_H A_raw z < l))).map (_H A_raw) =
            A.filter (· < l):=by
          dsimp only [A,std];rw [filter_map];rfl
        have:=congrArg List.length hmap;rw [length_map,_8 qg le_rfl,length_range] at this;exact this
      have hsub:(A_raw.toFinset.filter (fun z=>_H A_raw z < l)) ∪ B.toFinset ⊆
          Finset.range (l+b):=by
        intro z hz;rw [Finset.mem_range];rcases Finset.mem_union.mp hz with hzA | hzB
        · rcases Finset.mem_filter.mp hzA with ⟨hz1,hz2⟩;have hz_lt:=qe z (mem_toFinset.mp hz1);have qj:(Finset.range n).filter (· < z) =
              (A_raw.toFinset.filter (· < z)) ∪ (B.toFinset.filter (· < z)):=by
            ext w;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_union,mem_toFinset];have:w < n↔w ∈ A_raw∨w ∈ B:=by rw [← List.mem_range,← qb.mem_iff,mem_append]
            tauto
          have ql:Disjoint (A_raw.toFinset.filter (· < z)) (B.toFinset.filter (· < z)):=by
            rw [Finset.disjoint_left];intro w hw1 hw2;exact qa w (mem_toFinset.mp (Finset.mem_filter.mp hw1).1)
              (mem_toFinset.mp (Finset.mem_filter.mp hw2).1)
          have hcl:((Finset.range n).filter (· < z)).card=z:=by
            have:(Finset.range n).filter (· < z)=Finset.range z:=by
              ext w;simp only [Finset.mem_filter,Finset.mem_range];omega
            rw [this,card_range]
          have hcb:(B.toFinset.filter (· < z)).card ≤ b:=by
            calc (B.toFinset.filter (· < z)).card ≤ B.toFinset.card:=Finset.card_filter_le _ _
              _=b:=by rw [List.toFinset_card_of_nodup hBnd,qi]
          have hcz:=congrArg Finset.card qj;rw [hcl,Finset.card_union_of_disjoint ql,← _m hAnd] at hcz;omega
        · exact qd z (mem_toFinset.mp hzB)
      have qR:Disjoint (A_raw.toFinset.filter (fun z=>_H A_raw z < l)) B.toFinset:=by
        rw [Finset.disjoint_left];intro z hz1 hz2;exact qa z (mem_toFinset.mp (Finset.mem_filter.mp hz1).1) (mem_toFinset.mp hz2)
      have qA:(A_raw.toFinset.filter (fun z=>_H A_raw z < l)) ∪ B.toFinset =
          Finset.range (l+b):=by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_union_of_disjoint qR,qq,List.toFinset_card_of_nodup hBnd,
          qi,card_range]
      have q1:x ∈ (A_raw.toFinset.filter (fun z=>_H A_raw z < l)) ∪ B.toFinset:=by
        rw [qA,Finset.mem_range];exact hxlt
      rcases Finset.mem_union.mp q1 with hx1 | hx2
      · exact hge (Finset.mem_filter.mp hx1).2
      · exact qa x hx (mem_toFinset.mp hx2)
  have qu:∀ x ∈ A_raw,l ≤ _H A_raw x→x=_H A_raw x+b:=by
    intro x hx hge;have qx:l+b ≤ x:=by
      by_contra hlt;exact absurd ((qc x hx).mpr (by omega)) (by omega)
    have qG:x < n:=qe x hx;have qj:(Finset.range n).filter (· < x) =
        (A_raw.toFinset.filter (· < x)) ∪ (B.toFinset.filter (· < x)):=by
      ext z;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_union,mem_toFinset];have:z < n↔z ∈ A_raw∨z ∈ B:=by rw [← List.mem_range,← qb.mem_iff,mem_append]
      tauto
    have ql:Disjoint (A_raw.toFinset.filter (· < x)) (B.toFinset.filter (· < x)):=by
      rw [Finset.disjoint_left];intro z hz1 hz2;exact qa z (mem_toFinset.mp (Finset.mem_filter.mp hz1).1)
        (mem_toFinset.mp (Finset.mem_filter.mp hz2).1)
    have hcl:((Finset.range n).filter (· < x)).card=x:=by
      have:(Finset.range n).filter (· < x)=Finset.range x:=by
        ext z;simp only [Finset.mem_filter,Finset.mem_range];omega
      rw [this,card_range]
    have qN:B.toFinset.filter (· < x)=B.toFinset :=
      Finset.filter_true_of_mem fun y hy=>lt_of_lt_of_le (qd y (mem_toFinset.mp hy)) qx
    have:=congrArg Finset.card qj
    rw [hcl,Finset.card_union_of_disjoint ql,← _m hAnd,
      qN,List.toFinset_card_of_nodup hBnd,qi] at this
    exact this
  set P:=A_raw.filter (· < l+b);set G:=P++[l+b]++B;have qn:P.map (_H A_raw)=List.range l:=by
    have h1:P=A_raw.filter (fun z=>decide (_H A_raw z < l)) :=
      filter_congr fun z hz=>by simp [qc z hz]
    rw [h1];have h2:(A_raw.filter (fun z=>decide (_H A_raw z < l))).map (_H A_raw)=A.filter (· < l):=by
      dsimp only [A,std];rw [filter_map];rfl
    rw [h2,_8 qg le_rfl]
  have qp:P.length=l:=by
    have:=congrArg List.length qn;simpa using this
  have qT:_ar P:=by
    rw [_j];intro i j hij hj;have qH:P[i]! ∈ A_raw:=by
      rw [_a (by omega)];exact (List.mem_filter.mp (getElem_mem (l:=P) (n:=i) (by omega))).1
    have qK:P[j]! ∈ A_raw:=by
      rw [_a hj];exact (List.mem_filter.mp (getElem_mem (l:=P) (n:=j) hj)).1
    have hri:_H A_raw (P[i]!)=i:=by
      have:=congrArg (·[i]!) qn
      rw [_a (by simp;omega),getElem_map,_a (by simp;omega),
        getElem_range] at this
      rwa [← _a (by omega:i < P.length)] at this
    have hrj:_H A_raw (P[j]!)=j:=by
      have:=congrArg (·[j]!) qn
      rw [_a (by simp;omega),getElem_map,_a (by simp;omega),
        getElem_range] at this
      rwa [← _a hj] at this
    exact (_aG hAnd qH qK).mp (by omega)
  have qO:G ∈ _aj l b:=by
    rw [_w];have qo:G.take l=P:=by
      dsimp only [G];rw [append_assoc,List.take_left' qp]
    have qL:G[l]! =l+b:=by
      dsimp only [G];rw [← qp];exact _R
    have qI:G.Perm (List.range (l+b+1)):=by
      rw [_c];refine ⟨by simp [G,qp,qi];omega,?_,?_⟩
      · have qQ:(P++B).Nodup:=by
          refine nodup_append.mpr ⟨hAnd.filter _,hBnd,fun x hxP y hyB heq=>?_⟩;subst heq;exact qa x (List.mem_filter.mp hxP).1 hyB
        have qD:G.Perm ((P++B)++[l+b]):=by
          dsimp only [G];rw [append_assoc,append_assoc];exact List.Perm.append_left P List.perm_append_comm
        rw [qD.nodup_iff,nodup_append];refine ⟨qQ,List.nodup_singleton _,fun x hx y hy=>?_⟩;rw [mem_singleton.mp hy];rcases mem_append.mp hx with hxP | hxB
        · have:=of_decide_eq_true (List.mem_filter.mp hxP).2;omega
        · have:=qd x hxB;omega
      · intro x hx;dsimp only [G] at hx;rcases mem_append.mp hx with hx1 | hxB
        · rcases mem_append.mp hx1 with hxP | hxm
          · have:=of_decide_eq_true (List.mem_filter.mp hxP).2;omega
          · rw [mem_singleton.mp hxm];omega
        · have:=qd x hxB;omega
    have hG_D:InD G:=by
      set q:=fun x:ℕ=>decide (x < l+b∨x=n);have qY:p.filter q=P++[n]++B:=by
        conv_lhs=>rw [qf]
        rw [filter_append,filter_append];congr 1;congr 1
        · refine filter_congr fun x hx=>?_;have:=qe x hx;simp only [q,decide_eq_decide];omega
        · simp [q]
        · exact filter_eq_self.mpr fun x hx=>decide_eq_true (Or.inl (qd x hx))
      have hmap:G=(p.filter q).map (fun x=>if x=n then l+b else x):=by
        rw [qY];dsimp only [G];simp only [List.map_append,List.map_singleton,↓reduceIte];congr 1
        · congr 1
          conv_lhs=>rw [← List.map_id P]
          exact (map_congr_left fun x hx=>by
            have:=of_decide_eq_true (List.mem_filter.mp hx).2;simp [show x≠n by omega]).symm
        · conv_lhs=>rw [← List.map_id B]
          exact (map_congr_left fun x hx=>by
            have:=qm x hx;simp [ne_of_lt this]).symm
      rw [hmap,_K]
      · exact hpD.filter q
      · intro x hx y hy;have hx':=of_decide_eq_true (List.mem_filter.mp hx).2;have hy':=of_decide_eq_true (List.mem_filter.mp hy).2;split_ifs with h1 h2 h2 <;> omega
    exact ⟨qI,hG_D,qL,by rw [qo];exact qT⟩
  have qZ:_a4 a b A G=p:=by
    dsimp only [_a4];have qo:G.take l=P:=by
      dsimp only [G];rw [append_assoc,List.take_left' qp]
    have qC:G.drop (l+1)=B:=by
      have qU:(P++[l+b]).length=l+1:=by simp [qp]
      exact List.drop_left' qU
    rw [qo,qC,hab]
    conv_rhs=>rw [qf]
    congr 1;congr 1
    conv_lhs=>rw [show A=A_raw.map (_H A_raw) from rfl,map_map]
    conv_rhs=>rw [← List.map_id A_raw]
    refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply,id_eq];have q0:low (A_raw.map (_H A_raw))=l:=rfl;rw [q0];by_cases hrl:_H A_raw x < l
    · rw [if_pos hrl];have qX:x ∈ P:=List.mem_filter.mpr ⟨hx,decide_eq_true ((qc x hx).mp hrl)⟩;rcases getElem_of_mem qX with ⟨k,hk,hkx⟩;have hrk:_H A_raw x=k:=by
        have:=congrArg (·[k]!) qn
        rw [_a (by simp;omega),getElem_map,_a (by simp;omega),
          getElem_range] at this
        rwa [hkx] at this
      rw [hrk,_a hk,hkx]
    · rw [if_neg hrl];exact (qu x hx (Nat.le_of_not_lt hrl)).symm
  exact ⟨qM,qO,qZ⟩
def hCount (n l:ℕ):ℕ:=((_A n).filter (fun p=>low p=l)).card
noncomputable def HPoly (n:ℕ):Polynomial ℚ :=
  ∑ p ∈ _A n,Polynomial.X ^ (low p)
noncomputable def EPoly (l b:ℕ):Polynomial ℚ :=
  ∑ G ∈ _aj l b,Polynomial.X ^ (low G)
noncomputable def UPoly (l b:ℕ):Polynomial ℚ :=
  ∑ G ∈ _bS l b,Polynomial.X ^ (low G)
lemma HPoly_eq_sum_hCount (n:ℕ) :
    HPoly n=∑ l ∈ Finset.range (n+1),(hCount n l:Polynomial ℚ)*Polynomial.X ^ l:=by
  unfold HPoly hCount;have qa:∀ p ∈ _A n,low p ∈ Finset.range (n+1):=fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (_aU (_k.mp hp).1))
  rw [← Finset.sum_fiberwise_of_maps_to qa];refine sum_congr rfl fun l _=>?_;rw [sum_congr rfl (fun p hp=>by rw [(Finset.mem_filter.mp hp).2])];simp [sum_const,nsmul_eq_mul]
lemma _4 {l:List ℕ} {m:ℕ}
    (hm:_bJ l m) (hmin:∀ x < m,¬ _bJ l x):low l=m:=by
  have hmem:m ∈ _r l:=_t.mpr hm;have hne:(_r l).Nonempty:=⟨m,hmem⟩;unfold low;rw [dif_pos hne];apply le_antisymm
  · exact Finset.min'_le _ _ hmem
  · by_contra hlt;exact hmin _ (by omega) (_t.mp (Finset.min'_mem _ hne))
lemma HPoly_0123 :
    HPoly 0=1 ∧
    HPoly 1=Polynomial.X ∧
    HPoly 2=Polynomial.X ^ 2+Polynomial.X ∧
    HPoly 3=Polynomial.X ^ 3+2*Polynomial.X ^ 2+3*Polynomial.X:=by
  have hD0:_A 0={[]}:=by
    ext l;simp only [_k,Finset.mem_singleton,_c];constructor
    · rintro ⟨⟨hl,_,_⟩,_⟩;exact List.eq_nil_of_length_eq_zero hl
    · rintro rfl;exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht⟩
  have hD1:_A 1={[0]}:=by
    ext l;simp only [_k,Finset.mem_singleton,_c];constructor
    · rintro ⟨⟨hl,_,hlt⟩,_⟩;rcases l with _ | ⟨x,_ | ⟨_,_⟩⟩
      · simp at hl
      · have:=hlt x (by simp);simp;omega
      · simp at hl
    · rintro rfl;exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht;omega,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht;omega⟩
  have hD2:_A 2={[0,1],[1,0]}:=by
    ext l;simp only [_k,Finset.mem_insert,Finset.mem_singleton,_c];constructor
    · rintro ⟨⟨hl,hnd,hlt⟩,_⟩;rcases l with _ | ⟨x,_ | ⟨y,_ | ⟨_,_⟩⟩⟩ <;> try (simp at hl;done)
      have hx:=hlt x (by simp);have hy:=hlt y (by simp);have hxy:x≠y:=by simp at hnd;exact hnd
      interval_cases x <;> interval_cases y <;> simp_all
    · rintro (rfl | rfl) <;>
      exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht;omega,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht;omega⟩
  have hD3:_A 3={[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]}:=by
    ext l;simp only [_k,Finset.mem_insert,Finset.mem_singleton,_c];constructor
    · rintro ⟨⟨hl,hnd,hlt⟩,_⟩;rcases l with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨_,_⟩⟩⟩⟩ <;> try (simp at hl;done)
      have hx:=hlt x (by simp);have hy:=hlt y (by simp);have hz:=hlt z (by simp);simp only [nodup_cons,mem_cons,List.not_mem_nil,or_false,not_or] at hnd;rcases hnd with ⟨⟨hxy,hxz⟩,hyz,_⟩;interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht;omega,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht;omega⟩
  have qg:low []=0:=by simp [low,_r]
  have hl_0:low [0]=1:=(_ap (by decide:[0].Perm (List.range 1))).mpr rfl;have qi:low [0,1]=2:=(_ap (by decide:[0,1].Perm (List.range 2))).mpr rfl;have qh:low [1,0]=1:=_4 (by decide) (fun x hx=>by interval_cases x;decide);have qb:low [0,1,2]=3:=(_ap (by decide:[0,1,2].Perm (List.range 3))).mpr rfl;have qd:low [0,2,1]=2:=_4 (by decide) (fun x hx=>by interval_cases x <;> decide)
  have qa:low [1,0,2]=1:=_4 (by decide) (fun x hx=>by interval_cases x;decide);have qc:low [1,2,0]=1:=_4 (by decide) (fun x hx=>by interval_cases x;decide);have qf:low [2,0,1]=2:=_4 (by decide) (fun x hx=>by interval_cases x <;> decide)
  have qe:low [2,1,0]=1:=_4 (by decide) (fun x hx=>by interval_cases x;decide);refine ⟨?_,?_,?_,?_⟩
  · unfold HPoly;rw [hD0];simp [qg]
  · unfold HPoly;rw [hD1];simp [hl_0]
  · unfold HPoly;rw [hD2];simp [qi,qh]
  · unfold HPoly;rw [hD3];simp [qb,qd,qa,qc,qf,qe];ring
lemma HPoly_succ (n:ℕ) :
    HPoly (n+1) =
      HPoly n+Polynomial.X ^ (n+1) - Polynomial.X ^ n +
      ∑ a ∈ Finset.range n,∑ l ∈ Finset.range (a+1),
        (hCount a l:Polynomial ℚ)*EPoly l (n - a):=by
  unfold HPoly;have hidx:∀ p ∈ _A (n+1),p.idxOf n ∈ Finset.range (n+1):=fun p hp=>by
    have qj:=(_k.mp hp).1;have hpr:=(_c p).mp qj;have hmem:n ∈ p:=qj.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));exact Finset.mem_range.mpr (by rw [← hpr.1];exact List.idxOf_lt_length_of_mem hmem)
  rw [← Finset.sum_fiberwise_of_maps_to hidx,Finset.sum_range_succ];rw [add_comm];congr 1
  ·
    have hbij:∑ p ∈ (_A (n+1)).filter (fun p=>p.idxOf n=n),(Polynomial.X:Polynomial ℚ) ^ (low p) =
        ∑ A ∈ _A n,Polynomial.X ^ (low (A++[n])):=by
      refine Finset.sum_bij (fun p _=>p.take n) ?_ ?_ ?_ ?_
      · intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxn⟩;rcases _k.mp hpD with ⟨qa,hD⟩;have hpr:=(_c p).mp qa;have qb:p[n]! =n:=by
          have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have hget:=List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem);rw [_a (by omega)]
          simpa [hidxn] using hget
        have qh:p=p.take n++[n]:=by
          have h:=_e (l:=p) (k:=n) (by omega);rw [qb,drop_eq_nil_of_le (by omega),append_nil] at h;exact h
        rw [_k];refine ⟨?_,hD.sublist (List.take_sublist n p)⟩;have:(p.take n++[n]).Perm (List.range n++[n]):=by
          rw [← qh,← List.range_succ];exact qa
        exact (List.perm_append_right_iff [n]).mp this
      · intro p₁ hp₁ p₂ hp₂ heq;have hrec:∀ p ∈ (_A (n+1)).filter (fun p=>p.idxOf n=n),p=p.take n++[n]:=by
          intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxn⟩;have qa:=(_k.mp hpD).1;have hpr:=(_c p).mp qa;have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have qb:p[n]! =n:=by
            rw [_a (by omega)]
            simpa [hidxn] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
          have h:=_e (l:=p) (k:=n) (by omega)
          rwa [qb,drop_eq_nil_of_le (by omega),append_nil] at h
        rw [hrec p₁ hp₁,hrec p₂ hp₂,heq]
      · intro A hA;refine ⟨A++[n],?_,?_⟩
        · rw [Finset.mem_filter];refine ⟨_cG hA,?_⟩;have hpr:=(_c A).mp (_k.mp hA).1;have qg:n ∉ A:=fun h=>by have:=hpr.2.2 n h;omega
          rw [List.idxOf_append_of_notMem qg];simp [hpr.1]
        · have hpr:=(_c A).mp (_k.mp hA).1;exact List.take_left' hpr.1
      · intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxn⟩;have qa:=(_k.mp hpD).1;have hpr:=(_c p).mp qa;have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have qb:p[n]! =n:=by
          rw [_a (by omega)]
          simpa [hidxn] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        have h:=_e (l:=p) (k:=n) (by omega);rw [qb,drop_eq_nil_of_le (by omega),append_nil] at h;exact congrArg (fun k=>(Polynomial.X:Polynomial ℚ) ^ k) (congrArg low h)
    rw [hbij];have qd:List.range n ∈ _A n:=by
      rw [_k];refine ⟨List.Perm.refl _,?_,?_⟩
      · intro i j k t hij hjk hkt ht ⟨h1,_,_⟩;simp only [length_range] at ht;rw [_a (by simp;omega),getElem_range] at h1;rw [_a (by simp;omega),getElem_range] at h1;omega
      · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,_,_,_,_⟩;simp only [length_range] at hi₆;rw [_a (by simp;omega),getElem_range] at h1;rw [_a (by simp;omega),getElem_range] at h1;omega
    have qe :
        (∑ A ∈ _A n,Polynomial.X ^ (low (A++[n])):Polynomial ℚ) =
        (∑ A ∈ _A n,Polynomial.X ^ (low A))+Polynomial.X ^ (n+1) - Polynomial.X ^ n:=by
      have hrew:∀ A ∈ _A n,
          (Polynomial.X ^ (low (A++[n])):Polynomial ℚ) =
          Polynomial.X ^ (low A)+if A=List.range n then Polynomial.X ^ (n+1) - Polynomial.X ^ n else 0:=by
        intro A hA;have qf:=(_k.mp hA).1;rw [_cT qf];split_ifs with h
        · rw [show low A=n from (_ap qf).mpr h];ring
        · ring
      rw [sum_congr rfl hrew,Finset.sum_add_distrib,Finset.sum_ite_eq' (_A n) (List.range n),
        if_pos qd]
      ring
    exact qe
  ·
    refine sum_congr rfl fun a ha=>?_;have han:a < n:=Finset.mem_range.mp ha;have hb:1 ≤ n - a:=by omega
    have qk :
        ∑ p ∈ (_A (n+1)).filter (fun p=>p.idxOf n=a),(Polynomial.X:Polynomial ℚ) ^ (low p) =
        ∑ l ∈ Finset.range (a+1),
          ∑ A ∈ (_A a).filter (fun A=>low A=l),
            ∑ G ∈ _aj l (n - a),(Polynomial.X:Polynomial ℚ) ^ (low G):=by
      let S_rhs:Finset (List ℕ × List ℕ) :=
        (Finset.range (a+1)).biUnion fun l =>
          ((_A a).filter (fun A=>low A=l)) ×ˢ _aj l (n - a)
      have qm:Set.PairwiseDisjoint (↑(Finset.range (a+1)):Set ℕ)
          (fun l=>((_A a).filter (fun A=>low A=l)) ×ˢ _aj l (n - a)):=by
        intro l₁ _ l₂ _ hne;change Disjoint _ _;rw [Finset.disjoint_left];intro x hx₁ hx₂;rw [mem_product,Finset.mem_filter] at hx₁ hx₂;exact hne (hx₁.1.2.symm.trans hx₂.1.2)
      have qi :
          ∑ l ∈ Finset.range (a+1),
            ∑ A ∈ (_A a).filter (fun A=>low A=l),
              ∑ G ∈ _aj l (n - a),(Polynomial.X ^ (low G):Polynomial ℚ) =
          ∑ x ∈ S_rhs,Polynomial.X ^ (low x.2):=by
        rw [Finset.sum_biUnion qm];refine sum_congr rfl fun l _=>?_;rw [Finset.sum_product]
      rw [qi];refine Finset.sum_bij
        (fun p _=>(std (p.take a),(p.take a).filter (· < low (std (p.take a))+(n - a)) ++
          [low (std (p.take a))+(n - a)]++p.drop (a+1))) ?_ ?_ ?_ ?_
      · intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxa⟩;have qa:=(_k.mp hpD).1;have hpr:=(_c p).mp qa;have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have qc:p[a]! =n:=by
          rw [_a (by omega)]
          simpa [hidxa] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        rcases _bj han hpD qc with ⟨hA,hG,_⟩;rw [mem_biUnion];refine ⟨low (std (p.take a)),Finset.mem_range.mpr (Nat.lt_succ_of_le (_aU (_k.mp hA).1)),?_⟩;rw [mem_product,Finset.mem_filter];exact ⟨⟨hA,rfl⟩,hG⟩
      · intro p₁ hp₁ p₂ hp₂ heq;have hrec:∀ p ∈ (_A (n+1)).filter (fun p=>p.idxOf n=a),
            _a4 a (n - a) (std (p.take a))
              ((p.take a).filter (· < low (std (p.take a))+(n - a)) ++
                [low (std (p.take a))+(n - a)]++p.drop (a+1))=p:=by
          intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxa⟩;have qa:=(_k.mp hpD).1;have hpr:=(_c p).mp qa;have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have qc:p[a]! =n:=by
            rw [_a (by omega)]
            simpa [hidxa] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
          exact (_bj han hpD qc).2.2
        have h1:=hrec p₁ hp₁;have h2:=hrec p₂ hp₂;have hAeq:=congrArg Prod.fst heq;have hGeq:=congrArg Prod.snd heq;dsimp only at hAeq hGeq;rw [← h1,← h2];exact congrArg₂ (_a4 a (n - a)) hAeq hGeq
      · intro x hx;rcases mem_biUnion.mp hx with ⟨l,_,hxl⟩;rcases mem_product.mp hxl with ⟨hxA,hxG⟩;rcases Finset.mem_filter.mp hxA with ⟨hA,hlowA⟩;have hxG':x.2 ∈ _aj (low x.1) (n - a):=hlowA.symm ▸ hxG;rcases _cd hb hA hxG' with ⟨hpD,_,hpat,hstd,hGrec⟩;have hab:a+(n - a)=n:=by omega
        rw [hab] at hpD hpat;refine ⟨_a4 a (n - a) x.1 x.2,?_,?_⟩
        · rw [Finset.mem_filter];refine ⟨hpD,?_⟩;have hpr:=(_c _).mp (_k.mp hpD).1;have hmem:n ∈ _a4 a (n - a) x.1 x.2 :=
            (_k.mp hpD).1.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
          have hget:(_a4 a (n - a) x.1 x.2)[a]'(by omega)=n:=by
            rw [← _a (by omega)];exact hpat
          have ql:=List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem);exact hpr.2.1.getElem_inj_iff.mp (ql.trans hget.symm)
        · ext1
          · exact hstd
          · dsimp only;rw [hstd];exact hGrec
      · intro p hp;rcases Finset.mem_filter.mp hp with ⟨hpD,hidxa⟩;have qa:=(_k.mp hpD).1;have hpr:=(_c p).mp qa;have hmem:n ∈ p:=qa.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n));have qc:p[a]! =n:=by
          rw [_a (by omega)]
          simpa [hidxa] using List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        rcases _bj han hpD qc with ⟨hA,hG,hglue⟩;have hlow:=(_cd hb hA hG).2.1;rw [hglue] at hlow;rw [hlow]
    rw [qk];refine sum_congr rfl fun l _=>?_;unfold hCount EPoly;rw [sum_const,nsmul_eq_mul]
lemma _ay {j m:ℕ} {l:List ℕ} (hl:l ∈ _A m) :
    let q:=List.range j++l.map (·+j)
    q ∈ _A (j+m)∧low q=j+low l:=by
  rcases _k.mp hl with ⟨hlperm,hlD⟩;have hpr:=(_c l).mp hlperm;set q:=List.range j++l.map (·+j);have qe:q.Perm (List.range (j+m)):=by
    rw [List.range_add];have hmap:(l.map (·+j)).Perm ((List.range m).map (j+·)):=by
      have:l.map (·+j)=l.map (j+·):=map_congr_left fun x _=>by omega
      rw [this];exact hlperm.map (j+·)
    exact List.Perm.append_left (List.range j) hmap
  have qb:∀ i,i < j→q[i]! =i:=fun i hi=>by
    dsimp only [q];rw [_b (by simp;omega),_a (by simp;omega),getElem_range]
  have qa:∀ i,j ≤ i→i < j+m→q[i]! =l[i - j]!+j:=fun i hij hi=>by
    dsimp only [q]
    rw [_d (by simp;omega) (by simp [hpr.1];omega),length_range,
      _a (by simp [hpr.1];omega),getElem_map,_a (by omega)]
  have hq_D:InD q:=by
    have qd:q.length=j+m:=by simp [q,hpr.1]
    refine ⟨?_,?_⟩
    · intro i₁ i₂ i₃ i₄ h12 h23 h34 h4 ⟨a,b,c⟩;rw [qd] at h4;have hi1:j ≤ i₁:=by
        by_contra hlt;rw [qb i₁ (by omega)] at a;rcases lt_or_ge i₂ j with h2j | h2j
        · rw [qb i₂ h2j] at a;omega
        · rw [qa i₂ h2j (by omega)] at a;omega
      apply hlD.1 (i₁ - j) (i₂ - j) (i₃ - j) (i₄ - j) (by omega) (by omega) (by omega) (by omega);rw [qa i₂ (by omega) (by omega),qa i₁ hi1 (by omega)] at a;rw [qa i₁ hi1 (by omega),qa i₄ (by omega) h4] at b;rw [qa i₄ (by omega) h4,qa i₃ (by omega) (by omega)] at c;omega
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨a,b,c,d,e⟩;rw [qd] at hi₆;have hi1:j ≤ i₁:=by
        by_contra hlt;rw [qb i₁ (by omega)] at a;rcases lt_or_ge i₄ j with h4j | h4j
        · rw [qb i₄ h4j] at a;omega
        · rw [qa i₄ h4j (by omega)] at a;omega
      apply hlD.2 (i₁ - j) (i₂ - j) (i₃ - j) (i₄ - j) (i₅ - j) (i₆ - j)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [qa i₄ (by omega) (by omega),qa i₁ hi1 (by omega)] at a;rw [qa i₁ hi1 (by omega),qa i₅ (by omega) (by omega)] at b;rw [qa i₅ (by omega) (by omega),qa i₂ (by omega) (by omega)] at c;rw [qa i₂ (by omega) (by omega),qa i₆ (by omega) hi₆] at d;rw [qa i₆ (by omega) hi₆,qa i₃ (by omega) (by omega)] at e;omega
  have qc:_r q=(_r l).image (·+j):=by
    have qd:q.length=j+m:=by simp [q,hpr.1]
    ext x;simp only [_t,mem_image];constructor
    · rintro ⟨i₁,i₂,h12,h2,hix,h2x⟩;rw [qd] at h2;have hi1:j ≤ i₁:=by
        by_contra hlt;rw [qb i₁ (by omega)] at hix;rcases lt_or_ge i₂ j with h2j | h2j
        · rw [qb i₂ h2j] at h2x;omega
        · rw [qa i₂ h2j h2] at h2x;omega
      rw [qa i₁ hi1 (by omega)] at hix;rw [qa i₂ (by omega) h2] at h2x;exact ⟨l[i₁ - j]!,⟨i₁ - j,i₂ - j,by omega,by omega,rfl,by omega⟩,hix⟩
    · rintro ⟨y,⟨i₁,i₂,h12,h2,hiy,h2y⟩,rfl⟩;refine ⟨i₁+j,i₂+j,by omega,by omega,?_,?_⟩
      · rw [qa (i₁+j) (by omega) (by omega),Nat.add_sub_cancel,hiy]
      · rw [qa (i₂+j) (by omega) (by omega),Nat.add_sub_cancel];omega
  have hlow:low q=j+low l:=by
    unfold low;by_cases hne:(_r l).Nonempty
    · have hne':(_r q).Nonempty:=by rw [qc];exact hne.image _
      rw [dif_pos hne',dif_pos hne];apply le_antisymm
      · have hmem:(_r l).min' hne+j ∈ _r q:=by
          rw [qc];exact Finset.mem_image_of_mem _ (Finset.min'_mem _ hne)
        have:=Finset.min'_le _ _ hmem;omega
      · have hmem:(_r q).min' hne' ∈ (_r l).image (·+j):=by
          rw [← qc];exact Finset.min'_mem _ hne'
        rcases mem_image.mp hmem with ⟨y,hy,hyq⟩;have:=Finset.min'_le _ _ hy;omega
    · have hemp:_r l=∅:=Finset.not_nonempty_iff_eq_empty.mp hne;have hne':¬ (_r q).Nonempty:=by rw [qc,hemp];simp
      rw [dif_neg hne',dif_neg hne];simp [q]
  exact ⟨_k.mpr ⟨qe,hq_D⟩,hlow⟩
lemma EPoly_eq_sum_U (l b:ℕ) (hb:1 ≤ b) :
    EPoly l b=∑ j ∈ Finset.range (l+1),Polynomial.X ^ j*UPoly (l - j) b:=by
  unfold EPoly UPoly;let minB:List ℕ→ℕ:=fun G =>
    if h:(G.drop (l+1)).toFinset.Nonempty then (G.drop (l+1)).toFinset.min' h else 0
  have qu:∀ G ∈ _aj l b,minB G ∈ Finset.range (l+1):=by
    intro G hG;rcases _w.mp hG with ⟨hGperm,_,hGmax,_⟩;have hGpr:=(_c G).mp hGperm;set B:=G.drop (l+1);have qt:B.length=b:=by simp [B,hGpr.1]
    have hBne:B.toFinset.Nonempty:=by
      refine ⟨B[0]'(by omega),mem_toFinset.mpr (getElem_mem (by omega))⟩
    have qi:minB G ∈ B:=by
      dsimp only [minB];rw [dif_pos hBne];exact mem_toFinset.mp (Finset.min'_mem _ hBne)
    have hsub:Finset.range (minB G) ⊆ (G.take l).toFinset:=by
      intro x hx;have hxlt:x < minB G:=Finset.mem_range.mp hx;have hmin_lt:minB G < l+b:=by
        have hlt:=hGpr.2.2 _ (List.mem_of_mem_drop qi);have hne:minB G≠l+b:=by
          intro heq;have qc:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at qc;have hnd:=hGpr.2.1;rw [qc,append_assoc] at hnd;exact (nodup_cons.mp (nodup_append.mp hnd).2.1).1 (heq ▸ qi)
        omega
      have hxG:x ∈ G:=hGperm.mem_iff.mpr (List.mem_range.mpr (by omega));have qc:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at qc;rw [qc] at hxG;rcases mem_append.mp hxG with hx1 | hxB
      · rcases mem_append.mp hx1 with hxP | hxm
        · exact mem_toFinset.mpr hxP
        · rw [mem_singleton.mp hxm] at hxlt;omega
      · have hle:minB G ≤ x:=by
          dsimp only [minB];rw [dif_pos hBne];exact Finset.min'_le _ _ (mem_toFinset.mpr hxB)
        omega
    have qy:=Finset.card_le_card hsub;rw [card_range] at qy;have qx:(G.take l).toFinset.card ≤ l:=by
      calc (G.take l).toFinset.card ≤ (G.take l).length:=List.toFinset_card_le _
        _ ≤ l:=List.length_take_le _ _
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to qu];refine sum_congr rfl fun j hj=>?_;have hjl:j ≤ l:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rw [Finset.mul_sum];refine Finset.sum_bij (fun G _=>(G.drop j).map (· - j)) ?_ ?_ ?_ ?_
  ·
    intro G hG;rcases Finset.mem_filter.mp hG with ⟨hGE,hminj⟩;rcases _w.mp hGE with ⟨hGperm,hGD,hGmax,hPinc⟩;have hGpr:=(_c G).mp hGperm;set P:=G.take l;set B:=G.drop (l+1);have qo:P.length=l:=by simp [P,hGpr.1];omega
    have qt:B.length=b:=by simp [B,hGpr.1]
    have hBne:B.toFinset.Nonempty:=⟨B[0]'(by omega),mem_toFinset.mpr (getElem_mem (by omega))⟩;have qi:j ∈ B:=by
      rw [← hminj];dsimp only [minB];rw [dif_pos hBne];exact mem_toFinset.mp (Finset.min'_mem _ hBne)
    have qp:∀ x ∈ B,j ≤ x:=by
      intro x hx;rw [← hminj];dsimp only [minB];rw [dif_pos hBne];exact Finset.min'_le _ _ (mem_toFinset.mpr hx)
    have qc:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at qc;have qd:∀ x < j,x ∈ P:=by
      intro x hx;have hxG:x ∈ G:=hGperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qc] at hxG;rcases mem_append.mp hxG with hx1 | hxB
      · rcases mem_append.mp hx1 with hxP | hxm
        · exact hxP
        · rw [mem_singleton.mp hxm] at hx;omega
      · have:=qp x hxB;omega
    have qf:P.take j=List.range j:=by
      have hge:∀ k,k < j→k ≤ P[k]!:=by
        intro k
        induction k with
        | zero=>intro _;exact Nat.zero_le _
        | succ m ih =>
          intro hm;have h1:=ih (by omega);have h2:=hPinc.getElem_bang_lt (i:=m) (j:=m+1) (by omega) (by omega);omega
      have hle:∀ k,k < j→P[k]! ≤ k:=by
        intro k hk;by_contra hgt;have hsub:Finset.range (k+1) ⊆ (P.take k).toFinset:=by
          intro x hx;have hxk:x ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hx);rcases getElem_of_mem (qd x (by omega)) with ⟨idx,hidx,qg⟩;have qq:idx < k:=by
            by_contra hidx_ge;rcases eq_or_lt_of_le (Nat.le_of_not_lt hidx_ge) with rfl | hlt
            · rw [_a hidx] at hgt;omega
            · have:=hPinc.getElem_lt hlt hidx;rw [_a (by omega)] at hgt;omega
          refine mem_toFinset.mpr ?_;rw [← qg];have:P[idx]'hidx=(P.take k)[idx]'(by simp;omega):=by simp
          rw [this];exact getElem_mem (by simp;omega)
        have:=Finset.card_le_card hsub;rw [card_range] at this;have hle2:(P.take k).toFinset.card ≤ k :=
          (List.toFinset_card_le _).trans (List.length_take_le _ _)
        omega
      apply List.ext_getElem
      · simp [qo];omega
      · intro k hk1 hk2;simp only [length_range] at hk2;rw [getElem_range,getElem_take,← _a (by omega:k < P.length)];have h1:=hge k hk2;have h2:=hle k hk2;omega
    have qb:G.take j=List.range j:=by
      have:G.take j=P.take j:=by dsimp only [P];rw [List.take_take,Nat.min_eq_left hjl]
      rw [this,qf]
    have qa:∀ x ∈ G.drop j,j ≤ x:=by
      intro x hx;by_contra hlt;have hxP:x ∈ G.take j:=by rw [qb,List.mem_range];omega
      have hnd:=hGpr.2.1;rw [← List.take_append_drop j G] at hnd;exact (nodup_append.mp hnd).2.2 x hxP x hx rfl
    set G':=(G.drop j).map (· - j);have qr:G=List.range j++G'.map (·+j):=by
      conv_lhs=>rw [← List.take_append_drop j G,qb]
      congr 1;dsimp only [G'];rw [map_map]
      conv_lhs=>rw [← List.map_id (G.drop j)]
      exact (map_congr_left fun x hx=>by
        dsimp only [Function.comp_apply,id_eq];have:=qa x hx;omega).symm
    have qk:G'.Perm (List.range (l - j+b+1)):=by
      have h1:(List.range j++G'.map (·+j)).Perm (List.range j++(List.range (l - j+b+1)).map (·+j)):=by
        have qh:j+(l - j+b+1)=l+b+1:=by omega
        rw [qr,← qh,List.range_add] at hGperm;have qn:(List.range (l - j+b+1)).map (j+·)=(List.range (l - j+b+1)).map (·+j) :=
          map_congr_left fun x _=>by omega
        rwa [qn] at hGperm
      have h2:=(List.perm_append_left_iff (List.range j)).mp h1;have h3:=h2.map (· - j);have hl1:(G'.map (·+j)).map (· - j)=G':=by
        rw [map_map];conv_rhs=>rw [← map_id' G']
        exact map_congr_left fun x _=>by simp
      have hl2:((List.range (l - j+b+1)).map (·+j)).map (· - j)=List.range (l - j+b+1):=by
        rw [map_map];conv_rhs=>rw [← map_id' (List.range _)]
        exact map_congr_left fun x _=>by simp
      rwa [hl1,hl2] at h3
    have qs:InD G':=by
      have qw:InD (G.drop j):=hGD.sublist (List.drop_sublist j G);dsimp only [G'];rw [_K]
      · exact qw
      · intro x hx y hy;have hx':=qa x hx;have hy':=qa y hy;omega
    rw [_5,_w];refine ⟨⟨qk,qs,?_,?_⟩,?_⟩
    · dsimp only [G'];rw [_a (by simp [hGpr.1];omega),getElem_map,getElem_drop];have qg:j+(l - j)=l:=by omega
      have hgl:G[j+(l - j)]'(by omega)=G[l]'(by omega):=by congr 1
      rw [hgl,← _a (by omega:l < G.length),hGmax];omega
    · rw [_j];intro i₁ i₂ h12 h2;have qm:(G'.take (l - j)).length=l - j:=by simp [G',hGpr.1];omega
      rw [qm] at h2;rw [_a (by omega),getElem_take,_a (by omega),getElem_take];dsimp only [G'];rw [getElem_map,getElem_map,getElem_drop,getElem_drop];have h1:=qa _ (getElem_mem (l:=G.drop j) (n:=i₁) (by simp [hGpr.1];omega));have h2':=qa _ (getElem_mem (l:=G.drop j) (n:=i₂) (by simp [hGpr.1];omega));simp only [getElem_drop] at h1 h2';have hP1:G[j+i₁]'(by omega)=P[j+i₁]'(by omega):=by simp [P]
      have hP2:G[j+i₂]'(by omega)=P[j+i₂]'(by omega):=by simp [P]
      rw [hP1,hP2];have:=hPinc.getElem_lt (i:=j+i₁) (j:=j+i₂) (by omega) (by omega);omega
    · dsimp only [G'];rw [← List.map_drop,drop_drop,show j+(l - j+1)=l+1 by omega];exact mem_map.mpr ⟨j,qi,Nat.sub_self j⟩
  ·
    intro G₁ hG₁ G₂ hG₂ heq;have hrec:∀ G ∈ (_aj l b).filter (fun G=>minB G=j),
        G=List.range j++((G.drop j).map (· - j)).map (·+j):=by
      intro G hG;rcases Finset.mem_filter.mp hG with ⟨hGE,hminj⟩;rcases _w.mp hGE with ⟨hGperm,_,hGmax,hPinc⟩;have hGpr:=(_c G).mp hGperm;set P:=G.take l;set B:=G.drop (l+1);have qo:P.length=l:=by simp [P,hGpr.1];omega
      have qt:B.length=b:=by simp [B,hGpr.1]
      have hBne:B.toFinset.Nonempty:=⟨B[0]'(by omega),mem_toFinset.mpr (getElem_mem (by omega))⟩;have qp:∀ x ∈ B,j ≤ x:=by
        intro x hx;rw [← hminj];dsimp only [minB];rw [dif_pos hBne];exact Finset.min'_le _ _ (mem_toFinset.mpr hx)
      have qc:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at qc;have qd:∀ x < j,x ∈ P:=by
        intro x hx;have hxG:x ∈ G:=hGperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qc] at hxG;rcases mem_append.mp hxG with hx1 | hxB
        · rcases mem_append.mp hx1 with hxP | hxm
          · exact hxP
          · rw [mem_singleton.mp hxm] at hx;omega
        · have:=qp x hxB;omega
      have qb:G.take j=List.range j:=by
        have qf:P.take j=List.range j:=by
          have hge:∀ k,k < j→k ≤ P[k]!:=by
            intro k;induction k with
            | zero=>intro _;exact Nat.zero_le _
            | succ m ih=>intro hm;have h1:=ih (by omega);have h2:=hPinc.getElem_bang_lt (i:=m) (j:=m+1) (by omega) (by omega);omega
          have hle:∀ k,k < j→P[k]! ≤ k:=by
            intro k hk;by_contra hgt;have hsub:Finset.range (k+1) ⊆ (P.take k).toFinset:=by
              intro x hx;have hxk:x ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hx);rcases getElem_of_mem (qd x (by omega)) with ⟨idx,hidx,qg⟩;have qq:idx < k:=by
                by_contra hidx_ge;rcases eq_or_lt_of_le (Nat.le_of_not_lt hidx_ge) with rfl | hlt
                · rw [_a hidx] at hgt;omega
                · have:=hPinc.getElem_lt hlt hidx;rw [_a (by omega)] at hgt;omega
              refine mem_toFinset.mpr ?_;rw [← qg,show P[idx]'hidx=(P.take k)[idx]'(by simp;omega) from by simp];exact getElem_mem (by simp;omega)
            have:=(Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (List.length_take_le _ _));rw [card_range] at this;omega
          apply List.ext_getElem
          · simp [qo];omega
          · intro k hk1 hk2;simp only [length_range] at hk2;rw [getElem_range,getElem_take,← _a (by omega:k < P.length)];have h1:=hge k hk2;have h2:=hle k hk2;omega
        rw [show G.take j=P.take j from by dsimp only [P];rw [List.take_take,Nat.min_eq_left hjl],qf]
      have qa:∀ x ∈ G.drop j,j ≤ x:=by
        intro x hx;by_contra hlt;have hxP:x ∈ G.take j:=by rw [qb,List.mem_range];omega
        have hnd:=hGpr.2.1;rw [← List.take_append_drop j G] at hnd;exact (nodup_append.mp hnd).2.2 x hxP x hx rfl
      conv_lhs=>rw [← List.take_append_drop j G,qb]
      congr 1;rw [map_map]
      conv_lhs=>rw [← List.map_id (G.drop j)]
      exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply,id_eq];have:=qa x hx;omega).symm
    rw [hrec G₁ hG₁,hrec G₂ hG₂,heq]
  ·
    intro G' hG';rcases _5.mp hG' with ⟨hG'E,h0B⟩;rcases _w.mp hG'E with ⟨hG'perm,hG'D,hG'max,hG'inc⟩;have qe:=(_c G').mp hG'perm;set G:=List.range j++G'.map (·+j);have ql:=_ay (j:=j) (_k.mpr ⟨hG'perm,hG'D⟩);have qh:j+(l - j+b+1)=l+b+1:=by omega
    rw [qh] at ql;have qj:G.drop (l+1)=(G'.drop (l - j+1)).map (·+j):=by
      dsimp only [G];rw [drop_append,drop_eq_nil_of_le (by simp;omega),nil_append,length_range,← List.map_drop];congr 2;omega
    refine ⟨G,?_,?_⟩
    · rw [Finset.mem_filter,_w];refine ⟨⟨(_k.mp ql.1).1,(_k.mp ql.1).2,?_,?_⟩,?_⟩
      · dsimp only [G]
        rw [_d (by simp;omega) (by simp [qe.1];omega),length_range,
          _a (by rw [length_map,qe.1];omega),getElem_map,
          ← _a (by rw [qe.1];omega:l - j < G'.length),hG'max]
        omega
      · rw [_j];intro i₁ i₂ h12 h2;have qv:(G.take l).length=l:=by simp [G,qe.1];omega
        rw [qv] at h2;have hG_len:G.length=l+b+1:=by simp [G,qe.1];omega
        rw [_a (l:=G.take l) (by omega),getElem_take,← _a (l:=G) (by omega)];rw [_a (l:=G.take l) (by omega),getElem_take,← _a (l:=G) (by omega)];rcases lt_or_ge i₁ j with h1j | h1j <;> rcases lt_or_ge i₂ j with h2j | h2j
        · rw [_b (by simp;omega),_b (by simp;omega),
            _a (by simp;omega),_a (by simp;omega),
            getElem_range,getElem_range];exact h12
        · rw [_b (by simp;omega),_a (by simp;omega),getElem_range,
            _d (by simp;omega) (by simp [qe.1];omega),length_range,
            _a (by simp [qe.1];omega),getElem_map];omega
        · omega
        · rw [_d (by simp;omega) (by simp [qe.1];omega),
            _d (by simp;omega) (by simp [qe.1];omega),length_range,
            _a (by simp [qe.1];omega),_a (by simp [qe.1];omega),
            getElem_map,getElem_map]
          have h1':G'[i₁ - j]'(by rw [qe.1];omega)=(G'.take (l - j))[i₁ - j]'(by simp [qe.1];omega):=by simp
          have h2':G'[i₂ - j]'(by rw [qe.1];omega)=(G'.take (l - j))[i₂ - j]'(by simp [qe.1];omega):=by simp
          rw [h1',h2'];have:=hG'inc.getElem_lt (i:=i₁ - j) (j:=i₂ - j) (by omega) (by simp [qe.1];omega);omega
      · dsimp only [minB];have hBne:(G.drop (l+1)).toFinset.Nonempty:=by
          refine ⟨j,mem_toFinset.mpr ?_⟩;rw [qj];exact mem_map.mpr ⟨0,h0B,zero_add j⟩
        rw [dif_pos hBne];apply le_antisymm
        · exact Finset.min'_le _ _ (mem_toFinset.mpr (by rw [qj];exact mem_map.mpr ⟨0,h0B,zero_add j⟩))
        · set mv:=(G.drop (l+1)).toFinset.min' hBne;have hmem:mv ∈ G.drop (l+1):=mem_toFinset.mp (Finset.min'_mem _ hBne);rw [qj] at hmem;rcases mem_map.mp hmem with ⟨x,_,hx⟩;omega
    · dsimp only [G];rw [List.drop_left' (length_range (n:=j)),map_map]
      conv_rhs=>rw [← map_id' G']
      exact map_congr_left fun x _=>by simp
  ·
    intro G hG;rcases Finset.mem_filter.mp hG with ⟨hGE,hminj⟩;rcases _w.mp hGE with ⟨hGperm,hGD,hGmax,hPinc⟩;have hGpr:=(_c G).mp hGperm;set P:=G.take l;set B:=G.drop (l+1);have qo:P.length=l:=by simp [P,hGpr.1];omega
    have qt:B.length=b:=by simp [B,hGpr.1]
    have hBne:B.toFinset.Nonempty:=⟨B[0]'(by omega),mem_toFinset.mpr (getElem_mem (by omega))⟩;have qp:∀ x ∈ B,j ≤ x:=by
      intro x hx;rw [← hminj];dsimp only [minB];rw [dif_pos hBne];exact Finset.min'_le _ _ (mem_toFinset.mpr hx)
    have qc:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at qc;have qd:∀ x < j,x ∈ P:=by
      intro x hx;have hxG:x ∈ G:=hGperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qc] at hxG;rcases mem_append.mp hxG with hx1 | hxB
      · rcases mem_append.mp hx1 with hxP | hxm
        · exact hxP
        · rw [mem_singleton.mp hxm] at hx;omega
      · have:=qp x hxB;omega
    have qb:G.take j=List.range j:=by
      have qf:P.take j=List.range j:=by
        have hge:∀ k,k < j→k ≤ P[k]!:=by
          intro k;induction k with
          | zero=>intro _;exact Nat.zero_le _
          | succ m ih=>intro hm;have h1:=ih (by omega);have h2:=hPinc.getElem_bang_lt (i:=m) (j:=m+1) (by omega) (by omega);omega
        have hle:∀ k,k < j→P[k]! ≤ k:=by
          intro k hk;by_contra hgt;have hsub:Finset.range (k+1) ⊆ (P.take k).toFinset:=by
            intro x hx;have hxk:x ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hx);rcases getElem_of_mem (qd x (by omega)) with ⟨idx,hidx,qg⟩;have qq:idx < k:=by
              by_contra hidx_ge;rcases eq_or_lt_of_le (Nat.le_of_not_lt hidx_ge) with rfl | hlt
              · rw [_a hidx] at hgt;omega
              · have:=hPinc.getElem_lt hlt hidx;rw [_a (by omega)] at hgt;omega
            refine mem_toFinset.mpr ?_;rw [← qg,show P[idx]'hidx=(P.take k)[idx]'(by simp;omega) from by simp];exact getElem_mem (by simp;omega)
          have:=(Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (List.length_take_le _ _));rw [card_range] at this;omega
        apply List.ext_getElem
        · simp [qo];omega
        · intro k hk1 hk2;simp only [length_range] at hk2;rw [getElem_range,getElem_take,← _a (by omega:k < P.length)];have h1:=hge k hk2;have h2:=hle k hk2;omega
      rw [show G.take j=P.take j from by dsimp only [P];rw [List.take_take,Nat.min_eq_left hjl],qf]
    have qa:∀ x ∈ G.drop j,j ≤ x:=by
      intro x hx;by_contra hlt;have hxP:x ∈ G.take j:=by rw [qb,List.mem_range];omega
      have hnd:=hGpr.2.1;rw [← List.take_append_drop j G] at hnd;exact (nodup_append.mp hnd).2.2 x hxP x hx rfl
    set G':=(G.drop j).map (· - j);have qr:G=List.range j++G'.map (·+j):=by
      conv_lhs=>rw [← List.take_append_drop j G,qb]
      congr 1;dsimp only [G'];rw [map_map]
      conv_lhs=>rw [← List.map_id (G.drop j)]
      exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply,id_eq];have:=qa x hx;omega).symm
    have qk:G'.Perm (List.range (l - j+b+1)):=by
      have h1:(List.range j++G'.map (·+j)).Perm (List.range j++(List.range (l - j+b+1)).map (·+j)):=by
        have qh:j+(l - j+b+1)=l+b+1:=by omega
        rw [qr,← qh,List.range_add] at hGperm;have qn:(List.range (l - j+b+1)).map (j+·)=(List.range (l - j+b+1)).map (·+j) :=
          map_congr_left fun x _=>by omega
        rwa [qn] at hGperm
      have h3:=((List.perm_append_left_iff (List.range j)).mp h1).map (· - j);have hl1:(G'.map (·+j)).map (· - j)=G':=by
        rw [map_map];conv_rhs=>rw [← map_id' G']
        exact map_congr_left fun x _=>by simp
      have hl2:((List.range (l - j+b+1)).map (·+j)).map (· - j)=List.range (l - j+b+1):=by
        rw [map_map];conv_rhs=>rw [← map_id' (List.range _)]
        exact map_congr_left fun x _=>by simp
      rwa [hl1,hl2] at h3
    have qs:InD G':=by
      dsimp only [G'];rw [_K]
      · exact hGD.sublist (List.drop_sublist j G)
      · intro x hx y hy;have:=qa x hx;have:=qa y hy;omega
    have ql:=_ay (j:=j) (_k.mpr ⟨qk,qs⟩);rw [← qr] at ql;rw [ql.2,pow_add]
lemma UPoly_zero (b:ℕ) (hb:1 ≤ b):UPoly 0 b=HPoly b:=by
  unfold UPoly HPoly;refine Finset.sum_bij (fun G _=>G.drop 1) ?_ ?_ ?_ ?_
  · intro G hG;rcases _5.mp hG with ⟨hGE,_⟩;rcases _w.mp hGE with ⟨hGperm,hGD,hGmax,_⟩;have hGpr:=(_c G).mp hGperm;have qa:G=b :: G.drop 1:=by
      have h:=_e (l:=G) (k:=0) (by omega);rw [hGmax,zero_add] at h
      simpa only [take_zero,nil_append,singleton_append] using h
    rw [_k];refine ⟨?_,hGD.sublist (List.drop_sublist 1 G)⟩;have h1:(b :: G.drop 1).Perm (b :: List.range b):=by
      rw [← qa];rw [zero_add] at hGperm;exact hGperm.trans (by rw [List.range_succ];exact List.perm_append_singleton b (List.range b))
    exact (List.perm_cons b).mp h1
  · intro G₁ hG₁ G₂ hG₂ heq;have hrec:∀ G ∈ _bS 0 b,G=b :: G.drop 1:=fun G hG=>by
      rcases _w.mp (_5.mp hG).1 with ⟨hGperm,_,hGmax,_⟩;have hGpr:=(_c G).mp hGperm;have h:=_e (l:=G) (k:=0) (by omega);rw [hGmax,zero_add] at h
      simpa only [take_zero,nil_append,singleton_append] using h
    rw [hrec G₁ hG₁,hrec G₂ hG₂,heq]
  · intro B hB;rcases _k.mp hB with ⟨qb,hBD⟩;have hBpr:=(_c B).mp qb;refine ⟨b :: B,?_,by simp⟩;rw [_5,_w];have qd:(b :: B).Perm (List.range (0+b+1)):=by
      rw [zero_add,List.range_succ];exact (List.Perm.cons b qb).trans (List.perm_append_singleton b (List.range b)).symm
    have hD:InD (b :: B):=by
      refine ⟨?_,?_⟩
      · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;simp only [length_cons] at ht;rcases Nat.eq_zero_or_pos i with rfl | hipos
        · have hb0:(b :: B)[0]! =b:=by simp
          rw [hb0,_a (by simp;omega)] at h2;obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:t≠0);rw [List.getElem_cons_succ] at h2;have:=hBpr.2.2 _ (getElem_mem (by omega:r < B.length));omega
        · apply hBD.1 (i - 1) (j - 1) (k - 1) (t - 1) (by omega) (by omega) (by omega) (by omega);have hget:∀ u,0 < u→u < B.length+1→(b :: B)[u]! =B[u - 1]!:=fun u hu1 hu2=>by
            rw [_a (by simp;omega),_a (by omega)];obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hu1.ne';simp
          rw [hget j (by omega) (by omega),hget i hipos (by omega)] at h1;rw [hget i hipos (by omega),hget t (by omega) ht] at h2;rw [hget t (by omega) ht,hget k (by omega) (by omega)] at h3;exact ⟨h1,h2,h3⟩
      · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;simp only [length_cons] at hi₆;rcases Nat.eq_zero_or_pos i₁ with rfl | hipos
        · have hb0:(b :: B)[0]! =b:=by simp
          rw [hb0,_a (by simp;omega)] at h2;obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:i₅≠0);rw [List.getElem_cons_succ] at h2;have:=hBpr.2.2 _ (getElem_mem (by omega:r < B.length));omega
        · apply hBD.2 (i₁ - 1) (i₂ - 1) (i₃ - 1) (i₄ - 1) (i₅ - 1) (i₆ - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          have hget:∀ u,0 < u→u < B.length+1→(b :: B)[u]! =B[u - 1]!:=fun u hu1 hu2=>by
            rw [_a (by simp;omega),_a (by omega)];obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hu1.ne';simp
          rw [hget i₄ (by omega) (by omega),hget i₁ hipos (by omega)] at h1;rw [hget i₁ hipos (by omega),hget i₅ (by omega) (by omega)] at h2;rw [hget i₅ (by omega) (by omega),hget i₂ (by omega) (by omega)] at h3;rw [hget i₂ (by omega) (by omega),hget i₆ (by omega) hi₆] at h4;rw [hget i₆ (by omega) hi₆,hget i₃ (by omega) (by omega)] at h5;exact ⟨h1,h2,h3,h4,h5⟩
    refine ⟨⟨qd,hD,by simp,by simp [_ar]⟩,?_⟩
    simpa using qb.mem_iff.mpr (List.mem_range.mpr hb)
  · intro G hG;rcases _w.mp (_5.mp hG).1 with ⟨hGperm,_,hGmax,_⟩;have hGpr:=(_c G).mp hGperm;set B:=G.drop 1;have qa:G=b :: B:=by
      have h:=_e (l:=G) (k:=0) (by omega);rw [hGmax,zero_add] at h
      simpa only [take_zero,nil_append,singleton_append] using h
    have qc:B.length=b:=by simp [B,hGpr.1]
    have qb:B.Perm (List.range b):=by
      have h1:(b :: B).Perm (b :: List.range b):=by
        rw [← qa];rw [zero_add] at hGperm;exact hGperm.trans (by rw [List.range_succ];exact List.perm_append_singleton b (List.range b))
      exact (List.perm_cons b).mp h1
    have hinv:_r G=insert b (_r B):=by
      ext x;simp only [_t,Finset.mem_insert];constructor
      · rintro ⟨i,j,hij,hj,hix,hjx⟩;rw [hGpr.1] at hj;rcases Nat.eq_zero_or_pos i with rfl | hipos
        · left;rw [qa] at hix;simpa using hix.symm
        · right;refine ⟨i - 1,j - 1,by omega,by omega,?_,?_⟩
          · have hget:G[i]! =B[i - 1]!:=by
              rw [qa,_a (by simp [qc];omega),_a (by omega)];obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hipos.ne';simp
            rwa [← hget]
          · have hget:G[j]! =B[j - 1]!:=by
              rw [qa,_a (by simp [qc];omega),_a (by omega)];obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0);simp
            rwa [← hget]
      · rintro (rfl | ⟨i,j,hij,hj,hix,hjx⟩)
        · refine ⟨0,1,by omega,by omega,by rw [qa];simp,?_⟩;rw [qa,_a (by simp [qc];omega),List.getElem_cons_succ];exact ((_c B).mp qb).2.2 _ (getElem_mem (by omega))
        · refine ⟨i+1,j+1,by omega,by omega,?_,?_⟩
          · rw [qa,_a (by simp [qc];omega),List.getElem_cons_succ,← _a (by omega)];exact hix
          · rw [qa,_a (by simp [qc];omega),List.getElem_cons_succ,← _a hj];exact hjx
    have hlow:low G=low B:=by
      have hGne:(_r G).Nonempty:=⟨b,by rw [hinv];simp⟩;unfold low;rw [dif_pos hGne];by_cases hBne:(_r B).Nonempty
      · rw [dif_pos hBne];apply le_antisymm
        · exact Finset.min'_le _ _ (by rw [hinv];exact Finset.mem_insert_of_mem (Finset.min'_mem _ hBne))
        · have hmem:(_r G).min' hGne ∈ insert b (_r B):=by rw [← hinv];exact Finset.min'_mem _ hGne
          rcases Finset.mem_insert.mp hmem with heq | hmemB
          · rw [heq];have:=_az qb hBne;unfold low at this;rw [dif_pos hBne] at this;omega
          · exact Finset.min'_le _ _ hmemB
      · rw [dif_neg hBne,qc];have hemp:_r B=∅:=Finset.not_nonempty_iff_eq_empty.mp hBne;simp [hinv,hemp]
    rw [hlow]
lemma UPoly_one (b:ℕ) (hb:1 ≤ b) :
    UPoly 1 b=HPoly (b+1) - Polynomial.X*HPoly b:=by
  have hbij:UPoly 1 b=∑ q ∈ (_A (b+1)).filter (fun q=>q[0]!≠0),Polynomial.X ^ (low q):=by
    unfold UPoly;refine Finset.sum_bij (fun G _=>G[0]! :: G.drop 2) ?_ ?_ ?_ ?_
    · intro G hG;rcases _5.mp hG with ⟨hGE,h0B⟩;rcases _w.mp hGE with ⟨qc,hGD,hGmax,_⟩;have hGpr:=(_c G).mp qc;have qd:G[1]! =b+1:=by omega
      have qg:G=[G[0]!,b+1]++G.drop 2:=by
        have h1:=_e (l:=G) (k:=1) (by omega);rw [qd] at h1;have ht1:G.take 1=[G[0]!]:=by
          have h0:=_e (l:=G.take 1) (k:=0) (by simp [hGpr.1]);rw [take_zero,drop_eq_nil_of_le (by simp [hGpr.1])] at h0;simp only [nil_append,append_nil] at h0;rw [_a (by simp [hGpr.1]),getElem_take,← _a (by omega:0 < G.length)] at h0;exact h0
        rw [ht1] at h1;simpa using h1
      have hne0:G[0]!≠0:=by
        intro h0;have hnd:=hGpr.2.1;rw [qg] at hnd;have h1:=nodup_cons.mp hnd;exact h1.1 (by simp [h0,h0B])
      rw [Finset.mem_filter,_k];refine ⟨⟨?_,?_⟩,by simpa using hne0⟩
      · have h1:(G[0]! :: (b+1) :: G.drop 2).Perm ((b+1) :: G[0]! :: G.drop 2):=List.Perm.swap _ _ _;have h2:((b+1) :: G[0]! :: G.drop 2).Perm ((b+1) :: List.range (b+1)):=by
          have hG':G=G[0]! :: (b+1) :: G.drop 2:=by simpa using qg
          rw [← hG'] at h1
          exact h1.symm.trans (qc.trans (by
            rw [show 1+b+1=b+1+1 by omega,List.range_succ]
            exact List.perm_append_singleton (b+1) (List.range (b+1))))
        exact (List.perm_cons (b+1)).mp h2
      · have hsub:(G[0]! :: G.drop 2).Sublist G:=by
          rw [qg];simp
        exact hGD.sublist hsub
    · intro G₁ hG₁ G₂ hG₂ heq;have hrec:∀ G ∈ _bS 1 b,G=[G[0]!,b+1]++G.drop 2:=fun G hG=>by
        rcases _w.mp (_5.mp hG).1 with ⟨qc,_,hGmax,_⟩;have hGpr:=(_c G).mp qc;have qd:G[1]! =b+1:=by omega
        have h1:=_e (l:=G) (k:=1) (by omega);rw [qd] at h1;have ht1:G.take 1=[G[0]!]:=by
          have h0:=_e (l:=G.take 1) (k:=0) (by simp [hGpr.1]);rw [take_zero,drop_eq_nil_of_le (by simp [hGpr.1])] at h0;simp only [nil_append,append_nil] at h0;rw [_a (by simp [hGpr.1]),getElem_take,← _a (by omega:0 < G.length)] at h0;exact h0
        rw [ht1] at h1;simpa using h1
      have hhd:=congrArg List.head? heq;have htl:=congrArg List.tail heq;simp only [List.head?_cons,Option.some.injEq,List.tail_cons] at hhd htl;rw [hrec G₁ hG₁,hrec G₂ hG₂,hhd,htl]
    · intro q hq;rcases Finset.mem_filter.mp hq with ⟨hqD,hq0⟩;rcases _k.mp hqD with ⟨hqperm,hqD'⟩;have hqpr:=(_c q).mp hqperm;have qa:q=q[0]! :: q.drop 1:=by
        have h:=_e (l:=q) (k:=0) (by omega)
        simpa only [take_zero,nil_append,singleton_append] using h
      set G:=q[0]! :: (b+1) :: q.drop 1;have qj:G.length=b+2:=by simp [G,hqpr.1]
      refine ⟨G,?_,?_⟩
      · rw [_5,_w];have qc:G.Perm (List.range (1+b+1)):=by
          have h1:G.Perm ((b+1) :: q):=by
            dsimp only [G];have hsw:(q[0]! :: (b+1) :: q.drop 1).Perm ((b+1) :: q[0]! :: q.drop 1):=List.Perm.swap _ _ _
            rwa [← qa] at hsw
          refine h1.trans ?_;rw [show 1+b+1=b+1+1 by omega,List.range_succ];exact (List.Perm.cons (b+1) hqperm).trans (List.perm_append_singleton (b+1) (List.range (b+1))).symm
        have hGD:InD G:=by
          have hget:∀ u,u < G.length→u≠1→G[u]! =q[if u=0 then 0 else u - 1]!:=by
            intro u hu hu1;rcases Nat.eq_zero_or_pos u with rfl | hupos
            · simp [G]
            · obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hupos.ne';have qk:0 < r:=by omega
              obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero qk.ne';rw [qj] at hu;simp only [if_neg (Nat.succ_ne_zero _)];rw [_a (by rw [qj];omega)];dsimp only [G]
              rw [List.getElem_cons_succ,List.getElem_cons_succ,getElem_drop,
                _a (by omega)]
              congr 1;omega
          have qe:∀ x ∈ q,x < b+1:=fun x hx=>hqpr.2.2 x hx;refine ⟨?_,?_⟩
          · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qj] at ht;have qn:i≠1:=by
              intro rfl;have hvt:G[t]! < b+1:=by
                rw [hget t (by omega) (by omega),_a (by rw [hqpr.1];split_ifs <;> omega)]
                exact qe _ (getElem_mem _)
              have hv1:G[1]! =b+1:=by simp [G]
              rw [hv1] at h2;omega
            have qo:j≠1:=by
              intro rfl;have hv1:G[1]! =b+1:=by simp [G]
              have hvi:G[i]! < b+1:=by
                rw [hget i (by omega) (by omega),_a (by rw [hqpr.1];split_ifs <;> omega)]
                exact qe _ (getElem_mem _)
              rw [hv1] at h1;omega
            have qp:k≠1:=by omega
            have qm:t≠1:=by omega
            apply hqD'.1 (if i=0 then 0 else i - 1) (if j=0 then 0 else j - 1)
              (if k=0 then 0 else k - 1) (if t=0 then 0 else t - 1)
              (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
              (by rw [hqpr.1];split_ifs <;> omega)
            rw [hget j (by omega) qo,hget i (by omega) qn] at h1;rw [hget i (by omega) qn,hget t (by omega) qm] at h2;rw [hget t (by omega) qm,hget k (by omega) qp] at h3;exact ⟨h1,h2,h3⟩
          · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qj] at hi₆;have hne1:i₁≠1:=by
              intro rfl;have hv1:G[1]! =b+1:=by simp [G]
              have hv5:G[i₅]! < b+1:=by
                rw [hget i₅ (by omega) (by omega),_a (by rw [hqpr.1];split_ifs <;> omega)]
                exact qe _ (getElem_mem _)
              rw [hv1] at h2;omega
            have hne2:i₂≠1:=by
              intro rfl;have hv1:G[1]! =b+1:=by simp [G]
              have hv6:G[i₆]! < b+1:=by
                rw [hget i₆ (by omega) (by omega),_a (by rw [hqpr.1];split_ifs <;> omega)]
                exact qe _ (getElem_mem _)
              rw [hv1] at h4;omega
            have hne3:i₃≠1:=by omega
            have hne4:i₄≠1:=by omega
            have hne5:i₅≠1:=by omega
            have hne6:i₆≠1:=by omega
            apply hqD'.2 (if i₁=0 then 0 else i₁ - 1) (if i₂=0 then 0 else i₂ - 1)
              (if i₃=0 then 0 else i₃ - 1) (if i₄=0 then 0 else i₄ - 1)
              (if i₅=0 then 0 else i₅ - 1) (if i₆=0 then 0 else i₆ - 1)
              (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
              (by split_ifs <;> omega) (by split_ifs <;> omega)
              (by rw [hqpr.1];split_ifs <;> omega)
            rw [hget i₄ (by omega) hne4,hget i₁ (by omega) hne1] at h1;rw [hget i₁ (by omega) hne1,hget i₅ (by omega) hne5] at h2;rw [hget i₅ (by omega) hne5,hget i₂ (by omega) hne2] at h3;rw [hget i₂ (by omega) hne2,hget i₆ (by omega) hne6] at h4;rw [hget i₆ (by omega) hne6,hget i₃ (by omega) hne3] at h5;exact ⟨h1,h2,h3,h4,h5⟩
        have h0in:0 ∈ q.drop 1:=by
          have h0q:0 ∈ q:=hqperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qa] at h0q;rcases mem_cons.mp h0q with h | h
          · exact absurd h.symm hq0
          · exact h
        refine ⟨⟨qc,hGD,by simp [G];omega,by simp [G,_ar]⟩,?_⟩
        simpa [G] using h0in
      · dsimp only [G];have h0:(q[0]! :: (b+1) :: q.drop 1)[0]! =q[0]!:=rfl;have hd:(q[0]! :: (b+1) :: q.drop 1).drop 2=q.drop 1:=rfl;rw [h0,hd,← qa]
    · intro G hG;rcases _5.mp hG with ⟨hGE,h0B⟩;rcases _w.mp hGE with ⟨qc,_,hGmax,_⟩;have hGpr:=(_c G).mp qc;have qd:G[1]! =b+1:=by omega
      set q:=G[0]! :: G.drop 2;have qi:G=G[0]! :: (b+1) :: G.drop 2:=by
        have h1:=_e (l:=G) (k:=1) (by omega);rw [qd] at h1;have ht1:G.take 1=[G[0]!]:=by
          have h0:=_e (l:=G.take 1) (k:=0) (by simp [hGpr.1]);rw [take_zero,drop_eq_nil_of_le (by simp [hGpr.1])] at h0;simp only [nil_append,append_nil] at h0;rw [_a (by simp [hGpr.1]),getElem_take,← _a (by omega:0 < G.length)] at h0;exact h0
        rw [ht1] at h1;simpa using h1
      have qh:q.Perm (List.range (b+1)):=by
        have h1:G.Perm ((b+1) :: q):=by rw [qi];exact List.Perm.swap _ _ _
        have h2:((b+1) :: q).Perm ((b+1) :: List.range (b+1)) :=
          h1.symm.trans (qc.trans (by
            rw [show 1+b+1=b+1+1 by omega,List.range_succ]
            exact List.perm_append_singleton (b+1) (List.range (b+1))))
        exact (List.perm_cons (b+1)).mp h2
      have hqpr:=(_c q).mp qh;have hinv:_r G=insert (b+1) (_r q):=by
        ext x;simp only [_t,Finset.mem_insert];have hget:∀ u,u < G.length→u≠1→G[u]! =q[if u=0 then 0 else u - 1]!:=by
          intro u hu hu1;rcases Nat.eq_zero_or_pos u with rfl | hupos
          · simp [q]
          · obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hupos.ne';have qk:0 < r:=by omega
            obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero qk.ne';rw [hGpr.1] at hu;simp only [if_neg (Nat.succ_ne_zero _)];have h1:G[s.succ.succ]! =(G.drop 2)[s]!:=by
              rw [_a (by rw [hGpr.1];omega),_a (by simp [hGpr.1];omega),
                getElem_drop]
              congr 1;omega
            have h2:q[s.succ.succ - 1]! =(G.drop 2)[s]!:=by
              have hsub:s.succ.succ - 1=s+1:=by omega
              rw [hsub];dsimp only [q]
              rw [_a (by simp [hGpr.1];omega),List.getElem_cons_succ,
                ← _a (by simp [hGpr.1];omega)]
            rw [h1,h2]
        constructor
        · rintro ⟨i,j,hij,hj,hix,hjx⟩;rcases eq_or_ne i 1 with rfl | hi1
          · left;rw [qd] at hix;exact hix.symm
          · right;have hj1:j≠1:=by
              intro rfl;rw [qd] at hjx;have hi_lt:G[i]! < b+1:=by
                rw [hget i (by omega) hi1,_a (by rw [hqpr.1];rw [hGpr.1] at hj;split_ifs <;> omega)]
                exact hqpr.2.2 _ (getElem_mem _)
              omega
            refine ⟨if i=0 then 0 else i - 1,if j=0 then 0 else j - 1,
              by split_ifs <;> omega,by rw [hqpr.1];rw [hGpr.1] at hj;split_ifs <;> omega,?_,?_⟩
            · rw [← hget i (by omega) hi1];exact hix
            · rw [← hget j hj hj1];exact hjx
        · rintro (rfl | ⟨i,j,hij,hj,hix,hjx⟩)
          · refine ⟨1,2,by omega,by omega,qd,?_⟩;rw [hget 2 (by omega) (by decide),if_neg (by decide)];have ql:q[1]! ∈ q:=by
              rw [_a (by rw [hqpr.1];omega)];exact getElem_mem _
            exact hqpr.2.2 _ ql
          · have hri:(if (if i=0 then 0 else i+1)=0 then 0 else (if i=0 then 0 else i+1) - 1)=i:=by
              by_cases hi:i=0 <;> simp [hi]
            have hrj:(if (if j=0 then 0 else j+1)=0 then 0 else (if j=0 then 0 else j+1) - 1)=j:=by
              by_cases hj0:j=0 <;> simp [hj0]
            refine ⟨if i=0 then 0 else i+1,if j=0 then 0 else j+1,
              by split_ifs <;> omega,by rw [hGpr.1];rw [hqpr.1] at hj;split_ifs <;> omega,?_,?_⟩
            · rw [hget (if i=0 then 0 else i+1) (by rw [hGpr.1];rw [hqpr.1] at hj;split_ifs <;> omega)
                (by split_ifs <;> omega),hri]
              exact hix
            · rw [hget (if j=0 then 0 else j+1) (by rw [hGpr.1];rw [hqpr.1] at hj;split_ifs <;> omega)
                (by split_ifs <;> omega),hrj]
              exact hjx
      have hqne:(_r q).Nonempty:=by
        have hne0:G[0]!≠0:=by
          intro h0;have hnd:=hGpr.2.1;rw [qi] at hnd;exact (nodup_cons.mp hnd).1 (by simp [h0,h0B])
        change 0 ∈ G.drop 2 at h0B;rcases getElem_of_mem h0B with ⟨t,ht,ht0⟩;have hql:q.length=b+1:=hqpr.1;have htl:(G.drop 2).length=b:=by simp [hGpr.1]
        refine ⟨G[0]!,_t.mpr ⟨0,t+1,by omega,by omega,by simp [q],?_⟩⟩;rw [_a (by omega)];simp only [q,List.getElem_cons_succ,ht0];omega
      have hGne:(_r G).Nonempty:=⟨b+1,by rw [hinv];simp⟩;have hlow:low G=low q:=by
        unfold low;rw [dif_pos hGne,dif_pos hqne];apply le_antisymm
        · exact Finset.min'_le _ _ (by rw [hinv];exact Finset.mem_insert_of_mem (Finset.min'_mem _ hqne))
        · have hmem:(_r G).min' hGne ∈ insert (b+1) (_r q):=by rw [← hinv];exact Finset.min'_mem _ hGne
          rcases Finset.mem_insert.mp hmem with heq | hmemq
          · rw [heq];have:=_az qh hqne;unfold low at this;rw [dif_pos hqne] at this;omega
          · exact Finset.min'_le _ _ hmemq
      rw [hlow]
  rw [hbij];have qr:HPoly (b+1) =
      (∑ q ∈ (_A (b+1)).filter (fun q=>q[0]!≠0),Polynomial.X ^ (low q)) +
      (∑ q ∈ (_A (b+1)).filter (fun q=>q[0]! =0),Polynomial.X ^ (low q)):=by
    unfold HPoly;rw [← Finset.sum_filter_add_sum_filter_not (_A (b+1)) (fun q=>q[0]!≠0)];congr 1;apply sum_congr _ fun _ _=>rfl;ext q;simp
  have qs:∑ q ∈ (_A (b+1)).filter (fun q=>q[0]! =0),Polynomial.X ^ (low q) =
      Polynomial.X*HPoly b:=by
    unfold HPoly;rw [Finset.mul_sum];refine Finset.sum_bij (fun q _=>(q.drop 1).map (· - 1)) ?_ ?_ ?_ ?_
    · intro q hq;rcases Finset.mem_filter.mp hq with ⟨hqD,hq0⟩;rcases _k.mp hqD with ⟨hqperm,hqD'⟩;have hqpr:=(_c q).mp hqperm;have qa:q=0 :: q.drop 1:=by
        have h:=_e (l:=q) (k:=0) (by omega);rw [hq0] at h
        simpa only [take_zero,nil_append,singleton_append] using h
      have qb:∀ x ∈ q.drop 1,1 ≤ x:=by
        intro x hx;by_contra h0;have hnd:=hqpr.2.1;rw [qa] at hnd;exact (nodup_cons.mp hnd).1 (by rwa [show x=0 by omega] at hx)
      rw [_k];refine ⟨?_,?_⟩
      · have h1:(0 :: q.drop 1).Perm (0 :: (List.range b).map (·+1)):=by
          rw [← qa];have hrb:List.range (b+1)=0 :: (List.range b).map (·+1):=by
            rw [show b+1=1+b by omega,List.range_add];simp [add_comm]
          rwa [← hrb]
        have h2:=((List.perm_cons 0).mp h1).map (· - 1);have hl:((List.range b).map (·+1)).map (· - 1)=List.range b:=by
          rw [map_map];conv_rhs=>rw [← map_id' (List.range b)]
          exact map_congr_left fun x _=>by simp
        rwa [hl] at h2
      · rw [_K]
        · exact hqD'.sublist (List.drop_sublist 1 q)
        · intro x hx y hy;have:=qb x hx;have:=qb y hy;omega
    · intro q₁ hq₁ q₂ hq₂ heq;have hrec:∀ q ∈ (_A (b+1)).filter (fun q=>q[0]! =0),
          q=0 :: ((q.drop 1).map (· - 1)).map (·+1):=fun q hq=>by
        rcases Finset.mem_filter.mp hq with ⟨hqD,hq0⟩;have hqpr:=(_c q).mp (_k.mp hqD).1;have qa:q=0 :: q.drop 1:=by
          have h:=_e (l:=q) (k:=0) (by omega);rw [hq0] at h
          simpa only [take_zero,nil_append,singleton_append] using h
        have qb:∀ x ∈ q.drop 1,1 ≤ x:=by
          intro x hx;by_contra h0;have hnd:=hqpr.2.1;rw [qa] at hnd;exact (nodup_cons.mp hnd).1 (by rwa [show x=0 by omega] at hx)
        conv_lhs=>rw [qa]
        congr 1;rw [map_map]
        conv_lhs=>rw [← map_id' (q.drop 1)]
        exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply];have:=qb x hx;omega).symm
      rw [hrec q₁ hq₁,hrec q₂ hq₂,heq]
    · intro l hl;have qf:=_ay (j:=1) hl;rw [show 1+b=b+1 by omega] at qf;refine ⟨List.range 1++l.map (·+1),?_,?_⟩
      · rw [Finset.mem_filter];exact ⟨qf.1,by simp⟩
      · simp only [List.range_one,singleton_append,drop_succ_cons,drop_zero,map_map]
        conv_rhs=>rw [← map_id' l]
        exact map_congr_left fun x _=>by simp
    · intro q hq;rcases Finset.mem_filter.mp hq with ⟨hqD,hq0⟩;rcases _k.mp hqD with ⟨hqperm,hqD'⟩;have hqpr:=(_c q).mp hqperm;have qa:q=0 :: q.drop 1:=by
        have h:=_e (l:=q) (k:=0) (by omega);rw [hq0] at h
        simpa only [take_zero,nil_append,singleton_append] using h
      have qb:∀ x ∈ q.drop 1,1 ≤ x:=by
        intro x hx;by_contra h0;have hnd:=hqpr.2.1;rw [qa] at hnd;exact (nodup_cons.mp hnd).1 (by rwa [show x=0 by omega] at hx)
      set l:=(q.drop 1).map (· - 1);have qq:q=List.range 1++l.map (·+1):=by
        simp only [List.range_one,singleton_append,l,map_map]
        conv_lhs=>rw [qa]
        congr 1;conv_lhs=>rw [← map_id' (q.drop 1)]
        exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply];have:=qb x hx;omega).symm
      have hlD:l ∈ _A b:=by
        rw [_k];refine ⟨?_,?_⟩
        · have h1:(0 :: q.drop 1).Perm (0 :: (List.range b).map (·+1)):=by
            rw [← qa];have hrb:List.range (b+1)=0 :: (List.range b).map (·+1):=by
              rw [show b+1=1+b by omega,List.range_add];simp [add_comm]
            rwa [← hrb]
          have h2:=((List.perm_cons 0).mp h1).map (· - 1);have hl':((List.range b).map (·+1)).map (· - 1)=List.range b:=by
            rw [map_map];conv_rhs=>rw [← map_id' (List.range b)]
            exact map_congr_left fun x _=>by simp
          rwa [hl'] at h2
        · dsimp only [l];rw [_K]
          · exact hqD'.sublist (List.drop_sublist 1 q)
          · intro x hx y hy;have:=qb x hx;have:=qb y hy;omega
      have qf:=_ay (j:=1) hlD;rw [← qq] at qf;rw [qf.2,pow_add,pow_one]
  linear_combination -qr - qs
end LowAndGluing
section SmallBigAndBase
def _bH (b a:ℕ):Finset (List ℕ) :=
  (_A (a+b)).filter fun T =>
    1 ≤ a∧T[0]! < a∧T.filter (fun x=>decide (a ≤ x))=(List.range b).map (·+a)
noncomputable def SPoly (b a:ℕ):Polynomial ℚ :=
  ∑ T ∈ _bH b a,Polynomial.X ^ (low (T.filter (fun x=>decide (x < a))))
def _aa (l b k:ℕ):Finset (List ℕ) :=
  (_A (l+k+b+2)).filter fun ζ =>
    1 ≤ l∧ζ[0]! =1∧ζ[l]! =l+k+b+1∧_ar (ζ.take l) ∧
      ζ[l+1+k]! =0∧_ar (ζ.drop (l+2+k))
def _Y (l b k:ℕ):Finset (List ℕ) :=
  (_aa (l+1) b k).filter fun ζ =>
    1 ≤ b∧ζ[l+k+b+2]! =l+k+b+1
def _aq (s c h:ℕ):Finset (List ℕ) :=
  (_A (s+h+1)).filter fun p =>
    p[s]! =s+h∧_ar (p.take s)∧(∀ x ∈ p.take s,c ≤ x) ∧
      ((h=0∧c=0) ∨
        (c < h∧c ≤ p[s+h]!∧(p.drop (s+1)).filter (fun x=>decide (x < c))=List.range c))
lemma _bB {b a:ℕ} {T:List ℕ} :
    T ∈ _bH b a ↔
      T.Perm (List.range (a+b))∧InD T∧1 ≤ a∧T[0]! < a ∧
        T.filter (fun x=>decide (a ≤ x))=(List.range b).map (·+a):=by
  simp [_bH,_k,and_assoc]
lemma _y {l b k:ℕ} {ζ:List ℕ} :
    ζ ∈ _aa l b k ↔
      ζ.Perm (List.range (l+k+b+2))∧InD ζ∧1 ≤ l∧ζ[0]! =1 ∧
        ζ[l]! =l+k+b+1∧_ar (ζ.take l) ∧
        ζ[l+1+k]! =0∧_ar (ζ.drop (l+2+k)):=by
  simp [_aa,_k,and_assoc]
lemma _W {l b k:ℕ} {ζ:List ℕ} :
    ζ ∈ _Y l b k ↔
      ζ ∈ _aa (l+1) b k∧1 ≤ b∧ζ[l+k+b+2]! =l+k+b+1:=by
  simp [_Y]
lemma _au {s c h:ℕ} {p:List ℕ} :
    p ∈ _aq s c h ↔
      p.Perm (List.range (s+h+1))∧InD p∧p[s]! =s+h∧_ar (p.take s) ∧
        (∀ x ∈ p.take s,c ≤ x) ∧
        ((h=0∧c=0) ∨
          (c < h∧c ≤ p[s+h]!∧(p.drop (s+1)).filter (fun x=>decide (x < c))=List.range c)):=by
  simp [_aq,_k,and_assoc]
def _an (p:List ℕ):List ℕ :=
  p.reverse.map (fun x=>p.length - 1 - x)
lemma _ab (p:List ℕ):(_an p).length=p.length:=by
  simp [_an]
lemma _n {p:List ℕ} {i:ℕ} (hi:i < p.length) :
    (_an p)[i]! =p.length - 1 - p[p.length - 1 - i]!:=by
  dsimp only [_an];rw [_a (by simp;exact hi),getElem_map,getElem_reverse,_a (by omega)]
lemma _aR {n:ℕ} {p:List ℕ} (hp:p.Perm (List.range n)) :
    (_an p).Perm (List.range n):=by
  have hpr:=(_c p).mp hp;rw [_c];refine ⟨by rw [_ab,hpr.1],?_,?_⟩
  · dsimp only [_an];refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr hpr.2.1);intro x hx y hy hxy;have hx':x < p.length:=by rw [hpr.1];exact hpr.2.2 x (mem_reverse.mp hx)
    have hy':y < p.length:=by rw [hpr.1];exact hpr.2.2 y (mem_reverse.mp hy)
    omega
  · intro y hy;rcases mem_map.mp hy with ⟨x,hx,rfl⟩;have hx':x < n:=hpr.2.2 x (mem_reverse.mp hx);omega
lemma _bk {n:ℕ} {p:List ℕ} (hp:p.Perm (List.range n)) :
    _an (_an p)=p:=by
  have hpr:=(_c p).mp hp;apply List.ext_getElem
  · simp [_ab]
  · intro i hi₁ hi₂;have hi:i < p.length:=hi₂
    rw [← _a hi₁,_n (by rw [_ab];exact hi),
      _ab,_n (by omega),
      show p.length - 1 - (p.length - 1 - i)=i by omega,_a hi]
    have hlt:p[i] < p.length:=by rw [hpr.1];exact hpr.2.2 _ (getElem_mem hi)
    omega
lemma InD.revComp_of_perm {n:ℕ} {p:List ℕ} (hp:p.Perm (List.range n)) (hD:InD p) :
    InD (_an p):=by
  have hpr:=(_c p).mp hp;have hlt:∀ u,u < p.length→p[u]! < p.length:=fun u hu=>by
    rw [_a hu,hpr.1];exact hpr.2.2 _ (getElem_mem hu)
  constructor
  · intro i j k t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [_ab] at ht;rw [_n (by omega),_n (by omega)] at h1;rw [_n (by omega),_n (by omega)] at h2;rw [_n (by omega),_n (by omega)] at h3;have:=hlt (p.length - 1 - i) (by omega);have:=hlt (p.length - 1 - j) (by omega);have:=hlt (p.length - 1 - k) (by omega);have:=hlt (p.length - 1 - t) (by omega);exact hD.1 (p.length - 1 - t) (p.length - 1 - k) (p.length - 1 - j) (p.length - 1 - i)
      (by omega) (by omega) (by omega) (by omega) ⟨by omega,by omega,by omega⟩
  · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [_ab] at hi₆;rw [_n (by omega),_n (by omega)] at h1;rw [_n (by omega),_n (by omega)] at h2;rw [_n (by omega),_n (by omega)] at h3;rw [_n (by omega),_n (by omega)] at h4;rw [_n (by omega),_n (by omega)] at h5;have:=hlt (p.length - 1 - i₁) (by omega);have:=hlt (p.length - 1 - i₂) (by omega);have:=hlt (p.length - 1 - i₃) (by omega);have:=hlt (p.length - 1 - i₄) (by omega);have:=hlt (p.length - 1 - i₅) (by omega);have:=hlt (p.length - 1 - i₆) (by omega);exact hD.2 (p.length - 1 - i₆) (p.length - 1 - i₅) (p.length - 1 - i₄)
      (p.length - 1 - i₃) (p.length - 1 - i₂) (p.length - 1 - i₁)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨by omega,by omega,by omega,by omega,by omega⟩
lemma _bW {n:ℕ} {p:List ℕ} (hp:p.Perm (List.range n)) :
    InD (_an p)↔InD p :=
  ⟨fun h=>by simpa [_bk hp] using h.revComp_of_perm (_aR hp),
    fun h=>h.revComp_of_perm hp⟩
lemma SPoly_zero {a:ℕ} (ha:1 ≤ a):SPoly 0 a=HPoly a:=by
  unfold SPoly HPoly;have hS:_bH 0 a=_A a:=by
    ext T;simp only [_bB,_k,add_zero,List.range_zero,List.map_nil];constructor
    · rintro ⟨h1,h2,_⟩;exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩;have hpr:=(_c T).mp h1;refine ⟨h1,h2,ha,?_,?_⟩
      · rw [_a (by omega)];exact hpr.2.2 _ (getElem_mem (by omega))
      · exact filter_eq_nil_iff.mpr fun x hx=>by
          have:=hpr.2.2 x hx;simp;omega
  rw [hS];refine sum_congr rfl fun T hT=>?_;have hpr:=(_c T).mp (_k.mp hT).1;have qa:T.filter (fun x=>decide (x < a))=T :=
    filter_eq_self.mpr fun x hx=>decide_eq_true (hpr.2.2 x hx)
  rw [qa]
lemma _b3 {l:ℕ} (hl:1 ≤ l):(_aa l 0 0).card=1:=by
  set p0:List ℕ:=(List.range l).map (·+1)++[l+1,0];have qc:p0.length=l+2:=by simp [p0]
  have qf:p0.Perm (List.range (l+2)):=by
    rw [_c];refine ⟨qc,?_,?_⟩
    · dsimp only [p0];rw [nodup_append];refine ⟨List.Nodup.map (fun _ _ h=>by omega) List.nodup_range,by simp,?_⟩;intro x hx y hy;rcases mem_map.mp hx with ⟨a,ha,rfl⟩;have ha':=List.mem_range.mp ha;simp only [mem_cons,List.not_mem_nil,or_false] at hy;omega
    · intro x hx;rcases mem_append.mp hx with h1 | h2
      · rcases mem_map.mp h1 with ⟨a,ha,rfl⟩;have:=List.mem_range.mp ha;omega
      · simp only [mem_cons,List.not_mem_nil,or_false] at h2;omega
  have qb:∀ u,u < l+1→p0[u]! =u+1:=fun u hu=>by
    dsimp only [p0];rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
    · rw [_b (by simp;omega),_a (by simp;omega),
        getElem_map,getElem_range]
    · rw [_d (by simp) (by simp),length_map,length_range,
        Nat.sub_self];simp
  have qk:InD p0:=by
    constructor
    · intro i j k t hij hjk hkt ht ⟨h1,_,_⟩;rw [qc] at ht;have hj':j < l+1:=by omega
      rw [qb i (by omega),qb j hj'] at h1;omega
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,_,_,_,_⟩;rw [qc] at hi₆;have h4':i₄ < l+1:=by omega
      rw [qb i₁ (by omega),qb i₄ h4'] at h1;omega
  have qj:_aa l 0 0={p0}:=by
    ext ζ;simp only [Finset.mem_singleton,_y,add_zero];constructor
    · rintro ⟨hperm,_,_,_,hmax,hinc,hzero,_⟩;have hpr:=(_c ζ).mp hperm;have qh:ζ=ζ.take l++[l+1,0]:=by
        have h1:=_e (l:=ζ) (k:=l) (by omega);rw [hmax] at h1;have h2:ζ.drop (l+1)=[0]:=by
          have hd:=_e (l:=ζ.drop (l+1)) (k:=0) (by simp [hpr.1]);have ql:(ζ.drop (l+1)).drop (0+1)=[]:=drop_eq_nil_of_le (by simp [hpr.1]);rw [take_zero,ql,nil_append,append_nil] at hd;rw [_a (by simp [hpr.1]),getElem_drop,← _a (by omega)] at hd
          simpa [hzero] using hd
        rw [h2] at h1;simpa [append_assoc] using h1
      have qa:∀ x ∈ ζ.take l,1 ≤ x∧x < l+1:=fun x hx=>by
        have hlt:=hpr.2.2 x (List.mem_of_mem_take hx);have hnd:=hpr.2.1;rw [qh,nodup_append] at hnd;have hne1:x≠l+1:=hnd.2.2 x hx (l+1) (by simp);have hne0:x≠0:=hnd.2.2 x hx 0 (by simp);omega
      have qd:((ζ.take l).map (· - 1)).Perm (List.range l):=by
        rw [_c];refine ⟨by simp [hpr.1],?_,?_⟩
        · refine List.Nodup.map_on ?_ (hpr.2.1.sublist (List.take_sublist l ζ));intro x hx y hy hxy;have:=qa x hx;have:=qa y hy;omega
        · intro y hy;rcases mem_map.mp hy with ⟨x,hx,rfl⟩;have:=qa x hx;omega
      have qe:_ar ((ζ.take l).map (· - 1)):=by
        rw [_j];intro i j hij hj;rw [length_map] at hj
        rw [_a (by rw [length_map];omega),getElem_map,
          _a (by rw [length_map];omega),getElem_map]
        have hlt:=hinc.getElem_lt hij hj;have hi:=qa _ (getElem_mem (by omega:i < (ζ.take l).length));have hj':=qa _ (getElem_mem hj);omega
      have qi:(ζ.take l).map (· - 1)=List.range l:=qe.eq_range qd;have qg:ζ.take l=(List.range l).map (·+1):=by
        rw [← qi,map_map]
        conv_lhs=>rw [← map_id' (ζ.take l)]
        exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply];have:=qa x hx;omega).symm
      rw [qh,qg]
    · rintro rfl;refine ⟨qf,qk,hl,qb 0 (by omega),qb l (by omega),?_,?_,?_⟩
      · rw [_j];intro i j hij hj;have hlen:(p0.take l).length=l:=by simp [qc]
        rw [hlen] at hj
        rw [_a (l:=p0.take l) (by omega),getElem_take,
          ← _a (l:=p0) (by omega),qb i (by omega)]
        rw [_a (l:=p0.take l) (by omega),getElem_take,
          ← _a (l:=p0) (by omega),qb j (by omega)]
        omega
      · dsimp only [p0];rw [_d (by simp) (by simp)];simp
      · have:p0.drop (l+2)=[]:=drop_eq_nil_of_le (by omega);rw [this];exact List.Pairwise.nil
  rw [qj];simp
lemma _bF {l k:ℕ} (hl:1 ≤ l) (hk:1 ≤ k) :
    (_aa l 0 k).card=(_aj (l - 1) k).card:=by
  refine Finset.card_bij (fun ζ _=>((ζ.drop 1).take (l+k)).map (· - 2)) ?_ ?_ ?_
  · intro ζ hζ;rcases _y.mp hζ with ⟨hperm,hD,_,h0,hmax,hinc,hzero,_⟩;have hpr:=(_c ζ).mp hperm;have hlen:ζ.length=l+k+2:=by omega
    have qe:ζ=[1]++(ζ.drop 1).take (l+k)++[0]:=by
      have h1:=_e (l:=ζ) (k:=0) (by omega);rw [h0,take_zero,nil_append] at h1;have h2:=_e (l:=ζ.drop 1) (k:=l+k) (by simp [hlen]);have hget:(ζ.drop 1)[l+k]! =0:=by
        rw [_a (by simp [hlen]),getElem_drop,← _a (by omega)]
        simpa [show 1+(l+k)=l+1+k by omega] using hzero
      have qi:(ζ.drop 1).drop (l+k+1)=[]:=drop_eq_nil_of_le (by simp [hlen]);rw [hget,qi,append_nil] at h2
      conv_lhs=>rw [h1,h2]
      simp
    set mid:=(ζ.drop 1).take (l+k);have qd:mid.length=l+k:=by simp [mid,hlen]
    have qa:∀ x ∈ mid,2 ≤ x∧x < l+k+2:=fun x hx=>by
      have hmem:x ∈ ζ:=List.mem_of_mem_drop (List.mem_of_mem_take hx);have hlt:x < l+k+2:=by have:=hpr.2.2 x hmem;omega
      have hnd:=hpr.2.1;rw [qe] at hnd;have hne1:x≠1:=by
        intro rfl;have:=(nodup_append.mp hnd).1;have:=(nodup_append.mp this).2.2 1 (by simp) 1 hx;exact this rfl
      have hne0:x≠0:=by
        intro rfl;have:=(nodup_append.mp hnd).2.2 0 (by simp [hx]) 0 (by simp);exact this rfl
      omega
    have qc:∀ u,u < l+k→mid[u]! =ζ[u+1]!:=fun u hu=>by
      rw [_a (by omega),_a (by omega)];simp only [mid,getElem_take,getElem_drop];congr 1;omega
    rw [_w];refine ⟨?_,?_,?_,?_⟩
    · rw [_c];refine ⟨by simp [qd];omega,?_,?_⟩
      · refine List.Nodup.map_on ?_ ((hpr.2.1.sublist (List.drop_sublist 1 ζ)).sublist (List.take_sublist _ _));intro x hx y hy hxy;have:=qa x hx;have:=qa y hy;omega
      · intro y hy;rcases mem_map.mp hy with ⟨x,hx,rfl⟩;have:=qa x hx;omega
    · rw [_K]
      · exact (hD.sublist (List.drop_sublist 1 ζ)).sublist (List.take_sublist _ _)
      · intro x hx y hy;have:=qa x hx;have:=qa y hy;omega
    · rw [_a (by simp [qd];omega),getElem_map,
        ← _a (by omega:l - 1 < mid.length),qc (l - 1) (by omega),
        show l - 1+1=l by omega,hmax]
      omega
    · rw [_j];intro i j hij hj;have qf:((mid.map (· - 2)).take (l - 1)).length=l - 1:=by simp [qd];omega
      rw [qf] at hj
      rw [_a (l:=(mid.map (· - 2)).take (l - 1)) (by omega),getElem_take,
        getElem_map,← _a (l:=mid) (by omega),qc i (by omega)]
      rw [_a (l:=(mid.map (· - 2)).take (l - 1)) (by omega),getElem_take,
        getElem_map,← _a (l:=mid) (by omega),qc j (by omega)]
      have hi1:i+1 < (ζ.take l).length:=by simp [hlen];omega
      have hj1:j+1 < (ζ.take l).length:=by simp [hlen];omega
      have hlt:=hinc.getElem_bang_lt (i:=i+1) (j:=j+1) (by omega) hj1;rw [_a (l:=ζ.take l) hi1,getElem_take,← _a (l:=ζ) (by omega)] at hlt;rw [_a (l:=ζ.take l) hj1,getElem_take,← _a (l:=ζ) (by omega)] at hlt;have hgei:=qa (mid[i]'(by omega)) (getElem_mem _);rw [← _a (by omega),qc i (by omega)] at hgei;omega
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq;have hrec:∀ ζ ∈ _aa l 0 k,
        ζ=[1]++(((ζ.drop 1).take (l+k)).map (· - 2)).map (·+2)++[0]:=fun ζ hζ=>by
      rcases _y.mp hζ with ⟨hperm,_,_,h0,_,_,hzero,_⟩;have hpr:=(_c ζ).mp hperm;have hlen:ζ.length=l+k+2:=by omega
      have qe:ζ=[1]++(ζ.drop 1).take (l+k)++[0]:=by
        have h1:=_e (l:=ζ) (k:=0) (by omega);rw [h0,take_zero,nil_append] at h1;have h2:=_e (l:=ζ.drop 1) (k:=l+k) (by simp [hlen]);have hget:(ζ.drop 1)[l+k]! =0:=by
          rw [_a (by simp [hlen]),getElem_drop,← _a (by omega)]
          simpa [show 1+(l+k)=l+1+k by omega] using hzero
        have qi:(ζ.drop 1).drop (l+k+1)=[]:=drop_eq_nil_of_le (by simp [hlen]);rw [hget,qi,append_nil] at h2
        conv_lhs=>rw [h1,h2]
        simp
      have hge2:∀ x ∈ (ζ.drop 1).take (l+k),2 ≤ x:=fun x hx=>by
        have hnd:=hpr.2.1;rw [qe] at hnd;have hne1:x≠1:=by
          intro rfl;exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 1 (by simp) 1 hx rfl
        have hne0:x≠0:=by
          intro rfl;exact (nodup_append.mp hnd).2.2 0 (List.mem_append_right _ hx) 0 (by simp) rfl
        omega
      conv_lhs=>rw [qe]
      congr 1;congr 1;rw [map_map]
      conv_lhs=>rw [← map_id' ((ζ.drop 1).take (l+k))]
      exact (map_congr_left fun x hx=>by dsimp only [Function.comp_apply];have:=hge2 x hx;omega).symm
    rw [hrec ζ₁ hζ₁,hrec ζ₂ hζ₂,heq]
  · intro q hq;rcases _w.mp hq with ⟨hqperm,hqD,hqmax,hqinc⟩;have hqpr:=(_c q).mp hqperm;have qb:q.length=l+k:=by omega
    set ζ:=[1]++q.map (·+2)++[0];have hζlen:ζ.length=l+k+2:=by simp [ζ,qb]
    have hζget_mid:∀ u,u < l+k→ζ[u+1]! =q[u]!+2:=fun u hu=>by
      dsimp only [ζ]
      rw [_b (by simp [qb];omega),
        _d (by simp) (by simp [qb];omega)]
      simp only [length_singleton,Nat.add_sub_cancel];rw [_a (by simp [qb];omega),getElem_map,_a (by omega)]
    have hζ_zero:ζ[l+1+k]! =0:=by
      dsimp only [ζ]
      rw [_d (by rw [length_append,length_singleton,length_map,qb];omega)
        (by rw [length_append,length_append,length_singleton,length_map,length_singleton,qb];omega)]
      rw [length_append,length_singleton,length_map,qb,
        show l+1+k - (1+(l+k))=0 by omega]
      rfl
    have hζ_0:ζ[0]! =1:=by simp [ζ]
    have hζ_ge2:∀ u,1 ≤ u→u < l+k+1→2 ≤ ζ[u]!:=fun u hu1 hu2=>by
      rw [show u=(u - 1)+1 by omega,hζget_mid (u - 1) (by omega)];omega
    refine ⟨ζ,?_,?_⟩
    · rw [_y];refine ⟨?_,?_,hl,hζ_0,?_,?_,hζ_zero,?_⟩
      · rw [_c];refine ⟨by omega,?_,?_⟩
        · dsimp only [ζ];rw [nodup_append,nodup_append];refine ⟨⟨by simp,List.Nodup.map (fun _ _ h=>by omega) hqpr.2.1,?_⟩,by simp,?_⟩
          · intro x hx y hy;simp only [mem_singleton] at hx;subst hx;rcases mem_map.mp hy with ⟨a,_,rfl⟩;omega
          · intro x hx y hy;simp only [mem_singleton] at hy;subst hy;rcases mem_append.mp hx with h1 | h2
            · simp only [mem_singleton] at h1;omega
            · rcases mem_map.mp h2 with ⟨a,_,rfl⟩;omega
        · intro x hx;rcases mem_append.mp hx with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · simp only [mem_singleton] at h1a;omega
            · rcases mem_map.mp h1b with ⟨a,ha,rfl⟩;have:=hqpr.2.2 a ha;omega
          · simp only [mem_singleton] at h2;omega
      · constructor
        · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [hζlen] at ht;have hi_pos:1 ≤ i:=by
            by_contra hi0;have hi0':i=0:=by omega
            subst hi0';rw [hζ_0] at h1;have hj_last:j=l+1+k:=by
              by_contra hne;have:=hζ_ge2 j (by omega) (by omega);omega
            omega
          have ht_lt:t < l+1+k:=by
            by_contra hge;have hteq:t=l+1+k:=by omega
            subst hteq;rw [hζ_zero] at h2;omega
          have hi':=hζget_mid (i - 1) (by omega);have hj':=hζget_mid (j - 1) (by omega);have hk':=hζget_mid (k' - 1) (by omega);have ht':=hζget_mid (t - 1) (by omega);rw [show i - 1+1=i by omega] at hi';rw [show j - 1+1=j by omega] at hj';rw [show k' - 1+1=k' by omega] at hk';rw [show t - 1+1=t by omega] at ht';exact hqD.1 (i - 1) (j - 1) (k' - 1) (t - 1) (by omega) (by omega) (by omega) (by omega)
            ⟨by omega,by omega,by omega⟩
        · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [hζlen] at hi₆;have qg:1 ≤ i₁:=by
            by_contra h0;have h0':i₁=0:=by omega
            subst h0';rw [hζ_0] at h1;have h4_last:i₄=l+1+k:=by
              by_contra hne;have:=hζ_ge2 i₄ (by omega) (by omega);omega
            omega
          have qh:i₆ < l+1+k:=by
            by_contra hge;have heq:i₆=l+1+k:=by omega
            subst heq;rw [hζ_zero] at h4;omega
          have hg:∀ u,1 ≤ u→u < l+1+k→ζ[u]! =q[u - 1]!+2:=fun u hu1 hu2=>by
            simpa [show u - 1+1=u by omega] using hζget_mid (u - 1) (by omega)
          rw [hg i₁ qg (by omega),hg i₄ (by omega) (by omega)] at h1;rw [hg i₁ qg (by omega),hg i₅ (by omega) (by omega)] at h2;rw [hg i₅ (by omega) (by omega),hg i₂ (by omega) (by omega)] at h3;rw [hg i₂ (by omega) (by omega),hg i₆ (by omega) qh] at h4;rw [hg i₆ (by omega) qh,hg i₃ (by omega) (by omega)] at h5;exact hqD.2 (i₁ - 1) (i₂ - 1) (i₃ - 1) (i₄ - 1) (i₅ - 1) (i₆ - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            ⟨by omega,by omega,by omega,by omega,by omega⟩
      · have:=hζget_mid (l - 1) (by omega);rw [show l - 1+1=l by omega,hqmax] at this;omega
      · rw [_j];intro i j hij hj;have qf:(ζ.take l).length=l:=by simp [hζlen];omega
        rw [qf] at hj
        rw [_a (l:=ζ.take l) (by omega),getElem_take,
          ← _a (l:=ζ) (by omega)]
        rw [_a (l:=ζ.take l) (by omega),getElem_take,
          ← _a (l:=ζ) (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [hζ_0];have:=hζ_ge2 j (by omega) (by omega);omega
        · have hi':=hζget_mid (i - 1) (by omega);have hj':=hζget_mid (j - 1) (by omega);rw [show i - 1+1=i by omega] at hi';rw [show j - 1+1=j by omega] at hj';rw [hi',hj'];have hlt:=hqinc.getElem_bang_lt (i:=i - 1) (j:=j - 1) (by omega) (by simp [qb];omega)
          rw [_a (l:=q.take (l - 1)) (by simp [qb];omega),getElem_take,
            ← _a (l:=q) (by omega)] at hlt
          rw [_a (l:=q.take (l - 1)) (by simp [qb];omega),getElem_take,
            ← _a (l:=q) (by omega)] at hlt
          omega
      · have:ζ.drop (l+2+k)=[]:=drop_eq_nil_of_le (by omega);rw [this];exact List.Pairwise.nil
    · have hd:ζ.drop 1=q.map (·+2)++[0]:=by simp [ζ]
      rw [hd,take_append_of_le_length (by simp [qb]),take_of_length_le (by simp [qb]),
        map_map]
      conv_rhs=>rw [← map_id' q]
      exact map_congr_left fun x _=>by simp
lemma _dQ {l k:ℕ} (hl:1 ≤ l) :
    (_aa l 1 k).card=(_aj (l - 1) (k+1)).card:=by
  refine Finset.card_bij
    (fun ζ _=>(((ζ.drop 1).take (l+k))++[ζ[l+2+k]!]).map (· - 2)) ?_ ?_ ?_
  · intro ζ hζ;rcases _y.mp hζ with ⟨hperm,hD,_,h0,hmax,hinc,hzero,_⟩;have hpr:=(_c ζ).mp hperm;have hlen:ζ.length=l+k+3:=by omega
    set mid:=(ζ.drop 1).take (l+k);set y:=ζ[l+2+k]!;have qd:ζ=[1]++mid++[0,y]:=by
      have h1:=_e (l:=ζ) (k:=0) (by omega);rw [h0,take_zero,nil_append] at h1;have h2:=_e (l:=ζ.drop 1) (k:=l+k) (by simp [hlen]);have ql:(ζ.drop 1)[l+k]! =0:=by
        rw [_a (by simp [hlen]),getElem_drop,← _a (by omega)]
        simpa [show 1+(l+k)=l+1+k by omega] using hzero
      have qh:(ζ.drop 1).drop (l+k+1)=[y]:=by
        rw [drop_drop];have hd:=_e (l:=ζ.drop (1+(l+k+1))) (k:=0) (by simp [hlen];omega);have qk:(ζ.drop (1+(l+k+1))).drop (0+1)=[]:=drop_eq_nil_of_le (by simp [hlen];omega);rw [take_zero,qk,nil_append,append_nil] at hd
        rw [_a (by simp [hlen];omega),getElem_drop,
          ← _a (by omega)] at hd
        simpa [y,show 1+(l+k+1)+0=l+2+k by omega] using hd
      rw [ql,qh] at h2
      conv_lhs=>rw [h1,h2]
      simp [mid,append_assoc]
    have hsub:(mid++[y]).Sublist ζ:=by
      rw [qd];have h1:mid.Sublist ([1]++mid):=List.sublist_append_right [1] mid;have h2:[y].Sublist [0,y]:=List.Sublist.cons 0 (List.Sublist.refl [y]);exact h1.append h2
    have hge2:∀ x ∈ mid++[y],2 ≤ x∧x < l+k+3:=fun x hx=>by
      have hlt:x < l+k+3:=by have:=hpr.2.2 x (hsub.subset hx);omega
      have hnd:=hpr.2.1;rw [qd] at hnd;have hne1:x≠1:=by
        intro rfl;rcases mem_append.mp hx with hm | hy
        · exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 1 (by simp) 1 hm rfl
        · exact (nodup_append.mp hnd).2.2 1 (by simp) 1 (by simp at hy;simp [hy]) rfl
      have hne0:x≠0:=by
        intro rfl;rcases mem_append.mp hx with hm | hy
        · exact (nodup_append.mp hnd).2.2 0 (by simp [hm]) 0 (by simp) rfl
        · simp only [mem_singleton] at hy;have:=(nodup_append.mp hnd).2.1;simp [hy] at this
      omega
    have qb:mid.length=l+k:=by simp [mid,hlen]
    have qc:∀ u,u < l+k→mid[u]! =ζ[u+1]!:=fun u hu=>by
      rw [_a (by omega),_a (by omega)];simp only [mid,getElem_take,getElem_drop];congr 1;omega
    rw [_w];refine ⟨?_,?_,?_,?_⟩
    · rw [_c];refine ⟨by simp [qb];omega,?_,?_⟩
      · refine List.Nodup.map_on ?_ (hpr.2.1.sublist hsub);intro x hx y' hy' hxy;have:=hge2 x hx;have:=hge2 y' hy';omega
      · intro z hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have:=hge2 x hx;omega
    · rw [_K]
      · exact hD.sublist hsub
      · intro x hx y' hy';have:=hge2 x hx;have:=hge2 y' hy';omega
    · rw [_a (by simp [qb];omega),getElem_map,
        ← _a (by simp [qb];omega),
        _b (by omega),qc (l - 1) (by omega),
        show l - 1+1=l by omega,hmax]
      omega
    · rw [_j];intro i j hij hj;have qg:(((mid++[y]).map (· - 2)).take (l - 1)).length=l - 1:=by simp [qb];omega
      rw [qg] at hj
      rw [_a (l:=((mid++[y]).map (· - 2)).take (l - 1)) (by omega),getElem_take,
        getElem_map,← _a (l:=mid++[y]) (by simp [qb];omega),
        _b (by omega),qc i (by omega)]
      rw [_a (l:=((mid++[y]).map (· - 2)).take (l - 1)) (by omega),getElem_take,
        getElem_map,← _a (l:=mid++[y]) (by simp [qb];omega),
        _b (by omega),qc j (by omega)]
      have hi1:i+1 < (ζ.take l).length:=by simp [hlen];omega
      have hj1:j+1 < (ζ.take l).length:=by simp [hlen];omega
      have hlt:=hinc.getElem_bang_lt (i:=i+1) (j:=j+1) (by omega) hj1;rw [_a (l:=ζ.take l) hi1,getElem_take,← _a (l:=ζ) (by omega)] at hlt;rw [_a (l:=ζ.take l) hj1,getElem_take,← _a (l:=ζ) (by omega)] at hlt;have hgei:=hge2 (mid[i]'(by omega)) (List.mem_append_left _ (getElem_mem _));rw [← _a (by omega),qc i (by omega)] at hgei;omega
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq;have hrec:∀ ζ ∈ _aa l 1 k,
        let f:=(((ζ.drop 1).take (l+k))++[ζ[l+2+k]!]).map (· - 2)
        ζ=[1]++(f.take (l+k)).map (·+2)++[0,f[l+k]!+2]:=fun ζ hζ=>by
      dsimp only;rcases _y.mp hζ with ⟨hperm,_,_,h0,_,_,hzero,_⟩;have hpr:=(_c ζ).mp hperm;have hlen:ζ.length=l+k+3:=by omega
      set mid:=(ζ.drop 1).take (l+k);set y:=ζ[l+2+k]!;have qb:mid.length=l+k:=by simp [mid,hlen]
      have qd:ζ=[1]++mid++[0,y]:=by
        have h1:=_e (l:=ζ) (k:=0) (by omega);rw [h0,take_zero,nil_append] at h1;have h2:=_e (l:=ζ.drop 1) (k:=l+k) (by simp [hlen]);have ql:(ζ.drop 1)[l+k]! =0:=by
          rw [_a (by simp [hlen]),getElem_drop,← _a (by omega)]
          simpa [show 1+(l+k)=l+1+k by omega] using hzero
        have qh:(ζ.drop 1).drop (l+k+1)=[y]:=by
          rw [drop_drop];have hd:=_e (l:=ζ.drop (1+(l+k+1))) (k:=0) (by simp [hlen];omega);have qk:(ζ.drop (1+(l+k+1))).drop (0+1)=[]:=drop_eq_nil_of_le (by simp [hlen];omega);rw [take_zero,qk,nil_append,append_nil] at hd
          rw [_a (by simp [hlen];omega),getElem_drop,
            ← _a (by omega)] at hd
          simpa [y,show 1+(l+k+1)+0=l+2+k by omega] using hd
        rw [ql,qh] at h2
        conv_lhs=>rw [h1,h2]
        simp [mid,append_assoc]
      have hge2:∀ x ∈ mid++[y],2 ≤ x:=fun x hx=>by
        have hnd:=hpr.2.1;rw [qd] at hnd;have hne1:x≠1:=by
          intro rfl;rcases mem_append.mp hx with hm | hy
          · exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 1 (by simp) 1 hm rfl
          · exact (nodup_append.mp hnd).2.2 1 (by simp) 1 (by simp at hy;simp [hy]) rfl
        have hne0:x≠0:=by
          intro rfl;rcases mem_append.mp hx with hm | hy
          · exact (nodup_append.mp hnd).2.2 0 (by simp [hm]) 0 (by simp) rfl
          · simp only [mem_singleton] at hy;have:=(nodup_append.mp hnd).2.1;simp [hy] at this
        omega
      rw [List.map_append,take_append_of_le_length (by simp [qb]),
        take_of_length_le (by simp [qb]),map_map]
      have qp:(mid.map (· - 2)++([y]).map (· - 2))[l+k]! =y - 2:=by
        rw [_d (by simp [qb]) (by simp [qb])];simp [qb]
      rw [qp];have hy2:2 ≤ y:=hge2 y (by simp);have qm:mid.map ((·+2) ∘ (· - 2))=mid:=by
        conv_rhs=>rw [← map_id' mid]
        exact map_congr_left fun x hx=>by
          dsimp only [Function.comp_apply];have:=hge2 x (List.mem_append_left _ hx);omega
      rw [qm,show y - 2+2=y by omega];exact qd
    have h1:=hrec ζ₁ hζ₁;have h2:=hrec ζ₂ hζ₂;dsimp only at h1 h2;rw [h1,h2,heq]
  · intro q hq;rcases _w.mp hq with ⟨hqperm,hqD,hqmax,hqinc⟩;have hqpr:=(_c q).mp hqperm;have qe:q.length=l+k+1:=by omega
    set qpre:=q.take (l+k);set y':=q[l+k]!;have qf:q=qpre++[y']:=by
      have h:=_e (l:=q) (k:=l+k) (by omega);rw [drop_eq_nil_of_le (by omega),append_nil] at h;exact h
    set ζ:=[1]++qpre.map (·+2)++[0,y'+2];have qa:qpre.length=l+k:=by simp [qpre,qe]
    have hζlen:ζ.length=l+k+3:=by simp [ζ,qa]
    have hζ_0:ζ[0]! =1:=by simp [ζ]
    have hζ_zero:ζ[l+1+k]! =0:=by
      dsimp only [ζ]
      rw [_d (by rw [length_append,length_singleton,length_map,qa];omega)
        (by rw [length_append,length_append,length_singleton,length_map,qa];simp;omega)]
      rw [length_append,length_singleton,length_map,qa,
        show l+1+k - (1+(l+k))=0 by omega]
      rfl
    have hζ_last:ζ[l+2+k]! =y'+2:=by
      dsimp only [ζ]
      rw [_d (by rw [length_append,length_singleton,length_map,qa];omega)
        (by rw [length_append,length_append,length_singleton,length_map,qa];simp;omega)]
      rw [length_append,length_singleton,length_map,qa,
        show l+2+k - (1+(l+k))=1 by omega]
      rfl
    have hζ_mid:∀ u,u < l+k→ζ[u+1]! =q[u]!+2:=fun u hu=>by
      dsimp only [ζ]
      rw [_b (by simp [qa];omega),
        _d (by simp) (by simp [qa];omega)]
      simp only [length_singleton,Nat.add_sub_cancel];rw [_a (by simp [qa];omega),getElem_map];dsimp only [qpre];rw [getElem_take,_a (by omega)]
    have hζ_ge2:∀ u,1 ≤ u→u < l+k+3→u≠l+1+k→2 ≤ ζ[u]!:=fun u hu1 hu2 hne=>by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [show u=(u - 1)+1 by omega,hζ_mid (u - 1) (by omega)];omega
      · rw [show u=l+2+k by omega,hζ_last];omega
    have hζ_to_q:∀ u,1 ≤ u→u < l+k+3→u≠l+1+k →
        ζ[u]! =q[if u < l+1+k then u - 1 else l+k]!+2:=fun u hu1 hu2 hne=>by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [if_pos hlt,show u=(u - 1)+1 by omega,hζ_mid (u - 1) (by omega)];simp
      · rw [if_neg (by omega),show u=l+2+k by omega,hζ_last]
    refine ⟨ζ,?_,?_⟩
    · rw [_y];refine ⟨?_,?_,hl,hζ_0,?_,?_,hζ_zero,?_⟩
      · rw [_c];refine ⟨by omega,?_,?_⟩
        · have hndq:(qpre++[y']).Nodup:=by rw [← qf];exact hqpr.2.1
          have hnd2:=nodup_append.mp hndq;dsimp only [ζ];rw [nodup_append,nodup_append];refine ⟨⟨by simp,List.Nodup.map (fun _ _ h=>by omega) hnd2.1,?_⟩,by simp,?_⟩
          · intro x hx z hz;simp only [mem_singleton] at hx;subst hx;rcases mem_map.mp hz with ⟨a,_,rfl⟩;omega
          · intro x hx z hz;simp only [mem_cons,List.not_mem_nil,or_false] at hz;rcases mem_append.mp hx with h1 | h2
            · simp only [mem_singleton] at h1;omega
            · rcases mem_map.mp h2 with ⟨a,ha,rfl⟩;rcases hz with rfl | rfl
              · omega
              · have:=hnd2.2.2 a ha y' (by simp);omega
        · intro x hx;rcases mem_append.mp hx with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · simp only [mem_singleton] at h1a;omega
            · rcases mem_map.mp h1b with ⟨a,ha,rfl⟩;have:=hqpr.2.2 a (List.mem_of_mem_take ha);omega
          · simp only [mem_cons,List.not_mem_nil,or_false] at h2;rcases h2 with rfl | rfl
            · omega
            · have hy'lt:y' < l+k+1:=by
                have hmem:y' ∈ q:=by rw [qf];simp
                have:=hqpr.2.2 y' hmem;omega
              omega
      · constructor
        · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [hζlen] at ht;have hne0:∀ u,u ∈ ({i,j,k',t}:Finset ℕ)→u≠l+1+k:=by
            intro u hu rfl;simp only [Finset.mem_insert,Finset.mem_singleton] at hu;rcases hu with rfl | rfl | rfl | rfl
            · rw [hζ_zero] at h1;omega
            · omega
            · rw [hζ_zero] at h3;omega
            · rw [hζ_zero] at h2;omega
          have qj:1 ≤ i:=by
            by_contra h0;have h0':i=0:=by omega
            subst h0';rw [hζ_0] at h1;have:=hζ_ge2 j (by omega) (by omega) (hne0 j (by simp));omega
          have qr:=hne0 j (by simp);have qq:=hne0 k' (by simp);have qo:=hne0 t (by simp);have qn:=hne0 i (by simp);rw [hζ_to_q i qj (by omega) qn,hζ_to_q j (by omega) (by omega) qr] at h1;rw [hζ_to_q i qj (by omega) qn,hζ_to_q t (by omega) (by omega) qo] at h2;rw [hζ_to_q t (by omega) (by omega) qo,hζ_to_q k' (by omega) (by omega) qq] at h3;exact hqD.1
            (if i < l+1+k then i - 1 else l+k)
            (if j < l+1+k then j - 1 else l+k)
            (if k' < l+1+k then k' - 1 else l+k)
            (if t < l+1+k then t - 1 else l+k)
            (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
            (by rw [qe];split_ifs <;> omega)
            ⟨by omega,by omega,by omega⟩
        · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [hζlen] at hi₆;have hne0:∀ u,u ∈ ({i₁,i₂,i₃,i₄,i₅,i₆}:Finset ℕ)→u≠l+1+k:=by
            intro u hu rfl;simp only [Finset.mem_insert,Finset.mem_singleton] at hu;rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [hζ_zero] at h1;omega
            · rw [hζ_zero] at h3;omega
            · rw [hζ_zero] at h5;omega
            · omega
            · rw [hζ_zero] at h2;omega
            · rw [hζ_zero] at h4;omega
          have qi:1 ≤ i₁:=by
            by_contra h0;have h0':i₁=0:=by omega
            subst h0';rw [hζ_0] at h1;have:=hζ_ge2 i₄ (by omega) (by omega) (hne0 i₄ (by simp));omega
          rw [hζ_to_q i₁ qi (by omega) (hne0 i₁ (by simp)),
            hζ_to_q i₄ (by omega) (by omega) (hne0 i₄ (by simp))] at h1
          rw [hζ_to_q i₁ qi (by omega) (hne0 i₁ (by simp)),
            hζ_to_q i₅ (by omega) (by omega) (hne0 i₅ (by simp))] at h2
          rw [hζ_to_q i₅ (by omega) (by omega) (hne0 i₅ (by simp)),
            hζ_to_q i₂ (by omega) (by omega) (hne0 i₂ (by simp))] at h3
          rw [hζ_to_q i₂ (by omega) (by omega) (hne0 i₂ (by simp)),
            hζ_to_q i₆ (by omega) (by omega) (hne0 i₆ (by simp))] at h4
          rw [hζ_to_q i₆ (by omega) (by omega) (hne0 i₆ (by simp)),
            hζ_to_q i₃ (by omega) (by omega) (hne0 i₃ (by simp))] at h5
          have h1ne:=hne0 i₁ (by simp);have h2ne:=hne0 i₂ (by simp);have h3ne:=hne0 i₃ (by simp);have h4ne:=hne0 i₄ (by simp);have h5ne:=hne0 i₅ (by simp);have h6ne:=hne0 i₆ (by simp);exact hqD.2
            (if i₁ < l+1+k then i₁ - 1 else l+k)
            (if i₂ < l+1+k then i₂ - 1 else l+k)
            (if i₃ < l+1+k then i₃ - 1 else l+k)
            (if i₄ < l+1+k then i₄ - 1 else l+k)
            (if i₅ < l+1+k then i₅ - 1 else l+k)
            (if i₆ < l+1+k then i₆ - 1 else l+k)
            (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
            (by split_ifs <;> omega) (by split_ifs <;> omega) (by rw [qe];split_ifs <;> omega)
            ⟨by omega,by omega,by omega,by omega,by omega⟩
      · have:=hζ_mid (l - 1) (by omega);rw [show l - 1+1=l by omega,hqmax] at this;omega
      · rw [_j];intro i j hij hj;have qg:(ζ.take l).length=l:=by simp [hζlen];omega
        rw [qg] at hj
        rw [_a (l:=ζ.take l) (by omega),getElem_take,
          ← _a (l:=ζ) (by omega)]
        rw [_a (l:=ζ.take l) (by omega),getElem_take,
          ← _a (l:=ζ) (by omega)]
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [hζ_0];have:=hζ_ge2 j (by omega) (by omega) (by omega);omega
        · have hi':=hζ_mid (i - 1) (by omega);have hj':=hζ_mid (j - 1) (by omega);rw [show i - 1+1=i by omega] at hi';rw [show j - 1+1=j by omega] at hj';rw [hi',hj'];have hlt:=hqinc.getElem_bang_lt (i:=i - 1) (j:=j - 1) (by omega) (by simp [qe];omega)
          rw [_a (l:=q.take (l - 1)) (by simp [qe];omega),getElem_take,
            ← _a (l:=q) (by omega)] at hlt
          rw [_a (l:=q.take (l - 1)) (by simp [qe];omega),getElem_take,
            ← _a (l:=q) (by omega)] at hlt
          omega
      · have hd:ζ.drop (l+2+k)=[y'+2]:=by
          dsimp only [ζ]
          rw [drop_append,drop_eq_nil_of_le (by rw [length_append,length_singleton,length_map,qa];omega),
            nil_append,length_append,length_singleton,length_map,qa,
            show l+2+k - (1+(l+k))=1 by omega]
          rfl
        rw [hd];exact List.pairwise_singleton _ _
    · have hd:ζ.drop 1=qpre.map (·+2)++[0,y'+2]:=by simp [ζ]
      rw [hd,take_append_of_le_length (by simp [qa]),
        take_of_length_le (by simp [qa]),hζ_last,
        List.map_append,map_map,List.map_singleton]
      have h1:qpre.map ((· - 2) ∘ (·+2))=qpre:=by
        conv_rhs=>rw [← map_id' qpre]
        exact map_congr_left fun x _=>by simp
      rw [h1,Nat.add_sub_cancel,← qf]
lemma _bV (b k:ℕ) :
    (_Y 0 (b+1) k).card=(_aa 1 b k).card:=by
  refine Finset.card_bij
    (fun p _=>(p.take (k+b+3)).map (fun x=>if x=k+b+3 then k+b+2 else x)) ?_ ?_ ?_
  · intro p hp;rcases _W.mp hp with ⟨hpZ,_,hplast⟩;rcases _y.mp hpZ with ⟨hpperm,hpD,_,hp0,hpmax,_,hpzero,hpinc⟩;have hpr:=(_c p).mp hpperm;have hlen:p.length=k+b+4:=by omega
    have qh:p[k+b+3]! =k+b+2:=by
      have h1:0+k+(b+1)+2=k+b+3:=by omega
      have h2:0+k+(b+1)+1=k+b+2:=by omega
      rw [h1,h2] at hplast;exact hplast
    have qi:p=p.take (k+b+3)++[k+b+2]:=by
      have h:=_e (l:=p) (k:=k+b+3) (by omega);rw [drop_eq_nil_of_le (by omega),append_nil,qh] at h;exact h
    have qb:∀ x ∈ p.take (k+b+3),x≠k+b+2:=fun x hx=>by
      have hnd:=hpr.2.1;rw [qi,nodup_append] at hnd;exact hnd.2.2 x hx (k+b+2) (by simp)
    have qe:∀ x ∈ p.take (k+b+3),x < k+b+4:=fun x hx=>by
      have:=hpr.2.2 x (List.mem_of_mem_take hx);omega
    have qd:(p.take (k+b+3)).length=k+b+3:=by simp [hlen]
    rw [_y];refine ⟨?_,?_,le_refl 1,?_,?_,?_,?_,?_⟩
    · rw [_c];refine ⟨by rw [length_map,qd];omega,?_,?_⟩
      · refine List.Nodup.map_on ?_ (hpr.2.1.sublist (List.take_sublist _ p));intro x hx y hy hxy;have hx':=qb x hx;have hy':=qb y hy;split_ifs at hxy <;> omega
      · intro z hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have hx':=qb x hx;have hxlt:=qe x hx;split_ifs <;> omega
    · rw [_K]
      · exact hpD.sublist (List.take_sublist _ p)
      · intro x hx y hy;have hx':=qb x hx;have hy':=qb y hy;have hxlt:=qe x hx;have hylt:=qe y hy;split_ifs <;> omega
    · rw [_a (by rw [length_map,qd];omega),getElem_map,getElem_take,
        ← _a (by omega:0 < p.length),hp0]
      simp
    · rw [_a (by rw [length_map,qd];omega),getElem_map,getElem_take,
        ← _a (by omega:1 < p.length)]
      have hp1:p[1]! =k+b+3:=by simpa [show 0+1+k+(b+1)+1=k+b+3 by omega] using hpmax
      rw [hp1];simp;omega
    · rw [_j];intro i j hij hj;simp at hj;omega
    · rw [_a (by rw [length_map,qd];omega),getElem_map,getElem_take,
        ← _a (by omega:1+1+k < p.length)]
      have hpz:p[1+1+k]! =0:=by simpa [show 0+1+1+k=1+1+k by omega] using hpzero
      rw [hpz];simp
    · rw [_j];intro i j hij hj;have hdl:(((p.take (k+b+3)).map (fun x=>if x=k+b+3 then k+b+2 else x)).drop (1+2+k)).length=b:=by
        rw [length_drop,length_map,qd];omega
      rw [hdl] at hj
      rw [_a (l:=((p.take (k+b+3)).map _).drop (1+2+k)) (by omega),
        getElem_drop,getElem_map,getElem_take,
        ← _a (l:=p) (by omega)]
      rw [_a (l:=((p.take (k+b+3)).map _).drop (1+2+k)) (by omega),
        getElem_drop,getElem_map,getElem_take,
        ← _a (l:=p) (by omega)]
      have hlt:=hpinc.getElem_bang_lt (i:=i) (j:=j) hij (by simp [hlen];omega)
      rw [_a (l:=p.drop (0+1+2+k)) (by simp [hlen];omega),getElem_drop,
        ← _a (l:=p) (by omega)] at hlt
      rw [_a (l:=p.drop (0+1+2+k)) (by simp [hlen];omega),getElem_drop,
        ← _a (l:=p) (by omega)] at hlt
      simp only [zero_add] at hlt;have hmi:p[1+2+k+i]! ∈ p.take (k+b+3):=by
        rw [_a (by omega)];have:p[1+2+k+i]'(by omega)=(p.take (k+b+3))[1+2+k+i]'(by simp [hlen];omega):=by simp
        rw [this];exact getElem_mem _
      have hmj:p[1+2+k+j]! ∈ p.take (k+b+3):=by
        rw [_a (by omega)];have:p[1+2+k+j]'(by omega)=(p.take (k+b+3))[1+2+k+j]'(by simp [hlen];omega):=by simp
        rw [this];exact getElem_mem _
      have hne1:=qb _ hmi;have hne2:=qb _ hmj;have hlt1:=qe _ hmi;have hlt2:=qe _ hmj;split_ifs <;> omega
  · intro p₁ hp₁ p₂ hp₂ heq;have hrec:∀ p ∈ _Y 0 (b+1) k,
        p=((p.take (k+b+3)).map (fun x=>if x=k+b+3 then k+b+2 else x)).map
              (fun x=>if x=k+b+2 then k+b+3 else x)++[k+b+2]:=fun p hp=>by
      rcases _W.mp hp with ⟨hpZ,_,hplast⟩;have hpr:=(_c p).mp (_y.mp hpZ).1;have hlen:p.length=k+b+4:=by omega
      have qh:p[k+b+3]! =k+b+2:=by
        have h1:0+k+(b+1)+2=k+b+3:=by omega
        have h2:0+k+(b+1)+1=k+b+2:=by omega
        rw [h1,h2] at hplast;exact hplast
      have qi:p=p.take (k+b+3)++[k+b+2]:=by
        have h:=_e (l:=p) (k:=k+b+3) (by omega);rw [drop_eq_nil_of_le (by omega),append_nil,qh] at h;exact h
      have qb:∀ x ∈ p.take (k+b+3),x≠k+b+2:=fun x hx=>by
        have hnd:=hpr.2.1;rw [qi,nodup_append] at hnd;exact hnd.2.2 x hx (k+b+2) (by simp)
      conv_lhs=>rw [qi]
      congr 1;rw [map_map]
      conv_lhs=>rw [← map_id' (p.take (k+b+3))]
      exact (map_congr_left fun x hx=>by
        dsimp only [Function.comp_apply];have:=qb x hx;split_ifs <;> omega).symm
    rw [hrec p₁ hp₁,hrec p₂ hp₂,heq]
  · intro q hq;rcases _y.mp hq with ⟨hqperm,hqD,_,hq0,hqmax,_,hqzero,hqinc⟩;have hqpr:=(_c q).mp hqperm;have qf:q.length=k+b+3:=by omega
    have hq1:q[1]! =k+b+2:=by simpa [show 1+k+b+1=k+b+2 by omega] using hqmax
    set q':=q.map (fun x=>if x=k+b+2 then k+b+3 else x);set p:=q'++[k+b+2];have qj:q'.length=k+b+3:=by simp [q',qf]
    have qk:p.length=k+b+4:=by simp [p,qj]
    have ql:InD q':=by
      rw [_K]
      · exact hqD
      · intro x hx y hy;have hx':x < k+b+3:=by have:=hqpr.2.2 x hx;omega
        have hy':y < k+b+3:=by have:=hqpr.2.2 y hy;omega
        split_ifs <;> omega
    have qc:∀ u,u < k+b+3→p[u]! =if q[u]! =k+b+2 then k+b+3 else q[u]!:=fun u hu=>by
      dsimp only [p,q']
      rw [_b (by simp [qf];omega),
        _a (by simp [qf];omega),getElem_map,_a (by omega)]
    have qg:p[k+b+3]! =k+b+2:=by
      dsimp only [p];rw [_d (by omega) (by simp [qj])];simp [qj]
    have qa:∀ u,u < k+b+3→u≠1→p[u]! < k+b+2:=fun u hu hne=>by
      rw [qc u hu];have hqu_lt:q[u]! < k+b+3:=by
        rw [_a (by rw [qf];exact hu)];have:=hqpr.2.2 _ (getElem_mem (by rw [qf];exact hu));omega
      have qm:q[u]!≠k+b+2:=by
        intro heq;have hnd:=nodup_iff_injective_getElem.mp hqpr.2.1;have h1':q[1]'(by omega)=k+b+2:=by rw [← _a (by omega),hq1]
        have hu':q[u]'(by omega)=k+b+2:=by rw [← _a (by omega),heq]
        have:=hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨1,by omega⟩) (hu'.trans h1'.symm);exact hne (congrArg Fin.val this)
      rw [if_neg qm];omega
    refine ⟨p,?_,?_⟩
    · rw [_W,_y];refine ⟨⟨?_,?_,by omega,?_,?_,?_,?_,?_⟩,by omega,?_⟩
      · rw [_c];refine ⟨by omega,?_,?_⟩
        · dsimp only [p,q'];rw [nodup_append]
          refine ⟨List.Nodup.map_on (fun x hx y hy hxy=>by
            have hx':x < k+b+3:=by have:=hqpr.2.2 x hx;omega
            have hy':y < k+b+3:=by have:=hqpr.2.2 y hy;omega
            split_ifs at hxy <;> omega) hqpr.2.1,by simp,?_⟩
          intro x hx y hy;simp only [mem_singleton] at hy;subst hy;rcases mem_map.mp hx with ⟨a,ha,rfl⟩;have ha':a < k+b+3:=by have:=hqpr.2.2 a ha;omega
          split_ifs <;> omega
        · intro x hx;rcases mem_append.mp hx with h1 | h2
          · rcases mem_map.mp h1 with ⟨a,ha,rfl⟩;have ha':a < k+b+3:=by have:=hqpr.2.2 a ha;omega
            split_ifs <;> omega
          · simp only [mem_singleton] at h2;omega
      · constructor
        · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qk] at ht;rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | rfl
          · have hg:∀ u,u < k+b+3→p[u]! =q'[u]!:=fun u hu=>by
              dsimp only [p];rw [_b (by omega)]
            rw [hg j (by omega),hg i (by omega)] at h1;rw [hg i (by omega),hg t ht'] at h2;rw [hg t ht',hg k' (by omega)] at h3;exact ql.1 i j k' t hij hjk hkt (by omega) ⟨h1,h2,h3⟩
          · rw [qg] at h3;have hk_lt:=qa k' (by omega) (by omega);omega
        · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qk] at hi₆;rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi₆) with hi6' | rfl
          · have hg:∀ u,u < k+b+3→p[u]! =q'[u]!:=fun u hu=>by
              dsimp only [p];rw [_b (by omega)]
            rw [hg i₄ (by omega),hg i₁ (by omega)] at h1;rw [hg i₁ (by omega),hg i₅ (by omega)] at h2;rw [hg i₅ (by omega),hg i₂ (by omega)] at h3;rw [hg i₂ (by omega),hg i₆ hi6'] at h4;rw [hg i₆ hi6',hg i₃ (by omega)] at h5;exact ql.2 i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 (by omega) ⟨h1,h2,h3,h4,h5⟩
          · rw [qg] at h5;have h3_lt:=qa i₃ (by omega) (by omega);omega
      · rw [qc 0 (by omega),hq0];simp
      · rw [qc 1 (by omega),hq1];simp;omega
      · rw [_j];intro i j hij hj;simp [qk] at hj;omega
      · rw [show 0+1+1+k=1+1+k by omega,qc (1+1+k) (by omega),hqzero];simp
      · rw [_j];intro i j hij hj;have hdl:(p.drop (0+1+2+k)).length=b+1:=by simp [qk];omega
        rw [hdl] at hj
        rw [_a (l:=p.drop (0+1+2+k)) (by omega),getElem_drop,
          ← _a (l:=p) (by omega)]
        rw [_a (l:=p.drop (0+1+2+k)) (by omega),getElem_drop,
          ← _a (l:=p) (by omega)]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjb | hjb_eq
        · have h1:=qc (0+1+2+k+i) (by omega);have h2:=qc (0+1+2+k+j) (by omega);have hne1:q[0+1+2+k+i]!≠k+b+2:=by
            have:=qa (0+1+2+k+i) (by omega) (by omega);rw [h1] at this;split_ifs at this <;> omega
          have hne2:q[0+1+2+k+j]!≠k+b+2:=by
            have:=qa (0+1+2+k+j) (by omega) (by omega);rw [h2] at this;split_ifs at this <;> omega
          rw [h1,h2,if_neg hne1,if_neg hne2];have hlt:=hqinc.getElem_bang_lt (i:=i) (j:=j) hij (by simp [qf];omega)
          rw [_a (l:=q.drop (1+2+k)) (by simp [qf];omega),getElem_drop,
            ← _a (l:=q) (by omega)] at hlt
          rw [_a (l:=q.drop (1+2+k)) (by simp [qf];omega),getElem_drop,
            ← _a (l:=q) (by omega)] at hlt
          simpa [show 0+1+2+k=1+2+k by omega] using hlt
        · rw [hjb_eq,show 0+1+2+k+b=k+b+3 by omega,qg];exact qa (0+1+2+k+i) (by omega) (by omega)
      · have h1:0+k+(b+1)+2=k+b+3:=by omega
        have h2:0+k+(b+1)+1=k+b+2:=by omega
        rw [h1,h2];exact qg
    · dsimp only [p,q']
      rw [take_append_of_le_length (by simp [qf]),take_of_length_le (by simp [qf]),
        map_map]
      conv_rhs=>rw [← map_id' q]
      exact map_congr_left fun x hx=>by
        dsimp only [Function.comp_apply];have hx':x < k+b+3:=by have:=hqpr.2.2 x hx;omega
        split_ifs <;> omega
lemma _cR (k:ℕ):(_Y 0 1 k).card=(_A k).card:=by
  rw [_bV 0 k];rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [_b3 (le_refl 1)];have hD0:_A 0={[]}:=by
      ext l;simp only [_k,Finset.mem_singleton,_c];constructor
      · rintro ⟨⟨hl,_,_⟩,_⟩;exact List.eq_nil_of_length_eq_zero hl
      · rintro rfl;exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht⟩
    rw [hD0];simp
  · rw [_bF (le_refl 1) hk,Nat.sub_self];refine Finset.card_bij (fun G _=>G.drop 1) ?_ ?_ ?_
    · intro G hG;rcases _w.mp hG with ⟨hperm,hD,hmax,_⟩;have hpr:=(_c G).mp hperm;have qc:G=k :: G.drop 1:=by
        have h:=_e (l:=G) (k:=0) (by omega);rw [take_zero,nil_append,singleton_append] at h
        simpa [hmax] using h
      rw [_k];refine ⟨?_,hD.sublist (List.drop_sublist 1 G)⟩;rw [_c];refine ⟨by simp [hpr.1],hpr.2.1.sublist (List.drop_sublist 1 G),?_⟩;intro x hx;have hlt:x < k+1:=by have:=hpr.2.2 x (List.mem_of_mem_drop hx);omega
      have hne:x≠k:=by
        intro rfl;have hnd:=hpr.2.1;rw [qc] at hnd;exact (nodup_cons.mp hnd).1 hx
      omega
    · intro G₁ hG₁ G₂ hG₂ heq;have hrec:∀ G ∈ _aj 0 k,G=k :: G.drop 1:=fun G hG=>by
        rcases _w.mp hG with ⟨hperm,_,hmax,_⟩;have hpr:=(_c G).mp hperm;have h:=_e (l:=G) (k:=0) (by omega);rw [take_zero,nil_append,singleton_append] at h
        simpa [hmax] using h
      rw [hrec G₁ hG₁,hrec G₂ hG₂,heq]
    · intro q hq;rcases _k.mp hq with ⟨hqperm,hqD⟩;have hqpr:=(_c q).mp hqperm;refine ⟨k :: q,?_,by simp⟩;rw [_w];refine ⟨?_,?_,by simp,by simp [_ar]⟩
      · rw [_c];refine ⟨by simp [hqpr.1],nodup_cons.mpr ⟨fun hkmem=>by have:=hqpr.2.2 k hkmem;omega,hqpr.2.1⟩,?_⟩;intro x hx;rcases mem_cons.mp hx with rfl | hx'
        · omega
        · have:=hqpr.2.2 x hx';omega
      · constructor
        · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;have hg:∀ u,1 ≤ u→u < (k :: q).length→(k :: q)[u]! =q[u - 1]!:=fun u hu1 hu2=>by
            obtain ⟨u',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:u≠0)
            rw [_a hu2,List.getElem_cons_succ,Nat.succ_sub_one,
              _a (by simp at hu2;omega)]
          have qb:1 ≤ i:=by
            by_contra h0;have h0':i=0:=by omega
            subst h0';simp only [_a (by simp:0 < (k :: q).length),List.getElem_cons_zero] at h2;have ht':(k :: q)[t]! < k:=by
              rw [hg t (by omega) ht,_a (by simp at ht;omega)];exact hqpr.2.2 _ (getElem_mem (by simp at ht;omega))
            omega
          rw [hg j (by omega) (by omega),hg i qb (by omega)] at h1;rw [hg i qb (by omega),hg t (by omega) ht] at h2;rw [hg t (by omega) ht,hg k' (by omega) (by omega)] at h3;exact hqD.1 (i - 1) (j - 1) (k' - 1) (t - 1) (by omega) (by omega) (by omega)
            (by simp at ht;omega) ⟨h1,h2,h3⟩
        · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;have hg:∀ u,1 ≤ u→u < (k :: q).length→(k :: q)[u]! =q[u - 1]!:=fun u hu1 hu2=>by
            obtain ⟨u',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:u≠0)
            rw [_a hu2,List.getElem_cons_succ,Nat.succ_sub_one,
              _a (by simp at hu2;omega)]
          have qa:1 ≤ i₁:=by
            by_contra h0;have h0':i₁=0:=by omega
            subst h0';simp only [_a (by simp:0 < (k :: q).length),List.getElem_cons_zero] at h2;have h5':(k :: q)[i₅]! < k:=by
              rw [hg i₅ (by omega) (by omega),_a (by simp at hi₆;omega)];exact hqpr.2.2 _ (getElem_mem (by simp at hi₆;omega))
            omega
          rw [hg i₄ (by omega) (by omega),hg i₁ qa (by omega)] at h1;rw [hg i₁ qa (by omega),hg i₅ (by omega) (by omega)] at h2;rw [hg i₅ (by omega) (by omega),hg i₂ (by omega) (by omega)] at h3;rw [hg i₂ (by omega) (by omega),hg i₆ (by omega) hi₆] at h4;rw [hg i₆ (by omega) hi₆,hg i₃ (by omega) (by omega)] at h5;exact hqD.2 (i₁ - 1) (i₂ - 1) (i₃ - 1) (i₄ - 1) (i₅ - 1) (i₆ - 1)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by simp at hi₆;omega)
            ⟨h1,h2,h3,h4,h5⟩
lemma T00_card (h:ℕ):(_aq 0 0 h).card=(_A h).card:=by
  have hTeq:_aq 0 0 h=_aj 0 h:=by
    ext p
    simp only [_au,_w,zero_add,take_zero,List.not_mem_nil,
      IsEmpty.forall_iff,implies_true,true_and,and_true]
    constructor
    · rintro ⟨h1,h2,h3,h4,_⟩;exact ⟨h1,h2,h3,h4⟩
    · rintro ⟨h1,h2,h3,h4⟩;refine ⟨h1,h2,h3,h4,?_⟩;rcases Nat.eq_zero_or_pos h with rfl | hh
      · left;rfl
      · right;refine ⟨hh,Nat.zero_le _,?_⟩;simp
  rw [hTeq];rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hE0:_aj 0 0={[0]}:=by
      ext p;simp only [_w,Finset.mem_singleton,_c];constructor
      · rintro ⟨⟨hl,_,hlt⟩,_,_,_⟩;rcases p with _ | ⟨x,_ | ⟨_,_⟩⟩ <;> try (simp at hl;done)
        have:=hlt x (by simp);simp;omega
      · rintro rfl;exact ⟨by simp,⟨fun _ _ _ _ _ _ _ ht _=>by simp at ht;omega,
          fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht;omega⟩,by simp,by simp [_ar]⟩
    have hD0:_A 0={[]}:=by
      ext p;simp only [_k,Finset.mem_singleton,_c];constructor
      · rintro ⟨⟨hl,_,_⟩,_⟩;exact List.eq_nil_of_length_eq_zero hl
      · rintro rfl;exact ⟨by simp,fun _ _ _ _ _ _ _ ht _=>by simp at ht,fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht⟩
    rw [hE0,hD0];simp
  · rw [← _bF (le_refl 1) hh,← _bV 0 h,_cR]
lemma T_vanish {s c h:ℕ} (hc:1 ≤ c) (hh:h ≤ c):(_aq s c h).card=0:=by
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];intro p hp;rcases (_au.mp hp).2.2.2.2.2 with ⟨_,hc0⟩ | ⟨hch,_,_⟩ <;> omega
lemma _aT {α:Type*} {q:α→Bool} {l:List α} {x:α}
    (hx:x ∈ l.takeWhile q):q x=true:=by
  induction l with
  | nil=>simp at hx
  | cons a t ih =>
    cases h:q a
    · simp [List.takeWhile,h] at hx
    · simp only [List.takeWhile,h,mem_cons] at hx;rcases hx with rfl | hx'
      · exact h
      · exact ih hx'
lemma _aJ {q:ℕ→Bool} {l:List ℕ}
    (hne:l.dropWhile q≠[]):q (l.dropWhile q)[0]! =false:=by
  induction l with
  | nil=>simp at hne
  | cons a t ih =>
    cases h:q a
    · simp [List.dropWhile,h]
    · simp only [List.dropWhile,h] at hne ⊢;exact ih hne
lemma _ah {q:ℕ→Bool} {l₁ l₂:List ℕ}
    (h₁:∀ x ∈ l₁,q x=true) (h₂:l₂≠[]) (h20:q l₂[0]! =false) :
    (l₁++l₂).takeWhile q=l₁∧(l₁++l₂).dropWhile q=l₂:=by
  induction l₁ with
  | nil =>
    rcases l₂ with _ | ⟨a,t⟩
    · exact (h₂ rfl).elim
    · simp only [nil_append,_a (by simp:0 < (a :: t).length),
        List.getElem_cons_zero] at h20 ⊢
      simp [List.takeWhile,List.dropWhile,h20]
  | cons a t ih =>
    have ha:q a=true:=h₁ a (by simp);have ht:∀ x ∈ t,q x=true:=fun x hx=>h₁ x (List.mem_cons_of_mem a hx);rcases ih ht with ⟨ih1,ih2⟩;simp [ha,ih1,ih2]
def _aY (l n:ℕ):Finset (ℕ × ℕ × List ℕ × List ℕ) :=
  (Finset.Icc 1 n).biUnion fun a =>
    (Finset.range (n - a+1)).biUnion fun b =>
      (_aa l b (n - a - b) ×ˢ _bH b a).image fun p=>(a,b,p.1,p.2)
def _S (l:ℕ) (G:List ℕ):ℕ × ℕ × List ℕ × List ℕ :=
  let a:=G[0]!
  let B:=G.drop (l+1)
  let Bpre:=B.takeWhile (fun x=>decide (a ≤ x))
  let tail:=B.dropWhile (fun x=>decide (a ≤ x))
  let β:=tail.filter (fun x=>decide (a ≤ x))
  let ζ:=(G.take (l+1)++Bpre).map (· - (a - 1))++[0]++β.map (· - (a - 1))
  let T:=std tail
  (a,β.length,ζ,T)
def _aC (l n:ℕ) (x:ℕ × ℕ × List ℕ × List ℕ):List ℕ :=
  let a:=x.1
  let b:=x.2.1
  let ζ:=x.2.2.1
  let T:=x.2.2.2
  let k:=n - a - b
  let ζpre:=ζ.take (l+1+k)
  let βζ:=ζ.drop (l+2+k)
  ζpre.map (·+(a - 1))++T.map (fun v=>if v < a then v else βζ[v - a]!+(a - 1))
private lemma _aM {l n:ℕ} (hl:1 ≤ l) (hn:1 ≤ n)
    {G:List ℕ} (hG:G ∈ _bS l n) :
    _S l G ∈ _aY l n∧_aC l n (_S l G)=G ∧
      low G=low ((_S l G).2.2.2.filter (fun v=>decide (v < (_S l G).1))):=by
    rcases _5.mp hG with ⟨hGE,h0B⟩;rcases _w.mp hGE with ⟨hGperm,hGD,hGmax,hGinc⟩;have hGpr:=(_c G).mp hGperm;set a:=G[0]!;set B:=G.drop (l+1);set q:=fun x:ℕ=>decide (a ≤ x);set Bpre:=B.takeWhile q;set tail:=B.dropWhile q;set β:=tail.filter q;set b:=β.length;set k:=Bpre.length;have qO:B.length=n:=by simp [B,hGpr.1]
    have qb:B=Bpre++tail:=(List.takeWhile_append_dropWhile).symm;have qf:G=G.take (l+1)++B:=(List.take_append_drop (l+1) G).symm;have qr:G.take (l+1)=G.take l++[l+n]:=by
      have h:=_e (l:=G) (k:=l) (by omega);rw [hGmax] at h;have h1:G.take (l+1)=(G.take l++[l+n]++B).take (l+1):=by
        conv_lhs=>rw [h]
      rw [h1,take_append_of_le_length (by simp [hGpr.1];omega),
        take_of_length_le (by simp [hGpr.1])]
    have qy:1 ≤ a:=by
      by_contra ha0;have ha0':G[0]! =0:=by omega
      have h0in:0 ∈ G.take (l+1):=by
        rw [← ha0',_a (by omega)];have:G[0]'(by omega)=(G.take (l+1))[0]'(by simp [hGpr.1]):=by simp
        rw [this];exact getElem_mem _
      have hnd:=hGpr.2.1;rw [qf,nodup_append] at hnd;exact hnd.2.2 0 h0in 0 h0B rfl
    have qi:∀ x ∈ G.take (l+1),a ≤ x:=by
      intro x hx;rw [qr,mem_append,mem_singleton] at hx;rcases hx with hxl | rfl
      · rcases getElem_of_mem hxl with ⟨i,hi,rfl⟩;rcases Nat.eq_zero_or_pos i with rfl | hipos
        · dsimp only [a];rw [_a (by omega),getElem_take]
        · have hlt:=hGinc.getElem_lt (i:=0) (j:=i) hipos hi;have h0':(G.take l)[0]'(by omega)=a:=by
            dsimp only [a];rw [_a (by omega),getElem_take]
          omega
      · have hlt:a < l+n+1:=by
          dsimp only [a];rw [_a (by omega)];exact hGpr.2.2 _ (getElem_mem (by omega))
        omega
    have qI:a ≤ n:=by
      have qw:∀ j (hj:j < l),a+j ≤ (G.take l)[j]'(by simp [hGpr.1];omega):=by
        intro j
        induction j with
        | zero =>
          intro _;dsimp only [a];rw [_a (by omega),getElem_take];omega
        | succ j ih =>
          intro hj;have h1:=ih (by omega);have h2:=hGinc.getElem_lt (i:=j) (j:=j+1) (by omega) (by simp [hGpr.1];omega);omega
      have hlast:=qw (l - 1) (by omega);have hlt:(G.take l)[l - 1]'(by simp [hGpr.1];omega) < l+n:=by
        have hmem:=List.mem_of_mem_take (getElem_mem (l:=G.take l) (n:=l - 1) (by simp [hGpr.1];omega));have hlt1:=hGpr.2.2 _ hmem;have hne:(G.take l)[l - 1]'(by simp [hGpr.1];omega)≠l+n:=by
          have hnd:=hGpr.2.1;rw [qf,qr,append_assoc,nodup_append] at hnd;exact hnd.2.2 _ (getElem_mem _) (l+n) (by simp)
        omega
      omega
    have qh:∀ x ∈ Bpre,a ≤ x:=fun x hx=>of_decide_eq_true (_aT (q:=q) hx);have qR:0 ∈ tail:=by
      have qS:0 ∈ Bpre++tail:=by rwa [← qb]
      rcases mem_append.mp qS with h1 | h2
      · have:=qh 0 h1;omega
      · exact h2
    have qD:tail≠[]:=fun h=>by simp [h] at qR
    have qk:tail[0]! < a:=by
      have h:=_aJ (q:=q) (l:=B) qD;change decide (a ≤ tail[0]!)=false at h;have:=of_decide_eq_false h;omega
    have qc:tail.Nodup:=(hGpr.2.1.sublist (List.drop_sublist (l+1) G)).sublist
      (by change tail.Sublist B;rw [qb];exact List.sublist_append_right Bpre tail)
    have qe:(tail.filter (fun x=>decide (x < a))).Perm (List.range a):=by
      rw [_c];have qu:∀ x ∈ tail.filter (fun x=>decide (x < a)),x < a:=fun x hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2
      have qC:∀ x < a,x ∈ tail.filter (fun x=>decide (x < a)):=fun x hx=>by
        rw [List.mem_filter];refine ⟨?_,decide_eq_true hx⟩;have qN:x ∈ G:=hGperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qf,qb,mem_append,mem_append] at qN;rcases qN with h1 | h2 | h3
        · have:=qi x h1;omega
        · have:=qh x h2;omega
        · exact h3
      have qs:(tail.filter (fun x=>decide (x < a))).length=a:=by
        have qP:(tail.filter (fun x=>decide (x < a))).toFinset=Finset.range a:=by
          ext x;simp only [mem_toFinset,Finset.mem_range];exact ⟨qu x,qC x⟩
        rw [← List.toFinset_card_of_nodup (qc.filter _),qP,card_range]
      exact ⟨qs,qc.filter _,qu⟩
    have ql:tail.length=a+b:=by
      have hp:=_7 (fun x=>decide (x < a)) tail;have h1:tail.filter (fun x=>!decide (x < a))=β:=by
        refine filter_congr fun x _=>?_;by_cases h:x < a
        · simp [q,h]
        · simp [q,h];omega
      rw [h1] at hp;have:=hp.length_eq;rw [length_append,qe.length_eq,length_range] at this;exact this
    have hknab:k+a+b=n:=by
      have:=congrArg List.length qb;rw [qO,length_append,ql] at this;omega
    have hb_le:b ≤ n - a:=by omega
    have hk_eq:k=n - a - b:=by omega
    have qJ:∀ x ∈ B,a ≤ x→a < x:=fun x hx hge=>by
      by_contra hle;have heq:x=a:=by omega
      subst heq;have qt:a ∈ G.take (l+1):=by
        dsimp only [a];rw [_a (by omega)];have:G[0]'(by omega)=(G.take (l+1))[0]'(by simp [hGpr.1]):=by simp
        rw [this];exact getElem_mem _
      have hnd:=hGpr.2.1;rw [qf,nodup_append] at hnd;exact hnd.2.2 a qt a hx rfl
    have hβ_gt_a:∀ x ∈ β,a < x:=fun x hx =>
      qJ x (by rw [qb];exact List.mem_append_right _ (List.mem_filter.mp hx).1)
        (of_decide_eq_true (List.mem_filter.mp hx).2)
    have hβ_inc:_ar β:=by
      rw [_j];intro i j hij hj;by_contra hge;have hnd_β:β.Nodup:=qc.filter _;have hne:β[i]!≠β[j]!:=by
        rw [_a (by omega),_a hj];intro heq;have:=(nodup_iff_injective_getElem.mp hnd_β) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,hj⟩) heq;have hval:=congrArg Fin.val this;dsimp only at hval;omega
      have qK:β[j]! < β[i]!:=by omega
      obtain ⟨g,hmono,hglen⟩:=_P (List.filter_sublist (l:=tail) (p:=q));have hgi:=hglen i (by change i < β.length;omega);have hgj:=hglen j hj;have hgi_pos:0 < g i:=by
        by_contra h0;have h0':g i=0:=by omega
        rw [h0'] at hgi;have hmem:β[i]! ∈ β:=by rw [_a (by omega)];exact getElem_mem _
        have:=hβ_gt_a _ hmem;rw [← hgi.2] at this;omega
      have qq:∀ u,u < tail.length→G[l+1+k+u]! =tail[u]!:=fun u hu=>by
        rw [qf,_d (by simp [hGpr.1];omega) (by simp [hGpr.1,qO];omega)];rw [length_take,Nat.min_eq_left (by omega),show l+1+k+u - (l+1)=k+u by omega];rw [qb,_d (by omega) (by rw [length_append];omega)];simp [k]
      have qH:a < β[j]!:=hβ_gt_a _ (by rw [_a hj];exact getElem_mem _);apply hGD.1 0 (l+1+k) (l+1+k+g i) (l+1+k+g j)
        (by omega) (by omega) (by have:=hmono i j hij hj;omega) (by omega)
      have ht0:G[l+1+k]! =tail[0]!:=by simpa using qq 0 (by omega)
      have hti:G[l+1+k+g i]! =β[i]!:=by rw [qq (g i) hgi.1,← hgi.2]
      have htj:G[l+1+k+g j]! =β[j]!:=by rw [qq (g j) hgj.1,← hgj.2]
      rw [ht0,hti,htj];exact ⟨qk,qH,qK⟩
    have qd:∀ x < a,_H tail x=x:=fun x hx=>by
      rw [_m qc];have hset:tail.toFinset.filter (· < x)=Finset.range x:=by
        ext y;simp only [Finset.mem_filter,mem_toFinset,Finset.mem_range];constructor
        · intro h;exact h.2
        · intro hy;refine ⟨?_,hy⟩;have:=qe.mem_iff.mpr (List.mem_range.mpr (by omega:y < a));exact (List.mem_filter.mp this).1
      rw [hset,card_range]
    have qj:∀ j,j < b→_H tail β[j]! =a+j:=fun j hj=>by
      rw [_m qc];have qH:a < β[j]!:=hβ_gt_a _ (by rw [_a hj];exact getElem_mem _);have hset:tail.toFinset.filter (· < β[j]!) =
          Finset.range a ∪ (β.take j).toFinset:=by
        ext y;simp only [Finset.mem_filter,mem_toFinset,Finset.mem_union,Finset.mem_range];constructor
        · rintro ⟨hy,hylt⟩;rcases lt_or_ge y a with hya | hya
          · left;exact hya
          · right;have hyβ:y ∈ β:=List.mem_filter.mpr ⟨hy,decide_eq_true hya⟩;rcases getElem_of_mem hyβ with ⟨u,hu,rfl⟩;have huj:u < j:=by
              by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hju
              · rw [_a hj] at hylt;omega
              · have:=hβ_inc.getElem_bang_lt hju hu;rw [_a hu] at this;omega
            have:β[u]=(β.take j)[u]'(by simp;omega):=by simp
            rw [this];exact getElem_mem _
        · rintro (hya | hy)
          · have hmem:=(List.mem_filter.mp (qe.mem_iff.mpr (List.mem_range.mpr hya))).1;exact ⟨hmem,by omega⟩
          · rcases getElem_of_mem hy with ⟨u,hu,rfl⟩;have hu':u < j:=by simp at hu;omega
            have hmem:(β.take j)[u] ∈ tail:=(List.mem_filter.mp (List.mem_of_mem_take (getElem_mem hu))).1;have hlt:(β.take j)[u] < β[j]!:=by
              rw [getElem_take,← _a (by omega)];exact hβ_inc.getElem_bang_lt hu' hj
            exact ⟨hmem,hlt⟩
      rw [hset,Finset.card_union_of_disjoint]
      · rw [card_range,List.toFinset_card_of_nodup]
        · simp;omega
        · exact (qc.filter _).sublist (List.take_sublist j β)
      · rw [Finset.disjoint_left];intro y hy1 hy2;have h1:=Finset.mem_range.mp hy1;have h2:=hβ_gt_a y (List.mem_of_mem_take (mem_toFinset.mp hy2));omega
    set T:=std tail;have qQ:T ∈ _bH b a:=by
      have qv:tail.Sublist G:=by
        rw [qf,qb];exact (List.sublist_append_right Bpre tail).trans (List.sublist_append_right _ _)
      rw [_bB]
      refine ⟨by simpa [ql] using _aK qc,
        (_a2 qc).mpr (hGD.sublist qv),qy,?_,?_⟩
      · dsimp only [T,std]
        rw [_a (by simp [ql];omega),getElem_map,
          ← _a (by omega:0 < tail.length),qd _ qk]
        exact qk
      · have qA:T.filter (fun x=>decide (a ≤ x))=β.map (_H tail):=by
          dsimp only [T,std,β];rw [filter_map];congr 1;refine filter_congr fun x hx=>?_;dsimp only [Function.comp_apply];rcases lt_or_ge x a with hxa | hxa
          · rw [qd x hxa]
          · have hxβ:x ∈ β:=List.mem_filter.mpr ⟨hx,decide_eq_true hxa⟩;rcases getElem_of_mem hxβ with ⟨j,hj,rfl⟩;rw [← _a hj] at hxa ⊢;rw [qj j hj];rw [decide_eq_true (by omega:a ≤ a+j),show q β[j]! =true from decide_eq_true hxa]
        rw [qA];apply List.ext_getElem
        · simp [b]
        · intro j hj1 hj2;rw [length_map] at hj1;rw [getElem_map,getElem_map,getElem_range,← _a hj1,qj j hj1];omega
    have qx:T.filter (fun x=>decide (x < a))=tail.filter (fun x=>decide (x < a)):=by
      dsimp only [T,std];rw [filter_map];have hfc:tail.filter ((fun x=>decide (x < a)) ∘ _H tail)=tail.filter (fun x=>decide (x < a)):=by
        refine filter_congr fun x hx=>?_;dsimp only [Function.comp_apply];rcases lt_or_ge x a with hxa | hxa
        · rw [qd x hxa]
        · have hxβ:x ∈ β:=List.mem_filter.mpr ⟨hx,decide_eq_true hxa⟩;rcases getElem_of_mem hxβ with ⟨j,hj,rfl⟩;have hbj:=hβ_gt_a _ (getElem_mem hj);rw [← _a hj] at hbj ⊢;rw [qj j hj];rw [decide_eq_false (by omega:¬ (a+j < a)),decide_eq_false (by omega:¬ (β[j]! < a))]
      rw [hfc]
      conv_rhs=>rw [← map_id' (tail.filter (fun x=>decide (x < a)))]
      exact map_congr_left fun x hx=>qd x (of_decide_eq_true (List.mem_filter.mp hx).2)
    set pre:=G.take (l+1)++Bpre;set ζ:=pre.map (· - (a - 1))++[0]++β.map (· - (a - 1));have qa:pre.length=l+1+k:=by simp [pre,hGpr.1,k]
    have qg:∀ x ∈ pre,a ≤ x:=fun x hx=>by
      rcases mem_append.mp hx with h1 | h2
      · exact qi x h1
      · exact qh x h2
    have hζ_sub_raw:(pre++[tail[0]!]++β).Sublist G:=by
      rw [qf,qb,← append_assoc];have qm:tail=tail[0]! :: tail.drop 1:=by
        have h:=_e (l:=tail) (k:=0) (by omega)
        simpa using h
      have hβ_eq:β=(tail.drop 1).filter q:=by
        dsimp only [β]
        conv_lhs=>rw [qm]
        rw [List.filter_cons];have hqf:q tail[0]! =false:=decide_eq_false (by omega:¬ (a ≤ tail[0]!));rw [hqf];simp
      have h1:([tail[0]!]++β).Sublist tail:=by
        rw [qm,hβ_eq,singleton_append];exact List.Sublist.cons_cons tail[0]! (List.filter_sublist)
      rw [append_assoc];exact (List.Sublist.refl pre).append h1
    have hζ_map_raw:ζ=(pre++[tail[0]!]++β).map (fun x=>if x < a then 0 else x - (a - 1)):=by
      dsimp only [ζ];simp only [List.map_append,List.map_singleton,if_pos qk];congr 1;congr 1
      · exact (map_congr_left fun x hx=>by have:=qg x hx;simp [show ¬ (x < a) by omega]).symm
      · exact (map_congr_left fun x hx=>by have:=hβ_gt_a x hx;simp [show ¬ (x < a) by omega]).symm
    have hζ_D:InD ζ:=by
      rw [hζ_map_raw,_K]
      · exact hGD.sublist hζ_sub_raw
      · intro x hx y hy;have qo:x=tail[0]!∨a ≤ x:=by
          rcases mem_append.mp hx with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · right;exact qg x h1a
            · left;exact mem_singleton.mp h1b
          · right;exact le_of_lt (hβ_gt_a x h2)
        have qp:y=tail[0]!∨a ≤ y:=by
          rcases mem_append.mp hy with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · right;exact qg y h1a
            · left;exact mem_singleton.mp h1b
          · right;exact le_of_lt (hβ_gt_a y h2)
        rcases qo with rfl | hxge <;> rcases qp with rfl | hyge <;>
          split_ifs <;> omega
    have hζ_perm:ζ.Perm (List.range (l+(n - a - b)+b+2)):=by
      rw [_c];refine ⟨by dsimp only [ζ];simp [qa,b];omega,?_,?_⟩
      · rw [hζ_map_raw];refine List.Nodup.map_on ?_ (hGpr.2.1.sublist hζ_sub_raw);intro x hx y hy hxy;have qo:x=tail[0]!∨a ≤ x:=by
          rcases mem_append.mp hx with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · right;exact qg x h1a
            · left;exact mem_singleton.mp h1b
          · right;exact le_of_lt (hβ_gt_a x h2)
        have qp:y=tail[0]!∨a ≤ y:=by
          rcases mem_append.mp hy with h1 | h2
          · rcases mem_append.mp h1 with h1a | h1b
            · right;exact qg y h1a
            · left;exact mem_singleton.mp h1b
          · right;exact le_of_lt (hβ_gt_a y h2)
        rcases qo with rfl | hxge <;> rcases qp with rfl | hyge <;>
          split_ifs at hxy <;> omega
      · intro z hz;rw [hζ_map_raw] at hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have hxlt:=hGpr.2.2 x (hζ_sub_raw.subset hx);split_ifs <;> omega
    have hζ_mem:ζ ∈ _aa l b (n - a - b):=by
      rw [_y];refine ⟨hζ_perm,hζ_D,hl,?_,?_,?_,?_,?_⟩
      · dsimp only [ζ]
        rw [_b (by simp [qa]),
          _b (by simp [qa]),
          _a (by simp [qa]),getElem_map,
          ← _a (by omega:0 < pre.length)]
        dsimp only [pre]
        rw [_b (by simp [hGpr.1]),
          _a (by simp [hGpr.1]),getElem_take,
          ← _a (by omega:0 < G.length)]
        omega
      · dsimp only [ζ]
        rw [_b (by simp [qa];omega),
          _b (by simp [qa];omega),
          _a (by simp [qa];omega),getElem_map,
          ← _a (by omega:l < pre.length)]
        dsimp only [pre]
        rw [_b (by simp [hGpr.1]),
          _a (by simp [hGpr.1]),getElem_take,
          ← _a (by omega:l < G.length),hGmax]
        omega
      · rw [_j];intro i j hij hj;have hζlen:ζ.length=l+k+b+2:=by simp [ζ,qa,b];omega
        have hltl:(ζ.take l).length=l:=by simp [hζlen];omega
        rw [hltl] at hj;have hg:∀ u,u < l→(ζ.take l)[u]! =G[u]! - (a - 1):=fun u hu=>by
          rw [_a (l:=ζ.take l) (by omega),getElem_take,
            ← _a (l:=ζ) (by omega)]
          dsimp only [ζ]
          rw [_b (by simp [qa];omega),
            _b (by simp [qa];omega),
            _a (by simp [qa];omega),getElem_map,
            ← _a (by omega:u < pre.length)]
          dsimp only [pre]
          rw [_b (by simp [hGpr.1];omega),
            _a (by simp [hGpr.1];omega),getElem_take,
            ← _a (by omega:u < G.length)]
        rw [hg i (by omega),hg j hj];have hlt:=hGinc.getElem_bang_lt hij (by simp [hGpr.1];omega)
        rw [_a (l:=G.take l) (by simp [hGpr.1];omega),getElem_take,
          ← _a (l:=G) (by omega)] at hlt
        rw [_a (l:=G.take l) (by simp [hGpr.1];omega),getElem_take,
          ← _a (l:=G) (by omega)] at hlt
        have hgei:a ≤ G[i]!:=by
          have:G[i]! ∈ G.take (l+1):=by
            rw [_a (by omega)];have h1:G[i]'(by omega)=(G.take (l+1))[i]'(by simp [hGpr.1];omega):=by simp
            rw [h1];exact getElem_mem _
          exact qi _ this
        omega
      · dsimp only [ζ];rw [show l+1+(n - a - b)=(pre.map (· - (a - 1))).length by simp [qa];omega];exact _R
      · have qT:ζ.drop (l+2+(n - a - b))=β.map (· - (a - 1)):=by
          dsimp only [ζ];rw [drop_append,drop_eq_nil_of_le (by simp [qa];omega),nil_append];simp [qa,show l+2+(n - a - b) - (l+1+k+1)=0 by omega]
        rw [qT,_j];intro i j hij hj;rw [length_map] at hj
        rw [_a (by rw [length_map];omega),getElem_map,
          _a (by rw [length_map];omega),getElem_map]
        have hlt:=hβ_inc.getElem_lt hij hj;have hgei:=hβ_gt_a _ (getElem_mem (by omega:i < β.length));omega
    have qE:_S l G ∈ _aY l n:=by
      dsimp only [_aY,_S];rw [mem_biUnion];refine ⟨a,Finset.mem_Icc.mpr ⟨qy,qI⟩,mem_biUnion.mpr ⟨b,Finset.mem_range.mpr (by omega),?_⟩⟩;rw [mem_image];exact ⟨(ζ,T),mem_product.mpr ⟨hζ_mem,qQ⟩,rfl⟩
    have qG:_aC l n (_S l G)=G:=by
      dsimp only [_aC,_S];have hζ_take:ζ.take (l+1+(n - a - b))=pre.map (· - (a - 1)):=by
        dsimp only [ζ]
        rw [append_assoc,take_append_of_le_length (by simp [qa];omega),
          take_of_length_le (by simp [qa];omega)]
      have hζ_drop:ζ.drop (l+2+(n - a - b))=β.map (· - (a - 1)):=by
        dsimp only [ζ];rw [drop_append,drop_eq_nil_of_le (by simp [qa];omega),nil_append];simp [qa,show l+2+(n - a - b) - (l+1+k+1)=0 by omega]
      change (ζ.take (l+1+(n - a - b))).map (·+(a - 1)) ++
          T.map (fun v=>if v < a then v else (ζ.drop (l+2+(n - a - b)))[v - a]!+(a - 1))=G
      rw [hζ_take,hζ_drop,map_map];have h1:pre.map ((·+(a - 1)) ∘ (· - (a - 1)))=pre:=by
        conv_rhs=>rw [← map_id' pre]
        exact map_congr_left fun x hx=>by
          dsimp only [Function.comp_apply];have:=qg x hx;omega
      have h2:T.map (fun v=>if v < a then v else (β.map (· - (a - 1)))[v - a]!+(a - 1))=tail:=by
        dsimp only [T,std];rw [map_map]
        conv_rhs=>rw [← map_id' tail]
        refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply];rcases lt_or_ge x a with hxa | hxa
        · rw [qd x hxa,if_pos hxa]
        · have hxβ:x ∈ β:=List.mem_filter.mpr ⟨hx,decide_eq_true hxa⟩;rcases getElem_of_mem hxβ with ⟨j,hj,rfl⟩
          rw [← _a hj,qj j hj,if_neg (by omega),
            show a+j - a=j by omega,_a (by rw [length_map];exact hj),
            getElem_map]
          have:=hβ_gt_a _ (getElem_mem hj);rw [_a hj];omega
      rw [h1,h2,qf,qb,← append_assoc]
    have qL:low G=low ((_S l G).2.2.2.filter (fun v=>decide (v < (_S l G).1))):=by
      change low G=low (T.filter (fun v=>decide (v < a)));rw [qx];set S:=tail.filter (fun x=>decide (x < a));have qz:a ∈ _r G:=by
        rw [_t];rcases getElem_of_mem h0B with ⟨t,ht,ht0⟩;refine ⟨0,l+1+t,by omega,by simp [B] at ht;omega,rfl,?_⟩;rw [_a (by simp [B] at ht;omega)];have:G[l+1+t]'(by simp [B] at ht;omega)=B[t]'ht:=by
          simp only [B,getElem_drop]
        rw [this,ht0];omega
      have hGne:(_r G).Nonempty:=⟨a,qz⟩;have qn:∀ x < a,x ∈ _r G↔x ∈ _r S:=fun x hxa=>by
        simp only [_t];have qF:G.filter (fun v=>decide (v < a))=S:=by
          rw [qf,qb,filter_append,filter_append];have h1:(G.take (l+1)).filter (fun v=>decide (v < a))=[] :=
            filter_eq_nil_iff.mpr fun v hv=>by have:=qi v hv;simp;omega
          have h2:Bpre.filter (fun v=>decide (v < a))=[] :=
            filter_eq_nil_iff.mpr fun v hv=>by have:=qh v hv;simp;omega
          rw [h1,h2];simp [S]
        constructor
        · rintro ⟨i,j,hij,hj,hix,hjx⟩;have hiq:decide (G[i]! < a)=true:=by rw [hix];exact decide_eq_true hxa
          have hjq:decide (G[j]! < a)=true:=decide_eq_true (by omega);have hpi:=_l (l:=G) (q:=fun v=>decide (v < a)) (by omega) hiq;have hpj:=_l (l:=G) (q:=fun v=>decide (v < a)) hj hjq;have qM:=_u (l:=G) (q:=fun v=>decide (v < a)) hij hj hiq;rw [qF] at hpi hpj;exact ⟨_,_,qM,hpj.1,hpi.2.trans hix,hpj.2.trans_lt hjx⟩
        · rintro ⟨i,j,hij,hj,hix,hjx⟩;rw [← qF] at hj hix hjx;obtain ⟨g,hmono,hglen⟩:=_P (List.filter_sublist (l:=G) (p:=fun v=>decide (v < a)));have hgi:=hglen i (by omega);have hgj:=hglen j hj;exact ⟨g i,g j,hmono i j hij hj,hgj.1,hgi.2.trans hix,hgj.2.trans_lt hjx⟩
      by_cases hSne:(_r S).Nonempty
      · unfold low;rw [dif_pos hGne,dif_pos hSne];have qB:(_r S).min' hSne < a:=by
          have:=_az qe hSne;unfold low at this;rw [dif_pos hSne] at this;exact this
        apply le_antisymm
        · exact Finset.min'_le _ _ ((qn _ qB).mpr (Finset.min'_mem _ hSne))
        · have hmG_le:(_r G).min' hGne ≤ (_r S).min' hSne :=
            Finset.min'_le _ _ ((qn _ qB).mpr (Finset.min'_mem _ hSne))
          exact Finset.min'_le _ _ ((qn _ (by omega)).mp (Finset.min'_mem _ hGne))
      · have qU:low S=a:=by
          unfold low;rw [dif_neg hSne];exact qe.length_eq.trans length_range
        rw [qU];unfold low;rw [dif_pos hGne];apply le_antisymm
        · exact Finset.min'_le _ _ qz
        · by_contra hlt;exact hSne ⟨(_r G).min' hGne,(qn _ (by omega)).mp (Finset.min'_mem _ hGne)⟩
    exact ⟨qE,qG,qL⟩
private lemma _cL {l n a b:ℕ} (_hl:1 ≤ l) (ha1:1 ≤ a) (han:a ≤ n)
    (hba:b ≤ n - a) {ζ T:List ℕ} (hζ:ζ ∈ _aa l b (n - a - b)) (hT:T ∈ _bH b a) :
    InD (_aC l n (a,b,ζ,T)):=by
    set k:=n - a - b;have hkab:k+a+b=n:=by omega
    rcases _y.mp hζ with ⟨hζperm,hζD,_,hζ0,hζmax,hζinc,hζzero,hζdrop_inc⟩;rcases _bB.mp hT with ⟨hTperm,hTD,_,hT0,hTbig⟩;have hζpr:=(_c ζ).mp hζperm;have hTpr:=(_c T).mp hTperm;set ζpre:=ζ.take (l+1+k);set βζ:=ζ.drop (l+2+k);have hζsplit:ζ=ζpre++[0]++βζ:=by
      have h:=_e (l:=ζ) (k:=l+1+k) (by omega);rw [hζzero] at h;simpa [ζpre,βζ,show l+1+k+1=l+2+k by omega] using h
    have hζpre_len:ζpre.length=l+1+k:=by simp [ζpre,hζpr.1];omega
    have hβζ_len:βζ.length=b:=by simp [βζ,hζpr.1];omega
    have hζpre_pos:∀ v ∈ ζpre,1 ≤ v∧v < l+k+b+2:=fun v hv=>by
      have hlt:=hζpr.2.2 v (List.mem_of_mem_take hv);have hne0:v≠0:=by
        intro rfl;have hnd:=hζpr.2.1;rw [hζsplit] at hnd;exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 0 hv 0 (by simp) rfl
      omega
    have hβζ_ge2:∀ v ∈ βζ,2 ≤ v∧v < l+k+b+2:=fun v hv=>by
      have hlt:=hζpr.2.2 v (List.mem_of_mem_drop hv);have hnd:=hζpr.2.1;rw [hζsplit] at hnd;have hne0:v≠0:=by
        intro rfl;exact (nodup_append.mp hnd).2.2 0 (by simp) 0 hv rfl
      have h1in:1 ∈ ζpre:=by
        rw [← hζ0,_a (by rw [hζpr.1];omega)];have:ζ[0]'(by rw [hζpr.1];omega)=(ζ.take (l+1+k))[0]'(by simp [hζpr.1]):=by simp
        rw [this];exact getElem_mem _
      have hne1:v≠1:=by
        intro rfl;exact (nodup_append.mp hnd).2.2 1 (by simp [h1in]) 1 hv rfl
      omega
    set f:ℕ→ℕ:=fun v=>if v < a then v else βζ[v - a]!+(a - 1);set pre':=ζpre.map (·+(a - 1));set tail':=T.map f;set G:=pre'++tail';have qa:pre'.length=l+1+k:=by simp [pre',hζpre_len]
    have qc:tail'.length=a+b:=by simp [tail',hTpr.1]
    have qK:G.length=l+n+1:=by simp [G,qa,qc];omega
    have ql:∀ u v,u < a+b→v < a+b→(f u < f v↔u < v):=fun u v hu hv=>by
      dsimp only [f];rcases lt_or_ge u a with hua | hua <;> rcases lt_or_ge v a with hva | hva
      · simp [hua,hva]
      · have hge2:=hβζ_ge2 (βζ[v - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2;simp only [if_pos hua,if_neg (by omega:¬ (v < a))];omega
      · have hge2:=hβζ_ge2 (βζ[u - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2;simp only [if_neg (by omega:¬ (u < a)),if_pos hva];omega
      · simp only [if_neg (by omega:¬ (u < a)),if_neg (by omega:¬ (v < a))];constructor
        · intro hlt;by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hvu
          · omega
          · have:=hζdrop_inc.getElem_bang_lt (i:=v - a) (j:=u - a) (by omega) (by omega);omega
        · intro huv;have:=hζdrop_inc.getElem_bang_lt (i:=u - a) (j:=v - a) (by omega) (by omega);omega
    have qj:InD tail':=by
      dsimp only [tail'];rw [_K]
      · exact hTD
      · intro u hu v hv;exact ql u v (hTpr.2.2 u hu) (hTpr.2.2 v hv)
    have qp:tail'[0]! =T[0]!:=by
      dsimp only [tail'];rw [_a (by simp [hTpr.1];omega),getElem_map,← _a (by omega:0 < T.length)];dsimp only [f];rw [if_pos hT0]
    have hζemb_D:InD (pre'++[tail'[0]!]++βζ.map (·+(a - 1))):=by
      have heq:pre'++[tail'[0]!]++βζ.map (·+(a - 1)) =
          ζ.map (fun v=>if v=0 then tail'[0]! else v+(a - 1)):=by
        conv_rhs=>rw [hζsplit]
        simp only [List.map_append,List.map_singleton,↓reduceIte];congr 1;congr 1
        · exact map_congr_left fun v hv=>by have:=hζpre_pos v hv;simp [show v≠0 by omega]
        · exact map_congr_left fun v hv=>by have:=hβζ_ge2 v hv;simp [show v≠0 by omega]
      rw [heq,_K]
      · exact hζD
      · intro u hu v hv;rw [qp];by_cases hu0:u=0 <;> by_cases hv0:v=0 <;> simp only [hu0,hv0,↓reduceIte] <;> omega
    have qk:∀ u,u < l+1+k→G[u]! =ζ[u]!+(a - 1)∧a ≤ G[u]!:=fun u hu=>by
      dsimp only [G,pre']
      rw [_b (by simp [hζpre_len];omega),
        _a (by simp [hζpre_len];omega),getElem_map,
        ← _a (by omega:u < ζpre.length)]
      have hget:ζpre[u]! =ζ[u]!:=by
        rw [_a (by omega),_a (by omega)];simp [ζpre]
      have hpos:=hζpre_pos (ζpre[u]'(by omega)) (getElem_mem _);rw [← _a (by omega),hget] at hpos;exact ⟨by rw [hget],by omega⟩
    have qf:∀ u,l+1+k ≤ u→u < l+n+1→G[u]! =f (T[u - (l+1+k)]!):=fun u hu1 hu2=>by
      dsimp only [G,tail']
      rw [_d (by omega) (by rw [length_append,qa,qc];omega),
        qa,_a (by simp [hTpr.1];omega),getElem_map,
        _a (by omega)]
    have qd:∀ u v,l+1+k ≤ u→u < v→v < l+n+1 →
        a ≤ G[u]!→a ≤ G[v]!→G[u]! < G[v]!:=fun u v hu1 huv hv hgu hgv=>by
      have hgu':=qf u hu1 (by omega);have hgv':=qf v (by omega) hv;set u':=u - (l+1+k);set v':=v - (l+1+k);have qm:u' < T.length:=by rw [hTpr.1];omega
      have qu:v' < T.length:=by rw [hTpr.1];omega
      have qe:a ≤ T[u']!:=by
        by_contra hlt;push Not at hlt;rw [hgu'] at hgu;dsimp only [f] at hgu;rw [if_pos hlt] at hgu;omega
      have qM:a ≤ T[v']!:=by
        by_contra hlt;push Not at hlt;rw [hgv'] at hgv;dsimp only [f] at hgv;rw [if_pos hlt] at hgv;omega
      have hpu:=_l (l:=T) (q:=fun w=>decide (a ≤ w)) qm (decide_eq_true qe);have hpv:=_l (l:=T) (q:=fun w=>decide (a ≤ w)) qu (decide_eq_true qM);have hpos_lt:=_u (l:=T) (q:=fun w=>decide (a ≤ w)) (by omega:u' < v') qu
        (decide_eq_true qe)
      rw [hTbig] at hpu hpv;rw [_a hpu.1,getElem_map,getElem_range] at hpu;rw [_a hpv.1,getElem_map,getElem_range] at hpv;have hTlt:T[u']! < T[v']!:=by omega
      rw [hgu',hgv']
      exact (ql _ _ (by rw [_a qm];exact hTpr.2.2 _ (getElem_mem _))
        (by rw [_a qu];exact hTpr.2.2 _ (getElem_mem _))).mpr hTlt
    set ζemb:=pre'++[tail'[0]!]++βζ.map (·+(a - 1));have hζemb_len:ζemb.length=l+k+b+2:=by simp [ζemb,qa,hβζ_len];omega
    have hG_to_ζemb:∀ u,u < l+n+1→(u < l+1+k∨u=l+1+k∨a ≤ G[u]!) →
        let idx:=if u < l+1+k then u
          else if u=l+1+k then l+1+k
          else l+2+k+((T.take (u - (l+1+k))).filter (fun w=>decide (a ≤ w))).length
        idx < ζemb.length∧ζemb[idx]! =G[u]!:=by
      intro u hu hcase;dsimp only;by_cases hu1:u < l+1+k
      · rw [if_pos hu1];refine ⟨by omega,?_⟩;dsimp only [ζemb,G]
        rw [_b (by simp [qa];omega),
          _b (by omega),_b (by omega)]
      · rw [if_neg hu1];by_cases hu2:u=l+1+k
        · rw [if_pos hu2];refine ⟨by omega,?_⟩;subst hu2;dsimp only [ζemb,G]
          rw [show l+1+k=pre'.length by omega,_R,
            _d (le_refl _) (by rw [length_append,qa,qc];omega),
            Nat.sub_self]
        · rw [if_neg hu2];have hgu:a ≤ G[u]!:=by rcases hcase with h | h | h;exact absurd h hu1;exact absurd h hu2;exact h
          have hgu':=qf u (by omega) hu;set u':=u - (l+1+k);have qm:u' < T.length:=by rw [hTpr.1];omega
          have qe:a ≤ T[u']!:=by
            by_contra hlt;push Not at hlt;rw [hgu'] at hgu;dsimp only [f] at hgu;rw [if_pos hlt] at hgu;omega
          have hpu:=_l (l:=T) (q:=fun w=>decide (a ≤ w)) qm (decide_eq_true qe);rw [hTbig] at hpu;have qr:((T.take u').filter (fun w=>decide (a ≤ w))).length < b:=by simpa using hpu.1
          rw [_a hpu.1,getElem_map,getElem_range] at hpu;refine ⟨by omega,?_⟩;dsimp only [ζemb];rw [_d (by simp [qa];omega) (by simp [qa,hβζ_len];omega)];simp only [length_append,qa,length_singleton]
          rw [show l+2+k+((T.take u').filter (fun w=>decide (a ≤ w))).length - (l+1+k+1) =
              ((T.take u').filter (fun w=>decide (a ≤ w))).length by omega,
            _a (by rw [length_map,hβζ_len];exact qr),getElem_map,
            ← _a (by omega:((T.take u').filter (fun w=>decide (a ≤ w))).length < βζ.length)]
          rw [hgu'];dsimp only [f];rw [if_neg (by omega),← hpu.2,Nat.add_sub_cancel]
    have qb:∀ u v,u < v→v < l+n+1 →
        (u < l+1+k∨u=l+1+k∨a ≤ G[u]!) →
        (v < l+1+k∨v=l+1+k∨a ≤ G[v]!) →
        (if u < l+1+k then u else if u=l+1+k then l+1+k
          else l+2+k+((T.take (u - (l+1+k))).filter (fun w=>decide (a ≤ w))).length) <
        (if v < l+1+k then v else if v=l+1+k then l+1+k
          else l+2+k+((T.take (v - (l+1+k))).filter (fun w=>decide (a ≤ w))).length):=by
      intro u v huv hv hcu hcv;by_cases hu1:u < l+1+k
      · rw [if_pos hu1];by_cases hv1:v < l+1+k
        · rw [if_pos hv1];exact huv
        · rw [if_neg hv1];by_cases hv2:v=l+1+k
          · rw [if_pos hv2];omega
          · rw [if_neg hv2];omega
      · rw [if_neg hu1];have hv1:¬ (v < l+1+k):=by omega
        have hv2:¬ (v=l+1+k):=by omega
        rw [if_neg hv1,if_neg hv2];by_cases hu2:u=l+1+k
        · rw [if_pos hu2];omega
        · rw [if_neg hu2];have hgu:a ≤ G[u]!:=by rcases hcu with h | h | h;exact absurd h hu1;exact absurd h hu2;exact h
          have hgu':=qf u (by omega) (by omega);have qe:a ≤ T[u - (l+1+k)]!:=by
            by_contra hlt;push Not at hlt;rw [hgu'] at hgu;dsimp only [f] at hgu;rw [if_pos hlt] at hgu;omega
          have:=_u (l:=T) (q:=fun w=>decide (a ≤ w))
            (u:=u - (l+1+k)) (v:=v - (l+1+k)) (by omega) (by rw [hTpr.1];omega) (decide_eq_true qe)
          omega
    change InD G;constructor
    · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qK] at ht;by_cases hi:l+1+k ≤ i
      · have hg:∀ u,l+1+k ≤ u→u < l+n+1→G[u]! =tail'[u - (l+1+k)]!:=fun u hu1 hu2=>by
          dsimp only [G];rw [_d (by omega) (by rw [length_append,qa,qc];omega),qa]
        rw [hg j (by omega) (by omega),hg i hi (by omega)] at h1;rw [hg i hi (by omega),hg t (by omega) ht] at h2;rw [hg t (by omega) ht,hg k' (by omega) (by omega)] at h3;exact qj.1 (i - (l+1+k)) (j - (l+1+k)) (k' - (l+1+k)) (t - (l+1+k))
          (by omega) (by omega) (by omega) (by rw [qc];omega) ⟨h1,h2,h3⟩
      · have qN:a ≤ G[i]!:=(qk i (not_le.mp hi)).2;have qt:a ≤ G[t]!:=le_trans qN (le_of_lt h2);have qO:a ≤ G[k']!:=le_trans qt (le_of_lt h3);have qF:k' < l+1+k:=by
          by_contra hkge;have:=qd k' t (not_lt.mp hkge) hkt ht qO qt;exact absurd h3 (not_lt.mpr (le_of_lt this))
        have qE:i < l+1+k∨i=l+1+k∨a ≤ G[i]!:=Or.inl (not_le.mp hi);have qx:j < l+1+k∨j=l+1+k∨a ≤ G[j]!:=Or.inl (lt_trans hjk qF);have qs:k' < l+1+k∨k'=l+1+k∨a ≤ G[k']!:=Or.inl qF;have qJ:t < l+1+k∨t=l+1+k∨a ≤ G[t]!:=Or.inr (Or.inr qt);have hmi:=hG_to_ζemb i (lt_trans (lt_trans hij hjk) (lt_trans hkt ht)) qE;have hmj:=hG_to_ζemb j (lt_trans hjk (lt_trans hkt ht)) qx;have hmk:=hG_to_ζemb k' (lt_trans hkt ht) qs;have hmt:=hG_to_ζemb t ht qJ;exact hζemb_D.1 _ _ _ _
          (qb i j hij (lt_trans hjk (lt_trans hkt ht)) qE qx)
          (qb j k' hjk (lt_trans hkt ht) qx qs)
          (qb k' t hkt ht qs qJ) hmt.1
          ⟨by rw [hmj.2,hmi.2];exact h1,by rw [hmi.2,hmt.2];exact h2,by rw [hmt.2,hmk.2];exact h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qK] at hi₆;by_cases hi1:l+1+k ≤ i₁
      · have hg:∀ u,l+1+k ≤ u→u < l+n+1→G[u]! =tail'[u - (l+1+k)]!:=fun u hu1 hu2=>by
          dsimp only [G];rw [_d (by omega) (by rw [length_append,qa,qc];omega),qa]
        rw [hg i₄ (by omega) (by omega),hg i₁ hi1 (by omega)] at h1;rw [hg i₁ hi1 (by omega),hg i₅ (by omega) (by omega)] at h2;rw [hg i₅ (by omega) (by omega),hg i₂ (by omega) (by omega)] at h3;rw [hg i₂ (by omega) (by omega),hg i₆ (by omega) hi₆] at h4;rw [hg i₆ (by omega) hi₆,hg i₃ (by omega) (by omega)] at h5;exact qj.2 (i₁ - (l+1+k)) (i₂ - (l+1+k)) (i₃ - (l+1+k))
          (i₄ - (l+1+k)) (i₅ - (l+1+k)) (i₆ - (l+1+k))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [qc];omega) ⟨h1,h2,h3,h4,h5⟩
      · have qB:i₁ < l+1+k:=not_le.mp hi1;have qC:a ≤ G[i₁]!:=(qk i₁ qB).2;have qD:a ≤ G[i₅]!:=le_trans qC (le_of_lt h2);have qG:a ≤ G[i₂]!:=le_trans qD (le_of_lt h3);have qy:a ≤ G[i₆]!:=le_trans qG (le_of_lt h4);have qI:a ≤ G[i₃]!:=le_trans qy (le_of_lt h5);have qn:i₁ < l+1+k∨i₁=l+1+k∨a ≤ G[i₁]!:=Or.inl qB;have qg:i₂ < l+1+k∨i₂=l+1+k∨a ≤ G[i₂]!:=Or.inr (Or.inr qG);have qi:i₃ < l+1+k∨i₃=l+1+k∨a ≤ G[i₃]!:=Or.inr (Or.inr qI);have qh:i₅ < l+1+k∨i₅=l+1+k∨a ≤ G[i₅]!:=Or.inr (Or.inr qD);have qq:i₆ < l+1+k∨i₆=l+1+k∨a ≤ G[i₆]!:=Or.inr (Or.inr qy);rcases le_or_gt a G[i₄]! with h4_ge | h4_lt
        · have qv:i₄ < l+1+k∨i₄=l+1+k∨a ≤ G[i₄]!:=Or.inr (Or.inr h4_ge);have hm1:=hG_to_ζemb i₁ (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans h12 h23) h34) h45) h56) hi₆) qn;have hm2:=hG_to_ζemb i₂ (lt_trans (lt_trans (lt_trans (lt_trans h23 h34) h45) h56) hi₆) qg;have hm3:=hG_to_ζemb i₃ (lt_trans (lt_trans (lt_trans h34 h45) h56) hi₆) qi;have hm4:=hG_to_ζemb i₄ (lt_trans (lt_trans h45 h56) hi₆) qv;have hm5:=hG_to_ζemb i₅ (lt_trans h56 hi₆) qh;have hm6:=hG_to_ζemb i₆ hi₆ qq;exact hζemb_D.2 _ _ _ _ _ _
            (qb i₁ i₂ h12 (lt_trans (lt_trans (lt_trans (lt_trans h23 h34) h45) h56) hi₆) qn qg)
            (qb i₂ i₃ h23 (lt_trans (lt_trans (lt_trans h34 h45) h56) hi₆) qg qi)
            (qb i₃ i₄ h34 (lt_trans (lt_trans h45 h56) hi₆) qi qv)
            (qb i₄ i₅ h45 (lt_trans h56 hi₆) qv qh)
            (qb i₅ i₆ h56 hi₆ qh qq) hm6.1
            ⟨by rw [hm4.2,hm1.2];exact h1,by rw [hm1.2,hm5.2];exact h2,
             by rw [hm5.2,hm2.2];exact h3,by rw [hm2.2,hm6.2];exact h4,
             by rw [hm6.2,hm3.2];exact h5⟩
        · have qz:l+1+k ≤ i₄:=by
            by_contra hlt;exact absurd ((qk i₄ (not_le.mp hlt)).2) (not_le.mpr h4_lt)
          have qA:i₃ < l+1+k:=by
            by_contra hge;have:=qd i₃ i₆ (not_lt.mp hge) (lt_trans (lt_trans h34 h45) h56) hi₆ qI qy;exact absurd h5 (not_lt.mpr (le_of_lt this))
          have qo:l+1+k < i₅:=lt_of_le_of_lt qz h45;have qw:l+1+k < l+1+k∨l+1+k=l+1+k∨a ≤ G[l+1+k]!:=Or.inr (Or.inl rfl);have qH:l+1+k < l+n+1:=lt_trans qo (lt_trans h56 hi₆);have hm1:=hG_to_ζemb i₁ (lt_trans (lt_trans (lt_trans (lt_trans (lt_trans h12 h23) h34) h45) h56) hi₆) qn;have hm2:=hG_to_ζemb i₂ (lt_trans (lt_trans (lt_trans (lt_trans h23 h34) h45) h56) hi₆) qg;have hm3:=hG_to_ζemb i₃ (lt_trans (lt_trans (lt_trans h34 h45) h56) hi₆) qi;have hmM:=hG_to_ζemb (l+1+k) qH qw;have hm5:=hG_to_ζemb i₅ (lt_trans h56 hi₆) qh;have hm6:=hG_to_ζemb i₆ hi₆ qq;have qL:G[l+1+k]! < G[i₁]!:=by
            have hGM:G[l+1+k]! =tail'[0]!:=by
              dsimp only [G];rw [_d (by rw [qa]) (by rw [length_append,qa,qc];omega),qa,Nat.sub_self]
            rw [hGM,qp];exact lt_of_lt_of_le hT0 qC
          exact hζemb_D.2 _ _ _ _ _ _
            (qb i₁ i₂ h12 (lt_trans (lt_trans (lt_trans (lt_trans h23 h34) h45) h56) hi₆) qn qg)
            (qb i₂ i₃ h23 (lt_trans (lt_trans (lt_trans h34 h45) h56) hi₆) qg qi)
            (qb i₃ (l+1+k) qA qH qi qw)
            (qb (l+1+k) i₅ qo (lt_trans h56 hi₆) qw qh)
            (qb i₅ i₆ h56 hi₆ qh qq) hm6.1
            ⟨by rw [hmM.2,hm1.2];exact qL,by rw [hm1.2,hm5.2];exact h2,
             by rw [hm5.2,hm2.2];exact h3,by rw [hm2.2,hm6.2];exact h4,
             by rw [hm6.2,hm3.2];exact h5⟩
private lemma _bL {l n:ℕ} (hl:1 ≤ l) (hn:1 ≤ n)
    {x:ℕ × ℕ × List ℕ × List ℕ} (hx:x ∈ _aY l n) :
    _aC l n x ∈ _bS l n∧_S l (_aC l n x)=x:=by
    rcases mem_biUnion.mp hx with ⟨a,haIcc,hx1⟩;rcases mem_biUnion.mp hx1 with ⟨b,hbRng,hx2⟩;rcases mem_image.mp hx2 with ⟨⟨ζ,T⟩,hprod,rfl⟩;rcases mem_product.mp hprod with ⟨hζ,hT⟩;rcases Finset.mem_Icc.mp haIcc with ⟨ha1,han⟩;have hba:b ≤ n - a:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hbRng);set k:=n - a - b;have hkab:k+a+b=n:=by omega
    have qm:InD (_aC l n (a,b,ζ,T)):=_cL hl ha1 han hba hζ hT;rcases _y.mp hζ with ⟨hζperm,hζD,_,hζ0,hζmax,hζinc,hζzero,hζdrop_inc⟩;rcases _bB.mp hT with ⟨hTperm,hTD,_,hT0,hTbig⟩;have hζpr:=(_c ζ).mp hζperm;have hTpr:=(_c T).mp hTperm;set ζpre:=ζ.take (l+1+k);set βζ:=ζ.drop (l+2+k);have hζsplit:ζ=ζpre++[0]++βζ:=by
      have h:=_e (l:=ζ) (k:=l+1+k) (by omega);rw [hζzero] at h;simpa [ζpre,βζ,show l+1+k+1=l+2+k by omega] using h
    have hζpre_len:ζpre.length=l+1+k:=by simp [ζpre,hζpr.1];omega
    have hβζ_len:βζ.length=b:=by simp [βζ,hζpr.1];omega
    have hζpre_pos:∀ v ∈ ζpre,1 ≤ v∧v < l+k+b+2:=fun v hv=>by
      have hlt:=hζpr.2.2 v (List.mem_of_mem_take hv);have hne0:v≠0:=by
        intro rfl;have hnd:=hζpr.2.1;rw [hζsplit] at hnd;exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 0 hv 0 (by simp) rfl
      omega
    have hβζ_ge2:∀ v ∈ βζ,2 ≤ v∧v < l+k+b+2:=fun v hv=>by
      have hlt:=hζpr.2.2 v (List.mem_of_mem_drop hv);have hnd:=hζpr.2.1;rw [hζsplit] at hnd;have hne0:v≠0:=by
        intro rfl;exact (nodup_append.mp hnd).2.2 0 (by simp) 0 hv rfl
      have h1in:1 ∈ ζpre:=by
        rw [← hζ0,_a (by rw [hζpr.1];omega)];have:ζ[0]'(by rw [hζpr.1];omega)=(ζ.take (l+1+k))[0]'(by simp [hζpr.1]):=by simp
        rw [this];exact getElem_mem _
      have hne1:v≠1:=by
        intro rfl;exact (nodup_append.mp hnd).2.2 1 (by simp [h1in]) 1 hv rfl
      omega
    set f:ℕ→ℕ:=fun v=>if v < a then v else βζ[v - a]!+(a - 1);set pre':=ζpre.map (·+(a - 1));set tail':=T.map f;set G:=pre'++tail';have qh:pre'.length=l+1+k:=by simp [pre',hζpre_len]
    have qb:tail'.length=a+b:=by simp [tail',hTpr.1]
    have qo:G.length=l+n+1:=by simp [G,qh,qb];omega
    have qa:∀ u v,u < a+b→v < a+b→(f u < f v↔u < v):=fun u v hu hv=>by
      dsimp only [f];rcases lt_or_ge u a with hua | hua <;> rcases lt_or_ge v a with hva | hva
      · simp [hua,hva]
      · have hge2:=hβζ_ge2 (βζ[v - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2;simp only [if_pos hua,if_neg (by omega:¬ (v < a))];omega
      · have hge2:=hβζ_ge2 (βζ[u - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2;simp only [if_neg (by omega:¬ (u < a)),if_pos hva];omega
      · simp only [if_neg (by omega:¬ (u < a)),if_neg (by omega:¬ (v < a))];constructor
        · intro hlt;by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hvu
          · omega
          · have:=hζdrop_inc.getElem_bang_lt (i:=v - a) (j:=u - a) (by omega) (by omega);omega
        · intro huv;have:=hζdrop_inc.getElem_bang_lt (i:=u - a) (j:=v - a) (by omega) (by omega);omega
    have qf:tail'.filter (fun v=>decide (a ≤ v))=βζ.map (·+(a - 1)):=by
      dsimp only [tail'];rw [filter_map];have hfc:T.filter ((fun v=>decide (a ≤ v)) ∘ f)=T.filter (fun v=>decide (a ≤ v)):=by
        refine filter_congr fun v hv=>?_;dsimp only [Function.comp_apply,f];have hvlt:=hTpr.2.2 v hv;rcases lt_or_ge v a with hva | hva
        · simp [hva,show ¬ (a ≤ v) by omega]
        · have hge2:=hβζ_ge2 (βζ[v - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2
          rw [if_neg (by omega:¬ (v < a)),decide_eq_true (by omega:a ≤ βζ[v - a]!+(a - 1)),
            decide_eq_true hva]
      rw [hfc,hTbig,map_map];apply List.ext_getElem
      · simp [hβζ_len]
      · intro j hj1 hj2;rw [length_map,length_range] at hj1;rw [getElem_map,getElem_map,getElem_range];dsimp only [Function.comp_apply,f];rw [if_neg (by omega),show j+a - a=j by omega,_a (by omega)]
    have qn:tail'[0]! =T[0]!:=by
      dsimp only [tail'];rw [_a (by simp [hTpr.1];omega),getElem_map,← _a (by omega:0 < T.length)];dsimp only [f];rw [if_pos hT0]
    have qc:∀ u,u < l+1+k→G[u]! =ζ[u]!+(a - 1)∧a ≤ G[u]!:=fun u hu=>by
      dsimp only [G,pre']
      rw [_b (by simp [hζpre_len];omega),
        _a (by simp [hζpre_len];omega),getElem_map,
        ← _a (by omega:u < ζpre.length)]
      have hget:ζpre[u]! =ζ[u]!:=by
        rw [_a (by omega),_a (by omega)];simp [ζpre]
      have hpos:=hζpre_pos (ζpre[u]'(by omega)) (getElem_mem _);rw [← _a (by omega),hget] at hpos;exact ⟨by rw [hget],by omega⟩
    have hGD:InD G:=qm;have qj:G.Perm (List.range (l+n+1)):=by
      rw [_c];refine ⟨qo,?_,?_⟩
      · dsimp only [G,pre',tail'];rw [nodup_append]
        refine ⟨List.Nodup.map (fun _ _ h=>by omega) (hζpr.2.1.sublist (List.take_sublist _ ζ)),
          List.Nodup.map_on (fun u hu v hv hEq=>by
            have hu':=hTpr.2.2 u hu;have hv':=hTpr.2.2 v hv;by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
            · have:=(qa u v hu' hv').mpr hlt;omega
            · have:=(qa v u hv' hu').mpr hgt;omega) hTpr.2.1,?_⟩
        intro u hu v hv;rcases mem_map.mp hu with ⟨x',hx',rfl⟩;rcases mem_map.mp hv with ⟨y',hy',rfl⟩;have hxpos:=hζpre_pos x' hx';have qs:=hTpr.2.2 y' hy';dsimp only [f];split_ifs with hya
        · omega
        · intro hEq;have hmemβ:βζ[y' - a]! ∈ βζ:=by
            rw [_a (by omega)];exact getElem_mem _
          have hnd:=hζpr.2.1;rw [hζsplit] at hnd;have:=(nodup_append.mp hnd).2.2 x' (List.mem_append_left _ hx') (βζ[y' - a]!) hmemβ;omega
      · intro v hv;rcases mem_append.mp hv with h1 | h2
        · rcases mem_map.mp h1 with ⟨x',hx',rfl⟩;have:=hζpre_pos x' hx';omega
        · rcases mem_map.mp h2 with ⟨y',hy',rfl⟩;have qs:=hTpr.2.2 y' hy';dsimp only [f];split_ifs with hya
          · omega
          · have hge2:=hβζ_ge2 (βζ[y' - a]'(by omega)) (getElem_mem _);rw [← _a (by omega)] at hge2;omega
    have qq:G ∈ _bS l n:=by
      rw [_5,_w];refine ⟨⟨qj,hGD,?_,?_⟩,?_⟩
      · have:=(qc l (by omega)).1;rw [hζmax] at this;omega
      · rw [_j];intro i j hij hj;have hltl:(G.take l).length=l:=by simp [qo];omega
        rw [hltl] at hj
        rw [_a (l:=G.take l) (by omega),getElem_take,← _a (l:=G) (by omega),
          (qc i (by omega)).1]
        rw [_a (l:=G.take l) (by omega),getElem_take,← _a (l:=G) (by omega),
          (qc j (by omega)).1]
        have hlt:=hζinc.getElem_bang_lt hij (by simp [hζpr.1];omega)
        rw [_a (l:=ζ.take l) (by simp [hζpr.1];omega),getElem_take,
          ← _a (l:=ζ) (by omega)] at hlt
        rw [_a (l:=ζ.take l) (by simp [hζpr.1];omega),getElem_take,
          ← _a (l:=ζ) (by omega)] at hlt
        omega
      · have h0T:0 ∈ T:=hTperm.mem_iff.mpr (List.mem_range.mpr (by omega));have qr:0 ∈ tail':=mem_map.mpr ⟨0,h0T,by dsimp only [f];rw [if_pos (by omega)]⟩;have qe:G.drop (l+1)=(ζpre.drop (l+1)).map (·+(a - 1))++tail':=by
          dsimp only [G,pre'];rw [List.drop_append_of_le_length (by rw [length_map,hζpre_len];omega),List.map_drop]
        rw [qe];exact List.mem_append_right _ qr
    have qk:_S l G=(a,b,ζ,T):=by
      have hG0:G[0]! =a:=by have:=(qc 0 (by omega)).1;rw [hζ0] at this;omega
      have qe:G.drop (l+1)=(ζpre.drop (l+1)).map (·+(a - 1))++tail':=by
        dsimp only [G,pre'];rw [List.drop_append_of_le_length (by rw [length_map,hζpre_len];omega),List.map_drop]
      have htw:=_ah (q:=fun v=>decide (a ≤ v))
        (l₁:=(ζpre.drop (l+1)).map (·+(a - 1))) (l₂:=tail')
        (fun v hv=>by
          rcases mem_map.mp hv with ⟨w,hw,rfl⟩
          have:=hζpre_pos w (List.mem_of_mem_drop hw);exact decide_eq_true (by omega))
        (fun h=>by have:=congrArg List.length h;rw [qb] at this;simp at this;omega)
        (by dsimp only at hT0;rw [qn];exact decide_eq_false (by omega:¬ (a ≤ T[0]!)))
      rw [← qe] at htw;have qp:G.take (l+1)=(ζpre.take (l+1)).map (·+(a - 1)):=by
        dsimp only [G,pre'];rw [take_append_of_le_length (by rw [length_map,hζpre_len];omega),← List.map_take]
      have ql:G.take (l+1)++(G.drop (l+1)).takeWhile (fun v=>decide (a ≤ v))=pre':=by
        rw [qp,htw.1,← List.map_append,List.take_append_drop]
      have qd:std tail'=T:=by
        have qi:tail'.Nodup:=(qj.nodup_iff.mpr List.nodup_range).sublist (List.sublist_append_right _ _);have qg:∀ u ∈ T,_H tail' (f u)=u:=fun u hu=>by
          rw [_m qi];have hset:tail'.toFinset.filter (· < f u)=(Finset.range u).image f:=by
            ext w;simp only [Finset.mem_filter,mem_toFinset,mem_image,Finset.mem_range];constructor
            · rintro ⟨hw,hwlt⟩;rcases mem_map.mp hw with ⟨v,hv,rfl⟩;exact ⟨v,(qa v u (hTpr.2.2 v hv) (hTpr.2.2 u hu)).mp hwlt,rfl⟩
            · rintro ⟨v,hvu,rfl⟩;have hvlt:v < a+b:=lt_trans hvu (hTpr.2.2 u hu);have hvT:v ∈ T:=hTperm.mem_iff.mpr (List.mem_range.mpr hvlt);exact ⟨mem_map.mpr ⟨v,hvT,rfl⟩,(qa v u hvlt (hTpr.2.2 u hu)).mpr hvu⟩
          rw [hset,card_image_of_injOn,card_range];intro v₁ hv₁ v₂ hv₂ hEq;have hv1':v₁ < a+b:=lt_trans (Finset.mem_range.mp hv₁) (hTpr.2.2 u hu);have hv2':v₂ < a+b:=lt_trans (Finset.mem_range.mp hv₂) (hTpr.2.2 u hu);by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
          · have:=(qa v₁ v₂ hv1' hv2').mpr hlt;omega
          · have:=(qa v₂ v₁ hv2' hv1').mpr hgt;omega
        dsimp only [std,tail'];rw [map_map]
        conv_rhs=>rw [← map_id' T]
        exact map_congr_left fun u hu=>qg u hu
      dsimp only [_S];rw [hG0,ql,htw.2,qf,qd];have hlen_β:(βζ.map (·+(a - 1))).length=b:=by simp [hβζ_len]
      have h1:pre'.map (· - (a - 1))=ζpre:=by
        dsimp only [pre'];rw [map_map]
        conv_rhs=>rw [← map_id' ζpre]
        exact map_congr_left fun w _=>by simp
      have h2:(βζ.map (·+(a - 1))).map (· - (a - 1))=βζ:=by
        rw [map_map]
        conv_rhs=>rw [← map_id' βζ]
        exact map_congr_left fun w _=>by simp
      rw [hlen_β,h1,h2,← hζsplit]
    exact ⟨qq,qk⟩
lemma UPoly_eq_sum_Z_S {l n:ℕ} (hl:1 ≤ l) (hn:1 ≤ n) :
    UPoly l n =
      ∑ a ∈ Finset.Icc 1 n,∑ b ∈ Finset.range (n - a+1),
        ((_aa l b (n - a - b)).card:Polynomial ℚ)*SPoly b a:=by
  have hrhs :
      ∑ a ∈ Finset.Icc 1 n,∑ b ∈ Finset.range (n - a+1),
        ((_aa l b (n - a - b)).card:Polynomial ℚ)*SPoly b a =
      ∑ x ∈ _aY l n,(Polynomial.X:Polynomial ℚ) ^ (low (x.2.2.2.filter (fun v=>decide (v < x.1)))):=by
    have qa:Set.PairwiseDisjoint (↑(Finset.Icc 1 n):Set ℕ) (fun a =>
        (Finset.range (n - a+1)).biUnion fun b =>
          (_aa l b (n - a - b) ×ˢ _bH b a).image fun p=>(a,b,p.1,p.2)):=by
      intro a₁ _ a₂ _ hne;change Disjoint _ _;rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_biUnion.mp hx₁ with ⟨_,_,hx₁'⟩;rcases mem_image.mp hx₁' with ⟨_,_,rfl⟩;rcases mem_biUnion.mp hx₂ with ⟨_,_,hx₂'⟩;rcases mem_image.mp hx₂' with ⟨_,_,hEq⟩;exact hne (congrArg Prod.fst hEq).symm
    dsimp only [_aY];rw [Finset.sum_biUnion qa];refine sum_congr rfl fun a _=>?_
    have qb:Set.PairwiseDisjoint (↑(Finset.range (n - a+1)):Set ℕ) (fun b =>
        (_aa l b (n - a - b) ×ˢ _bH b a).image fun p=>(a,b,p.1,p.2)):=by
      intro b₁ _ b₂ _ hne;change Disjoint _ _;rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_image.mp hx₁ with ⟨_,_,rfl⟩;rcases mem_image.mp hx₂ with ⟨_,_,hEq⟩;exact hne (congrArg (fun z=>z.2.1) hEq).symm
    rw [Finset.sum_biUnion qb];refine sum_congr rfl fun b _=>?_
    rw [Finset.sum_image (fun p₁ _ p₂ _ hEq=>by
      have h1:p₁.1=p₂.1:=congrArg (fun z=>z.2.2.1) hEq;have h2:p₁.2=p₂.2:=congrArg (fun z=>z.2.2.2) hEq
      exact Prod.ext h1 h2)]
    rw [Finset.sum_product];dsimp only
    trans (_aa l b (n - a - b)).card • SPoly b a
    · rw [nsmul_eq_mul]
    · rw [← sum_const];rfl
  rw [hrhs];unfold UPoly;refine Finset.sum_bij (fun G _=>_S l G) ?_ ?_ ?_ ?_
  · intro G hG;exact (_aM hl hn hG).1
  · intro G₁ hG₁ G₂ hG₂ heq;rw [← (_aM hl hn hG₁).2.1,← (_aM hl hn hG₂).2.1,heq]
  · intro x hx;exact ⟨_aC l n x,(_bL hl hn hx).1,(_bL hl hn hx).2⟩
  · intro G hG;rw [(_aM hl hn hG).2.2]
end SmallBigAndBase
section StepBAndDecompC
lemma _g {l:List ℕ} {k i:ℕ} (hi:k+i < l.length) :
    (l.drop k)[i]! =l[k+i]!:=by
  rw [_a (by rw [length_drop];omega),getElem_drop,_a hi]
lemma _h {l:List ℕ} {k i:ℕ} (hik:i < k) (hi:i < l.length) :
    (l.take k)[i]! =l[i]!:=by
  rw [_a (by rw [length_take];omega),getElem_take,_a hi]
lemma _z {l:List ℕ} {f:ℕ→ℕ} {i:ℕ} (hi:i < l.length) :
    (l.map f)[i]! =f l[i]!:=by
  rw [_a (by rw [length_map];exact hi),getElem_map,_a hi]
lemma _dj {n:ℕ} {q:List ℕ} (hqperm:q.Perm (List.range n)) (hqD:InD q) :
    InD (n :: q):=by
  have hqpr:=(_c q).mp hqperm;have hg:∀ u,1 ≤ u→u < (n :: q).length→(n :: q)[u]! =q[u - 1]!:=fun u hu1 hu2=>by
    obtain ⟨u',rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:u≠0)
    rw [_a hu2,List.getElem_cons_succ,Nat.succ_sub_one,
      _a (by simp at hu2;omega)]
  constructor
  · intro i j k' t hij hjk hkt ht ⟨h1,h2,h3⟩;have qb:1 ≤ i:=by
      by_contra h0;have h0':i=0:=by omega
      subst h0';simp only [_a (by simp:0 < (n :: q).length),List.getElem_cons_zero] at h2;have ht':(n :: q)[t]! < n:=by
        rw [hg t (by omega) ht,_a (by simp at ht;omega)];exact hqpr.2.2 _ (getElem_mem (by simp at ht;omega))
      omega
    rw [hg j (by omega) (by omega),hg i qb (by omega)] at h1;rw [hg i qb (by omega),hg t (by omega) ht] at h2;rw [hg t (by omega) ht,hg k' (by omega) (by omega)] at h3;exact hqD.1 (i - 1) (j - 1) (k' - 1) (t - 1) (by omega) (by omega) (by omega)
      (by simp at ht;omega) ⟨h1,h2,h3⟩
  · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;have qa:1 ≤ i₁:=by
      by_contra h0;have h0':i₁=0:=by omega
      subst h0';simp only [_a (by simp:0 < (n :: q).length),List.getElem_cons_zero] at h2;have h5':(n :: q)[i₅]! < n:=by
        rw [hg i₅ (by omega) (by omega),_a (by simp at hi₆;omega)];exact hqpr.2.2 _ (getElem_mem (by simp at hi₆;omega))
      omega
    rw [hg i₄ (by omega) (by omega),hg i₁ qa (by omega)] at h1;rw [hg i₁ qa (by omega),hg i₅ (by omega) (by omega)] at h2;rw [hg i₅ (by omega) (by omega),hg i₂ (by omega) (by omega)] at h3;rw [hg i₂ (by omega) (by omega),hg i₆ (by omega) hi₆] at h4;rw [hg i₆ (by omega) hi₆,hg i₃ (by omega) (by omega)] at h5;exact hqD.2 (i₁ - 1) (i₂ - 1) (i₃ - 1) (i₄ - 1) (i₅ - 1) (i₆ - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by simp at hi₆;omega)
      ⟨h1,h2,h3,h4,h5⟩
lemma _ca {l b k:ℕ} {p:List ℕ} (hp:p ∈ _Y l b k)
    {i j:ℕ} (hi1:1 ≤ i) (hil:i ≤ l) (hj1:l+3+k ≤ j) (hj2:j < l+k+b+3) :
    p[i]! < p[j]!:=by
  rcases _W.mp hp with ⟨hpZ,hb1,hplast⟩;rcases _y.mp hpZ with ⟨hpperm,hpD,_,hp0,hpmax,_,hpzero,_⟩;have hpr:=(_c p).mp hpperm;have hlen:p.length=l+k+b+3:=by omega
  have qb:p[l+1]! =l+k+b+2:=by
    simpa [show l+1+k+b+1=l+k+b+2 by omega] using hpmax
  have qa:p[l+2+k]! =0:=by
    simpa [show l+1+1+k=l+2+k by omega] using hpzero
  have hnd:=nodup_iff_injective_getElem.mp hpr.2.1;have hne:∀ u v,u < p.length→v < p.length→u≠v→p[u]!≠p[v]!:=fun u v hu hv huv heq=>by
    rw [_a hu,_a hv] at heq;exact huv (congrArg Fin.val (hnd (a₁:=⟨u,hu⟩) (a₂:=⟨v,hv⟩) heq))
  have qc:p[i]! < l+k+b+1:=by
    have hmem:p[i]! ∈ p:=by rw [_a (by omega)];exact getElem_mem _
    have hlt:=hpr.2.2 _ hmem;have h1:=hne i (l+1) (by omega) (by omega) (by omega);have h2:=hne i (l+k+b+2) (by omega) (by omega) (by omega);rw [qb] at h1;rw [hplast] at h2;omega
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hjlt | rfl
  · by_contra hge;have hji_ne:=hne i j (by omega) (by omega) (by omega);have qd:1 < p[j]!:=by
      have h0:=hne j (l+2+k) (by omega) (by omega) (by omega);have h1:=hne j 0 (by omega) (by omega) (by omega);rw [qa] at h0;rw [hp0] at h1;omega
    apply hpD.2 0 i (l+1) (l+2+k) j (l+k+b+2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hp0,qb,qa,hplast];exact ⟨by omega,qd,by omega,qc,by omega⟩
  · rw [hplast];exact qc
def _cg (l b k:ℕ):Finset (ℕ × ℕ × List ℕ × List ℕ) :=
  (Finset.range (k+1)).biUnion fun c =>
    (Finset.range (k+1)).biUnion fun h =>
      (_aq 0 c h ×ˢ _Y (l - 1) (b+c) (k - h)).image fun x=>(c,h,x.1,x.2)
def _aI (l k:ℕ) (p:List ℕ):ℕ × ℕ × List ℕ × List ℕ :=
  let a₂:=p[1]!
  let B₁:=(p.drop (l+2)).take k
  let L:=B₁.takeWhile (fun x=>decide (a₂ ≤ x))
  let tail:=B₁.dropWhile (fun x=>decide (a₂ ≤ x))
  let Y:=p.drop (l+3+k)
  if tail=[] then
    (0,0,[0],
      ([1]++(p.drop 2).take (l - 1)++[p[l+1]!]++B₁++[0]++Y).map
        (fun x=>if 2 ≤ x then x - 1 else x))
  else
    let W_big:=tail.filter (fun x=>decide (a₂ < x))
    let c:=W_big.length
    let h:=tail.length
    let m:=h - c
    (c,h,h :: _an (std tail),
      ([1]++(p.drop 2).take (l - 1)++[p[l+1]!]++L++[0]++W_big++Y).map
        (fun x=>if 2 ≤ x then x - (m+1) else x))
def _aH (l k:ℕ) (x:ℕ × ℕ × List ℕ × List ℕ):List ℕ :=
  let c:=x.1
  let h:=x.2.1
  let t:=x.2.2.1
  let q:=x.2.2.2
  if h=0 then
    [1,2]++(q.drop 1).map (fun v=>if 2 ≤ v then v+1 else v)
  else
    let u_tail:=_an (t.drop 1)
    let m:=h - c
    let a₂:=m+2
    let qs:=q.map (fun v=>if 2 ≤ v then v+(m+1) else v)
    let W_big:=(qs.drop (l+2+(k - h))).take c
    let tail:=u_tail.map (fun u=>if u < m then u+2 else W_big[u - m]!)
    [1,a₂]++(qs.drop 1).take (l - 1)++[qs[l]!]++(qs.drop (l+1)).take (k - h) ++
      tail++[0]++qs.drop (l+2+(k - h)+c)
set_option maxHeartbeats 800000 in
private lemma _bE {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b)
    {p:List ℕ} (hp:p ∈ _Y l b k) :
    _aI l k p ∈ _cg l b k∧_aH l k (_aI l k p)=p:=by
  rcases _W.mp hp with ⟨hpZ,_,hplast⟩;rcases _y.mp hpZ with ⟨hpperm,hpD,_,hp0,hpmax,hpinc,hpzero,hpdrop_inc⟩;have hpr:=(_c p).mp hpperm;have hlen:p.length=l+k+b+3:=by omega
  have qt:p[l+1]! =l+k+b+2:=by
    simpa [show l+1+k+b+1=l+k+b+2 by omega] using hpmax
  have qM:p[l+2+k]! =0:=by
    simpa [show l+1+1+k=l+2+k by omega] using hpzero
  set a₂:=p[1]!;set P':=(p.drop 2).take (l - 1);set B₁:=(p.drop (l+2)).take k;set Y:=p.drop (l+3+k);have qe:P'.length=l - 1:=by simp [P',hlen];omega
  have hB₁_len:B₁.length=k:=by simp [B₁,hlen];omega
  have qn:Y.length=b:=by simp [Y,hlen];omega
  have qg:p=[1,a₂]++P'++[l+k+b+2]++B₁++[0]++Y:=by
    have h1:=_e (l:=p) (k:=l+2+k) (by omega);rw [qM,show l+2+k+1=l+3+k by omega] at h1;have h2:=_e (l:=p.take (l+2+k)) (k:=l+1) (by simp [hlen];omega)
    rw [List.take_take,Nat.min_eq_left (by omega),_a (by simp [hlen];omega),
      getElem_take,← _a (by omega),qt,List.drop_take,
      show l+2+k - (l+1+1)=k by omega,show l+1+1=l+2 by omega] at h2
    have h4:=_e (l:=p.take (l+1)) (k:=1) (by simp [hlen];omega)
    rw [List.take_take,Nat.min_eq_left (by omega),_a (by simp [hlen];omega),
      getElem_take,← _a (by omega),List.drop_take,
      show l+1 - (1+1)=l - 1 by omega] at h4
    have h5:p.take 1=[1]:=by
      have h:=_e (l:=p.take 1) (k:=0) (by simp [hlen]);have qan:(p.take 1).drop (0+1)=[]:=drop_eq_nil_of_le (by simp [hlen])
      rw [take_zero,qan,nil_append,append_nil,
        _h (by omega) (by omega),hp0] at h
      exact h
    rw [h5] at h4
    conv_lhs=>rw [h1,h2,h4]
    simp [P',B₁,Y,a₂,append_assoc]
  have ha₂_ge2:2 ≤ a₂:=by
    have hlt:=hpinc.getElem_bang_lt (i:=0) (j:=1) (by omega) (by simp [hlen];omega)
    rw [_a (l:=p.take (l+1)) (by simp [hlen]),getElem_take,
      ← _a (l:=p) (by omega),hp0] at hlt
    rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
      ← _a (l:=p) (by omega)] at hlt
    omega
  have hP'_gt_a₂:∀ x ∈ P',a₂ < x:=fun x hx=>by
    rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u < l - 1:=by omega
    have hlt:=hpinc.getElem_bang_lt (i:=1) (j:=u+2) (by omega) (by simp [hlen];omega)
    rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
      ← _a (l:=p) (by omega)] at hlt
    rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
      ← _a (l:=p) (by omega)] at hlt
    dsimp only [P',a₂];rw [getElem_take,getElem_drop,← _a (by omega),
      show 2+u=u+2 by omega]
    exact hlt
  have hY_gt_a₂:∀ y ∈ Y,a₂ < y:=fun y hy=>by
    rcases getElem_of_mem hy with ⟨u,hu,rfl⟩;dsimp only [Y];rw [getElem_drop,← _a (by omega)];exact _ca hp (le_refl 1) hl (by omega) (by omega)
  clear hp hpZ;have hmax_gt_a₂:a₂ < l+k+b+2:=by
    have h1:=hpr.2.2 a₂ (by dsimp only [a₂];rw [_a (by omega)];exact getElem_mem _);have hnd:=nodup_iff_injective_getElem.mp hpr.2.1;have hne:a₂≠l+k+b+2:=by
      intro heq;have h1':p[1]'(by omega)=p[l+1]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),qt];exact heq
      have:=congrArg Fin.val (hnd (a₁:=⟨1,by omega⟩) (a₂:=⟨l+1,by omega⟩) h1');dsimp only at this;omega
    omega
  set q_pred:=fun x:ℕ=>decide (a₂ ≤ x);set L:=B₁.takeWhile q_pred;set tail:=B₁.dropWhile q_pred;have hB₁_split:B₁=L++tail:=(List.takeWhile_append_dropWhile).symm;have hL_ge_a₂:∀ x ∈ L,a₂ < x:=fun x hx=>by
    have hge:a₂ ≤ x:=of_decide_eq_true (_aT (q:=q_pred) hx);have hne:x≠a₂:=by
      intro rfl;have hnd:=hpr.2.1;rw [qg] at hnd;have hxB:a₂ ∈ B₁:=by rw [hB₁_split];exact List.mem_append_left _ hx
      have h1:=(nodup_append.mp (nodup_append.mp (nodup_append.mp hnd).1).1).2.2;exact h1 a₂ (by simp) a₂ hxB rfl
    omega
  by_cases htail_nil:tail=[]
  ·
    have hL_eq_B₁:L=B₁:=by rw [hB₁_split,htail_nil,append_nil]
    have hB₁_gt_a₂:∀ x ∈ B₁,a₂ < x:=fun x hx=>hL_ge_a₂ x (by rwa [hL_eq_B₁]);have ha₂_eq2:a₂=2:=by
      by_contra hne;have h2lt:2 < a₂:=by omega
      have qW:2 ∈ p:=hpperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qg] at qW;simp only [mem_append,mem_cons,List.not_mem_nil,or_false] at qW;rcases qW with (((((h | h) | hP) | h) | hB) | h) | hY
      · omega
      · omega
      · have:=hP'_gt_a₂ 2 hP;omega
      · omega
      · have:=hB₁_gt_a₂ 2 hB;omega
      · omega
      · have:=hY_gt_a₂ 2 hY;omega
    set q_raw:=[1]++P'++[l+k+b+2]++B₁++[0]++Y;set q:=q_raw.map (fun x=>if 2 ≤ x then x - 1 else x);have qb:q_raw.length=l+k+b+2:=by simp [q_raw,qe,hB₁_len,qn];omega
    have qu:q_raw.Sublist p:=by
      rw [qg];have h1:([1]:List ℕ).Sublist [1,a₂]:=List.Sublist.cons_cons 1 (List.nil_sublist _)
      exact ((((h1.append (List.Sublist.refl P')).append (List.Sublist.refl _)).append
        (List.Sublist.refl B₁)).append (List.Sublist.refl _)).append (List.Sublist.refl Y)
    have qj:∀ x ∈ q_raw,x≠2:=fun x hx=>by
      simp only [q_raw,mem_append,mem_singleton] at hx;rcases hx with ((((rfl | hP) | rfl) | hB) | rfl) | hY
      · omega
      · have:=hP'_gt_a₂ x hP;omega
      · omega
      · have:=hB₁_gt_a₂ x hB;omega
      · omega
      · have:=hY_gt_a₂ x hY;omega
    have qa:∀ u,u < l+k+b+2→q_raw[u]! =if u=0 then 1 else p[u+1]!:=fun u hu=>by
      have hp2:p=[1,2]++q_raw.drop 1:=by
        rw [qg,ha₂_eq2];have qU:q_raw.drop 1=P'++[l+k+b+2]++B₁++[0]++Y:=by
          simp [q_raw,append_assoc]
        rw [qU];simp [append_assoc]
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · simp [q_raw]
      · rw [if_neg (by omega)];have h1:q_raw[u]! =(q_raw.drop 1)[u - 1]!:=by
          rw [_a (by omega),_a (by simp [qb];omega),getElem_drop];congr 1;omega
        have h2:p[u+1]! =(q_raw.drop 1)[u - 1]!:=by
          rw [hp2,_d (by simp;omega) (by simp [qb];omega)];simp [show u+1 - 2=u - 1 by omega]
        rw [h1,h2]
    have qH:q ∈ _Y (l - 1) (b+0) (k - 0):=by
      simp only [add_zero,Nat.sub_zero];rw [_W,_y];have qA:q.Perm (List.range (l - 1+1+k+b+2)):=by
        rw [_c];refine ⟨by simp [q,qb];omega,?_,?_⟩
        · dsimp only [q];refine List.Nodup.map_on ?_ (hpr.2.1.sublist qu);intro x hx y hy hxy;have hx':=qj x hx;have hy':=qj y hy;split_ifs at hxy <;> omega
        · intro z hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have hxlt:=hpr.2.2 x (qu.subset hx);have hx':=qj x hx;split_ifs <;> omega
      have hq_D:InD q:=by
        dsimp only [q];rw [_K]
        · exact hpD.sublist qu
        · intro x hx y hy;have hx':=qj x hx;have hy':=qj y hy;split_ifs <;> omega
      have qi:∀ u,u < l+k+b+2 →
          q[u]! =if 2 ≤ q_raw[u]! then q_raw[u]! - 1 else q_raw[u]!:=fun u hu=>by
        dsimp only [q];rw [_a (by simp [qb];exact hu),getElem_map,
          ← _a (by omega)]
      refine ⟨⟨qA,hq_D,by omega,?_,?_,?_,?_,?_⟩,hb,?_⟩
      · rw [qi 0 (by omega),qa 0 (by omega)];simp
      · rw [show l - 1+1=l by omega,qi l (by omega),qa l (by omega),
          if_neg (by omega:l≠0),qt,if_pos (by omega:2 ≤ l+k+b+2)]
        omega
      · rw [_j];intro i j hij hj;have qI:(q.take (l - 1+1)).length=l:=by simp [q,qb];omega
        rw [qI] at hj
        rw [_a (l:=q.take (l - 1+1)) (by omega),getElem_take,
          ← _a (l:=q) (by simp [q,qb];omega),qi i (by omega)]
        rw [_a (l:=q.take (l - 1+1)) (by omega),getElem_take,
          ← _a (l:=q) (by simp [q,qb];omega),qi j (by omega)]
        have hmi:q_raw[i]! ∈ q_raw:=by rw [_a (by omega)];exact getElem_mem _
        have hmj:q_raw[j]! ∈ q_raw:=by rw [_a (by omega)];exact getElem_mem _
        have hne1:=qj _ hmi;have hne2:=qj _ hmj;rw [qa i (by omega)] at hne1 ⊢;rw [qa j (by omega)] at hne2 ⊢;rcases Nat.eq_zero_or_pos i with rfl | hipos
        · simp only [↓reduceIte,if_neg (by omega:j≠0)] at hne2 ⊢;have hlt:=hpinc.getElem_bang_lt (i:=0) (j:=j+1) (by omega) (by simp [hlen];omega)
          rw [_a (l:=p.take (l+1)) (by simp [hlen]),getElem_take,
            ← _a (l:=p) (by omega),hp0] at hlt
          rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
            ← _a (l:=p) (by omega)] at hlt
          split_ifs <;> omega
        · simp only [if_neg (by omega:i≠0),if_neg (by omega:j≠0)] at hne1 hne2 ⊢;have hlt:=hpinc.getElem_bang_lt (i:=i+1) (j:=j+1) (by omega) (by simp [hlen];omega)
          rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
            ← _a (l:=p) (by omega)] at hlt
          rw [_a (l:=p.take (l+1)) (by simp [hlen];omega),getElem_take,
            ← _a (l:=p) (by omega)] at hlt
          split_ifs <;> omega
      · rw [show l - 1+1+1+k=l+1+k by omega,qi (l+1+k) (by omega),
          qa (l+1+k) (by omega),if_neg (by omega:l+1+k≠0),
          show l+1+k+1=l+2+k by omega,qM];simp
      · rw [_j];intro i j hij hj;have hdl:(q.drop (l - 1+1+2+k)).length=b:=by simp [q,qb];omega
        rw [hdl] at hj
        rw [_a (l:=q.drop (l - 1+1+2+k)) (by omega),getElem_drop,
          ← _a (l:=q) (by simp [q,qb];omega),
          show l - 1+1+2+k+i=l+2+k+i by omega,qi (l+2+k+i) (by omega)]
        rw [_a (l:=q.drop (l - 1+1+2+k)) (by omega),getElem_drop,
          ← _a (l:=q) (by simp [q,qb];omega),
          show l - 1+1+2+k+j=l+2+k+j by omega,qi (l+2+k+j) (by omega)]
        rw [qa (l+2+k+i) (by omega),qa (l+2+k+j) (by omega),
          if_neg (by omega:l+2+k+i≠0),if_neg (by omega:l+2+k+j≠0)]
        have hlt:=hpdrop_inc.getElem_bang_lt (i:=i) (j:=j) hij (by rw [length_drop,hlen];omega)
        rw [_a (l:=p.drop (l+1+2+k)) (by rw [length_drop,hlen];omega),getElem_drop,
          ← _a (l:=p) (by omega)] at hlt
        rw [_a (l:=p.drop (l+1+2+k)) (by rw [length_drop,hlen];omega),getElem_drop,
          ← _a (l:=p) (by omega)] at hlt
        rw [show l+1+2+k+i=l+2+k+i+1 by omega,
          show l+1+2+k+j=l+2+k+j+1 by omega] at hlt
        have hyi:p[l+2+k+i+1]! ∈ Y:=by
          rw [_a (by omega)];have:p[l+2+k+i+1]'(by omega)=Y[i]'(by omega):=by
            simp only [Y,getElem_drop];congr 1;omega
          rw [this];exact getElem_mem _
        have:=hY_gt_a₂ _ hyi;split_ifs <;> omega
      · rw [show l - 1+k+b+2=l+k+b+1 by omega,qi (l+k+b+1) (by omega),
          qa (l+k+b+1) (by omega),if_neg (by omega:l+k+b+1≠0),
          show l+k+b+1+1=l+k+b+2 by omega,hplast,
          if_pos (by omega:2 ≤ l+k+b+1)]
        omega
    have qG:([0]:List ℕ) ∈ _aq 0 0 0:=by
      rw [_au]
      refine ⟨by simp,⟨fun _ _ _ _ _ _ _ ht _=>by simp at ht;omega,
        fun _ _ _ _ _ _ _ _ _ _ _ ht _=>by simp at ht;omega⟩,by simp,by simp [_ar],
        by simp,Or.inl ⟨rfl,rfl⟩⟩
    have qv:_aI l k p=(0,0,[0],q):=by
      dsimp only [_aI];rw [if_pos htail_nil,qt]
    refine ⟨?_,?_⟩
    · rw [qv];dsimp only [_cg];rw [mem_biUnion];refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩;rw [mem_biUnion];refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩;rw [mem_image];exact ⟨([0],q),mem_product.mpr ⟨qG,qH⟩,rfl⟩
    · rw [qv];dsimp only [_aH];rw [if_pos rfl];have qai:q.drop 1=(q_raw.drop 1).map (fun x=>if 2 ≤ x then x - 1 else x):=by
        dsimp only [q];rw [List.map_drop]
      rw [qai,map_map];have hid:(q_raw.drop 1).map ((fun v=>if 2 ≤ v then v+1 else v) ∘ (fun x=>if 2 ≤ x then x - 1 else x)) =
          q_raw.drop 1:=by
        conv_rhs=>rw [← map_id' (q_raw.drop 1)]
        refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply];have hne2:=qj x (List.mem_of_mem_drop hx);split_ifs <;> omega
      rw [hid,qg,ha₂_eq2];have qU:q_raw.drop 1=P'++[l+k+b+2]++B₁++[0]++Y:=by
        simp [q_raw,append_assoc]
      rw [qU];simp [append_assoc]
  ·
    set W_big:=tail.filter (fun x=>decide (a₂ < x));set c:=W_big.length;set h:=tail.length;set m:=h - c;have qr:tail[0]! < a₂:=by
      have hdw:=_aJ (q:=q_pred) (l:=B₁) htail_nil;change decide (a₂ ≤ tail[0]!)=false at hdw;have:=of_decide_eq_false hdw;omega
    have qam:1 ≤ h:=by
      rcases tail with _ | ⟨_,_⟩
      · exact (htail_nil rfl).elim
      · simp [h]
    have qal:h ≤ k:=by
      have:=congrArg List.length hB₁_split;rw [hB₁_len,length_append] at this;omega
    have qk:L.length=k - h:=by
      have:=congrArg List.length hB₁_split;rw [hB₁_len,length_append] at this;omega
    have qy:tail.Sublist p:=by
      rw [qg,hB₁_split]
      exact (((List.sublist_append_right L tail).trans (List.sublist_append_right _ _)).trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
    have qm:tail.Nodup:=hpr.2.1.sublist qy;have qf:∀ x ∈ tail,2 ≤ x∧x≠a₂:=fun x hx=>by
      have hxB:x ∈ B₁:=by rw [hB₁_split];exact List.mem_append_right _ hx
      have hnd:=hpr.2.1;rw [qg] at hnd;have h1:=(nodup_append.mp (nodup_append.mp (nodup_append.mp hnd).1).1).2.2;have hne1:x≠1:=by intro rfl;exact h1 1 (by simp) 1 hxB rfl
      have hnea:x≠a₂:=by intro rfl;exact h1 a₂ (by simp) a₂ hxB rfl
      have hne0:x≠0:=by
        intro rfl;exact (nodup_append.mp (nodup_append.mp hnd).1).2.2 0 (by simp [hxB]) 0 (by simp) rfl
      omega
    have qp:(tail.filter (fun x=>decide (x < a₂))).Perm ((List.range (a₂ - 2)).map (·+2)):=by
      have qQ:((tail.filter (fun x=>decide (x < a₂))).map (· - 2)).Perm (List.range (a₂ - 2)):=by
        rw [_c];have qz:∀ x ∈ tail.filter (fun x=>decide (x < a₂)),2 ≤ x∧x < a₂:=fun x hx =>
          ⟨(qf x (List.mem_filter.mp hx).1).1,of_decide_eq_true (List.mem_filter.mp hx).2⟩
        have q1:∀ y < a₂ - 2,y+2 ∈ tail.filter (fun x=>decide (x < a₂)):=fun y hy=>by
          rw [List.mem_filter];refine ⟨?_,decide_eq_true (by omega)⟩;have q0:y+2 ∈ p:=hpperm.mem_iff.mpr (List.mem_range.mpr (by omega));rw [qg,hB₁_split] at q0;simp only [mem_append,mem_cons,List.not_mem_nil,or_false] at q0;rcases q0 with ((((((h1 | h2) | hP) | hM) | (hL | ht)) | hZ) | hY)
          · omega
          · omega
          · have:=hP'_gt_a₂ _ hP;omega
          · omega
          · have:=hL_ge_a₂ _ hL;omega
          · exact ht
          · omega
          · have:=hY_gt_a₂ _ hY;omega
        have qah:((tail.filter (fun x=>decide (x < a₂))).map (· - 2)).length=a₂ - 2:=by
          rw [length_map];have qag:(tail.filter (fun x=>decide (x < a₂))).toFinset=(Finset.range (a₂ - 2)).image (·+2):=by
            ext x;simp only [mem_toFinset,mem_image,Finset.mem_range];constructor
            · intro hx;have:=qz x hx;exact ⟨x - 2,by omega,by omega⟩
            · rintro ⟨y,hy,rfl⟩;exact q1 y hy
          rw [← List.toFinset_card_of_nodup (qm.filter _),qag,
            Finset.card_image_of_injective _ (fun _ _ h=>by omega),card_range]
        refine ⟨qah,List.Nodup.map_on (fun x hx y hy hxy=>by
          have:=qz x hx;have:=qz y hy;omega) (qm.filter _),?_⟩
        intro z hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have:=qz x hx;omega
      have h2:=qQ.map (·+2);rw [map_map] at h2;have hid:(tail.filter (fun x=>decide (x < a₂))).map ((·+2) ∘ (· - 2)) =
          tail.filter (fun x=>decide (x < a₂)):=by
        conv_rhs=>rw [← map_id' (tail.filter (fun x=>decide (x < a₂)))]
        exact map_congr_left fun x hx=>by
          dsimp only [Function.comp_apply];have:=(qf x (List.mem_filter.mp hx).1).1;omega
      rwa [hid] at h2
    have qaq:m=a₂ - 2∧c < h∧a₂=m+2:=by
      have qL:=_7 (fun x=>decide (x < a₂)) tail;have qT:tail.filter (fun x=>!decide (x < a₂))=W_big:=by
        refine filter_congr fun x hx=>?_;have hne:=(qf x hx).2;by_cases hlt:x < a₂ <;> simp [hlt] <;> omega
      rw [qT] at qL;have q8:=qL.length_eq;rw [length_append,qp.length_eq,length_map,length_range] at q8;have qaf:=(qf tail[0]! (by rw [_a (by omega)];exact getElem_mem _)).1;omega
    have qo:∀ u,u < h→p[l+2+(k - h)+u]! =tail[u]!:=fun u hu=>by
      rw [qg,hB₁_split]
      rw [_b (by simp [qe,qk,h];omega),
        _b (by simp [qe,qk,h];omega),
        _d (by simp [qe];omega) (by simp [qe,qk,h];omega)]
      simp only [length_append,length_cons,length_nil,qe]
      rw [show l+2+(k - h)+u - (2+(l - 1)+1)=(k - h)+u by omega,
        _d (by omega) (by rw [length_append,qk];omega),
        qk,Nat.add_sub_cancel_left]
    have qJ:_ar W_big:=by
      rw [_j];intro i j hij hj;by_contra hge;have hndW:W_big.Nodup:=qm.filter _;have hne:W_big[i]!≠W_big[j]!:=by
        rw [_a (by omega),_a hj];intro heq;have hval:=congrArg Fin.val ((nodup_iff_injective_getElem.mp hndW) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,hj⟩) heq);dsimp only at hval;omega
      obtain ⟨g,hmono,hglen⟩:=_P (List.filter_sublist (l:=tail) (p:=fun x=>decide (a₂ < x)));have hgi:=hglen i (by change i < W_big.length;omega);have hgj:=hglen j hj;have hgi_pos:0 < g i:=by
        by_contra h0;have h0':g i=0:=by omega
        have hmem:W_big[i]! ∈ W_big:=by rw [_a (by omega)];exact getElem_mem _
        have hgt:=of_decide_eq_true (List.mem_filter.mp hmem).2;rw [← hgi.2,h0'] at hgt;omega
      have qae:a₂ < W_big[j]!:=by
        have hmem:W_big[j]! ∈ W_big:=by rw [_a hj];exact getElem_mem _
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      apply hpD.1 1 (l+2+(k - h)) (l+2+(k - h)+g i) (l+2+(k - h)+g j)
        (by omega) (by omega) (by have:=hmono i j hij hj;omega) (by omega)
      have ht0:p[l+2+(k - h)]! =tail[0]!:=by simpa using qo 0 (by omega)
      have hti:p[l+2+(k - h)+g i]! =W_big[i]!:=by rw [qo (g i) hgi.1,← hgi.2]
      have htj:p[l+2+(k - h)+g j]! =W_big[j]!:=by rw [qo (g j) hgj.1,← hgj.2]
      rw [ht0,hti,htj];exact ⟨qr,qae,by omega⟩
    have q4:∀ w ∈ W_big,∀ y ∈ Y,w < y:=fun w hw y hy=>by
      by_contra hge;have hnd:=hpr.2.1;rw [qg,hB₁_split] at hnd;have qas:a₂ < w:=of_decide_eq_true (List.mem_filter.mp hw).2;have qar:a₂ < y:=hY_gt_a₂ y hy;have hwB:w ∈ tail:=(List.mem_filter.mp hw).1;rcases getElem_of_mem hwB with ⟨u,hu,rfl⟩;rcases getElem_of_mem hy with ⟨v,hv,rfl⟩;have hu_pos:0 < u:=by
        by_contra h0;have h0':u=0:=by omega
        subst h0';rw [← _a hu] at qas;omega
      have hwy_ne:tail[u]≠Y[v]:=by
        have h1:=(nodup_append.mp hnd).2.2 tail[u] (by simp [getElem_mem hu]) Y[v] (getElem_mem hv);exact h1
      apply hpD.1 1 (l+2+(k - h)) (l+2+(k - h)+u) (l+3+k+v)
        (by omega) (by omega) (by omega) (by omega)
      have ht0:p[l+2+(k - h)]! =tail[0]!:=by simpa using qo 0 (by omega)
      have htu:p[l+2+(k - h)+u]! =tail[u]:=by rw [qo u hu,_a hu]
      have htv:p[l+3+k+v]! =Y[v]:=by
        rw [_a (by omega)];simp only [Y,getElem_drop]
      rw [ht0,htu,htv];exact ⟨qr,qar,by omega⟩
    have qq:∀ x ∈ tail,x < a₂→_H tail x=x - 2:=fun x hx hxa=>by
      rw [_m qm];have hxge2:=(qf x hx).1;have hset:tail.toFinset.filter (· < x)=(Finset.range (x - 2)).image (·+2):=by
        ext y;simp only [Finset.mem_filter,mem_toFinset,mem_image,Finset.mem_range];constructor
        · rintro ⟨hy,hylt⟩;have hyge2:=(qf y hy).1;exact ⟨y - 2,by omega,by omega⟩
        · rintro ⟨z,hz,rfl⟩;have hmem:=qp.mem_iff.mpr (mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩);exact ⟨(List.mem_filter.mp hmem).1,by omega⟩
      rw [hset,Finset.card_image_of_injective _ (fun _ _ h=>by omega),card_range]
    have qx:∀ j,j < c→_H tail W_big[j]! =m+j:=fun j hj=>by
      rw [_m qm];have hbj_gt:a₂ < W_big[j]!:=by
        have hmem:W_big[j]! ∈ W_big:=by rw [_a hj];exact getElem_mem _
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      have hset:tail.toFinset.filter (· < W_big[j]!) =
          (Finset.range m).image (·+2) ∪ (W_big.take j).toFinset:=by
        ext y;simp only [Finset.mem_filter,mem_toFinset,Finset.mem_union,mem_image,Finset.mem_range];constructor
        · rintro ⟨hy,hylt⟩;have q9:=qf y hy;rcases lt_or_gt_of_ne q9.2 with hya | hya
          · left;exact ⟨y - 2,by omega,by omega⟩
          · right;have hyW:y ∈ W_big:=List.mem_filter.mpr ⟨hy,decide_eq_true hya⟩;rcases getElem_of_mem hyW with ⟨u,hu,rfl⟩;have huj:u < j:=by
              by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hju
              · rw [_a hj] at hylt;omega
              · have:=qJ.getElem_bang_lt hju hu;rw [_a hu] at this;omega
            have:W_big[u]=(W_big.take j)[u]'(by simp;omega):=by simp
            rw [this];exact getElem_mem _
        · rintro (⟨z,hz,rfl⟩ | hy)
          · have hmem:=qp.mem_iff.mpr (mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩);exact ⟨(List.mem_filter.mp hmem).1,by omega⟩
          · rcases getElem_of_mem hy with ⟨u,hu,rfl⟩;have hu':u < j:=by simp at hu;omega
            have hmem:(W_big.take j)[u] ∈ tail:=(List.mem_filter.mp (List.mem_of_mem_take (getElem_mem hu))).1;have hlt:(W_big.take j)[u] < W_big[j]!:=by
              rw [getElem_take,← _a (by omega)];exact qJ.getElem_bang_lt hu' hj
            exact ⟨hmem,hlt⟩
      rw [hset,Finset.card_union_of_disjoint]
      · rw [Finset.card_image_of_injective _ (fun _ _ h=>by omega),card_range,
          List.toFinset_card_of_nodup ((qm.filter _).sublist (List.take_sublist j W_big))]
        simp;omega
      · rw [Finset.disjoint_left];intro y hy1 hy2;rcases mem_image.mp hy1 with ⟨z,hz,rfl⟩;have hz':=Finset.mem_range.mp hz;have hgt:=of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (mem_toFinset.mp hy2))).2;omega
    set t:=h :: _an (std tail);have qw:(std tail).Perm (List.range h):=_aK qm;have qC:(_an (std tail)).Perm (List.range h):=_aR qw;have qat:InD (_an (std tail)) :=
      (_bW qw).mpr ((_a2 qm).mpr (hpD.sublist qy))
    have qG:t ∈ _aq 0 c h:=by
      rw [_au];refine ⟨?_,_dj qC qat,by simp [t],by simp [_ar],by simp,Or.inr ⟨qaq.2.1,?_,?_⟩⟩
      · rw [_c];have qB:=(_c _).mp qC;refine ⟨by simp [t,qB.1],nodup_cons.mpr ⟨fun hmem=>by have:=qB.2.2 h hmem;omega,qB.2.1⟩,?_⟩;intro x hx;rcases mem_cons.mp hx with rfl | hx'
        · omega
        · have:=qB.2.2 x hx';omega
      · dsimp only [t];simp only [zero_add];obtain ⟨h',hh'⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:h≠0)
        rw [hh',_a (by simp [_ab,std];omega),List.getElem_cons_succ,
          ← _a (by rw [_ab];simp [std];omega),
          _n (by simp [std];omega)]
        simp only [std,length_map]
        rw [show h - 1 - h'=0 by omega,_z (by omega:0 < tail.length),
          qq tail[0]! (by rw [_a (by omega)];exact getElem_mem _) qr]
        omega
      · dsimp only [t];simp only [zero_add,drop_succ_cons,drop_zero];dsimp only [_an];rw [filter_map,List.filter_reverse,List.map_reverse];have qD:(std tail).length=h:=by simp [std,h]
        have qO:(std tail).filter ((fun x=>decide (x < c)) ∘ fun x=>(std tail).length - 1 - x) =
            W_big.map (_H tail):=by
          rw [qD];dsimp only [std,W_big];rw [filter_map];congr 1;refine filter_congr fun x hx=>?_;dsimp only [Function.comp_apply];have qK:=qf x hx;rcases lt_or_gt_of_ne qK.2 with hxa | hxa
          · rw [qq x hx hxa];simp [show ¬ (h - 1 - (x - 2) < c) by omega,show ¬ (a₂ < x) by omega]
          · have hxW:x ∈ W_big:=List.mem_filter.mpr ⟨hx,decide_eq_true hxa⟩;rcases getElem_of_mem hxW with ⟨j,hj,rfl⟩;rw [← _a hj] at hxa ⊢;rw [qx j hj,decide_eq_true (by omega:h - 1 - (m+j) < c),decide_eq_true hxa]
        rw [qO,qD,map_map];apply List.ext_getElem
        · simp [c]
        · intro i hi1 hi2;rw [length_range] at hi2;rw [getElem_reverse,getElem_map,getElem_range];dsimp only [Function.comp_apply];have hidx:c - 1 - i < c:=by omega
          have qX:(W_big.map ((fun x=>h - 1 - x) ∘ _H tail)).length=c :=
            length_map _
          rw [← _a (by rw [qX];omega),qX,qx (c - 1 - i) hidx];omega
    obtain ⟨q_raw,hq_raw_def⟩:∃ q_raw,q_raw=[1]++P'++[l+k+b+2]++L++[0]++W_big++Y:=⟨_,rfl⟩;obtain ⟨q,hq_def⟩:∃ q,q=q_raw.map (fun x=>if 2 ≤ x then x - (m+1) else x):=⟨_,rfl⟩;have qb:q_raw.length=l+(k - h)+(b+c)+2:=by
      rw [hq_raw_def];simp only [length_append,length_singleton,qe,qk,qn,c];omega
    have ql:∀ x ∈ q_raw,x=0∨x=1∨a₂ < x:=fun x hx=>by
      rw [hq_raw_def] at hx;simp only [mem_append,mem_singleton] at hx;rcases hx with (((((rfl | hP) | rfl) | hL) | rfl) | hW) | hY
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (hP'_gt_a₂ x hP))
      · exact Or.inr (Or.inr hmax_gt_a₂)
      · exact Or.inr (Or.inr (hL_ge_a₂ x hL))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (of_decide_eq_true (List.mem_filter.mp hW).2))
      · exact Or.inr (Or.inr (hY_gt_a₂ x hY))
    have qR:q_raw.Nodup:=by
      have hsub:([1]++P'++[l+k+b+2]++L++W_big++[0]++Y).Sublist p:=by
        rw [qg,hB₁_split];have h1:([1]:List ℕ).Sublist [1,a₂]:=List.Sublist.cons_cons 1 (List.nil_sublist _);have h2:(L++W_big).Sublist (L++tail):=(List.Sublist.refl L).append List.filter_sublist;have h3:([1]++P'++[l+k+b+2]++(L++W_big)++[0]++Y).Sublist
            ([1,a₂]++P'++[l+k+b+2]++(L++tail)++[0]++Y) :=
          ((((h1.append (List.Sublist.refl P')).append (List.Sublist.refl _)).append h2).append
            (List.Sublist.refl _)).append (List.Sublist.refl Y)
        simpa [append_assoc] using h3
      have qP:q_raw.Perm ([1]++P'++[l+k+b+2]++L++W_big++[0]++Y):=by
        rw [hq_raw_def];simp only [append_assoc];refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_)));exact (List.perm_append_comm_assoc [0] W_big Y)
      exact qP.nodup_iff.mpr (hpr.2.1.sublist hsub)
    have qa:∀ u,u < q_raw.length →
        (u=0→q_raw[u]! =1) ∧
        (1 ≤ u→u < l+1+(k - h)→q_raw[u]! =p[u+1]!∧a₂ < q_raw[u]!) ∧
        (u=l+1+(k - h)→q_raw[u]! =0) ∧
        (l+2+(k - h) ≤ u→u < l+2+(k - h)+c→q_raw[u]! =W_big[u - (l+2+(k - h))]!∧a₂ < q_raw[u]!) ∧
        (l+2+(k - h)+c ≤ u→q_raw[u]! =Y[u - (l+2+(k - h)+c)]!∧a₂ < q_raw[u]!):=by
      intro u hu;refine ⟨fun hu0=>by subst hu0;rw [hq_raw_def];rfl,fun hu1 hu2=>?_,fun huz=>?_,fun hu3 hu4=>?_,fun hu5=>?_⟩
      · have q5:(q_raw.take (l+1+(k - h))).drop 1=P'++[l+k+b+2]++L:=by
          rw [hq_raw_def];have hlenA:([1]++P'++[l+k+b+2]++L).length=l+1+(k - h):=by
            simp only [length_append,length_singleton,qe,qk];omega
          rw [append_assoc ([1]++P'++[l+k+b+2]++L),
            append_assoc ([1]++P'++[l+k+b+2]++L),
            take_append_of_le_length (by omega),take_of_length_le (by omega)]
          rw [append_assoc [1],append_assoc [1],singleton_append,
            drop_succ_cons,drop_zero]
        have qap:(p.take (l+2+(k - h))).drop 2=P'++[l+k+b+2]++L:=by
          rw [qg,hB₁_split];have hlenB:([1,a₂]++P'++[l+k+b+2]++L).length=l+2+(k - h):=by
            simp only [length_append,length_cons,length_nil,qe,qk];omega
          have qao:[1,a₂]++P'++[l+k+b+2]++(L++tail)++[0]++Y =
              ([1,a₂]++P'++[l+k+b+2]++L)++(tail++[0]++Y):=by
            simp only [append_assoc]
          rw [qao,take_append_of_le_length (by omega),take_of_length_le (by omega)]
          rw [append_assoc [1,a₂],append_assoc [1,a₂],cons_append,cons_append,
            nil_append,drop_succ_cons,drop_succ_cons,drop_zero]
        have hg1:q_raw[u]! =((q_raw.take (l+1+(k - h))).drop 1)[u - 1]!:=by
          rw [_g (by rw [length_take,qb];omega),
            _h (by omega) (by rw [qb];omega),show 1+(u - 1)=u by omega]
        have hg2:p[u+1]! =((p.take (l+2+(k - h))).drop 2)[u - 1]!:=by
          rw [_g (by rw [length_take,hlen];omega),
            _h (by omega) (by rw [hlen];omega),show 2+(u - 1)=u+1 by omega]
        have hval:q_raw[u]! =p[u+1]!:=by rw [hg1,hg2,q5,qap]
        have hmem:q_raw[u]! ∈ P'++[l+k+b+2]++L:=by
          rw [← q5,hg1,_a (by rw [length_drop,length_take,qb];omega)];exact getElem_mem _
        have hgt:a₂ < q_raw[u]!:=by
          simp only [mem_append,mem_singleton] at hmem;rcases hmem with (hP | hM) | hL
          · exact hP'_gt_a₂ _ hP
          · rw [hM];exact hmax_gt_a₂
          · exact hL_ge_a₂ _ hL
        exact ⟨hval,hgt⟩
      · subst huz;rw [hq_raw_def];have qh:([1]++P'++[l+k+b+2]++L).length=l+1+(k - h):=by
          simp only [length_append,length_singleton,qe,qk];omega
        rw [_b (by rw [length_append,length_append,length_singleton,qh];omega),
          _b (by rw [length_append,length_singleton,qh];omega),
          _d (by rw [qh]) (by rw [length_append,length_singleton,qh];omega),
          qh,Nat.sub_self];rfl
      · rw [hq_raw_def];have qh:([1]++P'++[l+k+b+2]++L++[0]).length=l+2+(k - h):=by
          simp only [length_append,length_singleton,qe,qk];omega
        rw [_b (by rw [length_append,qh];omega),
          _d (by rw [qh];omega) (by rw [length_append,qh];omega),qh]
        refine ⟨rfl,?_⟩;have hmem:W_big[u - (l+2+(k - h))]! ∈ W_big:=by
          rw [_a (by omega)];exact getElem_mem _
        exact of_decide_eq_true (List.mem_filter.mp hmem).2
      · rw [hq_raw_def];have qh:([1]++P'++[l+k+b+2]++L++[0]++W_big).length=l+2+(k - h)+c:=by
          simp only [length_append,length_singleton,qe,qk];omega
        rw [_d (by rw [qh];omega) (by rw [length_append,qh,qn];omega),qh];have hmem:Y[u - (l+2+(k - h)+c)]! ∈ Y:=by
          rw [_a (by omega)];exact getElem_mem _
        exact ⟨rfl,hY_gt_a₂ _ hmem⟩
    have qN:_ar (W_big++Y):=by
      rw [_j];intro i j hij hj;rw [length_append,qn] at hj;rcases lt_or_ge i c with hic | hic <;> rcases lt_or_ge j c with hjc | hjc
      · rw [_b hic,_b hjc];exact qJ.getElem_bang_lt hij hjc
      · rw [_b hic,_d (by omega) (by rw [length_append,qn];omega)];exact q4 _ (by rw [_a hic];exact getElem_mem _) _
          (by rw [_a (by omega)];exact getElem_mem _)
      · omega
      · rw [_d (by omega) (by rw [length_append,qn];omega),
          _d (by omega) (by rw [length_append,qn];omega)]
        have hlt:=hpdrop_inc.getElem_bang_lt (i:=i - c) (j:=j - c) (by omega) (by rw [length_drop,hlen];omega);rw [_g (by rw [hlen];omega),_g (by rw [hlen];omega)] at hlt;have h1:Y[i - c]! =p[l+1+2+k+(i - c)]!:=by
          dsimp only [Y];rw [_g (by rw [hlen];omega),show l+3+k+(i - c)=l+1+2+k+(i - c) by omega]
        have h2:Y[j - c]! =p[l+1+2+k+(j - c)]!:=by
          dsimp only [Y];rw [_g (by rw [hlen];omega),show l+3+k+(j - c)=l+1+2+k+(j - c) by omega]
        rw [h1,h2];exact hlt
    obtain ⟨gW,hgW_mono,hgW_len⟩:=_P (List.filter_sublist (l:=tail) (p:=fun x=>decide (a₂ < x)));have q3:∀ j,j < c→0 < gW j:=fun j hj=>by
      by_contra h0;have h0':gW j=0:=by omega
      have hmem:W_big[j]! ∈ W_big:=by rw [_a hj];exact getElem_mem _
      have hgt:=of_decide_eq_true (List.mem_filter.mp hmem).2;have hgj2:tail[gW j]! =W_big[j]!:=(hgW_len j hj).2;rw [← hgj2,h0'] at hgt;omega
    let posInP:ℕ→ℕ:=fun u =>
      if u=0 then 0
      else if u < l+1+(k - h) then u+1
      else if u=l+1+(k - h) then l+2+(k - h)
      else if u < l+2+(k - h)+c then l+2+(k - h)+gW (u - (l+2+(k - h)))
      else l+3+k+(u - (l+2+(k - h)+c))
    have qd:∀ u,u < q_raw.length →
        posInP u < p.length ∧
        (u≠l+1+(k - h)→p[posInP u]! =q_raw[u]!) ∧
        (u=l+1+(k - h)→p[posInP u]! =tail[0]!):=by
      intro u hu;dsimp only [posInP];by_cases h0:u=0
      · subst h0;rw [if_pos rfl];refine ⟨by omega,fun _=>by rw [hp0,(qa 0 hu).1 rfl],fun h=>by omega⟩
      · rw [if_neg h0];by_cases h1:u < l+1+(k - h)
        · rw [if_pos h1];refine ⟨by omega,fun _=>((qa u hu).2.1 (by omega) h1).1.symm,fun h=>by omega⟩
        · rw [if_neg h1];by_cases h2:u=l+1+(k - h)
          · subst h2;rw [if_pos rfl];refine ⟨by omega,fun h=>absurd rfl h,fun _=>by simpa using qo 0 (by omega)⟩
          · rw [if_neg h2];by_cases h3:u < l+2+(k - h)+c
            · rw [if_pos h3];have hgi:=hgW_len (u - (l+2+(k - h))) (by change _ < c;omega);have hgi2:tail[gW (u - (l+2+(k - h)))]! =W_big[u - (l+2+(k - h))]!:=hgi.2;refine ⟨by omega,fun _=>?_,fun h=>by omega⟩;rw [qo _ hgi.1,hgi2,((qa u hu).2.2.2.1 (by omega) h3).1]
            · rw [if_neg h3];refine ⟨by omega,fun _=>?_,fun h=>by omega⟩;rw [((qa u hu).2.2.2.2 (by omega)).1];dsimp only [Y];rw [_g (by rw [hlen];omega)]
    have qc:∀ u v,u < v→v < q_raw.length→posInP u < posInP v:=by
      intro u v huv hv;rw [qb] at hv;dsimp only [posInP];by_cases hu0:u=0
      · subst hu0;rw [if_pos rfl,if_neg (by omega:v≠0)];by_cases hv1:v < l+1+(k - h)
        · rw [if_pos hv1];omega
        · rw [if_neg hv1];by_cases hv2:v=l+1+(k - h)
          · rw [if_pos hv2];omega
          · rw [if_neg hv2];split_ifs <;> omega
      · rw [if_neg hu0,if_neg (by omega:v≠0)];by_cases hu1:u < l+1+(k - h)
        · rw [if_pos hu1];by_cases hv1:v < l+1+(k - h)
          · rw [if_pos hv1];omega
          · rw [if_neg hv1];by_cases hv2:v=l+1+(k - h)
            · rw [if_pos hv2];omega
            · rw [if_neg hv2];split_ifs <;> omega
        · rw [if_neg hu1,if_neg (by omega:¬ (v < l+1+(k - h)))];by_cases hu2:u=l+1+(k - h)
          · rw [if_pos hu2,if_neg (by omega:v≠l+1+(k - h))];by_cases hv3:v < l+2+(k - h)+c
            · rw [if_pos hv3];have:=q3 (v - (l+2+(k - h))) (by omega);omega
            · rw [if_neg hv3];omega
          · rw [if_neg hu2,if_neg (by omega:v≠l+1+(k - h))];by_cases hu3:u < l+2+(k - h)+c
            · rw [if_pos hu3];by_cases hv3:v < l+2+(k - h)+c
              · rw [if_pos hv3];have:=hgW_mono (u - (l+2+(k - h))) (v - (l+2+(k - h))) (by omega) (by change _ < c;omega);omega
              · rw [if_neg hv3];have:=(hgW_len (u - (l+2+(k - h))) (by change _ < c;omega)).1;omega
            · rw [if_neg hu3,if_neg (by omega:¬ (v < l+2+(k - h)+c))];omega
    have qZ:InD q_raw:=by
      constructor
      · intro i j k' t_i hij hjk hkt ht ⟨h1,h2,h3⟩;by_cases hjz:j=l+1+(k - h)
        ·
          have qE:∀ u,l+2+(k - h) ≤ u→u < q_raw.length →
              q_raw[u]! =(W_big++Y)[u - (l+2+(k - h))]!:=fun u hu1 hu2=>by
            by_cases huc:u < l+2+(k - h)+c
            · rw [((qa u hu2).2.2.2.1 hu1 huc).1,_b (by omega)]
            · rw [((qa u hu2).2.2.2.2 (by omega)).1,
                _d (by omega) (by rw [length_append,qn];omega)]
              congr 1;omega
          rw [qE k' (by omega) (by omega),qE t_i (by omega) ht] at h3;have:=qN.getElem_bang_lt (i:=k' - (l+2+(k - h))) (j:=t_i - (l+2+(k - h)))
            (by omega) (by rw [length_append,qn];omega)
          omega
        ·
          have hiz:i≠l+1+(k - h):=by
            intro heq;rw [(qa i (by omega)).2.2.1 heq] at h1;omega
          have hkz:k'≠l+1+(k - h):=by
            intro heq;rw [(qa k' (by omega)).2.2.1 heq] at h3;omega
          have htz:t_i≠l+1+(k - h):=by
            intro heq;rw [(qa t_i ht).2.2.1 heq] at h2;omega
          have hpi:=qd i (by omega);have hpj:=qd j (by omega);have hpk:=qd k' (by omega);have hpt:=qd t_i ht;exact hpD.1 (posInP i) (posInP j) (posInP k') (posInP t_i)
            (qc i j hij (by omega)) (qc j k' hjk (by omega))
            (qc k' t_i hkt ht) hpt.1
            ⟨by rw [hpj.2.1 hjz,hpi.2.1 hiz];exact h1,
             by rw [hpi.2.1 hiz,hpt.2.1 htz];exact h2,
             by rw [hpt.2.1 htz,hpk.2.1 hkz];exact h3⟩
      · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;have h1z:i₁≠l+1+(k - h):=fun heq=>by rw [(qa i₁ (by omega)).2.2.1 heq] at h1;omega
        have h2z:i₂≠l+1+(k - h):=fun heq=>by rw [(qa i₂ (by omega)).2.2.1 heq] at h3;omega
        have h3z:i₃≠l+1+(k - h):=fun heq=>by rw [(qa i₃ (by omega)).2.2.1 heq] at h5;omega
        have h5z:i₅≠l+1+(k - h):=fun heq=>by rw [(qa i₅ (by omega)).2.2.1 heq] at h2;omega
        have h6z:i₆≠l+1+(k - h):=fun heq=>by rw [(qa i₆ hi₆).2.2.1 heq] at h4;omega
        have hp2:=qd i₂ (by omega);have hp3:=qd i₃ (by omega);have hp4:=qd i₄ (by omega);have hp5:=qd i₅ (by omega);have hp6:=qd i₆ hi₆;by_cases h4z:i₄=l+1+(k - h)
        ·
          by_cases h10:i₁=0
          ·
            have qab:a₂ < q_raw[i₅]!:=by
              by_cases h5c:i₅ < l+2+(k - h)+c
              · exact ((qa i₅ (by omega)).2.2.2.1 (by omega) h5c).2
              · exact ((qa i₅ (by omega)).2.2.2.2 (by omega)).2
            have q2:1 < posInP i₂:=by
              dsimp only [posInP];rw [if_neg (by omega),if_pos (by omega)];omega
            exact hpD.2 1 (posInP i₂) (posInP i₃) (posInP i₄) (posInP i₅) (posInP i₆)
              q2 (qc i₂ i₃ h23 (by omega)) (qc i₃ i₄ h34 (by omega))
              (qc i₄ i₅ h45 (by omega)) (qc i₅ i₆ h56 hi₆) hp6.1
              ⟨by rw [hp4.2.2 h4z];exact qr,
               by rw [hp5.2.1 h5z];exact qab,
               by rw [hp5.2.1 h5z,hp2.2.1 h2z];exact h3,
               by rw [hp2.2.1 h2z,hp6.2.1 h6z];exact h4,
               by rw [hp6.2.1 h6z,hp3.2.1 h3z];exact h5⟩
          ·
            have hp1:=qd i₁ (by omega);have hi1_gt:a₂ < q_raw[i₁]!:=((qa i₁ (by omega)).2.1 (by omega) (by omega)).2;exact hpD.2 (posInP i₁) (posInP i₂) (posInP i₃) (posInP i₄) (posInP i₅) (posInP i₆)
              (qc i₁ i₂ h12 (by omega)) (qc i₂ i₃ h23 (by omega))
              (qc i₃ i₄ h34 (by omega)) (qc i₄ i₅ h45 (by omega))
              (qc i₅ i₆ h56 hi₆) hp6.1
              ⟨by rw [hp4.2.2 h4z,hp1.2.1 h1z];omega,
               by rw [hp1.2.1 h1z,hp5.2.1 h5z];exact h2,
               by rw [hp5.2.1 h5z,hp2.2.1 h2z];exact h3,
               by rw [hp2.2.1 h2z,hp6.2.1 h6z];exact h4,
               by rw [hp6.2.1 h6z,hp3.2.1 h3z];exact h5⟩
        · have hp1:=qd i₁ (by omega);exact hpD.2 (posInP i₁) (posInP i₂) (posInP i₃) (posInP i₄) (posInP i₅) (posInP i₆)
            (qc i₁ i₂ h12 (by omega)) (qc i₂ i₃ h23 (by omega))
            (qc i₃ i₄ h34 (by omega)) (qc i₄ i₅ h45 (by omega))
            (qc i₅ i₆ h56 hi₆) hp6.1
            ⟨by rw [hp4.2.1 h4z,hp1.2.1 h1z];exact h1,
             by rw [hp1.2.1 h1z,hp5.2.1 h5z];exact h2,
             by rw [hp5.2.1 h5z,hp2.2.1 h2z];exact h3,
             by rw [hp2.2.1 h2z,hp6.2.1 h6z];exact h4,
             by rw [hp6.2.1 h6z,hp3.2.1 h3z];exact h5⟩
    have qH:q ∈ _Y (l - 1) (b+c) (k - h):=by
      rw [_W,_y];have qA:q.Perm (List.range (l - 1+1+(k - h)+(b+c)+2)):=by
        rw [_c];refine ⟨by rw [hq_def,length_map,qb];omega,?_,?_⟩
        · rw [hq_def];refine List.Nodup.map_on ?_ qR;intro x hx y hy hxy;rcases ql x hx with rfl | rfl | hxgt <;> rcases ql y hy with rfl | rfl | hygt <;>
            split_ifs at hxy <;> omega
        · intro z hz;rw [hq_def] at hz;rcases mem_map.mp hz with ⟨x,hx,rfl⟩;have hxlt:x < l+k+b+3:=by
            have hmem:x ∈ p:=by
              rw [qg,hB₁_split];rw [hq_raw_def] at hx;simp only [mem_append,mem_singleton] at hx;simp only [mem_append,mem_cons,List.not_mem_nil,or_false];rcases hx with (((((rfl | hP) | rfl) | hL) | rfl) | hW) | hY
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
              · exact Or.inl (Or.inl (Or.inr (Or.inl hL)))
              · exact Or.inl (Or.inr rfl)
              · exact Or.inl (Or.inl (Or.inr (Or.inr (List.mem_filter.mp hW).1)))
              · exact Or.inr hY
            have:=hpr.2.2 x hmem;omega
          rcases ql x hx with rfl | rfl | hxgt <;> split_ifs <;> omega
      have hq_D:InD q:=by
        rw [hq_def,_K]
        · exact qZ
        · intro x hx y hy;rcases ql x hx with rfl | rfl | hxgt <;> rcases ql y hy with rfl | rfl | hygt <;>
            split_ifs <;> omega
      have qi:∀ u,u < q_raw.length →
          q[u]! =if 2 ≤ q_raw[u]! then q_raw[u]! - (m+1) else q_raw[u]!:=fun u hu=>by
        rw [hq_def,_z hu]
      refine ⟨⟨qA,hq_D,by omega,?_,?_,?_,?_,?_⟩,by omega,?_⟩
      · rw [qi 0 (by omega),(qa 0 (by omega)).1 rfl];simp
      · rw [show l - 1+1=l by omega,qi l (by omega),((qa l (by omega)).2.1 hl (by omega)).1,qt];split_ifs <;> omega
      · rw [_j];intro i j hij hj;have qs:q.length=q_raw.length:=by rw [hq_def,length_map]
        have qI:(q.take (l - 1+1)).length=l:=by rw [length_take,qs,qb];omega
        rw [qI] at hj
        rw [_h (by omega) (by rw [qs,qb];omega),
          _h (by omega) (by rw [qs,qb];omega),
          qi i (by omega),qi j (by omega)]
        have hj':=(qa j (by omega)).2.1 (by omega) (by omega);rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [(qa 0 (by omega)).1 rfl];split_ifs <;> omega
        · have hi':=(qa i (by omega)).2.1 hipos (by omega);have hlt:=hpinc.getElem_bang_lt (i:=i+1) (j:=j+1) (by omega) (by rw [length_take,hlen];omega)
          rw [_h (by omega) (by rw [hlen];omega),
            _h (by omega) (by rw [hlen];omega)] at hlt
          have h1:=hi'.2;have h2:=hj'.2;rw [hi'.1] at h1 ⊢;rw [hj'.1] at h2 ⊢;split_ifs <;> omega
      · rw [show l - 1+1+1+(k - h)=l+1+(k - h) by omega,
          qi (l+1+(k - h)) (by omega),(qa (l+1+(k - h)) (by omega)).2.2.1 rfl];simp
      · rw [_j];intro i j hij hj;have qs:q.length=q_raw.length:=by rw [hq_def,length_map]
        have hdl:(q.drop (l - 1+1+2+(k - h))).length=b+c:=by rw [length_drop,qs,qb];omega
        rw [hdl] at hj
        rw [_g (by rw [qs,qb];omega),
          _g (by rw [qs,qb];omega),
          show l - 1+1+2+(k - h)+i=l+2+(k - h)+i by omega,
          show l - 1+1+2+(k - h)+j=l+2+(k - h)+j by omega,
          qi (l+2+(k - h)+i) (by omega),qi (l+2+(k - h)+j) (by omega)]
        have qE:∀ u,u < b+c→q_raw[l+2+(k - h)+u]! =(W_big++Y)[u]!∧a₂ < q_raw[l+2+(k - h)+u]!:=fun u hu=>by
          by_cases huc:u < c
          · have h1:=(qa (l+2+(k - h)+u) (by omega)).2.2.2.1 (by omega) (by omega);rw [Nat.add_sub_cancel_left] at h1;exact ⟨by rw [h1.1,_b huc],h1.2⟩
          · have h1:=(qa (l+2+(k - h)+u) (by omega)).2.2.2.2 (by omega);rw [show l+2+(k - h)+u - (l+2+(k - h)+c)=u - c by omega] at h1;exact ⟨by rw [h1.1,_d (by omega) (by rw [length_append,qn];omega)],h1.2⟩
        have hi':=qE i (by omega);have hj':=qE j hj;have hlt:=qN.getElem_bang_lt hij (by rw [length_append,qn];omega);rw [hi'.1,hj'.1];split_ifs <;> omega
      · rw [show l - 1+(k - h)+(b+c)+2=l+(k - h)+(b+c)+1 by omega,
          qi (l+(k - h)+(b+c)+1) (by omega)]
        have qY:=(qa (l+(k - h)+(b+c)+1) (by omega)).2.2.2.2 (by omega);rw [show l+(k - h)+(b+c)+1 - (l+2+(k - h)+c)=b - 1 by omega] at qY;have q7:Y[b - 1]! =l+k+b+1:=by
          dsimp only [Y];rw [_g (by rw [hlen];omega)]
          simpa [show l+3+k+(b - 1)=l+k+b+2 by omega] using hplast
        rw [qY.1,q7];split_ifs <;> omega
    have qv:_aI l k p=(c,h,t,q):=by
      dsimp only [_aI];rw [if_neg htail_nil,qt,← hq_raw_def,← hq_def]
    refine ⟨?_,?_⟩
    · rw [qv];dsimp only [_cg];rw [mem_biUnion];refine ⟨c,Finset.mem_range.mpr (by omega),?_⟩;rw [mem_biUnion];refine ⟨h,Finset.mem_range.mpr (by omega),?_⟩;rw [mem_image];exact ⟨(t,q),mem_product.mpr ⟨qG,qH⟩,rfl⟩
    · rw [qv];dsimp only [_aH];rw [if_neg (by omega)];have q6:q.map (fun v=>if 2 ≤ v then v+(m+1) else v)=q_raw:=by
        rw [hq_def,map_map]
        conv_rhs=>rw [← map_id' q_raw]
        refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply];rcases ql x hx with rfl | rfl | hxgt <;> split_ifs <;> omega
      rw [q6];have qV:_an (t.drop 1)=std tail:=by
        dsimp only [t];simp only [drop_succ_cons,drop_zero];exact _bk qw
      rw [qV];have qac:(q_raw.drop (l+2+(k - h))).take c=W_big:=by
        have qh:([1]++P'++[l+k+b+2]++L++[0]).length=l+2+(k - h):=by
          simp only [length_append,length_singleton,qe,qk];omega
        have qF:q_raw=([1]++P'++[l+k+b+2]++L++[0])++(W_big++Y):=by
          rw [hq_raw_def];simp only [append_assoc]
        rw [qF,drop_append,drop_eq_nil_of_le (by rw [qh]),nil_append,qh,Nat.sub_self,
          drop_zero,take_append_of_le_length (le_refl _),take_of_length_le (le_refl _)]
      have qS:(std tail).map (fun u=>if u < m then u+2 else W_big[u - m]!)=tail:=by
        dsimp only [std];rw [map_map]
        conv_rhs=>rw [← map_id' tail]
        refine map_congr_left fun x hx=>?_;dsimp only [Function.comp_apply];have qK:=qf x hx;rcases lt_or_gt_of_ne qK.2 with hxa | hxa
        · rw [qq x hx hxa,if_pos (by omega)];omega
        · have hxW:x ∈ W_big:=List.mem_filter.mpr ⟨hx,decide_eq_true hxa⟩;rcases getElem_of_mem hxW with ⟨j,hj,rfl⟩;rw [← _a hj,qx j hj,if_neg (by omega),Nat.add_sub_cancel_left]
      have qad:(q_raw.drop 1).take (l - 1)=P':=by
        have qF:q_raw=[1]++(P'++([l+k+b+2]++L++[0]++W_big++Y)):=by
          rw [hq_raw_def];simp only [append_assoc]
        rw [qF,singleton_append,drop_succ_cons,drop_zero,
          take_append_of_le_length (by rw [qe]),take_of_length_le (by rw [qe])]
      have qaa:q_raw[l]! =l+k+b+2:=by
        rw [((qa l (by omega)).2.1 hl (by omega)).1,qt]
      have qaj:(q_raw.drop (l+1)).take (k - h)=L:=by
        have qh:([1]++P'++[l+k+b+2]).length=l+1:=by
          simp only [length_append,length_singleton,qe];omega
        have qF:q_raw=([1]++P'++[l+k+b+2])++(L++([0]++W_big++Y)):=by
          rw [hq_raw_def];simp only [append_assoc]
        rw [qF,drop_append,drop_eq_nil_of_le (by rw [qh]),nil_append,qh,Nat.sub_self,drop_zero,
          take_append_of_le_length (by rw [qk]),take_of_length_le (by rw [qk])]
      have qak:q_raw.drop (l+2+(k - h)+c)=Y:=by
        have qh:([1]++P'++[l+k+b+2]++L++[0]++W_big).length=l+2+(k - h)+c:=by
          simp only [length_append,length_singleton,qe,qk];omega
        rw [hq_raw_def,drop_append,drop_eq_nil_of_le (by rw [qh]),nil_append,qh,Nat.sub_self,drop_zero]
      rw [qac,qS,qad,qaa,qaj,qak,show m+2=a₂ by omega,qg,hB₁_split];simp [append_assoc]
set_option maxHeartbeats 1600000 in
private lemma _bp {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b)
    {t q:List ℕ} (ht:t ∈ _aq 0 0 0) (hq:q ∈ _Y (l - 1) b k) :
    _aH l k (0,0,t,q) ∈ _Y l b k∧_aI l k (_aH l k (0,0,t,q))=(0,0,t,q):=by
  have qA:t=[0]:=by
    rcases _au.mp ht with ⟨hperm,_,_,_,_,_⟩;have hpr:=(_c t).mp hperm;rcases t with _ | ⟨x,_ | ⟨_,_⟩⟩ <;> try (simp at hpr;done)
    have:=hpr.2.2 x (by simp);simp;omega
  subst qA;rcases _W.mp hq with ⟨hqZ,_,hqlast⟩;rcases _y.mp hqZ with ⟨hqperm,hqD,_,hq0,hqmax,hqinc,hqzero,hqdrop_inc⟩;clear ht hq hqZ;have hqpr:=(_c q).mp hqperm;have qi:q.length=l+k+b+2:=by omega
  obtain ⟨qs,hqs_def⟩:∃ qs,qs=q.map (fun v=>if 2 ≤ v then v+1 else v):=⟨_,rfl⟩;have qb:qs.length=l+k+b+2:=by rw [hqs_def,length_map,qi]
  have qp:InD qs:=by
    rw [hqs_def,_K]
    · exact hqD
    · intro x _ y _;split_ifs <;> omega
  have qm:qs[0]! =1:=by
    rw [hqs_def,_z (by omega),hq0];simp
  have qz:qs=[1]++qs.drop 1:=by
    have h:=_e (l:=qs) (k:=0) (by rw [qb];omega);rw [take_zero,nil_append,qm] at h;exact h
  have qk:qs.drop 1=(q.drop 1).map (fun v=>if 2 ≤ v then v+1 else v):=by
    rw [hqs_def,List.map_drop]
  obtain ⟨p,hp_def⟩:∃ p,p=[1,2]++qs.drop 1:=⟨_,rfl⟩;have qw:_aH l k (0,0,[0],q)=p:=by
    dsimp only [_aH];rw [if_pos rfl,← qk,← hp_def]
  rw [qw];clear qw;have qj:p.length=l+k+b+3:=by
    rw [hp_def,length_append,length_cons,length_cons,length_nil,
      length_drop,qb];omega
  have qa:∀ u,u < l+k+b+3 →
      (u=0→p[u]! =1) ∧
      (u=1→p[u]! =2) ∧
      (2 ≤ u→p[u]! =qs[u - 1]!):=fun u hu=>by
    refine ⟨fun h=>by subst h;rw [hp_def];rfl,fun h=>by subst h;rw [hp_def];rfl,fun h2=>?_⟩;rw [hp_def,_d (by simp;omega) (by rw [length_append,length_drop,qb];simp;omega)];simp only [length_cons,length_nil];rw [_g (by rw [qb];omega)];congr 1;omega
  have qd:∀ u,u < l+k+b+2 →
      qs[u]! =if 2 ≤ q[u]! then q[u]!+1 else q[u]!:=fun u hu=>by
    rw [hqs_def,_z (by omega)]
  have qe:qs[l+1+k]! =0:=by
    rw [qd (l+1+k) (by omega)];have hqz:q[l+1+k]! =0:=by simpa [show l - 1+1+1+k=l+1+k by omega] using hqzero
    rw [hqz];simp
  have qq:qs[l]! =l+k+b+2:=by
    rw [qd l (by omega)];have hqm:q[l]! =l+k+b+1:=by
      simpa [show l - 1+1=l by omega,show l - 1+1+k+b+1=l+k+b+1 by omega] using hqmax
    rw [hqm];split_ifs <;> omega
  have qn:qs[l+k+b+1]! =l+k+b+1:=by
    rw [qd (l+k+b+1) (by omega)];have hql:q[l+k+b+1]! =l+k+b:=by
      simpa [show l - 1+k+b+2=l+k+b+1 by omega,show l - 1+k+b+1=l+k+b by omega] using hqlast
    rw [hql];split_ifs <;> omega
  have qf:∀ u,1 ≤ u→u < l+k+b+2→u≠l+1+k→3 ≤ qs[u]!:=fun u hu1 hu2 hne=>by
    rw [qd u hu2];have hnd:=nodup_iff_injective_getElem.mp hqpr.2.1;have hne0:q[u]!≠0:=by
      intro heq;have hqz:q[l+1+k]! =0:=by simpa [show l - 1+1+1+k=l+1+k by omega] using hqzero
      have h1:q[u]'(by omega)=q[l+1+k]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),heq,hqz]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨l+1+k,by omega⟩) h1);dsimp only at hv;exact hne hv
    have hne1:q[u]!≠1:=by
      intro heq;have h1:q[u]'(by omega)=q[0]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),heq,hq0]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨0,by omega⟩) h1);dsimp only at hv;omega
    split_ifs <;> omega
  have qh:_ar (qs.drop (l+2+k)):=by
    rw [_j];intro i j hij hj;have hdl:(qs.drop (l+2+k)).length=b:=by rw [length_drop,qb];omega
    rw [hdl] at hj
    rw [_g (by rw [qb];omega),_g (by rw [qb];omega),
      qd (l+2+k+i) (by omega),qd (l+2+k+j) (by omega)]
    have hlt:=hqdrop_inc.getElem_bang_lt (i:=i) (j:=j) hij (by rw [length_drop,qi];omega)
    rw [_g (by rw [qi];omega),_g (by rw [qi];omega),
      show l - 1+1+2+k=l+2+k by omega] at hlt
    split_ifs <;> omega
  have hpD:InD p:=by
    have qc:∀ u,u < l+k+b+3→u≠1→p[u]! =qs[if u=0 then 0 else u - 1]!:=fun u hu hne1=>by
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · simp [(qa 0 hu).1 rfl,qm]
      · rw [if_neg (by omega),(qa u hu).2.2 (by omega)]
    constructor
    · intro i j k' t_i hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qj] at ht;rcases eq_or_ne i 1 with rfl | hi1
      ·
        rw [(qa 1 (by omega)).2.1 rfl] at h1;have hjz:j=l+2+k:=by
          by_contra hne;rw [(qa j (by omega)).2.2 (by omega)] at h1;have:=qf (j - 1) (by omega) (by omega) (by omega);omega
        rw [(qa k' (by omega)).2.2 (by omega),(qa t_i ht).2.2 (by omega)] at h3;have hlt:=qh.getElem_bang_lt (i:=k' - 1 - (l+2+k)) (j:=t_i - 1 - (l+2+k))
          (by omega) (by rw [length_drop,qb];omega)
        rw [_g (by rw [qb];omega),_g (by rw [qb];omega),
          show l+2+k+(k' - 1 - (l+2+k))=k' - 1 by omega,
          show l+2+k+(t_i - 1 - (l+2+k))=t_i - 1 by omega] at hlt
        omega
      · have hj1:j≠1:=by
          intro rfl;have hi0:i=0:=by omega
          subst hi0;rw [(qa 0 (by omega)).1 rfl,(qa 1 (by omega)).2.1 rfl] at h1;omega
        rw [qc i (by omega) hi1,qc j (by omega) hj1] at h1;rw [qc i (by omega) hi1,qc t_i ht (by omega)] at h2;rw [qc t_i ht (by omega),qc k' (by omega) (by omega)] at h3;exact qp.1 (if i=0 then 0 else i - 1) (if j=0 then 0 else j - 1)
          (if k'=0 then 0 else k' - 1) (if t_i=0 then 0 else t_i - 1)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by rw [qb];split_ifs <;> omega) ⟨h1,h2,h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qj] at hi₆;rcases eq_or_ne i₁ 1 with rfl | h1ne
      ·
        rw [(qa 1 (by omega)).2.1 rfl] at h1 h2;have h4z:i₄=l+2+k:=by
          by_contra hne;rw [(qa i₄ (by omega)).2.2 (by omega)] at h1;have:=qf (i₄ - 1) (by omega) (by omega) (by omega);omega
        rw [(qa i₄ (by omega)).2.2 (by omega),show i₄ - 1=l+1+k by omega,qe] at h1;rw [(qa i₅ (by omega)).2.2 (by omega)] at h2 h3;rw [(qa i₂ (by omega)).2.2 (by omega)] at h3 h4;rw [(qa i₆ hi₆).2.2 (by omega)] at h4 h5;rw [(qa i₃ (by omega)).2.2 (by omega)] at h5;exact qp.2 0 (i₂ - 1) (i₃ - 1) (l+1+k) (i₅ - 1) (i₆ - 1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [qb];omega)
          ⟨by rw [qe,qm];omega,by rw [qm];omega,h3,h4,h5⟩
      · have h2ne:i₂≠1:=by
          intro rfl;have h10:i₁=0:=by omega
          subst h10;rw [(qa 0 (by omega)).1 rfl] at h2;rw [(qa 1 (by omega)).2.1 rfl] at h3;omega
        rw [qc i₄ (by omega) (by omega),qc i₁ (by omega) h1ne] at h1;rw [qc i₁ (by omega) h1ne,qc i₅ (by omega) (by omega)] at h2;rw [qc i₅ (by omega) (by omega),qc i₂ (by omega) h2ne] at h3;rw [qc i₂ (by omega) h2ne,qc i₆ hi₆ (by omega)] at h4;rw [qc i₆ hi₆ (by omega),qc i₃ (by omega) (by omega)] at h5;exact qp.2 (if i₁=0 then 0 else i₁ - 1) (if i₂=0 then 0 else i₂ - 1)
          (if i₃=0 then 0 else i₃ - 1) (if i₄=0 then 0 else i₄ - 1)
          (if i₅=0 then 0 else i₅ - 1) (if i₆=0 then 0 else i₆ - 1)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by rw [qb];split_ifs <;> omega)
          ⟨h1,h2,h3,h4,h5⟩
  have qy:p ∈ _Y l b k:=by
    rw [_W,_y];have qt:p.Perm (List.range (l+1+k+b+2)):=by
      rw [_c];have qx:qs.Nodup:=by
        rw [hqs_def];exact List.Nodup.map_on (fun x _ y _ hxy=>by split_ifs at hxy <;> omega) hqpr.2.1
      have ql:(qs.drop 1).Nodup:=qx.sublist (List.drop_sublist 1 qs);have qg:∀ x ∈ qs.drop 1,x=0∨(3 ≤ x∧x < l+k+b+3):=fun x hx=>by
        rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u+1 < l+k+b+2:=by simp [qb] at hu;omega
        rw [getElem_drop,← _a (by omega),show 1+u=u+1 by omega];by_cases hzu:u+1=l+1+k
        · left;rw [hzu];exact qe
        · right;refine ⟨qf (u+1) (by omega) hu' hzu,?_⟩;rw [qd (u+1) hu'];have hqlt:q[u+1]! < l+k+b+2:=by
            rw [_a (by omega)];have:=hqpr.2.2 _ (getElem_mem (l:=q) (n:=u+1) (by omega));omega
          split_ifs <;> omega
      refine ⟨by omega,?_,?_⟩
      · rw [hp_def,nodup_append];refine ⟨by simp,ql,?_⟩;intro x hx y hy;simp only [mem_cons,List.not_mem_nil,or_false] at hx;rcases qg y hy with rfl | ⟨h3,_⟩ <;> rcases hx with rfl | rfl <;> omega
      · intro x hx;rw [hp_def] at hx;rcases mem_append.mp hx with h1 | h2
        · simp only [mem_cons,List.not_mem_nil,or_false] at h1;rcases h1 with rfl | rfl <;> omega
        · rcases qg x h2 with rfl | ⟨_,hlt⟩ <;> omega
    refine ⟨⟨qt,hpD,by omega,(qa 0 (by omega)).1 rfl,?_,?_,?_,?_⟩,hb,?_⟩
    · rw [(qa (l+1) (by omega)).2.2 (by omega),Nat.add_sub_cancel,qq];omega
    · rw [_j];intro i j hij hj;have hltl:(p.take (l+1)).length=l+1:=by rw [length_take,qj];omega
      rw [hltl] at hj
      rw [_h (by omega) (by rw [qj];omega),
        _h (by omega) (by rw [qj];omega)]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [(qa 0 (by omega)).1 rfl];rcases eq_or_ne j 1 with rfl | hj1
        · rw [(qa 1 (by omega)).2.1 rfl];omega
        · rw [(qa j (by omega)).2.2 (by omega)];have:=qf (j - 1) (by omega) (by omega) (by omega);omega
      · rcases eq_or_ne i 1 with rfl | hi1
        · rw [(qa 1 (by omega)).2.1 rfl,(qa j (by omega)).2.2 (by omega)];have:=qf (j - 1) (by omega) (by omega) (by omega);omega
        · rw [(qa i (by omega)).2.2 (by omega),(qa j (by omega)).2.2 (by omega),
            qd (i - 1) (by omega),qd (j - 1) (by omega)]
          have hlt:=hqinc.getElem_bang_lt (i:=i - 1) (j:=j - 1) (by omega) (by rw [length_take,qi];omega)
          rw [_h (by omega) (by rw [qi];omega),
            _h (by omega) (by rw [qi];omega)] at hlt
          split_ifs <;> omega
    · rw [show l+1+1+k=l+2+k by omega,(qa (l+2+k) (by omega)).2.2 (by omega),
        show l+2+k - 1=l+1+k by omega,qe]
    · have hd:p.drop (l+1+2+k)=qs.drop (l+2+k):=by
        rw [hp_def,drop_append,drop_eq_nil_of_le (by simp;omega),nil_append,drop_drop];simp only [length_cons,length_nil];congr 1;omega
      rw [hd];exact qh
    · rw [(qa (l+k+b+2) (by omega)).2.2 (by omega),
        show l+k+b+2 - 1=l+k+b+1 by omega,qn]
  have qr:_aI l k p=(0,0,[0],q):=by
    have hp1:p[1]! =2:=(qa 1 (by omega)).2.1 rfl;have hB₁_ge2:∀ x ∈ (p.drop (l+2)).take k,2 ≤ x:=fun x hx=>by
      rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u < k:=by simp [qj] at hu;omega
      rw [getElem_take,getElem_drop,← _a (by omega),
        (qa (l+2+u) (by omega)).2.2 (by omega)]
      have:=qf (l+2+u - 1) (by omega) (by omega) (by omega);omega
    have qv:((p.drop (l+2)).take k).dropWhile (fun x=>decide (p[1]! ≤ x))=[]:=by
      rw [hp1];have hall:∀ x ∈ (p.drop (l+2)).take k,decide (2 ≤ x)=true:=fun x hx=>decide_eq_true (hB₁_ge2 x hx);generalize ((p.drop (l+2)).take k)=L at hall ⊢
      induction L with
      | nil=>rfl
      | cons a t ih=>simp [List.dropWhile,hall a (by simp)];exact ih fun x hx=>hall x (by simp [hx])
    dsimp only [_aI];rw [if_pos qv];congr 1;congr 1;congr 1;have qu:[1]++(p.drop 2).take (l - 1)++[p[l+1]!]++(p.drop (l+2)).take k++[0]++p.drop (l+3+k)=qs:=by
      have qo:p.drop 2=qs.drop 1:=by
        rw [hp_def];simp only [cons_append,nil_append,drop_succ_cons,drop_zero]
      have h1:(p.drop 2).take (l - 1)=(qs.drop 1).take (l - 1):=by rw [qo]
      have h2:p[l+1]! =qs[l]!:=by rw [(qa (l+1) (by omega)).2.2 (by omega),Nat.add_sub_cancel]
      have h3:(p.drop (l+2)).take k=(qs.drop (l+1)).take k:=by
        have hd:p.drop (l+2)=qs.drop (l+1):=by
          rw [show l+2=2+l by omega,← drop_drop,qo,drop_drop,show 1+l=l+1 by omega]
        rw [hd]
      have h4:p.drop (l+3+k)=qs.drop (l+2+k):=by
        rw [show l+3+k=2+(l+1+k) by omega,← drop_drop,qo,drop_drop,
          show 1+(l+1+k)=l+2+k by omega]
      rw [h1,h2,h3,h4];have hs1:=_e (l:=qs) (k:=l+1+k) (by rw [qb];omega);rw [qe,show l+1+k+1=l+2+k by omega] at hs1;have hs2:=_e (l:=qs.take (l+1+k)) (k:=l) (by rw [length_take,qb];omega)
      rw [List.take_take,Nat.min_eq_left (by omega),
        _h (by omega) (by rw [qb];omega),List.drop_take,
        show l+1+k - (l+1)=k by omega] at hs2
      have hs3:=_e (l:=qs.take l) (k:=0) (by rw [length_take,qb];omega)
      rw [take_zero,nil_append,
        _h (by omega) (by rw [qb];omega),qm,List.drop_take,
        show 0+1=1 by omega] at hs3
      conv_rhs=>rw [hs1,hs2,hs3]
    rw [qu,hqs_def,map_map]
    conv_rhs=>rw [← map_id' q]
    exact map_congr_left fun x _=>by dsimp only [Function.comp_apply];split_ifs <;> omega
  exact ⟨qy,qr⟩
set_option maxHeartbeats 12000000 in
private lemma _by {l b k c h:ℕ} (hl:1 ≤ l) (hb:1 ≤ b)
    (hh1:1 ≤ h) (hhk:h ≤ k)
    {t q:List ℕ} (ht:t ∈ _aq 0 c h) (hq:q ∈ _Y (l - 1) (b+c) (k - h)) :
    _aH l k (c,h,t,q) ∈ _Y l b k∧_aI l k (_aH l k (c,h,t,q))=(c,h,t,q):=by
  rcases _au.mp ht with ⟨htperm,htD,ht0,_,_,htcond⟩;rcases htcond with ⟨hh0,_⟩ | ⟨hch,htlast,htfilt⟩
  · omega
  rcases _W.mp hq with ⟨hqZ,_,hqlast⟩;rcases _y.mp hqZ with ⟨hqperm,hqD,_,hq0,hqmax,hqinc,hqzero,hqdrop_inc⟩;clear ht hq hqZ;have htpr:=(_c t).mp htperm;have hqpr:=(_c q).mp hqperm;have qN:t.length=h+1:=by omega
  have qy:q.length=l+(k - h)+(b+c)+2:=by omega
  have ht0':t[0]! =h:=by simpa using ht0
  have htlast':c ≤ t[h]!:=by simpa using htlast
  have q7:(t.drop 1).filter (fun x=>decide (x < c))=List.range c:=by simpa using htfilt
  have qj:(t.drop 1).Perm (List.range h):=by
    have qae:t=h :: t.drop 1:=by
      have h1:=_e (l:=t) (k:=0) (by omega);rw [take_zero,nil_append,singleton_append,ht0'] at h1;exact h1
    rw [_c];refine ⟨by simp [qN],htpr.2.1.sublist (List.drop_sublist 1 t),?_⟩;intro x hx;have hlt:x < h+1:=by have:=htpr.2.2 x (List.mem_of_mem_drop hx);omega
    have hne:x≠h:=by
      intro rfl;have hnd:=htpr.2.1;rw [qae] at hnd;exact (nodup_cons.mp hnd).1 hx
    omega
  set m:=h - c;set a₂:=m+2;obtain ⟨u_tail,hu_tail_def⟩:∃ u_tail,u_tail=_an (t.drop 1):=⟨_,rfl⟩;have qT:u_tail.Perm (List.range h):=by rw [hu_tail_def];exact _aR qj
  have qf:=(_c u_tail).mp qT;have hu_D:InD u_tail:=by
    rw [hu_tail_def];exact (_bW qj).mpr (htD.sublist (List.drop_sublist 1 t))
  have hu_0:u_tail[0]! < m:=by
    rw [hu_tail_def,_n (by simp [qN];omega)];have hdl:(t.drop 1).length=h:=by simp [qN]
    rw [hdl,_g (by omega),show 1+(h - 1 - 0)=h by omega];omega
  have qL:u_tail.filter (fun u=>decide (m ≤ u))=(List.range c).map (·+m):=by
    rw [hu_tail_def];dsimp only [_an];have hdl:(t.drop 1).length=h:=by simp [qN]
    rw [hdl,filter_map,List.filter_reverse,List.map_reverse];have hfc:(t.drop 1).filter ((fun u=>decide (m ≤ u)) ∘ fun x=>h - 1 - x) =
        (t.drop 1).filter (fun x=>decide (x < c)):=by
      refine filter_congr fun x hx=>?_;dsimp only [Function.comp_apply];have hxlt:x < h:=((_c _).mp qj).2.2 x hx;by_cases hxc:x < c <;> simp [hxc,m] <;> omega
    rw [hfc,q7];apply List.ext_getElem
    · simp
    · intro j hj1 hj2;rw [length_map,length_range] at hj2;rw [getElem_reverse,getElem_map,getElem_range,getElem_map,getElem_range];simp only [length_map,length_range];omega
  obtain ⟨qs,hqs_def⟩:∃ qs,qs=q.map (fun v=>if 2 ≤ v then v+(m+1) else v):=⟨_,rfl⟩;have qd:qs.length=l+(k - h)+(b+c)+2:=by rw [hqs_def,length_map,qy]
  have qH:InD qs:=by
    rw [hqs_def,_K]
    · exact hqD
    · intro x _ y _;split_ifs <;> omega
  have qh:∀ u,u < l+(k - h)+(b+c)+2 →
      qs[u]! =if 2 ≤ q[u]! then q[u]!+(m+1) else q[u]!:=fun u hu=>by
    rw [hqs_def,_z (by omega)]
  have qQ:qs[0]! =1:=by rw [qh 0 (by omega),hq0];simp
  have qq:qs[l+1+(k - h)]! =0:=by
    rw [qh (l+1+(k - h)) (by omega)];have hqz:q[l+1+(k - h)]! =0:=by
      simpa [show l - 1+1+1+(k - h)=l+1+(k - h) by omega] using hqzero
    rw [hqz];simp
  have qo:qs[l]! =l+k+b+2:=by
    rw [qh l (by omega)];have hqm:q[l]! =l+(k - h)+(b+c)+1:=by
      simpa [show l - 1+1=l by omega,show l - 1+1+(k - h)+(b+c)+1=l+(k - h)+(b+c)+1 by omega] using hqmax
    rw [hqm];split_ifs <;> omega
  have qZ:qs[l+(k - h)+(b+c)+1]! =l+k+b+1:=by
    rw [qh (l+(k - h)+(b+c)+1) (by omega)];have hql:q[l+(k - h)+(b+c)+1]! =l+(k - h)+(b+c):=by
      simpa [show l - 1+(k - h)+(b+c)+2=l+(k - h)+(b+c)+1 by omega,
        show l - 1+(k - h)+(b+c)+1=l+(k - h)+(b+c) by omega] using hqlast
    rw [hql];split_ifs <;> omega
  have hqs_gt_a₂:∀ u,1 ≤ u→u < l+(k - h)+(b+c)+2→u≠l+1+(k - h)→a₂ < qs[u]!:=fun u hu1 hu2 hne=>by
    rw [qh u hu2];have hnd:=nodup_iff_injective_getElem.mp hqpr.2.1;have hqz:q[l+1+(k - h)]! =0:=by
      simpa [show l - 1+1+1+(k - h)=l+1+(k - h) by omega] using hqzero
    have hne0:q[u]!≠0:=by
      intro heq;have h1:q[u]'(by omega)=q[l+1+(k - h)]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),heq,hqz]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨l+1+(k - h),by omega⟩) h1);dsimp only at hv;exact hne hv
    have hne1:q[u]!≠1:=by
      intro heq;have h1:q[u]'(by omega)=q[0]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),heq,hq0]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨0,by omega⟩) h1);dsimp only at hv;omega
    split_ifs <;> omega
  have qn:_ar (qs.drop (l+2+(k - h))):=by
    rw [_j];intro i j hij hj;have hdl:(qs.drop (l+2+(k - h))).length=b+c:=by rw [length_drop,qd];omega
    rw [hdl] at hj
    rw [_g (by rw [qd];omega),_g (by rw [qd];omega),
      qh (l+2+(k - h)+i) (by omega),qh (l+2+(k - h)+j) (by omega)]
    have hlt:=hqdrop_inc.getElem_bang_lt (i:=i) (j:=j) hij (by rw [length_drop,qy];omega)
    rw [_g (by rw [qy];omega),_g (by rw [qy];omega),
      show l - 1+1+2+(k - h)=l+2+(k - h) by omega] at hlt
    split_ifs <;> omega
  obtain ⟨P',hP'_def⟩:∃ P',P'=(qs.drop 1).take (l - 1):=⟨_,rfl⟩;obtain ⟨L,hL_def⟩:∃ L,L=(qs.drop (l+1)).take (k - h):=⟨_,rfl⟩;obtain ⟨W_big,hW_def⟩:∃ W_big,W_big=(qs.drop (l+2+(k - h))).take c:=⟨_,rfl⟩;obtain ⟨Y,hY_def⟩:∃ Y,Y=qs.drop (l+2+(k - h)+c):=⟨_,rfl⟩;have qp:P'.length=l - 1:=by rw [hP'_def,length_take,length_drop,qd];omega
  have qw:L.length=k - h:=by rw [hL_def,length_take,length_drop,qd];omega
  have q0:W_big.length=c:=by rw [hW_def,length_take,length_drop,qd];omega
  have q3:Y.length=b:=by rw [hY_def,length_drop,qd];omega
  have qV:qs=[1]++P'++[l+k+b+2]++L++[0]++W_big++Y:=by
    have h1:=_e (l:=qs) (k:=l+1+(k - h)) (by rw [qd];omega);rw [qq,show l+1+(k - h)+1=l+2+(k - h) by omega] at h1;have h2:qs.drop (l+2+(k - h))=W_big++Y:=by
      conv_lhs=>rw [← List.take_append_drop c (qs.drop (l+2+(k - h)))]
      rw [drop_drop,← hW_def,← hY_def]
    have h3:=_e (l:=qs.take (l+1+(k - h))) (k:=l) (by rw [length_take,qd];omega)
    rw [List.take_take,Nat.min_eq_left (by omega),
      _h (by omega) (by rw [qd];omega),qo,List.drop_take,
      show l+1+(k - h) - (l+1)=k - h by omega] at h3
    have h4:=_e (l:=qs.take l) (k:=0) (by rw [length_take,qd];omega)
    rw [take_zero,nil_append,
      _h (by omega) (by rw [qd];omega),qQ,List.drop_take,
      show 0+1=1 by omega] at h4
    conv_lhs=>rw [h1,h2,h3,h4]
    rw [← hP'_def,← hL_def];simp only [append_assoc]
  set f:ℕ→ℕ:=fun u=>if u < m then u+2 else W_big[u - m]!;obtain ⟨tail,htail_def⟩:∃ tail,tail=u_tail.map f:=⟨_,rfl⟩;obtain ⟨p,hp_def⟩:∃ p,p=[1,a₂]++P'++[l+k+b+2]++L++tail++[0]++Y:=⟨_,rfl⟩;have qac:_aH l k (c,h,t,q)=p:=by
    dsimp only [_aH];rw [if_neg (by omega),← hu_tail_def,← hqs_def,← hW_def,← hP'_def,← hL_def,← hY_def,← htail_def,qo,← hp_def]
  rw [qac];clear qac;have qg:tail.length=h:=by rw [htail_def,length_map,qf.1]
  have qv:p.length=l+k+b+3:=by
    rw [hp_def];simp only [length_append,length_cons,length_nil,
      qp,qw,qg,q3];omega
  have qk:∀ j,j < c→W_big[j]! =qs[l+2+(k - h)+j]!∧a₂ < W_big[j]!:=fun j hj=>by
    have h1:W_big[j]! =qs[l+2+(k - h)+j]!:=by
      rw [hW_def,_h hj (by rw [length_drop,qd];omega),
        _g (by rw [qd];omega)]
    exact ⟨h1,by rw [h1];exact hqs_gt_a₂ _ (by omega) (by omega) (by omega)⟩
  have qi:∀ u v,u < h→v < h→(f u < f v↔u < v):=fun u v hu hv=>by
    dsimp only [f];rcases lt_or_ge u m with hum | hum <;> rcases lt_or_ge v m with hvm | hvm
    · simp [hum,hvm]
    · rw [if_pos hum,if_neg (by omega:¬ (v < m))];have:=(qk (v - m) (by omega)).2;omega
    · rw [if_neg (by omega:¬ (u < m)),if_pos hvm];have:=(qk (u - m) (by omega)).2;omega
    · rw [if_neg (by omega:¬ (u < m)),if_neg (by omega:¬ (v < m)),
        (qk (u - m) (by omega)).1,(qk (v - m) (by omega)).1]
      have qz:∀ x y,x < y→y < c→qs[l+2+(k - h)+x]! < qs[l+2+(k - h)+y]!:=fun x y hxy hyc=>by
        have hlt:=qn.getElem_bang_lt (i:=x) (j:=y) hxy (by rw [length_drop,qd];omega);rw [_g (by rw [qd];omega),_g (by rw [qd];omega)] at hlt;exact hlt
      constructor
      · intro hlt;by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hvu
        · omega
        · have:=qz (v - m) (u - m) (by omega) (by omega);omega
      · intro huv;exact qz (u - m) (v - m) (by omega) (by omega)
  have qS:InD tail:=by
    rw [htail_def,_K]
    · exact hu_D
    · intro u hu v hv;exact qi u v (qf.2.2 u hu) (qf.2.2 v hv)
  have qG:∀ i,i < h→u_tail[i]! < h:=fun i hi=>by
    rw [_a (by rw [qf.1];exact hi)];exact qf.2.2 _ (getElem_mem _)
  have ql:∀ u,u < h→(u < m→f u=u+2)∧(m ≤ u→a₂ < f u):=fun u hu=>by
    constructor
    · intro hlt;dsimp only [f];rw [if_pos hlt]
    · intro hge;dsimp only [f];rw [if_neg (by omega)];exact (qk (u - m) (by omega)).2
  have qa:∀ u,u < l+k+b+3 →
      (u=0→p[u]! =1) ∧
      (u=1→p[u]! =a₂) ∧
      (2 ≤ u→u < l+2+(k - h)→p[u]! =qs[u - 1]!∧a₂ < p[u]!) ∧
      (l+2+(k - h) ≤ u→u < l+2+k→p[u]! =f (u_tail[u - (l+2+(k - h))]!)) ∧
      (u=l+2+k→p[u]! =0) ∧
      (l+3+k ≤ u→p[u]! =qs[l+2+(k - h)+c+(u - (l+3+k))]!∧a₂ < p[u]!):=by
    intro u hu;have hL1:([1,a₂]++P').length=l+1:=by simp only [length_append,length_cons,length_nil,qp];omega
    have hL2:([1,a₂]++P'++[l+k+b+2]).length=l+2:=by rw [length_append,hL1,length_singleton]
    have hL3:([1,a₂]++P'++[l+k+b+2]++L).length=l+2+(k - h):=by rw [length_append,hL2,qw]
    have hL4:([1,a₂]++P'++[l+k+b+2]++L++tail).length=l+2+k:=by rw [length_append,hL3,qg];omega
    have hL5:([1,a₂]++P'++[l+k+b+2]++L++tail++[0]).length=l+3+k:=by rw [length_append,hL4,length_singleton];omega
    refine ⟨fun h0=>by subst h0;rw [hp_def];rfl,fun h1=>by subst h1;rw [hp_def];rfl,
      fun hu2 hu3=>?_,fun hu4 hu5=>?_,fun huz=>?_,fun hu6=>?_⟩
    · have hval:p[u]! =qs[u - 1]!:=by
        by_cases huP:u < l+1
        · rw [hp_def,_b (by rw [hL5];omega),
            _b (by rw [hL4];omega),
            _b (by rw [hL3];omega),
            _b (by rw [hL2];omega),
            _b (by rw [hL1];omega),
            _d (by simp;omega) (by rw [hL1];omega)]
          simp only [length_cons,length_nil]
          rw [hP'_def,_h (by omega) (by rw [length_drop,qd];omega),
            _g (by rw [qd];omega),show 1+(u - 2)=u - 1 by omega]
        · by_cases huM:u=l+1
          · subst huM;rw [hp_def,_b (by rw [hL5];omega),
              _b (by rw [hL4];omega),
              _b (by rw [hL3];omega),
              _b (by rw [hL2];omega),
              _d (by rw [hL1]) (by rw [hL2];omega),
              hL1,Nat.sub_self,Nat.add_sub_cancel,qo];rfl
          · rw [hp_def,_b (by rw [hL5];omega),
              _b (by rw [hL4];omega),
              _b (by rw [hL3];omega),
              _d (by rw [hL2];omega) (by rw [hL3];omega),hL2]
            rw [hL_def,_h (by omega) (by rw [length_drop,qd];omega),
              _g (by rw [qd];omega),show l+1+(u - (l+2))=u - 1 by omega]
      exact ⟨hval,by rw [hval];exact hqs_gt_a₂ (u - 1) (by omega) (by omega) (by omega)⟩
    · rw [hp_def,_b (by rw [hL5];omega),
        _b (by rw [hL4];omega),
        _d (by rw [hL3];omega) (by rw [hL4];omega),hL3,
        htail_def,_z (by rw [qf.1];omega)]
    · subst huz;rw [hp_def,_b (by rw [hL5];omega),
        _d (by rw [hL4]) (by rw [hL5];omega),hL4,Nat.sub_self];rfl
    · rw [hp_def,_d (by rw [hL5];omega) (by rw [length_append,hL5,q3];omega),hL5,
        hY_def,_g (by rw [qd];omega)]
      exact ⟨rfl,hqs_gt_a₂ _ (by omega) (by omega) (by omega)⟩
  let posInQ:ℕ→ℕ:=fun u =>
    if u=0 then 0
    else if u < l+2+(k - h) then u - 1
    else if u < l+2+k then l+2+(k - h)+((u_tail.take (u - (l+2+(k - h)))).filter (fun w=>decide (m ≤ w))).length
    else if u=l+2+k then l+1+(k - h)
    else l+2+(k - h)+c+(u - (l+3+k))
  have qc:∀ u,u < l+k+b+3→u≠1 →
      (u < l+2+(k - h)∨u=l+2+k∨a₂ < p[u]!) →
      posInQ u < qs.length∧qs[posInQ u]! =p[u]!:=by
    intro u hu hne1 hcase;dsimp only [posInQ];by_cases h0:u=0
    · subst h0;rw [if_pos rfl];exact ⟨by omega,by rw [qQ,(qa 0 hu).1 rfl]⟩
    · rw [if_neg h0];by_cases h1:u < l+2+(k - h)
      · rw [if_pos h1];exact ⟨by omega,((qa u hu).2.2.1 (by omega) h1).1.symm⟩
      · rw [if_neg h1];by_cases h2:u < l+2+k
        · rw [if_pos h2];have hgt:a₂ < p[u]!:=by rcases hcase with h | h | h;exact absurd h h1;omega;exact h
          have hpu:=(qa u hu).2.2.2.1 (by omega) h2;set u':=u - (l+2+(k - h));have qan:u' < u_tail.length:=by rw [qf.1];omega
          have qM:m ≤ u_tail[u']!:=by
            by_contra hlt;push Not at hlt;rw [hpu] at hgt;dsimp only [f] at hgt;rw [if_pos hlt] at hgt;omega
          have qt:=_l (l:=u_tail) (q:=fun w=>decide (m ≤ w)) qan (decide_eq_true qM);rw [qL] at qt;have q6:((u_tail.take u').filter (fun w=>decide (m ≤ w))).length < c:=by simpa using qt.1
          rw [_a qt.1,getElem_map,getElem_range] at qt;refine ⟨by omega,?_⟩;rw [hpu];dsimp only [f];rw [if_neg (by omega),← qt.2,Nat.add_sub_cancel];exact (qk _ q6).1.symm
        · rw [if_neg h2];by_cases h3:u=l+2+k
          · subst h3;rw [if_pos rfl];exact ⟨by omega,by rw [qq,(qa _ hu).2.2.2.2.1 rfl]⟩
          · rw [if_neg h3];exact ⟨by omega,((qa u hu).2.2.2.2.2 (by omega)).1.symm⟩
  have qb:∀ u v,u < v→v < l+k+b+3→u≠1→v≠1 →
      u≠l+2+k→v≠l+2+k →
      (u < l+2+(k - h)∨a₂ < p[u]!)→(v < l+2+(k - h)∨a₂ < p[v]!) →
      posInQ u < posInQ v:=by
    intro u v huv hv hu1 hv1 hu0 hv0 hcu hcv;dsimp only [posInQ];by_cases h0:u=0
    · subst h0;rw [if_pos rfl,if_neg (by omega)];by_cases hv1':v < l+2+(k - h)
      · rw [if_pos hv1'];omega
      · rw [if_neg hv1'];by_cases hv2':v < l+2+k
        · rw [if_pos hv2'];omega
        · rw [if_neg hv2',if_neg hv0];omega
    · rw [if_neg h0,if_neg (by omega:v≠0)];by_cases hu1':u < l+2+(k - h)
      · rw [if_pos hu1'];by_cases hv1':v < l+2+(k - h)
        · rw [if_pos hv1'];omega
        · rw [if_neg hv1'];by_cases hv2':v < l+2+k
          · rw [if_pos hv2'];omega
          · rw [if_neg hv2',if_neg hv0];omega
      · rw [if_neg hu1',if_neg (by omega:¬ (v < l+2+(k - h)))];by_cases hu2':u < l+2+k
        · rw [if_pos hu2'];have hgt:a₂ < p[u]!:=by rcases hcu with h | h;exact absurd h hu1';exact h
          have hpu:=(qa u (by omega)).2.2.2.1 (by omega) hu2';set u':=u - (l+2+(k - h));have qM:m ≤ u_tail[u']!:=by
            by_contra hlt;push Not at hlt;rw [hpu] at hgt;dsimp only [f] at hgt;rw [if_pos hlt] at hgt;omega
          by_cases hv2':v < l+2+k
          · rw [if_pos hv2'];have:=_u (l:=u_tail) (q:=fun w=>decide (m ≤ w))
              (u:=u') (v:=v - (l+2+(k - h))) (by omega) (by rw [qf.1];omega) (decide_eq_true qM)
            omega
          · rw [if_neg hv2',if_neg hv0];have qt:=_l (l:=u_tail) (q:=fun w=>decide (m ≤ w))
              (by rw [qf.1];omega) (decide_eq_true qM)
            rw [qL] at qt;simp at qt;omega
        · rw [if_neg hu2',if_neg hu0,if_neg (by omega:¬ (v < l+2+k)),if_neg hv0];omega
  have qe:∀ u v,l+2+(k - h) ≤ u→u < v→v < l+k+b+3 →
      a₂ < p[u]!→a₂ < p[v]!→p[u]! < p[v]!:=fun u v hu1 huv hv hgu hgv=>by
    have hu0:u≠l+2+k:=fun heq=>by rw [(qa u (by omega)).2.2.2.2.1 heq] at hgu;omega
    have hv0:v≠l+2+k:=fun heq=>by rw [(qa v hv).2.2.2.2.1 heq] at hgv;omega
    have hpu:=qc u (by omega) (by omega) (Or.inr (Or.inr hgu));have hpv:=qc v hv (by omega) (Or.inr (Or.inr hgv));have hlt_pos:=qb u v huv hv (by omega) (by omega) hu0 hv0 (Or.inr hgu) (Or.inr hgv);have hge_pos:l+2+(k - h) ≤ posInQ u:=by
      dsimp only [posInQ];rw [if_neg (by omega),if_neg (by omega)];split_ifs <;> omega
    have hlt:=qn.getElem_bang_lt (i:=posInQ u - (l+2+(k - h)))
      (j:=posInQ v - (l+2+(k - h))) (by omega) (by rw [length_drop,qd];omega)
    rw [_g (by rw [qd];omega),_g (by rw [qd];omega),
      show l+2+(k - h)+(posInQ u - (l+2+(k - h)))=posInQ u by omega,
      show l+2+(k - h)+(posInQ v - (l+2+(k - h)))=posInQ v by omega] at hlt
    rw [← hpu.2,← hpv.2];exact hlt
  have hpD:InD p:=by
    constructor
    · intro i j k' t_i hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qv] at ht;by_cases hk_pre:k' < l+2+(k - h)
      ·
        have qag:2 ≤ i:=by
          rcases eq_or_ne i 0 with rfl | hi0
          · rw [(qa 0 (by omega)).1 rfl] at h1;rcases eq_or_ne j 1 with rfl | hj1
            · rw [(qa 1 (by omega)).2.1 rfl] at h1;omega
            · have:=((qa j (by omega)).2.2.1 (by omega) (by omega)).2;omega
          · rcases eq_or_ne i 1 with rfl | hi1
            · rw [(qa 1 (by omega)).2.1 rfl] at h1;have:=((qa j (by omega)).2.2.1 (by omega) (by omega)).2;omega
            · omega
        have hi_gt:a₂ < p[i]!:=((qa i (by omega)).2.2.1 qag (by omega)).2;have hj_gt:a₂ < p[j]!:=((qa j (by omega)).2.2.1 (by omega) (by omega)).2;have q1:a₂ < p[t_i]!:=by omega
        have hk_gt:a₂ < p[k']!:=by omega
        have ht0:t_i≠l+2+k:=fun heq=>by rw [(qa t_i ht).2.2.2.2.1 heq] at q1;omega
        have hpi:=qc i (by omega) (by omega) (Or.inl (by omega));have hpj:=qc j (by omega) (by omega) (Or.inl (by omega));have hpk:=qc k' (by omega) (by omega) (Or.inl hk_pre);have hpt:=qc t_i ht (by omega) (Or.inr (Or.inr q1));exact qH.1 (posInQ i) (posInQ j) (posInQ k') (posInQ t_i)
          (qb i j hij (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
          (qb j k' hjk (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl hk_pre))
          (qb k' t_i hkt ht (by omega) (by omega) (by omega) ht0 (Or.inl hk_pre) (Or.inr q1)) hpt.1
          ⟨by rw [hpj.2,hpi.2];exact h1,by rw [hpi.2,hpt.2];exact h2,by rw [hpt.2,hpk.2];exact h3⟩
      ·
        have q9:k' < l+2+k:=by
          by_contra hkge;rcases eq_or_lt_of_le (not_lt.mp hkge) with rfl | hkY
          · rw [(qa (l+2+k) (by omega)).2.2.2.2.1 rfl] at h3;omega
          · have hkg:=((qa k' (by omega)).2.2.2.2.2 (by omega)).2;have htg:=((qa t_i ht).2.2.2.2.2 (by omega)).2;have:=qe k' t_i (by omega) hkt ht hkg htg;omega
        have qA:t_i < l+2+k:=by
          by_contra htge;rcases eq_or_lt_of_le (not_lt.mp htge) with rfl | htY
          · rw [(qa (l+2+k) ht).2.2.2.2.1 rfl] at h2;omega
          · have htg:=((qa t_i ht).2.2.2.2.2 (by omega)).2;have hkg:a₂ < p[k']!:=by omega
            have:=qe k' t_i (by omega) hkt ht hkg htg;omega
        have ht_lt_a₂:p[t_i]! < a₂:=by
          by_contra hge;have htg:a₂ < p[t_i]!:=by
            have hpu:=(qa t_i ht).2.2.2.1 (by omega) qA;have hu':=qG (t_i - (l+2+(k - h))) (by omega);rw [hpu] at hge ⊢;rcases lt_or_ge u_tail[t_i - (l+2+(k - h))]! m with hlt | hge'
            · rw [(ql _ hu').1 hlt] at hge;omega
            · exact (ql _ hu').2 hge'
          have:=qe k' t_i (by omega) hkt ht (by omega) htg;omega
        have qO:l+2+(k - h) ≤ i:=by
          by_contra hilt;rcases eq_or_ne i 0 with rfl | hi0
          · rw [(qa 0 (by omega)).1 rfl] at h1;have qah:j < l+2+k:=by omega
            by_cases hj1:j=1
            · rw [hj1,(qa 1 (by omega)).2.1 rfl] at h1;omega
            · by_cases hjpre:j < l+2+(k - h)
              · have:=((qa j (by omega)).2.2.1 (by omega) hjpre).2;omega
              · have hpj:=(qa j (by omega)).2.2.2.1 (by omega) qah;have hu':=qG (j - (l+2+(k - h))) (by omega);rw [hpj] at h1;rcases lt_or_ge u_tail[j - (l+2+(k - h))]! m with hlt | hge'
                · rw [(ql _ hu').1 hlt] at h1;omega
                · have:=(ql _ hu').2 hge';omega
          · rcases eq_or_ne i 1 with rfl | hi1
            · rw [(qa 1 (by omega)).2.1 rfl] at h2;omega
            · have:=((qa i (by omega)).2.2.1 (by omega) (by omega)).2;omega
        have hgt:∀ u,l+2+(k - h) ≤ u→u < l+2+k→p[u]! =tail[u - (l+2+(k - h))]!:=fun u hu1 hu2=>by
          rw [(qa u (by omega)).2.2.2.1 hu1 hu2,htail_def,_z (by rw [qf.1];omega)]
        rw [hgt j (by omega) (by omega),hgt i qO (by omega)] at h1;rw [hgt i qO (by omega),hgt t_i (by omega) qA] at h2;rw [hgt t_i (by omega) qA,hgt k' (by omega) q9] at h3;exact qS.1 (i - (l+2+(k - h))) (j - (l+2+(k - h)))
          (k' - (l+2+(k - h))) (t_i - (l+2+(k - h)))
          (by omega) (by omega) (by omega) (by rw [qg];omega) ⟨h1,h2,h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qv] at hi₆;by_cases h1_tail:l+2+(k - h) ≤ i₁
      ·
        have qad:i₆ < l+2+k:=by
          by_contra h6ge;rcases eq_or_lt_of_le (not_lt.mp h6ge) with rfl | h6Y
          · rw [(qa (l+2+k) hi₆).2.2.2.2.1 rfl] at h4;omega
          · have h6g:=((qa i₆ hi₆).2.2.2.2.2 (by omega)).2;have h3g:a₂ < p[i₃]!:=by omega
            have:=qe i₃ i₆ (by omega) (by omega) hi₆ h3g h6g;omega
        have hgt:∀ u,l+2+(k - h) ≤ u→u < l+2+k→p[u]! =tail[u - (l+2+(k - h))]!:=fun u hu1 hu2=>by
          rw [(qa u (by omega)).2.2.2.1 hu1 hu2,htail_def,_z (by rw [qf.1];omega)]
        rw [hgt i₄ (by omega) (by omega),hgt i₁ h1_tail (by omega)] at h1;rw [hgt i₁ h1_tail (by omega),hgt i₅ (by omega) (by omega)] at h2;rw [hgt i₅ (by omega) (by omega),hgt i₂ (by omega) (by omega)] at h3;rw [hgt i₂ (by omega) (by omega),hgt i₆ (by omega) qad] at h4;rw [hgt i₆ (by omega) qad,hgt i₃ (by omega) (by omega)] at h5;exact qS.2 (i₁ - (l+2+(k - h))) (i₂ - (l+2+(k - h))) (i₃ - (l+2+(k - h)))
          (i₄ - (l+2+(k - h))) (i₅ - (l+2+(k - h))) (i₆ - (l+2+(k - h)))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [qg];omega) ⟨h1,h2,h3,h4,h5⟩
      ·
        by_cases h10:i₁=0
        ·
          subst h10;rw [(qa 0 (by omega)).1 rfl] at h1 h2;have h4z:i₄=l+2+k:=by
            by_contra hne;by_cases h4p:i₄ < l+2+(k - h)
            · have:=((qa i₄ (by omega)).2.2.1 (by omega) h4p).2;omega
            · by_cases h4t:i₄ < l+2+k
              · have hp4:=(qa i₄ (by omega)).2.2.2.1 (by omega) h4t;have hu':=qG (i₄ - (l+2+(k - h))) (by omega);rw [hp4] at h1;rcases lt_or_ge u_tail[i₄ - (l+2+(k - h))]! m with hlt | hge'
                · rw [(ql _ hu').1 hlt] at h1;omega
                · have:=(ql _ hu').2 hge';omega
              · have:=((qa i₄ (by omega)).2.2.2.2.2 (by omega)).2;omega
          have h5g:=((qa i₅ (by omega)).2.2.2.2.2 (by omega)).2;have h6g:=((qa i₆ hi₆).2.2.2.2.2 (by omega)).2;have h2g:a₂ < p[i₂]!:=by omega
          have h3g:a₂ < p[i₃]!:=by omega
          have qW:i₂≠1:=fun heq=>by rw [heq,(qa 1 (by omega)).2.1 rfl] at h2g;omega
          have qm:i₃ < l+2+(k - h):=by
            by_contra h3ge;have:=qe i₃ i₆ (by omega) (by omega) hi₆ h3g h6g;omega
          have hp1:=qc 0 (by omega) (by omega) (Or.inl (by omega));have hp2:=qc i₂ (by omega) qW (Or.inl (by omega));have hp3:=qc i₃ (by omega) (by omega) (Or.inl qm);have hp4:=qc i₄ (by omega) (by omega) (Or.inr (Or.inl h4z));have hp5:=qc i₅ (by omega) (by omega) (Or.inr (Or.inr h5g));have hp6:=qc i₆ hi₆ (by omega) (Or.inr (Or.inr h6g));have qJ:posInQ i₃ < posInQ i₄:=by
            dsimp only [posInQ];rw [if_neg (by omega),if_pos qm,if_neg (by omega),
              if_neg (by omega),if_neg (by omega),if_pos h4z];omega
          have qK:posInQ i₄ < posInQ i₅:=by
            dsimp only [posInQ];rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos h4z,
              if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega
          exact qH.2 (posInQ 0) (posInQ i₂) (posInQ i₃) (posInQ i₄) (posInQ i₅) (posInQ i₆)
            (qb 0 i₂ h12 (by omega) (by omega) qW (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)))
            (qb i₂ i₃ h23 (by omega) qW (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl qm))
            qJ qK
            (qb i₅ i₆ h56 hi₆ (by omega) (by omega) (by omega) (by omega) (Or.inr h5g) (Or.inr h6g)) hp6.1
            ⟨by rw [hp4.2,hp1.2,(qa 0 (by omega)).1 rfl];exact h1,
             by rw [hp1.2,hp5.2,(qa 0 (by omega)).1 rfl];exact h2,
             by rw [hp5.2,hp2.2];exact h3,by rw [hp2.2,hp6.2];exact h4,by rw [hp6.2,hp3.2];exact h5⟩
        ·
          have h1_ge:a₂ ≤ p[i₁]!:=by
            rcases eq_or_ne i₁ 1 with rfl | h1ne
            · rw [(qa 1 (by omega)).2.1 rfl]
            · exact le_of_lt ((qa i₁ (by omega)).2.2.1 (by omega) (by omega)).2
          have h5g:a₂ < p[i₅]!:=by omega
          have h2g:a₂ < p[i₂]!:=by omega
          have h6g:a₂ < p[i₆]!:=by omega
          have h3g:a₂ < p[i₃]!:=by omega
          have qD:i₅≠l+2+k:=fun heq=>by rw [(qa i₅ (by omega)).2.2.2.2.1 heq] at h5g;omega
          have q2:i₆≠l+2+k:=fun heq=>by rw [(qa i₆ hi₆).2.2.2.2.1 heq] at h6g;omega
          have qE:i₂≠l+2+k:=fun heq=>by rw [(qa i₂ (by omega)).2.2.2.2.1 heq] at h2g;omega
          have qR:i₃≠l+2+k:=fun heq=>by rw [(qa i₃ (by omega)).2.2.2.2.1 heq] at h3g;omega
          rcases lt_or_ge a₂ p[i₄]! with h4g | h4le
          ·
            have h1ne:i₁≠1:=fun heq=>by rw [heq,(qa 1 (by omega)).2.1 rfl] at h1;omega
            have qab:i₄≠l+2+k:=fun heq=>by rw [(qa i₄ (by omega)).2.2.2.2.1 heq] at h4g;omega
            have hp1:=qc i₁ (by omega) h1ne (Or.inl (by omega));have hp2:=qc i₂ (by omega) (by omega) (Or.inr (Or.inr h2g));have hp3:=qc i₃ (by omega) (by omega) (Or.inr (Or.inr h3g));have hp4:=qc i₄ (by omega) (by omega) (Or.inr (Or.inr h4g));have hp5:=qc i₅ (by omega) (by omega) (Or.inr (Or.inr h5g));have hp6:=qc i₆ hi₆ (by omega) (Or.inr (Or.inr h6g));exact qH.2 (posInQ i₁) (posInQ i₂) (posInQ i₃) (posInQ i₄) (posInQ i₅) (posInQ i₆)
              (qb i₁ i₂ h12 (by omega) h1ne (by omega) (by omega) qE (Or.inl (by omega)) (Or.inr h2g))
              (qb i₂ i₃ h23 (by omega) (by omega) (by omega) qE qR (Or.inr h2g) (Or.inr h3g))
              (qb i₃ i₄ h34 (by omega) (by omega) (by omega) qR qab (Or.inr h3g) (Or.inr h4g))
              (qb i₄ i₅ h45 (by omega) (by omega) (by omega) qab qD (Or.inr h4g) (Or.inr h5g))
              (qb i₅ i₆ h56 hi₆ (by omega) (by omega) qD q2 (Or.inr h5g) (Or.inr h6g)) hp6.1
              ⟨by rw [hp4.2,hp1.2];exact h1,by rw [hp1.2,hp5.2];exact h2,
               by rw [hp5.2,hp2.2];exact h3,by rw [hp2.2,hp6.2];exact h4,by rw [hp6.2,hp3.2];exact h5⟩
          ·
            have h4_ge:l+2+(k - h) ≤ i₄:=by
              by_contra hlt;have:=((qa i₄ (by omega)).2.2.1 (by omega) (by omega)).2;omega
            have qm:i₃ < l+2+(k - h):=by
              by_contra h3ge;have:=qe i₃ i₆ (by omega) (by omega) hi₆ h3g h6g;omega
            have hp2:=qc i₂ (by omega) (by omega) (Or.inl (by omega));have hp3:=qc i₃ (by omega) (by omega) (Or.inl qm);have hp5:=qc i₅ (by omega) (by omega) (Or.inr (Or.inr h5g));have hp6:=qc i₆ hi₆ (by omega) (Or.inr (Or.inr h6g));have qC:posInQ i₃ < l+1+(k - h):=by
              dsimp only [posInQ];rw [if_neg (by omega),if_pos qm];omega
            have qF:l+1+(k - h) < posInQ i₅:=by
              dsimp only [posInQ];rw [if_neg (by omega),if_neg (by omega)];by_cases h5t:i₅ < l+2+k
              · rw [if_pos h5t];omega
              · rw [if_neg h5t,if_neg qD];omega
            rcases eq_or_ne i₁ 1 with rfl | h1ne
            · exact qH.2 0 (posInQ i₂) (posInQ i₃) (l+1+(k - h)) (posInQ i₅) (posInQ i₆)
                (by dsimp only [posInQ];rw [if_neg (by omega),if_pos (by omega)];omega)
                (qb i₂ i₃ h23 (by omega) (by omega) (by omega) qE qR (Or.inl (by omega)) (Or.inl qm))
                qC qF
                (qb i₅ i₆ h56 hi₆ (by omega) (by omega) qD q2 (Or.inr h5g) (Or.inr h6g)) hp6.1
                ⟨by rw [qq,qQ];omega,by rw [qQ,hp5.2];omega,
                 by rw [hp5.2,hp2.2];exact h3,by rw [hp2.2,hp6.2];exact h4,by rw [hp6.2,hp3.2];exact h5⟩
            · have hp1:=qc i₁ (by omega) h1ne (Or.inl (by omega));have h1g:a₂ < p[i₁]!:=((qa i₁ (by omega)).2.2.1 (by omega) (by omega)).2;exact qH.2 (posInQ i₁) (posInQ i₂) (posInQ i₃) (l+1+(k - h)) (posInQ i₅) (posInQ i₆)
                (qb i₁ i₂ h12 (by omega) h1ne (by omega) (by omega) qE (Or.inl (by omega)) (Or.inl (by omega)))
                (qb i₂ i₃ h23 (by omega) (by omega) (by omega) qE qR (Or.inl (by omega)) (Or.inl qm))
                qC qF
                (qb i₅ i₆ h56 hi₆ (by omega) (by omega) qD q2 (Or.inr h5g) (Or.inr h6g)) hp6.1
                ⟨by rw [qq,hp1.2];omega,by rw [hp1.2,hp5.2];exact h2,
                 by rw [hp5.2,hp2.2];exact h3,by rw [hp2.2,hp6.2];exact h4,by rw [hp6.2,hp3.2];exact h5⟩
  have qP:p.Perm (List.range (l+1+k+b+2)):=by
    rw [_c];refine ⟨by omega,?_,?_⟩
    ·
      rw [nodup_iff_injective_getElem];intro ⟨u,hu⟩ ⟨v,hv⟩ hEq;have hu':u < l+k+b+3:=by omega
      have hv':v < l+k+b+3:=by omega
      have qu:p[u]! =p[v]!:=by rw [_a hu,_a hv];exact hEq
      suffices h:u=v by exact Fin.ext h
      by_contra hne;have qaa:qs.Nodup:=by
        rw [hqs_def];exact List.Nodup.map_on (fun x _ y _ hxy=>by split_ifs at hxy <;> omega) hqpr.2.1
      have qaj:=nodup_iff_injective_getElem.mp qaa;have q4:∀ i j,i < qs.length→j < qs.length→qs[i]! =qs[j]!→i=j:=fun i j hi hj heq=>by
        rw [_a hi,_a hj] at heq;exact congrArg Fin.val (qaj (a₁:=⟨i,hi⟩) (a₂:=⟨j,hj⟩) heq)
      have qx:∀ w,w < l+k+b+3 →
          (w=l+2+k↔p[w]! =0) ∧
          (w=0↔p[w]! =1) ∧
          (w=1↔p[w]! =a₂) ∧
          ((2 ≤ p[w]!∧p[w]! < a₂)→l+2+(k - h) ≤ w∧w < l+2+k):=fun w hw=>by
        have hg:=qa w hw;by_cases h0:w=0
        · subst h0;rw [hg.1 rfl];refine ⟨by omega,by simp,by omega,by omega⟩
        · by_cases h1:w=1
          · subst h1;rw [hg.2.1 rfl];refine ⟨by omega,by omega,by simp,by omega⟩
          · by_cases h2:w < l+2+(k - h)
            · have:=(hg.2.2.1 (by omega) h2).2;refine ⟨by omega,by omega,by omega,by omega⟩
            · by_cases h3:w < l+2+k
              · have hpw:=hg.2.2.2.1 (by omega) h3;have hu':=qG (w - (l+2+(k - h))) (by omega);rw [hpw];rcases lt_or_ge u_tail[w - (l+2+(k - h))]! m with hlt | hge'
                · rw [(ql _ hu').1 hlt];refine ⟨by omega,by omega,by omega,fun _=>⟨by omega,h3⟩⟩
                · have:=(ql _ hu').2 hge';refine ⟨by omega,by omega,by omega,by omega⟩
              · by_cases h4:w=l+2+k
                · subst h4;rw [hg.2.2.2.2.1 rfl];refine ⟨by simp,by omega,by omega,by omega⟩
                · have:=(hg.2.2.2.2.2 (by omega)).2;refine ⟨by omega,by omega,by omega,by omega⟩
      have hcu:=qx u hu';have hcv:=qx v hv';by_cases hp0:p[u]! =0
      · exact hne ((hcu.1.mpr hp0).trans (hcv.1.mpr (qu ▸ hp0)).symm)
      · by_cases hp1:p[u]! =1
        · exact hne ((hcu.2.1.mpr hp1).trans (hcv.2.1.mpr (qu ▸ hp1)).symm)
        · by_cases hpa:p[u]! =a₂
          · exact hne ((hcu.2.2.1.mpr hpa).trans (hcv.2.2.1.mpr (qu ▸ hpa)).symm)
          · by_cases hps:p[u]! < a₂
            · have hu_t:=hcu.2.2.2 ⟨by omega,hps⟩;have hv_t:=hcv.2.2.2 ⟨by omega,qu ▸ hps⟩;have hpu:=(qa u hu').2.2.2.1 hu_t.1 hu_t.2;have hpv:=(qa v hv').2.2.2.1 hv_t.1 hv_t.2;rw [hpu,hpv] at qu;have hlt1:u_tail[u - (l+2+(k - h))]! < h:=by
                rw [_a (by rw [qf.1];omega)];exact qf.2.2 _ (getElem_mem _)
              have hlt2:u_tail[v - (l+2+(k - h))]! < h:=by
                rw [_a (by rw [qf.1];omega)];exact qf.2.2 _ (getElem_mem _)
              have hequ:u_tail[u - (l+2+(k - h))]! =u_tail[v - (l+2+(k - h))]!:=by
                by_contra hneu;rcases lt_or_gt_of_ne hneu with hlt | hgt
                · have:=(qi _ _ hlt1 hlt2).mpr hlt;omega
                · have:=(qi _ _ hlt2 hlt1).mpr hgt;omega
              rw [_a (by rw [qf.1];omega),_a (by rw [qf.1];omega)] at hequ
              have qap:=congrArg Fin.val ((nodup_iff_injective_getElem.mp qf.2.1)
                (a₁:=⟨u - (l+2+(k - h)),by rw [qf.1];omega⟩)
                (a₂:=⟨v - (l+2+(k - h)),by rw [qf.1];omega⟩) hequ)
              dsimp only at qap;omega
            · have hgu:a₂ < p[u]!:=by omega
              have hgv:a₂ < p[v]!:=by omega
              have hu1:u≠1:=fun h=>hpa (hcu.2.2.1.mp h);have hv1:v≠1:=fun h=>hpa (qu.trans (hcv.2.2.1.mp h));have hu0:u≠l+2+k:=fun h=>hp0 (hcu.1.mp h);have hv0:v≠l+2+k:=fun h=>hp0 (qu.trans (hcv.1.mp h));have hpu:=qc u hu' hu1 (Or.inr (Or.inr hgu));have hpv:=qc v hv' hv1 (Or.inr (Or.inr hgv));have hpos_eq:posInQ u=posInQ v:=q4 _ _ hpu.1 hpv.1 (by rw [hpu.2,hpv.2,qu]);rcases lt_or_gt_of_ne hne with hlt | hgt
              · have:=qb u v hlt hv' hu1 hv1 hu0 hv0 (Or.inr hgu) (Or.inr hgv);omega
              · have:=qb v u hgt hu' hv1 hu1 hv0 hu0 (Or.inr hgv) (Or.inr hgu);omega
    · intro x hx;rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;rw [← _a hu];have hu':u < l+k+b+3:=by omega
      have qI:∀ w,w < qs.length→qs[w]! < l+k+b+3:=fun w hw=>by
        rw [qh w (by omega)];have hqlt:q[w]! < l+(k - h)+(b+c)+2:=by
          rw [_a (by omega)];have:=hqpr.2.2 _ (getElem_mem (l:=q) (n:=w) (by omega));omega
        split_ifs <;> omega
      have hg:=qa u hu';by_cases h0:u=0
      · rw [hg.1 h0];omega
      · by_cases h1:u=1
        · rw [hg.2.1 h1];omega
        · by_cases h2:u < l+2+(k - h)
          · rw [(hg.2.2.1 (by omega) h2).1];have:=qI (u - 1) (by omega);omega
          · by_cases h3:u < l+2+k
            · rw [hg.2.2.2.1 (by omega) h3];have hu_b:=qG (u - (l+2+(k - h))) (by omega);dsimp only [f];split_ifs with hlt
              · omega
              · have:=(qk (u_tail[u - (l+2+(k - h))]! - m) (by omega)).1;rw [this];have:=qI (l+2+(k - h)+(u_tail[u - (l+2+(k - h))]! - m)) (by omega);omega
            · by_cases h4:u=l+2+k
              · rw [hg.2.2.2.2.1 h4];omega
              · rw [(hg.2.2.2.2.2 (by omega)).1];have:=qI (l+2+(k - h)+c+(u - (l+3+k))) (by omega);omega
  have qX:p ∈ _Y l b k:=by
    rw [_W,_y];refine ⟨⟨qP,hpD,by omega,(qa 0 (by omega)).1 rfl,?_,?_,?_,?_⟩,hb,?_⟩
    · rw [((qa (l+1) (by omega)).2.2.1 (by omega) (by omega)).1,Nat.add_sub_cancel,qo];omega
    · rw [_j];intro i j hij hj;have hltl:(p.take (l+1)).length=l+1:=by rw [length_take,qv];omega
      rw [hltl] at hj
      rw [_h (by omega) (by rw [qv];omega),
        _h (by omega) (by rw [qv];omega)]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [(qa 0 (by omega)).1 rfl];rcases eq_or_ne j 1 with rfl | hj1
        · rw [(qa 1 (by omega)).2.1 rfl];omega
        · have:=((qa j (by omega)).2.2.1 (by omega) (by omega)).2;omega
      · rcases eq_or_ne i 1 with rfl | hi1
        · rw [(qa 1 (by omega)).2.1 rfl];exact ((qa j (by omega)).2.2.1 (by omega) (by omega)).2
        · rw [((qa i (by omega)).2.2.1 (by omega) (by omega)).1,
            ((qa j (by omega)).2.2.1 (by omega) (by omega)).1,
            qh (i - 1) (by omega),qh (j - 1) (by omega)]
          have hlt:=hqinc.getElem_bang_lt (i:=i - 1) (j:=j - 1) (by omega) (by rw [length_take,qy];omega)
          rw [_h (by omega) (by rw [qy];omega),
            _h (by omega) (by rw [qy];omega)] at hlt
          split_ifs <;> omega
    · rw [show l+1+1+k=l+2+k by omega,(qa (l+2+k) (by omega)).2.2.2.2.1 rfl]
    · rw [_j];intro i j hij hj;have hdl:(p.drop (l+1+2+k)).length=b:=by rw [length_drop,qv];omega
      rw [hdl] at hj
      rw [_g (by rw [qv];omega),_g (by rw [qv];omega),
        show l+1+2+k+i=l+3+k+i by omega,
        show l+1+2+k+j=l+3+k+j by omega]
      exact qe (l+3+k+i) (l+3+k+j) (by omega) (by omega) (by omega)
        ((qa (l+3+k+i) (by omega)).2.2.2.2.2 (by omega)).2
        ((qa (l+3+k+j) (by omega)).2.2.2.2.2 (by omega)).2
    · rw [((qa (l+k+b+2) (by omega)).2.2.2.2.2 (by omega)).1,
        show l+2+(k - h)+c+(l+k+b+2 - (l+3+k))=l+(k - h)+(b+c)+1 by omega,qZ]
  have q8:_aI l k p=(c,h,t,q):=by
    clear hpD qP qX qc qb qe;have hp1:p[1]! =a₂:=(qa 1 (by omega)).2.1 rfl;have hB₁_eq:(p.drop (l+2)).take k=L++tail:=by
      rw [hp_def]
      rw [append_assoc ([1,a₂]++P'++[l+k+b+2]),
        append_assoc ([1,a₂]++P'++[l+k+b+2]),
        append_assoc ([1,a₂]++P'++[l+k+b+2]),
        drop_append,drop_eq_nil_of_le (by simp [qp];omega),nil_append]
      simp only [length_append,length_cons,length_nil,qp]
      rw [show l+2 - (2+(l - 1)+1)=0 by omega,drop_zero,
        append_assoc (L++tail) [0] Y,
        take_append_of_le_length (by simp [qw,qg];omega),
        take_of_length_le (by simp [qw,qg];omega)]
    have qao:∀ x ∈ L,decide (a₂ ≤ x)=true:=fun x hx=>by
      rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u < k - h:=by omega
      rw [← _a hu,hL_def,_h hu' (by rw [length_drop,qd];omega),
        _g (by rw [qd];omega)]
      have:=hqs_gt_a₂ (l+1+u) (by omega) (by omega) (by omega);exact decide_eq_true (le_of_lt this)
    have qB:tail≠[]:=fun hnil=>by
      have:=congrArg List.length hnil;rw [qg] at this;simp at this;omega
    have htail_0:tail[0]! < a₂:=by
      rw [htail_def,_z (by rw [qf.1];omega)];dsimp only [f];rw [if_pos hu_0];omega
    have htw:=_ah (q:=fun x=>decide (a₂ ≤ x)) (l₁:=L) (l₂:=tail)
      qao qB (by rw [decide_eq_false_iff_not];omega)
    rw [← hB₁_eq] at htw;have qU:tail.filter (fun x=>decide (a₂ < x))=W_big:=by
      rw [htail_def,filter_map];have hfc:u_tail.filter ((fun x=>decide (a₂ < x)) ∘ f)=u_tail.filter (fun u=>decide (m ≤ u)):=by
        refine filter_congr fun u hu=>?_;dsimp only [Function.comp_apply,f];have hult:=qf.2.2 u hu;rcases lt_or_ge u m with hum | hum
        · rw [if_pos hum];simp [show ¬ (a₂ < u+2) by omega,show ¬ (m ≤ u) by omega]
        · rw [if_neg (by omega:¬ (u < m))];have:=(qk (u - m) (by omega)).2;rw [decide_eq_true this,decide_eq_true hum]
      rw [hfc,qL,map_map];apply List.ext_getElem
      · simp [q0]
      · intro j hj1 hj2;rw [length_map,length_range] at hj1;rw [getElem_map,getElem_range];dsimp only [Function.comp_apply,f];rw [if_neg (by omega),Nat.add_sub_cancel,_a (by omega)]
    have qr:std tail=u_tail:=by
      have qY:tail.Nodup:=by
        rw [htail_def];exact List.Nodup.map_on (fun u hu v hv hEq=>by
          have hu':=qf.2.2 u hu;have hv':=qf.2.2 v hv;by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
          · have:=(qi u v hu' hv').mpr hlt;omega
          · have:=(qi v u hv' hu').mpr hgt;omega) qf.2.1
      have qaq:∀ u ∈ u_tail,_H tail (f u)=u:=fun u hu=>by
        rw [_m qY];have hset:tail.toFinset.filter (· < f u)=(Finset.range u).image f:=by
          ext w;simp only [Finset.mem_filter,mem_toFinset,mem_image,Finset.mem_range];constructor
          · rintro ⟨hw,hwlt⟩;rw [htail_def] at hw;rcases mem_map.mp hw with ⟨v,hv,rfl⟩;exact ⟨v,(qi v u (qf.2.2 v hv) (qf.2.2 u hu)).mp hwlt,rfl⟩
          · rintro ⟨v,hvu,rfl⟩;have hvlt:v < h:=lt_trans hvu (qf.2.2 u hu);have qam:v ∈ u_tail:=qT.mem_iff.mpr (List.mem_range.mpr hvlt);exact ⟨by rw [htail_def];exact mem_map.mpr ⟨v,qam,rfl⟩,(qi v u hvlt (qf.2.2 u hu)).mpr hvu⟩
        rw [hset,card_image_of_injOn,card_range];intro v₁ hv₁ v₂ hv₂ hEq;have hv1':=lt_trans (Finset.mem_range.mp hv₁) (qf.2.2 u hu);have hv2':=lt_trans (Finset.mem_range.mp hv₂) (qf.2.2 u hu);by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
        · have:=(qi v₁ v₂ hv1' hv2').mpr hlt;omega
        · have:=(qi v₂ v₁ hv2' hv1').mpr hgt;omega
      dsimp only [std];rw [htail_def,map_map]
      conv_rhs=>rw [← map_id' u_tail]
      exact map_congr_left fun u hu=>by dsimp only [Function.comp_apply];rw [← htail_def];exact qaq u hu
    have qai:h :: _an (std tail)=t:=by
      rw [qr,hu_tail_def,_bk qj];have h1:=_e (l:=t) (k:=0) (by omega);rw [take_zero,nil_append,singleton_append,ht0'] at h1;exact h1.symm
    have q5:(p.drop 2).take (l - 1)=P':=by
      rw [hp_def];simp only [append_assoc,cons_append,nil_append,
        drop_succ_cons,drop_zero]
      rw [take_append_of_le_length (by omega),take_of_length_le (by omega)]
    have qaf:p[l+1]! =l+k+b+2:=by
      rw [((qa (l+1) (by omega)).2.2.1 (by omega) (by omega)).1,Nat.add_sub_cancel,qo]
    have qal:p.drop (l+3+k)=Y:=by
      rw [hp_def];have hL5:([1,a₂]++P'++[l+k+b+2]++L++tail++[0]).length=l+3+k:=by
        simp only [length_append,length_cons,length_nil,qp,qw,qg];omega
      rw [drop_append,drop_eq_nil_of_le (by rw [hL5]),nil_append,hL5,Nat.sub_self,drop_zero]
    dsimp only [_aI]
    rw [hp1,htw.1,htw.2,if_neg qB,qU,qg,q0,qr,
      show h :: _an u_tail=t by rw [← qr];exact qai,
      q5,qaf,qal,← qV]
    have qak:qs.map (fun x=>if 2 ≤ x then x - (m+1) else x)=q:=by
      rw [hqs_def,map_map]
      conv_rhs=>rw [← map_id' q]
      exact map_congr_left fun x _=>by dsimp only [Function.comp_apply];split_ifs <;> omega
    rw [qak]
  exact ⟨qX,q8⟩
theorem _dq {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b) :
    (_Y l b k).card =
      ∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        (_aq 0 c h).card*(_Y (l - 1) (b+c) (k - h)).card:=by
  have hrhs :
      ∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        (_aq 0 c h).card*(_Y (l - 1) (b+c) (k - h)).card =
      (_cg l b k).card:=by
    dsimp only [_cg]
    have qa:Set.PairwiseDisjoint (↑(Finset.range (k+1)):Set ℕ) (fun c =>
        (Finset.range (k+1)).biUnion fun h =>
          (_aq 0 c h ×ˢ _Y (l - 1) (b+c) (k - h)).image fun x=>(c,h,x.1,x.2)):=by
      intro c₁ _ c₂ _ hne;change Disjoint _ _;rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_biUnion.mp hx₁ with ⟨_,_,hx₁'⟩;rcases mem_image.mp hx₁' with ⟨_,_,rfl⟩;rcases mem_biUnion.mp hx₂ with ⟨_,_,hx₂'⟩;rcases mem_image.mp hx₂' with ⟨_,_,hEq⟩;exact hne (congrArg Prod.fst hEq).symm
    rw [card_biUnion qa];refine sum_congr rfl fun c _=>?_
    have qb:Set.PairwiseDisjoint (↑(Finset.range (k+1)):Set ℕ) (fun h =>
        (_aq 0 c h ×ˢ _Y (l - 1) (b+c) (k - h)).image fun x=>(c,h,x.1,x.2)):=by
      intro h₁ _ h₂ _ hne;change Disjoint _ _;rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_image.mp hx₁ with ⟨_,_,rfl⟩;rcases mem_image.mp hx₂ with ⟨_,_,hEq⟩;exact hne (congrArg (fun z=>z.2.1) hEq).symm
    rw [card_biUnion qb];refine sum_congr rfl fun h _=>?_
    rw [card_image_of_injOn (fun p₁ _ p₂ _ hEq =>
      Prod.ext (congrArg (fun z=>z.2.2.1) hEq) (congrArg (fun z=>z.2.2.2) hEq)),Finset.card_product]
  rw [hrhs];refine Finset.card_bij (fun p _=>_aI l k p) ?_ ?_ ?_
  · intro p hp;exact (_bE hl hb hp).1
  · intro p₁ hp₁ p₂ hp₂ heq;rw [← (_bE hl hb hp₁).2,← (_bE hl hb hp₂).2,heq]
  · intro x hx;rcases mem_biUnion.mp hx with ⟨c,hcRng,hx1⟩;rcases mem_biUnion.mp hx1 with ⟨h,hhRng,hx2⟩;rcases mem_image.mp hx2 with ⟨⟨t,q⟩,hprod,rfl⟩;rcases mem_product.mp hprod with ⟨ht,hq⟩;have hhk:h ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hhRng);rcases Nat.eq_zero_or_pos h with rfl | hh1
    · rcases (_au.mp ht).2.2.2.2.2 with ⟨_,rfl⟩ | ⟨hch,_,_⟩
      · simp only [add_zero,Nat.sub_zero] at hq;exact ⟨_aH l k (0,0,t,q),(_bp hl hb ht hq).1,(_bp hl hb ht hq).2⟩
      · omega
    · exact ⟨_aH l k (c,h,t,q),(_by hl hb hh1 hhk ht hq).1,
        (_by hl hb hh1 hhk ht hq).2⟩
def _bx (l b k:ℕ):Finset (ℕ × ℕ × ℕ × List ℕ × List ℕ) :=
  (Finset.range l).biUnion fun s =>
    (Finset.range (k+1)).biUnion fun c =>
      (Finset.range (k+1)).biUnion fun h =>
        (_aq s c h ×ˢ _Y (l - 1 - s+c) b (k - h)).image fun x=>(s,c,h,x.1,x.2)
def _aQ (l b k:ℕ) (p:List ℕ):ℕ × ℕ × ℕ × List ℕ × List ℕ :=
  let P:=p.take l
  let B₁:=(p.drop (l+1)).take k
  let Y:=p.drop (l+2+k)
  let yb:=p[l+k+b+1]!
  let P_low:=P.filter (fun x=>decide (x < yb))
  let P_high:=P.filter (fun x=>decide (yb < x))
  let R:=(B₁.reverse.takeWhile (fun x=>decide (x ≤ yb))).reverse
  let H_raw:=(B₁.reverse.dropWhile (fun x=>decide (x ≤ yb))).reverse
  let W_low:=H_raw.filter (fun x=>decide (x < yb))
  let t:=std (P_high++[p[l]!]++H_raw)
  let q:=P_low++W_low++[yb+1]++R++[0]++Y
  (P_high.length,W_low.length,H_raw.length,t,q)
def _bi (l b k:ℕ) (x:ℕ × ℕ × ℕ × List ℕ × List ℕ):List ℕ :=
  let s:=x.1
  let c:=x.2.1
  let h:=x.2.2.1
  let t:=x.2.2.2.1
  let q:=x.2.2.2.2
  let lp:=l - s
  let P_low:=q.take lp
  let W_low:=(q.drop lp).take c
  let R:=(q.drop (lp+c+1)).take (k - h)
  let Y:=q.drop (lp+c+2+(k - h))
  let yb:=lp+c+(k - h)+b
  let map_t:=fun v=>if v < c then W_low[v]! else v - c+yb+1
  P_low++(t.take s).map map_t++[map_t t[s]!]++(t.drop (s+1)).map map_t++R++[0]++Y
set_option maxHeartbeats 2400000 in
private lemma _bl {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b)
    {p:List ℕ} (hp:p ∈ _aa l b k) :
    _aQ l b k p ∈ _bx l b k∧_bi l b k (_aQ l b k p)=p:=by
  rcases _y.mp hp with ⟨hpperm,hpD,_,hp0,hpmax,hpinc,hpzero,hpdrop_inc⟩;clear hp;have hpr:=(_c p).mp hpperm;have hlen:p.length=l+k+b+2:=by omega
  set P:=p.take l;set B₁:=(p.drop (l+1)).take k;set Y:=p.drop (l+2+k);set yb:=p[l+k+b+1]!;have qC:P.length=l:=by rw [length_take,hlen];omega
  have hB₁_len:B₁.length=k:=by rw [length_take,length_drop,hlen];omega
  have qD:Y.length=b:=by rw [length_drop,hlen];omega
  have qi:p=P++[l+k+b+1]++B₁++[0]++Y:=by
    have h1:=_e (l:=p) (k:=l+1+k) (by omega);rw [hpzero,show l+1+k+1=l+2+k by omega] at h1;have h2:=_e (l:=p.take (l+1+k)) (k:=l) (by rw [length_take,hlen];omega)
    rw [List.take_take,Nat.min_eq_left (by omega),
      _h (by omega) (by omega),hpmax,List.drop_take,
      show l+1+k - (l+1)=k by omega] at h2
    conv_lhs=>rw [h1,h2]
  have qH:yb ∈ Y:=by
    dsimp only [yb,Y];have:p[l+k+b+1]! =(p.drop (l+2+k))[b - 1]!:=by
      rw [_g (by omega),show l+2+k+(b - 1)=l+k+b+1 by omega]
    rw [this,_a (by rw [length_drop,hlen];omega)];exact getElem_mem _
  have qm:∀ x ∈ P++[l+k+b+1]++B₁++[0],x≠yb:=fun x hx heq =>
    (nodup_append.mp (qi ▸ hpr.2.1)).2.2 x hx yb qH heq
  have hyb_ge2:2 ≤ yb∧yb < l+k+b+1:=by
    have hlt:=hpr.2.2 yb (by rw [qi];exact List.mem_append_right _ qH);have qaE:1 ∈ P:=by
      rw [← hp0];dsimp only [P];rw [← _h (k:=l) (by omega) (by omega),_a (by rw [length_take,hlen];omega)];exact getElem_mem _
    have hne1:yb≠1:=(qm 1 (by simp [qaE])).symm;have hne0:yb≠0:=(qm 0 (by simp)).symm;have hnemax:yb≠l+k+b+1:=(qm (l+k+b+1) (by simp)).symm;omega
  have qK:∀ y ∈ Y,y ≤ yb:=fun y hy=>by
    rcases getElem_of_mem hy with ⟨u,hu,rfl⟩;have hu':u < b:=by omega
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hu') with hlt | heq
    · have hinc:=hpdrop_inc.getElem_bang_lt (i:=u) (j:=b - 1) hlt (by rw [length_drop,hlen];omega)
      rw [_g (by omega),_g (by omega),
        show l+2+k+(b - 1)=l+k+b+1 by omega] at hinc
      rw [← _a hu,show Y[u]! =p[l+2+k+u]! by exact _g (by omega)];exact le_of_lt hinc
    · rw [← _a hu,show Y[u]! =p[l+2+k+u]! by exact _g (by omega),
        heq,show l+2+k+(b - 1)=l+k+b+1 by omega]
  set P_low:=P.filter (fun x=>decide (x < yb));set P_high:=P.filter (fun x=>decide (yb < x));set s:=P_high.length;have qV:∀ x ∈ P,x≠yb:=fun x hx=>qm x (by simp [hx]);have qg:P=P_low++P_high:=by
    have qaF:∀ i j,i < j→j < P.length→P[j]! < yb→P[i]! < yb:=fun i j hij hj hlt =>
      lt_trans (hpinc.getElem_bang_lt hij hj) hlt
    have htw:P_low=P.takeWhile (fun x=>decide (x < yb)):=by
      have hgen:∀ L:List ℕ,_ar L →
          L.filter (fun x=>decide (x < yb))=L.takeWhile (fun x=>decide (x < yb)) ∧
          L.filter (fun x=>decide (yb ≤ x))=L.dropWhile (fun x=>decide (x < yb)):=by
        intro L;induction L with
        | nil=>intro _;simp
        | cons a t ih =>
          intro hinc;have qE:=List.pairwise_cons.mp hinc;rcases ih qE.2 with ⟨ih1,ih2⟩;by_cases ha:a < yb
          · simp [List.filter_cons,List.takeWhile,List.dropWhile,ha,show ¬ (yb ≤ a) by omega,ih1,ih2]
          · have hall:∀ x ∈ t,yb ≤ x:=fun x hx=>by have:=qE.1 x hx;omega
            have qaH:t.filter (fun x=>decide (x < yb))=[] :=
              filter_eq_nil_iff.mpr fun x hx=>by have:=hall x hx;simp;omega
            have qM:t.filter (fun x=>decide (yb ≤ x))=t :=
              filter_eq_self.mpr fun x hx=>decide_eq_true (hall x hx)
            simp [List.filter_cons,List.takeWhile,List.dropWhile,ha,show yb ≤ a by omega,qaH,qM]
      exact (hgen P hpinc).1
    have hdw:P_high=P.dropWhile (fun x=>decide (x < yb)):=by
      have hgen:∀ L:List ℕ,_ar L →
          L.filter (fun x=>decide (yb ≤ x))=L.dropWhile (fun x=>decide (x < yb)):=by
        intro L;induction L with
        | nil=>intro _;simp
        | cons a t ih =>
          intro hinc;have qE:=List.pairwise_cons.mp hinc;by_cases ha:a < yb
          · simp [List.filter_cons,List.dropWhile,ha,show ¬ (yb ≤ a) by omega,ih qE.2]
          · have hall:∀ x ∈ t,yb ≤ x:=fun x hx=>by have:=qE.1 x hx;omega
            have qM:t.filter (fun x=>decide (yb ≤ x))=t :=
              filter_eq_self.mpr fun x hx=>decide_eq_true (hall x hx)
            simp [List.filter_cons,List.dropWhile,ha,show yb ≤ a by omega,qM]
      have hfc:P_high=P.filter (fun x=>decide (yb ≤ x)):=by
        refine filter_congr fun x hx=>?_;have hne:=qV x hx;by_cases hlt:yb < x <;> simp [hlt] <;> omega
      rw [hfc];exact hgen P hpinc
    rw [htw,hdw,List.takeWhile_append_dropWhile]
  have qU:1 ∈ P_low:=by
    rw [List.mem_filter];refine ⟨?_,decide_eq_true (by omega)⟩;rw [← hp0];dsimp only [P];rw [← _h (k:=l) (by omega) (by omega),_a (by rw [length_take,hlen];omega)];exact getElem_mem _
  have qaw:1 ≤ P_low.length:=List.length_pos_of_mem qU;have q3:s < l:=by
    have:=congrArg List.length qg;rw [qC,length_append] at this;omega
  have qa:P_low.length=l - s:=by
    have:=congrArg List.length qg;rw [qC,length_append] at this;omega
  set R:=(B₁.reverse.takeWhile (fun x=>decide (x ≤ yb))).reverse;set H_raw:=(B₁.reverse.dropWhile (fun x=>decide (x ≤ yb))).reverse;set W_low:=H_raw.filter (fun x=>decide (x < yb));set c:=W_low.length;set h:=H_raw.length;have hB₁_split:B₁=H_raw++R:=by
    have hrev:=List.takeWhile_append_dropWhile (p:=fun x=>decide (x ≤ yb)) (l:=B₁.reverse);have qap:=congrArg List.reverse hrev;rw [List.reverse_append,reverse_reverse] at qap;exact qap.symm
  have hhk:h ≤ k:=by
    have:=congrArg List.length hB₁_split;rw [hB₁_len,length_append] at this;omega
  have qh:R.length=k - h:=by
    have:=congrArg List.length hB₁_split;rw [hB₁_len,length_append] at this;omega
  have hB₁_ne_yb:∀ x ∈ B₁,x≠yb:=fun x hx=>qm x (by simp [hx]);have qF:∀ x ∈ R,x < yb:=fun x hx=>by
    have hx':x ∈ B₁.reverse.takeWhile (fun v=>decide (v ≤ yb)):=mem_reverse.mp hx;have hle:x ≤ yb:=of_decide_eq_true (_aT (q:=fun v=>decide (v ≤ yb)) hx');have hne:x≠yb:=hB₁_ne_yb x (by rw [hB₁_split];exact List.mem_append_right _ hx);omega
  have qk:h≠0→yb < H_raw[h - 1]!:=fun hne=>by
    have qu:(B₁.reverse.dropWhile (fun x=>decide (x ≤ yb))).length=h:=by
      dsimp only [h,H_raw];rw [length_reverse]
    have qad:B₁.reverse.dropWhile (fun x=>decide (x ≤ yb))≠[]:=fun hnil=>by
      have:h=0:=by rw [← qu,hnil];rfl
      exact hne this
    have hdw:=_aJ (q:=fun x=>decide (x ≤ yb)) (l:=B₁.reverse) qad;have hgt:yb < (B₁.reverse.dropWhile (fun x=>decide (x ≤ yb)))[0]!:=by
      have:=of_decide_eq_false hdw;omega
    have heq:H_raw[h - 1]! =(B₁.reverse.dropWhile (fun x=>decide (x ≤ yb)))[0]!:=by
      dsimp only [H_raw]
      rw [_a (by rw [length_reverse,qu];omega),getElem_reverse,
        _a (by rw [qu];omega)]
      congr 1;rw [qu];omega
    rw [heq];exact hgt
  have hp_H:∀ u,u < h→p[l+1+u]! =H_raw[u]!:=fun u hu=>by
    rw [qi,hB₁_split];have qc:(P++[l+k+b+1]).length=l+1:=by simp [qC]
    rw [_b (by simp only [length_append,qc,length_singleton,qh];omega),
      _b (by simp only [length_append,qc,qh];omega),
      _d (by rw [qc];omega) (by simp only [length_append,qc,qh];omega),
      qc,Nat.add_sub_cancel_left,_b hu]
  have hp_P:∀ u,u < l→p[u]! =P[u]!:=fun u hu=>(_h hu (by omega)).symm;have q2:H_raw.Sublist p:=by
    rw [qi,hB₁_split]
    exact (((List.sublist_append_left H_raw R).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have q0:H_raw.Nodup:=hpr.2.1.sublist q2;have qN:_ar W_low:=by
    rw [_j];intro i j hij hj;by_contra hge;have hndW:W_low.Nodup:=q0.filter _;have hne:W_low[i]!≠W_low[j]!:=by
      rw [_a (by omega),_a hj];intro heq;have hv:=congrArg Fin.val ((nodup_iff_injective_getElem.mp hndW) (a₁:=⟨i,by omega⟩) (a₂:=⟨j,hj⟩) heq);dsimp only at hv;omega
    obtain ⟨g,hmono,hglen⟩:=_P (List.filter_sublist (l:=H_raw) (p:=fun x=>decide (x < yb)));have hgi:=hglen i (by change i < W_low.length;omega);have hgj:=hglen j hj;have qJ:h≠0:=by omega
    have qR:=qk qJ;have hgj_lt:g j < h - 1:=by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hgj.1) with hlt | heq
      · exact hlt
      · exfalso;have hmem:W_low[j]! ∈ W_low:=by rw [_a hj];exact getElem_mem _
        have hwlt:=of_decide_eq_true (List.mem_filter.mp hmem).2;have qx:H_raw[g j]! =W_low[j]!:=hgj.2;rw [← qx,heq] at hwlt;change H_raw[h - 1]! < yb at hwlt;omega
    have qav:W_low[i]! < yb:=by
      have hmem:W_low[i]! ∈ W_low:=by rw [_a (by omega)];exact getElem_mem _
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have qaB:H_raw[g i]! =W_low[i]!:=hgi.2;have qx:H_raw[g j]! =W_low[j]!:=hgj.2;apply hpD.1 (l+1+g i) (l+1+g j) (l+1+(h - 1)) (l+k+b+1)
      (by have:=hmono i j hij hj;omega) (by omega) (by omega) (by omega)
    rw [hp_H (g i) hgi.1,hp_H (g j) hgj.1,hp_H (h - 1) (by omega),qaB,qx];exact ⟨by omega,qav,qR⟩
  have qG:∀ x ∈ P_low,∀ w ∈ W_low,x < w:=fun x hx w hw=>by
    by_contra hge;have hnd:=hpr.2.1;rw [qi,qg,hB₁_split] at hnd;have hxP:x ∈ P:=(List.mem_filter.mp hx).1;have hxlt:x < yb:=of_decide_eq_true (List.mem_filter.mp hx).2;have hwH:w ∈ H_raw:=(List.mem_filter.mp hw).1;have hwlt:w < yb:=of_decide_eq_true (List.mem_filter.mp hw).2;rcases getElem_of_mem hxP with ⟨u,hu,rfl⟩;rcases getElem_of_mem hwH with ⟨v,hv,rfl⟩;have qJ:h≠0:=by omega
    have qR:=qk qJ;have hv_lt:v < h - 1:=by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hv) with hlt | heq
      · exact hlt
      · exfalso;rw [← _a hv,heq] at hwlt;change H_raw[h - 1]! < yb at hwlt;omega
    have hxw_ne:P[u]≠H_raw[v]:=by
      intro heq;have h1:P[u] ∈ P_low++P_high:=by rw [← qg];exact getElem_mem hu
      have h2:H_raw[v] ∈ H_raw++R:=List.mem_append_left _ (getElem_mem hv);have hnd1:=(nodup_append.mp (nodup_append.mp (nodup_append.mp hnd).1).1).2.2;exact hnd1 P[u] (List.mem_append_left _ h1) H_raw[v] h2 heq
    apply hpD.1 u (l+1+v) (l+1+(h - 1)) (l+k+b+1)
      (by omega) (by omega) (by omega) (by omega)
    rw [hp_P u (by omega),hp_H v hv,hp_H (h - 1) (by omega),_a hu,_a hv];exact ⟨by omega,hxlt,qR⟩
  set T_raw:=P_high++[l+k+b+1]++H_raw;set t:=std T_raw;have qq:T_raw.Sublist p:=by
    rw [qi,qg,hB₁_split];have h1:(P_high++[l+k+b+1]).Sublist ((P_low++P_high)++[l+k+b+1]) :=
      (List.sublist_append_right P_low P_high).append (List.Sublist.refl _)
    have h2:(T_raw).Sublist (((P_low++P_high)++[l+k+b+1])++(H_raw++R)) :=
      h1.append (List.sublist_append_left H_raw R)
    exact (h2.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have qz:T_raw.Nodup:=hpr.2.1.sublist qq;have qZ:T_raw.length=s+h+1:=by simp [T_raw,s,h];omega
  have qt:∀ v,yb < v→v < l+k+b+2→v ∈ T_raw:=fun v hvy hvlt=>by
    have qW:v ∈ p:=hpperm.mem_iff.mpr (List.mem_range.mpr hvlt);rw [qi,qg,hB₁_split] at qW;simp only [mem_append,mem_singleton] at qW;simp only [T_raw,mem_append,mem_singleton];rcases qW with ((((hPl | hPh) | rfl) | (hH | hR)) | rfl) | hY
    · have:=of_decide_eq_true (List.mem_filter.mp hPl).2;omega
    · exact Or.inl (Or.inl hPh)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hH
    · have:=qF v hR;omega
    · omega
    · have:=qK v hY;omega
  have hyb_val:yb=(l - s)+c+(k - h)+b:=by
    have qX:=_7 (fun x=>decide (x < yb)) T_raw;have h1:T_raw.filter (fun x=>decide (x < yb))=W_low:=by
      dsimp only [T_raw];rw [filter_append,filter_append];have ha:P_high.filter (fun x=>decide (x < yb))=[] :=
        filter_eq_nil_iff.mpr fun x hx=>by have:=of_decide_eq_true (List.mem_filter.mp hx).2;simp;omega
      have hb':([l+k+b+1]).filter (fun x=>decide (x < yb))=[]:=by simp;omega
      rw [ha,hb'];simp [W_low]
    have h2:(T_raw.filter (fun x=>!decide (x < yb))).toFinset =
        (Finset.range (l+k+b+1 - yb)).image (·+(yb+1)):=by
      ext v;simp only [mem_toFinset,List.mem_filter,Bool.not_eq_eq_eq_not,Bool.not_true,
        decide_eq_false_iff_not,not_lt,mem_image,Finset.mem_range]
      constructor
      · rintro ⟨hvT,hvge⟩;have hvlt:=hpr.2.2 v (qq.subset hvT);have hvne:v≠yb:=fun heq=>by
          simp only [T_raw,mem_append,mem_singleton] at hvT;rcases hvT with (hPh | hM) | hH
          · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
          · omega
          · exact hB₁_ne_yb v (by rw [hB₁_split];exact List.mem_append_left _ hH) heq
        exact ⟨v - (yb+1),by omega,by omega⟩
      · rintro ⟨z,hz,rfl⟩;exact ⟨qt _ (by omega) (by omega),by omega⟩
    have qaa:(T_raw.filter (fun x=>!decide (x < yb))).length=l+k+b+1 - yb:=by
      rw [← List.toFinset_card_of_nodup (qz.filter _),h2,
        Finset.card_image_of_injective _ (fun _ _ h=>by omega),card_range]
    have q7:=qX.length_eq;rw [qZ,length_append,h1,qaa] at q7;omega
  have qr:∀ j,j < c→_H T_raw W_low[j]! =j:=fun j hj=>by
    rw [_m qz];have hwj_lt:W_low[j]! < yb:=by
      have hmem:W_low[j]! ∈ W_low:=by rw [_a hj];exact getElem_mem _
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hset:T_raw.toFinset.filter (· < W_low[j]!)=(W_low.take j).toFinset:=by
      ext v;simp only [Finset.mem_filter,mem_toFinset];constructor
      · rintro ⟨hvT,hvlt⟩;have hvW:v ∈ W_low:=by
          simp only [T_raw,mem_append,mem_singleton] at hvT;rcases hvT with (hPh | rfl) | hH
          · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
          · omega
          · exact List.mem_filter.mpr ⟨hH,decide_eq_true (by omega)⟩
        rcases getElem_of_mem hvW with ⟨u,hu,rfl⟩;have huj:u < j:=by
          by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hju
          · rw [_a hj] at hvlt;omega
          · have:=qN.getElem_bang_lt hju hu;rw [_a hu] at this;omega
        have:W_low[u]=(W_low.take j)[u]'(by simp;omega):=by simp
        rw [this];exact getElem_mem _
      · intro hv;rcases getElem_of_mem hv with ⟨u,hu,rfl⟩;have hu':u < j:=by simp at hu;omega
        have hmem:(W_low.take j)[u] ∈ T_raw :=
          List.mem_append_right _ (List.mem_filter.mp (List.mem_of_mem_take (getElem_mem hu))).1
        have hlt:(W_low.take j)[u] < W_low[j]!:=by
          rw [getElem_take,← _a (by omega)];exact qN.getElem_bang_lt hu' hj
        exact ⟨hmem,hlt⟩
    rw [hset,List.toFinset_card_of_nodup ((q0.filter _).sublist (List.take_sublist j W_low))];simp;omega
  have ql:∀ v ∈ T_raw,yb < v→_H T_raw v=c+(v - (yb+1)):=fun v hvT hvy=>by
    rw [_m qz];have hvlt:=hpr.2.2 v (qq.subset hvT);have hset:T_raw.toFinset.filter (· < v) =
        W_low.toFinset ∪ (Finset.range (v - (yb+1))).image (·+(yb+1)):=by
      ext z;simp only [Finset.mem_filter,mem_toFinset,Finset.mem_union,mem_image,Finset.mem_range];constructor
      · rintro ⟨hzT,hzlt⟩;rcases lt_or_ge z yb with hzy | hzy
        · left;simp only [T_raw,mem_append,mem_singleton] at hzT;rcases hzT with (hPh | rfl) | hH
          · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
          · omega
          · exact List.mem_filter.mpr ⟨hH,decide_eq_true hzy⟩
        · right;have hzne:z≠yb:=fun heq=>by
            simp only [T_raw,mem_append,mem_singleton] at hzT;rcases hzT with (hPh | hM) | hH
            · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
            · omega
            · exact hB₁_ne_yb z (by rw [hB₁_split];exact List.mem_append_left _ hH) heq
          exact ⟨z - (yb+1),by omega,by omega⟩
      · rintro (hzW | ⟨w,hw,rfl⟩)
        · have hzlt:=of_decide_eq_true (List.mem_filter.mp hzW).2;exact ⟨List.mem_append_right _ (List.mem_filter.mp hzW).1,by omega⟩
        · exact ⟨qt _ (by omega) (by omega),by omega⟩
    rw [hset,Finset.card_union_of_disjoint]
    · rw [List.toFinset_card_of_nodup (q0.filter _),
        Finset.card_image_of_injective _ (fun _ _ h=>by omega),card_range]
    · rw [Finset.disjoint_left];intro z hz1 hz2;have h1:=of_decide_eq_true (List.mem_filter.mp (mem_toFinset.mp hz1)).2;rcases mem_image.mp hz2 with ⟨w,_,rfl⟩;omega
  have qaq:t ∈ _aq s c h:=by
    rw [_au];have q4:t.Perm (List.range (s+h+1)):=by simpa [qZ] using _aK qz
    have ht_D:InD t:=(_a2 qz).mpr (hpD.sublist qq);have qaC:t[s]! =s+h:=by
      dsimp only [t,std]
      rw [_z (by omega),show T_raw[s]! =l+k+b+1 by exact _R,
        ql (l+k+b+1) (by simp [T_raw]) (by omega)]
      omega
    have qQ:t.take s=P_high.map (_H T_raw):=by
      dsimp only [t,std,T_raw]
      rw [← List.map_take,append_assoc,take_append_of_le_length (le_refl _),
        take_of_length_le (le_refl _)]
    have qaA:_ar (t.take s):=by
      rw [qQ,_j];intro i j hij hj;rw [length_map] at hj;rw [_z (by omega),_z hj];have qau:P_high[i]! ∈ T_raw:=List.mem_append_left _ (List.mem_append_left _ (by rw [_a (by omega)];exact getElem_mem _));have qax:P_high[j]! ∈ T_raw:=List.mem_append_left _ (List.mem_append_left _ (by rw [_a hj];exact getElem_mem _));rw [_aG qz qau qax];have q9:_ar P_high:=hpinc.sublist List.filter_sublist;exact q9.getElem_bang_lt hij hj
    have qal:∀ x ∈ t.take s,c ≤ x:=fun x hx=>by
      rw [qQ] at hx;rcases mem_map.mp hx with ⟨v,hv,rfl⟩;have hvy:=of_decide_eq_true (List.mem_filter.mp hv).2;rw [ql v (List.mem_append_left _ (List.mem_append_left _ hv)) hvy];omega
    refine ⟨q4,ht_D,qaC,qaA,qal,?_⟩;rcases Nat.eq_zero_or_pos h with hh0 | hhpos
    · left;have hc0:c=0:=by
        have h1:W_low.length ≤ H_raw.length:=List.length_filter_le _ _;omega
      exact ⟨hh0,hc0⟩
    · right;have qY:=qk (by omega);have hch:c < h:=by
        have qX:=_7 (fun x=>decide (x < yb)) H_raw;have qaf:H_raw[h - 1]! ∈ H_raw.filter (fun x=>!decide (x < yb)) :=
          List.mem_filter.mpr ⟨by rw [_a (by omega)];exact getElem_mem _,
            by rw [Bool.not_eq_true',decide_eq_false_iff_not];omega⟩
        have hpos_gt:1 ≤ (H_raw.filter (fun x=>!decide (x < yb))).length:=List.length_pos_of_mem qaf;have:=qX.length_eq;rw [length_append] at this;change h=c+(H_raw.filter (fun x=>!decide (x < yb))).length at this;omega
      have qL:c ≤ t[s+h]!:=by
        dsimp only [t,std];rw [_z (by omega)];have qay:T_raw[s+h]! =H_raw[h - 1]!:=by
          dsimp only [T_raw];have qc:(P_high++[l+k+b+1]).length=s+1:=by simp [s]
          rw [_d (by rw [qc];omega) (by rw [length_append,qc];change s+h < s+1+h;omega),qc];congr 1;omega
        rw [qay,ql _ (List.mem_append_right _ (by rw [_a (by omega)];exact getElem_mem _)) qY];omega
      have q6:t.drop (s+1)=H_raw.map (_H T_raw):=by
        dsimp only [t,std,T_raw];rw [← List.map_drop,List.drop_append_of_le_length (by simp [s])];simp [s]
      have qaj:(t.drop (s+1)).filter (fun x=>decide (x < c))=List.range c:=by
        rw [q6,filter_map];have hfc:H_raw.filter ((fun x=>decide (x < c)) ∘ _H T_raw)=W_low:=by
          dsimp only [W_low];refine filter_congr fun x hx=>?_;dsimp only [Function.comp_apply];have hne:=hB₁_ne_yb x (by rw [hB₁_split];exact List.mem_append_left _ hx);rcases lt_or_gt_of_ne hne with hxy | hxy
          · have hxW:x ∈ W_low:=List.mem_filter.mpr ⟨hx,decide_eq_true hxy⟩;rcases getElem_of_mem hxW with ⟨j,hj,rfl⟩;rw [← _a hj] at hxy ⊢;rw [qr j hj,decide_eq_true hj,decide_eq_true hxy]
          · rw [ql x (List.mem_append_right _ hx) hxy,
              decide_eq_false (by omega:¬ (c+(x - (yb+1)) < c)),decide_eq_false (by omega:¬ (x < yb))]
        rw [hfc];apply List.ext_getElem
        · simp [c]
        · intro j hj1 hj2;rw [length_map] at hj1;rw [getElem_map,getElem_range,← _a hj1,qr j hj1]
      exact ⟨hch,qL,qaj⟩
  set q:=P_low++W_low++[yb+1]++R++[0]++Y;have q1:q.length=(l - 1 - s+c)+(k - h)+b+3:=by
    dsimp only [q];simp only [length_append,length_singleton,qa,qh,qD,c];omega
  have qp:(P_low++W_low++R++[0]++Y).Sublist p:=by
    rw [qi,qg,hB₁_split];have h1:P_low.Sublist ((P_low++P_high)++[l+k+b+1]) :=
      (List.sublist_append_left P_low P_high).trans (List.sublist_append_left _ _)
    have h2:(W_low++R).Sublist (H_raw++R):=List.filter_sublist.append (List.Sublist.refl R);have h3:(P_low++(W_low++R)++[0]++Y).Sublist
        (((P_low++P_high)++[l+k+b+1])++(H_raw++R)++[0]++Y) :=
      ((h1.append h2).append (List.Sublist.refl _)).append (List.Sublist.refl Y)
    simpa [append_assoc] using h3
  have qv:InD (P_low++W_low++R++[0]++Y):=hpD.sublist qp;have qn:∀ x ∈ P_low++W_low++R++[0]++Y,x ≤ yb:=fun x hx=>by
    simp only [mem_append,mem_singleton] at hx;rcases hx with (((hPl | hW) | hR) | rfl) | hY
    · exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hPl).2)
    · exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hW).2)
    · exact le_of_lt (qF x hR)
    · omega
    · exact qK x hY
  have qO:_ar (P_low++W_low):=by
    rw [_j];intro i j hij hj;rw [length_append,qa] at hj;rcases lt_or_ge i (l - s) with hi1 | hi1 <;> rcases lt_or_ge j (l - s) with hj1 | hj1
    · rw [_b (by omega),_b (by omega)];have q5:_ar P_low:=hpinc.sublist List.filter_sublist;exact q5.getElem_bang_lt hij (by omega)
    · rw [_b (by omega),_d (by omega) (by rw [length_append,qa];omega)];exact qG _ (by rw [_a (by omega)];exact getElem_mem _)
        _ (by rw [_a (by omega)];exact getElem_mem _)
    · omega
    · rw [_d (by omega) (by rw [length_append,qa];omega),
        _d (by omega) (by rw [length_append,qa];omega),qa]
      exact qN.getElem_bang_lt (by omega) (by omega)
  have qe:q[l - s+c]! =yb+1:=by
    dsimp only [q];have qc:(P_low++W_low).length=l - s+c:=by simp [qa,c]
    rw [_b (by simp only [length_append,length_singleton,qc,qh];omega),
      _b (by simp only [length_append,length_singleton,qc,qh];omega),
      _b (by simp only [length_append,length_singleton,qc];omega),
      _d (by rw [qc]) (by rw [length_append,length_singleton,qc];omega),
      qc,Nat.sub_self];rfl
  have qb:∀ u,u < q.length→u≠l - s+c →
      q[u]! =(P_low++W_low++R++[0]++Y)[if u < l - s+c then u else u - 1]!:=fun u hu hne=>by
    rw [q1] at hu;have qc:(P_low++W_low).length=l - s+c:=by simp [qa,c]
    have qP:(R++[0]++Y).length=k - h+1+b:=by simp [qh,qD];omega
    have qf:q=(P_low++W_low)++[yb+1]++(R++[0]++Y):=by simp [q,append_assoc]
    have qB:P_low++W_low++R++[0]++Y=(P_low++W_low)++(R++[0]++Y):=by simp [append_assoc]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt,qf,qB];rw [_b (by rw [length_append,qc,length_singleton];omega)];rw [_b (by rw [qc];exact hlt)];symm;exact _b (by rw [qc];exact hlt)
    · rw [if_neg (by omega:¬ (u < l - s+c)),qf,qB]
      rw [_d (by rw [length_append,length_singleton,qc];omega)
          (by rw [length_append,length_append,length_singleton,qc,qP];omega)]
      symm;rw [_d (by rw [qc];omega) (by rw [length_append,qc,qP];omega)];simp only [length_append,length_singleton];congr 1;omega
  have hq_D:InD q:=by
    have qA:(P_low++W_low++R++[0]++Y).length=yb+1:=by
      simp only [length_append,length_singleton,qa,qh,qD];omega
    have qd:∀ u,u < q.length→u≠l - s+c→q[u]! ≤ yb:=fun u hu hne=>by
      rw [qb u hu hne];have hmem:(P_low++W_low++R++[0]++Y)[if u < l - s+c then u else u - 1]! ∈ P_low++W_low++R++[0]++Y:=by
        rw [_a (by rw [qA];split_ifs <;> omega)];exact getElem_mem _
      exact qn _ hmem
    constructor
    · intro i j k' t_i hij hjk hkt ht ⟨h1,h2,h3⟩;have qam:i≠l - s+c:=fun heq=>by
        rw [heq,qe] at h2;have:=qd t_i ht (by omega);omega
      have qaD:j≠l - s+c:=fun heq=>by
        rw [heq,qe] at h1;have:=qd i (by omega) (by omega);omega
      have qao:t_i≠l - s+c:=fun heq=>by
        rw [heq,qe] at h3;have:=qd k' (by omega) (by omega);omega
      by_cases hk_max:k'=l - s+c
      ·
        have qc:(P_low++W_low).length=l - s+c:=by simp [qa,c]
        have qan:∀ u,u < l - s+c→q[u]! =(P_low++W_low)[u]!:=fun u hu=>by
          have qf:q=(P_low++W_low)++([yb+1]++R++[0]++Y):=by simp [q,append_assoc]
          rw [qf,_b (by omega)]
        rw [qan i (by omega),qan j (by omega)] at h1;have:=qO.getElem_bang_lt hij (by omega);omega
      · rw [qb i (by omega) qam,qb j (by omega) qaD] at h1;rw [qb i (by omega) qam,qb t_i ht qao] at h2;rw [qb t_i ht qao,qb k' (by omega) hk_max] at h3;exact qv.1 (if i < l - s+c then i else i - 1) (if j < l - s+c then j else j - 1)
          (if k' < l - s+c then k' else k' - 1) (if t_i < l - s+c then t_i else t_i - 1)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by rw [qA];split_ifs <;> omega) ⟨h1,h2,h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;have hne1:i₁≠l - s+c:=fun heq=>by rw [heq,qe] at h2;have:=qd i₅ (by omega) (by omega);omega
      have hne2:i₂≠l - s+c:=fun heq=>by rw [heq,qe] at h4;have:=qd i₆ hi₆ (by omega);omega
      have hne4:i₄≠l - s+c:=fun heq=>by rw [heq,qe] at h1;have:=qd i₁ (by omega) (by omega);omega
      have hne5:i₅≠l - s+c:=fun heq=>by rw [heq,qe] at h3;have:=qd i₂ (by omega) (by omega);omega
      have hne6:i₆≠l - s+c:=fun heq=>by rw [heq,qe] at h5;have:=qd i₃ (by omega) (by omega);omega
      by_cases h3max:i₃=l - s+c
      ·
        obtain ⟨gW,hgW_mono,hgW_len⟩:=_P (List.filter_sublist (l:=H_raw) (p:=fun x=>decide (x < yb)));have qat:∀ j,j < c→gW j < h - 1:=fun j hj=>by
          have hgj:=hgW_len j hj;have qJ:h≠0:=by omega
          have qR:=qk qJ;rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hgj.1) with hlt | heq
          · exact hlt
          · exfalso;have hmem:W_low[j]! ∈ W_low:=by rw [_a hj];exact getElem_mem _
            have hwlt:=of_decide_eq_true (List.mem_filter.mp hmem).2;have qx:H_raw[gW j]! =W_low[j]!:=hgj.2;rw [← qx,heq] at hwlt;change H_raw[h - 1]! < yb at hwlt;omega
        let midIdx:=if h=0 then l else l+1+(h - 1);have hmid_gt:yb < p[midIdx]!:=by
          dsimp only [midIdx];split_ifs with hh0
          · rw [hpmax];omega
          · rw [hp_H (h - 1) (by omega)];exact qk hh0
        let posP:ℕ→ℕ:=fun u =>
          if u < l - s then u
          else if u < l - s+c then l+1+gW (u - (l - s))
          else l+1+h+(u - (l - s+c+1))
        have qj:∀ u,u < q.length→u≠l - s+c →
            posP u < p.length∧p[posP u]! =q[u]! ∧
            (u < l - s+c→posP u < midIdx)∧(l - s+c < u→midIdx < posP u):=by
          intro u hu hne;dsimp only [posP,midIdx];by_cases hu1:u < l - s
          · rw [if_pos hu1];have hq_u:q[u]! =P_low[u]!:=by
              have qf:q=P_low++(W_low++[yb+1]++R++[0]++Y):=by simp [q,append_assoc]
              rw [qf,_b (by omega)]
            have hp_u:p[u]! =P_low[u]!:=by
              rw [hp_P u (by omega),qg,_b (by omega)]
            refine ⟨by omega,by rw [hp_u,hq_u],fun _=>by split_ifs <;> omega,fun _=>by omega⟩
          · rw [if_neg hu1];by_cases hu2:u < l - s+c
            · rw [if_pos hu2];have hgj:=hgW_len (u - (l - s)) (by change _ < c;omega);have hgj2:H_raw[gW (u - (l - s))]! =W_low[u - (l - s)]!:=hgj.2;have hglt:=qat (u - (l - s)) (by omega);have hq_u:q[u]! =W_low[u - (l - s)]!:=by
                have qf:q=(P_low++W_low)++([yb+1]++R++[0]++Y):=by simp [q,append_assoc]
                rw [qf,_b (by simp [qa];omega),
                  _d (by omega) (by simp [qa];omega),qa]
              refine ⟨by omega,by rw [hp_H _ hgj.1,hgj2,hq_u],
                fun _=>by split_ifs <;> omega,fun _=>by omega⟩
            · rw [if_neg hu2];have hu3:l - s+c < u:=by omega
              have qI:(R++[0]++Y).length=k - h+1+b:=by simp [qh,qD];omega
              have hq_u:q[u]! =(R++[0]++Y)[u - (l - s+c+1)]!:=by
                have qf:q=(P_low++W_low++[yb+1])++(R++[0]++Y):=by simp [q,append_assoc]
                have qy:(P_low++W_low++[yb+1]).length=l - s+c+1:=by simp [qa,c];omega
                rw [qf,_d (by rw [qy];omega) (by rw [length_append,qy,qI];omega),qy]
              have hp_u:p[l+1+h+(u - (l - s+c+1))]! =(R++[0]++Y)[u - (l - s+c+1)]!:=by
                have qaG:p=(P++[l+k+b+1]++H_raw)++(R++[0]++Y):=by
                  rw [qi,hB₁_split];simp [append_assoc]
                have qy:(P++[l+k+b+1]++H_raw).length=l+1+h:=by simp [qC,h];omega
                rw [qaG,_d (by rw [qy];omega) (by rw [length_append,qy,qI];omega),
                  qy,Nat.add_sub_cancel_left]
              refine ⟨by omega,by rw [hp_u,hq_u],fun _=>by omega,fun _=>by split_ifs <;> omega⟩
        have qo:∀ u v,u < v→v < q.length→u≠l - s+c→v≠l - s+c→posP u < posP v:=by
          intro u v huv hv hune hvne;rw [q1] at hv;dsimp only [posP];by_cases hu1:u < l - s
          · rw [if_pos hu1];by_cases hv1:v < l - s
            · rw [if_pos hv1];exact huv
            · rw [if_neg hv1];split_ifs <;> omega
          · rw [if_neg hu1,if_neg (by omega:¬ (v < l - s))];by_cases hu2:u < l - s+c
            · rw [if_pos hu2];by_cases hv2:v < l - s+c
              · rw [if_pos hv2];have:=hgW_mono (u - (l - s)) (v - (l - s)) (by omega) (by change _ < c;omega);omega
              · rw [if_neg hv2];have:=(hgW_len (u - (l - s)) (by change _ < c;omega)).1;omega
            · rw [if_neg hu2,if_neg (by omega:¬ (v < l - s+c))];omega
        have hp1:=qj i₁ (by omega) hne1;have hp2:=qj i₂ (by omega) hne2;have hp4:=qj i₄ (by omega) hne4;have hp5:=qj i₅ (by omega) hne5;have hp6:=qj i₆ hi₆ hne6;have h6le:=qd i₆ hi₆ hne6;exact hpD.2 (posP i₁) (posP i₂) midIdx (posP i₄) (posP i₅) (posP i₆)
          (qo i₁ i₂ h12 (by omega) hne1 hne2) (hp2.2.2.1 (by omega)) (hp4.2.2.2 (by omega))
          (qo i₄ i₅ h45 (by omega) hne4 hne5) (qo i₅ i₆ h56 hi₆ hne5 hne6) hp6.1
          ⟨by rw [hp4.2.1,hp1.2.1];exact h1,by rw [hp1.2.1,hp5.2.1];exact h2,
           by rw [hp5.2.1,hp2.2.1];exact h3,by rw [hp2.2.1,hp6.2.1];exact h4,
           by rw [hp6.2.1];omega⟩
      · rw [qb i₄ (by omega) hne4,qb i₁ (by omega) hne1] at h1;rw [qb i₁ (by omega) hne1,qb i₅ (by omega) hne5] at h2;rw [qb i₅ (by omega) hne5,qb i₂ (by omega) hne2] at h3;rw [qb i₂ (by omega) hne2,qb i₆ hi₆ hne6] at h4;rw [qb i₆ hi₆ hne6,qb i₃ (by omega) h3max] at h5;exact qv.2 (if i₁ < l - s+c then i₁ else i₁ - 1) (if i₂ < l - s+c then i₂ else i₂ - 1)
          (if i₃ < l - s+c then i₃ else i₃ - 1) (if i₄ < l - s+c then i₄ else i₄ - 1)
          (if i₅ < l - s+c then i₅ else i₅ - 1) (if i₆ < l - s+c then i₆ else i₆ - 1)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
          (by split_ifs <;> omega) (by split_ifs <;> omega) (by rw [qA];split_ifs <;> omega)
          ⟨h1,h2,h3,h4,h5⟩
  have qar:q ∈ _Y (l - 1 - s+c) b (k - h):=by
    rw [_W,_y];have q8:q.Perm (List.range (l - 1 - s+c+1+(k - h)+b+2)):=by
      rw [_c];have qas:(P_low++W_low++R++[0]++Y).Nodup:=hpr.2.1.sublist qp;have qw:q.Perm ((yb+1) :: (P_low++W_low++R++[0]++Y)):=by
        have qf:q=(P_low++W_low)++([yb+1]++(R++[0]++Y)):=by simp [q,append_assoc]
        have qB:P_low++W_low++R++[0]++Y=(P_low++W_low)++(R++[0]++Y):=by simp [append_assoc]
        rw [qf,qB];exact List.perm_middle
      refine ⟨by omega,qw.nodup_iff.mpr (nodup_cons.mpr ⟨fun hmem=>by have:=qn _ hmem;omega,qas⟩),?_⟩;intro x hx;rcases mem_cons.mp (qw.mem_iff.mp hx) with rfl | hxm
      · omega
      · have:=qn x hxm;omega
    have hq_0:q[0]! =1:=by
      have qf:q=P_low++(W_low++[yb+1]++R++[0]++Y):=by simp [q,append_assoc]
      rw [qf,_b (by omega)];have h1:P_low[0]! =P[0]!:=by
        rw [← _b (l₂:=P_high) (by omega),← qg]
      rw [h1,← hp_P 0 (by omega),hp0]
    have qac:q.take (l - 1 - s+c+1)=P_low++W_low:=by
      have qf:q=(P_low++W_low)++([yb+1]++R++[0]++Y):=by simp [q,append_assoc]
      have qc:(P_low++W_low).length=l - 1 - s+c+1:=by simp [qa,c];omega
      rw [qf,take_append_of_le_length (by omega),take_of_length_le (by omega)]
    have qae:q[l - 1 - s+c+1+1+(k - h)]! =0:=by
      dsimp only [q];have qc:(P_low++W_low++[yb+1]++R).length=l - 1 - s+c+1+1+(k - h):=by
        simp only [length_append,length_singleton,qa,qh,c];omega
      rw [_b (by rw [length_append,length_singleton,qc];omega),
        _d (by rw [qc]) (by rw [length_append,length_singleton,qc];omega),
        qc,Nat.sub_self];rfl
    have qT:q.drop (l - 1 - s+c+1+2+(k - h))=Y:=by
      dsimp only [q];have qc:(P_low++W_low++[yb+1]++R++[0]).length=l - 1 - s+c+1+2+(k - h):=by
        simp only [length_append,length_singleton,qa,qh];omega
      rw [drop_append,drop_eq_nil_of_le (by rw [qc]),nil_append,qc,Nat.sub_self,drop_zero]
    have qak:q[l - 1 - s+c+(k - h)+b+2]! =l - 1 - s+c+(k - h)+b+1:=by
      have h1:q[l - 1 - s+c+(k - h)+b+2]! =(q.drop (l - 1 - s+c+1+2+(k - h)))[b - 1]!:=by
        rw [_g (by omega)];congr 1;omega
      rw [h1,qT];dsimp only [Y];rw [_g (by omega),show l+2+k+(b - 1)=l+k+b+1 by omega];change yb=_;omega
    refine ⟨⟨q8,hq_D,by omega,hq_0,?_,by rw [qac];exact qO,qae,by rw [qT];exact hpdrop_inc⟩,hb,qak⟩;rw [show l - 1 - s+c+1=l - s+c by omega,qe];omega
  have qS:_aQ l b k p=(s,c,h,t,q):=by
    dsimp only [_aQ];rw [hpmax]
  refine ⟨?_,?_⟩
  · rw [qS];dsimp only [_bx];rw [mem_biUnion];refine ⟨s,Finset.mem_range.mpr q3,?_⟩;rw [mem_biUnion];refine ⟨c,Finset.mem_range.mpr (by have:W_low.length ≤ H_raw.length:=List.length_filter_le _ _;omega),?_⟩;rw [mem_biUnion];refine ⟨h,Finset.mem_range.mpr (by omega),?_⟩;rw [mem_image];exact ⟨(t,q),mem_product.mpr ⟨qaq,qar⟩,rfl⟩
  · rw [qS];dsimp only [_bi];have qah:q.take (l - s)=P_low:=by
      have qf:q=P_low++(W_low++[yb+1]++R++[0]++Y):=by simp [q,append_assoc]
      rw [qf,take_append_of_le_length (by rw [qa]),take_of_length_le (by rw [qa])]
    have qab:(q.drop (l - s)).take c=W_low:=by
      have qf:q=P_low++(W_low++([yb+1]++R++[0]++Y)):=by simp [q,append_assoc]
      rw [qf,drop_append,drop_eq_nil_of_le (by rw [qa]),nil_append,qa,Nat.sub_self,drop_zero,
        take_append_of_le_length (le_refl _),take_of_length_le (le_refl _)]
    have hq_R:(q.drop (l - s+c+1)).take (k - h)=R:=by
      have qf:q=(P_low++W_low++[yb+1])++(R++([0]++Y)):=by simp [q,append_assoc]
      have qc:(P_low++W_low++[yb+1]).length=l - s+c+1:=by simp [qa,c];omega
      rw [qf,drop_append,drop_eq_nil_of_le (by rw [qc]),nil_append,qc,Nat.sub_self,drop_zero,
        take_append_of_le_length (by rw [qh]),take_of_length_le (by rw [qh])]
    have hq_Y:q.drop (l - s+c+2+(k - h))=Y:=by
      dsimp only [q];have qc:(P_low++W_low++[yb+1]++R++[0]).length=l - s+c+2+(k - h):=by
        simp only [length_append,length_singleton,qa,qh];omega
      rw [drop_append,drop_eq_nil_of_le (by rw [qc]),nil_append,qc,Nat.sub_self,drop_zero]
    have qs:∀ v ∈ T_raw,
        (fun w=>if w < c then W_low[w]! else w - c+(l - s+c+(k - h)+b)+1) (_H T_raw v)=v:=by
      intro v hv;dsimp only;rcases lt_or_ge v yb with hvy | hvy
      · have hvW:v ∈ W_low:=by
          simp only [T_raw,mem_append,mem_singleton] at hv;rcases hv with (hPh | rfl) | hH
          · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
          · omega
          · exact List.mem_filter.mpr ⟨hH,decide_eq_true hvy⟩
        rcases getElem_of_mem hvW with ⟨j,hj,rfl⟩;rw [← _a hj,qr j hj,if_pos (by change j < c;exact hj)]
      · have hvne:v≠yb:=fun heq=>by
          simp only [T_raw,mem_append,mem_singleton] at hv;rcases hv with (hPh | hM) | hH
          · have:=of_decide_eq_true (List.mem_filter.mp hPh).2;omega
          · omega
          · exact hB₁_ne_yb v (by rw [hB₁_split];exact List.mem_append_left _ hH) heq
        rw [ql v hv (by omega),if_neg (by omega)];omega
    have qai:t.take s=P_high.map (_H T_raw):=by
      dsimp only [t,std,T_raw]
      rw [← List.map_take,append_assoc,take_append_of_le_length (le_refl _),
        take_of_length_le (le_refl _)]
    have qaz:t[s]! =_H T_raw (l+k+b+1):=by
      dsimp only [t,std];rw [_z (by omega),show T_raw[s]! =l+k+b+1 by exact _R]
    have qag:t.drop (s+1)=H_raw.map (_H T_raw):=by
      have qc:(P_high++[l+k+b+1]).length=s+1:=by simp [s]
      dsimp only [t,std,T_raw];rw [← List.map_drop,drop_append,drop_eq_nil_of_le (by rw [qc]),nil_append,qc,Nat.sub_self,drop_zero]
    rw [qah,qab,hq_R,hq_Y,qai,qaz,qag,map_map,map_map];have h1:P_high.map ((fun w=>if w < c then W_low[w]! else w - c+(l - s+c+(k - h)+b)+1) ∘ _H T_raw)=P_high:=by
      conv_rhs=>rw [← map_id' P_high]
      exact map_congr_left fun v hv=>qs v (List.mem_append_left _ (List.mem_append_left _ hv))
    have h2:(if _H T_raw (l+k+b+1) < c then W_low[_H T_raw (l+k+b+1)]!
        else _H T_raw (l+k+b+1) - c+(l - s+c+(k - h)+b)+1)=l+k+b+1 :=
      qs (l+k+b+1) (by simp [T_raw])
    have h3:H_raw.map ((fun w=>if w < c then W_low[w]! else w - c+(l - s+c+(k - h)+b)+1) ∘ _H T_raw)=H_raw:=by
      conv_rhs=>rw [← map_id' H_raw]
      exact map_congr_left fun v hv=>qs v (List.mem_append_right _ hv)
    rw [h1,h2,h3,qi,qg,hB₁_split];simp [append_assoc]
set_option maxHeartbeats 6400000 in
private lemma _cO {l b k s c h:ℕ} (hl:1 ≤ l) (hb:1 ≤ b)
    (hs:s < l) (hc:c ≤ k) (hh:h ≤ k)
    {t q:List ℕ} (ht:t ∈ _aq s c h) (hq:q ∈ _Y (l - 1 - s+c) b (k - h)) :
    _bi l b k (s,c,h,t,q) ∈ _aa l b k ∧
      _aQ l b k (_bi l b k (s,c,h,t,q))=(s,c,h,t,q):=by
  rcases _au.mp ht with ⟨htperm,htD,htmax,htinc,htge,htcond⟩;rcases _W.mp hq with ⟨hqZ,_,hqlast⟩;rcases _y.mp hqZ with ⟨hqperm,hqD,_,hq0,hqmax,hqinc,hqzero,hqdrop_inc⟩;clear ht hq hqZ;have htpr:=(_c t).mp htperm;have hqpr:=(_c q).mp hqperm;set lp:=l - s;have qY:1 ≤ lp:=by omega
  have qk:t.length=s+h+1:=by omega
  have qj:q.length=lp+c+(k - h)+b+2:=by omega
  have hch_le:c ≤ h:=by
    rcases htcond with ⟨rfl,rfl⟩ | ⟨hch,_,_⟩ <;> omega
  have qK:(t.drop (s+1)).filter (fun x=>decide (x < c))=List.range c:=by
    rcases htcond with ⟨rfl,rfl⟩ | ⟨_,_,hfilt⟩
    · rw [drop_eq_nil_of_le (by omega)];simp
    · exact hfilt
  set P_low:=q.take lp;set W_low:=(q.drop lp).take c;set R:=(q.drop (lp+c+1)).take (k - h);set Y:=q.drop (lp+c+2+(k - h));set yb:=lp+c+(k - h)+b;have qf:P_low.length=lp:=by rw [length_take,qj];omega
  have qg:W_low.length=c:=by rw [length_take,length_drop,qj];omega
  have qx:R.length=k - h:=by rw [length_take,length_drop,qj];omega
  have qR:Y.length=b:=by rw [length_drop,qj];omega
  have qG:q[lp+c]! =yb+1:=by
    simpa [show l - 1 - s+c+1=lp+c by omega,
      show l - 1 - s+c+1+(k - h)+b+1=yb+1 by omega] using hqmax
  have qH:q[lp+c+1+(k - h)]! =0:=by
    simpa [show l - 1 - s+c+1+1+(k - h)=lp+c+1+(k - h) by omega] using hqzero
  have qJ:q[yb+1]! =yb:=by
    simpa [show l - 1 - s+c+(k - h)+b+2=yb+1 by omega,
      show l - 1 - s+c+(k - h)+b+1=yb by omega] using hqlast
  have qq:∀ u,u < q.length→u≠lp+c→q[u]! ≤ yb:=fun u hu hne=>by
    have hlt:q[u]! < yb+2:=by
      rw [_a hu];have:=hqpr.2.2 _ (getElem_mem hu);omega
    have hne_max:q[u]!≠yb+1:=by
      intro heq;have hnd:=nodup_iff_injective_getElem.mp hqpr.2.1;have h1:q[u]'hu=q[lp+c]'(by omega):=by
        rw [← _a hu,← _a (by omega),heq,qG]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,hu⟩) (a₂:=⟨lp+c,by omega⟩) h1);dsimp only at hv;exact hne hv
    omega
  have qn:∀ u,u < yb+1→u≠lp+c→q[u]! < yb:=fun u hu hne=>by
    have hle:=qq u (by omega) hne;have hne_yb:q[u]!≠yb:=by
      intro heq;have hnd:=nodup_iff_injective_getElem.mp hqpr.2.1;have h1:q[u]'(by omega)=q[yb+1]'(by omega):=by
        rw [← _a (by omega),← _a (by omega),heq,qJ]
      have hv:=congrArg Fin.val (hnd (a₁:=⟨u,by omega⟩) (a₂:=⟨yb+1,by omega⟩) h1);dsimp only at hv;omega
    omega
  have qu:_ar (q.take (lp+c)):=by
    simpa [show l - 1 - s+c+1=lp+c by omega] using hqinc
  have qy:_ar (q.drop (lp+c+2+(k - h))):=by
    simpa [show l - 1 - s+c+1+2+(k - h)=lp+c+2+(k - h) by omega] using hqdrop_inc
  have qm:∀ j,j < c→W_low[j]! =q[lp+j]!∧W_low[j]! < yb:=fun j hj=>by
    have h1:W_low[j]! =q[lp+j]!:=by
      dsimp only [W_low]
      rw [_h hj (by rw [length_drop,qj];omega),
        _g (by omega)]
    exact ⟨h1,by rw [h1];exact qn (lp+j) (by omega) (by omega)⟩
  have qQ:_ar W_low:=by
    rw [_j];intro i j hij hj;rw [qg] at hj;rw [(qm i (by omega)).1,(qm j hj).1];have hlt:=qu.getElem_bang_lt (i:=lp+i) (j:=lp+j) (by omega)
      (by rw [length_take,qj];omega)
    rw [_h (by omega) (by omega),_h (by omega) (by omega)] at hlt;exact hlt
  set map_t:ℕ→ℕ:=fun v=>if v < c then W_low[v]! else v - c+yb+1;have qe:∀ u v,u < s+h+1→v < s+h+1→(map_t u < map_t v↔u < v):=fun u v hu hv=>by
    dsimp only [map_t];rcases lt_or_ge u c with huc | huc <;> rcases lt_or_ge v c with hvc | hvc
    · rw [if_pos huc,if_pos hvc];constructor
      · intro hlt;by_contra hge;rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hvu
        · omega
        · have:=qQ.getElem_bang_lt hvu (by rw [qg];exact huc);omega
      · intro huv;exact qQ.getElem_bang_lt huv (by rw [qg];exact hvc)
    · rw [if_pos huc,if_neg (by omega:¬ (v < c))];have:=(qm u huc).2;omega
    · rw [if_neg (by omega:¬ (u < c)),if_pos hvc];have:=(qm v hvc).2;omega
    · rw [if_neg (by omega:¬ (u < c)),if_neg (by omega:¬ (v < c))];omega
  have qN:map_t t[s]! =l+k+b+1:=by
    rw [htmax];dsimp only [map_t];rw [if_neg (by omega)];omega
  set P_high:=(t.take s).map map_t;set H_raw:=(t.drop (s+1)).map map_t;set T_sub:=t.map map_t;set p:=P_low++P_high++[map_t t[s]!]++H_raw++R++[0]++Y;have qL:_bi l b k (s,c,h,t,q)=p:=rfl;rw [qL];clear qL;have qo:P_high.length=s:=by rw [length_map,length_take,qk];omega
  have ql:H_raw.length=h:=by rw [length_map,length_drop,qk];omega
  have qF:T_sub.length=s+h+1:=by rw [length_map,qk]
  have qz:p.length=l+k+b+2:=by
    dsimp only [p];simp only [length_append,length_singleton,
      qf,qo,ql,qx,qR];omega
  have hT_D:InD T_sub:=by
    dsimp only [T_sub];rw [_K]
    · exact htD
    · intro u hu v hv;exact qe u v (htpr.2.2 u hu) (htpr.2.2 v hv)
  have qC:T_sub=P_high++[map_t t[s]!]++H_raw:=by
    have hts:=_e (l:=t) (k:=s) (by omega);dsimp only [T_sub,P_high,H_raw]
    conv_lhs=>rw [hts]
    simp [List.map_append]
  have qT:q=P_low++W_low++[yb+1]++R++[0]++Y:=by
    have h1:=_e (l:=q) (k:=lp+c+1+(k - h)) (by omega);rw [qH,show lp+c+1+(k - h)+1=lp+c+2+(k - h) by omega] at h1;have h2:=_e (l:=q.take (lp+c+1+(k - h))) (k:=lp+c)
      (by rw [length_take,qj];omega)
    rw [List.take_take,Nat.min_eq_left (by omega),
      _h (by omega) (by omega),qG,List.drop_take,
      show lp+c+1+(k - h) - (lp+c+1)=k - h by omega] at h2
    have h3:q.take (lp+c)=P_low++W_low:=by
      conv_lhs=>rw [← List.take_append_drop lp (q.take (lp+c))]
      rw [List.take_take,Nat.min_eq_left (by omega),List.drop_take,Nat.add_sub_cancel_left]
    conv_lhs=>rw [h1,h2,h3]
  have qa:∀ u,u < l+k+b+2 →
      (u < lp→p[u]! =q[u]!∧p[u]! < yb) ∧
      (lp ≤ u→u < l+1+h→p[u]! =T_sub[u - lp]!∧p[u]! =map_t t[u - lp]!) ∧
      (l+1+h ≤ u→u < l+1+k→p[u]! =q[lp+c+1+(u - (l+1+h))]!∧p[u]! < yb) ∧
      (u=l+1+k→p[u]! =0) ∧
      (l+2+k ≤ u→p[u]! =q[lp+c+2+(k - h)+(u - (l+2+k))]!∧p[u]! ≤ yb):=by
    intro u hu;have qp:p=P_low++T_sub++R++[0]++Y:=by
      dsimp only [p];rw [qC];simp only [append_assoc]
    have hL1:(P_low++T_sub).length=l+1+h:=by rw [length_append,qf,qF];omega
    have hL2:(P_low++T_sub++R).length=l+1+k:=by rw [length_append,hL1,qx];omega
    have hL3:(P_low++T_sub++R++[0]).length=l+2+k:=by rw [length_append,hL2,length_singleton];omega
    refine ⟨fun hu1=>?_,fun hu2 hu3=>?_,fun hu4 hu5=>?_,fun huz=>?_,fun hu6=>?_⟩
    · rw [qp,_b (by rw [hL3];omega),
        _b (by rw [hL2];omega),
        _b (by rw [hL1];omega),
        _b (by rw [qf];omega)]
      dsimp only [P_low];rw [_h hu1 (by omega)];exact ⟨rfl,qn u (by omega) (by omega)⟩
    · rw [qp,_b (by rw [hL3];omega),
        _b (by rw [hL2];omega),
        _b (by rw [hL1];omega),
        _d (by rw [qf];omega) (by rw [hL1];omega),qf]
      refine ⟨rfl,?_⟩;dsimp only [T_sub];rw [_z (by omega)]
    · rw [qp,_b (by rw [hL3];omega),
        _b (by rw [hL2];omega),
        _d (by rw [hL1];omega) (by rw [hL2];omega),hL1]
      dsimp only [R]
      rw [_h (by omega) (by rw [length_drop,qj];omega),
        _g (by omega)]
      exact ⟨rfl,qn _ (by omega) (by omega)⟩
    · subst huz;rw [qp,_b (by rw [hL3];omega),
        _d (by rw [hL2]) (by rw [hL3];omega),hL2,Nat.sub_self];rfl
    · rw [qp,_d (by rw [hL3];omega) (by rw [length_append,hL3,qR];omega),hL3];dsimp only [Y];rw [_g (by omega)];exact ⟨rfl,qq _ (by omega) (by omega)⟩
  have qi:∀ u,lp ≤ u→u < l+1+h →
      (t[u - lp]! < c→p[u]! =q[lp+t[u - lp]!]!∧p[u]! < yb∧l+1 ≤ u) ∧
      (c ≤ t[u - lp]!→yb < p[u]!):=fun u hu1 hu2=>by
    have hpu:=(qa u (by omega)).2.1 hu1 hu2;constructor
    · intro hlt;have qaa:l+1 ≤ u:=by
        by_contra hlt_u;rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega:u < l+1)) with hlt_l | heq_l
        · have hmem:t[u - lp]! ∈ t.take s:=by
            rw [← _h (k:=s) (by omega) (by omega),
              _a (by rw [length_take,qk];omega)]
            exact getElem_mem _
          have:=htge _ hmem;omega
        · rw [heq_l,show l - lp=s by omega,htmax] at hlt;omega
      have hW:=qm t[u - lp]! hlt;refine ⟨?_,?_,qaa⟩
      · rw [hpu.2];dsimp only [map_t];rw [if_pos hlt];exact hW.1
      · rw [hpu.2];dsimp only [map_t];rw [if_pos hlt];exact hW.2
    · intro hge;rw [hpu.2];dsimp only [map_t];rw [if_neg (by omega)];omega
  have qD:∀ i j,s+1 ≤ i→i < j→j < s+h+1 →
      t[i]! < c→t[j]! < c→t[i]! < t[j]!:=fun i j hi hij hj hci hcj=>by
    have qw:=_l (l:=t.drop (s+1)) (q:=fun x=>decide (x < c))
      (by rw [length_drop,qk];omega:i - (s+1) < (t.drop (s+1)).length)
      (by rw [_g (by omega),show s+1+(i - (s+1))=i by omega];exact decide_eq_true hci)
    have qv:=_l (l:=t.drop (s+1)) (q:=fun x=>decide (x < c))
      (by rw [length_drop,qk];omega:j - (s+1) < (t.drop (s+1)).length)
      (by rw [_g (by omega),show s+1+(j - (s+1))=j by omega];exact decide_eq_true hcj)
    rw [qK] at qw qv
    rw [_g (by omega),show s+1+(i - (s+1))=i by omega,
      _a qw.1,getElem_range] at qw
    rw [_g (by omega),show s+1+(j - (s+1))=j by omega,
      _a qv.1,getElem_range] at qv
    have hlt:=_u (l:=t.drop (s+1)) (q:=fun x=>decide (x < c))
      (u:=i - (s+1)) (v:=j - (s+1)) (by omega) (by rw [length_drop,qk];omega)
      (by rw [_g (by omega),show s+1+(i - (s+1))=i by omega];exact decide_eq_true hci)
    omega
  let posQ:ℕ→ℕ:=fun u =>
    if u < lp then u
    else if u < l+1+h then lp+t[u - lp]!
    else lp+c+1+(u - (l+1+h))
  have qb:∀ u,u < l+k+b+2→p[u]! ≤ yb →
      posQ u < q.length∧q[posQ u]! =p[u]! ∧
      (u < l+1+h→posQ u < lp+c)∧(l+1+h ≤ u→lp+c < posQ u):=by
    intro u hu hle;dsimp only [posQ];by_cases hu1:u < lp
    · rw [if_pos hu1];exact ⟨by omega,((qa u hu).1 hu1).1.symm,fun _=>by omega,fun _=>by omega⟩
    · rw [if_neg hu1];by_cases hu2:u < l+1+h
      · rw [if_pos hu2];have htc:t[u - lp]! < c:=by
          by_contra hge;have:=(qi u (by omega) hu2).2 (not_lt.mp hge);omega
        exact ⟨by omega,((qi u (by omega) hu2).1 htc).1.symm,fun _=>by omega,fun _=>by omega⟩
      · rw [if_neg hu2];by_cases hu3:u < l+1+k
        · exact ⟨by omega,((qa u hu).2.2.1 (by omega) hu3).1.symm,fun _=>by omega,fun _=>by omega⟩
        · by_cases hu4:u=l+1+k
          · subst hu4;have q6:q[lp+c+1+(l+1+k - (l+1+h))]! =0:=by
              rw [show lp+c+1+(l+1+k - (l+1+h))=lp+c+1+(k - h) by omega];exact qH
            exact ⟨by omega,by rw [q6,(qa _ hu).2.2.2.1 rfl],fun _=>by omega,fun _=>by omega⟩
          · have hqY:q[lp+c+1+(u - (l+1+h))]! =p[u]!:=by
              rw [((qa u hu).2.2.2.2 (by omega)).1];congr 1;omega
            exact ⟨by omega,hqY,fun _=>by omega,fun _=>by omega⟩
  have qc:∀ u v,u < v→v < l+k+b+2→p[u]! ≤ yb→p[v]! ≤ yb→posQ u < posQ v:=by
    intro u v huv hv hlu hlv;dsimp only [posQ];by_cases hu1:u < lp
    · rw [if_pos hu1];by_cases hv1:v < lp
      · rw [if_pos hv1];exact huv
      · rw [if_neg hv1];split_ifs <;> omega
    · rw [if_neg hu1,if_neg (by omega:¬ (v < lp))];by_cases hu2:u < l+1+h
      · rw [if_pos hu2];have htcu:t[u - lp]! < c:=by
          by_contra hge;have:=(qi u (by omega) hu2).2 (not_lt.mp hge);omega
        have hu_l1:=((qi u (by omega) hu2).1 htcu).2.2;by_cases hv2:v < l+1+h
        · rw [if_pos hv2];have htcv:t[v - lp]! < c:=by
            by_contra hge;have:=(qi v (by omega) hv2).2 (not_lt.mp hge);omega
          have:=qD (u - lp) (v - lp) (by omega) (by omega) (by omega) htcu htcv;omega
        · rw [if_neg hv2];omega
      · rw [if_neg hu2,if_neg (by omega:¬ (v < l+1+h))];omega
  have qh:∀ u v,u < v→v < l+1+h→p[u]! ≤ yb→p[v]! ≤ yb→p[u]! < p[v]!:=fun u v huv hv hlu hlv=>by
    have hpu:=qb u (by omega) hlu;have hpv:=qb v (by omega) hlv;have qU:=qc u v huv (by omega) hlu hlv;have hlt:=qu.getElem_bang_lt qU (by rw [length_take,qj,Nat.min_eq_left (by omega)];exact hpv.2.2.1 hv)
    rw [_h (hpu.2.2.1 (by omega)) hpu.1,_h (hpv.2.2.1 hv) hpv.1,
      hpu.2.1,hpv.2.1] at hlt
    exact hlt
  have qd:∀ u,u < l+k+b+2→yb < p[u]!→lp ≤ u∧u < l+1+h:=fun u hu hgt=>by
    by_contra hnot;by_cases h1:u < lp
    · have:=((qa u hu).1 h1).2;omega
    · by_cases h2:u < l+1+k
      · have:=((qa u hu).2.2.1 (by omega) h2).2;omega
      · by_cases h3:u=l+1+k
        · rw [(qa u hu).2.2.2.1 h3] at hgt;omega
        · have:=((qa u hu).2.2.2.2 (by omega)).2;omega
  have hpD:InD p:=by
    constructor
    · intro i j k' t_i hij hjk hkt ht ⟨h1,h2,h3⟩;rw [qz] at ht;rcases lt_or_ge yb p[i]! with hi_gt | hi_le
      · have hiT:=qd i (by omega) hi_gt;have htT:=qd t_i ht (by omega);rw [((qa j (by omega)).2.1 (by omega) (by omega)).1,((qa i (by omega)).2.1 hiT.1 hiT.2).1] at h1;rw [((qa i (by omega)).2.1 hiT.1 hiT.2).1,((qa t_i ht).2.1 htT.1 htT.2).1] at h2;rw [((qa t_i ht).2.1 htT.1 htT.2).1,((qa k' (by omega)).2.1 (by omega) (by omega)).1] at h3;exact hT_D.1 (i - lp) (j - lp) (k' - lp) (t_i - lp)
          (by omega) (by omega) (by omega) (by rw [qF];omega) ⟨h1,h2,h3⟩
      · have q0:l+1+h ≤ j:=by
          by_contra hjlt;have:=qh i j hij (by omega) hi_le (by omega);omega
        have qS:p[k']! ≤ yb:=by
          by_contra hgt;have:=qd k' (by omega) (not_le.mp hgt);omega
        have q4:p[t_i]! ≤ yb:=by
          by_contra hgt;have:=qd t_i ht (not_le.mp hgt);omega
        have hpi:=qb i (by omega) hi_le;have hpj:=qb j (by omega) (by omega);have hpk:=qb k' (by omega) qS;have hpt:=qb t_i ht q4;exact hqD.1 (posQ i) (posQ j) (posQ k') (posQ t_i)
          (qc i j hij (by omega) hi_le (by omega))
          (qc j k' hjk (by omega) (by omega) qS)
          (qc k' t_i hkt ht qS q4) hpt.1
          ⟨by rw [hpj.2.1,hpi.2.1];exact h1,by rw [hpi.2.1,hpt.2.1];exact h2,by rw [hpt.2.1,hpk.2.1];exact h3⟩
    · intro i₁ i₂ i₃ i₄ i₅ i₆ h12 h23 h34 h45 h56 hi₆ ⟨h1,h2,h3,h4,h5⟩;rw [qz] at hi₆;rcases le_or_gt p[i₃]! yb with h3_le | h3_gt
      · have hp1:=qb i₁ (by omega) (by omega);have hp2:=qb i₂ (by omega) (by omega);have hp3:=qb i₃ (by omega) h3_le;have hp4:=qb i₄ (by omega) (by omega);have hp5:=qb i₅ (by omega) (by omega);have hp6:=qb i₆ hi₆ (by omega);exact hqD.2 (posQ i₁) (posQ i₂) (posQ i₃) (posQ i₄) (posQ i₅) (posQ i₆)
          (qc i₁ i₂ h12 (by omega) (by omega) (by omega))
          (qc i₂ i₃ h23 (by omega) (by omega) h3_le)
          (qc i₃ i₄ h34 (by omega) h3_le (by omega))
          (qc i₄ i₅ h45 (by omega) (by omega) (by omega))
          (qc i₅ i₆ h56 hi₆ (by omega) (by omega)) hp6.1
          ⟨by rw [hp4.2.1,hp1.2.1];exact h1,by rw [hp1.2.1,hp5.2.1];exact h2,
           by rw [hp5.2.1,hp2.2.1];exact h3,by rw [hp2.2.1,hp6.2.1];exact h4,
           by rw [hp6.2.1,hp3.2.1];exact h5⟩
      · rcases lt_or_ge yb p[i₁]! with h1_gt | h1_le
        · have h1T:=qd i₁ (by omega) h1_gt;have h6T:=qd i₆ hi₆ (by omega);rw [((qa i₄ (by omega)).2.1 (by omega) (by omega)).1,((qa i₁ (by omega)).2.1 h1T.1 h1T.2).1] at h1;rw [((qa i₁ (by omega)).2.1 h1T.1 h1T.2).1,((qa i₅ (by omega)).2.1 (by omega) (by omega)).1] at h2;rw [((qa i₅ (by omega)).2.1 (by omega) (by omega)).1,((qa i₂ (by omega)).2.1 (by omega) (by omega)).1] at h3;rw [((qa i₂ (by omega)).2.1 (by omega) (by omega)).1,((qa i₆ hi₆).2.1 h6T.1 h6T.2).1] at h4;rw [((qa i₆ hi₆).2.1 h6T.1 h6T.2).1,((qa i₃ (by omega)).2.1 (by omega) (by omega)).1] at h5;exact hT_D.2 (i₁ - lp) (i₂ - lp) (i₃ - lp) (i₄ - lp) (i₅ - lp) (i₆ - lp)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [qF];omega)
            ⟨h1,h2,h3,h4,h5⟩
        · have qaj:l+1+h ≤ i₄:=by
            by_contra h4lt;have:=qh i₁ i₄ (by omega) (by omega) h1_le (by omega);omega
          have h3T:=qd i₃ (by omega) h3_gt;have qP:p[i₅]! ≤ yb:=by by_contra hgt;have:=qd i₅ (by omega) (not_le.mp hgt);omega
          have qZ:p[i₆]! ≤ yb:=by by_contra hgt;have:=qd i₆ hi₆ (not_le.mp hgt);omega
          have hp1:=qb i₁ (by omega) h1_le;have hp2:=qb i₂ (by omega) (by omega);have hp4:=qb i₄ (by omega) (by omega);have hp5:=qb i₅ (by omega) qP;have hp6:=qb i₆ hi₆ qZ;exact hqD.2 (posQ i₁) (posQ i₂) (lp+c) (posQ i₄) (posQ i₅) (posQ i₆)
            (qc i₁ i₂ h12 (by omega) h1_le (by omega))
            (hp2.2.2.1 (by omega)) (hp4.2.2.2 qaj)
            (qc i₄ i₅ h45 (by omega) (by omega) qP)
            (qc i₅ i₆ h56 hi₆ qP qZ) hp6.1
            ⟨by rw [hp4.2.1,hp1.2.1];exact h1,by rw [hp1.2.1,hp5.2.1];exact h2,
             by rw [hp5.2.1,hp2.2.1];exact h3,by rw [hp2.2.1,hp6.2.1];exact h4,
             by rw [hp6.2.1,qG];omega⟩
  have qV:p.Perm (List.range (l+k+b+2)):=by
    rw [_c];refine ⟨qz,?_,?_⟩
    · rw [nodup_iff_injective_getElem];intro ⟨u,hu⟩ ⟨v,hv⟩ hEq;have hu':u < l+k+b+2:=by omega
      have hv':v < l+k+b+2:=by omega
      have qr:p[u]! =p[v]!:=by rw [_a hu,_a hv];exact hEq
      suffices h:u=v by exact Fin.ext h
      by_contra hne;rcases le_or_gt p[u]! yb with hule | hugt
      · have hpu:=qb u hu' hule;have hpv:=qb v hv' (qr ▸ hule);have hndq:=nodup_iff_injective_getElem.mp hqpr.2.1;have hqeq:q[posQ u]'hpu.1=q[posQ v]'hpv.1:=by
          rw [← _a hpu.1,← _a hpv.1,hpu.2.1,hpv.2.1,qr]
        have qX:=congrArg Fin.val (hndq (a₁:=⟨posQ u,hpu.1⟩) (a₂:=⟨posQ v,hpv.1⟩) hqeq);dsimp only at qX;rcases lt_or_gt_of_ne hne with hlt | hgt
        · have:=qc u v hlt hv' hule (qr ▸ hule);omega
        · have:=qc v u hgt hu' (qr ▸ hule) hule;omega
      · have huT:=qd u hu' hugt;have hvT:=qd v hv' (qr ▸ hugt);have hpu:=(qa u hu').2.1 huT.1 huT.2;have hpv:=(qa v hv').2.1 hvT.1 hvT.2;rw [hpu.2,hpv.2] at qr;have q3:t[u - lp]! < s+h+1:=by
          rw [_a (by omega)];exact htpr.2.2 _ (getElem_mem _)
        have q1:t[v - lp]! < s+h+1:=by
          rw [_a (by omega)];exact htpr.2.2 _ (getElem_mem _)
        have hteq:t[u - lp]! =t[v - lp]!:=by
          by_contra hnet;rcases lt_or_gt_of_ne hnet with hlt | hgt
          · have:=(qe _ _ q3 q1).mpr hlt;omega
          · have:=(qe _ _ q1 q3).mpr hgt;omega
        rw [_a (by omega),_a (by omega)] at hteq
        have qag:=congrArg Fin.val ((nodup_iff_injective_getElem.mp htpr.2.1)
          (a₁:=⟨u - lp,by omega⟩) (a₂:=⟨v - lp,by omega⟩) hteq)
        dsimp only at qag;omega
    · intro x hx;rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;rw [← _a hu];have hu':u < l+k+b+2:=by omega
      rcases le_or_gt p[u]! yb with hule | hugt
      · omega
      · have huT:=qd u hu' hugt;have hpu:=(qa u hu').2.1 huT.1 huT.2;rw [hpu.2];dsimp only [map_t];split_ifs with hlt
        · have:=(qm _ hlt).2;omega
        · have htlt:t[u - lp]! < s+h+1:=by
            rw [_a (by omega)];exact htpr.2.2 _ (getElem_mem _)
          omega
  have q5:p ∈ _aa l b k:=by
    rw [_y];refine ⟨qV,hpD,hl,?_,?_,?_,?_,?_⟩
    · rw [((qa 0 (by omega)).1 qY).1,hq0]
    · rw [((qa l (by omega)).2.1 (by omega) (by omega)).2,show l - lp=s by omega,qN]
    · rw [_j];intro i j hij hj;rw [length_take,qz,Nat.min_eq_left (by omega)] at hj;rw [_h (by omega) (by omega),_h hj (by omega)];rcases lt_or_ge i lp with hilp | hilp <;> rcases lt_or_ge j lp with hjlp | hjlp
      · rw [((qa i (by omega)).1 hilp).1,((qa j (by omega)).1 hjlp).1];have hlt:=qu.getElem_bang_lt hij (by rw [length_take,qj];omega);rw [_h (by omega) (by omega),_h (by omega) (by omega)] at hlt;exact hlt
      · have hi_lt:=((qa i (by omega)).1 hilp).2;have q0:c ≤ t[j - lp]!:=by
          apply htge
          rw [← _h (k:=s) (by omega) (by omega),
            _a (by rw [length_take,qk];omega)]
          exact getElem_mem _
        have hj_gt:=(qi j hjlp (by omega)).2 q0;omega
      · omega
      · rw [((qa i (by omega)).2.1 hilp (by omega)).2,((qa j (by omega)).2.1 hjlp (by omega)).2];have hti:t[i - lp]! < s+h+1:=by rw [_a (by omega)];exact htpr.2.2 _ (getElem_mem _)
        have htj:t[j - lp]! < s+h+1:=by rw [_a (by omega)];exact htpr.2.2 _ (getElem_mem _)
        rw [qe _ _ hti htj];have hlt:=htinc.getElem_bang_lt (i:=i - lp) (j:=j - lp) (by omega) (by rw [length_take,qk];omega);rw [_h (by omega) (by omega),_h (by omega) (by omega)] at hlt;exact hlt
    · exact (qa (l+1+k) (by omega)).2.2.2.1 rfl
    · rw [_j];intro i j hij hj;rw [length_drop,qz] at hj
      rw [_g (by omega),_g (by omega),
        ((qa (l+2+k+i) (by omega)).2.2.2.2 (by omega)).1,
        ((qa (l+2+k+j) (by omega)).2.2.2.2 (by omega)).1,
        show l+2+k+i - (l+2+k)=i by omega,
        show l+2+k+j - (l+2+k)=j by omega]
      have hlt:=qy.getElem_bang_lt hij (by rw [length_drop,qj];omega);rw [_g (by omega),_g (by omega)] at hlt;exact hlt
  have qW:_aQ l b k p=(s,c,h,t,q):=by
    have qah:p[l+k+b+1]! =yb:=by
      rw [((qa (l+k+b+1) (by omega)).2.2.2.2 (by omega)).1,
        show lp+c+2+(k - h)+(l+k+b+1 - (l+2+k))=yb+1 by omega,qJ]
    have q9:p[l]! =map_t t[s]!:=by
      rw [((qa l (by omega)).2.1 (by omega) (by omega)).2,show l - lp=s by omega]
    have q8:p.take l=P_low++P_high:=by
      dsimp only [p];have qs:(P_low++P_high).length=l:=by rw [length_append,qf,qo];omega
      simp only [append_assoc];rw [← append_assoc P_low P_high,take_append_of_le_length (by omega),take_of_length_le (by omega)]
    have hB₁_rec:(p.drop (l+1)).take k=H_raw++R:=by
      dsimp only [p];have qs:(P_low++P_high++[map_t t[s]!]).length=l+1:=by
        simp only [length_append,length_singleton,qf,qo];omega
      have hlen2:(H_raw++R).length=k:=by rw [length_append,ql,qx];omega
      have qp:P_low++P_high++[map_t t[s]!]++H_raw++R++[0]++Y =
          (P_low++P_high++[map_t t[s]!])++(H_raw++R)++([0]++Y):=by simp only [append_assoc]
      rw [qp,append_assoc (P_low++P_high++[map_t t[s]!]),
        drop_append,drop_eq_nil_of_le (by rw [qs]),nil_append,qs,Nat.sub_self,drop_zero,
        take_append_of_le_length (by omega),take_of_length_le (by omega)]
    have qac:p.drop (l+2+k)=Y:=by
      dsimp only [p];have qs:(P_low++P_high++[map_t t[s]!]++H_raw++R++[0]).length=l+2+k:=by
        simp only [length_append,length_singleton,qf,qo,ql,qx];omega
      rw [drop_append,drop_eq_nil_of_le (by rw [qs]),nil_append,qs,Nat.sub_self,drop_zero]
    have qA:∀ x ∈ P_low,x < yb:=fun x hx=>by
      rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u < lp:=by omega
      rw [← _a hu];dsimp only [P_low];rw [_h hu' (by omega)];exact qn u (by omega) (by omega)
    have qt:∀ x ∈ P_high,yb < x:=fun x hx=>by
      rcases mem_map.mp hx with ⟨v,hv,rfl⟩;have hvc:=htge v hv;dsimp only [map_t];rw [if_neg (by omega)];omega
    have q2:∀ x ∈ R,x ≤ yb:=fun x hx=>by
      rcases getElem_of_mem hx with ⟨u,hu,rfl⟩;have hu':u < k - h:=by omega
      rw [← _a hu];dsimp only [R];rw [_h hu' (by rw [length_drop,qj];omega),_g (by omega)];exact qq _ (by omega) (by omega)
    have qE:(P_low++P_high).filter (fun x=>decide (x < yb))=P_low:=by
      rw [filter_append,filter_eq_self.mpr fun x hx=>decide_eq_true (qA x hx),
        filter_eq_nil_iff.mpr fun x hx=>by have:=qt x hx;simp;omega,append_nil]
    have qB:(P_low++P_high).filter (fun x=>decide (yb < x))=P_high:=by
      rw [filter_append,filter_eq_nil_iff.mpr fun x hx=>by have:=qA x hx;simp;omega,
        filter_eq_self.mpr fun x hx=>decide_eq_true (qt x hx),nil_append]
    have qI:((H_raw++R).reverse.takeWhile (fun x=>decide (x ≤ yb))).reverse=R ∧
        ((H_raw++R).reverse.dropWhile (fun x=>decide (x ≤ yb))).reverse=H_raw:=by
      rw [List.reverse_append];rcases Nat.eq_zero_or_pos h with hh0 | hhpos
      · have qad:H_raw=[]:=List.eq_nil_of_length_eq_zero (by omega);rw [qad,List.reverse_nil,append_nil];have hdw:R.reverse.dropWhile (fun x=>decide (x ≤ yb))=[]:=by
          have hall:∀ x ∈ R.reverse,decide (x ≤ yb)=true:=fun x hx=>decide_eq_true (q2 x (mem_reverse.mp hx));generalize R.reverse=L at hall ⊢
          induction L with
          | nil=>rfl
          | cons a t ih=>simp [List.dropWhile,hall a (by simp)];exact ih fun x hx=>hall x (by simp [hx])
        have htw:R.reverse.takeWhile (fun x=>decide (x ≤ yb))=R.reverse:=by
          have:=List.takeWhile_append_dropWhile (p:=fun x=>decide (x ≤ yb)) (l:=R.reverse);rw [hdw,append_nil] at this;exact this
        rw [htw,hdw,reverse_reverse,List.reverse_nil];exact ⟨rfl,rfl⟩
      · rcases htcond with ⟨hh0,_⟩ | ⟨_,htlast,_⟩
        · omega
        have qM:H_raw.reverse≠[]:=fun hnil=>by
          have:=congrArg List.length hnil;rw [length_reverse,ql] at this;simp at this;omega
        have qab:yb < H_raw.reverse[0]!:=by
          rw [_a (by rw [length_reverse,ql];omega),getElem_reverse];simp only [ql,Nat.sub_zero];rw [← _a (by omega)];dsimp only [H_raw]
          rw [_z (by rw [length_drop,qk];omega),
            _g (by omega),show s+1+(h - 1)=s+h by omega]
          dsimp only [map_t];rw [if_neg (by omega)];omega
        have htw:=_ah (q:=fun x=>decide (x ≤ yb)) (l₁:=R.reverse) (l₂:=H_raw.reverse)
          (fun x hx=>decide_eq_true (q2 x (mem_reverse.mp hx))) qM (by rw [decide_eq_false_iff_not];omega)
        rw [htw.1,htw.2,reverse_reverse,reverse_reverse];exact ⟨rfl,rfl⟩
    have q7:H_raw.filter (fun x=>decide (x < yb))=W_low:=by
      dsimp only [H_raw];rw [filter_map];have hfc:(t.drop (s+1)).filter ((fun x=>decide (x < yb)) ∘ map_t) =
          (t.drop (s+1)).filter (fun v=>decide (v < c)):=by
        refine filter_congr fun v hv=>?_;dsimp only [Function.comp_apply,map_t];rcases lt_or_ge v c with hvc | hvc
        · rw [if_pos hvc,decide_eq_true hvc,decide_eq_true (qm v hvc).2]
        · rw [if_neg (by omega:¬ (v < c))];simp [show ¬ (v < c) by omega,show ¬ (v - c+yb+1 < yb) by omega]
      rw [hfc,qK];apply List.ext_getElem
      · simp [qg]
      · intro j hj1 hj2;rw [length_map,length_range] at hj1;rw [getElem_map,getElem_range];dsimp only [map_t];rw [if_pos hj1,_a hj2]
    have qO:std (P_high++[map_t t[s]!]++H_raw)=t:=by
      rw [← qC]
      have qaf:T_sub.Nodup:=List.Nodup.map_on (fun u hu v hv hEq=>by
        have hu':=htpr.2.2 u hu;have hv':=htpr.2.2 v hv;by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
        · have:=(qe u v hu' hv').mpr hlt;omega
        · have:=(qe v u hv' hu').mpr hgt;omega) htpr.2.1
      have qai:∀ u ∈ t,_H T_sub (map_t u)=u:=fun u hu=>by
        rw [_m qaf];have hset:T_sub.toFinset.filter (· < map_t u)=(Finset.range u).image map_t:=by
          ext w;simp only [Finset.mem_filter,mem_toFinset,mem_image,Finset.mem_range];constructor
          · rintro ⟨hw,hwlt⟩;rcases mem_map.mp hw with ⟨v,hv,rfl⟩;exact ⟨v,(qe v u (htpr.2.2 v hv) (htpr.2.2 u hu)).mp hwlt,rfl⟩
          · rintro ⟨v,hvu,rfl⟩;have hvlt:v < s+h+1:=lt_trans hvu (htpr.2.2 u hu);have qae:v ∈ t:=htperm.mem_iff.mpr (List.mem_range.mpr hvlt);exact ⟨mem_map.mpr ⟨v,qae,rfl⟩,(qe v u hvlt (htpr.2.2 u hu)).mpr hvu⟩
        rw [hset,card_image_of_injOn,card_range];intro v₁ hv₁ v₂ hv₂ hEq;have hv1':=lt_trans (Finset.mem_range.mp hv₁) (htpr.2.2 u hu);have hv2':=lt_trans (Finset.mem_range.mp hv₂) (htpr.2.2 u hu);by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
        · have:=(qe v₁ v₂ hv1' hv2').mpr hlt;omega
        · have:=(qe v₂ v₁ hv2' hv1').mpr hgt;omega
      dsimp only [std,T_sub];rw [map_map]
      conv_rhs=>rw [← map_id' t]
      exact map_congr_left fun u hu=>qai u hu
    dsimp only [_aQ]
    rw [q8,hB₁_rec,qac,qah,q9,qE,qB,
      qI.1,qI.2,q7,qo,qg,ql,qO,← qT]
  exact ⟨q5,qW⟩
theorem _c7 {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b) :
    (_aa l b k).card =
      ∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        (_aq s c h).card*(_Y (l - 1 - s+c) b (k - h)).card:=by
  have hrhs :
      ∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        (_aq s c h).card*(_Y (l - 1 - s+c) b (k - h)).card=(_bx l b k).card:=by
    dsimp only [_bx];rw [card_biUnion]
    · refine sum_congr rfl fun s _=>?_;rw [card_biUnion]
      · refine sum_congr rfl fun c _=>?_;rw [card_biUnion]
        · refine sum_congr rfl fun h _=>?_
          rw [Finset.card_image_of_injective _ (fun x y hxy=>by
            rcases x with ⟨t₁,q₁⟩;rcases y with ⟨t₂,q₂⟩;cases hxy;rfl),Finset.card_product]
        · intro h₁ _ h₂ _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_image.mp hx₁ with ⟨_,_,rfl⟩;rcases mem_image.mp hx₂ with ⟨_,_,hEq⟩;exact hne (congrArg (fun z=>z.2.2.1) hEq).symm
      · intro c₁ _ c₂ _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_biUnion.mp hx₁ with ⟨_,_,hx₁'⟩;rcases mem_biUnion.mp hx₂ with ⟨_,_,hx₂'⟩;rcases mem_image.mp hx₁' with ⟨_,_,rfl⟩;rcases mem_image.mp hx₂' with ⟨_,_,hEq⟩;exact hne (congrArg (fun z=>z.2.1) hEq).symm
    · intro s₁ _ s₂ _ hne;dsimp only [Function.onFun];rw [Finset.disjoint_left];intro x hx₁ hx₂;rcases mem_biUnion.mp hx₁ with ⟨_,_,hx₁'⟩;rcases mem_biUnion.mp hx₁' with ⟨_,_,hx₁''⟩;rcases mem_biUnion.mp hx₂ with ⟨_,_,hx₂'⟩;rcases mem_biUnion.mp hx₂' with ⟨_,_,hx₂''⟩;rcases mem_image.mp hx₁'' with ⟨_,_,rfl⟩;rcases mem_image.mp hx₂'' with ⟨_,_,hEq⟩;exact hne (congrArg Prod.fst hEq).symm
  rw [hrhs];refine Finset.card_bij (fun p _=>_aQ l b k p)
    (fun p hp=>(_bl hl hb hp).1)
    (fun p₁ hp₁ p₂ hp₂ hEq=>by
      have h1:=(_bl hl hb hp₁).2;have h2:=(_bl hl hb hp₂).2
      rw [← h1,← h2,hEq])
    (fun x hx=>?_)
  dsimp only [_bx] at hx;rcases mem_biUnion.mp hx with ⟨s,hs,hx⟩;rcases mem_biUnion.mp hx with ⟨c,hc,hx⟩;rcases mem_biUnion.mp hx with ⟨h,hh,hx⟩;rcases mem_image.mp hx with ⟨⟨t,q⟩,htq,rfl⟩;rcases mem_product.mp htq with ⟨ht,hq⟩;have qa:=_cO hl hb (Finset.mem_range.mp hs) (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hh)) ht hq
  exact ⟨_bi l b k (s,c,h,t,q),qa.1,qa.2⟩
end StepBAndDecompC
end A022558Comb
namespace A022558Alg
open PowerSeries
abbrev PSQ:=PowerSeries ℚ
abbrev PSP:=PowerSeries (Polynomial ℚ)
noncomputable def W:PSP:=C Polynomial.X
noncomputable def _i:PSQ →+* PSP:=map Polynomial.C
lemma _p (f:PSQ) (n:ℕ) :
    coeff n (_i f)=Polynomial.C (coeff n f):=by
  simp [_i]
lemma _bC (n:ℕ) :
    coeff n W=if n=0 then Polynomial.X else 0:=by
  simp [W,coeff_C]
lemma _bY:_i X=X:=by
  ext n;simp [_i,coeff_X]
lemma _f {R:Type*} [Semiring R] (f g:PowerSeries R) (n:ℕ) :
    coeff n (f*g) =
      ∑ k ∈ Finset.range (n+1),coeff k f*coeff (n - k) g:=by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j=>coeff i f*coeff j g)]
lemma _s {R:Type*} [Semiring R] (f:PowerSeries R) (n:ℕ) :
    coeff (n+1) (X*f)=coeff n f:=by
  rw [_f,Finset.sum_eq_single 1]
  · simp [coeff_X]
  · intro b _ hb;simp [coeff_X,hb]
  · intro h;simp at h
lemma _C {R:Type*} [Semiring R] (f:PowerSeries R) :
    coeff 0 (X*f)=0:=by
  rw [coeff_zero_eq_constantCoeff,map_mul,constantCoeff_X,zero_mul]
noncomputable def _L {R:Type*} [Semiring R] (f:PowerSeries R):PowerSeries R :=
  mk fun n=>coeff (n+1) f
lemma _2 {R:Type*} [Semiring R] (f:PowerSeries R) (n:ℕ) :
    coeff n (_L f)=coeff (n+1) f :=
  coeff_mk n _
lemma _aE {R:Type*} [Ring R] (f:PowerSeries R) :
    X*_L f=f - C (coeff 0 f):=by
  ext n
  cases n with
  | zero =>
    rw [_C,map_sub,coeff_C];simp
  | succ n =>
    rw [_s,_2,map_sub,coeff_C];simp
lemma _a5 {R:Type*} [Semiring R] {f g:PowerSeries R}
    (h:X*f=X*g):f=g:=by
  ext n;have:=congrArg (coeff (n+1)) h
  rwa [_s,_s] at this
lemma _q (f:PSP) (n:ℕ) :
    coeff n (W*f)=Polynomial.X*coeff n f:=by
  rw [W,coeff_C_mul]
noncomputable def _N (Y:PSQ) (H:PSP):PSQ :=
  mk fun n =>
    ∑ k ∈ Finset.range (n+1),
      coeff (n - k) (Polynomial.aeval Y (coeff k H))
lemma _x (Y:PSQ) (H:PSP) (n:ℕ) :
    coeff n (_N Y H) =
      ∑ k ∈ Finset.range (n+1),
        coeff (n - k) (Polynomial.aeval Y (coeff k H)) :=
  coeff_mk n _
lemma _c3 (Y:PSQ):_N Y 1=1:=by
  ext n;rw [_x]
  cases n with
  | zero=>simp
  | succ n =>
    rw [Finset.sum_range_succ'];simp [coeff_one]
lemma _c5 (Y:PSQ) (H₁ H₂:PSP) :
    _N Y (H₁+H₂)=_N Y H₁+_N Y H₂:=by
  ext n;simp only [_x,map_add,Finset.sum_add_distrib]
lemma _c4 (Y:PSQ) (H₁ H₂:PSP) :
    _N Y (H₁*H₂)=_N Y H₁*_N Y H₂:=by
  ext n;rw [_x,_f]
  simp_rw [_x,_f,map_sum,map_mul,_f]
  have hlhs :
      (∑ k ∈ Finset.range (n+1),
        ∑ i ∈ Finset.range (k+1),
          ∑ a ∈ Finset.range (n - k+1),
            coeff a (Polynomial.aeval Y (coeff i H₁)) *
              coeff (n - k - a) (Polynomial.aeval Y (coeff (k - i) H₂))) =
      ∑ p ∈ (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
          (fun p=>p.1+p.2.1+p.2.2 ≤ n),
        coeff p.2.2 (Polynomial.aeval Y (coeff p.1 H₁)) *
          coeff (n - (p.1+p.2.1) - p.2.2)
            (Polynomial.aeval Y (coeff p.2.1 H₂)):=by
    rw [Finset.sum_sigma',Finset.sum_sigma'];refine Finset.sum_nbij'
      (fun x=>(x.1.2,x.1.1 - x.1.2,x.2))
      (fun y=>⟨⟨y.1+y.2.1,y.1⟩,y.2.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega
    · intro y hy;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hy;rw [Finset.mem_sigma,Finset.mem_sigma];simp only [Finset.mem_range];omega
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;rcases x with ⟨⟨a,b⟩,c⟩;dsimp only at h1 h2 h3 ⊢;have:b+(a - b)=a:=by omega
      simp [this]
    · intro y hy;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hy;rcases y with ⟨a,b,c⟩;dsimp only at hy ⊢;have:a+b - a=b:=by omega
      simp [this]
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;have:x.1.2+(x.1.1 - x.1.2)=x.1.1:=by omega
      rw [this]
  have hrhs :
      (∑ r ∈ Finset.range (n+1),
        (∑ i ∈ Finset.range (r+1),
          coeff (r - i) (Polynomial.aeval Y (coeff i H₁))) *
        (∑ j ∈ Finset.range (n - r+1),
          coeff (n - r - j) (Polynomial.aeval Y (coeff j H₂)))) =
      ∑ p ∈ (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)).filter
          (fun p=>p.1+p.2.1+p.2.2 ≤ n),
        coeff p.2.2 (Polynomial.aeval Y (coeff p.1 H₁)) *
          coeff (n - (p.1+p.2.1) - p.2.2)
            (Polynomial.aeval Y (coeff p.2.1 H₂)):=by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_sigma',Finset.sum_sigma'];refine Finset.sum_nbij'
      (fun x=>(x.1.2,x.2,x.1.1 - x.1.2))
      (fun y=>⟨⟨y.1+y.2.2,y.1⟩,y.2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega
    · intro y hy;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hy;rw [Finset.mem_sigma,Finset.mem_sigma];simp only [Finset.mem_range];omega
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;rcases x with ⟨⟨a,b⟩,c⟩;dsimp only at h1 h2 h3 ⊢;have:b+(a - b)=a:=by omega
      simp [this]
    · intro y hy;simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hy;rcases y with ⟨a,b,c⟩;dsimp only at hy ⊢;have:a+c - a=c:=by omega
      simp [this]
    · intro x hx;rw [Finset.mem_sigma,Finset.mem_sigma] at hx;rcases hx with ⟨⟨h1,h2⟩,h3⟩;simp only [Finset.mem_range] at h1 h2 h3;have:n - x.1.1 - x.2=n - (x.1.2+x.2) - (x.1.1 - x.1.2):=by omega
      rw [this]
  exact hlhs.trans hrhs.symm
noncomputable def _T (Y:PSQ):PSP →+* PSQ where
  toFun:=_N Y
  map_one':=_c3 Y
  map_mul':=_c4 Y
  map_zero':=by ext n;simp [_x]
  map_add':=_c5 Y
lemma _9 (Y:PSQ) (f:PSQ):_T Y (_i f)=f:=by
  ext n;change coeff n (_N Y (_i f))=_;rw [_x];have qa:∀ k ∈ Finset.range (n+1),
      coeff (n - k) (Polynomial.aeval Y (coeff k (_i f))) =
        if k=n then coeff n f else 0:=by
    intro k hk;rw [_p,Polynomial.aeval_C];change coeff (n - k) (C (coeff k f))=_;rw [coeff_C];have hle:k ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);by_cases hkn:k=n
    · subst hkn;simp
    · have hne:n - k≠0:=by omega
      simp [hkn,hne]
  rw [Finset.sum_congr rfl qa,Finset.sum_ite_eq'];simp
lemma _bf (Y:PSQ):_T Y W=Y:=by
  ext n;change coeff n (_N Y W)=_;rw [_x,Finset.sum_range_succ'];simp [_bC]
lemma evalPS_X (Y:PSQ):_T Y X=X:=by
  rw [← _bY,_9]
lemma _cm {Y₁ Y₂:PSQ} {H₁ H₂:PSP} {n:ℕ}
    (h0₁:coeff 0 H₁=1)
    (hH:∀ k ≤ n,coeff k H₁=coeff k H₂)
    (hY:∀ j < n,coeff j Y₁=coeff j Y₂) :
    coeff n (_T Y₁ H₁)=coeff n (_T Y₂ H₂):=by
  change coeff n (_N Y₁ H₁)=coeff n (_N Y₂ H₂);rw [_x,_x];refine Finset.sum_congr rfl fun k hk=>?_;have hkn:k ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);rw [hH k hkn];rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [← hH 0 (Nat.zero_le n),h0₁];simp only [map_one]
  · have hlt:n - k < n:=by omega
    have qa:∀ (p:Polynomial ℚ) (m:ℕ),m < n →
        coeff m (Polynomial.aeval Y₁ p)=coeff m (Polynomial.aeval Y₂ p):=by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        intro m hm;simp only [map_add,ihp m hm,ihq m hm]
      | monomial d a =>
        intro m hm;simp only [Polynomial.aeval_monomial,algebraMap_eq,coeff_C_mul];congr 1
        induction d generalizing m with
        | zero=>simp
        | succ d ihd =>
          rw [pow_succ,pow_succ,_f,_f];refine Finset.sum_congr rfl fun i hi=>?_;have him:i ≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi);rw [ihd i (by omega),hY (m - i) (by omega)]
    exact qa _ (n - k) hlt
lemma _G (H:PSP) (n:ℕ) :
    coeff n (_T 1 H)=(coeff n H).eval 1:=by
  change coeff n (_N 1 H)=_;rw [_x];have qa:∀ k ∈ Finset.range (n+1),
      coeff (n - k) (Polynomial.aeval (1:PSQ) (coeff k H)) =
        if k=n then (coeff n H).eval 1 else 0:=by
    intro k hk;have h1:Polynomial.aeval (1:PSQ) (coeff k H) =
        C ((coeff k H).eval 1):=by
      induction coeff k H using Polynomial.induction_on' with
      | add p q ihp ihq=>simp [ihp,ihq]
      | monomial d a=>simp [Polynomial.eval_monomial]
    rw [h1,coeff_C];have hle:k ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);by_cases hkn:k=n
    · subst hkn;simp
    · have hne:n - k≠0:=by omega
      simp [hkn,hne]
  rw [Finset.sum_congr rfl qa,Finset.sum_ite_eq'];simp
structure _o (H:PSP) (F Y HY:PSQ) (S1 S2 Q:PSP):Prop where
  hF:F=_T 1 H
  hHY:HY=_T Y H
  h0:coeff 0 H=1
  h1:coeff 1 H=Polynomial.X
  h2:coeff 2 H=Polynomial.X ^ 2+Polynomial.X
  h3:coeff 3 H=Polynomial.X ^ 3+2*Polynomial.X ^ 2+3*Polynomial.X
  hY:X*(F - 1)*Y=(F - 1) - X*F
  hS1:(W - 1)*S1=W*H - _i F
  hS2:(_i Y - W)*S2=_i (Y*HY) - W*H
  hQ:(_i Y - 1)*Q=S2 - S1
  hMain:(1 - X*W) *
      (H - (1+X*H+X*((H - 1)*S1+(_L H - W*H - (H - 1))*Q))) =
      X*(W - 1)
lemma _o.F_coeffs {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) :
    coeff 0 F=1∧coeff 1 F=1 ∧
      coeff 2 F=2∧coeff 3 F=6:=by
  rw [w.hF];refine ⟨?_,?_,?_,?_⟩
  · simp [_G,w.h0]
  · simp [_G,w.h1]
  · simp [_G,w.h2];norm_num
  · simp [_G,w.h3];norm_num
lemma _o.Y_coeffs {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) :
    coeff 0 Y=1∧coeff 1 Y=2:=by
  have hF:=w.F_coeffs;have h2:=congrArg (coeff 2) w.hY;rw [mul_assoc,_s,_f] at h2
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    map_sub,coeff_one,_s,Nat.sub_zero,Nat.sub_self,
    ite_true,if_neg (by decide:(1:ℕ)≠0),if_neg (by decide:(2:ℕ)≠0),
    hF.1,hF.2.1,hF.2.2.1] at h2
  have hY0:coeff 0 Y=1:=by linarith
  have h3:=congrArg (coeff 3) w.hY;rw [mul_assoc,_s,_f] at h3
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,
    map_sub,coeff_one,_s,Nat.sub_zero,Nat.sub_self,
    show 2 - 1=1 from rfl,
    ite_true,if_neg (by decide:(1:ℕ)≠0),if_neg (by decide:(2:ℕ)≠0),
    if_neg (by decide:(3:ℕ)≠0),
    hF.1,hF.2.1,hF.2.2.1,hF.2.2.2,hY0] at h3
  exact ⟨hY0,by linarith⟩
lemma _ax:(Polynomial.X - 1:Polynomial ℚ)≠0:=by
  intro h;have:=congrArg (Polynomial.eval 0) h;simp at this
lemma _ae:(1 - Polynomial.X:Polynomial ℚ)≠0:=by
  intro h;have:=congrArg (Polynomial.eval 0) h;simp at this
lemma _o.S1_coeff_eq {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) (k:ℕ) :
    (Polynomial.X - 1)*coeff k S1 =
      Polynomial.X*coeff k H - Polynomial.C (coeff k F):=by
  have h:=congrArg (coeff k) w.hS1;have hL:coeff k ((W - 1)*S1)=(Polynomial.X - 1)*coeff k S1:=by
    rw [sub_mul,one_mul,map_sub,_q];ring
  rw [hL,map_sub,_q,_p] at h;exact h
lemma _o.S1_coeff01 {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) :
    coeff 0 S1=1∧coeff 1 S1=Polynomial.X+1:=by
  have hF:=w.F_coeffs;have h0:=w.S1_coeff_eq 0;rw [w.h0,hF.1,map_one] at h0;have hS10:coeff 0 S1=1 :=
    mul_left_cancel₀ _ax (by linear_combination h0)
  have h1:=w.S1_coeff_eq 1;rw [w.h1,hF.2.1,map_one] at h1;have hS11:coeff 1 S1=Polynomial.X+1 :=
    mul_left_cancel₀ _ax (by linear_combination h1)
  exact ⟨hS10,hS11⟩
lemma _o.S2_coeff01 {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) :
    coeff 0 S2=1∧coeff 1 S2=Polynomial.X+1:=by
  have hY:=w.Y_coeffs;have hHY0:coeff 0 HY=1:=by
    rw [w.hHY];change coeff 0 (_N Y H)=1;simp [_x,w.h0]
  have hHY1:coeff 1 HY=1:=by
    rw [w.hHY];change coeff 1 (_N Y H)=1
    simp only [_x,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
      zero_add,Nat.sub_zero,Nat.sub_self,w.h0,w.h1,map_one,Polynomial.aeval_X,
      coeff_one,if_neg (by decide:(1:ℕ)≠0),hY.1]
  have h0:=congrArg (coeff 0) w.hS2;rw [_f,map_sub,_p,_q,_f] at h0
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    map_sub,_p,_bC,ite_true,w.h0,hY.1,hHY0,mul_one,map_one] at h0
  have hS20:coeff 0 S2=1 :=
    mul_left_cancel₀ _ae (by linear_combination h0)
  have h1:=congrArg (coeff 1) w.hS2;rw [_f,map_sub,_p,_q,_f] at h1
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,map_sub,_p,_bC,ite_true,if_neg (by decide:(1:ℕ)≠0),
    sub_zero,w.h1,hY.1,hY.2,hHY0,hHY1,hS20,mul_one,map_one] at h1
  have hC3:Polynomial.C ((1:ℚ)+2)=Polynomial.C 1+Polynomial.C 2:=map_add _ _ _;rw [hC3,map_one] at h1;have hS21:coeff 1 S2=Polynomial.X+1 :=
    mul_left_cancel₀ _ae (by linear_combination h1)
  exact ⟨hS20,hS21⟩
lemma _o.Q_coeff0 {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) :
    coeff 0 Q=0:=by
  have hY:=w.Y_coeffs;have hS1:=w.S1_coeff01;have hS2:=w.S2_coeff01;have h1:=congrArg (coeff 1) w.hQ;rw [_f] at h1
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,map_sub,_p,coeff_one,ite_true,
    if_neg (by decide:(1:ℕ)≠0),hY.1,hY.2,map_one,sub_self,zero_mul,sub_zero,
    hS2.2,hS1.2] at h1
  have h2ne:(Polynomial.C (2:ℚ))≠0:=by simp
  exact mul_left_cancel₀ h2ne (by simpa using h1)
private lemma _cD
    {H₁ H₂:PSP} {F₁ F₂ Y₁ Y₂ HY₁ HY₂:PSQ} {S1₁ S1₂ S2₁ S2₂ Q₁ Q₂:PSP}
    (w₁:_o H₁ F₁ Y₁ HY₁ S1₁ S2₁ Q₁)
    (w₂:_o H₂ F₂ Y₂ HY₂ S1₂ S2₂ Q₂)
    {n:ℕ} (hn4:4 ≤ n)
    (hF_lt:∀ k < n,coeff k F₁=coeff k F₂) :
    ∀ j ≤ n - 3,coeff j Y₁=coeff j Y₂:=by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ihj =>
    intro hj;have h1:=congrArg (coeff (j+2)) w₁.hY;have h2:=congrArg (coeff (j+2)) w₂.hY;rw [mul_assoc,_s,_f,Finset.sum_range_succ'] at h1 h2;have hF10:coeff 0 (F₁ - 1)=0:=by
      rw [map_sub,coeff_one,if_pos rfl,w₁.F_coeffs.1,sub_self]
    have hF20:coeff 0 (F₂ - 1)=0:=by
      rw [map_sub,coeff_one,if_pos rfl,w₂.F_coeffs.1,sub_self]
    rw [hF10,zero_mul,add_zero,Finset.sum_range_succ'] at h1;rw [hF20,zero_mul,add_zero,Finset.sum_range_succ'] at h2;have hF11:coeff 1 (F₁ - 1)=1:=by
      rw [map_sub,coeff_one,if_neg (by decide),w₁.F_coeffs.2.1,sub_zero]
    have hF21:coeff 1 (F₂ - 1)=1:=by
      rw [map_sub,coeff_one,if_neg (by decide),w₂.F_coeffs.2.1,sub_zero]
    simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,hF11,hF21,one_mul] at h1 h2;have hrhs_eq:coeff (j+2) (F₁ - 1 - X*F₁) =
        coeff (j+2) (F₂ - 1 - X*F₂):=by
      simp only [map_sub,_s];rw [hF_lt (j+2) (by omega),hF_lt (j+1) (by omega)]
    have hsum_eq :
        (∑ x ∈ Finset.range j,coeff (x+2) (F₁ - 1)*coeff (j - 1 - x) Y₁) =
        (∑ x ∈ Finset.range j,coeff (x+2) (F₂ - 1)*coeff (j - 1 - x) Y₂):=by
      refine Finset.sum_congr rfl fun x hx=>?_;have hxj:x < j:=Finset.mem_range.mp hx;simp only [map_sub,coeff_one,if_neg (by omega:x+2≠0),sub_zero];rw [hF_lt (x+2) (by omega),ihj (j - 1 - x) (by omega) (by omega)]
    have h1':(∑ x ∈ Finset.range j,coeff (x+2) (F₁ - 1)*coeff (j - 1 - x) Y₁) +
        coeff j Y₁=coeff (j+2) (F₁ - 1 - X*F₁):=by
      convert h1 using 2
      refine Finset.sum_congr rfl fun x hx=>?_;have hxj:=Finset.mem_range.mp hx;apply congrArg (coeff (x+2) (F₁ - 1)*·);exact congrArg (fun m=>coeff m Y₁) (by omega)
    have h2':(∑ x ∈ Finset.range j,coeff (x+2) (F₂ - 1)*coeff (j - 1 - x) Y₂) +
        coeff j Y₂=coeff (j+2) (F₂ - 1 - X*F₂):=by
      convert h2 using 2
      refine Finset.sum_congr rfl fun x hx=>?_;have hxj:=Finset.mem_range.mp hx;apply congrArg (coeff (x+2) (F₂ - 1)*·);exact congrArg (fun m=>coeff m Y₂) (by omega)
    linarith
private lemma _ct
    {H₁ H₂:PSP} {F₁ F₂ Y₁ Y₂ HY₁ HY₂:PSQ} {S1₁ S1₂ S2₁ S2₂ Q₁ Q₂:PSP}
    (w₁:_o H₁ F₁ Y₁ HY₁ S1₁ S2₁ Q₁)
    (w₂:_o H₂ F₂ Y₂ HY₂ S1₂ S2₂ Q₂)
    {n:ℕ} (hn4:4 ≤ n)
    (ih:∀ k < n,coeff k H₁=coeff k H₂)
    (hY_le:∀ j ≤ n - 3,coeff j Y₁=coeff j Y₂)
    (hHY_le:∀ k ≤ n - 2,coeff k HY₁=coeff k HY₂) :
    ∀ k ≤ n - 2,coeff k S2₁=coeff k S2₂:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk;rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [w₁.S2_coeff01.1,w₂.S2_coeff01.1]
    · have qa:∀ {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP},
          _o H F Y HY S1 S2 Q →
          (_i Y - W)*(S2 - 1)=_i Y*_i (HY - 1) - W*(H - 1):=by
        intro H F Y HY S1 S2 Q w;have:=w.hS2;rw [map_mul] at this;rw [map_sub,map_one];linear_combination this
      have e1:=congrArg (coeff k) (qa w₁);have e2:=congrArg (coeff k) (qa w₂);rw [_f,Finset.sum_range_succ'] at e1 e2;have hc1:coeff 0 (_i Y₁ - W)=1 - Polynomial.X:=by
        rw [map_sub,_p,_bC,if_pos rfl,w₁.Y_coeffs.1,map_one]
      have hc2:coeff 0 (_i Y₂ - W)=1 - Polynomial.X:=by
        rw [map_sub,_p,_bC,if_pos rfl,w₂.Y_coeffs.1,map_one]
      have hs1k:coeff (k - 0) (S2₁ - 1)=coeff k S2₁:=by
        rw [Nat.sub_zero,map_sub,coeff_one,if_neg hkpos.ne',sub_zero]
      have hs2k:coeff (k - 0) (S2₂ - 1)=coeff k S2₂:=by
        rw [Nat.sub_zero,map_sub,coeff_one,if_neg hkpos.ne',sub_zero]
      rw [hc1,hs1k,map_sub] at e1;rw [hc2,hs2k,map_sub] at e2;have qg:coeff 0 (S2₁ - 1)=0:=by
        rw [map_sub,coeff_one,if_pos rfl,w₁.S2_coeff01.1,sub_self]
      have qd:coeff 0 (S2₂ - 1)=0:=by
        rw [map_sub,coeff_one,if_pos rfl,w₂.S2_coeff01.1,sub_self]
      have qb :
          (∑ x ∈ Finset.range k,coeff (x+1) (_i Y₁ - W)*coeff (k - (x+1)) (S2₁ - 1)) =
          (∑ x ∈ Finset.range k,coeff (x+1) (_i Y₂ - W)*coeff (k - (x+1)) (S2₂ - 1)):=by
        refine Finset.sum_congr rfl fun x hx=>?_;have hxk:x < k:=Finset.mem_range.mp hx;rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show x+1 < k+1 by omega)) with hlast | hlt
        · have h0:k - (x+1)=0:=by omega
          rw [h0,qg,qd,mul_zero,mul_zero]
        · simp only [map_sub,_p,_bC,if_neg (by omega:x+1≠0),sub_zero];rw [hY_le (x+1) (by omega),ihk (k - (x+1)) (by omega) (by omega)]
      have qc :
          coeff k (_i Y₁*_i (HY₁ - 1)) - coeff k (W*(H₁ - 1)) =
          coeff k (_i Y₂*_i (HY₂ - 1)) - coeff k (W*(H₂ - 1)):=by
        apply congrArg₂ (· - ·)
        · rw [_f,_f];refine Finset.sum_congr rfl fun j hj=>?_;have hjk:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rcases eq_or_lt_of_le hjk with rfl | hlt
          · have qe:coeff 0 (HY₁ - 1)=0:=by
              rw [map_sub,coeff_one,if_pos rfl,w₁.hHY];change coeff 0 (_N Y₁ H₁) - 1=0;simp [_x,w₁.h0]
            have qf:coeff 0 (HY₂ - 1)=0:=by
              rw [map_sub,coeff_one,if_pos rfl,w₂.hHY];change coeff 0 (_N Y₂ H₂) - 1=0;simp [_x,w₂.h0]
            simp only [Nat.sub_self,_p,qe,qf,map_zero,mul_zero]
          · simp only [_p,map_sub,coeff_one,
              if_neg (by omega:k - j≠0)]
            rw [hY_le j (by omega),hHY_le (k - j) (by omega)]
        · rw [_q,_q,map_sub,map_sub,coeff_one,
            if_neg hkpos.ne',ih k (by omega)]
      rw [qb,qc] at e1;exact mul_left_cancel₀ _ae (by linear_combination e1 - e2)
private lemma _cE
    {H₁ H₂:PSP} {F₁ F₂ Y₁ Y₂ HY₁ HY₂:PSQ} {S1₁ S1₂ S2₁ S2₂ Q₁ Q₂:PSP}
    (w₁:_o H₁ F₁ Y₁ HY₁ S1₁ S2₁ Q₁)
    (w₂:_o H₂ F₂ Y₂ HY₂ S1₂ S2₂ Q₂)
    {n:ℕ} (hn4:4 ≤ n)
    (hY_le:∀ j ≤ n - 3,coeff j Y₁=coeff j Y₂)
    (hS1_le:∀ k ≤ n - 2,coeff k S1₁=coeff k S1₂)
    (hS2_le:∀ k ≤ n - 2,coeff k S2₁=coeff k S2₂) :
    ∀ k ≤ n - 3,coeff k Q₁=coeff k Q₂:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk;rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [w₁.Q_coeff0,w₂.Q_coeff0]
    · have e1:=congrArg (coeff (k+1)) w₁.hQ;have e2:=congrArg (coeff (k+1)) w₂.hQ;rw [_f,Finset.sum_range_succ'] at e1 e2;have hY10:coeff 0 (_i Y₁ - 1)=0:=by
        rw [map_sub,_p,coeff_one,if_pos rfl,w₁.Y_coeffs.1,map_one,sub_self]
      have hY20:coeff 0 (_i Y₂ - 1)=0:=by
        rw [map_sub,_p,coeff_one,if_pos rfl,w₂.Y_coeffs.1,map_one,sub_self]
      rw [hY10,zero_mul,add_zero,Finset.sum_range_succ'] at e1;rw [hY20,zero_mul,add_zero,Finset.sum_range_succ'] at e2;have hY11:coeff 1 (_i Y₁ - 1)=Polynomial.C 2:=by
        rw [map_sub,_p,coeff_one,if_neg (by decide),w₁.Y_coeffs.2,sub_zero]
      have hY21:coeff 1 (_i Y₂ - 1)=Polynomial.C 2:=by
        rw [map_sub,_p,coeff_one,if_neg (by decide),w₂.Y_coeffs.2,sub_zero]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,hY11,hY21] at e1 e2;have qb :
          (∑ x ∈ Finset.range k,coeff (x+2) (_i Y₁ - 1)*coeff (k - 1 - x) Q₁) =
          (∑ x ∈ Finset.range k,coeff (x+2) (_i Y₂ - 1)*coeff (k - 1 - x) Q₂):=by
        refine Finset.sum_congr rfl fun x hx=>?_;have hxk:x < k:=Finset.mem_range.mp hx;rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show x+1 < k+1 by omega)) with hlast | hlt
        · have h0:k - 1 - x=0:=by omega
          rw [h0,w₁.Q_coeff0,w₂.Q_coeff0,mul_zero,mul_zero]
        · simp only [map_sub,_p,coeff_one,
            if_neg (by omega:x+2≠0),sub_zero]
          rw [hY_le (x+2) (by omega),ihk (k - 1 - x) (by omega) (by omega)]
      have qa:coeff (k+1) (S2₁ - S1₁)=coeff (k+1) (S2₂ - S1₂):=by
        rw [map_sub,map_sub,hS2_le (k+1) (by omega),hS1_le (k+1) (by omega)]
      have e1':(∑ x ∈ Finset.range k,coeff (x+2) (_i Y₁ - 1)*coeff (k - 1 - x) Q₁) +
          Polynomial.C 2*coeff k Q₁=coeff (k+1) (S2₁ - S1₁):=by
        convert e1 using 2
        refine Finset.sum_congr rfl fun x hx=>?_;have hxj:=Finset.mem_range.mp hx;apply congrArg (coeff (x+2) (_i Y₁ - 1)*·);exact congrArg (fun m=>coeff m Q₁) (by omega)
      have e2':(∑ x ∈ Finset.range k,coeff (x+2) (_i Y₂ - 1)*coeff (k - 1 - x) Q₂) +
          Polynomial.C 2*coeff k Q₂=coeff (k+1) (S2₂ - S1₂):=by
        convert e2 using 2
        refine Finset.sum_congr rfl fun x hx=>?_;have hxj:=Finset.mem_range.mp hx;apply congrArg (coeff (x+2) (_i Y₂ - 1)*·);exact congrArg (fun m=>coeff m Q₂) (by omega)
      rw [qb,qa] at e1';have h2ne:(Polynomial.C (2:ℚ))≠0:=by simp
      exact mul_left_cancel₀ h2ne (by linear_combination e1' - e2')
private lemma _bN
    {H₁ H₂:PSP} {F₁ F₂ Y₁ Y₂ HY₁ HY₂:PSQ} {S1₁ S1₂ S2₁ S2₂ Q₁ Q₂:PSP}
    (w₁:_o H₁ F₁ Y₁ HY₁ S1₁ S2₁ Q₁)
    (w₂:_o H₂ F₂ Y₂ HY₂ S1₂ S2₂ Q₂)
    {n m:ℕ} (hm:m ≤ n)
    (ih:∀ k < n,coeff k H₁=coeff k H₂)
    (hS1_le:∀ k ≤ n - 2,coeff k S1₁=coeff k S1₂)
    (hQ_le:∀ k ≤ n - 3,coeff k Q₁=coeff k Q₂) :
    coeff m (1+X*H₁ +
        X*((H₁ - 1)*S1₁+(_L H₁ - W*H₁ - (H₁ - 1))*Q₁)) =
    coeff m (1+X*H₂ +
        X*((H₂ - 1)*S1₂+(_L H₂ - W*H₂ - (H₂ - 1))*Q₂)):=by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [map_add,map_add,map_add,map_add,_C,_C,
      _C,_C]
  · obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [map_add,map_add,map_add,map_add,
      _s,_s,_s,_s,
      ih r (by omega)]
    apply congrArg (coeff (r+1) 1+coeff r H₂+·);rw [map_add,map_add];apply congrArg₂ (·+·)
    · rw [_f,_f];refine Finset.sum_congr rfl fun j hj=>?_;have hjr:j ≤ r:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · rw [map_sub,map_sub,coeff_one,if_pos rfl,w₁.h0,w₂.h0,sub_self,zero_mul,zero_mul]
      · rw [map_sub,map_sub,coeff_one,if_neg hjpos.ne',sub_zero,sub_zero,
          ih j (by omega),hS1_le (r - j) (by omega)]
    · rw [_f,_f];refine Finset.sum_congr rfl fun j hj=>?_;have hjr:j ≤ r:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rcases eq_or_lt_of_le hjr with rfl | hlt
      · rw [Nat.sub_self,w₁.Q_coeff0,w₂.Q_coeff0,mul_zero,mul_zero]
      · rcases lt_or_ge j 2 with hj2 | hj2
        · have qa:coeff j (_L H₁ - W*H₁ - (H₁ - 1))=0:=by
            interval_cases j
            · rw [map_sub,map_sub,map_sub,_2,_q,coeff_one,
                if_pos rfl,w₁.h0,w₁.h1];ring
            · rw [map_sub,map_sub,map_sub,_2,_q,coeff_one,
                if_neg (by decide),w₁.h1,w₁.h2];ring
          have qb:coeff j (_L H₂ - W*H₂ - (H₂ - 1))=0:=by
            interval_cases j
            · rw [map_sub,map_sub,map_sub,_2,_q,coeff_one,
                if_pos rfl,w₂.h0,w₂.h1];ring
            · rw [map_sub,map_sub,map_sub,_2,_q,coeff_one,
                if_neg (by decide),w₂.h1,w₂.h2];ring
          rw [qa,qb,zero_mul,zero_mul]
        · rw [map_sub,map_sub,map_sub,map_sub,map_sub,map_sub,_2,_2,
            _q,_q,coeff_one,if_neg (by omega:j≠0),
            ih (j+1) (by omega),ih j (by omega),hQ_le (r - j) (by omega)]
theorem _cC
    {H₁ H₂:PSP} {F₁ F₂ Y₁ Y₂ HY₁ HY₂:PSQ} {S1₁ S1₂ S2₁ S2₂ Q₁ Q₂:PSP}
    (w₁:_o H₁ F₁ Y₁ HY₁ S1₁ S2₁ Q₁)
    (w₂:_o H₂ F₂ Y₂ HY₂ S1₂ S2₂ Q₂) :
    H₁=H₂∧F₁=F₂:=by
  have qi:∀ n:ℕ,coeff n H₁=coeff n H₂:=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n 4 with hn4 | hn4
      · interval_cases n
        · rw [w₁.h0,w₂.h0]
        · rw [w₁.h1,w₂.h1]
        · rw [w₁.h2,w₂.h2]
        · rw [w₁.h3,w₂.h3]
      · have qe:∀ k < n,coeff k F₁=coeff k F₂:=fun k hk=>by
          rw [w₁.hF,w₂.hF,_G,_G,ih k hk]
        have qb:=_cD w₁ w₂ hn4 qe;have qg:∀ k ≤ n - 2,coeff k HY₁=coeff k HY₂:=fun k hk=>by
          rw [w₁.hHY,w₂.hHY];exact _cm w₁.h0 (fun j hj=>ih j (by omega)) (fun j hj=>qb j (by omega))
        have qa:∀ k ≤ n - 2,coeff k S1₁=coeff k S1₂:=fun k hk=>by
          apply mul_left_cancel₀ _ax;rw [w₁.S1_coeff_eq k,w₂.S1_coeff_eq k,ih k (by omega),qe k (by omega)]
        have qh:=_ct w₁ w₂ hn4 ih qb qg;have qf:=_cE w₁ w₂ hn4 qb qa qh;have qd:=_bN w₁ w₂ (Nat.sub_le n 1) ih qa qf;have hG_n:=_bN w₁ w₂ le_rfl ih qa qf;have hm1:=congrArg (coeff n) w₁.hMain
        have hm2:=congrArg (coeff n) w₂.hMain
        have qc:∀ (D:PSP),
            coeff n ((1 - X*W)*D) =
              coeff n D - Polynomial.X*coeff (n - 1) D:=by
          intro D;rw [sub_mul,one_mul,map_sub,mul_assoc];obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0);rw [_s,_q,Nat.succ_sub_one]
        rw [qc] at hm1 hm2;simp only [map_sub] at hm1 hm2;rw [ih (n - 1) (by omega),qd,hG_n] at hm1;linear_combination hm1 - hm2
  have hHeq:H₁=H₂:=ext qi;refine ⟨hHeq,?_⟩;rw [w₁.hF,w₂.hF,hHeq]
private noncomputable def _at {R:Type*} [CommRing R] [Algebra ℚ R]
    (u:PowerSeries R):ℕ→R
  | 0=>1
  | n+1 =>
    algebraMap ℚ R (1 / 2) *
      (-(coeff (n+1) u) -
        ∑ j ∈ (Finset.range n).attach,
          _at u (j.1+1)*_at u (n - j.1))
termination_by n=>n
decreasing_by
  · have:=Finset.mem_range.mp j.2;omega
  · have:=Finset.mem_range.mp j.2;omega
private noncomputable def _aL {R:Type*} [CommRing R] [Algebra ℚ R]
    (u:PowerSeries R):PowerSeries R :=
  mk (_at u)
private lemma _av {R:Type*} [CommRing R] [Algebra ℚ R] (u:PowerSeries R) :
    coeff 0 (_aL u)=1:=by
  rw [_aL,coeff_mk,_at]
private lemma _cK {R:Type*} [CommRing R] [Algebra ℚ R]
    (u:PowerSeries R) (hu0:coeff 0 u=0) :
    (_aL u) ^ 2=1 - u:=by
  rw [pow_two];ext n;rw [_f,map_sub]
  cases n with
  | zero =>
    simp [_av,hu0]
  | succ m =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ']
    simp only [Nat.sub_self,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,_av,
      mul_one,one_mul,coeff_one,if_neg (Nat.succ_ne_zero m),zero_sub]
    have qa:coeff (m+1) (_aL u) =
        algebraMap ℚ R (1 / 2) *
          (-(coeff (m+1) u) -
            ∑ j ∈ Finset.range m,
              coeff (j+1) (_aL u)*coeff (m - j) (_aL u)):=by
      rw [_aL,coeff_mk,_at];congr 2
      rw [Finset.sum_attach (Finset.range m)
        (fun j=>_at u (j+1)*_at u (m - j))]
      refine Finset.sum_congr rfl fun j _=>?_;rw [coeff_mk,coeff_mk]
    have htwo:(2:R)*algebraMap ℚ R (1 / 2)=1:=by
      rw [show (2:R)=algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm,← map_mul];norm_num
    set S:=∑ j ∈ Finset.range m,
      coeff (j+1) (_aL u)*coeff (m - j) (_aL u)
    set c:=coeff (m+1) (_aL u);have h2c:(2:R)*c=-(coeff (m+1) u) - S:=by
      calc (2:R)*c=(2:R)*algebraMap ℚ R (1 / 2)*(-(coeff (m+1) u) - S):=by
            rw [qa];ring
        _=-(coeff (m+1) u) - S:=by rw [htwo,one_mul]
    linear_combination h2c
private noncomputable def _X {R:Type*} [CommRing R] (f:PowerSeries R)
    (hf:IsUnit (constantCoeff f)):PowerSeries R :=
  ((isUnit_iff_constantCoeff.mpr hf).unit⁻¹:(PowerSeries R)ˣ).val
private lemma _U {R:Type*} [CommRing R] (f:PowerSeries R)
    (hf:IsUnit (constantCoeff f)):f*_X f hf=1 :=
  (isUnit_iff_constantCoeff.mpr hf).mul_val_inv
private lemma _J {R:Type*} [CommRing R] {u a b:PowerSeries R}
    (hu:IsUnit (constantCoeff u)) (h:u*a=u*b):a=b :=
  (isUnit_iff_constantCoeff.mpr hu).mul_left_cancel h
private lemma _ad {R:Type*} [CommRing R] {u v:PowerSeries R}
    (hu:IsUnit (constantCoeff u)) (hv:IsUnit (constantCoeff v)) :
    IsUnit (constantCoeff (u*v)):=by
  rw [map_mul];exact hu.mul hv
private lemma _bn {R:Type*} [CommRing R] {u:PowerSeries R}
    (hu:IsUnit (constantCoeff u)) (k:ℕ) :
    IsUnit (constantCoeff (u ^ k)):=by
  rw [map_pow];exact hu.pow k
private lemma _cc {c:ℚ} (hc:c≠0):IsUnit (Polynomial.C c) :=
  isUnit_iff_exists_inv.mpr ⟨Polynomial.C c⁻¹,by rw [← map_mul,mul_inv_cancel₀ hc,map_one]⟩
private lemma _B {R:Type*} [CommRing R] [IsDomain R]
    {u a b:PowerSeries R} (hu:coeff 0 u≠0) (h:u*a=u*b):a=b:=by
  suffices h0:a - b=0 from sub_eq_zero.mp h0;have hmul:u*(a - b)=0:=by linear_combination h
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn:=congrArg (coeff n) hmul;rw [_f,map_zero,Finset.sum_range_succ'] at hn;simp only [Nat.sub_zero] at hn
    have hsum:(∑ k ∈ Finset.range n,
        coeff (k+1) u*coeff (n - (k+1)) (a - b))=0:=by
      refine Finset.sum_eq_zero fun k hk=>?_;have hkn:=Finset.mem_range.mp hk;rw [ih (n - (k+1)) (by omega),map_zero,mul_zero]
    rw [hsum,zero_add] at hn;rw [map_zero];exact (mul_eq_zero.mp hn).resolve_left hu
private lemma _cV {a b:PSP} (h:W*a=W*b):a=b :=
  _B (by simp [W]) h
private lemma _aZ (f:PSP) (n:ℕ) :
    coeff n (_T 0 f)=(coeff n f).coeff 0:=by
  change coeff n (_N 0 f)=(coeff n f).coeff 0;rw [_x];have qa:∀ p:Polynomial ℚ,Polynomial.aeval (0:PSQ) p=C (p.coeff 0):=by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq=>rw [map_add,hp,hq,Polynomial.coeff_add,map_add]
    | monomial k c =>
      cases k with
      | zero=>simp
      | succ m =>
        rw [Polynomial.aeval_monomial,zero_pow (Nat.succ_ne_zero m),mul_zero,
          Polynomial.coeff_monomial,if_neg (Nat.succ_ne_zero m),map_zero]
  rw [Finset.sum_eq_single n]
  · rw [qa,Nat.sub_self,coeff_C,if_pos rfl]
  · intro k hk hne;have hkn:k ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk);rw [qa,coeff_C,if_neg (by omega)]
  · intro h;simp at h
private noncomputable def divW (f:PSP):PSP :=
  mk fun n=>(coeff n f).divX
private lemma _dE {f:PSP} (h0:_T 0 f=0):W*divW f=f:=by
  apply ext;intro n;rw [_q,divW,coeff_mk];have qa:(coeff n f).coeff 0=0:=by
    rw [← _aZ f n,h0,map_zero]
  have hdiv:=Polynomial.X_mul_divX_add (coeff n f);rw [qa,map_zero,add_zero] at hdiv;exact hdiv
private lemma _bO {a b:PSQ} (hsq:a ^ 2=b ^ 2)
    (hc:coeff 0 a=coeff 0 b) (hne:coeff 0 a≠0) :
    a=b:=by
  have hfac:(a+b)*(a - b)=0:=by linear_combination hsq
  have qa:coeff 0 (a+b)≠0:=by
    rw [map_add,← hc];intro h;apply hne;linarith
  exact sub_eq_zero.mp (_B qa (by simpa using hfac))
private noncomputable def s8:PSQ:=_aL (8*X)
private lemma _dM:coeff 0 s8=1:=_av _
private lemma s8_sq:s8 ^ 2=1 - 8*X :=
  _cK _ (by
    rw [show (8:PSQ)*X=C 8*X from by
      rw [(map_ofNat C 8).symm],
      coeff_C_mul,coeff_zero_X,mul_zero])
private noncomputable def _F:PSQ:=C (1 / 2:ℚ)*(1 - s8)
private lemma _b6:coeff 0 _F=0:=by
  rw [_F,coeff_C_mul,map_sub,coeff_one,if_pos rfl,_dM];norm_num
private lemma _aw:constantCoeff _F=0:=by
  rw [← coeff_zero_eq_constantCoeff];exact _b6
private lemma _cb:_F*(1 - _F)=2*X:=by
  have h1:1 - 2*_F=s8:=by
    unfold _F;rw [show (2:PSQ)=C 2 from (map_ofNat C 2).symm]
    calc 1 - C (2:ℚ)*(C (1 / 2:ℚ)*(1 - s8))
        = 1 - C (2*(1 / 2:ℚ))*(1 - s8):=by rw [← mul_assoc,← map_mul]
      _=s8:=by norm_num
  have h2:(1 - 2*_F) ^ 2=1 - 8*X:=by rw [h1,s8_sq]
  have h4:(4:PSQ)*(_F*(1 - _F) - 2*X)=0:=by linear_combination -h2
  have h4ne:coeff 0 (4:PSQ)≠0:=by
    rw [coeff_zero_eq_constantCoeff,map_ofNat];norm_num
  exact sub_eq_zero.mp (_B h4ne (by simpa using h4))
private lemma _cJ :
    coeff 0 _F=0 ∧
    coeff 1 _F=2 ∧
    coeff 2 _F=4 ∧
    coeff 3 _F=16:=by
  have h0:=_b6;have hq:=_cb;have h2X:∀ k:ℕ,coeff k ((2:PSQ)*X)=if k=1 then 2 else 0:=by
    intro k
    rw [show (2:PSQ)*X=C 2*X from
      by rw [(map_ofNat C 2).symm],
      coeff_C_mul,coeff_X]
    split_ifs <;> norm_num
  have h1:=congrArg (coeff 1) hq;rw [_f,h2X 1] at h1
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,map_sub,coeff_one,ite_true,if_neg (by decide:(1:ℕ)≠0),
    h0,sub_zero,zero_mul,mul_one] at h1
  have h1':coeff 1 _F=2:=by linarith
  have h2:=congrArg (coeff 2) hq;rw [_f,h2X 2] at h2
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,map_sub,coeff_one,ite_true,if_neg (by decide:(1:ℕ)≠0),
    if_neg (by decide:(2:ℕ)≠0),if_neg (by decide:(2:ℕ)≠1),
    h0,h1',sub_zero,zero_mul,mul_one] at h2
  have h2':coeff 2 _F=4:=by linarith
  have h3:=congrArg (coeff 3) hq;rw [_f,h2X 3] at h3
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,map_sub,coeff_one,ite_true,if_neg (by decide:(1:ℕ)≠0),
    if_neg (by decide:(2:ℕ)≠0),if_neg (by decide:(3:ℕ)≠0),
    if_neg (by decide:(3:ℕ)≠1),h0,h1',h2',sub_zero,zero_mul,mul_one] at h3
  have h3':coeff 3 _F=16:=by linarith
  exact ⟨h0,h1',h2',h3'⟩
private noncomputable def tL:PSP:=_i _F
private lemma tL_quad:tL*(1 - tL)=2*X:=by
  have h:=congrArg _i _cb;simp only [map_mul,map_sub,map_one,map_ofNat,_bY] at h;exact h
private lemma _dK:coeff 0 tL=0:=by
  simp [tL,_p,_b6]
private lemma _bX:constantCoeff tL=0:=by
  rw [← coeff_zero_eq_constantCoeff];exact _dK
private noncomputable def _aA:PSQ:=(_F - 2) ^ 3
private noncomputable def _aV:PSQ:=_F - 1
private noncomputable def _cM:PSQ:=3*_F - 2
private noncomputable def d_q:PSQ:=_F ^ 2 - 6*_F+4
private noncomputable def d_w:PSP:=tL ^ 2*W - tL*W+2
private lemma _cn:constantCoeff _aA=-8:=by
  simp only [_aA,map_pow,map_sub,map_ofNat,_aw];norm_num
private lemma _co:constantCoeff _aV=-1:=by
  simp only [_aV,map_sub,map_one,_aw];norm_num
private lemma _dn:constantCoeff _cM=-2:=by
  simp only [_cM,map_sub,map_mul,map_ofNat,_aw];norm_num
private lemma _bQ:constantCoeff d_q=4:=by
  simp only [d_q,map_add,map_sub,map_mul,map_pow,map_ofNat,_aw];norm_num
private lemma _bP:constantCoeff d_w=Polynomial.C (2:ℚ):=by
  simp only [d_w,map_add,map_sub,map_mul,map_pow,map_ofNat,_bX,
    zero_pow (by decide:2≠0),zero_mul,sub_zero,zero_add]
private lemma _O:IsUnit (constantCoeff _aA):=by
  rw [_cn];norm_num
private lemma _ac:IsUnit (constantCoeff _aV):=by
  rw [_co];norm_num
private lemma _bt:IsUnit (constantCoeff _cM):=by
  rw [_dn];norm_num
private lemma _af:IsUnit (constantCoeff d_q):=by
  rw [_bQ];norm_num
private lemma _aN:IsUnit (constantCoeff d_w):=by
  rw [_bP];exact _cc (by norm_num)
private lemma _aD {f:PSQ} (hf:IsUnit (constantCoeff f)) :
    IsUnit (constantCoeff (_i f)):=by
  rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff];exact hf.map Polynomial.C
private noncomputable def _dI:PSP:=(tL - 1)*(tL*W+2*tL - 2)*d_w
private lemma _dv:coeff 0 _dI=Polynomial.C 4:=by
  rw [coeff_zero_eq_constantCoeff]
  simp only [_dI,map_mul,map_sub,map_add,map_one,map_ofNat,_bX,_bP,
    zero_mul,zero_add,zero_sub]
  ring
private noncomputable def u_R:PSP:=1 - C (Polynomial.C (1 / 4:ℚ))*_dI
private lemma _dA:coeff 0 u_R=0:=by
  rw [u_R,map_sub,coeff_one,if_pos rfl,coeff_C_mul,_dv,
    ← map_mul]
  norm_num
private noncomputable def _aX:PSP:=C (Polynomial.C (2:ℚ))*_aL u_R
private lemma _aF:coeff 0 _aX=Polynomial.C 2:=by
  simp [_aX,_av]
private lemma _bI:_aX ^ 2=_dI:=by
  unfold _aX;rw [mul_pow,_cK u_R _dA,u_R];have h4:C (Polynomial.C (2:ℚ)) ^ 2=C (Polynomial.C (4:ℚ)):=by
    rw [← map_pow,← map_pow];norm_num
  rw [h4,mul_sub,mul_one,mul_sub,mul_one,← mul_assoc,← map_mul,← map_mul];norm_num
private noncomputable def _am:PSQ:=8*(_F - 1)*_X _aA _O
private noncomputable def _v:PSQ :=
  2*(3*_F - 2)*_X _aV _ac*_X d_q _af
private noncomputable def _ba:PSQ :=
  (_F ^ 7 - 19*_F ^ 6+132*_F ^ 5 - 404*_F ^ 4 +
    672*_F ^ 3 - 640*_F ^ 2+320*_F - 64) *
    _X _aA _O*_X _aV _ac*_X _cM _bt*_X d_q _af
private noncomputable def R_Y:PSQ :=
  4*(1 - _F)*(_F ^ 2 - 4*_F+2)*_X d_q _af
private lemma _ch:_aA*_am=8*(_F - 1):=by
  unfold _am
  calc _aA*(8*(_F - 1)*_X _aA _O)
      = 8*(_F - 1)*(_aA*_X _aA _O):=by ring
    _=8*(_F - 1):=by rw [_U,mul_one]
private lemma _a8:_aV*d_q*_v=2*(3*_F - 2):=by
  unfold _v
  calc _aV*d_q*(2*(3*_F - 2)*_X _aV _ac*_X d_q _af)
      = 2*(3*_F - 2)*(_aV*_X _aV _ac)*(d_q*_X d_q _af):=by ring
    _=2*(3*_F - 2):=by rw [_U,_U,mul_one,mul_one]
private lemma _c2 :
    _aA*_aV*_cM*d_q*_ba =
      _F ^ 7 - 19*_F ^ 6+132*_F ^ 5 - 404*_F ^ 4 +
        672*_F ^ 3 - 640*_F ^ 2+320*_F - 64:=by
  unfold _ba;set N:=_F ^ 7 - 19*_F ^ 6+132*_F ^ 5 - 404*_F ^ 4 +
    672*_F ^ 3 - 640*_F ^ 2+320*_F - 64
  calc _aA*_aV*_cM*d_q *
        (N*_X _aA _O*_X _aV _ac*_X _cM _bt*_X d_q _af)
      = N*(_aA*_X _aA _O)*(_aV*_X _aV _ac) *
          (_cM*_X _cM _bt)*(d_q*_X d_q _af):=by ring
    _=N:=by rw [_U,_U,_U,_U];ring
private lemma _cx :
    _aA*(_aV*d_q) ^ 2*(_v*_ba) =
      2*(_F ^ 7 - 19*_F ^ 6+132*_F ^ 5 - 404*_F ^ 4 +
        672*_F ^ 3 - 640*_F ^ 2+320*_F - 64):=by
  apply _J _bt;have hY:=_a8;have hHY:=_c2;dsimp only [_cM] at hHY ⊢;linear_combination (_aV*d_q*_v)*hHY +
    (_F ^ 7 - 19*_F ^ 6+132*_F ^ 5 - 404*_F ^ 4 +
      672*_F ^ 3 - 640*_F ^ 2+320*_F - 64)*hY
private lemma _dp:d_q*R_Y=4*(1 - _F)*(_F ^ 2 - 4*_F+2):=by
  unfold R_Y
  calc d_q*(4*(1 - _F)*(_F ^ 2 - 4*_F+2)*_X d_q _af)
      = 4*(1 - _F)*(_F ^ 2 - 4*_F+2)*(d_q*_X d_q _af):=by ring
    _=4*(1 - _F)*(_F ^ 2 - 4*_F+2):=by rw [_U,mul_one]
private lemma _dF:coeff 0 R_Y=2:=by
  have h:=congrArg (coeff 0) _dp
  rw [coeff_zero_eq_constantCoeff,map_mul,_bQ,
    ← coeff_zero_eq_constantCoeff] at h
  have hr:coeff 0 (4*(1 - _F)*(_F ^ 2 - 4*_F+2))=8:=by
    rw [coeff_zero_eq_constantCoeff];simp only [map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,_aw];norm_num
  rw [hr] at h;linarith
private lemma _aW:coeff 0 _v=1∧coeff 1 _v=2:=by
  have h0:=congrArg (coeff 0) _a8;have h1:=congrArg (coeff 1) _a8;have ht:=_cJ;have hd0:coeff 0 (_aV*d_q)=-4:=by
    rw [coeff_zero_eq_constantCoeff,map_mul,_co,_bQ];norm_num
  have hd1:coeff 1 (_aV*d_q)=20:=by
    have hexp:_aV*d_q=_F ^ 3 - 7*_F ^ 2+10*_F - 4:=by
      dsimp only [_aV,d_q];ring
    rw [hexp];have ht2:coeff 1 (_F ^ 2)=0:=by
      rw [pow_two,_f];simp [Finset.sum_range_succ,ht.1]
    have ht3:coeff 1 (_F ^ 3)=0:=by
      have ht20:coeff 0 (_F ^ 2)=0:=by
        rw [coeff_zero_eq_constantCoeff,map_pow,_aw];norm_num
      rw [show _F ^ 3=_F*_F ^ 2 from by ring,_f];simp [Finset.sum_range_succ,ht.1,ht20,ht2]
    have h7:coeff 1 ((7:PSQ)*_F ^ 2)=0:=by
      rw [show (7:PSQ)*_F ^ 2=C 7*_F ^ 2 from by
        rw [(map_ofNat C 7).symm],
        coeff_C_mul,ht2,mul_zero]
    have h10:coeff 1 ((10:PSQ)*_F)=20:=by
      rw [show (10:PSQ)*_F=C 10*_F from by
        rw [(map_ofNat C 10).symm],
        coeff_C_mul,ht.2.1];norm_num
    have h4:coeff 1 (4:PSQ)=0:=by
      rw [show (4:PSQ)=C 4 from (map_ofNat C 4).symm,
        coeff_C,if_neg (by decide)]
    rw [map_sub,map_add,map_sub,ht3,h7,h10,h4];ring
  rw [coeff_zero_eq_constantCoeff,map_mul,← coeff_zero_eq_constantCoeff,
    hd0] at h0
  have hr0:coeff 0 (2*(3*_F - 2))=-4:=by
    rw [coeff_zero_eq_constantCoeff];simp only [map_mul,map_sub,map_ofNat,_aw];norm_num
  rw [hr0] at h0;have hY0:coeff 0 _v=1:=by linarith
  rw [_f] at h1
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
    Nat.sub_self,hd0,hd1,hY0] at h1
  have hr1:coeff 1 (2*(3*_F - 2))=12:=by
    rw [show (2:PSQ)*(3*_F - 2)=C 6*_F - C 4 from by
      have h6:(6:PSQ)=C 6:=(map_ofNat C 6).symm;have h4:(4:PSQ)=C 4:=(map_ofNat C 4).symm
      rw [← h6,← h4];ring]
    rw [map_sub,coeff_C_mul,coeff_C,if_neg (by decide),ht.2.1];norm_num
  rw [hr1] at h1;exact ⟨hY0,by linarith⟩
private lemma _ck:_T 0 _aX=2*(1 - _F):=by
  apply _bO
  · rw [← map_pow,_bI]
    simp only [_dI,d_w,tL,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
      _9,_bf]
    ring
  · have h0:coeff 0 (_T 0 _aX)=2:=by
      rw [_aZ,_aF];simp
    have h1:coeff 0 (2*(1 - _F))=2:=by
      rw [coeff_zero_eq_constantCoeff];simp only [map_mul,map_sub,map_one,map_ofNat,_aw];norm_num
    rw [h0,h1]
  · rw [_aZ,_aF];simp
private lemma _cU:_T _v _aX=R_Y:=by
  apply _bO
  · rw [← map_pow,_bI];apply _J (_ad (_bn _ac 2) (_bn _af 2))
    simp only [_dI,d_w,tL,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
      _9,_bf]
    have hLHS:_aV ^ 2*d_q ^ 2 *
        ((_F - 1)*(_F*_v+2*_F - 2)*(_F ^ 2*_v - _F*_v+2)) =
        (_F - 1)*(_F*(_aV*d_q*_v)+(2*_F - 2)*(_aV*d_q)) *
          ((_F ^ 2 - _F)*(_aV*d_q*_v)+2*(_aV*d_q)):=by ring
    have hRHS:_aV ^ 2*d_q ^ 2*R_Y ^ 2=_aV ^ 2*(d_q*R_Y) ^ 2:=by ring
    rw [hLHS,hRHS,_a8,_dp];dsimp only [_aV,d_q];ring
  · have h0:coeff 0 (_T _v _aX)=2:=by
      change coeff 0 (_N _v _aX)=2;simp [_x,_aF]
    rw [h0,_dF]
  · change coeff 0 (_N _v _aX)≠0;simp [_x,_aF]
private noncomputable def _bA:PSP :=
  4*(tL - 1)*(W ^ 2+1)*d_w - 4*(W - 1)*(tL*W - W+1)*_aX
private lemma _cl:_T 0 _bA=0:=by
  unfold _bA
  simp only [d_w,tL,map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,
    _9,_bf,_ck]
  ring
private noncomputable def _V:PSP :=
  divW _bA*_i (_X _aA _O)*_X d_w _aN
private lemma _bz:W*_i _aA*d_w*_V=_bA:=by
  unfold _V
  calc W*_i _aA*d_w*(divW _bA*_i (_X _aA _O)*_X d_w _aN)
      = (W*divW _bA)*_i (_aA*_X _aA _O)*(d_w*_X d_w _aN):=by
          rw [map_mul];ring
    _=_bA:=by rw [_dE _cl,_U,map_one,_U];ring
private noncomputable def _b4:PSP :=
  4*(tL - 1)*(W+1)*d_w - 4*(tL*W - W+1)*_aX
private noncomputable def _aB:PSP :=
  _b4*_i (_X _aA _O)*_X d_w _aN
private lemma _cu:_i _aA*d_w*_aB=_b4:=by
  unfold _aB
  calc _i _aA*d_w*(_b4*_i (_X _aA _O)*_X d_w _aN)
      = _b4*_i (_aA*_X _aA _O)*(d_w*_X d_w _aN):=by
          rw [map_mul];ring
    _=_b4:=by rw [_U,map_one,_U];ring
private noncomputable def _dl:PSP :=
  _i d_q*_aX+4*(1 - tL)*(tL ^ 2 - 4*tL+2)
private lemma _cp:constantCoeff _dl=Polynomial.C (16:ℚ):=by
  have hq:constantCoeff (_i d_q)=Polynomial.C 4:=by
    rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff,
      _bQ]
  have hR:constantCoeff _aX=Polynomial.C 2:=by
    rw [← coeff_zero_eq_constantCoeff];exact _aF
  simp only [_dl,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,hq,hR,_bX];ring
private lemma _cf:IsUnit (constantCoeff _dl):=by
  rw [_cp];exact _cc (by norm_num)
private noncomputable def S2_P1:PSP :=
  2*(2*W ^ 2*tL ^ 6 - 18*W ^ 2*tL ^ 5+50*W ^ 2*tL ^ 4 - 62*W ^ 2*tL ^ 3 +
    36*W ^ 2*tL ^ 2 - 8*W ^ 2*tL +
    8*W*tL ^ 5 - 40*W*tL ^ 4+72*W*tL ^ 3 - 56*W*tL ^ 2+16*W*tL +
    tL ^ 6 - 13*tL ^ 5+64*tL ^ 4 - 146*tL ^ 3+180*tL ^ 2 - 120*tL+32)
private noncomputable def S2_P2:PSP :=
  -4*tL*(W - 1)*(tL - 1) ^ 2*(W*tL - W+1) *
    (W*tL ^ 3 - 6*W*tL ^ 2+4*W*tL+2*tL ^ 3 - 14*tL ^ 2+28*tL - 16)
private noncomputable def _cy:PSP :=
  S2_P1*_dl+S2_P2*_i _aV*_i d_q
private noncomputable def _be:PSP :=
  _cy*_i (_X _aA _O)*_i (_X _aV _ac) *
    _i (_X d_q _af)*_X d_w _aN*_X _dl _cf
private lemma _c0 :
    _i _aA*_i _aV*_i d_q*d_w*_dl*_be=_cy:=by
  unfold _be
  calc _i _aA*_i _aV*_i d_q*d_w*_dl *
        (_cy*_i (_X _aA _O)*_i (_X _aV _ac) *
          _i (_X d_q _af)*_X d_w _aN*_X _dl _cf)
      = _cy*_i (_aA*_X _aA _O)*_i (_aV*_X _aV _ac) *
          _i (d_q*_X d_q _af)*(d_w*_X d_w _aN) *
          (_dl*_X _dl _cf):=by
          simp only [map_mul];ring
    _=_cy:=by
          rw [_U,_U,_U,_U,_U,map_one];ring
private lemma _c9:coeff 0 _aB=1:=by
  have h:=congrArg (coeff 0) _cu;rw [coeff_zero_eq_constantCoeff,map_mul,map_mul] at h;have hd2:constantCoeff (_i _aA)=Polynomial.C (-8:ℚ):=by
    rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff,
      _cn]
  have hn:coeff 0 _b4=Polynomial.C (-16:ℚ):=by
    rw [coeff_zero_eq_constantCoeff];have hR:constantCoeff _aX=Polynomial.C 2:=by
      rw [← coeff_zero_eq_constantCoeff];exact _aF
    simp only [_b4,map_sub,map_mul,map_add,map_one,map_ofNat,_bX,_bP,hR,W,
      constantCoeff_C]
    rw [map_neg,map_ofNat Polynomial.C 16];ring
  rw [hd2,_bP,← coeff_zero_eq_constantCoeff,hn] at h;have h16:(Polynomial.C (-16:ℚ))≠0:=by simp
  apply mul_left_cancel₀ h16;have hmul:Polynomial.C (-8:ℚ)*Polynomial.C (2:ℚ)=Polynomial.C (-16:ℚ):=by
    rw [← map_mul];norm_num
  rw [hmul] at h
  simpa using h
private lemma _c8:coeff 0 _be=1:=by
  have h:=congrArg (coeff 0) _c0;rw [coeff_zero_eq_constantCoeff] at h;simp only [map_mul] at h;have hd2:constantCoeff (_i _aA)=Polynomial.C (-8:ℚ):=by
    rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff,
      _cn]
  have hd1:constantCoeff (_i _aV)=Polynomial.C (-1:ℚ):=by
    rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff,
      _co]
  have hdq:constantCoeff (_i d_q)=Polynomial.C (4:ℚ):=by
    rw [← coeff_zero_eq_constantCoeff,_p,coeff_zero_eq_constantCoeff,
      _bQ]
  have hn:coeff 0 _cy=Polynomial.C (1024:ℚ):=by
    rw [coeff_zero_eq_constantCoeff];have hP1:constantCoeff S2_P1=Polynomial.C (64:ℚ):=by
      simp only [S2_P1,map_add,map_sub,map_mul,map_pow,map_ofNat,_bX];ring
    have hP2:constantCoeff S2_P2=0:=by
      simp only [S2_P2,map_mul,map_neg,_bX,mul_zero,zero_mul]
    rw [_cy,map_add,map_mul,map_mul,map_mul,hP1,hP2,_cp,zero_mul,zero_mul,
      add_zero,← map_mul]
    norm_num
  rw [hd2,hd1,hdq,_bP,_cp,← coeff_zero_eq_constantCoeff,hn] at h;have qa:(Polynomial.C (1024:ℚ))≠0:=by simp
  apply mul_left_cancel₀ qa;have hmul:Polynomial.C (-8:ℚ)*Polynomial.C (-1:ℚ)*Polynomial.C (4:ℚ) *
      Polynomial.C (2:ℚ)*Polynomial.C (16:ℚ)=Polynomial.C (1024:ℚ):=by
    simp only [← map_mul];norm_num
  rw [hmul] at h
  simpa using h
private lemma _ak:IsUnit (constantCoeff (_L (_v - 1))):=by
  rw [← coeff_zero_eq_constantCoeff,_2,map_sub,coeff_one,
    if_neg (by decide),sub_zero,_aW.2]
  norm_num
private noncomputable def _da:PSP :=
  _L (_be - _aB)*_i (_X (_L (_v - 1)) _ak)
private lemma _dy:(_i _v - 1)*_da=_be - _aB:=by
  have hY:_v - 1=X*_L (_v - 1):=by
    have h:=_aE (_v - 1);have h0:coeff 0 (_v - 1)=0:=by
      rw [map_sub,coeff_one,if_pos rfl,_aW.1,sub_self]
    rw [h0,map_zero,sub_zero] at h;exact h.symm
  have hYL:_i _v - 1=X*_i (_L (_v - 1)):=by
    have:=congrArg _i hY
    simpa [_bY] using this
  have hS:X*_L (_be - _aB)=_be - _aB:=by
    have h:=_aE (_be - _aB);have h0:coeff 0 (_be - _aB)=0:=by
      rw [map_sub,_c8,_c9,sub_self]
    rw [h0,map_zero,sub_zero] at h;exact h
  unfold _da;rw [hYL]
  calc X*_i (_L (_v - 1)) *
        (_L (_be - _aB)*_i (_X (_L (_v - 1)) _ak))
      = X*_L (_be - _aB) *
          _i (_L (_v - 1)*_X (_L (_v - 1)) _ak):=by
          rw [map_mul];ring
    _=_be - _aB:=by rw [_U,map_one,mul_one,hS]
private lemma _dt:_T 1 _V=_am:=by
  have h:=congrArg (_T 1) _bz;have qb:IsUnit (constantCoeff (_T 1 d_w)):=by
    have qa:constantCoeff (_T 1 d_w)=2:=by
      simp only [d_w,tL,map_add,map_sub,map_mul,map_pow,map_ofNat,_9,_bf,
        _aw];ring
    rw [qa];norm_num
  apply _J (_ad _O qb)
  simp only [_bA,d_w,tL,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
    _9,_bf] at h ⊢
  have hF:=_ch;linear_combination h - (_F ^ 2 - _F+2)*hF
private lemma _ds:_T _v _V=_ba:=by
  have h:=congrArg (_T _v) _bz;have hY0:constantCoeff _v=1:=by
    rw [← coeff_zero_eq_constantCoeff];exact _aW.1
  have hdwY:IsUnit (constantCoeff (_T _v d_w)):=by
    have qb:constantCoeff (_T _v d_w)=2:=by
      simp only [d_w,tL,map_add,map_sub,map_mul,map_pow,map_ofNat,_9,_bf,
        _aw,hY0];ring
    rw [qb];norm_num
  have qa:IsUnit (constantCoeff _v):=by rw [hY0];exact isUnit_one
  apply _J
    (_ad qa (_ad _O (_ad hdwY
      (_ad _ac (_ad _bt _af)))))
  apply _J (_bn (_ad _ac _af) 2)
  simp only [_bA,d_w,tL,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,
    _9,_bf,_cU] at h ⊢
  have hY:=_a8;have hHY:=_c2;have hRY:=_dp;dsimp only [_aV,_cM,d_q] at hY hHY hRY ⊢;have hA:=congrArg ((_F - 1) ^ 3*(_F ^ 2 - 6*_F+4) ^ 3*(3*_F - 2)*·) h;set C:=(_F - 1)*(_F ^ 2 - 6*_F+4);have hY':C*_v=2*(3*_F - 2):=hY;have hLHS:((_F - 1)*(_F ^ 2 - 6*_F+4)) ^ 2 *
      (_v*(_aA*((_F ^ 2*_v - _F*_v+2) *
        ((_F - 1)*((3*_F - 2)*(_F ^ 2 - 6*_F+4)))))*_T _v _V) =
      (_F - 1) ^ 3*(_F ^ 2 - 6*_F+4) ^ 3*(3*_F - 2) *
      (4*(_F - 1)*(_v ^ 2+1)*(_F ^ 2*_v - _F*_v+2) -
        4*(_v - 1)*(_F*_v - _v+1)*R_Y):=by
    linear_combination hA
  rw [hLHS]
  have h1:C ^ 3*(4*(_F - 1)*(_v ^ 2+1)*(_F ^ 2*_v - _F*_v+2) -
      4*(_v - 1)*(_F*_v - _v+1)*R_Y) =
      4*(_F - 1)*((C*_v) ^ 2+C ^ 2)*(_F ^ 2*(C*_v) - _F*(C*_v)+2*C) -
      4*(_F - 1)*(C*_v - C)*(_F*(C*_v) - (C*_v)+C)*((_F ^ 2 - 6*_F+4)*R_Y):=by
    dsimp only [C];ring
  have h2:((_F - 1)*(_F ^ 2 - 6*_F+4)) ^ 2 *
      (_v*(_aA*((_F ^ 2*_v - _F*_v+2) *
        ((_F - 1)*((3*_F - 2)*(_F ^ 2 - 6*_F+4)))))*_ba) =
      (C*_v)*(_F ^ 2*(C*_v) - _F*(C*_v)+2*C) *
        (_aA*(_F - 1)*(3*_F - 2)*(_F ^ 2 - 6*_F+4)*_ba):=by
    dsimp only [C];ring
  have h1':(_F - 1) ^ 3*(_F ^ 2 - 6*_F+4) ^ 3*(3*_F - 2) *
      (4*(_F - 1)*(_v ^ 2+1)*(_F ^ 2*_v - _F*_v+2) -
        4*(_v - 1)*(_F*_v - _v+1)*R_Y) =
      (3*_F - 2)*(C ^ 3*(4*(_F - 1)*(_v ^ 2+1)*(_F ^ 2*_v - _F*_v+2) -
        4*(_v - 1)*(_F*_v - _v+1)*R_Y)):=by
    dsimp only [C];ring
  rw [h1',h1,h2,hY',hRY,hHY];dsimp only [C];ring
private lemma Y_sol_eq:X*(_am - 1)*_v=_am - 1 - X*_am:=by
  apply _J (_ad _O (_ad _ac _af))
  have h2:(2:PSQ)*(_aA*(_aV*d_q)*(X*(_am - 1)*_v) -
      _aA*(_aV*d_q)*(_am - 1 - X*_am)) =
      (2*X)*(_aA*_am - _aA)*(_aV*d_q*_v) -
      2*(_aV*d_q)*(_aA*_am - _aA)+(2*X)*(_aV*d_q)*(_aA*_am):=by
    ring
  have qa:(2:PSQ)*(_aA*(_aV*d_q)*(X*(_am - 1)*_v) -
      _aA*(_aV*d_q)*(_am - 1 - X*_am))=0:=by
    rw [h2,← _cb,_ch,_a8];dsimp only [_aA,_aV,d_q];ring
  have h2ne:coeff 0 (2:PSQ)≠0:=by
    rw [coeff_zero_eq_constantCoeff,map_ofNat];norm_num
  exact sub_eq_zero.mp (_B h2ne (by simpa using qa))
private lemma _dS:(W - 1)*_aB=W*_V - _i _am:=by
  apply _J (_ad (_aD _O) _aN);have h1:_i _aA*d_w*((W - 1)*_aB)=(W - 1)*(_i _aA*d_w*_aB):=by ring
  have h2:_i _aA*d_w*(W*_V - _i _am) =
      (W*_i _aA*d_w*_V) - d_w*_i (_aA*_am):=by
    rw [map_mul];ring
  rw [h1,h2,_cu,_bz,_ch];simp only [_b4,_bA,tL,map_mul,map_sub,map_one,map_ofNat];ring
private lemma _di:(_i _v - W)*_be=_i (_v*_ba) - W*_V:=by
  apply _J
    (_ad (_aD _O)
      (_ad (_bn (_aD _ac) 2)
        (_ad (_bn (_aD _af) 2) (_ad _aN _cf))))
  have hY:_i _aV*_i d_q*_i _v=2*(3*tL - 2):=by
    have:=congrArg _i _a8
    simpa [tL,map_ofNat] using this
  have hYHY:_i _aA*(_i _aV*_i d_q) ^ 2*_i (_v*_ba) =
      2*(tL ^ 7 - 19*tL ^ 6+132*tL ^ 5 - 404*tL ^ 4 +
        672*tL ^ 3 - 640*tL ^ 2+320*tL - 64):=by
    have:=congrArg _i _cx
    simpa [tL,map_ofNat] using this
  have hLHS:_i _aA*(_i _aV ^ 2*(_i d_q ^ 2*(d_w*_dl))) *
        ((_i _v - W)*_be) =
      (_i _aV*_i d_q*_i _v - W*_i _aV*_i d_q) *
        (_i _aA*_i _aV*_i d_q*d_w*_dl*_be):=by ring
  have hRHS:_i _aA*(_i _aV ^ 2*(_i d_q ^ 2*(d_w*_dl))) *
        (_i (_v*_ba) - W*_V) =
      (_i _aA*(_i _aV*_i d_q) ^ 2*_i (_v*_ba))*d_w*_dl -
      (W*_i _aA*d_w*_V)*_i _aV ^ 2*_i d_q ^ 2*_dl:=by ring
  rw [hLHS,hRHS,hY,_c0,hYHY,_bz];have hR:=_bI;have hd1:_i _aV=tL - 1:=by simp [_aV,tL]
  have hdq:_i d_q=tL ^ 2 - 6*tL+4:=by
    simp only [d_q,tL,map_add,map_sub,map_mul,map_pow,map_ofNat]
  dsimp only [_cy,S2_P1,S2_P2,_dl,_bA,_dI,d_w] at hR ⊢;rw [hd1,hdq];linear_combination
    (-4*(W - 1)*(tL - 1) ^ 2*(tL ^ 2 - 6*tL+4) ^ 3*(W*tL - W+1))*hR
private lemma _a9 :
    coeff 0 _V=1 ∧
    coeff 1 _V=Polynomial.X ∧
    coeff 2 _V=Polynomial.X ^ 2+Polynomial.X ∧
    coeff 3 _V=Polynomial.X ^ 3+2*Polynomial.X ^ 2+3*Polynomial.X:=by
  have ht:=_cJ;have htL:coeff 0 tL=0∧coeff 1 tL=2 ∧
      coeff 2 tL=4∧coeff 3 tL=16:=by
    refine ⟨?_,?_,?_,?_⟩
    · simp [tL,_p,ht.1]
    · rw [tL,_p,ht.2.1];exact map_ofNat Polynomial.C 2
    · rw [tL,_p,ht.2.2.1];exact map_ofNat Polynomial.C 4
    · rw [tL,_p,ht.2.2.2];exact map_ofNat Polynomial.C 16
  have ht2:coeff 0 (tL ^ 2)=0∧coeff 1 (tL ^ 2)=0 ∧
      coeff 2 (tL ^ 2)=4∧coeff 3 (tL ^ 2)=16:=by
    rw [pow_two];refine ⟨?_,?_,?_,?_⟩ <;>
      (rw [_f];simp [Finset.sum_range_succ,htL.1,htL.2.1,htL.2.2.1,htL.2.2.2];try norm_num)
  have ht3:coeff 0 (tL ^ 3)=0∧coeff 1 (tL ^ 3)=0 ∧
      coeff 2 (tL ^ 3)=0∧coeff 3 (tL ^ 3)=8:=by
    rw [show tL ^ 3=tL*tL ^ 2 from by ring];refine ⟨?_,?_,?_,?_⟩ <;>
      (rw [_f];simp [Finset.sum_range_succ,htL.1,htL.2.1,htL.2.2.1,ht2.1,ht2.2.1,ht2.2.2.1];try norm_num)
  have ht4:coeff 0 (tL ^ 4)=0∧coeff 1 (tL ^ 4)=0 ∧
      coeff 2 (tL ^ 4)=0∧coeff 3 (tL ^ 4)=0:=by
    rw [show tL ^ 4=tL*tL ^ 3 from by ring];refine ⟨?_,?_,?_,?_⟩ <;>
      (rw [_f];simp [Finset.sum_range_succ,htL.1,ht3.1,ht3.2.1,ht3.2.2.1])
  have ht5:coeff 0 (tL ^ 5)=0∧coeff 1 (tL ^ 5)=0 ∧
      coeff 2 (tL ^ 5)=0∧coeff 3 (tL ^ 5)=0:=by
    rw [show tL ^ 5=tL*tL ^ 4 from by ring];refine ⟨?_,?_,?_,?_⟩ <;>
      (rw [_f];simp [Finset.sum_range_succ,htL.1,ht4.1,ht4.2.1,ht4.2.2.1])
  have hW2:∀ (f:PSP) (k:ℕ),coeff k (W ^ 2*f)=Polynomial.X ^ 2*coeff k f:=by
    intro f k;rw [pow_two,mul_assoc,_q,_q];ring
  have hW3:∀ (f:PSP) (k:ℕ),coeff k (W ^ 3*f)=Polynomial.X ^ 3*coeff k f:=by
    intro f k;rw [show W ^ 3*f=W*(W ^ 2*f) from by ring,_q,hW2];ring
  have qf:∀ k:ℕ,coeff k (W ^ 2)=if k=0 then Polynomial.X ^ 2 else 0:=by
    intro k;rw [show W ^ 2=W ^ 2*1 from (mul_one _).symm,hW2,coeff_one];split_ifs <;> simp
  have hR0:coeff 0 _aX=2:=by
    rw [_aF];exact map_ofNat Polynomial.C 2
  have qc :
      coeff 1 _dI=-8*Polynomial.X - 16 ∧
      coeff 2 _dI=4*Polynomial.X ^ 2+16*Polynomial.X - 16 ∧
      coeff 3 _dI=16*Polynomial.X - 64:=by
    have qg:_dI =
        W ^ 2*tL ^ 4 - C (2:Polynomial ℚ)*(W ^ 2*tL ^ 3)+W ^ 2*tL ^ 2 +
        C (2:Polynomial ℚ)*(W*tL ^ 4) - C (6:Polynomial ℚ)*(W*tL ^ 3) +
        C (8:Polynomial ℚ)*(W*tL ^ 2) - C (4:Polynomial ℚ)*(W*tL) +
        C (4:Polynomial ℚ)*tL ^ 2 - C (8:Polynomial ℚ)*tL +
        C (4:Polynomial ℚ):=by
      simp only [map_ofNat];dsimp only [_dI,d_w];ring
    refine ⟨?_,?_,?_⟩
    · rw [qg];simp only [map_add,map_sub,coeff_C_mul,hW2,_q,coeff_C,
        if_neg (by decide:(1:ℕ)≠0),htL.2.1,ht2.2.1,ht3.2.1,ht4.2.1];ring
    · rw [qg];simp only [map_add,map_sub,coeff_C_mul,hW2,_q,coeff_C,
        if_neg (by decide:(2:ℕ)≠0),htL.2.2.1,ht2.2.2.1,ht3.2.2.1,ht4.2.2.1];ring
    · rw [qg];simp only [map_add,map_sub,coeff_C_mul,hW2,_q,coeff_C,
        if_neg (by decide:(3:ℕ)≠0),htL.2.2.2,ht2.2.2.2,ht3.2.2.2,ht4.2.2.2];ring
  have h4ne:(4:Polynomial ℚ)≠0:=by norm_num
  have hR1:coeff 1 _aX=-2*Polynomial.X - 4:=by
    have h:=congrArg (coeff 1) _bI;rw [pow_two,_f,qc.1] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,hR0] at h
    exact mul_left_cancel₀ h4ne (by linear_combination h)
  have hR2:coeff 2 _aX=-8:=by
    have h:=congrArg (coeff 2) _bI;rw [pow_two,_f,qc.2.1] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,hR0,hR1] at h
    exact mul_left_cancel₀ h4ne (by linear_combination h)
  have hR3:coeff 3 _aX=-4*Polynomial.X - 32:=by
    have h:=congrArg (coeff 3) _bI;rw [pow_two,_f,qc.2.2] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,hR0,hR1,hR2] at h
    exact mul_left_cancel₀ h4ne (by linear_combination h)
  set M:=_i _aA*d_w;have hHM:W*(M*_V)=_bA:=by rw [← _bz];ring
  have qa :
      coeff 0 M=-16 ∧
      coeff 1 M=16*Polynomial.X+48 ∧
      coeff 2 M=48 - 48*Polynomial.X ∧
      coeff 3 M=208 - 48*Polynomial.X:=by
    have qd:M =
        W*tL ^ 5 - C (7:Polynomial ℚ)*(W*tL ^ 4) +
        C (18:Polynomial ℚ)*(W*tL ^ 3) - C (20:Polynomial ℚ)*(W*tL ^ 2) +
        C (8:Polynomial ℚ)*(W*tL)+C (2:Polynomial ℚ)*tL ^ 3 -
        C (12:Polynomial ℚ)*tL ^ 2+C (24:Polynomial ℚ)*tL -
        C (16:Polynomial ℚ):=by
      have hd2:_i _aA=(tL - 2) ^ 3:=by
        simp only [_aA,tL,map_pow,map_sub,map_ofNat]
      simp only [map_ofNat];dsimp only [M,d_w];rw [hd2];ring
    refine ⟨?_,?_,?_,?_⟩
    · rw [qd];simp only [map_add,map_sub,coeff_C_mul,_q,coeff_C,ite_true,
        htL.1,ht2.1,ht3.1,ht4.1,ht5.1];ring
    · rw [qd];simp only [map_add,map_sub,coeff_C_mul,_q,coeff_C,
        if_neg (by decide:(1:ℕ)≠0),htL.2.1,ht2.2.1,ht3.2.1,ht4.2.1,ht5.2.1];ring
    · rw [qd];simp only [map_add,map_sub,coeff_C_mul,_q,coeff_C,
        if_neg (by decide:(2:ℕ)≠0),htL.2.2.1,ht2.2.2.1,ht3.2.2.1,ht4.2.2.1,ht5.2.2.1];ring
    · rw [qd];simp only [map_add,map_sub,coeff_C_mul,_q,coeff_C,
        if_neg (by decide:(3:ℕ)≠0),htL.2.2.2,ht2.2.2.2,ht3.2.2.2,ht4.2.2.2,ht5.2.2.2];ring
  have qb :
      coeff 0 _bA=-16*Polynomial.X ∧
      coeff 1 _bA=48*Polynomial.X ∧
      coeff 2 _bA=-16*Polynomial.X ^ 2+48*Polynomial.X ∧
      coeff 3 _bA=-16*Polynomial.X ^ 3+208*Polynomial.X:=by
    have qe:_bA =
        C (4:Polynomial ℚ)*(W ^ 3*tL ^ 3) - C (8:Polynomial ℚ)*(W ^ 3*tL ^ 2) +
        C (4:Polynomial ℚ)*(W ^ 3*tL)+C (8:Polynomial ℚ)*(W ^ 2*tL) -
        C (8:Polynomial ℚ)*W ^ 2+C (4:Polynomial ℚ)*(W*tL ^ 3) -
        C (8:Polynomial ℚ)*(W*tL ^ 2)+C (4:Polynomial ℚ)*(W*tL) +
        C (8:Polynomial ℚ)*tL - C (8:Polynomial ℚ) -
        C (4:Polynomial ℚ)*(W ^ 2*(tL*_aX))+C (4:Polynomial ℚ)*(W ^ 2*_aX) +
        C (4:Polynomial ℚ)*(W*(tL*_aX)) - C (8:Polynomial ℚ)*(W*_aX) +
        C (4:Polynomial ℚ)*_aX:=by
      simp only [map_ofNat];dsimp only [_bA,d_w];ring
    have htR:coeff 0 (tL*_aX)=0∧coeff 1 (tL*_aX)=4 ∧
        coeff 2 (tL*_aX)=-4*Polynomial.X ∧
        coeff 3 (tL*_aX)=-8*Polynomial.X:=by
      refine ⟨?_,?_,?_,?_⟩ <;>
        (rw [_f];simp [Finset.sum_range_succ,htL.1,htL.2.1,htL.2.2.1,htL.2.2.2,hR0,hR1,hR2];try ring)
    refine ⟨?_,?_,?_,?_⟩
    · rw [qe];simp only [map_add,map_sub,coeff_C_mul,hW3,hW2,qf,_q,coeff_C,
        ite_true,htL.1,ht2.1,ht3.1,htR.1,hR0];ring
    · rw [qe];simp only [map_add,map_sub,coeff_C_mul,hW3,hW2,qf,_q,coeff_C,
        if_neg (by decide:(1:ℕ)≠0),htL.2.1,ht2.2.1,ht3.2.1,htR.2.1,hR1];ring
    · rw [qe];simp only [map_add,map_sub,coeff_C_mul,hW3,hW2,qf,_q,coeff_C,
        if_neg (by decide:(2:ℕ)≠0),htL.2.2.1,ht2.2.2.1,ht3.2.2.1,htR.2.2.1,hR2];ring
    · rw [qe];simp only [map_add,map_sub,coeff_C_mul,hW3,hW2,qf,_q,coeff_C,
        if_neg (by decide:(3:ℕ)≠0),htL.2.2.2,ht2.2.2.2,ht3.2.2.2,htR.2.2.2,hR3];ring
  have h16X:(-16*Polynomial.X:Polynomial ℚ)≠0 :=
    mul_ne_zero (by norm_num) Polynomial.X_ne_zero
  have hh0:coeff 0 _V=1:=by
    have h:=congrArg (coeff 0) hHM;rw [_q,_f,qb.1] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      qa.1] at h
    exact mul_left_cancel₀ h16X (by linear_combination h)
  have hh1:coeff 1 _V=Polynomial.X:=by
    have h:=congrArg (coeff 1) hHM;rw [_q,_f,qb.2.1] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,qa.1,qa.2.1,hh0] at h
    exact mul_left_cancel₀ h16X (by linear_combination h)
  have hh2:coeff 2 _V=Polynomial.X ^ 2+Polynomial.X:=by
    have h:=congrArg (coeff 2) hHM;rw [_q,_f,qb.2.2.1] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,qa.1,qa.2.1,qa.2.2.1,hh0,hh1] at h
    exact mul_left_cancel₀ h16X (by linear_combination h)
  have hh3:coeff 3 _V=Polynomial.X ^ 3+2*Polynomial.X ^ 2+3*Polynomial.X:=by
    have h:=congrArg (coeff 3) hHM;rw [_q,_f,qb.2.2.2] at h
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,Nat.sub_zero,
      Nat.sub_self,qa.1,qa.2.1,qa.2.2.1,qa.2.2.2,hh0,hh1,hh2] at h
    exact mul_left_cancel₀ h16X (by linear_combination h)
  exact ⟨hh0,hh1,hh2,hh3⟩
private lemma _dG :
    (1 - X*W) *
        (_V - (1+X*_V +
          X*((_V - 1)*_aB+(_L _V - W*_V - (_V - 1))*_da))) =
      X*(W - 1):=by
  have qe:X*_L _V=_V - 1:=by
    have h:=_aE _V;rw [_a9.1,map_one] at h;exact h
  have hrew:X*((_V - 1)*_aB+(_L _V - W*_V - (_V - 1))*_da) =
      X*(_V - 1)*_aB+(_V - 1 - X*W*_V - X*(_V - 1))*_da:=by
    linear_combination _da*qe
  rw [hrew];have qd:coeff 0 (_i _v - W)≠0:=by
    rw [map_sub,_p,_bC,if_pos rfl,_aW.1,map_one];exact _ae
  apply _B qd;have hY1:_i _v - 1=X*_i (_L (_v - 1)):=by
    have h:=_aE (_v - 1);have h0:coeff 0 (_v - 1)=0:=by
      rw [map_sub,coeff_one,if_pos rfl,_aW.1,sub_self]
    rw [h0,map_zero,sub_zero] at h;have h':=congrArg _i h.symm
    simpa [_bY] using h'
  apply _a5;apply _J (_aD _ak);have hQ':(_i _v - W)*(_i _v - 1)*_da =
      _i (_v*_ba) - W*_V - (_i _v - W)*_aB:=by
    linear_combination (_i _v - W)*_dy+_di
  have h4ne:coeff 0 (4:PSP)≠0:=by
    rw [coeff_zero_eq_constantCoeff,map_ofNat];norm_num
  apply _B h4ne;apply _cV;set B:=_i _aA*d_w;set C:=_i _aV*_i d_q;have qa:IsUnit (constantCoeff B):=_ad (_aD _O) _aN;have qb:IsUnit (constantCoeff C):=_ad (_aD _ac) (_aD _af);apply _J (_ad (_bn qa 2) (_bn qb 2));have hH:W*B*_V=_bA:=by rw [← _bz];dsimp only [B];ring
  have hS1:B*_aB=_b4:=_cu;have hY:C*_i _v=2*(3*tL - 2):=by
    have:=congrArg _i _a8
    simpa [C,tL,map_ofNat] using this
  have hYHY:B*C ^ 2*_i (_v*_ba) =
      2*(tL ^ 7 - 19*tL ^ 6+132*tL ^ 5 - 404*tL ^ 4 +
        672*tL ^ 3 - 640*tL ^ 2+320*tL - 64)*d_w:=by
    have:=congrArg _i _cx;have h':_i _aA*C ^ 2*_i (_v*_ba) =
        2*(tL ^ 7 - 19*tL ^ 6+132*tL ^ 5 - 404*tL ^ 4 +
          672*tL ^ 3 - 640*tL ^ 2+320*tL - 64):=by
      simpa [C,tL,map_ofNat] using this
    calc B*C ^ 2*_i (_v*_ba)
        = (_i _aA*C ^ 2*_i (_v*_ba))*d_w:=by dsimp only [B];ring
      _=_:=by rw [h']
  have qh:B ^ 2*C ^ 2*(W*(4*(_i (_L (_v - 1))*(X *
        ((_i _v - W)*((1 - X*W) *
          (_V - (1+X*_V+(X*(_V - 1)*_aB +
            (_V - 1 - X*W*_V - X*(_V - 1))*_da))))))))) -
      B ^ 2*C ^ 2*(W*(4*(_i (_L (_v - 1))*(X *
        ((_i _v - W)*(X*(W - 1))))))) =
      (2 - (2*X)*W)*(C*_i _v - W*C)*(C*_i _v - C) *
        (2*B*(W*B*_V - W*B) - (2*X)*B*(W*B*_V) -
          (2*X)*(W*B*_V - W*B)*(B*_aB)) -
      (2 - (2*X)*W) *
        (2*(W*B*_V - W*B) - (2*X)*W*(W*B*_V) -
          (2*X)*(W*B*_V - W*B)) *
        (B*C ^ 2*_i (_v*_ba) - C ^ 2*(W*B*_V) -
          C*(C*_i _v - W*C)*(B*_aB)) -
      2*(W*B)*B*(C*_i _v - W*C)*(C*_i _v - C) *
        (2*X)*(W - 1):=by
    have hY1':_i (_L (_v - 1))*X=_i _v - 1:=by
      rw [mul_comm,← hY1]
    have qc:∀ z:PSP,_i (_L (_v - 1))*(X*z)=(_i _v - 1)*z:=by
      intro z;rw [← mul_assoc,hY1']
    rw [qc,qc];linear_combination
      -4*B ^ 2*C ^ 2*W*(1 - X*W) *
        (_V - 1 - X*W*_V - X*(_V - 1))*hQ'
  apply sub_eq_zero.mp;rw [qh,hH,hS1,hY,hYHY,← tL_quad];have qf:B=(tL - 2) ^ 3*d_w:=by
    simp only [B,_aA,tL,map_pow,map_sub,map_ofNat]
  have qg:C=(tL - 1)*(tL ^ 2 - 6*tL+4):=by
    simp only [C,_aV,d_q,tL,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
  rw [qf,qg];have hR:=_bI;dsimp only [_bA,_b4,_dI,d_w] at hR ⊢;linear_combination
    (-16*tL*(W - 1)*(tL - 2) ^ 3*(tL - 1) ^ 2*(tL ^ 2 - 7*tL+4) *
      (W*tL - W+1) ^ 2*(tL ^ 2*W - tL*W+2))*hR
theorem _c6 :
    _o _V _am _v _ba _aB _be _da where
  h0:=_a9.1
  h1:=_a9.2.1
  h2:=_a9.2.2.1
  h3:=_a9.2.2.2
  hF:=_dt.symm
  hHY:=_ds.symm
  hY:=Y_sol_eq
  hS1:=_dS
  hS2:=_di
  hQ:=_dy
  hMain:=_dG
private lemma _dH :
    (1+X) ^ 3*_am ^ 2 -
      (1+20*X - 8*X ^ 2)*_am+16*X=0:=by
  apply _J (_bn _O 2)
  have h8:(8:PSQ)*(_aA ^ 2*((1+X) ^ 3*_am ^ 2 -
      (1+20*X - 8*X ^ 2)*_am+16*X)) =
      (2+2*X) ^ 3*(_aA*_am) ^ 2 -
      (8+80*(2*X) - 16*(2*X) ^ 2)*_aA*(_aA*_am) +
      64*(2*X)*_aA ^ 2:=by ring
  have qa:(8:PSQ)*(_aA ^ 2*((1+X) ^ 3*_am ^ 2 -
      (1+20*X - 8*X ^ 2)*_am+16*X))=0:=by
    rw [h8,← _cb,_ch];dsimp only [_aA];ring
  have h8ne:coeff 0 (8:PSQ)≠0:=by
    rw [coeff_zero_eq_constantCoeff,map_ofNat];norm_num
  rw [mul_zero];exact _B (u:=8) (b:=0) h8ne (by rw [mul_zero];exact qa)
private lemma _aP (f g:PSQ) :
    derivative ℚ (f*g) =
      derivative ℚ f*g+f*derivative ℚ g:=by
  rw [(derivative ℚ).leibniz f g];ring
private lemma _dT :
    (1 - 7*X - 8*X ^ 2)*derivative ℚ _am +
      (15 - 12*X)*_am=16:=by
  set a:=_am;have qb:(1+X) ^ 3*a ^ 2 -
      (1+20*X - 8*X ^ 2)*a+16*X=0:=_dH
  set P:PSQ:=1+20*X - 8*X ^ 2;set Q:PSQ:=(1+X) ^ 3;set Y:PSQ:=2*Q*a - P;have qc:Y ^ 2=(1 - 8*X) ^ 3:=by
    calc Y ^ 2=4*Q*(Q*a ^ 2 - P*a+16*X)+(P ^ 2 - 64*X*Q):=by
          dsimp only [Y];ring
      _=P ^ 2 - 64*X*Q:=by rw [qb,mul_zero,zero_add]
      _=(1 - 8*X) ^ 3:=by dsimp only [P,Q];ring
  have qa:(1 - 8*X)*derivative ℚ Y=-12*Y:=by
    have hd:=congrArg (derivative ℚ) qc;have qf:derivative ℚ (Y ^ 2)=2*Y*derivative ℚ Y:=by
      rw [pow_two,_aP];ring
    have qe:derivative ℚ ((1 - 8*X) ^ 3) =
        -24*(1 - 8*X) ^ 2:=by
      rw [derivative_pow,map_sub,derivative_one,zero_sub,
        (map_ofNat C 8).symm,
        _aP,derivative_C,zero_mul,zero_add,derivative_X,mul_one,
        map_ofNat C 8]
      push_cast;ring
    rw [qf,qe] at hd;have hdY:=congrArg (·*Y) hd;have h_re:2*Y*derivative ℚ Y*Y=2*Y ^ 2*derivative ℚ Y:=by ring
    rw [h_re,qc] at hdY;have qd:2*(1 - 8*X) ^ 2 *
        ((1 - 8*X)*derivative ℚ Y+12*Y)=0:=by
      linear_combination hdY
    have hc:coeff 0 (2*(1 - 8*X) ^ 2:PSQ)≠0:=by
      rw [coeff_zero_eq_constantCoeff];simp only [map_mul,map_pow,map_sub,map_one,map_ofNat,constantCoeff_X];norm_num
    have qh:(1 - 8*X)*derivative ℚ Y+12*Y=0 :=
      _B hc (by rw [mul_zero];exact qd)
    linear_combination qh
  have h_dQ:derivative ℚ Q=3*(1+X) ^ 2:=by
    dsimp only [Q]
    rw [derivative_pow,map_add,derivative_one,zero_add,
      derivative_X,mul_one]
    push_cast;ring
  have h_dP:derivative ℚ P=20 - 16*X:=by
    dsimp only [P]
    rw [map_sub,map_add,derivative_one,zero_add,
      (map_ofNat C 20).symm,
      _aP,derivative_C,zero_mul,zero_add,derivative_X,mul_one,
      map_ofNat C 20,(map_ofNat C 8).symm,
      _aP,derivative_C,zero_mul,zero_add,derivative_pow,
      derivative_X,mul_one,map_ofNat C 8]
    push_cast;ring
  have h_dY:derivative ℚ Y =
      2*Q*derivative ℚ a+6*(1+X) ^ 2*a - (20 - 16*X):=by
    dsimp only [Y]
    rw [map_sub,show (2:PSQ)*Q*a=C 2*(Q*a) from by
        rw [mul_assoc,(map_ofNat C 2).symm],
      _aP,derivative_C,zero_mul,zero_add,_aP,h_dQ,h_dP,
      map_ofNat C 2]
    ring
  rw [h_dY] at qa;have qg:2*(1+X) ^ 2 *
      ((1 - 7*X - 8*X ^ 2)*derivative ℚ a +
        (15 - 12*X)*a - 16)=0:=by
    dsimp only [Y,P,Q] at qa;linear_combination qa
  have hc2:coeff 0 (2*(1+X) ^ 2:PSQ)≠0:=by
    rw [coeff_zero_eq_constantCoeff];simp only [map_mul,map_pow,map_add,map_one,map_ofNat,constantCoeff_X];norm_num
  exact sub_eq_zero.mp (_B hc2 (by rw [mul_zero];exact qg))
theorem _ci
    {H:PSP} {F Y HY:PSQ} {S1 S2 Q:PSP}
    (w:_o H F Y HY S1 S2 Q) (k:ℕ) :
    ((k+4:ℕ):ℚ)*coeff (k+4) F =
      ((7*k+6:ℕ):ℚ)*coeff (k+3) F +
      ((8*k+28:ℕ):ℚ)*coeff (k+2) F:=by
  have hFeq:F=_am:=(_cC w _c6).2;rw [hFeq];have hode:=congrArg (coeff (k+3)) _dT;have qb:coeff (k+3)
      ((1 - 7*X - 8*X ^ 2)*derivative ℚ _am +
        (15 - 12*X)*_am) =
      ((k:ℚ)+4)*coeff (k+4) _am -
        (7*(k:ℚ)+6)*coeff (k+3) _am -
        (8*(k:ℚ)+28)*coeff (k+2) _am:=by
    rw [map_add,sub_mul,sub_mul,one_mul,map_sub,map_sub,sub_mul,map_sub]
    rw [show (7:PSQ)*X*derivative ℚ _am =
      C 7*(X*derivative ℚ _am) from by
        rw [mul_assoc,(map_ofNat C 7).symm]]
    rw [show (8:PSQ)*X ^ 2*derivative ℚ _am =
      C 8*(X*(X*derivative ℚ _am)) from by
        rw [pow_two,mul_assoc,mul_assoc,(map_ofNat C 8).symm]]
    rw [show (15:PSQ)*_am=C 15*_am from by
      rw [(map_ofNat C 15).symm]]
    rw [show (12:PSQ)*X*_am=C 12*(X*_am) from by
      rw [mul_assoc,(map_ofNat C 12).symm]]
    simp only [coeff_C_mul,_s,coeff_derivative];push_cast;ring
  have qa:coeff (k+3) (16:PSQ)=0:=by
    rw [show (16:PSQ)=C 16 from rfl,coeff_C,if_neg (by omega)]
  rw [qb,qa] at hode;push_cast;linear_combination hode
open PowerSeries
structure _dk where
  dCard:ℕ→ℕ
  hCount:ℕ→ℕ→ℕ
  HPoly:ℕ→Polynomial ℚ
  EPoly:ℕ→ℕ→Polynomial ℚ
  UPoly:ℕ→ℕ→Polynomial ℚ
  SPoly:ℕ→ℕ→Polynomial ℚ
  eCard:ℕ→ℕ→ℕ
  zCard:ℕ→ℕ→ℕ→ℕ
  qCard:ℕ→ℕ→ℕ→ℕ
  tCard:ℕ→ℕ→ℕ→ℕ
  HPoly_eval1:∀ n,(HPoly n).eval 1=(dCard n:ℚ)
  EPoly_eval1:∀ l b,(EPoly l b).eval 1=(eCard l b:ℚ)
  HPoly_eq_sum_hCount:∀ n,HPoly n=∑ l ∈ Finset.range (n+1),(hCount n l:Polynomial ℚ)*Polynomial.X ^ l
  HPoly_0123 :
    HPoly 0=1 ∧
    HPoly 1=Polynomial.X ∧
    HPoly 2=Polynomial.X ^ 2+Polynomial.X ∧
    HPoly 3=Polynomial.X ^ 3+2*Polynomial.X ^ 2+3*Polynomial.X
  HPoly_succ:∀ n,
    HPoly (n+1) =
      HPoly n+Polynomial.X ^ (n+1) - Polynomial.X ^ n +
      ∑ a ∈ Finset.range n,∑ l ∈ Finset.range (a+1),
        (hCount a l:Polynomial ℚ)*EPoly l (n - a)
  EPoly_eq_sum_U:∀ {l b},1 ≤ b →
    EPoly l b=∑ j ∈ Finset.range (l+1),Polynomial.X ^ j*UPoly (l - j) b
  UPoly_zero:∀ {b},1 ≤ b→UPoly 0 b=HPoly b
  UPoly_one:∀ {b},1 ≤ b→UPoly 1 b=HPoly (b+1) - Polynomial.X*HPoly b
  SPoly_zero:∀ {a},1 ≤ a→SPoly 0 a=HPoly a
  UPoly_eq_sum_Z_S:∀ {l n},1 ≤ l→1 ≤ n →
    UPoly l n =
      ∑ a ∈ Finset.Icc 1 n,∑ b ∈ Finset.range (n - a+1),
        (zCard l b (n - a - b):Polynomial ℚ)*SPoly b a
  Z_b0_zero:∀ {l},1 ≤ l→zCard l 0 0=1
  Z_b0_pos:∀ {l k},1 ≤ l→1 ≤ k→zCard l 0 k=eCard (l - 1) k
  Z_b1:∀ {l k},1 ≤ l→zCard l 1 k=eCard (l - 1) (k+1)
  Q0_succ:∀ b k,qCard 0 (b+1) k=zCard 1 b k
  Q0_one:∀ k,qCard 0 1 k=dCard k
  T00:∀ h,tCard 0 0 h=dCard h
  T_vanish:∀ {s c h},1 ≤ c→h ≤ c→tCard s c h=0
  Q_step:∀ {l b k},1 ≤ l→1 ≤ b →
    qCard l b k =
      ∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        tCard 0 c h*qCard (l - 1) (b+c) (k - h)
  Z_decomp:∀ {l b k},1 ≤ l→1 ≤ b →
    zCard l b k =
      ∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),∑ h ∈ Finset.range (k+1),
        tCard s c h*qCard (l - 1 - s+c) b (k - h)
section ContractionAndCatalytic
variable (ci:_dk)
private lemma _3 {R:Type*} [Semiring R] {f₁ f₂ g₁ g₂:PowerSeries R} {n:ℕ}
    (hf:∀ i ≤ n,coeff i f₁=coeff i f₂)
    (hg:∀ i ≤ n,coeff i g₁=coeff i g₂) :
    coeff n (f₁*g₁)=coeff n (f₂*g₂):=by
  rw [_f,_f];refine Finset.sum_congr rfl fun i hi=>?_;have hin:i ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi);rw [hf i hin,hg (n - i) (by omega)]
private lemma _cN {R:Type*} [Semiring R] {f₁ f₂:PowerSeries R} {c n:ℕ}
    (hf:∀ i ≤ n,coeff i f₁=coeff i f₂) :
    coeff n (f₁ ^ c)=coeff n (f₂ ^ c):=by
  induction c generalizing n with
  | zero=>simp
  | succ c ih =>
    rw [pow_succ,pow_succ];exact _3 (fun i hi=>ih (fun j hj=>hf j (le_trans hj hi))) hf
private lemma _bR {R:Type*} [Semiring R] (f:PowerSeries R) (b n:ℕ) :
    coeff n (X ^ b*f) =
      if b ≤ n then coeff (n - b) f else 0:=by
  induction b generalizing n with
  | zero=>simp
  | succ b ih =>
    rw [pow_succ',mul_assoc]
    cases n with
    | zero =>
      rw [_C];simp
    | succ n =>
      rw [_s,ih n];by_cases hbn:b ≤ n
      · rw [if_pos hbn,if_pos (by omega),show n+1 - (b+1)=n - b by omega]
      · rw [if_neg hbn,if_neg (by omega)]
noncomputable def _ag:PSP:=mk fun n=>ci.HPoly n
noncomputable def _E:PSQ:=_T 1 (_ag ci)
noncomputable def _dJ (l:ℕ):PSP:=mk fun b=>if b=0 then 0 else ci.EPoly l b
noncomputable def _b1 (l:ℕ):PSP:=mk fun b=>if b=0 then 0 else ci.UPoly l b
noncomputable def S_ps (b:ℕ):PSP:=mk fun a=>if a=0 then 0 else ci.SPoly b a
noncomputable def _dc (l:ℕ):PSQ:=1+_T 1 (_dJ ci l)
noncomputable def _dw (l b:ℕ):PSQ:=mk fun k=>(ci.zCard l b k:ℚ)
noncomputable def _b2 (l b:ℕ):PSQ:=mk fun k=>(ci.qCard l b k:ℚ)
noncomputable def T_ps (s c:ℕ):PSQ:=mk fun h=>(ci.tCard s c h:ℚ)
noncomputable def _dd (c:ℕ):PSQ:=T_ps ci 0 c
lemma _I (n:ℕ):coeff n (_ag ci)=ci.HPoly n :=
  coeff_mk n _
lemma _bo (n:ℕ):coeff n (_E ci)=(ci.dCard n:ℚ):=by
  rw [_E,_G,_I,ci.HPoly_eval1]
lemma _bZ (l b:ℕ) :
    coeff b (_dJ ci l)=if b=0 then 0 else ci.EPoly l b :=
  coeff_mk b _
lemma _a0 (l b:ℕ) :
    coeff b (_b1 ci l)=if b=0 then 0 else ci.UPoly l b :=
  coeff_mk b _
lemma _bv (b a:ℕ) :
    coeff a (S_ps ci b)=if a=0 then 0 else ci.SPoly b a :=
  coeff_mk a _
lemma _bu (l k:ℕ) :
    coeff k (_dc ci l)=if k=0 then 1 else (ci.eCard l k:ℚ):=by
  rw [_dc,map_add,coeff_one,_G,_bZ]
  cases k with
  | zero=>simp
  | succ k=>simp [ci.EPoly_eval1]
lemma _bh (l b k:ℕ):coeff k (_dw ci l b)=(ci.zCard l b k:ℚ) :=
  coeff_mk k _
lemma _bw (l b k:ℕ):coeff k (_b2 ci l b)=(ci.qCard l b k:ℚ) :=
  coeff_mk k _
lemma _cr (s c h:ℕ):coeff h (T_ps ci s c)=(ci.tCard s c h:ℚ) :=
  coeff_mk h _
lemma _cY (c h:ℕ):coeff h (_dd ci c)=(ci.tCard 0 c h:ℚ):=by
  rw [_dd,_cr]
lemma _de:_dc ci 0=_E ci:=by
  ext k;rw [_bu,_bo]
  cases k with
  | zero =>
    have h0:=ci.HPoly_eval1 0;rw [ci.HPoly_0123.1,Polynomial.eval_one] at h0;simp [← h0]
  | succ k =>
    have hE:=ci.EPoly_eq_sum_U (l:=0) (b:=k+1) (by omega)
    rw [zero_add,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,Nat.sub_zero,
      ci.UPoly_zero (b:=k+1) (by omega)] at hE
    have h1:=congrArg (Polynomial.eval 1) hE;rw [ci.EPoly_eval1,ci.HPoly_eval1] at h1;rw [if_neg (Nat.succ_ne_zero k),h1]
lemma _dO {l:ℕ} (hl:1 ≤ l):_dw ci l 0=_dc ci (l - 1):=by
  ext k;rw [_bh,_bu]
  cases k with
  | zero=>simp [ci.Z_b0_zero hl]
  | succ k=>simp only [Nat.succ_ne_zero,↓reduceIte,ci.Z_b0_pos hl (k:=k+1) (by omega)]
lemma _cW {l:ℕ} (hl:1 ≤ l) :
    X*_dw ci l 1=_dc ci (l - 1) - 1:=by
  ext k
  cases k with
  | zero=>rw [_C,map_sub,_bu,coeff_one];simp
  | succ k =>
    rw [_s,_bh,map_sub,_bu,coeff_one];simp [ci.Z_b1 hl]
lemma Q_ps_zero_one:_b2 ci 0 1=_E ci:=by
  ext k;rw [_bw,_bo,ci.Q0_one]
lemma _cX (b:ℕ):_b2 ci 0 (b+1)=_dw ci 1 b:=by
  ext k;rw [_bw,_bh,ci.Q0_succ]
lemma A_ps_zero:_dd ci 0=_E ci:=by
  ext h;rw [_cY,_bo,ci.T00]
lemma _bG {s c h:ℕ} (hc:1 ≤ c) (hh:h ≤ c) :
    coeff h (T_ps ci s c)=0:=by
  rw [_cr,ci.T_vanish hc hh,Nat.cast_zero]
lemma _bU {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b) :
    coeff k (_b2 ci l b) =
      ∑ c ∈ Finset.range (k+1),
        coeff k (_dd ci c*_b2 ci (l - 1) (b+c)):=by
  rw [_bw,ci.Q_step hl hb,Nat.cast_sum];refine Finset.sum_congr rfl fun c _=>?_;rw [_f,Nat.cast_sum];refine Finset.sum_congr rfl fun h _=>?_;rw [_cY,_bw,Nat.cast_mul]
lemma _a1 {l b k:ℕ} (hl:1 ≤ l) (hb:1 ≤ b) :
    coeff k (_dw ci l b) =
      ∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),
        coeff k (T_ps ci s c*_b2 ci (l - 1 - s+c) b):=by
  rw [_bh,ci.Z_decomp hl hb,Nat.cast_sum];refine Finset.sum_congr rfl fun s _=>?_;rw [Nat.cast_sum];refine Finset.sum_congr rfl fun c _=>?_;rw [_f,Nat.cast_sum];refine Finset.sum_congr rfl fun h _=>?_;rw [_cr,_bw,Nat.cast_mul]
lemma _dg:_b1 ci 0=_ag ci - 1:=by
  apply ext;intro b;rw [_a0,map_sub,_I,coeff_one]
  cases b with
  | zero=>simp [ci.HPoly_0123.1]
  | succ b=>simp only [Nat.succ_ne_zero,↓reduceIte,sub_zero,ci.UPoly_zero (b:=b+1) (by omega)]
lemma _dR:S_ps ci 0=_b1 ci 0:=by
  apply ext;intro a;rw [_bv,_a0]
  cases a with
  | zero=>simp
  | succ a=>simp only [Nat.succ_ne_zero,↓reduceIte,ci.SPoly_zero (a:=a+1) (by omega),ci.UPoly_zero (b:=a+1) (by omega)]
lemma _dx:_b1 ci 1=_L (_ag ci) - W*_ag ci:=by
  apply ext;intro b;rw [_a0,map_sub,_2,_q,_I,_I]
  cases b with
  | zero=>simp [ci.HPoly_0123.1,ci.HPoly_0123.2.1]
  | succ b=>simp only [Nat.succ_ne_zero,↓reduceIte,ci.UPoly_one (b:=b+1) (by omega)]
lemma _bK (l:ℕ) :
    _dJ ci l=∑ j ∈ Finset.range (l+1),W ^ j*_b1 ci (l - j):=by
  apply ext;intro b;rw [_bZ,map_sum];have qa:∀ j,coeff b (W ^ j*_b1 ci (l - j)) =
      Polynomial.X ^ j*coeff b (_b1 ci (l - j)):=by
    intro j;rw [show W ^ j=C (Polynomial.X ^ j) from by rw [W,map_pow],coeff_C_mul]
  simp_rw [qa,_a0]
  cases b with
  | zero=>simp
  | succ b=>simp only [Nat.succ_ne_zero,↓reduceIte,ci.EPoly_eq_sum_U (l:=l) (b:=b+1) (by omega)]
noncomputable def _cH:ℕ→ℚ
  | k =>
    let tauTrunc:PSQ:=mk fun j=>if j < k then _cH j else 0
    ∑ c ∈ Finset.range (k+1),coeff k (_dd ci c*tauTrunc ^ c)
termination_by k=>k
noncomputable def _ao:PSQ:=mk (_cH ci)
lemma _df (k:ℕ) :
    coeff k (_ao ci) =
      ∑ c ∈ Finset.range (k+1),coeff k (_dd ci c*(_ao ci) ^ c):=by
  rw [_ao,coeff_mk,_cH];refine Finset.sum_congr rfl fun c _=>?_;rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp
  · rw [_f,_f];refine Finset.sum_congr rfl fun h hh=>?_;rcases Nat.eq_zero_or_pos h with rfl | hhpos
    · have h0:coeff 0 (_dd ci c)=0:=_bG ci hcpos (by omega);simp [h0]
    · have hhk:h ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh);congr 1;refine _cN fun i hi=>?_;rw [coeff_mk,if_pos (by omega)];exact (coeff_mk i (_cH ci)).symm
lemma _aO {k m:ℕ} (hkm:k ≤ m) :
    coeff k (_ao ci) =
      coeff k (∑ c ∈ Finset.range (m+1),_dd ci c*(_ao ci) ^ c):=by
  rw [_df,map_sum];refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm)) fun c _ hcnot=>?_;have hck:k < c:=by simp only [Finset.mem_range] at hcnot;omega
  rw [_f];refine Finset.sum_eq_zero fun h hh=>?_;have hhk:h ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh);rw [show coeff h (_dd ci c)=0 from _bG ci (by omega) (by omega),zero_mul]
lemma _b9 (n:ℕ) :
    ∀ m < n,∀ b,1 ≤ b →
      coeff m (_b2 ci 0 (b+1)) =
        coeff m (_ao ci*_b2 ci 0 b):=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm b hb;have qa:∀ c j,j < m→∀ b',1 ≤ b' →
        coeff j (_b2 ci 0 (b'+c)) =
          coeff j ((_ao ci) ^ c*_b2 ci 0 b'):=by
      intro c
      induction c with
      | zero=>intro j _ b' _;simp
      | succ c ihc =>
        intro j hj b' hb';rw [show b'+(c+1)=(b'+c)+1 by omega,ih m hm j hj (b'+c) (by omega)];rw [pow_succ',mul_assoc];refine _3 (fun _ _=>rfl) fun i hi=>?_;exact ihc i (by omega) b' hb'
    have hQl:∀ l j,j < m→∀ b',1 ≤ b' →
        coeff j (_b2 ci l b') =
          coeff j ((_ao ci) ^ l*_b2 ci 0 b'):=by
      intro l
      induction l with
      | zero=>intro j _ b' _;simp
      | succ l ihl =>
        intro j hj b' hb';rw [_bU ci (by omega) hb'];simp only [Nat.add_sub_cancel];have qc:∀ c ∈ Finset.range (j+1),
            coeff j (_dd ci c*_b2 ci l (b'+c)) =
              coeff j ((_dd ci c*(_ao ci) ^ c)*((_ao ci) ^ l*_b2 ci 0 b')):=by
          intro c _
          rw [show (_dd ci c*(_ao ci) ^ c)*((_ao ci) ^ l*_b2 ci 0 b') =
            _dd ci c*((_ao ci) ^ l*((_ao ci) ^ c*_b2 ci 0 b')) by ring]
          refine _3 (fun _ _=>rfl) fun i hi=>?_;rw [ihl i (by omega) (b'+c) (by omega)];exact _3 (fun _ _=>rfl) fun r hr=>qa c r (by omega) b' hb'
        rw [Finset.sum_congr rfl qc,← map_sum,← Finset.sum_mul,pow_succ',mul_assoc];refine _3 (fun i hi=>?_) (fun _ _=>rfl);exact (_aO ci hi).symm
    rw [_cX,_a1 ci (le_refl 1) hb];simp only [Finset.range_one,Finset.sum_singleton,Nat.sub_self,zero_add];have qb:∀ c ∈ Finset.range (m+1),
        coeff m (T_ps ci 0 c*_b2 ci c b) =
          coeff m ((_dd ci c*(_ao ci) ^ c)*_b2 ci 0 b):=by
      intro c _;change coeff m (_dd ci c*_b2 ci c b)=_;rw [mul_assoc];rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · simp
      · rw [_f,_f];refine Finset.sum_congr rfl fun h hh=>?_;rcases Nat.eq_zero_or_pos h with rfl | hhpos
        · have h0:coeff 0 (_dd ci c)=0:=_bG ci hcpos (by omega);simp [h0]
        · have hhm:h ≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh);rw [hQl c (m - h) (by omega) b hb]
    rw [Finset.sum_congr rfl qb,← map_sum,← Finset.sum_mul];refine _3 (fun i hi=>?_) (fun _ _=>rfl);exact (_aO ci hi).symm
lemma _b5 {b:ℕ} (hb:1 ≤ b) :
    _b2 ci 0 (b+1)=_ao ci*_b2 ci 0 b:=by
  ext m;exact _b9 ci (m+1) m (by omega) b hb
lemma _db {b:ℕ} (hb:1 ≤ b) (c:ℕ) :
    _b2 ci 0 (b+c)=(_ao ci) ^ c*_b2 ci 0 b:=by
  induction c with
  | zero=>simp
  | succ c ih =>
    rw [show b+(c+1)=(b+c)+1 by omega,_b5 ci (by omega),ih,pow_succ',mul_assoc]
lemma _dz (l:ℕ) {b:ℕ} (hb:1 ≤ b) :
    _b2 ci l b=(_ao ci) ^ l*_b2 ci 0 b:=by
  induction l generalizing b with
  | zero=>simp
  | succ l ih =>
    ext k;rw [_bU ci (by omega) hb];simp only [Nat.add_sub_cancel];have qa:∀ c ∈ Finset.range (k+1),
        coeff k (_dd ci c*_b2 ci l (b+c)) =
          coeff k ((_dd ci c*(_ao ci) ^ c)*((_ao ci) ^ l*_b2 ci 0 b)):=by
      intro c _;rw [ih (by omega),_db ci hb c];congr 1;ring
    rw [Finset.sum_congr rfl qa,← map_sum,← Finset.sum_mul,pow_succ',mul_assoc];refine _3 (fun i hi=>?_) (fun _ _=>rfl);exact (_aO ci hi).symm
lemma _dr (l:ℕ) {b:ℕ} (hb:1 ≤ b) :
    _b2 ci l (b+1)=_ao ci*_b2 ci l b:=by
  rw [_dz ci l (by omega),_dz ci l hb,_b5 ci hb];ring
lemma _do {l b:ℕ} (hl:1 ≤ l) (hb:1 ≤ b) :
    _dw ci l (b+1)=_ao ci*_dw ci l b:=by
  ext k;rw [_a1 ci hl (by omega)];have h1:∀ s ∈ Finset.range l,∀ c ∈ Finset.range (k+1),
      coeff k (T_ps ci s c*_b2 ci (l - 1 - s+c) (b+1)) =
        coeff k (_ao ci*(T_ps ci s c*_b2 ci (l - 1 - s+c) b)):=by
    intro s _ c _;rw [_dr ci _ hb];congr 1;ring
  have hsum :
      (∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),
        coeff k (T_ps ci s c*_b2 ci (l - 1 - s+c) (b+1))) =
      coeff k (_ao ci*∑ s ∈ Finset.range l,∑ c ∈ Finset.range (k+1),
        T_ps ci s c*_b2 ci (l - 1 - s+c) b):=by
    rw [Finset.mul_sum,map_sum];refine Finset.sum_congr rfl fun s hs=>?_;rw [Finset.mul_sum,map_sum];refine Finset.sum_congr rfl fun c hc=>h1 s hs c hc
  rw [hsum];refine _3 (fun _ _=>rfl) fun i hi=>?_;rw [_a1 ci hl hb,map_sum];refine Finset.sum_congr rfl fun s _=>?_;rw [map_sum];symm;refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi)) fun c _ hcnot=>?_;have hci:i < c:=by simp only [Finset.mem_range] at hcnot;omega
  rw [_f];refine Finset.sum_eq_zero fun h hh=>?_;have hhi:h ≤ i:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hh);rw [_bG ci (by omega) (by omega),zero_mul]
lemma _dP {l:ℕ} (hl:1 ≤ l) (b':ℕ) :
    _dw ci l (b'+1)=(_ao ci) ^ b'*_dw ci l 1:=by
  induction b' with
  | zero=>simp
  | succ b' ih=>rw [_do ci hl (by omega),ih,pow_succ',mul_assoc]
noncomputable def M_ps:PSP :=
  mk fun n =>
    ∑ b' ∈ Finset.range (n+1),
      coeff n (X ^ b'*_i ((_ao ci) ^ b')*S_ps ci (b'+1))
set_option maxHeartbeats 400000 in
lemma _cP {l:ℕ} (hl:1 ≤ l) :
    _b1 ci l - _b1 ci 0=_i (_dc ci (l - 1) - 1)*(_b1 ci 0+M_ps ci):=by
  have hEq:_b1 ci l=_i (_dc ci (l - 1))*_b1 ci 0+_i (_dc ci (l - 1) - 1)*M_ps ci:=by
    apply ext;intro n
    cases n with
    | zero =>
      rw [_a0,map_add,_f,_f];simp [_a0,_p,_bu]
    | succ n =>
      have hn:1 ≤ n+1:=by omega
      rw [_a0,if_neg (by omega),ci.UPoly_eq_sum_Z_S hl hn,map_add];have qb :
          (∑ a ∈ Finset.Icc 1 (n+1),∑ b ∈ Finset.range (n+1 - a+1),
            (ci.zCard l b (n+1 - a - b):Polynomial ℚ)*ci.SPoly b a) =
          (∑ a ∈ Finset.Icc 1 (n+1),(ci.zCard l 0 (n+1 - a):Polynomial ℚ)*ci.SPoly 0 a) +
          (∑ a ∈ Finset.Icc 1 (n+1),∑ b' ∈ Finset.range (n+1 - a),
            (ci.zCard l (b'+1) (n+1 - a - (b'+1)):Polynomial ℚ)*ci.SPoly (b'+1) a):=by
        rw [← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun a _=>?_;rw [Finset.sum_range_succ',add_comm];simp
      rw [qb];congr 1
      ·
        rw [← _dO ci hl,← _dR ci,_f,Finset.sum_range_succ,
          Nat.sub_self,_bv,if_pos rfl,mul_zero,add_zero]
        refine Finset.sum_bij (fun a _=>n+1 - a) ?_ ?_ ?_ ?_
        · intro a ha;simp only [Finset.mem_Icc] at ha;simp only [Finset.mem_range];omega
        · intro a₁ ha₁ a₂ ha₂ hEq;simp only [Finset.mem_Icc] at ha₁ ha₂;omega
        · intro j hj;simp only [Finset.mem_range] at hj;refine ⟨n+1 - j,by simp only [Finset.mem_Icc];omega,by omega⟩
        · intro a ha;simp only [Finset.mem_Icc] at ha;rw [show n+1 - (n+1 - a)=a by omega,_p,_bh,_bv,if_neg (by omega)];simp
      ·
        rw [← _cW ci hl,RingHom.map_mul _i,_bY,mul_assoc,_s];rw [_f];have qa:∀ j ∈ Finset.range (n+1),
            coeff (n - j) (M_ps ci) =
              coeff (n - j) (∑ b' ∈ Finset.range (n+1),
                X ^ b'*_i ((_ao ci) ^ b')*S_ps ci (b'+1)):=by
          intro j hj;have hjn:j ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rw [M_ps,coeff_mk,map_sum];refine Finset.sum_subset (Finset.range_mono (by omega)) fun b' _ hb'not=>?_;have hlt:n - j < b':=by simp only [Finset.mem_range] at hb'not;omega
          rw [mul_assoc,_bR,if_neg (by omega)]
        have h1 :
            (∑ j ∈ Finset.range (n+1),
              coeff j (_i (_dw ci l 1))*coeff (n - j) (M_ps ci)) =
            ∑ b' ∈ Finset.range (n+1),
              coeff n (X ^ b'*(_i (_dw ci l (b'+1))*S_ps ci (b'+1))):=by
          have hrew :
              (∑ j ∈ Finset.range (n+1),
                coeff j (_i (_dw ci l 1))*coeff (n - j) (M_ps ci)) =
              coeff n (_i (_dw ci l 1)*∑ b' ∈ Finset.range (n+1),
                X ^ b'*_i ((_ao ci) ^ b')*S_ps ci (b'+1)):=by
            rw [_f];exact Finset.sum_congr rfl fun j hj=>by rw [qa j hj]
          rw [hrew,Finset.mul_sum,map_sum];refine Finset.sum_congr rfl fun b' _=>?_;apply congrArg (coeff n);rw [_dP ci hl b',RingHom.map_mul _i];ring
        rw [h1];have hlhs :
            (∑ b' ∈ Finset.range (n+1),
              coeff n (X ^ b'*(_i (_dw ci l (b'+1))*S_ps ci (b'+1)))) =
            ∑ b' ∈ Finset.range (n+1),∑ a ∈ Finset.Icc 1 (n+1 - (b'+1)),
              (ci.zCard l (b'+1) (n+1 - a - (b'+1)):Polynomial ℚ)*ci.SPoly (b'+1) a:=by
          refine Finset.sum_congr rfl fun b' hb'=>?_;have hb'n:b' ≤ n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hb');rw [_bR,if_pos hb'n,_f];rw [Finset.sum_range_succ,Nat.sub_self,_bv,if_pos rfl,mul_zero,add_zero];refine Finset.sum_bij (fun k _=>n - b' - k) ?_ ?_ ?_ ?_
          · intro k hk;simp only [Finset.mem_range] at hk;simp only [Finset.mem_Icc];omega
          · intro k₁ hk₁ k₂ hk₂ hEq;simp only [Finset.mem_range] at hk₁ hk₂;omega
          · intro a ha;simp only [Finset.mem_Icc] at ha;exact ⟨n - b' - a,Finset.mem_range.mpr (by omega),by omega⟩
          · intro k hk;simp only [Finset.mem_range] at hk
            rw [_p,_bh,_bv,if_neg (by omega),
              show n+1 - (n - b' - k) - (b'+1)=k by omega]
            simp
        rw [hlhs,Finset.sum_sigma',Finset.sum_sigma'];refine Finset.sum_nbij' (fun x=>⟨x.2,x.1⟩) (fun y=>⟨y.2,y.1⟩) ?_ ?_ ?_ ?_ ?_
        · intro x hx;rcases Finset.mem_sigma.mp hx with ⟨h1,h2⟩;simp only [Finset.mem_Icc,Finset.mem_range] at h1 h2;rw [Finset.mem_sigma];simp only [Finset.mem_Icc,Finset.mem_range];omega
        · intro y hy;rcases Finset.mem_sigma.mp hy with ⟨h1,h2⟩;simp only [Finset.mem_Icc,Finset.mem_range] at h1 h2;rw [Finset.mem_sigma];simp only [Finset.mem_Icc,Finset.mem_range];omega
        · intro _ _;rfl
        · intro _ _;rfl
        · intro _ _;rfl
  rw [map_sub,map_one] at hEq ⊢;linear_combination hEq
lemma _cZ (l:ℕ) :
    _i (_E ci - 1)*(_b1 ci (l+1) - _b1 ci 0) =
      _i (_dc ci l - 1)*(_b1 ci 1 - _b1 ci 0):=by
  have h1:=_cP ci (l:=1) (le_refl 1);rw [Nat.sub_self,_de] at h1;have h2:=_cP ci (l:=l+1) (by omega);rw [Nat.add_sub_cancel] at h2
  calc
    _i (_E ci - 1)*(_b1 ci (l+1) - _b1 ci 0)
        = _i (_dc ci l - 1)*(_i (_E ci - 1)*(_b1 ci 0+M_ps ci)):=by
          rw [h2];ring
    _=_i (_dc ci l - 1)*(_b1 ci 1 - _b1 ci 0):=by rw [← h1]
lemma _bg :
    coeff 0 (_E ci)=1 ∧
    coeff 1 (_E ci)=1 ∧
    coeff 2 (_E ci)=2 ∧
    coeff 3 (_E ci)=6:=by
  refine ⟨?_,?_,?_,?_⟩
  · rw [_E,_G,_I,ci.HPoly_0123.1];simp
  · rw [_E,_G,_I,ci.HPoly_0123.2.1];simp
  · rw [_E,_G,_I,ci.HPoly_0123.2.2.1];simp;norm_num
  · rw [_E,_G,_I,ci.HPoly_0123.2.2.2];simp;norm_num
lemma _6:IsUnit (_L (_E ci)):=by
  rw [isUnit_iff_constantCoeff,← coeff_zero_eq_constantCoeff,
    _2,(_bg ci).2.1]
  exact isUnit_one
lemma _a3:_E ci - 1=X*_L (_E ci):=by
  have h:=_aE (_E ci);rw [(_bg ci).1,map_one] at h;exact h.symm
lemma _cF {f g:PSQ} (h:(_E ci - 1)*f=(_E ci - 1)*g):f=g:=by
  rw [_a3,mul_assoc,mul_assoc] at h;have h':=_a5 h;exact (_6 ci).mul_left_cancel h'
lemma _bD {f g:PSP}
    (h:_i (_E ci - 1)*f=_i (_E ci - 1)*g):f=g:=by
  rw [_a3,map_mul,_bY,mul_assoc,mul_assoc] at h;have h':=_a5 h;have hu:IsUnit (_i (_L (_E ci))):=(_6 ci).map _i;exact hu.mul_left_cancel h'
noncomputable def _M:PSQ :=
  _L (_L (_E ci) - _E ci)*(((_6 ci).unit⁻¹:PSQˣ):PSQ)
lemma _dN :
    X*(_E ci - 1)*_M ci=(_E ci - 1) - X*_E ci:=by
  rw [_M,_a3];set invF:PSQ:=(((_6 ci).unit⁻¹:PSQˣ):PSQ);have qa:_L (_E ci)*invF=1:=(_6 ci).mul_val_inv;have hL:X*(X*_L (_E ci)) *
      (_L (_L (_E ci) - _E ci)*invF) =
      X*(X*_L (_L (_E ci) - _E ci)):=by
    calc
      X*(X*_L (_E ci)) *
          (_L (_L (_E ci) - _E ci)*invF)
          = X*(X*_L (_L (_E ci) - _E ci)) *
            (_L (_E ci)*invF):=by ring
      _=X*(X*_L (_L (_E ci) - _E ci)):=by
          rw [qa,mul_one]
  rw [hL,_aE];have h0:coeff 0 (_L (_E ci) - _E ci)=0:=by
    rw [map_sub,_2,(_bg ci).1,(_bg ci).2.1,sub_self]
  rw [h0,map_zero,sub_zero];ring
lemma _bc:_T 1 (_b1 ci 0)=_E ci - 1:=by
  rw [_dg,map_sub,map_one,_E]
lemma _b8:_T 1 (_b1 ci 1)=(_E ci - 1)*_M ci:=by
  apply _a5;have h1:X*_b1 ci 1=(_ag ci - 1) - X*W*_ag ci:=by
    rw [_dx,mul_sub,_aE,_I,ci.HPoly_0123.1,map_one];ring
  have h2:=congrArg (_T 1) h1;simp only [map_mul,map_sub,map_one,evalPS_X,_bf] at h2;rw [← _E] at h2;rw [h2,← mul_assoc,_dN];ring
lemma _ce (l:ℕ) :
    _T 1 (_b1 ci l)=(_E ci - 1)*(_M ci) ^ l ∧
    _dc ci l - 1=(_E ci - 1)*∑ i ∈ Finset.range (l+1),(_M ci) ^ i:=by
  induction l with
  | zero =>
    refine ⟨by rw [_bc];simp,?_⟩;rw [_de];simp
  | succ l ih =>
    have hrat:=congrArg (_T 1) (_cZ ci l);simp only [map_mul,map_sub,_9,_bc,_b8] at hrat;have hfac:(_E ci - 1)*(_T 1 (_b1 ci (l+1)) - (_E ci - 1)) =
        (_E ci - 1)*((_dc ci l - 1)*(_M ci - 1)):=by
      linear_combination hrat
    have hsub:=_cF ci hfac;have hU:_T 1 (_b1 ci (l+1))=(_E ci - 1)*(_M ci) ^ (l+1):=by
      have qc:(∑ i ∈ Finset.range (l+1),(_M ci) ^ i)*(_M ci - 1) =
          (_M ci) ^ (l+1) - 1:=geom_sum_mul (_M ci) (l+1)
      rw [ih.2] at hsub;have qb:_T 1 (_b1 ci (l+1)) - (_E ci - 1) =
          (_E ci - 1)*((_M ci) ^ (l+1) - 1):=by
        rw [← qc];linear_combination hsub
      linear_combination qb
    have he:_dc ci (l+1) - 1=(_E ci - 1)*∑ i ∈ Finset.range (l+2),(_M ci) ^ i:=by
      have he1:_dc ci (l+1) - 1=_T 1 (_dJ ci (l+1)):=by rw [_dc];ring
      have qa:_dJ ci (l+1)=_b1 ci (l+1)+W*_dJ ci l:=by
        rw [_bK,_bK,Finset.sum_range_succ',Finset.mul_sum];simp only [pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_add_right,pow_succ',mul_assoc,add_comm]
      have he0:_T 1 (_dJ ci l)=_dc ci l - 1:=by rw [_dc];ring
      rw [he1,qa,map_add,map_mul,_bf,one_mul,he0,hU,ih.2]
      conv_rhs=>rw [show l+2=(l+1)+1 from rfl,Finset.sum_range_succ]
      ring
    exact ⟨hU,he⟩
lemma _dh (m:ℕ) :
    _b1 ci m =
      _b1 ci 0+_i (∑ i ∈ Finset.range m,(_M ci) ^ i)*(_b1 ci 1 - _b1 ci 0):=by
  cases m with
  | zero=>simp
  | succ l =>
    have hrat:=_cZ ci l;rw [(_ce ci l).2,map_mul,mul_assoc] at hrat;have hsub:=_bD ci hrat;linear_combination hsub
noncomputable def _a6 (G:ℕ→PSP):PSP :=
  mk fun n =>
    ∑ a ∈ Finset.range (n+1),∑ l ∈ Finset.range (a+1),
      Polynomial.C (ci.hCount a l:ℚ)*coeff (n - a) (G l)
lemma _as (G:ℕ→PSP) (n:ℕ) :
    coeff n (_a6 ci G) =
      ∑ a ∈ Finset.range (n+1),∑ l ∈ Finset.range (a+1),
        Polynomial.C (ci.hCount a l:ℚ)*coeff (n - a) (G l) :=
  coeff_mk n _
lemma _dC (G₁ G₂:ℕ→PSP) :
    _a6 ci (fun l=>G₁ l+G₂ l)=_a6 ci G₁+_a6 ci G₂:=by
  apply ext;intro n;simp only [_as,map_add,mul_add,Finset.sum_add_distrib]
lemma _cj (G₁ G₂:ℕ→PSP) :
    _a6 ci (fun l=>G₁ l - G₂ l)=_a6 ci G₁ - _a6 ci G₂:=by
  apply ext;intro n;simp only [_as,map_sub,mul_sub,Finset.sum_sub_distrib]
lemma _Z (A:PSP) (G:ℕ→PSP) :
    _a6 ci (fun l=>A*G l)=A*_a6 ci G:=by
  apply ext;intro n;rw [_as,_f]
  simp_rw [_f,_as,Finset.mul_sum]
  have hlhs :
      (∑ a ∈ Finset.range (n+1),∑ l ∈ Finset.range (a+1),
        ∑ r ∈ Finset.range (n - a+1),
          Polynomial.C (ci.hCount a l:ℚ)*(coeff r A*coeff (n - a - r) (G l))) =
      ∑ a ∈ Finset.range (n+1),∑ r ∈ Finset.range (n - a+1),
        ∑ l ∈ Finset.range (a+1),
          coeff r A*(Polynomial.C (ci.hCount a l:ℚ)*coeff (n - a - r) (G l)):=by
    refine Finset.sum_congr rfl fun a _=>?_;rw [Finset.sum_comm];refine Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun l _=>by ring
  rw [hlhs]
  conv_lhs=>rw [Finset.sum_sigma']
  conv_rhs=>rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x=>⟨x.2,x.1⟩) (fun y=>⟨y.2,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx;rcases Finset.mem_sigma.mp hx with ⟨h1,h2⟩;simp only [Finset.mem_range] at h1 h2;rw [Finset.mem_sigma];simp only [Finset.mem_range];omega
  · intro y hy;rcases Finset.mem_sigma.mp hy with ⟨h1,h2⟩;simp only [Finset.mem_range] at h1 h2;rw [Finset.mem_sigma];simp only [Finset.mem_range];omega
  · intro _ _;rfl
  · intro _ _;rfl
  · intro x hx;rcases Finset.mem_sigma.mp hx with ⟨h1,h2⟩;simp only [Finset.mem_range] at h1 h2;dsimp only;refine Finset.sum_congr rfl fun l _=>?_;rw [show n - x.1 - x.2=n - x.2 - x.1 by omega]
lemma _cw:_a6 ci (fun l=>W ^ l)=_ag ci:=by
  apply ext;intro n;rw [_as,_I,ci.HPoly_eq_sum_hCount];rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self];refine Finset.sum_congr rfl fun l _=>?_
    rw [show W ^ l=C (Polynomial.X ^ l) from by rw [W,map_pow],
      coeff_zero_C,Polynomial.C_eq_natCast]
  · intro a ha hne;have hpos:n - a≠0:=by simp only [Finset.mem_range] at ha;omega
    refine Finset.sum_eq_zero fun l _=>?_
    rw [show W ^ l=C (Polynomial.X ^ l) from by rw [W,map_pow],
      coeff_C,if_neg hpos,mul_zero]
  · intro h;exact (h (Finset.mem_range.mpr (by omega))).elim
lemma _dB:_a6 ci (fun _=>1)=_i (_E ci):=by
  apply ext;intro n;rw [_as,_p,_E,_G,_I,ci.HPoly_eq_sum_hCount];rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self,coeff_one,↓reduceIte,mul_one,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_natCast,Polynomial.eval_pow,Polynomial.eval_X,one_pow,
      mul_one,map_sum]
  · intro a ha hne;have hpos:n - a≠0:=by simp only [Finset.mem_range] at ha;omega
    refine Finset.sum_eq_zero fun l _=>?_;rw [coeff_one,if_neg hpos,mul_zero]
  · intro h;exact (h (Finset.mem_range.mpr (by omega))).elim
lemma _b7 :
    _a6 ci (fun l=>_i ((_M ci) ^ l))=_i (_T (_M ci) (_ag ci)):=by
  apply ext;intro n;rw [_as,_p];change _=Polynomial.C (coeff n (_N (_M ci) (_ag ci)));rw [_x,map_sum];refine Finset.sum_congr rfl fun a _=>?_;rw [_I,ci.HPoly_eq_sum_hCount,map_sum,map_sum,map_sum];refine Finset.sum_congr rfl fun l _=>?_;rw [_p,map_mul,Polynomial.aeval_X_pow,Polynomial.aeval_natCast,← map_mul];congr 1
  rw [show (ci.hCount a l:PSQ)*(_M ci) ^ l=C (ci.hCount a l:ℚ)*(_M ci) ^ l by
    rw [map_natCast],coeff_C_mul]
noncomputable def _du:PSQ:=_T (_M ci) (_ag ci)
noncomputable def _bT:PSP:=_a6 ci (fun l=>∑ j ∈ Finset.range (l+1),W ^ j)
noncomputable def _cQ:PSP :=
  _a6 ci (fun l=>∑ j ∈ Finset.range (l+1),W ^ j*_i ((_M ci) ^ (l - j)))
noncomputable def _c1:PSP :=
  _a6 ci (fun l=>∑ j ∈ Finset.range (l+1),
    W ^ j*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i))
lemma hS1_comb:(W - 1)*_bT ci=W*_ag ci - _i (_E ci):=by
  rw [_bT,← _Z];have hfn:(fun l=>(W - 1)*∑ j ∈ Finset.range (l+1),W ^ j)=fun l=>W*W ^ l - 1:=by
    funext l
    rw [mul_comm,geom_sum_mul,pow_succ']
  rw [hfn,_cj,_Z,_cw,_dB]
lemma hS2_comb :
    (_i (_M ci) - W)*_cQ ci=_i (_M ci*_du ci) - W*_ag ci:=by
  rw [_cQ,← _Z]
  have hfn:(fun l=>(_i (_M ci) - W) *
      ∑ j ∈ Finset.range (l+1),W ^ j*_i ((_M ci) ^ (l - j))) =
      fun l=>_i (_M ci)*_i ((_M ci) ^ l) - W*W ^ l:=by
    funext l
    have qa:(∑ j ∈ Finset.range (l+1),W ^ j*_i ((_M ci) ^ (l - j))) =
        ∑ j ∈ Finset.range (l+1),(_i (_M ci)) ^ j*W ^ (l+1 - 1 - j):=by
      rw [← Finset.sum_range_reflect (fun j=>W ^ j*_i ((_M ci) ^ (l - j))) (l+1)];refine Finset.sum_congr rfl fun j hj=>?_;have hjl:j ≤ l:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj);rw [show l+1 - 1 - j=l - j by omega,show l - (l - j)=j by omega,map_pow,mul_comm]
    rw [qa,mul_comm,geom_sum₂_mul (_i (_M ci)) W (l+1),pow_succ',pow_succ',map_pow]
  rw [hfn,_cj,_Z,_Z,_b7,_cw,
    ← map_mul,_du]
lemma hQ_comb:(_i (_M ci) - 1)*_c1 ci=_cQ ci - _bT ci:=by
  rw [_c1,← _Z]
  have hfn:(fun l=>(_i (_M ci) - 1) *
      ∑ j ∈ Finset.range (l+1),W ^ j*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i)) =
      fun l=>(∑ j ∈ Finset.range (l+1),W ^ j*_i ((_M ci) ^ (l - j))) -
        (∑ j ∈ Finset.range (l+1),W ^ j):=by
    funext l
    rw [Finset.mul_sum,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun j _=>?_;have qa:(_i (_M ci) - 1)*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i) =
        _i ((_M ci) ^ (l - j)) - 1:=by
      rw [← map_one _i,← map_sub,← map_mul,mul_comm,geom_sum_mul,map_sub,map_one]
    calc
      (_i (_M ci) - 1)*(W ^ j*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i))
          = W ^ j*((_i (_M ci) - 1)*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i)):=by ring
      _=W ^ j*(_i ((_M ci) ^ (l - j)) - 1):=by rw [qa]
      _=W ^ j*_i ((_M ci) ^ (l - j)) - W ^ j:=by ring
  rw [hfn,_cj,_cQ,_bT]
lemma _dm :
    _a6 ci (_dJ ci) =
      (_ag ci - 1)*_bT ci +
        (_L (_ag ci) - W*_ag ci - (_ag ci - 1))*_c1 ci:=by
  have hfn:_dJ ci=fun l =>
      (_ag ci - 1)*(∑ j ∈ Finset.range (l+1),W ^ j) +
      (_L (_ag ci) - W*_ag ci - (_ag ci - 1)) *
        (∑ j ∈ Finset.range (l+1),W ^ j*_i (∑ i ∈ Finset.range (l - j),(_M ci) ^ i)):=by
    funext l
    rw [_bK,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib];refine Finset.sum_congr rfl fun j _=>?_;rw [_dh ci (l - j),_dg,_dx];ring
  rw [hfn,_dC,_Z,_Z,_bT,_c1]
lemma _dD :
    (1 - X*W) *
      (_ag ci - (1+X*_ag ci +
        X*((_ag ci - 1)*_bT ci +
          (_L (_ag ci) - W*_ag ci - (_ag ci - 1))*_c1 ci))) =
      X*(W - 1):=by
  rw [← _dm];set G:PSP:=_ag ci - (1+X*_ag ci+X*_a6 ci (_dJ ci));have hG0:coeff 0 G=0:=by
    dsimp only [G]
    rw [map_sub,map_add,map_add,_I,coeff_one,
      _C,_C,ci.HPoly_0123.1]
    simp
  have qa:∀ n,coeff (n+1) G=Polynomial.X ^ (n+1) - Polynomial.X ^ n:=by
    intro n;dsimp only [G]
    rw [map_sub,map_add,map_add,_I,coeff_one,if_neg (by omega),
      _s,_s,_I,_as]
    have hsum :
        (∑ a ∈ Finset.range (n+1),∑ l ∈ Finset.range (a+1),
          Polynomial.C (ci.hCount a l:ℚ)*coeff (n - a) (_dJ ci l)) =
        ∑ a ∈ Finset.range n,∑ l ∈ Finset.range (a+1),
          (ci.hCount a l:Polynomial ℚ)*ci.EPoly l (n - a):=by
      rw [Finset.sum_range_succ,Nat.sub_self]
      have qb:(∑ l ∈ Finset.range (n+1),
          Polynomial.C (ci.hCount n l:ℚ)*coeff 0 (_dJ ci l))=0:=by
        refine Finset.sum_eq_zero fun l _=>?_;rw [_bZ,if_pos rfl,mul_zero]
      rw [qb,add_zero];refine Finset.sum_congr rfl fun a ha=>Finset.sum_congr rfl fun l _=>?_;have han:a < n:=Finset.mem_range.mp ha;rw [_bZ,if_neg (by omega),Polynomial.C_eq_natCast]
    rw [hsum,ci.HPoly_succ n];ring
  apply ext;intro m;rw [sub_mul,one_mul,mul_assoc,map_sub]
  cases m with
  | zero =>
    rw [_C,_C,hG0,sub_zero]
  | succ m =>
    rw [_s,_s,_q]
    cases m with
    | zero =>
      rw [qa 0,hG0,mul_zero,sub_zero,map_sub,_bC,coeff_one];simp
    | succ m =>
      rw [qa (m+1),qa m,map_sub,_bC,coeff_one];simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,sub_self];ring
theorem _cs :
    _o (_ag ci) (_E ci) (_M ci) (_du ci)
      (_bT ci) (_cQ ci) (_c1 ci) where
  hF:=rfl
  hHY:=rfl
  h0:=by rw [_I];exact ci.HPoly_0123.1
  h1:=by rw [_I];exact ci.HPoly_0123.2.1
  h2:=by rw [_I];exact ci.HPoly_0123.2.2.1
  h3:=by rw [_I];exact ci.HPoly_0123.2.2.2
  hY:=_dN ci
  hS1:=hS1_comb ci
  hS2:=hS2_comb ci
  hQ:=hQ_comb ci
  hMain:=_dD ci
theorem _cq (k:ℕ) :
    (k+4)*ci.dCard (k+4) =
      (7*k+6)*ci.dCard (k+3)+(8*k+28)*ci.dCard (k+2):=by
  have hq:=_ci (_cs ci) k;simp only [_bo] at hq
  exact_mod_cast hq
end ContractionAndCatalytic
end A022558Alg
namespace A022558Comb
lemma HPoly_eval1 (n:ℕ):(HPoly n).eval 1=((_A n).card:ℚ):=by
  unfold HPoly;rw [Polynomial.eval_finsetSum];simp [Polynomial.eval_pow,Polynomial.eval_X]
lemma EPoly_eval1 (l b:ℕ):(EPoly l b).eval 1=((_aj l b).card:ℚ):=by
  unfold EPoly;rw [Polynomial.eval_finsetSum];simp [Polynomial.eval_pow,Polynomial.eval_X]
noncomputable def _bM:A022558Alg._dk where
  dCard n:=(_A n).card
  hCount:=hCount
  HPoly:=HPoly
  EPoly:=EPoly
  UPoly:=UPoly
  SPoly:=SPoly
  eCard l b:=(_aj l b).card
  zCard l b k:=(_aa l b k).card
  qCard l b k:=(_Y l b k).card
  tCard s c h:=(_aq s c h).card
  HPoly_eval1:=HPoly_eval1
  EPoly_eval1:=EPoly_eval1
  HPoly_eq_sum_hCount:=HPoly_eq_sum_hCount
  HPoly_0123:=HPoly_0123
  HPoly_succ:=HPoly_succ
  EPoly_eq_sum_U:=fun hb=>EPoly_eq_sum_U _ _ hb
  UPoly_zero:=fun hb=>UPoly_zero _ hb
  UPoly_one:=fun hb=>UPoly_one _ hb
  SPoly_zero:=fun ha=>SPoly_zero ha
  UPoly_eq_sum_Z_S:=fun hl hn=>UPoly_eq_sum_Z_S hl hn
  Z_b0_zero:=fun hl=>_b3 hl
  Z_b0_pos:=fun hl hk=>_bF hl hk
  Z_b1:=fun hl=>_dQ hl
  Q0_succ:=_bV
  Q0_one:=_cR
  T00:=T00_card
  T_vanish:=fun hc hh=>T_vanish hc hh
  Q_step:=fun hl hb=>_dq hl hb
  Z_decomp:=fun hl hb=>_c7 hl hb
end A022558Comb
theorem OMA.solution:OMA.R_oeis_a022558_R1.H2:=by
  intro k;have hrec:=A022558Alg._cq A022558Comb._bM k;dsimp only [A022558Comb._bM] at hrec
  rw [A022558Comb._aS,A022558Comb._aS,A022558Comb._aS,
    A022558Comb._1,A022558Comb._1,
    A022558Comb._1]
  exact hrec
