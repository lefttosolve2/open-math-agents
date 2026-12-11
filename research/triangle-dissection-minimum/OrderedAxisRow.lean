import AxisFlowData
import Mathlib.Data.Finset.Sort
namespace TriLower

structure OrderedAxisRow {n : ℕ} (scale : ℕ) (w : Fin n→ℤ) where
  r : ℕ
  height : Fin (r+2) ↪o ℤ
  source : Fin (r+2)
  sink : Fin (r+2)
  tail : Fin n→Fin (r+2)
  head : Fin n→Fin (r+2)
  atSource : height source=0
  atSink : height sink=scale
  lowest : ∀ u,source≤u
  highest : ∀ u,u≤ sink
  width : ∀ v,height (head v)-height (tail v)=w v
  simple : Function.Injective (fun v => (tail v,head v))
  loopless : ∀ v,tail v≠head v
  incidence : ∀ u,u=sink ∨ ∃ v,tail v=u
  edge : ∀ u,(∑ v,if tail v=u then w v else 0)=if u=source then (scale:ℤ) else 0
  degree : ∀ u,((Finset.univ.filter (fun v=>head v=u)).card:ℤ)-
    (Finset.univ.filter (fun v=>tail v=u)).card=(if u=sink then 1 else 0)-(if u=source then 1 else 0)
  sinkOut : ∀ v,tail v≠sink
  sourceOut : 2≤(Finset.univ.filter (fun v=>tail v=source)).card

theorem ordered_row_of_flow {n D : ℕ} {w a : Fin n→ℤ} (hD : 0<D)
    (wn : ∀ v,w v≠0) (wi : Function.Injective w) (F : AxisFlowData D w a) :
    ∃ R : OrderedAxisRow D w, ∀ v,R.height (R.tail v)=a v := by
  classical
  let V := insert (D:ℤ) (Finset.univ.image a)
  have sourceExists : ∃ v,a v=0 := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(Finset.univ.filter (fun v=>a v=0)).card by have := F.outer; omega)
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  have am (v) : a v∈V := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have start : (0:ℤ)∈V := by obtain ⟨v,e⟩ := sourceExists; exact e ▸ am v
  have finish : (D:ℤ)∈V := Finset.mem_insert_self ..
  let r := V.card-2
  have count : V.card=r+2 := by
    have inc : ({0,(D:ℤ)} : Finset ℤ) ⊆ V := Finset.insert_subset start (Finset.singleton_subset_iff.mpr finish)
    have c := Finset.card_le_card inc
    rw [Finset.card_pair (by exact_mod_cast Nat.ne_of_lt hD : (0:ℤ)≠D)] at c
    dsimp [r]; omega
  let P := V.orderIsoOfFin count
  let h := V.orderEmbOfFin count
  let idx (u : ℤ) (hu : u∈V) := P.symm ⟨u,hu⟩
  have val (u : ℤ) (hu : u∈V) : h (idx u hu)=u := congrArg Subtype.val (P.apply_symm_apply ⟨u,hu⟩)
  have bm (v) : a v+w v∈V := by
    by_cases last : a v+w v=(D:ℤ)
    · exact last ▸ finish
    by_contra no
    have absent (u) : a u≠a v+w v := fun e => no (e ▸ am u)
    have empty : (Finset.univ.filter (fun u=>a u=a v+w v))=∅ := Finset.filter_false_of_mem (fun u _ => absent u)
    have non : 0<(Finset.univ.filter (fun u=>a u+w u=a v+w v)).card := Finset.card_pos.mpr
      ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have deg := F.degree (a v+w v)
    rw [empty,Finset.card_empty,if_neg (Ne.symm last)] at deg
    split_ifs at deg <;> omega
  let s := idx 0 start
  let t := idx D finish
  let tail (v) := idx (a v) (am v)
  let head (v) := idx (a v+w v) (bm v)
  have orig : h s=0 := val ..
  have term : h t=(D:ℤ) := val ..
  have ht (v) : h (tail v)=a v := val ..
  have hd (v) : h (head v)=a v+w v := val ..
  have inV (u) : h u=(D:ℤ) ∨ ∃ v,a v=h u := by
    have mem : h u∈V := Finset.orderEmbOfFin_mem V count u
    simpa only [V,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] using mem
  have tailEq (u v) : tail v=u ↔ a v=h u := by rw [←ht,h.injective.eq_iff]
  have headEq (u v) : head v=u ↔ a v+w v=h u := by rw [←hd,h.injective.eq_iff]
  have sourceEq (u) : u=s ↔ h u=0 := by rw [←orig,h.injective.eq_iff]
  have sinkEq (u) : u=t ↔ h u=(D:ℤ) := by rw [←term,h.injective.eq_iff]
  have pos : (0:ℤ)<D := by exact_mod_cast hD
  refine ⟨⟨r,h,s,t,tail,head,orig,term,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,ht⟩
  · intro u
    apply h.le_iff_le.mp
    rw [orig]
    rcases inV u with E|⟨v,e⟩
    · linarith
    · exact e ▸ (F.bounds v).1
  · intro u
    apply h.le_iff_le.mp
    rw [term]
    rcases inV u with E|⟨v,e⟩
    · exact E.le
    · exact e ▸ (F.bounds v).2.1.le
  · intro v; rw [hd,ht]; ring
  · intro u v eq
    have l : tail u=tail v := congrArg Prod.fst eq
    have r : head u=head v := congrArg Prod.snd eq
    have aeq := congrArg h l
    have beq := congrArg h r
    rw [ht,ht] at aeq
    rw [hd,hd] at beq
    exact wi (by omega)
  · intro v e
    have eq := congrArg h e
    rw [ht,hd] at eq
    exact wn v (by omega)
  · intro u
    rcases inV u with ult|⟨v,vt⟩
    · exact Or.inl ((sinkEq u).2 ult)
    · exact Or.inr ⟨v,(tailEq u v).2 vt⟩
  · intro u
    simp_rw [tailEq,sourceEq]
    exact F.edge _
  · intro u
    simp_rw [headEq,tailEq,sinkEq,sourceEq]
    simpa only [eq_comm (a:= (D:ℤ)) (b:=h u),eq_comm (a:=(0:ℤ)) (b:=h u)] using F.degree (h u)
  · intro v e
    have eq := (tailEq t v).1 e
    rw [term] at eq
    exact (F.bounds v).2.1.ne eq
  · simpa only [tailEq,orig] using F.outer

end TriLower
