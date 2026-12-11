import OMAReductions.R_oeis_a290653_R1_H2_R1

/-!
# Incompatibility of three ordered integer flow systems

For each axis, sort the occupied heights. At an interior height the average
height of the outgoing edges' other endpoints equals that height. These
harmonic equations and the outer endpoint heights determine every height up
to scale. The finite enumeration visits every possible ordered adjacency list,
tests its integer height certificate, and retains admissible signed width and
base-height lists. No triple of retained axis lists has both common signed
widths and the required sum of base heights for every tile.
-/

section
namespace TriLower


structure AxisFlowData {n : ℕ} (scale : ℕ) (width : Fin n→ℤ) (start : Fin n→ℤ) : Prop where
  bounds : ∀ v, 0≤ start v ∧ start v< scale ∧ 0≤ start v+width v ∧ start v+width v≤ scale
  edge : ∀ h, (∑ v,if start v=h then width v else 0)=if h=0 then (scale:ℤ) else 0
  degree : ∀ h, ((Finset.univ.filter (fun v=>start v+width v=h)).card:ℤ)-
    (Finset.univ.filter (fun v=>start v=h)).card=(if (scale:ℤ)=h then 1 else 0)-(if 0=h then 1 else 0)
  outer : 2≤(Finset.univ.filter (fun v => start v=0)).card

end TriLower
end

section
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
end

section
namespace TriLower


/-- The common edge labels are the signed widths in increasing order. The three
base heights of each edge add to the outer scale minus its signed width. -/
structure CompatibleRows (n : ℕ) where
  D : ℕ
  positive : 0<D
  bound : D^2≤3^n
  w : Fin n ↪o ℤ
  nonzero : ∀ v,w v≠0
  posCount : 7≤(Finset.univ.filter (fun v=>0<w v)).card
  negCount : 4≤(Finset.univ.filter (fun v=>w v<0)).card
  row : Fin 3 → OrderedAxisRow D w
  tile : ∀ v,w v+∑ i,(row i).height ((row i).tail v)=D

end TriLower
end

section
namespace TriLower

/-- Integer base heights and signed tile widths along the three outer normals. -/
def integerFlowWitness (n : ℕ) : Prop :=
  ∃ (D : ℕ) (w : Fin n ↪o ℤ) (a : Fin 3 → Fin n → ℤ), 0 < D ∧ D^2 ≤ 3^n ∧
    (∀ v, w v ≠ 0) ∧ 7 ≤ (Finset.univ.filter (fun v => 0 < w v)).card ∧
    4 ≤ (Finset.univ.filter (fun v => w v < 0)).card ∧
    (∀ i, (∀ v, 0 ≤ a i v ∧ a i v < D ∧ 0 ≤ a i v + w v ∧ a i v + w v ≤ D) ∧
      (∀ h, (∑ v, if a i v = h then w v else 0) = if h = 0 then (D : ℤ) else 0) ∧
      (∀ h, ((Finset.univ.filter (fun v => a i v + w v = h)).card : ℤ) -
        (Finset.univ.filter (fun v => a i v = h)).card =
        (if (D : ℤ) = h then 1 else 0) - (if 0 = h then 1 else 0)) ∧
      2 ≤ (Finset.univ.filter (fun v => a i v = 0)).card) ∧
    ∀ v, w v + ∑ i, a i v = D

theorem compatibleRows_of_integerFlowWitness {n : ℕ} (h : integerFlowWitness n) : Nonempty (CompatibleRows n) := by
  classical
  obtain ⟨D,w,a,hd,db,nonzero,pos,neg,flow,tile⟩ := h
  have F (i) : AxisFlowData D w (a i) := ⟨(flow i).1, (flow i).2.1, (flow i).2.2.1, (flow i).2.2.2⟩
  choose row tails using fun i => ordered_row_of_flow hd nonzero w.injective (F i)
  refine ⟨⟨D,hd,db,w,nonzero,pos,neg,row,?_⟩⟩
  simpa only [tails] using tile

end TriLower
end

section
namespace TriLower

structure AxisRow where
  denom : ℕ
  width : List ℤ
  base : List ℤ
  deriving DecidableEq, Repr

def axisCatalog : ℕ → List AxisRow
  | 12 => [⟨18, [-7, -4, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11], [7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 0, 7]⟩,
      ⟨19, [-8, -4, -3, -2, -1, 1, 2, 4, 5, 6, 8, 11], [8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 0, 8]⟩,
      ⟨19, [-7, -5, -3, -2, -1, 1, 2, 3, 5, 7, 8, 11], [7, 14, 11, 9, 8, 8, 9, 11, 14, 7, 0, 0]⟩,
      ⟨19, [-7, -5, -3, -2, -1, 1, 2, 3, 5, 7, 8, 11], [12, 5, 8, 10, 11, 11, 10, 8, 5, 12, 0, 0]⟩,
      ⟨19, [-6, -5, -4, -3, -2, 2, 3, 4, 5, 6, 9, 10], [6, 14, 10, 9, 12, 12, 9, 10, 14, 6, 0, 0]⟩,
      ⟨19, [-6, -5, -4, -3, -2, 2, 3, 4, 5, 6, 9, 10], [13, 5, 9, 10, 7, 7, 10, 9, 5, 13, 0, 0]⟩,
      ⟨20, [-7, -6, -3, -2, -1, 1, 2, 3, 6, 7, 9, 11], [7, 14, 11, 9, 8, 8, 9, 11, 14, 7, 0, 0]⟩,
      ⟨20, [-7, -6, -3, -2, -1, 1, 2, 3, 6, 7, 9, 11], [13, 6, 9, 11, 12, 12, 11, 9, 6, 13, 0, 0]⟩,
      ⟨21, [-8, -5, -4, -2, -1, 1, 2, 4, 5, 8, 10, 11], [8, 16, 12, 10, 11, 11, 10, 12, 16, 8, 0, 0]⟩,
      ⟨21, [-8, -5, -4, -2, -1, 1, 2, 4, 5, 8, 10, 11], [13, 5, 9, 11, 10, 10, 11, 9, 5, 13, 0, 0]⟩]
  | 13 => [⟨23, [-11, -5, -3, -2, -1, 1, 2, 3, 4, 5, 7, 11, 12], [11, 18, 15, 13, 12, 12, 13, 15, 11, 18, 11, 0, 0]⟩,
      ⟨23, [-11, -5, -3, -2, -1, 1, 2, 3, 4, 5, 7, 11, 12], [12, 7, 4, 2, 1, 1, 2, 4, 0, 7, 0, 12, 0]⟩,
      ⟨24, [-11, -6, -3, -2, -1, 1, 2, 3, 4, 6, 7, 11, 13], [11, 18, 15, 13, 12, 12, 13, 15, 11, 18, 11, 0, 0]⟩,
      ⟨24, [-11, -6, -3, -2, -1, 1, 2, 3, 4, 6, 7, 11, 13], [13, 7, 4, 2, 1, 1, 2, 4, 0, 7, 0, 13, 0]⟩,
      ⟨24, [-11, -5, -4, -2, -1, 1, 2, 3, 4, 5, 8, 11, 13], [11, 19, 15, 13, 14, 14, 13, 11, 15, 19, 11, 0, 0]⟩,
      ⟨24, [-11, -5, -4, -2, -1, 1, 2, 3, 4, 5, 8, 11, 13], [13, 8, 4, 2, 3, 3, 2, 0, 4, 8, 0, 13, 0]⟩,
      ⟨24, [-9, -7, -6, -4, -1, 1, 4, 5, 6, 7, 8, 9, 11], [15, 7, 6, 11, 7, 6, 11, 6, 0, 0, 7, 15, 0]⟩,
      ⟨24, [-8, -6, -5, -4, -3, 1, 3, 4, 5, 6, 7, 11, 13], [11, 6, 11, 7, 3, 6, 3, 7, 6, 0, 0, 0, 11]⟩,
      ⟨24, [-7, -6, -5, -4, -3, -1, 3, 4, 5, 6, 8, 11, 13], [11, 11, 5, 4, 8, 5, 8, 4, 0, 5, 0, 0, 11]⟩,
      ⟨25, [-11, -7, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11, 14], [11, 18, 14, 16, 17, 17, 16, 14, 11, 11, 18, 0, 0]⟩,
      ⟨25, [-11, -7, -3, -2, -1, 1, 2, 3, 5, 6, 7, 11, 14], [14, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 14, 0]⟩,
      ⟨25, [-11, -6, -4, -2, -1, 1, 2, 3, 4, 6, 8, 11, 14], [11, 19, 15, 13, 14, 14, 13, 11, 15, 19, 11, 0, 0]⟩,
      ⟨25, [-11, -6, -4, -2, -1, 1, 2, 3, 4, 6, 8, 11, 14], [14, 8, 4, 2, 3, 3, 2, 0, 4, 8, 0, 14, 0]⟩,
      ⟨26, [-13, -5, -4, -3, -2, 2, 3, 4, 5, 7, 9, 10, 13], [13, 5, 9, 10, 7, 7, 10, 9, 5, 0, 0, 0, 13]⟩,
      ⟨26, [-11, -7, -4, -2, -1, 1, 2, 3, 4, 7, 9, 10, 15], [11, 7, 11, 9, 10, 10, 9, 7, 7, 0, 0, 0, 11]⟩,
      ⟨27, [-11, -8, -4, -2, -1, 1, 2, 4, 5, 6, 8, 11, 16], [11, 19, 15, 17, 16, 16, 17, 15, 11, 11, 19, 0, 0]⟩,
      ⟨27, [-11, -8, -4, -2, -1, 1, 2, 4, 5, 6, 8, 11, 16], [16, 8, 4, 6, 5, 5, 6, 4, 0, 0, 8, 16, 0]⟩,
      ⟨28, [-14, -7, -3, -2, -1, 1, 2, 3, 7, 8, 9, 11, 14], [14, 7, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]⟩]
  | 14 => [⟨29, [-9, -7, -6, -5, -4, -1, 1, 4, 5, 6, 7, 9, 13, 16], [9, 16, 23, 18, 13, 17, 17, 13, 18, 23, 16, 9, 0, 0]⟩,
      ⟨29, [-9, -7, -6, -5, -4, -1, 1, 4, 5, 6, 7, 9, 13, 16], [20, 13, 6, 11, 16, 12, 12, 16, 11, 6, 13, 20, 0, 0]⟩,
      ⟨30, [-12, -7, -4, -3, -2, -1, 1, 2, 3, 5, 7, 11, 12, 18], [12, 19, 19, 15, 17, 18, 18, 17, 15, 12, 12, 19, 0, 0]⟩,
      ⟨30, [-12, -7, -4, -3, -2, -1, 1, 2, 3, 5, 7, 11, 12, 18], [18, 7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 18, 0]⟩,
      ⟨31, [-13, -7, -5, -4, -3, -1, 3, 4, 5, 6, 7, 8, 13, 18], [13, 24, 18, 17, 21, 18, 21, 17, 13, 18, 24, 13, 0, 0]⟩,
      ⟨31, [-13, -7, -5, -4, -3, -1, 3, 4, 5, 6, 7, 8, 13, 18], [18, 11, 5, 4, 8, 5, 8, 4, 0, 5, 11, 0, 18, 0]⟩,
      ⟨31, [-13, -7, -4, -3, -2, -1, 1, 2, 3, 6, 7, 11, 13, 18], [13, 20, 20, 16, 18, 19, 19, 18, 16, 13, 13, 20, 0, 0]⟩,
      ⟨31, [-13, -7, -4, -3, -2, -1, 1, 2, 3, 6, 7, 11, 13, 18], [18, 7, 7, 3, 5, 6, 6, 5, 3, 0, 0, 7, 18, 0]⟩,
      ⟨31, [-12, -7, -5, -3, -2, -1, 1, 2, 3, 5, 8, 11, 12, 19], [12, 12, 5, 8, 10, 11, 11, 10, 8, 5, 0, 0, 0, 12]⟩,
      ⟨32, [-13, -8, -6, -4, -3, 1, 3, 4, 5, 6, 7, 8, 13, 19], [13, 24, 19, 20, 16, 19, 16, 20, 19, 13, 13, 24, 0, 0]⟩,
      ⟨32, [-13, -8, -6, -4, -3, 1, 3, 4, 5, 6, 7, 8, 13, 19], [19, 11, 6, 7, 3, 6, 3, 7, 6, 0, 0, 11, 19, 0]⟩,
      ⟨32, [-13, -8, -4, -3, -2, -1, 1, 2, 4, 5, 8, 11, 13, 19], [13, 21, 17, 21, 19, 18, 18, 19, 17, 13, 13, 21, 0, 0]⟩,
      ⟨32, [-13, -8, -4, -3, -2, -1, 1, 2, 4, 5, 8, 11, 13, 19], [19, 8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 8, 19, 0]⟩,
      ⟨32, [-13, -6, -5, -4, -3, -2, 2, 3, 4, 5, 9, 10, 13, 19], [13, 13, 5, 9, 10, 7, 7, 10, 9, 5, 0, 0, 0, 13]⟩,
      ⟨32, [-12, -11, -8, -5, -2, 2, 3, 5, 7, 8, 9, 11, 12, 13], [20, 11, 8, 13, 13, 11, 8, 8, 13, 0, 11, 0, 20, 0]⟩,
      ⟨32, [-12, -8, -5, -3, -2, -1, 1, 2, 3, 5, 8, 12, 13, 19], [12, 24, 19, 16, 14, 13, 13, 14, 16, 19, 24, 12, 0, 0]⟩,
      ⟨32, [-12, -8, -5, -3, -2, -1, 1, 2, 3, 5, 8, 12, 13, 19], [20, 8, 13, 16, 18, 19, 19, 18, 16, 13, 8, 20, 0, 0]⟩,
      ⟨32, [-11, -8, -6, -5, -4, -1, 1, 4, 6, 7, 8, 9, 15, 17], [15, 8, 15, 9, 4, 9, 8, 4, 9, 8, 0, 0, 0, 15]⟩,
      ⟨32, [-10, -9, -8, -7, -4, 1, 3, 4, 7, 8, 9, 10, 13, 15], [10, 9, 17, 17, 13, 9, 10, 13, 10, 9, 0, 0, 0, 17]⟩,
      ⟨32, [-10, -8, -7, -5, -4, -1, 1, 4, 5, 7, 8, 10, 15, 17], [10, 24, 17, 15, 20, 16, 16, 20, 15, 17, 24, 10, 0, 0]⟩,
      ⟨32, [-10, -8, -7, -5, -4, -1, 1, 4, 5, 7, 8, 10, 15, 17], [22, 8, 15, 17, 12, 16, 16, 12, 17, 15, 8, 22, 0, 0]⟩,
      ⟨32, [-9, -8, -7, -6, -4, -3, 3, 4, 6, 7, 8, 9, 15, 17], [9, 17, 25, 15, 21, 18, 18, 21, 15, 25, 17, 9, 0, 0]⟩,
      ⟨32, [-9, -8, -7, -6, -4, -3, 3, 4, 6, 7, 8, 9, 15, 17], [23, 15, 7, 17, 11, 14, 14, 11, 17, 7, 15, 23, 0, 0]⟩,
      ⟨32, [-9, -8, -7, -6, -4, -1, 1, 4, 5, 6, 8, 11, 15, 17], [15, 15, 7, 6, 11, 7, 6, 11, 6, 0, 7, 0, 0, 15]⟩,
      ⟨32, [-9, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 9, 13, 19], [9, 17, 25, 19, 13, 18, 18, 13, 19, 25, 17, 9, 0, 0]⟩,
      ⟨32, [-9, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 9, 13, 19], [23, 15, 7, 13, 19, 14, 14, 19, 13, 7, 15, 23, 0, 0]⟩,
      ⟨33, [-14, -8, -4, -3, -2, -1, 1, 2, 4, 6, 8, 11, 14, 19], [14, 22, 18, 22, 20, 19, 19, 20, 18, 14, 14, 22, 0, 0]⟩,
      ⟨33, [-14, -8, -4, -3, -2, -1, 1, 2, 4, 6, 8, 11, 14, 19], [19, 8, 4, 8, 6, 5, 5, 6, 4, 0, 0, 8, 19, 0]⟩,
      ⟨33, [-14, -7, -6, -5, -3, 1, 3, 4, 5, 6, 7, 9, 14, 19], [14, 26, 20, 19, 23, 19, 23, 19, 14, 20, 26, 14, 0, 0]⟩,
      ⟨33, [-14, -7, -6, -5, -3, 1, 3, 4, 5, 6, 7, 9, 14, 19], [19, 12, 6, 5, 9, 5, 9, 5, 0, 6, 12, 0, 19, 0]⟩,
      ⟨33, [-14, -7, -5, -3, -2, -1, 1, 2, 3, 7, 8, 11, 14, 19], [14, 7, 14, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]⟩,
      ⟨33, [-14, -6, -5, -4, -3, -2, 2, 3, 4, 6, 9, 10, 14, 19], [14, 6, 14, 10, 9, 12, 12, 9, 10, 6, 0, 0, 0, 14]⟩,
      ⟨33, [-13, -7, -6, -3, -2, -1, 1, 2, 3, 6, 9, 11, 13, 20], [13, 13, 6, 9, 11, 12, 12, 11, 9, 6, 0, 0, 0, 13]⟩,
      ⟨33, [-13, -7, -5, -4, -3, -2, 2, 3, 4, 5, 7, 13, 16, 17], [13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0]⟩,
      ⟨33, [-13, -7, -5, -4, -3, -2, 2, 3, 4, 5, 7, 13, 16, 17], [20, 7, 12, 16, 17, 14, 14, 17, 16, 12, 7, 20, 0, 0]⟩,
      ⟨33, [-10, -9, -7, -5, -4, -1, 1, 4, 5, 7, 9, 10, 16, 17], [10, 24, 17, 15, 20, 16, 16, 20, 15, 17, 24, 10, 0, 0]⟩,
      ⟨33, [-10, -9, -7, -5, -4, -1, 1, 4, 5, 7, 9, 10, 16, 17], [23, 9, 16, 18, 13, 17, 17, 13, 18, 16, 9, 23, 0, 0]⟩,
      ⟨33, [-10, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 10, 14, 19], [10, 18, 26, 20, 14, 19, 19, 14, 20, 26, 18, 10, 0, 0]⟩,
      ⟨33, [-10, -8, -7, -6, -4, -1, 1, 4, 6, 7, 8, 10, 14, 19], [23, 15, 7, 13, 19, 14, 14, 19, 13, 7, 15, 23, 0, 0]⟩,
      ⟨34, [-14, -7, -6, -3, -2, -1, 1, 2, 3, 7, 9, 11, 14, 20], [14, 7, 14, 11, 9, 8, 8, 9, 11, 7, 0, 0, 0, 14]⟩,
      ⟨34, [-13, -8, -5, -4, -2, -1, 1, 2, 4, 5, 10, 11, 13, 21], [13, 13, 5, 9, 11, 10, 10, 11, 9, 5, 0, 0, 0, 13]⟩,
      ⟨35, [-15, -9, -4, -3, -2, -1, 1, 2, 4, 7, 9, 11, 16, 19], [15, 26, 19, 19, 17, 16, 16, 17, 15, 19, 26, 15, 0, 0]⟩,
      ⟨35, [-14, -8, -5, -4, -3, -2, 2, 3, 4, 6, 8, 13, 17, 18], [14, 22, 22, 18, 17, 20, 20, 17, 18, 14, 14, 22, 0, 0]⟩,
      ⟨35, [-13, -12, -8, -6, -3, 2, 3, 6, 8, 9, 10, 12, 13, 14], [22, 12, 14, 6, 9, 12, 9, 6, 14, 0, 12, 0, 22, 0]⟩,
      ⟨35, [-13, -11, -9, -6, -1, 1, 2, 6, 7, 9, 10, 11, 13, 16], [22, 11, 9, 16, 10, 10, 9, 16, 9, 0, 0, 11, 22, 0]⟩,
      ⟨35, [-13, -11, -6, -4, -3, 1, 3, 4, 5, 6, 7, 11, 16, 19], [13, 24, 19, 20, 16, 19, 16, 20, 19, 13, 13, 24, 0, 0]⟩,
      ⟨35, [-13, -11, -5, -4, -3, -1, 3, 4, 5, 6, 8, 11, 17, 18], [13, 24, 18, 17, 21, 18, 21, 17, 13, 18, 13, 24, 0, 0]⟩,
      ⟨35, [-13, -10, -8, -6, -2, -1, 1, 6, 8, 9, 10, 12, 13, 16], [22, 10, 8, 16, 10, 9, 9, 16, 8, 0, 0, 10, 22, 0]⟩,
      ⟨35, [-13, -9, -6, -3, -2, -1, 1, 2, 3, 6, 9, 13, 15, 20], [13, 26, 20, 17, 15, 14, 14, 15, 17, 20, 26, 13, 0, 0]⟩,
      ⟨35, [-13, -9, -6, -3, -2, -1, 1, 2, 3, 6, 9, 13, 15, 20], [22, 9, 15, 18, 20, 21, 21, 20, 18, 15, 9, 22, 0, 0]⟩,
      ⟨35, [-13, -9, -5, -4, -3, -2, 2, 3, 4, 5, 9, 13, 16, 19], [13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0]⟩,
      ⟨35, [-13, -9, -5, -4, -3, -2, 2, 3, 4, 5, 9, 13, 16, 19], [22, 9, 14, 18, 19, 16, 16, 19, 18, 14, 9, 22, 0, 0]⟩,
      ⟨35, [-13, -8, -6, -4, -3, -2, 2, 3, 4, 5, 8, 14, 17, 18], [13, 21, 21, 17, 18, 15, 15, 18, 17, 13, 13, 21, 0, 0]⟩,
      ⟨35, [-12, -11, -5, -3, -2, -1, 1, 2, 3, 5, 11, 12, 16, 19], [12, 24, 19, 16, 14, 13, 13, 14, 16, 19, 24, 12, 0, 0]⟩,
      ⟨35, [-12, -11, -5, -3, -2, -1, 1, 2, 3, 5, 11, 12, 16, 19], [23, 11, 16, 19, 21, 22, 22, 21, 19, 16, 11, 23, 0, 0]⟩,
      ⟨35, [-12, -9, -6, -5, -4, -2, 2, 4, 5, 6, 9, 12, 17, 18], [12, 26, 18, 17, 22, 24, 24, 22, 17, 18, 26, 12, 0, 0]⟩,
      ⟨35, [-12, -9, -6, -5, -4, -2, 2, 4, 5, 6, 9, 12, 17, 18], [23, 9, 17, 18, 13, 11, 11, 13, 18, 17, 9, 23, 0, 0]⟩,
      ⟨35, [-12, -8, -7, -6, -4, -1, 1, 4, 6, 8, 9, 10, 16, 19], [16, 8, 16, 10, 4, 9, 9, 4, 10, 8, 0, 0, 0, 16]⟩,
      ⟨35, [-11, -10, -6, -4, -3, -2, 2, 3, 4, 6, 10, 11, 13, 22], [11, 25, 19, 15, 22, 13, 13, 22, 15, 19, 25, 11, 0, 0]⟩,
      ⟨35, [-11, -10, -6, -4, -3, -2, 2, 3, 4, 6, 10, 11, 13, 22], [24, 10, 16, 20, 13, 22, 22, 13, 20, 16, 10, 24, 0, 0]⟩,
      ⟨35, [-11, -9, -8, -5, -4, -1, 1, 4, 6, 7, 9, 11, 17, 18], [24, 9, 17, 18, 13, 18, 17, 13, 18, 17, 9, 24, 0, 0]⟩,
      ⟨35, [-11, -9, -7, -6, -4, -1, 1, 4, 5, 8, 9, 11, 17, 18], [11, 26, 18, 17, 22, 18, 17, 22, 17, 18, 26, 11, 0, 0]⟩,
      ⟨35, [-11, -9, -7, -4, -2, -1, 1, 2, 3, 4, 9, 15, 16, 19], [20, 9, 16, 20, 18, 19, 19, 18, 16, 16, 9, 20, 0, 0]⟩,
      ⟨35, [-11, -8, -6, -5, -4, -3, 1, 3, 4, 5, 11, 13, 17, 18], [11, 22, 17, 22, 18, 14, 17, 14, 18, 17, 11, 22, 0, 0]⟩,
      ⟨35, [-11, -7, -6, -5, -4, -3, -1, 3, 4, 6, 11, 13, 16, 19], [11, 22, 22, 16, 15, 19, 16, 19, 15, 16, 11, 22, 0, 0]⟩,
      ⟨35, [-10, -9, -8, -6, -4, -3, 3, 4, 6, 8, 9, 10, 17, 18], [10, 26, 18, 20, 14, 17, 17, 14, 20, 18, 26, 10, 0, 0]⟩,
      ⟨35, [-10, -9, -8, -6, -4, -3, 3, 4, 6, 8, 9, 10, 17, 18], [25, 9, 17, 15, 21, 18, 18, 21, 15, 17, 9, 25, 0, 0]⟩,
      ⟨35, [-10, -9, -8, -6, -4, -1, 1, 4, 6, 7, 8, 12, 16, 19], [16, 16, 8, 6, 12, 7, 7, 12, 6, 0, 8, 0, 0, 16]⟩,
      ⟨36, [-18, -11, -3, -2, -1, 1, 2, 3, 4, 7, 11, 12, 13, 18], [18, 11, 15, 13, 12, 12, 13, 15, 11, 11, 0, 0, 0, 18]⟩,
      ⟨36, [-15, -10, -4, -3, -2, -1, 1, 2, 4, 7, 10, 11, 17, 19], [15, 26, 19, 19, 17, 16, 16, 17, 15, 19, 26, 15, 0, 0]⟩,
      ⟨36, [-14, -11, -8, -7, -2, 2, 3, 5, 7, 8, 11, 13, 14, 15], [22, 11, 8, 15, 13, 13, 8, 8, 15, 0, 11, 0, 22, 0]⟩,
      ⟨36, [-14, -8, -7, -3, -2, -1, 1, 2, 3, 7, 8, 14, 17, 19], [14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0]⟩,
      ⟨36, [-14, -8, -7, -3, -2, -1, 1, 2, 3, 7, 8, 14, 17, 19], [22, 8, 15, 19, 17, 16, 16, 17, 19, 15, 8, 22, 0, 0]⟩,
      ⟨36, [-13, -10, -5, -4, -3, -2, 2, 3, 4, 5, 10, 13, 17, 19], [13, 26, 21, 17, 16, 19, 19, 16, 17, 21, 26, 13, 0, 0]⟩,
      ⟨36, [-13, -10, -5, -4, -3, -2, 2, 3, 4, 5, 10, 13, 17, 19], [23, 10, 15, 19, 20, 17, 17, 20, 19, 15, 10, 23, 0, 0]⟩,
      ⟨36, [-13, -10, -5, -4, -2, -1, 1, 2, 4, 5, 10, 13, 15, 21], [13, 26, 21, 17, 15, 16, 16, 15, 17, 21, 26, 13, 0, 0]⟩,
      ⟨36, [-13, -10, -5, -4, -2, -1, 1, 2, 4, 5, 10, 13, 15, 21], [23, 10, 15, 19, 21, 20, 20, 21, 19, 15, 10, 23, 0, 0]⟩,
      ⟨36, [-11, -10, -7, -4, -2, -1, 1, 2, 3, 4, 10, 15, 17, 19], [21, 10, 17, 21, 19, 20, 20, 19, 17, 17, 10, 21, 0, 0]⟩,
      ⟨37, [-16, -8, -5, -4, -3, -2, 2, 3, 4, 8, 11, 12, 14, 21], [16, 8, 16, 12, 11, 14, 14, 11, 12, 8, 0, 0, 0, 16]⟩,
      ⟨37, [-16, -8, -5, -4, -2, -1, 1, 2, 4, 8, 10, 11, 16, 21], [16, 8, 16, 12, 10, 11, 11, 10, 12, 8, 0, 0, 0, 16]⟩,
      ⟨37, [-14, -9, -7, -3, -2, -1, 1, 2, 3, 7, 9, 14, 17, 20], [14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0]⟩,
      ⟨37, [-14, -9, -7, -3, -2, -1, 1, 2, 3, 7, 9, 14, 17, 20], [23, 9, 16, 20, 18, 17, 17, 18, 20, 16, 9, 23, 0, 0]⟩,
      ⟨37, [-14, -9, -6, -4, -3, -2, 2, 3, 4, 6, 9, 14, 18, 19], [14, 28, 22, 18, 19, 16, 16, 19, 18, 22, 28, 14, 0, 0]⟩,
      ⟨37, [-14, -9, -6, -4, -3, -2, 2, 3, 4, 6, 9, 14, 18, 19], [23, 9, 15, 19, 18, 21, 21, 18, 19, 15, 9, 23, 0, 0]⟩,
      ⟨37, [-13, -11, -6, -3, -2, -1, 1, 2, 3, 6, 11, 13, 17, 20], [13, 26, 20, 17, 15, 14, 14, 15, 17, 20, 26, 13, 0, 0]⟩,
      ⟨37, [-13, -11, -6, -3, -2, -1, 1, 2, 3, 6, 11, 13, 17, 20], [24, 11, 17, 20, 22, 23, 23, 22, 20, 17, 11, 24, 0, 0]⟩,
      ⟨37, [-13, -11, -5, -4, -2, -1, 1, 2, 4, 5, 11, 13, 16, 21], [13, 26, 21, 17, 15, 16, 16, 15, 17, 21, 26, 13, 0, 0]⟩,
      ⟨37, [-13, -11, -5, -4, -2, -1, 1, 2, 4, 5, 11, 13, 16, 21], [24, 11, 16, 20, 22, 21, 21, 22, 20, 16, 11, 24, 0, 0]⟩,
      ⟨37, [-12, -11, -6, -4, -3, -2, 2, 3, 4, 6, 11, 12, 15, 22], [12, 26, 18, 22, 15, 24, 24, 15, 22, 18, 26, 12, 0, 0]⟩,
      ⟨37, [-12, -11, -6, -4, -3, -2, 2, 3, 4, 6, 11, 12, 15, 22], [25, 11, 19, 15, 22, 13, 13, 22, 15, 19, 11, 25, 0, 0]⟩,
      ⟨37, [-12, -9, -8, -6, -4, -1, 1, 4, 6, 8, 9, 12, 18, 19], [12, 28, 20, 18, 24, 19, 19, 24, 18, 20, 28, 12, 0, 0]⟩,
      ⟨37, [-12, -9, -8, -6, -4, -1, 1, 4, 6, 8, 9, 12, 18, 19], [25, 9, 17, 19, 13, 18, 18, 13, 19, 17, 9, 25, 0, 0]⟩,
      ⟨37, [-11, -10, -8, -5, -4, -2, 2, 4, 5, 8, 10, 11, 15, 22], [11, 27, 19, 22, 15, 17, 17, 15, 22, 19, 27, 11, 0, 0]⟩,
      ⟨37, [-11, -10, -8, -5, -4, -2, 2, 4, 5, 8, 10, 11, 15, 22], [26, 10, 18, 15, 22, 20, 20, 22, 15, 18, 10, 26, 0, 0]⟩,
      ⟨38, [-19, -11, -4, -2, -1, 1, 2, 3, 4, 8, 11, 13, 14, 19], [19, 11, 15, 13, 14, 14, 13, 11, 15, 11, 0, 0, 0, 19]⟩,
      ⟨38, [-15, -8, -7, -4, -2, -1, 1, 2, 4, 7, 11, 13, 14, 23], [15, 15, 7, 11, 13, 14, 14, 13, 11, 7, 0, 0, 0, 15]⟩,
      ⟨39, [-14, -11, -7, -3, -2, -1, 1, 2, 3, 7, 11, 14, 19, 20], [14, 28, 21, 17, 19, 20, 20, 19, 17, 21, 28, 14, 0, 0]⟩,
      ⟨39, [-14, -11, -7, -3, -2, -1, 1, 2, 3, 7, 11, 14, 19, 20], [25, 11, 18, 22, 20, 19, 19, 20, 22, 18, 11, 25, 0, 0]⟩,
      ⟨39, [-14, -11, -6, -4, -2, -1, 1, 2, 4, 6, 11, 14, 17, 22], [14, 28, 22, 18, 16, 17, 17, 16, 18, 22, 28, 14, 0, 0]⟩,
      ⟨39, [-14, -11, -6, -4, -2, -1, 1, 2, 4, 6, 11, 14, 17, 22], [25, 11, 17, 21, 23, 22, 22, 23, 21, 17, 11, 25, 0, 0]⟩,
      ⟨39, [-12, -11, -8, -5, -4, -2, 2, 4, 5, 8, 11, 12, 17, 22], [12, 28, 20, 17, 24, 22, 22, 24, 17, 20, 28, 12, 0, 0]⟩,
      ⟨39, [-12, -11, -8, -5, -4, -2, 2, 4, 5, 8, 11, 12, 17, 22], [27, 11, 19, 22, 15, 17, 17, 15, 22, 19, 11, 27, 0, 0]⟩,
      ⟨43, [-16, -11, -8, -4, -2, -1, 1, 2, 4, 8, 11, 16, 21, 22], [16, 32, 24, 20, 22, 21, 21, 22, 20, 24, 32, 16, 0, 0]⟩,
      ⟨43, [-16, -11, -8, -4, -2, -1, 1, 2, 4, 8, 11, 16, 21, 22], [27, 11, 19, 23, 21, 22, 22, 21, 23, 19, 11, 27, 0, 0]⟩]
  | _ => []

end TriLower
end

section
namespace TriLower

/-- At a common scale, the three base coordinates of a tile sum to the outer
side minus its signed width. -/
def axisRowsFit (x y z : AxisRow) : Bool :=
  (List.range x.width.length).all fun v =>
    x.width.getD v 0 + x.base.getD v 0 + y.base.getD v 0 + z.base.getD v 0 == (x.denom : ℤ)

def axisKeyEq (x y : AxisRow) : Bool := x.denom==y.denom && x.width==y.width

def catalogFits (rows : List AxisRow) : Bool := rows.any fun x =>
  let same := rows.filter (axisKeyEq x)
  same.any fun y => same.any fun z => axisRowsFit x y z

def axisRatKeyEq (x y : AxisRow) : Bool :=
  x.width.map (fun (w : ℤ) => w*y.denom) == y.width.map (fun (w : ℤ) => w*x.denom)

def catalogIsPrimitive (rows : List AxisRow) : Bool := rows.all fun x =>
  rows.all fun y => axisKeyEq x y || !axisRatKeyEq x y

private theorem catalogFits_of_rows {rows : List AxisRow} {x y z : AxisRow}
    (hx : x∈rows) (hy : y∈rows) (hz : z∈rows) (hxy : axisKeyEq x y=true)
    (hxz : axisKeyEq x z=true) (ok : axisRowsFit x y z=true) : catalogFits rows=true := by
  apply List.any_eq_true.mpr
  refine ⟨x,hx,List.any_eq_true.mpr ⟨y,List.mem_filter.mpr ⟨hy,hxy⟩,?_⟩⟩
  exact List.any_eq_true.mpr ⟨z,List.mem_filter.mpr ⟨hz,hxz⟩,ok⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem rows_do_not_fit (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) :
    catalogFits (axisCatalog n)=false := by
  rcases hn with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem rows_are_primitive (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) :
    catalogIsPrimitive (axisCatalog n)=true := by
  rcases hn with rfl|rfl|rfl <;> decide +kernel

theorem axis_catalog_key_unique {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14) {x y : AxisRow}
    (hx : x∈axisCatalog n) (hy : y∈axisCatalog n) (rat : axisRatKeyEq x y=true) :
    x.denom=y.denom ∧ x.width=y.width := by
  have h := (List.all_eq_true.mp (List.all_eq_true.mp (rows_are_primitive n hn) x hx)) y hy
  simpa [rat,axisKeyEq] using h

private theorem getD_fn {n : ℕ} (a : Fin n→ℤ) (v : ℕ) (hv : v<n) :
    (List.ofFn a).getD v 0=a ⟨v,hv⟩ := by simp [List.getD,hv]

theorem no_axis_catalog_triple {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14)
    (D : ℕ) (w : Fin n→ℤ) (a : Fin 3→Fin n→ℤ)
    (mem : ∀ i, (⟨D,List.ofFn w,List.ofFn (a i)⟩ : AxisRow)∈axisCatalog n)
    (sum : ∀ v,w v+∑ i,a i v=D) : False := by
  let q (i : Fin 3) : AxisRow := ⟨D,List.ofFn w,List.ofFn (a i)⟩
  have fit : axisRowsFit (q 0) (q 1) (q 2)=true := by
    apply List.all_eq_true.mpr
    intro v hv
    have h : v<n := by simpa [q] using hv
    have s := sum ⟨v,h⟩
    rw [Fin.sum_univ_three] at s
    simp only [q,getD_fn _ v h,beq_iff_eq]
    linarith
  have yes := catalogFits_of_rows (mem 0) (mem 1) (mem 2) (by simp [axisKeyEq]) (by simp [axisKeyEq]) fit
  rw [rows_do_not_fit n hn] at yes
  contradiction

theorem no_axis_catalog_normalized_triple {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14)
    (D : Fin 3→ℕ) (w a : Fin 3→Fin n→ℤ)
    (mem : ∀ i, (⟨D i,List.ofFn (w i),List.ofFn (a i)⟩ : AxisRow)∈axisCatalog n)
    (same : ∀ i v,w i v*D 0=w 0 v*D i)
    (positive : ∀ i,0<D i)
    (sum : ∀ v,(w 0 v : ℝ)/(D 0)+∑ i,(a i v:ℝ)/(D i)=1) : False := by
  let q (i : Fin 3) : AxisRow := ⟨D i,List.ofFn (w i),List.ofFn (a i)⟩
  have equal (i : Fin 3) : D i=D 0 ∧ w i=w 0 := by
    have key : axisRatKeyEq (q i) (q 0)=true := by
      simp only [axisRatKeyEq,q,List.map_ofFn,beq_iff_eq]
      apply congrArg List.ofFn
      funext v
      exact same i v
    obtain ⟨d,ww⟩ := axis_catalog_key_unique hn (mem i) (mem 0) key
    exact ⟨d,List.ofFn_inj.mp ww⟩
  apply no_axis_catalog_triple hn (D 0) (w 0) a
  · intro i; simpa only [(equal i).1,(equal i).2] using mem i
  · intro v
    have h := sum v
    simp_rw [fun i => (equal i).1] at h
    rw [←Finset.sum_div,←add_div,div_eq_iff (by exact_mod_cast (positive 0).ne' : (D 0 : ℝ)≠0),one_mul] at h
    exact_mod_cast h

end TriLower
end

section
namespace TriLower

/-- Three rows expressed in their own primitive scales retain the common width
ratios and the barycentric equation of every tile. -/
theorem no_compatible_catalog {n : ℕ} (hn : n=12 ∨ n=13 ∨ n=14) (P : CompatibleRows n)
    (rows : ∀ i,∃ (d : ℕ) (W A : Fin n→ℤ),0<d ∧
      AxisRow.mk d (List.ofFn W) (List.ofFn A) ∈ axisCatalog n ∧
      (∀ v,(d:ℤ)*P.w v=(P.D:ℤ)*W v) ∧
      (∀ v,(d:ℤ)*(P.row i).height ((P.row i).tail v)=(P.D:ℤ)*A v)) : False := by
  choose den wide base pos inCat widths bases using rows
  have realD : (0:ℝ)<P.D := by exact_mod_cast P.positive
  have denD : (0:ℤ)<P.D := by exact_mod_cast P.positive
  have ratio (i : Fin 3) (y x : ℤ) (h : (den i:ℤ)*x=(P.D:ℤ)*y) : (y:ℝ)/(den i)=(x:ℝ)/P.D := by
    apply (div_eq_div_iff (by exact_mod_cast (pos i).ne') realD.ne').mpr
    have hh : (den i:ℝ)*(x:ℝ)=(P.D:ℝ)*(y:ℝ) := by exact_mod_cast h
    linarith
  refine no_axis_catalog_normalized_triple hn den wide base inCat ?_ pos ?_
  · intro i v
    apply mul_left_cancel₀ denD.ne'
    calc
      _ = ((P.D:ℤ)*wide i v)*(den 0:ℤ) := by ring
      _ = ((den i:ℤ)*P.w v)*(den 0:ℤ) := by rw [widths]
      _ = ((den 0:ℤ)*P.w v)*(den i:ℤ) := by ring
      _ = (P.D:ℤ)*(wide 0 v*(den i:ℤ)) := by rw [widths]; ring
  · intro v
    rw [ratio 0 _ _ (widths 0 v)]
    simp_rw [fun i => ratio i _ _ (bases i v)]
    rw [←Finset.sum_div,←add_div,div_eq_one_iff_eq realD.ne']
    exact_mod_cast P.tile v

end TriLower
end

section
namespace TriLower

def certEdges (rows : List (List ℕ)) (q : List ℤ) : List (ℤ × ℤ) :=
  (List.range rows.length).flatMap fun i =>
    (rows[i]?.getD []).map fun j => (q[j]?.getD 0-q[i]?.getD 0,q[i]?.getD 0)

def sortedCertEdges (rows : List (List ℕ)) (q : List ℤ) : List (ℤ × ℤ) :=
  (certEdges rows q).insertionSort (fun a b => a.1 ≤ b.1)

def axisCertOK (n r : ℕ) (rows : List (List ℕ)) (q : List ℤ) : Bool :=
  let d := q[r+1]?.getD 0
  let p := sortedCertEdges rows q
  decide (q.length=r+2) && decide (q[0]?.getD 0=0) && decide (0<d) &&
    (List.range r).all (fun i => decide ((((rows[i+1]?.getD []).map
      (fun j => q[j]?.getD 0-q[i+1]?.getD 0)).sum)=0)) &&
    (!decide (q.Pairwise (· < ·)) || !decide ((p.map Prod.fst).Nodup) ||
      decide ((p.filter (fun a => 0<a.1)).length<7) ||
      decide ((p.filter (fun a => a.1<0)).length<4) ||
      decide (AxisRow.mk d.toNat (p.map Prod.fst) (p.map Prod.snd) ∈ axisCatalog n))
end TriLower
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

def Arrow (R : OrderedAxisRow D w) (a b : Fin (R.r+2)) : Prop := ∃ e,R.tail e=a ∧ R.head e=b

theorem endpoints_ne (R : OrderedAxisRow D w) (pos : 0<D) : R.source≠R.sink := by
  intro h
  have e := congrArg R.height h
  rw [R.atSource,R.atSink] at e
  omega

theorem ascend (R : OrderedAxisRow D w) (pos : 0<D) {u : Fin (R.r+2)} (us : u≠R.sink) :
    ∃ z, R.Arrow u z ∧ u<z := by
  obtain ⟨v,vt⟩ := (R.incidence u).resolve_left us
  by_contra! bad
  have neg (e) (te : R.tail e=u) : w e<0 := by
    have le := bad (R.head e) ⟨e,te,rfl⟩
    have ne := R.loopless e
    have lt : R.head e<R.tail e := by rw [te] at ne ⊢; omega
    have eq := R.width e
    have e' := R.height.strictMono lt
    omega
  have all (e) : (if R.tail e=u then w e else 0)≤0 := by
    split_ifs with h
    · exact (neg e h).le
    · rfl
  have sum := Finset.sum_neg' (fun x _ => all x) (show ∃ x∈Finset.univ, (if R.tail x=u then w x else 0)<0 from
    ⟨v,Finset.mem_univ _,by simpa [vt] using neg v vt⟩)
  rw [R.edge] at sum
  split_ifs at sum <;> omega

theorem descend (R : OrderedAxisRow D w) {u : Fin (R.r+2)} (un : u≠R.source) (us : u≠R.sink) :
    ∃ z, R.Arrow u z ∧ z<u := by
  obtain ⟨v,vt⟩ := (R.incidence u).resolve_left us
  by_contra! bad
  have pos (e) (te : R.tail e=u) : 0<w e := by
    have le := bad (R.head e) ⟨e,te,rfl⟩
    have ne := R.loopless e
    have lt : R.tail e<R.head e := by rw [te] at ne ⊢; omega
    have eq := R.width e
    have e' := R.height.strictMono lt
    omega
  have all (e) : 0≤(if R.tail e=u then w e else 0) := by
    split_ifs with h
    · exact (pos e h).le
    · rfl
  have sum := Finset.sum_pos' (fun x _ => all x) (show ∃ x∈Finset.univ, 0<(if R.tail x=u then w x else 0) from
    ⟨v,Finset.mem_univ _,by simpa [vt] using pos v vt⟩)
  rw [R.edge,if_neg un] at sum
  omega

theorem reaches_sink (R : OrderedAxisRow D w) (pos : 0<D) (u : Fin (R.r+2)) :
    Relation.ReflTransGen R.Arrow u R.sink := by
  classical
  by_contra bad
  let F := Finset.univ.filter (fun a => ¬Relation.ReflTransGen R.Arrow a R.sink)
  obtain ⟨v,vm,high⟩ := F.exists_max_image id ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  have nv := (Finset.mem_filter.mp vm).2
  have ns : v≠R.sink := fun eq => nv (eq ▸ Relation.ReflTransGen.refl)
  obtain ⟨z,e,lt⟩ := R.ascend pos ns
  have nz : z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p => nv (p.head e)⟩
  exact lt.not_ge (high z nz)

theorem sink_degree (R : OrderedAxisRow D w) (pos : 0<D) : (Finset.univ.filter (fun e=>R.head e=R.sink)).card=1 := by
  have H := R.degree R.sink
  simp [R.sinkOut,Ne.symm (R.endpoints_ne pos)] at H
  exact_mod_cast H

theorem last_incoming (R : OrderedAxisRow D w) (pos : 0<D) :
    ∃ u e, R.tail e=u ∧ R.head e=R.sink ∧ u≠R.sink ∧ ∀ v, v≠R.sink → v≤u := by
  classical
  let F := Finset.univ.erase R.sink
  obtain ⟨u,um,high⟩ := F.exists_max_image id
    ⟨R.source,Finset.mem_erase.mpr ⟨R.endpoints_ne pos,Finset.mem_univ _⟩⟩
  have us : u≠R.sink := (Finset.mem_erase.mp um).1
  obtain ⟨v,⟨e,he,ee⟩,lt⟩ := R.ascend pos us
  have vs : v=R.sink := by
    by_contra nv
    exact lt.not_ge (high v (Finset.mem_erase.mpr ⟨nv,Finset.mem_univ _⟩))
  exact ⟨u,e,he,ee.trans vs,us,fun v nv => high v (Finset.mem_erase.mpr ⟨nv,Finset.mem_univ _⟩)⟩

end TriLower.OrderedAxisRow
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

def outs (R : OrderedAxisRow D w) (u : Fin (R.r+2)) : Finset (Fin (R.r+2)) :=
  (Finset.univ.filter (fun e=>R.tail e=u)).image R.head

def fullRows (R : OrderedAxisRow D w) : List (List ℕ) :=
  List.ofFn (fun i => ((R.outs i).image Fin.val).sort)

theorem mem_outs (R : OrderedAxisRow D w) (u v : Fin (R.r+2)) : v ∈ R.outs u ↔ R.Arrow u v := by
  simp [outs,Arrow]

private theorem heads_inj (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    Set.InjOn R.head (Finset.univ.filter (fun e=>R.tail e=u)) := by
  intro a ha b hb eq
  exact R.simple (Prod.ext (((Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2.symm) eq)

theorem outs_card (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    (R.outs u).card=(Finset.univ.filter (fun e=>R.tail e=u)).card := Finset.card_image_of_injOn (R.heads_inj u)

theorem neighbor_balance (R : OrderedAxisRow D w) (u : Fin (R.r+2)) :
    ∑ v∈R.outs u,(R.height v-R.height u)=if u=R.source then (D:ℤ) else 0 := by
  rw [outs,Finset.sum_image (R.heads_inj u)]
  calc
    _ = ∑ e∈Finset.univ.filter (fun e=>R.tail e=u),w e := Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2 ▸ R.width e)
    _ = _ := by simpa [Finset.sum_filter] using R.edge u

end TriLower.OrderedAxisRow
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

theorem fullRows_at (R : OrderedAxisRow D w) (i : Fin (R.r+2)) :
    R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
  unfold fullRows
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [Option.getD_some,List.getElem_ofFn]

private def rawEdges (rows : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range rows.length).flatMap fun i => (rows[i]?.getD []).map (fun j=>(i,j))

private theorem raw_pair_mem (rows : List (List ℕ)) (i j : ℕ) :
    (i,j)∈rawEdges rows ↔ i<rows.length ∧ j∈rows[i]?.getD [] := by
  simp [rawEdges]

private theorem raw_nodup (rows : List (List ℕ)) (hn : ∀ i, i<rows.length → (rows[i]?.getD []).Nodup) :
    (rawEdges rows).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i hi => (hn i (List.mem_range.mp hi)).map (fun _ _ he=>congrArg Prod.snd he),?_⟩
  apply List.nodup_range.imp
  intro i j ne x hx hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst eq).symm

theorem certEdges_perm (R : OrderedAxisRow D w) (q : List ℤ) :
    (certEdges R.fullRows q).Perm (List.ofFn (fun v : Fin n =>
      (q[(R.head v).val]?.getD 0-q[(R.tail v).val]?.getD 0,q[(R.tail v).val]?.getD 0))) := by
  classical
  let ar (v : Fin n) := ((R.tail v).val,(R.head v).val)
  have len : R.fullRows.length=R.r+2 := by simp [fullRows]
  have nd := raw_nodup R.fullRows (fun i hi => by
    rw [show R.fullRows[i]?.getD []=_ from R.fullRows_at ⟨i,len ▸ hi⟩]
    exact Finset.sort_nodup ..)
  have nd' : (List.ofFn ar).Nodup := List.nodup_ofFn_ofInjective (fun a b eq =>
    R.simple (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))))
  have perm : (rawEdges R.fullRows).Perm (List.ofFn ar) := by
    apply (List.perm_ext_iff_of_nodup nd nd').mpr
    rintro ⟨i,j⟩
    rw [raw_pair_mem,List.mem_ofFn]
    constructor
    · rintro ⟨hi,me⟩
      let i' : Fin (R.r+2) := ⟨i,len ▸ hi⟩
      rw [show R.fullRows[i]?.getD []=_ from R.fullRows_at i'] at me
      obtain ⟨k,hm,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp me)
      obtain ⟨v,hv,he⟩ := (R.mem_outs _ _).mp hm
      exact ⟨v,by simp [ar,hv,he,i']⟩
    · rintro ⟨v,eq⟩
      have l : (R.tail v).val=i := congrArg Prod.fst eq
      have t : (R.head v).val=j := congrArg Prod.snd eq
      rw [←l,←t,R.fullRows_at,len]
      exact ⟨(R.tail v).isLt,(Finset.mem_sort _).mpr (Finset.mem_image.mpr
        ⟨R.head v,(R.mem_outs _ _).mpr ⟨v,rfl,rfl⟩,rfl⟩)⟩
  let pair (k : ℕ × ℕ) := (q[k.2]?.getD 0-q[k.1]?.getD 0,q[k.1]?.getD 0)
  simpa [certEdges,rawEdges,List.map_flatMap,List.map_map,Function.comp_def,List.map_ofFn,pair,ar]
    using perm.map pair

/-- Sorting the certificate's edges by signed width yields the tile order whenever
the graph's integer-scaled edge differences increase with the tile index. -/
theorem sorted_edges_eq (R : OrderedAxisRow D w) (q : List ℤ) (W B : Fin n → ℤ)
    (width : ∀ v,q[(R.head v).val]?.getD 0-q[(R.tail v).val]?.getD 0=W v)
    (base : ∀ v,q[(R.tail v).val]?.getD 0=B v) (inc : StrictMono W) :
    sortedCertEdges R.fullRows q=List.ofFn (fun v=>(W v,B v)) := by
  let L := certEdges R.fullRows q
  let rel (a b : ℤ × ℤ) := a.1≤b.1
  letI : DecidableRel rel := fun a b=>inferInstanceAs (Decidable (a.1≤b.1))
  have : Std.Total rel := ⟨fun a b=>le_total a.1 b.1⟩
  have : IsTrans (ℤ × ℤ) rel := ⟨fun _ _ _ h h'=>le_trans h h'⟩
  have perm := (List.perm_insertionSort rel L).trans (R.certEdges_perm q)
  simp_rw [width,base] at perm
  change L.insertionSort rel = _
  have order := List.pairwise_insertionSort rel L
  apply List.Perm.eq_of_pairwise (le:=fun a b : ℤ × ℤ => a.1≤b.1) _ order
    (List.pairwise_ofFn.mpr fun _ _ hij=> (inc hij).le) perm
  intro x y hx hy xy yx
  have mem {z} (hz : z∈L.insertionSort rel) := List.mem_ofFn.mp (perm.mem_iff.mp hz)
  obtain ⟨i,rfl⟩ := mem hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  rw [inc.injective (le_antisymm xy yx)]

end TriLower.OrderedAxisRow
end

section
namespace TriLower
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem harmonic_nonpos (out : V → Finset V) (s t : V) (f : V → ℝ)
    (hs : f s≤0) (ht : f t≤0)
    (step : ∀ i, i≠s → i≠t → ∃ j ∈ out i, i<j)
    (harm : ∀ i,i≠s → i≠t → ∑ j∈out i,(f j-f i)=0) : ∀ i,f i≤0 := by
  classical
  intro a
  by_contra! bad
  obtain ⟨q,_,maxf⟩ := Finset.univ.exists_max_image f ⟨a,Finset.mem_univ _⟩
  let peaks := Finset.univ.filter (fun i => f i=f q)
  obtain ⟨i,im,maxi⟩ := peaks.exists_max_image id ⟨q,by simp [peaks]⟩
  have fi : f i=f q := (Finset.mem_filter.mp im).2
  have large : 0<f i := fi ▸ bad.trans_le (maxf a (Finset.mem_univ _))
  have neS : i≠s := fun e => large.not_ge (e ▸ hs)
  have neT : i≠t := fun e => large.not_ge (e ▸ ht)
  obtain ⟨j,hj,ij⟩ := step i neS neT
  have lim (k : V) : f k-f i≤0 := sub_nonpos.mpr (fi ▸ maxf k (Finset.mem_univ _))
  have z := (Finset.sum_eq_zero_iff_of_nonpos (fun k _=>lim k)).mp (harm i neS neT) j hj
  have jm : j∈peaks := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sub_eq_zero.mp z).trans fi⟩
  exact ij.not_ge (maxi j jm)

/-- The boundary data determine every internal height, even for a nonsymmetric
directed graph. An outgoing edge to a higher index suffices at each internal vertex. -/
theorem harmonic_height_unique (out : V → Finset V) (s t : V) (x y : V → ℝ)
    (start : x s=y s) (finish : x t=y t)
    (step : ∀ i,i≠s → i≠t → ∃ j∈out i,i<j)
    (hx : ∀ i,i≠s → i≠t → ∑ j∈out i,(x j-x i)=0)
    (hy : ∀ i,i≠s → i≠t → ∑ j∈out i,(y j-y i)=0) : x=y := by
  have le {f g : V→ℝ} (beg : f s=g s) (en : f t=g t)
      (hf : ∀ i,i≠s → i≠t → ∑ j∈out i,(f j-f i)=0)
      (hg : ∀ i,i≠s → i≠t → ∑ j∈out i,(g j-g i)=0) : ∀ i,f i≤g i := by
    have h := harmonic_nonpos out s t (fun i=>f i-g i) (by simp [beg]) (by simp [en]) step (by
      intro i is it
      calc
        _ = ∑ j∈out i,((f j-f i)-(g j-g i)) := Finset.sum_congr rfl (fun j _=>by ring)
        _ = 0 := by rw [Finset.sum_sub_distrib,hf i is it,hg i is it,sub_zero])
    exact fun i => sub_nonpos.mp (h i)
  funext i
  exact le_antisymm (le start finish hx hy i) (le start.symm finish.symm hy hx i)

/-- Integer row equations certify a proposed height vector for one ordered axis.
The certificate itself imposes no ordering on the proposed integer heights. -/
theorem harmonic_height_certificate (out : V → Finset V) (s t : V) (H : V → ℝ)
    (q : V → ℤ) (D : ℤ) (h0 : H s=0) (h1 : H t=1) (q0 : q s=0) (qt : q t=D)
    (step : ∀ i,i≠s → i≠t → ∃ j∈out i,i<j)
    (actual : ∀ i,i≠s → i≠t → ∑ j∈out i,(H j-H i)=0)
    (cert : ∀ i,i≠s → i≠t → ∑ j∈out i,(q j-q i)=0) :
    ∀ i,(D:ℝ)*H i=q i := by
  apply congrFun
  apply harmonic_height_unique out s t (fun i=>(D:ℝ)*H i) (fun i=>(q i:ℝ)) (by simp [h0,q0]) (by simp [h1,qt]) step
  · intro i hs ht
    simp_rw [←mul_sub,←Finset.mul_sum,actual i hs ht,mul_zero]
  · intro i hs ht
    exact_mod_cast cert i hs ht

end TriLower
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

theorem list_harmonic_certificate (R : OrderedAxisRow D w) (hD : 0<D) (q : List ℤ)
    (start : q[0]?.getD 0=0)
    (rows : ∀ k, k<R.r → ((R.fullRows[k+1]?.getD []).map
        (fun j=>q[j]?.getD 0-q[k+1]?.getD 0)).sum=0) :
    ∀ i : Fin (R.r+2), q[R.r+1]?.getD 0*R.height i=(D:ℤ)*q[i.val]?.getD 0 := by
  classical
  let Q (i : Fin (R.r+2)) := q[i.val]?.getD 0
  let d := q[R.r+1]?.getD 0
  have s0 : R.source=0 := le_antisymm (R.lowest _) (Fin.zero_le _)
  have st : R.sink=Fin.last (R.r+1) := le_antisymm (Fin.le_last _) (R.highest _)
  have q0 : Q R.source=0 := by rw [s0]; exact start
  have qt : Q R.sink=d := by rw [st]; rfl
  have harm (i : Fin (R.r+2)) (ns : i≠R.source) (nt : i≠R.sink) : ∑ j∈R.outs i,(Q j-Q i)=0 := by
    rw [s0] at ns
    rw [st] at nt
    have lo : i.val≠0 := fun e=>ns (Fin.ext e)
    have hi : i.val≠R.r+1 := fun e=>nt (Fin.ext e)
    have lim := i.isLt
    have H := rows (i.val-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val)] at H
    have rr : R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
      unfold fullRows
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    rw [rr] at H
    let f (j : ℕ) := q[j]?.getD 0-Q i
    have sum := ((((R.outs i).image Fin.val).sort_perm_toList (·≤·)).map f).sum_eq
    rw [Finset.sum_map_toList,Finset.sum_image (fun a _ b _ h=>Fin.ext h)] at sum
    exact sum ▸ H
  have h := harmonic_height_unique R.outs R.source R.sink
    (fun i => (d:ℝ)*(R.height i:ℝ)) (fun i=>(D:ℝ)*(Q i:ℝ))
    (by simp [R.atSource,q0]) (by simp [R.atSink,qt,mul_comm])
    (fun i _ nt => by obtain ⟨j,hr,ij⟩ := R.ascend hD nt; exact ⟨j,(R.mem_outs _ _).mpr hr,ij⟩) (by
      intro i ns _
      have H := R.neighbor_balance i
      rw [if_neg ns] at H
      have HH : (∑ j∈R.outs i,((R.height j:ℝ)-(R.height i:ℝ)))=0 := by exact_mod_cast H
      simp_rw [←mul_sub,←Finset.mul_sum,HH,mul_zero]) (by
      intro i ns nt
      have HH : (∑ j∈R.outs i,((Q j:ℝ)-(Q i:ℝ)))=0 := by exact_mod_cast harm i ns nt
      simp_rw [←mul_sub,←Finset.mul_sum,HH,mul_zero])
  intro i
  exact_mod_cast congrFun h i

end TriLower.OrderedAxisRow
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n → ℤ}

private theorem length_cells {α : Type*} (f : Fin n → α) (P : α → Prop) [DecidablePred P] :
    ((List.ofFn f).filter (fun x=>decide (P x))).length=(Finset.univ.filter (fun i=>P (f i))).card := by
  have h := (List.nodup_finRange n).card_eq_countP (P:=fun i=>P (f i))
  rw [List.countP_eq_length_filter,List.toFinset_finRange] at h
  rw [List.ofFn_eq_map,List.filter_map,List.length_map]
  exact h.symm

/-- Sound interpretation of an individual enumerated graph certificate. The two
cross-products use the tiling's original scale and the certificate's positive scale. -/
theorem catalog_of_cert (R : OrderedAxisRow D w) (hD : 0<D) (order : StrictMono w)
    (up : 7≤(Finset.univ.filter (fun v=>0<w v)).card)
    (dn : 4≤(Finset.univ.filter (fun v=>w v<0)).card)
    (q : List ℤ) (ok : axisCertOK n R.r R.fullRows q=true) :
    ∃ (d : ℕ) (W A : Fin n → ℤ), 0<d ∧
      AxisRow.mk d (List.ofFn W) (List.ofFn A) ∈ axisCatalog n ∧
      (∀ v,(d:ℤ)*w v=(D:ℤ)*W v) ∧
      (∀ v,(d:ℤ)*R.height (R.tail v)=(D:ℤ)*A v) := by
  simp only [axisCertOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨len,start⟩,pos⟩,eq⟩,outcome⟩ := ok
  let d := q[R.r+1]?.getD 0
  let Q (u : Fin (R.r+2)) := q[u.val]?.getD 0
  let W (v : Fin n) := Q (R.head v)-Q (R.tail v)
  let A (v : Fin n) := Q (R.tail v)
  have sc (i) : d*R.height i=(D:ℤ)*Q i := R.list_harmonic_certificate hD q start eq i
  have cw (v) : d*w v=(D:ℤ)*W v := by
    rw [←R.width v,mul_sub,sc,sc,←mul_sub]
  have pD : 0<(D:ℤ) := by exact_mod_cast hD
  have incQ : StrictMono Q := by
    intro i j ij
    apply (mul_lt_mul_iff_right₀ pD).mp
    rw [←sc,←sc]
    exact mul_lt_mul_of_pos_left (R.height.strictMono ij) pos
  have incW : StrictMono W := by
    intro i j ij
    apply (mul_lt_mul_iff_right₀ pD).mp
    rw [←cw,←cw]
    exact mul_lt_mul_of_pos_left (order ij) pos
  have listQ : q=List.ofFn Q := by
    apply List.ext_getElem (by simp only [List.length_ofFn,len])
    intro i hi _
    simp only [List.getElem_ofFn,Q,List.getElem?_eq_getElem hi,Option.getD_some]
  have sorted : q.Pairwise (· < ·) := listQ ▸ List.pairwise_ofFn.mpr incQ
  let pair (v : Fin n) := (W v,A v)
  have edge : sortedCertEdges R.fullRows q=List.ofFn pair := R.sorted_edges_eq q W A (fun _=>rfl) (fun _=>rfl) incW
  rw [edge] at outcome
  have projW : (List.ofFn pair).map Prod.fst=List.ofFn W := List.map_ofFn
  have projA : (List.ofFn pair).map Prod.snd=List.ofFn A := List.map_ofFn
  rw [projW,projA] at outcome
  have nodup := List.nodup_ofFn.mpr incW.injective
  have signP (v) : 0<W v ↔ 0<w v := by
    rw [←mul_pos_iff_of_pos_left pD,←cw,mul_pos_iff_of_pos_left pos]
  have signN (v) : W v<0 ↔ w v<0 := by
    have h : (D:ℤ)*W v<0 ↔ W v<0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pD : (D:ℤ)*W v < (D:ℤ)*0 ↔ W v<0)
    have h' : d*w v<0 ↔ w v<0 := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ pos : d*w v < d*0 ↔ w v<0)
    rw [←cw] at h
    exact h.symm.trans h'
  have up' : 7≤((List.ofFn pair).filter (fun a=>decide (0<a.1))).length := by
    rw [length_cells pair (fun a=>0<a.1)]
    simpa only [pair,signP] using up
  have dn' : 4≤((List.ofFn pair).filter (fun a=>decide (a.1<0))).length := by
    rw [length_cells pair (fun a=>a.1<0)]
    simpa only [pair,signN] using dn
  have mem : AxisRow.mk d.toNat (List.ofFn W) (List.ofFn A)∈axisCatalog n := by
    apply outcome.resolve_left
    exact not_or.mpr ⟨not_or.mpr ⟨not_or.mpr ⟨not_not_intro sorted,not_not_intro nodup⟩,not_lt_of_ge up'⟩,not_lt_of_ge dn'⟩
  have cd : (d.toNat:ℤ)=d := Int.toNat_of_nonneg pos.le
  refine ⟨d.toNat,W,A,by omega,mem,?_,?_⟩
  · intro v
    rw [cd,cw]
  · intro v
    rw [cd,sc]

end TriLower.OrderedAxisRow
end

section
namespace TriLower

def rowInCount (rows : List (List ℕ)) (j : ℕ) : ℕ :=
  rows.countP (fun row => row.contains j)

def rowEdgeCount (rows : List (List ℕ)) : ℕ := (rows.map List.length).sum

def inferredSource (r : ℕ) (inside : List (List ℕ)) : List ℕ :=
  ((List.range r).map (·+1)).filter fun j => rowInCount inside j < (inside[j-1]?.getD []).length

def axisInnerChoices (r i : ℕ) : List (List ℕ) :=
  (List.range (r+2)).sublists.filter fun row =>
    (!row.contains i) && row.any (· < i) && row.any (i < ·) &&
      (row.contains (r+1) == decide (i=r))

structure AdmittedRows (n r : ℕ) (inside : List (List ℕ)) : Prop where
  len : inside.length=r
  choices : ∀ i<r, (inside[i]?.getD []) ∈ axisInnerChoices r (i+1)
  degree : ∀ i<r, rowInCount (inferredSource r inside :: inside) (i+1)=(inside[i]?.getD []).length
  sourceTwo : 2≤(inferredSource r inside).length
  total : (inferredSource r inside).length + rowEdgeCount inside=n

end TriLower
end

section
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ}

@[simp] theorem source_zero (R : OrderedAxisRow D w) : R.source=0 := le_antisymm (R.lowest 0) (Fin.zero_le _)
@[simp] theorem sink_last (R : OrderedAxisRow D w) : R.sink=Fin.last (R.r+1) :=
  Fin.le_antisymm (Fin.le_last _) (R.highest _)

theorem bounds_card (R : OrderedAxisRow D w) (pos : 0<D) : 2*R.r+2≤n := by
  classical
  let U := Finset.univ.erase R.sink
  have deg (u) (hu : u∈U) : 2≤(R.outs u).card := by
    have ns := (Finset.mem_erase.mp hu).1
    by_cases src : u=R.source
    · rw [src,R.outs_card]; exact R.sourceOut
    obtain ⟨a,ha,lt⟩ := R.ascend pos ns
    obtain ⟨c,hc,gt⟩ := R.descend src ns
    have ac : a≠c := by omega
    have inc : {a,c}⊆R.outs u := Finset.insert_subset ((R.mem_outs _ _).2 ha) (Finset.singleton_subset_iff.mpr ((R.mem_outs _ _).2 hc))
    have H := Finset.card_le_card inc
    simpa [ac] using H
  have H := Finset.sum_le_sum deg
  simp_rw [R.outs_card] at H
  rw [Finset.sum_card_fiberwise_eq_card_filter] at H
  have card : U.card=R.r+1 := by simp [U]
  have total := Finset.card_le_univ (Finset.univ.filter (fun e=>R.tail e∈U))
  simp only [Fintype.card_fin] at total
  simp [card] at H
  omega

theorem sink_from_top (R : OrderedAxisRow D w) (pos : 0<D) (u : Fin (R.r+2)) :
    R.sink∈R.outs u ↔ u.val=R.r := by
  obtain ⟨v,e,te,he,vs,vtop⟩ := R.last_incoming pos
  let top : Fin (R.r+2) := ⟨R.r,by omega⟩
  have ts : top≠R.sink := by rw [R.sink_last]; change ¬ (⟨R.r,_⟩:Fin (R.r+2))=Fin.last (R.r+1); intro H; have := congrArg Fin.val H; simp at this
  have vt : top≤v := vtop top ts
  have vt' : v=top := by
    apply Fin.ext
    change R.r≤v.val at vt
    have vv := v.isLt
    have non : v.val≠R.r+1 := by intro eq; apply vs; rw [R.sink_last]; exact Fin.ext eq
    change v.val=R.r
    omega
  constructor
  · intro hu
    obtain ⟨d,dt,dh⟩ := (R.mem_outs _ _).1 hu
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (R.sink_degree pos)
    have de : d=e := by
      have dm : d∈Finset.univ.filter (fun q=>R.head q=R.sink) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dh⟩
      have em : e∈Finset.univ.filter (fun q=>R.head q=R.sink) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      rw [ha] at dm em
      exact (Finset.mem_singleton.mp dm).trans (Finset.mem_singleton.mp em).symm
    exact congrArg Fin.val (dt.symm.trans ((congrArg R.tail de).trans (te.trans vt')))
  · intro h
    have uv : u=v := by rw [vt']; exact Fin.ext h
    exact (R.mem_outs _ _).2 ⟨e,te.trans uv.symm,he⟩

theorem two_interior (R : OrderedAxisRow D w) (pos : 0<D) : 2≤R.r := by
  classical
  have inc : R.outs R.source ⊆ Finset.univ.erase R.source := by
    intro u h
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    obtain ⟨e,te,he⟩ := (R.mem_outs _ _).1 h
    exact R.loopless e (te.trans he.symm)
  have size := Finset.card_le_card inc
  have lower := R.sourceOut
  rw [←R.outs_card] at lower
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at size
  have rpos : 0<R.r := by omega
  have nos : R.sink∉R.outs R.source := by
    intro h
    have hv := (R.sink_from_top pos R.source).1 h
    rw [R.source_zero] at hv
    simp at hv
    omega
  have inc' : R.outs R.source ⊆ (Finset.univ.erase R.source).erase R.sink := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => nos (e ▸ ha),inc ha⟩
  have sz := Finset.card_le_card inc'
  have sz' : ((Finset.univ.erase R.source).erase R.sink).card=R.r := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm (R.endpoints_ne pos),Finset.mem_univ _⟩)]
    simp
  rw [sz'] at sz
  omega

end TriLower.OrderedAxisRow
end

section
open Finset Classical
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ} (R : OrderedAxisRow D w)

theorem source_val : R.source.val=0 := by have hh := R.lowest (0 : Fin (R.r+2)); simpa using hh

theorem sink_val : R.sink.val=R.r+1 := by
  have hh := R.highest (Fin.last (R.r+1)); change R.r+1≤R.sink.val at hh
  have hh' := R.sink.isLt; omega

theorem fullRows_get (i : Fin (R.r+2)) : R.fullRows[i.val]?.getD []=((R.outs i).image Fin.val).sort := by
  rw [fullRows,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn,Option.getD_some]

theorem fullRows_length : R.fullRows.length=R.r+2 := by simp [fullRows]

theorem row_mem {i : Fin (R.r+2)} {j : ℕ} :
    j∈R.fullRows[i.val]?.getD [] ↔ ∃ e,R.tail e=i ∧ (R.head e).val=j := by
  rw [R.fullRows_get,Finset.mem_sort]
  simp [outs]

theorem row_card (i : Fin (R.r+2)) :
    (R.fullRows[i.val]?.getD []).length=(Finset.univ.filter (fun e=>R.tail e=i)).card := by
  rw [R.fullRows_get,Finset.length_sort,Finset.card_image_of_injective _ Fin.val_injective,R.outs_card]

theorem row_strict (i : Fin (R.r+2)) : (R.fullRows[i.val]?.getD []).Pairwise (· < ·) := by
  rw [R.fullRows_get]; exact (Finset.sortedLT_sort ((R.outs i).image Fin.val)).pairwise

theorem row_dest_count (i j : Fin (R.r+2)) :
    (R.fullRows[i.val]?.getD []).count j.val=(if R.Arrow i j then 1 else 0) := by
  classical
  by_cases h : R.Arrow i j
  · rw [if_pos h]
    apply List.count_eq_one_of_mem
    · rw [R.fullRows_get]; exact Finset.sort_nodup ..
    · exact R.row_mem.mpr (by simpa [Arrow,Fin.ext_iff] using h)
  · rw [if_neg h,List.count_eq_zero]
    intro hm
    exact h (by simpa [Arrow,Fin.ext_iff] using (R.row_mem.mp hm))

theorem row_dest_sum (j : Fin (R.r+2)) :
    ∑ i : Fin (R.r+2),(R.fullRows[i.val]?.getD []).count j.val=(univ.filter fun e=>R.head e=j).card := by
  classical
  have part (i : Fin (R.r+2)) : (if R.Arrow i j then 1 else 0)=(univ.filter (fun e=>R.tail e=i ∧ R.head e=j)).card := by
    by_cases hh : R.Arrow i j
    · obtain ⟨e,et,eh⟩ := hh
      have eq : (univ.filter (fun e=>R.tail e=i ∧ R.head e=j))={e} := by
        ext x; simp only [mem_filter,mem_univ,true_and,mem_singleton]
        constructor
        · rintro ⟨tx,hx⟩; exact R.simple (Prod.ext (tx.trans et.symm) (hx.trans eh.symm))
        · rintro rfl; exact ⟨et,eh⟩
      simp [eq,show R.Arrow i j from ⟨e,et,eh⟩]
    · have eq : (univ.filter (fun e=>R.tail e=i ∧ R.head e=j))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h; exact hh ⟨e,(mem_filter.mp h).2⟩
      simp [eq,hh]
  simp_rw [R.row_dest_count,part,Finset.card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro e _
  by_cases h : R.head e=j <;> simp [h]

theorem row_all_tails : ∑ i : Fin (R.r+2),(R.fullRows[i.val]?.getD []).length=n := by
  simp_rw [R.row_card,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

end TriLower.OrderedAxisRow
end

section
open Classical
namespace TriLower.OrderedAxisRow
variable {n D : ℕ} {w : Fin n→ℤ} (R : OrderedAxisRow D w)

private theorem countP_sum {α : Type*} (p : α→Bool) (l : List α) :
    l.countP p=(l.map (fun a=>if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hh : p a <;> simp [hh,ih,Nat.add_comm]

private theorem ofFn_getD {α : Type*} (a : α) (f : Fin n→α) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD a=f i := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [Option.getD_some,List.getElem_ofFn]

theorem admits_rows (pos : 0<D) : ∃ inside : List (List ℕ),
    R.fullRows = inferredSource R.r inside :: (inside ++ [[]]) ∧ AdmittedRows n R.r inside := by
  classical
  let row (i : Fin (R.r+2)) := R.fullRows[i.val]?.getD []
  let interiorIndex (i : Fin R.r) : Fin (R.r+2) := i.castSucc.succ
  let inside := List.ofFn (fun i => row (interiorIndex i))
  let first := row 0
  have sr : R.fullRows=List.ofFn row := by
    rw [fullRows]
    apply congrArg List.ofFn
    funext i
    exact (R.fullRows_get i).symm
  have sinkempty : row (Fin.last (R.r+1))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨e,he,_⟩ := R.row_mem.mp hj
    exact R.sinkOut e (he.trans R.sink_last.symm)
  have decomp : R.fullRows=first :: (inside ++ [[]]) := by
    calc
      R.fullRows = (row 0)::List.ofFn (fun j => row j.succ) := sr.trans List.ofFn_succ
      _ = _ := by
        rw [List.ofFn_succ']
        change _ :: (inside.concat (row (Fin.last R.r).succ))=_
        rw [show (Fin.last R.r).succ=Fin.last (R.r+1) from rfl,sinkempty]
        simp [first,List.concat_eq_append]
  have g (i : Fin R.r) : inside[i.val]?.getD []=row (interiorIndex i) := ofFn_getD [] _ i
  have deg (i : Fin R.r) : rowInCount (first::inside) (i.val+1)=(row (interiorIndex i)).length := by
    let j := interiorIndex i
    have js : j≠R.source := by rw [R.source_zero]; apply Fin.ne_of_val_ne; change i.val+1≠0; omega
    have jt : j≠R.sink := by rw [R.sink_last]; apply Fin.ne_of_val_ne; change i.val+1≠R.r+1; omega
    have ct (u : Fin (R.r+2)) : (if (row u).contains j.val then 1 else 0)=(row u).count j.val := by
      by_cases hh : j.val∈row u
      · rw [if_pos (by simpa using hh),List.count_eq_one_of_mem _ hh]
        exact (R.row_strict u).nodup
      · simp [hh,List.count_eq_zero.mpr hh]
    have eq : rowInCount R.fullRows j.val=(Finset.univ.filter fun e=>R.head e=j).card := by
      rw [rowInCount,countP_sum,sr,List.map_ofFn,List.sum_ofFn]
      change (∑ u,if (row u).contains j.val then 1 else 0)=_
      simp_rw [ct]
      exact R.row_dest_sum j
    rw [decomp] at eq
    have de := R.degree j
    rw [if_neg js,if_neg jt] at de
    have eq' : rowInCount (first::inside) j.val=(Finset.univ.filter fun e=>R.head e=j).card := by
      simpa [rowInCount,List.countP_cons,List.countP_append] using eq
    change rowInCount (first::inside) j.val=(R.fullRows[j.val]?.getD []).length
    rw [eq',R.row_card]; omega
  have get_mem (i : Fin (R.r+2)) (j : ℕ) (ji : j∈row i) : j<R.r+2 := by
    obtain ⟨e,_,rfl⟩ := R.row_mem.mp ji
    exact (R.head e).isLt
  have firstval (j : ℕ) (mem : j∈first) : 0<j ∧ j≤R.r := by
    obtain ⟨e,et,eh⟩ := R.row_mem.mp mem
    have hj := (R.head e).isLt
    have non : j≠0 := by
      intro eq; exact R.loopless e (et.trans (Fin.ext (by simpa [eq] using eh.symm)))
    have ns : j≠R.r+1 := by
      intro eq
      have he : R.head e=R.sink := by rw [R.sink_last]; exact Fin.ext (eh.trans eq)
      have zz := (R.sink_from_top pos 0).1 ((R.mem_outs _ _).2 ⟨e,et,he⟩)
      have rr := R.two_interior pos; simp at zz; omega
    omega
  have fst_eq : first=inferredSource R.r inside := by
    apply (R.row_strict 0).eq_of_mem_iff
    · apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun h => by omega)
    · intro j
      simp only [inferredSource,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
      constructor
      · intro hm
        obtain ⟨jp,jr⟩ := firstval j hm
        let v : Fin R.r := ⟨j-1,by omega⟩
        have vi : v.val+1=j := by change j-1+1=j; omega
        refine ⟨⟨v.val,v.isLt,vi⟩,?_⟩
        have H := deg v
        rw [vi] at H
        have eq : rowInCount (first::inside) j=rowInCount inside j+1 := by
          exact List.countP_cons_of_pos (List.contains_iff_mem.mpr hm)
        rw [eq] at H
        change rowInCount inside j < (inside[v.val]?.getD []).length
        rw [g]; omega
      · rintro ⟨⟨v,hv,rfl⟩,lt⟩
        let u : Fin R.r := ⟨v,hv⟩
        have H := deg u
        by_contra hm
        change v+1∉first at hm
        have H' : rowInCount (first::inside) (v+1)=(row (interiorIndex u)).length := H
        have eq : rowInCount (first::inside) (v+1)=rowInCount inside (v+1) :=
          List.countP_cons_of_neg (fun he => hm (List.contains_iff_mem.mp he))
        rw [eq] at H'
        simp only [Nat.add_sub_cancel] at lt
        change rowInCount inside (v+1)<(inside[u.val]?.getD []).length at lt
        rw [g] at lt
        omega
  refine ⟨inside,by rwa [←fst_eq],⟨List.length_ofFn,?_,?_,?_,?_⟩⟩
  · intro i hi
    let m : Fin R.r := ⟨i,hi⟩
    let u := interiorIndex m
    change inside[m.val]?.getD []∈_
    rw [g]
    have uv : u.val=i+1 := rfl
    have un : u≠R.source := by rw [R.source_zero]; apply Fin.ne_of_val_ne; change u.val≠0; omega
    have us : u≠R.sink := by rw [R.sink_last]; apply Fin.ne_of_val_ne; change u.val≠R.r+1; omega
    obtain ⟨lo,he,low⟩ := R.descend un us
    obtain ⟨up,hu,high⟩ := R.ascend pos us
    have dst {j : Fin (R.r+2)} (a : R.Arrow u j) : j.val∈row u := by
      obtain ⟨v,vt,vh⟩ := a
      exact R.row_mem.mpr ⟨v,vt,congrArg Fin.val vh⟩
    have no : i+1∉row u := by
      intro mem; obtain ⟨e,et,eh⟩ := R.row_mem.mp mem
      exact R.loopless e (et.trans (Fin.ext (eh.trans uv.symm)).symm)
    have top : R.r+1∈row u ↔ i+1=R.r := by
      rw [←uv,←R.sink_from_top pos u,R.mem_outs]
      constructor
      · intro h
        obtain ⟨e,et,eh⟩ := R.row_mem.mp h
        exact ⟨e,et,Fin.ext (eh.trans R.sink_val.symm)⟩
      · intro a; simpa only [R.sink_val] using dst a
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_sublists.mpr
      have sub : row u=((List.range (R.r+2)).filter (row u).contains) := by
        apply (R.row_strict u).eq_of_mem_iff (List.Pairwise.filter _ List.pairwise_lt_range)
        intro j; simp only [List.mem_filter,List.mem_range,List.contains_iff_mem]
        exact ⟨fun h=>⟨get_mem u j h,h⟩,And.right⟩
      rw [sub]; exact List.filter_sublist
    · have loh : (row u).any (· < i+1)=true := List.any_eq_true.mpr ⟨_,dst he,by simpa [←uv] using low⟩
      have uph : (row u).any (i+1 < ·)=true := List.any_eq_true.mpr ⟨_,dst hu,by simpa [←uv] using high⟩
      change ((!((row u).contains (i+1))) && (row u).any (· < i+1) && (row u).any (i+1 < ·) &&
        ((row u).contains (R.r+1) == decide (i+1=R.r)))=true
      rw [loh,uph]
      have nr : (row u).contains (i+1)=false := by simpa using no
      by_cases h : i+1=R.r
      · have m : (row u).contains (R.r+1)=true := List.contains_iff_mem.mpr (top.mpr h)
        rw [nr,m,decide_eq_true h]; rfl
      · have m : (row u).contains (R.r+1)=false := by simpa using (fun hh => h (top.mp hh))
        rw [nr,m,decide_eq_false h]; rfl
  · intro i hi; exact fst_eq ▸ (g ⟨i,hi⟩).symm ▸ deg ⟨i,hi⟩
  · rw [←fst_eq]; change 2≤(R.fullRows[(0 : Fin (R.r+2)).val]?.getD []).length
    rw [R.row_card,←R.source_zero]; exact R.sourceOut
  · have total : rowEdgeCount R.fullRows=n := by
      rw [rowEdgeCount,sr,List.map_ofFn,List.sum_ofFn]; exact R.row_all_tails
    simpa [decomp,rowEdgeCount,fst_eq] using total

end TriLower.OrderedAxisRow
end

section
namespace TriLower

theorem exclude_integral_flow_with_certificates
    (checked : ∀ n, n=12 ∨ n=13 ∨ n=14 → ∀ r, 2≤r → 2*r+2≤n → ∀ inside,
      AdmittedRows n r inside →
      ∃ q, axisCertOK n r (inferredSource r inside :: (inside++[[]])) q = true)
    {n : ℕ} (lo : 12 ≤ n) (hi : n < 15) : ¬ integerFlowWitness n := by
  intro flow
  obtain ⟨P⟩ := compatibleRows_of_integerFlowWitness flow
  have cases : n=12 ∨ n=13 ∨ n=14 := by omega
  apply no_compatible_catalog cases P
  intro i
  let R := P.row i
  obtain ⟨inside,hRows,admitted⟩ := R.admits_rows P.positive
  obtain ⟨q,hq⟩ := checked n cases R.r (R.two_interior P.positive) (R.bounds_card P.positive) inside admitted
  exact R.catalog_of_cert P.positive P.w.strictMono P.posCount P.negCount q (hRows ▸ hq)

end TriLower
end

section
namespace TriLower

def graphKey (inside : List (List ℕ)) : ℕ :=
  inside.foldl (fun x row => x*256+(row.map (fun j=>2^j)).sum) 0

def checkLeaf (lookup : ℕ → List ℤ) (n r : ℕ) (inside : List (List ℕ)) : Bool :=
  let s := inferredSource r inside
  let rows := s :: inside
  if s.length+rowEdgeCount inside != n || s.length<2 then true
  else if (List.range r).all (fun i => rowInCount rows (i+1) == (inside[i]?.getD []).length) then
    axisCertOK n r (s :: (inside++[[]])) (lookup (graphKey inside))
  else true

def searchRows (test : List (List ℕ) → Bool) (chosen : List (List ℕ)) (budget : ℕ) :
    List (List (List ℕ)) → Bool
  | [] => test chosen
  | choices :: rest => choices.all fun row =>
    if row.length + 2*rest.length ≤ budget then searchRows test (chosen++[row]) (budget-row.length) rest else true

def options (r : ℕ) := (List.range r).map (fun j => axisInnerChoices r (j+1))

def rowTest (lookup : ℕ → List ℤ) (n r : ℕ) : Bool :=
  searchRows (checkLeaf lookup n r) [] (n-2) (options r)

end TriLower
end

section
namespace TriLower
private theorem axisInnerChoices_two {r i : ℕ} {l : List ℕ} (h : l ∈ axisInnerChoices r i) : 2≤l.length := by
  obtain ⟨_,mask⟩ := List.mem_filter.mp h
  cases l with
  | nil => simp at mask
  | cons a l =>
    cases l with
    | nil =>
      simp at mask
      omega
    | cons b l => simp

private theorem size_bound (xs : List (List ℕ)) (h : ∀ x ∈ xs,2≤x.length) : 2*xs.length ≤ rowEdgeCount xs := by
  induction xs with
  | nil => simp [rowEdgeCount]
  | cons a s ih =>
    have z := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have p := h a (by simp)
    simp only [rowEdgeCount,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

private theorem searchRows_sound (test : List (List ℕ) → Bool) {inside : List (List ℕ)}
    {opts : List (List (List ℕ))} (allowed : List.Forall₂ (fun row choices => row∈choices) inside opts)
    (minimum : ∀ row ∈ inside,2≤row.length)
    (chosen : List (List ℕ)) (budget : ℕ) (room : rowEdgeCount inside ≤ budget)
    (ok : searchRows test chosen budget opts=true) : test (chosen++inside)=true := by
  induction allowed generalizing chosen budget with
  | nil => simpa [searchRows] using ok
  | @cons a choices xs opts ha hrest ih =>
    have m (x) (hx : x ∈ xs) := minimum _ (List.mem_cons_of_mem _ hx)
    have l := hrest.length_eq
    have s := size_bound xs m
    have t := List.all_eq_true.mp ok a ha
    have size : rowEdgeCount (a::xs) = a.length+rowEdgeCount xs := by simp [rowEdgeCount]
    rw [size] at room
    rw [if_pos (by omega : a.length+2*opts.length≤budget)] at t
    have res := ih m (chosen++[a]) (budget-a.length) (by omega) t
    simpa [List.append_assoc] using res

theorem rowTest_sound {lookup : ℕ → List ℤ} {n r : ℕ} {inside : List (List ℕ)}
    (A : AdmittedRows n r inside) (ok : rowTest lookup n r=true) :
    axisCertOK n r (inferredSource r inside :: (inside++[[]])) (lookup (graphKey inside))=true := by
  have allow : List.Forall₂ (fun row choices => row∈choices) inside (options r) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [options,A.len],?_⟩
    intro i hi ho
    have ir : i<r := by simpa [A.len] using hi
    simpa [options,List.get_eq_getElem,List.getElem?_eq_getElem,hi,ir] using A.choices i ir
  have min (x) (hx : x∈inside) : 2≤x.length := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    apply axisInnerChoices_two (r:=r) (i:=i+1)
    simpa [List.getElem?_eq_getElem,hi] using A.choices i (A.len ▸ hi)
  have leaf := searchRows_sound (checkLeaf lookup n r) allow min [] (n-2) (by have := A.sourceTwo; have := A.total; omega) ok
  have all : (List.range r).all (fun i => rowInCount (inferredSource r inside :: inside) (i+1) == (inside[i]?.getD []).length) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simpa using A.degree i (List.mem_range.mp hi)
  simpa [checkLeaf,A.total,not_lt_of_ge A.sourceTwo,all] using leaf

end TriLower
end

section
namespace TriLower

private def rowHeights12Chunk0 (k : ℕ) : List ℤ :=
  if k≤85070124 then (if k≤84611620 then (if k≤84481576 then (if k≤84480290 then (if k≤854806 then ([0, 1, 1, 2, 4]) else ([0, 1, 2, 4, 8, 15])) else (if k≤84480545 then ([0, 1, 2, 4, 7, 14]) else ([0, 1, 2, 4, 9, 14]))) else (if k≤84546344 then (if k≤84545825 then ([0, 1, 2, 3, 6, 12]) else ([0, 1, 2, 3, 8, 13])) else (if k≤84546856 then ([0, 1, 2, 3, 7, 11]) else ([0, 1, 2, 5, 9, 16])))) else (if k≤85004842 then (if k≤84612132 then (if k≤84612130 then ([0, 1, 2, 5, 8, 15]) else ([0, 1, 2, 5, 8, 14])) else (if k≤84612136 then ([0, 1, 2, 5, 8, 11]) else ([0, 2, 4, 5, 8, 17]))) else (if k≤85005354 then (if k≤85004844 then ([0, 2, 4, 5, 8, 15]) else ([0, 1, 2, 3, 4, 8])) else (if k≤85070122 then ([0, 2, 4, 3, 6, 13]) else ([0, 2, 4, 3, 6, 11]))))) else (if k≤85595169 then (if k≤85529124 then (if k≤85070889 then (if k≤85070377 then ([0, 1, 2, 2, 3, 7]) else ([0, 2, 4, 5, 6, 13])) else (if k≤85136424 then ([0, 2, 4, 7, 10, 13]) else ([0, 3, 6, 7, 11, 16]))) else (if k≤85594404 then (if k≤85529634 then ([0, 3, 6, 8, 10, 17]) else ([0, 3, 6, 5, 10, 14])) else (if k≤85594668 then ([0, 1, 2, 2, 3, 5]) else ([0, 3, 6, 7, 8, 16])))) else (if k≤85595688 then (if k≤85595178 then (if k≤85595174 then ([0, 3, 6, 7, 8, 15]) else ([0, 3, 6, 7, 8, 14])) else (if k≤85595180 then ([0, 3, 6, 7, 8, 11]) else ([0, 1, 2, 2, 3, 4]))) else (if k≤151590436 then (if k≤151590434 then ([0, 1, 1, 2, 4, 7]) else ([0, 1, 1, 2, 4, 7])) else (if k≤151590440 then ([0, 1, 1, 2, 4, 6]) else ([0, 2, 3, 4, 10, 17])))))

private def rowHeights12Chunk1 (k : ℕ) : List ℤ :=
  if k≤152179753 then (if k≤152114214 then (if k≤151655969 then (if k≤151655716 then (if k≤151655714 then ([0, 2, 3, 4, 9, 16]) else ([0, 2, 3, 4, 9, 15])) else (if k≤151655720 then ([0, 2, 3, 4, 9, 14]) else ([0, 2, 3, 4, 7, 14]))) else (if k≤152113702 then (if k≤151720996 then ([0, 1, 1, 2, 3, 5]) else ([0, 2, 3, 4, 6, 13])) else (if k≤152113708 then ([0, 2, 3, 4, 6, 11]) else ([0, 3, 4, 6, 8, 17])))) else (if k≤152178988 then (if k≤152114728 then (if k≤152114218 then ([0, 3, 4, 6, 8, 15]) else ([0, 3, 5, 6, 10, 14])) else (if k≤152178982 then ([0, 2, 5, 4, 8, 17]) else ([0, 2, 5, 4, 8, 15]))) else (if k≤152179747 then (if k≤152179237 then ([0, 1, 2, 2, 3, 7]) else ([0, 3, 5, 6, 7, 18])) else (if k≤152179749 then ([0, 3, 5, 6, 7, 16]) else ([0, 3, 5, 6, 7, 15]))))) else (if k≤218763809 then (if k≤152704038 then (if k≤152180268 then (if k≤152180008 then ([0, 3, 7, 6, 11, 16]) else ([0, 1, 2, 2, 3, 5])) else (if k≤152245284 then ([0, 4, 5, 8, 11, 17]) else ([0, 4, 7, 8, 9, 16]))) else (if k≤218698274 then (if k≤152704548 then ([0, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 3, 5])) else (if k≤218763554 then ([0, 3, 4, 5, 10, 17]) else ([0, 3, 4, 5, 7, 14])))) else (if k≤219287842 then (if k≤218764840 then (if k≤218764834 then ([0, 3, 4, 5, 8, 13]) else ([0, 3, 4, 5, 8, 11])) else (if k≤219222562 then ([0, 4, 5, 7, 10, 16]) else ([0, 4, 7, 5, 10, 16]))) else (if k≤219288102 then (if k≤219288097 then ([0, 2, 3, 3, 4, 8]) else ([0, 2, 3, 3, 4, 7])) else (if k≤219288106 then ([0, 2, 3, 3, 4, 7]) else ([0, 2, 3, 3, 4, 6])))))

private def rowHeights12Chunk2 (k : ℕ) : List ℤ :=
  if k≤285873448 then (if k≤285807658 then (if k≤219812898 then (if k≤219289128 then (if k≤219288618 then ([0, 5, 7, 8, 9, 14]) else ([0, 2, 3, 3, 4, 5])) else (if k≤219812388 then ([0, 2, 3, 3, 4, 5]) else ([0, 7, 10, 11, 12, 17]))) else (if k≤285807148 then (if k≤285807142 then ([0, 4, 3, 6, 8, 17]) else ([0, 4, 3, 6, 8, 15])) else (if k≤285807654 then ([0, 3, 2, 4, 6, 13]) else ([0, 3, 2, 4, 6, 11])))) else (if k≤285872677 then (if k≤285872422 then (if k≤285808168 then ([0, 5, 3, 6, 10, 14]) else ([0, 1, 1, 1, 2, 4])) else (if k≤285872428 then ([0, 1, 1, 1, 2, 4]) else ([0, 4, 5, 6, 8, 19]))) else (if k≤285873189 then (if k≤285873187 then ([0, 3, 4, 5, 6, 15]) else ([0, 3, 4, 5, 6, 14])) else (if k≤285873193 then ([0, 3, 4, 5, 6, 13]) else ([0, 1, 1, 1, 2, 3]))))) else (if k≤286921766 then (if k≤286331946 then (if k≤285938724 then (if k≤285873708 then ([0, 5, 6, 7, 10, 17]) else ([0, 5, 4, 7, 10, 16])) else (if k≤286331436 then ([0, 2, 2, 3, 4, 7]) else ([0, 2, 2, 3, 4, 7]))) else (if k≤286397481 then (if k≤286396716 then ([0, 2, 3, 2, 4, 7]) else ([0, 4, 6, 7, 8, 17])) else (if k≤286397486 then ([0, 4, 6, 7, 8, 15]) else ([0, 5, 8, 9, 10, 17])))) else (if k≤352981537 then (if k≤352916002 then (if k≤286921772 then ([0, 5, 8, 9, 10, 13]) else ([0, 5, 4, 8, 11, 17])) else (if k≤352981282 then ([0, 1, 1, 1, 2, 3]) else ([0, 5, 6, 7, 9, 18]))) else (if k≤352981546 then (if k≤352981542 then ([0, 5, 6, 7, 9, 16]) else ([0, 5, 6, 7, 9, 15])) else (if k≤352981548 then ([0, 5, 6, 7, 9, 14]) else ([0, 4, 5, 6, 7, 11])))))

private def rowHeights12Chunk3 (k : ℕ) : List ℤ :=
  if k≤21643797584 then (if k≤420091428 then (if k≤353506346 then (if k≤353505834 then (if k≤352982568 then ([0, 6, 7, 8, 11, 14]) else ([0, 3, 4, 4, 5, 8])) else (if k≤353505836 then ([0, 3, 4, 4, 5, 7]) else ([0, 6, 8, 9, 10, 15]))) else (if k≤420090918 then (if k≤420090406 then ([0, 6, 7, 8, 10, 17]) else ([0, 5, 6, 7, 8, 13])) else (if k≤420091426 then ([0, 7, 8, 9, 12, 17]) else ([0, 7, 8, 9, 12, 16])))) else (if k≤420615206 then (if k≤420614694 then (if k≤420091432 then ([0, 7, 8, 9, 12, 15]) else ([0, 3, 4, 4, 5, 8])) else (if k≤420614700 then ([0, 3, 4, 4, 5, 7]) else ([0, 7, 9, 10, 11, 17]))) else (if k≤487199266 then (if k≤420615210 then ([0, 7, 9, 10, 11, 16]) else ([0, 7, 8, 9, 11, 15])) else (if k≤21643797576 then ([0, 1, 2, 3, 5, 8, 13]) else ([0, 1, 2, 3, 5, 8, 11]))))) else (if k≤21644847184 then (if k≤21643928144 then (if k≤21643798608 then (if k≤21643798596 then ([0, 1, 2, 3, 5, 7, 12]) else ([0, 1, 2, 3, 5, 7, 9])) else (if k≤21643928136 then ([0, 1, 2, 3, 4, 7, 11]) else ([0, 1, 2, 3, 4, 7, 10]))) else (if k≤21643929680 then (if k≤21643929666 then ([0, 1, 2, 3, 4, 5, 9]) else ([0, 1, 2, 3, 4, 5, 6])) else (if k≤21644846160 then ([0, 2, 4, 6, 7, 10, 13]) else ([0, 1, 2, 3, 4, 5, 6])))) else (if k≤21778016324 then (if k≤21644978256 then (if k≤21644976720 then ([0, 2, 4, 6, 5, 8, 11]) else ([0, 2, 4, 6, 7, 8, 9])) else (if k≤21778015304 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤21778145864 then (if k≤21778016328 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 2, 4, 5, 6, 10, 15])) else (if k≤21778147394 then ([0, 2, 4, 5, 6, 7, 12]) else ([0, 2, 4, 5, 6, 7, 9])))))

private def rowHeights12Chunk4 (k : ℕ) : List ℤ :=
  if k≤22046582864 then (if k≤21779195984 then (if k≤21779064912 then (if k≤21779064900 then (if k≤21779063880 then ([0, 2, 4, 5, 6, 8, 11]) else ([0, 3, 6, 7, 9, 11, 16])) else (if k≤21779064904 then ([0, 3, 6, 7, 9, 11, 15]) else ([0, 3, 6, 7, 9, 11, 13]))) else (if k≤21779195970 then (if k≤21779194440 then ([0, 2, 4, 7, 6, 10, 13]) else ([0, 3, 6, 8, 9, 10, 17])) else (if k≤21779195976 then ([0, 3, 6, 8, 9, 10, 12]) else ([0, 3, 6, 8, 9, 10, 11])))) else (if k≤22046451792 then (if k≤22046451780 then (if k≤22046450760 then ([0, 4, 8, 7, 10, 12, 17]) else ([0, 3, 6, 5, 7, 9, 12])) else (if k≤22046451784 then ([0, 3, 6, 5, 7, 9, 13]) else ([0, 3, 6, 5, 7, 9, 11]))) else (if k≤22046582850 then (if k≤22046581320 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 3, 6, 7, 8, 9, 15])) else (if k≤22046582856 then ([0, 3, 6, 7, 8, 9, 11]) else ([0, 3, 6, 7, 8, 9, 10]))))) else (if k≤38824845904 then (if k≤38823797328 then (if k≤38823666768 then (if k≤38823666756 then ([0, 2, 3, 4, 6, 9, 15]) else ([0, 2, 3, 4, 6, 9, 12])) else (if k≤38823797316 then ([0, 2, 3, 4, 5, 8, 13]) else ([0, 2, 3, 4, 5, 8, 11]))) else (if k≤38823797840 then (if k≤38823797826 then ([0, 2, 3, 4, 5, 7, 12]) else ([0, 2, 3, 4, 5, 7, 9])) else (if k≤38824715344 then ([0, 4, 6, 8, 9, 12, 15]) else ([0, 4, 6, 8, 7, 10, 13])))) else (if k≤38957885508 then (if k≤38957884484 then (if k≤38824846416 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤38957884488 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤38958015048 then (if k≤38958015044 then ([0, 3, 5, 6, 7, 11, 17]) else ([0, 3, 5, 6, 7, 11, 16])) else (if k≤38958015554 then ([0, 3, 5, 6, 7, 9, 15]) else ([0, 3, 5, 6, 7, 9, 12])))))

private def rowHeights12Chunk5 (k : ℕ) : List ℤ :=
  if k≤39226319940 then (if k≤38959063624 then (if k≤38958933064 then (if k≤38958016580 then (if k≤38958016578 then ([0, 3, 5, 6, 7, 8, 13]) else ([0, 3, 5, 6, 7, 8, 11])) else (if k≤38958933060 then ([0, 3, 5, 6, 7, 9, 13]) else ([0, 3, 5, 6, 7, 9, 12]))) else (if k≤38958934084 then (if k≤38958933072 then ([0, 3, 5, 6, 7, 9, 11]) else ([0, 4, 7, 8, 10, 12, 17])) else (if k≤38959063620 then ([0, 5, 7, 10, 9, 13, 19]) else ([0, 5, 7, 10, 9, 13, 16])))) else (if k≤38959064144 then (if k≤38959064130 then (if k≤38959063632 then ([0, 5, 7, 10, 9, 13, 17]) else ([0, 2, 3, 4, 4, 5, 8])) else (if k≤38959064136 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 5, 6]))) else (if k≤38959065156 then (if k≤38959065154 then ([0, 5, 8, 10, 11, 12, 19]) else ([0, 5, 8, 10, 11, 12, 16])) else (if k≤38959065168 then ([0, 5, 8, 10, 11, 12, 13]) else ([0, 3, 7, 6, 9, 11, 15]))))) else (if k≤39226451016 then (if k≤39226450500 then (if k≤39226319952 then (if k≤39226319944 then ([0, 3, 7, 6, 9, 11, 16]) else ([0, 3, 7, 6, 9, 11, 13])) else (if k≤39226320964 then ([0, 2, 5, 4, 6, 8, 11]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤39226450512 then (if k≤39226450504 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤39226451010 then ([0, 5, 9, 10, 11, 13, 21]) else ([0, 5, 9, 10, 11, 13, 16])))) else (if k≤39226452048 then (if k≤39226452034 then (if k≤39226451024 then ([0, 5, 9, 10, 11, 13, 15]) else ([0, 4, 7, 8, 9, 10, 16])) else (if k≤39226452036 then ([0, 4, 7, 8, 9, 10, 13]) else ([0, 4, 7, 8, 9, 10, 11]))) else (if k≤73183405128 then (if k≤73183405124 then ([0, 4, 5, 6, 8, 11, 17]) else ([0, 4, 5, 6, 8, 11, 16])) else (if k≤73183406148 then ([0, 4, 5, 6, 8, 10, 15]) else ([0, 3, 4, 5, 6, 9, 14])))))

private def rowHeights12Chunk6 (k : ℕ) : List ℤ :=
  if k≤73184585794 then (if k≤73184453712 then (if k≤73183537218 then (if k≤73183536194 then (if k≤73183535688 then ([0, 3, 4, 5, 6, 9, 13]) else ([0, 3, 4, 5, 6, 8, 13])) else (if k≤73183536200 then ([0, 3, 4, 5, 6, 8, 11]) else ([0, 3, 4, 5, 6, 7, 11]))) else (if k≤73184453700 then (if k≤73183537220 then ([0, 3, 4, 5, 6, 7, 10]) else ([0, 5, 7, 9, 10, 13, 19])) else (if k≤73184453704 then ([0, 5, 7, 9, 10, 13, 17]) else ([0, 5, 7, 9, 10, 13, 16])))) else (if k≤73184584272 then (if k≤73184584260 then (if k≤73184454724 then ([0, 3, 4, 5, 6, 7, 10]) else ([0, 3, 5, 7, 6, 9, 13])) else (if k≤73184584264 then ([0, 3, 5, 7, 6, 9, 11]) else ([0, 3, 5, 7, 6, 9, 12]))) else (if k≤73184584776 then (if k≤73184584770 then ([0, 2, 3, 4, 4, 5, 8]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤73184584784 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 5, 7, 9, 10, 11, 17]))))) else (if k≤73318803524 then (if k≤73318672452 then (if k≤73184585808 then (if k≤73184585796 then ([0, 5, 7, 9, 10, 11, 15]) else ([0, 5, 7, 9, 10, 11, 12])) else (if k≤73318671432 then ([0, 4, 6, 7, 8, 10, 13]) else ([0, 6, 9, 10, 12, 14, 19]))) else (if k≤73318802504 then (if k≤73318801992 then ([0, 4, 6, 9, 8, 12, 15]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤73318803522 then ([0, 6, 9, 11, 12, 13, 20]) else ([0, 6, 9, 11, 12, 13, 17])))) else (if k≤73586188872 then (if k≤73586058312 then (if k≤73318803528 then ([0, 6, 9, 11, 12, 13, 15]) else ([0, 6, 10, 9, 12, 14, 19])) else (if k≤73586059332 then ([0, 4, 7, 6, 8, 10, 13]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤73586190402 then (if k≤73586189384 then ([0, 6, 10, 11, 12, 14, 17]) else ([0, 5, 8, 9, 10, 11, 17])) else (if k≤73586190404 then ([0, 5, 8, 9, 10, 11, 14]) else ([0, 5, 8, 9, 10, 11, 13])))))

private def rowHeights12Chunk7 (k : ℕ) : List ℤ :=
  if k≤141903012944 then (if k≤141903012420 then (if k≤141902881864 then (if k≤141902881860 then ([0, 7, 8, 9, 11, 14, 20]) else ([0, 7, 8, 9, 11, 14, 19])) else (if k≤141902881872 then ([0, 7, 8, 9, 11, 14, 17]) else (if k≤141902882884 then ([0, 6, 7, 8, 10, 12, 17]) else ([0, 6, 7, 8, 9, 12, 17])))) else (if k≤141903012432 then (if k≤141903012424 then ([0, 6, 7, 8, 9, 12, 16]) else ([0, 6, 7, 8, 9, 12, 15])) else (if k≤141903012930 then ([0, 5, 6, 7, 8, 10, 15]) else (if k≤141903012936 then ([0, 5, 6, 7, 8, 10, 13]) else ([0, 5, 6, 7, 8, 10, 12]))))) else (if k≤142037100612 then (if k≤141903013956 then (if k≤141903013954 then ([0, 4, 5, 6, 7, 8, 12]) else ([0, 4, 5, 6, 7, 8, 11])) else (if k≤141903013968 then ([0, 4, 5, 6, 7, 8, 9]) else (if k≤142037099592 then ([0, 3, 4, 4, 5, 6, 8]) else ([0, 3, 4, 4, 5, 6, 8])))) else (if k≤142037230664 then (if k≤142037230152 then ([0, 8, 10, 11, 12, 16, 21]) else ([0, 6, 8, 9, 10, 12, 15])) else (if k≤142037231682 then ([0, 5, 7, 8, 9, 10, 15]) else (if k≤142037231684 then ([0, 5, 7, 8, 9, 10, 13]) else ([0, 5, 7, 8, 9, 10, 12])))))

def rowHeights12 (k : ℕ) : List ℤ :=
  if k≤21778147400 then (if k≤219288108 then (if k≤151655204 then (rowHeights12Chunk0 k) else (rowHeights12Chunk1 k)) else (if k≤352982058 then (rowHeights12Chunk2 k) else (rowHeights12Chunk3 k))) else (if k≤73183535684 then (if k≤38958015560 then (rowHeights12Chunk4 k) else (rowHeights12Chunk5 k)) else (if k≤73586190408 then (rowHeights12Chunk6 k) else (rowHeights12Chunk7 k)))
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_2 : rowTest rowHeights12 12 2=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_3 : rowTest rowHeights12 12 3=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_4 : rowTest rowHeights12 12 4=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_12_5 : rowTest rowHeights12 12 5=true := by decide +kernel
end TriLower
end

section
namespace TriLower

private def rowHeights13Chunk0 (k : ℕ) : List ℤ :=
  if k≤85594406 then (if k≤85135916 then (if k≤84612648 then (if k≤84611364 then (if k≤84480808 then ([0, 1, 2, 4, 11, 18]) else ([0, 1, 2, 5, 10, 18])) else (if k≤84612129 then ([0, 1, 2, 5, 8, 16]) else ([0, 1, 2, 5, 12, 19]))) else (if k≤85004841 then (if k≤85004586 then ([0, 1, 2, 2, 4, 9]) else ([0, 2, 4, 5, 8, 19])) else (if k≤85070121 then ([0, 2, 4, 3, 6, 15]) else ([0, 1, 2, 3, 5, 10])))) else (if k≤85529132 then (if k≤85136428 then (if k≤85136426 then ([0, 2, 4, 7, 10, 21]) else ([0, 2, 4, 7, 10, 19])) else (if k≤85529126 then ([0, 3, 6, 7, 11, 24]) else ([0, 3, 6, 7, 11, 20]))) else (if k≤85529642 then (if k≤85529638 then ([0, 3, 6, 8, 10, 21]) else ([0, 3, 6, 8, 10, 19])) else (if k≤85530152 then ([0, 4, 8, 9, 15, 21]) else ([0, 3, 6, 5, 10, 21]))))) else (if k≤85660708 then (if k≤85595173 then (if k≤85594661 then (if k≤85594412 then ([0, 3, 6, 5, 10, 19]) else ([0, 1, 2, 2, 3, 7])) else (if k≤85595171 then ([0, 3, 6, 7, 8, 21]) else ([0, 3, 6, 7, 8, 18]))) else (if k≤85595432 then (if k≤85595177 then ([0, 3, 6, 7, 8, 17]) else ([0, 4, 8, 7, 13, 19])) else (if k≤85595692 then ([0, 1, 2, 2, 3, 5]) else ([0, 1, 2, 3, 4, 6])))) else (if k≤151655713 then (if k≤151590178 then (if k≤151589668 then ([0, 1, 1, 2, 5, 9]) else ([0, 1, 1, 2, 5, 9])) else (if k≤151590433 then ([0, 1, 1, 2, 4, 8]) else ([0, 2, 3, 4, 9, 18]))) else (if k≤151721508 then (if k≤151656232 then ([0, 2, 3, 4, 11, 18]) else ([0, 1, 1, 2, 4, 7])) else (if k≤152113446 then ([0, 1, 2, 2, 4, 9]) else ([0, 2, 3, 4, 6, 15])))))

private def rowHeights13Chunk1 (k : ℕ) : List ℤ :=
  if k≤218699298 then (if k≤152180265 then (if k≤152178981 then (if k≤152114730 then (if k≤152114211 then ([0, 3, 4, 6, 8, 21]) else ([0, 3, 5, 6, 10, 21])) else (if k≤152114732 then ([0, 3, 5, 6, 10, 19]) else ([0, 2, 5, 4, 8, 19]))) else (if k≤152180010 then (if k≤152179500 then ([0, 1, 3, 2, 5, 10]) else ([0, 3, 7, 6, 11, 24])) else (if k≤152180012 then ([0, 3, 7, 6, 11, 20]) else ([0, 1, 2, 2, 3, 7])))) else (if k≤152639012 then (if k≤152245292 then (if k≤152245286 then ([0, 4, 5, 8, 11, 24]) else ([0, 4, 5, 8, 11, 20])) else (if k≤152638502 then ([0, 2, 3, 4, 5, 10]) else ([0, 4, 7, 8, 13, 19]))) else (if k≤152704292 then (if k≤152704037 then ([0, 4, 7, 8, 9, 20]) else ([0, 4, 9, 8, 15, 21])) else (if k≤152704556 then ([0, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 4, 7]))))) else (if k≤219222566 then (if k≤218764578 then (if k≤218764068 then (if k≤218764066 then ([0, 3, 4, 5, 12, 21]) else ([0, 3, 4, 5, 12, 20])) else (if k≤218764072 then ([0, 3, 4, 5, 12, 19]) else ([0, 3, 4, 5, 11, 19]))) else (if k≤218829348 then (if k≤218764833 then ([0, 3, 4, 5, 8, 16]) else ([0, 1, 1, 2, 3, 5])) else (if k≤218829858 then ([0, 1, 1, 2, 3, 5]) else ([0, 4, 5, 7, 10, 21])))) else (if k≤219288099 then (if k≤219287846 then (if k≤219222570 then ([0, 4, 5, 7, 10, 19]) else ([0, 4, 7, 5, 10, 19])) else (if k≤219287850 then ([0, 4, 7, 5, 10, 21]) else ([0, 2, 3, 3, 4, 10]))) else (if k≤219288105 then (if k≤219288101 then ([0, 2, 3, 3, 4, 9]) else ([0, 2, 3, 3, 4, 9])) else (if k≤219288360 then ([0, 5, 9, 6, 13, 20]) else ([0, 5, 7, 8, 9, 22])))))

private def rowHeights13Chunk2 (k : ℕ) : List ℤ :=
  if k≤285873450 then (if k≤219813416 then (if k≤219812390 then (if k≤219353636 then (if k≤219289130 then ([0, 2, 3, 3, 4, 7]) else ([0, 5, 6, 9, 13, 20])) else (if k≤219354146 then ([0, 6, 7, 11, 15, 24]) else ([0, 2, 3, 3, 4, 7]))) else (if k≤219813410 then (if k≤219812902 then ([0, 7, 10, 11, 12, 19]) else ([0, 2, 3, 3, 4, 6])) else (if k≤219813412 then ([0, 2, 3, 3, 4, 5]) else ([0, 2, 3, 3, 4, 5])))) else (if k≤285808170 then (if k≤285807141 then (if k≤285806886 then ([0, 2, 1, 2, 4, 9]) else ([0, 4, 3, 6, 8, 21])) else (if k≤285807651 then ([0, 3, 2, 4, 6, 15]) else ([0, 5, 3, 6, 10, 19]))) else (if k≤285872421 then (if k≤285808172 then ([0, 5, 3, 6, 10, 21]) else ([0, 1, 1, 1, 2, 5])) else (if k≤285872940 then ([0, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 2, 4]))))) else (if k≤286396973 then (if k≤285938732 then (if k≤285873705 then (if k≤285873452 then ([0, 1, 1, 1, 2, 4]) else ([0, 5, 6, 7, 10, 23])) else (if k≤285938726 then ([0, 5, 4, 7, 10, 21]) else ([0, 5, 4, 7, 10, 19]))) else (if k≤286331950 then (if k≤286331438 then ([0, 2, 2, 3, 4, 9]) else ([0, 2, 2, 3, 4, 9])) else (if k≤286396718 then ([0, 2, 3, 2, 4, 9]) else ([0, 2, 3, 3, 4, 10])))) else (if k≤286856230 then (if k≤286397485 then (if k≤286397483 then ([0, 4, 6, 7, 8, 21]) else ([0, 4, 6, 7, 8, 19])) else (if k≤286463020 then ([0, 2, 2, 3, 4, 7]) else ([0, 5, 6, 8, 10, 19]))) else (if k≤286921774 then (if k≤286921765 then ([0, 5, 8, 9, 10, 22]) else ([0, 5, 8, 9, 10, 18])) else (if k≤286922284 then ([0, 2, 3, 3, 4, 6]) else ([0, 5, 4, 8, 11, 24])))))

private def rowHeights13Chunk3 (k : ℕ) : List ℤ :=
  if k≤354030118 then (if k≤352982051 then (if k≤352981539 then (if k≤352981286 then (if k≤352916010 then ([0, 5, 4, 8, 11, 20]) else ([0, 1, 1, 1, 2, 4])) else (if k≤352981290 then ([0, 1, 1, 1, 2, 4]) else ([0, 5, 6, 7, 9, 22]))) else (if k≤352981545 then (if k≤352981541 then ([0, 5, 6, 7, 9, 21]) else ([0, 5, 6, 7, 9, 20])) else (if k≤352981800 then ([0, 1, 1, 1, 2, 3]) else ([0, 4, 5, 6, 7, 17])))) else (if k≤353440298 then (if k≤353047076 then (if k≤352982570 then ([0, 6, 7, 8, 11, 19]) else ([0, 7, 6, 11, 15, 24])) else (if k≤353047586 then ([0, 6, 5, 9, 13, 20]) else ([0, 2, 2, 3, 4, 7]))) else (if k≤353505833 then (if k≤353505578 then ([0, 6, 8, 5, 10, 19]) else ([0, 3, 4, 4, 5, 11])) else (if k≤353505838 then ([0, 3, 4, 4, 5, 9]) else ([0, 3, 4, 4, 5, 8]))))) else (if k≤420090660 then (if k≤420024870 then (if k≤354030630 then (if k≤354030124 then ([0, 3, 4, 4, 5, 7]) else ([0, 8, 11, 12, 13, 20])) else (if k≤354030634 then ([0, 8, 11, 12, 13, 19]) else ([0, 3, 2, 4, 5, 10]))) else (if k≤420090150 then (if k≤420025890 then ([0, 7, 4, 8, 13, 19]) else ([0, 1, 1, 1, 2, 4])) else (if k≤420090405 then ([0, 6, 7, 8, 10, 23]) else ([0, 1, 1, 1, 2, 3])))) else (if k≤420091430 then (if k≤420091170 then (if k≤420090915 then ([0, 5, 6, 7, 8, 19]) else ([0, 1, 1, 1, 2, 3])) else (if k≤420091425 then ([0, 7, 8, 9, 12, 24]) else ([0, 7, 8, 9, 12, 21]))) else (if k≤420091436 then (if k≤420091434 then ([0, 7, 8, 9, 12, 20]) else ([0, 7, 8, 9, 12, 19])) else (if k≤420549158 then ([0, 6, 5, 8, 10, 19]) else ([0, 2, 3, 2, 4, 7])))))

private def rowHeights13Chunk4 (k : ℕ) : List ℤ :=
  if k≤21627020360 then (if k≤487199270 then (if k≤420615214 then (if k≤420614702 then (if k≤420614693 then ([0, 3, 4, 4, 5, 11]) else ([0, 3, 4, 4, 5, 9])) else (if k≤420615203 then ([0, 7, 9, 10, 11, 26]) else ([0, 7, 9, 10, 11, 18]))) else (if k≤420615724 then (if k≤420615722 then ([0, 3, 4, 4, 5, 8]) else ([0, 3, 4, 4, 5, 7])) else (if k≤421139494 then ([0, 9, 12, 13, 14, 21]) else ([0, 7, 8, 9, 11, 18])))) else (if k≤21627019844 then (if k≤487723558 then (if k≤487200290 then ([0, 8, 9, 10, 13, 18]) else ([0, 4, 5, 5, 6, 9])) else (if k≤487723562 then ([0, 4, 5, 5, 6, 9]) else ([0, 1, 2, 4, 7, 13, 24]))) else (if k≤21627019856 then (if k≤21627019848 then ([0, 1, 2, 4, 7, 13, 22]) else ([0, 1, 2, 4, 7, 13, 19])) else (if k≤21627020354 then ([0, 1, 2, 4, 7, 12, 23]) else ([0, 1, 2, 4, 7, 12, 20]))))) else (if k≤21627152450 then (if k≤21627021392 then (if k≤21627021378 then (if k≤21627020368 then ([0, 1, 2, 4, 7, 12, 17]) else ([0, 1, 2, 4, 7, 10, 19])) else (if k≤21627021380 then ([0, 1, 2, 4, 7, 10, 18]) else ([0, 1, 2, 4, 7, 10, 13]))) else (if k≤21627150920 then (if k≤21627150914 then ([0, 1, 2, 4, 6, 11, 21]) else ([0, 1, 2, 4, 6, 11, 18])) else (if k≤21627150928 then ([0, 1, 2, 4, 6, 11, 16]) else ([0, 1, 2, 4, 6, 8, 15])))) else (if k≤21628199504 then (if k≤21628068944 then (if k≤21628068432 then ([0, 1, 2, 4, 4, 7, 10]) else ([0, 2, 4, 8, 9, 14, 19])) else (if k≤21628069968 then ([0, 2, 4, 8, 11, 14, 17]) else ([0, 2, 4, 8, 7, 12, 17]))) else (if k≤21643731528 then (if k≤21643731524 then ([0, 1, 2, 3, 6, 11, 20]) else ([0, 1, 2, 3, 6, 11, 19])) else (if k≤21643731536 then ([0, 1, 2, 3, 6, 11, 16]) else ([0, 1, 2, 3, 6, 10, 19])))))

private def rowHeights13Chunk5 (k : ℕ) : List ℤ :=
  if k≤21643929665 then (if k≤21643796816 then (if k≤21643733060 then (if k≤21643732048 then (if k≤21643732040 then ([0, 1, 2, 3, 6, 10, 17]) else ([0, 1, 2, 3, 6, 10, 14])) else (if k≤21643733058 then ([0, 1, 2, 3, 6, 9, 17]) else ([0, 1, 2, 3, 6, 9, 16]))) else (if k≤21643796804 then (if k≤21643733072 then ([0, 1, 2, 3, 6, 9, 12]) else ([0, 1, 2, 3, 5, 10, 18])) else (if k≤21643796808 then ([0, 1, 2, 3, 5, 10, 17]) else ([0, 1, 2, 3, 5, 10, 15])))) else (if k≤21643927874 then (if k≤21643798593 then (if k≤21643797569 then ([0, 1, 2, 3, 5, 8, 16]) else ([0, 1, 2, 3, 5, 7, 14])) else (if k≤21643799632 then ([0, 1, 2, 3, 5, 10, 15]) else ([0, 1, 2, 3, 4, 8, 15]))) else (if k≤21643927888 then (if k≤21643927880 then ([0, 1, 2, 3, 4, 8, 13]) else ([0, 1, 2, 3, 4, 8, 12])) else (if k≤21643928129 then ([0, 1, 2, 3, 4, 7, 14]) else ([0, 1, 2, 3, 4, 5, 10]))))) else (if k≤21644846168 then (if k≤21644780112 then (if k≤21644060744 then (if k≤21643930192 then ([0, 1, 2, 3, 4, 8, 12]) else ([0, 1, 2, 3, 6, 9, 15])) else (if k≤21644060752 then ([0, 1, 2, 3, 6, 9, 12]) else ([0, 2, 4, 6, 7, 12, 17]))) else (if k≤21644781648 then (if k≤21644780624 then ([0, 1, 2, 3, 4, 6, 8]) else ([0, 2, 4, 6, 9, 12, 15])) else (if k≤21644845392 then ([0, 2, 4, 6, 5, 10, 15]) else ([0, 2, 4, 6, 7, 10, 17])))) else (if k≤21644978258 then (if k≤21644976464 then (if k≤21644847188 then ([0, 1, 2, 3, 4, 5, 9]) else ([0, 1, 2, 3, 2, 4, 6])) else (if k≤21644976728 then ([0, 2, 4, 6, 5, 8, 13]) else ([0, 2, 4, 6, 7, 8, 15]))) else (if k≤21645894728 then (if k≤21645109328 then ([0, 2, 4, 6, 9, 12, 15]) else ([0, 3, 6, 9, 10, 14, 19])) else (if k≤21645895748 then ([0, 3, 6, 9, 11, 13, 20]) else ([0, 3, 6, 9, 11, 13, 17])))))

private def rowHeights13Chunk6 (k : ℕ) : List ℤ :=
  if k≤21762287684 then (if k≤21761239106 then (if k≤21646026824 then (if k≤21646025288 then (if k≤21645895760 then ([0, 3, 6, 9, 11, 13, 15]) else ([0, 3, 6, 9, 8, 13, 17])) else (if k≤21646026818 then ([0, 3, 6, 9, 10, 11, 19]) else ([0, 3, 6, 9, 10, 11, 13]))) else (if k≤21761237576 then (if k≤21646026832 then ([0, 3, 6, 9, 10, 11, 12]) else ([0, 2, 4, 5, 8, 14, 23])) else (if k≤21761238088 then ([0, 2, 4, 5, 8, 12, 19]) else ([0, 2, 4, 5, 8, 11, 20])))) else (if k≤21761370178 then (if k≤21761239112 then (if k≤21761239108 then ([0, 2, 4, 5, 8, 11, 18]) else ([0, 2, 4, 5, 8, 11, 17])) else (if k≤21761368648 then ([0, 1, 2, 3, 4, 7, 11]) else ([0, 1, 2, 3, 4, 5, 9]))) else (if k≤21762286664 then (if k≤21762286152 then ([0, 1, 2, 4, 4, 7, 10]) else ([0, 2, 4, 7, 8, 12, 17])) else (if k≤21762287682 then ([0, 1, 2, 3, 4, 5, 9]) else ([0, 1, 2, 3, 4, 5, 8]))))) else (if k≤21777950788 then (if k≤21762418754 then (if k≤21762287696 then (if k≤21762287688 then ([0, 1, 2, 3, 4, 5, 7]) else ([0, 1, 2, 3, 4, 5, 6])) else (if k≤21762417224 then ([0, 2, 4, 9, 8, 14, 19]) else ([0, 3, 6, 10, 12, 14, 25]))) else (if k≤21777949768 then (if k≤21777949256 then ([0, 2, 4, 3, 6, 10, 17]) else ([0, 2, 4, 3, 6, 8, 13])) else (if k≤21777950786 then ([0, 2, 4, 3, 6, 9, 16]) else ([0, 2, 4, 3, 6, 9, 14])))) else (if k≤21778017352 then (if k≤21778014536 then (if k≤21777950792 then ([0, 2, 4, 3, 6, 9, 15]) else ([0, 1, 2, 2, 3, 6, 10])) else (if k≤21778016321 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 5, 8]))) else (if k≤21778145608 then (if k≤21778017360 then ([0, 1, 2, 2, 3, 5, 7]) else ([0, 2, 4, 5, 6, 12, 19])) else (if k≤21778147393 then ([0, 2, 4, 5, 6, 7, 14]) else ([0, 2, 4, 5, 6, 11, 17])))))

private def rowHeights13Chunk7 (k : ℕ) : List ℤ :=
  if k≤21779194184 then (if k≤21778999376 then (if k≤21778998344 then (if k≤21778278472 then (if k≤21778147920 then ([0, 2, 4, 5, 6, 11, 16]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤21778997832 then ([0, 2, 4, 5, 6, 10, 15]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤21778999364 then (if k≤21778999362 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤21778999368 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 5])))) else (if k≤21779064908 then (if k≤21779063896 then (if k≤21779063112 then ([0, 2, 4, 7, 6, 12, 17]) else ([0, 2, 4, 5, 6, 8, 13])) else (if k≤21779064897 then ([0, 3, 6, 7, 9, 11, 22]) else ([0, 3, 6, 7, 9, 11, 20]))) else (if k≤21779064920 then (if k≤21779064916 then ([0, 3, 6, 7, 9, 11, 18]) else ([0, 3, 6, 7, 9, 11, 17])) else (if k≤21779065936 then ([0, 3, 6, 8, 9, 13, 17]) else ([0, 1, 2, 4, 3, 6, 8]))))) else (if k≤21780113480 then (if k≤21779195986 then (if k≤21779195969 then (if k≤21779194456 then ([0, 2, 4, 7, 6, 10, 17]) else ([0, 3, 6, 8, 9, 10, 20])) else (if k≤21779195978 then ([0, 3, 6, 8, 9, 10, 19]) else ([0, 3, 6, 8, 9, 10, 18]))) else (if k≤21779196496 then (if k≤21779195992 then ([0, 3, 6, 8, 9, 10, 13]) else ([0, 3, 6, 10, 9, 14, 19])) else (if k≤21779327048 then ([0, 4, 8, 9, 12, 15, 21]) else ([0, 2, 4, 5, 6, 7, 9])))) else (if k≤21912234052 then (if k≤21912233028 then (if k≤21780244552 then ([0, 4, 8, 11, 12, 13, 15]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤21912233032 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤21912363592 then (if k≤21912363588 then ([0, 3, 6, 7, 8, 13, 20]) else ([0, 3, 6, 7, 8, 13, 19])) else (if k≤21912364098 then ([0, 3, 6, 7, 8, 10, 17]) else ([0, 3, 6, 7, 8, 10, 13])))))

private def rowHeights13Chunk8 (k : ℕ) : List ℤ :=
  if k≤22029673032 then (if k≤21913412168 then (if k≤21913281608 then (if k≤21912365124 then (if k≤21912365122 then ([0, 3, 6, 7, 8, 9, 15]) else ([0, 3, 6, 7, 8, 9, 12])) else (if k≤21913281604 then ([0, 4, 8, 9, 11, 14, 20]) else ([0, 4, 8, 9, 11, 14, 19]))) else (if k≤21913282628 then (if k≤21913281616 then ([0, 4, 8, 9, 11, 14, 17]) else ([0, 5, 10, 11, 14, 17, 24])) else (if k≤21913412164 then ([0, 4, 8, 11, 9, 14, 20]) else ([0, 4, 8, 11, 9, 14, 17])))) else (if k≤21913412688 then (if k≤21913412674 then (if k≤21913412176 then ([0, 4, 8, 11, 9, 14, 19]) else ([0, 2, 4, 5, 5, 6, 10])) else (if k≤21913412680 then ([0, 2, 4, 5, 5, 6, 7]) else ([0, 2, 4, 5, 5, 6, 7]))) else (if k≤21913413700 then (if k≤21913413698 then ([0, 5, 10, 12, 13, 14, 23]) else ([0, 5, 10, 12, 13, 14, 18])) else (if k≤21913413712 then ([0, 5, 10, 12, 13, 14, 15]) else ([0, 4, 8, 7, 10, 16, 25]))))) else (if k≤22046384712 then (if k≤22029674568 then (if k≤22029674562 then (if k≤22029673544 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 7])) else (if k≤22029674564 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤22029804104 then (if k≤22029674576 then ([0, 1, 2, 2, 3, 4, 5]) else ([0, 4, 8, 9, 10, 16, 23])) else (if k≤22029805634 then ([0, 3, 6, 8, 10, 12, 21]) else ([0, 1, 2, 1, 2, 3, 5])))) else (if k≤22046386248 then (if k≤22046386242 then (if k≤22046385224 then ([0, 4, 8, 5, 10, 12, 19]) else ([0, 1, 2, 1, 2, 3, 5])) else (if k≤22046386244 then ([0, 1, 2, 1, 2, 3, 4]) else ([0, 1, 2, 1, 2, 3, 5]))) else (if k≤22046449992 then (if k≤22046386256 then ([0, 1, 2, 1, 2, 3, 4]) else ([0, 4, 8, 5, 6, 12, 19])) else (if k≤22046450776 then ([0, 4, 8, 7, 10, 12, 19]) else ([0, 3, 6, 5, 7, 9, 18])))))

private def rowHeights13Chunk9 (k : ℕ) : List ℤ :=
  if k≤22047629912 then (if k≤22046582858 then (if k≤22046452816 then (if k≤22046451796 then (if k≤22046451788 then ([0, 3, 6, 5, 7, 9, 16]) else ([0, 3, 6, 5, 7, 9, 14])) else (if k≤22046451800 then ([0, 3, 6, 5, 7, 9, 15]) else ([0, 5, 10, 8, 11, 15, 19]))) else (if k≤22046581336 then (if k≤22046581064 then ([0, 4, 8, 7, 6, 12, 17]) else ([0, 1, 2, 2, 2, 3, 5])) else (if k≤22046582849 then ([0, 3, 6, 7, 8, 9, 18]) else ([0, 3, 6, 7, 8, 9, 17])))) else (if k≤22046713928 then (if k≤22046582872 then (if k≤22046582866 then ([0, 3, 6, 7, 8, 9, 16]) else ([0, 3, 6, 7, 8, 9, 12])) else (if k≤22046583376 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 5, 10, 9, 12, 15, 21]))) else (if k≤22047500372 then (if k≤22047499352 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 2, 4, 4, 5, 6, 9])) else (if k≤22047500376 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 2, 4, 5, 4, 6, 9]))))) else (if k≤22180799048 then (if k≤22180668488 then (if k≤22047631448 then (if k≤22047631442 then ([0, 4, 8, 10, 11, 12, 21]) else ([0, 4, 8, 10, 11, 12, 15])) else (if k≤22180668484 then ([0, 5, 10, 9, 13, 16, 22]) else ([0, 5, 10, 9, 13, 16, 23]))) else (if k≤22180669508 then (if k≤22180668496 then ([0, 5, 10, 9, 13, 16, 19]) else ([0, 4, 8, 7, 10, 13, 18])) else (if k≤22180799044 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4])))) else (if k≤22180799568 then (if k≤22180799554 then (if k≤22180799056 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 5, 10, 11, 12, 14, 23])) else (if k≤22180799560 then ([0, 5, 10, 11, 12, 14, 17]) else ([0, 5, 10, 11, 12, 14, 16]))) else (if k≤22180800580 then (if k≤22180800578 then ([0, 4, 8, 9, 10, 11, 18]) else ([0, 4, 8, 9, 10, 11, 14])) else (if k≤22180800592 then ([0, 4, 8, 9, 10, 11, 12]) else ([0, 3, 6, 5, 7, 8, 11])))))

private def rowHeights13Chunk10 (k : ℕ) : List ℤ :=
  if k≤38808068688 then (if k≤38806889538 then (if k≤22315018306 then (if k≤22315016776 then (if k≤22314887236 then ([0, 5, 10, 8, 11, 14, 18]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤22315017288 then ([0, 6, 12, 13, 14, 16, 19]) else ([0, 5, 10, 11, 12, 13, 21]))) else (if k≤22315018312 then (if k≤22315018308 then ([0, 5, 10, 11, 12, 13, 16]) else ([0, 5, 10, 11, 12, 13, 15])) else (if k≤38806889028 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 9])))) else (if k≤38807020100 then (if k≤38806889552 then (if k≤38806889540 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 7])) else (if k≤38807020098 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 9]))) else (if k≤38807020610 then (if k≤38807020112 then ([0, 1, 1, 2, 3, 5, 7]) else ([0, 1, 1, 2, 3, 5, 9])) else (if k≤38807938128 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4]))))) else (if k≤38823797060 then (if k≤38823601232 then (if k≤38823601218 then (if k≤38823600708 then ([0, 2, 3, 4, 8, 14, 25]) else ([0, 2, 3, 4, 8, 13, 24])) else (if k≤38823601220 then ([0, 2, 3, 4, 8, 13, 23]) else ([0, 2, 3, 4, 8, 13, 18]))) else (if k≤38823666753 then (if k≤38823665988 then ([0, 2, 3, 4, 6, 12, 21]) else ([0, 2, 3, 4, 6, 9, 18])) else (if k≤38823797058 then ([0, 2, 3, 4, 5, 10, 18]) else ([0, 2, 3, 4, 5, 10, 17])))) else (if k≤38823798352 then (if k≤38823797313 then (if k≤38823797072 then ([0, 2, 3, 4, 5, 10, 15]) else ([0, 2, 3, 4, 5, 8, 16])) else (if k≤38823797825 then ([0, 2, 3, 4, 5, 7, 14]) else ([0, 2, 3, 4, 5, 10, 15]))) else (if k≤38823928912 then (if k≤38823928904 then ([0, 2, 3, 4, 7, 11, 18]) else ([0, 2, 3, 4, 7, 11, 15])) else (if k≤38823929924 then ([0, 2, 3, 4, 7, 10, 17]) else ([0, 2, 3, 4, 7, 10, 13])))))

private def rowHeights13Chunk11 (k : ℕ) : List ℤ :=
  if k≤38825894984 then (if k≤38825763908 then (if k≤38824845908 then (if k≤38824715348 then (if k≤38824649808 then ([0, 4, 6, 8, 11, 16, 21]) else ([0, 4, 6, 8, 9, 12, 21])) else (if k≤38824845648 then ([0, 4, 6, 8, 5, 10, 15]) else ([0, 4, 6, 8, 7, 10, 17]))) else (if k≤38824977488 then (if k≤38824846418 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 2, 3, 4, 5, 7, 9])) else (if k≤38824978512 then ([0, 4, 6, 8, 11, 14, 17]) else ([0, 6, 9, 12, 13, 17, 25])))) else (if k≤38825894468 then (if k≤38825763920 then (if k≤38825763912 then ([0, 6, 9, 12, 13, 17, 22]) else ([0, 6, 9, 12, 13, 17, 21])) else (if k≤38825764932 then ([0, 6, 9, 12, 14, 16, 23]) else ([0, 6, 9, 12, 11, 16, 23]))) else (if k≤38825894480 then (if k≤38825894472 then ([0, 6, 9, 12, 11, 16, 20]) else ([0, 6, 9, 12, 11, 16, 21])) else (if k≤38825894978 then ([0, 2, 3, 4, 4, 5, 8]) else ([0, 2, 3, 4, 4, 5, 6]))))) else (if k≤38941107272 then (if k≤38825896016 then (if k≤38825896002 then (if k≤38825894992 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 6, 9, 12, 13, 14, 22])) else (if k≤38825896004 then ([0, 6, 9, 12, 13, 14, 19]) else ([0, 6, 9, 12, 13, 14, 15]))) else (if k≤38941107266 then (if k≤38941106756 then ([0, 2, 3, 4, 6, 10, 17]) else ([0, 2, 3, 4, 6, 9, 16])) else (if k≤38941107268 then ([0, 2, 3, 4, 6, 9, 15]) else ([0, 2, 3, 4, 6, 9, 14])))) else (if k≤38941237832 then (if k≤38941237826 then (if k≤38941108292 then ([0, 2, 3, 4, 6, 8, 13]) else ([0, 3, 4, 6, 8, 13, 23])) else (if k≤38941237828 then ([0, 3, 4, 6, 8, 13, 22]) else ([0, 3, 4, 6, 8, 13, 20]))) else (if k≤38941239362 then (if k≤38941238338 then ([0, 3, 4, 6, 8, 12, 21]) else ([0, 3, 4, 6, 8, 10, 17])) else (if k≤38942155332 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])))))

private def rowHeights13Chunk12 (k : ℕ) : List ℤ :=
  if k≤38957883716 then (if k≤38942286416 then (if k≤38942156868 then (if k≤38942155848 then (if k≤38942155844 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤38942155856 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 4, 5, 8, 10, 12, 19]))) else (if k≤38942286404 then (if k≤38942286402 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤38942286408 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4])))) else (if k≤38957818946 then (if k≤38942287938 then (if k≤38942286914 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 5, 6, 10, 12, 14, 23])) else (if k≤38957818436 then ([0, 2, 5, 4, 8, 14, 23]) else ([0, 2, 5, 4, 8, 11, 20]))) else (if k≤38957818952 then (if k≤38957818948 then ([0, 2, 5, 4, 8, 11, 17]) else ([0, 2, 5, 4, 8, 11, 18])) else (if k≤38957819972 then ([0, 2, 5, 4, 8, 12, 19]) else ([0, 1, 2, 2, 3, 6, 10]))))) else (if k≤38958015553 then (if k≤38958014786 then (if k≤38957886532 then (if k≤38957884481 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 5, 8])) else (if k≤38957886544 then ([0, 1, 2, 2, 3, 5, 7]) else ([0, 3, 5, 6, 7, 14, 25]))) else (if k≤38958014792 then (if k≤38958014788 then ([0, 3, 5, 6, 7, 14, 23]) else ([0, 3, 5, 6, 7, 14, 22])) else (if k≤38958015041 then ([0, 3, 5, 6, 7, 11, 22]) else ([0, 3, 5, 6, 7, 9, 18])))) else (if k≤38958017092 then (if k≤38958016080 then (if k≤38958016072 then ([0, 3, 5, 6, 7, 13, 20]) else ([0, 3, 5, 6, 7, 13, 19])) else (if k≤38958016577 then ([0, 3, 5, 6, 7, 8, 16]) else ([0, 3, 5, 6, 7, 12, 19]))) else (if k≤38958017602 then (if k≤38958017104 then ([0, 3, 5, 6, 7, 12, 17]) else ([0, 3, 5, 6, 7, 10, 17])) else (if k≤38958017616 then ([0, 3, 5, 6, 7, 10, 13]) else ([0, 1, 2, 2, 3, 4, 6])))))

private def rowHeights13Chunk13 (k : ℕ) : List ℤ :=
  if k≤38959063362 then (if k≤38958868548 then (if k≤38958867522 then (if k≤38958147656 then (if k≤38958147652 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤38958867012 then ([0, 4, 7, 8, 10, 16, 25]) else ([0, 1, 2, 2, 3, 4, 7]))) else (if k≤38958867528 then (if k≤38958867524 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤38958867536 then ([0, 1, 2, 2, 3, 4, 5]) else ([0, 1, 2, 2, 3, 4, 6])))) else (if k≤38958933076 then (if k≤38958933057 then (if k≤38958932292 then ([0, 4, 5, 8, 6, 12, 19]) else ([0, 3, 5, 6, 7, 9, 18])) else (if k≤38958933068 then ([0, 3, 5, 6, 7, 9, 16]) else ([0, 3, 5, 6, 7, 9, 15]))) else (if k≤38958934100 then (if k≤38958933080 then ([0, 3, 5, 6, 7, 9, 14]) else ([0, 4, 7, 8, 10, 12, 19])) else (if k≤38958935120 then ([0, 5, 8, 10, 11, 15, 19]) else ([0, 5, 6, 10, 7, 14, 23]))))) else (if k≤38959064129 then (if k≤38959063617 then (if k≤38959063368 then (if k≤38959063364 then ([0, 5, 6, 10, 7, 14, 22]) else ([0, 5, 6, 10, 7, 14, 18])) else (if k≤38959063376 then ([0, 5, 6, 10, 7, 14, 21]) else ([0, 5, 7, 10, 9, 13, 26]))) else (if k≤38959063636 then (if k≤38959063628 then ([0, 5, 7, 10, 9, 13, 22]) else ([0, 5, 7, 10, 9, 13, 23])) else (if k≤38959063640 then ([0, 5, 7, 10, 9, 13, 20]) else ([0, 2, 3, 4, 4, 5, 10])))) else (if k≤38959064656 then (if k≤38959064146 then (if k≤38959064138 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 2, 3, 4, 4, 5, 9])) else (if k≤38959064152 then ([0, 2, 3, 4, 4, 5, 7]) else ([0, 3, 4, 6, 5, 8, 11]))) else (if k≤38959065158 then (if k≤38959065153 then ([0, 5, 8, 10, 11, 12, 24]) else ([0, 5, 8, 10, 11, 12, 23])) else (if k≤38959065170 then ([0, 5, 8, 10, 11, 12, 20]) else ([0, 5, 8, 10, 11, 12, 17])))))

private def rowHeights13Chunk14 (k : ℕ) : List ℤ :=
  if k≤39092233282 then (if k≤38959982660 then (if k≤38959196228 then (if k≤38959066192 then (if k≤38959065680 then ([0, 7, 10, 14, 13, 18, 23]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤38959195208 then ([0, 4, 7, 8, 10, 13, 18]) else ([0, 5, 9, 10, 13, 16, 23]))) else (if k≤38959196240 then (if k≤38959196232 then ([0, 5, 9, 10, 13, 16, 22]) else ([0, 5, 9, 10, 13, 16, 19])) else (if k≤38959981640 then ([0, 5, 8, 10, 11, 14, 18]) else ([0, 3, 5, 6, 7, 8, 11])))) else (if k≤38960113732 then (if k≤38960112712 then (if k≤38960112200 then ([0, 7, 10, 14, 13, 19, 24]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤38960113730 then ([0, 7, 11, 14, 15, 16, 25]) else ([0, 7, 11, 14, 15, 16, 21]))) else (if k≤39092102212 then (if k≤38960113736 then ([0, 7, 11, 14, 15, 16, 18]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤39092232772 then ([0, 4, 7, 8, 9, 14, 21]) else ([0, 4, 7, 8, 9, 11, 18]))))) else (if k≤39209542722 then (if k≤39093281858 then (if k≤39093150788 then (if k≤39092233284 then ([0, 4, 7, 8, 9, 11, 15]) else ([0, 5, 9, 10, 12, 15, 21])) else (if k≤39093281348 then ([0, 7, 11, 14, 12, 17, 23]) else ([0, 3, 5, 6, 6, 7, 11]))) else (if k≤39093281872 then (if k≤39093281860 then ([0, 3, 5, 6, 6, 7, 9]) else ([0, 3, 5, 6, 6, 7, 8])) else (if k≤39209542212 then ([0, 2, 5, 4, 6, 10, 15]) else ([0, 1, 2, 2, 3, 4, 7])))) else (if k≤39209543748 then (if k≤39209542728 then (if k≤39209542724 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤39209542736 then ([0, 1, 2, 2, 3, 4, 5]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤39209673284 then (if k≤39209673282 then ([0, 4, 7, 8, 9, 14, 24]) else ([0, 4, 7, 8, 9, 14, 21])) else (if k≤39209673288 then ([0, 4, 7, 8, 9, 14, 20]) else ([0, 4, 7, 8, 9, 14, 19])))))

private def rowHeights13Chunk15 (k : ℕ) : List ℤ :=
  if k≤39226450242 then (if k≤39226255428 then (if k≤39226254402 then (if k≤39209674818 then (if k≤39209673794 then ([0, 5, 8, 10, 12, 16, 27]) else ([0, 2, 3, 4, 5, 6, 10])) else (if k≤39226253892 then ([0, 1, 4, 2, 4, 7, 10]) else ([0, 1, 3, 2, 4, 5, 9]))) else (if k≤39226254408 then (if k≤39226254404 then ([0, 1, 3, 2, 4, 5, 7]) else ([0, 1, 3, 2, 4, 5, 8])) else (if k≤39226254416 then ([0, 1, 3, 2, 4, 5, 6]) else ([0, 2, 7, 4, 8, 12, 17])))) else (if k≤39226319956 then (if k≤39226319937 then (if k≤39226319172 then ([0, 2, 7, 4, 6, 12, 17]) else ([0, 3, 7, 6, 9, 11, 22])) else (if k≤39226319948 then ([0, 3, 7, 6, 9, 11, 20]) else ([0, 3, 7, 6, 9, 11, 17]))) else (if k≤39226320980 then (if k≤39226319960 then ([0, 3, 7, 6, 9, 11, 18]) else ([0, 2, 5, 4, 6, 8, 13])) else (if k≤39226322000 then ([0, 3, 8, 6, 9, 13, 17]) else ([0, 4, 9, 8, 7, 14, 24]))))) else (if k≤39226451009 then (if k≤39226450497 then (if k≤39226450248 then (if k≤39226450244 then ([0, 4, 9, 8, 7, 14, 19]) else ([0, 4, 9, 8, 7, 14, 20])) else (if k≤39226450256 then ([0, 4, 9, 8, 7, 14, 21]) else ([0, 1, 2, 2, 2, 3, 6]))) else (if k≤39226450516 then (if k≤39226450508 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 1, 2, 2, 2, 3, 5])) else (if k≤39226450520 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 5, 9, 10, 11, 13, 26])))) else (if k≤39226451536 then (if k≤39226451026 then (if k≤39226451018 then ([0, 5, 9, 10, 11, 13, 24]) else ([0, 5, 9, 10, 11, 13, 23])) else (if k≤39226451032 then ([0, 5, 9, 10, 11, 13, 18]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤39226452038 then (if k≤39226452033 then ([0, 4, 7, 8, 9, 10, 20]) else ([0, 4, 7, 8, 9, 10, 19])) else (if k≤39226452050 then ([0, 4, 7, 8, 9, 10, 17]) else ([0, 4, 7, 8, 9, 10, 14])))))

private def rowHeights13Chunk16 (k : ℕ) : List ℤ :=
  if k≤39360537668 then (if k≤39227368536 then (if k≤39226583108 then (if k≤39226453072 then (if k≤39226452560 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 6, 11, 12, 13, 16, 19])) else (if k≤39226582088 then ([0, 5, 11, 10, 14, 17, 24]) else ([0, 4, 9, 8, 11, 14, 19]))) else (if k≤39226583120 then (if k≤39226583112 then ([0, 4, 9, 8, 11, 14, 20]) else ([0, 4, 9, 8, 11, 14, 17])) else (if k≤39227368532 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 2, 4, 4, 5, 6, 9])))) else (if k≤39227499602 then (if k≤39227499092 then (if k≤39227369556 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 3, 5, 6, 5, 7, 11])) else (if k≤39227499096 then ([0, 3, 5, 6, 5, 7, 10]) else ([0, 3, 5, 6, 6, 7, 12]))) else (if k≤39227500626 then (if k≤39227499608 then ([0, 3, 5, 6, 6, 7, 9]) else ([0, 6, 10, 12, 13, 14, 23])) else (if k≤39227500628 then ([0, 6, 10, 12, 13, 14, 19]) else ([0, 4, 9, 8, 12, 15, 21]))))) else (if k≤39494886468 then (if k≤39360668752 then (if k≤39360668738 then (if k≤39360668228 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 6, 11, 12, 13, 15, 24])) else (if k≤39360668740 then ([0, 6, 11, 12, 13, 15, 19]) else ([0, 6, 11, 12, 13, 15, 17]))) else (if k≤39494885956 then (if k≤39494755396 then ([0, 2, 5, 4, 6, 7, 9]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤39494886466 then ([0, 7, 13, 14, 15, 17, 27]) else ([0, 7, 13, 14, 15, 17, 21])))) else (if k≤56003535440 then (if k≤39494887492 then (if k≤39494886472 then ([0, 7, 13, 14, 15, 17, 20]) else ([0, 6, 11, 12, 13, 14, 17])) else (if k≤56003535428 then ([0, 3, 4, 5, 7, 11, 18]) else ([0, 3, 4, 5, 7, 11, 15]))) else (if k≤56003535952 then (if k≤56003535938 then ([0, 3, 4, 5, 7, 10, 17]) else ([0, 3, 4, 5, 7, 10, 13])) else (if k≤56003666498 then ([0, 3, 4, 5, 6, 9, 15]) else ([0, 3, 4, 5, 6, 9, 12])))))

private def rowHeights13Chunk17 (k : ℕ) : List ℤ :=
  if k≤56138802242 then (if k≤56137754690 then (if k≤56137753156 then (if k≤56004584528 then (if k≤56004584016 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 6, 8, 10, 11, 14, 17])) else (if k≤56004715088 then ([0, 6, 8, 10, 9, 12, 15]) else ([0, 2, 3, 3, 4, 6, 9]))) else (if k≤56137753666 then (if k≤56137753160 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 5, 8])) else (if k≤56137753672 then ([0, 2, 3, 3, 4, 5, 7]) else ([0, 2, 3, 3, 4, 5, 8])))) else (if k≤56137885762 then (if k≤56137884226 then (if k≤56137754692 then ([0, 2, 3, 3, 4, 5, 7]) else ([0, 5, 7, 8, 9, 13, 21])) else (if k≤56137884232 then ([0, 5, 7, 8, 9, 13, 18]) else ([0, 5, 7, 8, 9, 10, 15]))) else (if k≤56138801736 then (if k≤56138801732 then ([0, 3, 4, 5, 5, 7, 10]) else ([0, 3, 4, 5, 5, 7, 9])) else (if k≤56138801744 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 5, 7, 8, 9, 11, 17]))))) else (if k≤56138932816 then (if k≤56138803268 then (if k≤56138802256 then (if k≤56138802248 then ([0, 5, 7, 8, 9, 11, 14]) else ([0, 5, 7, 8, 9, 11, 13])) else (if k≤56138803266 then ([0, 7, 10, 11, 13, 15, 23]) else ([0, 7, 10, 11, 13, 15, 20]))) else (if k≤56138932802 then (if k≤56138803280 then ([0, 7, 10, 11, 13, 15, 17]) else ([0, 7, 9, 12, 11, 15, 23])) else (if k≤56138932808 then ([0, 7, 9, 12, 11, 15, 18]) else ([0, 7, 9, 12, 11, 15, 19])))) else (if k≤56406188624 then (if k≤56406188612 then (if k≤56138934338 then ([0, 8, 11, 13, 14, 15, 22]) else ([0, 3, 5, 4, 5, 7, 9])) else (if k≤56406188616 then ([0, 3, 5, 4, 5, 7, 10]) else ([0, 3, 5, 4, 5, 7, 9]))) else (if k≤56406189128 then (if k≤56406189122 then ([0, 7, 11, 10, 13, 15, 23]) else ([0, 7, 11, 10, 13, 15, 20])) else (if k≤56406189136 then ([0, 7, 11, 10, 13, 15, 17]) else ([0, 5, 8, 7, 9, 11, 17])))))

private def rowHeights13Chunk18 (k : ℕ) : List ℤ :=
  if k≤73166760002 then (if k≤73166627906 then (if k≤56406319688 then (if k≤56406190160 then (if k≤56406190148 then ([0, 5, 8, 7, 9, 11, 14]) else ([0, 5, 8, 7, 9, 11, 13])) else (if k≤56406319682 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 5]))) else (if k≤56406321218 then (if k≤56406319696 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 7, 10, 11, 12, 13, 19])) else (if k≤73166627396 then ([0, 4, 3, 6, 8, 12, 21]) else ([0, 4, 3, 6, 8, 13, 22])))) else (if k≤73166758466 then (if k≤73166627912 then (if k≤73166627908 then ([0, 4, 3, 6, 8, 13, 23]) else ([0, 4, 3, 6, 8, 13, 20])) else (if k≤73166628932 then ([0, 4, 3, 6, 8, 10, 17]) else ([0, 3, 2, 4, 6, 9, 15]))) else (if k≤73166758472 then (if k≤73166758468 then ([0, 3, 2, 4, 6, 9, 16]) else ([0, 3, 2, 4, 6, 9, 14])) else (if k≤73166758978 then ([0, 3, 2, 4, 6, 10, 17]) else ([0, 3, 2, 4, 6, 8, 13]))))) else (if k≤73167807044 then (if k≤73167676488 then (if k≤73167676482 then (if k≤73167675972 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤73167676484 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4]))) else (if k≤73167677508 then (if k≤73167676496 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 6, 5, 10, 12, 14, 23])) else (if k≤73167807042 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])))) else (if k≤73167808578 then (if k≤73167807056 then (if k≤73167807048 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤73167807554 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 5, 4, 8, 10, 12, 19]))) else (if k≤73183339586 then (if k≤73183339076 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5])) else (if k≤73183339588 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5])))))

private def rowHeights13Chunk19 (k : ℕ) : List ℤ :=
  if k≤73183538242 then (if k≤73183535432 then (if k≤73183407172 then (if k≤73183404356 then (if k≤73183340612 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 4, 5, 6, 8, 16, 27])) else (if k≤73183405121 then ([0, 4, 5, 6, 8, 11, 22]) else ([0, 4, 5, 6, 8, 13, 21]))) else (if k≤73183535426 then (if k≤73183407184 then ([0, 4, 5, 6, 8, 13, 18]) else ([0, 3, 4, 5, 6, 12, 21])) else (if k≤73183535428 then ([0, 3, 4, 5, 6, 12, 20]) else ([0, 3, 4, 5, 6, 12, 19])))) else (if k≤73183536720 then (if k≤73183536193 then (if k≤73183535681 then ([0, 3, 4, 5, 6, 9, 18]) else ([0, 3, 4, 5, 6, 8, 16])) else (if k≤73183536712 then ([0, 3, 4, 5, 6, 11, 17]) else ([0, 3, 4, 5, 6, 11, 16]))) else (if k≤73183537732 then (if k≤73183537217 then ([0, 3, 4, 5, 6, 7, 14]) else ([0, 3, 4, 5, 6, 10, 16])) else (if k≤73183537744 then ([0, 3, 4, 5, 6, 10, 14]) else ([0, 3, 4, 5, 6, 9, 15]))))) else (if k≤73184388168 then (if k≤73183668296 then (if k≤73183667272 then (if k≤73183538256 then ([0, 3, 4, 5, 6, 9, 12]) else ([0, 5, 6, 7, 10, 14, 21])) else (if k≤73183668292 then ([0, 5, 6, 7, 10, 13, 20]) else ([0, 5, 6, 7, 10, 13, 19]))) else (if k≤73184388162 then (if k≤73184387652 then ([0, 4, 5, 6, 8, 12, 19]) else ([0, 5, 6, 7, 10, 14, 23])) else (if k≤73184388164 then ([0, 5, 6, 7, 10, 14, 22]) else ([0, 5, 6, 7, 10, 14, 21])))) else (if k≤73184453697 then (if k≤73184389188 then (if k≤73184388176 then ([0, 5, 6, 7, 10, 14, 18]) else ([0, 6, 7, 8, 12, 16, 25])) else (if k≤73184452932 then ([0, 4, 7, 10, 8, 16, 25]) else ([0, 5, 7, 9, 10, 13, 26]))) else (if k≤73184453716 then (if k≤73184453708 then ([0, 5, 7, 9, 10, 13, 23]) else ([0, 5, 7, 9, 10, 13, 22])) else (if k≤73184453720 then ([0, 5, 7, 9, 10, 13, 20]) else ([0, 3, 4, 5, 6, 7, 11])))))

private def rowHeights13Chunk20 (k : ℕ) : List ℤ :=
  if k≤73184585798 then (if k≤73184584276 then (if k≤73184584008 then (if k≤73184584002 then (if k≤73184455760 then ([0, 7, 10, 13, 14, 19, 24]) else ([0, 1, 2, 3, 2, 4, 7])) else (if k≤73184584004 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 1, 2, 3, 2, 4, 5]))) else (if k≤73184584257 then (if k≤73184584016 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 3, 5, 7, 6, 9, 18])) else (if k≤73184584268 then ([0, 3, 5, 7, 6, 9, 15]) else ([0, 3, 5, 7, 6, 9, 16])))) else (if k≤73184584786 then (if k≤73184584769 then (if k≤73184584280 then ([0, 3, 5, 7, 6, 9, 14]) else ([0, 2, 3, 4, 4, 5, 10])) else (if k≤73184584778 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 2, 3, 4, 4, 5, 9]))) else (if k≤73184585296 then (if k≤73184584792 then ([0, 2, 3, 4, 4, 5, 7]) else ([0, 4, 7, 10, 8, 13, 18])) else (if k≤73184585793 then ([0, 5, 7, 9, 10, 11, 22]) else ([0, 5, 7, 9, 10, 11, 21]))))) else (if k≤73184716880 then (if k≤73184586832 then (if k≤73184585812 then (if k≤73184585810 then ([0, 5, 7, 9, 10, 11, 18]) else ([0, 5, 7, 9, 10, 11, 16])) else (if k≤73184586320 then ([0, 5, 8, 11, 10, 14, 18]) else ([0, 2, 3, 4, 4, 5, 6]))) else (if k≤73184716868 then (if k≤73184715848 then ([0, 3, 4, 5, 6, 8, 11]) else ([0, 7, 9, 11, 14, 17, 25])) else (if k≤73184716872 then ([0, 7, 9, 11, 14, 17, 23]) else ([0, 7, 9, 11, 14, 17, 20])))) else (if k≤73185633352 then (if k≤73185503300 then (if k≤73185502280 then ([0, 7, 10, 13, 14, 18, 23]) else ([0, 8, 11, 14, 16, 18, 25])) else (if k≤73185632840 then ([0, 5, 8, 11, 10, 15, 19]) else ([0, 2, 3, 4, 4, 5, 6]))) else (if k≤73185634372 then (if k≤73185634370 then ([0, 7, 10, 13, 14, 15, 23]) else ([0, 7, 10, 13, 14, 15, 20])) else (if k≤73185634376 then ([0, 7, 10, 13, 14, 15, 17]) else ([0, 1, 1, 2, 2, 3, 4])))))

private def rowHeights13Chunk21 (k : ℕ) : List ℤ :=
  if k≤73318673480 then (if k≤73317755464 then (if k≤73317624900 then (if k≤73302024776 then (if k≤73301895236 then ([0, 3, 3, 5, 6, 7, 11]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤73302026306 then ([0, 3, 3, 5, 6, 7, 11]) else ([0, 2, 3, 3, 4, 6, 9]))) else (if k≤73317754440 then (if k≤73317624904 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 4, 6, 7, 8, 14, 21])) else (if k≤73317755460 then ([0, 4, 6, 7, 8, 13, 20]) else ([0, 4, 6, 7, 8, 13, 19])))) else (if k≤73318606916 then (if k≤73317755976 then (if k≤73317755970 then ([0, 4, 6, 7, 8, 11, 18]) else ([0, 4, 6, 7, 8, 11, 15])) else (if k≤73318605896 then ([0, 4, 6, 5, 8, 10, 15]) else ([0, 6, 9, 8, 12, 16, 23]))) else (if k≤73318672460 then (if k≤73318671436 then ([0, 4, 6, 7, 8, 10, 17]) else ([0, 6, 9, 10, 12, 14, 23])) else (if k≤73318673476 then ([0, 6, 9, 11, 12, 16, 23]) else ([0, 6, 9, 11, 12, 16, 21]))))) else (if k≤73318803530 then (if k≤73318802506 then (if k≤73318801736 then (if k≤73318673488 then ([0, 6, 9, 11, 12, 16, 20]) else ([0, 4, 6, 11, 8, 16, 21])) else (if k≤73318801996 then ([0, 4, 6, 9, 8, 12, 21]) else ([0, 2, 3, 4, 4, 5, 9]))) else (if k≤73318803521 then (if k≤73318803016 then ([0, 2, 3, 5, 4, 7, 9]) else ([0, 6, 9, 11, 12, 13, 26])) else (if k≤73318803526 then ([0, 6, 9, 11, 12, 13, 24]) else ([0, 6, 9, 11, 12, 13, 22])))) else (if k≤73318804048 then (if k≤73318804036 then (if k≤73318803532 then ([0, 6, 9, 11, 12, 13, 19]) else ([0, 6, 9, 13, 12, 17, 25])) else (if k≤73318804040 then ([0, 6, 9, 13, 12, 17, 21]) else ([0, 6, 9, 13, 12, 17, 22]))) else (if k≤73318804552 then (if k≤73318804546 then ([0, 2, 3, 4, 4, 5, 8]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤73318804560 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 8, 12, 13, 16, 19, 25])))))

private def rowHeights13Chunk22 (k : ℕ) : List ℤ :=
  if k≤73586060360 then (if k≤73569282116 then (if k≤73453020228 then (if k≤73453019716 then (if k≤73452889156 then ([0, 7, 11, 12, 14, 17, 23]) else ([0, 5, 9, 12, 10, 15, 21])) else (if k≤73453020226 then ([0, 3, 5, 6, 6, 7, 11]) else ([0, 3, 5, 6, 6, 7, 9]))) else (if k≤73453021252 then (if k≤73453020232 then ([0, 3, 5, 6, 6, 7, 8]) else ([0, 8, 13, 15, 16, 17, 21])) else (if k≤73569281096 then ([0, 6, 8, 9, 12, 16, 23]) else ([0, 4, 5, 6, 8, 10, 15])))) else (if k≤73585993796 then (if k≤73569413186 then (if k≤73569411656 then ([0, 4, 6, 7, 8, 12, 17]) else ([0, 5, 6, 8, 10, 12, 19])) else (if k≤73585992776 then ([0, 3, 5, 3, 6, 7, 11]) else ([0, 1, 2, 1, 2, 3, 4]))) else (if k≤73586059340 then (if k≤73586058316 then ([0, 6, 10, 9, 12, 14, 23]) else ([0, 4, 7, 6, 8, 10, 17])) else (if k≤73586060356 then ([0, 6, 11, 9, 12, 16, 21]) else ([0, 6, 11, 9, 12, 16, 23]))))) else (if k≤73586190410 then (if k≤73586189386 then (if k≤73586188616 then (if k≤73586060368 then ([0, 6, 11, 9, 12, 16, 20]) else ([0, 4, 10, 9, 8, 16, 23])) else (if k≤73586188876 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 6, 10, 11, 12, 14, 25]))) else (if k≤73586190401 then (if k≤73586189896 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 5, 8, 9, 10, 11, 22])) else (if k≤73586190406 then ([0, 5, 8, 9, 10, 11, 20]) else ([0, 5, 8, 9, 10, 11, 19])))) else (if k≤73586190928 then (if k≤73586190916 then (if k≤73586190412 then ([0, 5, 8, 9, 10, 11, 16]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤73586190920 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤73586191432 then (if k≤73586191426 then ([0, 7, 12, 13, 14, 17, 27]) else ([0, 7, 12, 13, 14, 17, 21])) else (if k≤73586191440 then ([0, 7, 12, 13, 14, 17, 20]) else ([0, 7, 12, 11, 14, 17, 23])))))

private def rowHeights13Chunk23 (k : ℕ) : List ℤ :=
  if k≤73720406596 then (if k≤73587237976 then (if k≤73587107924 then (if k≤73587106904 then (if k≤73587106892 then ([0, 3, 5, 5, 6, 7, 11]) else ([0, 3, 5, 5, 6, 7, 10])) else (if k≤73587107916 then ([0, 3, 5, 5, 6, 7, 11]) else ([0, 3, 5, 5, 6, 7, 10]))) else (if k≤73587237464 then (if k≤73587237452 then ([0, 2, 4, 5, 4, 6, 9]) else ([0, 2, 4, 5, 4, 6, 9])) else (if k≤73587237962 then ([0, 3, 5, 6, 6, 7, 12]) else ([0, 3, 5, 6, 6, 7, 9])))) else (if k≤73587238994 then (if k≤73587238986 then (if k≤73587238982 then ([0, 7, 11, 13, 14, 15, 27]) else ([0, 7, 11, 13, 14, 15, 25])) else (if k≤73587238988 then ([0, 7, 11, 13, 14, 15, 21]) else ([0, 7, 11, 13, 14, 15, 24]))) else (if k≤73587239000 then (if k≤73587238996 then ([0, 7, 11, 13, 14, 15, 20]) else ([0, 7, 11, 13, 14, 15, 18])) else (if k≤73720276036 then ([0, 8, 13, 12, 16, 19, 25]) else ([0, 1, 2, 2, 2, 3, 4]))))) else (if k≤90363274312 then (if k≤73720408132 then (if k≤73720407108 then (if k≤73720407106 then ([0, 7, 12, 13, 14, 16, 25]) else ([0, 7, 12, 13, 14, 16, 20])) else (if k≤73720407112 then ([0, 7, 12, 13, 14, 16, 19]) else ([0, 6, 10, 11, 12, 13, 16]))) else (if k≤90363273800 then (if k≤90363273796 then ([0, 5, 6, 7, 9, 13, 20]) else ([0, 5, 6, 7, 9, 13, 19])) else (if k≤90363274306 then ([0, 5, 6, 7, 9, 12, 19]) else ([0, 5, 6, 7, 9, 12, 17])))) else (if k≤90363404872 then (if k≤90363275332 then (if k≤90363275330 then ([0, 5, 6, 7, 9, 11, 17]) else ([0, 5, 6, 7, 9, 11, 16])) else (if k≤90363404866 then ([0, 4, 5, 6, 7, 10, 16]) else ([0, 4, 5, 6, 7, 10, 14]))) else (if k≤90364322372 then (if k≤90363406402 then ([0, 4, 5, 6, 7, 8, 12]) else ([0, 3, 4, 5, 5, 7, 10])) else (if k≤90364322376 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 3, 4, 5, 5, 7, 9])))))

private def rowHeights13Chunk24 (k : ℕ) : List ℤ :=
  if k≤90498671176 then (if k≤90364453448 then (if k≤90364323906 then (if k≤90364322888 then (if k≤90364322882 then ([0, 7, 9, 11, 12, 15, 23]) else ([0, 7, 9, 11, 12, 15, 19])) else (if k≤90364322896 then ([0, 7, 9, 11, 12, 15, 18]) else ([0, 4, 5, 6, 7, 8, 12]))) else (if k≤90364323920 then (if k≤90364323908 then ([0, 4, 5, 6, 7, 8, 11]) else ([0, 4, 5, 6, 7, 8, 9])) else (if k≤90364453442 then ([0, 5, 7, 9, 8, 11, 17]) else ([0, 5, 7, 9, 8, 11, 13])))) else (if k≤90498540616 then (if k≤90364454978 then (if k≤90364453456 then ([0, 5, 7, 9, 8, 11, 14]) else ([0, 7, 9, 11, 12, 13, 19])) else (if k≤90498540104 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 6, 8, 9, 10, 12, 15]))) else (if k≤90498541636 then (if k≤90498541634 then ([0, 9, 12, 13, 15, 17, 25]) else ([0, 9, 12, 13, 15, 17, 22])) else (if k≤90498541640 then ([0, 9, 12, 13, 15, 17, 21]) else ([0, 6, 8, 11, 10, 14, 17]))))) else (if k≤90766059586 then (if k≤90765928514 then (if k≤90765926984 then (if k≤90498672706 then ([0, 9, 12, 14, 15, 16, 23]) else ([0, 4, 6, 5, 6, 8, 11])) else (if k≤90765927496 then ([0, 10, 14, 13, 16, 18, 23]) else ([0, 7, 10, 9, 11, 13, 19]))) else (if k≤90765928520 then (if k≤90765928516 then ([0, 7, 10, 9, 11, 13, 16]) else ([0, 7, 10, 9, 11, 13, 17])) else (if k≤90766058056 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 8, 11, 12, 13, 14, 20])))) else (if k≤107543274050 then (if k≤107543143490 then (if k≤107543142980 then ([0, 6, 7, 8, 10, 14, 21]) else ([0, 6, 7, 8, 10, 13, 20])) else (if k≤107543143492 then ([0, 6, 7, 8, 10, 13, 19]) else ([0, 5, 6, 7, 8, 11, 17]))) else (if k≤107543274562 then (if k≤107543274052 then ([0, 5, 6, 7, 8, 11, 16]) else ([0, 5, 6, 7, 8, 10, 15])) else (if k≤107544191556 then ([0, 4, 5, 6, 6, 8, 11]) else ([0, 9, 11, 13, 14, 17, 25])))))

private def rowHeights13Chunk25 (k : ℕ) : List ℤ :=
  if k≤107678541890 then (if k≤107678409794 then (if k≤107544322628 then (if k≤107544192080 then (if k≤107544192068 then ([0, 9, 11, 13, 14, 17, 23]) else ([0, 9, 11, 13, 14, 17, 20])) else (if k≤107544322626 then ([0, 7, 9, 11, 10, 13, 19]) else ([0, 7, 9, 11, 10, 13, 17]))) else (if k≤107544323138 then (if k≤107544322640 then ([0, 7, 9, 11, 10, 13, 16]) else ([0, 4, 5, 6, 6, 7, 10])) else (if k≤107678409284 then ([0, 4, 5, 6, 6, 8, 11]) else ([0, 7, 9, 10, 11, 13, 19])))) else (if k≤107678540354 then (if k≤107678409800 then (if k≤107678409796 then ([0, 7, 9, 10, 11, 13, 17]) else ([0, 7, 9, 10, 11, 13, 16])) else (if k≤107678410820 then ([0, 10, 13, 14, 16, 18, 23]) else ([0, 9, 11, 14, 13, 17, 25]))) else (if k≤107678540360 then (if k≤107678540356 then ([0, 9, 11, 14, 13, 17, 23]) else ([0, 9, 11, 14, 13, 17, 20])) else (if k≤107678540866 then ([0, 4, 5, 6, 6, 7, 10]) else ([0, 11, 14, 16, 17, 18, 25]))))) else (if k≤107945927240 then (if k≤107945796680 then (if k≤107945796674 then (if k≤107945796164 then ([0, 3, 5, 4, 5, 7, 9]) else ([0, 9, 13, 12, 15, 17, 25])) else (if k≤107945796676 then ([0, 9, 13, 12, 15, 17, 21]) else ([0, 9, 13, 12, 15, 17, 22]))) else (if k≤107945927234 then (if k≤107945797700 then ([0, 6, 9, 8, 10, 12, 15]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤107945927236 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 2, 3, 3, 3, 4, 5])))) else (if k≤141886104642 then (if k≤107945928770 then (if k≤107945927746 then ([0, 11, 15, 16, 17, 19, 27]) else ([0, 9, 12, 13, 14, 15, 21])) else (if k≤141886104132 then ([0, 8, 5, 10, 12, 16, 27]) else ([0, 7, 4, 8, 9, 14, 21]))) else (if k≤141886104648 then (if k≤141886104644 then ([0, 7, 4, 8, 9, 14, 24]) else ([0, 7, 4, 8, 9, 14, 20])) else (if k≤141886104656 then ([0, 7, 4, 8, 9, 14, 19]) else ([0, 3, 2, 4, 5, 6, 10])))))

private def rowHeights13Chunk26 (k : ℕ) : List ℤ :=
  if k≤141902881876 then (if k≤141902816322 then (if k≤141886235216 then (if k≤141886235204 then (if k≤141886235202 then ([0, 2, 1, 2, 3, 4, 6]) else ([0, 2, 1, 2, 3, 4, 7])) else (if k≤141886235208 then ([0, 2, 1, 2, 3, 4, 6]) else ([0, 2, 1, 2, 3, 4, 5]))) else (if k≤141886236738 then (if k≤141886235714 then ([0, 5, 2, 4, 6, 10, 15]) else ([0, 2, 1, 2, 3, 4, 6])) else (if k≤141902815812 then ([0, 8, 7, 6, 12, 16, 25]) else ([0, 7, 6, 5, 10, 14, 21])))) else (if k≤141902817348 then (if k≤141902816328 then (if k≤141902816324 then ([0, 7, 6, 5, 10, 14, 22]) else ([0, 7, 6, 5, 10, 14, 23])) else (if k≤141902816336 then ([0, 7, 6, 5, 10, 14, 18]) else ([0, 6, 5, 4, 8, 12, 19]))) else (if k≤141902881857 then (if k≤141902881092 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 7, 8, 9, 11, 14, 28])) else (if k≤141902881868 then ([0, 7, 8, 9, 11, 14, 25]) else ([0, 7, 8, 9, 11, 14, 23]))))) else (if k≤141903012417 then (if k≤141903012162 then (if k≤141902882900 then (if k≤141902881880 then ([0, 7, 8, 9, 11, 14, 22]) else ([0, 6, 7, 8, 10, 12, 19])) else (if k≤141902883920 then ([0, 9, 10, 11, 13, 18, 23]) else ([0, 1, 1, 1, 1, 2, 3]))) else (if k≤141903012168 then (if k≤141903012164 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤141903012176 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 6, 7, 8, 9, 12, 24])))) else (if k≤141903012929 then (if k≤141903012436 then (if k≤141903012428 then ([0, 6, 7, 8, 9, 12, 21]) else ([0, 6, 7, 8, 9, 12, 20])) else (if k≤141903012440 then ([0, 6, 7, 8, 9, 12, 19]) else ([0, 5, 6, 7, 8, 10, 20]))) else (if k≤141903012946 then (if k≤141903012938 then ([0, 5, 6, 7, 8, 10, 18]) else ([0, 5, 6, 7, 8, 10, 17])) else (if k≤141903012952 then ([0, 5, 6, 7, 8, 10, 15]) else ([0, 8, 9, 10, 11, 16, 21])))))

private def rowHeights13Chunk27 (k : ℕ) : List ℤ :=
  if k≤141904061522 then (if k≤141903145028 then (if k≤141903013972 then (if k≤141903013958 then (if k≤141903013953 then ([0, 4, 5, 6, 7, 8, 16]) else ([0, 4, 5, 6, 7, 8, 15])) else (if k≤141903013970 then ([0, 4, 5, 6, 7, 8, 13]) else ([0, 4, 5, 6, 7, 8, 12]))) else (if k≤141903014992 then (if k≤141903014480 then ([0, 7, 8, 9, 10, 14, 18]) else ([0, 6, 7, 8, 9, 12, 15])) else (if k≤141903144008 then ([0, 9, 10, 11, 14, 18, 25]) else ([0, 8, 9, 10, 13, 16, 23])))) else (if k≤141903930456 then (if k≤141903145040 then (if k≤141903145032 then ([0, 8, 9, 10, 13, 16, 22]) else ([0, 8, 9, 10, 13, 16, 19])) else (if k≤141903930452 then ([0, 8, 10, 12, 13, 16, 25]) else ([0, 8, 10, 12, 13, 16, 23]))) else (if k≤141904061012 then (if k≤141903931476 then ([0, 4, 5, 6, 7, 8, 12]) else ([0, 6, 8, 10, 9, 12, 19])) else (if k≤141904061016 then ([0, 6, 8, 10, 9, 12, 17]) else ([0, 3, 4, 5, 5, 6, 10]))))) else (if k≤142037034056 then (if k≤142020322376 then (if k≤141904062546 then (if k≤141904061528 then ([0, 3, 4, 5, 5, 6, 8]) else ([0, 6, 8, 10, 11, 12, 19])) else (if k≤141904062548 then ([0, 6, 8, 10, 11, 12, 17]) else ([0, 6, 4, 7, 8, 12, 17]))) else (if k≤142020452936 then (if k≤142020323396 then ([0, 6, 5, 8, 10, 12, 19]) else ([0, 8, 6, 9, 12, 16, 23])) else (if k≤142020454466 then ([0, 5, 4, 6, 8, 10, 15]) else ([0, 6, 8, 5, 10, 12, 19])))) else (if k≤142037101636 then (if k≤142037099596 then (if k≤142037035076 then ([0, 6, 7, 4, 8, 12, 17]) else ([0, 3, 4, 4, 5, 6, 10])) else (if k≤142037100620 then ([0, 3, 4, 4, 5, 6, 10]) else ([0, 4, 5, 5, 6, 8, 11]))) else (if k≤142037101648 then (if k≤142037101640 then ([0, 4, 5, 5, 6, 8, 11]) else ([0, 4, 5, 5, 6, 8, 10])) else (if k≤142037229896 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 8, 10, 11, 12, 16, 27])))))

private def rowHeights13Chunk28 (k : ℕ) : List ℤ :=
  if k≤142038149196 then (if k≤142037232200 then (if k≤142037231686 then (if k≤142037231176 then (if k≤142037230666 then ([0, 6, 8, 9, 10, 12, 21]) else ([0, 10, 12, 13, 14, 20, 27])) else (if k≤142037231681 then ([0, 5, 7, 8, 9, 10, 20]) else ([0, 5, 7, 8, 9, 10, 18]))) else (if k≤142037231692 then (if k≤142037231690 then ([0, 5, 7, 8, 9, 10, 17]) else ([0, 5, 7, 8, 9, 10, 15])) else (if k≤142037232196 then ([0, 9, 11, 12, 13, 18, 25]) else ([0, 9, 11, 12, 13, 18, 24])))) else (if k≤142037232720 then (if k≤142037232706 then (if k≤142037232208 then ([0, 9, 11, 12, 13, 18, 23]) else ([0, 7, 9, 10, 11, 14, 21])) else (if k≤142037232712 then ([0, 7, 9, 10, 11, 14, 18]) else ([0, 7, 9, 10, 11, 14, 17]))) else (if k≤142038148172 then (if k≤142037362760 then ([0, 3, 4, 4, 5, 6, 8]) else ([0, 6, 8, 9, 10, 12, 19])) else (if k≤142038148184 then ([0, 6, 8, 9, 10, 12, 17]) else ([0, 8, 11, 12, 14, 16, 25]))))) else (if k≤142038280268 then (if k≤142038279242 then (if k≤142038278732 then (if k≤142038149204 then ([0, 8, 11, 12, 14, 16, 23]) else ([0, 8, 10, 13, 12, 16, 25])) else (if k≤142038278744 then ([0, 8, 10, 13, 12, 16, 23]) else ([0, 3, 4, 5, 5, 6, 10]))) else (if k≤142038280262 then (if k≤142038279256 then ([0, 3, 4, 5, 5, 6, 8]) else ([0, 7, 10, 12, 13, 14, 25])) else (if k≤142038280266 then ([0, 7, 10, 12, 13, 14, 23]) else ([0, 7, 10, 12, 13, 14, 20])))) else (if k≤142171317316 then (if k≤142038280276 then (if k≤142038280274 then ([0, 7, 10, 12, 13, 14, 22]) else ([0, 7, 10, 12, 13, 14, 19])) else (if k≤142038280280 then ([0, 7, 10, 12, 13, 14, 17]) else ([0, 3, 4, 4, 5, 6, 8]))) else (if k≤142171448386 then (if k≤142171447876 then ([0, 10, 13, 14, 15, 20, 27]) else ([0, 7, 10, 11, 12, 14, 21])) else (if k≤142171448388 then ([0, 7, 10, 11, 12, 14, 18]) else ([0, 7, 10, 11, 12, 14, 17])))))

private def rowHeights13Chunk29 (k : ℕ) : List ℤ :=
  if k≤159082750532 then (if k≤142305666122 then (if k≤142305536076 then (if k≤142305535052 then (if k≤142171449412 then ([0, 6, 9, 10, 11, 12, 15]) else ([0, 8, 12, 11, 14, 16, 25])) else (if k≤142305535064 then ([0, 8, 12, 11, 14, 16, 23]) else ([0, 6, 9, 8, 10, 12, 19]))) else (if k≤142305665612 then (if k≤142305536084 then ([0, 6, 9, 8, 10, 12, 17]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤142305665624 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 8, 12, 13, 14, 16, 27])))) else (if k≤142305667148 then (if k≤142305667142 then (if k≤142305666136 then ([0, 8, 12, 13, 14, 16, 21]) else ([0, 6, 9, 10, 11, 12, 21])) else (if k≤142305667146 then ([0, 6, 9, 10, 11, 12, 20]) else ([0, 6, 9, 10, 11, 12, 17]))) else (if k≤142305667156 then (if k≤142305667154 then ([0, 6, 9, 10, 11, 12, 19]) else ([0, 6, 9, 10, 11, 12, 16])) else (if k≤142305667160 then ([0, 6, 9, 10, 11, 12, 15]) else ([0, 9, 10, 11, 13, 17, 24]))))) else (if k≤159082752080 then (if k≤159082751048 then (if k≤159082750544 then (if k≤159082750536 then ([0, 9, 10, 11, 13, 17, 23]) else ([0, 9, 10, 11, 13, 17, 21])) else (if k≤159082751042 then ([0, 8, 9, 10, 12, 15, 22]) else ([0, 8, 9, 10, 12, 15, 20]))) else (if k≤159082752066 then (if k≤159082751056 then ([0, 8, 9, 10, 12, 15, 18]) else ([0, 7, 8, 9, 11, 13, 19])) else (if k≤159082752068 then ([0, 7, 8, 9, 11, 13, 18]) else ([0, 7, 8, 9, 11, 13, 15])))) else (if k≤159082883138 then (if k≤159082881608 then (if k≤159082881602 then ([0, 7, 8, 9, 10, 13, 19]) else ([0, 7, 8, 9, 10, 13, 17])) else (if k≤159082881616 then ([0, 7, 8, 9, 10, 13, 16]) else ([0, 5, 6, 7, 8, 9, 13]))) else (if k≤159216968776 then (if k≤159216968264 then ([0, 5, 6, 6, 7, 9, 12]) else ([0, 4, 5, 5, 6, 7, 9])) else (if k≤159216969794 then ([0, 4, 5, 5, 6, 7, 10]) else ([0, 4, 5, 5, 6, 7, 9])))))

private def rowHeights13Chunk30 (k : ℕ) : List ℤ :=
  if k≤176396837960 then (if k≤176262620240 then (if k≤159217100866 then (if k≤159216969800 then ([0, 4, 5, 5, 6, 7, 9]) else (if k≤159217099336 then ([0, 10, 12, 13, 14, 18, 23]) else ([0, 7, 9, 10, 11, 12, 17]))) else (if k≤176262620226 then (if k≤176262619716 then ([0, 10, 11, 12, 14, 18, 25]) else ([0, 9, 10, 11, 13, 16, 23])) else (if k≤176262620228 then ([0, 9, 10, 11, 13, 16, 22]) else ([0, 9, 10, 11, 13, 16, 19])))) else (if k≤176262751298 then (if k≤176262750788 then (if k≤176262750786 then ([0, 8, 9, 10, 11, 14, 20]) else ([0, 8, 9, 10, 11, 14, 19])) else (if k≤176262750800 then ([0, 8, 9, 10, 11, 14, 17]) else ([0, 7, 8, 9, 10, 12, 17]))) else (if k≤176396837954 then (if k≤176396837444 then ([0, 5, 6, 6, 7, 9, 12]) else ([0, 4, 5, 5, 6, 7, 10])) else (if k≤176396837956 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 4, 5, 5, 6, 7, 9]))))) else (if k≤210622358594 then (if k≤176396968520 then (if k≤176396968514 then (if k≤176396838980 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 11, 13, 14, 15, 19, 27])) else (if k≤176396968516 then ([0, 11, 13, 14, 15, 19, 25]) else ([0, 11, 13, 14, 15, 19, 24]))) else (if k≤176396970050 then (if k≤176396969026 then ([0, 9, 11, 12, 13, 15, 21]) else ([0, 8, 10, 11, 12, 13, 18])) else (if k≤210622358084 then ([0, 12, 13, 14, 16, 20, 27]) else ([0, 11, 12, 13, 15, 18, 25])))) else (if k≤210622489154 then (if k≤210622358600 then (if k≤210622358596 then ([0, 11, 12, 13, 15, 18, 24]) else ([0, 11, 12, 13, 15, 18, 23])) else (if k≤210622359620 then ([0, 10, 11, 12, 14, 16, 21]) else ([0, 9, 10, 11, 12, 15, 21]))) else (if k≤210622489160 then (if k≤210622489156 then ([0, 9, 10, 11, 12, 15, 20]) else ([0, 9, 10, 11, 12, 15, 19])) else (if k≤210622489666 then ([0, 8, 9, 10, 11, 13, 18]) else ([0, 7, 8, 9, 10, 11, 15])))))

def rowHeights13 (k : ℕ) : List ℤ :=
  if k≤39209673296 then (if k≤21778147912 then (if k≤352916006 then (if k≤152113701 then (rowHeights13Chunk0 k) else (if k≤219288611 then (rowHeights13Chunk1 k) else (rowHeights13Chunk2 k))) else (if k≤21643732034 then (if k≤420614438 then (rowHeights13Chunk3 k) else (rowHeights13Chunk4 k)) else (if k≤21645895752 then (rowHeights13Chunk5 k) else (rowHeights13Chunk6 k)))) else (if k≤38823929936 then (if k≤22046451777 then (if k≤21912364104 then (rowHeights13Chunk7 k) else (rowHeights13Chunk8 k)) else (if k≤22314886216 then (rowHeights13Chunk9 k) else (rowHeights13Chunk10 k))) else (if k≤38958146632 then (if k≤38942155842 then (rowHeights13Chunk11 k) else (rowHeights13Chunk12 k)) else (if k≤38959065172 then (rowHeights13Chunk13 k) else (rowHeights13Chunk14 k))))) else (if k≤73586321480 then (if k≤73183339592 then (if k≤56003666512 then (if k≤39226452052 then (rowHeights13Chunk15 k) else (rowHeights13Chunk16 k)) else (if k≤56406190146 then (rowHeights13Chunk17 k) else (rowHeights13Chunk18 k))) else (if k≤73301894216 then (if k≤73184454740 then (rowHeights13Chunk19 k) else (rowHeights13Chunk20 k)) else (if k≤73318934600 then (rowHeights13Chunk21 k) else (rowHeights13Chunk22 k)))) else (if k≤141903013456 then (if k≤107544192066 then (if k≤90364322384 then (rowHeights13Chunk23 k) else (rowHeights13Chunk24 k)) else (if k≤141886105668 then (rowHeights13Chunk25 k) else (rowHeights13Chunk26 k))) else (if k≤142171448392 then (if k≤142037230156 then (rowHeights13Chunk27 k) else (rowHeights13Chunk28 k)) else (if k≤159216969796 then (rowHeights13Chunk29 k) else (rowHeights13Chunk30 k)))))
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_2 : rowTest rowHeights13 13 2=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_3 : rowTest rowHeights13 13 3=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_4 : rowTest rowHeights13 13 4=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_13_5 : rowTest rowHeights13 13 5=true := by decide +kernel
end TriLower
end

section
namespace TriLower

private def rowHeights14Chunk0 (k : ℕ) : List ℤ :=
  if k≤151590696 then (if k≤85530156 then (if k≤85528870 then (if k≤85135660 then (if k≤84612392 then ([0, 1, 2, 5, 13, 21]) else ([0, 2, 4, 5, 10, 21])) else (if k≤85136425 then ([0, 2, 4, 7, 10, 23]) else ([0, 1, 2, 2, 4, 9]))) else (if k≤85529635 then (if k≤85529125 then ([0, 3, 6, 7, 11, 27]) else ([0, 3, 6, 8, 10, 27])) else (if k≤85530154 then ([0, 4, 8, 9, 15, 32]) else ([0, 4, 8, 9, 15, 28])))) else (if k≤85595436 then (if k≤85594924 then (if k≤85594405 then ([0, 3, 6, 5, 10, 24]) else ([0, 2, 4, 3, 7, 14])) else (if k≤85595434 then ([0, 4, 8, 7, 13, 28]) else ([0, 4, 8, 7, 13, 24]))) else (if k≤85660710 then (if k≤85595689 then ([0, 1, 2, 2, 3, 7]) else ([0, 1, 2, 3, 4, 9])) else (if k≤85660716 then ([0, 1, 2, 3, 4, 7]) else ([0, 1, 1, 2, 6, 10]))))) else (if k≤152639014 then (if k≤152114729 then (if k≤152113964 then (if k≤151721252 then ([0, 1, 1, 2, 5, 9]) else ([0, 2, 5, 4, 10, 21])) else (if k≤152114474 then ([0, 1, 2, 2, 4, 9]) else ([0, 3, 5, 6, 10, 24]))) else (if k≤152245285 then (if k≤152180009 then ([0, 3, 7, 6, 11, 27]) else ([0, 4, 5, 8, 11, 28])) else (if k≤152245804 then ([0, 2, 3, 4, 7, 14]) else ([0, 4, 7, 8, 13, 28])))) else (if k≤152704549 then (if k≤152704294 then (if k≤152639020 then ([0, 4, 7, 8, 13, 24]) else ([0, 4, 9, 8, 15, 32])) else (if k≤152704300 then ([0, 4, 9, 8, 15, 28]) else ([0, 1, 2, 2, 3, 7]))) else (if k≤218764065 then (if k≤218698530 then ([0, 1, 1, 2, 5, 9]) else ([0, 3, 4, 5, 12, 24])) else (if k≤218765096 then ([0, 3, 4, 5, 13, 21]) else ([0, 1, 1, 2, 4, 7])))))

private def rowHeights14Chunk1 (k : ℕ) : List ℤ :=
  if k≤219747874 then (if k≤219288874 then (if k≤219223594 then (if k≤218830376 then (if k≤218830372 then ([0, 1, 1, 2, 4, 7]) else ([0, 1, 1, 2, 4, 6])) else (if k≤219222563 then ([0, 4, 5, 7, 10, 26]) else ([0, 3, 4, 5, 8, 16]))) else (if k≤219288362 then (if k≤219287843 then ([0, 4, 7, 5, 10, 26]) else ([0, 5, 9, 6, 13, 28])) else (if k≤219288364 then ([0, 5, 9, 6, 13, 24]) else ([0, 3, 5, 4, 7, 14])))) else (if k≤219354150 then (if k≤219353638 then (if k≤219289129 then ([0, 2, 3, 3, 4, 9]) else ([0, 5, 6, 9, 13, 28])) else (if k≤219353644 then ([0, 5, 6, 9, 13, 24]) else ([0, 6, 7, 11, 15, 32]))) else (if k≤219354664 then (if k≤219354154 then ([0, 6, 7, 11, 15, 28]) else ([0, 7, 9, 12, 20, 28])) else (if k≤219746854 then ([0, 3, 4, 5, 7, 14]) else ([0, 8, 11, 13, 20, 32]))))) else (if k≤219813418 then (if k≤219812899 then (if k≤219812389 then (if k≤219812134 then ([0, 3, 5, 4, 8, 16]) else ([0, 2, 3, 3, 4, 9])) else (if k≤219812644 then ([0, 7, 12, 9, 20, 28]) else ([0, 7, 10, 11, 12, 29]))) else (if k≤219813409 then (if k≤219813154 then ([0, 8, 13, 11, 20, 32]) else ([0, 2, 3, 3, 4, 8])) else (if k≤219813414 then ([0, 2, 3, 3, 4, 7]) else ([0, 2, 3, 3, 4, 7])))) else (if k≤285808169 then (if k≤285807404 then (if k≤219813420 then ([0, 2, 3, 3, 4, 6]) else ([0, 2, 1, 2, 4, 9])) else (if k≤285807914 then ([0, 5, 2, 4, 10, 21]) else ([0, 5, 3, 6, 10, 24]))) else (if k≤285938725 then (if k≤285873449 then ([0, 1, 1, 1, 2, 5]) else ([0, 5, 4, 7, 10, 26])) else (if k≤285939244 then ([0, 4, 3, 5, 8, 16]) else ([0, 1, 1, 1, 2, 5])))))

private def rowHeights14Chunk2 (k : ℕ) : List ℤ :=
  if k≤352982569 then (if k≤286921773 then (if k≤286463022 then (if k≤286331947 then (if k≤286331437 then ([0, 2, 2, 3, 4, 11]) else ([0, 2, 2, 3, 4, 11])) else (if k≤286396717 then ([0, 2, 3, 2, 4, 11]) else ([0, 2, 2, 3, 4, 9]))) else (if k≤286856748 then (if k≤286856238 then ([0, 5, 6, 8, 10, 21]) else ([0, 8, 9, 11, 16, 28])) else (if k≤286921767 then ([0, 5, 8, 9, 10, 27]) else ([0, 5, 8, 9, 10, 23])))) else (if k≤352981283 then (if k≤352916003 then (if k≤286922028 then ([0, 8, 11, 9, 16, 28]) else ([0, 5, 4, 8, 11, 28])) else (if k≤352917034 then ([0, 3, 2, 4, 7, 14]) else ([0, 1, 1, 1, 2, 5]))) else (if k≤352981804 then (if k≤352981802 then ([0, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 2, 4])) else (if k≤352982314 then ([0, 1, 1, 1, 2, 4]) else ([0, 6, 7, 8, 11, 25]))))) else (if k≤353505835 then (if k≤353047594 then (if k≤353047084 then (if k≤353047078 then ([0, 7, 6, 11, 15, 32]) else ([0, 7, 6, 11, 15, 28])) else (if k≤353047590 then ([0, 6, 5, 9, 13, 28]) else ([0, 6, 5, 9, 13, 24]))) else (if k≤353440302 then (if k≤353048104 then ([0, 9, 7, 12, 20, 28]) else ([0, 2, 2, 3, 4, 9])) else (if k≤353505582 then ([0, 6, 8, 5, 10, 21]) else ([0, 3, 4, 4, 5, 13])))) else (if k≤353571882 then (if k≤353506347 then (if k≤353505837 then ([0, 3, 4, 4, 5, 12]) else ([0, 6, 8, 9, 10, 25])) else (if k≤353571372 then ([0, 2, 2, 3, 4, 7]) else ([0, 2, 2, 3, 4, 7]))) else (if k≤354029862 then (if k≤353964582 then ([0, 9, 10, 13, 17, 32]) else ([0, 9, 11, 8, 16, 28])) else (if k≤354030117 then ([0, 3, 4, 4, 5, 11]) else ([0, 3, 4, 4, 5, 9])))))

private def rowHeights14Chunk3 (k : ℕ) : List ℤ :=
  if k≤420156964 then (if k≤420090668 then (if k≤354031148 then (if k≤354030638 then (if k≤354030627 then ([0, 8, 11, 12, 13, 31]) else ([0, 8, 11, 12, 13, 21])) else (if k≤354031146 then ([0, 3, 4, 4, 5, 8]) else ([0, 3, 4, 4, 5, 7]))) else (if k≤420025898 then (if k≤420025894 then ([0, 7, 4, 8, 13, 28]) else ([0, 7, 4, 8, 13, 24])) else (if k≤420090662 then ([0, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 2, 4])))) else (if k≤420091429 then (if k≤420091178 then (if k≤420091174 then ([0, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 2, 4])) else (if k≤420091427 then ([0, 7, 8, 9, 12, 29]) else ([0, 7, 8, 9, 12, 28]))) else (if k≤420091688 then (if k≤420091433 then ([0, 7, 8, 9, 12, 27]) else ([0, 1, 1, 1, 2, 3])) else (if k≤420156454 then ([0, 4, 3, 5, 7, 14]) else ([0, 11, 8, 13, 20, 32]))))) else (if k≤420615211 then (if k≤420614695 then (if k≤420550186 then (if k≤420549166 then ([0, 6, 5, 8, 10, 21]) else ([0, 9, 8, 11, 16, 28])) else (if k≤420614446 then ([0, 2, 3, 2, 4, 9]) else ([0, 3, 4, 4, 5, 13]))) else (if k≤420614956 then (if k≤420614701 then ([0, 3, 4, 4, 5, 12]) else ([0, 2, 3, 2, 4, 7])) else (if k≤420615207 then ([0, 7, 9, 10, 11, 28]) else ([0, 7, 9, 10, 11, 27])))) else (if k≤420680742 then (if k≤420615721 then (if k≤420615466 then ([0, 9, 13, 10, 17, 32]) else ([0, 3, 4, 4, 5, 11])) else (if k≤420615726 then ([0, 3, 4, 4, 5, 9]) else ([0, 10, 9, 13, 17, 32]))) else (if k≤421140012 then (if k≤421140006 then ([0, 3, 4, 4, 5, 8]) else ([0, 3, 4, 4, 5, 7])) else (if k≤487199267 then ([0, 7, 8, 9, 11, 26]) else ([0, 1, 1, 1, 2, 3])))))

private def rowHeights14Chunk4 (k : ℕ) : List ℤ :=
  if k≤21627019841 then (if k≤21626954312 then (if k≤487724586 then (if k≤487723555 then (if k≤487200298 then ([0, 8, 9, 10, 13, 21]) else ([0, 4, 5, 5, 6, 14])) else (if k≤487723566 then ([0, 4, 5, 5, 6, 10]) else ([0, 4, 5, 5, 6, 9]))) else (if k≤21626954306 then (if k≤488247846 then ([0, 4, 5, 5, 6, 9]) else ([0, 1, 2, 4, 8, 15, 29])) else (if k≤21626954308 then ([0, 1, 2, 4, 8, 15, 28]) else ([0, 1, 2, 4, 8, 15, 26])))) else (if k≤21627019586 then (if k≤21626954818 then (if k≤21626954320 then ([0, 1, 2, 4, 8, 15, 22]) else ([0, 1, 2, 4, 8, 14, 27])) else (if k≤21626955842 then ([0, 1, 2, 4, 8, 12, 23]) else ([0, 1, 2, 4, 7, 14, 27]))) else (if k≤21627019592 then (if k≤21627019588 then ([0, 1, 2, 4, 7, 14, 26]) else ([0, 1, 2, 4, 7, 14, 24])) else (if k≤21627019600 then ([0, 1, 2, 4, 7, 14, 21]) else ([0, 1, 2, 4, 7, 13, 26]))))) else (if k≤21627152976 then (if k≤21627021904 then (if k≤21627020880 then (if k≤21627020353 then ([0, 1, 2, 4, 7, 12, 24]) else ([0, 1, 2, 4, 7, 18, 29])) else (if k≤21627021377 then ([0, 1, 2, 4, 7, 10, 20]) else ([0, 1, 2, 4, 7, 16, 25]))) else (if k≤21627150658 then (if k≤21627022416 then ([0, 1, 2, 4, 7, 15, 23]) else ([0, 1, 2, 4, 6, 12, 23])) else (if k≤21627150913 then ([0, 1, 2, 4, 6, 11, 22]) else ([0, 1, 2, 4, 6, 13, 20])))) else (if k≤21627283536 then (if k≤21627283522 then (if k≤21627281992 then ([0, 1, 2, 4, 9, 17, 30]) else ([0, 1, 2, 4, 9, 14, 27])) else (if k≤21627283528 then ([0, 1, 2, 4, 9, 14, 24]) else ([0, 1, 2, 4, 9, 14, 19]))) else (if k≤21628068176 then (if k≤21628002896 then ([0, 2, 4, 8, 9, 16, 23]) else ([0, 2, 4, 8, 7, 14, 21])) else (if k≤21628068436 then ([0, 1, 2, 4, 4, 7, 15]) else ([0, 1, 2, 4, 4, 7, 13])))))

private def rowHeights14Chunk5 (k : ℕ) : List ℤ :=
  if k≤21629249602 then (if k≤21628332112 then (if k≤21628069972 then (if k≤21628068952 then (if k≤21628068946 then ([0, 2, 4, 8, 9, 14, 31]) else ([0, 2, 4, 8, 9, 14, 25])) else (if k≤21628069970 then ([0, 2, 4, 8, 11, 14, 29]) else ([0, 2, 4, 8, 11, 14, 27]))) else (if k≤21628199512 then (if k≤21628199506 then ([0, 2, 4, 8, 7, 12, 27]) else ([0, 2, 4, 8, 7, 12, 21])) else (if k≤21628201042 then ([0, 1, 2, 4, 5, 6, 12]) else ([0, 2, 4, 8, 13, 18, 23])))) else (if k≤21629118532 then (if k≤21629117512 then (if k≤21629117000 then ([0, 1, 2, 4, 4, 7, 10]) else ([0, 3, 6, 12, 13, 20, 28])) else (if k≤21629118530 then ([0, 1, 2, 4, 5, 6, 11]) else ([0, 1, 2, 4, 5, 6, 10]))) else (if k≤21629118544 then (if k≤21629118536 then ([0, 1, 2, 4, 5, 6, 8]) else ([0, 1, 2, 4, 5, 6, 7])) else (if k≤21629248072 then ([0, 3, 6, 12, 11, 19, 26]) else ([0, 3, 6, 12, 14, 16, 29]))))) else (if k≤21643733057 then (if k≤21643731280 then (if k≤21643731268 then (if k≤21643731266 then ([0, 1, 2, 3, 6, 12, 23]) else ([0, 1, 2, 3, 6, 12, 22])) else (if k≤21643731272 then ([0, 1, 2, 3, 6, 12, 21]) else ([0, 1, 2, 3, 6, 12, 18]))) else (if k≤21643732033 then (if k≤21643731521 then ([0, 1, 2, 3, 6, 11, 22]) else ([0, 1, 2, 3, 6, 10, 20])) else (if k≤21643732560 then ([0, 1, 2, 3, 6, 15, 24]) else ([0, 1, 2, 3, 6, 9, 18])))) else (if k≤21643797840 then (if k≤21643734096 then (if k≤21643733584 then ([0, 1, 2, 3, 6, 14, 22]) else ([0, 1, 2, 3, 6, 13, 20])) else (if k≤21643796801 then ([0, 1, 2, 3, 5, 10, 20]) else ([0, 1, 2, 3, 5, 13, 21]))) else (if k≤21643863112 then (if k≤21643798864 then ([0, 1, 2, 3, 5, 12, 19]) else ([0, 1, 2, 3, 8, 14, 25])) else (if k≤21643864132 then ([0, 1, 2, 3, 8, 13, 24]) else ([0, 1, 2, 3, 8, 13, 23])))))

private def rowHeights14Chunk6 (k : ℕ) : List ℤ :=
  if k≤21644781650 then (if k≤21643995216 then (if k≤21643929936 then (if k≤21643927873 then (if k≤21643864144 then ([0, 1, 2, 3, 8, 13, 18]) else ([0, 1, 2, 3, 4, 8, 16])) else (if k≤21643928400 then ([0, 1, 2, 3, 4, 11, 18]) else ([0, 1, 2, 3, 4, 9, 14]))) else (if k≤21643995202 then (if k≤21643993672 then ([0, 1, 2, 3, 7, 13, 23]) else ([0, 1, 2, 3, 7, 11, 21])) else (if k≤21643995208 then ([0, 1, 2, 3, 7, 11, 19]) else ([0, 1, 2, 3, 7, 11, 15])))) else (if k≤21644780116 then (if k≤21644060737 then (if k≤21644058952 then ([0, 1, 2, 3, 6, 12, 21]) else ([0, 1, 2, 3, 6, 9, 18])) else (if k≤21644779856 then ([0, 1, 2, 3, 3, 6, 9]) else ([0, 2, 4, 6, 7, 12, 25]))) else (if k≤21644780626 then (if k≤21644780120 then ([0, 2, 4, 6, 7, 12, 23]) else ([0, 1, 2, 3, 4, 6, 13])) else (if k≤21644780632 then ([0, 1, 2, 3, 4, 6, 11]) else ([0, 2, 4, 6, 9, 12, 25]))))) else (if k≤21644976472 then (if k≤21644846161 then (if k≤21644845396 then (if k≤21644781652 then ([0, 2, 4, 6, 9, 12, 23]) else ([0, 2, 4, 6, 5, 10, 21])) else (if k≤21644845400 then ([0, 2, 4, 6, 5, 10, 19]) else ([0, 2, 4, 6, 7, 10, 23]))) else (if k≤21644912720 then (if k≤21644847185 then ([0, 1, 2, 3, 4, 5, 11]) else ([0, 2, 4, 6, 11, 16, 21])) else (if k≤21644976466 then ([0, 1, 2, 3, 2, 4, 9]) else ([0, 1, 2, 3, 2, 4, 7])))) else (if k≤21645109336 then (if k≤21644978257 then (if k≤21644976721 then ([0, 2, 4, 6, 5, 8, 19]) else ([0, 2, 4, 6, 7, 8, 17])) else (if k≤21645043792 then ([0, 1, 2, 3, 5, 7, 9]) else ([0, 2, 4, 6, 9, 12, 21]))) else (if k≤21645829192 then (if k≤21645828680 then ([0, 3, 6, 9, 10, 17, 25]) else ([0, 3, 6, 9, 11, 16, 23])) else (if k≤21645830210 then ([0, 1, 2, 3, 4, 5, 9]) else ([0, 1, 2, 3, 4, 5, 8])))))

private def rowHeights14Chunk7 (k : ℕ) : List ℤ :=
  if k≤21646027344 then (if k≤21645895768 then (if k≤21645894744 then (if k≤21645830224 then (if k≤21645830216 then ([0, 1, 2, 3, 4, 5, 7]) else ([0, 1, 2, 3, 4, 5, 6])) else (if k≤21645893960 then ([0, 3, 6, 9, 8, 16, 23]) else ([0, 3, 6, 9, 10, 14, 23]))) else (if k≤21645895756 then (if k≤21645895745 then ([0, 3, 6, 9, 11, 13, 26]) else ([0, 3, 6, 9, 11, 13, 24])) else (if k≤21645895764 then ([0, 3, 6, 9, 11, 13, 22]) else ([0, 3, 6, 9, 11, 13, 19])))) else (if k≤21646026817 then (if k≤21646025032 then (if k≤21645896784 then ([0, 4, 8, 12, 13, 19, 25]) else ([0, 3, 6, 9, 7, 14, 19])) else (if k≤21646025304 then ([0, 3, 6, 9, 8, 13, 22]) else ([0, 3, 6, 9, 10, 11, 22]))) else (if k≤21646026834 then (if k≤21646026826 then ([0, 3, 6, 9, 10, 11, 21]) else ([0, 3, 6, 9, 10, 11, 20])) else (if k≤21646026840 then ([0, 3, 6, 9, 10, 11, 14]) else ([0, 4, 8, 12, 11, 17, 23]))))) else (if k≤21660705360 then (if k≤21660574800 then (if k≤21660574788 then (if k≤21646157896 then ([0, 1, 2, 3, 4, 5, 7]) else ([0, 1, 2, 5, 9, 16, 30])) else (if k≤21660574792 then ([0, 1, 2, 5, 9, 16, 27]) else ([0, 1, 2, 5, 9, 16, 23]))) else (if k≤21660705348 then (if k≤21660575812 then ([0, 1, 2, 5, 9, 13, 24]) else ([0, 1, 2, 5, 8, 15, 28])) else (if k≤21660705352 then ([0, 1, 2, 5, 8, 15, 25]) else ([0, 1, 2, 5, 8, 15, 22])))) else (if k≤21660706882 then (if k≤21660705864 then (if k≤21660705858 then ([0, 1, 2, 5, 8, 14, 27]) else ([0, 1, 2, 5, 8, 14, 23])) else (if k≤21660705872 then ([0, 1, 2, 5, 8, 14, 20]) else ([0, 1, 2, 5, 8, 11, 21]))) else (if k≤21660706896 then (if k≤21660706884 then ([0, 1, 2, 5, 8, 11, 20]) else ([0, 1, 2, 5, 8, 11, 14])) else (if k≤21661623376 then ([0, 2, 4, 10, 11, 18, 25]) else ([0, 2, 4, 10, 9, 16, 23])))))

private def rowHeights14Chunk8 (k : ℕ) : List ℤ :=
  if k≤21761370704 then (if k≤21761239620 then (if k≤21761173570 then (if k≤21661755472 then (if k≤21661754448 then ([0, 1, 2, 5, 5, 8, 11]) else ([0, 2, 4, 10, 13, 16, 19])) else (if k≤21761172040 then ([0, 1, 2, 2, 4, 7, 12]) else ([0, 1, 2, 2, 4, 6, 11]))) else (if k≤21761238600 then (if k≤21761237320 then ([0, 2, 4, 5, 8, 16, 27]) else ([0, 2, 4, 5, 8, 18, 31])) else (if k≤21761239105 then ([0, 2, 4, 5, 8, 11, 22]) else ([0, 2, 4, 5, 8, 17, 30])))) else (if k≤21761240136 then (if k≤21761239632 then (if k≤21761239624 then ([0, 2, 4, 5, 8, 17, 29]) else ([0, 2, 4, 5, 8, 17, 26])) else (if k≤21761240130 then ([0, 2, 4, 5, 8, 15, 28]) else ([0, 2, 4, 5, 8, 15, 25]))) else (if k≤21761370690 then (if k≤21761240144 then ([0, 2, 4, 5, 8, 15, 22]) else ([0, 1, 2, 3, 4, 8, 15])) else (if k≤21761370696 then ([0, 1, 2, 3, 4, 8, 13]) else ([0, 1, 2, 3, 4, 8, 12]))))) else (if k≤21762286680 then (if k≤21762285896 then (if k≤21762220616 then (if k≤21761501256 then ([0, 3, 6, 7, 12, 17, 27]) else ([0, 2, 4, 7, 8, 14, 21])) else (if k≤21762222146 then ([0, 3, 6, 8, 12, 16, 29]) else ([0, 2, 4, 9, 8, 16, 23]))) else (if k≤21762286168 then (if k≤21762286156 then ([0, 1, 2, 4, 4, 7, 15]) else ([0, 1, 2, 4, 4, 7, 13])) else (if k≤21762286666 then ([0, 2, 4, 7, 8, 12, 27]) else ([0, 2, 4, 7, 8, 12, 21])))) else (if k≤21762287692 then (if k≤21762287686 then (if k≤21762287681 then ([0, 1, 2, 3, 4, 5, 10]) else ([0, 1, 2, 3, 4, 5, 12])) else (if k≤21762287690 then ([0, 1, 2, 3, 4, 5, 11]) else ([0, 1, 2, 3, 4, 5, 10]))) else (if k≤21762287700 then (if k≤21762287698 then ([0, 1, 2, 3, 4, 5, 10]) else ([0, 1, 2, 3, 4, 5, 9])) else (if k≤21762287704 then ([0, 1, 2, 3, 4, 5, 8]) else ([0, 1, 2, 4, 4, 7, 10])))))

private def rowHeights14Chunk9 (k : ℕ) : List ℤ :=
  if k≤21777951816 then (if k≤21763336264 then (if k≤21762418762 then (if k≤21762417226 then (if k≤21762288720 then ([0, 3, 6, 11, 12, 19, 26]) else ([0, 2, 4, 9, 8, 14, 31])) else (if k≤21762417240 then ([0, 2, 4, 9, 8, 14, 25]) else ([0, 3, 6, 10, 12, 14, 29]))) else (if k≤21762419280 then (if k≤21762418770 then ([0, 3, 6, 10, 12, 14, 27]) else ([0, 3, 6, 13, 12, 20, 28])) else (if k≤21762549832 then ([0, 4, 8, 11, 16, 21, 31]) else ([0, 4, 8, 13, 16, 19, 25])))) else (if k≤21777951300 then (if k≤21777950280 then (if k≤21777949000 then ([0, 2, 4, 3, 6, 12, 21]) else ([0, 2, 4, 3, 6, 12, 21])) else (if k≤21777950785 then ([0, 2, 4, 3, 6, 9, 18]) else ([0, 2, 4, 3, 6, 13, 22]))) else (if k≤21777951312 then (if k≤21777951304 then ([0, 2, 4, 3, 6, 13, 23]) else ([0, 2, 4, 3, 6, 13, 20])) else (if k≤21777951810 then ([0, 2, 4, 3, 6, 11, 20]) else ([0, 2, 4, 3, 6, 11, 19]))))) else (if k≤21778146120 then (if k≤21778016584 then (if k≤21778015560 then (if k≤21777951824 then ([0, 2, 4, 3, 6, 11, 16]) else ([0, 1, 2, 2, 3, 7, 12])) else (if k≤21778016580 then ([0, 1, 2, 2, 3, 7, 12]) else ([0, 1, 2, 2, 3, 7, 12]))) else (if k≤21778017345 then (if k≤21778016592 then ([0, 1, 2, 2, 3, 7, 11]) else ([0, 1, 2, 2, 3, 5, 10])) else (if k≤21778081864 then ([0, 3, 6, 4, 9, 14, 24]) else ([0, 2, 4, 5, 6, 16, 27])))) else (if k≤21778147905 then (if k≤21778147656 then (if k≤21778147650 then ([0, 2, 4, 5, 6, 13, 24]) else ([0, 2, 4, 5, 6, 13, 21])) else (if k≤21778147664 then ([0, 2, 4, 5, 6, 13, 20]) else ([0, 2, 4, 5, 6, 11, 22]))) else (if k≤21778997576 then (if k≤21778212936 then ([0, 3, 6, 5, 9, 13, 21]) else ([0, 1, 2, 3, 3, 6, 9])) else (if k≤21778997836 then ([0, 2, 4, 5, 6, 10, 21]) else ([0, 2, 4, 5, 6, 10, 19])))))

private def rowHeights14Chunk10 (k : ℕ) : List ℤ :=
  if k≤21779064905 then (if k≤21778999380 then (if k≤21778999366 then (if k≤21778998360 then (if k≤21778998346 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 7])) else (if k≤21778999361 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 9]))) else (if k≤21778999372 then (if k≤21778999370 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 8])) else (if k≤21778999378 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 7])))) else (if k≤21779063116 then (if k≤21778999888 then (if k≤21778999384 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 3, 6, 8, 9, 16, 23])) else (if k≤21779000400 then ([0, 3, 6, 7, 9, 14, 19]) else ([0, 2, 4, 7, 6, 12, 25]))) else (if k≤21779063881 then (if k≤21779063128 then ([0, 2, 4, 7, 6, 12, 23]) else ([0, 2, 4, 5, 6, 8, 19])) else (if k≤21779064901 then ([0, 3, 6, 7, 9, 11, 27]) else ([0, 3, 6, 7, 9, 11, 26]))))) else (if k≤21779195971 then (if k≤21779130440 then (if k≤21779065168 then (if k≤21779064913 then ([0, 3, 6, 7, 9, 11, 24]) else ([0, 3, 6, 10, 9, 17, 25])) else (if k≤21779065944 then ([0, 3, 6, 8, 9, 13, 22]) else ([0, 4, 8, 7, 12, 17, 27]))) else (if k≤21779194200 then (if k≤21779194186 then ([0, 1, 2, 4, 3, 6, 13]) else ([0, 1, 2, 4, 3, 6, 11])) else (if k≤21779194441 then ([0, 2, 4, 7, 6, 10, 23]) else ([0, 3, 6, 8, 9, 10, 27])))) else (if k≤21779196504 then (if k≤21779195985 then (if k≤21779195977 then ([0, 3, 6, 8, 9, 10, 22]) else ([0, 3, 6, 8, 9, 10, 21])) else (if k≤21779196240 then ([0, 3, 6, 11, 9, 16, 23]) else ([0, 3, 6, 10, 9, 14, 23]))) else (if k≤21779327064 then (if k≤21779261512 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 4, 8, 9, 12, 15, 24])) else (if k≤21780047944 then ([0, 4, 8, 9, 12, 15, 21]) else ([0, 2, 4, 5, 6, 7, 12])))))

private def rowHeights14Chunk11 (k : ℕ) : List ℤ :=
  if k≤21795973188 then (if k≤21794924610 then (if k≤21794792520 then (if k≤21780244554 then (if k≤21780114504 then ([0, 4, 8, 11, 12, 17, 23]) else ([0, 4, 8, 11, 12, 13, 24])) else (if k≤21780245064 then ([0, 4, 8, 13, 12, 19, 25]) else ([0, 1, 2, 3, 5, 8, 13]))) else (if k≤21794923080 then (if k≤21794793540 then ([0, 1, 2, 3, 5, 7, 12]) else ([0, 2, 4, 7, 10, 18, 29])) else (if k≤21794923592 then ([0, 2, 4, 7, 10, 16, 25]) else ([0, 2, 4, 7, 10, 13, 24])))) else (if k≤21795842116 then (if k≤21794924616 then (if k≤21794924612 then ([0, 2, 4, 7, 10, 13, 22]) else ([0, 2, 4, 7, 10, 13, 19])) else (if k≤21795841096 then ([0, 2, 4, 9, 10, 16, 23]) else ([0, 3, 6, 11, 15, 19, 32]))) else (if k≤21795972168 then (if k≤21795971656 then ([0, 2, 4, 11, 10, 18, 25]) else ([0, 1, 2, 5, 5, 8, 11])) else (if k≤21795973186 then ([0, 1, 2, 4, 5, 6, 11]) else ([0, 1, 2, 4, 5, 6, 10]))))) else (if k≤21895586370 then (if k≤21895455810 then (if k≤21795973200 then (if k≤21795973192 then ([0, 1, 2, 4, 5, 6, 8]) else ([0, 1, 2, 4, 5, 6, 7])) else (if k≤21895455300 then ([0, 3, 6, 7, 11, 19, 32]) else ([0, 3, 6, 7, 11, 16, 29]))) else (if k≤21895455816 then (if k≤21895455812 then ([0, 3, 6, 7, 11, 16, 26]) else ([0, 3, 6, 7, 11, 16, 25])) else (if k≤21895456836 then ([0, 3, 6, 7, 11, 15, 24]) else ([0, 3, 6, 8, 10, 17, 31])))) else (if k≤21895587906 then (if k≤21895586376 then (if k≤21895586372 then ([0, 3, 6, 8, 10, 17, 28]) else ([0, 3, 6, 8, 10, 17, 26])) else (if k≤21895586882 then ([0, 3, 6, 8, 10, 14, 25]) else ([0, 3, 6, 8, 10, 12, 21]))) else (if k≤21896504386 then (if k≤21896503876 then ([0, 1, 2, 3, 3, 5, 8]) else ([0, 4, 8, 11, 13, 18, 32])) else (if k≤21896504388 then ([0, 4, 8, 11, 13, 18, 28]) else ([0, 4, 8, 11, 13, 18, 25])))))

private def rowHeights14Chunk12 (k : ℕ) : List ℤ :=
  if k≤21912235076 then (if k≤21896636482 then (if k≤21896634948 then (if k≤21896505412 then (if k≤21896504400 then ([0, 4, 8, 11, 13, 18, 23]) else ([0, 5, 10, 13, 17, 21, 32])) else (if k≤21896634946 then ([0, 4, 8, 13, 11, 18, 32]) else ([0, 4, 8, 13, 11, 18, 28]))) else (if k≤21896634960 then (if k≤21896634952 then ([0, 4, 8, 13, 11, 18, 23]) else ([0, 4, 8, 13, 11, 18, 25])) else (if k≤21896635458 then ([0, 1, 2, 3, 3, 4, 7]) else ([0, 5, 10, 14, 16, 18, 31])))) else (if k≤21912167496 then (if k≤21912167490 then (if k≤21912166980 then ([0, 3, 6, 5, 10, 17, 28]) else ([0, 3, 6, 5, 10, 14, 25])) else (if k≤21912167492 then ([0, 3, 6, 5, 10, 14, 22]) else ([0, 3, 6, 5, 10, 14, 23]))) else (if k≤21912232260 then (if k≤21912168516 then ([0, 3, 6, 5, 10, 15, 24]) else ([0, 1, 2, 2, 3, 6, 10])) else (if k≤21912233025 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 5, 8]))))) else (if k≤21912364624 then (if k≤21912363336 then (if k≤21912363330 then (if k≤21912235088 then ([0, 1, 2, 2, 3, 5, 7]) else ([0, 3, 6, 7, 8, 16, 29])) else (if k≤21912363332 then ([0, 3, 6, 7, 8, 16, 26]) else ([0, 3, 6, 7, 8, 16, 25]))) else (if k≤21912364097 then (if k≤21912363585 then ([0, 3, 6, 7, 8, 13, 26]) else ([0, 3, 6, 7, 8, 10, 20])) else (if k≤21912364616 then ([0, 3, 6, 7, 8, 15, 23]) else ([0, 3, 6, 7, 8, 15, 22])))) else (if k≤21912366146 then (if k≤21912365636 then (if k≤21912365121 then ([0, 3, 6, 7, 8, 9, 18]) else ([0, 3, 6, 7, 8, 14, 22])) else (if k≤21912365648 then ([0, 3, 6, 7, 8, 14, 20]) else ([0, 3, 6, 7, 8, 11, 19]))) else (if k≤21912495176 then (if k≤21912366160 then ([0, 3, 6, 7, 8, 11, 14]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤21912496196 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6])))))

private def rowHeights14Chunk13 (k : ℕ) : List ℤ :=
  if k≤21913411912 then (if k≤21913281601 then (if k≤21913216072 then (if k≤21913216066 then (if k≤21913215556 then ([0, 4, 8, 9, 11, 18, 28]) else ([0, 1, 2, 2, 3, 4, 7])) else (if k≤21913216068 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤21913217092 then (if k≤21913216080 then ([0, 1, 2, 2, 3, 4, 5]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤21913280836 then ([0, 4, 8, 11, 9, 18, 28]) else ([0, 4, 8, 9, 11, 14, 28])))) else (if k≤21913282644 then (if k≤21913281620 then (if k≤21913281612 then ([0, 4, 8, 9, 11, 14, 25]) else ([0, 4, 8, 9, 11, 14, 23])) else (if k≤21913281624 then ([0, 4, 8, 9, 11, 14, 22]) else ([0, 5, 10, 11, 14, 17, 27]))) else (if k≤21913411906 then (if k≤21913283664 then ([0, 3, 6, 7, 8, 11, 14]) else ([0, 1, 2, 3, 2, 4, 7])) else (if k≤21913411908 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 1, 2, 3, 2, 4, 5]))))) else (if k≤21913412690 then (if k≤21913412180 then (if k≤21913412161 then (if k≤21913411920 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 4, 8, 11, 9, 14, 28])) else (if k≤21913412172 then ([0, 4, 8, 11, 9, 14, 23]) else ([0, 4, 8, 11, 9, 14, 25]))) else (if k≤21913412673 then (if k≤21913412184 then ([0, 4, 8, 11, 9, 14, 22]) else ([0, 2, 4, 5, 5, 6, 12])) else (if k≤21913412682 then ([0, 2, 4, 5, 5, 6, 11]) else ([0, 2, 4, 5, 5, 6, 11])))) else (if k≤21913413702 then (if k≤21913413200 then (if k≤21913412696 then ([0, 2, 4, 5, 5, 6, 8]) else ([0, 5, 10, 14, 11, 18, 25])) else (if k≤21913413697 then ([0, 5, 10, 12, 13, 14, 28]) else ([0, 5, 10, 12, 13, 14, 27]))) else (if k≤21913413716 then (if k≤21913413714 then ([0, 5, 10, 12, 13, 14, 24]) else ([0, 5, 10, 12, 13, 14, 19])) else (if k≤21913414224 then ([0, 3, 6, 8, 7, 10, 13]) else ([0, 2, 4, 5, 5, 6, 7])))))

private def rowHeights14Chunk14 (k : ℕ) : List ℤ :=
  if k≤22029673048 then (if k≤21914461256 then (if k≤21913544784 then (if k≤21913544772 then (if k≤21913543752 then ([0, 5, 10, 11, 14, 18, 25]) else ([0, 6, 12, 13, 17, 21, 30])) else (if k≤21913544776 then ([0, 6, 12, 13, 17, 21, 29]) else ([0, 6, 12, 13, 17, 21, 25]))) else (if k≤21914331204 then (if k≤21914330184 then ([0, 3, 6, 7, 8, 10, 13]) else ([0, 7, 14, 16, 19, 22, 30])) else (if k≤21914460744 then ([0, 3, 6, 8, 7, 11, 14]) else ([0, 2, 4, 5, 5, 6, 7])))) else (if k≤22029607496 then (if k≤21914462276 then (if k≤21914462274 then ([0, 7, 14, 17, 18, 19, 31]) else ([0, 7, 14, 17, 18, 19, 24])) else (if k≤21914462280 then ([0, 7, 14, 17, 18, 19, 21]) else ([0, 4, 8, 5, 10, 16, 27]))) else (if k≤22029672776 then (if k≤22029609026 then ([0, 3, 6, 4, 8, 12, 21]) else ([0, 2, 4, 3, 4, 8, 13])) else (if k≤22029673036 then ([0, 4, 8, 7, 10, 16, 33]) else ([0, 4, 8, 7, 10, 16, 31]))))) else (if k≤22029674580 then (if k≤22029674566 then (if k≤22029673560 then (if k≤22029673546 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 7])) else (if k≤22029674561 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 9]))) else (if k≤22029674572 then (if k≤22029674570 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 8])) else (if k≤22029674578 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 7])))) else (if k≤22029804106 then (if k≤22029675088 then (if k≤22029674584 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 5, 10, 8, 11, 20, 29])) else (if k≤22029675600 then ([0, 5, 10, 9, 13, 20, 27]) else ([0, 4, 8, 9, 10, 16, 35]))) else (if k≤22029805642 then (if k≤22029804120 then ([0, 4, 8, 9, 10, 16, 29]) else ([0, 3, 6, 8, 10, 12, 25])) else (if k≤22029805650 then ([0, 3, 6, 8, 10, 12, 23]) else ([0, 5, 10, 11, 12, 20, 28])))))

private def rowHeights14Chunk15 (k : ℕ) : List ℤ :=
  if k≤22046386250 then (if k≤22030854226 then (if k≤22030723154 then (if k≤22030721624 then (if k≤22029936712 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 2, 4, 5, 5, 8, 14])) else (if k≤22030722136 then ([0, 2, 4, 5, 6, 8, 13]) else ([0, 4, 8, 10, 13, 16, 31]))) else (if k≤22030723160 then (if k≤22030723156 then ([0, 4, 8, 10, 13, 16, 27]) else ([0, 4, 8, 10, 13, 16, 25])) else (if k≤22030852696 then ([0, 2, 4, 6, 5, 8, 13]) else ([0, 2, 4, 6, 7, 8, 15])))) else (if k≤22046385226 then (if k≤22046384716 then (if k≤22046384456 then ([0, 4, 8, 3, 6, 12, 21]) else ([0, 1, 2, 1, 2, 3, 6])) else (if k≤22046384728 then ([0, 1, 2, 1, 2, 3, 6]) else ([0, 4, 8, 5, 10, 12, 27]))) else (if k≤22046386241 then (if k≤22046385240 then ([0, 4, 8, 5, 10, 12, 21]) else ([0, 1, 2, 1, 2, 3, 6])) else (if k≤22046386246 then ([0, 1, 2, 1, 2, 3, 6]) else ([0, 1, 2, 1, 2, 3, 7]))))) else (if k≤22046450008 then (if k≤22046386264 then (if k≤22046386258 then (if k≤22046386252 then ([0, 1, 2, 1, 2, 3, 6]) else ([0, 1, 2, 1, 2, 3, 6])) else (if k≤22046386260 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 1, 2, 1, 2, 3, 6]))) else (if k≤22046387280 then (if k≤22046386768 then ([0, 5, 10, 4, 8, 15, 22]) else ([0, 1, 2, 1, 2, 3, 4])) else (if k≤22046449996 then ([0, 4, 8, 5, 6, 12, 23]) else ([0, 4, 8, 5, 6, 12, 25])))) else (if k≤22046451793 then (if k≤22046451781 then (if k≤22046450761 then ([0, 4, 8, 7, 10, 12, 29]) else ([0, 3, 6, 5, 7, 9, 21])) else (if k≤22046451785 then ([0, 3, 6, 5, 7, 9, 22]) else ([0, 3, 6, 5, 7, 9, 20]))) else (if k≤22046452824 then (if k≤22046452048 then ([0, 5, 10, 6, 7, 15, 23]) else ([0, 5, 10, 8, 11, 15, 26])) else (if k≤22046517320 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 4, 8, 7, 6, 12, 25])))))

private def rowHeights14Chunk16 (k : ℕ) : List ℤ :=
  if k≤22047500369 then (if k≤22046648392 then (if k≤22046582857 then (if k≤22046581321 then (if k≤22046581080 then ([0, 4, 8, 7, 6, 12, 23]) else ([0, 1, 2, 2, 2, 3, 7])) else (if k≤22046582851 then ([0, 3, 6, 7, 8, 9, 24]) else ([0, 3, 6, 7, 8, 9, 20]))) else (if k≤22046583120 then (if k≤22046582865 then ([0, 3, 6, 7, 8, 9, 19]) else ([0, 5, 10, 9, 8, 15, 22])) else (if k≤22046583384 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 5, 10, 7, 11, 15, 23])))) else (if k≤22047434834 then (if k≤22047433304 then (if k≤22046713944 then ([0, 5, 10, 9, 12, 15, 24]) else ([0, 2, 4, 3, 4, 6, 11])) else (if k≤22047433816 then ([0, 2, 4, 3, 5, 6, 10]) else ([0, 4, 8, 6, 9, 12, 23]))) else (if k≤22047434840 then (if k≤22047434836 then ([0, 4, 8, 6, 9, 12, 19]) else ([0, 4, 8, 6, 9, 12, 21])) else (if k≤22047498584 then ([0, 2, 4, 4, 3, 6, 11]) else ([0, 2, 4, 4, 5, 6, 13]))))) else (if k≤22048680010 then (if k≤22047631450 then (if k≤22047629656 then (if k≤22047500380 then ([0, 2, 4, 4, 5, 6, 11]) else ([0, 2, 4, 5, 3, 6, 10])) else (if k≤22047631441 then ([0, 4, 8, 10, 11, 12, 25]) else ([0, 4, 8, 10, 11, 12, 23]))) else (if k≤22048548940 then (if k≤22047762520 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 5, 10, 11, 13, 15, 24])) else (if k≤22048548952 then ([0, 5, 10, 11, 13, 15, 21]) else ([0, 5, 10, 13, 14, 15, 27])))) else (if k≤22063358536 then (if k≤22063227976 then (if k≤22048680024 then ([0, 5, 10, 13, 14, 15, 18]) else ([0, 4, 8, 9, 14, 20, 31])) else (if k≤22063228996 then ([0, 3, 6, 7, 11, 15, 24]) else ([0, 2, 4, 5, 6, 10, 15]))) else (if k≤22063360066 then (if k≤22063359048 then ([0, 4, 8, 11, 14, 20, 29]) else ([0, 1, 2, 3, 4, 5, 9])) else (if k≤22063360068 then ([0, 1, 2, 3, 4, 5, 8]) else ([0, 1, 2, 3, 4, 5, 7])))))

private def rowHeights14Chunk17 (k : ℕ) : List ℤ :=
  if k≤22180602948 then (if k≤22164021826 then (if k≤22163891268 then (if k≤22163890756 then (if k≤22063360080 then ([0, 1, 2, 3, 4, 5, 6]) else ([0, 5, 10, 9, 13, 21, 32])) else (if k≤22163891266 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤22163891280 then (if k≤22163891272 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 5])) else (if k≤22163892292 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 5, 10, 11, 12, 19, 33])))) else (if k≤22164022338 then (if k≤22164021832 then (if k≤22164021828 then ([0, 5, 10, 11, 12, 19, 28]) else ([0, 5, 10, 11, 12, 19, 27])) else (if k≤22164021840 then ([0, 5, 10, 11, 12, 19, 26]) else ([0, 5, 10, 12, 14, 18, 31]))) else (if k≤22180602436 then (if k≤22164023362 then ([0, 2, 4, 5, 6, 7, 12]) else ([0, 5, 10, 6, 12, 19, 28])) else (if k≤22180602946 then ([0, 5, 10, 7, 14, 18, 31]) else ([0, 5, 10, 7, 14, 18, 26]))))) else (if k≤22180668504 then (if k≤22180667716 then (if k≤22180602960 then (if k≤22180602952 then ([0, 5, 10, 7, 14, 18, 29]) else ([0, 5, 10, 7, 14, 18, 22])) else (if k≤22180603972 then ([0, 4, 8, 5, 10, 15, 22]) else ([0, 5, 10, 7, 9, 18, 26]))) else (if k≤22180668492 then (if k≤22180668481 then ([0, 5, 10, 9, 13, 16, 32]) else ([0, 5, 10, 9, 13, 16, 29])) else (if k≤22180668500 then ([0, 5, 10, 9, 13, 16, 25]) else ([0, 5, 10, 9, 13, 16, 26])))) else (if k≤22180798788 then (if k≤22180670544 then (if k≤22180669524 then ([0, 4, 8, 7, 10, 13, 21]) else ([0, 3, 6, 5, 7, 10, 13])) else (if k≤22180798786 then ([0, 5, 10, 9, 8, 16, 27]) else ([0, 5, 10, 9, 8, 16, 22]))) else (if k≤22180798800 then (if k≤22180798792 then ([0, 5, 10, 9, 8, 16, 23]) else ([0, 5, 10, 9, 8, 16, 24])) else (if k≤22180799041 then ([0, 1, 2, 2, 2, 3, 6]) else ([0, 1, 2, 2, 2, 3, 5])))))

private def rowHeights14Chunk18 (k : ℕ) : List ℤ :=
  if k≤22180931656 then (if k≤22180800577 then (if k≤22180799562 then (if k≤22180799064 then (if k≤22180799060 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 1, 2, 2, 2, 3, 5])) else (if k≤22180799553 then ([0, 5, 10, 11, 12, 14, 28]) else ([0, 5, 10, 11, 12, 14, 26]))) else (if k≤22180799576 then (if k≤22180799570 then ([0, 5, 10, 11, 12, 14, 25]) else ([0, 5, 10, 11, 12, 14, 19])) else (if k≤22180800080 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 4, 8, 9, 10, 11, 22])))) else (if k≤22180801104 then (if k≤22180800594 then (if k≤22180800582 then ([0, 4, 8, 9, 10, 11, 21]) else ([0, 4, 8, 9, 10, 11, 19])) else (if k≤22180800596 then ([0, 4, 8, 9, 10, 11, 15]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤22180930632 then (if k≤22180801616 then ([0, 6, 12, 13, 14, 17, 20]) else ([0, 7, 14, 13, 18, 22, 31])) else (if k≤22180931652 then ([0, 6, 12, 11, 15, 19, 26]) else ([0, 6, 12, 11, 15, 19, 27]))))) else (if k≤22181848152 then (if k≤22181718100 then (if k≤22181717076 then (if k≤22180931664 then ([0, 6, 12, 11, 15, 19, 23]) else ([0, 2, 4, 4, 5, 6, 9])) else (if k≤22181717080 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 2, 4, 4, 5, 6, 9]))) else (if k≤22181847640 then (if k≤22181847636 then ([0, 6, 12, 14, 11, 16, 25]) else ([0, 6, 12, 14, 11, 16, 23])) else (if k≤22181848146 then ([0, 3, 6, 7, 7, 8, 14]) else ([0, 3, 6, 7, 7, 8, 10])))) else (if k≤22298110020 then (if k≤22181849172 then (if k≤22181849170 then ([0, 6, 12, 14, 15, 16, 27]) else ([0, 6, 12, 14, 15, 16, 21])) else (if k≤22298109000 then ([0, 6, 12, 11, 16, 20, 29]) else ([0, 5, 10, 9, 13, 17, 24]))) else (if k≤22298241090 then (if k≤22298239560 then ([0, 6, 12, 13, 14, 22, 31]) else ([0, 5, 10, 12, 14, 16, 27])) else (if k≤22314820680 then ([0, 6, 12, 7, 14, 16, 25]) else ([0, 1, 2, 1, 2, 3, 4])))))

private def rowHeights14Chunk19 (k : ℕ) : List ℤ :=
  if k≤22315018832 then (if k≤22315017290 then (if k≤22314888264 then (if k≤22314887244 then (if k≤22314886220 then ([0, 3, 6, 5, 7, 8, 13]) else ([0, 5, 10, 8, 11, 14, 24])) else (if k≤22314888260 then ([0, 7, 14, 11, 15, 20, 26]) else ([0, 7, 14, 11, 15, 20, 29]))) else (if k≤22315016520 then (if k≤22314888272 then ([0, 7, 14, 11, 15, 20, 25]) else ([0, 6, 12, 11, 10, 20, 29])) else (if k≤22315016780 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 6, 12, 13, 14, 16, 29])))) else (if k≤22315018314 then (if k≤22315018305 then (if k≤22315017800 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 5, 10, 11, 12, 13, 26])) else (if k≤22315018310 then ([0, 5, 10, 11, 12, 13, 24]) else ([0, 5, 10, 11, 12, 13, 23]))) else (if k≤22315018820 then (if k≤22315018316 then ([0, 5, 10, 11, 12, 13, 18]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤22315018824 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4]))))) else (if k≤22315935828 then (if k≤22315149384 then (if k≤22315019336 then (if k≤22315019330 then ([0, 7, 14, 15, 16, 19, 31]) else ([0, 7, 14, 15, 16, 19, 23])) else (if k≤22315019344 then ([0, 7, 14, 15, 16, 19, 22]) else ([0, 4, 8, 7, 9, 11, 15]))) else (if k≤22315934808 then (if k≤22315934796 then ([0, 6, 12, 11, 14, 16, 25]) else ([0, 6, 12, 11, 14, 16, 23])) else (if k≤22315935820 then ([0, 7, 14, 13, 16, 19, 30]) else ([0, 7, 14, 13, 16, 19, 27])))) else (if k≤22316065880 then (if k≤22316065368 then (if k≤22316065356 then ([0, 2, 4, 5, 4, 6, 9]) else ([0, 2, 4, 5, 4, 6, 9])) else (if k≤22316065866 then ([0, 3, 6, 7, 7, 8, 14]) else ([0, 3, 6, 7, 7, 8, 10]))) else (if k≤22316066890 then (if k≤22316066886 then ([0, 7, 14, 16, 17, 18, 33]) else ([0, 7, 14, 16, 17, 18, 31])) else (if k≤22316066892 then ([0, 7, 14, 16, 17, 18, 24]) else ([0, 7, 14, 16, 17, 18, 30])))))

private def rowHeights14Chunk20 (k : ℕ) : List ℤ :=
  if k≤38807021136 then (if k≤22449236036 then (if k≤22449234500 then (if k≤22316066904 then (if k≤22316066900 then ([0, 7, 14, 16, 17, 18, 23]) else ([0, 7, 14, 16, 17, 18, 21])) else (if k≤22449103940 then ([0, 7, 14, 12, 17, 20, 26]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤22449235012 then (if k≤22449235010 then ([0, 7, 14, 15, 16, 18, 29]) else ([0, 7, 14, 15, 16, 18, 22])) else (if k≤22449235016 then ([0, 7, 14, 15, 16, 18, 21]) else ([0, 6, 12, 13, 14, 15, 18])))) else (if k≤38806889537 then (if k≤38806824002 then (if k≤38806823492 then ([0, 1, 1, 2, 4, 7, 13]) else ([0, 1, 1, 2, 4, 7, 13])) else (if k≤38806888772 then ([0, 1, 1, 2, 3, 6, 11]) else ([0, 1, 1, 2, 3, 5, 10]))) else (if k≤38807019842 then (if k≤38806890064 then ([0, 1, 1, 2, 3, 7, 11]) else ([0, 1, 1, 2, 3, 6, 11])) else (if k≤38807020097 then ([0, 1, 1, 2, 3, 5, 10]) else ([0, 1, 1, 2, 3, 7, 11]))))) else (if k≤38807152708 then (if k≤38807151682 then (if k≤38807151176 then (if k≤38807151172 then ([0, 1, 1, 2, 4, 7, 13]) else ([0, 1, 1, 2, 4, 7, 12])) else (if k≤38807151184 then ([0, 1, 1, 2, 4, 7, 10]) else ([0, 1, 1, 2, 4, 7, 13]))) else (if k≤38807151696 then (if k≤38807151688 then ([0, 1, 1, 2, 4, 7, 12]) else ([0, 1, 1, 2, 4, 7, 10])) else (if k≤38807152706 then ([0, 1, 1, 2, 4, 6, 11]) else ([0, 1, 1, 2, 4, 6, 11])))) else (if k≤38807938132 then (if k≤38807937620 then (if k≤38807152720 then ([0, 1, 1, 2, 4, 6, 8]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤38807938130 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6]))) else (if k≤38808068692 then (if k≤38808068690 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤38808069202 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 2, 2, 4, 5, 8, 11])))))

private def rowHeights14Chunk21 (k : ℕ) : List ℤ :=
  if k≤38823601217 then (if k≤38808987716 then (if k≤38808986690 then (if k≤38808201296 then (if k≤38808200272 then ([0, 2, 2, 4, 5, 8, 11]) else ([0, 1, 1, 2, 3, 4, 5])) else (if k≤38808986180 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5]))) else (if k≤38808986696 then (if k≤38808986692 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤38808986704 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 3, 3, 6, 7, 8, 13])))) else (if k≤38809117264 then (if k≤38809117252 then (if k≤38809117250 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤38809117256 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4]))) else (if k≤38809118786 then (if k≤38809117762 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 3, 3, 6, 7, 8, 13])) else (if k≤38823600452 then ([0, 2, 3, 4, 8, 16, 29]) else ([0, 2, 3, 4, 8, 13, 26]))))) else (if k≤38823797584 then (if k≤38823732296 then (if k≤38823667024 then (if k≤38823601744 then ([0, 2, 3, 4, 8, 19, 30]) else ([0, 2, 3, 4, 6, 15, 24])) else (if k≤38823732292 then ([0, 2, 3, 4, 10, 17, 31]) else ([0, 2, 3, 4, 10, 17, 30]))) else (if k≤38823733316 then (if k≤38823732304 then ([0, 2, 3, 4, 10, 17, 24]) else ([0, 2, 3, 4, 10, 16, 29])) else (if k≤38823797057 then ([0, 2, 3, 4, 5, 10, 20]) else ([0, 2, 3, 4, 5, 13, 21])))) else (if k≤38823862864 then (if k≤38823862852 then (if k≤38823798096 then ([0, 2, 3, 4, 5, 12, 19]) else ([0, 2, 3, 4, 9, 16, 29])) else (if k≤38823862856 then ([0, 2, 3, 4, 9, 16, 28]) else ([0, 2, 3, 4, 9, 16, 23]))) else (if k≤38823863368 then (if k≤38823863362 then ([0, 2, 3, 4, 9, 15, 28]) else ([0, 2, 3, 4, 9, 15, 26])) else (if k≤38823863376 then ([0, 2, 3, 4, 9, 15, 21]) else ([0, 2, 3, 4, 9, 14, 26])))))

private def rowHeights14Chunk22 (k : ℕ) : List ℤ :=
  if k≤38824845652 then (if k≤38823930960 then (if k≤38823928136 then (if k≤38823864400 then (if k≤38823864388 then ([0, 2, 3, 4, 9, 14, 25]) else ([0, 2, 3, 4, 9, 14, 19])) else (if k≤38823928132 then ([0, 2, 3, 4, 7, 14, 25]) else ([0, 2, 3, 4, 7, 14, 24]))) else (if k≤38823928897 then (if k≤38823928144 then ([0, 2, 3, 4, 7, 14, 21]) else ([0, 2, 3, 4, 7, 11, 22])) else (if k≤38823929921 then ([0, 2, 3, 4, 7, 10, 20]) else ([0, 2, 3, 4, 7, 14, 21])))) else (if k≤38824714580 then (if k≤38824649810 then (if k≤38824649300 then ([0, 2, 3, 4, 5, 8, 16]) else ([0, 4, 6, 8, 11, 16, 33])) else (if k≤38824649812 then ([0, 4, 6, 8, 11, 16, 31]) else ([0, 2, 3, 4, 3, 6, 12]))) else (if k≤38824780880 then (if k≤38824715345 then ([0, 4, 6, 8, 9, 12, 27]) else ([0, 4, 6, 8, 13, 20, 27])) else (if k≤38824845650 then ([0, 4, 6, 8, 5, 10, 21]) else ([0, 4, 6, 8, 5, 10, 19]))))) else (if k≤38824978516 then (if k≤38824911952 then (if k≤38824846417 then (if k≤38824845905 then ([0, 4, 6, 8, 7, 10, 23]) else ([0, 2, 3, 4, 4, 5, 11])) else (if k≤38824911440 then ([0, 4, 6, 8, 11, 18, 25]) else ([0, 2, 3, 4, 6, 9, 12]))) else (if k≤38824976720 then (if k≤38824912976 then ([0, 4, 6, 8, 13, 18, 23]) else ([0, 4, 6, 8, 7, 14, 21])) else (if k≤38824977496 then ([0, 2, 3, 4, 5, 7, 12]) else ([0, 4, 6, 8, 11, 14, 25])))) else (if k≤38825698376 then (if k≤38825698370 then (if k≤38825697860 then ([0, 6, 9, 12, 14, 22, 35]) else ([0, 2, 3, 4, 5, 7, 12])) else (if k≤38825698372 then ([0, 2, 3, 4, 5, 7, 11]) else ([0, 2, 3, 4, 5, 7, 10]))) else (if k≤38825699396 then (if k≤38825698384 then ([0, 2, 3, 4, 5, 7, 9]) else ([0, 6, 9, 12, 16, 20, 31])) else (if k≤38825763140 then ([0, 6, 9, 12, 10, 20, 31]) else ([0, 6, 9, 12, 13, 17, 34])))))

private def rowHeights14Chunk23 (k : ℕ) : List ℤ :=
  if k≤38825894994 then (if k≤38825894216 then (if k≤38825764948 then (if k≤38825763924 then (if k≤38825763916 then ([0, 6, 9, 12, 13, 17, 30]) else ([0, 6, 9, 12, 13, 17, 29])) else (if k≤38825763928 then ([0, 6, 9, 12, 13, 17, 26]) else ([0, 6, 9, 12, 14, 16, 25]))) else (if k≤38825894210 then (if k≤38825765968 then ([0, 8, 12, 16, 17, 23, 29]) else ([0, 2, 3, 4, 3, 6, 10])) else (if k≤38825894212 then ([0, 2, 3, 4, 3, 6, 9]) else ([0, 2, 3, 4, 3, 6, 8])))) else (if k≤38825894484 then (if k≤38825894465 then (if k≤38825894224 then ([0, 2, 3, 4, 3, 6, 9]) else ([0, 6, 9, 12, 11, 16, 32])) else (if k≤38825894476 then ([0, 6, 9, 12, 11, 16, 27]) else ([0, 6, 9, 12, 11, 16, 28]))) else (if k≤38825894977 then (if k≤38825894488 then ([0, 6, 9, 12, 11, 16, 25]) else ([0, 2, 3, 4, 4, 5, 10])) else (if k≤38825894986 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 2, 3, 4, 4, 5, 9]))))) else (if k≤38825897040 then (if k≤38825896006 then (if k≤38825895504 then (if k≤38825895000 then ([0, 2, 3, 4, 4, 5, 7]) else ([0, 4, 6, 8, 7, 11, 15])) else (if k≤38825896001 then ([0, 6, 9, 12, 13, 14, 28]) else ([0, 6, 9, 12, 13, 14, 27]))) else (if k≤38825896020 then (if k≤38825896018 then ([0, 6, 9, 12, 13, 14, 23]) else ([0, 6, 9, 12, 13, 14, 20])) else (if k≤38825896528 then ([0, 8, 12, 16, 15, 21, 27]) else ([0, 2, 3, 4, 4, 5, 6])))) else (if k≤38826027088 then (if k≤38826027076 then (if k≤38826026056 then ([0, 6, 9, 12, 14, 19, 26]) else ([0, 2, 3, 4, 5, 6, 9])) else (if k≤38826027080 then ([0, 2, 3, 4, 5, 6, 8]) else ([0, 2, 3, 4, 5, 6, 7]))) else (if k≤38840574532 then (if k≤38840443972 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 9])) else (if k≤38840575042 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 9])))))

private def rowHeights14Chunk24 (k : ℕ) : List ℤ :=
  if k≤38941238850 then (if k≤38941107784 then (if k≤38941041730 then (if k≤38841623632 then (if k≤38840575056 then ([0, 1, 1, 2, 3, 5, 7]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤38941041220 then ([0, 1, 2, 2, 4, 7, 12]) else ([0, 1, 2, 2, 4, 6, 11]))) else (if k≤38941107265 then (if k≤38941106500 then ([0, 2, 3, 4, 6, 12, 21]) else ([0, 2, 3, 4, 6, 9, 18])) else (if k≤38941107780 then ([0, 2, 3, 4, 6, 13, 23]) else ([0, 2, 3, 4, 6, 13, 22])))) else (if k≤38941109316 then (if k≤38941108804 then (if k≤38941107792 then ([0, 2, 3, 4, 6, 13, 20]) else ([0, 2, 3, 4, 6, 12, 21])) else (if k≤38941109314 then ([0, 2, 3, 4, 6, 11, 20]) else ([0, 2, 3, 4, 6, 11, 19]))) else (if k≤38941237570 then (if k≤38941109328 then ([0, 2, 3, 4, 6, 11, 16]) else ([0, 3, 4, 6, 8, 16, 29])) else (if k≤38941237825 then ([0, 3, 4, 6, 8, 13, 26]) else ([0, 3, 4, 6, 8, 17, 31]))))) else (if k≤38941369416 then (if k≤38941239876 then (if k≤38941238864 then (if k≤38941238856 then ([0, 3, 4, 6, 8, 17, 28]) else ([0, 3, 4, 6, 8, 17, 26])) else (if k≤38941239874 then ([0, 3, 4, 6, 8, 15, 27]) else ([0, 3, 4, 6, 8, 15, 26]))) else (if k≤38941240386 then (if k≤38941239888 then ([0, 3, 4, 6, 8, 15, 22]) else ([0, 3, 4, 6, 8, 14, 25])) else (if k≤38941368904 then ([0, 3, 5, 6, 10, 17, 28]) else ([0, 3, 5, 6, 10, 15, 24])))) else (if k≤38942089796 then (if k≤38941370436 then (if k≤38941370434 then ([0, 3, 5, 6, 10, 14, 25]) else ([0, 3, 5, 6, 10, 14, 23])) else (if k≤38941370440 then ([0, 3, 5, 6, 10, 14, 22]) else ([0, 4, 5, 8, 10, 16, 27]))) else (if k≤38942155076 then (if k≤38942090306 then ([0, 3, 4, 6, 8, 12, 21]) else ([0, 4, 3, 8, 6, 12, 21])) else (if k≤38942155340 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])))))

private def rowHeights14Chunk25 (k : ℕ) : List ℤ :=
  if k≤38942286412 then (if k≤38942156368 then (if k≤38942155852 then (if k≤38942155846 then (if k≤38942155841 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 7])) else (if k≤38942155850 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6]))) else (if k≤38942155860 then (if k≤38942155858 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤38942155864 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 5, 4, 10, 8, 15, 22])))) else (if k≤38942286146 then (if k≤38942156884 then (if k≤38942156870 then ([0, 4, 5, 8, 10, 12, 27]) else ([0, 4, 5, 8, 10, 12, 21])) else (if k≤38942157904 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 5, 4, 10, 8, 16, 27]))) else (if k≤38942286406 then (if k≤38942286401 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 7])) else (if k≤38942286410 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6]))))) else (if k≤38942287954 then (if k≤38942286922 then (if k≤38942286420 then (if k≤38942286418 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤38942286424 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 6]))) else (if k≤38942287440 then (if k≤38942286930 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 6, 5, 12, 10, 19, 28])) else (if k≤38942287942 then ([0, 5, 6, 10, 12, 14, 31]) else ([0, 5, 6, 10, 12, 14, 25])))) else (if k≤38942419010 then (if k≤38942417480 then (if k≤38942288464 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 5, 6, 10, 12, 19, 28])) else (if k≤38942417992 then ([0, 4, 5, 8, 10, 15, 22]) else ([0, 5, 7, 10, 14, 18, 31]))) else (if k≤38942419016 then (if k≤38942419012 then ([0, 5, 7, 10, 14, 18, 29]) else ([0, 5, 7, 10, 14, 18, 26])) else (if k≤38942419024 then ([0, 5, 7, 10, 14, 18, 22]) else ([0, 1, 1, 2, 2, 3, 4])))))

private def rowHeights14Chunk26 (k : ℕ) : List ℤ :=
  if k≤38957885764 then (if k≤38957819472 then (if k≤38957818180 then (if k≤38943334984 then (if k≤38943205444 then ([0, 6, 7, 12, 14, 16, 25]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤38943336514 then ([0, 7, 8, 14, 16, 18, 29]) else ([0, 2, 5, 4, 8, 16, 27]))) else (if k≤38957819460 then (if k≤38957818945 then ([0, 2, 5, 4, 8, 11, 22]) else ([0, 2, 5, 4, 8, 17, 29])) else (if k≤38957819464 then ([0, 2, 5, 4, 8, 17, 30]) else ([0, 2, 5, 4, 8, 17, 26])))) else (if k≤38957821008 then (if k≤38957820994 then (if k≤38957820484 then ([0, 2, 5, 4, 8, 18, 31]) else ([0, 2, 5, 4, 8, 15, 28])) else (if k≤38957820996 then ([0, 2, 5, 4, 8, 15, 25]) else ([0, 2, 5, 4, 8, 15, 22]))) else (if k≤38957884744 then (if k≤38957884740 then ([0, 1, 2, 2, 3, 7, 12]) else ([0, 1, 2, 2, 3, 7, 12])) else (if k≤38957884752 then ([0, 1, 2, 2, 3, 7, 11]) else ([0, 1, 2, 2, 3, 7, 12]))))) else (if k≤38958015810 then (if k≤38958014785 then (if k≤38957950024 then (if k≤38957886529 then ([0, 1, 2, 2, 3, 5, 10]) else ([0, 1, 3, 2, 5, 7, 12])) else (if k≤38957951044 then ([0, 1, 3, 2, 5, 8, 13]) else ([0, 3, 5, 6, 7, 14, 28]))) else (if k≤38958015304 then (if k≤38958015300 then ([0, 3, 5, 6, 7, 18, 31]) else ([0, 3, 5, 6, 7, 18, 30])) else (if k≤38958015312 then ([0, 3, 5, 6, 7, 18, 29]) else ([0, 3, 5, 6, 7, 16, 29])))) else (if k≤38958016834 then (if k≤38958015824 then (if k≤38958015816 then ([0, 3, 5, 6, 7, 16, 26]) else ([0, 3, 5, 6, 7, 16, 25])) else (if k≤38958016065 then ([0, 3, 5, 6, 7, 13, 26]) else ([0, 3, 5, 6, 7, 15, 27]))) else (if k≤38958016848 then (if k≤38958016836 then ([0, 3, 5, 6, 7, 15, 25]) else ([0, 3, 5, 6, 7, 15, 23])) else (if k≤38958017089 then ([0, 3, 5, 6, 7, 12, 24]) else ([0, 3, 5, 6, 7, 10, 20])))))

private def rowHeights14Chunk27 (k : ℕ) : List ℤ :=
  if k≤38958867530 then (if k≤38958147649 then (if k≤38958082114 then (if k≤38958080584 then (if k≤38958018128 then ([0, 3, 5, 6, 7, 14, 21]) else ([0, 3, 7, 6, 11, 19, 32])) else (if k≤38958081096 then ([0, 3, 7, 6, 11, 15, 24]) else ([0, 3, 7, 6, 11, 16, 29]))) else (if k≤38958082120 then (if k≤38958082116 then ([0, 3, 7, 6, 11, 16, 25]) else ([0, 3, 7, 6, 11, 16, 26])) else (if k≤38958145864 then ([0, 1, 2, 2, 3, 6, 10]) else ([0, 1, 2, 2, 3, 4, 8])))) else (if k≤38958867020 then (if k≤38958148688 then (if k≤38958148680 then ([0, 1, 2, 2, 3, 5, 8]) else ([0, 1, 2, 2, 3, 5, 7])) else (if k≤38958866756 then ([0, 2, 3, 4, 4, 8, 13]) else ([0, 4, 7, 8, 10, 16, 33]))) else (if k≤38958867521 then (if k≤38958867028 then ([0, 4, 7, 8, 10, 16, 31]) else ([0, 1, 2, 2, 3, 4, 8])) else (if k≤38958867526 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 9]))))) else (if k≤38958869584 then (if k≤38958867544 then (if k≤38958867538 then (if k≤38958867532 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 8])) else (if k≤38958867540 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 1, 2, 2, 3, 4, 7]))) else (if k≤38958868550 then (if k≤38958868048 then ([0, 5, 8, 10, 11, 20, 29]) else ([0, 1, 2, 2, 3, 4, 9])) else (if k≤38958868564 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 5, 9, 10, 13, 20, 27])))) else (if k≤38958933065 then (if k≤38958932308 then (if k≤38958932300 then ([0, 4, 5, 8, 6, 12, 23]) else ([0, 4, 5, 8, 6, 12, 25])) else (if k≤38958933061 then ([0, 3, 5, 6, 7, 9, 22]) else ([0, 3, 5, 6, 7, 9, 21]))) else (if k≤38958933328 then (if k≤38958933073 then ([0, 3, 5, 6, 7, 9, 20]) else ([0, 5, 6, 10, 7, 15, 23])) else (if k≤38958934085 then ([0, 4, 7, 8, 10, 12, 29]) else ([0, 5, 8, 10, 11, 15, 26])))))

private def rowHeights14Chunk28 (k : ℕ) : List ℤ :=
  if k≤38959064145 then (if k≤38959063380 then (if k≤38959063366 then (if k≤38958999620 then (if k≤38958998600 then ([0, 3, 7, 6, 11, 15, 24]) else ([0, 4, 9, 8, 14, 20, 31])) else (if k≤38959063361 then ([0, 5, 6, 10, 7, 14, 28]) else ([0, 5, 6, 10, 7, 14, 31]))) else (if k≤38959063372 then (if k≤38959063370 then ([0, 5, 6, 10, 7, 14, 27]) else ([0, 5, 6, 10, 7, 14, 26])) else (if k≤38959063378 then ([0, 5, 6, 10, 7, 14, 30]) else ([0, 5, 6, 10, 7, 14, 29])))) else (if k≤38959063633 then (if k≤38959063621 then (if k≤38959063384 then ([0, 5, 6, 10, 7, 14, 25]) else ([0, 5, 7, 10, 9, 13, 32])) else (if k≤38959063625 then ([0, 5, 7, 10, 9, 13, 29]) else ([0, 5, 7, 10, 9, 13, 30]))) else (if k≤38959064131 then (if k≤38959063888 then ([0, 7, 8, 14, 9, 20, 31]) else ([0, 2, 3, 4, 4, 5, 13])) else (if k≤38959064137 then ([0, 2, 3, 4, 4, 5, 11]) else ([0, 2, 3, 4, 4, 5, 11]))))) else (if k≤38959066194 then (if k≤38959065157 then (if k≤38959064664 then (if k≤38959064400 then ([0, 6, 7, 12, 8, 17, 26]) else ([0, 3, 4, 6, 5, 8, 13])) else (if k≤38959065155 then ([0, 5, 8, 10, 11, 12, 31]) else ([0, 5, 8, 10, 11, 12, 28]))) else (if k≤38959065424 then (if k≤38959065169 then ([0, 5, 8, 10, 11, 12, 25]) else ([0, 7, 9, 14, 11, 19, 27])) else (if k≤38959065684 then ([0, 7, 10, 14, 13, 18, 31]) else ([0, 2, 3, 4, 4, 5, 9])))) else (if k≤38959130692 then (if k≤38959129672 then (if k≤38959129160 then ([0, 5, 9, 10, 13, 21, 32]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤38959130690 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤38959130704 then (if k≤38959130696 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 5])) else (if k≤38959194440 then ([0, 5, 7, 10, 9, 18, 26]) else ([0, 4, 7, 8, 10, 13, 21])))))

private def rowHeights14Chunk29 (k : ℕ) : List ℤ :=
  if k≤38960113224 then (if k≤38959981644 then (if k≤38959196248 then (if k≤38959196236 then (if k≤38959196225 then ([0, 5, 9, 10, 13, 16, 32]) else ([0, 5, 9, 10, 13, 16, 29])) else (if k≤38959196244 then ([0, 5, 9, 10, 13, 16, 26]) else ([0, 5, 9, 10, 13, 16, 25]))) else (if k≤38959916104 then (if k≤38959197264 then ([0, 3, 5, 6, 7, 10, 13]) else ([0, 5, 9, 10, 13, 17, 24])) else (if k≤38959917124 then ([0, 6, 11, 12, 16, 20, 29]) else ([0, 5, 8, 10, 11, 14, 24])))) else (if k≤38959983696 then (if k≤38959983684 then (if k≤38959982668 then ([0, 3, 5, 6, 7, 8, 13]) else ([0, 7, 11, 14, 15, 20, 29])) else (if k≤38959983688 then ([0, 7, 11, 14, 15, 20, 26]) else ([0, 7, 11, 14, 15, 20, 25]))) else (if k≤38960112204 then (if k≤38960111944 then ([0, 7, 9, 14, 11, 22, 30]) else ([0, 7, 10, 14, 13, 19, 33])) else (if k≤38960112714 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 8, 11, 16, 14, 23, 30]))))) else (if k≤38960114754 then (if k≤38960113740 then (if k≤38960113734 then (if k≤38960113729 then ([0, 7, 11, 14, 15, 16, 32]) else ([0, 7, 11, 14, 15, 16, 30])) else (if k≤38960113738 then ([0, 7, 11, 14, 15, 16, 27]) else ([0, 7, 11, 14, 15, 16, 23]))) else (if k≤38960114248 then (if k≤38960114244 then ([0, 9, 13, 18, 17, 24, 35]) else ([0, 9, 13, 18, 17, 24, 30])) else (if k≤38960114256 then ([0, 9, 13, 18, 17, 24, 31]) else ([0, 2, 3, 4, 4, 5, 8])))) else (if k≤38974661700 then (if k≤38960114768 then (if k≤38960114760 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤38960244808 then ([0, 7, 12, 14, 17, 20, 26]) else ([0, 3, 4, 6, 9, 14, 24]))) else (if k≤38974792770 then (if k≤38974792260 then ([0, 4, 5, 8, 11, 18, 31]) else ([0, 4, 5, 8, 11, 17, 30])) else (if k≤38974792772 then ([0, 4, 5, 8, 11, 17, 29]) else ([0, 4, 5, 8, 11, 17, 26])))))

private def rowHeights14Chunk30 (k : ℕ) : List ℤ :=
  if k≤39092232516 then (if k≤38975842372 then (if k≤38975841346 then (if k≤38975710276 then (if k≤38974793796 then ([0, 4, 5, 8, 11, 14, 23]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤38975840836 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5]))) else (if k≤38975841352 then (if k≤38975841348 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤38975841360 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 7, 8, 14, 17, 20, 32])))) else (if k≤39076373572 then (if k≤39075455556 then (if k≤39075324996 then ([0, 3, 5, 6, 9, 13, 21]) else ([0, 2, 3, 4, 5, 8, 13])) else (if k≤39075456066 then ([0, 2, 3, 4, 5, 7, 12]) else ([0, 5, 7, 10, 11, 15, 23]))) else (if k≤39076504642 then (if k≤39076504132 then ([0, 7, 9, 14, 13, 19, 29]) else ([0, 3, 4, 6, 6, 8, 13])) else (if k≤39092036676 then ([0, 3, 7, 6, 12, 17, 27]) else ([0, 4, 7, 8, 9, 18, 29]))))) else (if k≤39093150804 then (if k≤39092364356 then (if k≤39092233796 then (if k≤39092233281 then ([0, 4, 7, 8, 9, 11, 22]) else ([0, 4, 7, 8, 9, 16, 25])) else (if k≤39092233808 then ([0, 4, 7, 8, 9, 16, 23]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤39092365380 then (if k≤39092364360 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6])) else (if k≤39093085252 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 5, 9, 10, 12, 15, 24])))) else (if k≤39093281862 then (if k≤39093281364 then (if k≤39093281092 then ([0, 7, 10, 14, 9, 18, 26]) else ([0, 7, 11, 14, 12, 17, 28])) else (if k≤39093281857 then ([0, 3, 5, 6, 6, 7, 14]) else ([0, 3, 5, 6, 6, 7, 13]))) else (if k≤39093281876 then (if k≤39093281874 then ([0, 3, 5, 6, 6, 7, 12]) else ([0, 3, 5, 6, 6, 7, 10])) else (if k≤39093282384 then ([0, 9, 14, 18, 15, 22, 29]) else ([0, 6, 11, 12, 15, 19, 27])))))

private def rowHeights14Chunk31 (k : ℕ) : List ℤ :=
  if k≤39209542726 then (if k≤39094330440 then (if k≤39094199364 then (if k≤39093412944 then (if k≤39093412936 then ([0, 6, 11, 12, 15, 19, 26]) else ([0, 6, 11, 12, 15, 19, 23])) else (if k≤39093413956 then ([0, 7, 13, 14, 18, 22, 31]) else ([0, 4, 7, 8, 9, 11, 15]))) else (if k≤39094330434 then (if k≤39094329924 then ([0, 5, 8, 10, 9, 13, 18]) else ([0, 3, 5, 6, 6, 7, 11])) else (if k≤39094330436 then ([0, 3, 5, 6, 6, 7, 9]) else ([0, 3, 5, 6, 6, 7, 8])))) else (if k≤39209541956 then (if k≤39209476676 then (if k≤39094331460 then ([0, 10, 17, 20, 21, 22, 27]) else ([0, 2, 7, 4, 8, 14, 21])) else (if k≤39209477186 then ([0, 3, 8, 6, 12, 16, 29]) else ([0, 1, 3, 2, 3, 6, 9]))) else (if k≤39209542228 then (if k≤39209542220 then ([0, 2, 5, 4, 6, 10, 21]) else ([0, 2, 5, 4, 6, 10, 19])) else (if k≤39209542721 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 9]))))) else (if k≤39209543764 then (if k≤39209542740 then (if k≤39209542732 then (if k≤39209542730 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 8])) else (if k≤39209542738 then ([0, 1, 2, 2, 3, 4, 8]) else ([0, 1, 2, 2, 3, 4, 7]))) else (if k≤39209543248 then (if k≤39209542744 then ([0, 1, 2, 2, 3, 4, 7]) else ([0, 3, 8, 6, 9, 16, 23])) else (if k≤39209543750 then ([0, 1, 2, 2, 3, 4, 9]) else ([0, 1, 2, 2, 3, 4, 7])))) else (if k≤39209673286 then (if k≤39209673026 then (if k≤39209544784 then ([0, 3, 7, 6, 9, 14, 19]) else ([0, 1, 2, 2, 2, 4, 7])) else (if k≤39209673281 then ([0, 4, 7, 8, 9, 14, 28]) else ([0, 4, 7, 8, 9, 14, 31]))) else (if k≤39209673292 then (if k≤39209673290 then ([0, 4, 7, 8, 9, 14, 30]) else ([0, 4, 7, 8, 9, 14, 27])) else (if k≤39209673298 then ([0, 4, 7, 8, 9, 14, 29]) else ([0, 4, 7, 8, 9, 14, 26])))))

private def rowHeights14Chunk32 (k : ℕ) : List ℤ :=
  if k≤39210591316 then (if k≤39209804360 then (if k≤39209674320 then (if k≤39209673802 then (if k≤39209673304 then ([0, 4, 7, 8, 9, 14, 25]) else ([0, 5, 8, 10, 12, 16, 33])) else (if k≤39209673810 then ([0, 5, 8, 10, 12, 16, 31]) else ([0, 6, 11, 12, 13, 22, 31]))) else (if k≤39209674834 then (if k≤39209674822 then ([0, 2, 3, 4, 5, 6, 13]) else ([0, 2, 3, 4, 5, 6, 11])) else (if k≤39209675344 then ([0, 5, 9, 10, 11, 18, 25]) else ([0, 4, 9, 8, 11, 18, 28])))) else (if k≤39209805896 then (if k≤39209805890 then (if k≤39209804872 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 7])) else (if k≤39209805892 then ([0, 1, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤39210590804 then (if k≤39209805904 then ([0, 1, 2, 2, 3, 4, 5]) else ([0, 2, 3, 4, 4, 6, 11])) else (if k≤39210591314 then ([0, 4, 6, 8, 9, 12, 23]) else ([0, 4, 6, 8, 9, 12, 21]))))) else (if k≤39226253636 then (if k≤39210721876 then (if k≤39210592340 then (if k≤39210591320 then ([0, 4, 6, 8, 9, 12, 19]) else ([0, 2, 3, 4, 5, 6, 10])) else (if k≤39210721874 then ([0, 6, 8, 12, 11, 16, 31]) else ([0, 6, 8, 12, 11, 16, 29]))) else (if k≤39210722386 then (if k≤39210721880 then ([0, 6, 8, 12, 11, 16, 25]) else ([0, 3, 4, 6, 6, 8, 15])) else (if k≤39210723410 then ([0, 3, 4, 6, 7, 8, 14]) else ([0, 2, 9, 4, 8, 16, 23])))) else (if k≤39226254406 then (if k≤39226253908 then (if k≤39226253900 then ([0, 1, 4, 2, 4, 7, 15]) else ([0, 1, 4, 2, 4, 7, 13])) else (if k≤39226254401 then ([0, 1, 3, 2, 4, 5, 10]) else ([0, 1, 3, 2, 4, 5, 11]))) else (if k≤39226254412 then (if k≤39226254410 then ([0, 1, 3, 2, 4, 5, 12]) else ([0, 1, 3, 2, 4, 5, 10])) else (if k≤39226254418 then ([0, 1, 3, 2, 4, 5, 10]) else ([0, 1, 3, 2, 4, 5, 8])))))

private def rowHeights14Chunk33 (k : ℕ) : List ℤ :=
  if k≤39226450241 then (if k≤39226319941 then (if k≤39226255444 then (if k≤39226254928 then (if k≤39226254424 then ([0, 1, 3, 2, 4, 5, 9]) else ([0, 1, 4, 2, 4, 7, 10])) else (if k≤39226255430 then ([0, 2, 7, 4, 8, 12, 27]) else ([0, 2, 7, 4, 8, 12, 21]))) else (if k≤39226319180 then (if k≤39226256464 then ([0, 3, 11, 6, 12, 19, 26]) else ([0, 2, 7, 4, 6, 12, 25])) else (if k≤39226319188 then ([0, 2, 7, 4, 6, 12, 23]) else ([0, 3, 7, 6, 9, 11, 26])))) else (if k≤39226320965 then (if k≤39226319953 then (if k≤39226319945 then ([0, 3, 7, 6, 9, 11, 27]) else ([0, 3, 7, 6, 9, 11, 24])) else (if k≤39226320208 then ([0, 3, 10, 6, 9, 17, 25]) else ([0, 2, 5, 4, 6, 8, 19]))) else (if k≤39226385480 then (if k≤39226322004 then ([0, 3, 8, 6, 9, 13, 22]) else ([0, 3, 11, 6, 15, 19, 32])) else (if k≤39226386500 then ([0, 2, 9, 4, 10, 16, 23]) else ([0, 4, 9, 8, 7, 14, 28]))))) else (if k≤39226450505 then (if k≤39226450258 then (if k≤39226450250 then (if k≤39226450246 then ([0, 4, 9, 8, 7, 14, 29]) else ([0, 4, 9, 8, 7, 14, 30])) else (if k≤39226450252 then ([0, 4, 9, 8, 7, 14, 25]) else ([0, 4, 9, 8, 7, 14, 31]))) else (if k≤39226450264 then (if k≤39226450260 then ([0, 4, 9, 8, 7, 14, 26]) else ([0, 4, 9, 8, 7, 14, 27])) else (if k≤39226450501 then ([0, 1, 2, 2, 2, 3, 7]) else ([0, 1, 2, 2, 2, 3, 7])))) else (if k≤39226451017 then (if k≤39226450768 then (if k≤39226450513 then ([0, 1, 2, 2, 2, 3, 7]) else ([0, 5, 12, 10, 8, 19, 30])) else (if k≤39226451011 then ([0, 5, 9, 10, 11, 13, 34]) else ([0, 5, 9, 10, 11, 13, 29]))) else (if k≤39226451280 then (if k≤39226451025 then ([0, 5, 9, 10, 11, 13, 28]) else ([0, 6, 13, 12, 11, 20, 29])) else (if k≤39226451544 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 4, 7, 8, 9, 10, 26])))))

private def rowHeights14Chunk34 (k : ℕ) : List ℤ :=
  if k≤39226583124 then (if k≤39226517570 then (if k≤39226452564 then (if k≤39226452049 then (if k≤39226452037 then ([0, 4, 7, 8, 9, 10, 23]) else ([0, 4, 7, 8, 9, 10, 21])) else (if k≤39226452304 then ([0, 5, 11, 10, 9, 17, 25]) else ([0, 1, 2, 2, 2, 3, 5]))) else (if k≤39226516040 then (if k≤39226453074 then ([0, 6, 11, 12, 13, 16, 29]) else ([0, 1, 3, 2, 3, 5, 8])) else (if k≤39226516552 then ([0, 5, 13, 10, 17, 21, 32]) else ([0, 4, 11, 8, 13, 18, 32])))) else (if k≤39226581320 then (if k≤39226517576 then (if k≤39226517572 then ([0, 4, 11, 8, 13, 18, 25]) else ([0, 4, 11, 8, 13, 18, 28])) else (if k≤39226517584 then ([0, 4, 11, 8, 13, 18, 23]) else ([0, 4, 11, 8, 9, 18, 28]))) else (if k≤39226583105 then (if k≤39226582104 then ([0, 5, 11, 10, 14, 17, 27]) else ([0, 4, 9, 8, 11, 14, 28])) else (if k≤39226583116 then ([0, 4, 9, 8, 11, 14, 25]) else ([0, 4, 9, 8, 11, 14, 22]))))) else (if k≤39227367764 then (if k≤39227302994 then (if k≤39226584144 then (if k≤39226583128 then ([0, 4, 9, 8, 11, 14, 23]) else ([0, 3, 7, 6, 8, 11, 14])) else (if k≤39227302484 then ([0, 2, 5, 4, 5, 8, 14]) else ([0, 4, 10, 8, 13, 16, 31]))) else (if k≤39227303000 then (if k≤39227302996 then ([0, 4, 10, 8, 13, 16, 25]) else ([0, 4, 10, 8, 13, 16, 27])) else (if k≤39227304020 then ([0, 2, 5, 4, 6, 8, 13]) else ([0, 2, 4, 4, 3, 6, 11])))) else (if k≤39227498836 then (if k≤39227368540 then (if k≤39227368529 then ([0, 2, 4, 4, 5, 6, 13]) else ([0, 2, 4, 4, 5, 6, 11])) else (if k≤39227498834 then ([0, 6, 10, 12, 7, 14, 29]) else ([0, 6, 10, 12, 7, 14, 25]))) else (if k≤39227499089 then (if k≤39227498840 then ([0, 6, 10, 12, 7, 14, 23]) else ([0, 3, 5, 6, 5, 7, 16])) else (if k≤39227499100 then ([0, 3, 5, 6, 5, 7, 12]) else ([0, 3, 5, 6, 6, 7, 15])))))

private def rowHeights14Chunk35 (k : ℕ) : List ℤ :=
  if k≤39228549194 then (if k≤39228417112 then (if k≤39227630680 then (if k≤39227500625 then (if k≤39227499610 then ([0, 3, 5, 6, 6, 7, 13]) else ([0, 6, 10, 12, 13, 14, 29])) else (if k≤39227500630 then ([0, 6, 10, 12, 13, 14, 27]) else ([0, 2, 4, 4, 5, 6, 9]))) else (if k≤39227631704 then (if k≤39227631700 then ([0, 2, 4, 4, 5, 6, 9]) else ([0, 2, 4, 4, 5, 6, 9])) else (if k≤39228417100 then ([0, 7, 13, 14, 16, 19, 30]) else ([0, 7, 13, 14, 16, 19, 27])))) else (if k≤39228547672 then (if k≤39228418132 then (if k≤39228418124 then ([0, 6, 11, 12, 14, 16, 25]) else ([0, 6, 11, 12, 14, 16, 23])) else (if k≤39228547660 then ([0, 4, 7, 8, 7, 10, 15]) else ([0, 4, 7, 8, 7, 10, 15]))) else (if k≤39228548184 then (if k≤39228548170 then ([0, 3, 5, 6, 6, 7, 12]) else ([0, 3, 5, 6, 6, 7, 9])) else (if k≤39228549190 then ([0, 8, 13, 16, 17, 18, 33]) else ([0, 8, 13, 16, 17, 18, 30]))))) else (if k≤39243228228 then (if k≤39228549208 then (if k≤39228549202 then (if k≤39228549196 then ([0, 8, 13, 16, 17, 18, 25]) else ([0, 8, 13, 16, 17, 18, 29])) else (if k≤39228549204 then ([0, 8, 13, 16, 17, 18, 24]) else ([0, 8, 13, 16, 17, 18, 21]))) else (if k≤39243227716 then (if k≤39243097156 then ([0, 4, 7, 8, 12, 17, 27]) else ([0, 5, 8, 10, 12, 19, 30])) else (if k≤39243228226 then ([0, 2, 3, 4, 5, 7, 12]) else ([0, 2, 3, 4, 5, 7, 11])))) else (if k≤39343760452 then (if k≤39243228240 then (if k≤39243228232 then ([0, 2, 3, 4, 5, 7, 10]) else ([0, 2, 3, 4, 5, 7, 9])) else (if k≤39243229252 then ([0, 5, 7, 10, 13, 16, 25]) else ([0, 1, 2, 2, 3, 4, 6]))) else (if k≤39343891522 then (if k≤39343891012 then ([0, 5, 9, 10, 11, 17, 25]) else ([0, 3, 5, 6, 7, 9, 15])) else (if k≤39360472132 then ([0, 4, 11, 8, 16, 21, 31]) else ([0, 4, 9, 8, 12, 15, 24])))))

private def rowHeights14Chunk36 (k : ℕ) : List ℤ :=
  if k≤39477978180 then (if k≤39360799812 then (if k≤39360668742 then (if k≤39360668244 then (if k≤39360667972 then ([0, 5, 11, 10, 9, 18, 25]) else ([0, 1, 2, 2, 2, 3, 5])) else (if k≤39360668737 then ([0, 6, 11, 12, 13, 15, 30]) else ([0, 6, 11, 12, 13, 15, 28]))) else (if k≤39360668756 then (if k≤39360668754 then ([0, 6, 11, 12, 13, 15, 26]) else ([0, 6, 11, 12, 13, 15, 21])) else (if k≤39360669264 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 6, 13, 12, 17, 21, 29])))) else (if k≤39361586260 then (if k≤39360799824 then (if k≤39360799816 then ([0, 6, 13, 12, 17, 21, 30]) else ([0, 6, 13, 12, 17, 21, 25])) else (if k≤39360800836 then ([0, 5, 11, 10, 14, 18, 25]) else ([0, 2, 4, 4, 5, 6, 9]))) else (if k≤39361717330 then (if k≤39361716820 then ([0, 8, 14, 16, 13, 18, 27]) else ([0, 4, 7, 8, 8, 9, 15])) else (if k≤39361717332 then ([0, 4, 7, 8, 8, 9, 12]) else ([0, 4, 9, 8, 12, 15, 21]))))) else (if k≤39494886465 then (if k≤39494755404 then (if k≤39478109250 then (if k≤39478108740 then ([0, 6, 11, 12, 13, 20, 29]) else ([0, 7, 12, 14, 16, 20, 33])) else (if k≤39494689860 then ([0, 4, 13, 8, 16, 19, 25]) else ([0, 2, 5, 4, 6, 7, 12]))) else (if k≤39494885700 then (if k≤39494757444 then ([0, 4, 11, 8, 12, 17, 23]) else ([0, 6, 13, 12, 11, 22, 31])) else (if k≤39494885964 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 7, 13, 14, 15, 17, 34])))) else (if k≤39494886980 then (if k≤39494886474 then (if k≤39494886470 then ([0, 7, 13, 14, 15, 17, 31]) else ([0, 7, 13, 14, 15, 17, 30])) else (if k≤39494886476 then ([0, 7, 13, 14, 15, 17, 24]) else ([0, 1, 2, 2, 2, 3, 4]))) else (if k≤39494886992 then (if k≤39494886984 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤39494887494 then ([0, 6, 11, 12, 13, 14, 25]) else ([0, 1, 2, 2, 2, 3, 4])))))

private def rowHeights14Chunk37 (k : ℕ) : List ℤ :=
  if k≤39495936070 then (if k≤39495934540 then (if k≤39495017544 then (if k≤39494888516 then (if k≤39494888514 then ([0, 8, 15, 16, 17, 20, 32]) else ([0, 8, 15, 16, 17, 20, 25])) else (if k≤39494888528 then ([0, 8, 15, 16, 17, 20, 23]) else ([0, 7, 16, 14, 19, 22, 30]))) else (if k≤39495803980 then (if k≤39495018564 then ([0, 3, 7, 6, 8, 10, 13]) else ([0, 5, 11, 10, 13, 15, 24])) else (if k≤39495803988 then ([0, 5, 11, 10, 13, 15, 21]) else ([0, 3, 5, 6, 5, 7, 10])))) else (if k≤39495935052 then (if k≤39495935046 then (if k≤39495934548 then ([0, 3, 5, 6, 5, 7, 11]) else ([0, 4, 7, 8, 8, 9, 16])) else (if k≤39495935050 then ([0, 4, 7, 8, 8, 9, 15]) else ([0, 4, 7, 8, 8, 9, 12]))) else (if k≤39495935060 then (if k≤39495935058 then ([0, 4, 7, 8, 8, 9, 15]) else ([0, 4, 7, 8, 8, 9, 12])) else (if k≤39495935064 then ([0, 4, 7, 8, 8, 9, 11]) else ([0, 9, 16, 18, 19, 20, 35]))))) else (if k≤55987806800 then (if k≤55986758212 then (if k≤39629104196 then (if k≤39495936084 then ([0, 9, 16, 18, 19, 20, 25]) else ([0, 8, 15, 16, 17, 19, 23])) else (if k≤55986758210 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 3, 5, 9]))) else (if k≤55986758722 then (if k≤55986758224 then ([0, 1, 1, 2, 3, 5, 7]) else ([0, 1, 1, 2, 3, 5, 9])) else (if k≤55986889282 then ([0, 1, 1, 2, 3, 5, 9]) else ([0, 1, 1, 2, 2, 3, 4])))) else (if k≤56003470402 then (if k≤56003469892 then (if k≤56003469890 then ([0, 3, 4, 5, 10, 17, 31]) else ([0, 3, 4, 5, 10, 17, 30])) else (if k≤56003469904 then ([0, 3, 4, 5, 10, 17, 24]) else ([0, 3, 4, 5, 10, 16, 29]))) else (if k≤56003535172 then (if k≤56003535170 then ([0, 3, 4, 5, 7, 14, 25]) else ([0, 3, 4, 5, 7, 14, 24])) else (if k≤56003535184 then ([0, 3, 4, 5, 7, 14, 21]) else ([0, 3, 4, 5, 7, 11, 22])))))

private def rowHeights14Chunk38 (k : ℕ) : List ℤ :=
  if k≤56005632580 then (if k≤56003799120 then (if k≤56003666497 then (if k≤56003536464 then (if k≤56003535937 then ([0, 3, 4, 5, 7, 10, 20]) else ([0, 3, 4, 5, 7, 14, 21])) else (if k≤56003666242 then ([0, 3, 4, 5, 6, 12, 21]) else ([0, 3, 4, 5, 6, 9, 18]))) else (if k≤56003797584 then (if k≤56003797576 then ([0, 3, 4, 5, 8, 13, 21]) else ([0, 3, 4, 5, 8, 13, 18])) else (if k≤56003799106 then ([0, 3, 4, 5, 8, 11, 19]) else ([0, 3, 4, 5, 8, 11, 14])))) else (if k≤56004584530 then (if k≤56004583760 then (if k≤56004518480 then ([0, 6, 8, 10, 13, 20, 27]) else ([0, 6, 8, 10, 7, 14, 21])) else (if k≤56004584020 then ([0, 3, 4, 5, 5, 7, 12]) else ([0, 6, 8, 10, 11, 14, 25]))) else (if k≤56004846160 then (if k≤56004715090 then ([0, 6, 8, 10, 9, 12, 21]) else ([0, 6, 8, 10, 11, 16, 21])) else (if k≤56004847696 then ([0, 6, 8, 10, 13, 16, 19]) else ([0, 3, 4, 5, 5, 7, 10]))))) else (if k≤56005634128 then (if k≤56005633096 then (if k≤56005632592 then (if k≤56005632584 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 3, 4, 5, 5, 7, 9])) else (if k≤56005633090 then ([0, 9, 12, 15, 16, 20, 31]) else ([0, 9, 12, 15, 16, 20, 25]))) else (if k≤56005634114 then (if k≤56005633104 then ([0, 9, 12, 15, 16, 20, 24]) else ([0, 9, 12, 15, 17, 19, 29])) else (if k≤56005634116 then ([0, 9, 12, 15, 17, 19, 26]) else ([0, 9, 12, 15, 17, 19, 21])))) else (if k≤56005765186 then (if k≤56005763656 then (if k≤56005763650 then ([0, 9, 12, 15, 14, 19, 29]) else ([0, 9, 12, 15, 14, 19, 23])) else (if k≤56005763664 then ([0, 9, 12, 15, 14, 19, 24]) else ([0, 9, 12, 15, 16, 17, 25]))) else (if k≤56120975940 then (if k≤56120975938 then ([0, 4, 5, 7, 10, 16, 28]) else ([0, 4, 5, 7, 10, 16, 27])) else (if k≤56120975944 then ([0, 4, 5, 7, 10, 16, 25]) else ([0, 4, 5, 7, 10, 15, 26])))))

private def rowHeights14Chunk39 (k : ℕ) : List ℤ :=
  if k≤56137752900 then (if k≤56122026050 then (if k≤56122024516 then (if k≤56121107010 then (if k≤56120977474 then ([0, 4, 5, 7, 10, 13, 22]) else ([0, 5, 6, 9, 12, 19, 33])) else (if k≤56122024514 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5]))) else (if k≤56122024528 then (if k≤56122024520 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤56122025026 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 7, 8, 13, 16, 19, 31])))) else (if k≤56137687624 then (if k≤56137687618 then (if k≤56122155586 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 4, 7, 5, 10, 16, 28])) else (if k≤56137687620 then ([0, 4, 7, 5, 10, 16, 25]) else ([0, 4, 7, 5, 10, 16, 27]))) else (if k≤56137689154 then (if k≤56137688130 then ([0, 4, 7, 5, 10, 13, 22]) else ([0, 4, 7, 5, 10, 15, 26])) else (if k≤56137752898 then ([0, 2, 3, 3, 4, 8, 14]) else ([0, 2, 3, 3, 4, 8, 13]))))) else (if k≤56137755216 then (if k≤56137754184 then (if k≤56137753153 then (if k≤56137752904 then ([0, 2, 3, 3, 4, 8, 13]) else ([0, 2, 3, 3, 4, 6, 12])) else (if k≤56137753665 then ([0, 2, 3, 3, 4, 5, 10]) else ([0, 2, 3, 3, 4, 7, 11]))) else (if k≤56137754689 then (if k≤56137754192 then ([0, 2, 3, 3, 4, 7, 10]) else ([0, 2, 3, 3, 4, 5, 10])) else (if k≤56137755204 then ([0, 2, 3, 3, 4, 7, 11]) else ([0, 2, 3, 3, 4, 7, 10])))) else (if k≤56137884225 then (if k≤56137755728 then (if k≤56137755714 then ([0, 2, 3, 3, 4, 6, 10]) else ([0, 2, 3, 3, 4, 6, 8])) else (if k≤56137883970 then ([0, 5, 7, 8, 9, 18, 31]) else ([0, 5, 7, 8, 9, 13, 26]))) else (if k≤56137886288 then (if k≤56137886274 then ([0, 5, 7, 8, 9, 14, 23]) else ([0, 5, 7, 8, 9, 14, 19])) else (if k≤56138015304 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 5, 8])))))

private def rowHeights14Chunk40 (k : ℕ) : List ℤ :=
  if k≤56138802241 then (if k≤56138801474 then (if k≤56138736200 then (if k≤56138736194 then (if k≤56138016840 then ([0, 2, 3, 3, 4, 5, 7]) else ([0, 2, 3, 3, 4, 6, 10])) else (if k≤56138736196 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 6, 9]))) else (if k≤56138736706 then (if k≤56138736208 then ([0, 2, 3, 3, 4, 6, 8]) else ([0, 5, 8, 7, 11, 14, 23])) else (if k≤56138737730 then ([0, 7, 11, 10, 15, 20, 33]) else ([0, 6, 7, 11, 8, 16, 26])))) else (if k≤56138801729 then (if k≤56138801480 then (if k≤56138801476 then ([0, 6, 7, 11, 8, 16, 25]) else ([0, 6, 7, 11, 8, 16, 21])) else (if k≤56138801488 then ([0, 6, 7, 11, 8, 16, 24]) else ([0, 3, 4, 5, 5, 7, 14]))) else (if k≤56138801748 then (if k≤56138801740 then ([0, 3, 4, 5, 5, 7, 12]) else ([0, 3, 4, 5, 5, 7, 12])) else (if k≤56138801752 then ([0, 3, 4, 5, 5, 7, 11]) else ([0, 5, 7, 8, 9, 11, 22]))))) else (if k≤56138803284 then (if k≤56138802768 then (if k≤56138802258 then (if k≤56138802250 then ([0, 5, 7, 8, 9, 11, 20]) else ([0, 5, 7, 8, 9, 11, 19])) else (if k≤56138802264 then ([0, 5, 7, 8, 9, 11, 16]) else ([0, 7, 9, 12, 11, 17, 23]))) else (if k≤56138803270 then (if k≤56138803265 then ([0, 7, 10, 11, 13, 15, 30]) else ([0, 7, 10, 11, 13, 15, 28])) else (if k≤56138803282 then ([0, 7, 10, 11, 13, 15, 25]) else ([0, 7, 10, 11, 13, 15, 22])))) else (if k≤56138932801 then (if k≤56138804304 then (if k≤56138803792 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 8, 11, 13, 14, 18, 22])) else (if k≤56138932546 then ([0, 7, 8, 13, 9, 18, 29]) else ([0, 7, 9, 12, 11, 15, 30]))) else (if k≤56138932818 then (if k≤56138932810 then ([0, 7, 9, 12, 11, 15, 26]) else ([0, 7, 9, 12, 11, 15, 27])) else (if k≤56138932824 then ([0, 7, 9, 12, 11, 15, 22]) else ([0, 8, 11, 13, 14, 15, 23])))))

private def rowHeights14Chunk41 (k : ℕ) : List ℤ :=
  if k≤56272101954 then (if k≤56139851842 then (if k≤56139065416 then (if k≤56139063880 then (if k≤56138934864 then ([0, 10, 13, 17, 16, 21, 26]) else ([0, 8, 11, 13, 14, 20, 27])) else (if k≤56139065410 then ([0, 9, 13, 14, 17, 20, 31]) else ([0, 9, 13, 14, 17, 20, 26]))) else (if k≤56139850312 then (if k≤56139065424 then ([0, 9, 13, 14, 17, 20, 23]) else ([0, 3, 4, 5, 5, 7, 9])) else (if k≤56139850824 then ([0, 8, 11, 13, 14, 17, 21]) else ([0, 5, 7, 8, 9, 10, 15])))) else (if k≤56139982914 then (if k≤56139851848 then (if k≤56139851844 then ([0, 5, 7, 8, 9, 10, 13]) else ([0, 5, 7, 8, 9, 10, 12])) else (if k≤56139981384 then ([0, 10, 13, 17, 16, 22, 27]) else ([0, 11, 15, 18, 19, 20, 29]))) else (if k≤56271971394 then (if k≤56271970884 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 5, 8])) else (if k≤56271971396 then ([0, 2, 3, 3, 4, 5, 7]) else ([0, 7, 10, 11, 12, 17, 27]))))) else (if k≤56273150532 then (if k≤56273019970 then (if k≤56272102466 then (if k≤56272101956 then ([0, 7, 10, 11, 12, 17, 24]) else ([0, 7, 10, 11, 12, 14, 21])) else (if k≤56273019460 then ([0, 5, 7, 8, 8, 11, 15]) else ([0, 9, 13, 14, 16, 19, 29]))) else (if k≤56273019984 then (if k≤56273019972 then ([0, 9, 13, 14, 16, 19, 25]) else ([0, 9, 13, 14, 16, 19, 22])) else (if k≤56273150530 then ([0, 11, 15, 18, 16, 21, 31]) else ([0, 11, 15, 18, 16, 21, 27])))) else (if k≤56389411396 then (if k≤56273151042 then (if k≤56273150544 then ([0, 11, 15, 18, 16, 21, 26]) else ([0, 5, 7, 8, 8, 9, 13])) else (if k≤56389411394 then ([0, 2, 3, 3, 4, 6, 10]) else ([0, 2, 3, 3, 4, 6, 9]))) else (if k≤56389411408 then (if k≤56389411400 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 6, 8])) else (if k≤56389411906 then ([0, 7, 10, 11, 15, 20, 33]) else ([0, 5, 7, 8, 11, 14, 23])))))

private def rowHeights14Chunk42 (k : ℕ) : List ℤ :=
  if k≤56406189121 then (if k≤56406188354 then (if k≤56406123080 then (if k≤56406123074 then (if k≤56389542466 then ([0, 8, 11, 13, 15, 22, 36]) else ([0, 1, 2, 1, 2, 3, 5])) else (if k≤56406123076 then ([0, 1, 2, 1, 2, 3, 4]) else ([0, 1, 2, 1, 2, 3, 5]))) else (if k≤56406123586 then (if k≤56406123088 then ([0, 1, 2, 1, 2, 3, 4]) else ([0, 7, 13, 8, 16, 19, 31])) else (if k≤56406124610 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 6, 11, 7, 8, 16, 26])))) else (if k≤56406188609 then (if k≤56406188360 then (if k≤56406188356 then ([0, 6, 11, 7, 8, 16, 21]) else ([0, 6, 11, 7, 8, 16, 25])) else (if k≤56406188368 then ([0, 6, 11, 7, 8, 16, 24]) else ([0, 3, 5, 4, 5, 7, 14]))) else (if k≤56406188628 then (if k≤56406188620 then ([0, 3, 5, 4, 5, 7, 12]) else ([0, 3, 5, 4, 5, 7, 11])) else (if k≤56406188632 then ([0, 3, 5, 4, 5, 7, 12]) else ([0, 7, 11, 10, 13, 15, 30]))))) else (if k≤56406190164 then (if k≤56406189648 then (if k≤56406189138 then (if k≤56406189130 then ([0, 7, 11, 10, 13, 15, 28]) else ([0, 7, 11, 10, 13, 15, 25])) else (if k≤56406189144 then ([0, 7, 11, 10, 13, 15, 22]) else ([0, 3, 5, 4, 5, 7, 9]))) else (if k≤56406190150 then (if k≤56406190145 then ([0, 5, 8, 7, 9, 11, 22]) else ([0, 5, 8, 7, 9, 11, 20])) else (if k≤56406190162 then ([0, 5, 8, 7, 9, 11, 19]) else ([0, 5, 8, 7, 9, 11, 16])))) else (if k≤56406319681 then (if k≤56406191184 then (if k≤56406190672 then ([0, 7, 12, 9, 11, 17, 23]) else ([0, 8, 13, 11, 14, 18, 22])) else (if k≤56406319426 then ([0, 8, 13, 11, 9, 18, 28]) else ([0, 2, 3, 3, 3, 4, 8]))) else (if k≤56406319698 then (if k≤56406319690 then ([0, 2, 3, 3, 3, 4, 7]) else ([0, 2, 3, 3, 3, 4, 7])) else (if k≤56406319704 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 7, 10, 11, 12, 13, 20])))))

private def rowHeights14Chunk43 (k : ℕ) : List ℤ :=
  if k≤56540406850 then (if k≤56407237714 then (if k≤56406452296 then (if k≤56406450760 then (if k≤56406321744 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 5, 8, 7, 8, 11, 15])) else (if k≤56406452290 then ([0, 9, 14, 13, 16, 19, 29]) else ([0, 9, 14, 13, 16, 19, 25]))) else (if k≤56407237204 then (if k≤56406452304 then ([0, 9, 14, 13, 16, 19, 22]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤56407237208 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 4, 6, 6, 7, 8, 13])))) else (if k≤56407368274 then (if k≤56407238738 then (if k≤56407237720 then ([0, 4, 6, 6, 7, 8, 11]) else ([0, 4, 6, 6, 7, 8, 13])) else (if k≤56407238740 then ([0, 4, 6, 6, 7, 8, 11]) else ([0, 5, 7, 8, 7, 9, 15]))) else (if k≤56407369810 then (if k≤56407368280 then ([0, 5, 7, 8, 7, 9, 12]) else ([0, 10, 14, 16, 17, 18, 27])) else (if k≤56540406340 then ([0, 8, 13, 11, 14, 20, 27]) else ([0, 9, 14, 13, 17, 20, 31]))))) else (if k≤56674624578 then (if k≤56540537412 then (if k≤56540406864 then (if k≤56540406852 then ([0, 9, 14, 13, 17, 20, 26]) else ([0, 9, 14, 13, 17, 20, 23])) else (if k≤56540537410 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 5]))) else (if k≤56540537922 then (if k≤56540537424 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 11, 16, 17, 18, 20, 29])) else (if k≤56674624068 then ([0, 3, 5, 4, 5, 7, 9]) else ([0, 5, 8, 7, 9, 10, 15])))) else (if k≤56674755138 then (if k≤56674624584 then (if k≤56674624580 then ([0, 5, 8, 7, 9, 10, 12]) else ([0, 5, 8, 7, 9, 10, 13])) else (if k≤56674625604 then ([0, 8, 13, 11, 14, 17, 21]) else ([0, 2, 3, 3, 3, 4, 6]))) else (if k≤56674755144 then (if k≤56674755140 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 2, 3, 3, 3, 4, 5])) else (if k≤56674755650 then ([0, 13, 19, 20, 21, 23, 33]) else ([0, 11, 16, 17, 18, 19, 27])))))

private def rowHeights14Chunk44 (k : ℕ) : List ℤ :=
  if k≤73166759504 then (if k≤73166629444 then (if k≤73166627905 then (if k≤73166562370 then (if k≤73166561860 then ([0, 2, 1, 2, 4, 6, 11]) else ([0, 2, 1, 2, 4, 7, 12])) else (if k≤73166627140 then ([0, 4, 3, 6, 8, 16, 29]) else ([0, 4, 3, 6, 8, 13, 26]))) else (if k≤73166628424 then (if k≤73166628420 then ([0, 4, 3, 6, 8, 17, 31]) else ([0, 4, 3, 6, 8, 17, 28])) else (if k≤73166628432 then ([0, 4, 3, 6, 8, 17, 26]) else ([0, 4, 3, 6, 8, 14, 25])))) else (if k≤73166758210 then (if k≤73166629956 then (if k≤73166629954 then ([0, 4, 3, 6, 8, 15, 26]) else ([0, 4, 3, 6, 8, 15, 27])) else (if k≤73166629968 then ([0, 4, 3, 6, 8, 15, 22]) else ([0, 3, 2, 4, 6, 12, 21]))) else (if k≤73166759490 then (if k≤73166758465 then ([0, 3, 2, 4, 6, 9, 18]) else ([0, 3, 2, 4, 6, 13, 23])) else (if k≤73166759496 then ([0, 3, 2, 4, 6, 13, 22]) else ([0, 3, 2, 4, 6, 13, 20]))))) else (if k≤73166891076 then (if k≤73166761026 then (if k≤73166760516 then (if k≤73166760514 then ([0, 3, 2, 4, 6, 11, 19]) else ([0, 3, 2, 4, 6, 11, 20])) else (if k≤73166760528 then ([0, 3, 2, 4, 6, 11, 16]) else ([0, 3, 2, 4, 6, 12, 21]))) else (if k≤73166890056 then (if k≤73166889544 then ([0, 5, 3, 6, 10, 15, 24]) else ([0, 5, 3, 6, 10, 17, 28])) else (if k≤73166891074 then ([0, 5, 3, 6, 10, 14, 23]) else ([0, 5, 3, 6, 10, 14, 25])))) else (if k≤73167675716 then (if k≤73167610436 then (if k≤73166891080 then ([0, 5, 3, 6, 10, 14, 22]) else ([0, 4, 3, 6, 8, 12, 21])) else (if k≤73167610946 then ([0, 5, 4, 8, 10, 16, 27]) else ([0, 4, 5, 10, 8, 16, 27]))) else (if k≤73167675988 then (if k≤73167675980 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73167676481 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 7])))))

private def rowHeights14Chunk45 (k : ℕ) : List ℤ :=
  if k≤73167807060 then (if k≤73167677524 then (if k≤73167676500 then (if k≤73167676492 then (if k≤73167676490 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73167676498 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6]))) else (if k≤73167677008 then (if k≤73167676504 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 5, 6, 12, 10, 19, 28])) else (if k≤73167677510 then ([0, 6, 5, 10, 12, 14, 31]) else ([0, 6, 5, 10, 12, 14, 25])))) else (if k≤73167807046 then (if k≤73167806786 then (if k≤73167678544 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 3, 4, 8, 6, 12, 21])) else (if k≤73167807041 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 7]))) else (if k≤73167807052 then (if k≤73167807050 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73167807058 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6]))))) else (if k≤73167938120 then (if k≤73167808080 then (if k≤73167807562 then (if k≤73167807064 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73167807570 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 4, 5, 10, 8, 15, 22]))) else (if k≤73167808594 then (if k≤73167808582 then ([0, 5, 4, 8, 10, 12, 27]) else ([0, 5, 4, 8, 10, 12, 21])) else (if k≤73167809104 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 5, 4, 8, 10, 15, 22])))) else (if k≤73167939656 then (if k≤73167939650 then (if k≤73167938632 then ([0, 6, 5, 10, 12, 19, 28]) else ([0, 7, 5, 10, 14, 18, 29])) else (if k≤73167939652 then ([0, 7, 5, 10, 14, 18, 31]) else ([0, 7, 5, 10, 14, 18, 26]))) else (if k≤73168725064 then (if k≤73167939664 then ([0, 7, 5, 10, 14, 18, 22]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤73168726084 then ([0, 8, 7, 14, 16, 18, 29]) else ([0, 1, 1, 2, 2, 3, 4])))))

private def rowHeights14Chunk46 (k : ℕ) : List ℤ :=
  if k≤73183470664 then (if k≤73183341634 then (if k≤73183340100 then (if k≤73183338820 then (if k≤73168857154 then ([0, 7, 6, 12, 14, 16, 25]) else ([0, 1, 1, 1, 2, 4, 7])) else (if k≤73183339585 then ([0, 1, 1, 1, 2, 3, 6]) else ([0, 1, 1, 1, 2, 4, 7]))) else (if k≤73183340112 then (if k≤73183340104 then ([0, 1, 1, 1, 2, 4, 7]) else ([0, 1, 1, 1, 2, 4, 6])) else (if k≤73183341124 then ([0, 1, 1, 1, 2, 4, 7]) else ([0, 1, 1, 1, 2, 4, 7])))) else (if k≤73183405384 then (if k≤73183341648 then (if k≤73183341636 then ([0, 1, 1, 1, 2, 4, 7]) else ([0, 1, 1, 1, 2, 4, 6])) else (if k≤73183405380 then ([0, 4, 5, 6, 8, 19, 33]) else ([0, 4, 5, 6, 8, 19, 32]))) else (if k≤73183406404 then (if k≤73183405392 then ([0, 4, 5, 6, 8, 19, 30]) else ([0, 4, 5, 6, 8, 18, 31])) else (if k≤73183407169 then ([0, 4, 5, 6, 8, 13, 26]) else ([0, 1, 1, 1, 2, 3, 5]))))) else (if k≤73183536464 then (if k≤73183535944 then (if k≤73183535425 then (if k≤73183471684 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 3, 4, 5, 6, 12, 24])) else (if k≤73183535940 then ([0, 3, 4, 5, 6, 15, 26]) else ([0, 3, 4, 5, 6, 15, 25]))) else (if k≤73183536450 then (if k≤73183535952 then ([0, 3, 4, 5, 6, 15, 24]) else ([0, 3, 4, 5, 6, 14, 25])) else (if k≤73183536456 then ([0, 3, 4, 5, 6, 14, 23]) else ([0, 3, 4, 5, 6, 14, 22])))) else (if k≤73183537488 then (if k≤73183537474 then (if k≤73183536705 then ([0, 3, 4, 5, 6, 11, 22]) else ([0, 3, 4, 5, 6, 13, 23])) else (if k≤73183537476 then ([0, 3, 4, 5, 6, 13, 22]) else ([0, 3, 4, 5, 6, 13, 20]))) else (if k≤73183538241 then (if k≤73183537729 then ([0, 3, 4, 5, 6, 10, 20]) else ([0, 3, 4, 5, 6, 9, 18])) else (if k≤73183538768 then ([0, 3, 4, 5, 6, 12, 18]) else ([0, 1, 1, 1, 2, 3, 5])))))

private def rowHeights14Chunk47 (k : ℕ) : List ℤ :=
  if k≤73184388178 then (if k≤73183669328 then (if k≤73183602760 then (if k≤73183602754 then (if k≤73183601736 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5])) else (if k≤73183602756 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5]))) else (if k≤73183668289 then (if k≤73183666504 then ([0, 5, 6, 7, 10, 20, 33]) else ([0, 5, 6, 7, 10, 13, 26])) else (if k≤73183669320 then ([0, 5, 6, 7, 10, 17, 27]) else ([0, 5, 6, 7, 10, 17, 24])))) else (if k≤73184388161 then (if k≤73184387660 then (if k≤73184387396 then ([0, 2, 3, 4, 4, 8, 13]) else ([0, 4, 5, 6, 8, 12, 25])) else (if k≤73184387668 then ([0, 4, 5, 6, 8, 12, 23]) else ([0, 5, 6, 7, 10, 14, 28]))) else (if k≤73184388170 then (if k≤73184388166 then ([0, 5, 6, 7, 10, 14, 31]) else ([0, 5, 6, 7, 10, 14, 30])) else (if k≤73184388172 then ([0, 5, 6, 7, 10, 14, 29]) else ([0, 5, 6, 7, 10, 14, 27]))))) else (if k≤73184452948 then (if k≤73184389190 then (if k≤73184388184 then (if k≤73184388180 then ([0, 5, 6, 7, 10, 14, 26]) else ([0, 5, 6, 7, 10, 14, 25])) else (if k≤73184388688 then ([0, 5, 7, 9, 10, 18, 26]) else ([0, 6, 7, 8, 12, 16, 35]))) else (if k≤73184390224 then (if k≤73184389204 then ([0, 6, 7, 8, 12, 16, 29]) else ([0, 7, 9, 11, 14, 22, 30])) else (if k≤73184452940 then ([0, 4, 7, 10, 8, 16, 31]) else ([0, 4, 7, 10, 8, 16, 33])))) else (if k≤73184453968 then (if k≤73184453705 then (if k≤73184453701 then ([0, 5, 7, 9, 10, 13, 32]) else ([0, 5, 7, 9, 10, 13, 30])) else (if k≤73184453713 then ([0, 5, 7, 9, 10, 13, 29]) else ([0, 5, 9, 13, 10, 21, 32]))) else (if k≤73184455764 then (if k≤73184454725 then ([0, 3, 4, 5, 6, 7, 17]) else ([0, 7, 10, 13, 14, 19, 33])) else (if k≤73184519240 then ([0, 7, 8, 9, 14, 20, 31]) else ([0, 8, 9, 10, 16, 22, 35])))))

private def rowHeights14Chunk48 (k : ℕ) : List ℤ :=
  if k≤73184585304 then (if k≤73184584261 then (if k≤73184584012 then (if k≤73184584006 then (if k≤73184584001 then ([0, 1, 2, 3, 2, 4, 8]) else ([0, 1, 2, 3, 2, 4, 9])) else (if k≤73184584010 then ([0, 1, 2, 3, 2, 4, 8]) else ([0, 1, 2, 3, 2, 4, 7]))) else (if k≤73184584020 then (if k≤73184584018 then ([0, 1, 2, 3, 2, 4, 9]) else ([0, 1, 2, 3, 2, 4, 8])) else (if k≤73184584024 then ([0, 1, 2, 3, 2, 4, 7]) else ([0, 3, 5, 7, 6, 9, 22])))) else (if k≤73184584771 then (if k≤73184584273 then (if k≤73184584265 then ([0, 3, 5, 7, 6, 9, 20]) else ([0, 3, 5, 7, 6, 9, 21])) else (if k≤73184584528 then ([0, 3, 7, 11, 6, 15, 24]) else ([0, 2, 3, 4, 4, 5, 13]))) else (if k≤73184584785 then (if k≤73184584777 then ([0, 2, 3, 4, 4, 5, 11]) else ([0, 2, 3, 4, 4, 5, 11])) else (if k≤73184585040 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 4, 7, 10, 8, 13, 21]))))) else (if k≤73184650312 then (if k≤73184586064 then (if k≤73184585797 then (if k≤73184585795 then ([0, 5, 7, 9, 10, 11, 28]) else ([0, 5, 7, 9, 10, 11, 26])) else (if k≤73184585809 then ([0, 5, 7, 9, 10, 11, 23]) else ([0, 5, 9, 13, 10, 17, 24]))) else (if k≤73184586834 then (if k≤73184586324 then ([0, 5, 8, 11, 10, 14, 24]) else ([0, 2, 3, 4, 4, 5, 9])) else (if k≤73184649800 then ([0, 5, 6, 7, 10, 15, 23]) else ([0, 6, 7, 8, 12, 17, 26])))) else (if k≤73184651344 then (if k≤73184651332 then (if k≤73184651330 then ([0, 7, 8, 9, 14, 19, 31]) else ([0, 7, 8, 9, 14, 19, 30])) else (if k≤73184651336 then ([0, 7, 8, 9, 14, 19, 29]) else ([0, 7, 8, 9, 14, 19, 24]))) else (if k≤73184715864 then (if k≤73184715080 then ([0, 5, 8, 11, 10, 20, 29]) else ([0, 3, 4, 5, 6, 8, 13])) else (if k≤73184716865 then ([0, 7, 9, 11, 14, 17, 34]) else ([0, 7, 9, 11, 14, 17, 31])))))

private def rowHeights14Chunk49 (k : ℕ) : List ℤ :=
  if k≤73185634374 then (if k≤73185504324 then (if k≤73185436744 then (if k≤73184716888 then (if k≤73184716884 then ([0, 7, 9, 11, 14, 17, 28]) else ([0, 7, 9, 11, 14, 17, 26])) else (if k≤73184717904 then ([0, 8, 11, 14, 16, 23, 30]) else ([0, 7, 9, 11, 14, 19, 27]))) else (if k≤73185502284 then (if k≤73185437764 then ([0, 4, 5, 6, 8, 10, 15]) else ([0, 7, 10, 13, 14, 18, 31])) else (if k≤73185503308 then ([0, 8, 11, 14, 16, 18, 29]) else ([0, 9, 13, 17, 18, 24, 35])))) else (if k≤73185632844 then (if k≤73185504336 then (if k≤73185504328 then ([0, 9, 13, 17, 18, 24, 31]) else ([0, 9, 13, 17, 18, 24, 30])) else (if k≤73185632584 then ([0, 5, 9, 13, 10, 20, 27]) else ([0, 5, 8, 11, 10, 15, 26]))) else (if k≤73185633864 then (if k≤73185633354 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 3, 5, 7, 6, 10, 13])) else (if k≤73185634369 then ([0, 7, 10, 13, 14, 15, 30]) else ([0, 7, 10, 13, 14, 15, 28]))))) else (if k≤73185635408 then (if k≤73185634888 then (if k≤73185634380 then (if k≤73185634378 then ([0, 7, 10, 13, 14, 15, 25]) else ([0, 7, 10, 13, 14, 15, 22])) else (if k≤73185634884 then ([0, 7, 11, 15, 14, 20, 29]) else ([0, 7, 11, 15, 14, 20, 25]))) else (if k≤73185635394 then (if k≤73185634896 then ([0, 7, 11, 15, 14, 20, 26]) else ([0, 2, 3, 4, 4, 5, 8])) else (if k≤73185635400 then ([0, 2, 3, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 5, 6])))) else (if k≤73200313410 then (if k≤73200182340 then (if k≤73185765448 then ([0, 3, 4, 5, 6, 7, 9]) else ([0, 6, 5, 9, 12, 19, 33])) else (if k≤73200312900 then ([0, 5, 4, 7, 10, 15, 26]) else ([0, 5, 4, 7, 10, 16, 27]))) else (if k≤73200313416 then (if k≤73200313412 then ([0, 5, 4, 7, 10, 16, 28]) else ([0, 5, 4, 7, 10, 16, 25])) else (if k≤73200314436 then ([0, 5, 4, 7, 10, 13, 22]) else ([0, 1, 1, 2, 2, 3, 5])))))

private def rowHeights14Chunk50 (k : ℕ) : List ℤ :=
  if k≤73300978754 then (if k≤73300847172 then (if k≤73201361992 then (if k≤73201361986 then (if k≤73201361476 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤73201361988 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4]))) else (if k≤73201363012 then (if k≤73201362000 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 8, 7, 13, 16, 19, 31])) else (if k≤73300846152 then ([0, 2, 2, 3, 4, 8, 13]) else ([0, 2, 2, 3, 4, 7, 12])))) else (if k≤73300977224 then (if k≤73300847684 then (if k≤73300847682 then ([0, 2, 2, 3, 4, 7, 12]) else ([0, 2, 2, 3, 4, 7, 12])) else (if k≤73300847688 then ([0, 2, 2, 3, 4, 7, 11]) else ([0, 2, 2, 3, 4, 8, 13]))) else (if k≤73300978244 then (if k≤73300978242 then ([0, 2, 2, 3, 4, 7, 12]) else ([0, 2, 2, 3, 4, 7, 12])) else (if k≤73300978248 then ([0, 2, 2, 3, 4, 7, 11]) else ([0, 2, 2, 3, 4, 7, 12]))))) else (if k≤73301896258 then (if k≤73301894728 then (if k≤73301894218 then (if k≤73301893708 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73301894220 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 2, 2, 5, 4, 8, 11]))) else (if k≤73301895244 then (if k≤73301895238 then ([0, 3, 3, 5, 6, 7, 15]) else ([0, 3, 3, 5, 6, 7, 13])) else (if k≤73301895748 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])))) else (if k≤73302024778 then (if k≤73301896264 then (if k≤73301896260 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4])) else (if k≤73301896272 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 6]))) else (if k≤73302025290 then (if k≤73302024780 then ([0, 1, 1, 2, 2, 3, 6]) else ([0, 1, 1, 2, 2, 3, 6])) else (if k≤73302025800 then ([0, 2, 2, 5, 4, 8, 11]) else ([0, 3, 3, 5, 6, 7, 15])))))

private def rowHeights14Chunk51 (k : ℕ) : List ℤ :=
  if k≤73317753672 then (if k≤73317557832 then (if k≤73302026824 then (if k≤73302026818 then (if k≤73302026314 then ([0, 3, 3, 5, 6, 7, 13]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤73302026820 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 4]))) else (if k≤73302027330 then (if k≤73302026832 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤73302157384 then ([0, 2, 2, 3, 4, 5, 7]) else ([0, 2, 3, 2, 4, 7, 12])))) else (if k≤73317559368 then (if k≤73317559362 then (if k≤73317558852 then ([0, 2, 3, 2, 4, 8, 13]) else ([0, 2, 3, 2, 4, 7, 12])) else (if k≤73317559364 then ([0, 2, 3, 2, 4, 7, 11]) else ([0, 2, 3, 2, 4, 7, 12]))) else (if k≤73317624132 then (if k≤73317623112 then ([0, 2, 3, 3, 4, 9, 15]) else ([0, 2, 3, 3, 4, 9, 15])) else (if k≤73317624897 then ([0, 2, 3, 3, 4, 6, 12]) else ([0, 4, 6, 7, 8, 20, 33]))))) else (if k≤73317756496 then (if k≤73317755208 then (if k≤73317755202 then (if k≤73317754184 then ([0, 4, 6, 7, 8, 18, 29]) else ([0, 4, 6, 7, 8, 17, 30])) else (if k≤73317755204 then ([0, 4, 6, 7, 8, 17, 28]) else ([0, 4, 6, 7, 8, 17, 27]))) else (if k≤73317755969 then (if k≤73317755457 then ([0, 4, 6, 7, 8, 13, 26]) else ([0, 4, 6, 7, 8, 11, 22])) else (if k≤73317756488 then ([0, 4, 6, 7, 8, 15, 23]) else ([0, 4, 6, 7, 8, 15, 22])))) else (if k≤73318605900 then (if k≤73318605388 then (if k≤73317887048 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 6, 12])) else (if k≤73318605898 then ([0, 4, 6, 5, 8, 10, 21]) else ([0, 4, 6, 5, 8, 10, 19]))) else (if k≤73318606918 then (if k≤73318606408 then ([0, 4, 6, 7, 8, 14, 21]) else ([0, 6, 9, 8, 12, 16, 33])) else (if k≤73318606924 then ([0, 6, 9, 8, 12, 16, 31]) else ([0, 6, 9, 10, 12, 20, 31])))))

private def rowHeights14Chunk52 (k : ℕ) : List ℤ :=
  if k≤73318801993 then (if k≤73318672453 then (if k≤73318607952 then (if k≤73318607940 then (if k≤73318607938 then ([0, 2, 3, 3, 4, 6, 10]) else ([0, 2, 3, 3, 4, 6, 9])) else (if k≤73318607944 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 6, 8]))) else (if k≤73318671433 then (if k≤73318670668 then ([0, 2, 3, 5, 4, 8, 16]) else ([0, 4, 6, 7, 8, 10, 23])) else (if k≤73318671688 then ([0, 4, 6, 11, 8, 18, 25]) else ([0, 6, 9, 10, 12, 14, 33])))) else (if k≤73318673492 then (if k≤73318673473 then (if k≤73318672708 then ([0, 6, 9, 14, 12, 22, 35]) else ([0, 6, 9, 11, 12, 16, 32])) else (if k≤73318673484 then ([0, 6, 9, 11, 12, 16, 28]) else ([0, 6, 9, 11, 12, 16, 27]))) else (if k≤73318801738 then (if k≤73318673496 then ([0, 6, 9, 11, 12, 16, 25]) else ([0, 4, 6, 11, 8, 16, 33])) else (if k≤73318801740 then ([0, 4, 6, 11, 8, 16, 31]) else ([0, 4, 6, 9, 8, 12, 27]))))) else (if k≤73318803778 then (if k≤73318803032 then (if k≤73318802505 then (if k≤73318802248 then ([0, 4, 6, 13, 8, 20, 27]) else ([0, 2, 3, 4, 4, 5, 11])) else (if k≤73318802760 then ([0, 2, 3, 6, 4, 9, 12]) else ([0, 2, 3, 5, 4, 7, 12]))) else (if k≤73318803525 then (if k≤73318803523 then ([0, 6, 9, 11, 12, 13, 33]) else ([0, 6, 9, 11, 12, 13, 30])) else (if k≤73318803529 then ([0, 6, 9, 11, 12, 13, 28]) else ([0, 2, 3, 5, 4, 7, 12])))) else (if k≤73318804033 then (if k≤73318803784 then (if k≤73318803780 then ([0, 2, 3, 5, 4, 7, 11]) else ([0, 2, 3, 5, 4, 7, 9])) else (if k≤73318803792 then ([0, 2, 3, 5, 4, 7, 10]) else ([0, 6, 9, 13, 12, 17, 34]))) else (if k≤73318804052 then (if k≤73318804044 then ([0, 6, 9, 13, 12, 17, 29]) else ([0, 6, 9, 13, 12, 17, 30])) else (if k≤73318804056 then ([0, 6, 9, 13, 12, 17, 26]) else ([0, 2, 3, 4, 4, 5, 10])))))

private def rowHeights14Chunk53 (k : ℕ) : List ℤ :=
  if k≤73451842628 then (if k≤73319722056 then (if k≤73318805072 then (if k≤73318804562 then (if k≤73318804554 then ([0, 2, 3, 4, 4, 5, 9]) else ([0, 2, 3, 4, 4, 5, 9])) else (if k≤73318804568 then ([0, 2, 3, 4, 4, 5, 7]) else ([0, 6, 9, 14, 12, 19, 26]))) else (if k≤73318934604 then (if k≤73318869064 then ([0, 8, 12, 11, 16, 21, 31]) else ([0, 8, 12, 13, 16, 19, 32])) else (if k≤73318935624 then ([0, 4, 6, 7, 8, 11, 15]) else ([0, 8, 12, 15, 16, 21, 27])))) else (if k≤73335580740 then (if k≤73319853128 then (if k≤73319852616 then ([0, 8, 12, 17, 16, 23, 29]) else ([0, 2, 3, 4, 4, 5, 6])) else (if k≤73335579720 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 3, 3, 5, 6, 7, 11]))) else (if k≤73436242500 then (if k≤73436111940 then ([0, 7, 9, 13, 14, 19, 29]) else ([0, 5, 7, 11, 10, 15, 23])) else (if k≤73436243010 then ([0, 3, 4, 6, 6, 8, 13]) else ([0, 2, 3, 3, 4, 6, 9]))))) else (if k≤73452891204 then (if k≤73451973698 then (if k≤73451972168 then (if k≤73451972164 then ([0, 5, 8, 9, 10, 17, 26]) else ([0, 5, 8, 9, 10, 17, 25])) else (if k≤73451973188 then ([0, 5, 8, 9, 10, 16, 24]) else ([0, 5, 8, 9, 10, 13, 21]))) else (if k≤73452823620 then (if k≤73451973700 then ([0, 5, 8, 9, 10, 13, 18]) else ([0, 7, 10, 9, 14, 18, 26])) else (if k≤73452889164 then ([0, 7, 11, 12, 14, 17, 28]) else ([0, 5, 8, 9, 10, 13, 18])))) else (if k≤73453020230 then (if k≤73453019724 then (if k≤73453019460 then ([0, 1, 2, 3, 2, 4, 6]) else ([0, 5, 9, 12, 10, 15, 24])) else (if k≤73453020225 then ([0, 3, 5, 6, 6, 7, 14]) else ([0, 3, 5, 6, 6, 7, 13]))) else (if k≤73453020236 then (if k≤73453020234 then ([0, 3, 5, 6, 6, 7, 12]) else ([0, 3, 5, 6, 6, 7, 10])) else (if k≤73453020740 then ([0, 6, 11, 15, 12, 19, 27]) else ([0, 6, 11, 15, 12, 19, 23])))))

private def rowHeights14Chunk54 (k : ℕ) : List ℤ :=
  if k≤73569283138 then (if k≤73453152324 then (if k≤73453022274 then (if k≤73453021254 then (if k≤73453020752 then ([0, 6, 11, 15, 12, 19, 26]) else ([0, 8, 13, 15, 16, 17, 30])) else (if k≤73453021764 then ([0, 4, 7, 9, 8, 11, 15]) else ([0, 3, 5, 6, 6, 7, 11]))) else (if k≤73453022288 then (if k≤73453022276 then ([0, 3, 5, 6, 6, 7, 9]) else ([0, 3, 5, 6, 6, 7, 8])) else (if k≤73453151304 then ([0, 9, 14, 15, 18, 22, 29]) else ([0, 11, 17, 18, 22, 26, 35])))) else (if k≤73569281608 then (if k≤73569281098 then (if k≤73569280588 then ([0, 2, 3, 3, 4, 6, 12]) else ([0, 6, 8, 9, 12, 16, 33])) else (if k≤73569281100 then ([0, 6, 8, 9, 12, 16, 31]) else ([0, 6, 10, 9, 12, 20, 31]))) else (if k≤73569282124 then (if k≤73569282118 then ([0, 4, 5, 6, 8, 10, 21]) else ([0, 4, 5, 6, 8, 10, 19])) else (if k≤73569282628 then ([0, 4, 7, 6, 8, 14, 21]) else ([0, 2, 3, 3, 4, 6, 10]))))) else (if k≤73569413190 then (if k≤73569411658 then (if k≤73569283144 then (if k≤73569283140 then ([0, 2, 3, 3, 4, 6, 9]) else ([0, 2, 3, 3, 4, 6, 9])) else (if k≤73569283152 then ([0, 2, 3, 3, 4, 6, 8]) else ([0, 4, 6, 7, 8, 12, 25]))) else (if k≤73569412170 then (if k≤73569411660 then ([0, 4, 6, 7, 8, 12, 23]) else ([0, 3, 4, 5, 6, 8, 16])) else (if k≤73569412680 then ([0, 6, 10, 11, 12, 20, 29]) else ([0, 5, 6, 8, 10, 12, 25])))) else (if k≤73569413704 then (if k≤73569413698 then (if k≤73569413194 then ([0, 5, 6, 8, 10, 12, 23]) else ([0, 5, 8, 9, 10, 16, 27])) else (if k≤73569413700 then ([0, 5, 8, 9, 10, 16, 24]) else ([0, 5, 8, 9, 10, 16, 23]))) else (if k≤73569414210 then (if k≤73569413712 then ([0, 5, 8, 9, 10, 16, 22]) else ([0, 7, 10, 12, 14, 20, 33])) else (if k≤73569544264 then ([0, 7, 9, 10, 14, 18, 26]) else ([0, 2, 3, 4, 4, 6, 11])))))

private def rowHeights14Chunk55 (k : ℕ) : List ℤ :=
  if k≤73585992780 then (if k≤73570460236 then (if k≤73570330694 then (if k≤73570329676 then (if k≤73570329674 then ([0, 6, 8, 11, 12, 16, 31]) else ([0, 6, 8, 11, 12, 16, 29])) else (if k≤73570329688 then ([0, 6, 8, 11, 12, 16, 25]) else ([0, 6, 7, 10, 12, 14, 29]))) else (if k≤73570330708 then (if k≤73570330700 then ([0, 6, 7, 10, 12, 14, 25]) else ([0, 6, 7, 10, 12, 14, 23])) else (if k≤73570460234 then ([0, 4, 6, 9, 8, 12, 23]) else ([0, 4, 6, 9, 8, 12, 21])))) else (if k≤73570461770 then (if k≤73570460746 then (if k≤73570460248 then ([0, 4, 6, 9, 8, 12, 19]) else ([0, 3, 4, 6, 6, 8, 15])) else (if k≤73570461766 then ([0, 7, 8, 12, 14, 16, 33]) else ([0, 7, 8, 12, 14, 16, 29]))) else (if k≤73585992268 then (if k≤73570461778 then ([0, 7, 8, 12, 14, 16, 27]) else ([0, 1, 2, 1, 2, 3, 6])) else (if k≤73585992778 then ([0, 3, 5, 3, 6, 7, 15]) else ([0, 3, 5, 3, 6, 7, 13]))))) else (if k≤73585994832 then (if k≤73585994308 then (if k≤73585993798 then (if k≤73585993288 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 1, 2, 1, 2, 3, 6])) else (if k≤73585993804 then ([0, 1, 2, 1, 2, 3, 6]) else ([0, 2, 5, 2, 4, 8, 11]))) else (if k≤73585994820 then (if k≤73585994818 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 1, 2, 1, 2, 3, 4])) else (if k≤73585994824 then ([0, 1, 2, 1, 2, 3, 5]) else ([0, 1, 2, 1, 2, 3, 4])))) else (if k≤73586059333 then (if k≤73586058313 then (if k≤73586057548 then ([0, 2, 5, 3, 4, 8, 16]) else ([0, 6, 10, 9, 12, 14, 33])) else (if k≤73586058568 then ([0, 6, 14, 9, 12, 22, 35]) else ([0, 4, 7, 6, 8, 10, 23]))) else (if k≤73586060353 then (if k≤73586059588 then ([0, 4, 11, 6, 8, 18, 25]) else ([0, 6, 11, 9, 12, 16, 32])) else (if k≤73586060364 then ([0, 6, 11, 9, 12, 16, 28]) else ([0, 6, 11, 9, 12, 16, 25])))))

private def rowHeights14Chunk56 (k : ℕ) : List ℤ :=
  if k≤73586190913 then (if k≤73586189912 then (if k≤73586188873 then (if k≤73586188618 then (if k≤73586060376 then ([0, 6, 11, 9, 12, 16, 27]) else ([0, 4, 10, 9, 8, 16, 35])) else (if k≤73586188620 then ([0, 4, 10, 9, 8, 16, 29]) else ([0, 1, 2, 2, 2, 3, 7]))) else (if k≤73586189385 then (if k≤73586189128 then ([0, 2, 6, 5, 4, 10, 15]) else ([0, 6, 10, 11, 12, 14, 31])) else (if k≤73586189640 then ([0, 6, 14, 13, 12, 22, 31]) else ([0, 1, 2, 2, 2, 3, 5])))) else (if k≤73586190658 then (if k≤73586190405 then (if k≤73586190403 then ([0, 5, 8, 9, 10, 11, 28]) else ([0, 5, 8, 9, 10, 11, 25])) else (if k≤73586190409 then ([0, 5, 8, 9, 10, 11, 24]) else ([0, 5, 12, 11, 10, 19, 33]))) else (if k≤73586190664 then (if k≤73586190660 then ([0, 5, 12, 11, 10, 19, 26]) else ([0, 5, 12, 11, 10, 19, 27])) else (if k≤73586190672 then ([0, 5, 12, 11, 10, 19, 28]) else ([0, 1, 2, 2, 2, 3, 6]))))) else (if k≤73586191952 then (if k≤73586191425 then (if k≤73586190932 then (if k≤73586190924 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 1, 2, 2, 2, 3, 5])) else (if k≤73586190936 then ([0, 1, 2, 2, 2, 3, 5]) else ([0, 7, 12, 13, 14, 17, 34]))) else (if k≤73586191442 then (if k≤73586191434 then ([0, 7, 12, 13, 14, 17, 31]) else ([0, 7, 12, 13, 14, 17, 30])) else (if k≤73586191448 then ([0, 7, 12, 13, 14, 17, 24]) else ([0, 1, 2, 2, 2, 3, 4])))) else (if k≤73587040844 then (if k≤73586321484 then (if k≤73586255944 then ([0, 7, 13, 9, 14, 19, 29]) else ([0, 7, 12, 11, 14, 17, 28])) else (if k≤73586322504 then ([0, 5, 9, 8, 10, 13, 18]) else ([0, 2, 4, 3, 4, 6, 11]))) else (if k≤73587041356 then (if k≤73587041354 then ([0, 6, 10, 7, 12, 14, 29]) else ([0, 6, 10, 7, 12, 14, 25])) else (if k≤73587041368 then ([0, 6, 10, 7, 12, 14, 23]) else ([0, 6, 11, 8, 12, 16, 31])))))

private def rowHeights14Chunk57 (k : ℕ) : List ℤ :=
  if k≤73587237978 then (if k≤73587108948 then (if k≤73587106889 then (if k≤73587042388 then (if k≤73587042380 then ([0, 6, 11, 8, 12, 16, 29]) else ([0, 6, 11, 8, 12, 16, 25])) else (if k≤73587106124 then ([0, 2, 5, 5, 4, 8, 14]) else ([0, 3, 5, 5, 6, 7, 16]))) else (if k≤73587107909 then (if k≤73587106908 then ([0, 3, 5, 5, 6, 7, 12]) else ([0, 3, 5, 5, 6, 7, 16])) else (if k≤73587107932 then ([0, 3, 5, 5, 6, 7, 12]) else ([0, 4, 7, 7, 8, 10, 15])))) else (if k≤73587237208 then (if k≤73587237194 then (if k≤73587108952 then ([0, 4, 7, 7, 8, 10, 15]) else ([0, 4, 10, 13, 8, 16, 31])) else (if k≤73587237196 then ([0, 4, 10, 13, 8, 16, 25]) else ([0, 4, 10, 13, 8, 16, 27]))) else (if k≤73587237468 then (if k≤73587237449 then ([0, 2, 4, 5, 4, 6, 13]) else ([0, 2, 4, 5, 4, 6, 11])) else (if k≤73587237961 then ([0, 3, 5, 6, 6, 7, 15]) else ([0, 3, 5, 6, 6, 7, 13]))))) else (if k≤73587239002 then (if k≤73587238985 then (if k≤73587238979 then (if k≤73587238488 then ([0, 2, 4, 5, 4, 6, 9]) else ([0, 7, 11, 13, 14, 15, 38])) else (if k≤73587238981 then ([0, 7, 11, 13, 14, 15, 34]) else ([0, 7, 11, 13, 14, 15, 32]))) else (if k≤73587238993 then (if k≤73587238990 then ([0, 7, 11, 13, 14, 15, 29]) else ([0, 7, 11, 13, 14, 15, 31])) else (if k≤73587238998 then ([0, 7, 11, 13, 14, 15, 28]) else ([0, 7, 11, 13, 14, 15, 26])))) else (if k≤73587240018 then (if k≤73587239508 then (if k≤73587239004 then ([0, 7, 11, 13, 14, 15, 22]) else ([0, 7, 13, 16, 14, 19, 30])) else (if k≤73587239512 then ([0, 7, 13, 16, 14, 19, 27]) else ([0, 3, 5, 6, 6, 7, 12]))) else (if k≤73587370060 then (if k≤73587240024 then ([0, 3, 5, 6, 6, 7, 9]) else ([0, 3, 5, 5, 6, 7, 11])) else (if k≤73587370072 then ([0, 3, 5, 5, 6, 7, 10]) else ([0, 8, 13, 14, 16, 18, 27])))))

private def rowHeights14Chunk58 (k : ℕ) : List ℤ :=
  if k≤73720407116 then (if k≤73720210500 then (if k≤73602967620 then (if k≤73588287564 then (if k≤73588287562 then ([0, 9, 14, 17, 18, 19, 31]) else ([0, 9, 14, 17, 18, 19, 26])) else (if k≤73602966600 then ([0, 8, 10, 13, 16, 22, 31]) else ([0, 7, 8, 11, 14, 17, 26]))) else (if k≤73703629380 then (if k≤73703498820 then ([0, 8, 11, 12, 16, 21, 31]) else ([0, 5, 8, 9, 10, 15, 22])) else (if k≤73703629890 then ([0, 7, 10, 12, 14, 18, 29]) else ([0, 2, 3, 2, 4, 5, 7])))) else (if k≤73720406604 then (if k≤73720278084 then (if k≤73720276044 then ([0, 8, 13, 12, 16, 19, 32]) else ([0, 4, 7, 6, 8, 11, 15])) else (if k≤73720406340 then ([0, 5, 12, 11, 10, 20, 28]) else ([0, 1, 2, 2, 2, 3, 5]))) else (if k≤73720407110 then (if k≤73720407105 then ([0, 7, 12, 13, 14, 16, 32]) else ([0, 7, 12, 13, 14, 16, 29])) else (if k≤73720407114 then ([0, 7, 12, 13, 14, 16, 28]) else ([0, 7, 12, 13, 14, 16, 23]))))) else (if k≤73720409168 then (if k≤73720408134 then (if k≤73720407624 then (if k≤73720407620 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 3, 4])) else (if k≤73720407632 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 6, 10, 11, 12, 13, 23]))) else (if k≤73720409154 then (if k≤73720408644 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 8, 14, 15, 16, 19, 30])) else (if k≤73720409156 then ([0, 8, 14, 15, 16, 19, 24]) else ([0, 8, 14, 15, 16, 19, 22])))) else (if k≤73721324628 then (if k≤73720539204 then (if k≤73720538184 then ([0, 11, 18, 17, 22, 26, 35]) else ([0, 9, 15, 14, 18, 22, 29])) else (if k≤73721324620 then ([0, 3, 5, 5, 6, 7, 11]) else ([0, 3, 5, 5, 6, 7, 10]))) else (if k≤73721455188 then (if k≤73721455180 then ([0, 5, 11, 13, 10, 15, 21]) else ([0, 5, 11, 13, 10, 15, 24])) else (if k≤73721455686 then ([0, 4, 7, 8, 8, 9, 16]) else ([0, 4, 7, 8, 8, 9, 15])))))

private def rowHeights14Chunk59 (k : ℕ) : List ℤ :=
  if k≤73855673420 then (if k≤73854625352 then (if k≤73721455704 then (if k≤73721455698 then (if k≤73721455692 then ([0, 4, 7, 8, 8, 9, 12]) else ([0, 4, 7, 8, 8, 9, 15])) else (if k≤73721455700 then ([0, 4, 7, 8, 8, 9, 12]) else ([0, 4, 7, 8, 8, 9, 11]))) else (if k≤73721456724 then (if k≤73721456710 then ([0, 9, 15, 17, 18, 19, 33]) else ([0, 9, 15, 17, 18, 19, 24])) else (if k≤73854495812 then ([0, 8, 15, 12, 16, 21, 27]) else ([0, 1, 2, 2, 2, 3, 4])))) else (if k≤73854626888 then (if k≤73854626882 then (if k≤73854626372 then ([0, 1, 2, 2, 2, 3, 4]) else ([0, 9, 16, 17, 18, 21, 33])) else (if k≤73854626884 then ([0, 9, 16, 17, 18, 21, 26]) else ([0, 9, 16, 17, 18, 21, 25]))) else (if k≤73855672908 then (if k≤73855542348 then ([0, 8, 14, 13, 16, 18, 27]) else ([0, 2, 4, 5, 4, 6, 9])) else (if k≤73855673418 then ([0, 4, 7, 8, 8, 9, 15]) else ([0, 4, 7, 8, 8, 9, 12]))))) else (if k≤90346627650 then (if k≤90346496580 then (if k≤73855674444 then (if k≤73855674438 then ([0, 10, 17, 19, 20, 21, 36]) else ([0, 10, 17, 19, 20, 21, 27])) else (if k≤90346496578 then ([0, 5, 4, 8, 11, 17, 29]) else ([0, 5, 4, 8, 11, 17, 30]))) else (if k≤90346497090 then (if k≤90346496584 then ([0, 5, 4, 8, 11, 17, 26]) else ([0, 5, 4, 8, 11, 18, 31])) else (if k≤90346498114 then ([0, 5, 4, 8, 11, 14, 23]) else ([0, 4, 3, 6, 9, 14, 24])))) else (if k≤90347545168 then (if k≤90347545156 then (if k≤90347545154 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 2, 2, 3, 5])) else (if k≤90347545160 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 1, 1, 2, 2, 3, 4]))) else (if k≤90347546690 then (if k≤90347545666 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 8, 7, 14, 17, 20, 32])) else (if k≤90347676226 then ([0, 1, 1, 2, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5])))))

private def rowHeights14Chunk60 (k : ℕ) : List ℤ :=
  if k≤90363276368 then (if k≤90363273793 then (if k≤90363209794 then (if k≤90363208264 then (if k≤90363208260 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5])) else (if k≤90363208770 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 1, 1, 1, 2, 3, 5]))) else (if k≤90363273540 then (if k≤90363273538 then ([0, 5, 6, 7, 9, 18, 31]) else ([0, 5, 6, 7, 9, 18, 30])) else (if k≤90363273544 then ([0, 5, 6, 7, 9, 18, 29]) else ([0, 5, 6, 7, 9, 13, 26])))) else (if k≤90363275329 then (if k≤90363274824 then (if k≤90363274305 then ([0, 5, 6, 7, 9, 12, 24]) else ([0, 5, 6, 7, 9, 16, 25])) else (if k≤90363274832 then ([0, 5, 6, 7, 9, 16, 23]) else ([0, 5, 6, 7, 9, 11, 22]))) else (if k≤90363275856 then (if k≤90363275844 then ([0, 5, 6, 7, 9, 15, 24]) else ([0, 5, 6, 7, 9, 15, 21])) else (if k≤90363276354 then ([0, 5, 6, 7, 9, 14, 23]) else ([0, 5, 6, 7, 9, 14, 19]))))) else (if k≤90364256834 then (if k≤90363406928 then (if k≤90363404865 then (if k≤90363404610 then ([0, 4, 5, 6, 7, 14, 24]) else ([0, 4, 5, 6, 7, 10, 20])) else (if k≤90363406914 then ([0, 4, 5, 6, 7, 11, 18]) else ([0, 4, 5, 6, 7, 11, 15]))) else (if k≤90363537474 then (if k≤90363535944 then ([0, 6, 7, 8, 11, 16, 24]) else ([0, 6, 7, 8, 11, 14, 22])) else (if k≤90363537480 then ([0, 6, 7, 8, 11, 14, 20]) else ([0, 6, 7, 8, 11, 16, 26])))) else (if k≤90364257346 then (if k≤90364256840 then (if k≤90364256836 then ([0, 6, 7, 8, 11, 16, 25]) else ([0, 6, 7, 8, 11, 16, 24])) else (if k≤90364256848 then ([0, 6, 7, 8, 11, 16, 21]) else ([0, 7, 8, 9, 13, 18, 29]))) else (if k≤90364322114 then (if k≤90364258370 then ([0, 8, 9, 10, 15, 20, 32]) else ([0, 2, 3, 4, 3, 6, 10])) else (if k≤90364322116 then ([0, 2, 3, 4, 3, 6, 9]) else ([0, 2, 3, 4, 3, 6, 8])))))

private def rowHeights14Chunk61 (k : ℕ) : List ℤ :=
  if k≤90364324944 then (if k≤90364322898 then (if k≤90364322388 then (if k≤90364322369 then (if k≤90364322128 then ([0, 2, 3, 4, 3, 6, 9]) else ([0, 3, 4, 5, 5, 7, 14])) else (if k≤90364322380 then ([0, 3, 4, 5, 5, 7, 12]) else ([0, 3, 4, 5, 5, 7, 12]))) else (if k≤90364322881 then (if k≤90364322392 then ([0, 3, 4, 5, 5, 7, 11]) else ([0, 7, 9, 11, 12, 15, 30])) else (if k≤90364322890 then ([0, 7, 9, 11, 12, 15, 27]) else ([0, 7, 9, 11, 12, 15, 26])))) else (if k≤90364323910 then (if k≤90364323408 then (if k≤90364322904 then ([0, 7, 9, 11, 12, 15, 22]) else ([0, 8, 11, 14, 13, 20, 27])) else (if k≤90364323905 then ([0, 4, 5, 6, 7, 8, 16]) else ([0, 4, 5, 6, 7, 8, 15]))) else (if k≤90364323924 then (if k≤90364323922 then ([0, 4, 5, 6, 7, 8, 13]) else ([0, 4, 5, 6, 7, 8, 12])) else (if k≤90364324432 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 10, 13, 16, 17, 22, 27]))))) else (if k≤90364584520 then (if k≤90364453458 then (if k≤90364453441 then (if k≤90364453186 then ([0, 5, 8, 11, 7, 14, 23]) else ([0, 5, 7, 9, 8, 11, 22])) else (if k≤90364453450 then ([0, 5, 7, 9, 8, 11, 19]) else ([0, 5, 7, 9, 8, 11, 20]))) else (if k≤90364454994 then (if k≤90364453464 then ([0, 5, 7, 9, 8, 11, 16]) else ([0, 7, 9, 11, 12, 13, 20])) else (if k≤90364455504 then ([0, 8, 11, 14, 13, 17, 21]) else ([0, 7, 9, 11, 12, 17, 23])))) else (if k≤90365370952 then (if k≤90364586056 then (if k≤90364586050 then ([0, 9, 11, 13, 16, 19, 29]) else ([0, 9, 11, 13, 16, 19, 25])) else (if k≤90364586064 then ([0, 9, 11, 13, 16, 19, 22]) else ([0, 3, 4, 5, 5, 7, 9]))) else (if k≤90365372482 then (if k≤90365371464 then ([0, 10, 13, 16, 17, 21, 26]) else ([0, 11, 14, 17, 19, 21, 31])) else (if k≤90365372484 then ([0, 11, 14, 17, 19, 21, 28]) else ([0, 11, 14, 17, 19, 21, 25])))))

private def rowHeights14Chunk62 (k : ℕ) : List ℤ :=
  if k≤90498540618 then (if k≤90497494082 then (if k≤90481764418 then (if k≤90365503554 then (if k≤90365502024 then ([0, 8, 11, 14, 13, 18, 22]) else ([0, 10, 13, 16, 17, 18, 26])) else (if k≤90481762888 then ([0, 1, 1, 2, 2, 3, 4]) else ([0, 3, 3, 5, 6, 7, 11]))) else (if k≤90497493572 then (if k≤90497492552 then ([0, 3, 4, 4, 5, 8, 12]) else ([0, 3, 4, 4, 5, 8, 12])) else (if k≤90497493576 then ([0, 3, 4, 4, 5, 8, 12]) else ([0, 3, 4, 4, 5, 7, 11])))) else (if k≤90498474568 then (if k≤90497624642 then (if k≤90497494088 then ([0, 3, 4, 4, 5, 7, 10]) else ([0, 6, 8, 9, 10, 15, 24])) else (if k≤90497624648 then ([0, 6, 8, 9, 10, 15, 21]) else ([0, 6, 8, 7, 10, 14, 21]))) else (if k≤90498539848 then (if k≤90498476098 then ([0, 9, 12, 10, 15, 20, 31]) else ([0, 6, 8, 13, 10, 20, 27])) else (if k≤90498540108 then ([0, 3, 4, 5, 5, 7, 12]) else ([0, 6, 8, 9, 10, 12, 21]))))) else (if k≤90498542160 then (if k≤90498541642 then (if k≤90498541633 then (if k≤90498541128 then ([0, 6, 8, 11, 10, 16, 21]) else ([0, 9, 12, 13, 15, 17, 34])) else (if k≤90498541638 then ([0, 9, 12, 13, 15, 17, 30]) else ([0, 9, 12, 13, 15, 17, 29]))) else (if k≤90498542148 then (if k≤90498541644 then ([0, 9, 12, 13, 15, 17, 26]) else ([0, 3, 4, 5, 5, 7, 10])) else (if k≤90498542152 then ([0, 3, 4, 5, 5, 7, 9]) else ([0, 3, 4, 5, 5, 7, 9])))) else (if k≤90498671178 then (if k≤90498542664 then (if k≤90498542658 then ([0, 9, 12, 14, 15, 19, 29]) else ([0, 9, 12, 14, 15, 19, 24])) else (if k≤90498542672 then ([0, 9, 12, 14, 15, 19, 23]) else ([0, 6, 8, 11, 10, 14, 25]))) else (if k≤90498673218 then (if k≤90498672714 then ([0, 9, 12, 14, 15, 16, 25]) else ([0, 9, 12, 16, 15, 20, 31])) else (if k≤90498673224 then ([0, 9, 12, 16, 15, 20, 24]) else ([0, 9, 12, 16, 15, 20, 25])))))

private def rowHeights14Chunk63 (k : ℕ) : List ℤ :=
  if k≤90765926728 then (if k≤90632888900 then (if k≤90632758340 then (if k≤90632757828 then (if k≤90498803784 then ([0, 12, 16, 17, 20, 23, 29]) else ([0, 5, 7, 8, 8, 11, 15])) else (if k≤90632758338 then ([0, 11, 15, 16, 18, 21, 31]) else ([0, 11, 15, 16, 18, 21, 27]))) else (if k≤90632759364 then (if k≤90632758344 then ([0, 11, 15, 16, 18, 21, 26]) else ([0, 14, 19, 20, 23, 26, 33])) else (if k≤90632888898 then ([0, 9, 13, 16, 14, 19, 29]) else ([0, 9, 13, 16, 14, 19, 25])))) else (if k≤90749149768 then (if k≤90632889410 then (if k≤90632888904 then ([0, 9, 13, 16, 14, 19, 22]) else ([0, 5, 7, 8, 8, 9, 13])) else (if k≤90632890434 then ([0, 13, 18, 20, 21, 22, 31]) else ([0, 8, 10, 11, 14, 20, 29]))) else (if k≤90765861448 then (if k≤90749151298 then ([0, 7, 8, 10, 13, 16, 25]) else ([0, 4, 6, 3, 6, 8, 13])) else (if k≤90765862978 then ([0, 7, 11, 5, 10, 15, 23]) else ([0, 8, 14, 9, 10, 20, 31]))))) else (if k≤90765929028 then (if k≤90765928513 then (if k≤90765927498 then (if k≤90765926988 then ([0, 4, 6, 5, 6, 8, 13]) else ([0, 10, 14, 13, 16, 18, 31])) else (if k≤90765928008 then ([0, 4, 6, 5, 6, 8, 11]) else ([0, 7, 10, 9, 11, 13, 26]))) else (if k≤90765928522 then (if k≤90765928518 then ([0, 7, 10, 9, 11, 13, 22]) else ([0, 7, 10, 9, 11, 13, 23])) else (if k≤90765928524 then ([0, 7, 10, 9, 11, 13, 20]) else ([0, 9, 14, 11, 13, 19, 24])))) else (if k≤90765929544 then (if k≤90765929040 then (if k≤90765929032 then ([0, 9, 14, 11, 13, 19, 27]) else ([0, 9, 14, 11, 13, 19, 25])) else (if k≤90765929538 then ([0, 11, 16, 14, 17, 21, 31]) else ([0, 11, 16, 14, 17, 21, 28]))) else (if k≤90766058058 then (if k≤90765929552 then ([0, 11, 16, 14, 17, 21, 25]) else ([0, 2, 3, 3, 3, 4, 7])) else (if k≤90766059594 then ([0, 8, 11, 12, 13, 14, 22]) else ([0, 2, 3, 3, 3, 4, 6])))))

private def rowHeights14Chunk64 (k : ℕ) : List ℤ :=
  if k≤90767108170 then (if k≤90766977094 then (if k≤90766975564 then (if k≤90766060112 then (if k≤90766060104 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 2, 3, 3, 3, 4, 5])) else (if k≤90766190664 then ([0, 12, 17, 16, 19, 22, 28]) else ([0, 2, 3, 3, 3, 4, 6]))) else (if k≤90766976074 then (if k≤90766975576 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 5, 7, 7, 8, 9, 15])) else (if k≤90766976088 then ([0, 5, 7, 7, 8, 9, 12]) else ([0, 5, 7, 7, 8, 9, 15])))) else (if k≤90766977108 then (if k≤90766977100 then (if k≤90766977098 then ([0, 5, 7, 7, 8, 9, 15]) else ([0, 5, 7, 7, 8, 9, 13])) else (if k≤90766977106 then ([0, 5, 7, 7, 8, 9, 14]) else ([0, 5, 7, 7, 8, 9, 12]))) else (if k≤90767106634 then (if k≤90766977112 then ([0, 5, 7, 7, 8, 9, 12]) else ([0, 4, 6, 7, 6, 8, 13])) else (if k≤90767106648 then ([0, 4, 6, 7, 6, 8, 11]) else ([0, 11, 15, 17, 18, 19, 29]))))) else (if k≤90900275780 then (if k≤90900145220 then (if k≤90900144708 then (if k≤90767108178 then ([0, 11, 15, 17, 18, 19, 28]) else ([0, 11, 16, 14, 17, 23, 30])) else (if k≤90900145218 then ([0, 13, 18, 17, 21, 24, 35]) else ([0, 13, 18, 17, 21, 24, 30]))) else (if k≤90900146244 then (if k≤90900145224 then ([0, 13, 18, 17, 21, 24, 31]) else ([0, 10, 14, 13, 16, 19, 24])) else (if k≤90900275778 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 5])))) else (if k≤107526365764 then (if k≤90900276290 then (if k≤90900275784 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 12, 17, 18, 19, 21, 30])) else (if k≤90900277314 then ([0, 10, 14, 15, 16, 17, 24]) else ([0, 3, 2, 4, 5, 7, 12]))) else (if k≤107526496834 then (if k≤107526366274 then ([0, 3, 2, 4, 5, 8, 13]) else ([0, 5, 3, 6, 9, 13, 21])) else (if k≤107527414340 then ([0, 4, 3, 6, 6, 8, 13]) else ([0, 9, 7, 14, 13, 19, 29])))))

private def rowHeights14Chunk65 (k : ℕ) : List ℤ :=
  if k≤107543406658 then (if k≤107543273794 then (if k≤107543142724 then (if k≤107543077444 then (if k≤107527545410 then ([0, 7, 5, 10, 11, 15, 23]) else ([0, 1, 1, 1, 2, 3, 5])) else (if k≤107543077954 then ([0, 1, 1, 1, 2, 3, 5]) else ([0, 6, 7, 8, 10, 20, 33]))) else (if k≤107543144004 then (if k≤107543143489 then ([0, 6, 7, 8, 10, 13, 26]) else ([0, 6, 7, 8, 10, 17, 27])) else (if k≤107543144016 then ([0, 6, 7, 8, 10, 17, 24]) else ([0, 5, 6, 7, 8, 16, 27])))) else (if k≤107543405124 then (if k≤107543275074 then (if k≤107543274049 then ([0, 5, 6, 7, 8, 11, 22]) else ([0, 5, 6, 7, 8, 13, 21])) else (if k≤107543275088 then ([0, 5, 6, 7, 8, 13, 18]) else ([0, 7, 8, 9, 12, 17, 26]))) else (if k≤107543405634 then (if k≤107543405128 then ([0, 7, 8, 9, 12, 17, 25]) else ([0, 7, 8, 9, 12, 16, 25])) else (if k≤107543405640 then ([0, 7, 8, 9, 12, 16, 23]) else ([0, 7, 8, 9, 12, 15, 23]))))) else (if k≤107544192082 then (if k≤107544191300 then (if k≤107544126020 then (if k≤107543406660 then ([0, 7, 8, 9, 12, 15, 22]) else ([0, 8, 9, 10, 14, 20, 31])) else (if k≤107544126530 then ([0, 9, 10, 11, 16, 22, 35]) else ([0, 8, 11, 14, 10, 20, 29]))) else (if k≤107544192065 then (if k≤107544191572 then ([0, 4, 5, 6, 6, 8, 13]) else ([0, 9, 11, 13, 14, 17, 34])) else (if k≤107544192070 then ([0, 9, 11, 13, 14, 17, 31]) else ([0, 9, 11, 13, 14, 17, 28])))) else (if k≤107544322625 then (if k≤107544192592 then (if k≤107544192084 then ([0, 9, 11, 13, 14, 17, 26]) else ([0, 11, 14, 17, 16, 23, 30])) else (if k≤107544322370 then ([0, 7, 10, 13, 8, 16, 25]) else ([0, 7, 9, 11, 10, 13, 26]))) else (if k≤107544322642 then (if k≤107544322630 then ([0, 7, 9, 11, 10, 13, 23]) else ([0, 7, 9, 11, 10, 13, 22])) else (if k≤107544322644 then ([0, 7, 9, 11, 10, 13, 20]) else ([0, 4, 5, 6, 6, 7, 11])))))

private def rowHeights14Chunk66 (k : ℕ) : List ℤ :=
  if k≤107545371202 then (if k≤107544455234 then (if k≤107544453712 then (if k≤107544453700 then (if k≤107544323664 then ([0, 10, 13, 16, 14, 19, 24]) else ([0, 9, 11, 13, 14, 19, 27])) else (if k≤107544453704 then ([0, 9, 11, 13, 14, 19, 25]) else ([0, 9, 11, 13, 14, 19, 24]))) else (if k≤107544454216 then (if k≤107544454210 then ([0, 5, 6, 7, 8, 10, 15]) else ([0, 5, 6, 7, 8, 10, 13])) else (if k≤107544454224 then ([0, 5, 6, 7, 8, 10, 12]) else ([0, 11, 13, 15, 18, 21, 31])))) else (if k≤107545240642 then (if k≤107544455248 then (if k≤107544455236 then ([0, 11, 13, 15, 18, 21, 29]) else ([0, 11, 13, 15, 18, 21, 24])) else (if k≤107545240132 then ([0, 4, 5, 6, 6, 8, 11]) else ([0, 13, 16, 19, 20, 24, 35]))) else (if k≤107545240648 then (if k≤107545240644 then ([0, 13, 16, 19, 20, 24, 32]) else ([0, 13, 16, 19, 20, 24, 29])) else (if k≤107545241668 then ([0, 14, 17, 20, 22, 24, 31]) else ([0, 11, 14, 17, 16, 21, 31]))))) else (if k≤107677361732 then (if k≤107545372738 then (if k≤107545371208 then (if k≤107545371204 then ([0, 11, 14, 17, 16, 21, 28]) else ([0, 11, 14, 17, 16, 21, 25])) else (if k≤107545371714 then ([0, 4, 5, 6, 6, 7, 10]) else ([0, 13, 16, 19, 20, 21, 29]))) else (if k≤107661632578 then (if k≤107661632068 then ([0, 4, 3, 6, 6, 8, 13]) else ([0, 7, 5, 11, 10, 15, 23])) else (if k≤107661763138 then ([0, 9, 7, 13, 14, 19, 29]) else ([0, 3, 4, 4, 5, 8, 12])))) else (if k≤107677363268 then (if k≤107677362756 then (if k≤107677361736 then ([0, 3, 4, 4, 5, 8, 12]) else ([0, 3, 4, 4, 5, 8, 12])) else (if k≤107677363266 then ([0, 3, 4, 4, 5, 7, 11]) else ([0, 3, 4, 4, 5, 7, 10]))) else (if k≤107677492808 then (if k≤107677492802 then ([0, 7, 9, 10, 11, 17, 27]) else ([0, 7, 9, 10, 11, 17, 24])) else (if k≤107677493826 then ([0, 7, 9, 10, 11, 16, 25]) else ([0, 7, 9, 10, 11, 16, 23])))))

private def rowHeights14Chunk67 (k : ℕ) : List ℤ :=
  if k≤107678411844 then (if k≤107678409802 then (if k≤107678409028 then (if k≤107678343748 then (if k≤107677494338 then ([0, 7, 9, 10, 11, 14, 21]) else ([0, 8, 11, 10, 14, 20, 29])) else (if k≤107678344258 then ([0, 7, 10, 8, 13, 16, 25]) else ([0, 8, 9, 14, 10, 20, 31]))) else (if k≤107678409793 then (if k≤107678409292 then ([0, 4, 5, 6, 6, 8, 13]) else ([0, 7, 9, 10, 11, 13, 26])) else (if k≤107678409798 then ([0, 7, 9, 10, 11, 13, 23]) else ([0, 7, 9, 10, 11, 13, 22])))) else (if k≤107678410320 then (if k≤107678410308 then (if k≤107678409804 then ([0, 7, 9, 10, 11, 13, 20]) else ([0, 9, 11, 14, 13, 19, 27])) else (if k≤107678410312 then ([0, 9, 11, 14, 13, 19, 24]) else ([0, 9, 11, 14, 13, 19, 25]))) else (if k≤107678411332 then (if k≤107678410822 then ([0, 10, 13, 14, 16, 18, 31]) else ([0, 4, 5, 6, 6, 8, 11])) else (if k≤107678411842 then ([0, 11, 14, 16, 17, 21, 31]) else ([0, 11, 14, 16, 17, 21, 28]))))) else (if k≤107678541378 then (if k≤107678540358 then (if k≤107678540098 then (if k≤107678411856 then ([0, 11, 14, 16, 17, 21, 25]) else ([0, 9, 10, 16, 11, 22, 35])) else (if k≤107678540353 then ([0, 9, 11, 14, 13, 17, 34]) else ([0, 9, 11, 14, 13, 17, 31]))) else (if k≤107678540364 then (if k≤107678540362 then ([0, 9, 11, 14, 13, 17, 28]) else ([0, 9, 11, 14, 13, 17, 26])) else (if k≤107678540874 then ([0, 4, 5, 6, 6, 7, 11]) else ([0, 5, 6, 8, 7, 10, 15])))) else (if k≤107678542402 then (if k≤107678541392 then (if k≤107678541384 then ([0, 5, 6, 8, 7, 10, 12]) else ([0, 5, 6, 8, 7, 10, 13])) else (if k≤107678541894 then ([0, 11, 14, 16, 17, 18, 29]) else ([0, 13, 16, 20, 19, 24, 35]))) else (if k≤107678542416 then (if k≤107678542404 then ([0, 13, 16, 20, 19, 24, 32]) else ([0, 13, 16, 20, 19, 24, 29])) else (if k≤107678542914 then ([0, 4, 5, 6, 6, 7, 10]) else ([0, 11, 14, 16, 17, 23, 30])))))

private def rowHeights14Chunk68 (k : ℕ) : List ℤ :=
  if k≤107945796678 then (if k≤107929018948 then (if k≤107678672968 then (if k≤107678672962 then (if k≤107678671944 then ([0, 10, 13, 14, 16, 19, 24]) else ([0, 13, 17, 18, 21, 24, 35])) else (if k≤107678672964 then ([0, 13, 17, 18, 21, 24, 31]) else ([0, 13, 17, 18, 21, 24, 30]))) else (if k≤107812758084 then (if k≤107812627524 then ([0, 12, 16, 17, 19, 22, 28]) else ([0, 12, 16, 19, 17, 22, 28])) else (if k≤107812758594 then ([0, 6, 8, 9, 9, 10, 14]) else ([0, 6, 7, 8, 10, 14, 21])))) else (if k≤107945731138 then (if k≤107929150018 then (if k≤107929019458 then ([0, 9, 10, 12, 15, 20, 31]) else ([0, 8, 9, 11, 13, 18, 28])) else (if k≤107945730628 then ([0, 1, 2, 1, 2, 3, 4]) else ([0, 3, 5, 3, 6, 7, 11]))) else (if k≤107945796172 then (if k≤107945795908 then ([0, 6, 13, 8, 10, 20, 27]) else ([0, 3, 5, 4, 5, 7, 12])) else (if k≤107945796673 then ([0, 9, 13, 12, 15, 17, 34]) else ([0, 9, 13, 12, 15, 17, 29]))))) else (if k≤107945798722 then (if k≤107945797192 then (if k≤107945796684 then (if k≤107945796682 then ([0, 9, 13, 12, 15, 17, 30]) else ([0, 9, 13, 12, 15, 17, 26])) else (if k≤107945797188 then ([0, 3, 5, 4, 5, 7, 9]) else ([0, 3, 5, 4, 5, 7, 10]))) else (if k≤107945797702 then (if k≤107945797200 then ([0, 3, 5, 4, 5, 7, 9]) else ([0, 6, 9, 8, 10, 12, 21])) else (if k≤107945798212 then ([0, 6, 11, 8, 10, 16, 21]) else ([0, 9, 14, 12, 15, 19, 29])))) else (if k≤107945927233 then (if k≤107945798736 then (if k≤107945798724 then ([0, 9, 14, 12, 15, 19, 24]) else ([0, 9, 14, 12, 15, 19, 23])) else (if k≤107945926978 then ([0, 8, 15, 13, 11, 22, 36]) else ([0, 2, 3, 3, 3, 4, 8]))) else (if k≤107945927242 then (if k≤107945927238 then ([0, 2, 3, 3, 3, 4, 7]) else ([0, 2, 3, 3, 3, 4, 7])) else (if k≤107945927244 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 11, 15, 16, 17, 19, 30])))))

private def rowHeights14Chunk69 (k : ℕ) : List ℤ :=
  if k≤107946845254 then (if k≤107945929794 then (if k≤107945928774 then (if k≤107945928264 then (if k≤107945928258 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 5])) else (if k≤107945928272 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 9, 12, 13, 14, 15, 24]))) else (if k≤107945929284 then (if k≤107945929282 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 5])) else (if k≤107945929296 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 13, 18, 19, 20, 23, 33])))) else (if k≤107946059844 then (if k≤107946058824 then (if k≤107946058312 then ([0, 5, 8, 7, 8, 11, 15]) else ([0, 14, 20, 19, 23, 26, 33])) else (if k≤107946059842 then ([0, 11, 16, 15, 18, 21, 31]) else ([0, 11, 16, 15, 18, 21, 26]))) else (if k≤107946844748 then (if k≤107946059848 then ([0, 11, 16, 15, 18, 21, 27]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤107946844756 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 5, 7, 7, 8, 9, 15]))))) else (if k≤107946975814 then (if k≤107946845268 then (if k≤107946845260 then (if k≤107946845258 then ([0, 5, 7, 7, 8, 9, 15]) else ([0, 5, 7, 7, 8, 9, 13])) else (if k≤107946845266 then ([0, 5, 7, 7, 8, 9, 14]) else ([0, 5, 7, 7, 8, 9, 12]))) else (if k≤107946846278 then (if k≤107946845272 then ([0, 5, 7, 7, 8, 9, 12]) else ([0, 5, 7, 7, 8, 9, 15])) else (if k≤107946846292 then ([0, 5, 7, 7, 8, 9, 12]) else ([0, 5, 7, 8, 7, 9, 15])))) else (if k≤107946975828 then (if k≤107946975820 then (if k≤107946975818 then ([0, 5, 7, 8, 7, 9, 14]) else ([0, 5, 7, 8, 7, 9, 12])) else (if k≤107946975826 then ([0, 5, 7, 8, 7, 9, 15]) else ([0, 5, 7, 8, 7, 9, 13]))) else (if k≤107946976330 then (if k≤107946975832 then ([0, 5, 7, 8, 7, 9, 12]) else ([0, 6, 8, 9, 9, 10, 15])) else (if k≤107946976338 then ([0, 6, 8, 9, 9, 10, 15]) else ([0, 13, 17, 19, 20, 21, 33])))))

private def rowHeights14Chunk70 (k : ℕ) : List ℤ :=
  if k≤124858278472 then (if k≤124723143234 then (if k≤108080145474 then (if k≤108080014404 then (if k≤107946977362 then ([0, 13, 17, 19, 20, 21, 30]) else ([0, 12, 17, 16, 20, 23, 29])) else (if k≤108080144964 then ([0, 2, 3, 3, 3, 4, 5]) else ([0, 13, 18, 19, 20, 22, 31]))) else (if k≤124723012164 then (if k≤124723012162 then ([0, 7, 8, 9, 11, 15, 23]) else ([0, 7, 8, 9, 11, 15, 22])) else (if k≤124723012674 then ([0, 7, 8, 9, 11, 14, 21]) else ([0, 6, 7, 8, 9, 12, 18])))) else (if k≤124724061250 then (if k≤124724060740 then (if k≤124724060738 then ([0, 5, 6, 7, 7, 9, 13]) else ([0, 5, 6, 7, 7, 9, 12])) else (if k≤124724060752 then ([0, 5, 6, 7, 7, 9, 11]) else ([0, 11, 13, 15, 16, 19, 27]))) else (if k≤124858278466 then (if k≤124724191810 then ([0, 9, 11, 13, 12, 15, 21]) else ([0, 5, 6, 7, 7, 9, 13])) else (if k≤124858278468 then ([0, 5, 6, 7, 7, 9, 12]) else ([0, 5, 6, 7, 7, 9, 11]))))) else (if k≤125125666882 then (if k≤125125665346 then (if k≤124858280002 then (if k≤124858278978 then ([0, 9, 11, 12, 13, 15, 21]) else ([0, 13, 16, 17, 19, 21, 29])) else (if k≤124858409538 then ([0, 11, 13, 16, 15, 19, 27]) else ([0, 5, 7, 6, 7, 9, 13]))) else (if k≤125125665352 then (if k≤125125665348 then ([0, 5, 7, 6, 7, 9, 11]) else ([0, 5, 7, 6, 7, 9, 12])) else (if k≤125125665858 then ([0, 13, 17, 16, 19, 21, 29]) else ([0, 9, 12, 11, 13, 15, 21])))) else (if k≤141886103876 then (if k≤141886038596 then (if k≤125125796418 then ([0, 3, 4, 4, 4, 5, 7]) else ([0, 8, 3, 6, 12, 16, 29])) else (if k≤141886039106 then ([0, 7, 2, 4, 8, 14, 21]) else ([0, 2, 1, 2, 2, 4, 7]))) else (if k≤141886104148 then (if k≤141886104140 then ([0, 8, 5, 10, 12, 16, 33]) else ([0, 8, 5, 10, 12, 16, 31])) else (if k≤141886104641 then ([0, 7, 4, 8, 9, 14, 28]) else ([0, 7, 4, 8, 9, 14, 31])))))

private def rowHeights14Chunk71 (k : ℕ) : List ℤ :=
  if k≤141886235220 then (if k≤141886105684 then (if k≤141886104660 then (if k≤141886104652 then (if k≤141886104650 then ([0, 7, 4, 8, 9, 14, 27]) else ([0, 7, 4, 8, 9, 14, 30])) else (if k≤141886104658 then ([0, 7, 4, 8, 9, 14, 26]) else ([0, 7, 4, 8, 9, 14, 29]))) else (if k≤141886105168 then (if k≤141886104664 then ([0, 7, 4, 8, 9, 14, 25]) else ([0, 11, 6, 12, 13, 22, 31])) else (if k≤141886105670 then ([0, 3, 2, 4, 5, 6, 13]) else ([0, 3, 2, 4, 5, 6, 11])))) else (if k≤141886235206 then (if k≤141886234946 then (if k≤141886106704 then ([0, 9, 5, 10, 11, 18, 25]) else ([0, 3, 1, 2, 3, 6, 9])) else (if k≤141886235201 then ([0, 2, 1, 2, 3, 4, 8]) else ([0, 2, 1, 2, 3, 4, 9]))) else (if k≤141886235212 then (if k≤141886235210 then ([0, 2, 1, 2, 3, 4, 8]) else ([0, 2, 1, 2, 3, 4, 9])) else (if k≤141886235218 then ([0, 2, 1, 2, 3, 4, 7]) else ([0, 2, 1, 2, 3, 4, 8]))))) else (if k≤141886366280 then (if k≤141886236240 then (if k≤141886235722 then (if k≤141886235224 then ([0, 2, 1, 2, 3, 4, 7]) else ([0, 5, 2, 4, 6, 10, 21])) else (if k≤141886235730 then ([0, 5, 2, 4, 6, 10, 19]) else ([0, 8, 3, 6, 9, 16, 23]))) else (if k≤141886236754 then (if k≤141886236742 then ([0, 2, 1, 2, 3, 4, 9]) else ([0, 2, 1, 2, 3, 4, 7])) else (if k≤141886237264 then ([0, 7, 3, 6, 9, 14, 19]) else ([0, 2, 1, 2, 3, 4, 6])))) else (if k≤141886367816 then (if k≤141886367810 then (if k≤141886366792 then ([0, 9, 4, 8, 11, 18, 28]) else ([0, 2, 1, 2, 3, 4, 6])) else (if k≤141886367812 then ([0, 2, 1, 2, 3, 4, 7]) else ([0, 2, 1, 2, 3, 4, 6]))) else (if k≤141887152724 then (if k≤141886367824 then ([0, 2, 1, 2, 3, 4, 5]) else ([0, 4, 3, 6, 6, 8, 15])) else (if k≤141887153234 then ([0, 8, 6, 12, 11, 16, 29]) else ([0, 8, 6, 12, 11, 16, 31])))))

private def rowHeights14Chunk72 (k : ℕ) : List ℤ :=
  if k≤141902816340 then (if k≤141902815556 then (if k≤141887283796 then (if k≤141887154260 then (if k≤141887153240 then ([0, 8, 6, 12, 11, 16, 25]) else ([0, 4, 3, 6, 7, 8, 14])) else (if k≤141887283794 then ([0, 6, 4, 8, 9, 12, 21]) else ([0, 6, 4, 8, 9, 12, 23]))) else (if k≤141887284306 then (if k≤141887283800 then ([0, 6, 4, 8, 9, 12, 19]) else ([0, 3, 2, 4, 4, 6, 11])) else (if k≤141887285330 then ([0, 3, 2, 4, 5, 6, 10]) else ([0, 4, 3, 2, 4, 8, 13])))) else (if k≤141902816326 then (if k≤141902815828 then (if k≤141902815820 then ([0, 8, 7, 6, 12, 16, 35]) else ([0, 8, 7, 6, 12, 16, 29])) else (if k≤141902816321 then ([0, 7, 6, 5, 10, 14, 28]) else ([0, 7, 6, 5, 10, 14, 29]))) else (if k≤141902816332 then (if k≤141902816330 then ([0, 7, 6, 5, 10, 14, 30]) else ([0, 7, 6, 5, 10, 14, 31])) else (if k≤141902816338 then ([0, 7, 6, 5, 10, 14, 25]) else ([0, 7, 6, 5, 10, 14, 26]))))) else (if k≤141902881861 then (if k≤141902817364 then (if k≤141902816848 then (if k≤141902816344 then ([0, 7, 6, 5, 10, 14, 27]) else ([0, 11, 9, 7, 14, 22, 30])) else (if k≤141902817350 then ([0, 6, 5, 4, 8, 12, 25]) else ([0, 6, 5, 4, 8, 12, 23]))) else (if k≤141902881100 then (if k≤141902818384 then ([0, 9, 7, 5, 10, 18, 26]) else ([0, 1, 1, 1, 1, 2, 4])) else (if k≤141902881108 then ([0, 1, 1, 1, 1, 2, 4]) else ([0, 7, 8, 9, 11, 14, 34])))) else (if k≤141902882885 then (if k≤141902881873 then (if k≤141902881865 then ([0, 7, 8, 9, 11, 14, 33]) else ([0, 7, 8, 9, 11, 14, 31])) else (if k≤141902882128 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 6, 7, 8, 10, 12, 29]))) else (if k≤141902947400 then (if k≤141902883924 then ([0, 9, 10, 11, 13, 18, 31]) else ([0, 11, 10, 9, 16, 22, 35])) else (if k≤141902948420 then ([0, 10, 9, 8, 14, 20, 31]) else ([0, 1, 1, 1, 1, 2, 4])))))

private def rowHeights14Chunk73 (k : ℕ) : List ℤ :=
  if k≤141903013955 then (if k≤141903012425 then (if k≤141903012178 then (if k≤141903012170 then (if k≤141903012166 then ([0, 1, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 1, 2, 4])) else (if k≤141903012172 then ([0, 1, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 1, 2, 4]))) else (if k≤141903012184 then (if k≤141903012180 then ([0, 1, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 1, 2, 4])) else (if k≤141903012421 then ([0, 6, 7, 8, 9, 12, 29]) else ([0, 6, 7, 8, 9, 12, 28])))) else (if k≤141903012937 then (if k≤141903012688 then (if k≤141903012433 then ([0, 6, 7, 8, 9, 12, 27]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤141903012931 then ([0, 5, 6, 7, 8, 10, 25]) else ([0, 5, 6, 7, 8, 10, 23]))) else (if k≤141903013200 then (if k≤141903012945 then ([0, 5, 6, 7, 8, 10, 22]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤141903013464 then ([0, 8, 9, 10, 11, 16, 27]) else ([0, 4, 5, 6, 7, 8, 20]))))) else (if k≤141903079490 then (if k≤141903014484 then (if k≤141903013969 then (if k≤141903013957 then ([0, 4, 5, 6, 7, 8, 19]) else ([0, 4, 5, 6, 7, 8, 17])) else (if k≤141903014224 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 7, 8, 9, 10, 14, 24]))) else (if k≤141903077960 then (if k≤141903014994 then ([0, 6, 7, 8, 9, 12, 21]) else ([0, 10, 9, 8, 15, 20, 32])) else (if k≤141903078472 then ([0, 9, 8, 7, 13, 18, 29]) else ([0, 8, 7, 6, 11, 16, 24])))) else (if k≤141903143240 then (if k≤141903079496 then (if k≤141903079492 then ([0, 8, 7, 6, 11, 16, 25]) else ([0, 8, 7, 6, 11, 16, 26])) else (if k≤141903079504 then ([0, 8, 7, 6, 11, 16, 21]) else ([0, 1, 1, 1, 1, 2, 3]))) else (if k≤141903145025 then (if k≤141903144024 then ([0, 9, 10, 11, 14, 18, 29]) else ([0, 8, 9, 10, 13, 16, 32])) else (if k≤141903145036 then ([0, 8, 9, 10, 13, 16, 29]) else ([0, 8, 9, 10, 13, 16, 26])))))

private def rowHeights14Chunk74 (k : ℕ) : List ℤ :=
  if k≤141904061521 then (if k≤141903929684 then (if k≤141903864914 then (if k≤141903146064 then (if k≤141903145048 then ([0, 8, 9, 10, 13, 16, 25]) else ([0, 12, 13, 14, 17, 24, 31])) else (if k≤141903864404 then ([0, 2, 2, 2, 3, 4, 7]) else ([0, 2, 2, 2, 3, 4, 7]))) else (if k≤141903864920 then (if k≤141903864916 then ([0, 2, 2, 2, 3, 4, 7]) else ([0, 2, 2, 2, 3, 4, 7])) else (if k≤141903865940 then ([0, 2, 2, 2, 3, 4, 7]) else ([0, 4, 5, 6, 4, 8, 15])))) else (if k≤141904060756 then (if k≤141903930460 then (if k≤141903930449 then ([0, 8, 10, 12, 13, 16, 35]) else ([0, 8, 10, 12, 13, 16, 29])) else (if k≤141904060754 then ([0, 3, 4, 5, 3, 6, 12]) else ([0, 3, 4, 5, 3, 6, 11]))) else (if k≤141904061009 then (if k≤141904060760 then ([0, 3, 4, 5, 3, 6, 10]) else ([0, 6, 8, 10, 9, 12, 27])) else (if k≤141904061020 then ([0, 6, 8, 10, 9, 12, 21]) else ([0, 3, 4, 5, 5, 6, 13]))))) else (if k≤141904979032 then (if k≤141904192600 then (if k≤141904062545 then (if k≤141904061530 then ([0, 3, 4, 5, 5, 6, 11]) else ([0, 6, 8, 10, 11, 12, 25])) else (if k≤141904062550 then ([0, 6, 8, 10, 11, 12, 23]) else ([0, 5, 6, 7, 8, 10, 15]))) else (if k≤141904193624 then (if k≤141904193620 then ([0, 10, 12, 14, 17, 20, 31]) else ([0, 10, 12, 14, 17, 20, 29])) else (if k≤141904979020 then ([0, 11, 14, 17, 18, 22, 35]) else ([0, 11, 14, 17, 18, 22, 31])))) else (if k≤141905109592 then (if k≤141904980052 then (if k≤141904980044 then ([0, 10, 13, 16, 18, 20, 31]) else ([0, 10, 13, 16, 18, 20, 29])) else (if k≤141905109580 then ([0, 10, 13, 16, 15, 20, 31]) else ([0, 10, 13, 16, 15, 20, 29]))) else (if k≤141905110104 then (if k≤141905110090 then ([0, 3, 4, 5, 5, 6, 10]) else ([0, 3, 4, 5, 5, 6, 8])) else (if k≤141905111110 then ([0, 8, 11, 14, 15, 16, 29]) else ([0, 8, 11, 14, 15, 16, 26])))))

private def rowHeights14Chunk75 (k : ℕ) : List ℤ :=
  if k≤142020323398 then (if k≤141919790148 then (if k≤141905111128 then (if k≤141905111122 then (if k≤141905111116 then ([0, 8, 11, 14, 15, 16, 23]) else ([0, 8, 11, 14, 15, 16, 25])) else (if k≤141905111124 then ([0, 8, 11, 14, 15, 16, 22]) else ([0, 8, 11, 14, 15, 16, 19]))) else (if k≤141919789636 then (if k≤141919659076 then ([0, 11, 8, 13, 15, 22, 36]) else ([0, 10, 7, 11, 15, 20, 33])) else (if k≤141919790146 then ([0, 3, 2, 3, 4, 6, 9]) else ([0, 3, 2, 3, 4, 6, 10])))) else (if k≤142020321868 then (if k≤141919790160 then (if k≤141919790152 then ([0, 3, 2, 3, 4, 6, 9]) else ([0, 3, 2, 3, 4, 6, 8])) else (if k≤141919791172 then ([0, 7, 5, 8, 11, 14, 23]) else ([0, 4, 3, 5, 6, 8, 16]))) else (if k≤142020322380 then (if k≤142020322378 then ([0, 6, 4, 7, 8, 12, 23]) else ([0, 6, 4, 7, 8, 12, 25])) else (if k≤142020322888 then ([0, 10, 6, 11, 12, 20, 29]) else ([0, 6, 5, 8, 10, 12, 25]))))) else (if k≤142020452940 then (if k≤142020324420 then (if k≤142020323908 then (if k≤142020323404 then ([0, 6, 5, 8, 10, 12, 23]) else ([0, 10, 7, 12, 14, 20, 33])) else (if k≤142020324418 then ([0, 8, 5, 9, 10, 16, 24]) else ([0, 8, 5, 9, 10, 16, 27]))) else (if k≤142020324432 then (if k≤142020324424 then ([0, 8, 5, 9, 10, 16, 23]) else ([0, 8, 5, 9, 10, 16, 22])) else (if k≤142020452938 then ([0, 8, 6, 9, 12, 16, 31]) else ([0, 8, 6, 9, 12, 16, 33])))) else (if k≤142020454474 then (if k≤142020453960 then (if k≤142020453450 then ([0, 3, 2, 3, 4, 6, 12]) else ([0, 10, 6, 9, 12, 20, 31])) else (if k≤142020454470 then ([0, 5, 4, 6, 8, 10, 21]) else ([0, 5, 4, 6, 8, 10, 19]))) else (if k≤142020454980 then (if k≤142020454978 then ([0, 3, 2, 3, 4, 6, 9]) else ([0, 3, 2, 3, 4, 6, 10])) else (if k≤142020454984 then ([0, 3, 2, 3, 4, 6, 9]) else ([0, 3, 2, 3, 4, 6, 8])))))

private def rowHeights14Chunk76 (k : ℕ) : List ℤ :=
  if k≤142021503058 then (if k≤142021371980 then (if k≤142021370954 then (if k≤142020585544 then (if k≤142020455490 then ([0, 7, 4, 6, 8, 14, 21]) else ([0, 9, 7, 10, 14, 18, 26])) else (if k≤142021370444 then ([0, 4, 3, 6, 6, 8, 15]) else ([0, 6, 4, 9, 8, 12, 21]))) else (if k≤142021370968 then (if k≤142021370956 then ([0, 6, 4, 9, 8, 12, 23]) else ([0, 6, 4, 9, 8, 12, 19])) else (if k≤142021371974 then ([0, 8, 7, 12, 14, 16, 33]) else ([0, 8, 7, 12, 14, 16, 29])))) else (if k≤142021501528 then (if k≤142021501514 then (if k≤142021371988 then ([0, 8, 7, 12, 14, 16, 27]) else ([0, 8, 6, 11, 12, 16, 29])) else (if k≤142021501516 then ([0, 8, 6, 11, 12, 16, 31]) else ([0, 8, 6, 11, 12, 16, 25]))) else (if k≤142021503046 then (if k≤142021502026 then ([0, 3, 2, 4, 4, 6, 11]) else ([0, 7, 6, 10, 12, 14, 29])) else (if k≤142021503050 then ([0, 7, 6, 10, 12, 14, 25]) else ([0, 7, 6, 10, 12, 14, 23]))))) else (if k≤142037036098 then (if k≤142037034568 then (if k≤142037034058 then (if k≤142037033548 then ([0, 4, 5, 3, 6, 8, 16]) else ([0, 6, 8, 5, 10, 12, 25])) else (if k≤142037034060 then ([0, 6, 8, 5, 10, 12, 23]) else ([0, 10, 12, 7, 14, 20, 33]))) else (if k≤142037035084 then (if k≤142037035078 then ([0, 6, 7, 4, 8, 12, 23]) else ([0, 6, 7, 4, 8, 12, 25])) else (if k≤142037035588 then ([0, 10, 11, 6, 12, 20, 29]) else ([0, 8, 9, 5, 10, 16, 24])))) else (if k≤142037098828 then (if k≤142037036104 then (if k≤142037036100 then ([0, 8, 9, 5, 10, 16, 23]) else ([0, 8, 9, 5, 10, 16, 27])) else (if k≤142037036112 then ([0, 8, 9, 5, 10, 16, 22]) else ([0, 1, 1, 1, 1, 2, 4]))) else (if k≤142037099848 then (if k≤142037099593 then ([0, 3, 4, 4, 5, 6, 14]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤142037100613 then ([0, 3, 4, 4, 5, 6, 14]) else ([0, 1, 1, 1, 1, 2, 3])))))

private def rowHeights14Chunk77 (k : ℕ) : List ℤ :=
  if k≤142037231940 then (if k≤142037230408 then (if k≤142037101656 then (if k≤142037101644 then (if k≤142037101633 then ([0, 4, 5, 5, 6, 8, 16]) else ([0, 4, 5, 5, 6, 8, 14])) else (if k≤142037101652 then ([0, 4, 5, 5, 6, 8, 13]) else ([0, 4, 5, 5, 6, 8, 13]))) else (if k≤142037229900 then (if k≤142037229898 then ([0, 1, 1, 1, 1, 2, 4]) else ([0, 1, 1, 1, 1, 2, 4])) else (if k≤142037230153 then ([0, 8, 10, 11, 12, 16, 37]) else ([0, 1, 1, 1, 1, 2, 3])))) else (if k≤142037231683 then (if k≤142037230920 then (if k≤142037230665 then ([0, 6, 8, 9, 10, 12, 27]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤142037231192 then ([0, 10, 12, 13, 14, 20, 33]) else ([0, 5, 7, 8, 9, 10, 25]))) else (if k≤142037231689 then (if k≤142037231685 then ([0, 5, 7, 8, 9, 10, 23]) else ([0, 5, 7, 8, 9, 10, 22])) else (if k≤142037231938 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 1, 1, 1, 1, 2, 3]))))) else (if k≤142037232714 then (if k≤142037232204 then (if k≤142037231952 then (if k≤142037231944 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤142037232193 then ([0, 9, 11, 12, 13, 18, 36]) else ([0, 9, 11, 12, 13, 18, 31]))) else (if k≤142037232216 then (if k≤142037232212 then ([0, 9, 11, 12, 13, 18, 30]) else ([0, 9, 11, 12, 13, 18, 29])) else (if k≤142037232705 then ([0, 7, 9, 10, 11, 14, 28]) else ([0, 7, 9, 10, 11, 14, 25])))) else (if k≤142037297224 then (if k≤142037232728 then (if k≤142037232722 then ([0, 7, 9, 10, 11, 14, 24]) else ([0, 7, 9, 10, 11, 14, 21])) else (if k≤142037233232 then ([0, 11, 13, 14, 15, 22, 29]) else ([0, 9, 11, 8, 13, 18, 28]))) else (if k≤142037363784 then (if k≤142037362764 then ([0, 3, 4, 4, 5, 6, 10]) else ([0, 4, 5, 5, 6, 8, 11])) else (if k≤142038082124 then ([0, 4, 5, 4, 6, 8, 15]) else ([0, 3, 4, 3, 5, 6, 12])))))

private def rowHeights14Chunk78 (k : ℕ) : List ℤ :=
  if k≤142038278729 then (if k≤142038148188 then (if k≤142038083660 then (if k≤142038082648 then (if k≤142038082636 then ([0, 3, 4, 3, 5, 6, 11]) else ([0, 3, 4, 3, 5, 6, 10])) else (if k≤142038083654 then ([0, 4, 5, 4, 6, 8, 15]) else ([0, 4, 5, 4, 6, 8, 15]))) else (if k≤142038147404 then (if k≤142038083668 then ([0, 4, 5, 4, 6, 8, 13]) else ([0, 2, 2, 3, 2, 4, 7])) else (if k≤142038148169 then ([0, 6, 8, 9, 10, 12, 27]) else ([0, 6, 8, 9, 10, 12, 21])))) else (if k≤142038150232 then (if k≤142038149212 then (if k≤142038149189 then ([0, 8, 11, 12, 14, 16, 37]) else ([0, 8, 11, 12, 14, 16, 27])) else (if k≤142038150228 then ([0, 10, 13, 15, 16, 20, 31]) else ([0, 10, 13, 15, 16, 20, 29]))) else (if k≤142038278476 then (if k≤142038278474 then ([0, 2, 2, 3, 2, 4, 7]) else ([0, 2, 2, 3, 2, 4, 7])) else (if k≤142038278488 then ([0, 2, 2, 3, 2, 4, 7]) else ([0, 8, 10, 13, 12, 16, 35]))))) else (if k≤142038280270 then (if k≤142038279768 then (if k≤142038279241 then (if k≤142038278748 then ([0, 8, 10, 13, 12, 16, 29]) else ([0, 3, 4, 5, 5, 6, 13])) else (if k≤142038279258 then ([0, 3, 4, 5, 5, 6, 11]) else ([0, 5, 6, 8, 7, 10, 15]))) else (if k≤142038280261 then (if k≤142038280259 then ([0, 7, 10, 12, 13, 14, 35]) else ([0, 7, 10, 12, 13, 14, 32])) else (if k≤142038280265 then ([0, 7, 10, 12, 13, 14, 30]) else ([0, 7, 10, 12, 13, 14, 27])))) else (if k≤142038280284 then (if k≤142038280278 then (if k≤142038280273 then ([0, 7, 10, 12, 13, 14, 29]) else ([0, 7, 10, 12, 13, 14, 26])) else (if k≤142038280282 then ([0, 7, 10, 12, 13, 14, 24]) else ([0, 7, 10, 12, 13, 14, 21]))) else (if k≤142038280792 then (if k≤142038280788 then ([0, 11, 14, 18, 17, 22, 35]) else ([0, 11, 14, 18, 17, 22, 31])) else (if k≤142038281298 then ([0, 3, 4, 5, 5, 6, 10]) else ([0, 3, 4, 5, 5, 6, 8])))))

private def rowHeights14Chunk79 (k : ℕ) : List ℤ :=
  if k≤142171448385 then (if k≤142154540100 then (if k≤142039328842 then (if k≤142038411352 then (if k≤142038411340 then ([0, 11, 15, 16, 19, 22, 35]) else ([0, 11, 15, 16, 19, 22, 31])) else (if k≤142039197772 then ([0, 5, 7, 8, 9, 10, 15]) else ([0, 9, 13, 16, 17, 18, 29]))) else (if k≤142054007880 then (if k≤142039328844 then ([0, 9, 13, 16, 17, 18, 25]) else ([0, 10, 8, 11, 14, 20, 29])) else (if k≤142054008900 then ([0, 8, 7, 10, 13, 16, 25]) else ([0, 9, 8, 11, 13, 18, 28])))) else (if k≤142171317324 then (if k≤142154671170 then (if k≤142154670660 then ([0, 10, 9, 12, 15, 20, 31]) else ([0, 7, 6, 8, 10, 14, 21])) else (if k≤142171251780 then ([0, 9, 10, 7, 14, 18, 26]) else ([0, 3, 4, 4, 5, 6, 10]))) else (if k≤142171447620 then (if k≤142171319364 then ([0, 4, 5, 5, 6, 8, 11]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤142171447884 then ([0, 10, 13, 14, 15, 20, 33]) else ([0, 7, 10, 11, 12, 14, 28]))))) else (if k≤142171449924 then (if k≤142171448900 then (if k≤142171448394 then (if k≤142171448390 then ([0, 7, 10, 11, 12, 14, 25]) else ([0, 7, 10, 11, 12, 14, 24])) else (if k≤142171448396 then ([0, 7, 10, 11, 12, 14, 21]) else ([0, 12, 15, 16, 17, 24, 33]))) else (if k≤142171448912 then (if k≤142171448904 then ([0, 12, 15, 16, 17, 24, 32]) else ([0, 12, 15, 16, 17, 24, 31])) else (if k≤142171449414 then ([0, 6, 9, 10, 11, 12, 21]) else ([0, 11, 14, 15, 16, 22, 30])))) else (if k≤142171579464 then (if k≤142171450436 then (if k≤142171450434 then ([0, 8, 11, 12, 13, 16, 24]) else ([0, 8, 11, 12, 13, 16, 21])) else (if k≤142171450448 then ([0, 8, 11, 12, 13, 16, 19]) else ([0, 3, 4, 4, 5, 6, 8]))) else (if k≤142172365900 then (if k≤142171580484 then ([0, 3, 4, 4, 5, 6, 8]) else ([0, 10, 14, 15, 17, 20, 31])) else (if k≤142172365908 then ([0, 10, 14, 15, 17, 20, 29]) else ([0, 10, 14, 17, 15, 20, 29])))))

private def rowHeights14Chunk80 (k : ℕ) : List ℤ :=
  if k≤142288758868 then (if k≤142172497990 then (if k≤142172496972 then (if k≤142172496966 then (if k≤142172496468 then ([0, 10, 14, 17, 15, 20, 31]) else ([0, 4, 6, 7, 7, 8, 14])) else (if k≤142172496970 then ([0, 4, 6, 7, 7, 8, 13]) else ([0, 4, 6, 7, 7, 8, 11]))) else (if k≤142172496980 then (if k≤142172496978 then ([0, 4, 6, 7, 7, 8, 13]) else ([0, 4, 6, 7, 7, 8, 11])) else (if k≤142172496984 then ([0, 4, 6, 7, 7, 8, 10]) else ([0, 9, 14, 16, 17, 18, 31])))) else (if k≤142288757836 then (if k≤142288757324 then (if k≤142172498004 then ([0, 9, 14, 16, 17, 18, 23]) else ([0, 4, 4, 5, 6, 8, 15])) else (if k≤142288757834 then ([0, 4, 4, 5, 6, 8, 15]) else ([0, 4, 4, 5, 6, 8, 15]))) else (if k≤142288758854 then (if k≤142288757848 then ([0, 4, 4, 5, 6, 8, 13]) else ([0, 3, 3, 4, 5, 6, 12])) else (if k≤142288758860 then ([0, 3, 3, 4, 5, 6, 11]) else ([0, 3, 3, 4, 5, 6, 10]))))) else (if k≤142305469004 then (if k≤142288888906 then (if k≤142288888396 then (if k≤142288888394 then ([0, 4, 4, 5, 6, 8, 15]) else ([0, 4, 4, 5, 6, 8, 15])) else (if k≤142288888408 then ([0, 4, 4, 5, 6, 8, 13]) else ([0, 4, 4, 5, 6, 8, 15]))) else (if k≤142288889930 then (if k≤142288889926 then ([0, 3, 3, 4, 5, 6, 12]) else ([0, 3, 3, 4, 5, 6, 11])) else (if k≤142288889938 then ([0, 3, 3, 4, 5, 6, 10]) else ([0, 4, 6, 3, 6, 8, 15])))) else (if k≤142305470534 then (if k≤142305469516 then (if k≤142305469514 then ([0, 8, 12, 7, 14, 16, 33]) else ([0, 8, 12, 7, 14, 16, 29])) else (if k≤142305469528 then ([0, 8, 12, 7, 14, 16, 27]) else ([0, 6, 9, 4, 8, 12, 21]))) else (if k≤142305470548 then (if k≤142305470540 then ([0, 6, 9, 4, 8, 12, 23]) else ([0, 6, 9, 4, 8, 12, 19])) else (if k≤142305534284 then ([0, 2, 3, 2, 2, 4, 7]) else ([0, 8, 12, 11, 14, 16, 37])))))

private def rowHeights14Chunk81 (k : ℕ) : List ℤ :=
  if k≤142305667145 then (if k≤142305665368 then (if k≤142305537108 then (if k≤142305536069 then (if k≤142305535068 then ([0, 8, 12, 11, 14, 16, 27]) else ([0, 6, 9, 8, 10, 12, 27])) else (if k≤142305536092 then ([0, 6, 9, 8, 10, 12, 21]) else ([0, 10, 15, 13, 16, 20, 29]))) else (if k≤142305665354 then (if k≤142305537112 then ([0, 10, 15, 13, 16, 20, 31]) else ([0, 4, 6, 5, 4, 8, 15])) else (if k≤142305665356 then ([0, 4, 6, 5, 4, 8, 13]) else ([0, 4, 6, 5, 4, 8, 15])))) else (if k≤142305666138 then (if k≤142305665628 then (if k≤142305665609 then ([0, 2, 3, 3, 3, 4, 9]) else ([0, 2, 3, 3, 3, 4, 7])) else (if k≤142305666121 then ([0, 8, 12, 13, 14, 16, 35]) else ([0, 8, 12, 13, 14, 16, 29]))) else (if k≤142305667139 then (if k≤142305666648 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 6, 9, 10, 11, 12, 30])) else (if k≤142305667141 then ([0, 6, 9, 10, 11, 12, 27]) else ([0, 6, 9, 10, 11, 12, 26]))))) else (if k≤142305668178 then (if k≤142305667162 then (if k≤142305667153 then (if k≤142305667150 then ([0, 6, 9, 10, 11, 12, 23]) else ([0, 6, 9, 10, 11, 12, 25])) else (if k≤142305667158 then ([0, 6, 9, 10, 11, 12, 22]) else ([0, 6, 9, 10, 11, 12, 21]))) else (if k≤142305667668 then (if k≤142305667164 then ([0, 6, 9, 10, 11, 12, 18]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤142305667672 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 10, 15, 16, 17, 20, 33])))) else (if k≤142306583644 then (if k≤142305798220 then (if k≤142305668184 then ([0, 10, 15, 16, 17, 20, 27]) else ([0, 10, 15, 14, 17, 20, 31])) else (if k≤142305798232 then ([0, 10, 15, 14, 17, 20, 29]) else ([0, 4, 6, 6, 7, 8, 13]))) else (if k≤142306714204 then (if k≤142306584668 then ([0, 4, 6, 6, 7, 8, 13]) else ([0, 4, 6, 7, 6, 8, 13])) else (if k≤142306714714 then ([0, 4, 6, 7, 7, 8, 14]) else ([0, 8, 12, 14, 15, 16, 29])))))

private def rowHeights14Chunk82 (k : ℕ) : List ℤ :=
  if k≤142574101068 then (if k≤142439883850 then (if k≤142439752788 then (if k≤142306715740 then (if k≤142306715738 then ([0, 8, 12, 14, 15, 16, 27]) else ([0, 8, 12, 14, 15, 16, 23])) else (if k≤142439752780 then ([0, 11, 16, 15, 19, 22, 35]) else ([0, 11, 16, 15, 19, 22, 31]))) else (if k≤142439883348 then (if k≤142439883340 then ([0, 2, 3, 3, 3, 4, 6]) else ([0, 2, 3, 3, 3, 4, 6])) else (if k≤142439883846 then ([0, 9, 14, 15, 16, 18, 31]) else ([0, 9, 14, 15, 16, 18, 30])))) else (if k≤142439883864 then (if k≤142439883858 then (if k≤142439883852 then ([0, 9, 14, 15, 16, 18, 25]) else ([0, 9, 14, 15, 16, 18, 29])) else (if k≤142439883860 then ([0, 9, 14, 15, 16, 18, 24]) else ([0, 9, 14, 15, 16, 18, 23]))) else (if k≤142439884884 then (if k≤142439884870 then ([0, 7, 11, 12, 13, 14, 24]) else ([0, 7, 11, 12, 13, 14, 18])) else (if k≤142573970508 then ([0, 5, 8, 7, 9, 10, 15]) else ([0, 2, 3, 3, 3, 4, 6]))))) else (if k≤159065973328 then (if k≤142574102604 then (if k≤142574101580 then (if k≤142574101578 then ([0, 10, 16, 17, 18, 20, 33]) else ([0, 10, 16, 17, 18, 20, 27])) else (if k≤142574102598 then ([0, 8, 13, 14, 15, 16, 27]) else ([0, 8, 13, 14, 15, 16, 21]))) else (if k≤159065973316 then (if k≤159065973314 then ([0, 3, 2, 4, 5, 7, 11]) else ([0, 3, 2, 4, 5, 7, 12])) else (if k≤159065973320 then ([0, 3, 2, 4, 5, 7, 10]) else ([0, 3, 2, 4, 5, 7, 9])))) else (if k≤159082684994 then (if k≤159065974850 then (if k≤159065973826 then ([0, 8, 5, 10, 12, 19, 30]) else ([0, 7, 5, 10, 13, 16, 25])) else (if k≤159066104386 then ([0, 7, 4, 8, 12, 17, 27]) else ([0, 9, 8, 7, 14, 19, 29]))) else (if k≤159082685000 then (if k≤159082684996 then ([0, 9, 8, 7, 14, 19, 30]) else ([0, 9, 8, 7, 14, 19, 31])) else (if k≤159082685008 then ([0, 9, 8, 7, 14, 19, 24]) else ([0, 8, 7, 6, 12, 17, 26])))))

private def rowHeights14Chunk83 (k : ℕ) : List ℤ :=
  if k≤159082752070 then (if k≤159082750548 then (if k≤159082750280 then (if k≤159082750274 then (if k≤159082686530 then ([0, 7, 6, 5, 10, 15, 23]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤159082750276 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 1, 1, 1, 1, 2, 3]))) else (if k≤159082750529 then (if k≤159082750288 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 9, 10, 11, 13, 17, 34])) else (if k≤159082750540 then ([0, 9, 10, 11, 13, 17, 30]) else ([0, 9, 10, 11, 13, 17, 28])))) else (if k≤159082751058 then (if k≤159082751041 then (if k≤159082750552 then ([0, 9, 10, 11, 13, 17, 27]) else ([0, 8, 9, 10, 12, 15, 30])) else (if k≤159082751050 then ([0, 8, 9, 10, 12, 15, 27]) else ([0, 8, 9, 10, 12, 15, 25]))) else (if k≤159082751568 then (if k≤159082751064 then ([0, 8, 9, 10, 12, 15, 23]) else ([0, 12, 13, 14, 16, 23, 30])) else (if k≤159082752065 then ([0, 7, 8, 9, 11, 13, 26]) else ([0, 7, 8, 9, 11, 13, 24]))))) else (if k≤159082881618 then (if k≤159082753104 then (if k≤159082752084 then (if k≤159082752082 then ([0, 7, 8, 9, 11, 13, 21]) else ([0, 7, 8, 9, 11, 13, 20])) else (if k≤159082752592 then ([0, 11, 12, 13, 15, 21, 27]) else ([0, 10, 11, 12, 14, 19, 24]))) else (if k≤159082881601 then (if k≤159082881346 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 7, 8, 9, 10, 13, 26])) else (if k≤159082881610 then ([0, 7, 8, 9, 10, 13, 23]) else ([0, 7, 8, 9, 10, 13, 22])))) else (if k≤159083012680 then (if k≤159082883154 then (if k≤159082881624 then ([0, 7, 8, 9, 10, 13, 20]) else ([0, 5, 6, 7, 8, 9, 14])) else (if k≤159082883664 then ([0, 8, 9, 10, 11, 15, 19]) else ([0, 11, 12, 13, 16, 21, 29]))) else (if k≤159083014216 then (if k≤159083014210 then ([0, 9, 10, 11, 14, 17, 25]) else ([0, 9, 10, 11, 14, 17, 23])) else (if k≤159083014224 then ([0, 9, 10, 11, 14, 17, 20]) else ([0, 5, 6, 7, 7, 9, 14])))))

private def rowHeights14Chunk84 (k : ℕ) : List ℤ :=
  if k≤159216969288 then (if k≤159083931730 then (if k≤159083800658 then (if k≤159083799634 then (if k≤159083799128 then ([0, 5, 6, 7, 7, 9, 13]) else ([0, 10, 12, 14, 15, 18, 29])) else (if k≤159083799640 then ([0, 10, 12, 14, 15, 18, 25]) else ([0, 5, 6, 7, 8, 9, 14]))) else (if k≤159083930194 then (if k≤159083800660 then ([0, 5, 6, 7, 8, 9, 13]) else ([0, 8, 10, 12, 11, 14, 23])) else (if k≤159083930200 then ([0, 8, 10, 12, 11, 14, 19]) else ([0, 8, 10, 12, 13, 14, 21])))) else (if k≤159216904258 then (if k≤159200192578 then (if k≤159200191048 then ([0, 10, 8, 13, 16, 22, 31]) else ([0, 8, 7, 11, 14, 17, 26])) else (if k≤159216902728 then ([0, 10, 12, 7, 14, 18, 29]) else ([0, 8, 9, 5, 10, 15, 22]))) else (if k≤159216968268 then (if k≤159216968008 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 5, 6, 6, 7, 9, 15])) else (if k≤159216968778 then ([0, 4, 5, 5, 6, 7, 12]) else ([0, 6, 7, 7, 8, 11, 15]))))) else (if k≤159216970818 then (if k≤159216969804 then (if k≤159216969798 then (if k≤159216969793 then ([0, 4, 5, 5, 6, 7, 14]) else ([0, 4, 5, 5, 6, 7, 12])) else (if k≤159216969802 then ([0, 4, 5, 5, 6, 7, 12]) else ([0, 4, 5, 5, 6, 7, 11]))) else (if k≤159216970312 then (if k≤159216970308 then ([0, 6, 7, 7, 8, 11, 15]) else ([0, 6, 7, 7, 8, 11, 15])) else (if k≤159216970320 then ([0, 6, 7, 7, 8, 11, 14]) else ([0, 5, 6, 6, 7, 9, 13])))) else (if k≤159217100874 then (if k≤159216970832 then (if k≤159216970824 then ([0, 5, 6, 6, 7, 9, 12]) else ([0, 5, 6, 6, 7, 9, 11])) else (if k≤159217099338 then ([0, 10, 12, 13, 14, 18, 31]) else ([0, 7, 9, 10, 11, 12, 19]))) else (if k≤159217101384 then (if k≤159217101378 then ([0, 11, 13, 14, 15, 20, 29]) else ([0, 11, 13, 14, 15, 20, 26])) else (if k≤159217101392 then ([0, 11, 13, 14, 15, 20, 25]) else ([0, 4, 5, 5, 6, 7, 9])))))

private def rowHeights14Chunk85 (k : ℕ) : List ℤ :=
  if k≤159351186498 then (if k≤159218018386 then (if k≤159218017368 then (if k≤159218016856 then (if k≤159218016844 then ([0, 5, 6, 7, 7, 9, 14]) else ([0, 5, 6, 7, 7, 9, 13])) else (if k≤159218017354 then ([0, 8, 10, 11, 12, 14, 23]) else ([0, 8, 10, 11, 12, 14, 19]))) else (if k≤159218018378 then (if k≤159218018374 then ([0, 11, 14, 15, 17, 19, 32]) else ([0, 11, 14, 15, 17, 19, 31])) else (if k≤159218018380 then ([0, 11, 14, 15, 17, 19, 28]) else ([0, 11, 14, 15, 17, 19, 29])))) else (if k≤159218147928 then (if k≤159218018392 then (if k≤159218018388 then ([0, 11, 14, 15, 17, 19, 26]) else ([0, 11, 14, 15, 17, 19, 25])) else (if k≤159218147914 then ([0, 10, 12, 15, 14, 18, 29]) else ([0, 10, 12, 15, 14, 18, 25]))) else (if k≤159218149458 then (if k≤159218149450 then ([0, 10, 13, 15, 16, 17, 26]) else ([0, 10, 13, 15, 16, 17, 25])) else (if k≤159351185988 then ([0, 5, 6, 6, 7, 9, 12]) else ([0, 4, 5, 5, 6, 7, 10]))))) else (if k≤159351318594 then (if k≤159351317058 then (if k≤159351186504 then (if k≤159351186500 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 4, 5, 5, 6, 7, 9])) else (if k≤159351187524 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 13, 16, 17, 18, 23, 33]))) else (if k≤159351317064 then (if k≤159351317060 then ([0, 13, 16, 17, 18, 23, 30]) else ([0, 13, 16, 17, 18, 23, 29])) else (if k≤159351317570 then ([0, 10, 13, 14, 15, 17, 24]) else ([0, 9, 12, 13, 14, 15, 21])))) else (if k≤159485404248 then (if k≤159485403736 then (if k≤159485403724 then ([0, 6, 8, 7, 8, 10, 15]) else ([0, 6, 8, 7, 8, 10, 15])) else (if k≤159485404234 then ([0, 12, 16, 15, 18, 20, 33]) else ([0, 12, 16, 15, 18, 20, 27]))) else (if k≤159485405258 then (if k≤159485405254 then ([0, 9, 12, 11, 13, 15, 24]) else ([0, 9, 12, 11, 13, 15, 25])) else (if k≤159485405260 then ([0, 9, 12, 11, 13, 15, 22]) else ([0, 9, 12, 11, 13, 15, 23])))))

private def rowHeights14Chunk86 (k : ℕ) : List ℤ :=
  if k≤176262620242 then (if k≤176245843010 then (if k≤159485534808 then (if k≤159485405272 then (if k≤159485405268 then ([0, 9, 12, 11, 13, 15, 20]) else ([0, 9, 12, 11, 13, 15, 21])) else (if k≤159485534794 then ([0, 3, 4, 4, 4, 5, 8]) else ([0, 3, 4, 4, 4, 5, 7]))) else (if k≤159485536338 then (if k≤159485536330 then ([0, 9, 12, 13, 14, 15, 23]) else ([0, 9, 12, 13, 14, 15, 22])) else (if k≤176245842500 then ([0, 5, 3, 6, 7, 9, 15]) else ([0, 9, 5, 10, 11, 17, 25])))) else (if k≤176262619460 then (if k≤176262554180 then (if k≤176245973570 then ([0, 2, 1, 2, 3, 4, 6]) else ([0, 10, 9, 8, 16, 22, 35])) else (if k≤176262554690 then ([0, 9, 8, 7, 14, 20, 31]) else ([0, 1, 1, 1, 1, 2, 3]))) else (if k≤176262620225 then (if k≤176262619732 then ([0, 10, 11, 12, 14, 18, 29]) else ([0, 9, 10, 11, 13, 16, 32])) else (if k≤176262620230 then ([0, 9, 10, 11, 13, 16, 29]) else ([0, 9, 10, 11, 13, 16, 26]))))) else (if k≤176262751314 then (if k≤176262750785 then (if k≤176262620752 then (if k≤176262620244 then ([0, 9, 10, 11, 13, 16, 25]) else ([0, 13, 14, 15, 17, 24, 31])) else (if k≤176262750530 then ([0, 1, 1, 1, 1, 2, 3]) else ([0, 8, 9, 10, 11, 14, 28]))) else (if k≤176262750802 then (if k≤176262750790 then ([0, 8, 9, 10, 11, 14, 25]) else ([0, 8, 9, 10, 11, 14, 23])) else (if k≤176262750804 then ([0, 8, 9, 10, 11, 14, 22]) else ([0, 7, 8, 9, 10, 12, 19])))) else (if k≤176262881872 then (if k≤176262881860 then (if k≤176262751824 then ([0, 10, 11, 12, 13, 18, 23]) else ([0, 12, 13, 14, 17, 22, 31])) else (if k≤176262881864 then ([0, 12, 13, 14, 17, 22, 30]) else ([0, 12, 13, 14, 17, 22, 27]))) else (if k≤176262882376 then (if k≤176262882370 then ([0, 11, 12, 13, 16, 20, 29]) else ([0, 11, 12, 13, 16, 20, 27])) else (if k≤176262882384 then ([0, 11, 12, 13, 16, 20, 24]) else ([0, 10, 11, 12, 15, 18, 26])))))

private def rowHeights14Chunk87 (k : ℕ) : List ℤ :=
  if k≤176396837953 then (if k≤176263799890 then (if k≤176263668818 then (if k≤176262883408 then (if k≤176262883396 then ([0, 10, 11, 12, 15, 18, 25]) else ([0, 10, 11, 12, 15, 18, 21])) else (if k≤176263668308 then ([0, 6, 7, 8, 8, 10, 15]) else ([0, 12, 14, 16, 17, 20, 31]))) else (if k≤176263799378 then (if k≤176263668820 then ([0, 12, 14, 16, 17, 20, 29]) else ([0, 10, 12, 14, 13, 16, 25])) else (if k≤176263799380 then ([0, 10, 12, 14, 13, 16, 23]) else ([0, 5, 6, 7, 7, 8, 12])))) else (if k≤176396771908 then (if k≤176380060738 then (if k≤176380060228 then ([0, 10, 7, 12, 14, 18, 29]) else ([0, 8, 5, 9, 10, 15, 22])) else (if k≤176380191298 then ([0, 11, 8, 12, 16, 21, 31]) else ([0, 10, 13, 8, 16, 22, 31]))) else (if k≤176396837188 then (if k≤176396772418 then ([0, 8, 11, 7, 14, 17, 26]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤176396837452 then ([0, 5, 6, 6, 7, 9, 15]) else ([0, 4, 5, 5, 6, 7, 14]))))) else (if k≤176396839492 then (if k≤176396838468 then (if k≤176396837962 then (if k≤176396837958 then ([0, 4, 5, 5, 6, 7, 12]) else ([0, 4, 5, 5, 6, 7, 12])) else (if k≤176396837964 then ([0, 4, 5, 5, 6, 7, 11]) else ([0, 6, 7, 7, 8, 11, 15]))) else (if k≤176396838480 then (if k≤176396838472 then ([0, 6, 7, 7, 8, 11, 15]) else ([0, 6, 7, 7, 8, 11, 14])) else (if k≤176396838982 then ([0, 4, 5, 5, 6, 7, 12]) else ([0, 6, 7, 7, 8, 11, 15])))) else (if k≤176396968258 then (if k≤176396840004 then (if k≤176396840002 then ([0, 5, 6, 6, 7, 9, 13]) else ([0, 5, 6, 6, 7, 9, 12])) else (if k≤176396840016 then ([0, 5, 6, 6, 7, 9, 11]) else ([0, 1, 1, 1, 1, 2, 3]))) else (if k≤176396968518 then (if k≤176396968513 then ([0, 11, 13, 14, 15, 19, 38]) else ([0, 11, 13, 14, 15, 19, 33])) else (if k≤176396968522 then ([0, 11, 13, 14, 15, 19, 32]) else ([0, 11, 13, 14, 15, 19, 30])))))

private def rowHeights14Chunk88 (k : ℕ) : List ℤ :=
  if k≤176397886036 then (if k≤176396970576 then (if k≤176396969552 then (if k≤176396969538 then (if k≤176396969034 then ([0, 9, 11, 12, 13, 15, 24]) else ([0, 13, 15, 16, 17, 23, 33])) else (if k≤176396969544 then ([0, 13, 15, 16, 17, 23, 30]) else ([0, 13, 15, 16, 17, 23, 29]))) else (if k≤176396970562 then (if k≤176396970054 then ([0, 8, 10, 11, 12, 13, 21]) else ([0, 12, 14, 15, 16, 21, 30])) else (if k≤176396970564 then ([0, 12, 14, 15, 16, 21, 28]) else ([0, 12, 14, 15, 16, 21, 26])))) else (if k≤176397101122 then (if k≤176397099592 then (if k≤176396971074 then ([0, 10, 12, 13, 14, 17, 24]) else ([0, 5, 6, 6, 7, 9, 12])) else (if k≤176397100104 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 4, 5, 5, 6, 7, 10]))) else (if k≤176397101128 then (if k≤176397101124 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 4, 5, 5, 6, 7, 9])) else (if k≤176397886028 then ([0, 6, 7, 8, 8, 10, 15]) else ([0, 6, 7, 8, 8, 10, 15]))))) else (if k≤176397887572 then (if k≤176397886546 then (if k≤176397886538 then (if k≤176397886534 then ([0, 9, 11, 12, 13, 15, 25]) else ([0, 9, 11, 12, 13, 15, 24])) else (if k≤176397886540 then ([0, 9, 11, 12, 13, 15, 22]) else ([0, 9, 11, 12, 13, 15, 23]))) else (if k≤176397886552 then (if k≤176397886548 then ([0, 9, 11, 12, 13, 15, 21]) else ([0, 9, 11, 12, 13, 15, 20])) else (if k≤176397887558 then ([0, 12, 15, 16, 18, 20, 33]) else ([0, 12, 15, 16, 18, 20, 27])))) else (if k≤176398017106 then (if k≤176398017098 then (if k≤176398017094 then ([0, 13, 15, 18, 17, 21, 35]) else ([0, 13, 15, 18, 17, 21, 32])) else (if k≤176398017100 then ([0, 13, 15, 18, 17, 21, 30]) else ([0, 13, 15, 18, 17, 21, 33]))) else (if k≤176398017112 then (if k≤176398017108 then ([0, 13, 15, 18, 17, 21, 31]) else ([0, 13, 15, 18, 17, 21, 28])) else (if k≤176398017610 then ([0, 5, 6, 7, 7, 8, 12]) else ([0, 5, 6, 7, 7, 8, 12])))))

private def rowHeights14Chunk89 (k : ℕ) : List ℤ :=
  if k≤176665403974 then (if k≤176665273414 then (if k≤176531186244 then (if k≤176398018642 then (if k≤176398018630 then ([0, 12, 15, 17, 18, 19, 30]) else ([0, 12, 15, 17, 18, 19, 27])) else (if k≤176531055684 then ([0, 4, 5, 5, 6, 7, 9]) else ([0, 14, 17, 18, 19, 24, 31]))) else (if k≤176665272908 then (if k≤176531186754 then ([0, 11, 14, 15, 16, 18, 25]) else ([0, 5, 7, 6, 7, 9, 14])) else (if k≤176665272916 then ([0, 5, 7, 6, 7, 9, 13]) else ([0, 11, 15, 14, 17, 19, 31])))) else (if k≤176665273428 then (if k≤176665273420 then (if k≤176665273418 then ([0, 11, 15, 14, 17, 19, 32]) else ([0, 11, 15, 14, 17, 19, 28])) else (if k≤176665273426 then ([0, 11, 15, 14, 17, 19, 29]) else ([0, 11, 15, 14, 17, 19, 25]))) else (if k≤176665274438 then (if k≤176665273432 then ([0, 11, 15, 14, 17, 19, 26]) else ([0, 8, 11, 10, 12, 14, 23])) else (if k≤176665274452 then ([0, 8, 11, 10, 12, 14, 19]) else ([0, 3, 4, 4, 4, 5, 8]))))) else (if k≤176665405510 then (if k≤176665403988 then (if k≤176665403980 then (if k≤176665403978 then ([0, 3, 4, 4, 4, 5, 8]) else ([0, 3, 4, 4, 4, 5, 7])) else (if k≤176665403986 then ([0, 3, 4, 4, 4, 5, 8]) else ([0, 3, 4, 4, 4, 5, 7]))) else (if k≤176665404490 then (if k≤176665403992 then ([0, 3, 4, 4, 4, 5, 7]) else ([0, 13, 17, 18, 19, 21, 32])) else (if k≤176665404498 then ([0, 13, 17, 18, 19, 21, 31]) else ([0, 10, 13, 14, 15, 16, 25])))) else (if k≤193442488912 then (if k≤193442488898 then (if k≤176665405522 then ([0, 10, 13, 14, 15, 16, 23]) else ([0, 11, 12, 13, 15, 19, 27])) else (if k≤193442488900 then ([0, 11, 12, 13, 15, 19, 26]) else ([0, 11, 12, 13, 15, 19, 23]))) else (if k≤193442619970 then (if k≤193442489410 then ([0, 10, 11, 12, 14, 17, 24]) else ([0, 9, 10, 11, 12, 15, 21])) else (if k≤193576706626 then ([0, 6, 7, 7, 8, 10, 14]) else ([0, 6, 7, 7, 8, 10, 13])))))

private def rowHeights14Chunk90 (k : ℕ) : List ℤ :=
  if k≤210622359108 then (if k≤210622292548 then (if k≤193576837698 then (if k≤193576707138 then (if k≤193576706632 then ([0, 6, 7, 7, 8, 10, 13]) else ([0, 5, 6, 6, 7, 8, 11])) else (if k≤193576708162 then ([0, 5, 6, 6, 7, 8, 11]) else ([0, 13, 15, 16, 17, 21, 29]))) else (if k≤210605581378 then (if k≤210605580868 then ([0, 12, 7, 14, 16, 20, 33]) else ([0, 11, 6, 12, 13, 20, 29])) else (if k≤210605711938 then ([0, 9, 4, 8, 12, 15, 21]) else ([0, 6, 5, 4, 8, 10, 15])))) else (if k≤210622358593 then (if k≤210622357828 then (if k≤210622293058 then ([0, 11, 9, 7, 14, 19, 27]) else ([0, 1, 1, 1, 1, 2, 3])) else (if k≤210622358092 then ([0, 12, 13, 14, 16, 20, 33]) else ([0, 11, 12, 13, 15, 18, 36]))) else (if k≤210622358602 then (if k≤210622358598 then ([0, 11, 12, 13, 15, 18, 31]) else ([0, 11, 12, 13, 15, 18, 30])) else (if k≤210622358604 then ([0, 11, 12, 13, 15, 18, 29]) else ([0, 15, 16, 17, 19, 26, 36]))))) else (if k≤210622488898 then (if k≤210622360132 then (if k≤210622359120 then (if k≤210622359112 then ([0, 15, 16, 17, 19, 26, 35]) else ([0, 15, 16, 17, 19, 26, 33])) else (if k≤210622359622 then ([0, 10, 11, 12, 14, 16, 27]) else ([0, 14, 15, 16, 18, 24, 33]))) else (if k≤210622360644 then (if k≤210622360642 then ([0, 13, 14, 15, 17, 22, 31]) else ([0, 13, 14, 15, 17, 22, 30])) else (if k≤210622360656 then ([0, 13, 14, 15, 17, 22, 27]) else ([0, 1, 1, 1, 1, 2, 3])))) else (if k≤210622489164 then (if k≤210622489158 then (if k≤210622489153 then ([0, 9, 10, 11, 12, 15, 30]) else ([0, 9, 10, 11, 12, 15, 26])) else (if k≤210622489162 then ([0, 9, 10, 11, 12, 15, 25]) else ([0, 9, 10, 11, 12, 15, 24]))) else (if k≤210622490178 then (if k≤210622489674 then ([0, 8, 9, 10, 11, 13, 21]) else ([0, 11, 12, 13, 14, 19, 27])) else (if k≤210622490184 then ([0, 11, 12, 13, 14, 19, 25]) else ([0, 11, 12, 13, 14, 19, 24])))))

private def rowHeights14Chunk91 (k : ℕ) : List ℤ :=
  if k≤210623407186 then (if k≤210622621762 then (if k≤210622491216 then (if k≤210622491202 then (if k≤210622490694 then ([0, 7, 8, 9, 10, 11, 18]) else ([0, 10, 11, 12, 13, 17, 24])) else (if k≤210622491204 then ([0, 10, 11, 12, 13, 17, 23]) else ([0, 10, 11, 12, 13, 17, 21]))) else (if k≤210622620232 then (if k≤210622491714 then ([0, 9, 10, 11, 12, 15, 21]) else ([0, 15, 16, 17, 20, 25, 33])) else (if k≤210622620744 then ([0, 14, 15, 16, 19, 23, 30]) else ([0, 13, 14, 15, 18, 21, 29])))) else (if k≤210623406676 then (if k≤210622621768 then (if k≤210622621764 then ([0, 13, 14, 15, 18, 21, 28]) else ([0, 13, 14, 15, 18, 21, 27])) else (if k≤210623406668 then ([0, 6, 7, 8, 8, 10, 15]) else ([0, 6, 7, 8, 8, 10, 15]))) else (if k≤210623407178 then (if k≤210623407174 then ([0, 13, 15, 17, 18, 21, 35]) else ([0, 13, 15, 17, 18, 21, 33])) else (if k≤210623407180 then ([0, 13, 15, 17, 18, 21, 31]) else ([0, 13, 15, 17, 18, 21, 32]))))) else (if k≤210623537746 then (if k≤210623408212 then (if k≤210623407192 then (if k≤210623407188 then ([0, 13, 15, 17, 18, 21, 30]) else ([0, 13, 15, 17, 18, 21, 28])) else (if k≤210623408198 then ([0, 7, 8, 9, 10, 11, 18]) else ([0, 7, 8, 9, 10, 11, 15]))) else (if k≤210623537738 then (if k≤210623537734 then ([0, 9, 11, 13, 12, 15, 25]) else ([0, 9, 11, 13, 12, 15, 23])) else (if k≤210623537740 then ([0, 9, 11, 13, 12, 15, 21]) else ([0, 9, 11, 13, 12, 15, 24])))) else (if k≤210623538258 then (if k≤210623537752 then (if k≤210623537748 then ([0, 9, 11, 13, 12, 15, 22]) else ([0, 9, 11, 13, 12, 15, 20])) else (if k≤210623538250 then ([0, 5, 6, 7, 7, 8, 12]) else ([0, 5, 6, 7, 7, 8, 12]))) else (if k≤210623539282 then (if k≤210623539270 then ([0, 11, 13, 15, 16, 17, 27]) else ([0, 11, 13, 15, 16, 17, 24])) else (if k≤210756576840 then ([0, 7, 8, 8, 9, 12, 16]) else ([0, 7, 8, 8, 9, 12, 16])))))

private def rowHeights14Chunk92 (k : ℕ) : List ℤ :=
  if k≤210757755978 then (if k≤210756709442 then (if k≤210756707912 then (if k≤210756578372 then (if k≤210756578370 then ([0, 6, 7, 7, 8, 10, 14]) else ([0, 6, 7, 7, 8, 10, 13])) else (if k≤210756578376 then ([0, 6, 7, 7, 8, 10, 13]) else ([0, 14, 16, 17, 18, 24, 31]))) else (if k≤210756708932 then (if k≤210756708930 then ([0, 13, 15, 16, 17, 22, 31]) else ([0, 13, 15, 16, 17, 22, 29])) else (if k≤210756708936 then ([0, 13, 15, 16, 17, 22, 28]) else ([0, 11, 13, 14, 15, 18, 25])))) else (if k≤210757625926 then (if k≤210757624906 then (if k≤210757624396 then ([0, 6, 7, 8, 8, 10, 15]) else ([0, 10, 12, 13, 14, 16, 25])) else (if k≤210757624908 then ([0, 10, 12, 13, 14, 16, 23]) else ([0, 14, 17, 18, 20, 22, 35]))) else (if k≤210757755466 then (if k≤210757625932 then ([0, 14, 17, 18, 20, 22, 31]) else ([0, 12, 14, 17, 16, 20, 31])) else (if k≤210757755468 then ([0, 12, 14, 17, 16, 20, 29]) else ([0, 5, 6, 7, 7, 8, 12]))))) else (if k≤211025142346 then (if k≤211025011786 then (if k≤210757757002 then (if k≤210757756998 then ([0, 13, 16, 18, 19, 20, 31]) else ([0, 13, 16, 18, 19, 20, 29])) else (if k≤211025011276 then ([0, 6, 8, 7, 8, 10, 15]) else ([0, 14, 18, 17, 20, 22, 35]))) else (if k≤211025012806 then (if k≤211025011788 then ([0, 14, 18, 17, 20, 22, 31]) else ([0, 10, 13, 12, 14, 16, 25])) else (if k≤211025012812 then ([0, 10, 13, 12, 14, 16, 23]) else ([0, 3, 4, 4, 4, 5, 8])))) else (if k≤211025143882 then (if k≤211025142858 then (if k≤211025142348 then ([0, 3, 4, 4, 4, 5, 7]) else ([0, 14, 18, 19, 20, 22, 33])) else (if k≤211025143878 then ([0, 11, 14, 15, 16, 17, 26]) else ([0, 11, 14, 15, 16, 17, 25]))) else (if k≤227802227268 then (if k≤227802227266 then ([0, 13, 14, 15, 17, 21, 29]) else ([0, 13, 14, 15, 17, 21, 28])) else (if k≤227802227272 then ([0, 13, 14, 15, 17, 21, 27]) else ([0, 12, 13, 14, 16, 19, 26])))))

private def rowHeights14Chunk93 (k : ℕ) : List ℤ :=
  if k≤5540814537888 then (if k≤5540812181640 then (if k≤244982096962 then (if k≤227802358338 then (if k≤227802228802 then ([0, 11, 12, 13, 15, 17, 23]) else ([0, 10, 11, 12, 13, 16, 22])) else (if k≤244982096452 then ([0, 14, 15, 16, 18, 22, 29]) else ([0, 13, 14, 15, 17, 20, 27]))) else (if k≤5540812179600 then (if k≤244982227522 then ([0, 11, 12, 13, 14, 17, 23]) else ([0, 1, 2, 3, 5, 8, 13, 21])) else (if k≤5540812179616 then ([0, 1, 2, 3, 5, 8, 13, 18]) else ([0, 1, 2, 3, 5, 8, 11, 19])))) else (if k≤5540812443780 then (if k≤5540812440720 then (if k≤5540812181664 then ([0, 1, 2, 3, 5, 8, 11, 14]) else ([0, 1, 2, 3, 5, 7, 12, 19])) else (if k≤5540812440736 then ([0, 1, 2, 3, 5, 7, 12, 17]) else ([0, 1, 2, 3, 5, 7, 9, 16]))) else (if k≤5540814276768 then (if k≤5540812443808 then ([0, 1, 2, 3, 5, 7, 9, 11]) else ([0, 2, 4, 6, 10, 11, 16, 21])) else (if k≤5540814278816 then ([0, 2, 4, 6, 10, 13, 16, 19]) else ([0, 2, 4, 6, 10, 9, 14, 19]))))) else (if k≤5540845998210 then (if k≤5540845605000 then (if k≤5540845602960 then (if k≤5540814540960 then ([0, 1, 2, 3, 5, 6, 7, 8]) else ([0, 1, 2, 3, 4, 7, 11, 18])) else (if k≤5540845602976 then ([0, 1, 2, 3, 4, 7, 11, 15]) else ([0, 1, 2, 3, 4, 7, 10, 17]))) else (if k≤5540845994640 then (if k≤5540845605024 then ([0, 1, 2, 3, 4, 7, 10, 13]) else ([0, 1, 2, 3, 4, 5, 9, 14])) else (if k≤5540845994656 then ([0, 1, 2, 3, 4, 5, 9, 13]) else ([0, 1, 2, 3, 4, 5, 6, 11])))) else (if k≤5540848091808 then (if k≤5540847700128 then (if k≤5540845998240 then ([0, 1, 2, 3, 4, 5, 6, 7]) else ([0, 1, 2, 3, 4, 5, 7, 9])) else (if k≤5540847702176 then ([0, 2, 4, 6, 8, 11, 14, 17]) else ([0, 1, 2, 3, 4, 3, 5, 7]))) else (if k≤5541080615056 then (if k≤5540848095392 then ([0, 2, 4, 6, 8, 9, 10, 11]) else ([0, 2, 4, 6, 7, 10, 14, 21])) else (if k≤5541080617096 then ([0, 2, 4, 6, 7, 10, 13, 20]) else ([0, 2, 4, 6, 7, 10, 13, 19])))))

private def rowHeights14Chunk94 (k : ℕ) : List ℤ :=
  if k≤5541114433666 then (if k≤5541082973328 then (if k≤5541082712208 then (if k≤5541080879236 then (if k≤5541080876176 then ([0, 1, 2, 3, 4, 5, 8, 12]) else ([0, 1, 2, 3, 4, 5, 6, 10])) else (if k≤5541080879248 then ([0, 1, 2, 3, 4, 5, 6, 8]) else ([0, 2, 4, 6, 9, 10, 14, 19]))) else (if k≤5541082714256 then (if k≤5541082714248 then ([0, 1, 2, 3, 4, 5, 6, 9]) else ([0, 1, 2, 3, 4, 5, 6, 8])) else (if k≤5541082714272 then ([0, 1, 2, 3, 4, 5, 6, 7]) else ([0, 2, 4, 6, 11, 10, 16, 21])))) else (if k≤5541114038416 then (if k≤5541082976400 then (if k≤5541082976388 then ([0, 3, 6, 9, 13, 15, 17, 28]) else ([0, 3, 6, 9, 13, 15, 17, 21])) else (if k≤5541082976416 then ([0, 3, 6, 9, 13, 15, 17, 19]) else ([0, 2, 4, 6, 5, 8, 10, 15]))) else (if k≤5541114040464 then (if k≤5541114040456 then ([0, 2, 4, 6, 5, 8, 11, 16]) else ([0, 2, 4, 6, 5, 8, 11, 17])) else (if k≤5541114430096 then ([0, 2, 4, 6, 7, 8, 14, 21]) else ([0, 2, 4, 6, 7, 8, 9, 16]))))) else (if k≤5541116530832 then (if k≤5541116137616 then (if k≤5541116135568 then (if k≤5541114433680 then ([0, 2, 4, 6, 7, 8, 9, 11]) else ([0, 1, 2, 3, 3, 4, 5, 7])) else (if k≤5541116137608 then ([0, 1, 2, 3, 3, 4, 5, 7]) else ([0, 1, 2, 3, 3, 4, 5, 7]))) else (if k≤5541116527248 then (if k≤5541116137632 then ([0, 1, 2, 3, 3, 4, 5, 6]) else ([0, 1, 2, 3, 5, 4, 7, 9])) else (if k≤5541116530818 then ([0, 3, 6, 9, 11, 12, 13, 23]) else ([0, 3, 6, 9, 11, 12, 13, 15])))) else (if k≤5541617488016 then (if k≤5541617485968 then (if k≤5541116530848 then ([0, 3, 6, 9, 11, 12, 13, 14]) else ([0, 1, 2, 3, 3, 4, 5, 7])) else (if k≤5541617488008 then ([0, 1, 2, 3, 3, 4, 5, 7]) else ([0, 1, 2, 3, 3, 4, 5, 7]))) else (if k≤5541617747088 then (if k≤5541617488032 then ([0, 1, 2, 3, 3, 4, 5, 6]) else ([0, 4, 8, 12, 13, 14, 20, 27])) else (if k≤5541617750148 then ([0, 3, 6, 9, 11, 13, 15, 24]) else ([0, 3, 6, 9, 11, 13, 15, 19])))))

private def rowHeights14Chunk95 (k : ℕ) : List ℤ :=
  if k≤5575174015136 then (if k≤5541651304592 then (if k≤5541650911376 then (if k≤5541650909328 then (if k≤5541617750176 then ([0, 3, 6, 9, 11, 13, 15, 17]) else ([0, 4, 8, 12, 9, 14, 16, 23])) else (if k≤5541650911368 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 1, 2, 3, 2, 3, 4, 6]))) else (if k≤5541651301008 then (if k≤5541650911392 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 4, 8, 12, 11, 10, 16, 21])) else (if k≤5541651304578 then ([0, 3, 6, 9, 10, 11, 12, 21]) else ([0, 3, 6, 9, 10, 11, 12, 14])))) else (if k≤5575172179080 then (if k≤5575171917960 then (if k≤5541651304608 then ([0, 3, 6, 9, 10, 11, 12, 13]) else ([0, 1, 2, 2, 3, 4, 6, 10])) else (if k≤5575171917984 then ([0, 1, 2, 2, 3, 4, 6, 8]) else ([0, 1, 2, 2, 3, 4, 6, 10]))) else (if k≤5575172180100 then (if k≤5575172179104 then ([0, 1, 2, 2, 3, 4, 6, 8]) else ([0, 1, 2, 2, 3, 4, 6, 10])) else (if k≤5575172180128 then ([0, 1, 2, 2, 3, 4, 6, 8]) else ([0, 1, 2, 2, 3, 3, 4, 5]))))) else (if k≤5575205734560 then (if k≤5575205341344 then (if k≤5575174277280 then (if k≤5575174276256 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤5575205341320 then ([0, 2, 4, 5, 6, 10, 15, 25]) else ([0, 2, 4, 5, 6, 10, 15, 20]))) else (if k≤5575205733024 then (if k≤5575205733000 then ([0, 2, 4, 5, 6, 7, 12, 19]) else ([0, 2, 4, 5, 6, 7, 12, 17])) else (if k≤5575205734530 then ([0, 2, 4, 5, 6, 7, 9, 16]) else ([0, 2, 4, 5, 6, 7, 9, 11])))) else (if k≤5575440353416 then (if k≤5575207830176 then (if k≤5575207438496 then ([0, 4, 8, 10, 12, 15, 20, 25]) else ([0, 4, 8, 10, 12, 9, 14, 19])) else (if k≤5575207831712 then ([0, 2, 4, 5, 6, 6, 7, 8]) else ([0, 2, 4, 5, 6, 8, 11, 17]))) else (if k≤5575440355464 then (if k≤5575440353424 then ([0, 2, 4, 5, 6, 8, 11, 16]) else ([0, 2, 4, 5, 6, 8, 10, 15])) else (if k≤5575440614536 then ([0, 3, 6, 7, 9, 11, 16, 25]) else ([0, 3, 6, 7, 9, 11, 16, 23])))))

private def rowHeights14Chunk96 (k : ℕ) : List ℤ :=
  if k≤5575442714760 then (if k≤5575442452616 then (if k≤5575440617608 then (if k≤5575440615568 then (if k≤5575440615556 then ([0, 3, 6, 7, 9, 11, 15, 24]) else ([0, 3, 6, 7, 9, 11, 15, 21])) else (if k≤5575440617604 then ([0, 3, 6, 7, 9, 11, 13, 20]) else ([0, 3, 6, 7, 9, 11, 13, 19]))) else (if k≤5575442450576 then (if k≤5575442450568 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤5575442450592 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 4, 8, 9, 12, 14, 16, 23])))) else (if k≤5575442712708 then (if k≤5575442711696 then (if k≤5575442711688 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤5575442711712 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 6]))) else (if k≤5575442712736 then (if k≤5575442712720 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤5575442714756 then ([0, 5, 10, 11, 15, 17, 19, 28]) else ([0, 5, 10, 11, 15, 17, 19, 27]))))) else (if k≤5575474170000 then (if k≤5575473778824 then (if k≤5575473776776 then (if k≤5575442714784 then ([0, 5, 10, 11, 15, 17, 19, 21]) else ([0, 2, 4, 7, 6, 10, 13, 19])) else (if k≤5575473776784 then ([0, 2, 4, 7, 6, 10, 13, 20]) else ([0, 2, 4, 7, 6, 10, 14, 21]))) else (if k≤5575474168464 then (if k≤5575474168456 then ([0, 3, 6, 8, 9, 10, 17, 26]) else ([0, 3, 6, 8, 9, 10, 17, 25])) else (if k≤5575474169986 then ([0, 3, 6, 8, 9, 10, 12, 21]) else ([0, 3, 6, 8, 9, 10, 12, 15])))) else (if k≤5575475873936 then (if k≤5575474172040 then (if k≤5575474172034 then ([0, 3, 6, 8, 9, 10, 11, 19]) else ([0, 3, 6, 8, 9, 10, 11, 14])) else (if k≤5575475873928 then ([0, 1, 2, 3, 3, 4, 5, 7]) else ([0, 1, 2, 3, 3, 4, 5, 7]))) else (if k≤5575475875976 then (if k≤5575475873952 then ([0, 1, 2, 3, 3, 4, 5, 6]) else ([0, 1, 2, 3, 3, 4, 5, 7])) else (if k≤5575476265608 then ([0, 5, 10, 11, 15, 12, 19, 27]) else ([0, 5, 10, 11, 15, 12, 19, 23])))))

private def rowHeights14Chunk97 (k : ℕ) : List ℤ :=
  if k≤5575977486480 then (if k≤5575977224328 then (if k≤5575476267168 then (if k≤5575476267138 then (if k≤5575476265632 then ([0, 5, 10, 11, 15, 12, 19, 26]) else ([0, 2, 4, 5, 6, 6, 7, 12])) else (if k≤5575476267152 then ([0, 2, 4, 5, 6, 6, 7, 8]) else ([0, 2, 4, 5, 6, 6, 7, 8]))) else (if k≤5575476269192 then (if k≤5575476269186 then ([0, 5, 10, 13, 15, 16, 17, 29]) else ([0, 5, 10, 13, 15, 16, 17, 21])) else (if k≤5575476269216 then ([0, 5, 10, 13, 15, 16, 17, 18]) else ([0, 1, 2, 3, 3, 4, 5, 7])))) else (if k≤5575977485448 then (if k≤5575977224352 then (if k≤5575977224336 then ([0, 1, 2, 3, 3, 4, 5, 7]) else ([0, 1, 2, 3, 3, 4, 5, 6])) else (if k≤5575977226376 then ([0, 1, 2, 3, 3, 4, 5, 7]) else ([0, 4, 8, 11, 12, 13, 18, 25]))) else (if k≤5575977485472 then (if k≤5575977485456 then ([0, 4, 8, 11, 12, 13, 18, 24]) else ([0, 4, 8, 11, 12, 13, 18, 23])) else (if k≤5575977486468 then ([0, 5, 10, 13, 15, 17, 21, 32]) else ([0, 5, 10, 13, 15, 17, 21, 27]))))) else (if k≤5576010649736 then (if k≤5575977488544 then (if k≤5575977488516 then (if k≤5575977486496 then ([0, 5, 10, 13, 15, 17, 21, 25]) else ([0, 2, 4, 5, 6, 7, 8, 12])) else (if k≤5575977488520 then ([0, 2, 4, 5, 6, 7, 8, 11]) else ([0, 2, 4, 5, 6, 7, 8, 9]))) else (if k≤5576010647696 then (if k≤5576010647688 then ([0, 1, 2, 4, 3, 5, 6, 8]) else ([0, 1, 2, 4, 3, 5, 6, 9])) else (if k≤5576010647712 then ([0, 1, 2, 4, 3, 5, 6, 7]) else ([0, 2, 4, 9, 6, 10, 14, 19])))) else (if k≤5576011040898 then (if k≤5576011039376 then (if k≤5576011039368 then ([0, 4, 8, 13, 12, 11, 18, 23]) else ([0, 4, 8, 13, 12, 11, 18, 24])) else (if k≤5576011039392 then ([0, 4, 8, 13, 12, 11, 18, 25]) else ([0, 5, 10, 14, 15, 16, 18, 31]))) else (if k≤5576011040928 then (if k≤5576011040912 then ([0, 5, 10, 14, 15, 16, 18, 21]) else ([0, 5, 10, 14, 15, 16, 18, 20])) else (if k≤5576011042946 then ([0, 4, 8, 11, 12, 13, 14, 24]) else ([0, 4, 8, 11, 12, 13, 14, 17])))))

private def rowHeights14Chunk98 (k : ℕ) : List ℤ :=
  if k≤5643893752976 then (if k≤5643891656848 then (if k≤5643891396744 then (if k≤5643891394696 then (if k≤5576011042976 then ([0, 4, 8, 11, 12, 13, 14, 15]) else ([0, 4, 8, 7, 10, 12, 17, 27])) else (if k≤5643891394704 then ([0, 4, 8, 7, 10, 12, 17, 24]) else ([0, 4, 8, 7, 10, 12, 14, 21]))) else (if k≤5643891655824 then (if k≤5643891655816 then ([0, 3, 6, 5, 7, 9, 12, 19]) else ([0, 3, 6, 5, 7, 9, 12, 17])) else (if k≤5643891656836 then ([0, 3, 6, 5, 7, 9, 13, 20]) else ([0, 3, 6, 5, 7, 9, 13, 19])))) else (if k≤5643893491856 then (if k≤5643891658888 then (if k≤5643891658884 then ([0, 3, 6, 5, 7, 9, 11, 16]) else ([0, 3, 6, 5, 7, 9, 11, 17])) else (if k≤5643893491848 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5]))) else (if k≤5643893493896 then (if k≤5643893491872 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 6, 12, 11, 16, 18, 20, 29])) else (if k≤5643893752968 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5]))))) else (if k≤5643924818056 then (if k≤5643893754016 then (if k≤5643893753988 then (if k≤5643893752992 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 6])) else (if k≤5643893754000 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5]))) else (if k≤5643893756040 then (if k≤5643893756036 then ([0, 5, 10, 9, 13, 15, 17, 24]) else ([0, 5, 10, 9, 13, 15, 17, 25])) else (if k≤5643893756064 then ([0, 5, 10, 9, 13, 15, 17, 19]) else ([0, 1, 2, 2, 2, 3, 4, 6])))) else (if k≤5643925209744 then (if k≤5643924820104 then (if k≤5643924818064 then ([0, 1, 2, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 2, 3, 4, 6])) else (if k≤5643925209736 then ([0, 3, 6, 7, 8, 9, 15, 23]) else ([0, 3, 6, 7, 8, 9, 15, 22]))) else (if k≤5643925211280 then (if k≤5643925211266 then ([0, 3, 6, 7, 8, 9, 11, 19]) else ([0, 3, 6, 7, 8, 9, 11, 14])) else (if k≤5643925213314 then ([0, 3, 6, 7, 8, 9, 10, 17]) else ([0, 3, 6, 7, 8, 9, 10, 13])))))

private def rowHeights14Chunk99 (k : ℕ) : List ℤ :=
  if k≤5644162188432 then (if k≤5643927308418 then (if k≤5643926917256 then (if k≤5643926915216 then (if k≤5643926915208 then ([0, 5, 10, 11, 12, 15, 19, 27]) else ([0, 5, 10, 11, 12, 15, 19, 26])) else (if k≤5643926915232 then ([0, 5, 10, 11, 12, 15, 19, 23]) else ([0, 6, 12, 13, 14, 18, 22, 31]))) else (if k≤5643927306896 then (if k≤5643927306888 then ([0, 1, 2, 3, 4, 3, 5, 7]) else ([0, 1, 2, 3, 4, 3, 5, 6])) else (if k≤5643927306912 then ([0, 1, 2, 3, 4, 3, 5, 7]) else ([0, 2, 4, 5, 6, 6, 7, 12])))) else (if k≤5643927310472 then (if k≤5643927308448 then (if k≤5643927308432 then ([0, 2, 4, 5, 6, 6, 7, 8]) else ([0, 2, 4, 5, 6, 6, 7, 8])) else (if k≤5643927310466 then ([0, 5, 10, 12, 14, 15, 16, 27]) else ([0, 5, 10, 12, 14, 15, 16, 20]))) else (if k≤5644161927312 then (if k≤5643927310496 then ([0, 5, 10, 12, 14, 15, 16, 17]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤5644161929352 then ([0, 3, 6, 6, 8, 9, 10, 14]) else ([0, 1, 2, 2, 3, 3, 4, 5]))))) else (if k≤5644195743888 then (if k≤5644162191504 then (if k≤5644162191492 then (if k≤5644162189456 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 3, 6, 6, 8, 9, 10, 14])) else (if k≤5644162191496 then ([0, 3, 6, 6, 8, 9, 10, 14]) else ([0, 3, 6, 6, 8, 9, 10, 12]))) else (if k≤5644195352712 then (if k≤5644195350672 then ([0, 4, 8, 10, 9, 12, 14, 19]) else ([0, 6, 12, 15, 14, 18, 22, 29])) else (if k≤5644195742352 then ([0, 4, 8, 10, 15, 12, 20, 25]) else ([0, 2, 4, 5, 6, 6, 7, 8])))) else (if k≤5644696701072 then (if k≤5644195745928 then (if k≤5644195745922 then ([0, 6, 12, 15, 17, 18, 19, 32]) else ([0, 6, 12, 15, 17, 18, 19, 23])) else (if k≤5644195745936 then ([0, 6, 12, 15, 17, 18, 19, 21]) else ([0, 6, 12, 14, 15, 18, 22, 29]))) else (if k≤5644696962192 then (if k≤5644696703112 then ([0, 4, 8, 9, 10, 12, 14, 19]) else ([0, 4, 8, 10, 11, 12, 16, 21])) else (if k≤5644696963216 then ([0, 3, 6, 7, 8, 9, 11, 14]) else ([0, 5, 10, 11, 13, 15, 17, 24])))))

private def rowHeights14Chunk100 (k : ℕ) : List ℤ :=
  if k≤5781330609312 then (if k≤5644730519688 then (if k≤5644730126472 then (if k≤5644696965264 then (if k≤5644696965256 then ([0, 5, 10, 11, 13, 15, 17, 23]) else ([0, 5, 10, 11, 13, 15, 17, 21])) else (if k≤5644730124432 then ([0, 3, 6, 8, 6, 9, 10, 14]) else ([0, 1, 2, 3, 2, 3, 4, 5]))) else (if k≤5644730517648 then (if k≤5644730516112 then ([0, 4, 8, 14, 13, 12, 20, 27]) else ([0, 6, 12, 16, 17, 18, 20, 23])) else (if k≤5644730519682 then ([0, 5, 10, 13, 14, 15, 16, 27]) else ([0, 5, 10, 13, 14, 15, 16, 19])))) else (if k≤5781330348192 then (if k≤5781330348168 then (if k≤5644730519696 then ([0, 5, 10, 13, 14, 15, 16, 18]) else ([0, 7, 14, 11, 15, 16, 21, 31])) else (if k≤5781330348176 then ([0, 7, 14, 11, 15, 16, 21, 27]) else ([0, 7, 14, 11, 15, 16, 21, 26]))) else (if k≤5781330609288 then (if k≤5781330350216 then ([0, 3, 6, 5, 7, 8, 9, 13]) else ([0, 2, 4, 3, 4, 5, 6, 9])) else (if k≤5781330609296 then ([0, 2, 4, 3, 4, 5, 6, 8]) else ([0, 2, 4, 3, 4, 5, 6, 7]))))) else (if k≤5781363771536 then (if k≤5781330612356 then (if k≤5781330610320 then (if k≤5781330610308 then ([0, 5, 10, 7, 9, 11, 15, 20]) else ([0, 5, 10, 7, 9, 11, 15, 21])) else (if k≤5781330610336 then ([0, 5, 10, 7, 9, 11, 15, 19]) else ([0, 2, 4, 3, 4, 5, 6, 8]))) else (if k≤5781330612384 then (if k≤5781330612360 then ([0, 2, 4, 3, 4, 5, 6, 9]) else ([0, 2, 4, 3, 4, 5, 6, 7])) else (if k≤5781363771528 then ([0, 7, 14, 13, 12, 17, 21, 29]) else ([0, 7, 14, 13, 12, 17, 21, 30])))) else (if k≤5781364163216 then (if k≤5781363773576 then (if k≤5781363771552 then ([0, 7, 14, 13, 12, 17, 21, 25]) else ([0, 6, 12, 11, 10, 14, 18, 25])) else (if k≤5781364163208 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4]))) else (if k≤5781364164738 then (if k≤5781364163232 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 5, 10, 11, 12, 13, 15, 25])) else (if k≤5781364164752 then ([0, 5, 10, 11, 12, 13, 15, 18]) else ([0, 5, 10, 11, 12, 13, 15, 17])))))

private def rowHeights14Chunk101 (k : ℕ) : List ℤ :=
  if k≤5781632602248 then (if k≤5781599047812 then (if k≤5781598783632 then (if k≤5781364166792 then (if k≤5781364166786 then ([0, 4, 8, 9, 10, 11, 12, 20]) else ([0, 4, 8, 9, 10, 11, 12, 15])) else (if k≤5781364166816 then ([0, 4, 8, 9, 10, 11, 12, 13]) else ([0, 6, 12, 10, 13, 14, 18, 23]))) else (if k≤5781599044752 then (if k≤5781598785672 then ([0, 6, 12, 11, 14, 16, 18, 25]) else ([0, 8, 16, 14, 17, 20, 24, 31])) else (if k≤5781599045776 then ([0, 3, 6, 5, 6, 7, 9, 12]) else ([0, 5, 10, 9, 11, 13, 15, 20])))) else (if k≤5781632209032 then (if k≤5781599047824 then (if k≤5781599047816 then ([0, 5, 10, 9, 11, 13, 15, 21]) else ([0, 5, 10, 9, 11, 13, 15, 19])) else (if k≤5781632206992 then ([0, 6, 12, 14, 11, 16, 18, 25]) else ([0, 6, 12, 13, 10, 14, 18, 23]))) else (if k≤5781632600208 then (if k≤5781632598672 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 6, 12, 14, 15, 16, 18, 21])) else (if k≤5781632602242 then ([0, 5, 10, 12, 13, 14, 15, 25]) else ([0, 5, 10, 12, 13, 14, 15, 18]))))) else (if k≤9938892113040 then (if k≤9938858692740 then (if k≤9938858689680 then (if k≤5781632602256 then ([0, 5, 10, 12, 13, 14, 15, 17]) else ([0, 2, 3, 4, 6, 9, 15, 24])) else (if k≤9938858689696 then ([0, 2, 3, 4, 6, 9, 15, 21]) else ([0, 2, 3, 4, 6, 9, 12, 21]))) else (if k≤9938860786848 then (if k≤9938858692768 then ([0, 2, 3, 4, 6, 9, 12, 15]) else ([0, 2, 3, 4, 6, 6, 9, 12])) else (if k≤9938860789920 then ([0, 4, 6, 8, 12, 15, 18, 21]) else ([0, 2, 3, 4, 5, 8, 13, 21])))) else (if k≤9938892243600 then (if k≤9938892116100 then (if k≤9938892113056 then ([0, 2, 3, 4, 5, 8, 13, 18]) else ([0, 2, 3, 4, 5, 8, 11, 19])) else (if k≤9938892116128 then ([0, 2, 3, 4, 5, 8, 11, 14]) else ([0, 2, 3, 4, 5, 7, 12, 19]))) else (if k≤9938892247170 then (if k≤9938892243616 then ([0, 2, 3, 4, 5, 7, 12, 17]) else ([0, 2, 3, 4, 5, 7, 9, 16])) else (if k≤9938892247200 then ([0, 2, 3, 4, 5, 7, 9, 11]) else ([0, 4, 6, 8, 10, 11, 16, 21])))))

private def rowHeights14Chunk102 (k : ℕ) : List ℤ :=
  if k≤9939160682640 then (if k≤9939129225348 then (if k≤9939127125136 then (if k≤9938894340768 then (if k≤9938894213280 then ([0, 4, 6, 8, 10, 13, 16, 19]) else ([0, 4, 6, 8, 10, 9, 14, 19])) else (if k≤9938894344352 then ([0, 2, 3, 4, 5, 6, 7, 8]) else ([0, 4, 6, 8, 9, 12, 18, 27]))) else (if k≤9939127128208 then (if k≤9939127128196 then ([0, 4, 6, 8, 9, 12, 15, 24]) else ([0, 4, 6, 8, 9, 12, 15, 21])) else (if k≤9939129222288 then ([0, 2, 3, 4, 6, 6, 9, 12]) else ([0, 2, 3, 4, 5, 6, 7, 11])))) else (if k≤9939160551556 then (if k≤9939129225376 then (if k≤9939129225360 then ([0, 2, 3, 4, 5, 6, 7, 9]) else ([0, 2, 3, 4, 5, 6, 7, 8])) else (if k≤9939160548496 then ([0, 4, 6, 8, 7, 10, 14, 21]) else ([0, 4, 6, 8, 7, 10, 13, 20]))) else (if k≤9939160679056 then (if k≤9939160551568 then ([0, 4, 6, 8, 7, 10, 13, 19]) else ([0, 2, 3, 4, 4, 5, 8, 12])) else (if k≤9939160682626 then ([0, 2, 3, 4, 4, 5, 6, 10]) else ([0, 2, 3, 4, 4, 5, 6, 8]))))) else (if k≤9939162779808 then (if k≤9939162648736 then (if k≤9939162648708 then (if k≤9939162645648 then ([0, 4, 6, 8, 9, 10, 14, 19]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤9939162648720 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7]))) else (if k≤9939162779778 then (if k≤9939162776208 then ([0, 4, 6, 8, 11, 10, 16, 21]) else ([0, 6, 9, 12, 13, 15, 17, 28])) else (if k≤9939162779792 then ([0, 6, 9, 12, 13, 15, 17, 21]) else ([0, 6, 9, 12, 13, 15, 17, 19])))) else (if k≤9939663999136 then (if k≤9939663999108 then (if k≤9939663996048 then ([0, 8, 12, 16, 15, 18, 24, 33]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤9939663999120 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7]))) else (if k≤9939697422468 then (if k≤9939697419408 then ([0, 2, 3, 4, 3, 4, 5, 7]) else ([0, 2, 3, 4, 3, 4, 5, 7])) else (if k≤9939697422480 then ([0, 2, 3, 4, 3, 4, 5, 7]) else ([0, 2, 3, 4, 3, 4, 5, 6])))))

private def rowHeights14Chunk103 (k : ℕ) : List ℤ :=
  if k≤9973251852420 then (if k≤9973218429088 then (if k≤9939697553568 then (if k≤9939697553538 then (if k≤9939697549968 then ([0, 8, 12, 16, 13, 14, 20, 27]) else ([0, 6, 9, 12, 11, 13, 15, 24])) else (if k≤9939697553552 then ([0, 6, 9, 12, 11, 13, 15, 19]) else ([0, 6, 9, 12, 11, 13, 15, 17]))) else (if k≤9973218428064 then (if k≤9973218428040 then ([0, 1, 2, 2, 3, 4, 6, 10]) else ([0, 1, 2, 2, 3, 4, 6, 8])) else (if k≤9973218429060 then ([0, 1, 2, 2, 3, 4, 6, 10]) else ([0, 1, 2, 2, 3, 4, 6, 8])))) else (if k≤9973220526240 then (if k≤9973218690208 then (if k≤9973218690180 then ([0, 1, 2, 2, 3, 4, 6, 10]) else ([0, 1, 2, 2, 3, 4, 6, 8])) else (if k≤9973220525216 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5]))) else (if k≤9973251851400 then (if k≤9973220787360 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 3, 5, 6, 7, 11, 17, 28])) else (if k≤9973251851424 then ([0, 3, 5, 6, 7, 11, 17, 23]) else ([0, 3, 5, 6, 7, 11, 16, 27]))))) else (if k≤9973252244610 then (if k≤9973251983490 then (if k≤9973251981960 then (if k≤9973251852448 then ([0, 3, 5, 6, 7, 11, 16, 21]) else ([0, 3, 5, 6, 7, 9, 15, 24])) else (if k≤9973251981984 then ([0, 3, 5, 6, 7, 9, 15, 21]) else ([0, 3, 5, 6, 7, 9, 12, 21]))) else (if k≤9973252244100 then (if k≤9973251983520 then ([0, 3, 5, 6, 7, 9, 12, 15]) else ([0, 3, 5, 6, 7, 8, 13, 21])) else (if k≤9973252244128 then ([0, 3, 5, 6, 7, 8, 13, 18]) else ([0, 3, 5, 6, 7, 8, 11, 19])))) else (if k≤9973254079136 then (if k≤9973253948576 then (if k≤9973252244640 then ([0, 3, 5, 6, 7, 8, 11, 14]) else ([0, 3, 5, 6, 7, 8, 11, 14])) else (if k≤9973253949600 then ([0, 6, 10, 12, 14, 17, 22, 27]) else ([0, 3, 5, 6, 7, 6, 9, 12]))) else (if k≤9973254341280 then (if k≤9973254080672 then ([0, 6, 10, 12, 14, 15, 18, 21]) else ([0, 6, 10, 12, 14, 11, 16, 21])) else (if k≤9973254341792 then ([0, 6, 10, 12, 14, 13, 16, 19]) else ([0, 3, 5, 6, 7, 9, 13, 20])))))

private def rowHeights14Chunk104 (k : ℕ) : List ℤ :=
  if k≤9973488963720 then (if k≤9973487128708 then (if k≤9973486866564 then (if k≤9973486864516 then (if k≤9973486863504 then ([0, 3, 5, 6, 7, 9, 13, 19]) else ([0, 3, 5, 6, 7, 9, 12, 19])) else (if k≤9973486864528 then ([0, 3, 5, 6, 7, 9, 12, 17]) else ([0, 3, 5, 6, 7, 9, 11, 17]))) else (if k≤9973487125636 then (if k≤9973486866568 then ([0, 3, 5, 6, 7, 9, 11, 16]) else ([0, 4, 7, 8, 10, 12, 17, 27])) else (if k≤9973487125648 then ([0, 4, 7, 8, 10, 12, 17, 24]) else ([0, 4, 7, 8, 10, 12, 14, 21])))) else (if k≤9973488961668 then (if k≤9973488960656 then (if k≤9973488960648 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤9973488960672 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 6]))) else (if k≤9973488961696 then (if k≤9973488961680 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤9973488963716 then ([0, 5, 9, 10, 13, 15, 17, 25]) else ([0, 5, 9, 10, 13, 15, 17, 24]))))) else (if k≤9973520287876 then (if k≤9973489222816 then (if k≤9973489222788 then (if k≤9973488963744 then ([0, 5, 9, 10, 13, 15, 17, 19]) else ([0, 1, 2, 2, 3, 3, 4, 6])) else (if k≤9973489222800 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5]))) else (if k≤9973520286856 then (if k≤9973489225860 then ([0, 6, 11, 12, 16, 18, 20, 29]) else ([0, 5, 7, 10, 9, 13, 19, 28])) else (if k≤9973520286864 then ([0, 5, 7, 10, 9, 13, 19, 29]) else ([0, 5, 7, 10, 9, 13, 16, 25])))) else (if k≤9973520417416 then (if k≤9973520289924 then (if k≤9973520287888 then ([0, 5, 7, 10, 9, 13, 16, 23]) else ([0, 5, 7, 10, 9, 13, 17, 27])) else (if k≤9973520289928 then ([0, 5, 7, 10, 9, 13, 17, 24]) else ([0, 2, 3, 4, 4, 5, 8, 12]))) else (if k≤9973520418946 then (if k≤9973520417424 then ([0, 2, 3, 4, 4, 5, 8, 12]) else ([0, 2, 3, 4, 4, 5, 6, 10])) else (if k≤9973520418960 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 10])))))

private def rowHeights14Chunk105 (k : ℕ) : List ℤ :=
  if k≤9973522387104 then (if k≤9973522384008 then (if k≤9973520680066 then (if k≤9973520679556 then (if k≤9973520421000 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 5, 8, 10, 11, 12, 19, 30])) else (if k≤9973520679568 then ([0, 5, 8, 10, 11, 12, 19, 27]) else ([0, 5, 8, 10, 11, 12, 16, 27]))) else (if k≤9973520683138 then (if k≤9973520680080 then ([0, 5, 8, 10, 11, 12, 16, 21]) else ([0, 5, 8, 10, 11, 12, 13, 21])) else (if k≤9973520683140 then ([0, 5, 8, 10, 11, 12, 13, 18]) else ([0, 7, 11, 14, 15, 17, 23, 32])))) else (if k≤9973522385040 then (if k≤9973522384032 then (if k≤9973522384016 then ([0, 7, 11, 14, 15, 17, 23, 31]) else ([0, 7, 11, 14, 15, 17, 23, 29])) else (if k≤9973522385028 then ([0, 2, 3, 4, 4, 5, 6, 9]) else ([0, 2, 3, 4, 4, 5, 6, 8]))) else (if k≤9973522387076 then (if k≤9973522385056 then ([0, 2, 3, 4, 4, 5, 6, 7]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤9973522387080 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7]))))) else (if k≤9973522518152 then (if k≤9973522516098 then (if k≤9973522514576 then (if k≤9973522514568 then ([0, 5, 9, 10, 13, 11, 17, 24]) else ([0, 5, 9, 10, 13, 11, 17, 21])) else (if k≤9973522514592 then ([0, 5, 9, 10, 13, 11, 17, 23]) else ([0, 5, 8, 10, 11, 12, 14, 23]))) else (if k≤9973522516128 then (if k≤9973522516112 then ([0, 5, 8, 10, 11, 12, 14, 17]) else ([0, 5, 8, 10, 11, 12, 14, 16])) else (if k≤9973522518146 then ([0, 7, 11, 14, 15, 17, 19, 31]) else ([0, 7, 11, 14, 15, 17, 19, 24])))) else (if k≤9973522776736 then (if k≤9973522776708 then (if k≤9973522518176 then ([0, 7, 11, 14, 15, 17, 19, 21]) else ([0, 6, 11, 12, 16, 13, 20, 29])) else (if k≤9973522776720 then ([0, 6, 11, 12, 16, 13, 20, 24]) else ([0, 6, 11, 12, 16, 13, 20, 27]))) else (if k≤9973522777232 then (if k≤9973522777218 then ([0, 7, 12, 14, 17, 16, 20, 33]) else ([0, 7, 12, 14, 17, 16, 20, 23])) else (if k≤9973522777248 then ([0, 7, 12, 14, 17, 16, 20, 24]) else ([0, 8, 13, 16, 18, 19, 20, 32])))))

private def rowHeights14Chunk106 (k : ℕ) : List ℤ :=
  if k≤9974057157768 then (if k≤9974023735456 then (if k≤9974023734416 then (if k≤9973522780320 then (if k≤9973522780292 then ([0, 8, 13, 16, 18, 19, 20, 27]) else ([0, 8, 13, 16, 18, 19, 20, 21])) else (if k≤9974023734408 then ([0, 5, 7, 10, 9, 11, 15, 20]) else ([0, 5, 7, 10, 9, 11, 15, 21]))) else (if k≤9974023735428 then (if k≤9974023734432 then ([0, 5, 7, 10, 9, 11, 15, 19]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤9974023735440 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7])))) else (if k≤9974023996548 then (if k≤9974023737480 then (if k≤9974023737476 then ([0, 2, 3, 4, 4, 5, 6, 9]) else ([0, 2, 3, 4, 4, 5, 6, 8])) else (if k≤9974023737504 then ([0, 2, 3, 4, 4, 5, 6, 7]) else ([0, 7, 11, 14, 15, 16, 21, 31]))) else (if k≤9974023996576 then (if k≤9974023996560 then ([0, 7, 11, 14, 15, 16, 21, 27]) else ([0, 7, 11, 14, 15, 16, 21, 26])) else (if k≤9974023999620 then ([0, 3, 5, 6, 7, 8, 9, 13]) else ([0, 4, 5, 8, 6, 8, 11, 14]))))) else (if k≤9974057160864 then (if k≤9974057158800 then (if k≤9974057157792 then (if k≤9974057157776 then ([0, 4, 5, 8, 6, 8, 11, 16]) else ([0, 4, 5, 8, 6, 8, 11, 14])) else (if k≤9974057158788 then ([0, 3, 4, 6, 5, 7, 8, 12]) else ([0, 3, 4, 6, 5, 7, 8, 11]))) else (if k≤9974057160836 then (if k≤9974057158816 then ([0, 3, 4, 6, 5, 7, 8, 9]) else ([0, 7, 9, 14, 11, 15, 19, 29])) else (if k≤9974057160840 then ([0, 7, 9, 14, 11, 15, 19, 24]) else ([0, 7, 9, 14, 11, 15, 19, 23])))) else (if k≤9974057289858 then (if k≤9974057288336 then (if k≤9974057288328 then ([0, 7, 9, 14, 11, 13, 19, 24]) else ([0, 7, 9, 14, 11, 13, 19, 27])) else (if k≤9974057288352 then ([0, 7, 9, 14, 11, 13, 19, 25]) else ([0, 7, 10, 14, 13, 16, 18, 29]))) else (if k≤9974057289888 then (if k≤9974057289872 then ([0, 7, 10, 14, 13, 16, 18, 23]) else ([0, 7, 10, 14, 13, 16, 18, 20])) else (if k≤9974057291906 then ([0, 5, 7, 10, 9, 11, 13, 21]) else ([0, 5, 7, 10, 9, 11, 13, 16])))))

private def rowHeights14Chunk107 (k : ℕ) : List ℤ :=
  if k≤10041937907848 then (if k≤9974057554050 then (if k≤9974057550496 then (if k≤9974057550468 then (if k≤9974057291936 then ([0, 5, 7, 10, 9, 11, 13, 15]) else ([0, 9, 13, 18, 17, 16, 23, 33])) else (if k≤9974057550480 then ([0, 9, 13, 18, 17, 16, 23, 29]) else ([0, 9, 13, 18, 17, 16, 23, 30]))) else (if k≤9974057550992 then (if k≤9974057550978 then ([0, 2, 3, 4, 4, 4, 5, 8]) else ([0, 2, 3, 4, 4, 4, 5, 6])) else (if k≤9974057551008 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 7, 11, 14, 15, 16, 17, 27])))) else (if k≤10041937904784 then (if k≤9974057554080 then (if k≤9974057554052 then ([0, 7, 11, 14, 15, 16, 17, 23]) else ([0, 7, 11, 14, 15, 16, 17, 18])) else (if k≤10041937904776 then ([0, 3, 7, 6, 9, 11, 15, 24]) else ([0, 3, 7, 6, 9, 11, 15, 21]))) else (if k≤10041937905808 then (if k≤10041937905796 then ([0, 3, 7, 6, 9, 11, 16, 25]) else ([0, 3, 7, 6, 9, 11, 16, 23])) else (if k≤10041937907844 then ([0, 3, 7, 6, 9, 11, 13, 19]) else ([0, 3, 7, 6, 9, 11, 13, 20]))))) else (if k≤10041940002960 then (if k≤10041940001928 then (if k≤10041938166928 then (if k≤10041938166916 then ([0, 2, 5, 4, 6, 8, 11, 17]) else ([0, 2, 5, 4, 6, 8, 11, 16])) else (if k≤10041938169988 then ([0, 2, 5, 4, 6, 8, 10, 15]) else ([0, 1, 2, 2, 3, 3, 4, 6]))) else (if k≤10041940001952 then (if k≤10041940001936 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤10041940002948 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5])))) else (if k≤10041940005024 then (if k≤10041940004996 then (if k≤10041940002976 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 5, 11, 10, 15, 17, 19, 27])) else (if k≤10041940005000 then ([0, 5, 11, 10, 15, 17, 19, 28]) else ([0, 5, 11, 10, 15, 17, 19, 21]))) else (if k≤10041940264080 then (if k≤10041940264068 then ([0, 1, 2, 2, 3, 3, 4, 6]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤10041940264096 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 4, 9, 8, 12, 14, 16, 23])))))

private def rowHeights14Chunk108 (k : ℕ) : List ℤ :=
  if k≤10041971721360 then (if k≤10041971458704 then (if k≤10041971329168 then (if k≤10041971328144 then (if k≤10041971328136 then ([0, 1, 2, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 2, 3, 4, 6])) else (if k≤10041971329156 then ([0, 1, 2, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 2, 3, 4, 6]))) else (if k≤10041971331208 then (if k≤10041971331204 then ([0, 1, 2, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 2, 3, 4, 6])) else (if k≤10041971458696 then ([0, 5, 9, 10, 11, 13, 21, 32]) else ([0, 5, 9, 10, 11, 13, 21, 31])))) else (if k≤10041971462280 then (if k≤10041971460240 then (if k≤10041971460226 then ([0, 5, 9, 10, 11, 13, 16, 27]) else ([0, 5, 9, 10, 11, 13, 16, 21])) else (if k≤10041971462274 then ([0, 5, 9, 10, 11, 13, 15, 25]) else ([0, 5, 9, 10, 11, 13, 15, 20]))) else (if k≤10041971720848 then (if k≤10041971720836 then ([0, 4, 7, 8, 9, 10, 16, 25]) else ([0, 4, 7, 8, 9, 10, 16, 23])) else (if k≤10041971721346 then ([0, 4, 7, 8, 9, 10, 13, 22]) else ([0, 4, 7, 8, 9, 10, 13, 17]))))) else (if k≤10041973426336 then (if k≤10041973425296 then (if k≤10041971724420 then (if k≤10041971724418 then ([0, 4, 7, 8, 9, 10, 11, 18]) else ([0, 4, 7, 8, 9, 10, 11, 15])) else (if k≤10041973425288 then ([0, 5, 9, 10, 11, 13, 17, 24]) else ([0, 5, 9, 10, 11, 13, 17, 23]))) else (if k≤10041973426308 then (if k≤10041973425312 then ([0, 5, 9, 10, 11, 13, 17, 21]) else ([0, 6, 11, 12, 13, 16, 20, 29])) else (if k≤10041973426320 then ([0, 6, 11, 12, 13, 16, 20, 27]) else ([0, 6, 11, 12, 13, 16, 20, 24])))) else (if k≤10041973555848 then (if k≤10041973428360 then (if k≤10041973428356 then ([0, 7, 13, 14, 15, 19, 23, 33]) else ([0, 7, 13, 14, 15, 19, 23, 32])) else (if k≤10041973428384 then ([0, 7, 13, 14, 15, 19, 23, 27]) else ([0, 7, 11, 14, 17, 15, 23, 32]))) else (if k≤10041973555872 then (if k≤10041973555856 then ([0, 7, 11, 14, 17, 15, 23, 29]) else ([0, 7, 11, 14, 17, 15, 23, 31])) else (if k≤10041973557378 then ([0, 7, 12, 14, 16, 17, 20, 33]) else ([0, 7, 12, 14, 16, 17, 20, 24])))))

private def rowHeights14Chunk109 (k : ℕ) : List ℤ :=
  if k≤10042208440452 then (if k≤10041973818498 then (if k≤10041973559456 then (if k≤10041973559426 then (if k≤10041973557408 then ([0, 7, 12, 14, 16, 17, 20, 23]) else ([0, 4, 7, 8, 9, 10, 11, 18])) else (if k≤10041973559432 then ([0, 4, 7, 8, 9, 10, 11, 14]) else ([0, 4, 7, 8, 9, 10, 11, 12]))) else (if k≤10041973818000 then (if k≤10041973817988 then ([0, 2, 3, 4, 5, 4, 6, 9]) else ([0, 2, 3, 4, 5, 4, 6, 7])) else (if k≤10041973818016 then ([0, 2, 3, 4, 5, 4, 6, 8]) else ([0, 5, 8, 10, 12, 11, 14, 23])))) else (if k≤10041973821572 then (if k≤10041973818528 then (if k≤10041973818512 then ([0, 5, 8, 10, 12, 11, 14, 16]) else ([0, 5, 8, 10, 12, 11, 14, 17])) else (if k≤10041973821570 then ([0, 7, 12, 14, 16, 17, 18, 29]) else ([0, 7, 12, 14, 16, 17, 18, 24]))) else (if k≤10042208437392 then (if k≤10041973821600 then ([0, 7, 12, 14, 16, 17, 18, 19]) else ([0, 1, 2, 2, 3, 3, 4, 5])) else (if k≤10042208438416 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 3, 6, 6, 8, 9, 10, 14]))))) else (if k≤10042241863816 then (if k≤10042208702596 then (if k≤10042208440464 then (if k≤10042208440456 then ([0, 3, 6, 6, 8, 9, 10, 14]) else ([0, 3, 6, 6, 8, 9, 10, 12])) else (if k≤10042208699536 then ([0, 1, 2, 2, 3, 3, 4, 5]) else ([0, 3, 6, 6, 8, 9, 10, 14]))) else (if k≤10042241861776 then (if k≤10042241860752 then ([0, 3, 5, 6, 6, 7, 9, 12]) else ([0, 6, 10, 12, 11, 14, 16, 21])) else (if k≤10042241863812 then ([0, 9, 15, 18, 17, 21, 25, 35]) else ([0, 9, 15, 18, 17, 21, 25, 32])))) else (if k≤10042241994882 then (if k≤10042241991312 then (if k≤10042241863824 then ([0, 9, 15, 18, 17, 21, 25, 33]) else ([0, 3, 5, 6, 8, 7, 11, 14])) else (if k≤10042241992848 then ([0, 6, 10, 12, 13, 14, 16, 19]) else ([0, 9, 15, 18, 19, 21, 23, 37]))) else (if k≤10042241994896 then (if k≤10042241994888 then ([0, 9, 15, 18, 19, 21, 23, 28]) else ([0, 9, 15, 18, 19, 21, 23, 27])) else (if k≤10042242253456 then ([0, 6, 10, 12, 17, 14, 22, 27]) else ([0, 6, 10, 12, 15, 14, 18, 21])))))

private def rowHeights14Chunk110 (k : ℕ) : List ℤ :=
  if k≤10042776765072 then (if k≤10042743214224 then (if k≤10042743211152 then (if k≤10042242257028 then (if k≤10042242257026 then ([0, 9, 15, 18, 20, 21, 22, 35]) else ([0, 9, 15, 18, 20, 21, 22, 29])) else (if k≤10042242257040 then ([0, 9, 15, 18, 20, 21, 22, 24]) else ([0, 3, 5, 6, 6, 7, 9, 12]))) else (if k≤10042743214212 then (if k≤10042743212176 then ([0, 8, 14, 16, 17, 20, 24, 31]) else ([0, 5, 9, 10, 11, 13, 15, 21])) else (if k≤10042743214216 then ([0, 5, 9, 10, 11, 13, 15, 20]) else ([0, 5, 9, 10, 11, 13, 15, 19])))) else (if k≤10042776635536 then (if k≤10042743476356 then (if k≤10042743473296 then ([0, 6, 10, 12, 13, 14, 18, 23]) else ([0, 6, 11, 12, 14, 16, 18, 25])) else (if k≤10042776634512 then ([0, 2, 3, 4, 3, 4, 5, 7]) else ([0, 5, 8, 10, 8, 11, 12, 16]))) else (if k≤10042776637576 then (if k≤10042776637572 then ([0, 2, 3, 4, 3, 4, 5, 7]) else ([0, 2, 3, 4, 3, 4, 5, 6])) else (if k≤10042776637584 then ([0, 2, 3, 4, 3, 4, 5, 7]) else ([0, 5, 7, 10, 8, 9, 13, 18]))))) else (if k≤10042777030788 then (if k≤10042776768656 then (if k≤10042776768642 then (if k≤10042776766608 then ([0, 10, 16, 20, 19, 22, 24, 29]) else ([0, 7, 11, 14, 13, 15, 17, 27])) else (if k≤10042776768648 then ([0, 7, 11, 14, 13, 15, 17, 20]) else ([0, 7, 11, 14, 13, 15, 17, 21]))) else (if k≤10042777027728 then (if k≤10042777027216 then ([0, 10, 14, 20, 19, 18, 26, 33]) else ([0, 2, 3, 4, 4, 4, 5, 6])) else (if k≤10042777030786 then ([0, 8, 13, 16, 17, 18, 19, 30]) else ([0, 8, 13, 16, 17, 18, 19, 25])))) else (if k≤10179376858272 then (if k≤10179376858248 then (if k≤10042777030800 then ([0, 8, 13, 16, 17, 18, 19, 21]) else ([0, 5, 13, 10, 15, 17, 21, 32])) else (if k≤10179376858256 then ([0, 5, 13, 10, 15, 17, 21, 27]) else ([0, 5, 13, 10, 15, 17, 21, 25]))) else (if k≤10179376859280 then (if k≤10179376859268 then ([0, 4, 11, 8, 12, 13, 18, 25]) else ([0, 4, 11, 8, 12, 13, 18, 24])) else (if k≤10179376859296 then ([0, 4, 11, 8, 12, 13, 18, 23]) else ([0, 2, 5, 4, 6, 7, 8, 11])))))

private def rowHeights14Chunk111 (k : ℕ) : List ℤ :=
  if k≤10179410412168 then (if k≤10179410281616 then (if k≤10179377120400 then (if k≤10179376861344 then (if k≤10179376861320 then ([0, 2, 5, 4, 6, 7, 8, 12]) else ([0, 2, 5, 4, 6, 7, 8, 9])) else (if k≤10179377120388 then ([0, 1, 3, 2, 3, 4, 5, 7]) else ([0, 1, 3, 2, 3, 4, 5, 7]))) else (if k≤10179377123460 then (if k≤10179377120416 then ([0, 1, 3, 2, 3, 4, 5, 6]) else ([0, 1, 3, 2, 3, 4, 5, 7])) else (if k≤10179410281608 then ([0, 7, 15, 14, 13, 19, 23, 32]) else ([0, 7, 15, 14, 13, 19, 23, 33])))) else (if k≤10179410282656 then (if k≤10179410282628 then (if k≤10179410281632 then ([0, 7, 15, 14, 13, 19, 23, 27]) else ([0, 6, 13, 12, 11, 16, 20, 27])) else (if k≤10179410282640 then ([0, 6, 13, 12, 11, 16, 20, 29]) else ([0, 6, 13, 12, 11, 16, 20, 24]))) else (if k≤10179410284680 then (if k≤10179410284676 then ([0, 5, 11, 10, 9, 13, 17, 23]) else ([0, 5, 11, 10, 9, 13, 17, 24])) else (if k≤10179410284704 then ([0, 5, 11, 10, 9, 13, 17, 21]) else ([0, 1, 2, 2, 2, 2, 3, 4]))))) else (if k≤10179410415776 then (if k≤10179410413712 then (if k≤10179410412192 then (if k≤10179410412176 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤10179410413698 then ([0, 8, 15, 16, 17, 19, 22, 36]) else ([0, 8, 15, 16, 17, 19, 22, 27]))) else (if k≤10179410415746 then (if k≤10179410413728 then ([0, 8, 15, 16, 17, 19, 22, 25]) else ([0, 7, 13, 14, 15, 17, 19, 31])) else (if k≤10179410415752 then ([0, 7, 13, 14, 15, 17, 19, 24]) else ([0, 7, 13, 14, 15, 17, 19, 21])))) else (if k≤10179410674818 then (if k≤10179410674320 then (if k≤10179410674308 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤10179410674336 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 7, 13, 14, 15, 16, 19, 31]))) else (if k≤10179410674848 then (if k≤10179410674832 then ([0, 7, 13, 14, 15, 16, 19, 23]) else ([0, 7, 13, 14, 15, 16, 19, 22])) else (if k≤10179410677890 then ([0, 5, 9, 10, 11, 12, 13, 21]) else ([0, 5, 9, 10, 11, 12, 13, 17])))))

private def rowHeights14Chunk112 (k : ℕ) : List ℤ :=
  if k≤10179678851202 then (if k≤10179645558916 then (if k≤10179645296772 then (if k≤10179645293712 then (if k≤10179410677920 then ([0, 5, 9, 10, 11, 12, 13, 14]) else ([0, 3, 7, 6, 8, 9, 11, 14])) else (if k≤10179645294736 then ([0, 4, 10, 8, 11, 12, 16, 21]) else ([0, 5, 11, 10, 13, 15, 17, 23]))) else (if k≤10179645296784 then (if k≤10179645296776 then ([0, 5, 11, 10, 13, 15, 17, 24]) else ([0, 5, 11, 10, 13, 15, 17, 21])) else (if k≤10179645555856 then ([0, 6, 14, 12, 15, 18, 22, 29]) else ([0, 4, 9, 8, 10, 12, 14, 19])))) else (if k≤10179678720136 then (if k≤10179678718096 then (if k≤10179678717072 then ([0, 5, 9, 10, 8, 11, 13, 18]) else ([0, 8, 14, 16, 13, 18, 20, 27])) else (if k≤10179678720132 then ([0, 7, 13, 14, 11, 15, 19, 25]) else ([0, 7, 13, 14, 11, 15, 19, 24]))) else (if k≤10179678847632 then (if k≤10179678720144 then ([0, 7, 13, 14, 11, 15, 19, 27]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤10179678849168 then ([0, 4, 7, 8, 8, 9, 10, 12]) else ([0, 4, 7, 8, 8, 9, 10, 16]))))) else (if k≤18734951711880 then (if k≤10179679110288 then (if k≤10179678851216 then (if k≤10179678851208 then ([0, 4, 7, 8, 8, 9, 10, 12]) else ([0, 4, 7, 8, 8, 9, 10, 12])) else (if k≤10179679109776 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 10, 18, 20, 21, 22, 26, 31]))) else (if k≤10179679113348 then (if k≤10179679113346 then ([0, 7, 12, 14, 15, 16, 17, 27]) else ([0, 7, 12, 14, 15, 16, 17, 22])) else (if k≤10179679113360 then ([0, 7, 12, 14, 15, 16, 17, 19]) else ([0, 4, 5, 6, 8, 11, 17, 28])))) else (if k≤18734951974020 then (if k≤18734951712900 then (if k≤18734951711904 then ([0, 4, 5, 6, 8, 11, 17, 23]) else ([0, 4, 5, 6, 8, 11, 16, 27])) else (if k≤18734951712928 then ([0, 4, 5, 6, 8, 11, 16, 21]) else ([0, 4, 5, 6, 8, 10, 15, 25]))) else (if k≤18734953809056 then (if k≤18734951974048 then ([0, 4, 5, 6, 8, 10, 15, 20]) else ([0, 4, 5, 6, 8, 8, 11, 14])) else (if k≤18734953810080 then ([0, 8, 10, 12, 16, 17, 22, 27]) else ([0, 8, 10, 12, 16, 15, 20, 25])))))

private def rowHeights14Chunk113 (k : ℕ) : List ℤ :=
  if k≤18734987364512 then (if k≤18734985267360 then (if k≤18734985136288 then (if k≤18734985135264 then (if k≤18734985135240 then ([0, 3, 4, 5, 6, 9, 14, 23]) else ([0, 3, 4, 5, 6, 9, 14, 19])) else (if k≤18734985136260 then ([0, 3, 4, 5, 6, 9, 13, 22]) else ([0, 3, 4, 5, 6, 9, 13, 17]))) else (if k≤18734985265824 then (if k≤18734985265800 then ([0, 3, 4, 5, 6, 8, 13, 21]) else ([0, 3, 4, 5, 6, 8, 13, 18])) else (if k≤18734985267330 then ([0, 3, 4, 5, 6, 8, 11, 19]) else ([0, 3, 4, 5, 6, 8, 11, 14])))) else (if k≤18734985528480 then (if k≤18734985527968 then (if k≤18734985527940 then ([0, 3, 4, 5, 6, 7, 11, 18]) else ([0, 3, 4, 5, 6, 7, 11, 15])) else (if k≤18734985528450 then ([0, 3, 4, 5, 6, 7, 10, 17]) else ([0, 3, 4, 5, 6, 7, 10, 13]))) else (if k≤18734987233440 then (if k≤18734987232416 then ([0, 6, 8, 10, 12, 13, 18, 23]) else ([0, 3, 4, 5, 6, 7, 9, 11])) else (if k≤18734987362976 then ([0, 6, 8, 10, 12, 11, 16, 21]) else ([0, 6, 8, 10, 12, 13, 16, 19]))))) else (if k≤18735220150408 then (if k≤18735220147344 then (if k≤18734987625632 then (if k≤18734987625120 then ([0, 3, 4, 5, 6, 5, 7, 9]) else ([0, 6, 8, 10, 12, 11, 14, 17])) else (if k≤18735220147336 then ([0, 5, 7, 9, 10, 13, 19, 29]) else ([0, 5, 7, 9, 10, 13, 19, 28]))) else (if k≤18735220148368 then (if k≤18735220148356 then ([0, 5, 7, 9, 10, 13, 17, 27]) else ([0, 5, 7, 9, 10, 13, 17, 24])) else (if k≤18735220150404 then ([0, 5, 7, 9, 10, 13, 16, 25]) else ([0, 5, 7, 9, 10, 13, 16, 23])))) else (if k≤18735222244488 then (if k≤18735220409488 then (if k≤18735220409476 then ([0, 3, 4, 5, 6, 7, 10, 16]) else ([0, 3, 4, 5, 6, 7, 10, 14])) else (if k≤18735220412548 then ([0, 3, 4, 5, 6, 7, 8, 12]) else ([0, 4, 5, 6, 8, 8, 11, 16]))) else (if k≤18735222244512 then (if k≤18735222244496 then ([0, 4, 5, 6, 8, 8, 11, 14]) else ([0, 4, 5, 6, 8, 8, 11, 14])) else (if k≤18735222245508 then ([0, 7, 9, 11, 14, 15, 19, 29]) else ([0, 7, 9, 11, 14, 15, 19, 24])))))

private def rowHeights14Chunk114 (k : ℕ) : List ℤ :=
  if k≤18735253701264 then (if k≤18735222509700 then (if k≤18735222247584 then (if k≤18735222247556 then (if k≤18735222245536 then ([0, 7, 9, 11, 14, 15, 19, 23]) else ([0, 3, 4, 5, 6, 7, 8, 12])) else (if k≤18735222247560 then ([0, 3, 4, 5, 6, 7, 8, 11]) else ([0, 3, 4, 5, 6, 7, 8, 9]))) else (if k≤18735222506640 then (if k≤18735222506628 then ([0, 9, 11, 13, 18, 17, 23, 35]) else ([0, 9, 11, 13, 18, 17, 23, 28])) else (if k≤18735222506656 then ([0, 9, 11, 13, 18, 17, 23, 29]) else ([0, 10, 13, 16, 20, 22, 24, 35])))) else (if k≤18735253571728 then (if k≤18735253570704 then (if k≤18735253570696 then ([0, 3, 5, 7, 6, 9, 13, 19]) else ([0, 3, 5, 7, 6, 9, 13, 20])) else (if k≤18735253571716 then ([0, 3, 5, 7, 6, 9, 11, 17]) else ([0, 3, 5, 7, 6, 9, 11, 16]))) else (if k≤18735253573768 then (if k≤18735253573764 then ([0, 3, 5, 7, 6, 9, 12, 19]) else ([0, 3, 5, 7, 6, 9, 12, 17])) else (if k≤18735253701256 then ([0, 2, 3, 4, 4, 5, 8, 12]) else ([0, 2, 3, 4, 4, 5, 8, 12]))))) else (if k≤18735253963920 then (if k≤18735253704840 then (if k≤18735253702800 then (if k≤18735253702786 then ([0, 2, 3, 4, 4, 5, 6, 10]) else ([0, 2, 3, 4, 4, 5, 6, 8])) else (if k≤18735253704834 then ([0, 2, 3, 4, 4, 5, 6, 10]) else ([0, 2, 3, 4, 4, 5, 6, 8]))) else (if k≤18735253963408 then (if k≤18735253963396 then ([0, 5, 7, 9, 10, 11, 17, 27]) else ([0, 5, 7, 9, 10, 11, 17, 24])) else (if k≤18735253963906 then ([0, 5, 7, 9, 10, 11, 15, 25]) else ([0, 5, 7, 9, 10, 11, 15, 20])))) else (if k≤18735255667856 then (if k≤18735253966980 then (if k≤18735253966978 then ([0, 5, 7, 9, 10, 11, 12, 19]) else ([0, 5, 7, 9, 10, 11, 12, 17])) else (if k≤18735255667848 then ([0, 5, 7, 9, 10, 11, 15, 21]) else ([0, 5, 7, 9, 10, 11, 15, 20]))) else (if k≤18735255668868 then (if k≤18735255667872 then ([0, 5, 7, 9, 10, 11, 15, 19]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤18735255668880 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7])))))

private def rowHeights14Chunk115 (k : ℕ) : List ℤ :=
  if k≤18735256061058 then (if k≤18735255799952 then (if k≤18735255798408 then (if k≤18735255670920 then (if k≤18735255670916 then ([0, 2, 3, 4, 4, 5, 6, 9]) else ([0, 2, 3, 4, 4, 5, 6, 8])) else (if k≤18735255670944 then ([0, 2, 3, 4, 4, 5, 6, 7]) else ([0, 7, 9, 11, 14, 13, 19, 27]))) else (if k≤18735255798432 then (if k≤18735255798416 then ([0, 7, 9, 11, 14, 13, 19, 24]) else ([0, 7, 9, 11, 14, 13, 19, 25])) else (if k≤18735255799938 then ([0, 5, 7, 9, 10, 11, 13, 21]) else ([0, 5, 7, 9, 10, 11, 13, 16])))) else (if k≤18735255802016 then (if k≤18735255801986 then (if k≤18735255799968 then ([0, 5, 7, 9, 10, 11, 13, 15]) else ([0, 7, 10, 13, 14, 16, 18, 29])) else (if k≤18735255801992 then ([0, 7, 10, 13, 14, 16, 18, 23]) else ([0, 7, 10, 13, 14, 16, 18, 20]))) else (if k≤18735256060560 then (if k≤18735256060548 then ([0, 4, 5, 6, 8, 7, 10, 15]) else ([0, 4, 5, 6, 8, 7, 10, 12])) else (if k≤18735256060576 then ([0, 4, 5, 6, 8, 7, 10, 13]) else ([0, 7, 9, 11, 14, 13, 17, 27]))))) else (if k≤18735757018272 then (if k≤18735256064132 then (if k≤18735256061088 then (if k≤18735256061072 then ([0, 7, 9, 11, 14, 13, 17, 20]) else ([0, 7, 9, 11, 14, 13, 17, 21])) else (if k≤18735256064130 then ([0, 8, 11, 14, 16, 17, 18, 28]) else ([0, 8, 11, 14, 16, 17, 18, 25]))) else (if k≤18735757018248 then (if k≤18735256064160 then ([0, 8, 11, 14, 16, 17, 18, 19]) else ([0, 7, 11, 15, 14, 17, 23, 31])) else (if k≤18735757018256 then ([0, 7, 11, 15, 14, 17, 23, 32]) else ([0, 7, 11, 15, 14, 17, 23, 29])))) else (if k≤18735757021316 then (if k≤18735757019280 then (if k≤18735757019268 then ([0, 2, 3, 4, 4, 5, 6, 9]) else ([0, 2, 3, 4, 4, 5, 6, 8])) else (if k≤18735757019296 then ([0, 2, 3, 4, 4, 5, 6, 7]) else ([0, 2, 3, 4, 4, 5, 6, 9]))) else (if k≤18735757021344 then (if k≤18735757021320 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7])) else (if k≤18735757280388 then ([0, 9, 13, 17, 18, 19, 25, 37]) else ([0, 9, 13, 17, 18, 19, 25, 32])))))

private def rowHeights14Chunk116 (k : ℕ) : List ℤ :=
  if k≤18735790573712 then (if k≤18735790442656 then (if k≤18735790441616 then (if k≤18735757283460 then (if k≤18735757280416 then ([0, 9, 13, 17, 18, 19, 25, 31]) else ([0, 8, 11, 14, 16, 18, 20, 29])) else (if k≤18735790441608 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 1, 2, 3, 2, 3, 4, 6]))) else (if k≤18735790442628 then (if k≤18735790441632 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 5, 9, 13, 10, 15, 17, 25])) else (if k≤18735790442640 then ([0, 5, 9, 13, 10, 15, 17, 24]) else ([0, 5, 9, 13, 10, 15, 17, 19])))) else (if k≤18735790572168 then (if k≤18735790444680 then (if k≤18735790444676 then ([0, 1, 2, 3, 2, 3, 4, 6]) else ([0, 1, 2, 3, 2, 3, 4, 5])) else (if k≤18735790444704 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 5, 9, 13, 10, 11, 17, 21]))) else (if k≤18735790572192 then (if k≤18735790572176 then ([0, 5, 9, 13, 10, 11, 17, 24]) else ([0, 5, 9, 13, 10, 11, 17, 23])) else (if k≤18735790573698 then ([0, 7, 11, 15, 14, 17, 19, 31]) else ([0, 7, 11, 15, 14, 17, 19, 24]))))) else (if k≤18735790834818 then (if k≤18735790575776 then (if k≤18735790575746 then (if k≤18735790573728 then ([0, 7, 11, 15, 14, 17, 19, 21]) else ([0, 5, 8, 11, 10, 12, 14, 23])) else (if k≤18735790575752 then ([0, 5, 8, 11, 10, 12, 14, 17]) else ([0, 5, 8, 11, 10, 12, 14, 16]))) else (if k≤18735790834320 then (if k≤18735790834308 then ([0, 7, 11, 15, 14, 13, 19, 27]) else ([0, 7, 11, 15, 14, 13, 19, 24])) else (if k≤18735790834336 then ([0, 7, 11, 15, 14, 13, 19, 25]) else ([0, 2, 3, 4, 4, 4, 5, 8])))) else (if k≤18735790837892 then (if k≤18735790834848 then (if k≤18735790834832 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 4, 5, 6])) else (if k≤18735790837890 then ([0, 7, 10, 13, 14, 15, 16, 25]) else ([0, 7, 10, 13, 14, 15, 16, 22]))) else (if k≤18769579885704 then (if k≤18735790837920 then ([0, 7, 10, 13, 14, 15, 16, 17]) else ([0, 4, 6, 7, 8, 10, 14, 21])) else (if k≤18769579886724 then ([0, 4, 6, 7, 8, 10, 13, 20]) else ([0, 4, 6, 7, 8, 10, 13, 19])))))

private def rowHeights14Chunk117 (k : ℕ) : List ℤ :=
  if k≤18769613441154 then (if k≤18769582244996 then (if k≤18769581982856 then (if k≤18769580147848 then (if k≤18769580147844 then ([0, 6, 9, 10, 12, 14, 19, 29]) else ([0, 6, 9, 10, 12, 14, 19, 28])) else (if k≤18769580148868 then ([0, 6, 9, 10, 12, 14, 18, 27]) else ([0, 2, 3, 3, 4, 4, 5, 7]))) else (if k≤18769581983880 then (if k≤18769581983876 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤18769581983904 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 2, 3, 3, 4, 4, 5, 7])))) else (if k≤18769613309064 then (if k≤18769582245024 then (if k≤18769582245000 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 6])) else (if k≤18769582246020 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 4, 6, 9, 8, 12, 18, 27]))) else (if k≤18769613310088 then (if k≤18769613310084 then ([0, 4, 6, 9, 8, 12, 15, 24]) else ([0, 4, 6, 9, 8, 12, 15, 21])) else (if k≤18769613439624 then ([0, 2, 3, 4, 4, 5, 8, 12]) else ([0, 2, 3, 4, 4, 5, 6, 10]))))) else (if k≤18769615406216 then (if k≤18769613702274 then (if k≤18769613701764 then (if k≤18769613441160 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 6, 9, 11, 12, 13, 20, 31])) else (if k≤18769613701768 then ([0, 6, 9, 11, 12, 13, 20, 29]) else ([0, 6, 9, 11, 12, 13, 17, 28]))) else (if k≤18769613703298 then (if k≤18769613702280 then ([0, 6, 9, 11, 12, 13, 17, 23]) else ([0, 6, 9, 11, 12, 13, 15, 24])) else (if k≤18769613703300 then ([0, 6, 9, 11, 12, 13, 15, 21]) else ([0, 8, 12, 15, 16, 18, 24, 33])))) else (if k≤18769615536776 then (if k≤18769615407240 then (if k≤18769615407236 then ([0, 2, 3, 4, 4, 5, 6, 9]) else ([0, 2, 3, 4, 4, 5, 6, 8])) else (if k≤18769615407264 then ([0, 2, 3, 4, 4, 5, 6, 7]) else ([0, 8, 12, 13, 16, 14, 20, 27]))) else (if k≤18769615538312 then (if k≤18769615538306 then ([0, 6, 9, 11, 12, 13, 15, 24]) else ([0, 6, 9, 11, 12, 13, 15, 19])) else (if k≤18769615538336 then ([0, 6, 9, 11, 12, 13, 15, 17]) else ([0, 10, 15, 16, 20, 17, 24, 33])))))

private def rowHeights14Chunk118 (k : ℕ) : List ℤ :=
  if k≤18770117019780 then (if k≤18769615800480 then (if k≤18769615799432 then (if k≤18769615798944 then (if k≤18769615798920 then ([0, 10, 15, 16, 20, 17, 24, 32]) else ([0, 10, 15, 16, 20, 17, 24, 31])) else (if k≤18769615799426 then ([0, 10, 15, 17, 20, 19, 23, 36]) else ([0, 10, 15, 17, 20, 19, 23, 29]))) else (if k≤18769615800450 then (if k≤18769615799456 then ([0, 10, 15, 17, 20, 19, 23, 27]) else ([0, 4, 6, 7, 8, 8, 9, 14])) else (if k≤18769615800452 then ([0, 4, 6, 7, 8, 8, 9, 12]) else ([0, 4, 6, 7, 8, 8, 9, 10])))) else (if k≤18770116757664 then (if k≤18770116757636 then (if k≤18770116756616 then ([0, 4, 6, 9, 8, 10, 14, 19]) else ([0, 2, 3, 4, 4, 5, 6, 9])) else (if k≤18770116757640 then ([0, 2, 3, 4, 4, 5, 6, 8]) else ([0, 2, 3, 4, 4, 5, 6, 7]))) else (if k≤18770117018760 then (if k≤18770117018756 then ([0, 8, 12, 15, 16, 17, 22, 32]) else ([0, 8, 12, 15, 16, 17, 22, 29])) else (if k≤18770117018784 then ([0, 8, 12, 15, 16, 17, 22, 27]) else ([0, 10, 15, 18, 20, 22, 26, 37]))))) else (if k≤18770150312096 then (if k≤18770150181024 then (if k≤18770150180996 then (if k≤18770150179976 then ([0, 2, 3, 6, 4, 6, 9, 12]) else ([0, 2, 3, 5, 4, 6, 7, 11])) else (if k≤18770150181000 then ([0, 2, 3, 5, 4, 6, 7, 9]) else ([0, 2, 3, 5, 4, 6, 7, 8]))) else (if k≤18770150312066 then (if k≤18770150310536 then ([0, 4, 6, 11, 8, 10, 16, 21]) else ([0, 6, 9, 13, 12, 15, 17, 28])) else (if k≤18770150312072 then ([0, 6, 9, 13, 12, 15, 17, 21]) else ([0, 6, 9, 13, 12, 15, 17, 19])))) else (if k≤18770150573186 then (if k≤18770150572680 then (if k≤18770150572676 then ([0, 8, 12, 17, 16, 15, 22, 32]) else ([0, 8, 12, 17, 16, 15, 22, 27])) else (if k≤18770150572704 then ([0, 8, 12, 17, 16, 15, 22, 29]) else ([0, 2, 3, 4, 4, 4, 5, 8]))) else (if k≤18770150573216 then (if k≤18770150573192 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 4, 5, 6])) else (if k≤18770150574210 then ([0, 10, 15, 19, 20, 21, 23, 36]) else ([0, 10, 15, 19, 20, 21, 23, 31])))))

private def rowHeights14Chunk119 (k : ℕ) : List ℤ :=
  if k≤18838064350344 then (if k≤18838033024136 then (if k≤18838030928008 then (if k≤18838030926984 then (if k≤18770150574240 then ([0, 10, 15, 19, 20, 21, 23, 25]) else ([0, 6, 10, 9, 12, 14, 18, 27])) else (if k≤18838030928004 then ([0, 6, 10, 9, 12, 14, 19, 28]) else ([0, 6, 10, 9, 12, 14, 19, 29]))) else (if k≤18838031189128 then (if k≤18838031189124 then ([0, 4, 7, 6, 8, 10, 13, 19]) else ([0, 4, 7, 6, 8, 10, 13, 20])) else (if k≤18838031190148 then ([0, 4, 7, 6, 8, 10, 14, 21]) else ([0, 2, 3, 3, 4, 4, 5, 7])))) else (if k≤18838033286276 then (if k≤18838033025160 then (if k≤18838033025156 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤18838033025184 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 2, 3, 3, 4, 4, 5, 7]))) else (if k≤18838033286304 then (if k≤18838033286280 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 6])) else (if k≤18838033287300 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 1, 2, 2, 2, 3, 4, 6]))))) else (if k≤18838064743554 then (if k≤18838064482434 then (if k≤18838064351368 then (if k≤18838064351364 then ([0, 1, 2, 2, 2, 3, 4, 6]) else ([0, 1, 2, 2, 2, 3, 4, 6])) else (if k≤18838064480904 then ([0, 6, 10, 11, 12, 14, 22, 33]) else ([0, 6, 10, 11, 12, 14, 17, 28]))) else (if k≤18838064743044 then (if k≤18838064482440 then ([0, 6, 10, 11, 12, 14, 17, 23]) else ([0, 5, 8, 9, 10, 11, 17, 26])) else (if k≤18838064743048 then ([0, 5, 8, 9, 10, 11, 17, 25]) else ([0, 5, 8, 9, 10, 11, 14, 23])))) else (if k≤18838066447496 then (if k≤18838064744578 then (if k≤18838064743560 then ([0, 5, 8, 9, 10, 11, 14, 19]) else ([0, 5, 8, 9, 10, 11, 13, 21])) else (if k≤18838064744580 then ([0, 5, 8, 9, 10, 11, 13, 18]) else ([0, 6, 10, 11, 12, 14, 18, 25]))) else (if k≤18838066448520 then (if k≤18838066448516 then ([0, 7, 12, 13, 14, 17, 21, 30]) else ([0, 7, 12, 13, 14, 17, 21, 29])) else (if k≤18838066448544 then ([0, 7, 12, 13, 14, 17, 21, 25]) else ([0, 10, 14, 17, 20, 18, 26, 35])))))

private def rowHeights14Chunk120 (k : ℕ) : List ℤ :=
  if k≤18838301460624 then (if k≤18838066840712 then (if k≤18838066840196 then (if k≤18838066579592 then (if k≤18838066579586 then ([0, 9, 14, 16, 18, 19, 22, 35]) else ([0, 9, 14, 16, 18, 19, 22, 28])) else (if k≤18838066579616 then ([0, 9, 14, 16, 18, 19, 22, 25]) else ([0, 3, 4, 5, 6, 5, 7, 10]))) else (if k≤18838066840224 then (if k≤18838066840200 then ([0, 3, 4, 5, 6, 5, 7, 9]) else ([0, 3, 4, 5, 6, 5, 7, 9])) else (if k≤18838066840706 then ([0, 7, 10, 12, 14, 13, 16, 25]) else ([0, 7, 10, 12, 14, 13, 16, 20])))) else (if k≤18838066841760 then (if k≤18838066841730 then (if k≤18838066840736 then ([0, 7, 10, 12, 14, 13, 16, 19]) else ([0, 4, 6, 7, 8, 8, 9, 14])) else (if k≤18838066841732 then ([0, 4, 6, 7, 8, 8, 9, 12]) else ([0, 4, 6, 7, 8, 8, 9, 10]))) else (if k≤18838301460612 then (if k≤18838301459592 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤18838301460616 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 6]))))) else (if k≤18838334883972 then (if k≤18838301721744 then (if k≤18838301721732 then (if k≤18838301462664 then ([0, 5, 8, 8, 10, 11, 12, 16]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤18838301721736 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 6]))) else (if k≤18838301724804 then (if k≤18838301722756 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 5, 8, 8, 10, 11, 12, 16])) else (if k≤18838334882952 then ([0, 3, 5, 6, 6, 7, 9, 12]) else ([0, 5, 9, 11, 10, 13, 15, 21])))) else (if k≤18838335013512 then (if k≤18838334883984 then (if k≤18838334883976 then ([0, 5, 9, 11, 10, 13, 15, 19]) else ([0, 5, 9, 11, 10, 13, 15, 20])) else (if k≤18838334886024 then ([0, 8, 14, 17, 16, 20, 24, 31]) else ([0, 5, 7, 8, 10, 9, 13, 18]))) else (if k≤18838335015048 then (if k≤18838335015042 then ([0, 7, 11, 13, 14, 15, 17, 27]) else ([0, 7, 11, 13, 14, 15, 17, 21])) else (if k≤18838335015056 then ([0, 7, 11, 13, 14, 15, 17, 20]) else ([0, 10, 16, 19, 20, 22, 24, 29])))))

private def rowHeights14Chunk121 (k : ℕ) : List ℤ :=
  if k≤18838836234384 then (if k≤18838335277188 then (if k≤18838335276162 then (if k≤18838335275656 then (if k≤18838335275652 then ([0, 11, 15, 17, 22, 19, 27, 39]) else ([0, 11, 15, 17, 22, 19, 27, 37])) else (if k≤18838335275664 then ([0, 11, 15, 17, 22, 19, 27, 32]) else ([0, 9, 13, 15, 18, 17, 21, 33]))) else (if k≤18838335276176 then (if k≤18838335276168 then ([0, 9, 13, 15, 18, 17, 21, 27]) else ([0, 9, 13, 15, 18, 17, 21, 24])) else (if k≤18838335277186 then ([0, 4, 6, 7, 8, 8, 9, 14]) else ([0, 4, 6, 7, 8, 8, 9, 12])))) else (if k≤18838335279240 then (if k≤18838335279234 then (if k≤18838335277200 then ([0, 4, 6, 7, 8, 8, 9, 10]) else ([0, 11, 17, 20, 22, 23, 24, 37])) else (if k≤18838335279236 then ([0, 11, 17, 20, 22, 23, 24, 31]) else ([0, 11, 17, 20, 22, 23, 24, 28]))) else (if k≤18838836234372 then (if k≤18838836233352 then ([0, 3, 5, 6, 6, 7, 9, 12]) else ([0, 9, 15, 17, 18, 21, 25, 35])) else (if k≤18838836234376 then ([0, 9, 15, 17, 18, 21, 25, 33]) else ([0, 9, 15, 17, 18, 21, 25, 32]))))) else (if k≤18838869657732 then (if k≤18838836495504 then (if k≤18838836495492 then (if k≤18838836236424 then ([0, 6, 10, 11, 12, 14, 16, 21]) else ([0, 7, 11, 13, 14, 15, 19, 27])) else (if k≤18838836495496 then ([0, 7, 11, 13, 14, 15, 19, 25]) else ([0, 7, 11, 13, 14, 15, 19, 24]))) else (if k≤18838836498564 then (if k≤18838836496516 then ([0, 5, 8, 9, 10, 11, 13, 18]) else ([0, 8, 13, 14, 16, 18, 20, 27])) else (if k≤18838869656712 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 3, 6, 8, 6, 9, 10, 14])))) else (if k≤18838869787272 then (if k≤18838869657744 then (if k≤18838869657736 then ([0, 3, 6, 8, 6, 9, 10, 12]) else ([0, 3, 6, 8, 6, 9, 10, 14])) else (if k≤18838869659784 then ([0, 1, 2, 3, 2, 3, 4, 5]) else ([0, 3, 5, 8, 6, 7, 11, 14]))) else (if k≤18838869788808 then (if k≤18838869788802 then ([0, 9, 15, 19, 18, 21, 23, 37]) else ([0, 9, 15, 19, 18, 21, 23, 27])) else (if k≤18838869788816 then ([0, 9, 15, 19, 18, 21, 23, 28]) else ([0, 6, 10, 13, 12, 14, 16, 19])))))

private def rowHeights14Chunk122 (k : ℕ) : List ℤ :=
  if k≤18975469881504 then (if k≤18838870050948 then (if k≤18838870049922 then (if k≤18838870049416 then (if k≤18838870049412 then ([0, 9, 13, 19, 18, 17, 25, 37]) else ([0, 9, 13, 19, 18, 17, 25, 31])) else (if k≤18838870049424 then ([0, 9, 13, 19, 18, 17, 25, 32]) else ([0, 2, 3, 4, 4, 4, 5, 8]))) else (if k≤18838870049936 then (if k≤18838870049928 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 2, 3, 4, 4, 4, 5, 6])) else (if k≤18838870050946 then ([0, 11, 17, 21, 22, 23, 25, 39]) else ([0, 11, 17, 21, 22, 23, 25, 33])))) else (if k≤18838870053000 then (if k≤18838870052994 then (if k≤18838870050960 then ([0, 11, 17, 21, 22, 23, 25, 28]) else ([0, 9, 14, 17, 18, 19, 20, 31])) else (if k≤18838870052996 then ([0, 9, 14, 17, 18, 19, 20, 26]) else ([0, 9, 14, 17, 18, 19, 20, 23]))) else (if k≤18975469881476 then (if k≤18975469880456 then ([0, 10, 18, 15, 20, 22, 26, 37]) else ([0, 8, 15, 12, 16, 17, 22, 29])) else (if k≤18975469881480 then ([0, 8, 15, 12, 16, 17, 22, 32]) else ([0, 8, 15, 12, 16, 17, 22, 27]))))) else (if k≤18975503304864 then (if k≤18975470143620 then (if k≤18975470142600 then (if k≤18975470142596 then ([0, 2, 4, 3, 4, 5, 6, 8]) else ([0, 2, 4, 3, 4, 5, 6, 9])) else (if k≤18975470142624 then ([0, 2, 4, 3, 4, 5, 6, 7]) else ([0, 4, 9, 6, 8, 10, 14, 19]))) else (if k≤18975503304836 then (if k≤18975503303816 then ([0, 6, 14, 13, 12, 18, 22, 31]) else ([0, 5, 12, 11, 10, 15, 19, 26])) else (if k≤18975503304840 then ([0, 5, 12, 11, 10, 15, 19, 27]) else ([0, 5, 12, 11, 10, 15, 19, 23])))) else (if k≤18975503435936 then (if k≤18975503435906 then (if k≤18975503434376 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 9, 16, 17, 18, 20, 23, 37])) else (if k≤18975503435912 then ([0, 9, 16, 17, 18, 20, 23, 29]) else ([0, 9, 16, 17, 18, 20, 23, 26]))) else (if k≤18975503696520 then (if k≤18975503696516 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤18975503696544 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 8, 14, 15, 16, 17, 20, 32])))))

private def rowHeights14Chunk123 (k : ℕ) : List ℤ :=
  if k≤18975771739272 then (if k≤18975738316936 then (if k≤18975503698052 then (if k≤18975503697056 then (if k≤18975503697032 then ([0, 8, 14, 15, 16, 17, 20, 25]) else ([0, 8, 14, 15, 16, 17, 20, 23])) else (if k≤18975503698050 then ([0, 7, 12, 13, 14, 15, 17, 27]) else ([0, 7, 12, 13, 14, 15, 17, 22]))) else (if k≤18975738315912 then (if k≤18975503698080 then ([0, 7, 12, 13, 14, 15, 17, 19]) else ([0, 5, 9, 8, 10, 11, 13, 18])) else (if k≤18975738316932 then ([0, 7, 13, 11, 14, 15, 19, 25]) else ([0, 7, 13, 11, 14, 15, 19, 27])))) else (if k≤18975738578056 then (if k≤18975738318984 then (if k≤18975738316944 then ([0, 7, 13, 11, 14, 15, 19, 24]) else ([0, 8, 14, 13, 16, 18, 20, 27])) else (if k≤18975738578052 then ([0, 9, 17, 15, 18, 21, 25, 33]) else ([0, 9, 17, 15, 18, 21, 25, 35]))) else (if k≤18975738579076 then (if k≤18975738578064 then ([0, 9, 17, 15, 18, 21, 25, 32]) else ([0, 3, 6, 5, 6, 7, 9, 12])) else (if k≤18975738581124 then ([0, 6, 11, 10, 12, 14, 16, 21]) else ([0, 3, 7, 8, 6, 9, 11, 14]))))) else (if k≤18975771871376 then (if k≤18975771742344 then (if k≤18975771740296 then (if k≤18975771740292 then ([0, 5, 11, 13, 10, 15, 17, 23]) else ([0, 5, 11, 13, 10, 15, 17, 21])) else (if k≤18975771740304 then ([0, 5, 11, 13, 10, 15, 17, 24]) else ([0, 4, 10, 11, 8, 12, 16, 21]))) else (if k≤18975771871362 then (if k≤18975771869832 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 4, 7, 8, 8, 9, 10, 16])) else (if k≤18975771871368 then ([0, 4, 7, 8, 8, 9, 10, 12]) else ([0, 4, 7, 8, 8, 9, 10, 12])))) else (if k≤18975772131984 then (if k≤18975772131972 then (if k≤18975771873416 then ([0, 4, 7, 8, 8, 9, 10, 12]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤18975772131976 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4]))) else (if k≤18975772132488 then (if k≤18975772132482 then ([0, 11, 19, 21, 22, 23, 27, 43]) else ([0, 11, 19, 21, 22, 23, 27, 33])) else (if k≤18975772132496 then ([0, 11, 19, 21, 22, 23, 27, 32]) else ([0, 9, 15, 17, 18, 19, 21, 33])))))

private def rowHeights14Chunk124 (k : ℕ) : List ℤ :=
  if k≤36327139853456 then (if k≤36327137757316 then (if k≤18975772135556 then (if k≤18975772133520 then (if k≤18975772133508 then ([0, 9, 15, 17, 18, 19, 21, 27]) else ([0, 9, 15, 17, 18, 19, 21, 24])) else (if k≤18975772135554 then ([0, 8, 13, 15, 16, 17, 18, 28]) else ([0, 8, 13, 15, 16, 17, 18, 23]))) else (if k≤36327137756296 then (if k≤18975772135560 then ([0, 8, 13, 15, 16, 17, 18, 21]) else ([0, 7, 8, 9, 11, 14, 20, 31])) else (if k≤36327137756304 then ([0, 7, 8, 9, 11, 14, 20, 29]) else ([0, 7, 8, 9, 11, 14, 19, 30])))) else (if k≤36327138018436 then (if k≤36327137759364 then (if k≤36327137757328 then ([0, 7, 8, 9, 11, 14, 19, 27]) else ([0, 7, 8, 9, 11, 14, 17, 26])) else (if k≤36327137759368 then ([0, 7, 8, 9, 11, 14, 17, 25]) else ([0, 6, 7, 8, 10, 12, 17, 27]))) else (if k≤36327138021508 then (if k≤36327138018448 then ([0, 6, 7, 8, 10, 12, 17, 24]) else ([0, 6, 7, 8, 10, 12, 14, 21])) else (if k≤36327139853448 then ([0, 4, 5, 6, 8, 8, 11, 16]) else ([0, 4, 5, 6, 8, 8, 11, 14]))))) else (if k≤36327140115588 then (if k≤36327139854496 then (if k≤36327139854468 then (if k≤36327139853472 then ([0, 4, 5, 6, 8, 8, 11, 14]) else ([0, 9, 11, 13, 17, 18, 23, 35])) else (if k≤36327139854480 then ([0, 9, 11, 13, 17, 18, 23, 29]) else ([0, 9, 11, 13, 17, 18, 23, 28]))) else (if k≤36327139856520 then (if k≤36327139856516 then ([0, 11, 13, 15, 19, 22, 25, 37]) else ([0, 11, 13, 15, 19, 22, 25, 35])) else (if k≤36327139856544 then ([0, 11, 13, 15, 19, 22, 25, 28]) else ([0, 7, 9, 11, 15, 14, 19, 29])))) else (if k≤36327171179656 then (if k≤36327140115616 then (if k≤36327140115600 then ([0, 7, 9, 11, 15, 14, 19, 23]) else ([0, 7, 9, 11, 15, 14, 19, 24])) else (if k≤36327140118660 then ([0, 5, 6, 7, 9, 10, 11, 16]) else ([0, 6, 7, 8, 9, 12, 17, 26]))) else (if k≤36327171180676 then (if k≤36327171179664 then ([0, 6, 7, 8, 9, 12, 17, 25]) else ([0, 6, 7, 8, 9, 12, 16, 25])) else (if k≤36327171180688 then ([0, 6, 7, 8, 9, 12, 16, 23]) else ([0, 6, 7, 8, 9, 12, 15, 23])))))

private def rowHeights14Chunk125 (k : ℕ) : List ℤ :=
  if k≤36327173276832 then (if k≤36327171572356 then (if k≤36327171311746 then (if k≤36327171310216 then (if k≤36327171182728 then ([0, 6, 7, 8, 9, 12, 15, 22]) else ([0, 5, 6, 7, 8, 10, 15, 23])) else (if k≤36327171310224 then ([0, 5, 6, 7, 8, 10, 15, 22]) else ([0, 5, 6, 7, 8, 10, 13, 21]))) else (if k≤36327171313794 then (if k≤36327171311760 then ([0, 5, 6, 7, 8, 10, 13, 18]) else ([0, 5, 6, 7, 8, 10, 12, 19])) else (if k≤36327171313800 then ([0, 5, 6, 7, 8, 10, 12, 17]) else ([0, 4, 5, 6, 7, 8, 12, 19])))) else (if k≤36327171575938 then (if k≤36327171572866 then (if k≤36327171572368 then ([0, 4, 5, 6, 7, 8, 12, 17]) else ([0, 4, 5, 6, 7, 8, 11, 18])) else (if k≤36327171572880 then ([0, 4, 5, 6, 7, 8, 11, 15]) else ([0, 4, 5, 6, 7, 8, 9, 14]))) else (if k≤36327173276808 then (if k≤36327171575940 then ([0, 4, 5, 6, 7, 8, 9, 13]) else ([0, 7, 9, 11, 13, 14, 19, 27])) else (if k≤36327173276816 then ([0, 7, 9, 11, 13, 14, 19, 25]) else ([0, 7, 9, 11, 13, 14, 19, 24]))))) else (if k≤36327173407376 then (if k≤36327173279876 then (if k≤36327173277840 then (if k≤36327173277828 then ([0, 4, 5, 6, 7, 8, 10, 15]) else ([0, 4, 5, 6, 7, 8, 10, 13])) else (if k≤36327173277856 then ([0, 4, 5, 6, 7, 8, 10, 12]) else ([0, 9, 11, 13, 15, 18, 21, 31]))) else (if k≤36327173279904 then (if k≤36327173279880 then ([0, 9, 11, 13, 15, 18, 21, 29]) else ([0, 9, 11, 13, 15, 18, 21, 24])) else (if k≤36327173407368 then ([0, 5, 7, 9, 11, 10, 15, 21]) else ([0, 5, 7, 9, 11, 10, 15, 19])))) else (if k≤36327173408928 then (if k≤36327173408898 then (if k≤36327173407392 then ([0, 5, 7, 9, 11, 10, 15, 20]) else ([0, 7, 9, 11, 13, 14, 17, 27])) else (if k≤36327173408912 then ([0, 7, 9, 11, 13, 14, 17, 21]) else ([0, 7, 9, 11, 13, 14, 17, 20]))) else (if k≤36327173410952 then (if k≤36327173410946 then ([0, 4, 5, 6, 7, 8, 9, 14]) else ([0, 4, 5, 6, 7, 8, 9, 12])) else (if k≤36327173410976 then ([0, 4, 5, 6, 7, 8, 9, 10]) else ([0, 2, 3, 4, 5, 4, 6, 9])))))

private def rowHeights14Chunk126 (k : ℕ) : List ℤ :=
  if k≤36327441712272 then (if k≤36327173673120 then (if k≤36327173670032 then (if k≤36327173669536 then (if k≤36327173669520 then ([0, 2, 3, 4, 5, 4, 6, 7]) else ([0, 2, 3, 4, 5, 4, 6, 8])) else (if k≤36327173670018 then ([0, 5, 7, 9, 11, 10, 13, 21]) else ([0, 5, 7, 9, 11, 10, 13, 15]))) else (if k≤36327173673090 then (if k≤36327173670048 then ([0, 5, 7, 9, 11, 10, 13, 16]) else ([0, 7, 9, 11, 13, 14, 15, 23])) else (if k≤36327173673092 then ([0, 7, 9, 11, 13, 14, 15, 21]) else ([0, 7, 9, 11, 13, 14, 15, 16])))) else (if k≤36327408291976 then (if k≤36327408289936 then (if k≤36327408288912 then ([0, 4, 5, 6, 8, 8, 11, 14]) else ([0, 8, 10, 12, 15, 16, 20, 25])) else (if k≤36327408291972 then ([0, 4, 5, 6, 7, 8, 9, 13]) else ([0, 4, 5, 6, 7, 8, 9, 12]))) else (if k≤36327408551056 then (if k≤36327408291984 then ([0, 4, 5, 6, 7, 8, 9, 11]) else ([0, 8, 10, 12, 17, 16, 22, 27])) else (if k≤36327408554116 then ([0, 12, 15, 18, 22, 24, 26, 37]) else ([0, 6, 8, 10, 11, 12, 16, 21]))))) else (if k≤36327441846408 then (if k≤36327441715344 then (if k≤36327441715332 then (if k≤36327441713296 then ([0, 3, 4, 5, 5, 6, 7, 9]) else ([0, 3, 4, 5, 5, 6, 7, 10])) else (if k≤36327441715336 then ([0, 3, 4, 5, 5, 6, 7, 9]) else ([0, 3, 4, 5, 5, 6, 7, 9]))) else (if k≤36327441844368 then (if k≤36327441842832 then ([0, 6, 8, 10, 13, 12, 18, 23]) else ([0, 6, 8, 10, 11, 12, 14, 17])) else (if k≤36327441846402 then ([0, 9, 12, 15, 16, 18, 20, 31]) else ([0, 9, 12, 15, 16, 18, 20, 25])))) else (if k≤36327442108546 then (if k≤36327442104976 then (if k≤36327441846416 then ([0, 9, 12, 15, 16, 18, 20, 24]) else ([0, 3, 4, 5, 7, 6, 9, 11])) else (if k≤36327442105488 then ([0, 6, 8, 10, 13, 12, 16, 19]) else ([0, 9, 12, 15, 17, 18, 19, 29]))) else (if k≤36327442108560 then (if k≤36327442108548 then ([0, 9, 12, 15, 17, 18, 19, 26]) else ([0, 9, 12, 15, 17, 18, 19, 21])) else (if k≤36327943062672 then ([0, 10, 14, 18, 17, 20, 26, 35]) else ([0, 3, 4, 5, 5, 6, 7, 9])))))

private def rowHeights14Chunk127 (k : ℕ) : List ℤ :=
  if k≤36327976878736 then (if k≤36327976489092 then (if k≤36327943324816 then (if k≤36327943065736 then (if k≤36327943065732 then ([0, 3, 4, 5, 5, 6, 7, 10]) else ([0, 3, 4, 5, 5, 6, 7, 9])) else (if k≤36327943065744 then ([0, 3, 4, 5, 5, 6, 7, 9]) else ([0, 10, 14, 18, 19, 20, 26, 33]))) else (if k≤36327976486032 then (if k≤36327943327876 then ([0, 10, 13, 16, 18, 20, 22, 31]) else ([0, 2, 3, 4, 3, 4, 5, 7])) else (if k≤36327976487056 then ([0, 10, 14, 18, 15, 20, 22, 29]) else ([0, 2, 3, 4, 3, 4, 5, 7])))) else (if k≤36327976618128 then (if k≤36327976489104 then (if k≤36327976489096 then ([0, 2, 3, 4, 3, 4, 5, 6]) else ([0, 2, 3, 4, 3, 4, 5, 7])) else (if k≤36327976616592 then ([0, 6, 10, 14, 11, 12, 18, 25]) else ([0, 10, 14, 18, 17, 20, 22, 27]))) else (if k≤36327976620168 then (if k≤36327976620162 then ([0, 7, 10, 13, 12, 14, 16, 25]) else ([0, 7, 10, 13, 12, 14, 16, 19])) else (if k≤36327976620176 then ([0, 7, 10, 13, 12, 14, 16, 20]) else ([0, 6, 10, 14, 13, 12, 18, 23]))))) else (if k≤36361497756804 then (if k≤36327976882320 then (if k≤36327976882306 then (if k≤36327976879248 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 8, 11, 14, 15, 16, 17, 26])) else (if k≤36327976882308 then ([0, 8, 11, 14, 15, 16, 17, 23]) else ([0, 8, 11, 14, 15, 16, 17, 19]))) else (if k≤36361497495684 then (if k≤36361497494664 then ([0, 3, 4, 4, 5, 6, 8, 12]) else ([0, 3, 4, 4, 5, 6, 8, 12])) else (if k≤36361497495688 then ([0, 3, 4, 4, 5, 6, 8, 12]) else ([0, 3, 4, 4, 5, 6, 8, 12])))) else (if k≤36361499592836 then (if k≤36361497757828 then (if k≤36361497756808 then ([0, 3, 4, 4, 5, 6, 8, 12]) else ([0, 3, 4, 4, 5, 6, 8, 12])) else (if k≤36361499591816 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7]))) else (if k≤36361499592864 then (if k≤36361499592840 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 6])) else (if k≤36361499853956 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])))))

private def rowHeights14Chunk128 (k : ℕ) : List ℤ :=
  if k≤36361533016196 then (if k≤36361531050120 then (if k≤36361530919044 then (if k≤36361499854980 then (if k≤36361499853984 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤36361530918024 then ([0, 8, 10, 11, 12, 16, 22, 33]) else ([0, 8, 10, 11, 12, 16, 21, 32]))) else (if k≤36361531048584 then (if k≤36361530919048 then ([0, 8, 10, 11, 12, 16, 21, 31]) else ([0, 6, 8, 9, 10, 12, 18, 27])) else (if k≤36361531050114 then ([0, 6, 8, 9, 10, 12, 15, 24]) else ([0, 6, 8, 9, 10, 12, 15, 21])))) else (if k≤36361531311240 then (if k≤36361531310728 then (if k≤36361531310724 then ([0, 5, 7, 8, 9, 10, 15, 23]) else ([0, 5, 7, 8, 9, 10, 15, 22])) else (if k≤36361531311234 then ([0, 5, 7, 8, 9, 10, 13, 21]) else ([0, 5, 7, 8, 9, 10, 13, 18]))) else (if k≤36361531312260 then (if k≤36361531312258 then ([0, 5, 7, 8, 9, 10, 12, 19]) else ([0, 5, 7, 8, 9, 10, 12, 17])) else (if k≤36361533015176 then ([0, 5, 7, 8, 9, 10, 13, 18]) else ([0, 11, 15, 17, 19, 22, 27, 39]))))) else (if k≤36361533407880 then (if k≤36361533147266 then (if k≤36361533016224 then (if k≤36361533016200 then ([0, 11, 15, 17, 19, 22, 27, 37]) else ([0, 11, 15, 17, 19, 22, 27, 32])) else (if k≤36361533145736 then ([0, 3, 5, 6, 7, 6, 9, 12]) else ([0, 9, 13, 15, 17, 18, 21, 33]))) else (if k≤36361533147296 then (if k≤36361533147272 then ([0, 9, 13, 15, 17, 18, 21, 27]) else ([0, 9, 13, 15, 17, 18, 21, 24])) else (if k≤36361533407876 then ([0, 5, 9, 11, 13, 10, 15, 21]) else ([0, 5, 9, 11, 13, 10, 15, 19])))) else (if k≤36361533408416 then (if k≤36361533408386 then (if k≤36361533407904 then ([0, 5, 9, 11, 13, 10, 15, 20]) else ([0, 7, 11, 13, 15, 14, 17, 27])) else (if k≤36361533408392 then ([0, 7, 11, 13, 15, 14, 17, 21]) else ([0, 7, 11, 13, 15, 14, 17, 20]))) else (if k≤36361533409412 then (if k≤36361533409410 then ([0, 4, 6, 7, 8, 8, 9, 14]) else ([0, 4, 6, 7, 8, 8, 9, 12])) else (if k≤36361533409440 then ([0, 4, 6, 7, 8, 8, 9, 10]) else ([0, 2, 3, 3, 4, 4, 5, 7])))))

private def rowHeights14Chunk129 (k : ℕ) : List ℤ :=
  if k≤36361801582722 then (if k≤36361768290436 then (if k≤36361768030344 then (if k≤36361768028296 then (if k≤36361768028292 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤36361768028304 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 10, 14, 15, 18, 20, 22, 29]))) else (if k≤36361768289416 then (if k≤36361768289412 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤36361768289424 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 2, 3, 3, 4, 4, 5, 7])))) else (if k≤36361801451656 then (if k≤36361801450632 then (if k≤36361768292484 then ([0, 12, 17, 18, 22, 24, 26, 35]) else ([0, 10, 14, 17, 18, 20, 26, 35])) else (if k≤36361801451652 then ([0, 3, 4, 5, 5, 6, 7, 10]) else ([0, 3, 4, 5, 5, 6, 7, 9]))) else (if k≤36361801453704 then (if k≤36361801451664 then ([0, 3, 4, 5, 5, 6, 7, 9]) else ([0, 3, 4, 5, 5, 6, 7, 9])) else (if k≤36361801581192 then ([0, 6, 10, 11, 14, 12, 18, 25]) else ([0, 7, 10, 12, 13, 14, 16, 25]))))) else (if k≤36361801843848 then (if k≤36361801843332 then (if k≤36361801582736 then (if k≤36361801582728 then ([0, 7, 10, 12, 13, 14, 16, 20]) else ([0, 7, 10, 12, 13, 14, 16, 19])) else (if k≤36361801584776 then ([0, 10, 14, 17, 18, 20, 22, 27]) else ([0, 7, 12, 13, 17, 14, 21, 30]))) else (if k≤36361801843344 then (if k≤36361801843336 then ([0, 7, 12, 13, 17, 14, 21, 29]) else ([0, 7, 12, 13, 17, 14, 21, 25])) else (if k≤36361801843842 then ([0, 9, 14, 16, 19, 18, 22, 35]) else ([0, 9, 14, 16, 19, 18, 22, 28])))) else (if k≤36361801844880 then (if k≤36361801844866 then (if k≤36361801843856 then ([0, 9, 14, 16, 19, 18, 22, 25]) else ([0, 4, 6, 7, 8, 8, 9, 14])) else (if k≤36361801844868 then ([0, 4, 6, 7, 8, 8, 9, 12]) else ([0, 4, 6, 7, 8, 8, 9, 10]))) else (if k≤36361801846916 then (if k≤36361801846914 then ([0, 11, 16, 19, 21, 22, 23, 35]) else ([0, 11, 16, 19, 21, 22, 23, 30])) else (if k≤36361801846920 then ([0, 11, 16, 19, 21, 22, 23, 27]) else ([0, 6, 8, 11, 10, 12, 16, 21])))))

private def rowHeights14Chunk130 (k : ℕ) : List ℤ :=
  if k≤36362336356482 then (if k≤36362303064196 then (if k≤36362302804104 then (if k≤36362302802056 then (if k≤36362302802052 then ([0, 3, 4, 5, 5, 6, 7, 10]) else ([0, 3, 4, 5, 5, 6, 7, 9])) else (if k≤36362302802064 then ([0, 3, 4, 5, 5, 6, 7, 9]) else ([0, 3, 4, 5, 5, 6, 7, 9]))) else (if k≤36362303063176 then (if k≤36362303063172 then ([0, 9, 13, 16, 17, 18, 23, 33]) else ([0, 9, 13, 16, 17, 18, 23, 30])) else (if k≤36362303063184 then ([0, 9, 13, 16, 17, 18, 23, 29]) else ([0, 12, 17, 20, 22, 24, 28, 39])))) else (if k≤36362336225416 then (if k≤36362336224392 then (if k≤36362303066244 then ([0, 5, 7, 8, 9, 10, 11, 15]) else ([0, 4, 5, 8, 6, 8, 11, 14])) else (if k≤36362336225412 then ([0, 4, 5, 7, 6, 8, 9, 13]) else ([0, 4, 5, 7, 6, 8, 9, 11]))) else (if k≤36362336227464 then (if k≤36362336225424 then ([0, 4, 5, 7, 6, 8, 9, 12]) else ([0, 8, 10, 15, 12, 16, 20, 25])) else (if k≤36362336354952 then ([0, 6, 8, 13, 10, 12, 18, 23]) else ([0, 9, 12, 16, 15, 18, 20, 31]))))) else (if k≤36362336617608 then (if k≤36362336617092 then (if k≤36362336356496 then (if k≤36362336356488 then ([0, 9, 12, 16, 15, 18, 20, 24]) else ([0, 9, 12, 16, 15, 18, 20, 25])) else (if k≤36362336358536 then ([0, 6, 8, 11, 10, 12, 14, 17]) else ([0, 7, 11, 16, 15, 14, 21, 31]))) else (if k≤36362336617104 then (if k≤36362336617096 then ([0, 7, 11, 16, 15, 14, 21, 26]) else ([0, 7, 11, 16, 15, 14, 21, 27])) else (if k≤36362336617602 then ([0, 2, 3, 4, 4, 4, 5, 8]) else ([0, 2, 3, 4, 4, 4, 5, 6])))) else (if k≤36362336618640 then (if k≤36362336618626 then (if k≤36362336617616 then ([0, 2, 3, 4, 4, 4, 5, 6]) else ([0, 11, 16, 20, 21, 22, 24, 37])) else (if k≤36362336618628 then ([0, 11, 16, 20, 21, 22, 24, 32]) else ([0, 11, 16, 20, 21, 22, 24, 27]))) else (if k≤36362336620676 then (if k≤36362336620674 then ([0, 9, 13, 16, 17, 18, 19, 29]) else ([0, 9, 13, 16, 17, 18, 19, 25])) else (if k≤36362336620680 then ([0, 9, 13, 16, 17, 18, 19, 22]) else ([0, 2, 3, 3, 4, 4, 5, 7])))))

private def rowHeights14Chunk131 (k : ℕ) : List ℤ :=
  if k≤36430252624002 then (if k≤36430219331716 then (if k≤36430219071624 then (if k≤36430219069576 then (if k≤36430219069572 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤36430219069584 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 12, 18, 17, 22, 24, 26, 35]))) else (if k≤36430219330696 then (if k≤36430219330692 then ([0, 2, 3, 3, 4, 4, 5, 7]) else ([0, 2, 3, 3, 4, 4, 5, 7])) else (if k≤36430219330704 then ([0, 2, 3, 3, 4, 4, 5, 6]) else ([0, 2, 3, 3, 4, 4, 5, 7])))) else (if k≤36430252492936 then (if k≤36430252491912 then (if k≤36430219333764 then ([0, 10, 15, 14, 18, 20, 22, 29]) else ([0, 8, 12, 13, 14, 16, 20, 27])) else (if k≤36430252492932 then ([0, 10, 15, 16, 17, 20, 24, 33]) else ([0, 10, 15, 16, 17, 20, 24, 32]))) else (if k≤36430252494984 then (if k≤36430252492944 then ([0, 10, 15, 16, 17, 20, 24, 31]) else ([0, 12, 18, 19, 20, 24, 28, 37])) else (if k≤36430252622472 then ([0, 8, 12, 15, 18, 16, 24, 33]) else ([0, 10, 15, 17, 19, 20, 23, 36]))))) else (if k≤36430252885128 then (if k≤36430252884612 then (if k≤36430252624016 then (if k≤36430252624008 then ([0, 10, 15, 17, 19, 20, 23, 29]) else ([0, 10, 15, 17, 19, 20, 23, 27])) else (if k≤36430252626056 then ([0, 6, 9, 10, 11, 12, 13, 16]) else ([0, 2, 3, 4, 5, 4, 6, 9]))) else (if k≤36430252884624 then (if k≤36430252884616 then ([0, 2, 3, 4, 5, 4, 6, 8]) else ([0, 2, 3, 4, 5, 4, 6, 7])) else (if k≤36430252885122 then ([0, 6, 9, 11, 13, 12, 15, 24]) else ([0, 6, 9, 11, 13, 12, 15, 19])))) else (if k≤36430252886160 then (if k≤36430252886146 then (if k≤36430252885136 then ([0, 6, 9, 11, 13, 12, 15, 17]) else ([0, 4, 6, 7, 8, 8, 9, 14])) else (if k≤36430252886148 then ([0, 4, 6, 7, 8, 8, 9, 12]) else ([0, 4, 6, 7, 8, 8, 9, 10]))) else (if k≤36430252888196 then (if k≤36430252888194 then ([0, 10, 15, 17, 19, 20, 21, 32]) else ([0, 10, 15, 17, 19, 20, 21, 27])) else (if k≤36430252888200 then ([0, 10, 15, 17, 19, 20, 21, 25]) else ([0, 12, 20, 17, 22, 24, 28, 39])))))

private def rowHeights14Chunk132 (k : ℕ) : List ℤ :=
  if k≤36567689480322 then (if k≤36567656188036 then (if k≤36567655927944 then (if k≤36567655925896 then (if k≤36567655925892 then ([0, 9, 16, 13, 17, 18, 23, 30]) else ([0, 9, 16, 13, 17, 18, 23, 33])) else (if k≤36567655925904 then ([0, 9, 16, 13, 17, 18, 23, 29]) else ([0, 5, 8, 7, 9, 10, 11, 15]))) else (if k≤36567656187016 then (if k≤36567656187012 then ([0, 3, 5, 4, 5, 6, 7, 9]) else ([0, 3, 5, 4, 5, 6, 7, 10])) else (if k≤36567656187024 then ([0, 3, 5, 4, 5, 6, 7, 9]) else ([0, 6, 11, 8, 10, 12, 16, 21])))) else (if k≤36567689349256 then (if k≤36567689348232 then (if k≤36567656190084 then ([0, 3, 5, 4, 5, 6, 7, 9]) else ([0, 12, 20, 19, 18, 24, 28, 37])) else (if k≤36567689349252 then ([0, 10, 17, 16, 15, 20, 24, 31]) else ([0, 10, 17, 16, 15, 20, 24, 32]))) else (if k≤36567689351304 then (if k≤36567689349264 then ([0, 10, 17, 16, 15, 20, 24, 33]) else ([0, 8, 14, 13, 12, 16, 20, 27])) else (if k≤36567689478792 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 11, 18, 19, 20, 22, 25, 39]))))) else (if k≤36567689741448 then (if k≤36567689740932 then (if k≤36567689480336 then (if k≤36567689480328 then ([0, 11, 18, 19, 20, 22, 25, 31]) else ([0, 11, 18, 19, 20, 22, 25, 30])) else (if k≤36567689482376 then ([0, 10, 16, 17, 18, 20, 22, 27]) else ([0, 1, 2, 2, 2, 2, 3, 4]))) else (if k≤36567689740944 then (if k≤36567689740936 then ([0, 1, 2, 2, 2, 2, 3, 4]) else ([0, 1, 2, 2, 2, 2, 3, 4])) else (if k≤36567689741442 then ([0, 9, 15, 16, 17, 18, 21, 33]) else ([0, 9, 15, 16, 17, 18, 21, 26])))) else (if k≤36567689742480 then (if k≤36567689742466 then (if k≤36567689741456 then ([0, 9, 15, 16, 17, 18, 21, 25]) else ([0, 8, 13, 14, 15, 16, 18, 28])) else (if k≤36567689742468 then ([0, 8, 13, 14, 15, 16, 18, 23]) else ([0, 8, 13, 14, 15, 16, 18, 21]))) else (if k≤36567689744516 then (if k≤36567689744514 then ([0, 7, 11, 12, 13, 14, 15, 23]) else ([0, 7, 11, 12, 13, 14, 15, 19])) else (if k≤36567689744520 then ([0, 7, 11, 12, 13, 14, 15, 18]) else ([0, 13, 14, 15, 17, 20, 26, 37])))))

private def rowHeights14Chunk133 (k : ℕ) : List ℤ :=
  if k≤71511543269508 then (if k≤71511509848224 then (if k≤71511509846160 then (if k≤71511509845152 then (if k≤71511509845136 then ([0, 13, 14, 15, 17, 20, 26, 35]) else ([0, 13, 14, 15, 17, 20, 26, 32])) else (if k≤71511509846148 then ([0, 12, 13, 14, 16, 19, 24, 35]) else ([0, 12, 13, 14, 16, 19, 24, 32]))) else (if k≤71511509848196 then (if k≤71511509846176 then ([0, 12, 13, 14, 16, 19, 24, 29]) else ([0, 10, 11, 12, 14, 17, 20, 29])) else (if k≤71511509848200 then ([0, 10, 11, 12, 14, 17, 20, 28]) else ([0, 10, 11, 12, 14, 17, 20, 23])))) else (if k≤71511510110340 then (if k≤71511510107280 then (if k≤71511510107268 then ([0, 11, 12, 13, 15, 17, 22, 32]) else ([0, 11, 12, 13, 15, 17, 22, 29])) else (if k≤71511510107296 then ([0, 11, 12, 13, 15, 17, 22, 27]) else ([0, 8, 9, 10, 12, 14, 16, 23]))) else (if k≤71511543268496 then (if k≤71511543268488 then ([0, 11, 12, 13, 14, 17, 22, 31]) else ([0, 11, 12, 13, 14, 17, 22, 30])) else (if k≤71511543268512 then ([0, 11, 12, 13, 14, 17, 22, 27]) else ([0, 10, 11, 12, 13, 16, 20, 29]))))) else (if k≤71511543399072 then (if k≤71511543271560 then (if k≤71511543269536 then (if k≤71511543269520 then ([0, 10, 11, 12, 13, 16, 20, 27]) else ([0, 10, 11, 12, 13, 16, 20, 24])) else (if k≤71511543271556 then ([0, 9, 10, 11, 12, 15, 18, 26]) else ([0, 9, 10, 11, 12, 15, 18, 25]))) else (if k≤71511543399048 then (if k≤71511543271584 then ([0, 9, 10, 11, 12, 15, 18, 21]) else ([0, 10, 11, 12, 13, 15, 20, 28])) else (if k≤71511543399056 then ([0, 10, 11, 12, 13, 15, 20, 27]) else ([0, 10, 11, 12, 13, 15, 20, 25])))) else (if k≤71511543402626 then (if k≤71511543400592 then (if k≤71511543400578 then ([0, 8, 9, 10, 11, 13, 16, 24]) else ([0, 8, 9, 10, 11, 13, 16, 21])) else (if k≤71511543400608 then ([0, 8, 9, 10, 11, 13, 16, 19]) else ([0, 7, 8, 9, 10, 12, 14, 21]))) else (if k≤71511543402656 then (if k≤71511543402632 then ([0, 7, 8, 9, 10, 12, 14, 19]) else ([0, 7, 8, 9, 10, 12, 14, 16])) else (if k≤71511543661188 then ([0, 8, 9, 10, 11, 12, 16, 23]) else ([0, 8, 9, 10, 11, 12, 16, 21])))))

private def rowHeights14Chunk134 (k : ℕ) : List ℤ :=
  if k≤71511811704976 then (if k≤71511778280592 then (if k≤71511543661728 then (if k≤71511543661698 then (if k≤71511543661216 then ([0, 8, 9, 10, 11, 12, 16, 20]) else ([0, 7, 8, 9, 10, 11, 14, 21])) else (if k≤71511543661712 then ([0, 7, 8, 9, 10, 11, 14, 18]) else ([0, 7, 8, 9, 10, 11, 14, 17]))) else (if k≤71511543664772 then (if k≤71511543664770 then ([0, 5, 6, 7, 8, 9, 10, 15]) else ([0, 5, 6, 7, 8, 9, 10, 14])) else (if k≤71511543664800 then ([0, 5, 6, 7, 8, 9, 10, 11]) else ([0, 14, 16, 18, 19, 22, 28, 37])))) else (if k≤71511778283664 then (if k≤71511778283652 then (if k≤71511778281616 then ([0, 12, 14, 16, 17, 20, 24, 31]) else ([0, 11, 13, 15, 16, 19, 22, 31])) else (if k≤71511778283656 then ([0, 11, 13, 15, 16, 19, 22, 29]) else ([0, 11, 13, 15, 16, 19, 22, 28]))) else (if k≤71511778545796 then (if k≤71511778542736 then ([0, 7, 8, 9, 10, 11, 14, 18]) else ([0, 5, 6, 7, 8, 9, 10, 14])) else (if k≤71511811703952 then ([0, 10, 12, 14, 13, 16, 20, 27]) else ([0, 8, 10, 12, 11, 14, 16, 21]))))) else (if k≤71511811838096 then (if k≤71511811834512 then (if k≤71511811707016 then (if k≤71511811707012 then ([0, 9, 11, 13, 12, 15, 18, 25]) else ([0, 9, 11, 13, 12, 15, 18, 23])) else (if k≤71511811707024 then ([0, 9, 11, 13, 12, 15, 18, 24]) else ([0, 6, 7, 8, 8, 9, 12, 16]))) else (if k≤71511811838082 then (if k≤71511811836048 then ([0, 4, 5, 6, 6, 7, 8, 10]) else ([0, 4, 5, 6, 6, 7, 8, 12])) else (if k≤71511811838088 then ([0, 4, 5, 6, 6, 7, 8, 10]) else ([0, 4, 5, 6, 6, 7, 8, 10])))) else (if k≤71511812100228 then (if k≤71511812097168 then (if k≤71511812096656 then ([0, 12, 14, 16, 17, 18, 24, 31]) else ([0, 10, 12, 14, 15, 16, 20, 25])) else (if k≤71511812100226 then ([0, 7, 9, 11, 12, 13, 14, 21]) else ([0, 7, 9, 11, 12, 13, 14, 19]))) else (if k≤71545869583496 then (if k≤71511812100240 then ([0, 7, 9, 11, 12, 13, 14, 16]) else ([0, 5, 6, 6, 7, 8, 10, 14])) else (if k≤71545869584516 then ([0, 5, 6, 6, 7, 8, 10, 14]) else ([0, 5, 6, 6, 7, 8, 10, 14])))))

private def rowHeights14Chunk135 (k : ℕ) : List ℤ :=
  if k≤71545903399584 then (if k≤71545903007880 then (if k≤71545869845664 then (if k≤71545869845636 then (if k≤71545869584544 then ([0, 5, 6, 6, 7, 8, 10, 12]) else ([0, 5, 6, 6, 7, 8, 10, 14])) else (if k≤71545869845640 then ([0, 5, 6, 6, 7, 8, 10, 14]) else ([0, 5, 6, 6, 7, 8, 10, 12]))) else (if k≤71545903006856 then (if k≤71545869846660 then ([0, 5, 6, 6, 7, 8, 10, 14]) else ([0, 14, 16, 17, 18, 22, 28, 39])) else (if k≤71545903007876 then ([0, 13, 15, 16, 17, 21, 26, 37]) else ([0, 13, 15, 16, 17, 21, 26, 36])))) else (if k≤71545903138952 then (if k≤71545903137416 then (if k≤71545903007904 then ([0, 13, 15, 16, 17, 21, 26, 31]) else ([0, 12, 14, 15, 16, 18, 24, 33])) else (if k≤71545903138946 then ([0, 9, 11, 12, 13, 15, 18, 27]) else ([0, 9, 11, 12, 13, 15, 18, 24]))) else (if k≤71545903399556 then (if k≤71545903138976 then ([0, 9, 11, 12, 13, 15, 18, 21]) else ([0, 10, 12, 13, 14, 15, 20, 28])) else (if k≤71545903399560 then ([0, 10, 12, 13, 14, 15, 20, 27]) else ([0, 10, 12, 13, 14, 15, 20, 25]))))) else (if k≤71546138019972 then (if k≤71545903401090 then (if k≤71545903400072 then (if k≤71545903400066 then ([0, 8, 10, 11, 12, 13, 16, 24]) else ([0, 8, 10, 11, 12, 13, 16, 21])) else (if k≤71545903400096 then ([0, 8, 10, 11, 12, 13, 16, 19]) else ([0, 7, 9, 10, 11, 12, 14, 21]))) else (if k≤71545903401120 then (if k≤71545903401092 then ([0, 7, 9, 10, 11, 12, 14, 19]) else ([0, 7, 9, 10, 11, 12, 14, 16])) else (if k≤71546138018952 then ([0, 10, 12, 13, 14, 16, 20, 27]) else ([0, 9, 11, 12, 13, 15, 18, 25])))) else (if k≤71546138281092 then (if k≤71546138019984 then (if k≤71546138019976 then ([0, 9, 11, 12, 13, 15, 18, 24]) else ([0, 9, 11, 12, 13, 15, 18, 23])) else (if k≤71546138022024 then ([0, 8, 10, 11, 12, 14, 16, 21]) else ([0, 13, 16, 17, 19, 21, 26, 36]))) else (if k≤71546138281104 then (if k≤71546138281096 then ([0, 13, 16, 17, 19, 21, 26, 35]) else ([0, 13, 16, 17, 19, 21, 26, 33])) else (if k≤71546138282116 then ([0, 12, 15, 16, 18, 20, 24, 33]) else ([0, 10, 13, 14, 16, 18, 20, 27])))))

private def rowHeights14Chunk136 (k : ℕ) : List ℤ :=
  if k≤71546171835536 then (if k≤71546171574408 then (if k≤71546171443344 then (if k≤71546171443332 then (if k≤71546171442312 then ([0, 14, 16, 19, 18, 22, 28, 37]) else ([0, 11, 13, 16, 15, 19, 22, 31])) else (if k≤71546171443336 then ([0, 11, 13, 16, 15, 19, 22, 28]) else ([0, 11, 13, 16, 15, 19, 22, 29]))) else (if k≤71546171572872 then (if k≤71546171445384 then ([0, 12, 14, 17, 16, 20, 24, 31]) else ([0, 6, 7, 8, 8, 9, 12, 16])) else (if k≤71546171574402 then ([0, 4, 5, 6, 6, 7, 8, 12]) else ([0, 4, 5, 6, 6, 7, 8, 10])))) else (if k≤71546171835016 then (if k≤71546171576456 then (if k≤71546171574416 then ([0, 4, 5, 6, 6, 7, 8, 10]) else ([0, 4, 5, 6, 6, 7, 8, 10])) else (if k≤71546171835012 then ([0, 14, 17, 19, 20, 21, 28, 39]) else ([0, 14, 17, 19, 20, 21, 28, 37]))) else (if k≤71546171835522 then (if k≤71546171835024 then ([0, 14, 17, 19, 20, 21, 28, 36]) else ([0, 11, 14, 16, 17, 18, 22, 33])) else (if k≤71546171835528 then ([0, 11, 14, 16, 17, 18, 22, 28]) else ([0, 11, 14, 16, 17, 18, 22, 27]))))) else (if k≤71614589061252 then (if k≤71546171838594 then (if k≤71546171836548 then (if k≤71546171836546 then ([0, 9, 12, 14, 15, 16, 18, 27]) else ([0, 9, 12, 14, 15, 16, 18, 24])) else (if k≤71546171836560 then ([0, 9, 12, 14, 15, 16, 18, 21]) else ([0, 8, 11, 13, 14, 15, 16, 24]))) else (if k≤71546171838600 then (if k≤71546171838596 then ([0, 8, 11, 13, 14, 15, 16, 21]) else ([0, 8, 11, 13, 14, 15, 16, 19])) else (if k≤71614589060232 then ([0, 12, 16, 15, 18, 20, 24, 33]) else ([0, 13, 17, 16, 19, 21, 26, 35])))) else (if k≤71614589322372 then (if k≤71614589061264 then (if k≤71614589061256 then ([0, 13, 17, 16, 19, 21, 26, 36]) else ([0, 13, 17, 16, 19, 21, 26, 33])) else (if k≤71614589063304 then ([0, 10, 14, 13, 16, 18, 20, 27]) else ([0, 9, 12, 11, 13, 15, 18, 24]))) else (if k≤71614589322384 then (if k≤71614589322376 then ([0, 9, 12, 11, 13, 15, 18, 25]) else ([0, 9, 12, 11, 13, 15, 18, 23])) else (if k≤71614589323396 then ([0, 10, 13, 12, 14, 16, 20, 27]) else ([0, 8, 11, 10, 12, 14, 16, 21])))))

private def rowHeights14Chunk137 (k : ℕ) : List ℤ :=
  if k≤71614622876292 then (if k≤71614622486664 then (if k≤71614622484612 then (if k≤71614622483592 then ([0, 3, 4, 4, 4, 5, 6, 8]) else ([0, 3, 4, 4, 4, 5, 6, 8])) else (if k≤71614622484616 then ([0, 3, 4, 4, 4, 5, 6, 8]) else (if k≤71614622484624 then ([0, 3, 4, 4, 4, 5, 6, 8]) else ([0, 3, 4, 4, 4, 5, 6, 8])))) else (if k≤71614622615688 then (if k≤71614622614152 then ([0, 16, 20, 21, 22, 24, 32, 43]) else (if k≤71614622615682 then ([0, 11, 15, 16, 17, 19, 22, 33]) else ([0, 11, 15, 16, 17, 19, 22, 28]))) else (if k≤71614622615696 then ([0, 11, 15, 16, 17, 19, 22, 27]) else (if k≤71614622617736 then ([0, 10, 14, 15, 16, 18, 20, 25]) else ([0, 12, 15, 16, 17, 18, 24, 33]))))) else (if k≤71614622876816 then (if k≤71614622876304 then (if k≤71614622876296 then ([0, 12, 15, 16, 17, 18, 24, 32]) else ([0, 12, 15, 16, 17, 18, 24, 31])) else (if k≤71614622876802 then ([0, 9, 12, 13, 14, 15, 18, 27]) else (if k≤71614622876808 then ([0, 9, 12, 13, 14, 15, 18, 23]) else ([0, 9, 12, 13, 14, 15, 18, 22])))) else (if k≤71614622877840 then (if k≤71614622877826 then ([0, 8, 11, 12, 13, 14, 16, 24]) else (if k≤71614622877828 then ([0, 8, 11, 12, 13, 14, 16, 21]) else ([0, 8, 11, 12, 13, 14, 16, 19]))) else (if k≤71614622879874 then ([0, 7, 10, 11, 12, 13, 14, 21]) else (if k≤71614622879876 then ([0, 7, 10, 11, 12, 13, 14, 18]) else ([0, 7, 10, 11, 12, 13, 14, 17])))))

def rowHeights14 (k : ℕ) : List ℤ :=
  if k≤107945927754 then (if k≤39226452035 then (if k≤22063360072 then (if k≤21661753936 then (if k≤487199522 then (if k≤286331182 then (if k≤218830370 then (rowHeights14Chunk0 k) else (rowHeights14Chunk1 k)) else (if k≤354030126 then (rowHeights14Chunk2 k) else (rowHeights14Chunk3 k))) else (if k≤21643864136 then (if k≤21628068440 then (rowHeights14Chunk4 k) else (rowHeights14Chunk5 k)) else (if k≤21645830212 then (rowHeights14Chunk6 k) else (rowHeights14Chunk7 k)))) else (if k≤21896504392 then (if k≤21778997848 then (if k≤21762288208 then (rowHeights14Chunk8 k) else (rowHeights14Chunk9 k)) else (if k≤21780113484 then (rowHeights14Chunk10 k) else (rowHeights14Chunk11 k))) else (if k≤21913414736 then (if k≤21912496200 then (rowHeights14Chunk12 k) else (rowHeights14Chunk13 k)) else (if k≤22029806160 then (rowHeights14Chunk14 k) else (if k≤22046581066 then (rowHeights14Chunk15 k) else (rowHeights14Chunk16 k)))))) else (if k≤38942155348 then (if k≤38808199760 then (if k≤22314821700 then (if k≤22180799052 then (rowHeights14Chunk17 k) else (rowHeights14Chunk18 k)) else (if k≤22316066898 then (rowHeights14Chunk19 k) else (rowHeights14Chunk20 k))) else (if k≤38825763905 then (if k≤38823864386 then (rowHeights14Chunk21 k) else (rowHeights14Chunk22 k)) else (if k≤38840575044 then (rowHeights14Chunk23 k) else (rowHeights14Chunk24 k)))) else (if k≤38959195224 then (if k≤38958017601 then (if k≤38943204424 then (rowHeights14Chunk25 k) else (rowHeights14Chunk26 k)) else (if k≤38958935124 then (rowHeights14Chunk27 k) else (rowHeights14Chunk28 k))) else (if k≤39093412932 then (if k≤38974792776 then (rowHeights14Chunk29 k) else (rowHeights14Chunk30 k)) else (if k≤39209673300 then (rowHeights14Chunk31 k) else (if k≤39226254420 then (rowHeights14Chunk32 k) else (rowHeights14Chunk33 k))))))) else (if k≤73302026310 then (if k≤56389412930 then (if k≤56003535425 then (if k≤39360537684 then (if k≤39227499601 then (rowHeights14Chunk34 k) else (rowHeights14Chunk35 k)) else (if k≤39494888004 then (rowHeights14Chunk36 k) else (rowHeights14Chunk37 k))) else (if k≤56138016834 then (if k≤56120976450 then (rowHeights14Chunk38 k) else (rowHeights14Chunk39 k)) else (if k≤56138934354 then (rowHeights14Chunk40 k) else (rowHeights14Chunk41 k)))) else (if k≤73168855624 then (if k≤56674756674 then (if k≤56406321234 then (rowHeights14Chunk42 k) else (rowHeights14Chunk43 k)) else (if k≤73167676486 then (rowHeights14Chunk44 k) else (rowHeights14Chunk45 k))) else (if k≤73184520260 then (if k≤73183601224 then (rowHeights14Chunk46 k) else (rowHeights14Chunk47 k)) else (if k≤73184716876 then (rowHeights14Chunk48 k) else (if k≤73201230916 then (rowHeights14Chunk49 k) else (rowHeights14Chunk50 k)))))) else (if k≤90363208258 then (if k≤73570329164 then (if k≤73318804545 then (if k≤73318607428 then (rowHeights14Chunk51 k) else (rowHeights14Chunk52 k)) else (if k≤73453020744 then (rowHeights14Chunk53 k) else (rowHeights14Chunk54 k))) else (if k≤73587042374 then (if k≤73586060372 then (rowHeights14Chunk55 k) else (rowHeights14Chunk56 k)) else (if k≤73588156492 then (rowHeights14Chunk57 k) else (if k≤73721455690 then (rowHeights14Chunk58 k) else (rowHeights14Chunk59 k))))) else (if k≤90766060098 then (if k≤90365372488 then (if k≤90364322120 then (rowHeights14Chunk60 k) else (rowHeights14Chunk61 k)) else (if k≤90498673232 then (rowHeights14Chunk62 k) else (rowHeights14Chunk63 k))) else (if k≤107544323154 then (if k≤107527414850 then (rowHeights14Chunk64 k) else (rowHeights14Chunk65 k)) else (if k≤107677493828 then (rowHeights14Chunk66 k) else (if k≤107678671432 then (rowHeights14Chunk67 k) else (rowHeights14Chunk68 k)))))))) else (if k≤9939697422496 then (if k≤159485405266 then (if k≤142037100868 then (if k≤141903012161 then (if k≤141886104646 then (if k≤107946977350 then (rowHeights14Chunk69 k) else (rowHeights14Chunk70 k)) else (if k≤141887153236 then (rowHeights14Chunk71 k) else (rowHeights14Chunk72 k))) else (if k≤141905111114 then (if k≤141903145044 then (rowHeights14Chunk73 k) else (rowHeights14Chunk74 k)) else (if k≤142020454992 then (rowHeights14Chunk75 k) else (rowHeights14Chunk76 k)))) else (if k≤142305535049 then (if k≤142038281304 then (if k≤142038082634 then (rowHeights14Chunk77 k) else (rowHeights14Chunk78 k)) else (if k≤142172496460 then (rowHeights14Chunk79 k) else (rowHeights14Chunk80 k))) else (if k≤159082685506 then (if k≤142306715734 then (rowHeights14Chunk81 k) else (rowHeights14Chunk82 k)) else (if k≤159083799124 then (rowHeights14Chunk83 k) else (if k≤159217231944 then (rowHeights14Chunk84 k) else (rowHeights14Chunk85 k)))))) else (if k≤5541080617104 then (if k≤193576706628 then (if k≤176396968524 then (if k≤176262883394 then (rowHeights14Chunk86 k) else (rowHeights14Chunk87 k)) else (if k≤176398017618 then (rowHeights14Chunk88 k) else (rowHeights14Chunk89 k))) else (if k≤210756577860 then (if k≤210622490192 then (rowHeights14Chunk90 k) else (rowHeights14Chunk91 k)) else (if k≤227802227778 then (rowHeights14Chunk92 k) else (rowHeights14Chunk93 k)))) else (if k≤5576011042952 then (if k≤5575440614544 then (if k≤5541617750160 then (rowHeights14Chunk94 k) else (rowHeights14Chunk95 k)) else (if k≤5575476265616 then (rowHeights14Chunk96 k) else (rowHeights14Chunk97 k))) else (if k≤5644696965252 then (if k≤5643925213320 then (rowHeights14Chunk98 k) else (rowHeights14Chunk99 k)) else (if k≤5781364164768 then (rowHeights14Chunk100 k) else (if k≤9938894210208 then (rowHeights14Chunk101 k) else (rowHeights14Chunk102 k))))))) else (if k≤18838066578056 then (if k≤10179376861316 then (if k≤9974057291912 then (if k≤9973520420994 then (if k≤9973486863496 then (rowHeights14Chunk103 k) else (rowHeights14Chunk104 k)) else (if k≤9973522780290 then (rowHeights14Chunk105 k) else (rowHeights14Chunk106 k))) else (if k≤10041973557392 then (if k≤10041940267140 then (rowHeights14Chunk107 k) else (rowHeights14Chunk108 k)) else (if k≤10042242253968 then (rowHeights14Chunk109 k) else (rowHeights14Chunk110 k)))) else (if k≤18735255668896 then (if k≤18734954071200 then (if k≤10179410677892 then (rowHeights14Chunk111 k) else (rowHeights14Chunk112 k)) else (if k≤18735222245520 then (rowHeights14Chunk113 k) else (rowHeights14Chunk114 k))) else (if k≤18769579886728 then (if k≤18735757280400 then (rowHeights14Chunk115 k) else (rowHeights14Chunk116 k)) else (if k≤18769615798916 then (rowHeights14Chunk117 k) else (if k≤18770150574212 then (rowHeights14Chunk118 k) else (rowHeights14Chunk119 k)))))) else (if k≤36361768027272 then (if k≤18975772133506 then (if k≤18838869790856 then (if k≤18838335017096 then (rowHeights14Chunk120 k) else (rowHeights14Chunk121 k)) else (if k≤18975503697026 then (rowHeights14Chunk122 k) else (rowHeights14Chunk123 k))) else (if k≤36327173669508 then (if k≤36327171182724 then (rowHeights14Chunk124 k) else (rowHeights14Chunk125 k)) else (if k≤36327943063696 then (rowHeights14Chunk126 k) else (if k≤36361499853960 then (rowHeights14Chunk127 k) else (rowHeights14Chunk128 k))))) else (if k≤71511509845128 then (if k≤36430219068552 then (if k≤36362302801032 then (rowHeights14Chunk129 k) else (rowHeights14Chunk130 k)) else (if k≤36567655924872 then (rowHeights14Chunk131 k) else (rowHeights14Chunk132 k))) else (if k≤71545869584520 then (if k≤71511543661200 then (rowHeights14Chunk133 k) else (rowHeights14Chunk134 k)) else (if k≤71546138284164 then (rowHeights14Chunk135 k) else (if k≤71614589325444 then (rowHeights14Chunk136 k) else (rowHeights14Chunk137 k))))))))
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_14_2 : rowTest rowHeights14 14 2=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_14_3 : rowTest rowHeights14 14 3=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem check_14_4 : rowTest rowHeights14 14 4=true := by decide +kernel
end TriLower
end

section
namespace TriLower

def interiorCode (r : ℕ) (xs : List ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, if xs.contains (j+1) then (16:ℤ)^j else 0

def neededCode (r : ℕ) (inside : List (List ℕ)) : ℤ :=
  ∑ j ∈ Finset.range r, (16:ℤ)^j * (inside[j]?.getD []).length

def deltaCode (r i : ℕ) (xs : List ℕ) : ℤ := (16:ℤ)^i * xs.length - interiorCode r xs

def goodCode (r : ℕ) (code : ℤ) (num : ℕ) : Bool :=
  let mask := ∑ j ∈ Finset.range r,(16:ℕ)^j
  decide (0≤code) && ((code.toNat &&& mask)==code.toNat) && (code.toNat%15 == num%15)

def verifySourceCodes (r : ℕ) : Bool :=
  (((List.range r).map (·+1)).sublists).all fun s => goodCode r (interiorCode r s) s.length

private theorem sum_codes (r : ℕ) (rows : List (List ℕ)) :
    (rows.map (interiorCode r)).sum=∑ j ∈ Finset.range r,(16:ℤ)^j * rowInCount rows (j+1) := by
  induction rows with
  | nil => simp [rowInCount]
  | cons a rows ih =>
    rw [List.map_cons,List.sum_cons,ih,interiorCode,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : a.contains (j+1)=true
    · rw [if_pos h,show rowInCount (a::rows) (j+1)=rowInCount rows (j+1)+1 from List.countP_cons_of_pos h]
      push_cast; ring
    · rw [if_neg h,show rowInCount (a::rows) (j+1)=rowInCount rows (j+1) from List.countP_cons_of_neg h,zero_add]

private theorem total_delta {n r : ℕ} {inside : List (List ℕ)} (A : AdmittedRows n r inside) :
    neededCode r inside-(inside.map (interiorCode r)).sum=interiorCode r (inferredSource r inside) := by
  rw [sub_eq_iff_eq_add,←List.sum_cons,←List.map_cons,sum_codes]
  unfold neededCode
  apply Finset.sum_congr rfl
  intro i hi
  rw [A.degree i (Finset.mem_range.mp hi)]

private theorem delta_good {n r : ℕ} {inside : List (List ℕ)} (A : AdmittedRows n r inside)
    (ok : verifySourceCodes r=true) : goodCode r (neededCode r inside-(inside.map (interiorCode r)).sum) (inferredSource r inside).length=true := by
  rw [total_delta A]
  exact List.all_eq_true.mp ok _ (List.mem_sublists.mpr List.filter_sublist)

structure CodedInner where
  dest : List ℕ
  count : ℕ
  delta : ℤ
  deriving DecidableEq, Repr

def codedOptions (r : ℕ) : List (List CodedInner) := (List.range r).map fun i =>
  (axisInnerChoices r (i+1)).map fun row => ⟨row,row.length,deltaCode r i row⟩

def codedRows (test : List (List ℕ)→Bool) (r : ℕ) (chosen : List (List ℕ)) (delta : ℤ) (budget : ℕ) :
    List (List CodedInner)→Bool
  | [] => if goodCode r delta (budget+2) then test chosen else true
  | choices::rest => choices.all fun c =>
    if c.count+2*rest.length≤budget then codedRows test r (chosen++[c.dest]) (delta+c.delta) (budget-c.count) rest else true

def codedRowTest (lookup : ℕ→List ℤ) (n r : ℕ) : Bool :=
  codedRows (checkLeaf lookup n r) r [] 0 (n-2) (codedOptions r)

private theorem coded_size (cs : List CodedInner) (minimum : ∀ c∈cs,2≤c.count) :
    2*cs.length≤(cs.map CodedInner.count).sum := by
  induction cs with
  | nil => simp
  | cons b bs inner =>
    have b2 := minimum b (by simp)
    have bs2 := inner (fun c hc => minimum c (List.mem_cons_of_mem _ hc))
    simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

private theorem codedRows_sound (test : List (List ℕ)→Bool) {r : ℕ} (chosen : List (List ℕ))
    (delta : ℤ) (budget : ℕ) (opts : List (List CodedInner)) (cs : List CodedInner)
    (ok : codedRows test r chosen delta budget opts=true)
    (each : List.Forall₂ (fun c row => c∈row) cs opts)
    (low : ∀ c∈cs,2≤c.count) (room : (cs.map CodedInner.count).sum≤budget)
    (pass : goodCode r (delta+(cs.map CodedInner.delta).sum) (budget-(cs.map CodedInner.count).sum+2)=true) : test (chosen++cs.map CodedInner.dest)=true := by
  induction each generalizing chosen budget delta with
  | nil => simpa [codedRows,by simpa using pass] using ok
  | @cons a choices cs opts ha next ih =>
    have len := next.length_eq
    have minimum : ∀ c∈cs,2≤c.count := fun c hc => low c (List.mem_cons_of_mem _ hc)
    have lower := coded_size cs minimum
    have k := List.all_eq_true.mp ok a ha
    simp only [List.map_cons,List.sum_cons] at room pass
    rw [if_pos (by omega : a.count+2*opts.length≤budget)] at k
    have got := ih (chosen++[a.dest]) (delta+a.delta) (budget-a.count) k minimum (by omega)
      (by simpa only [add_assoc,Nat.sub_sub] using pass)
    simpa [List.append_assoc] using got

theorem codedRowTest_sound {lookup : ℕ→List ℤ} {n r : ℕ} {inside : List (List ℕ)}
    (A : AdmittedRows n r inside) (mask : verifySourceCodes r=true) (ok : codedRowTest lookup n r=true) :
    axisCertOK n r (inferredSource r inside :: (inside++[[]])) (lookup (graphKey inside))=true := by
  let row (i : Fin r) := inside[i.val]?.getD []
  let c (i : Fin r) : CodedInner := ⟨row i,(row i).length,deltaCode r i.val (row i)⟩
  let cs := List.ofFn c
  have roweq : List.ofFn row=inside := by
    apply List.ext_getElem
    · simp [A.len]
    · intro i hi h
      simp [row,h]
  have dest : cs.map CodedInner.dest=inside := by
    simpa only [cs,List.map_ofFn,Function.comp_def,c] using roweq
  have cnt : cs.map CodedInner.count=inside.map List.length := by
    rw [←roweq]
    simp [cs,c,List.map_ofFn,Function.comp_def]
  have each : List.Forall₂ (fun a row=>a∈row) cs (codedOptions r) := by
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [cs,codedOptions],?_⟩
    intro i hi ho
    have ir : i<r := by simpa [cs] using hi
    simp only [List.get_eq_getElem,cs,List.getElem_ofFn,codedOptions,List.getElem_map,List.getElem_range,List.mem_map]
    exact ⟨row ⟨i,ir⟩,A.choices i ir,rfl⟩
  have minimum : ∀ a∈cs, 2≤a.count := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have h := (List.mem_filter.mp (A.choices i i.isLt)).2
    change 2≤(row i).length
    match eq : row i with
    | [] | [_] => change inside[i.val]?.getD []=_ at eq; simp [eq] at h <;> omega
    | _::_::_ => simp
  have delta : (cs.map CodedInner.delta).sum=neededCode r inside-(inside.map (interiorCode r)).sum := by
    change ((List.ofFn c).map CodedInner.delta).sum=_
    rw [←roweq,List.map_ofFn,List.sum_ofFn,List.map_ofFn,List.sum_ofFn]
    change (∑ i : Fin r, ((16:ℤ)^i.val*(row i).length-interiorCode r (row i)))=_
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [neededCode,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [List.getElem?_eq_getElem (by simp)]; simp only [Option.getD_some,List.getElem_ofFn]
  have leaf := codedRows_sound (checkLeaf lookup n r) [] 0 (n-2) _ cs ok each minimum
    (by rw [cnt]; have := A.sourceTwo; have := A.total; change rowEdgeCount inside≤n-2; omega)
    (by rw [zero_add,delta,cnt]; have hh := A.total; have hp := A.sourceTwo
        have eq : n-2-rowEdgeCount inside+2=(inferredSource r inside).length := by omega
        change goodCode r _ (n-2-rowEdgeCount inside+2)=true; rw [eq]; exact delta_good A mask)
  have degrees : (List.range r).all (fun j => rowInCount (inferredSource r inside::inside) (j+1) == (inside[j]?.getD []).length)=true := by
    apply List.all_eq_true.mpr
    intro j hj; simpa using A.degree j (List.mem_range.mp hj)
  simpa [dest,checkLeaf,A.total,not_lt_of_ge A.sourceTwo,degrees] using leaf

end TriLower
end

section
namespace TriLower

theorem codedRows_first (test : List (List ℕ) → Bool) (r : ℕ) (choices : List CodedInner)
    (rest : List (List CodedInner)) (budget : ℕ)
    (checked : ∀ c ∈ choices, c.count+2*rest.length≤budget →
      codedRows test r [c.dest] c.delta (budget-c.count) rest = true) :
    codedRows test r [] 0 budget (choices::rest) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  split
  · rename_i room
    simpa using checked c hc room
  · rfl
end TriLower
end

section
namespace TriLower
private def firstChoices5 : List CodedInner := [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 2, 3],3,-269⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 2, 4],3,-4109⟩, ⟨[0, 3, 4],3,-4349⟩, ⟨[0, 2, 3, 4],4,-4364⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 2, 5],3,-65549⟩, ⟨[0, 3, 5],3,-65789⟩, ⟨[0, 2, 3, 5],4,-65804⟩, ⟨[0, 4, 5],3,-69629⟩, ⟨[0, 2, 4, 5],4,-69644⟩, ⟨[0, 3, 4, 5],4,-69884⟩, ⟨[0, 2, 3, 4, 5],5,-69899⟩]
def restChoices5 : List (List CodedInner) := [
[⟨[0, 3],2,-224⟩, ⟨[1, 3],2,-225⟩, ⟨[0, 1, 3],3,-209⟩, ⟨[0, 4],2,-4064⟩, ⟨[1, 4],2,-4065⟩, ⟨[0, 1, 4],3,-4049⟩, ⟨[0, 3, 4],3,-4304⟩, ⟨[1, 3, 4],3,-4305⟩, ⟨[0, 1, 3, 4],4,-4289⟩, ⟨[0, 5],2,-65504⟩, ⟨[1, 5],2,-65505⟩, ⟨[0, 1, 5],3,-65489⟩, ⟨[0, 3, 5],3,-65744⟩, ⟨[1, 3, 5],3,-65745⟩, ⟨[0, 1, 3, 5],4,-65729⟩, ⟨[0, 4, 5],3,-69584⟩, ⟨[1, 4, 5],3,-69585⟩, ⟨[0, 1, 4, 5],4,-69569⟩, ⟨[0, 3, 4, 5],4,-69824⟩, ⟨[1, 3, 4, 5],4,-69825⟩, ⟨[0, 1, 3, 4, 5],5,-69809⟩],
[⟨[0, 4],2,-3584⟩, ⟨[1, 4],2,-3585⟩, ⟨[0, 1, 4],3,-3329⟩, ⟨[2, 4],2,-3600⟩, ⟨[0, 2, 4],3,-3344⟩, ⟨[1, 2, 4],3,-3345⟩, ⟨[0, 1, 2, 4],4,-3089⟩, ⟨[0, 5],2,-65024⟩, ⟨[1, 5],2,-65025⟩, ⟨[0, 1, 5],3,-64769⟩, ⟨[2, 5],2,-65040⟩, ⟨[0, 2, 5],3,-64784⟩, ⟨[1, 2, 5],3,-64785⟩, ⟨[0, 1, 2, 5],4,-64529⟩, ⟨[0, 4, 5],3,-68864⟩, ⟨[1, 4, 5],3,-68865⟩, ⟨[0, 1, 4, 5],4,-68609⟩, ⟨[2, 4, 5],3,-68880⟩, ⟨[0, 2, 4, 5],4,-68624⟩, ⟨[1, 2, 4, 5],4,-68625⟩, ⟨[0, 1, 2, 4, 5],5,-68369⟩],
[⟨[0, 5],2,-57344⟩, ⟨[1, 5],2,-57345⟩, ⟨[0, 1, 5],3,-53249⟩, ⟨[2, 5],2,-57360⟩, ⟨[0, 2, 5],3,-53264⟩, ⟨[1, 2, 5],3,-53265⟩, ⟨[0, 1, 2, 5],4,-49169⟩, ⟨[3, 5],2,-57600⟩, ⟨[0, 3, 5],3,-53504⟩, ⟨[1, 3, 5],3,-53505⟩, ⟨[0, 1, 3, 5],4,-49409⟩, ⟨[2, 3, 5],3,-53520⟩, ⟨[0, 2, 3, 5],4,-49424⟩, ⟨[1, 2, 3, 5],4,-49425⟩, ⟨[0, 1, 2, 3, 5],5,-45329⟩],
[⟨[0, 6],2,131072⟩, ⟨[1, 6],2,131071⟩, ⟨[0, 1, 6],3,196607⟩, ⟨[2, 6],2,131056⟩, ⟨[0, 2, 6],3,196592⟩, ⟨[1, 2, 6],3,196591⟩, ⟨[0, 1, 2, 6],4,262127⟩, ⟨[3, 6],2,130816⟩, ⟨[0, 3, 6],3,196352⟩, ⟨[1, 3, 6],3,196351⟩, ⟨[0, 1, 3, 6],4,261887⟩, ⟨[2, 3, 6],3,196336⟩, ⟨[0, 2, 3, 6],4,261872⟩, ⟨[1, 2, 3, 6],4,261871⟩, ⟨[0, 1, 2, 3, 6],5,327407⟩, ⟨[4, 6],2,126976⟩, ⟨[0, 4, 6],3,192512⟩, ⟨[1, 4, 6],3,192511⟩, ⟨[0, 1, 4, 6],4,258047⟩, ⟨[2, 4, 6],3,192496⟩, ⟨[0, 2, 4, 6],4,258032⟩, ⟨[1, 2, 4, 6],4,258031⟩, ⟨[0, 1, 2, 4, 6],5,323567⟩, ⟨[3, 4, 6],3,192256⟩, ⟨[0, 3, 4, 6],4,257792⟩, ⟨[1, 3, 4, 6],4,257791⟩, ⟨[0, 1, 3, 4, 6],5,323327⟩, ⟨[2, 3, 4, 6],4,257776⟩, ⟨[0, 2, 3, 4, 6],5,323312⟩, ⟨[1, 2, 3, 4, 6],5,323311⟩, ⟨[0, 1, 2, 3, 4, 6],6,388847⟩]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem options5Coded : codedOptions 5=firstChoices5::restChoices5 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shardMask5 : verifySourceCodes 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem assembleCoded5
    (h0 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2]] (-14) 10 restChoices5=true)
    (h1 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3]] (-254) 10 restChoices5=true)
    (h2 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3]] (-269) 9 restChoices5=true)
    (h3 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4]] (-4094) 10 restChoices5=true)
    (h4 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4]] (-4109) 9 restChoices5=true)
    (h5 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4]] (-4349) 9 restChoices5=true)
    (h6 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 4]] (-4364) 8 restChoices5=true)
    (h7 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 5]] (-65534) 10 restChoices5=true)
    (h8 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 5]] (-65549) 9 restChoices5=true)
    (h9 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 5]] (-65789) 9 restChoices5=true)
    (h10 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 5]] (-65804) 8 restChoices5=true)
    (h11 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4, 5]] (-69629) 9 restChoices5=true)
    (h12 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4, 5]] (-69644) 8 restChoices5=true)
    (h13 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4, 5]] (-69884) 8 restChoices5=true) : codedRowTest rowHeights14 14 5=true := by
  rw [codedRowTest,options5Coded]
  apply codedRows_first
  intro c hc room
  have allowed : (firstChoices5.filter fun c => c.count+2*restChoices5.length≤12) = [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 2, 3],3,-269⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 2, 4],3,-4109⟩, ⟨[0, 3, 4],3,-4349⟩, ⟨[0, 2, 3, 4],4,-4364⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 2, 5],3,-65549⟩, ⟨[0, 3, 5],3,-65789⟩, ⟨[0, 2, 3, 5],4,-65804⟩, ⟨[0, 4, 5],3,-69629⟩, ⟨[0, 2, 4, 5],4,-69644⟩, ⟨[0, 3, 4, 5],4,-69884⟩] := by decide +kernel
  have member : c ∈ firstChoices5.filter (fun x => x.count+2*restChoices5.length≤12) := List.mem_filter.mpr ⟨hc,decide_eq_true room⟩
  rw [allowed] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch0 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2]] (-14) 10 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch1 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3]] (-254) 10 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch2 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3]] (-269) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch3 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4]] (-4094) 10 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch4 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4]] (-4109) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch5 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4]] (-4349) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch6 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 4]] (-4364) 8 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch7 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 5]] (-65534) 10 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch8 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 5]] (-65549) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch9 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 5]] (-65789) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch10 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 3, 5]] (-65804) 8 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch11 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 4, 5]] (-69629) 9 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch12 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 2, 4, 5]] (-69644) 8 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded5branch13 : codedRows (checkLeaf rowHeights14 14 5) 5 [[0, 3, 4, 5]] (-69884) 8 restChoices5=true := by decide +kernel
end TriLower
end

section
namespace TriLower
theorem sharded14r5 : codedRowTest rowHeights14 14 5=true :=
  assembleCoded5 coded5branch0 coded5branch1 coded5branch2 coded5branch3 coded5branch4 coded5branch5 coded5branch6 coded5branch7 coded5branch8 coded5branch9 coded5branch10 coded5branch11 coded5branch12 coded5branch13
end TriLower
end

section
namespace TriLower
private def firstChoices6 : List CodedInner := [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 2, 3],3,-269⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 2, 4],3,-4109⟩, ⟨[0, 3, 4],3,-4349⟩, ⟨[0, 2, 3, 4],4,-4364⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 2, 5],3,-65549⟩, ⟨[0, 3, 5],3,-65789⟩, ⟨[0, 2, 3, 5],4,-65804⟩, ⟨[0, 4, 5],3,-69629⟩, ⟨[0, 2, 4, 5],4,-69644⟩, ⟨[0, 3, 4, 5],4,-69884⟩, ⟨[0, 2, 3, 4, 5],5,-69899⟩, ⟨[0, 6],2,-1048574⟩, ⟨[0, 2, 6],3,-1048589⟩, ⟨[0, 3, 6],3,-1048829⟩, ⟨[0, 2, 3, 6],4,-1048844⟩, ⟨[0, 4, 6],3,-1052669⟩, ⟨[0, 2, 4, 6],4,-1052684⟩, ⟨[0, 3, 4, 6],4,-1052924⟩, ⟨[0, 2, 3, 4, 6],5,-1052939⟩, ⟨[0, 5, 6],3,-1114109⟩, ⟨[0, 2, 5, 6],4,-1114124⟩, ⟨[0, 3, 5, 6],4,-1114364⟩, ⟨[0, 2, 3, 5, 6],5,-1114379⟩, ⟨[0, 4, 5, 6],4,-1118204⟩, ⟨[0, 2, 4, 5, 6],5,-1118219⟩, ⟨[0, 3, 4, 5, 6],5,-1118459⟩, ⟨[0, 2, 3, 4, 5, 6],6,-1118474⟩]
def restChoices6 : List (List CodedInner) := [
[⟨[0, 3],2,-224⟩, ⟨[1, 3],2,-225⟩, ⟨[0, 1, 3],3,-209⟩, ⟨[0, 4],2,-4064⟩, ⟨[1, 4],2,-4065⟩, ⟨[0, 1, 4],3,-4049⟩, ⟨[0, 3, 4],3,-4304⟩, ⟨[1, 3, 4],3,-4305⟩, ⟨[0, 1, 3, 4],4,-4289⟩, ⟨[0, 5],2,-65504⟩, ⟨[1, 5],2,-65505⟩, ⟨[0, 1, 5],3,-65489⟩, ⟨[0, 3, 5],3,-65744⟩, ⟨[1, 3, 5],3,-65745⟩, ⟨[0, 1, 3, 5],4,-65729⟩, ⟨[0, 4, 5],3,-69584⟩, ⟨[1, 4, 5],3,-69585⟩, ⟨[0, 1, 4, 5],4,-69569⟩, ⟨[0, 3, 4, 5],4,-69824⟩, ⟨[1, 3, 4, 5],4,-69825⟩, ⟨[0, 1, 3, 4, 5],5,-69809⟩, ⟨[0, 6],2,-1048544⟩, ⟨[1, 6],2,-1048545⟩, ⟨[0, 1, 6],3,-1048529⟩, ⟨[0, 3, 6],3,-1048784⟩, ⟨[1, 3, 6],3,-1048785⟩, ⟨[0, 1, 3, 6],4,-1048769⟩, ⟨[0, 4, 6],3,-1052624⟩, ⟨[1, 4, 6],3,-1052625⟩, ⟨[0, 1, 4, 6],4,-1052609⟩, ⟨[0, 3, 4, 6],4,-1052864⟩, ⟨[1, 3, 4, 6],4,-1052865⟩, ⟨[0, 1, 3, 4, 6],5,-1052849⟩, ⟨[0, 5, 6],3,-1114064⟩, ⟨[1, 5, 6],3,-1114065⟩, ⟨[0, 1, 5, 6],4,-1114049⟩, ⟨[0, 3, 5, 6],4,-1114304⟩, ⟨[1, 3, 5, 6],4,-1114305⟩, ⟨[0, 1, 3, 5, 6],5,-1114289⟩, ⟨[0, 4, 5, 6],4,-1118144⟩, ⟨[1, 4, 5, 6],4,-1118145⟩, ⟨[0, 1, 4, 5, 6],5,-1118129⟩, ⟨[0, 3, 4, 5, 6],5,-1118384⟩, ⟨[1, 3, 4, 5, 6],5,-1118385⟩, ⟨[0, 1, 3, 4, 5, 6],6,-1118369⟩],
[⟨[0, 4],2,-3584⟩, ⟨[1, 4],2,-3585⟩, ⟨[0, 1, 4],3,-3329⟩, ⟨[2, 4],2,-3600⟩, ⟨[0, 2, 4],3,-3344⟩, ⟨[1, 2, 4],3,-3345⟩, ⟨[0, 1, 2, 4],4,-3089⟩, ⟨[0, 5],2,-65024⟩, ⟨[1, 5],2,-65025⟩, ⟨[0, 1, 5],3,-64769⟩, ⟨[2, 5],2,-65040⟩, ⟨[0, 2, 5],3,-64784⟩, ⟨[1, 2, 5],3,-64785⟩, ⟨[0, 1, 2, 5],4,-64529⟩, ⟨[0, 4, 5],3,-68864⟩, ⟨[1, 4, 5],3,-68865⟩, ⟨[0, 1, 4, 5],4,-68609⟩, ⟨[2, 4, 5],3,-68880⟩, ⟨[0, 2, 4, 5],4,-68624⟩, ⟨[1, 2, 4, 5],4,-68625⟩, ⟨[0, 1, 2, 4, 5],5,-68369⟩, ⟨[0, 6],2,-1048064⟩, ⟨[1, 6],2,-1048065⟩, ⟨[0, 1, 6],3,-1047809⟩, ⟨[2, 6],2,-1048080⟩, ⟨[0, 2, 6],3,-1047824⟩, ⟨[1, 2, 6],3,-1047825⟩, ⟨[0, 1, 2, 6],4,-1047569⟩, ⟨[0, 4, 6],3,-1051904⟩, ⟨[1, 4, 6],3,-1051905⟩, ⟨[0, 1, 4, 6],4,-1051649⟩, ⟨[2, 4, 6],3,-1051920⟩, ⟨[0, 2, 4, 6],4,-1051664⟩, ⟨[1, 2, 4, 6],4,-1051665⟩, ⟨[0, 1, 2, 4, 6],5,-1051409⟩, ⟨[0, 5, 6],3,-1113344⟩, ⟨[1, 5, 6],3,-1113345⟩, ⟨[0, 1, 5, 6],4,-1113089⟩, ⟨[2, 5, 6],3,-1113360⟩, ⟨[0, 2, 5, 6],4,-1113104⟩, ⟨[1, 2, 5, 6],4,-1113105⟩, ⟨[0, 1, 2, 5, 6],5,-1112849⟩, ⟨[0, 4, 5, 6],4,-1117184⟩, ⟨[1, 4, 5, 6],4,-1117185⟩, ⟨[0, 1, 4, 5, 6],5,-1116929⟩, ⟨[2, 4, 5, 6],4,-1117200⟩, ⟨[0, 2, 4, 5, 6],5,-1116944⟩, ⟨[1, 2, 4, 5, 6],5,-1116945⟩, ⟨[0, 1, 2, 4, 5, 6],6,-1116689⟩],
[⟨[0, 5],2,-57344⟩, ⟨[1, 5],2,-57345⟩, ⟨[0, 1, 5],3,-53249⟩, ⟨[2, 5],2,-57360⟩, ⟨[0, 2, 5],3,-53264⟩, ⟨[1, 2, 5],3,-53265⟩, ⟨[0, 1, 2, 5],4,-49169⟩, ⟨[3, 5],2,-57600⟩, ⟨[0, 3, 5],3,-53504⟩, ⟨[1, 3, 5],3,-53505⟩, ⟨[0, 1, 3, 5],4,-49409⟩, ⟨[2, 3, 5],3,-53520⟩, ⟨[0, 2, 3, 5],4,-49424⟩, ⟨[1, 2, 3, 5],4,-49425⟩, ⟨[0, 1, 2, 3, 5],5,-45329⟩, ⟨[0, 6],2,-1040384⟩, ⟨[1, 6],2,-1040385⟩, ⟨[0, 1, 6],3,-1036289⟩, ⟨[2, 6],2,-1040400⟩, ⟨[0, 2, 6],3,-1036304⟩, ⟨[1, 2, 6],3,-1036305⟩, ⟨[0, 1, 2, 6],4,-1032209⟩, ⟨[3, 6],2,-1040640⟩, ⟨[0, 3, 6],3,-1036544⟩, ⟨[1, 3, 6],3,-1036545⟩, ⟨[0, 1, 3, 6],4,-1032449⟩, ⟨[2, 3, 6],3,-1036560⟩, ⟨[0, 2, 3, 6],4,-1032464⟩, ⟨[1, 2, 3, 6],4,-1032465⟩, ⟨[0, 1, 2, 3, 6],5,-1028369⟩, ⟨[0, 5, 6],3,-1101824⟩, ⟨[1, 5, 6],3,-1101825⟩, ⟨[0, 1, 5, 6],4,-1097729⟩, ⟨[2, 5, 6],3,-1101840⟩, ⟨[0, 2, 5, 6],4,-1097744⟩, ⟨[1, 2, 5, 6],4,-1097745⟩, ⟨[0, 1, 2, 5, 6],5,-1093649⟩, ⟨[3, 5, 6],3,-1102080⟩, ⟨[0, 3, 5, 6],4,-1097984⟩, ⟨[1, 3, 5, 6],4,-1097985⟩, ⟨[0, 1, 3, 5, 6],5,-1093889⟩, ⟨[2, 3, 5, 6],4,-1098000⟩, ⟨[0, 2, 3, 5, 6],5,-1093904⟩, ⟨[1, 2, 3, 5, 6],5,-1093905⟩, ⟨[0, 1, 2, 3, 5, 6],6,-1089809⟩],
[⟨[0, 6],2,-917504⟩, ⟨[1, 6],2,-917505⟩, ⟨[0, 1, 6],3,-851969⟩, ⟨[2, 6],2,-917520⟩, ⟨[0, 2, 6],3,-851984⟩, ⟨[1, 2, 6],3,-851985⟩, ⟨[0, 1, 2, 6],4,-786449⟩, ⟨[3, 6],2,-917760⟩, ⟨[0, 3, 6],3,-852224⟩, ⟨[1, 3, 6],3,-852225⟩, ⟨[0, 1, 3, 6],4,-786689⟩, ⟨[2, 3, 6],3,-852240⟩, ⟨[0, 2, 3, 6],4,-786704⟩, ⟨[1, 2, 3, 6],4,-786705⟩, ⟨[0, 1, 2, 3, 6],5,-721169⟩, ⟨[4, 6],2,-921600⟩, ⟨[0, 4, 6],3,-856064⟩, ⟨[1, 4, 6],3,-856065⟩, ⟨[0, 1, 4, 6],4,-790529⟩, ⟨[2, 4, 6],3,-856080⟩, ⟨[0, 2, 4, 6],4,-790544⟩, ⟨[1, 2, 4, 6],4,-790545⟩, ⟨[0, 1, 2, 4, 6],5,-725009⟩, ⟨[3, 4, 6],3,-856320⟩, ⟨[0, 3, 4, 6],4,-790784⟩, ⟨[1, 3, 4, 6],4,-790785⟩, ⟨[0, 1, 3, 4, 6],5,-725249⟩, ⟨[2, 3, 4, 6],4,-790800⟩, ⟨[0, 2, 3, 4, 6],5,-725264⟩, ⟨[1, 2, 3, 4, 6],5,-725265⟩, ⟨[0, 1, 2, 3, 4, 6],6,-659729⟩],
[⟨[0, 7],2,2097152⟩, ⟨[1, 7],2,2097151⟩, ⟨[0, 1, 7],3,3145727⟩, ⟨[2, 7],2,2097136⟩, ⟨[0, 2, 7],3,3145712⟩, ⟨[1, 2, 7],3,3145711⟩, ⟨[0, 1, 2, 7],4,4194287⟩, ⟨[3, 7],2,2096896⟩, ⟨[0, 3, 7],3,3145472⟩, ⟨[1, 3, 7],3,3145471⟩, ⟨[0, 1, 3, 7],4,4194047⟩, ⟨[2, 3, 7],3,3145456⟩, ⟨[0, 2, 3, 7],4,4194032⟩, ⟨[1, 2, 3, 7],4,4194031⟩, ⟨[0, 1, 2, 3, 7],5,5242607⟩, ⟨[4, 7],2,2093056⟩, ⟨[0, 4, 7],3,3141632⟩, ⟨[1, 4, 7],3,3141631⟩, ⟨[0, 1, 4, 7],4,4190207⟩, ⟨[2, 4, 7],3,3141616⟩, ⟨[0, 2, 4, 7],4,4190192⟩, ⟨[1, 2, 4, 7],4,4190191⟩, ⟨[0, 1, 2, 4, 7],5,5238767⟩, ⟨[3, 4, 7],3,3141376⟩, ⟨[0, 3, 4, 7],4,4189952⟩, ⟨[1, 3, 4, 7],4,4189951⟩, ⟨[0, 1, 3, 4, 7],5,5238527⟩, ⟨[2, 3, 4, 7],4,4189936⟩, ⟨[0, 2, 3, 4, 7],5,5238512⟩, ⟨[1, 2, 3, 4, 7],5,5238511⟩, ⟨[0, 1, 2, 3, 4, 7],6,6287087⟩, ⟨[5, 7],2,2031616⟩, ⟨[0, 5, 7],3,3080192⟩, ⟨[1, 5, 7],3,3080191⟩, ⟨[0, 1, 5, 7],4,4128767⟩, ⟨[2, 5, 7],3,3080176⟩, ⟨[0, 2, 5, 7],4,4128752⟩, ⟨[1, 2, 5, 7],4,4128751⟩, ⟨[0, 1, 2, 5, 7],5,5177327⟩, ⟨[3, 5, 7],3,3079936⟩, ⟨[0, 3, 5, 7],4,4128512⟩, ⟨[1, 3, 5, 7],4,4128511⟩, ⟨[0, 1, 3, 5, 7],5,5177087⟩, ⟨[2, 3, 5, 7],4,4128496⟩, ⟨[0, 2, 3, 5, 7],5,5177072⟩, ⟨[1, 2, 3, 5, 7],5,5177071⟩, ⟨[0, 1, 2, 3, 5, 7],6,6225647⟩, ⟨[4, 5, 7],3,3076096⟩, ⟨[0, 4, 5, 7],4,4124672⟩, ⟨[1, 4, 5, 7],4,4124671⟩, ⟨[0, 1, 4, 5, 7],5,5173247⟩, ⟨[2, 4, 5, 7],4,4124656⟩, ⟨[0, 2, 4, 5, 7],5,5173232⟩, ⟨[1, 2, 4, 5, 7],5,5173231⟩, ⟨[0, 1, 2, 4, 5, 7],6,6221807⟩, ⟨[3, 4, 5, 7],4,4124416⟩, ⟨[0, 3, 4, 5, 7],5,5172992⟩, ⟨[1, 3, 4, 5, 7],5,5172991⟩, ⟨[0, 1, 3, 4, 5, 7],6,6221567⟩, ⟨[2, 3, 4, 5, 7],5,5172976⟩, ⟨[0, 2, 3, 4, 5, 7],6,6221552⟩, ⟨[1, 2, 3, 4, 5, 7],6,6221551⟩, ⟨[0, 1, 2, 3, 4, 5, 7],7,7270127⟩]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem options6Coded : codedOptions 6=firstChoices6::restChoices6 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shardMask6 : verifySourceCodes 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem assembleCoded6
    (h0 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 2]] (-14) 10 restChoices6=true)
    (h1 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 3]] (-254) 10 restChoices6=true)
    (h2 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 4]] (-4094) 10 restChoices6=true)
    (h3 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 5]] (-65534) 10 restChoices6=true)
    (h4 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 6]] (-1048574) 10 restChoices6=true) : codedRowTest rowHeights14 14 6=true := by
  rw [codedRowTest,options6Coded]
  apply codedRows_first
  intro c hc room
  have allowed : (firstChoices6.filter fun c => c.count+2*restChoices6.length≤12) = [⟨[0, 2],2,-14⟩, ⟨[0, 3],2,-254⟩, ⟨[0, 4],2,-4094⟩, ⟨[0, 5],2,-65534⟩, ⟨[0, 6],2,-1048574⟩] := by decide +kernel
  have member : c ∈ firstChoices6.filter (fun x => x.count+2*restChoices6.length≤12) := List.mem_filter.mpr ⟨hc,decide_eq_true room⟩
  rw [allowed] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded6branch0 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 2]] (-14) 10 restChoices6=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded6branch1 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 3]] (-254) 10 restChoices6=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded6branch2 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 4]] (-4094) 10 restChoices6=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded6branch3 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 5]] (-65534) 10 restChoices6=true := by decide +kernel
end TriLower
end

section
namespace TriLower
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coded6branch4 : codedRows (checkLeaf rowHeights14 14 6) 6 [[0, 6]] (-1048574) 10 restChoices6=true := by decide +kernel
end TriLower
end

section
namespace TriLower
theorem sharded14r6 : codedRowTest rowHeights14 14 6=true :=
  assembleCoded6 coded6branch0 coded6branch1 coded6branch2 coded6branch3 coded6branch4
end TriLower
end

section
namespace TriLower

theorem checked_row_certificate (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) (r : ℕ)
    (lo : 2≤r) (hi : 2*r+2≤n) (inside : List (List ℕ)) (admitted : AdmittedRows n r inside) :
    ∃ q, axisCertOK n r (inferredSource r inside :: (inside++[[]])) q=true := by
  rcases hn with rfl|rfl|rfl
  · refine ⟨_, rowTest_sound (lookup:=rowHeights12) admitted ?_⟩
    rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl
    · exact check_12_2
    · exact check_12_3
    · exact check_12_4
    · exact check_12_5
  · refine ⟨_, rowTest_sound (lookup:=rowHeights13) admitted ?_⟩
    rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl
    · exact check_13_2
    · exact check_13_3
    · exact check_13_4
    · exact check_13_5
  · rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_2⟩
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_3⟩
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_4⟩
    · exact ⟨_, codedRowTest_sound (lookup:=rowHeights14) admitted shardMask5 sharded14r5⟩
    · exact ⟨_, codedRowTest_sound (lookup:=rowHeights14) admitted shardMask6 sharded14r6⟩
end TriLower
end

theorem OMA.solution : OMA.R_oeis_a290653_R1_H2_R1.H3 := by
  intro n lo hi
  exact TriLower.exclude_integral_flow_with_certificates TriLower.checked_row_certificate lo hi
