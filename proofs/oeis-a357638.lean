import OMAStatements.S_oeis_a357638
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.Rat

/-! # The q2-alternating row statistic on integer partitions

Represent a partition by its Ferrers column heights. The ith row length
is the number of columns higher than i, with row indices starting at zero.
The q0 signs in the q2-alternating sum occur in rows 0,3,4,7,8,...
-/

namespace Conjectures.SkewPartition
open Finset

def q0 (i : ℕ) : Bool := i%4==0 || i%4==3

def q1 {n : ℕ} (p : n.Partition) (i : ℕ) := p.parts.countP (i<·)

def q2 {n : ℕ} (p : n.Partition) : ℤ :=
  ∑ i ∈ range n, if q0 i then (q1 p i : ℤ) else -(q1 p i : ℤ)

/-- Number of q0 rows in a column of height h. -/
def q3 (h : ℕ) := 2*(h/4) + if h%4=0 then 0 else 1

def q4 (h : ℕ) := 4*q3 h-h

theorem q5 (h : ℕ) : q3 h≤h ∧ h≤3*q3 h := by
  unfold q3
  split <;> omega

theorem q6 (h : ℕ) :
    q3 (q4 h)=q3 h ∧ q4 (q4 h)=h ∧ q4 h+h=4*q3 h := by
  unfold q4 q3
  split_ifs <;> omega

theorem q7 {h : ℕ} (hh : 0<h) : 0<q4 h := by
  have := q5 h
  have := (q6 h).2.2
  omega

def q8 (s : Multiset ℕ) := (s.map q3).sum

theorem q9 (s : Multiset ℕ) : q8 s ≤ s.sum ∧ s.sum ≤ 3*q8 s := by
  induction s using Multiset.induction with
  | empty => simp [q8]
  | cons h s ih =>
    have hh := q5 h
    change (Multiset.map q3 s).sum ≤ s.sum ∧ _ at ih
    simp only [q8,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega

theorem q10 (s : Multiset ℕ) :
    q8 (s.map q4)=q8 s ∧ (s.map q4).sum+s.sum=4*q8 s := by
  induction s using Multiset.induction with
  | empty => simp [q8]
  | cons h s ih =>
    have hw := (q6 h).1
    have hh := (q6 h).2.2
    rw [Multiset.map_cons]
    change q8 (q4 h ::ₘ s.map q4)=q8 (h ::ₘ s) ∧
      (q4 h ::ₘ s.map q4).sum+(h ::ₘ s).sum=4*q8 (h ::ₘ s)
    have add (a : ℕ) (t : Multiset ℕ) : q8 (a ::ₘ t)=q3 a+q8 t := by simp [q8]
    rw [add,add,hw,ih.1,Multiset.sum_cons,Multiset.sum_cons]
    exact ⟨rfl, by omega⟩

theorem q11 (s : Multiset ℕ) : (s.map q4).map q4 = s := by
  simp only [Multiset.map_map]
  simp [(q6 _).2.1]

private theorem q12 (h : ℕ) :
    (∑ i ∈ range h, if q0 i then (1:ℤ) else -1)=2*(q3 h : ℤ)-h := by
  induction h with
  | zero => simp [q3]
  | succ h ih =>
    rw [sum_range_succ,ih]
    simp only [q0, Bool.or_eq_true,beq_iff_eq,q3,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    split_ifs <;> push_cast <;> omega

private theorem q13 (h B : ℕ) (hh : h≤B) :
    (∑ i ∈ range B, if i<h then (if q0 i then (1:ℤ) else -1) else 0)=2*(q3 h:ℤ)-h := by
  rw [← q12]
  rw [← sum_filter]
  congr 1
  ext i
  simp
  omega

private theorem q14 (s : Multiset ℕ) (B : ℕ) (hs : ∀ h∈s,h≤B) :
    (∑ i ∈ range B, if q0 i then ((s.countP (i<·)):ℤ) else -(s.countP (i<·):ℤ))=
      2*(q8 s:ℤ)-(s.sum:ℤ) := by
  induction s using Multiset.induction with
  | empty => simp [q8]
  | cons h s ih =>
    have hh := hs h (by simp)
    have ih' := ih fun a ha => hs a (by simp [ha])
    have hc := q13 h B hh
    simp only [Multiset.countP_cons,Multiset.sum_cons,Nat.cast_add]
    rw [show q8 (h ::ₘ s)=q3 h+q8 s by simp [q8], Nat.cast_add]
    calc
      _ = (∑ i ∈ range B, if q0 i then ((s.countP (i<·)):ℤ) else -(s.countP (i<·):ℤ))+
          ∑ i ∈ range B, if i<h then (if q0 i then (1:ℤ) else -1) else 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        split_ifs <;> simp_all
        ring
      _ = _ := by rw [ih',hc]; ring

theorem q15 {n : ℕ} (p : n.Partition) : q2 p=2*(q8 p.parts:ℤ)-n := by
  simpa [q2,q1,p.parts_sum] using q14 p.parts n (fun _ h => p.le_of_mem_parts h)

end Conjectures.SkewPartition

/-! # Ferrers columns and ordinary integer partitions

The multiset of column heights describes each Young diagram exactly once.
Counting the columns reaching row i recovers its usual row length.
-/

namespace Conjectures.SkewPartition
open Finset

end Conjectures.SkewPartition

/-! # The palindromic columns of Gus Wiseman's q2-alternating partition triangle

The jth column counts partitions with q2 sum 2j−n. Reflecting each
Ferrers column of height h to height 4 q3(h)−h preserves j. Forgetting
the total height identifies the column with partitions of j having three
colors for an odd part and one color for an even part.
-/

namespace A357638
open Conjectures.SkewPartition Finset
noncomputable section

abbrev q16 (n j : ℕ) := {p : n.Partition // q2 p=2*(j:ℤ)-n}

def q17 (n j : ℕ) := Nat.card (q16 n j)

theorem q18 {n j : ℕ} (p : n.Partition) : q2 p=2*(j:ℤ)-n ↔ q8 p.parts=j := by
  rw [q15];omega

private def q19 {n m j : ℕ} (hnm : n+m=4*j) (p : q16 n j) : q16 m j := by
  have hp := (q18 p.val).mp p.property
  have hh := q10 p.val.parts
  have hs := p.val.parts_sum
  let q : m.Partition := ⟨p.val.parts.map q4,by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    exact q7 (p.val.parts_pos hb),by omega⟩
  exact ⟨q,(q18 q).mpr (hh.1.trans hp)⟩

theorem q20 {j n : ℕ} (hn : n≤4*j) : q17 n j=q17 (4*j-n) j := by
  apply Nat.card_congr
  refine ⟨q19 (by omega),q19 (by omega),?_,?_⟩ <;> intro p <;>
    exact Subtype.ext (Nat.Partition.ext (q11 p.val.parts))

theorem q21 {n j : ℕ} (h : n<j ∨ 3*j<n) : q17 n j=0 := by
  have : IsEmpty (q16 n j) := ⟨fun p => by
    have h₁ := (q18 p.val).mp p.property
    have h₂ := q9 p.val.parts
    have h₃ := p.val.parts_sum
    omega⟩
  exact Nat.card_of_isEmpty

private theorem q22 (m : Multiset ℕ) (hp : ∀ h∈m,0<h) (he : q8 m=m.sum) :
    m=Multiset.replicate m.sum 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons h m ih =>
    have ht := (q9 m).1
    have hb := (q5 h).1
    have hh := hp h (by simp)
    rw [show q8 (h ::ₘ m)=q3 h+q8 m by simp [q8],Multiset.sum_cons] at he
    have hr := ih (fun a ha => hp a (by simp [ha])) (by omega)
    have hone : h=1 := by
      have heq : q3 h=h := by omega
      unfold q3 at heq
      split_ifs at heq <;> omega
    subst h
    rw [Multiset.sum_cons,add_comm 1,Multiset.replicate_succ,←hr]

theorem q23 (j : ℕ) : q17 j j=1 ∧ q17 (3*j) j=1 := by
  have h : q17 j j=1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    let p : j.Partition := ⟨Multiset.replicate j 1,fun hh => by
      have := Multiset.eq_of_mem_replicate hh;omega,by simp⟩
    have hp : q8 p.parts=j := by simp [p,q8,q3,Multiset.map_replicate]
    refine ⟨⟨p,(q18 p).mpr hp⟩,?_⟩
    intro q
    apply Subtype.ext
    apply Nat.Partition.ext
    have hq := (q18 q.val).mp q.property
    exact (q22 q.val.parts (fun _ hi => q.val.parts_pos hi)
      (hq.trans q.val.parts_sum.symm)).trans (by rw [q.val.parts_sum])
  have he := q20 (j:=j) (n:=j) (by omega)
  rw [show 4*j-j=3*j by omega] at he
  exact ⟨h,he.symm.trans h⟩

/-- A part of q0 q3 has one color for even weights, three for odd. -/
abbrev q24 := (w : ℕ) × Fin (if w%2=0 then 1 else 3)

def q25 (h : ℕ) : q24 :=
  ⟨q3 h, ⟨h%4-1,by unfold q3; split_ifs <;> omega⟩⟩

def q26 (c : q24) : ℕ :=
  if c.1%2=0 then 2*c.1 else 2*c.1-1+c.2.val

theorem q27 (h : ℕ) : q26 (q25 h)=h := by
  simp only [q26,q25,q3]
  split_ifs <;> omega

theorem q28 (c : q24) : q25 (q26 c)=c := by
  obtain ⟨w,⟨i,hi⟩⟩ := c
  have hw : q3 (q26 ⟨w,⟨i,hi⟩⟩)=w := by
    simp only [q3,q26]
    split_ifs at * <;> omega
  apply Sigma.ext hw
  apply (Fin.heq_ext_iff (by change (if q3 (q26 _) % 2=0 then 1 else 3) = _; rw [hw])).mpr
  change (q26 ⟨w,⟨i,hi⟩⟩)%4-1=i
  by_cases hw2 : w%2=0 <;> simp only [q26,hw2,if_true,if_false] at hi ⊢ <;> omega

def q29 (m : Multiset q24) := (m.map Sigma.fst).sum
abbrev q30 (j : ℕ) := {m : Multiset q24 // (∀ c∈m,0<c.1) ∧ q29 m=j}
abbrev q31 (j : ℕ) := {m : Multiset ℕ // (∀ h∈m,0<h) ∧ q8 m=j}

private theorem q32 (c : q24) : q3 (q26 c)=c.1 :=
  congrArg Sigma.fst (q28 c)

def q33 (j : ℕ) : q31 j ≃ q30 j where
  toFun p := ⟨p.val.map q25, by
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨h,hh,rfl⟩ := Multiset.mem_map.mp hc
      change 0<q3 h
      have := p.property.1 h hh
      have := q5 h
      omega
    · simpa [q29,q8,Multiset.map_map,Function.comp_def,q25] using p.property.2⟩
  invFun c := ⟨c.val.map q26,by
    refine ⟨?_,?_⟩
    · intro h hh
      obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hh
      have hpos := c.property.1 v hv
      have hbound := (q5 (q26 v)).1
      rw [q32] at hbound
      omega
    · simpa [q8,q29,Multiset.map_map,Function.comp_def,q32] using c.property.2⟩
  left_inv p := Subtype.ext (by simp [Multiset.map_map,q27])
  right_inv p := Subtype.ext (by simp [Multiset.map_map,q28])

abbrev q34 (j : ℕ) := (n : Fin (3*j+1)) × q16 n.val j

private def q35 {j : ℕ} (c : q34 j) : q31 j :=
  ⟨c.2.val.parts,⟨fun _ h => c.2.val.parts_pos h,(q18 c.2.val).mp c.2.property⟩⟩

def q36 (j : ℕ) : q34 j ≃ q31 j := by
  apply Equiv.ofBijective q35
  constructor
  · rintro ⟨n,⟨p,hp⟩⟩ ⟨m,⟨q,hq⟩⟩ h
    have he : p.parts=q.parts := congrArg Subtype.val h
    have hnm : n=m := Fin.ext (p.parts_sum.symm.trans ((congrArg Multiset.sum he).trans q.parts_sum))
    subst m
    have hpq := Nat.Partition.ext he
    subst q
    rfl
  · intro p
    have hi := (q9 p.val).2
    have hj := p.property.2
    let n : Fin (3*j+1) := ⟨p.val.sum,by omega⟩
    let q : n.val.Partition := ⟨p.val,fun h => p.property.1 _ h,rfl⟩
    exact ⟨⟨n,⟨q,(q18 q).mpr hj⟩⟩,rfl⟩

theorem q37 (j : ℕ) : (∑ n ∈ range (3*j+1), q17 n j)=Nat.card (q30 j) := by
  classical
  have he := Nat.card_congr ((q36 j).trans (q33 j))
  rw [← he]
  change _=Nat.card (Sigma _)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro n _
  exact Nat.card_eq_fintype_card

end
end A357638

/-! # Coefficients of the finite Euler products for the q2 partition columns

For every available height, its geometric q47 selects an arbitrary
multiplicity. Splitting a coefficient among those factors gives a finite
function whose value at h is the total q3 of all columns of height h.
Division by the q0 q3 recovers their multiplicity.
-/

namespace A357638
open Conjectures.SkewPartition Finset PowerSeries
open scoped PowerSeries
noncomputable section

def q38 (w : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun i => if w ∣ i then 1 else 0

private theorem q39 (s : Finset ℕ) (m : Multiset ℕ) (hs : ∀ h∈m,h∈s) :
    (∑ h ∈ s, m.count h * q3 h)=q8 m := by
  induction m using Multiset.induction with
  | empty => simp [q8]
  | cons a m ih =>
    have ha := hs a (by simp)
    have ht := ih fun h hh => hs h (by simp [hh])
    simp only [Multiset.count_cons,add_mul,sum_add_distrib]
    rw [ht]
    simp [q8,ite_mul,ha,add_comm]

private def q40 (m : Multiset ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset m.toFinset (fun h => m.count h * q3 h) (by
    intro h hn
    by_contra hc
    have : h ∉ m := by simpa using hc
    simp [Multiset.count_eq_zero.mpr this] at hn)

private def q41 (f : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset f.support (fun h => f h/q3 h) (by
    intro h hn
    by_contra hc
    simp [Finsupp.notMem_support_iff.mp hc] at hn)

private def q42 (s : Finset ℕ) (j : ℕ) :=
  (finsuppAntidiag s j).filter (fun f => ∀ h∈s, q3 h ∣ f h)

private theorem q43 (m : Multiset ℕ) (h : ℕ) : q40 m h=m.count h*q3 h := rfl
private theorem q44 (f : ℕ →₀ ℕ) (h : ℕ) : q41 f h=f h/q3 h := rfl

private def q45 (s : Finset ℕ) (j : ℕ) (hs : ∀ h∈s,0<h)
    (cover : ∀ h, 0<h → q3 h≤j → h∈s) : q31 j ≃ (q42 s j) := by
  have inside (p : q31 j) : ∀ h∈p.val, h∈s := by
    intro h hh
    apply cover h (p.property.1 h hh)
    rw [← p.property.2]
    exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨h,hh,rfl⟩)
  refine ⟨fun m => ⟨q40 m,?_⟩,fun f => ⟨(q41 f.val).toMultiset,?_⟩,?_,?_⟩
  · rw [q42,mem_filter,mem_finsuppAntidiag]
    refine ⟨⟨?_,?_⟩,fun _ _ => dvd_mul_left ..⟩
    · exact (q39 s m.val (inside m)).trans m.property.2
    · intro h hh
      exact inside m h (Multiset.mem_toFinset.mp (Finsupp.support_onFinset_subset hh))
  · obtain ⟨hf,hd⟩ := mem_filter.mp f.property
    obtain ⟨hSum,hSub⟩ := mem_finsuppAntidiag.mp hf
    have inc : ∀ h∈(q41 f.val).toMultiset,h∈s := fun h hh =>
      hSub (Finsupp.support_onFinset_subset ((Finsupp.mem_toMultiset ..).mp hh))
    refine ⟨fun h hh => hs h (inc h hh),?_⟩
    rw [← q39 s _ inc]
    apply Eq.trans _ hSum
    apply sum_congr rfl
    intro h hh
    rw [Finsupp.count_toMultiset,q44,Nat.div_mul_cancel (hd h hh)]
  · intro m
    apply Subtype.ext
    ext h
    rw [Finsupp.count_toMultiset,q44,q43]
    by_cases hh : h∈m.val
    · have h₁ := m.property.1 h hh
      have h₂ := q5 h
      exact Nat.mul_div_cancel _ (by omega)
    · simp [Multiset.count_eq_zero.mpr hh]
  · intro f
    apply Subtype.ext
    ext h
    change q40 (q41 f.val).toMultiset h = f.val h
    rw [q43,Finsupp.count_toMultiset,q44]
    apply Nat.div_mul_cancel
    obtain ⟨hf,hd⟩ := mem_filter.mp f.property
    by_cases hh : h∈s
    · exact hd h hh
    · have hz : h ∉ f.val.support := fun hc => hh ((mem_finsuppAntidiag.mp hf).2 hc)
      simp [Finsupp.notMem_support_iff.mp hz]

theorem q46 (s : Finset ℕ) (j : ℕ) (hs : ∀ h∈s,0<h)
    (cover : ∀ h, 0<h → q3 h≤j → h∈s) :
    coeff j (∏ h ∈ s, q38 (q3 h)) = (Nat.card (q30 j):ℚ) := by
  rw [coeff_prod,← Nat.card_congr (q33 j),Nat.card_congr (q45 s j hs cover),
    Nat.card_eq_fintype_card,Fintype.card_coe]
  simp only [q38,coeff_mk,prod_boole,q42,Finset.card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

end
end A357638

/-! # The Euler product for the column sums of A357638

Four consecutive column heights contribute one even part and three
versions of the preceding odd part. The finite products stabilize
coefficient by coefficient, giving the literal A298311 generating series.
-/

namespace A357638
open Conjectures.SkewPartition Finset PowerSeries Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology
noncomputable section

def q47 (i : ℕ) : ℚ⟦X⟧ :=
  (1-X^(2*i+2))⁻¹ * ((1-X^(2*i+1))⁻¹)^3

private theorem q48 {w : ℕ} (hw : 0<w) : q38 w=(1-(X:ℚ⟦X⟧)^w)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [zero_pow hw.ne'])).mpr
  ext k
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',q38,coeff_mk,coeff_one]
  by_cases hk : w≤k
  · simp only [if_pos hk,coeff_mk,Nat.dvd_sub_iff_left hk (dvd_refl w),sub_self,if_neg (show k≠0 by omega)]
  · rw [if_neg hk,sub_zero]
    by_cases h0 : k=0
    · simp [h0]
    · have hnd : ¬ w∣k := fun h => hk (Nat.le_of_dvd (by omega) h)
      simp [h0,hnd]

private def q49 (i : ℕ) : Finset ℕ := {4*i+1,4*i+2,4*i+3,4*i+4}

private theorem q50 (i : ℕ) : (∏ h ∈ q49 i, q38 (q3 h)) = q47 i := by
  have hw (r : ℕ) (hr : 0<r) (hr' : r≤4) :
      q3 (4*i+r) = if r=4 then 2*i+2 else 2*i+1 := by
    unfold q3;split_ifs <;> omega
  simp [q49,hw,q48 (by omega : 0<2*i+1),q48 (by omega : 0<2*i+2),q47]
  ring

theorem q51 :
    HasProd q47 (PowerSeries.mk (fun j => (Nat.card (q30 j) : ℚ))) := by
  rw [HasProd,WithPiTopology.tendsto_iff_coeff_tendsto]
  intro j
  apply tendsto_atTop_of_eventually_const (i₀:=range j)
  intro s hsj
  have hd : Set.PairwiseDisjoint (↑s) q49 := by
    intro i _ k _ hne
    change Disjoint (q49 i) (q49 k)
    rw [Finset.disjoint_left]
    intro h hi hk
    simp only [q49,mem_insert,mem_singleton] at hi hk
    omega
  rw [coeff_mk]
  simp_rw [← q50]
  rw [← prod_biUnion hd,q46]
  · intro h hh
    rcases mem_biUnion.mp hh with ⟨i,_,hi⟩
    simp only [q49,mem_insert,mem_singleton] at hi
    omega
  · intro h hh hweight
    apply mem_biUnion.mpr
    refine ⟨(h-1)/4, hsj (mem_range.mpr ?_),?_⟩
    · dsimp [q3] at hweight
      split_ifs at hweight <;> omega
    · simp only [q49,mem_insert,mem_singleton]
      omega

theorem q52 (j : ℕ) :
    ((∑ n ∈ range (3*j+1), q17 n j) : ℚ)=coeff j (∏' i : ℕ,q47 i) := by
  rw [q51.tprod_eq,coeff_mk,← q37]
  push_cast
  rfl

end
end A357638

theorem OMA.solution : type_of% @OMA.S_oeis_a357638.main :=
  ⟨fun _ _ h => A357638.q21 h,A357638.q23,fun _ _ h => A357638.q20 h,
    A357638.q52⟩
