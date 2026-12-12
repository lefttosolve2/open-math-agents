import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! In a cycle of length 54, put back each missing pair into a residue
class modulo 18 with at most one occupied site. Credit: @Katsurado
-/

/-! Horizontal placement for three large columns on a cyclic board.
The pair replacement and singleton completion arguments are adapted from the H3 proof. -/
namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
private def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



private theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card < Fintype.card K + 2) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

private theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (T i) (h₀ i)) (shift (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
  classical
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩

private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)

private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)

private theorem cost (B A Z : Finset K) :
    (forbidden B A Z).card ≤ Z.card*(diffs B A).card := by
  classical
  simpa [forbidden,shift] using
    (card_biUnion_le (s:=Z) (t:=fun z => shift (diffs B A) z))

private theorem avoids {A B Z : Finset K} {z w : K}
    (hz : z∉forbidden B A Z) (hw : w∈Z) :
    Disjoint (shift A z) (shift B w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,ea⟩ := mem_map.mp hy
  obtain ⟨b,hb,eb⟩ := mem_map.mp hy'
  change a+z=y at ea
  change b+w=y at eb
  apply hz
  apply mem_biUnion.mpr
  refine ⟨w,hw,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a)∈B ×ˢ A)
  · change b-a+w=z
    calc
      b-a+w=(b+w)-a := by abel
      _=(a+z)-a := by rw [ea,eb]
      _=z := by abel

private theorem count_diffs (A B : Finset K) (xs : List K)
    (cover : ∀ b∈B, ∀ a∈A, b-a∈xs.toFinset) :
    (diffs B A).card ≤ xs.length := by
  apply (Finset.card_le_card (t:=xs.toFinset) ?_).trans
  · exact List.toFinset_card_le _
  · rintro x hx
    obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp hx
    exact cover b (mem_product.mp hm).1 a (mem_product.mp hm).2

private theorem tri_tri (a b c : K) :
    (diffs {a,b,c} {a,b,c}).card ≤ 7 := by
  apply count_diffs _ _ [0,a-b,a-c,b-a,b-c,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp

private theorem tri_pair (a b c : K) :
    (diffs {a,b,c} {a,b}).card ≤ 5 := by
  apply count_diffs _ _ [0,a-b,b-a,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem pair_pair (a b : K) :
    (diffs {a,b} {a,b}).card ≤ 3 := by
  apply count_diffs _ _ [0,a-b,b-a]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- Reserve translates of one shape while avoiding specified offsets. -/
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j < k, X.card + j*(diffs A A).card < Fintype.card K) :
    ∃ Z : Finset K, Z.card=k ∧ (∀ z∈Z,z∉X) ∧
      ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (shift A z) (shift A w) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨Z,cz,clear,sep⟩ := ih (fun j hj => budget j (by omega))
    let bad := X ∪ forbidden A A Z
    have ub : bad.card < Fintype.card K := by
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add_left (cost A A Z) _).trans_lt
        (by simpa [cz] using budget k (Nat.lt_succ_self k)))
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
        (show bad.card < (univ : Finset K).card by simpa using ub)
    have hx : z∉X := fun mem => hz (mem_union_left _ mem)
    have hf : z∉forbidden A A Z := fun mem => hz (mem_union_right _ mem)
    have new (w) (hw : w∈Z) := avoids hf hw
    have fresh : z∉Z := by
      intro hold
      obtain ⟨a,ha⟩ := nonempty
      have hm : a+z∈shift A z := mem_map.mpr ⟨a,ha,rfl⟩
      exact disjoint_left.mp (new z hold) hm hm
    refine ⟨insert z Z,by rw [card_insert_of_notMem fresh,cz],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact hx
      · exact clear _ h
    · intro w hw u hu ne
      rcases mem_insert.mp hw with ew|hw0
      · subst w
        exact new _ ((mem_insert.mp hu).resolve_left ne.symm)
      · rcases mem_insert.mp hu with eu|hu0
        · subst u
          exact (new _ hw0).symm
        · exact sep _ hw0 _ hu0 ne

/-- The triple rows all use columns a,b,c. The preferred pairs all use a,b.
The remaining pairs may have any spacing. Every other row has at most one mark. -/
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card ≤ 1)
    (mass : (∑ i, (S i).card) ≤ Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card) < Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card < Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card ≤ 3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card ≤ 3
    omega
  obtain ⟨Zt,nt,_,tri_sep⟩ := reserve_shape C ∅ hC tr.card (fun j hj => by
    have d := Nat.mul_le_mul_left j (tri_tri a b c)
    simp only [card_empty,zero_add]
    change j*(diffs {a,b,c} {a,b,c}).card < Fintype.card K
    omega)
  let F := Zt.biUnion (shift C)
  have fcard : F.card ≤ 3*tr.card := by
    have t := card_biUnion_le (s:=Zt) (t:=shift C)
    have sumEq : (∑ z∈Zt, (shift C z).card) = Zt.card*C.card := by simp [shift]
    rw [sumEq,nt] at t
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left tr.card cc)
  let X := forbidden C A Zt
  have xc : X.card ≤ 5*tr.card := by
    have bound := (cost C A Zt).trans (Nat.mul_le_mul_left Zt.card (tri_pair a b c))
    simpa [X,nt,Nat.mul_comm] using bound
  obtain ⟨Zp,np,allowed,pair_sep⟩ := reserve_shape A X hA (old.card+todo.card) (fun j hj => by
    have d := Nat.mul_le_mul_left j (pair_pair a b)
    change X.card+j*(diffs {a,b} {a,b}).card < Fintype.card K
    omega)
  have outside (z : K) (hz : z∈Zp) : Disjoint (shift A z) F := by
    apply disjoint_left.mpr
    intro x hx hF
    obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hF
    exact disjoint_left.mp (avoids (allowed z hz) hw) hx hw'
  let E := Zp.map (Equiv.addRight a).toEmbedding
  have eq_edge (z : K) : edge (b-a) (z+a) = shift A z := by
    rw [← shape a b (z+a)]
    simp [A]
  have ecount : E.card=old.card+todo.card := by simpa [E] using np
  have esep : ∀ z∈E, ∀ w∈E, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w) := by
    intro z hz w hw ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change Disjoint (edge _ (u+a)) (edge _ (v+a))
    rw [eq_edge,eq_edge]
    exact pair_sep _ hu _ hv (fun e => ne (e ▸ rfl))
  have eavoid : ∀ z∈E, Disjoint (edge (b-a) z) F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change Disjoint (edge _ (u+a)) F
    rw [eq_edge]
    exact outside _ hu
  obtain ⟨hp,hpF,hpp⟩ := replace_pairs S a b old todo dp same pairs F E ecount esep eavoid
    (by omega)
  let e : tr ≃ Zt := Finset.equivOfCardEq nt.symm
  let ht (i : K) := if hi : i∈tr then (e ⟨i,hi⟩).val else 0
  have htz (i) (hi : i∈tr) : ht i∈Zt := by simpa [ht,hi] using (e ⟨i,hi⟩).property
  have subset (i) (hi : i∈tr) : shift (S i) (ht i) ⊆ F := by
    rw [triples i hi]
    exact fun x hx => mem_biUnion.mpr ⟨ht i,htz i hi,hx⟩
  let h (i : K) := if i∈tr then ht i else hp i
  apply finish S _ light mass h
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · simp only [h,if_pos hi,if_pos hj,triples i hi,triples j hj]
    apply tri_sep _ (htz _ hi) _ (htz _ hj)
    intro eq
    have ev : (e ⟨i,hi⟩).val=(e ⟨j,hj⟩).val := by simpa [ht,hi,hj] using eq
    exact ne (congrArg Subtype.val (e.injective (Subtype.ext ev)))
  · have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,hi,notj] using (hpF j hj).symm.mono_left (subset _ hi)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    simpa [h,noti,hj] using (hpF i hi).mono_right (subset _ hj)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,noti,notj] using hpp _ hi _ hj ne

end ToroidalThreeHorizontal

namespace ShufflePrime.Difference

variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x

/-- All mixed forward differences of the specified order vanish. -/
def vanishes : Nat → (V → K) → Prop
  | 0, f => ∀ x, f x=0
  | n+1, f => ∀ h, vanishes n (delta h f)

theorem zero (n : Nat) : vanishes n (fun _ : V => (0 : K)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro h; change vanishes n (fun _ : V => (0:K)-0); simpa using ih

private theorem plus {n : Nat} {f g : V → K} (hf : vanishes n f) (hg : vanishes n g) :
    vanishes n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; change f x+g x=0; rw [hf x,hg x,add_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => f x+g x) = fun x => delta h f x+delta h g x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale (b : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes n (fun x => b*f x) := by
  induction n generalizing f with
  | zero => intro x; change b*f x=0; rw [hf x,mul_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => b*f x) = fun x => b*delta h f x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h)

private theorem affine (l : V →+ K) (a : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes (n+1) (fun x => (l x+a)*f x) := by
  induction n generalizing a f with
  | zero =>
    intro h x
    simp [delta,hf x,hf (x+h)]
  | succ n ih =>
    intro h
    have e : delta h (fun x => (l x+a)*f x) =
        fun x => (l x+(a+l h))*delta h f x + l h*f x := by
      funext x; simp only [delta,map_add]; ring
    rw [e]
    exact plus (ih (a:=a+l h) (hf h)) (scale (l h) hf)

/-- A common list of linear parts with two choices of constant term. -/
structure Factor (V K : Type*) [AddCommMonoid V] [CommRing K] where
  linear : V →+ K
  a : K
  b : K

def product (right : Bool) : List (Factor V K) → V → K
  | [], _ => 1
  | q::qs, x => (q.linear x + (if right then q.b else q.a)) * product right qs x

theorem above (side : Bool) (fs : List (Factor V K)) :
    vanishes (fs.length+1) (product side fs) := by
  induction fs with
  | nil => intro h x; exact sub_self _
  | cons q fs ih => exact affine q.linear _ ih

theorem transfer (fs : List (Factor V K)) :
    vanishes fs.length (fun x => product false fs x - product true fs x) := by
  induction fs with
  | nil => intro x; exact sub_self _
  | cons q fs ih =>
    have e : (fun x => product false (q::fs) x-product true (q::fs) x) =
        fun x => (q.linear x+q.a)*(product false fs x-product true fs x) +
          (q.a-q.b)*product true fs x := by
      funext x; simp only [product, Bool.false_eq_true,if_false,if_true]; ring
    rw [e]
    exact plus (affine q.linear q.a ih) (scale (q.a-q.b) (above true fs))

end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [Field K]

structure Axis (V : Type*) where
  dir : V
  degree : Nat
  special : Nat
  within : special ≤ degree

def order : List (Axis V) → Nat
  | [] => 0
  | a::rest => a.degree + order rest

def test : List (Axis V) → (V → K) → V → K
  | [], f => f
  | a::rest, f => (fwdDiff a.dir)^[a.degree] (test rest f)

/-- On the integer grid there is at most one nonzero value, of amplitude c. -/
def spike : List (Axis V) → (V → K) → V → K → Prop
  | [], f, x, c => f x=c
  | a::rest, f, x, c => ∀ k ≤ a.degree, spike rest f (x+k • a.dir) (if k=a.special then c else 0)

private theorem consume (v : V) (m d : Nat) (f : V → K) (hf : vanishes (m+d) f) :
    vanishes m ((fwdDiff v)^[d] f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fwdDiff v f) (hf v)

private theorem consumes (axes : List (Axis V)) (m : Nat) (f : V → K)
    (hf : vanishes (m+order axes) f) : vanishes m (test axes f) := by
  induction axes generalizing m with
  | nil => exact hf
  | cons a rest ih =>
    apply consume a.dir m a.degree
    apply ih
    simpa only [order,Nat.add_assoc] using hf

def factor (a : Axis V) (K : Type*) [Field K] : K :=
  ((-1 : K)^(a.degree-a.special)) * (a.degree.choose a.special : K)

def amplitude (K : Type*) [Field K] : List (Axis V) → K
  | [] => 1
  | a::rest => factor a K * amplitude K rest

theorem test_spike (axes : List (Axis V)) (f : V → K) (x : V) (c : K) (h : spike axes f x c) :
    test axes f x = amplitude K axes * c := by
  induction axes generalizing x c with
  | nil => simpa only [test,amplitude,one_mul,spike] using h
  | cons a rest ih =>
    change ((fwdDiff a.dir)^[a.degree] (test rest f)) x = _
    rw [fwdDiff_iter_eq_sum_shift]
    rw [Finset.sum_eq_single a.special]
    · rw [ih _ _ (h a.special a.within)]
      simp [factor,amplitude,zsmul_eq_mul,mul_assoc]
    · intro k hk hn
      rw [ih _ _ (h k (by simpa using hk))]
      simp [hn]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr (by have := a.within; omega)))

theorem special_zero (axes : List (Axis V)) (f : V → K) (x : V) (c : K)
    (onlyOne : spike axes f x c) (hf : vanishes (order axes) f)
    (units : amplitude K axes ≠ 0) : c=0 := by
  have hz := consumes axes 0 f (by simpa only [Nat.zero_add] using hf)
  have e := (test_spike axes f x c onlyOne).symm.trans (hz x)
  exact (mul_eq_zero.mp e).resolve_left units

theorem prime_factors {p : Nat} [Fact p.Prime] (axes : List (Axis V))
    (bound : ∀ a ∈ axes, a.degree < p) : amplitude (ZMod p) axes ≠ 0 := by
  induction axes with
  | nil => exact one_ne_zero
  | cons a rest ih =>
    change factor a (ZMod p) * amplitude (ZMod p) rest ≠ 0
    apply mul_ne_zero _ (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hp : p.Prime := Fact.out
    have cop := hp.coprime_choose_of_lt (bound a (List.mem_cons_self)) a.within
    exact fun h => (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i ≤ d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i ≤ d i) → (∀ i ∉ ids, t i=origin i) →
      f t = (@ite _ (agreesOn ids t u) (Classical.propDecidable _) c 0)) :
    spike (axesOf ids d u hu) f origin c := by
  classical
  induction ids generalizing origin c with
  | nil =>
    have eq := values origin (by simp) (by simp)
    simpa [spike,axesOf,agreesOn] using eq
  | cons i rest ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    intro k hk
    let next := origin + k • direction i
    have same (j : I) (hj : j ≠ i) : next j=origin j := by simp [next, direction, hj]
    have selected : next i=k := by simp [next,direction, fresh i List.mem_cons_self]
    apply ih nd' next (if k=u i then c else 0)
    · intro j hj
      rw [same j (by intro e; exact away (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem i hj)
    · intro t small outside
      have index : t i=k := (outside i away).trans selected
      have within : ∀ j ∈ i::rest, t j ≤ d j := by
        intro j h
        rcases List.mem_cons.mp h with rfl|later
        · exact index ▸ hk
        · exact small j later
      have agree : ∀ j ∉ i::rest, t j=origin j := by
        intro j hj
        have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hr : j ∉ rest := fun m => hj (List.mem_cons_of_mem i m)
        exact (outside j hr).trans (same j ne)
      rw [values t within agree]
      by_cases ek : k=u i <;> by_cases tail : agreesOn rest t u
      all_goals simp_all [agreesOn]

theorem box_nonzero {p : Nat} [Fact p.Prime] (ids : List I) (nd : ids.Nodup)
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) (bound : ∀ i, d i < p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i ≤ d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
    (kill : vanishes (ids.map d).sum f) : c=0 := by
  classical
  let axes := axesOf ids d u hu
  apply special_zero axes f 0 c
  · apply box_spike ids nd d u hu f 0 c (by simp)
    intro t within _
    have eq : agreesOn ids t u ↔ t=u := ⟨fun h => funext (fun i => h i (full i)),by rintro rfl; simp [agreesOn]⟩
    simpa only [eq] using values t (fun i => within i (full i))
  · simpa only [axes,box_order] using kill
  · apply prime_factors
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bound i

end ShufflePrime.Difference

namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width ≤ b.start ∨ b.start+b.width < a.start

def volume (ts : List Tile) : Nat := (ts.map Tile.width).sum

def covers : List Tile → Finset Nat
  | [] => ∅
  | a::ts => Finset.Ico a.start (a.start+a.width) ∪ covers ts

theorem mem_covers (ts : List Tile) (k : Nat) :
    k ∈ covers ts ↔ ∃ a ∈ ts, a.start ≤ k ∧ k < a.start+a.width := by
  induction ts with
  | nil => simp [covers]
  | cons a ts ih =>
    simp only [covers,Finset.mem_union,Finset.mem_Ico,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,eq⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,eq⟩
    · rintro ⟨b,rfl|hb,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨b,hb,eq⟩

private theorem card (ts : List Tile) (h : ts.Pairwise separated) : (covers ts).card = volume ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have ds : Disjoint (Finset.Ico a.start (a.start+a.width)) (covers ts) := by
      apply Finset.disjoint_left.mpr
      intro k hk hrest
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
      obtain ⟨b,hb,lo,hi⟩ := (mem_covers ts k).mp hrest
      rcases hh.1 b hb with h|h <;> omega
    rw [covers,Finset.card_union_of_disjoint ds,ih hh.2,Nat.card_Ico]
    simp [volume]

def aligned : Nat → List Tile → Prop
  | _, [] => True
  | lo, a::ts => a.start=lo ∧ aligned (lo+a.width) ts

theorem unique (ts : List Tile) (lo : Nat) (h : ts.Pairwise separated)
    (pos : ∀ a ∈ ts, 0 < a.width)
    (fits : ∀ a ∈ ts, lo ≤ a.start ∧ a.start+a.width ≤ lo+volume ts) : aligned lo ts := by
  induction ts generalizing lo with
  | nil => trivial
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have cover : covers (a::ts) = Finset.Ico lo (lo+volume (a::ts)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp hk
        have := fits b hb
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [card _ h,Nat.card_Ico]; omega
    have headFit := fits a List.mem_cons_self
    have start : a.start=lo := by
      by_contra ne
      have e : a.start-1 ∈ covers (a::ts) := by
        rw [cover]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp e
      rcases List.mem_cons.mp hb with eq|later
      · subst b; omega
      · rcases hh.1 b later with z|z <;> omega
    refine ⟨start,ih (lo+a.width) hh.2 (fun b hb => pos b (List.mem_cons_of_mem a hb)) ?_⟩
    intro b hb
    have input := fits b (List.mem_cons_of_mem a hb)
    have width : volume (a::ts) = a.width+volume ts := rfl
    rcases hh.1 b hb with first|second
    · constructor <;> omega
    · omega

end ShufflePrime.Tiles

namespace ShufflePrime.Layout
variable {I : Type*} [DecidableEq I]

def total (w : I→Nat) (ids : List I) := (ids.map w).sum

def before (w : I→Nat) : List I → I → Nat
  | [], _ => 0
  | i::ids, j => if j=i then 0 else w i+before w ids j

def tiles (w t : I→Nat) (ids : List I) : List Tiles.Tile :=
  ids.map fun i => ⟨t i,w i⟩

theorem bound (w : I→Nat) (ids : List I) (i : I) (hi : i∈ids) :
    before w ids i + w i ≤ total w ids := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with eq|later
    · subst i; simp [before,total]
    · by_cases eq : i=j
      · subst i; simp [before,total]
      · rw [before,if_neg eq]
        have z := ih later
        change _ ≤ w j+total w ids
        omega

theorem aligned_iff (w t : I→Nat) (ids : List I) (nd : ids.Nodup) (lo : Nat) :
    Tiles.aligned lo (tiles w t ids) ↔ ∀ i ∈ ids, t i=lo+before w ids i := by
  induction ids generalizing lo with
  | nil => simp [tiles,Tiles.aligned]
  | cons i ids ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    change (t i=lo ∧ Tiles.aligned (lo+w i) (tiles w t ids)) ↔ _
    rw [ih nd' (lo+w i)]
    simp only [List.forall_mem_cons, before,if_pos rfl,Nat.add_zero]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj

theorem aligned_sep (ts : List Tiles.Tile) (lo : Nat) (h : Tiles.aligned lo ts) :
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo ≤ a.start := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨eq,tail⟩ := h
    obtain ⟨pairs,lower⟩ := ih _ tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro b hb; exact Or.inl (eq ▸ lower b hb)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|later
      · omega
      · have := lower b later; omega

theorem numbered (w t : I→Nat) (ids : List I) (nd : ids.Nodup)
    (pos : ∀ i ∈ ids, 0 < w i) (fit : ∀ i ∈ ids, t i+w i ≤ total w ids) :
    (tiles w t ids).Pairwise Tiles.separated ↔ ∀ i∈ids, t i=before w ids i := by
  have aligned := aligned_iff w t ids nd 0
  simp only [Nat.zero_add] at aligned
  constructor
  · intro pairs
    apply aligned.mp
    apply Tiles.unique _ _ pairs
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact pos i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      refine ⟨Nat.zero_le _,?_⟩
      simpa [Tiles.volume,tiles,total,Function.comp_def] using fit i hi
  · intro h
    exact (aligned_sep _ _ (aligned.mpr h)).1

end ShufflePrime.Layout

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

def form (i j : I) : (I → Nat) →+ ZMod p where
  toFun x := (x j : ZMod p) - (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp; ring

def block (w : I → Nat) (bad : I → I → List (ZMod p)) (i j : I) :
    List (Factor (I→Nat) (ZMod p)) :=
  (List.range (w i + w j)).map (fun (k : Nat) => ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-k⟩)

def factors (w : I → Nat) (bad : I → I → List (ZMod p)) : List I → List (Factor (I→Nat) (ZMod p))
  | [] => []
  | i::ids => (ids.flatMap (block w bad i)) ++ factors w bad ids

private theorem length_first (w : I→Nat) (bad : I → I → List (ZMod p)) (i : I) (ids : List I) :
    (ids.flatMap (block w bad i)).length = ids.length*w i + total w ids := by
  induction ids with
  | nil => simp [total]
  | cons j ids ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,block,List.length_map,List.length_range]
    change _ = (ids.length+1)*w i + (w j+total w ids)
    ring

private theorem length_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length + total w ids = ids.length * total w ids := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    rw [factors,List.length_append,length_first]
    change ids.length*w i+total w ids + (factors w bad ids).length + (w i+total w ids) =
      (ids.length+1)*(w i+total w ids)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,← ih]
    omega

private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    specialize ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
    have hi := hs i List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ + (w i + total w ids) = _
    omega

theorem number_of_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length = (ids.map (fun i => total w ids - w i)).sum := by
  apply Nat.add_right_cancel (m:=total w ids)
  rw [length_factors, degree_sum]
  intro i hi; have h := bound w ids i hi; omega

def evalFactor (right : Bool) (x : I→Nat) (q : Factor (I→Nat) (ZMod p)) :=
  q.linear x + if right then q.b else q.a

private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k < w i+w j, (form (p:=p) i j x +
        (if right then (w j : ZMod p)-k else -((bad i j)[k]?.getD 0)))≠0) := by
  rw [nonzero_product]
  induction ids with
  | nil => simp [factors]
  | cons i ids ih =>
    simp only [factors,List.forall_mem_append,List.pairwise_cons]
    rw [← ih]
    apply and_congr_left
    intro _
    constructor
    · intro h j hj k hk
      apply h ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-(k : ZMod p)⟩
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
    · intro h q hq
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact h j hj k (List.mem_range.mp hk)

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj ≤ S) (ha : ti+wi ≤ S)
    (hk : k < wi+wj) (hs : S < p) :
    ((tj : ZMod p) - ti + ((wj : ZMod p) - k) = 0) ↔ tj+wj=ti+k := by
  let z : Int := (tj : Int) - ti + (wj-k)
  have equiv : ((tj : ZMod p) - ti + ((wj : ZMod p)-k)=0) ↔ (z : ZMod p)=0 := by simp [z]
  rw [equiv,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro div
    have small : |z| < (p : Int) := by rw [abs_lt]; dsimp [z]; omega
    have := Int.eq_zero_of_abs_lt_dvd div small
    dsimp [z] at this; omega
  · intro eq
    have ez : z=0 := by dsimp [z]; omega
    simp [ez]

theorem auxiliary_iff (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I)
    (hs : total w ids < p) (fit : ∀ i ∈ ids, x i+w i ≤ total w ids) :
    product true (factors w bad ids) x ≠ 0 ↔ (tiles w x ids).Pairwise Tiles.separated := by
  rw [blocks_iff,tiles,List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro i j hi hj
  change (∀ k < w i + w j, (form (p:=p) i j x + ((w j : ZMod p)-(k:ZMod p)))≠0) ↔
    x i+w i ≤ x j ∨ x j+w j < x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k < w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

theorem exists_eval (ids : List I) (nd : ids.Nodup) (full : ∀ i, i ∈ ids)
    (w : I→Nat) (pos : ∀ i, 0 < w i) (hs : total w ids < p) (bad : I→I→List (ZMod p)) :
    ∃ t : I→Nat, product false (factors w bad ids) t ≠ 0 := by
  classical
  let S := total w ids
  let d := fun i => S-w i
  let u := before w ids
  let F := factors w bad ids
  have hfit (i : I) : u i+w i ≤ S := bound w ids i (full i)
  have hu (i : I) : u i ≤ d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i < p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i ≤ d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i ≤ total w ids := by
      have h := small i; have := hfit i; change t i ≤ total w ids-w i at h
      change u i+w i ≤ total w ids at this; omega
    rw [show F=factors w bad ids by rfl,auxiliary_iff t w bad ids hs fits,
      numbered w t ids nd (fun i _ => pos i) fits]
    exact ⟨fun h => funext (fun i => h i (full i)), by rintro rfl; intro i _; rfl⟩
  have anchor := (unique u hu).mpr rfl
  by_contra! allzero
  have grade : vanishes (ids.map d).sum (fun x => product false F x-product true F x) := by
    rw [show (ids.map d).sum=F.length from (number_of_factors w bad ids).symm]
    exact transfer F
  have out := box_nonzero ids nd full d u hu hb
    (fun x => product false F x-product true F x) (-product true F u) (by
      intro t small
      rw [show product false F t=0 from allzero t,zero_sub]
      by_cases e : t=u
      · simp [e]
      · have off : product true F t=0 := by
          by_contra hn; exact e ((unique t small).mp hn)
        simp [e,off]) grade
  exact anchor (neg_eq_zero.mp out)

noncomputable def differences (R : I → Finset (ZMod p)) (i j : I) :=
  (R i).toList.flatMap fun a => (R j).toList.map (fun b => a-b)

private theorem length_diffs (R : I → Finset (ZMod p)) (i j : I) :
    (differences R i j).length = (R i).card * (R j).card := by
  simp [differences,List.length_flatMap]

private theorem has_diff (R : I → Finset (ZMod p)) {i j : I} {a b : ZMod p}
    (ha : a∈R i) (hb : b∈R j) : a-b∈differences R i j := by
  exact List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr ha,List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩⟩

theorem pack (ids : List I) (nd : ids.Nodup) (full : ∀ i, i∈ids)
    (R : I → Finset (ZMod p)) (w : I→Nat) (pos : ∀ i, 0 < w i)
    (hs : total w ids < p) (enough : ∀ i j, i≠j → (R i).card * (R j).card ≤ w i + w j) :
    ∃ t : I → ZMod p, ∀ i j, i≠j → ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j := by
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos hs (differences R)
  let t : I → ZMod p := fun i => x i
  let clean := fun i j => ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j
  have pairs : ids.Pairwise clean := by
    have h := (blocks_iff false x w (differences R) ids).mp hx
    apply List.Pairwise.imp₂ _ h nd
    intro i j all ne a ha b hb clash
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (has_diff R ha hb)
    have le : k < w i+w j := hk.trans_le ((length_diffs R i j) ▸ enough i j ne)
    have hit := all k le
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at hit
    apply hit
    change (t j-t i) + -(differences R i j)[k] = 0
    rw [e]
    have eq : t j-t i = a-b := by
      apply (sub_eq_sub_iff_add_eq_add).2
      calc
        t j + b = b+t j := add_comm _ _
        _ = a+t i := clash.symm
    rw [eq,add_neg_cancel]
  refine ⟨t,?_⟩
  intro i j ne
  letI : Std.Symm clean := ⟨fun _ _ h b hb a ha => (h a ha b hb).symm⟩
  exact pairs.forall (full i) (full j) ne

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0 < w i) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let ids := (univ : Finset I).toList
  let bad (i j : I) := (D i j).toList
  have nd : ids.Nodup := nodup_toList _
  have full (i : I) : i∈ids := by simp [ids]
  have total : Layout.total w ids = ∑i,w i := by
    rw [Layout.total,←List.sum_toFinset _ nd]; simp [ids]
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos (total ▸ room) bad
  let t (i : I) : ZMod p := x i
  let clean (i j : I) := t j-t i∉D i j
  have pairs : ids.Pairwise clean := by
    apply List.Pairwise.imp₂ _ ((blocks_iff false x w bad ids).mp hx) nd
    intro i j all ne hit
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (show t j-t i∈bad i j from mem_toList.mpr hit)
    have cap : (bad i j).length ≤ w i+w j := by simpa [bad] using cost i j ne
    have avoid := all k (hk.trans_le cap)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at avoid
    apply avoid
    change (t j-t i) + -(bad i j)[k] = 0
    rw [e,add_neg_cancel]
  refine ⟨t,?_⟩
  let _ : Std.Symm clean := ⟨fun i j ok clash=> ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=> pairs.forall (full i) (full j) ne

/-- Zero-weight vertices do not constrain each other. Each excludes at most
the total positive weight when it is added after the positive vertices. -/
private theorem free (w : I→ℕ) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0 < w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0 < w i) w
    dsimp only [P]
    rw [←eq]
    exact Nat.le_add_right _ _
  obtain ⟨t,ok⟩ := free_pos (fun j:P=> w j.val) (fun j=> j.property) (mass.trans_lt room)
    (fun a b:P=> D a.val b.val) (fun i j ne=> cost _ _ (fun eq=> ne (Subtype.ext eq)))
    (fun i j=> rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=> t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=> by have := j.property; rw [eq,z] at this; omega
      exact card_image_le.trans (by simpa [z] using cost _ _ ne)
    obtain ⟨x,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (ban i).card < (univ : Finset (ZMod p)).card by simpa only [card_univ,ZMod.card] using cnt.trans_lt (mass.trans_lt room))
    exact ⟨x,no⟩
  let u (i : I) : ZMod p := if hp:0 < w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0 < w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0 < w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0 < w i) (hj : ¬0 < w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0 < w i <;> by_cases hj : 0 < w j
  · rw [atP i hi,atP j hj]
    exact ok _ _ (fun eq=> ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=> cross j i hj hi (by simpa using rev i j _ hit)
  · have lim := cost i j ne
    have zero : D i j=∅ := card_eq_zero.mp (by omega)
    simp [zero]

/-- A forbidden set for an individual offset is a difference constraint with
one extra vertex. Give that vertex all spare weight and then place it at zero. -/
private theorem lists_symm (w : I→ℕ) (B : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (one : ∀i,(B i).card+((∑j,w j)-w i) < p)
    (two : ∀i j,i≠j→(D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p,(∀i,t i∉B i) ∧ ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let m := p-1-(∑i,w i)
  let W : Option I→ℕ := fun i => i.elim m w
  let F : Option I→Option I→Finset (ZMod p)
    | none, none => ∅
    | none, some i => B i
    | some i, none => (B i).image Neg.neg
    | some i, some j => D i j
  have budget : (∑i,W i) < p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i) < p
    dsimp [m]; omega
  have unary (i : I) : (B i).card ≤ m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=> Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card ≤ W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card ≤ w i+m
        exact card_image_le.trans (by simpa only [Nat.add_comm] using unary i)
      | some j => exact two i j (fun eq=> ne (congrArg some eq))
  have swap (i j : Option I) (x : ZMod p) (hx:x∈F i j) : -x∈F j i := by
    cases i with
    | none =>
      cases j with
      | none => exact (notMem_empty _ hx).elim
      | some j => exact mem_image_of_mem _ hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [F] using hy
      | some j => exact rev i j _ hx
  obtain ⟨t,ok⟩ := free W budget F cap swap
  refine ⟨fun i=> t (some i)-t none,fun i=> ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=> ne (Option.some.inj eq))

/-- Prime packing with arbitrary allowed lists and pairwise forbidden differences.
Only the listed orientation i < j is constrained. Zero weights and empty families are allowed. -/
theorem forbidden_lists [LinearOrder I] (w : I→ℕ) (L : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card ≤ w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card ≤ w i+w j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [F,lt] using pairs i j lt
    · simp only [F,if_neg gt.not_gt,if_pos gt]
      exact card_image_le.trans (by simpa only [Nat.add_comm] using pairs j i gt)
  have rev (i j : I) (x : ZMod p) (hx : x∈F i j) : -x∈F j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp only [F,if_pos lt,if_neg lt.not_gt] at hx ⊢
      exact mem_image_of_mem _ hx
    · simp [F] at hx
    · simp only [F,if_pos gt,if_neg gt.not_gt] at hx ⊢
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i) < p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=> by simpa using allowed i,fun i j lt=> by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing

namespace ToroidalPrimeFibers
open Finset ToroidalThreeHorizontal

variable (L p : ℕ) [NeZero L] [Fact (Nat.Prime p)]
abbrev Board (L p : ℕ) := Fin (L*p)

def residue (x : Board L p) : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
def field (x : Board L p) : ZMod p := (x.val/L : ℕ)
def lift (t : ZMod p) : Board L p := ⟨L*t.val,Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (NeZero.pos L)⟩
def layer (A : Finset (Board L p)) (r : Fin L) := A.filter (fun x=> residue L p x=r)
def counts (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).card
def dot (a b : Fin L→ℕ) := ∑r,a r*b r

theorem lift_coords (x : Board L p) (t : ZMod p) :
    residue L p (x+lift L p t)=residue L p x ∧ field L p (x+lift L p t)=field L p x+t := by
  constructor
  · apply Fin.ext
    change ((x.val+L*t.val)%(L*p))%L=x.val%L
    rw [Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left]
  · change (((x.val+L*t.val)%(L*p)/L : ℕ) : ZMod p)=(x.val/L : ℕ)+t
    rw [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (NeZero.pos L),ZMod.natCast_mod,
      Nat.cast_add,ZMod.natCast_zmod_val]

theorem counts_fixed (A : Finset (Board L p)) (t : ZMod p) :
    counts L p (shift A (lift L p t))=counts L p A := by
  funext r
  have eq : layer L p (shift A (lift L p t)) r=shift (layer L p A r) (lift L p t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨az,rz⟩ := mem_filter.mp hz
      obtain ⟨x,hx,e⟩ := mem_map.mp az
      change x+lift L p t=z at e
      refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,e⟩
      exact (lift_coords L p x t).1.symm.trans (e.symm ▸ rz)
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_map.mp hz
      change x+lift L p t=z at e
      refine mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,?_⟩
      exact e ▸ (lift_coords L p x t).1.trans (mem_filter.mp hx).2
  unfold counts
  rw [eq]
  exact card_map _

private def bad (A B : Fin L→Finset (ZMod p)) :=
  univ.biUnion (fun r=>(A r ×ˢ B r).image (fun z=> z.1-z.2))

omit [NeZero L] in
private theorem cost (A B : Fin L→Finset (ZMod p)) :
    (bad L p A B).card≤∑r,(A r).card*(B r).card := by
  exact card_biUnion_le.trans (sum_le_sum (fun r _=> card_image_le.trans_eq (card_product ..)))

omit [NeZero L] in
private theorem clash {A B : Fin L→Finset (ZMod p)} (r : Fin L) {a b : ZMod p}
    (ha:a∈A r) (hb:b∈B r) : a-b∈bad L p A B :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:ZMod p×ZMod p=> z.1-z.2)
    (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A r ×ˢ B r)⟩

/-- Independently weighted rows on prime fibers. The allowed shifts are all
multiples of L, so each row keeps all its residue counts. -/
theorem weighted_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (w : I→ℕ)
    (room : (∑i∈ids,w i) < p)
    (available : ∀i∈ids,dot L (counts L p occupied) (counts L p (R i)) +
      ((∑j∈ids,w j)-w i) < p)
    (pair : ∀i∈ids,∀j∈ids,i < j → dot L (counts L p (R i)) (counts L p (R j)) ≤ w i+w j) :
    ∃h:I→Board L p, (∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=counts L p (R i) := by
  classical
  let S (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).image (field L p)
  have charge (A B : Finset (Board L p)) :
      (bad L p (S A) (S B)).card ≤ dot L (counts L p A) (counts L p B) :=
    (cost L p _ _).trans (sum_le_sum (fun r _=> Nat.mul_le_mul card_image_le card_image_le))
  let allowed (i : ids) := (bad L p (S occupied) (S (R i.val)))ᶜ
  have total : (∑i:ids,w i.val)=∑i∈ids,w i := Finset.sum_coe_sort ids w
  have enough (i : ids) : (∑j:ids,w j.val)-w i.val<(allowed i).card := by
    rw [total,show (allowed i).card=p-(bad L p (S occupied) (S (R i.val))).card by
      simp [allowed,card_compl,ZMod.card]]
    have := charge occupied (R i.val)
    have := available i.val i.property
    omega
  have rel (i j : ids) (lt : i < j) : (bad L p (S (R i.val)) (S (R j.val))).card ≤ w i.val+w j.val :=
    (charge _ _).trans (pair i.val i.property j.val j.property lt)
  obtain ⟨t,on,apart⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun i:ids=> w i.val) allowed
    (fun i j=> bad L p (S (R i.val)) (S (R j.val))) (total ▸ room) enough rel
  let h (i : I) := if hi:i∈ids then lift L p (t ⟨i,hi⟩) else 0
  have mv (i : ids) : h i.val=lift L p (t i) := by simp [h,i.property]
  have seen (i : ids) (z : Board L p) (hz:z∈shift (R i.val) (h i.val)) :
      field L p z-t i∈S (R i.val) (residue L p z) := by
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h i.val=z at e
    rw [←e,mv,(lift_coords L p x (t i)).1,(lift_coords L p x (t i)).2,add_sub_cancel_right]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have sep (i j : ids) (lt:i < j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
    refine disjoint_left.mpr (fun z hi hj=>?_)
    have hit := clash L p (residue L p z) (seen i z hi) (seen j z hj)
    apply apart i j lt
    convert hit using 1; abel
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    let a : ids := ⟨i,hi⟩
    apply disjoint_left.mpr
    intro z old here
    have hit := clash L p (A:=S occupied) (residue L p z)
      (mem_image_of_mem (field L p) (mem_filter.mpr ⟨old,rfl⟩)) (seen a z here)
    apply mem_compl.mp (on a)
    convert hit using 1; abel
  · intro i hi j hj ne
    let a : ids := ⟨i,hi⟩
    let b : ids := ⟨j,hj⟩
    rcases lt_or_gt_of_ne (show a≠b from fun e=> ne (congrArg Subtype.val e)) with lt|gt
    · exact sep a b lt
    · exact (sep b a gt).symm
  · intro i hi
    rw [mv ⟨i,hi⟩,counts_fixed]

/-- Equal oriented counts give the constant-weight batch test. For a singleton,
the pair bound is vacuous and the row can be assigned weight zero. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (R i)=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w)
    (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  have fee : dot L (counts L p occupied) t=dot L t (counts L p occupied) := by
    unfold dot
    apply sum_congr rfl
    intro r _
    exact Nat.mul_comm _ _
  have total : (∑_j∈ids,w)=ids.card*w := by simp
  have avail (i) (hi:i∈ids) : dot L (counts L p occupied) (counts L p (R i))+
      ((∑_j∈ids,w)-w) < p := by
    rw [shape i hi,fee,total]
    simpa only [Nat.sub_mul,Nat.one_mul] using available
  have pair (i) (hi:i∈ids) (j) (hj:j∈ids) (lt:i < j) :
      dot L (counts L p (R i)) (counts L p (R j)) ≤ w+w := by
    have two := card_le_card (show {i,j}⊆ids from insert_subset hi (singleton_subset_iff.mpr hj))
    rw [card_pair lt.ne] at two
    rw [shape i hi,shape j hj,←two_mul]
    exact factor.resolve_left (by omega)
  obtain ⟨h,away,apart,size⟩ := weighted_batch L p R ids occupied (fun _=> w)
    (by simpa only [total] using room) avail pair
  exact ⟨h,away,apart,fun i hi=>(size i hi).trans (shape i hi)⟩

private theorem double_shift (A : Finset (Board L p)) (x y : Board L p) :
    shift (shift A x) y=shift A (x+y) := by
  ext z
  simp only [shift,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addRight]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(add_assoc ..).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+x,⟨u,hu,rfl⟩,add_assoc ..⟩

/-- An independent preliminary translation can orient each row before the
equal-vector prime-fiber bound is applied. -/
theorem oriented_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (o : I→Board L p) (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (shift (R i) (o i))=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w) (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=> shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=> o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

/-- A difference set of size at most s+1 from two s-point sets, for s ≥ 3,
forces the ambient group to have a subgroup of order s or s+1. -/
theorem subgroup_order [Fintype K] {P Q : Finset K} {s : ℕ} (hp : P.card=s) (hq : Q.card=s)
    (hs : 3 ≤ s) (small : (diff P Q).card ≤ s+1) :
    ∃ h : ℕ, h ∣ Fintype.card K ∧ s ≤ h ∧ h ≤ s+1 := by
  obtain ⟨H,_,lower,total⟩ := difference_subgroup_budget (u:=s-1) hp hq (by omega) (by omega) (by omega) small
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K)] at dvd
  refine ⟨Nat.card H,dvd,lower,?_⟩
  by_contra! bad
  have upper := (Nat.mul_le_mul_right (s-1) (by omega : s+2 ≤ Nat.card H)).trans total
  have add := Nat.sub_add_cancel (show 1 ≤ s by omega)
  nlinarith only [upper,congrArg (fun a : ℕ => a*s) add,add,hs]

/-- The three growth cases used in the side-35 packing proof. -/
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd

end ToroidalSide35Difference

namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

/-- Pack repeated copies of one pair together with pairs of arbitrary differences. -/
theorem mixed_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (length : 3*(old.card+todo.card) ≤ Fintype.card K)
    (space : 2*old.card+4*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨Z,cz,sep⟩ := reserve (b-a) _ length
  obtain ⟨h,_,works⟩ := replace_pairs R a b old todo split same pairs ∅ Z cz sep
    (by simp) (by simp only [card_empty,cz]; omega)
  exact ⟨h,works⟩

end ToroidalReservedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalSparseSupport
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def localCost (S : I→Finset V) (rest : Finset I) (i : I) :=
  ∑q∈S i,(rest.filter (fun j=> q∈S j)).card

def peelable (S : I→Finset V) (s : Finset I) : Prop :=
  ∀u⊆s,u.Nonempty→∃i∈u,localCost S (u.erase i) i ≤ 2

/-- A row with at most two remaining overlap constraints can always choose
one of three colors. The constraints may depend on the site of the overlap. -/
theorem labels (S : I→Finset V) (f : I→V→ZMod 3) (s : Finset I) (peel : peelable S s) :
    ∃k:I→ZMod 3,∀i∈s,∀j∈s,i≠j→∀q∈S i,q∈S j→f i q+k i≠f j q+k j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty:s=∅
    · subst s; exact ⟨0,by simp⟩
    obtain ⟨i,hi,small⟩:=peel s (Subset.rfl) (nonempty_iff_ne_empty.mpr empty)
    let u:=s.erase i
    have sub:u⊆s:=erase_subset ..
    obtain ⟨k,ok⟩:=ih u (erase_ssubset hi) (fun t ts=> peel t (ts.trans sub))
    let bad := fun q=>(u.filter (fun j=> q∈S j)).image (fun j=> f j q+k j-f i q)
    have lim : ((S i).biUnion bad).card < (univ : Finset (ZMod 3)).card := by
      rw [card_univ,ZMod.card]
      apply card_biUnion_le.trans_lt
      apply lt_of_le_of_lt (sum_le_sum (fun q _=> show (bad q).card≤(u.filter (fun j=> q∈S j)).card from card_image_le))
      exact lt_of_le_of_lt small (by decide)
    obtain ⟨v,_,free⟩:=exists_mem_notMem_of_card_lt_card lim
    have safe (j) (hj:j∈u) (q) (qi:q∈S i) (qj:q∈S j) : f i q+v≠f j q+k j := by
      intro eq
      apply free
      apply mem_biUnion.mpr
      exact ⟨q,qi,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,qj⟩,by rw [←eq];abel⟩⟩
    refine ⟨Function.update k i v,?_⟩
    intro j hj l hl jl q qj ql
    by_cases ji:j=i
    · subst j;have li:=Ne.symm jl
      simpa [li] using safe l (mem_erase.mpr ⟨li,hl⟩) q qj ql
    by_cases li:l=i
    · subst l;simpa [ji] using (safe j (mem_erase.mpr ⟨ji,hj⟩) q ql qj).symm
    simpa [ji,li] using ok j (mem_erase.mpr ⟨ji,hj⟩) l (mem_erase.mpr ⟨li,hl⟩) jl q qj ql

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m]
abbrev K (m : ℕ) := Fin (m*3)
def support (R : Finset (K m)) := R.image (residue m 3)

theorem physical (R : I→Finset (K m)) (s : Finset I)
    (thin : ∀i∈s,Set.InjOn (residue m 3) (R i:Set (K m)))
    (peel : peelable (fun i=> support (R i)) s) :
    ∃k:I→ZMod 3,∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (lift m 3 (k i))) (shift (R j) (lift m 3 (k j))) := by
  classical
  let chooseMark := fun i q=> if e:∃z∈R i,residue m 3 z=q then e.choose else 0
  let f := fun i q=> field m 3 (chooseMark i q)
  have atMark (i) (hi:i∈s) (z) (hz:z∈R i) : f i (residue m 3 z)=field m 3 z := by
    have e : ∃w∈R i,residue m 3 w=residue m 3 z := ⟨z,hz,rfl⟩
    have h := thin i hi e.choose_spec.1 hz e.choose_spec.2
    simp [f,chooseMark,e,h]
  obtain ⟨k,ok⟩:=labels (fun i=> support (R i)) f s peel
  refine ⟨k,?_⟩
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,e⟩:=mem_map.mp hz
  obtain ⟨b,hb,e'⟩:=mem_map.mp hz'
  change a+lift m 3 (k i)=z at e
  change b+lift m 3 (k j)=z at e'
  have same:=congrArg (residue m 3) (e.trans e'.symm)
  have eq:=congrArg (field m 3) (e.trans e'.symm)
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at eq
  have no:=ok i hi j hj ij (residue m 3 a) (mem_image_of_mem _ ha) (same.symm ▸ mem_image_of_mem _ hb)
  rw [atMark i hi a ha,same,atMark j hj b hb] at no
  exact no eq
end ToroidalSparseSupport

namespace ToroidalPairDegree
open Finset
variable {I V : Type*} [DecidableEq V]

def deg (s : Finset I) (a b : I→V) (r : V) : ℕ :=
  (s.filter (fun i=> a i=r ∨ b i=r)).card

theorem deg_mono {s t : Finset I} (st:s⊆t) (a b : I→V) (r : V) :
    deg s a b r ≤ deg t a b r := card_le_card (filter_subset_filter _ st)

theorem deg_erase [DecidableEq I] (s : Finset I) (a b : I→V) (r : V) (i : I) :
    deg (s.erase i) a b r=deg s a b r-(if i∈s ∧ (a i=r ∨ b i=r) then 1 else 0) := by
  classical
  have h : (s.erase i).filter (fun j=> a j=r ∨ b j=r)=(s.filter (fun j=> a j=r ∨ b j=r)).erase i := by
    ext j
    simp only [mem_filter,mem_erase];tauto
  unfold deg
  rw [h]
  by_cases mem : i∈s ∧ (a i=r ∨ b i=r)
  · rw [card_erase_of_mem (mem_filter.mpr mem),if_pos mem]
  · rw [erase_eq_of_notMem (fun hi=> mem (mem_filter.mp hi)),if_neg mem,Nat.sub_zero]

/-- In a loop-free multigraph with all degrees at most two except one vertex
of degree at most three, some edge has endpoint-degree sum at most four. -/
theorem exists_light (s : Finset I) (a b : I→V) (q : V)
    (loopFree : ∀i∈s,a i≠b i) (hub : deg s a b q ≤ 3)
    (low : ∀r,r≠q→deg s a b r ≤ 2) (nonempty : s.Nonempty) :
    ∃i∈s,deg s a b (a i)+deg s a b (b i) ≤ 4 := by
  classical
  by_contra! high
  have touches (i : I) (hi:i∈s) : a i=q ∨ b i=q := by
    by_contra! away
    have da:=low _ away.1
    have db:=low _ away.2
    have sum:=high i hi
    omega
  have hcard : deg s a b q=s.card := by
    rw [deg,filter_eq_self.mpr touches]
  let other (i : I) := if a i=q then b i else a i
  have endpoints (i : I) (hi:i∈s) :
      (a i=q ∧ b i=other i) ∨ (b i=q ∧ a i=other i) := by
    by_cases eq:a i=q
    · exact Or.inl ⟨eq,by simp [other,eq]⟩
    · exact Or.inr ⟨(touches i hi).resolve_left eq,by simp [other,eq]⟩
  have diff (i : I) (hi:i∈s) : other i≠q := by
    obtain ⟨al,br⟩|⟨bl,ar⟩:=endpoints i hi
    · exact fun h=> loopFree i hi (al.trans (br.trans h).symm)
    · exact fun h=> loopFree i hi ((ar.trans h).trans bl.symm)
  have sums (i : I) (hi:i∈s) : 4 < deg s a b q+deg s a b (other i) := by
    have span:=high i hi
    rcases endpoints i hi with ⟨al,br⟩|⟨bl,ar⟩
    · simpa only [al,br] using span
    · simpa only [bl,ar,Nat.add_comm] using span
  have twice (i : I) (hi:i∈s) : deg s a b (other i)=2 := by
    have bound:=low _ (diff i hi)
    have sum:=sums i hi
    omega
  have fiber (r : V) (hr:r∈s.image other) :
      (s.filter (fun i=> other i=r)).card=2 := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hr
    rw [←twice j hj]
    unfold deg
    apply congrArg Finset.card
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi,eq⟩
      exact ⟨hi,(endpoints i hi).elim (fun h=> Or.inr (h.2.trans eq)) (fun h=> Or.inl (h.2.trans eq))⟩
    · rintro ⟨hi,hit⟩
      refine ⟨hi,?_⟩
      have outside:=diff j hj
      rcases endpoints i hi with ⟨al,br⟩|⟨bl,ar⟩
      · rcases hit with eq|eq
        · exact (outside (eq.symm.trans al)).elim
        · exact br.symm.trans eq
      · rcases hit with eq|eq
        · exact ar.symm.trans eq
        · exact (outside (eq.symm.trans bl)).elim
  have count := card_eq_sum_card_fiberwise (s:=s) (t:=s.image other) (f:=other)
    (fun i hi=> mem_image_of_mem other hi)
  rw [sum_congr rfl fiber] at count
  simp only [sum_const,nsmul_eq_mul] at count
  obtain ⟨j,hj⟩:=nonempty
  have large:=sums j hj
  have dj:=twice j hj
  omega

end ToroidalPairDegree

namespace ToroidalPairKernel
open Finset ToroidalPrimeFibers ToroidalPairDegree
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m : ℕ) := Fin (m*3)

def Separate (s : Finset I) (A B : I→K m) (k : I→ZMod 3) : Prop :=
  ∀i∈s,∀j∈s,i≠j→∀x∈({A i,B i}:Finset _),∀y∈({A j,B j}:Finset _),
    residue m 3 x=residue m 3 y → field m 3 x+k i≠field m 3 y+k j

private theorem extend_shift (s : Finset I) (A B : I→K m) (i : I) (k : I→ZMod 3)
    (different : ∀j∈s,residue m 3 (A j)≠residue m 3 (B j))
    (small : deg s (fun j=> residue m 3 (A j)) (fun j=> residue m 3 (B j)) (residue m 3 (A i))+
      deg s (fun j=> residue m 3 (A j)) (fun j=> residue m 3 (B j)) (residue m 3 (B i)) ≤ 2) :
    ∃t:ZMod 3,∀j∈s,∀x∈({A i,B i}:Finset _),∀y∈({A j,B j}:Finset _),
      residue m 3 x=residue m 3 y → field m 3 x+t≠field m 3 y+k j := by
  classical
  let a := fun j=> residue m 3 (A j)
  let b := fun j=> residue m 3 (B j)
  let val := fun (r:Fin m) j=> if a j=r then field m 3 (A j) else field m 3 (B j)
  let bad := fun x=>(s.filter (fun j=> a j=residue m 3 x ∨ b j=residue m 3 x)).image
    (fun j=> val (residue m 3 x) j+k j-field m 3 x)
  change deg s a b (residue m 3 (A i))+deg s a b (residue m 3 (B i)) ≤ 2 at small
  have bound (x:K m) : (bad x).card ≤ deg s a b (residue m 3 x) := card_image_le
  have lim : (bad (A i) ∪ bad (B i)).card < (univ : Finset (ZMod 3)).card := by
    rw [card_univ,ZMod.card]
    exact (card_union_le ..).trans_lt (lt_of_le_of_lt (Nat.add_le_add (bound _) (bound _)) (by omega))
  obtain ⟨t,_,free⟩:=exists_mem_notMem_of_card_lt_card lim
  refine ⟨t,fun j hj x hx y hy hit cl=>?_⟩
  have valy : val (residue m 3 x) j=field m 3 y := by
    rcases mem_insert.mp hy with e|e
    · subst y
      simp [val,a,hit]
    · have e' := mem_singleton.mp e
      subst y
      have ne : a j≠residue m 3 x := by simpa [a,hit] using different j hj
      simp [val,ne]
  have mem : t∈bad x := by
    apply mem_image.mpr
    refine ⟨j,mem_filter.mpr ⟨hj,?_⟩,?_⟩
    · rcases mem_insert.mp hy with e|e
      · exact Or.inl (hit.trans (congrArg (residue m 3) e)).symm
      · exact Or.inr (hit.trans (congrArg (residue m 3) (mem_singleton.mp e))).symm
    · rw [valy,←cl]
      abel
  rcases mem_insert.mp hx with e|e
  · exact free (mem_union_left _ (e ▸ mem))
  · exact free (mem_union_right _ ((mem_singleton.mp e) ▸ mem))

/-- The projected graph has at most one vertex of degree three. Each row can
then choose one of the three translations preserving its two residues. -/
theorem pack (s : Finset I) (A B : I→K m) (q : Fin m)
    (different : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (hub : deg s (fun i=> residue m 3 (A i)) (fun i=> residue m 3 (B i)) q ≤ 3)
    (other : ∀r,r≠q→deg s (fun i=> residue m 3 (A i)) (fun i=> residue m 3 (B i)) r ≤ 2) :
    ∃k:I→ZMod 3,Separate s A B k := by
  classical
  let a := fun i=> residue m 3 (A i)
  let b := fun i=> residue m 3 (B i)
  change deg s a b q ≤ 3 at hub
  change ∀r,r≠q→deg s a b r ≤ 2 at other
  change ∀i∈s,a i≠b i at different
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty:s=∅
    · subst s
      exact ⟨0,by simp [Separate]⟩
    obtain ⟨i,hi,light⟩:=exists_light s a b q different hub other (nonempty_iff_ne_empty.mpr empty)
    let u:=s.erase i
    have sub:u⊆s:=erase_subset ..
    have mono (r:Fin m) : deg u a b r ≤ deg s a b r := card_le_card (filter_subset_filter _ sub)
    obtain ⟨old,apart⟩:=ih u (erase_ssubset hi) ((mono q).trans hub) (fun r hr=>(mono r).trans (other r hr))
      (fun j hj=> different j (sub hj))
    have count (r:Fin m) (touch:a i=r ∨ b i=r) : deg s a b r=deg u a b r+1 := by
      have h : insert i u=s := insert_erase hi
      calc
        _ = deg (insert i u) a b r := congrArg (fun z=> deg z a b r) h.symm
        _ = _ := by simp [deg,touch,u,Finset.filter_insert]
    rw [count _ (Or.inl rfl),count _ (Or.inr rfl)] at light
    obtain ⟨t,free⟩:=extend_shift u A B i old (fun j hj=> different j (sub hj)) (by change deg u a b (a i)+deg u a b (b i) ≤ 2;omega)
    let k:=Function.update old i t
    refine ⟨k,?_⟩
    intro j hj l hl ne x hx y hy eq
    by_cases ji:j=i
    · subst j
      have li:l≠i:=Ne.symm ne
      simpa [k,li] using free l (mem_erase.mpr ⟨li,hl⟩) x hx y hy eq
    by_cases li:l=i
    · subst l
      simpa [k,ji] using (free j (mem_erase.mpr ⟨ji,hj⟩) y hy x hx eq.symm).symm
    simpa [k,ji,li] using apart j (mem_erase.mpr ⟨ji,hj⟩) l (mem_erase.mpr ⟨li,hl⟩) ne x hx y hy eq
end ToroidalPairKernel

namespace ToroidalFourPrime
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal

/-- Rotate a row with distinct residues so one specified residue is empty. -/
theorem orient_when_missing {L p : ℕ} [NeZero L] [Fact p.Prime]
    (R : Finset (Fin (L*p))) (cap : R.card < L)
    (cross : Set.InjOn (fun x:Fin (L*p)=> x.val%L) (R:Set (Fin (L*p)))) (m : Fin L) :
    ∃o:Fin (L*p),∀r:Fin L,counts L p (shift R o) r ≤ if r=m then 0 else 1 := by
  classical
  have gap : (R.image (residue L p)).card<(univ:Finset (Fin L)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le cap
  obtain ⟨s,_,absent⟩:=exists_mem_notMem_of_card_lt_card gap
  let u:=m-s
  let o:Fin (L*p):=⟨u.val,u.isLt.trans_le (Nat.le_mul_of_pos_right L (Fact.out : p.Prime).pos)⟩
  have shift_res (x : Fin (L*p)) : residue L p (x+o)=residue L p x+u := by
    apply Fin.ext
    change ((x.val+u.val)%(L*p))%L=(x.val%L+u.val)%L
    rw [Nat.mod_mul_right_mod,Nat.mod_add_mod]
  have pre (r : Fin L) (z : Fin (L*p)) (hz : z∈layer L p (shift R o) r) :
      ∃x∈R,x+o=z ∧ residue L p x+u=r := by
    obtain ⟨hz,er⟩:=mem_filter.mp hz
    obtain ⟨x,hx,eq⟩:=mem_map.mp hz
    change x+o=z at eq
    exact ⟨x,hx,eq,(shift_res x).symm.trans (eq.symm ▸ er)⟩
  refine ⟨o,fun r=>?_⟩
  by_cases hit : r=m
  · subst r
    rw [if_pos rfl]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨x,hx,_,er⟩:=pre m z hz
    have su : s+u=m := by dsimp [u];abel
    exact absent (mem_image.mpr ⟨x,hx,add_right_cancel (er.trans su.symm)⟩)
  · rw [if_neg hit]
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨x,hx,ez,er⟩:=pre r z hz
    obtain ⟨y,hy,ew,es⟩:=pre r w hw
    have eq : residue L p x=residue L p y := add_right_cancel (er.trans es.symm)
    have xy : x=y := cross hx hy (congrArg Fin.val eq)
    rw [←ez,←ew,xy]

theorem orient_missing {p : ℕ} [Fact p.Prime] (R : Finset (Fin (4*p))) (cap : R.card ≤ 3)
    (cross : Set.InjOn (fun x:Fin (4*p)=> x.val%4) (R:Set (Fin (4*p)))) (m : Fin 4) :
    ∃o:Fin (4*p),∀r:Fin 4,counts 4 p (shift R o) r ≤ if r=m then 0 else 1 :=
  orient_when_missing R (by omega) cross m
end ToroidalFourPrime

namespace ToroidalFourPrime
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers

/-- Translation by one changes the sum of a three-point set by three.
The field is not needed: the additive order of 3 in Z/L is L/gcd(L,3). -/
theorem triple_orbit {L : ℕ} [NeZero L] (S : Finset (Fin L)) (sz : S.card=3) :
    L/Nat.gcd L 3≤(univ.image (fun u:Fin L=> shift S u)).card := by
  classical
  let e:=ZMod.finEquiv L
  let v (j : ℕ) := e.symm (j:ZMod L)
  let sumOf (A : Finset (Fin L)) := ∑x∈A,e x
  have moment (j : ℕ) : sumOf (shift S (v j))=sumOf S+j•(3:ZMod L) := by
    unfold sumOf shift
    rw [sum_map]
    change (∑x∈S,e (x+v j))=(∑x∈S,e x)+j•(3:ZMod L)
    simp only [map_add,sum_add_distrib,sum_const,sz,v,e.apply_symm_apply,nsmul_eq_mul]
    ring
  have order : addOrderOf (3:ZMod L)=L/Nat.gcd L 3 := ZMod.addOrderOf_coe 3 (NeZero.ne L)
  apply le_card_of_inj_on_range (fun j=> shift S (v j))
  · intro j _
    exact mem_image.mpr ⟨v j,mem_univ _,rfl⟩
  · intro i hi j hj eq
    have same:=congrArg sumOf eq
    rw [moment,moment] at same
    apply nsmul_injOn_Iio_addOrderOf (x:=(3:ZMod L)) _ _ (add_left_cancel same)
    · change i < addOrderOf (3:ZMod L)
      rwa [order]
    · change j < addOrderOf (3:ZMod L)
      rwa [order]

/-- At each stage fewer rotations are occupied than are available for the new triple. -/
theorem distinct_triple_rotations {I : Type*} [DecidableEq I] {L : ℕ} [NeZero L]
    (A : I→Finset (Fin L)) (C : Finset I) (sz : ∀i∈C,(A i).card=3)
    (cap : C.card ≤ L/Nat.gcd L 3) :
    ∃u:I→Fin L,Set.InjOn (fun i=> shift (A i) (u i)) (C:Set I) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert i C fresh ih =>
    have small : C.card < L/Nat.gcd L 3 := by rw [card_insert_of_notMem fresh] at cap;omega
    obtain ⟨v,inj⟩:=ih (fun j hj=> sz j (mem_insert_of_mem hj)) small.le
    let used:=C.image (fun j=> shift (A j) (v j))
    have space : used.card<(univ.image (fun z:Fin L=> shift (A i) z)).card :=
      (lt_of_le_of_lt card_image_le small).trans_le (triple_orbit (A i) (sz i (mem_insert_self _ _)))
    obtain ⟨B,avail,free⟩:=exists_mem_notMem_of_card_lt_card space
    obtain ⟨b,_,eb⟩:=mem_image.mp avail
    let u:=Function.update v i b
    have other (j:I) (hj:j∈C) : u j=v j := by
      have ne : j≠i := fun eq=> fresh (eq ▸ hj)
      exact Function.update_of_ne ne _ _
    refine ⟨u,?_⟩
    rw [coe_insert,Set.injOn_insert (by simpa using fresh)]
    refine ⟨?_,?_⟩
    · intro j hj k hk eq
      apply inj hj hk
      change shift (A j) (u j)=shift (A k) (u k) at eq
      simpa only [other j hj,other k hk] using eq
    · rintro ⟨j,hj,eq⟩
      apply free
      refine mem_image.mpr ⟨j,hj,?_⟩
      change shift (A j) (u j)=shift (A i) (u i) at eq
      rw [other j hj,show u i=b from Function.update_self ..,eb] at eq
      exact eq

theorem rotation_residue {L p : ℕ} [NeZero L] [Fact p.Prime] (x o : Fin (L*p)) :
    residue L p (x+o)=residue L p x+residue L p o := by
  apply Fin.ext
  change ((x.val+o.val)%(L*p))%L=(x.val%L+o.val%L)%L
  rw [Nat.mod_mul_right_mod,Nat.mod_add_mod,Nat.add_mod_mod]

theorem shifted_image {L p : ℕ} [NeZero L] [Fact p.Prime] (A : Finset (Fin (L*p))) (o : Fin (L*p)) :
    (shift A o).image (residue L p)=shift (A.image (residue L p)) (residue L p o) := by
  ext r
  constructor
  · intro hr
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hr
    obtain ⟨x,hx,eq⟩:=mem_map.mp hz
    change x+o=z at eq
    subst z
    exact mem_map.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,(rotation_residue x o).symm⟩
  · intro hr
    obtain ⟨k,hk,eq⟩:=mem_map.mp hr
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hk
    change residue L p x+residue L p o=r at eq
    exact mem_image.mpr ⟨x+o,mem_map.mpr ⟨x,hx,rfl⟩,(rotation_residue x o).trans eq⟩

theorem rotated_thin {L p : ℕ} [NeZero L] [Fact p.Prime] (A : Finset (Fin (L*p)))
    (cross : Set.InjOn (fun x:Fin (L*p)=> x.val%L) (A:Set (Fin (L*p)))) (o : Fin (L*p)) (r : Fin L) :
    counts L p (shift A o) r ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz,hzr⟩:=mem_filter.mp hz
  obtain ⟨hw,hwr⟩:=mem_filter.mp hw
  obtain ⟨x,hx,ex⟩:=mem_map.mp hz
  obtain ⟨y,hy,ey⟩:=mem_map.mp hw
  change x+o=z at ex
  change y+o=w at ey
  have same : residue L p (x+o)=residue L p (y+o) := by rw [ex,ey,hzr,hwr]
  rw [rotation_residue,rotation_residue] at same
  have eq : x=y := cross hx hy (congrArg Fin.val (add_right_cancel same))
  rw [←ex,←ey,eq]

theorem physical_triple_rotations {I : Type*} [DecidableEq I] {L p : ℕ} [NeZero L] [Fact p.Prime]
    (R : I→Finset (Fin (L*p))) (C : Finset I) (cap : C.card ≤ L/Nat.gcd L 3)
    (cross : ∀i∈C,Set.InjOn (fun x:Fin (L*p)=> x.val%L) (R i : Set (Fin (L*p)))) :
    ∃o:I→Fin (L*p),∀i∈C,∀j∈C,i≠j→(R i).card=3→(R j).card=3→
      (shift (R i) (o i)).image (residue L p)≠(shift (R j) (o j)).image (residue L p) := by
  classical
  let D:=C.filter (fun i=>(R i).card=3)
  let A (i:I) := (R i).image (residue L p)
  have sz (i:I) (hi:i∈D) : (A i).card=3 := by
    obtain ⟨inC,three⟩:=mem_filter.mp hi
    have inj : Set.InjOn (residue L p) (R i : Set (Fin (L*p))) :=
      fun _ hx _ hy eq=> cross i inC hx hy (congrArg Fin.val eq)
    exact (card_image_of_injOn inj).trans three
  obtain ⟨u,separate⟩:=distinct_triple_rotations A D sz ((card_filter_le ..).trans cap)
  let o (i:I) : Fin (L*p):=⟨(u i).val,(u i).isLt.trans_le (Nat.le_mul_of_pos_right L (Fact.out : p.Prime).pos)⟩
  have lift (i:I) : residue L p (o i)=u i := Fin.ext (Nat.mod_eq_of_lt (u i).isLt)
  refine ⟨o,?_⟩
  intro i hi j hj ne si sj eq
  rw [shifted_image,shifted_image,lift,lift] at eq
  exact ne (separate (show i∈D from mem_filter.mpr ⟨hi,si⟩) (show j∈D from mem_filter.mpr ⟨hj,sj⟩) eq)
end ToroidalFourPrime

namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m : ℕ) := Fin (m*3)

def repr (x : Fin m) : K m := ⟨x.val,by have := x.isLt;omega⟩
theorem res_repr (x : Fin m) : residue m 3 (repr x)=x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

/-- Realize an orientation of the two endpoints modulo m by translating the
physical pairs, then separate their positions in each class of three. -/
theorem physical (s : Finset I) (A B : I→K m)
    (distinct : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (x : I→Fin m) (q : Fin m)
    (hub : deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) q ≤ 3)
    (low : ∀r,r≠q→deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) r ≤ 2) :
    ToroidalLinkedPairs.joint (fun i=>({A i,B i}:Finset _)) s := by
  classical
  let v := fun i=> repr (x i-residue m 3 (A i))
  let L := fun i=> A i+v i
  let R := fun i=> B i+v i
  have la : (fun i=> residue m 3 (L i))=x := by
    funext i
    change residue m 3 (A i+repr (x i-residue m 3 (A i)))=x i
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have rb : (fun i=> residue m 3 (R i))=(fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) := by
    funext i
    change residue m 3 (B i+repr (x i-residue m 3 (A i)))=_
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have thin (i) (hi:i∈s) : residue m 3 (L i)≠residue m 3 (R i) := by
    change residue m 3 (A i+v i)≠residue m 3 (B i+v i)
    rw [ToroidalFourPrime.rotation_residue,ToroidalFourPrime.rotation_residue,ne_eq,add_left_inj]
    exact distinct i hi
  obtain ⟨k,ok⟩:=ToroidalPairKernel.pack s L R q thin (by rwa [la,rb]) (by rwa [la,rb])
  let shiftBy := fun i=> v i+lift m 3 (k i)
  refine ⟨shiftBy,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,eu⟩:=mem_map.mp hz
  obtain ⟨w,hw,ew⟩:=mem_map.mp hz'
  change u+shiftBy i=z at eu
  change w+shiftBy j=z at ew
  have fl (i:I) (y:K m) (hy:y∈({A i,B i}:Finset _)) : y+v i∈({L i,R i}:Finset _) := by
    rcases mem_insert.mp hy with e|e
    · exact mem_insert.mpr (Or.inl (congrArg (·+v i) e))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (·+v i) (mem_singleton.mp e))))
  have eq : (u+v i)+lift m 3 (k i)=(w+v j)+lift m 3 (k j) := by simpa [shiftBy,add_assoc] using eu.trans ew.symm
  have same:=congrArg (residue m 3) eq
  have fields:=congrArg (field m 3) eq
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at fields
  exact ok i hi j hj ne _ (fl i u hu) _ (fl j w hw) same fields

end ToroidalTripleCycle

namespace ToroidalCrossLayer
open Finset
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

omit [DecidableEq I] [AddCommGroup G] in
/-- Within a union of components, exchange the two injective endpoints. -/
private theorem flip_injective (s : Finset I) (a b : I→G) (C : Set G) [DecidablePred (·∈C)]
    (ai : Set.InjOn a (s : Set I)) (bi : Set.InjOn b (s : Set I))
    (same : ∀j∈s, (a j∈C ↔ b j∈C)) :
    Set.InjOn (fun j => if a j∈C then b j else a j) (s : Set I) := by
  intro i hi j hj eq
  by_cases li : a i∈C <;> by_cases lj : a j∈C
  · exact bi hi hj (by simpa [li,lj] using eq)
  · have hit : b i=a j := by simpa [li,lj] using eq
    exact (lj (hit ▸ (same i hi).mp li)).elim
  · have hit : a i=b j := by simpa [li,lj] using eq
    exact (li (hit.symm ▸ (same j hj).mp lj)).elim
  · exact ai hi hj (by simpa [li,lj] using eq)

omit [AddCommGroup G] in
private theorem insert_injective (s : Finset I) (i : I) (a : I→G) (v : G)
    (ai : Set.InjOn a (s : Set I)) (apart : ∀j∈s, a j≠v) :
    Set.InjOn (Function.update a i v) ((insert i s : Finset I) : Set I) := by
  classical
  intro j hj k hk eq
  by_cases h:j=i <;> by_cases h':k=i
  · exact h.trans h'.symm
  · subst j
    exact (apart k ((mem_insert.mp hk).resolve_left h')
      (by simpa [Function.update_of_ne h'] using eq.symm)).elim
  · subst k
    exact (apart j ((mem_insert.mp hj).resolve_left h)
      (by simpa [Function.update_of_ne h] using eq)).elim
  · exact ai ((mem_insert.mp hj).resolve_left h) ((mem_insert.mp hk).resolve_left h')
      (by simpa [Function.update_of_ne h,Function.update_of_ne h'] using eq)

/-- Two unused permitted target positions suffice for one augmentation. -/
private theorem augment (s : Finset I) (i : I) (d x : I→G) (L : Set G)
    (xi : Set.InjOn x (s : Set I)) (yi : Set.InjOn (fun j => x j+d j) (s : Set I))
    (legal : ∀j∈s, x j+d j∈L)
    (u v : G) (ne : u≠v) (lu : u∈L) (lv : v∈L)
    (hu : ∀j∈s, x j+d j≠u) (hv : ∀j∈s, x j+d j≠v) :
    ∃X : I→G, Set.InjOn X ((insert i s : Finset I) : Set I) ∧
      Set.InjOn (fun j => X j+d j) ((insert i s : Finset I) : Set I) ∧
      ∀j∈insert i s, X j+d j∈L := by
  classical
  let h:=u+v-d i
  let q:=h-v
  let w:=h-u
  let b (j : I) := h-(x j+d j)
  let E (z t : G) := ∃j∈s, x j=z ∧ b j=t
  let C : Set G := {z | Relation.ReflTransGen E q z}
  have bi : Set.InjOn b (s : Set I) := by
    intro j hj k hk eq
    exact yi hj hk (sub_right_inj.mp eq)
  have nq (j : I) (hj:j∈s) : b j≠q := fun e => hv j hj (sub_right_inj.mp e)
  have nw (j : I) (hj:j∈s) : b j≠w := fun e => hu j hj (sub_right_inj.mp e)
  have root : q∈C := Relation.ReflTransGen.refl
  have origin (z : G) (hz:z∈C) : z=q ∨ ∃j∈s, b j=z ∧ x j∈C := by
    rcases Relation.ReflTransGen.cases_tail hz with e|⟨y,reach,j,hj,ax,bz⟩
    · exact Or.inl e
    · exact Or.inr ⟨j,hj,bz,ax.symm ▸ reach⟩
  have outside : w∉C := by
    intro mem
    rcases origin w mem with e|⟨j,hj,e,_⟩
    · exact ne (sub_right_inj.mp e)
    · exact nw j hj e
  have component (j : I) (hj:j∈s) : x j∈C ↔ b j∈C := by
    constructor
    · intro reach
      exact Relation.ReflTransGen.tail reach ⟨j,hj,rfl,rfl⟩
    · intro reach
      rcases origin _ reach with e|⟨k,hk,eq,hit⟩
      · exact (nq j hj e).elim
      · exact bi hk hj eq ▸ hit
  let a' (j : I) := if x j∈C then b j else x j
  let b' (j : I) := if x j∈C then x j else b j
  have ai' : Set.InjOn a' (s : Set I) := flip_injective s x b C xi bi component
  have bi' : Set.InjOn b' (s : Set I) := by
    apply (flip_injective s b x C bi xi (fun j hj => (component j hj).symm)).congr
    intro j hj
    change (if b j∈C then x j else b j)=(if x j∈C then x j else b j)
    simp only [← component j hj]
  have aq (j : I) (hj:j∈s) : a' j≠q := by
    by_cases member : x j∈C
    · simpa [a',member] using nq j hj
    · simpa [a',member] using (fun e : x j=q => member (e ▸ root))
  have bw (j : I) (hj:j∈s) : b' j≠w := by
    by_cases member : x j∈C
    · simpa [b',member] using (fun e : x j=w => outside (e ▸ member))
    · simpa [b',member] using nw j hj
  have bLegal (j : I) (hj:j∈s) : h-b' j∈L := by
    by_cases member : x j∈C
    · simp only [b',if_pos member]
      rcases origin _ member with e|⟨k,hk,e,_⟩
      · simpa [e,q] using lv
      · simpa [←e,b] using legal k hk
    · simpa [b',member,b] using legal j hj
  let X := Function.update a' i q
  let B := Function.update b' i w
  have opposite (j : I) : h-(X j+d j)=B j := by
    by_cases eq:j=i
    · subst j
      simp only [X,B,Function.update_self]
      dsimp [q,w,h]
      abel
    · simp only [X,B,Function.update_of_ne eq,a',b']
      split_ifs <;> dsimp [b] <;> abel
  refine ⟨X,insert_injective s i a' q ai' aq,?_,?_⟩
  · intro j hj k hk eq
    apply insert_injective s i b' w bi' bw hj hk
    exact (opposite j).symm.trans ((congrArg (fun z : G => h-z) eq).trans (opposite k))
  · intro j hj
    have out : X j+d j=h-B j := by rw [←opposite,sub_sub_cancel]
    rw [out]
    by_cases eq:j=i
    · subst j
      simpa [B,w] using lu
    · simpa [B,Function.update_of_ne eq] using bLegal j ((mem_insert.mp hj).resolve_left eq)

/-- Any k prescribed differences between two copies of an abelian group are
realizable by disjoint edges when the right side permits at least k+1 sites.
The left side is unrestricted. -/
theorem prescribed_in [DecidableEq G] (s : Finset I) (d : I→G) (L : Finset G)
    (room : s.card < L.card) : ∃x : I→G, Set.InjOn x (s : Set I) ∧
      Set.InjOn (fun i=> x i+d i) (s : Set I) ∧ ∀i∈s, x i+d i∈L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp,by simp,by simp⟩
  | @insert i s fresh ih =>
    have size : s.card+1 < L.card := by simpa [fresh] using room
    obtain ⟨x,xi,yi,legal⟩ := ih (by omega)
    let Y:=s.image (fun j=> x j+d j)
    have yl : Y⊆L := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact legal j hj
    have two : 1<(L\Y).card := by
      rw [card_sdiff_of_subset yl]
      have gap : Y.card ≤ s.card := card_image_le
      omega
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
    have outside (z) (hz:z∈L\Y) (j) (hj:j∈s) : x j+d j≠z :=
      fun eq => (mem_sdiff.mp hz).2 (eq ▸ mem_image_of_mem _ hj)
    exact augment s i d x (L : Set G) xi yi legal u v ne
      (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 (outside u hu) (outside v hv)

/-- The partial prescribed-differences theorem on two empty layers. -/
theorem prescribed [Fintype G] [DecidableEq G] (s : Finset I) (d : I→G)
    (room : s.card < Fintype.card G) :
    ∃x : I→G, Set.InjOn x (s : Set I) ∧ Set.InjOn (fun i=> x i+d i) (s : Set I) := by
  obtain ⟨x,l,r,_⟩ := prescribed_in s d univ (by simpa using room)
  exact ⟨x,l,r⟩

end ToroidalCrossLayer

namespace ToroidalTriplePairOrient
open Finset

private theorem unique_involution {m : ℕ} [NeZero m] {x y : Fin m}
    (xn : x≠0) (yn : y≠0) (xi : x=-x) (yi : y=-y) : x=y := by
  have hx := congrArg Fin.val xi
  have hy := congrArg Fin.val yi
  rw [Fin.val_neg,if_neg xn] at hx
  rw [Fin.val_neg,if_neg yn] at hy
  apply Fin.ext
  have := x.isLt
  have := y.isLt
  omega

/-- Among the two closing edges of an oriented triple, there is a gap
that is different from its negative. -/
theorem closing_gap {m : ℕ} [NeZero m] (a b c : Fin m) (ab:a≠b) (bc:b≠c) (ca:c≠a) :
    c-b≠ -(c-b) ∨ a-c≠ -(a-c) := by
  by_contra! h
  have eq := unique_involution (sub_ne_zero.mpr bc.symm) (sub_ne_zero.mpr ca.symm) h.1 h.2
  apply ab
  have z : a-c=b-c := calc
    a-c = c-b := eq.symm
    _ = -(c-b) := h.1
    _ = b-c := neg_sub .. 
  exact sub_left_inj.mp z

/-- Reserve a directed edge a→b and the third residue c. Translate the
prescribed pairs with distinct starts and distinct ends, keeping a available
as a start and b as an end. The placements omit at least one of b→c and c→a. -/
theorem orient {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
    (s : Finset I) (A B : I→Fin m) (a b c : Fin m) (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (room : s.card+2 ≤ m) :
    ∃u X Y : I→Fin m,
      (∀i∈s,(X i=A i+u i ∧ Y i=B i+u i) ∨ (X i=B i+u i ∧ Y i=A i+u i)) ∧
      Set.InjOn X (s:Set I) ∧ Set.InjOn Y (s:Set I) ∧ (∀i∈s,X i≠a ∧ Y i≠b) ∧
      ((∀i∈s,X i=b → Y i≠c) ∨ (∀i∈s,X i=c → Y i≠a)) := by
  classical
  obtain ⟨g,choice,avoidNeg⟩ : ∃g:Fin m,(g=c-b ∨ g=a-c) ∧ g≠ -g := by
    rcases closing_gap a b c ab bc ca with left|right
    · exact ⟨_,Or.inl rfl,left⟩
    · exact ⟨_,Or.inr rfl,right⟩
  let U (i : I) := if B i-A i=g then B i else A i
  let V (i : I) := if B i-A i=g then A i else B i
  have noGap (i : I) : V i-U i≠g := by
    by_cases eq:B i-A i=g
    · simp only [U,V,if_pos eq]
      intro rev
      apply avoidNeg
      calc
        g = A i-B i := rev.symm
        _ = -(B i-A i) := (neg_sub ..).symm
        _ = -g := by rw [eq]
    · simpa [U,V,eq] using eq
  let d : Option I→Fin m
    | none => b-a
    | some i => V i-U i
  have cap : s.insertNone.card < Fintype.card (Fin m) := by
    rw [card_insertNone,Fintype.card_fin]
    omega
  obtain ⟨pos,start,finish⟩:=ToroidalCrossLayer.prescribed s.insertNone d cap
  let t:=a-pos none
  let X (i : I) := pos (some i)+t
  let Y (i : I) := pos (some i)+d (some i)+t
  let u (i : I) := X i-U i
  have atA : pos none+t=a := by dsimp [t]; abel
  have atB : pos none+d none+t=b := by dsimp [t,d]; abel
  have xval (i:I) : X i=U i+u i := by dsimp [u]; abel
  have yval (i:I) : Y i=V i+u i := by dsimp [Y,u,X,d]; abel
  have span (i:I) : Y i-X i≠g := by
    rw [xval,yval,add_sub_add_right_eq_sub]
    exact noGap i
  refine ⟨u,X,Y,?_,?_,?_,?_,?_⟩
  · intro i _
    by_cases eq:B i-A i=g
    · exact Or.inr ⟨by simpa [U,eq] using xval i,by simpa [V,eq] using yval i⟩
    · exact Or.inl ⟨by simpa [U,eq] using xval i,by simpa [V,eq] using yval i⟩
  · intro i hi j hj eq
    exact Option.some.inj (start (some_mem_insertNone.mpr hi) (some_mem_insertNone.mpr hj) (add_right_cancel eq))
  · intro i hi j hj eq
    exact Option.some.inj (finish (some_mem_insertNone.mpr hi) (some_mem_insertNone.mpr hj) (add_right_cancel eq))
  · intro i hi
    constructor
    · intro eq
      exact Option.some_ne_none i (start (some_mem_insertNone.mpr hi) none_mem_insertNone
        (add_right_cancel (eq.trans atA.symm)))
    · intro eq
      exact Option.some_ne_none i (finish (some_mem_insertNone.mpr hi) none_mem_insertNone
        (add_right_cancel (eq.trans atB.symm)))
  · rcases choice with rfl|rfl
    · exact Or.inl (fun i _ hi hj=> span i (by rw [hi,hj]))
    · exact Or.inr (fun i _ hi hj=> span i (by rw [hi,hj]))

end ToroidalTriplePairOrient

namespace ToroidalOneTriple
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal ToroidalSparseSupport
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m:ℕ):=Fin (m*3)

theorem peel_congr {J V : Type*} [DecidableEq J] [DecidableEq V] {s : Finset J} {S T : J→Finset V}
    (eq : ∀i∈s,S i=T i) (h : peelable S s) : peelable T s := by
  classical
  intro u us hu
  obtain ⟨i,hi,less⟩:=h u us hu
  refine ⟨i,hi,?_⟩
  have fil (q:V) : (u.erase i).filter (fun j=> q∈T j)=(u.erase i).filter (fun j=> q∈S j) := by
    apply filter_congr
    intro j hj
    rw [eq j (us (mem_erase.mp hj).2)]
  simpa only [localCost,←eq i (us hi),fil] using less

def masks {V:Type*} [DecidableEq V] (a b c:V) (X Y:I→V) : Option I→Finset V
  | none=>{a,b,c}
  | some i=>{X i,Y i}

/-- Lift an oriented quotient and a peelable incidence pattern to simultaneous
shifts of a fixed triple and nonloop pairs on the original cycle. -/
theorem lift (P : Finset I) (A B : I→K m) (a b c : K m)
    (ab : residue m 3 a≠residue m 3 b) (bc : residue m 3 b≠residue m 3 c)
    (ca : residue m 3 c≠residue m 3 a)
    (dif : ∀i∈P,residue m 3 (A i)≠residue m 3 (B i))
    (u X Y : I→Fin m)
    (orient : ∀i∈P,(X i=residue m 3 (A i)+u i ∧ Y i=residue m 3 (B i)+u i)∨
      (X i=residue m 3 (B i)+u i ∧ Y i=residue m 3 (A i)+u i))
    (peel : peelable (masks (residue m 3 a) (residue m 3 b) (residue m 3 c) X Y) P.insertNone) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift ({a,b,c}:Finset _) t) (shift {A i,B i} (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift ({A i,B i}:Finset _) (h i)) (shift {A j,B j} (h j)) := by
  classical
  let v := fun i=> ToroidalTripleCycle.repr (u i)
  let F : Option I→Finset (K m) := fun o=> match o with
    | none=>{a,b,c}
    | some i=>{A i+v i,B i+v i}
  have ra (i) (z:K m) : residue m 3 (z+v i)=residue m 3 z+u i := by
    rw [ToroidalFourPrime.rotation_residue,ToroidalTripleCycle.res_repr]
  have same (o) (ho:o∈P.insertNone) : masks (residue m 3 a) (residue m 3 b) (residue m 3 c) X Y o=
      support (F o) := by
    cases o with
    | none=> simp [F,masks,support]
    | some i=>
      have hi:i∈P:=by simpa using ho
      rcases orient i hi with ⟨x,y⟩|⟨x,y⟩
      · simp [F,masks,support,x,y,ra]
      · simp [F,masks,support,x,y,ra,Finset.pair_comm]
  have inj (o) (ho:o∈P.insertNone) : Set.InjOn (residue m 3) (F o : Set (K m)) := by
    intro z hz w hw eq
    cases o with
    | none=>
      change z∈({a,b,c}:Finset _) at hz
      change w∈({a,b,c}:Finset _) at hw
      simp only [mem_insert,mem_singleton] at hz hw
      rcases hz with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> first | rfl | contradiction | exact False.elim (ab eq.symm) | exact False.elim (bc eq.symm) | exact False.elim (ca eq.symm)
    | some i=>
      have neq : residue m 3 (A i+v i)≠residue m 3 (B i+v i) := by
        rw [ra,ra,ne_eq,add_left_inj];exact dif i (by simpa using ho)
      change z∈({A i+v i,B i+v i}:Finset _) at hz
      change w∈({A i+v i,B i+v i}:Finset _) at hw
      simp only [mem_insert,mem_singleton] at hz hw
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | contradiction | exact False.elim (neq eq.symm)
  obtain ⟨k,apart⟩:=ToroidalSparseSupport.physical F P.insertNone inj (peel_congr same peel)
  let t := ToroidalPrimeFibers.lift m 3 (k none)
  let h := fun i=> v i+ToroidalPrimeFibers.lift m 3 (k (some i))
  have moved (i) : shift (F (some i)) (ToroidalPrimeFibers.lift m 3 (k (some i)))=shift {A i,B i} (h i) := by
    change shift {A i+v i,B i+v i} _=_
    rw [show ({A i+v i,B i+v i}:Finset _)=shift {A i,B i} (v i) by simp [shift],ToroidalLinkedPairs.shift_twice]
  refine ⟨t,h,?_,?_⟩
  · intro i hi
    have r:=apart none (by simp) (some i) (by simpa using hi) (by simp)
    rw [moved] at r;exact r
  · intro i hi j hj ne
    have r:=apart (some i) (by simpa using hi) (some j) (by simpa using hj) (by simpa using ne)
    rwa [moved,moved] at r
end ToroidalOneTriple

namespace ToroidalTriplePairPeel
open Finset ToroidalSparseSupport
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def mask (a b c : V) (X Y : I→V) : Option I→Finset V
  | none => {a,b,c}
  | some i => {X i,Y i}

private def atEnd (a : V) (X : I→V) : Option I→V
  | none => a
  | some i => X i

private theorem end_inj (s : Finset I) (X : I→V) (a : V)
    (xi : Set.InjOn X (s:Set I)) (clear : ∀i∈s,X i≠a) :
    Set.InjOn (atEnd a X) (s.insertNone:Set (Option I)) := by
  rintro (_|i) mi (_|j) mj eq
  · rfl
  · exact (clear j (some_mem_insertNone.mp mj) eq.symm).elim
  · exact (clear i (some_mem_insertNone.mp mi) eq).elim
  · exact congrArg some (xi (some_mem_insertNone.mp mi) (some_mem_insertNone.mp mj) eq)

private theorem endpoint_count (u : Finset (Option I)) (S : Option I→Finset V)
    (A B : Option I→V) (r : V) (as : Set.InjOn A (u:Set _)) (bs : Set.InjOn B (u:Set _))
    (cover : ∀j∈u,r∈S j → A j=r ∨ B j=r) :
    (u.filter (fun j=> r∈S j)).card ≤ 2 := by
  have single (f:Option I→V) (inj:Set.InjOn f (u:Set _)) :
      (u.filter (fun j=> f j=r)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have sub : u.filter (fun j=> r∈S j) ⊆ u.filter (fun j=> A j=r) ∪ u.filter (fun j=> B j=r) := by
    intro j hj
    obtain ⟨mem,h⟩:=mem_filter.mp hj
    rcases cover j mem h with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,z⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (single A as) (single B bs)))

private theorem remaining_one (S : Option I→Finset V) (u:Finset (Option I)) (i:Option I)
    (hi:i∈u) (r:V) (hit:r∈S i) (cap:(u.filter (fun j=> r∈S j)).card ≤ 2) :
    ((u.erase i).filter (fun j=> r∈S j)).card ≤ 1 := by
  have eq : (u.erase i).filter (fun j=> r∈S j)=(u.filter (fun j=> r∈S j)).erase i := by
    ext j
    simp [and_assoc]
  rw [eq,card_erase_of_mem (mem_filter.mpr ⟨hi,hit⟩)]
  omega

private theorem pair_cost (a b c : V) (X Y:I→V) (u:Finset (Option I)) (i:I)
    (small : ∀r∈({X i,Y i}:Finset V),
      (u.filter (fun j=> r∈mask a b c X Y j)).card ≤ 1) :
    localCost (mask a b c X Y) u (some i) ≤ 2 := calc
  _ ≤ ∑_r∈({X i,Y i}:Finset V), 1 := sum_le_sum small
  _ ≤ 2 := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact (card_insert_le ..).trans (by simp)

private theorem one_contact (S : Option I→Finset V) (rest : Finset (Option I)) (i:Option I)
    (c:V) (hc:c∈S i) (few:rest.card ≤ 2)
    (outside:∀q∈S i,q≠c → ∀k∈rest,q∉S k) : localCost S rest i ≤ 2 := by
  unfold localCost
  rw [sum_eq_single c]
  · exact (card_filter_le ..).trans few
  · intro q hq ne
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact outside q hq ne k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  · exact fun h=>(h hc).elim

private theorem small_star (a b c : V) (X Y:I→V) (i j:I) (ij:i≠j)
    (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (ic : X i=c) (jc:Y j=c) (di : Y i≠c) (ej:X j≠c)
    (db : Y i≠b) (ea:X j≠a) (avoid : X j≠b ∨ Y i≠a) :
    let u:Finset (Option I):={none,some i,some j}
    ∃k∈u,localCost (mask a b c X Y) (u.erase k) k ≤ 2 := by
  dsimp only
  have erj : ({none,some i,some j}:Finset (Option I)).erase (some j)={none,some i} := by
    ext z
    cases z <;> simp [ij,Ne.symm ij] <;> grind
  have eri : ({none,some i,some j}:Finset (Option I)).erase (some i)={none,some j} := by
    ext z
    cases z <;> simp [ij,Ne.symm ij] <;> grind
  by_cases de : Y i=X j
  · have da:Y i≠a := de ▸ ea
    have eb:X j≠b := de ▸ db
    refine ⟨none,by simp,?_⟩
    simp [localCost,mask,Finset.filter_insert,Finset.filter_singleton,ic,jc,ij,ij.symm,ab,bc,ca,ab.symm,bc.symm,ca.symm,
      db,db.symm,ea,ea.symm,da,da.symm,eb,eb.symm,di,di.symm,ej,ej.symm]
  · rcases avoid with eb|da
    · refine ⟨some j,by simp,?_⟩
      rw [erj]
      apply one_contact _ _ _ c (by simp [mask,jc]) (by simp)
      intro q hq ne k hk occupied
      have eq:q=X j := by simpa [mask,jc,ne] using hq
      subst q
      rcases mem_insert.mp hk with rfl|e
      · simpa [mask,ea,eb,ej] using occupied
      · rw [mem_singleton.mp e] at occupied
        simpa [mask,ic,ej,Ne.symm de] using occupied
    · refine ⟨some i,by simp,?_⟩
      rw [eri]
      apply one_contact _ _ _ c (by simp [mask,ic]) (by simp)
      intro q hq ne k hk occupied
      have eq:q=Y i := by simpa [mask,ic,ne] using hq
      subst q
      rcases mem_insert.mp hk with rfl|e
      · simpa [mask,da,db,di] using occupied
      · rw [mem_singleton.mp e] at occupied
        simpa [mask,jc,di,de] using occupied

/-- Every nonempty subfamily has a row meeting the remaining rows at
at most two residue incidences. -/
theorem peel (P:Finset I) (X Y:I→V) (a b c:V) (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (dif:∀i∈P,X i≠Y i) (xi:Set.InjOn X (P:Set I)) (yi:Set.InjOn Y (P:Set I))
    (clear:∀i∈P,X i≠a ∧ Y i≠b)
    (nobad:(∀i∈P,X i=b→Y i≠c) ∨ (∀i∈P,X i=c→Y i≠a)) :
    peelable (mask a b c X Y) P.insertNone := by
  classical
  let S:=mask a b c X Y
  have as:=end_inj P X a xi (fun i hi=>(clear i hi).1)
  have bs:=end_inj P Y b yi (fun i hi=>(clear i hi).2)
  intro u sub non
  have count (v:Finset (Option I)) (vu:v⊆u) (r:V) (ok:none∉v ∨ r≠c) :
      (v.filter (fun j=> r∈S j)).card ≤ 2 := by
    apply endpoint_count v S (atEnd a X) (atEnd b Y) r (as.mono (vu.trans sub)) (bs.mono (vu.trans sub))
    rintro (_|j) hj h
    · have nc:r≠c:=ok.resolve_left (fun e=> e hj)
      simpa [S,mask,atEnd,nc,eq_comm] using h
    · simpa [S,mask,atEnd,eq_comm] using h
  by_cases easy:∃i:I,some i∈u ∧ (none∉u ∨ c∉S (some i))
  · obtain ⟨i,hi,ok⟩:=easy
    refine ⟨some i,hi,pair_cost a b c X Y _ i ?_⟩
    intro r hr
    apply remaining_one S u (some i) hi r hr
    exact count u (Subset.rfl) r (ok.imp_right (fun miss e=> miss (e ▸ hr)))
  have hn : none∈u := by
    by_contra no
    obtain ⟨k,hk⟩:=non
    cases k with
    | none => exact no hk
    | some i => exact easy ⟨i,hk,Or.inl no⟩
  let v := u.erase none
  have star (k:Option I) (hk:k∈v) : c∈S k := by
    cases k with
    | none => exact ((mem_erase.mp hk).1 rfl).elim
    | some i => by_contra h; exact easy ⟨i,(mem_erase.mp hk).2,Or.inr h⟩
  have few : v.card ≤ 2 := by
    have bound:=count v (erase_subset ..) c (Or.inl (notMem_erase none u))
    rwa [filter_true_of_mem star] at bound
  have split : insert none v=u := insert_erase hn
  by_cases two:v.card=2
  · obtain ⟨l,r,ne,shape⟩:=card_eq_two.mp two
    have lv:l∈v := shape ▸ mem_insert_self ..
    have rv:r∈v := shape ▸ mem_insert_of_mem (mem_singleton_self _)
    cases l with
    | none => exact ((mem_erase.mp lv).1 rfl).elim
    | some i =>
      cases r with
      | none => exact ((mem_erase.mp rv).1 rfl).elim
      | some j =>
        have hi:=some_mem_insertNone.mp (sub (mem_erase.mp lv).2)
        have hj:=some_mem_insertNone.mp (sub (mem_erase.mp rv).2)
        have ij:i≠j:=fun eq=> ne (congrArg some eq)
        have one (i j : I) (hi:i∈P) (hj:j∈P) (ij:i≠j) (ic:X i=c) (jc:Y j=c) :
            ∃k∈({none,some i,some j}:Finset _),localCost S (({none,some i,some j}:Finset _).erase k) k ≤ 2 := by
          apply small_star a b c X Y i j ij ab bc ca ic jc
          · exact fun h=> dif i hi (ic.trans h.symm)
          · exact fun h=> dif j hj (h.trans jc.symm)
          · exact (clear i hi).2
          · exact (clear j hj).1
          · rcases nobad with z|z
            · exact Or.inl (fun e=> z j hj e jc)
            · exact Or.inr (z i hi ic)
        have si : X i=c ∨ Y i=c := by simpa [S,mask,eq_comm] using star _ lv
        have sj : X j=c ∨ Y j=c := by simpa [S,mask,eq_comm] using star _ rv
        rw [←split,shape]
        rcases si with ic|ic <;> rcases sj with jc|jc
        · exact (ij (xi hi hj (ic.trans jc.symm))).elim
        · exact one i j hi hj ij ic jc
        · simpa only [Finset.pair_comm (some j) (some i)] using one j i hj hi ij.symm jc ic
        · exact (ij (yi hi hj (ic.trans jc.symm))).elim
  · by_cases empty:v=∅
    · rw [←split,empty]
      exact ⟨none,by simp,by simp [localCost]⟩
    · have sz:v.card=1 := by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega
      obtain ⟨k,hk⟩:=card_eq_one.mp sz
      have kv:k∈v:=hk ▸ mem_singleton_self _
      cases k with
      | none => exact ((mem_erase.mp kv).1 rfl).elim
      | some i =>
        refine ⟨some i,(mem_erase.mp kv).2,pair_cost a b c X Y _ i ?_⟩
        intro r _
        have small : (u.erase (some i)).card=1 := by
          rw [←split,hk]
          simp
        exact (card_filter_le ..).trans small.le

end ToroidalTriplePairPeel

namespace ToroidalPairLoops
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m r : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

private theorem light_layers (O : Finset (Fin (m*3))) (occ : O.card ≤ 2*r) :
    m-r≤(univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1)).card := by
  classical
  let B := univ.filter (fun a:Fin m=>1 < counts m 3 O a)
  have total : (∑ a:Fin m,counts m 3 O a)=O.card := by
    simpa [counts,layer] using sum_card_fiberwise_eq_card_filter O
      (univ : Finset (Fin m)) (residue m 3)
  have twice : 2*B.card ≤ O.card := calc
    _ = ∑a∈B,2 := by simp [Nat.mul_comm]
    _ ≤ ∑a∈B,counts m 3 O a := sum_le_sum (fun a ha=> (mem_filter.mp ha).2)
    _ ≤ ∑a:Fin m,counts m 3 O a := sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
    _ = _ := total
  have comp : (univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1))=Bᶜ := by
    ext a
    simp [B]
  rw [comp,card_compl,Fintype.card_fin]
  omega

private theorem residue_add (x u : Fin (m*3)) :
    residue m 3 (x+u)=residue m 3 x+residue m 3 u := by
  apply Fin.ext
  change ((x.val+u.val)%(m*3))%m=(x.val%m+u.val%m)%m
  rw [Nat.mod_mul_right_mod,Nat.mod_add_mod,Nat.add_mod_mod]

/-- Place up to one same-residue pair in each layer of a cyclic 3m-board
having at most one occupied site. -/
theorem place (R : I→Finset (Fin (m*3))) (s : Finset I) (O : Finset (Fin (m*3)))
    (occ : O.card ≤ 2*r) (room : r+s.card ≤ m) (size : ∀i∈s,(R i).card ≤ 2)
    (mono : ∀i∈s,∃q:Fin m,∀x∈R i,residue m 3 x=q) :
    ∃h:I→Fin (m*3),(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let light := univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1)
  have card_light : Fintype.card s ≤ light.card := by
    rw [Fintype.card_coe]
    exact (by omega : s.card ≤ m-r).trans (light_layers O occ)
  obtain ⟨f,range_f⟩ := Function.Embedding.exists_of_card_le_finset (α:=s) (s:=light) card_light
  let t (i : I) : Fin m := if hi:i∈s then f ⟨i,hi⟩ else 0
  have usable (i : I) (hi:i∈s) : counts m 3 O (t i) ≤ 1 := by
    dsimp only [t]
    rw [dif_pos hi]
    exact (mem_filter.mp (range_f ⟨⟨i,hi⟩,rfl⟩)).2
  have ti (i j : I) (hi:i∈s) (hj:j∈s) (ne:i≠j) : t i≠t j := by
    simp only [t,dif_pos hi,dif_pos hj]
    exact fun e=> ne (congrArg Subtype.val (f.injective e))
  have initial (i : I) : ∃q:Fin m, i∈s → ∀x∈R i,residue m 3 x=q := by
    by_cases hi:i∈s
    · obtain ⟨q,hq⟩:=mono i hi
      exact ⟨q,fun _=> hq⟩
    · exact ⟨0,fun hh=>(hi hh).elim⟩
  choose q hq using initial
  let lo (a : Fin m) : Fin (m*3) := ⟨a.val,by have:=a.isLt; omega⟩
  have lo_res (a : Fin m) : residue m 3 (lo a)=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  let o (i : I) := lo (t i-q i)
  let A (i : I) := shift (R i) (o i)
  have assigned (i : I) (hi:i∈s) (x : Fin (m*3)) (hx:x∈A i) : residue m 3 x=t i := by
    obtain ⟨a,ha,e⟩:=mem_map.mp hx
    change a+o i=x at e
    rw [←e,residue_add,hq i hi a ha,show residue m 3 (o i)=t i-q i from lo_res _]
    abel
  have off (i : I) (hi:i∈s) (b : Fin m) (nb : b≠t i) : counts m 3 (A i) b=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,eb⟩:=mem_filter.mp hx
    exact nb (eb.symm.trans (assigned i hi x hx))
  have avail (i : I) (hi:i∈s) : dot m (counts m 3 O) (counts m 3 (A i))<3 := by
    unfold dot
    rw [sum_eq_single (t i)]
    · have cap : counts m 3 (A i) (t i) ≤ 2 := calc
        _ ≤ (A i).card := card_filter_le ..
        _ = (R i).card := card_map _
        _ ≤ 2 := size i hi
      have bound := Nat.mul_le_mul (usable i hi) cap
      omega
    · intro b _ nb
      rw [off i hi b nb,mul_zero]
    · simp
  have zero (i j : I) (hi:i∈s) (hj:j∈s) (ne:i≠j) :
      dot m (counts m 3 (A i)) (counts m 3 (A j))=0 := by
    apply sum_eq_zero
    intro b _
    by_cases eq:b=t i
    · rw [off j hj b (eq ▸ ti i j hi hj ne),mul_zero]
    · rw [off i hi b eq,zero_mul]
  obtain ⟨h,away,apart,_⟩ := weighted_batch m 3 A s O (fun _=>0) (by simp)
    (fun i hi=> by simpa using avail i hi)
    (fun i hi j hj lt=> by simp [zero i j hi hj lt.ne])
  refine ⟨fun i=> o i+h i,?_,?_⟩
  · simpa only [A,ToroidalLinkedPairs.shift_twice] using away
  · simpa only [A,ToroidalLinkedPairs.shift_twice] using apart

end ToroidalPairLoops

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]
abbrev Site (m : ℕ) := Fin (m*3)

/-- Add all same-residue pairs after a triple and the other pairs have been placed. -/
theorem finish_loops (R : I → Finset (Site m)) (P L : Finset I) (T : Finset (Site m))
    (inc : L⊆P) (size : ∀i∈P,(R i).card ≤ 2) (ts : T.card ≤ 3)
    (room : P.card+2 ≤ m)
    (mono : ∀i∈L,∃a,∀z∈R i,residue m 3 z=a)
    (t : Site m) (h : I → Site m)
    (away : ∀i∈P\L,Disjoint (shift T t) (shift (R i) (h i)))
    (apart : ∀i∈P\L,∀j∈P\L,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) :
    ∃f : I → Site m, (∀i∈P,Disjoint (shift T t) (shift (R i) (f i))) ∧
      ∀i∈P,∀j∈P,i≠j → Disjoint (shift (R i) (f i)) (shift (R j) (f j)) := by
  classical
  let C:=P\L
  let O:=shift T t ∪ C.biUnion (fun i=> shift (R i) (h i))
  have total : (C.biUnion (fun i=> shift (R i) (h i))).card ≤ 2*C.card := by
    calc
      _ ≤ ∑i∈C,(shift (R i) (h i)).card := card_biUnion_le
      _ ≤ ∑_i∈C,2 := sum_le_sum (fun i hi=> by simpa only [shift,card_map] using size i (mem_sdiff.mp hi).1)
      _ = _ := by simp [Nat.mul_comm]
  have budget : O.card ≤ 2*(C.card+2) := by
    have bound:=card_union_le (shift T t) (C.biUnion (fun i=> shift (R i) (h i)))
    have tr : (shift T t).card=T.card := card_map _
    dsimp only [O]
    omega
  have sum : C.card+L.card=P.card := card_sdiff_add_card_eq_card inc
  obtain ⟨g,safe,separate⟩:=ToroidalPairLoops.place (r:=C.card+2) R L O budget (by omega)
    (fun i hi=> size i (inc hi)) mono
  have upper (i : I) (hi:i∈C) : shift (R i) (h i)⊆O := by
    intro z hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hz⟩)
  let f (i : I):=if i∈L then g i else h i
  refine ⟨f,?_,?_⟩
  · intro i hi
    by_cases li:i∈L
    · simpa only [f,if_pos li] using (safe i li).mono_left (subset_union_left (s₂:=C.biUnion (fun j=> shift (R j) (h j))))
    · simpa only [f,if_neg li] using away i (mem_sdiff.mpr ⟨hi,li⟩)
  · intro i hi j hj ne
    by_cases li:i∈L <;> by_cases lj:j∈L
    · simpa [f,li,lj] using separate i li j lj ne
    · simpa [f,li,lj] using ((safe i li).mono_left (upper j (mem_sdiff.mpr ⟨hj,lj⟩))).symm
    · simpa [f,li,lj] using (safe j lj).mono_left (upper i (mem_sdiff.mpr ⟨hi,li⟩))
    · simpa [f,li,lj] using apart i (mem_sdiff.mpr ⟨hi,li⟩) j (mem_sdiff.mpr ⟨hj,lj⟩) ne

end ToroidalMixedRepeated

namespace ToroidalOneTriple
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- A triple whose residues are distinct can be placed with m-2 arbitrary
pairs, with no restriction on their residues. -/
theorem distinct (R : I→Finset (K m)) (P : Finset I) (T : Finset (K m))
    (size : ∀i∈P,(R i).card=2) (ts : T.card=3) (room : P.card+2≤ m)
    (thin : Set.InjOn (residue m 3) (T:Set (K m))) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift T t) (shift (R i) (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp ts
  let π:=residue m 3
  have dab : π a≠π b := fun e=> ab (thin (by simp) (by simp) e)
  have dbc : π b≠π c := fun e=> bc (thin (by simp) (by simp) e)
  have dca : π c≠π a := fun e=> ac (thin (by simp) (by simp) e.symm)
  have choice (i:I) : ∃a b:K m,i∈P→R i={a,b} := by
    by_cases hi:i∈P
    · obtain ⟨x,y,_,e⟩:=card_eq_two.mp (size i hi)
      exact ⟨x,y,fun _=> e⟩
    · exact ⟨0,0,fun h=> False.elim (hi h)⟩
  choose A B rep using choice
  let L:=P.filter (fun i=>π (A i)=π (B i))
  let U:=P\L
  have sub:U⊆P:=sdiff_subset
  have dif (i) (hi:i∈U) : π (A i)≠π (B i) := fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,e⟩)
  obtain ⟨u,X,Y,orient,xi,yi,clear,noBad⟩:=ToroidalTriplePairOrient.orient U
    (fun i=>π (A i)) (fun i=>π (B i)) (π a) (π b) (π c) dab dbc dca (by have:=card_le_card sub;omega)
  have diffXY (i) (hi:i∈U) : X i≠Y i := by
    rcases orient i hi with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,ne_eq,add_left_inj];exact dif i hi
    · rw [x,y,ne_eq,add_left_inj];exact Ne.symm (dif i hi)
  have peel:=ToroidalTriplePairPeel.peel U X Y (π a) (π b) (π c) dab dbc dca diffXY xi yi clear noBad
  obtain ⟨t,f,away,apart⟩:=ToroidalOneTriple.lift U A B a b c dab dbc dca dif u X Y orient peel
  have mono (i) (hi:i∈L) : ∃q:Fin m,∀z∈R i,π z=q := by
    obtain ⟨mem,eq⟩:=mem_filter.mp hi
    refine ⟨π (A i),?_⟩
    rw [rep i mem]
    intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  refine ⟨t,ToroidalMixedRepeated.finish_loops R P L {a,b,c} (filter_subset ..)
    (fun i hi=>(size i hi).le) (by simpa [ab,ac,bc]) room mono t f ?_ ?_⟩
  · intro i hi
    rw [rep i (sub hi)]
    exact away i hi
  · intro i hi j hj ne
    rw [rep i (sub hi),rep j (sub hj)]
    exact apart i hi j hj ne
end ToroidalOneTriple

namespace ToroidalCrossLayer
open Finset

/-- A dummy pair reserves one prescribed start and one prescribed end. -/
theorem avoid_two {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    [DecidableEq I] (s : Finset I) (d : I → G) (a b : G)
    (room : s.card+1 < Fintype.card G) :
    ∃x : I → G, Set.InjOn x (s : Set I) ∧ Set.InjOn (fun i=> x i+d i) (s : Set I) ∧
      ∀i∈s, x i≠a ∧ x i+d i≠b := by
  classical
  let D : Option I → G := fun j=> j.elim (b-a) d
  obtain ⟨y,li,ri⟩ := prescribed (insertNone s) D (by simpa using room)
  let shift := a-y none
  let x (j : I) := y (some j)+shift
  have right (j : I) : x j+d j=(y (some j)+D (some j))+shift := by
    change (y (some j)+shift)+d j=(y (some j)+d j)+shift
    abel
  have lfix : y none+shift=a := by dsimp [shift]; abel
  have rfix : (y none+D none)+shift=b := by change (y none+(b-a))+(a-y none)=b; abel
  refine ⟨x,?_,?_,?_⟩
  · intro j hj k hk eq
    apply Option.some.inj
    exact li (some_mem_insertNone.mpr hj) (some_mem_insertNone.mpr hk) (add_right_cancel eq)
  · intro j hj k hk eq
    change x j+d j=x k+d k at eq
    rw [right,right] at eq
    apply Option.some.inj
    exact ri (some_mem_insertNone.mpr hj) (some_mem_insertNone.mpr hk) (add_right_cancel eq)
  · intro j hj
    constructor
    · intro eq
      have clash := li (some_mem_insertNone.mpr hj) none_mem_insertNone
        (add_right_cancel (eq.trans lfix.symm))
      cases clash
    · intro eq
      rw [right] at eq
      have clash := ri (some_mem_insertNone.mpr hj) none_mem_insertNone
        (add_right_cancel (eq.trans rfix.symm))
      cases clash

end ToroidalCrossLayer

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree ToroidalTripleCycle
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
/-- Realize an orientation of the two endpoints modulo m by translating the
physical pairs, then separate their positions in each class of three. -/
theorem physical_at (s : Finset I) (A B : I→K m)
    (distinct : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (x : I→Fin m) (q : Fin m)
    (hub : deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) q ≤ 3)
    (low : ∀r,r≠q→deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) r ≤ 2) :
    ∃o:I → K m, (∀i∈s,∀j∈s,i≠j → Disjoint (shift ({A i,B i}:Finset _) (o i)) (shift ({A j,B j}:Finset _) (o j))) ∧
      ∀i, residue m 3 (A i+o i)=x i ∧ residue m 3 (B i+o i)=x i+(residue m 3 (B i)-residue m 3 (A i)) := by
  classical
  let v := fun i=> ToroidalTripleCycle.repr (x i-residue m 3 (A i))
  let L := fun i=> A i+v i
  let R := fun i=> B i+v i
  have la : (fun i=> residue m 3 (L i))=x := by
    funext i
    change residue m 3 (A i+ToroidalTripleCycle.repr (x i-residue m 3 (A i)))=x i
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have rb : (fun i=> residue m 3 (R i))=(fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) := by
    funext i
    change residue m 3 (B i+ToroidalTripleCycle.repr (x i-residue m 3 (A i)))=_
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have thin (i) (hi:i∈s) : residue m 3 (L i)≠residue m 3 (R i) := by
    change residue m 3 (A i+v i)≠residue m 3 (B i+v i)
    rw [ToroidalFourPrime.rotation_residue,ToroidalFourPrime.rotation_residue,ne_eq,add_left_inj]
    exact distinct i hi
  obtain ⟨k,ok⟩:=ToroidalPairKernel.pack s L R q thin (by rwa [la,rb]) (by rwa [la,rb])
  let shiftBy := fun i=> v i+lift m 3 (k i)
  refine ⟨shiftBy,?_,?_⟩
  swap
  · intro i
    have ar:=congrFun la i
    have br:=congrFun rb i
    constructor
    · change residue m 3 (A i+(v i+lift m 3 (k i)))=x i
      rw [←add_assoc,(lift_coords m 3 ..).1]; exact ar
    · change residue m 3 (B i+(v i+lift m 3 (k i)))=_
      rw [←add_assoc,(lift_coords m 3 ..).1]; exact br
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,eu⟩:=mem_map.mp hz
  obtain ⟨w,hw,ew⟩:=mem_map.mp hz'
  change u+shiftBy i=z at eu
  change w+shiftBy j=z at ew
  have fl (i:I) (y:K m) (hy:y∈({A i,B i}:Finset _)) : y+v i∈({L i,R i}:Finset _) := by
    rcases mem_insert.mp hy with e|e
    · exact mem_insert.mpr (Or.inl (congrArg (·+v i) e))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (·+v i) (mem_singleton.mp e))))
  have eq : (u+v i)+lift m 3 (k i)=(w+v j)+lift m 3 (k j) := by simpa [shiftBy,add_assoc] using eu.trans ew.symm
  have same:=congrArg (residue m 3) eq
  have fields:=congrArg (field m 3) eq
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at fields
  exact ok i hi j hj ne _ (fl i u hu) _ (fl j w hw) same fields

end ToroidalMixedRepeated

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree ToroidalTripleCycle
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]

private theorem fiber_one {V : Type*} [DecidableEq V] (s : Finset I) (f : I → V)
    (one : Set.InjOn f (s : Set I)) (r : V) :
    (s.filter (fun i=> f i=r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨sa,ea⟩:=mem_filter.mp ha
  obtain ⟨sb,eb⟩:=mem_filter.mp hb
  exact one sa sb (ea.trans eb.symm)

private theorem layer_image_le (s : Finset I) (A : I → K m)
    (one : Set.InjOn (fun i=> residue m 3 (A i)) (s : Set I)) (r : Fin m) :
    (layer m 3 (s.image A) r).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨⟨i,hi,rfl⟩,eq⟩ := (show (∃i∈s,A i=a) ∧ residue m 3 a=r from
    ⟨mem_image.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
  obtain ⟨⟨j,hj,rfl⟩,eq'⟩ := (show (∃j∈s,A j=b) ∧ residue m 3 b=r from
    ⟨mem_image.mp (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  exact congrArg A (one hi hj (eq.trans eq'.symm))

/-- Pack quotient-crossing pairs away from a triple in which the first two
marks share a quotient class. The third mark may lie in any class. -/
theorem nonloops (s : Finset I) (A B : I → K m) (u v w : K m)
    (repEq : residue m 3 u=residue m 3 v)
    (different : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (room : s.card+2 ≤ m) :
    ∃t : K m, ∃h : I → K m,
      (∀i∈s,Disjoint (shift ({u,v,w}:Finset _) t) (shift ({A i,B i}:Finset _) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j → Disjoint (shift ({A i,B i}:Finset _) (h i)) (shift ({A j,B j}:Finset _) (h j)) := by
  classical
  let r:=residue m 3 u
  let d (i : I):=residue m 3 (B i)-residue m 3 (A i)
  obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.avoid_two s d r r (by rw [Fintype.card_fin];omega)
  have low (p : Fin m) : deg s x (fun i=> x i+d i) p ≤ 2 := by
    unfold deg
    rw [filter_or]
    exact (card_union_le ..).trans ((Nat.add_le_add (fiber_one s x xi p) (fiber_one s _ yi p)).trans (by decide))
  obtain ⟨h,apart,coords⟩:=physical_at s A B different x r ((low r).trans (by decide)) (fun j _=> low j)
  let a (i : I):=A i+h i
  let b (i : I):=B i+h i
  let O:=s.image a ∪ s.image b
  have atA (i : I) : residue m 3 (a i)=x i := (coords i).1
  have atB (i : I) : residue m 3 (b i)=x i+d i := (coords i).2
  have zero (z : K m) (hz : z∈O) : residue m 3 z≠r := by
    rcases mem_union.mp hz with za|zb
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp za
      simpa only [atA] using (free i hi).1
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp zb
      simpa only [atB] using (free i hi).2
  let p:=residue m 3 w
  have oneA : (layer m 3 (s.image a) p).card ≤ 1 := by
    apply layer_image_le
    simpa only [atA] using xi
  have oneB : (layer m 3 (s.image b) p).card ≤ 1 := by
    apply layer_image_le
    simpa only [atB] using yi
  have two : (layer m 3 O p).card ≤ 2 := by
    change ((s.image a ∪ s.image b).filter _).card ≤ 2
    rw [filter_union]
    exact (card_union_le ..).trans (Nat.add_le_add oneA oneB)
  let bad := (layer m 3 O p).image (fun z=> field m 3 z-field m 3 w)
  have small : bad.card < (univ : Finset (ZMod 3)).card := by
    rw [card_univ,ZMod.card]
    exact card_image_le.trans_lt (lt_of_le_of_lt two (by decide))
  obtain ⟨k,_,good⟩:=exists_mem_notMem_of_card_lt_card small
  have triple : Disjoint (shift ({u,v,w}:Finset _) (lift m 3 k)) O := by
    apply disjoint_left.mpr
    intro z hz inO
    obtain ⟨z',isin,eq⟩:=mem_map.mp hz
    change z'+lift m 3 k=z at eq
    subst z
    have avoid := zero _ inO
    rw [(lift_coords m 3 ..).1] at avoid
    rcases mem_insert.mp isin with eq|isin'
    · exact avoid (eq ▸ rfl)
    rcases mem_insert.mp isin' with eq|isin''
    · exact avoid (eq ▸ repEq.symm)
    have eq:=mem_singleton.mp isin''
    subst z'
    apply good
    have isw : w+lift m 3 k∈layer m 3 O p :=
      mem_filter.mpr ⟨inO,(lift_coords m 3 ..).1⟩
    apply mem_image.mpr ⟨_,isw,?_⟩
    rw [(lift_coords m 3 ..).2]
    abel
  refine ⟨lift m 3 k,h,fun i hi=> triple.mono_right ?_,apart⟩
  intro z hz
  obtain ⟨y,hy,eq⟩:=mem_map.mp hz
  change y+h i=z at eq
  subst z
  rcases mem_insert.mp hy with e|e
  · subst y; exact mem_union_left _ (mem_image_of_mem a hi)
  · have e':=mem_singleton.mp e
    subst y; exact mem_union_right _ (mem_image_of_mem b hi)

end ToroidalMixedRepeated

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- On a cycle of side 3m, place a triple and at most m−2 arbitrary pairs
if two of the triple's sites have the same residue modulo m. -/
theorem pack (R : I → Finset (Site m)) (P : Finset I) (T : Finset (Site m))
    (pairs : ∀i∈P,(R i).card=2) (size : T.card=3) (room : P.card+2 ≤ m)
    (twice : ∃u∈T,∃v∈T,u≠v ∧ residue m 3 u=residue m 3 v) :
    ∃t : Site m, ∃h : I → Site m, (∀i∈P,Disjoint (shift T t) (shift (R i) (h i))) ∧
      ∀i∈P,∀j∈P,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  obtain ⟨u,hu,v,hv,uv,res⟩:=twice
  have vrem : v∈T.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
  have one : ((T.erase u).erase v).card=1 := by
    rw [card_erase_of_mem vrem,card_erase_of_mem hu,size]
  obtain ⟨w,rem⟩:=card_eq_one.mp one
  have Tshape : T={u,v,w} := calc
    T = insert u (T.erase u) := (insert_erase hu).symm
    _ = insert u (insert v ((T.erase u).erase v)) := congrArg (insert u) (insert_erase vrem).symm
    _ = _ := by rw [rem]
  have defn (i : I) : ∃a b : Site m, i∈P → R i={a,b} := by
    by_cases h:i∈P
    · obtain ⟨a,b,_,e⟩ := card_eq_two.mp (pairs i h)
      exact ⟨a,b,fun _=> e⟩
    · exact ⟨0,0,fun c=>(h c).elim⟩
  choose A B shapes using defn
  let L:=P.filter (fun i=> residue m 3 (A i)=residue m 3 (B i))
  have inc : L⊆P := filter_subset .. 
  have mono (i : I) (hi:i∈L) : ∃r,∀x∈R i,residue m 3 x=r := by
    obtain ⟨hp,e⟩:=mem_filter.mp hi
    refine ⟨residue m 3 (A i),?_⟩
    intro x hx
    rw [shapes i hp] at hx
    rcases mem_insert.mp hx with xA|xB
    · exact congrArg (residue m 3) xA
    · exact (congrArg (residue m 3) (mem_singleton.mp xB)).trans e.symm
  let N:=P\L
  have sub : N⊆P := sdiff_subset
  have diff (i : I) (hi:i∈N) : residue m 3 (A i)≠residue m 3 (B i) :=
    fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,e⟩)
  have nroom := Nat.add_le_add_right (card_le_card sub) 2
  obtain ⟨t,h,clear,sep⟩:=nonloops N A B u v w res diff (nroom.trans room)
  have away (i : I) (hi:i∈N) : Disjoint (shift T t) (shift (R i) (h i)) := by
    simpa only [Tshape,shapes i (sub hi)] using clear i hi
  have apart (i : I) (hi:i∈N) (j : I) (hj:j∈N) (ne:i≠j) :
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
    simpa only [shapes i (sub hi),shapes j (sub hj)] using sep i hi j hj ne
  exact ⟨t,finish_loops R P L T inc (fun i hi=>(pairs i hi).le) size.le room mono t h away apart⟩

end ToroidalMixedRepeated

namespace ToroidalOneTriple
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Place an arbitrary three-point set and at most m-2 arbitrary two-point
sets on the cycle of length 3m. -/
theorem one {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]
    (R : I→Finset (K m)) (P : Finset I) (T : Finset (K m))
    (sizes : ∀i∈P,(R i).card=2) (triple : T.card=3) (room : P.card+2≤ m) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift T t) (shift (R i) (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  by_cases thin : Set.InjOn (residue m 3) (T:Set (K m))
  · exact distinct R P T sizes triple room thin
  · have twice : ∃u∈T,∃v∈T,u≠v ∧ residue m 3 u=residue m 3 v := by
      by_contra! all
      apply thin
      intro x hx y hy eq
      by_contra ne
      exact all x hx y hy ne eq
    exact ToroidalMixedRepeated.pack R P T sizes triple room twice
end ToroidalOneTriple

namespace ToroidalOneTriple
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- A same-residue pair can still fit when fewer than 2m sites are occupied. -/
theorem place_loop (A O : Finset (K m)) (size : A.card ≤ 2)
    (mono : ∃q:Fin m,∀x∈A,residue m 3 x=q) (room : O.card<2*m) :
    ∃u:K m,Disjoint O (shift A u) := by
  classical
  obtain ⟨a,light⟩ : ∃a:Fin m,counts m 3 O a ≤ 1 := by
    by_contra! h
    have total : (∑q:Fin m,counts m 3 O q)=O.card := by
      simpa [counts,layer] using sum_card_fiberwise_eq_card_filter O
        (univ:Finset (Fin m)) (residue m 3)
    have high : 2*m ≤ O.card := calc
      _ = ∑_q:Fin m,2 := by simp [Nat.mul_comm]
      _ ≤ ∑q:Fin m,counts m 3 O q := sum_le_sum (fun q _=> h q)
      _ = _ := total
    omega
  obtain ⟨q,same⟩:=mono
  let o:K m:=⟨(a-q).val,by have := (a-q).isLt; omega⟩
  let B:=shift A o
  have target (y:K m) (hy:y∈B) : residue m 3 y=a := by
    obtain ⟨x,hx,e⟩:=mem_map.mp hy
    change x+o=y at e
    have move : residue m 3 (x+o)=residue m 3 x+(a-q) := by
      apply Fin.ext
      change ((x.val+(a-q).val)%(m*3))%m=(x.val%m+(a-q).val)%m
      rw [Nat.mod_mul_right_mod,Nat.mod_add_mod]
    rw [←e,move,same x hx]
    abel
  have cost : dot m (counts m 3 O) (counts m 3 B)<3 := by
    unfold dot
    rw [sum_eq_single a]
    · have cap : counts m 3 B a ≤ 2 := (card_filter_le ..).trans ((card_map _).trans_le size)
      have := Nat.mul_le_mul light cap
      omega
    · intro b _ ne
      have empty : layer m 3 B b=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact ne ((mem_filter.mp hx).2.symm.trans (target x (mem_filter.mp hx).1))
      simp [counts,empty]
    · simp
  obtain ⟨h,away,_,_⟩ := weighted_batch m 3 (fun _ : Unit=> B) {()} O (fun _=>0)
    (by simp) (fun _ _=> by simpa using cost) (fun i _ j _ lt=> by cases i; cases j; exact (lt_irrefl _ lt).elim)
  exact ⟨o+h (),by simpa only [B,ToroidalLinkedPairs.shift_twice] using away () (mem_singleton_self _)⟩

/-- One arbitrary triple and m−1 arbitrary pairs fit when at least one pair
has both sites in the same residue class modulo m. -/
theorem loop_bonus (R : I→Finset (K m)) (P : Finset I) (T : Finset (K m))
    (sizes : ∀i∈P,(R i).card=2) (triple : T.card=3) (room : P.card+1≤ m)
    (loop : ∃i∈P,∃q:Fin m,∀x∈R i,residue m 3 x=q) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift T t) (shift (R i) (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  obtain ⟨l,hl,mono⟩:=loop
  let Q:=P.erase l
  have card : Q.card+1=P.card := card_erase_add_one hl
  obtain ⟨t,h,away,apart⟩:=one R Q T (fun i hi=> sizes i (mem_of_mem_erase hi)) triple (by omega)
  let O:=shift T t ∪ Q.biUnion (fun i=> shift (R i) (h i))
  have occ : O.card<2*m := by
    have nQ : (Q.biUnion (fun i=> shift (R i) (h i))).card ≤ 2*Q.card := calc
      _ ≤ ∑i∈Q,(shift (R i) (h i)).card := card_biUnion_le
      _ = ∑_i∈Q,2 := sum_congr rfl (fun i hi=>(card_map _).trans (sizes i (mem_of_mem_erase hi)))
      _ = _ := by simp [Nat.mul_comm]
    have bound:=card_union_le (shift T t) (Q.biUnion (fun i=> shift (R i) (h i)))
    have tr : (shift T t).card=3 := (card_map _).trans triple
    dsimp only [O]; omega
  obtain ⟨u,free⟩:=place_loop (R l) O (sizes l hl).le mono occ
  have previous (i:I) (hi:i∈Q) : Disjoint (shift (R i) (h i)) (shift (R l) u) :=
    free.mono_left ((subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hi).trans subset_union_right)
  let f:=Function.update h l u
  refine ⟨t,f,?_,?_⟩
  · intro i hi
    by_cases eq:i=l
    · subst i; simpa [f] using free.mono_left (subset_union_left (s₂:=Q.biUnion (fun j=> shift (R j) (h j))))
    · simpa [f,eq] using away i (mem_erase.mpr ⟨eq,hi⟩)
  · intro i hi j hj ne
    by_cases il:i=l
    · subst i; simpa [f,ne.symm] using (previous j (mem_erase.mpr ⟨ne.symm,hj⟩)).symm
    by_cases jl:j=l
    · subst j; simpa [f,il] using previous i (mem_erase.mpr ⟨il,hi⟩)
    · simpa [f,il,jl] using apart i (mem_erase.mpr ⟨il,hi⟩) j (mem_erase.mpr ⟨jl,hj⟩) ne

end ToroidalOneTriple

namespace ToroidalSide54PrimePairs
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The side-54 exceptional horizontal profile is solved if one pair has
equal residues modulo 18. -/
theorem loop_profile {I:Type*} [LinearOrder I] (R:I→Finset (Fin 54)) (P T:Finset I)
    (sep:Disjoint P T) (pc:P.card ≤ 17) (tc:T.card=1) (pairs:∀i∈P,(R i).card=2)
    (triples:∀i∈T,(R i).card=3)
    (loop:∃i∈P,¬Set.InjOn (fun x:Fin 54=> x.val%18) (R i:Set (Fin 54))) :
    joint R (P∪T) := by
  classical
  obtain ⟨z,rfl⟩:=card_eq_one.mp tc
  have nz:z∉P := fun hz=> disjoint_left.mp sep hz (mem_singleton_self _)
  obtain ⟨i,hi,fail⟩:=loop
  obtain ⟨a,b,ab,e⟩:=card_eq_two.mp (pairs i hi)
  have same : residue 18 3 a=residue 18 3 b := by
    apply Fin.ext
    change a.val%18=b.val%18
    by_contra diff
    apply fail
    rw [e]
    rintro x hx y hy ex
    rcases mem_insert.mp hx with rfl|xb <;> rcases mem_insert.mp hy with rfl|yb
    · rfl
    · rw [mem_singleton.mp yb] at ex
      exact (diff ex).elim
    · rw [mem_singleton.mp xb] at ex
      exact (diff ex.symm).elim
    · exact (mem_singleton.mp xb).trans (mem_singleton.mp yb).symm
  have mono : ∀x∈R i,residue 18 3 x=residue 18 3 a := by
    intro x hx
    rw [e,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · rfl
    · exact same.symm
  obtain ⟨t,h,away,apart⟩:=ToroidalOneTriple.loop_bonus (m:=18) R P (R z) pairs
    (triples z (mem_singleton_self _)) (by omega) ⟨i,hi,_,mono⟩
  let f:=Function.update h z t
  refine ⟨f,?_⟩
  intro i ip j jp ne
  by_cases iz:i=z
  · subst i
    have jz:j≠z:=ne.symm
    have hj:j∈P := (mem_union.mp jp).resolve_right (fun h'=> jz (mem_singleton.mp h'))
    simpa [f,jz] using away j hj
  have hi:i∈P := (mem_union.mp ip).resolve_right (fun h'=> iz (mem_singleton.mp h'))
  by_cases jz:j=z
  · subst j
    simpa [f,iz] using (away i hi).symm
  have hj:j∈P := (mem_union.mp jp).resolve_right (fun h'=> jz (mem_singleton.mp h'))
  simpa [f,iz,jz] using apart i hi j hj ne

end ToroidalSide54PrimePairs

namespace Toroidal54Loops
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalPrimeFibers
abbrev K := Fin 54
variable {I : Type*} [LinearOrder I]

def Good (A : Finset K) : Prop := Set.InjOn (fun x:K=> x.val%18) (A:Set K)

private theorem flat (A:Finset K) (two:A.card=2) (bad:¬Good A) :
    ∃q:Fin 18,∀z∈A,residue 18 3 z=q := by
  obtain ⟨a,b,_,rfl⟩:=card_eq_two.mp two
  have e:a.val%18=b.val%18 := by
    by_contra diff
    apply bad
    intro x hx y hy eq
    simp only [mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (diff eq).elim
    · exact (diff eq.symm).elim
    · rfl
  refine ⟨residue 18 3 a,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hb
  · rfl
  · rw [mem_singleton.mp hb];exact Fin.ext e.symm

private theorem addLoop (R:I→Finset K) (P T Q:Finset I) (i:I)
    (dis:Disjoint P T) (sub:Q⊆P) (ip:i∈P) (fresh:i∉Q)
    (pairs:∀j∈P,(R j).card=2) (triples:∀j∈T,(R j).card=3)
    (cap:2*P.card+3*T.card ≤ 37) (bad:¬Good (R i)) (old:joint R (Q∪T)) :
    joint R (insert i Q∪T) := by
  classical
  obtain ⟨h,joint0⟩:=old
  let U:=Q∪T
  let S:=fun j=> shift (R j) (h j)
  let O:=U.biUnion S
  have ni:i∉U := fun hi=>(mem_union.mp hi).elim fresh (fun ht=> disjoint_left.mp dis ip ht)
  have qsize:Q.card+1 ≤ P.card := by
    rw [←card_insert_of_notMem fresh]
    exact card_le_card (insert_subset ip sub)
  have slots:O.card<2*18 := by
    have bound:O.card ≤ 2*Q.card+3*T.card := calc
      _ ≤ ∑j∈U,(S j).card := card_biUnion_le
      _ = (∑j∈Q,(S j).card)+(∑j∈T,(S j).card) := sum_union (dis.mono_left sub)
      _ = (∑_j∈Q,2)+(∑_j∈T,3) := by
        congr 1
        · exact sum_congr rfl (fun j hj=>(card_map _).trans (pairs j (sub hj)))
        · exact sum_congr rfl (fun j hj=>(card_map _).trans (triples j hj))
      _ = _ := by simp [Nat.mul_comm]
    omega
  obtain ⟨z,away⟩:=ToroidalOneTriple.place_loop (m:=18) (R i) O (pairs i ip).le
    (flat _ (pairs i ip) bad) slots
  have each (j:I) (hj:j∈U) : Disjoint (S j) (shift (R i) z) :=
    away.mono_left (subset_biUnion_of_mem S hj)
  rw [insert_union]
  change joint R (insert i U)
  refine ⟨Function.update h i z,?_⟩
  intro a ha b hb ab
  rcases mem_insert.mp ha with eqA|ha
  · subst a
    have hb':b∈U := (mem_insert.mp hb).resolve_left ab.symm
    simpa [ab.symm,S] using (each b hb').symm
  rcases mem_insert.mp hb with eqB|hb
  · subst b
    simpa [ab,S] using each a ha
  have ai:a≠i:=fun e=> ni (e ▸ ha)
  have bi:b≠i:=fun e=> ni (e ▸ hb)
  simpa [ai,bi,S] using joint0 a ha b hb ab

/-- At the stated density, replacing the equal-residue pairs with arbitrary
unequal-residue pairs preserves the sufficiency of a placement theorem. -/
theorem withoutLoops (R:I→Finset K) (P T:Finset I) (dis:Disjoint P T)
    (pairs:∀j∈P,(R j).card=2) (triples:∀j∈T,(R j).card=3) (cap:2*P.card+3*T.card ≤ 37)
    (solve:∀A:I→Finset K,(∀j∈P,(A j).card=2)→(∀j∈T,(A j).card=3)→
      (∀j∈P,Good (A j))→joint A (P∪T)) : joint R (P∪T) := by
  classical
  let B:=P.filter (fun i=> Good (R i))
  let D:=P\B
  let V:Finset K:={0,1}
  have goodV:Good V := by
    intro x hx y hy eq
    simp only [V,mem_coe,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | contradiction | norm_num at eq
  have twoV:V.card=2 := by decide
  let A:=fun i=> if i∈D then V else R i
  have fromT (j:I) (hj:j∈T) : j∉D := fun hd=> disjoint_left.mp dis (mem_sdiff.mp hd).1 hj
  obtain ⟨h,apart⟩:=solve A
    (fun j hj=> by by_cases q:j∈D <;> simp [A,q,twoV,pairs j hj])
    (fun j hj=> by simpa [A,fromT j hj] using triples j hj)
    (fun j hj=> by
      by_cases hd:j∈D
      · simpa [A,hd] using goodV
      · have b:j∈B:=by by_contra nb;exact hd (mem_sdiff.mpr ⟨hj,nb⟩)
        simpa [A,hd] using (mem_filter.mp b).2)
  have base:joint R (B∪T) := by
    refine ⟨h,?_⟩
    have inc:B∪T⊆P∪T:=Finset.union_subset_union (filter_subset ..) (Subset.rfl)
    have fresh (j:I) (hj:j∈B∪T) : j∉D :=
      (mem_union.mp hj).elim (fun b d=>(mem_sdiff.mp d).2 b) (fromT j)
    intro j hj k hk ne
    simpa [A,fresh j hj,fresh k hk] using apart j (inc hj) k (inc hk) ne
  have addAll (s:Finset I) (hs:s⊆D) : joint R ((s∪B)∪T) := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert i s hi ih =>
      rw [insert_subset_iff] at hs
      have ip:= (mem_sdiff.mp hs.1).1
      have nb:= (mem_sdiff.mp hs.1).2
      have bad:¬Good (R i):=fun g=> nb (mem_filter.mpr ⟨ip,g⟩)
      have sub:s∪B⊆P:=union_subset (hs.2.trans sdiff_subset) (filter_subset ..)
      have prev:=addLoop R P T (s∪B) i dis sub ip (by simpa [mem_union] using And.intro hi nb)
        pairs triples cap bad (ih hs.2)
      simpa [insert_union] using prev
  have cover:D∪B=P := sdiff_union_of_subset (filter_subset ..)
  simpa [cover] using addAll D (Subset.rfl)
end Toroidal54Loops

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro P T dis cap solve R two three
  exact Toroidal54Loops.withoutLoops R P T dis two three cap solve
