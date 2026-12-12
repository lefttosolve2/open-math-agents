import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Checked row placements for boards of side fifty.
Credit: @Katsurado
-/

namespace Side50NativeLeaf2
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

namespace ToroidalSide50PairLayers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 50
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t

/-- At ten residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=10 ∧ dot t e+(k-1)*w<5 ∧ (k=1 ∨ k*w<5))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=> List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=> layer L (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer L old r) (s.biUnion (fun i=> layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=> layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide50PairLayers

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

namespace ToroidalSide50PairLayers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=> x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=> x.val%L)]
  simp [Nat.mod_lt _ hL]

/-- The occupied counts increase coordinate by coordinate by the batch size
times its common count vector. -/
theorem counts_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (t : List ℕ) (len : t.length=L)
    (away : ∀i∈s,Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (A i) (A j)) (shape : ∀i∈s,counts L (A i)=t) :
    counts L (old∪s.biUnion A)=advance (counts L old) t s.card := by
  apply List.ext_getElem
  · simp [advance,counts_length,len]
  · intro r hr ht
    have lo : r < L := by simpa only [counts_length] using hr
    have tr : r < t.length := by omega
    have atR (i) (hi:i∈s) : (layer L (A i) r).card=t[r] := calc
      _ = (counts L (A i))[r]'(by simpa only [counts_length] using lo) := by simp [counts]
      _ = t[r] := List.getElem_of_eq (shape i hi) _
    simp only [advance,List.getElem_zipWith,counts,List.getElem_map,List.getElem_range]
    rw [layer_grow L old s A away apart r,sum_congr rfl atR,sum_const,nsmul_eq_mul]
    simp

/-- Each permitted batch can be placed with the requested final orientation.
The executor handles the order and all occupied classes across batches. -/
def Batches (L : ℕ) (R : K→Finset K) := ∀(s : Finset K) (old : Finset K) (t : List ℕ),
  (∀i∈s,canon (counts L (R i))=canon t) →
  permitted L (counts L old) t s.card=true →
  ∃h : K→K, (∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=> if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=> disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (moves : List Move) (ids : List K) (old : Finset K) (nd : ids.Nodup)
    (shape : ids.map (fun i=> canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=> canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=> canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=> shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=> separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=> canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=> ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide50PairLayers

namespace ToroidalSide50PairLayers
open Finset ToroidalThreeHorizontal

/-- Translate a filter through a bijective rotation using its residue formula. -/
theorem layer_card (L : ℕ) (A : Finset K) (h : K) (r q : ℕ)
    (formula : ∀x:K,(x+h).val%L=r ↔ x.val%L=q) :
    (layer L (shift A h) r).card=(layer L A q).card := by
  have eq : layer L (shift A h) r=shift (layer L A q) h := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,pr⟩:=mem_filter.mp hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(formula x).mp (e.symm ▸ pr)⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,e ▸ (formula x).mpr (mem_filter.mp hx).2⟩
  rw [eq]; exact card_map _

private theorem negative_coords (L : ℕ) (good : L=10) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 50 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=10) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 50 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 50 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=> min best (v.rotateLeft k)) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons k ks ih =>
      apply ih
      change v.IsRotated (min b (v.rotateLeft k))
      rcases min_choice b (v.rotateLeft k) with e|e
      · rwa [e]
      · rw [e,rotate]; exact ⟨k,rfl⟩
  exact go _ _ (.refl _)

/-- Matching canonical vectors determines an actual row rotation. -/
theorem orient_to (L : ℕ) (good : L=10) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1 < L := by omega
  have length : (counts L A).length=L := by simp [counts]
  have a := canon_rotation (counts L A) (by omega)
  have b := canon_rotation t (by omega)
  rw [eq] at a
  obtain ⟨k,rot⟩ := a.trans b.symm
  let q : Fin L := ⟨k%L,Nat.mod_lt _ (by omega)⟩
  refine ⟨_,(counts_rotate L good A q).trans ?_⟩
  change (counts L A).rotate (k%L)=t
  have e := List.rotate_mod (counts L A) k
  rw [length] at e
  exact e.trans rot

end ToroidalSide50PairLayers

namespace ToroidalSide50PairLayers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 10 5 A)=counts 10 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<10 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 10→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 10 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=10) :
    List.ofFn (fun r:Fin 10=> t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 10 (R i))=canon t)
    (ok : permitted 10 (counts 10 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 10 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 10) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 10 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 10 a (ToroidalPrimeFibers.counts 10 5 old)=dot t (counts 10 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 10 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 10 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 10 5 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 10 a a ≤ 2*u) ∧ s.card*u<5 ∧
      ToroidalPrimeFibers.dot 10 a (ToroidalPrimeFibers.counts 10 5 old)+(s.card-1)*u<5 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 10 5 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 10 R := fun s old t same ok=> batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 10 (R i)))))
    (ok : run 10 (List.replicate 10 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 10 R (batches R) ids nd moves shapes ok

end ToroidalSide50PairLayers

namespace ToroidalSide50PairLayers
open List

theorem dot_le (t : List ℕ) {a b : List ℕ} (sub : Forall₂ (·≤·) a b) :
    dot t a ≤ dot t b := by
  induction sub generalizing t with
  | nil => cases t <;> simp [dot]
  | @cons x y a b xy ab ih =>
    cases t with
    | nil => simp [dot]
    | cons z zs => exact Nat.add_le_add (Nat.mul_le_mul_left z xy) (ih zs)

theorem advance_le (t : List ℕ) {a b : List ℕ} {m k : ℕ}
    (sub : Forall₂ (·≤·) a b) (mk : m ≤ k) :
    Forall₂ (·≤·) (advance a t m) (advance b t k) := by
  induction sub generalizing t with
  | nil => exact .nil
  | @cons x y a b xy ab ih =>
    cases t with
    | nil => exact .nil
    | cons z zs => exact .cons (Nat.add_le_add xy (Nat.mul_le_mul_right z mk)) (ih zs)

private theorem advance_zero (a t : List ℕ) (len : a.length=t.length) : advance a t 0=a := by
  induction a generalizing t with
  | nil => rfl
  | cons x a ih =>
    cases t with
    | nil => simp at len
    | cons y ys => simpa only [advance,zipWith_cons_cons,Nat.zero_mul,Nat.add_zero] using
                     congrArg (x::·) (ih ys (by simpa using len))

theorem permissible {L m k : ℕ} {a b t : List ℕ} (le : Forall₂ (·≤·) a b)
    (lo : 0 < m) (hi : m ≤ k) (ok : permitted L b t k=true) : permitted L a t m=true := by
  obtain ⟨dim,pos,hL,room,last⟩ := of_decide_eq_true ok
  apply decide_eq_true
  refine ⟨dim,lo,hL,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.add_le_add (dot_le t le) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hi 1))) room
  · rcases last with eq|lt
    · exact Or.inl (by omega)
    · exact Or.inr ((Nat.mul_le_mul_right _ hi).trans_lt lt)

/-- Deleting any chosen occurrences from a valid schedule preserves physical feasibility. -/
theorem clip_from (L : ℕ) (moves : List Move) (a b : List ℕ) (dim : a.length=L)
    (le : Forall₂ (·≤·) a b) (desired : List (List ℕ)) (inside : desired.Sublist (inventory moves))
    (ok : run L b moves=true) :
    ∃ms, inventory ms=desired ∧ run L a ms=true := by
  induction moves generalizing a b desired with
  | nil =>
    have e : desired=[] := List.sublist_nil.mp inside
    exact ⟨[],e.symm,rfl⟩
  | cons m rest ih =>
    obtain ⟨t,k⟩ := m
    obtain ⟨allowed,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ht : t.length=L := (of_decide_eq_true allowed).1
    change desired.Sublist (replicate k (canon t) ++ inventory rest) at inside
    obtain ⟨u,v,uv,ut,vt⟩ := List.sublist_append_iff.mp inside
    obtain ⟨n,nk,e⟩ := List.sublist_replicate_iff.mp ut
    have small := advance_le t le nk
    have len : (advance a t n).length=L := by simp [advance,dim,ht]
    obtain ⟨ms,eq,runTail⟩ := ih (advance a t n) (advance b t k) len small v vt tail
    subst desired
    subst u
    by_cases z : n=0
    · subst n
      rw [advance_zero a t (dim.trans ht.symm)] at runTail
      exact ⟨ms,by simpa using eq,runTail⟩
    · exact ⟨(t,n)::ms,by simp [inventory] at eq ⊢; rw [eq],
             Bool.and_eq_true_iff.mpr ⟨permissible le (by omega) nk allowed,runTail⟩⟩

theorem clip (L : ℕ) (moves : List Move) (desired : List (List ℕ))
    (small : desired.Subperm (inventory moves))
    (ok : run L (List.replicate L 0) moves=true) :
    ∃ms, (inventory ms).Perm desired ∧ run L (List.replicate L 0) ms=true := by
  obtain ⟨l,perm,sub⟩ := small
  obtain ⟨ms,eq,run⟩ := clip_from L moves _ _ (List.length_replicate ..) (List.forall₂_refl _) l sub ok
  exact ⟨ms,eq ▸ perm,run⟩

end ToroidalSide50PairLayers

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

abbrev Shape := List ℕ
def mono : Shape := [0,0,0,0,0,0,0,0,0,2]
def one : Shape := [0,0,0,0,0,0,0,0,1,1]
def two : Shape := [0,0,0,0,0,0,0,1,0,1]
def three : Shape := [0,0,0,0,0,0,1,0,0,1]
def four : Shape := [0,0,0,0,0,1,0,0,0,1]
def five : Shape := [0,0,0,0,1,0,0,0,0,1]
def shapes : List Shape := [mono,one,two,three,four,five]

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem pairShape (A : Finset K) (pair : A.card=2) : canon (counts 10 A)∈shapes := by
  have known : (parts 10 2).all (fun p=> decide (canon p∈shapes))=true := by decide +kernel
  have mem := parts_mem (counts 10 A)
  rw [counts_length,counts_sum 10 (by decide),pair] at mem
  exact of_decide_eq_true (List.all_eq_true.mp known _ mem)

local instance : BEq Shape := instBEqOfDecidableEq

def freq (l : List Shape) : List ℕ := [l.count mono,l.count one,l.count two,l.count three,l.count four,l.count five]

theorem freq_sum (l : List Shape) (known : ∀s∈l,s∈shapes) : (freq l).sum=l.length := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have m := known r (by simp)
    have earlier := ih (fun s hs=> known s (List.mem_cons_of_mem _ hs))
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [freq,mono,one,two,three,four,five] at earlier ⊢ <;> omega

theorem sub_of_freq (l u : List Shape) (known : ∀s∈l,s∈shapes)
    (sub : List.Forall₂ (·≤·) (freq l) (freq u)) : l.Subperm u := by
  apply List.subperm_iff_count.mpr
  intro t
  by_cases mem : t∈l
  · have h := known t mem
    simp only [shapes,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [freq,List.forall₂_cons] at sub
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sub.1
    · exact sub.2.1
    · exact sub.2.2.1
    · exact sub.2.2.2.1
    · exact sub.2.2.2.2.1
    · exact sub.2.2.2.2.2.1
  · simp [List.count_eq_zero.mpr mem]

abbrev Policy := List ℕ × List Move

/-- A collection of valid schedules covers arbitrary pairs when its six
class counts dominate every distribution at the stated size. -/
theorem of_cover (n : ℕ) (plans : List Policy)
    (valid : ∀p∈plans, freq (inventory p.2)=p.1 ∧ run 10 (List.replicate 10 0) p.2=true)
    (cover : ∀v∈parts 6 n,∃p∈plans,List.Forall₂ (·≤·) v p.1)
    (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (bound : ids.length ≤ n)
    (pair : ∀i∈ids,(R i).card=2) : ToroidalLinkedPairs.joint R ids.toFinset := by
  let raw := ids.map (fun i=> canon (counts 10 (R i)))
  have known (s) (hs : s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact pairShape _ (pair i hi)
  let v := [raw.count mono+(n-ids.length),raw.count one,raw.count two,raw.count three,raw.count four,raw.count five]
  have mass := freq_sum raw known
  have len : raw.length=ids.length := by simp [raw]
  have sum : v.sum=n := by simp [v,freq] at mass ⊢; omega
  have mem := parts_mem v
  rw [sum] at mem
  obtain ⟨p,hp,sub⟩ := cover v mem
  have ⟨size,ok⟩ := valid p hp
  have less : List.Forall₂ (·≤·) (freq raw) v := by
    simp [freq,v,List.forall₂_cons]
  have both : List.Forall₂ (·≤·) (freq raw) (freq (inventory p.2)) := by
    rw [←size] at sub
    simp only [freq,v,List.forall₂_cons] at sub ⊢
    exact ⟨by omega,sub.2⟩
  obtain ⟨ms,perm,run⟩ := clip 10 p.2 raw (sub_of_freq raw _ known both) ok
  exact execute R ids nd ms perm run

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def valid18 (p : Policy) : Bool :=
  decide (freq (inventory p.2)=p.1) && run 10 (List.replicate 10 0) p.2

def span00 : Shape := [2,0,0,0,0,0,0,0,0,0]
def span01 : Shape := [0,2,0,0,0,0,0,0,0,0]
def span02 : Shape := [0,0,2,0,0,0,0,0,0,0]
def span03 : Shape := [0,0,0,2,0,0,0,0,0,0]
def span04 : Shape := [0,0,0,0,2,0,0,0,0,0]
def span05 : Shape := [0,0,0,0,0,2,0,0,0,0]
def span06 : Shape := [0,0,0,0,0,0,2,0,0,0]
def span07 : Shape := [0,0,0,0,0,0,0,2,0,0]
def span08 : Shape := [0,0,0,0,0,0,0,0,2,0]
def span09 : Shape := [0,0,0,0,0,0,0,0,0,2]
def span10 : Shape := [1,1,0,0,0,0,0,0,0,0]
def span11 : Shape := [0,1,1,0,0,0,0,0,0,0]
def span12 : Shape := [0,0,1,1,0,0,0,0,0,0]
def span13 : Shape := [0,0,0,1,1,0,0,0,0,0]
def span14 : Shape := [0,0,0,0,1,1,0,0,0,0]
def span15 : Shape := [0,0,0,0,0,1,1,0,0,0]
def span16 : Shape := [0,0,0,0,0,0,1,1,0,0]
def span17 : Shape := [0,0,0,0,0,0,0,1,1,0]
def span18 : Shape := [0,0,0,0,0,0,0,0,1,1]
def span19 : Shape := [1,0,0,0,0,0,0,0,0,1]
def span20 : Shape := [1,0,1,0,0,0,0,0,0,0]
def span21 : Shape := [0,1,0,1,0,0,0,0,0,0]
def span22 : Shape := [0,0,1,0,1,0,0,0,0,0]
def span23 : Shape := [0,0,0,1,0,1,0,0,0,0]
def span24 : Shape := [0,0,0,0,1,0,1,0,0,0]
def span25 : Shape := [0,0,0,0,0,1,0,1,0,0]
def span26 : Shape := [0,0,0,0,0,0,1,0,1,0]
def span27 : Shape := [0,0,0,0,0,0,0,1,0,1]
def span28 : Shape := [1,0,0,0,0,0,0,0,1,0]
def span29 : Shape := [0,1,0,0,0,0,0,0,0,1]
def span30 : Shape := [1,0,0,1,0,0,0,0,0,0]
def span31 : Shape := [0,1,0,0,1,0,0,0,0,0]
def span32 : Shape := [0,0,1,0,0,1,0,0,0,0]
def span33 : Shape := [0,0,0,1,0,0,1,0,0,0]
def span34 : Shape := [0,0,0,0,1,0,0,1,0,0]
def span35 : Shape := [0,0,0,0,0,1,0,0,1,0]
def span36 : Shape := [0,0,0,0,0,0,1,0,0,1]
def span37 : Shape := [1,0,0,0,0,0,0,1,0,0]
def span38 : Shape := [0,1,0,0,0,0,0,0,1,0]
def span39 : Shape := [0,0,1,0,0,0,0,0,0,1]
def span40 : Shape := [1,0,0,0,1,0,0,0,0,0]
def span41 : Shape := [0,1,0,0,0,1,0,0,0,0]
def span42 : Shape := [0,0,1,0,0,0,1,0,0,0]
def span43 : Shape := [0,0,0,1,0,0,0,1,0,0]
def span44 : Shape := [0,0,0,0,1,0,0,0,1,0]
def span45 : Shape := [0,0,0,0,0,1,0,0,0,1]
def span46 : Shape := [1,0,0,0,0,0,1,0,0,0]
def span47 : Shape := [0,1,0,0,0,0,0,1,0,0]
def span48 : Shape := [0,0,1,0,0,0,0,0,1,0]
def span49 : Shape := [0,0,0,1,0,0,0,0,0,1]
def span50 : Shape := [1,0,0,0,0,1,0,0,0,0]
def span51 : Shape := [0,1,0,0,0,0,1,0,0,0]
def span52 : Shape := [0,0,1,0,0,0,0,1,0,0]
def span53 : Shape := [0,0,0,1,0,0,0,0,1,0]
def span54 : Shape := [0,0,0,0,1,0,0,0,0,1]
def span55 : Shape := [1,0,0,0,0,1,0,0,0,0]
def span56 : Shape := [0,1,0,0,0,0,1,0,0,0]
def span57 : Shape := [0,0,1,0,0,0,0,1,0,0]
def span58 : Shape := [0,0,0,1,0,0,0,0,1,0]
def span59 : Shape := [0,0,0,0,1,0,0,0,0,1]

end ToroidalSide50Pairs

namespace ToroidalSide50PairMixed
open List ToroidalSide50PairLayers ToroidalSide50Pairs

abbrev Zero : List ℕ := List.replicate 10 0

def tripleTypes : List Shape := ((parts 10 3).map canon).eraseDups

theorem triple_type (A : Finset K) (size : A.card=3) : canon (counts 10 A)∈tripleTypes := by
  have mem:=parts_mem (counts 10 A)
  rw [counts_length,counts_sum 10 (by decide),size] at mem
  simpa only [tripleTypes,List.mem_eraseDups] using List.mem_map_of_mem (f:=canon) mem

/-- A single oriented row can start a schedule that assumes these upper bounds on occupancy. -/
def start (e z kind : Shape) : Bool := decide (canon z=kind) && permitted 10 Zero z 1 &&
  decide (List.Forall₂ (·≤·) (advance Zero z 1) e)

structure PairTail where
  cap : List ℕ
  bound : List ℕ
  moves : List Move

def tailOK (p : PairTail) : Bool :=
  decide (freq (inventory p.moves)=p.cap) && run 10 p.bound p.moves

/-- Add formal monochromatic pairs up to the certified capacity, then discard them. -/
theorem choose_tail (n : ℕ) (plans : List PairTail) (raw : List Shape)
    (known : ∀t∈raw,t∈shapes) (limit : raw.length ≤ n)
    (valid : ∀p∈plans,tailOK p=true)
    (covers : ∀v∈parts 6 n,∃p∈plans,List.Forall₂ (·≤·) v p.cap) :
    ∃p∈plans,raw.Subperm (inventory p.moves) ∧ run 10 p.bound p.moves=true := by
  let big := raw ++ List.replicate (n-raw.length) mono
  have inside (t : Shape) (ht:t∈big) : t∈shapes := by
    rcases List.mem_append.mp ht with old|fresh
    · exact known _ old
    · have eq := (List.mem_replicate.mp fresh).2
      subst t
      simp [shapes]
  have mass : (freq big).sum=n := by
    rw [freq_sum big inside]
    simp [big] <;> omega
  have mem:=parts_mem (freq big)
  rw [mass] at mem
  obtain ⟨p,hp,sub⟩:=covers _ mem
  obtain ⟨cap,good⟩:=Bool.and_eq_true_iff.mp (valid p hp)
  rw [←of_decide_eq_true cap] at sub
  have keep : raw.Subperm big := (List.sublist_append_left ..).subperm
  exact ⟨p,hp,keep.trans (sub_of_freq big _ inside sub),good⟩

theorem one_of_cover (plans : List PairTail)
    (valid : ∀p∈plans,tailOK p=true)
    (ready : ∀p∈plans,∀a∈tripleTypes,∃z,start p.bound z a=true)
    (covers : ∀v∈parts 6 15,∃p∈plans,List.Forall₂ (·≤·) v p.cap)
    (R : K→Finset K) (x : K) (ys : List K) (nd : (x::ys).Nodup)
    (three : (R x).card=3) (size : ys.length ≤ 15) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::ys).toFinset := by
  let raw := ys.map (fun i=> canon (counts 10 (R i)))
  have known (s : Shape) (hs:s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hs
    exact pairShape _ (pairs _ hi)
  obtain ⟨p,hp,sub,good⟩:=choose_tail 15 plans raw known (by simpa [raw] using size) valid covers
  obtain ⟨z,hz⟩:=ready p hp _ (triple_type _ three)
  obtain ⟨hs,le⟩:=Bool.and_eq_true_iff.mp hz
  obtain ⟨kind,ok⟩:=Bool.and_eq_true_iff.mp hs
  have len : (advance Zero z 1).length=10 := by
    have eq : z.length=10 := (of_decide_eq_true ok).1
    simp [advance,eq]
  obtain ⟨l,perm,take⟩:=sub
  obtain ⟨ms,eq,runTail⟩:=clip_from 10 p.moves (advance Zero z 1) p.bound len
    (of_decide_eq_true le) l take good
  apply execute R (x::ys) nd ((z,1)::ms)
  · change (canon z::inventory ms).Perm (canon (counts 10 (R x))::raw)
    rw [of_decide_eq_true kind,eq]
    exact List.Perm.cons _ perm
  · exact Bool.and_eq_true_iff.mpr ⟨ok,runTail⟩

end ToroidalSide50PairMixed

namespace ToroidalSide50PairMixed
open List ToroidalSide50PairLayers ToroidalSide50Pairs

def afterMoves (e : Shape) : List Move → Shape
  | [] => e
  | (z,k)::ms => afterMoves (advance e z k) ms

theorem run_append (e : Shape) (head tail : List Move) :
    run 10 e (head++tail) = (run 10 e head && run 10 (afterMoves e head) tail) := by
  induction head generalizing e with
  | nil => simp [run,afterMoves]
  | cons move rest ih =>
    rcases move with ⟨z,k⟩
    simp only [List.cons_append,run,afterMoves,ih,Bool.and_assoc]

theorem prefix_of_cover (n : ℕ) (plans : List PairTail)
    (valid : ∀p∈plans,tailOK p=true)
    (covers : ∀v∈parts 6 n,∃p∈plans,List.Forall₂ (·≤·) v p.cap)
    (R : K→Finset K) (xs ys : List K) (nd : (xs++ys).Nodup)
    (ready : ∀p∈plans,∃ms, (inventory ms).Perm (xs.map fun i=> canon (counts 10 (R i))) ∧
      run 10 Zero ms=true ∧ List.Forall₂ (·≤·) (afterMoves Zero ms) p.bound)
    (size : ys.length ≤ n) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (xs++ys).toFinset := by
  let raw := ys.map (fun i=> canon (counts 10 (R i)))
  have known (s : Shape) (hs:s∈raw) : s∈shapes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hs
    exact pairShape _ (pairs _ hi)
  obtain ⟨p,hp,sub,good⟩:=choose_tail n plans raw known (by simpa [raw] using size) valid covers
  obtain ⟨headMoves,kind,ok,le⟩:=ready p hp
  have keeps (ms : List Move) (e : Shape) (dim:e.length=10) (hr : run 10 e ms=true) :
      (afterMoves e ms).length=10 := by
    induction ms generalizing e with
    | nil => exact dim
    | cons a ms ih =>
      rcases a with ⟨z,k⟩
      obtain ⟨hk,ht⟩:=Bool.and_eq_true_iff.mp hr
      have hz : z.length=10 := (of_decide_eq_true hk).1
      exact ih _ (by simp [advance,dim,hz]) ht
  obtain ⟨l,perm,take⟩:=sub
  obtain ⟨tail,eq,rt⟩:=clip_from 10 p.moves _ p.bound (keeps headMoves Zero (by decide) ok) le l take good
  apply execute R (xs++ys) nd (headMoves++tail)
  · simp only [inventory,List.flatMap_append,List.map_append] at kind ⊢
    rw [←eq] at perm
    exact kind.append perm
  · rw [run_append,ok,rt]; rfl

end ToroidalSide50PairMixed

namespace ToroidalSide50PairMixed
open ToroidalSide50Pairs ToroidalSide50PairLayers

private def spanTable : List (List Shape) := [
  [span00,span01,span02,span03,span04,span05,span06,span07,span08,span09],
  [span10,span11,span12,span13,span14,span15,span16,span17,span18,span19],
  [span20,span21,span22,span23,span24,span25,span26,span27,span28,span29],
  [span30,span31,span32,span33,span34,span35,span36,span37,span38,span39],
  [span40,span41,span42,span43,span44,span45,span46,span47,span48,span49],
  [span50,span51,span52,span53,span54,span55,span56,span57,span58,span59]]

private def readMoves : ℕ→ℕ→List Move
  | 0,_ => []
  | n+1,z =>
    let b := z%256
    ((spanTable.getD (b/40) []).getD ((b/4)%10) [], b%4+1)::readMoves n (z/256)

/-- Low five bits are the schedule length, followed by four bits for the
initial envelope, six five-bit multiplicities, and a sequence of eight-bit moves. -/
def unpack (env : ℕ→Shape) (z : ℕ) : PairTail :=
  ⟨(List.range 6).map (fun j=>(z >>> (9+5*j))%32),env ((z >>> 5)%16),readMoves (z%32) (z >>> 39)⟩

theorem getD_truth {α : Type*} (P : α→Prop) (l : List α) (d : α) (j : ℕ)
    (ok : ∀x∈l,P x) (fallback : P d) : P (l.getD j d) := by
  induction l generalizing j with
  | nil => simpa using fallback
  | cons a l ih =>
    cases j with
    | zero => exact ok a (by simp)
    | succ j => exact ih j (fun x hx=> ok x (List.mem_cons_of_mem a hx))

def testMixed (cap : ℕ→List ℕ) (num a b : ℕ) : ℕ→List (List ℕ)→Bool
  | _,[] => true
  | blob,t::ts =>
    decide (List.Forall₂ (·≤·) (a::b::t) (cap (blob%8192))) &&
      (decide (blob%8192 < num) && testMixed cap num a b (blob/8192) ts)

theorem testMixed_sound (get : ℕ→PairTail) (num a b blob : ℕ) (tails : List (List ℕ))
    (ok : testMixed (fun j=>(get j).cap) num a b blob tails=true) :
    ∀v∈tails,∃p∈List.ofFn (fun j:Fin num=> get j.val),List.Forall₂ (·≤·) (a::b::v) p.cap := by
  induction tails generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨room,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp good
    intro v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · exact ⟨_,List.mem_ofFn.mpr ⟨⟨_,of_decide_eq_true hk⟩,rfl⟩,of_decide_eq_true room⟩
    · exact ih _ rest v inside
end ToroidalSide50PairMixed

namespace ToroidalSide50Raw
open Finset ToroidalSide50Pairs ToroidalSide50PairLayers ToroidalSide50PairMixed

abbrev Load := Fin 10 → ℕ
def first (q : Fin 60) : Fin 10 := ⟨q.val%10,Nat.mod_lt _ (by decide)⟩
def last (q : Fin 60) : Fin 10 := ⟨(q.val%10+q.val/10)%10,Nat.mod_lt _ (by decide)⟩
def gap (q : Fin 60) : Fin 6 := ⟨q.val/10,by have := q.isLt; omega⟩
def slots (q : Fin 60) (i : Fin 10) : ℕ := (if i=first q then 1 else 0)+(if i=last q then 1 else 0)
def span (q : Fin 60) : Shape := List.ofFn (slots q)
def nameOfGap (d : Fin 6) : Shape := shapes.getD d.val []
def kind (z : ℕ) : Fin 60 := ⟨((z%256)/4)%60,Nat.mod_lt _ (by decide)⟩
def countInByte (z : ℕ) : ℕ := z%4+1

/-- The canonical shape is computed just once for each orientation of each gap. -/
private theorem rotated : ∀q : Fin 60,canon (span q)=nameOfGap (gap q) := by decide +kernel
private theorem different : ∀d e : Fin 6,nameOfGap d=nameOfGap e ↔ d=e := by decide +kernel

def moves : ℕ→ℕ→List Move
  | 0,_ => []
  | n+1,z => (span (kind z),countInByte z)::moves n (z/256)

def countOf (d : Fin 6) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | n+1,z => (if gap (kind z)=d then countInByte z else 0)+countOf d n (z/256)

def census (n z : ℕ) : List ℕ := List.ofFn (fun d:Fin 6=> countOf d n z)

local instance : BEq Shape := instBEqOfDecidableEq

private theorem count_correct (d : Fin 6) (n z : ℕ) :
    (inventory (moves n z)).count (nameOfGap d)=countOf d n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change (List.replicate (countInByte z) (canon (span (kind z))) ++ inventory (moves n (z/256))).count
      (nameOfGap d)=(if gap (kind z)=d then countInByte z else 0)+_
    rw [List.count_append,ih,rotated]
    by_cases e : gap (kind z)=d
    · simp [e]
    · have ne := mt (different (gap (kind z)) d).mp e
      simp [e,ne,List.count_replicate]

theorem census_correct (n z : ℕ) : freq (inventory (moves n z))=census n z := by
  change [(inventory (moves n z)).count (nameOfGap 0),(inventory (moves n z)).count (nameOfGap 1),
    (inventory (moves n z)).count (nameOfGap 2),(inventory (moves n z)).count (nameOfGap 3),
    (inventory (moves n z)).count (nameOfGap 4),(inventory (moves n z)).count (nameOfGap 5)]=_
  simp only [count_correct]
  rfl

private theorem dot_span (q : Fin 60) (u : Load) :
    dot (span q) (List.ofFn u)=u (first q)+u (last q) := by
  rw [span,ofFn_dot]
  simp [ToroidalPrimeFibers.dot,slots,add_mul,ite_mul,Finset.sum_add_distrib]

def weight (q : Fin 60) : ℕ := if first q=last q then 2 else 1

private theorem weight_correct (q : Fin 60) : (dot (span q) (span q)+1)/2=weight q := by
  rw [show dot (span q) (span q)=slots q (first q)+slots q (last q) from dot_span q (slots q)]
  by_cases e : first q=last q
  · simp [weight,slots,e]
  · simp [weight,slots,e,Ne.symm e]

def bump (u : Load) (q : Fin 60) (k : ℕ) : Load := fun i=> u i+k*slots q i

private theorem bump_correct (u : Load) (q : Fin 60) (k : ℕ) :
    advance (List.ofFn u) (span q) k=List.ofFn (bump u q k) := by
  apply List.ext_getElem
  · simp [advance,span]
  · intro i hi hj
    simp [advance,span,bump]

def checkStep (q : Fin 60) (k : ℕ) (u : Load) : Bool :=
  decide (0 < k ∧ u (first q)+u (last q)+(k-1)*weight q<5 ∧ (k=1 ∨ k*weight q<5))

private theorem step_correct (u : Load) (q : Fin 60) (k : ℕ) :
    permitted 10 (List.ofFn u) (span q) k=checkStep q k u := by
  simp only [permitted,checkStep,dot_span,weight_correct,show (span q).length=10 by simp [span],
    true_and]

def checkMoves : ℕ→ℕ→Load→Bool
  | 0,_,_ => true
  | n+1,z,u => checkStep (kind z) (countInByte z) u &&
      checkMoves n (z/256) (bump u (kind z) (countInByte z))

theorem replay_correct (n z : ℕ) (u : Load) :
    run 10 (List.ofFn u) (moves n z)=checkMoves n z u := by
  induction n generalizing z u with
  | zero => rfl
  | succ n ih => simp only [moves,run,checkMoves,step_correct,bump_correct,ih]

def cap (z : ℕ) : List ℕ := (List.range 6).map (fun j=>(z >>> (9+5*j))%32)

def policy (env : ℕ→Shape) (z : ℕ) : PairTail :=
  ⟨cap z,env ((z >>> 5)%16),moves (z%32) (z >>> 39)⟩

def check (env : ℕ→Shape) (z : ℕ) : Bool :=
  let e:=env ((z >>> 5)%16)
  let n:=z%32
  let w:=z >>> 39
  decide (census n w=cap z) && (decide (e.length=10) && checkMoves n w (fun i=> e.getD i.val 0))

theorem sound (env : ℕ→Shape) (z : ℕ) (ok : check env z=true) :
    tailOK (policy env z)=true := by
  obtain ⟨hc,rest⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨hlen,hr⟩:=Bool.and_eq_true_iff.mp rest
  let e:=env ((z >>> 5)%16)
  have len : e.length=10 := of_decide_eq_true hlen
  let u : Load := fun i=> e.getD i.val 0
  have repr : List.ofFn u=e := by
    apply List.ext_getElem
    · simpa using len.symm
    · intro i hi hj
      rw [List.getElem_ofFn]
      exact List.getD_eq_getElem _ _ hj
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_,?_⟩
  · change decide (freq (inventory (moves (z%32) (z >>> 39)))=cap z)=true
    rwa [census_correct]
  · change run 10 e (moves _ _)=true
    rw [←repr,replay_correct]
    exact hr

end ToroidalSide50Raw

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

def canStart (bound : Shape) := tripleTypes.all (fun k=>(List.range 10).any
  (fun r=> start bound (k.rotateLeft r) k))

theorem start_sound (bound : Shape) (ok : canStart bound=true) :
    ∀k∈tripleTypes,∃z,start bound z k=true := by
  intro k hk
  obtain ⟨r,_,yes⟩:=List.any_eq_true.mp (List.all_eq_true.mp ok k hk)
  exact ⟨_,yes⟩


def Ready (e : Shape) : Prop := ∀k∈tripleTypes,∃z,start e z k=true
def env0 : Shape := [3,0,0,1,1,2,1,1,0,0]
def env1 : Shape := [2,3,1,0,1,0,1,0,1,0]
def env2 : Shape := [3,0,1,2,1,0,1,0,1,0]
def env3 : Shape := [1,3,2,0,1,0,1,0,1,0]
def env4 : Shape := [3,1,0,1,1,2,0,1,0,0]
def env5 : Shape := [1,0,3,1,1,0,1,2,0,0]

def seeds : List Shape := [env0,env1,env2,env3,env4,env5]
def env (j : ℕ) : Shape := seeds.getD j env0

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest0 : canStart env0=true := by decide +kernel

theorem seedReady0 : Ready env0 := start_sound _ seedTest0

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest1 : canStart env1=true := by decide +kernel

theorem seedReady1 : Ready env1 := start_sound _ seedTest1

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest2 : canStart env2=true := by decide +kernel

theorem seedReady2 : Ready env2 := start_sound _ seedTest2

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest3 : canStart env3=true := by decide +kernel

theorem seedReady3 : Ready env3 := start_sound _ seedTest3

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest4 : canStart env4=true := by decide +kernel

theorem seedReady4 : Ready env4 := start_sound _ seedTest4

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem seedTest5 : canStart env5=true := by decide +kernel

theorem seedReady5 : Ready env5 := start_sound _ seedTest5

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One
open ToroidalSide50PairLayers ToroidalSide50Pairs

theorem env_good (j : ℕ) : Ready (env j) := by
  apply getD_truth Ready seeds env0 j _ seedReady0
  intro e h
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seedReady0
  · exact seedReady1
  · exact seedReady2
  · exact seedReady3
  · exact seedReady4
  · exact seedReady5

def validWord (z : ℕ) : Bool := tailOK (unpack env z)

end ToroidalSide50PairMixed.One

namespace ToroidalSide50PairMixed.One.Raw

def checkedWord (z : ℕ) := ToroidalSide50Raw.check env z

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words0 : List ℕ := [0x806908e0cec3b60724114882318900b,0xc8e089012c656e5193a160c4109102b,0xc8a888290604eb6e41457048210524b,0x68e041088ce492e1e6f5e8c4408502b,0x12bc748cb622732e0a08d2944110506c,0x8c8a88128e582e74ce18185e886108946d,0x8068e5e70f62554c1388c6310c88a,0x120e08f2068402c89f601038842210d48c,0xc66108e8884badaaf4a14044128524b,0x10040cd86ca6bcd6b35288a218886a,0xc1210b03ee9daaf149042208849,0xe08029a6ab64954c138884618488a,0xa061a76a4350ece17dc884119888a,0x48c0a1c58a0372e6a3d3a844330882b,0x48e92888c8624103246652a8c0118582c,0x104c868c3076d326e99862088809,0x8048e2246f6272ec35e66082511082b,0xc04881c662eda25df4a848211484a,0x6828e10888cd20a60724f26844300980c,0xe0ae410cc2a96d1498465108aa9,0x80c0ec274ac173adb38886128c80a,0x610ce88da6f3621aa8c22190a29,0x100e04888cf42f5edaa7048018d02a,0x60c04f04ca46d5e44336e982318484b,0x81000b01eea575acf5e84e308886a,0x8020ee62c4ee01f26f5942209488a,0x1290863c5cb01cb65669528ca1108a6b,0x6128c303ef3da47949026088849,0x12003c6a8cba5f5a609d88c10908aa,0x406ac6c8c363324343c38d2884140482c,0xa0802d86a984f3421a6882309c88a,0x60274089455c847378484204889,0x800145e86e63048a4c740844708c8ab,0xe860a1860e7ce6db8a041104889,0x804580ea8639671c710a3084809,0xe0c028886f24f34c726840610908a,0x88292068e201f4ee138806211108a,0x608928c0ee653246a612888c010500b,0xc8688763ade72a44c47288c24204a0b,0xe02888c86346a25724126880309508b,0x42821288ea395a6e33168822308aaa,0x1008061a0c48b882db699062104c8a,0xe0c1e0890c13680e32a806320506a,0x8868a0c547310a4363b148c2020d00b,0x8c123044b247566a193a842520c86b,0x100c5c6ac82eed8e979821110889,0x64220889268613ad33884c120880a,0x292088c8669b4744726940308908a,0xc300a04c4c6eae2a75e888408c82a,0xe0cf24080361bd2a584420a0829,0x1022368288f04842bc604e410428104a0c,0x80e3e0cf218d364b6258c6109884a,0x60088301ef42352bb4e84422148aa,0xc120ea6704e2dd36b9461204809,0x6aa4f0c660a9c51238463094a69,0xa028c302a1a848ee0742526842011d00c,0x60e0cae6dc715e090430908a8,0xa048e2b22354e5ced9041304889,0x4ea40a0e88d66aba71e4a022084a4a,0x100c92848a4c3f36445764886508104b]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords0 : words0.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words1 : List ℕ := [0x60c02d668d9c8db288902100889,0x2162c8c10ec37521e2f4a842240884b,0x81a0c7492a24e72ae6fde70242108886c,0xc300e4a76b26490e29952908110c86b,0x10828e446ce22ec83455288882280a8b,0x410960a3ec43a49e4d7086708484a,0x88492900e346242b2e52a8c2228102b,0x12622a8e88e654e0c7265c04c3104a8b,0xa36908cc06e28d61bba8421310a2a,0x6121a448290e860489f288424110c8b,0x410ea0ed49f2b77944018ca88,0xe06827254b4474e7794944408880a,0xe20680608aad4c7a78444114869,0x4828e8c0858754e625b145c0cc100500c,0xa10869e5cca68da6dde2a1881084a6b,0xa8c881092ae0600ba3e56f30c4110186c,0x1e12dc4e200290ea572d8481208c8a,0x4f0e08304302e06a47264a042a08488b,0x120e44084806f0a41014e0c1084500cc0c,0x8043e288ed375c99065100808,0xc1008a44ef05a40332b4a842530484b,0x40a465a6aaa88a1a78821120869,0xe0c441c82e3d4e1388121108889,0x6040ce26cbe5f264a60c708c500480b,0xa088c2b48e9a538900228c888,0xa0010b12652e356e90ce0184869,0x120e6e02f04e869f59888200ceaa,0xc5412188aa408b222caaaa60022198c2c,0xe8c10426a6204ecb21c653a2a1821184c2d,0xc10d01aa03362cf5280a318c86a,0x120c00ce9e3359ab80823848a8,0xe0c301a90d3da4fca80a6088849,0x82c068ec6cf3426e79005108a89,0x64887637068cd2cd608c83180aa9,0x10060aa2315a27e92a8c20294869,0x1024065508bb5eb36e88a0304849,0x2f108c84c4d2b6a7004228cc28,0x6080eea3046c96017a6842509888a,0x60c180896cc7222a4365b5c84a109888c,0xc081a0aeac8564f68524b4c0c4800482c,0xc0612e652bc162459f394c100880a,0x12068871581669a6c71c2300c809,0x8e880c10f64f321e2f2a840330506b,0xc100eb06cbaaad4184138882338488b,0x292ec4c0e6bd11f9461010aa8,0x12888a028cd46898a474b8902010d28b,0x412ae88ba1670e023dc8860194a8a,0x60010dc1eedb2e92a9c20208869,0x40c180e8890b6485b52bd00a408502b,0x8020ef624ce6a18c6669ea8900211880c,0x8828e920648b4943c60c1004610500b,0x806504a8ca27260e2db52854200486b,0x40602d644b04924c728802818888a,0x6888c665ef260ce24525aa63808e1088a0d,0xe820488661e9a6074c824a68c2101cc8c,0x12908a888e820cae684e18948401091a4c,0x604828e8cf4476da85c142308128a,0xc0e721aac663b60c726884321040a,0x6022e6ed044e64c34da24ce8c451884ac,0x21af424de6072c89f288c4211c28a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords1 : words1.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words2 : List ℕ := [0x1048b828ec9cb2d72a8862388269,0x824b042f3dae52a9c42188228,0xa1c58b448ce68deab64260c8320824b,0x80a06b034e06924363b148c2038c80b,0x10004a0cea37193a9d840129c869,0xe2a9a6ca2474ed55c88a5108289,0x88e0c4274e84124bb148c0419080a,0xe8288900c92aa0660c1263c004408580c,0x12908a088c543668deab6e906020104b,0x8040ad434a25f5a6c6314850010c84b,0x1070be2cc65b5e6857268ce210824a,0x8765b40a8a1f59462110227,0x856b070c7b64f948848108248,0xe0c06f7543a4dc66f9c250808a9,0xe12820cc410da1cd6409894804301904c,0x60c049e1cf62532225f1484600a484b,0x682120cb65a329094e02d804038900b,0x56882276474f67a89446104288,0xc900e446cce5a40ccab283c082720080c,0x61a30e64d3760ef94432842a8,0xa888cf54f364b2a520c26100c29,0x100a220cb6f6602cba2ba8842058480b,0xc0e2258d440f63b562e94848228c44b,0x3c62a4589c1eb220732a3a0c8119426c,0x248ec1c964c60b62257648ca309024b,0x4164cd86cb620c2da2eb828084428c28c,0xc703ee8d03a32af258c22310249,0x83cd86e33254ee7942418c2a8,0x62a12366a5a4b0cc1d9048710082a,0xc1e3cb822e277dec1106508c269,0x2704ab4ba1de0e384c21902a8,0x10880c5419028ec8625b385000c108d08c,0x658a220e63b60184126846319820a,0x1054a232ac5e3ebae36e88c228424a,0xa2ce44aa5ae43de8446190268,0xe2054f4edcca8d318a2104208,0x215410388682c177902310ca88,0xe321e775cce17eb9c41094288,0x103ea236e81618d21fa6842212824a,0x60a406077ee38aaa19421210429,0x102cec48a24b62422f52846628422a,0x81c646b73dac92a702443084229,0x25006b0c82546b31680232948aa,0x5804b042a2375ae52a8c62304429,0x2d8290a41226c38a0e800420d089,0x1238ca20b05aaf722caa844150826a,0xc1abc1e6e38235abb1684412202aa,0xe2258d06ee34e1ed4aa5e092108c26b,0x4309874c6655620373a942138822a,0x4106a1a50d46248dab35e850218442b,0x1038461cf3e7e3a081088287,0xc8288860e724f24dc473c042700908b,0x80e04f648b46274b2e52a982228082b,0x61a04ec8224a2d42046149e882102880c,0x70b822e3c6169d88810a02a8,0xcc08810f62ebd375e8445280a29,0xc2056ea4c964eec9e1cb8280c4411428c,0x81a56b4e8483bb8c10444404289,0xe2cd41ed6662ace3a2538844139428b,0x105806f6e9da9f2a661c6008c82a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords2 : words2.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words3 : List ℕ := [0x2103e30d472a4635232e490a120444b,0x2010dc5eab77c19064184447,0x4432e655a45a58c27090267,0x105808048c0666535ab74a84c2180c4b,0x102cd442a43732e52a8c22484229,0x430ce1c26e275b35e906128c229,0x128a34b25700ec40302caa8461400a6b,0x501cb6c0a467eba02210c2a8,0x848ce60be5336225764890408424a,0xc2008a2e016c60a2ace62a6806211c80c,0x4a868a12e7a459c09084004aa8,0x100c461e50e3b673d29101084429,0xe1ade70b43a764f28c70c2620820a,0x1040d81abbb664a18822298248,0x2ae6e5e405525c58485090448,0x109280574e5e9fad00a1190a28,0x244e854984c6ac8db383c0ca608428b,0x462f220b0401ca4cd1484440a020a,0x12108c06f69ce06982dc986000908a,0xe08566a84cc3466ce6c5b5c94c208088c,0x60c6a3022ecf2175ac614904109c40b,0x12246ac25cd01cb656735294c108c26b,0x20c344640e85a6dd714948308844a,0x8489c7541564bba8c29104268,0x46cf222da4a6eae6a433a661c2410822c,0xa10586ce45ca0574ec02a8cc310446b,0x64220d0e4533aa56084e11142a9,0x728690200c08c00a24bb148801194e0b,0x208506e86c6c996a308260148a9,0xa5a76be66b46ab673e4142c2110424b,0xc426aa272622c6cb2ef3aa02128422b,0x88e5e2a92423560c126806428888a,0x81c32566ab44c66bacf28902430420b,0x42c7658349e3362bd5e84a330422a,0xc0e62f05e3e542ce0c72684c410848b,0xe48a260b26fba9b9042194268,0xe441c5d586860dae32a856110426a,0x66a211746b85c4e6d9423098289,0x67450a2ae49c1de8488088228,0xe0ca624d84e2cb2af2a802148c86b,0x25e20ecc2522ea4e12888a121020a,0x3086d8374d16ef90232884a7,0x650761f324f2aa3842319c469,0x80a6c4ef256e7e06a24389c6210440b,0x212734842ea472c3e6c1450142708440c,0x76305c86944d4ec6b304472044a9,0x86c48a022c15e624c2e3d044908c22b,0x80e749c3267e0cf26984308c409,0x380cbc1af63b52b36084813884a9,0x5c30aeec3b4ca340842438c2a9,0x80012945852b52ede56ce5400e12848ac,0x4081a42e85ec83a24c75c28046610c48c,0x1b0adc20c61024bb1680211a48aa,0x66301a80f42352db4e88a20944a9,0x8820c86967292a84a244c47080508920c,0xe74ad4a1667a4db186118c208,0x48806c1aca235a46412a842711426a,0x108c200644e5b66c4f2a940518486a,0x806d0106ee7dab76098a01808a9,0xc5c72b6166bbfdb1884084208]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords3 : words3.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words4 : List ℕ := [0x60e8a1a3eba2560d55c80e209088a,0x1c900c82a46c40045e7257268881014c4c,0xc344622529ba7f30c410a4268,0x4265a9e30c42362742e2a846129446c,0x842e41e763752cd6088851844aa,0x84456f0983adb61388901204209,0x100a883e743d3221cf8408090829,0x43e9a2ee85420c8a538842421828a,0xc008e0ad402ba6dc675a0210810aa,0x10806e1e86487732442af31c0218886b,0x8585eeab21f94cf8864098248,0x430e822c62f5e703b26882141024a,0xa4d60068c5cede9a063000888,0x12b600281f8e59ab80803108a8,0xa50dc42ea2352bb4e84a418c2a9,0x83034c669d314e310c1188248,0x10603ce4333fa449842a1842a8,0x1018c664a1da2af79821118228,0x20490d69fb677949040098a48,0x61242301cee5214a496a304210ac4ab,0x83e0c8656a7c7e90c45010868,0x42d01cf44d3ab74084272882a9,0xe86026276f02458611f288ca011088b,0x872962af65b544235388c8138428a,0xa084468e012d66aba71eea84108084b,0x4028e366cb0623574462ea88c2148088c,0x61c9e34a2695a4e272a8c2121c22a,0x102cce6a271fd75e84a111c228,0x12006c30ee52b43622aaf440180c4130c4ad,0x80e10f09486c66edaf64e9443008cab,0x12469e42ce3672d23fca882b08424a,0xe5e2aea34b02cc8245b28848148428b,0xc207240594ad33ae30523104249,0x8048c6c423d23db5284a4010829,0xe3612060c90589cce18171480410a0c0c,0x102244ec54b2405a62bd5284e608422b,0x8445e7048e826b46bc1182608828a,0xc8810383cc4692edb3a8c6328086a,0x2926218c50ca4344728802618ca8a,0xc4ab858f656425b1952850308c26a,0x886128e8c84962a53241038806018980c,0xa1008b85cc86356f3528d2108086a,0xc0e1e643cea595a6c3b168c8218c4ab,0x436a0428828e88a4db0463108e89,0x1aaa560ca747f39024094427,0xe0c44426af6dae09714908201440a,0x844362474984c67da6fa8220882aa,0x674602e4c21efeda421090268,0x10a23b8e06f0316f9400384aa8,0x60e0cf45e3ee1484e5b2850050408088c,0xc34461c44f43d5a4fde846a08422a,0xa34c22ade5468a477a8984130428a,0xc2e0b7b21daa8042390467,0x2705463304c58a2da32a884e128820b,0x100a2e3cb430c45a369872283a842348446d,0xa0e6cac6818606ac867b8a42118448b,0x818aa7652e04923dc84a3098289,0x40e5e3e9a6ace491ec038882710c48b,0xa88041874c9b2442a4c4b080910482b,0x8582eb4a0374ee428aa842258422a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords4 : words4.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words5 : List ℕ := [0xe70d61aac414ca526882509c209,0x2140a088692ce4c35e9900220500a,0x8c8eb414c5fa68c86008407,0x892826ae9c8661f389c0110ca89,0xc62b03ecc2316724126844609820a,0x474bc5cc8772e1c335e948220426a,0x434a476c0622eb2444b2a882538422b,0x248e764a1ce03a719994210a0209,0x80e303474cfb2d3148864208449,0xc206ac4f64f4cd3288c67104209,0x20c3e58e018a05e36db6e88e110c44b,0xc3458243e536369e498e1084249,0x874b420f2624eb21c653a982220c22b,0x8729a5e1fb63d2588230a4228,0xe30d618e660c73b268463290209,0xe52ca7035242de384c1384208,0x85824c866d240b6722a56e44a108410824d,0x12f6182ad921ef9460114467,0x2040e68400a148ce3d98501008c0a,0xcda263a6be9bfa024084407,0x46ace088eb23b1f948801218a49,0x120890c842bc4aba4c53408069080aab,0x81012c472a64064d674435266184500482d,0x3a90ec2c8e8ca65232282f0420484c4b,0x6080e8482f4354e6c5b5c88a118108b,0x608765ad65ef0552460b8894010448b,0x37109b67604114260c23194408,0xe2238ecc1d63ac38828204228,0xc30003c2aec2546b31684033144aa,0xc085820655a4d63968cc300c4a9,0x88c10925418d6b2ef3a8c60208c2a,0xae4048023c99b8404020a27,0xc1046302e6c99323acb880528c46a,0xc346a461872e26ddee5286108422a,0x6389a30e65f46db4e84c42042a9,0x4ecbcae1fa3ba88021a0427,0x123a5e5d165a1dcc6b90a10942a9,0x30b47480ae32a43bc01608015084aa,0x8445e9618f424b4541f2684610a828b,0x60c547222d8366cdaaaef188018842b,0xc700e1d96b9e384802184a7,0x18826832cc255431a6842131c289,0x800762460dc3620b2af2a846040c46b,0x8067422f648e8da1e6f2a161c2209042c,0x87662ea46e45ccc66365e964010c40842ad,0x8e6c8db23998862020486,0x83ad04a9fcc6bce90251102a8,0x842f438f63b466433168c034082aa,0x103ef01ea4635e73e49c8200c249,0x62cf434ce372e1e5eef104140422a,0xc081a5668c8254cd328888311040a,0x62a5ec430c84ee0c7265c00a718428b,0xc088e6b1e5ee241278c63014869,0x83e66dc414837f59825200288,0x60883042f25f52db268542088249,0x822be364f65d6439028088268,0x100e3448c45a50af4e28682a846438046c,0xc02346088c62a2ec837a8804250088b,0x10080cac40ea6336cb5284a518082a,0xc3cb06c945346a34e88660902a9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords5 : words5.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words6 : List ℕ := [0x464a3c3f7d29844010266,0x42c2ad8f0214e3638db04a130c28a,0xe06827235f7c1149403208808,0x104ab448c4321ce29952808511426a,0x85860d41eb25ebae3644a052118824b,0x3e8c4816526bb765a0231842a8,0x4160a3288cb6bc99007104828,0x1e88f2bba8cc6b9801308407,0x800586ac254e8335ae23a8cc128042b,0xc24e02c9c3a70332b4a842248c24a,0x42c0a8cecd25f225674a690a008ca4b,0xc066ce652a4ea1673b8a04010c40a,0xc1294201de26be91c20018869,0xe0c00e66db2f5c12403100868,0xa10604ec548303a702b6e8c2628044b,0x854be52de682324636e8d0101024a,0x108e8c92088ad6064ee428aa842220182c,0x1008305440cc5f36e36e88e318044a,0xa0612bc71245469d99ca1004889,0xc064a9a3058475abb16806520c4aa,0xc1008a232f02b364fe48c0430484a,0x1048c66ebae9ae1b9803190228,0x6c80a29fd6993a8840124467,0x40844685e66b474ba365b649c8118044c,0x8849024489e6eae62575e88c2088a2b,0xc800e8a88b824d62e3a99002021526b,0xe1ab066f26114a4db0cc0098209,0x60c703e44ea254ec15c4a082900c48b,0x1008346684ec52e3334a8ca220084a,0xc421a266c2a5324a340846309c4ab,0x1208307096410ecc6ba6980408c80a,0x608c890e9aadae51c42100a28,0xc880e506eae195a25de888009c86a,0xcae97c5da258024120446,0xe52d66ad82476ced55c912200428a,0x60a0ce223bb2d948020398808,0x610240cbb1d94e9900019c848,0x2c10c0766521e32a9061190428,0x103c625a9c4830ccdf405400e51044ac,0x3c06350892560e32c13a8024380c6b,0x106cb45ce43362995e8cc020c269,0xc1e6ac5362ac1278806194268,0x6cb034a2336219d28860314229,0x242dc50f65b4ca34084c600c2a9,0x8442260efc9ab90452042a7,0x348e4c543fafa780253102a7,0x66cc25ce43ab34d608c842802a9,0x12820e0884cc6b54201f263c0c2201508c,0xc3474f2b29d3e3b269001314249,0x856e23054bb60c71480e3208209,0x82c4ea4349e2eba525f4a808430824b,0x81a56a034974edb3880a2214209,0xa609c76b26821662b26904021824a,0xc5c32d0f64f5eae7594a3180269,0xe201e542be177b89080308208,0x12624e18f45921e59481018268,0xeca50a4bac3c18049108427,0xe1272bad965c39864100467,0xe0a68225952c9bd84a8004468,0x2f0356345c18468180446]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords6 : words6.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words7 : List ℕ := [0x123a24315f6ff5a0602042a7,0x60c346a54589cf3bb9460288489,0xa0c52705a4a96f7eba4420084a9,0x334a220288aa04eac98805204c49,0x3492ba60c4abe590423804a7,0x12ec3caa2d47a18406210427,0x5c86aa1425c5c10047094467,0x1a8ef660db5467b894c0108488,0x8c638e397a18081120486,0x41254246aa0455a1c652a944310c42b,0x6088cea36d417c7268423118a89,0xe8a023a4890b06a1a96184e288403210c0d,0x4a0cd01aea255ad31684c101c4a9,0xa880c8e80d874e2cf525e08a300126b,0x654b01a765623db52850009442a,0x6120c300804d6165eccc726806508cc0c,0x40c08c07025df2f4a8463190849,0x618008cd359dab70120184aa8,0x83e2ae224a268d49f2638086119c28b,0x6828e8460590c48db2850010208108b,0x4861a588eb40a344e3bdc8081304c8b,0x88e0a0cda6e2690d6993a14046009906c,0x2460c506a6f1c1104600c487,0x10883e06625ab65ee068555c856108088c,0xc2074e94e5b6ebf9c65004248,0x104c0e449cab04e4c98807188849,0x1238ea2ae65830dab3162c08605042ab,0xc1224589a189e334aa62a16004221c42c,0x80676625ef224d5475c890300848a,0x10489b6fbae0df10a210c2a7,0x102ccc44575349e488c6100248,0x64230768e681724c7148c0409c40a,0x24ee43412a4c3645840b108269,0x8500c3cb42a46bb36a24080263844ab,0x8506e3c42c83b4ca340842818c2aa,0xc2d3474d64ab22e5b3a888240022a,0xa10863c695467a477ac21004889,0x4ac4563c7679086080486,0x61a6cb9f1ceb318023842a7,0xc6cb46a98f2b2ef3a3e240120822a,0xc06207460f7ae65dea480084469,0x256f054ce606a595b1450098100420b,0x41cc674f2375226e79c21190249,0x81c64b82367da6398a00902a8,0xc8a8e02809086da6de0161040005aab,0xc5c7494a4b71d9688201a82a8,0xa02900cea1aa46c69ba269800094c0b,0x102476c2be5f5a4ac18889004249,0xa023a0eec99c8303538880139088a,0x8043042d65ee0254052a680c309440b,0x8209c5ea7c175904301c267,0x12067434b050ca223ad34084a32844ab,0x61a763e5ea2354ec15c848618828a,0x44e62ba47f1c59049080247,0x100680242e14219dcf00030a8869,0x85824d4f2575aef2a9100108229,0xc64c21abe5f5aa56088e20142a9,0x88e066816f0401eb46a25268c010a488c,0x1230e66ff5df4ea4621002a7,0x820c824ea19321c6f3a14100112426b]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords7 : words7.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words8 : List ℕ := [0x490bd335e8cf79043180c27,0xc426ad0be3b46b34e88463002a9,0x1036c866aaadda2eb88821600209,0x62d652ac9a38c04290226,0x65e9854c0301ccc22252680820a420b,0x120e762cd41ed6246acc96148c4211840c,0xa16c624a1f6ae1a9488010b0249,0xe1cc018ca52364dc9802a090249,0xc04486cf232d86274ca2aee9c4220042c,0x40e1874c41ca4492a664a64940509042c,0xa72b125d63dd28864190267,0x5030aeb44d5ab71680634082a9,0x2d21eadf5b79020408406,0x28a1612c2a46ee1458866008a49,0x100630bc5c143b60dab300a14044aa,0x6086248d04ae63a4cc740844b0804ab,0x402701eed68a64a346ba80108c48a,0xed66db943c11027180466,0x30f01096e8335a946308a028c449,0xa04181a3ee65e20e0222526844202840c,0xc8e107462d87650da6453168d200088ac,0xc86801088643324763b16880030d0ab,0x61a30908ee652e0544f26848310ca8b,0x6432e2d271d9ce94e21002a8,0x100c600e58482fed158c412106a9,0x12063ef04234476ede4ace8c2a0804ab,0x500cb87622db2ede9904c0194469,0xe0c08d44ea4626aded36e90e200484b,0xce64f2ebf26a38406118487,0x806427636de5a52d4e138852120048b,0x20c305e6cd6ea4c60c1268ca408840b,0x2700854e023564e6214505b052101040c,0xc6e9c76a42e6ad6ba7073284010826b,0x89012600682d50ec61ea6808101148b,0xc0a6414c8771a4674a296980201c4ab,0x40e10ac3eb2af49948006308849,0xc58ac72e6535ae34a8d42080249,0x800215824ee322e993a84202a046a,0xe2cb2163675e5499c04204228,0x6c4406e8a4474871a89c05104489,0xe4eec3ecc47542026433c042c00828b,0x8c6612c16245f59427000a68,0x82c4696de5ac957145c00e508c24a,0x1044848ccc3b26b2af0003408a49,0xc50bc74e6535ab7608d211802a9,0x4402ed95221bb268081298248,0xc36e62aea594e2c526f98812802aa,0xa645a18bfa3c98428018247,0x668a04212b058da466f5e2a148210462c,0xa7374bc246dd471b421004288,0x8505ca07375db3a9cc0104268,0x23e2c5052549ee3a38101098209,0xa60d430c4575aa72a810120c229,0x6369a30e64d4ec1388408304209,0x84ab01ea5aef218aa16040222422a,0x4541f603f75b7904320c287,0x4541ef4cc5aa756458885014229,0x12449a74c83a7096c138900618c20a,0x466ac58c63ab74aaf0843480249,0xc1af64d5b5ce06994c3008288]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords8 : words8.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words9 : List ℕ := [0xc26ec1cb4626ab2f32a982029026a,0xa58be2ea19927804112c267,0xe5ad140f5ba71a0a20802a7,0x210382252524563d58143084409,0x12ae422454a8a3bf8045194408,0xadeee2a3d49d984c70804a7,0x120e4a26686c2d1ff59801194429,0xa0eb626c804d2b1759041208a29,0xe02d20a36264e08ebd590a1084c0a,0x6028e446cea26b554c10c4418888a,0x6c06d04ae7dac76094a50004a8,0x623322a840ce5eda00018c868,0xe0c849288da2b47ca8026181249,0x3e8690f02092c66f964e140400ccaa,0x100e683430ce5b52ab4a5004c230044b,0x41254348e88c6323aab6e8821400c4b,0x842f422ec5b607217148c8201c20a,0x68e908492f13e461ca8260c0208d40b,0x60c5468a224f6de3e536e98a100c44b,0x80a4634ac18a03726ee2a840141442b,0xa12f60c97289b238400128a08,0x10065644b00c4c52a43a4f28806620460c,0x80c1a205eea254ec114844501c40a,0x80e2aba76724c4135a6880438840a,0x8108e6c48d6462eba701728882328c80c,0xc8a3236f650b874ce18d25e0c8120866c,0xc08702a74ec3754684138942330048b,0xc1020226cd6321c6f193a14142011c46c,0x600746e3470b33aed602c1c203804ab,0x81a74565eba5b60d55c85a008428a,0x521404ce6da1f5a021014487,0x12084e28b034ea2f32b65e844158042b,0x20486456a4e4994c7040b008809,0x64cb7ec14ad1f8402398247,0xa1e5cbc62f658ccdf4e4005250042ab,0x86c36a054962ab46a472628084330c28c,0x106ca26918433a701c6f240308c22a,0xe061a0cde1758a4db2880c011880a,0x6183ec1663538b78405484288,0x12264e32d5abd98101304207,0xc72d66647b66dbd1c27080228,0xa4c29db6e92a8c02218467,0xe6a953a1fe0ed984009c2a7,0xe321cd860e34254265cde52016108c22c,0xc302ac4b64f60c7148048208209,0x80e222480be5ad643c1006800c86a,0x66a46ecb471ce73264a280408428a,0xa0676d874384c71ce73ac2208040a,0x61a66c4d44c257226c10c2601828a,0x10583054729a635aef5e952008422a,0x1018963af23632c831b8840158c28a,0xc10042244c21a625b4c1694808401860c,0x1266ec1cc098b623948c020a8249,0x6422e5cc7edf3a045080227,0x124844c2f241344da63c040d08428a,0x24b66f4c45c3848c09088427,0x26620d24a9aa5c18426020248,0x8696ac21666a46c14db206101020a,0x62a3a363296762cd4303538842068428c,0xa1c556cae6bb6cb1863184228]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords9 : words9.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words10 : List ℕ := [0xc5c20414dd76d9087004287,0x6cb034bc3656ccd34088a52002aa,0x632c270ba3e76ce2c6138906330020b,0x2701abc26d21ea4a340842302c2aa,0xa404eb0a057524da6808710c249,0xc1e32c66db9ab90015042a7,0xe203254e5ebf7b040084267,0xa40601624271bb22180210b4229,0xc649c486c6bb23ac469280218426a,0xedb59f19990e0010405,0xc58dc64a23762995288e0190269,0x2042109ae26c5eefcf146400c469,0xe3eaa2ef24f24b55c8445308289,0x120c1aa63e665a6ec6a3168c230204ab,0xc2cb46ae83352bb268c40488249,0x856be70b62560c15c88c408c289,0x106a26993a9fc58404124267,0x384c70429a3a6cc6b34e8c072842ab,0xe064234c43eba4f52464628802928040c,0x104c6052b7b1998061410287,0x62a6225dce99d90600a0227,0xc0a486e52126245cd84860449000c4b,0x60c8a02f46da0226072a89c20108c8b,0x120a041c58a22152702b26846019c64b,0x68c8a0410644ada77ea5e9862000e6b,0xa0c08b474a7d6d2f31480090869,0x6e0cd03ef5dab71694621884a8,0x1092868c8a1c44cc15c04e00050152ab,0x8128e2c16ccb4da1e2f4a802430c84b,0x80210743cb070204a3a5be04008a41046ad,0x800b01048ea2f32e93a900240086a,0xa0c663ec472f5c84ea69c0600848a,0x6122a4c34b0162cb6c632a8800260440c,0x1044cc52b02a42b64fee884918024a,0x8570a584cd5baa426810210c409,0x71048a082a75247637284a1c0128480b,0x82c68a01eae2e3625aa880031c42b,0x125a1cc468d442de4da66e0c6700c24b,0x100c92572dccd32680c2208808,0x8f30c90db38282b8c60300c08,0x612565ebe1ca42434d52880c121048b,0x2880a764e8ccc6bb668ca1c04080c0b,0x12761ce94674de71a6642c2100c24a,0x20e443e74f64f549f388c4510c48a,0x61a300eec5b02b4e12884c0284a8a,0x124e406e6c16325921ab086221424a,0x61a505834ee5b60543adf05402042ab,0x100c582ce81e2eb236a72a842049042b,0xc10480eec9c656274195e16184101482c,0x1204083622b430285c562fd23a006048862d,0xc0088d46bdb3adf10e0100aa8,0x67720aa5a65cd609c630882a8,0xc065c50a2f22c6062db52856008846b,0x1020e04e9e1d561a3d3a804511c22a,0xa7290a477e786a8a800104a88,0x416d30ed9c98680e4008a07,0x4120290f6309862521e334a8442288c4c,0xc0a80b06c8e24ae74195e8c40114c6b,0x276c842e9a63c4cc71809004209,0x44058c456aab649e50c86180229]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords10 : words10.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words11 : List ℕ := [0xc70475a4bf799142700c267,0x856d84cba6072555b5c858208028a,0x10844e6c8a8e20ae48423d3e0807088c2c,0x121b7371e026c71c23014207,0xe6acc3ef25548db38500ce508028a,0x82c42f2a23624aee53a940230c22a,0xe5e7228c7edc39428100267,0x80aac0c10cee65f2e62ca84a4100c4b,0xe5e2ab0ea613a765b2888e038020a,0x2886e245c9c7802c100426,0x408122422b2201eae423d3a16000419c62d,0x474a853c5da4988a8080247,0x8249a1fe9bd3a900311c227,0x8a349abef900420c4a5,0x4504163ae22ec835a838002450428a,0xa526e5523ab779480190247,0x126c1f3658a25217d704c00a0249,0xe1ab034e81724db1484601a4209,0x10343044bc2f5acf5e808628046a,0x1030e63ab61668eada2ea8942048420b,0xc4860e876cb621a2f528ca418422a,0xc24f0466536699ba001098228,0x65ec46a1ce154c92684e4010289,0x424a220de1e626f141b8c4002c26a,0x10583ec8de2a56cec1383c008a10020b,0x860b46c66deb3636494e0200249,0x12263a74bfc1a18808094247,0x84454d6f44d3adb285c050418020a,0xe5ed09ff5cf9084010226,0x42ade44f65b60b55c8502280289,0x452a1a8e3d98140110286,0xc50c22ebe3b24a34080442942a9,0x20b8249dcc4eab80032a02a8,0x82c4928b623af2a8003490228,0x120a3a626eb16bf3a820200428,0xe0a723652b96dc39444200468,0xed6744c1aacc9e59425108468,0x10f442984137bf8409204407,0xc10a47000e3df1d84e0014aa8,0x4908e828886ce5b340c5c80a1081a8b,0xc062a5460dec4583a4e5b3850014218040d,0x88684685ed41ecca526846201ca0a,0xe08305c64aeeaa4bb1690203104aa,0x800929c6bb621c11003094a68,0x20c0054642f77cca3142218c6a9,0x2b9706431336388804804a7,0x10040cd8723eb752af26846230884a,0x74d030f03b46b34e8c244002a9,0x45420888a5236ab256e38044031484b,0xc0e3460ac6cd6aeef3a948030042a,0x8a0724e9e4762bd5e4c046900842a,0x100a04ce38c9df9b008510c808,0x3408c2744a372ec13a840540066a,0x2081a0620a5da659690200246a9,0x100630a4625c1828dab35e80c038846b,0xe1210888cdec1ab268044189049,0x748aee5ccfaac58c48100427,0xe0c88a5c1debd0047010a27,0xe0210c41ca07042ba4fe48c0708c84b,0x86c1eb715c0f594021982a7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords11 : words11.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words12 : List ℕ := [0xe08d66a82663a48e0c1268c6508880b,0xc10426a76d6f2ca505a64d29cc200046c,0x60c20442e1c224d16cf26800709c40b,0xc105806f6ce5672ba32e665204118082c,0xa105216ac76f42a3221a68c201a044b,0x429a44e45b24cd1684670142a9,0x860b020ce632ab2e50ca1288229,0x80c8e5026f5dac15e90a3008869,0x408b86ac9aeb35e8844300869,0x127618d8a23364ba679c4020c249,0x846ac54f05f5ae34a8544080249,0x804f6160edb71f5a460004a08,0x120c0edc64ae751c58682cba984028486c,0x61200f4349e4c334ebf84072848aa,0xc201ab2f46116bb26846029c209,0x46a40cf7abe9a002204406,0x4800c247bac599000a10c467,0x1256a070cc612c9e1ca688a111828a,0x8900e201e99b624275280400ac82a,0x850265c42ae534ca34e80a60902aa,0x25e42f2bc3a77e0c71866080209,0x810244e169c2f362194800122844a,0x88c8602f2f46024db5c280ca0088e8b,0x1042a25c3bd232e02d8062504209,0xc6ac66ea66d56447352662c4200426b,0xe62ec1ce817487035388c4129428a,0x1254b4589c6562d75e8d60084229,0xa526428a5a19b8420130227,0xa56ea60965470a46ddc9ce000828a,0xc5c2ce825df52af04c0290248,0x81c5214f5e9c9a02400c207,0xa408e0cf795f5a0020108a7,0x312bb8255ab3004058c2a7,0x676ce67695c4a246a47242500428a,0x2702eb0f4395a763716280c205842ab,0xa212dbbcc6b900140c206,0x824ea42f05a41d6444b084a00822a,0xe3656351dcf3d8027210267,0xe42f44a3bd42dc70426400288,0x206a6c8209dcca46080430246a9,0x81c2eaa70dc26c64c234e88241982ab,0x46aa46caa1c3672652170240011422b,0xa4666eaedb214f3b001088248,0x58ea4292dc6ee04e52df0d230004aa,0x50309092205aaf732a8c6038486a,0x872de70eb944e765c5b24a100420a,0xe5d41259bde80a3020266,0x100412c0383667c5af1005280849,0xe10582cd41edebae36e88e020844a,0x125ab9c33fb300473802a6,0x102cb470ce635eb36490a1300249,0x12486a9ec5ba17e49005098248,0x866a05022a4db541988a0024289,0x422a448d61e3a161d1a3d00250a422b,0x6f2a8c731bb8803500486,0x2ba4eda68b29b35882238c408,0xc08541a633ac7cb8088104468,0x120426c0a1ab598082198487,0x8000e3048bc6b5ac15e8c8608066a,0x60e53e44a0ce825ad0881190849]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords12 : words12.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words13 : List ℕ := [0x120ed610f69ac1e79824008a48,0x81012461e9a424b98c03a800711466b,0x6085cec482a5346a34e84a508c4aa,0xc0a06c55ccfa44d804b004888,0x120e8a04c81666a46b8894980101100b,0x12828e84888c86346a4726280403105a8c,0x40822b676401f62bd5e66086409442b,0x80010b01ea66356e9528ce008c86a,0xeeaf0d4b8f7c12043100487,0x410247680b03620b2af2a880048c86b,0x60a10426054e85ebaed385010c118060c,0x2045e2042e260d95b5c50018200448b,0x30e42eea235a763b168c203942aa,0xc8a50daebbae9a080100627,0xe888c8a066a254e9714840202100a,0x12008a6c2444ebe7c0a4040048a9,0x100a1c00f6e23656d271e098c00848ab,0x12508cda3e2ecd3256366080c42006ab,0x60c4ab4746db26e2a4c41180618046b,0xc06306ca438ce643368aa940140446b,0x12068e6c1ce8614838e7986110888a,0x4081a5f624960c75c8106004489,0x26630eaf64f5e72336e9c2328024a,0x8c82063a5ab2561c764c58e084e1104cad,0x40a109e70f2372e769a94940021484b,0x60048e63f4a44246a4740880c0044ab,0x1092048208e60e9f186a2686080001968c,0x108cbede8ada574f80c6000c48,0xc809024120e884e04321c2f2a800130946d,0x108a842c30a036ee4a3aab0401504a4b,0x41ad65ef01f4ea5388462120289,0x810760ea6c6201eae423a1419040212486d,0x12729874b44430ae1c653a9c0130822b,0x672a034e26d163e5338948120820a,0x85ef02c4ea6e06b9f1462094289,0x80c909a62da32cc3a1540280062210aac,0xc0800d86aa0375ac12a886328486a,0xa20d92e5a5ebd4f80c7088228,0x8100cea56ec4f2e65de988308086a,0x40c90ac6cb35eab268840388a49,0xc0e445c64ec637274e0d2990100046b,0x100a86523849bfe99028080848,0xe1030b84a3c63321e413a806530446b,0xc26da2ef6302cb223aa842041826a,0x106eea1adc5266a46c371698401942ab,0xa19c959dcdf0123010286,0x1068d86c98435ae55e70208300422a,0x60c2044ec244d16c1263c040901440b,0xc58a24ae45b5642193a84c311026a,0x123a3eac54a032b475a628104230828b,0x61a443066f24f344c47268c0810c28b,0xcb8a673632a9d8c60214467,0xa0892908cab64b6699800201249,0x82eb054a3cebb148042318208,0x2670d9b72f96888038c2a7,0x120e763eeb70424e72415c984700048b,0xa1e005c306caba4c02308212984aa,0x2a3e00f6985acc35b308424044a9,0x660b430ec3732d31484a0408249,0x634bc1d5214a4b71680212a42a9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords13 : words13.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words14 : List ℕ := [0x66204108e88c932402a7065102410102c,0x40ae0ca39ba780020b0466,0x28a0c9aa3ba4fee8804098a48,0x123a24534555eb90e3084207,0x44a9677d647c3902a004227,0x10341eb24ad02cda36632a80a238826b,0xa34b01aaa5f60684f26848321020a,0x1e9038c85717f79061118287,0x1c90f3e7e36ea860008446,0xc6eb076b82e74bad6e9244028026a,0x100c00a248695b1bd28ca1014869,0x30b474a65b32e92a9460384269,0xceaaee5146df33000104467,0x87620e63241a76b9804094228,0x103432d4e3a8cc3f80c5280208,0x46822b448ec1caebd3a5e082521022b,0x85042b8c83b46b31680254082a9,0x66a24b672ac3ec8661f3828100321428c,0x6c8a4870cce26ae9eeb023000249,0xa52b8c5c9998048110226,0xc5468373a9bc78424290428,0x49eb2f5edcb2003108426,0x1000742a624f9fc58428090428,0x10043408487672575ad314890108864b,0xc665ea26a9a6ccec15c38146508828b,0x8c92908e888a8640183a5e180021089e6d,0x608b8a2370cdac12a8043384a69,0x4ecca9fd675ba9822110427,0x1210f62cd6d4322e5a3c5cd2850120062c,0x690880064421eb24412f33a70140210906d,0x100eea08e2bad360558540100a09,0x8445e8c06966124db5c814100c88a,0x6908c881241bad6444b002810102a,0x4541048d806d644dae55e8ce400082b,0xe0806a054f6254cd32884a211080a,0xa6b30be5669daa71c6110c228,0x69e88a552df00ce80a2014ca8,0x6081c0ce4a6322aa3cf080319886a,0xa429c2ce837524da6842628c249,0x80e0cd85624b241babd004718882a,0x1c645c9a62e64d36b26088c31880aa,0xc0a30028690a46cb6d472a8902028508c,0x86c5ac2a0f2a41082a88c4210ca8a,0xe0800d834d63648195b5280e118c86b,0x120608d632baf0cc346128888138080b,0xe38ee2042b677c12a9405284269,0x106074431d95b704231a02a7,0x100086bee6c8c6b34e8808180aa9,0x800300634943b46b34e80044846aa,0x88c8e02b875522e5b4e8c821010ab,0x367254ec1aea24164c385c530cc111000c,0x120830486b204ab26e412a3a100620446c,0xe62bc6eba59f1c098c30802a8,0x4920c76201aa35a46652a902111882b,0x12060c3c509c5324a31680a10206aa,0x60892a0cdcada41802a008a48,0xe5e5970dcdb60198940010288,0x6d1626949c78c88000466,0xe1ce768194c6a25269401028209,0x8304294ea52db234e84a40942a9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords14 : words14.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words15 : List ℕ := [0x648a044f44d4e2c4114840b08c20a,0x458d4429c6f62b75e8ce2184229,0x6022cc234a4b752b228804150840a,0x602400ec9a5a1fd75e88e0018469,0x20cbe1aea0a1669a526940102080a,0x284127232a6f5d4319420308889,0x8e3e696a3c10883018406,0x1008009a429e3324bb1680023188aa,0xa0c5244e62796c66b94230184a9,0x64a9a6cb5bad34088643042a8,0x88e6f12d270a46b96a42000caa9,0xc5460eca2572ee53a3e14c118422a,0x8041a6820e653607425268c8002040b,0x120690b2ec4e2ccc67a89402300a0a,0xe0c442c982ac8254694c0000521840b,0x85c9a62e65f5ac76085630042a9,0x435162eb2e26dcb1023384228,0x21ac468ba25349f2888012a0289,0x5886b8d5dfdb01a0100406,0x10309a18965f284a24db00c119820a,0x2088c3460c0333ae34a80a330084a,0x442f244f62532466f2a66180510c22b,0xa2a9e30d04638a4b71680214942aa,0x81c2f73cdc99008184246,0xcc81ce3a3978081028486,0xa44e860c99674aa948c4610c209,0x12287644f5da1fde9462090469,0xe42f22cbe3b24b246e48c0530824a,0x44ec24ee1f5674193a6610220a026b,0x28e3608584919dcc70066090889,0x63c4a3858be532449c080a90842aa,0x8529a56c9cc39c080872042a8,0xc0ace90ae701bb6cb0405190a29,0x61a44e1ca49cc5300e8004208,0x650dc48ae5324a31680c209c2a9,0xc54184e6cd83622ded36490e108c24b,0x832b042f46116bb268462310209,0xc0a04b458ec2732d72a84a028c82a,0x47247d73fc9846c000246,0x806420c36be4d4ec138800a20060a,0x72c40a1aea255467a69c2101c289,0x242de44ac6124db5c8124088289,0x34ea2a9da426371684003a02a9,0xc025c8a73d9e39140000687,0x268d434aa402eba77b8982140020a,0x46836ba2a9a30b4c72628040350828b,0xe1008e09fa7ab80402208a7,0x40a281606f7dfb59080284808,0x460588c8a1a6336cb52810310482a,0xc5446acec272ed75e84c220c229,0xc1adc4af62546d316848401c2a9,0x5006d824d63ac1a18064118428,0xa0c1c1aa022a4277218d214042003446c,0x834ac28a4632eb35e80a0504229,0x6182c4454b538b2bb8041604289,0x676ac47f2caba71a006100248,0xe716f3a466df5b8010802a7,0x844566a2024e01f17a6844103028a,0x430e038c83732af2a8021700229,0xa72e06ae27738505467ac8008028a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords15 : words15.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words16 : List ℕ := [0x40c1e64ac44f5b6da3a982228442a,0x5ad957c8725c54d285c1000269,0x72ebf79fdea840010226,0x6cca22c3b246413a8809188269,0x67472c6c9a8cc3f8c0b100208,0x27042d24fc5c7842e000247,0x41ece64261bb223ba84011ac229,0x6669a1ccca327c088040282a8,0xa68b66c9a606ab4e72614242018c28b,0x630ac68ea3c38b2db3a8c6148022a,0x470ee7ade39083200405,0xa0032405ed575f7a0a1080428,0xabc56941e35696d9c41188468,0xada6aa0e0f79598600184a7,0x412a85a0a08c6eaaaa18822190c2a,0x128e2474ca84b1538882184a48,0xccb19edc79007010425,0x58e8ec3a9faae24a8c62210048,0x400682a810d46da19021090c88,0x30442040b63b604c6b5c3c0c4528408b,0x30763460982f36cb528483384029,0x644a260c065362ac98c47184229,0x66b6aa1aac413424b88803390089,0x66a4ca648a0c61d9684050244aa,0xe0c44767019d32538886111c409,0x74d076ae1f4c665f4e948308c2aa,0x589ecc3ae9e4e318a1108047,0x1a2a5ed824f23454945c405a850111000c,0x63c61a432e7f7a081104287,0xc36b4749a461cd417a688211a428a,0x463850ec4e9e2e42b656de84c518406b,0xe060cc46cce17246a14c70c0501880b,0xc421a5860e85f3adb648d2110424a,0x30487674e5d6f33aa841180068,0x68c9000920a52df76886088e00014ab,0x621a4820e8613a3e533884e218c00a,0x6834d876e2982ee55e98a0204029,0x6a462e76c46068ba71a8a42220000a,0x30629c2e4e4df3dc9085104088,0x8821286e6a0da6447608c630090ab,0x20562ec876ac17244cb8882329400a,0x5e9288846643247447288846104a8a,0x60c00f4588aec1252703656731880080e6d,0xc123474f61c98e8a66ede9c4009442b,0x3e5cc82a6c4c6adab3608cc32000aa,0x423044a246cfbcca52804c084029,0x1ad4f236aa4d5ac0388484288009,0x1048e072e21b5a1c5ee514a201022a,0x6cc81070da6a2ee07394a44110820a,0x1008604eb0621ed764a65e88e208c42b,0x6a5cee46561a44de3e5acf08c700406b,0x741828c61ec86d3244565e906318c02b,0x12848a3222b45cd61bd23a0080198a2b,0x1a22b470e02c184edb14888211800a,0xc76dc3cea233ad3408c8410c2a9,0x1020b864bfa440e3888608c2a8,0x402065e44ec4960c75c84a800068a,0x3e444c74b64f34421f28880720c08a,0xc100a302ca25a4e573b14808130c64b,0x210de44c2f66254604126848700868b]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords16 : words16.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words17 : List ℕ := [0x563eb21c743554cf26846520c089,0xc426a1a44b64f4cd328846818420a,0x800e2ac35d3b23680c04006a8,0x343076c662363d4a6952946518006a,0x6728880aab21fa588001a0a68,0xe74d81ce817243a495c8c6309828a,0x3048503cae5324a316808311c0a9,0x120e0832a42f262c2aa8b4800060862b,0x72b648b03ea474b252e4984418404a,0x1c1a3b246a355cf3944030c088,0x600500aecf45267a34e9c4200c8aa,0xa6cc420f5ce17dc9842018288,0x56222a52b1e0cf2680a328c088,0x854f636e02638b2af2a846058422a,0x4884436c81e8290e22eca14002320ce4c,0x625620b01ca4cc972880421a4009,0x2c34c83ae21a185eb364886140804a,0x60e30f218704d4edb38886520440a,0xa1002d86cc098de21a6884202084a,0x3206b595c0ed90022904a6,0x2046ad22e34313a37a8882060040a,0x68c02a6b0521ca4a34080220a4aaa,0x5e70566aedd4c1389c83100088,0x30f65abc36239952848119c269,0x8a8c861a76d2024ca34e88240110ab,0x2274626cf25526504c6653150100800b,0x68882925c525a332434e080a02850ac,0x80c1e12c4264abc755e414c0c2800886c,0xe38dc30b22f366c4f2a842358026a,0xa44e45cc863522a4d6085060802aa,0x22a01aac4897465a9480430a8009,0xe3eaa74f25524dcdb0d02088289,0x2c6022b066ba5b2a2eca888230804a,0x632f118614838f79c61204288,0x42c76a3dac3ef1444090227,0x42565e9660c6ce486d14500cc500800b,0x629eb050b8243222732a8c8029006a,0x70302cc046b7d66a2e14882340804a,0xc2056ea60ac50b22e5b3a852028422b,0x6a5668cc3eec49461ea8902710808a,0xc74dc64cc3f246c374094261842aa,0x88a846024c820deab6e260461194a4b,0x62ea5850e41ed2705f4e600d410080ab,0x102cd470a4635eb36e90c0284249,0x4e365ed434c62f6c3eca50048530004b,0x23e2cf236d41f26eb9421214289,0xa0c92028e08a4f2842a74e4980008944c,0x5e08d66aba5b34d5288900280489,0xe58ea62a05516c652a6852101428a,0x5a4854b2685674c4583c50d23a0d0310002d,0x62a40e6ede023dc9862090288,0x618720cc46cba4d5a4646288c2618460c,0xe1cae62ba7124343940280c4138c2ab,0x81a6acc21e26f4f9425014228,0x60e084266ec5b16e1388cc110860a,0xc12301af446ced6684b52886708842b,0x4405aec50b56257de52056118022a,0xc0e02dc64f7cc75c0a8230008a9,0x102a9a6ca1e0c126884311c288,0xc74d876a694c61e3316902119c2aa]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords17 : words17.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words18 : List ℕ := [0x7086808a9092bea244ce4008060054ab,0x806c45e9066494ec138844910088a,0x461c1ac23820d23c1436cf002619806b,0x608303484aea26f373a8c0050482a,0x1a5838c21e943b36a24080233940aa,0x802661c20e819347425268c000ac48b,0x4a382030ea9c5b4ef22a8c6328806a,0x3a2474d644d2464e2c555c88e410408b,0x1210622abe30dc385246334e2800634804ad,0x74343c1e949cc4a43ace840519c0aa,0x24ef020a22a74b2769ce49c0211424b,0xc6ac876ac3668b2ef2aa40130022a,0x80446a86476492e42575e88a610042b,0x26a44e082c2fa37190012982a8,0x88a0c19dccdb78044210887,0x58223054962b36db6e88c0308049,0x83e4ce072b648d21e2f4a26084620824c,0x76c2ef36f4d24c732823100068,0x1cb01442df466a254e84650982aa,0x42c1eecf5bab2cb1803288228,0xa5a644f45b943842b180267,0x65644b066ba4ee0c7265c088710428b,0x434ac44ea36a72f52844240c229,0x86c16945e239fe3048002c248,0xc306cf4e05672dadee524c008022a,0x126256d4a2591666265053058000c20b,0x44a9f2e5ef7eba04208c267,0x8689a2ed4c8a4cd148845114209,0x2cc2d65ebae0c72680a5208008,0x106a2ef1e8a477a8ac00204208,0x61f515a2aa5e90c8011c267,0x424f41a9c3668212a6665180012022b,0x82c4ea6d747f19066088247,0x2adc1eedcc74234094231142a9,0xc769e75cbbac11807104267,0x6888abc9c7288807300406,0xc44d674f060c13b268c65188209,0xe74b466beecc626e4c0a0050882aa,0xe1060809fabf790402108a7,0x42a9a6ca1a4c728880321c288,0x1028b41eb2376cae1aaa880051026a,0x644be52f43548cf288448280289,0x1030f47636debd5a418867200229,0x3474569e6eed9872d214246008c06a,0x1242ba3ed84754e9264a0c6808428a,0x80406be624e21c7a7002601c829,0x81c52d4e85a2594d7050001c249,0x5a06a12dbacd38802340c407,0x820ec4a19a54cd30463024208,0x12060cea60ae45baef9444180869,0x126c1ac217a3a61f0401038288,0xe429e441c764f16cd38840911020a,0x21ed41894f7b22390200a8248,0xa60d143b2b73a80a4380267,0x1204480c706b9dcb9405010668,0xe31682accc125268405294208,0x46022ecc3bab2ef1424208228,0xa2abe76a4f3b55c9841288288,0x8389a56b6dac25c4e54d2812220426b,0x21446b463e9b19082284287]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords18 : words18.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words19 : List ℕ := [0x126cd0a3c1c38848010226,0x488e3f685cc124759448004288,0x5ace6988ebe7b041000486,0xe442ebef03524cf288406388289,0xa101e666e60bd5f7798a30044a9,0x2ae64c0a54a8a3f79441210208,0x694d2b359c980c41884a6,0xcf44c24185f6feda4610084a8,0x8ae643225f1f3a400110447,0x48d8c6a64e5f9980c5014007,0x2c54429c46d62236a72a52006421402b,0x304256ac4ede4d46c026806910800a,0x3e1a1672a0606a251f268c2102c08a,0x18c4be66b425269e4088050a0089,0x30544ea44c9c2f365eca806628804a,0x6c444aa434e42f3a7018f2100330c06b,0x4250aa3ade442024c740806718c0aa,0x3056b6483e4d4ec138804a200009,0x1e54689c465874e2a75e90c101402a,0x100cc6dff7999082010606,0x3e1c6654e3cc23a884c2114008,0x4cf4bc77c1219806010086,0x669ade68ea4c24db289481110009,0xa02700c4658cfd05e325704e508064b,0x5ee2e61eadcc24b88481310008,0x6a48b0582c2628aeb35e846248402a,0x58ac56aa2e1fb6278080220068,0x58f0f662de56466fce161cc20040aa,0x2052c0444c60d83676636e5c092308404c,0x6ca474c27340486f2a662c0308402a,0x443054e074b6aee53a9461380029,0x2a667424f65a1ce069dc9c8009008a,0x48da206fd9ab90a22040a6,0x6a4eb448303644b2e52a900538002a,0x44301ed697eea588410a8047,0x302022e01a62974652a680a10a400a,0x60345cd01cda633256de818010806a,0x301c422aa5cbc10008194067,0x485c5aadebdf90e1200006,0x524658ba4ee8442e664842ca886910004c,0x3e1a42ba5c38db5e32e080e32840aa,0x4834749a50e4535ea24e8ce30880aa,0x465876ce72e7e256eea882000049,0xaa50c705e8488d6aa64260880090e4b,0x742230d61e41624e275e848411402a,0x80c4256845e5360a526810101460a,0x120458c436401f3a662b4a844428c44b,0x4129874b430c432de3a6ebc102230462c,0x3652a0484e19d9dc8102094088,0x5826b430422f32e93a8c21488069,0x76f29874963ae61f389c00214089,0xc4876a2ac6218b2ef2a942129022a,0x562224ec2cd4203a66536490a019004b,0x2ae248dc509c46b222ce1600851900ab,0x68e126c58e0de5553265c058000480b,0x30202c75bbd26fa0203040a7,0x2c587234e62b36db649080400049,0x82c54028ee3e0c75c8123080a89,0x8580634e63b2e64a2364a4e400c233844ad,0x4d89c6521e33a8ca0114427]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords19 : words19.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words20 : List ℕ := [0x6a463c1cf6324a4f212a660c0611406b,0x3e42d26eba26764674234e90260900ab,0x4c162ca2369a5442c61ea6802421c08b,0x606856aa70d8ecc05a5a5c952108008b,0xe0c341d4c2b4ada4f802720c449,0x1abc283bd235b300216080a7,0x1a72d86067b6245b6ea0a0088049,0xc665298c877a3a89441118288,0x2c447256352abadb3828048150000a,0x76f4b672aa3466da1ea8a02028808a,0x36b0f02aae1e24e128846048c089,0x1a3034e04edab2cb2a8065384029,0x461c2cb46870b236e3148c6130c04a,0x61a2c8c8290c8124636b2a8800240508c,0x24224acef19d989004020047,0x165434f7f45eb3649c60284048,0x30eab8663ab74664c094034000a9,0xc0206dc50f64cdb40a304c400c8aa,0x649e20eb6d402a3a72a80110c069,0x30cd9eb7998004318085,0x165420d956563adb64892010c049,0x34206028b2db3a9b8080394028,0x4ea0b01ccdea18a63c040709c009,0x2ac4e224c65a6072555c850310808a,0x6ac230b6ce5a40eeca2a3e102628002b,0x6c20d61a18614cd32684e2018009,0x60f6c81ea23a52d71488e1094049,0x810743ce41ec42036cf2a52082618c46c,0x88e04908cb2e3531480c0109249,0x1208305472de5324f5283c14a110840b,0xe0c88929065e26a195e946000d06a,0x242b01c965e68e022252688420a420b,0x5a54a43422571ca650aa810019402a,0xc1e1cf66ab74ad2178c2219c249,0x2234442c9ea7d62eaa802139c069,0x386e2e1ab05266a4b7168c203180aa,0x4027244aa7648a474dcc6c0104708448c,0xc085c64da62d84e60b256565e896108046d,0xa123a08aade5668a435a8884048480b,0x3c42489452c61c58a2445e4e80a800c0ac,0x46b0e072ec635eee3c90c4100029,0x36989666d2301ce0222438884029c00b,0x842d06ee22552df60892200c2a9,0xc12426aa26f4a4c3fce94090044aa,0x50c8c456b45a46e840aa84a718006a,0x4a5c42f424d8769c53168ca30140aa,0x5620489a3ecc54474ea8804a10808a,0xa4660d430f636deab6e2608a138424b,0x85ac468aba435a88841504208,0x482ca0443a4d5a462f4a802830404a,0x8108e0cec04bb52af4a844230104a,0x1080e9081c2f2ac98c04284a68,0x26caa6ab41f4ee9384a1c0318c28a,0x44349e1c363b602a98a8802151000a,0x42206132bfdb2680c510c047,0x3e701a56a24754cf268487010089,0xc9290082c18a2333a52948040294c4b,0x3e6656c2765b54e1388942100089,0x58445eaa2ee0cec95c80e6180089,0x12100208b60e701f4e19b8840119cc8b]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords20 : words20.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words21 : List ℕ := [0x6f08e889084c8db2838086210148a,0x30424432cdb64fe4880a200048,0x124600c8c2aa4c223ec4c0800c0846ab,0x5ea034aca45b2ed6145000e030c04a,0x56321a30b4614ebb14808238c009,0x23e34c81ce4de69e31882108249,0x5c1e1ae46c3752cd6088a318c0a9,0x584432e054dabaab4a5c00e238004a,0x34acf02aec5e36da32ee904050004a,0x2076d6426a473a97288c24210009,0xc1080f00e0ada12d69908846000d86b,0x36593a52c0d4d6e2145c016210404a,0x6d028c8a3672a8cc6ba401180a09,0x6626cf14468a8a44c471c2510420a,0x301a3cee5ab4233ad21684622180aa,0x30aee64ca4d469a69422210088,0x1c3070cc22f2cee2aa64984310c04a,0x222476ac54c22f2664de908120c02a,0x1ac21066a46073db149881014209,0x88064220ec254cd34084650148aa,0x167236f62a2eac48303538880160408b,0x1abc70ee5b24a3168c610240a8,0x4876444b6e24426aaa4c41100a08406b,0x4034ac76e2f432cb2a8c44380029,0x56eca070ac41244cb89045188009,0x584c70c432ae423a4fca6e0c2820004b,0x5e367630aa5a2ecc34612884a148000b,0xc0e089082e85ca4416384c300508a,0x262de22f64e2cd49f3884a121428a,0x125cb01aea4752df4e84e50882a9,0x4858ea424ec0d6cb5284c9000029,0x6082a14dc20d8255ad24080a209c4ab,0x50028e30b425522fce804238c8aa,0xa6e34a469d23fe31484104248,0x6c2c16f01e2f5e23a68820224049,0x1c586a42e6172437a88822314009,0x1c72b66c67e075a6ac2008c008,0x50766242942434475f4084a70880aa,0xe42a260edb265aaa042184268,0x1cc8ce16c6a2d6e2148065020049,0x54163458ec635eb3648d00204049,0x818c420e63b60c7268444198209,0x325ca8406bc4da6cba9863200069,0x48b8c22abe9ca24a3640800828c0aa,0x1a44425436a6b4414d802918c089,0xc024262f6c480ccc740884a0008aa,0x30629e5a3e5f6ea438e089011880aa,0x46c042d64b624e77523e0c6a00002a,0x68d4706aaee53677b020180028,0x1a563e16a0b447484ea6802709c08a,0x1a305440b7eeba4d8826304048,0xc06886c1210d673a664d2662040004e2c,0x68810f2de5470a46c5b5c94e0004a8b,0x180ef13c60ba47779c44084408,0xc3460c06f576dde9ce1080228,0x76a422f09e52627298e4a04001804a,0xa6cb52ba6e0739820388207,0x44056b5652ab6779c41300228,0x3ab0a446ac6218de32ca804438c04a,0xc74c826945a569df3146101c269]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords21 : words21.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words22 : List ℕ := [0x6ac268e248405e6d6f3e284400002a,0x3044346aaa36ae4f6f9804300069,0x42704c24f69cde73eea422010049,0x2002b474ba4acf9d8806114448,0x644ac4ec81666a44c475c3c082a08828c,0x4d16a79b1eb2800312c0a6,0x12626ac664d0449e484c7096984500c2ac,0xe2260888ad448ae563d3a8085184a2b,0x6045408e6d2b34aa58862190849,0xc3874b044f2e2db5290e210046a,0x76626ab05ce453365ee091401000aa,0x22f6c842f24e32406f2a980518802a,0x20483fcee5f5a0070040a6,0x8c69e42bc4adee25a4f008a00446a,0xa48b058f3e2743d5294a5080229,0x20bb342ceb5a1e2e288c2048c089,0x4a7754e2336bd29ca1180268,0x62763ede72f44754c85c90c600008a,0x60c18646dc74cdf14650046a9,0x2c1a2a5ee054201f2526808012808a,0x564254e058ec625ae55e916100002a,0xe5296643e516bc994a50042a8,0xe5e3e1a74f01f24cf288c2411828a,0xe1ac270b9d2db4e88a32082a8,0x1264dc66f6c4c66b96a8230082a9,0x1e44c23cd2944ca54e80490140a9,0x650c270e45b24a3168ca101c2a9,0x814e6209c5b4c75ce94630142a9,0x62481a50dc1e5316a42300e10200aa,0x1242d622f63a3ee0c114846709020a,0x244d06b16a449c10c2900c208,0x725674a8341ee45a77de2a206018802b,0x1a2c60c25ca45b32d65e814118802a,0x8060ef66a67cf28c71806100889,0x6a583ee6566072cedb5c910400008a,0x3c6a34b02cc02e32b73a840268002a,0x1a444a28b647c9aa800a284068,0xa0e10e818f1b677e4ac00088849,0xc08586a2ef05f24364f28888328440b,0x62a2cbad272b2b5a68820588209,0xc2046e952edbd9c46004267,0x10e4b23c77a199180109c467,0xc56b06cea6116d3268d00090209,0x688cde90afe2779860200a28,0xc86c492da6fcd169025008ca8,0x62a7123d46dc11c23090207,0x1054b8649bb2b73a8840410268,0x1262669ad8234e6841148c4401c20a,0x4e761ad41eea3c38b632de886229002b,0x6d56e6f46128da529900100008,0x56dd626cd860b25a2e52898010006a,0xa60e820e63f366c636e94a308824a,0x448ec1cb67256e06a4d148c6509020b,0xc0e344460ec9653562ea688c118c44b,0x44c0a048c62262bd524c006b00802a,0x20e49c665a762224e27419144002406b,0x20e08a01e96194c742526840103080b,0x585022209e99a43b8040228088,0xc5c1ab8f63b46b31684224102a9,0x3eb6aa6ab455465aa888a3300089]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords22 : words22.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words23 : List ℕ := [0x583042bc26c62e32f33a8c2430806a,0x21af020ec25167241388c0312020a,0x542c3446be5f4adae30125100049,0x30b8c632c84f56ae2a8045480069,0x1c58609e5cce5a62d75e81a100802a,0x10840a5420edd2ab4a9062188849,0xc46f0586ca6b269ab1c22208249,0xe126c30b26bba661728980030c40a,0x2468cc70b29e2a769ae4a00119004a,0x60c5668b01ccebacd38882528840a,0xa58b042d652e962278cc2090269,0x12008ccedf59af80e2200aa7,0xc02089437ebd4c11043204888,0x58a45cca62b62ec15e8104184069,0x81c64945f5a49eb98840082a8,0xc58f016a45e5b725764912000c24a,0xa045434d23ad85e36571c2650010028844d,0xe443ef4e61f60cf268c46014289,0xc703aa4749a1ce07394261c2011820b,0x83e68aaea25549f268c41120289,0x68c46aec495e662ee52424100029,0x5d72a4e2b21daa88a0198067,0x385c422abe521cdab76080c23080aa,0x87636e4ae246ad271e0a4601842aa,0x643c4270be3a6cc6a34e940708c0aa,0xc34469c50ab40283a243700434882ab,0x301a18a032e0a4bb148040320009,0x4469c30f02b32723726880248c24a,0x86ab020e83240e2a7528c8211422a,0xe3ea048cc6b143c4ec10c0b00820a,0x126c26289a9f2ab22384002a8229,0xe30c22af2413aa538840440c209,0x81a5ec2cc2554c1268086018289,0x425644f64ee64d5a404038884a10000b,0x34bad42cda9432d75000e0404049,0xe195edd47ed90a400c266,0xc0034589a56a65b40985e812208c46b,0x6008c9a6c8a8290b6e0163208201896ac,0x654aa5ec4521ccea53880a319420a,0x225cb62450321ce2995280e011c06a,0x8060cea38f6463b6433168c014088ab,0x4a77f294759fa801014066,0xe48d9625a195eef90e200c268,0x4309c64ebb268373a9c00404229,0x66e9a3ebab5c0b708044842a8,0x48d044a4c6ae995e8066114269,0x586c6054da2f36205f14850020c04a,0x1220ec3eaa2474d4c1388c4518c28a,0x85e9a2e966124c95c80e3110289,0x48c1ba9ba38006120226,0xa6426c820c060e21bde84a202026a,0xa4528c9d66bd29067100227,0x670bc509c5b4ca34e88a50102a9,0x62a744f3565c59407200267,0x6565e4458ba5b34d528814128028a,0x264347b74c3f800c1842a7,0x470cedabe9a003200405,0xe2fdd4da46d90642042a6,0x42ae61f23a8f7940021c287,0xc4cc256f7c66596a0440082a8]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords23 : words23.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words24 : List ℕ := [0x126c1cab243596699400390208,0x103877d741f1a064080246,0x1038c55b67999063110286,0xa0408a8f5e7b7a000300807,0x102288e3eff1a0800086a6,0x5e16181ab0521ee022252680600b000b,0x654e26c9c655623ba16148009822a,0x4cb8869f2db7800250c486,0x81c3315ebc990041942a6,0x32f6d838dc4054d6e22a88e130006a,0xa66c274e9b8c877b002100288,0x834c85abe2b3673ee9842300249,0x564458c248ceccd32880c8100009,0xe222dc743bb8007404286,0x24cea9fc5cf880a010246,0x434dc4aedb2af2a9022480268,0x3458702aac3a4eb6b36e8c2250004a,0x654e8336dcde49c44180247,0x476f23e6243cb478c2c000228,0x654e62ef7a3ef2040110227,0x103cca4621481d4f2a3e000909826a,0xc22c41a981724485b14806202c20a,0xc346ab71a1ccc3a1728880139820a,0x41ec828d9ab378081488287,0x1242ec44eae0da6fde9ca4000269,0x21446a1ede0199022024287,0x12ce0e06042c1cd290cae70c43088e4b,0xada273119a380201ac426,0x4e02365a0a68888694b58821288c0a,0x120c6c0875da736665b420000669,0x64261e20a44e60c4ae1aaa844319c06b,0x203426d91c643a2eaa9684603180aa,0x5ee82c76e26ab49f2826146021008a,0x60e6a223eba5b60d55c854208448a,0x108e0cca06eec408627652cf0c6500106c,0x608a1c1ae8215a48272a846112422a,0x10081a18a220e63b5ac628844129840b,0x60e8204701a1f0860a5268440024c8b,0x345850c256a65b1868d2894108806a,0x246218e8222030da1c5e2a6f106019802c,0x104608120a009a36c36952701024104c6c,0x404cd4e66a575ced98e3000088,0x60bab4309c3362569480a040c049,0xa6aa268ceecc830713814240310828b,0x88cdb046010025ed764260520004e4b,0xa860c0410e8206dbce45e9842004e2b,0x34d7542aefeda080200066,0x764e40c6464c442162423d042b00c02b,0x1c66c87624626ade73eeac4100804a,0x34702ad644c6c8764f28882828008a,0x6822603442ae1cb6766e26ba2a0c2229402d,0x445e3e4c46964ed648c2ee884b00404b,0x10dcc81ad6db52f30d21008468,0x4108ad430c436baab6e4a0422480a4b,0xceec4f5b6d2cf1845100467,0x3a5eb9ceb12f80426000a6,0x81086a0f64665bb169401190aa9,0x641c38349a193220373a840049806a,0x68a277f4c2a06f663002008028,0x8040e9a02ea4754c926844600cc8a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords24 : words24.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words25 : List ℕ := [0x1c1a6ae8ccf14ec8269c05010009,0x64200488ab8523fa34e802908c8aa,0x422e341c50a35a263b16806129c0aa,0x3006d038e63b46b34e84244804a9,0x46d26e6d99a19422020026,0x88e900c06ae1e245e274116002309902c,0xe560a04eae7ce77b8a821100809,0x3e586ad65e201ea4484f28886511008b,0x8060ebe741749c728840810c809,0x201084302c3663321c6f2a8c6030862b,0x100c06b814c86d461c33168c022148ab,0x20ece0d6982adae514c010c028,0x29080506ce256d25a1f6054090000caac,0x76b036206ff5f33400104067,0x10080cc63e525ef2b64e636e90c308084c,0x649c30b46aaa3aa2324ede10223880ab,0x1c30482b4c3740b980045840a8,0x441a18e022401ea4bb1480221a800a,0x3a5aaac29e73d990c2184007,0x2e777434e9ba663c64ac01200029,0x40b4b01ad6b6a7528082294028,0x1286088a3c10ce048eb467900208188b,0xe0c301cb8aef462cf5e848328846a,0xc24d46c44ba15c62f84232982a9,0x541e46e8585a76e2bd5e8ce500402a,0x100eb4049e88b61262bd52808310902b,0x6121a6c305cb860da2e335e84e030446c,0x100ca20898b72ee53a8c0038ca29,0x22bad81c99b448dc80621a0088,0x726058b01eb6363aab6e8c6040804a,0x1a5aea5860734c5e71265c1cc100800b,0xcec98dfe0c72688c3010407,0x3aaa3c38b430da5233602c00616000ab,0x583466ac4e3752af4a8863400049,0x1c1a6a9e48a22226d21496882202c0ab,0x569a6cd4e0603ad3388920204009,0x210583084c8635eb36e88c128084a,0x60c883c64ec3752cd608c841808aa,0x6eca0e8249747148c03024408,0x161ac01c23d46649268424028089,0x1a30205eea614edb148502090009,0x541af2205e60743b4726886319400a,0x4c605430ec6352b34a84e3280049,0x8108e8c9a2a84ce3a465a9426004218d20d,0xa06423266be5a76a4b91628102228c4ac,0x4cb0b89e99b78002418086,0x5eaeb64ed9c854dc8143180088,0x412600ed8be2b321fa6806121884a,0xa2ce836ba5470c2a46ab8942238428b,0x303422d026b2e2995280a021c069,0x9d74a4b7526798201944a7,0x8040c405874e556b73a946128062a,0x30585c26eab6b2c12a8843388069,0x705e56d460a477521c326e98e008804b,0x2a6634d6386eb23a5a77602c18603800ac,0xa10081e5c9476635f2e6085400886ab,0x56ae1dcacfb50046210026,0xe0c485ae43c9a3a3ec64ce084880844ac,0x445e3e6af04960c1268c68008089,0x3069765ae275f04a6eac61080029]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords25 : words25.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words26 : List ℕ := [0x5ee0d6583430ce625b5c818118008a,0x6140c549ab8069200005,0x1a444266f24f24c7148c08014009,0x26ea9a1c9e5266b6a21690201240aa,0x44763acc34e84e4642aea8880640008b,0x2cb03ab4f436aa33648c00680049,0x900c421aec3b46b31684033108aa,0xc771e64bc2aa4462316940211c2aa,0x1c689a186a542571a69c20020089,0x1258c456981734661f2684810a428a,0x4e1ee058eed062d75e8961008029,0x4c388ef01f0488e3848110cc88,0x2ae8ae35a8ba6d9800500007,0x1c4b1a42c846a24f2a4c000c08c06a,0x81a18ce36a034b2466f3a2a0c0239022c,0x101ed416a46d324457148c8109c24a,0x65644be70d448254138884710c28a,0x523a629a58a2ce72555c854108c08a,0x61a72d8b46248dae55e94e208422a,0x2cf4ce36b2323a67e4a001380049,0x12084420e218e64d5a40b8844611040b,0x1a5860f220e6d2db268d00014049,0x4e3646b4544562423d523e006b10002b,0x163e1cf220f5ce48a6940401c089,0x266e2eea58b05270dea24e90a21880ab,0x80a1e34ac68f4565a36272a8c4031042c,0x126242f03ec472cc604726280c4908420c,0x1edc68da6ddeeba880008027,0x4c583020c62fa79680222a00a8,0x541e46ac50a2575a62ba812218802a,0xe74d850c9ae6e415e8ca7080269,0x4e595470e2deb36e9101180048,0x1c5824ce189e3220caa62a80231a402b,0xc306c806406d324a3168c6009c8aa,0x56743ea2164124c95c8468010089,0xe62ec3ee596a435944220c2a8,0x444a6ec66af61e42cf5e66182800406b,0x34383c9a76f04c5ab3168c4328c0aa,0x60e6ac6cdab2d71490e0188048,0x3206c0f1a7d990820904a6,0x441a62a460d4544c5e53265c016200c00c,0xc0884e623ce536384e1010a08,0x5eb4e02cec5b2ad66e8ce0300049,0x74bc5cc4c8625adec108e7000069,0xeda22616c50e243d28524004429,0x7222361624271f9b84000b8028,0x72181ab21c1670b4a5268c001a808a,0xa062cd434eeb862b75e88a040042a,0x7488e082a1c1128843010c87,0x640d470a5b245948826098248,0x103eb8346637999f040231c288,0xa3ede72a5a8c8438827110288,0x6ab0b86ef65a3adf406014a12800aa,0xc0a08b424bdb2e93a8c04288869,0x6a20b01cccaa3acf288405310009,0x4270144aea473a77c098080840a9,0x58446054d6e25b3c5c4a5281a300002b,0x703a4844cc47ae3d4e840d1000a9,0x46e430c24aae36cf2a8408380069,0x302c16a022a4aac02ea6800132400a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords26 : words26.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words27 : List ℕ := [0x2c36e058461f56423d3a806528c02a,0x108c0008423c446962db528ce3000a6b,0x442260d466ec5b64aad614e110404a,0x422cb46056336224275280a131002a,0x3ac4aa2ee84e54b5388443500089,0x6ca0a46a9e653a146818a00009c06a,0x423c66ccf3c6eda806000087,0x20303eb240ce252aae4a38000631004b,0x1070c52494db198863020207,0x48c884436e22accc728260026284a0b,0x6aae77e7e069b820080006,0x10581ce7601463f39cc000c288,0x5eaca26ae22454d21ea688c011800a,0x40892e85eaa74d4481f388c6118ca8b,0x56c458e054c85aa64a3c52816400402b,0x68d8de709e186a2462d22694c001400b,0x189e96166da3949000030007,0x4ac41a42c762484f5e4c004d00406a,0x2720ba6b9df298000a4066,0x205674d4604064e26dde5220c100402b,0x54163ab058c62f36de4a808340404a,0x529210760688480c20e068a88c61108c8c,0x60545876da333a702b4a8c8238004a,0x4068446cc8c2de4dee942a000049,0xc58e01e5b72e2bd5e8943004229,0x2834d058443762af5280c1480069,0x104c3cd6ede91f9c43010267,0x40230c2185e2352465b2680a211844b,0xe5e6ccc99b4a69f0822124288,0x70302a6ce25632b42461288ca038408b,0x5842bc4a98602c32db3a80a528406a,0x58383066afbab7602808406000a9,0xa021e04c2da6da394902201c849,0x6054309a242756b35280c0294029,0x30e63ce2374cc74084292800a8,0x206d7016da6be5b02000c0a7,0xa103802581b49e9902408c688,0x6c8ea6c771999803018486,0x5f2ce39f60b8812020c086,0x582c68a048ea5aef562a988218402a,0x4a2246d0769e2e42f24eaa8c2718806b,0x342b2d4e38b79e8001688087,0x3044423c944d24db40806908c0a9,0xa5ee654ebc877a8a481100288,0x141ae41c1e3220cca54e84040a80aa,0x5c486cbc5856a446d31688e400c0aa,0x5e16182ed4203577b8904038c089,0x4419301ea225163a9480011b0009,0x408184420c83b606a4714842519440b,0x121ad05ce64d4ec6b304671882a9,0x749a6cc81ed214b24a36601610421180ac,0x836ba70ac245cebc11843204289,0x68d610a79dc38824020466,0xc486af6c4693a16536ea46208424a,0x20487658e5e0ba2b94812840a8,0x68ac443e47bd49880d080027,0x61838edc6f1b320022842a7,0xc5418ea58c432a43b9428046139020b,0x4543e9edea5d76488c2018248,0x20c7e8bded9808008065]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords27 : words27.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words28 : List ℕ := [0x589eea56e8173aa4268880120009,0x1c463074dca63718c05e888221006a,0x446c564ec2cddcda40848b000089,0x7644623ce7da6e476098860000a9,0x5e707065d9d46399400000a7,0x1ac4725b554ddc8505008087,0x5618224749bfa8802b108007,0x48d0d860b6b2af2a80a2480068,0x7624349a662f2669eea00028c029,0x1e346450ec633222692a94a020806a,0x2a329a3e30494ee1388066304089,0x61cd67296ccb4c9268825118289,0x82c605442a2372eef3a8c4240422a,0x890868c0a48272a1432e90c0119106b,0x4aaaba4c1db5ce80053900a7,0x1eb824f69ad2df601808c009c2aa,0x2c6c2474e8333a67eea800284049,0x48e618da239d948422030047,0x461e54a2449a5a62bc26265e1400c401806d,0x6c5834d462d6a8b3528500380029,0x103826c29dd6e93a8c42198268,0x681aaa1670602252251ea688400ac00b,0x1a307034396e2e3ab74088025840aa,0x8505ce652ae62c01624a304e10982ab,0x496753c0e82f78c8a1c01005209,0x22aad86cf0465ad5288cc1208089,0xc6cdc3cae5324a316888209c2a9,0x30484424bdb2c13a4c000a208069,0x1030c632e4503ce2cf5e84a620026a,0x342cc6482f6c36cb2a8405500029,0x506c5c34cef45732da52890220006a,0x6446d81ac248badf406004a61082ab,0xc082c06f04f5323a68463098809,0x20546beddee5b060004066,0x8cf2ee023ba679023190407,0x4cc61ea072ac6ce2aa6e4a144410c04b,0x585d1a62da5336229681400940a9,0x104aea42b64864412a773e140910026b,0xe06681a16e6306c25401eb88c011a048c,0x441a5e52e22560d55c8161010089,0xc1e46f43cd044d24c3b4e84491842ab,0xc066a5876b65a6ff32a662c4010046b,0xc004a3076e2aad2c76088c41804aa,0x1c10ac54c8272ed75e80e1190429,0x12081a56a048244cdce0c100c600c48b,0x76b4e62ab6d241ca8c26300048,0x40886e25cf033a58460210a68,0x6c44566accf0cec15c9468000089,0x5610caedc1f1a026000446,0x2569a1ce63524cf288443294289,0x123a145e6206048cc5c78048084c4a,0x8103e16982ea4375420345c806131448c,0xe2ed9724f3471a69463188288,0xa0e00e73a7740a46ba8020848a9,0x83062e6e9cca6c71845088208,0x2022486040e4e35e3f88a7008049,0x12265c4a68c21b24583246d2888409426c,0x50d848f4d6dac15e8925000068,0x182c30a022a4362ee53a8c0041402a,0x22a1af2d825549f2688600a8289]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords28 : words28.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words29 : List ℕ := [0xa6ab420f24c16ce6d949c0209820a,0xa70ba6c9a2474d473b8a82018828a,0x62a1845d4a5e59044094267,0xa0428602b8ef7b59020480808,0x129ed25c3fd72461010400c448,0xe2066ace3a8ccc70885204208,0x26cde569861489f3888c2110289,0x82c6ab826bac61fdf08612182a9,0x38b0a032bc19365aba8041490069,0x101ac468f1a4db289861110208,0x30342c229632af3b268000594049,0xe5e326ca6a89feb9820198268,0x305c1c46f45a62d64a733a90a318406b,0x2224206c9e9ae0181714882003400a,0xa083042ea38a637187272528c4230846c,0x41eed28ba6bdf9c80188207,0xc68a23024d61aaeef3a942029422a,0x1ac222cc169f4ea4268004030089,0x1062c85cca7644b22a3e4641048910026c,0xe749a6cc83a70e06814c11c2408c20b,0x3c74f6f1c6b34ea0051802a8,0x646cb834e2c256e95298c1180069,0x452c47c9bd800f080065,0x1e1c201aa2da241827185e16004003802c,0xc108230049a92deb36e884020904a,0x128e72240cf5c13f9407004a08,0xc22c61cc86426d61a193a1404220ac26c,0x85846e073c9ab9046200207,0x1018a220c01d366c2a6627080112c22b,0x624b12e413ad64b8027308268,0x47a44986cabf800e0044a6,0x8729a6ad44e48ccd326908500c20a,0x4c582cd41edaa6ded70121110049,0xc2ab439641d3aac37040060c2a9,0x74dc66c6edb316a0221882a8,0x1e5c50d860dae2b656de81c008406a,0x3e6c36aa18a2355a40dc846330c08a,0x103420bcb2c16daa9005288268,0x41eac44b6252ebd5e4c002621422a,0x62daf1d9f3a100000005,0x82b581ed473a526904019c288,0xe100cb850ec4f32af2a844340086a,0x74bca60cc1bac5880a104427,0x25e689b3524a8db0880294288,0x186844be70f4474e484826900900c08b,0xc6618ded24af7c79466008248,0x62a18616577a19c60094227,0x670f4163a77e5a32c000902a8,0x26654e844f66bdb28141ca208420a,0x34302ca8742f32b73a8400780029,0x8303438269e3356993a804041826a,0x20c2183fc125268008020007,0x10569f6de0d21590a001c2a7,0xc4274c61cf64ed6724b3a52104708822c,0x56883e4cf25524db5c8543008289,0xe060ce23b5996ef90a01888a8,0x818d84cc9deb3648866188248,0x22a5cd6dbbe502458e081a10842aa,0x1c3e40c9a3bd800b014066,0x101ab020a7ccd34080640a02a8]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords29 : words29.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words30 : List ℕ := [0x34c80076ac3668b2af2a900158022a,0xe18a01eea4d3ece6ca68c0601c20a,0xc06ae00661da5f394000a0828,0x24265cb01ad6364cd34080c41100aa,0xe441aaa70d434254126882411c28a,0x66a38f0a66d461c331698012902aa,0x202224ec3019321c653a2a100022002b,0x12696ade719da6a420018247,0x3ec2de36d461525ab88104200009,0x492104036b12bb8b28001680809,0x54e058f662df5a52ee8da0000049,0x342cf41a202eb76f3a9000508029,0x1ee4edf3f5b800008025,0x1abe22972048c640a68006028009,0x5c3076e4462e74d6f33aa06120006a,0xc58ec4ef05336725764950208024a,0x64d3a6d9ff3a003090246,0xc664ccaba2ff7e094442802a8,0xc591e373dc13a8067284267,0x40429a1c444b6225d214004701c06a,0x126c30dc64d25ea446751618188110c2ac,0x58cecc5eb45642dcc0da010708008a,0x8764ecb5643ba474c042d080269,0xe46c41ac9de17e48827018248,0x662486c44e84124344d14882908c20b,0x5895a2e39f80c00280a5,0x2d235d1372f80805804a6,0x10082232b05ca640e3682a84a228846b,0x5ed642624ec15cd98146000088,0x83056b4f24124bb148443310209,0x630be23cfaee50c05210227,0x36842c3eaaaed4202434b8802258820b,0x440633ae535458c65280227,0xa42dced97a39042020286,0x301e5f34586128e38160204088,0x820e8609a4e62ccd32684e301420a,0xa066a34c8a6bfe99406108408,0x10b85af63173ab9440400407,0x435612a40e0a88c072b90824184e6a,0xe0a6828d9e3e79500100407,0xc0e5e204c2a7484929d8821094c4a,0x1e6177d2dc579140004026,0x2c5ab0543257246e3438aa84c040402b,0x362acc24682d48301f38840249008a,0x2145e060c8ea5c1888024015049,0xec410083e43c6654f8c0b000829,0x10744956c665ba3f94480802a8,0x4a70b076d26e2f24f46098612080aa,0xc8a102212f308ba162b64940020904b,0x548a8e889280de52627590a000146a,0x60e2e0a5a15d9c980a40906a8,0x84aa646a448de3e2e4219002809426b,0x4901c8ca46352df4a810200ca49,0x300a5406ac23bba88020410608,0x5438f2569e5a9aecde520ce010c02a,0x81c10e8d6d3499488a400c648,0x427774465673ef3a663022080029,0x22769a3cc6e43a71c09c060880a9,0x586c5ab454985764a65e8d4008802a,0x4250ae1c483b46a31680442180a9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords30 : words30.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words31 : List ℕ := [0xc1204a02474cb2ada1d882311882a,0x2de748c8af3f7a820000c47,0x72206048eaf66c5e3e2eef204310402b,0xc8e861208ea6116d32684c001100a,0x228c8286962db8db006030cc08,0x20e30aa566a614edb5c852218048a,0xa828e3a1c49f5d11064084aa8,0x42a2e652e0ceecbe28500ca508800a,0x100cea2618ae371dde844021c86a,0x620042309c6424ccdf40848510c2aa,0x1acaa0c8ea2e463ac10408190069,0x1ca69e42aa4d3222ce800711c0a9,0xc206832284daf36779404304249,0x5e2a3e314fcac7802b200047,0xa1c0c00ecc2466ab6f32a4c1c0318486c,0x46386e2e6de9c3a405100027,0x128c00b422b22e9ace2cd25e0041310a6c,0x425460a2565e4e3f5b3850012508400b,0x668e9aa5e02c411488230a0408,0x56b225f1ad9040290005,0x6046a588af24b5a6c492a70106608082c,0x3208f218c9de4dee8c28088448,0x6ab09840c4376ebc3a9004384029,0x604888caab732e5108c00381229,0xe82888c860a90ba1284ee4a040108224c,0x41262544290888e32ef3a2a0c42200e2c,0xe08822a62a2474ed55c80e508488a,0x423458d65eec4f52c62884e518000a,0x674001460d60aa1ed9460014869,0xa0204868e70314e362538840130ce8b,0x421a50e6265346b76084e31880a9,0x5c3876f4cc2a664ed2b314632800aa,0x1080881a429e565b733a8c82108a6a,0xe24f41aa0602c41712614102309c28b,0x101a8eb454ce3b52b26e888128864a,0x1e701c76c64c6ade4ee8ca9c2600804b,0x762c60b41ea6aed75e84e0210029,0x12825e0e0c0608ea4e04dcc7046400148c,0x56424826da6e473fe084890080a9,0x40c0668229e1d3624272a84001a862b,0x40902256e7b664eda842084248,0x25c9ad64a3adac76080e41082a9,0x120a068810c468c8cc71289404100e8b,0x42b03ecc46ee26de32224e842910c0ab,0x20f4c46ccc96c1269006018008,0x6df6d481f61388cc110c487,0x6e3c42b076cda232ce8c091840a9,0x102236ce2cb042b22e652a3a0c0348422c,0x1e34749a2ce8373c6eba940140802a,0x4061a10f276daa12a706f1c4009082b,0x4054346adfb677e4a0a1100048,0x121ed44e685688de4da664088500c64b,0x589ec04ebe5f62ae4a80e6088049,0x4a6e46ea18a0621e48775e3e144501006c,0x41ef5966ddfa08000c206,0x3446542cbe2b5ab74a8064480049,0x22600cacec3b3294af042050c449,0xe4a366a8ccf88d38885080a48,0xc100646567726652a6673282108466b,0x4cc49c7442c654cf26844a00c089]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords31 : words31.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words32 : List ℕ := [0x6c3632be2ac25560a43884a238408a,0x4aea9a30e6535aa44e8ca41080a9,0x464072f44ae7da77ac24000048,0xc4274a232ee26ecc02caa5e142228c26c,0x1004c06a929ad032f19821108a09,0x60a67085074256e40285e36944118c6ac,0x100a06d830c83b606994904128880a,0x421e6ef4386d3244732a4c240318406b,0x68b0b424c05e52ae2aa6886131004a,0x689af424c05a4854713814184209408b,0x2af29a1cce496034b8882430c089,0x40c1e52be58f42a32683726888128c44c,0x302c16cc74c83a36b364900240804a,0x20c6c41a19364e275280440a4029,0xc880658128acc94e99022009049,0x100a4c0e9eb654a79b80410a8869,0x2e1a3ef020a225164ea884041a000a,0x4266563ab2d9d44ea884c3300089,0x7044d42c186074badb388ca228400a,0x5e76aa56744748d5288ca5180089,0x3cc248d8c433184ed28088184069,0x654964cc61d3a76374a844521024a,0x1872745e46a477d466dca08200808a,0x505c54d86aae5b5636de896018006a,0x42305668f6e0ccd32690c3088009,0x20c4c60b06cb6332a18626e906130444c,0x6083070d622613adb2888e028440a,0x1e75736e64626dde663440004029,0x212863610948ce99d9000099049,0x6c96cc469ea0aa62ca8845098049,0x1ad671a56fcea0220140a6,0x62c85cd03ecc46b632966000c61840ab,0x6e1e345894602c5a63df05601080aa,0x60a1e54e058f6273256565e852009042c,0x744254ac1ca2373c26d2848221402a,0x20f49a3ef2164edb38140c6409400a,0x1488de0a8e2849eb9024088aa8,0x1c6c4e72e6f24ceb263c240400800a,0xc3ec22eec255469b8942320c289,0x50b4ea56be3b5ac64084c42800a9,0x632909888deee28c98444208a29,0x45420caf4d3f798a2008247,0x105830c873a72f902130c227,0x4a685e9ff5f7a441010267,0x581a3448e5d6f33a9c62184068,0x26189a76302e1eb623d284401a802a,0xcd43b8886c7699023200c87,0x443066aa2ea2614eba26886328c00a,0x12840a685e88eba84866dc1c61080c0b,0x203058c640ce2756ae2a808421002a,0x445642e64cf65b60962888c510400a,0x434ce6ce62b36443364940248024a,0x3a764456ea6148661f288ca218c08a,0x7400d82e76d621c13a8c43190469,0x586ad073db67a8a0000086,0x6be8c0f7f1b802000005,0x3c40ea34b044dab6aa3a044538002a,0x1a0c7626ee1e6a4d32b6168c031982ab,0x6442f0143e5e44c6a54e88290100aa,0x303e663ae4b775c09c033000a8]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords32 : words32.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words33 : List ℕ := [0x84ea41a6a22333a67e49c0220c24a,0xa70203a72ed582a6b28a42020420a,0x44d4ce62963e4d5a46bc00aa00400a,0x56aca048a4583a16533880c228c00a,0x5c26346aba56da731d9480114069,0x305863df5ce0c10183080087,0x34f6dc64c45740ce2a9084200069,0x702caa424e375247ca8428300049,0x742a3ab6449c5a60d55c850220408a,0x6889290da641f562069104001126b,0x46074d620c85aba3fa838088518820b,0xe6828de6bc99d9424110227,0x1cc439b249ab80054880a6,0x20a70303a76ebe9a6ac00108409,0x422022a4769c6518f23a1418010a006b,0x21442d46dc134239025094288,0x60401c247648c2b2cb2a842820802a,0x50a29a18a0321ee25aba80a01a006a,0x4ec830c446cb622e2e2a802930002a,0x83e522a74f3b4c9269824188289,0x6ae054d09e2e32b73a88a0404029,0x34246cac169e5a5ed76490c011004a,0x20d15ae268ebd29900008067,0xc569a6ce6534ee1388d02104209,0x24386943b23a9d8c04214027,0x1042c652edb214e9a043088248,0xc0208aa56f25ccf24c7048608888a,0x8489c6b655673baa822104228,0x189624ae1da1a680000bc027,0x60c24ec301c3372ba16948c0029c44b,0x34c640ac44b63b2aee4a040648004a,0xc008886705f12a46a474088650050ab,0x125c70be1cae4c6ab6b26090622084ac,0x2e2536219c978000134046,0x6a5ca4486c5a1cd6f35294e100c06a,0x34a056ae40ac76bc6e4a3a8c4430402b,0x42f769da47aa9c26100227,0x81204c4209e4756743d3a842710c82b,0x85e9a62f24124b55c84c318c289,0x6c1a2ea4b8a197840022c087,0x6c3e5ed674e0d4c05adc8d6200008a,0xa4054f0276bb245944508c228,0x4a20f5702e3677c12004108269,0x1ab6b034b81828b2da52806050c06a,0x463420c476e46e62995e16106209802b,0x16b6ac309e2f24229438000049c04a,0xc2068a8d36bf7a860104207,0x81a06108c125a4136684b2a660826104c2d,0x185cd06cd65ac76a5e8d03004069,0x6a14de561dba49e084840980a8,0x100c5c243cc5baaec10029204469,0x6746ee7f7c0a32c0200c2a7,0xe3648b8e66232199d8422220229,0x520eeb4994e02d8c44208407,0x501f6ccedf466b988300c2a8,0x446840ec49704cd66ae49c2800004a,0x816f624f43656b4201f28884022028b,0x4046cbf7c3900b000065,0x562cae323bd4b5388060680088,0x70301a8eea473acf288806288409]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords33 : words33.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words34 : List ℕ := [0x728a02446cc8e65ce06ba46300048a,0x58d2bab8553756ae0120380048,0x422a4c2296a0279d80020b40a8,0xa6896669cf6cc345674a6a02109424b,0x2434302cc0333aab4a8003604049,0xc86048a825ea3386d904008d049,0x816c456ea25489f288443120289,0x67f5566fedbc200000a5,0x423563d9ff7902401c266,0x120c10da1c9a3d36207352160c4309482c,0x20d460d81ce35e525214814001804a,0x1c2e2ab034b8bab7402800017040aa,0x5e5272555ce3d985e0000087,0x1e20454f46be3d800d008067,0x1040d844dee748636e94c5000249,0x12062e6a4e888c80d2a3044208d06a,0x584c041c0c8e86e5128c21005229,0x2528a1c0e04908ccaf6e2888200524b,0xa064a528492a2eab10841188c29]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords34 : words34.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def pages : List (List ℕ) := [words0,words1,words2,words3,words4,words5,words6,words7,words8,words9,words10,words11,words12,words13,words14,words15,words16,words17,words18,words19,words20,words21,words22,words23,words24,words25,words26,words27,words28,words29,words30,words31,words32,words33,words34]

theorem pages_good : pages.all (fun ws=> ws.all checkedWord)=true := by
  simp only [pages,List.all_cons,List.all_nil,goodWords0,goodWords1,goodWords2,goodWords3,goodWords4,goodWords5,goodWords6,goodWords7,goodWords8,goodWords9,goodWords10,goodWords11,goodWords12,goodWords13,goodWords14,goodWords15,goodWords16,goodWords17,goodWords18,goodWords19,goodWords20,goodWords21,goodWords22,goodWords23,goodWords24,goodWords25,goodWords26,goodWords27,goodWords28,goodWords29,goodWords30,goodWords31,goodWords32,goodWords33,goodWords34,Bool.and_self]

def pickWord (idx : ℕ) : ℕ := (pages.getD (idx/60) []).getD (idx%60) 0
def pick (idx : ℕ) : PairTail := ToroidalSide50Raw.policy env (pickWord idx)
def plans : List PairTail := List.ofFn (fun j:Fin 2059=> pick j.val)
theorem valid : ∀p∈plans,tailOK p=true := by
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  apply ToroidalSide50Raw.sound
  change checkedWord (pickWord j.val)=true
  apply getD_truth (fun z=> checkedWord z=true) _ _ _ _ (by decide +kernel)
  apply List.all_eq_true.mp
  apply getD_truth (fun pg : List ℕ=> pg.all checkedWord=true) pages [] _ _ rfl
  exact List.all_eq_true.mp pages_good

theorem ready : ∀p∈plans,Ready p.bound := by
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  exact env_good _

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_0 : testMixed (fun j=>(pick j).cap) 2059 0 0 0x37e8ef877c6fd2a58ef8a967f612b1874ff85d72a58ee83c41e22fe19cc3c461d2f610608305d70959a98bf823b0f11c20e444093398bc8e106ad1511ab4cb04181830b9ccb05b02d812e09704e02d809747724b80df13d09e86243ed159c4845672ef964088021a10d1dccd2e48d10d02e0b5e5060878f247925af3d999b4a0c2c11e493d054e6242d68bd85ec56717b1870ef60b11618b0ccd05fd10d0b0c9806970e3871cd385af26019b4a0c1c71e485747603b02c31cc8c8e4ac2561cb476058f3290c04ca430117b18709767b809912548da1642818b0c92a46d1ea17f4a0639426013ccf001c733506a0c181ca27984ec9be107249124876062b3518a705386712560d4cc242383159f389c22151809f0c8b669a0f08784d7a4282140784d7a49523690a071a50306a14a4f220d52b189684b423629493cc4545633350968b565ab3dd890cb525a91810c08924123292910cff26a314e19086042c530914949564432a609a8cec4612309744e344612e889a454c0a00f085d89903562141ca07a64c81ba8d58f4e1960cb1c64e3252924e1818ac619612d022c6443221588ac41327922399d8cb5632234616685625a90b80c0841c20e292834888659a21110acc84427326083897e3511a89a80ea24852769214cec4ed30c918428e5051d191888c45052cc9ab0d584623739320b3235612c8964e501940b08584e2014e12c8658b3a2b70b08818e206061f60fb079451628b0c88b384721589ab87d849409894583d03e51f296683fa0f524d1268c9820e20e9c587ca5ef3950a18bfe5141568ab47c85ce0d20d4456c4552cd913089848508013b4c3227913c9dc8f281a313c941473615f26e11887aa1f12cc93a89b82931499b9c84831e2750f784b22931ff8ffc2c26e01578abcd742a83e10ffc8085b1370182855e1791f6067433a2572d885b4f0e2bc3a49ab870a5ee0ce99ecf585121f28980868434106083093438f29c05fce2c3e11f097bcc304343cb8830c6e2ad37094e0b9c57b1f09470a3865114e9944c5c44c1e20ab0b0a5851e20ab09362790659ad4b586de24d8b3053429a2d6137089a1352cb8a688b44ea0e107085265970449f807765663af8708f263e61ff97589f23bb2b30abc87e4d826c14343425b12bc15e0c1411021690b49b019d209104862844922493dc9d24e921687dc3ee09b20907783bc4492d518601b04e910618dc3ee6e129c0f703bc3e106896a872c55a2ad14c8a645592ac8848eec67f3f51ae4a385e93711c784a43ed38f1a2cc5c1ef0870f105581222c287e4a043a236f126c3b21d935a96b053e29f232076453464f38e888453e6362cb9cd848824420c844c3840c40e48b905c82441dd959883229814c14d8a6c2e41288944ea62da16d02f053015829b03bcb422512bc0928f822da24810b469637c1be1048b420a1224924452a2951020810e2e1f71be087843c1de3b6092cb5470514a93544084b325984dca4421e33f8534c2e7401de1bbc47255a17514c849a55929111408a03bf1df8978cbc3bc3710f1478a6651e29a2c7543aa2d916c8d243aa2e996c8fea7be349146ca3634c3359428a141d328d8764cd62921d2942853e38135f91d4c787f338e990c7e463612c1afc68624429a1c9083264329c94e4d262e42a81b00cb472411f1b245305391131a4c3782511789968cc42da3649528a948062dc16e0b425282941e08ca03933360beca945c91be16e06747f82940d686b465014a9f9040818a38b97245a221e24f12785d035a3db8f047821cd29e14f0966334291199c5fa49e30b91d84223bc4020f04e2471229e1a50d286f33799140f6c3bf3589e6ccbc7ff (parts 4 15)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_1 : testMixed (fun j=>(pick j).cap) 2059 0 1 0x40199f44ac25613c0ee8a003ba12b1400bd812b0958ee825650020490245e42f21510a887622e70959a985ce0a527009747721be0df0bc84ba2421510908afa1262c80b9c91a0b805c043c21e4e005c097477210f0df099854e2a72d68d604840b105896403d60b1210856ccd048d1a282e0f181ee08790302ba15d18f961868c7d02fc857454e58f2d687148ee4bb09904c89760b10991d687a83d43080e5072834d1ea01e0d383940e504ec27610708385741501ca2c304ec9be1071a98d4ca4858f10a938442a69a28f147866c2640990e7c33438d1c683501a80d506a8e34fbe0d43a815e81aa41c0518cf4c181ca12184ec9be1073cc848c24632c12197d888e6710cf0d4c2464ab25595309c221538d04144d20a005014784d26720500f4c7a63753390fb871a3d306a0dd49380d52a710f811608b225927013209923991cc1163c0346090c24a09916b11ccd1412306903488444223cd109c84e68a25f92fc1a46a02a61fb85722480a3851c7460e10a389a47460a022403006f645436890343281941ba853829c6d12ce86508e02060cc8538a7e07a2ce822cd0e2062391f1013249409884c4d0e56a16f91c81ea0f535482d026241d20e834839628614303d4a284271f20f903481a43de9154b361000801ae02003c31fe8ff428e39b0af8ff47aa3d51cd857c3b07041ea90908483de1ef03d08b819421214ccae214e1540aa016a4042020818ae27621b80aa0db025712b85b42da4720548e1470a494098895c0f216d13015202d80f51c283fc71e67b20e944824e2603950a18bfe51431f0e3c7c86db0d215ecd9a4552cd9a583884de0801bd88fe6b8065832c6103fd042032c73615f22684d426a42322d1e7cd5e44d09a822411245a0c70f780fa3e61f302249f22072b890fc87e2a809e14348080cc3f3044022043f0669b60a1a2573a305b4b964f70881f4c1045ee04d826c1be5123eb89801b00d81f00f80cac38f04d8f707b83f006883449300d80a28f803b665610908487b857b10003446a82521f689487da10e087048824410e2810e8824463206594087440da23211902c664f198944489a13526a03808b411308983101884580448450e827550899ec81883e61b01b189f245d1d682f01781580ac03bc1de52109f892843e11005e0d2c2b055b0778a2c1420a112513dc2c449020d8d2cc5409b37e1a2414211e2489c141b05c61f002fc26e13737e02a829a14d0688be84722391750ba849a24d09b884896c1cc0a689784bc5e937519944a43ed1040c94abc5d30871604a6a12217a0d306983a20e9874cc6434c1490e943441d323211d48ea2921d28fc87e425812c11d4c78534190844c7e40c412c1be4aa055029a08f847c5f420f94f4a7a1bc0de0bc45e266211f02f0be815829e83bc37859f17889287263932481fb069621b23c0ce86740a12a0124462e393336062831462a247923c6746891740ba0bb45680e6873484c18a20a84dc91e2fd17e85345d02111089bbc4721cd1751cc449a7d2176199c5fa6333588978422714 (parts 4 14)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_2 : testMixed (fun j=>(pick j).cap) 2059 0 2 0x33e92d496a6ed39392d449c2f02a7953c7627271d8829414a1513f38294a9e7133e415f476257d0b895fcb6e0a52529294b6e4ba1330998e263581ac160c3d64210ad87ac89c4210ad96dc81840c2528bcc68c34620609983d877423b8d608ee52607288cc3d6610210856c69a07803c17acbd634d07201e08600a80540b2868c3422fc9a081505243749ba48ee2641320e7c3342642b20e7c3346f011f959090634d20e01e067a33d14c95e82d241c25e0cf415016f277911c88e19e0cf1014a4832c28b841420a4820829fdc9042642b68e7c3343ee0489590de24081f710f887c0dd22595e8e4641c21f0cf4f0644b09284945ac2d605c91c48e232c2ba049488e2d60cf06948e24b925c9aac4907cc12404147f248222403001804541fe11201806f122a0fb82687f123811c033253f03d01e842e470225866476a53f03d1f70c761382b5085024a6a916b0cb465a4712b5072ccf45921800640d3232d39b8b649721cb35594607862480e30f0c90868533e19f03b01d822403004324540ec11700ec50429991e81fc7c622e14101265330cc8dc06e007a1f99b10f9e4e431a8f8c6e063031809c80f207937705b02d851a07f83fc65a0eb03c9bb83965480b61468c7c0ff34c854ca8e5471e41b343884de0e20680ede3c323f821010833e12e1a141084232119abc3b07041ce908ce584e603e81f48b850415c0e64eda0d603e84f02786b3066033098e4c71b81e042786c427e03306ba63526382081041c127893c40f20bb2e595202d851a04103fc7b43da1b58fc07e04c224c1e809881db0ed86ac7b46db2a388004007c93129a583884de29614b08fe0e2296094c1b40da042058c2c633106d10cce021632be0cc4a223f722c116022811410514240fa74b04a8d8022845d1d694244ce1fe09e0d80d8c0cc22e8eb422e49d24e956c19428b1459f544801620b1106c1047982ad93c451645208f047848e162053906c74e0c91ed02a81543f008f0be893028c2e31d083b661130892d815446310014405f48051040820abc2082c095785e82f42c09da858c2f42a31be09ae0da30b18582c668f1989444d8e27d3808a50d1e7780c99b1c25c45837c84504ee695284907c83e6eb1b014b8ece45d1d69a54d0241f2c395c8ae459f1771e94e047020e0127443621b2b90a2cb3e5402a019002c44da20d96384367a90ae1e5834c11e2ed15a0c44426213105482a5fa2fd02a88f65d01410be8ad04513111098ae64151760bb096c6331a81740cee714 (parts 4 13)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_3 : testMixed (fun j=>(pick j).cap) 2059 0 3 0x1bb449c2f0127169c9ca24e1781df08c02b50b885c4da81712bf92e897453729b960c8ce58322705c4afe26b22703ec5e65ca0ab1558a6e2f334f03941ca5260728f589e044e18398989e068d21810c05e65ca1a10d088606822d0196c32a64e2930394f146f011f88fc9064f01d408fc1242990b485a497810c3d50a649de1691a112f080a4052b5945c6dc36e32a0db829865404882443c640809d0244c7a4832040238ab063d3040a64f7e1693c582e41724a738693bc5da1f221002e480a21c34c145c5ea3f930a0db87f217b1fe0d5ce4c7b11fe02449ea2a12040d38f5e21710b9e9876a3b53488f4442e13809c085076a0dc27e82e48f21383de0850b241900c813f4b802d916c9a60a301c60e3121038c3f924202689962192548ff0b2659310c83f81fc1ea2c9824c1267e207f13c87e621704985f47c609627904687e663b09c13904283e32ae9ed09fa0eb0758738ad867a2c909883204a815183ac5b23c81e40b80a3046b1ad871867c25c31404a467c25c0738e7473a2192731d34bc62830ad0e649cc0fe1fb0fd8d660931cc96506784f21fb0fcc35a4fc27209e87c66d20e087041064fc05d82ecdd83db09b0de838248a0758dac1764c2159131098873e2f3979ce3836b0b98f209843840f38e101c40e239019f81c472019f0970a8a62805b15f05c63f70b38e7496257c1050c387ee09504a9f9473220a133899c7ec09520f1b7cdbe11708b899c1203d91ec838caaa2402c4045c7e256e0e08f6485c45205d890048e0a70538e9c1920c938e0dac8a411f0f8091cc520a72a90e9c1921cf249918c8c65102881894b9e3843bf973cb5c67e071060ca8c4d731d11d0a8c6f826b939c4fa27d14a0a503261931fb89f437429424488283265983758254a5c52e2ee1b405542672c38ac04c61681770bb86721173408524b0e3d93f919b85dc24032013689b458e2c70fbc2b815c22914a8fde247314829c2ee3a706488b82b82553d58a085044512288e00ae65733ef197ccbe77a2318f08504677 (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_4 : testMixed (fun j=>(pick j).cap) 2059 0 4 0x36b13949ca46015a8e68e666d4143918056a5622b109ac1f60fb13595581f66ca34f10f07ac1242b10f584d60b207d989898a68d2ab0c60b401950ca9938e4a7251eb0ea075009204912307507880490660cae48c0c918c457c5a032d86548de2b31ae078c27413a1f4078cbe013a2ac024881e65724615605d24a72538bb45da4202101d5c43821c17a8bd43526141ab8d5c8fc7951ab878c69c13a03a93d46b219b1a70a147a24fb27d8a001b80dc1e891e413e70d3b40bb41b84202e011e44384a624c8bd4e9c09a04d064495209a1ab9c989521ea0f513d4b5058a1a707a8f6a6b20be825812c6911e8835c9f617d35d82581b808f0c691e439c1ce26809884c44a81518a8c6701ce2b611ac6b646b1ad83b0c9659104d192c96016b2f1914c2b415a38592803d40b00ad1f1c67833c0af1688b444590be965012c6d22c0020c1063632210f6c19c37a1bd12281066d50e715b05643db1310de89502a336a96ccb662f90f3879c8d635b1af0ab8a8a54505b02d85c61670b382d89622e3061059cab815a0f49c2c7066c82ae107883c3552ca0cf01200902d11078aaa5552521810adc09031f820c85c15738c1bb07b64ca1bd054091442e04e847c23e2b23d09548aa47d10e7873c9265b308f9bece0c1e72d71504f745ae31d11d08e861a2738b548e80b61e80b8c9ce1672ba92c491247d2cc0860ab877921892245542aa2cc0ac05601680b417706722aa2fd82405605430b40a5ce303393020770adc3ef1f790b8cdc52a2951adc3fe1770bb92187de4fe12a895423e58d35b8e00700177130998c39e49312a8f087846fb (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_5 : testMixed (fun j=>(pick j).cap) 2059 0 5 0xdac39a1cd1764c1239a1179bf866e6ca21e10f047a0b205916d898a0b218c0c6098643c0a40d04a1e50f36182c8a1e19826286483243180cc11bc56646f1598fa07d05f03608304ba420d0798ba45d219833a9bdc3242e936e1b70de46f22378acc1ee7d423f1b047d03590cd8a1450a5d21ac866ca1028517490a48526752841bdc67e19c214929893243a0c88880d0819123f14545f05a82c50260c0a1461ac866cf4428506b835c59e397284023c11e0d721488889a01fa2bc823cb8e33819c12989320ec07616441d81910b5914c8a64b00b592801600b02d4162894060505811648b24882440fd4b000d722c910819c0ce170823c69e4b708091089a00ce33012bcf8013d19c15d85f25b439d8ab83540ec157164426064925805ac8944533e58c0c70638307d02c02383550ea84a0d9040136703646aa4a424403a4b0032e1971e2488421306713282a0150197027413a2a935a06c89941820a81698df409d3fd8be4e0c54119d950441e2ae16a8b54e3e61a2c20b54aea24c3b811f44302182ba90c486247d1c18860f466ce2188d54e5672b26e9374a8654314b8a5c9481dc0ee137423a32e2038a5cf3c42c216077090c1500cf93f813a23a2c69ad085862d3169218cc64fe37d148ce1e58d (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_6 : testMixed (fun j=>(pick j).cap) 2059 0 6 0x2ec982466e33711e934847a6fe19b96d898634111e8d042aa5b62df96fc9a64d326197ccbe6341060830441a5c4060911441a2de26c934c88a39207b83dce860f722f93e89f40c112288349f46d30851114c1a154369867033859e21d10e888251507b8be013009817c1ee4612098352134459e39720986d8d484371678e5caf25792e38670dae6d73a790e83f828d34d9a6c76e51517c14f880409821b14f854066f1fa8fd40ee6861678e5c2162e11a78d3c2021012c599805c24561a792dc2025762da147498c13009819248941300960c0cfda0fa07d14f860612809403e88020d906c8e982503f52009a181b26cc1099a9c5c26271a792dc2022a91099a9c3041822d3169848c57615496d041e20f38d883ce3e58409809304985842251e744983033510ed81f455740018bcd441281c510043ac0d933c932499268e1161fa080e407366084c99268e2a1067c33e4071d60aa50044661c38608e0019f1e6948ca4670f (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_7 : testMixed (fun j=>(pick j).cap) 2059 0 7 0x7e9269134875c64a0aa8554afc15513e0ad0c6864a2ef055472a2de16f1364fb24b2259117c37e7f022f977814c10a08512385bc4d908516788824b222096f81bc45f2fc16f89a24d120986d836c10a21b98348261b637a10dcb3c595146910451a70c386100886c436150100865407703b8a8021610b0db01dc86e61f2c5842c8ac45637a08dc8ae2d228e931851a12c0961c1c18a12c0e1900830a4363b28a8074c6aa35501dc74061f1d3042c15c62706404ccaa258b1521a7c8ac26c1230918cb26ff28e9318e36254384944c46412c3848ed876c5572ab92f85fc3b632e07583ac62f1d3165845822c0eb17804045440d815084585272938eb07584662331a7ca847002938918758659 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_8 : testMixed (fun j=>(pick j).cap) 2059 0 8 0x1d7194cafc3ae15a0d1c72a57e1028e5456863410b029814c3952470298a1c70e3c80dd86ec40b1bb053cbf00a61ee9ad891c2a53fa0b50e1c5950c489a0ffc3762b28ca86546702b286b06545772bb877cf9a69034815dcc364572ca8c149020c50629204e0e0c509c95943c832a2678e8074049705702b81e41330998a905480ae13609b026645737f89504a851312a1204a260c534412f85fc46832e099497c2fe2cb0564e523a02f01510b2c0ae2809ca42667ca2a20a90608390136157cc40620 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_9 : testMixed (fun j=>(pick j).cap) 2059 0 9 0x3298d1c68e58210b0d1c42c5612871438c7040b10b102c7ba3dd1528a943a264613418e04d040b04f19c0b865c31ee877ca762a50bf186c3be30518289a083413909c879099e13912807902a40f2079077c92e62136583c88d866638a8c147ae78d3018f1c8d046809c98083c846826796e4b7249731094041e45b91c11c84608304280957cabe666 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_10 : testMixed (fun j=>(pick j).cap) 2059 0 10 0x2c10b94ac25822f697b478c5610e88744a5a09e04f087413c6e829d9eb43a26463401068d0041a04f09402a415224b0940a7615224b11b08d87153018f1c83425b1e396d43e65fe1280e702a44962400e08e4244f3658aac8d8382 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_11 : testMixed (fun j=>(pick j).cap) 2059 0 11 0x1f8c78c5bb1e314b443a3c610e8bacdd052d3731b9843a1030f31694d4a6a521e9b744b625b2da896cbfc5b51de920090044f2278aac556664 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_12 : testMixed (fun j=>(pick j).cap) 2059 0 12 0x3419a0c5d62eb1a4897c3cc5a51758798dba6a13508ef477a1e62d28ef4db2664 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_13 : testMixed (fun j=>(pick j).cap) 2059 0 13 0xfba25f12f9914ff425f2351b8c7706d9 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_14 : testMixed (fun j=>(pick j).cap) 2059 0 14 0x32291a8dc646a (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_15 : testMixed (fun j=>(pick j).cap) 2059 0 15 0x7d8 (parts 4 0)=true := by decide +kernel

theorem first0 (tail : List ℕ) (mem : tail∈parts 5 15) :
    ∃p∈plans,List.Forall₂ (·≤·) (0::tail) p.cap := by
  change tail∈(List.range 16).flatMap (fun b=>(parts 4 (15-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness0_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_10 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_11 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_12 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_13 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_14 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness0_15 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_0 : testMixed (fun j=>(pick j).cap) 2059 1 0 0x1df0ef84ac25613c07883c43ba0f1078883012b09588ec2561e220488ec3c42f21510a8860c1650958c185ce0a50f109747721be0df0bc84ba242151090843412610d0b9c4340b805c043c21e21a05c097477210f0df099854e2a717b0bd84840b10588b0c3d60b110d056c38e1c70e382e04ec1ee087871c2ba15d18f8ff868c1c71e4857454e3b018087145ec30109904c82c80b10990b0c8da16410d0b0c72834d0e381e03501a80e504ec27610708385741501ca14e04ec5381071a98d4c47023810a8c0442a1e10f0878466c1e10990e7c3341640f083501a80d506a89684b40d411b08a81aa1c705186a046c1ca12184ec60410712d048c24632c1218a705383020cf0b1424623822189a84d421518084144d20a005005d82ec2a605007842ec2ff1ab065832c19606a0dd46ac0d50cb045411608b1910ac41320990cb09681160ac191090c24a0990b8083841c12306903488442b114e05c060420e1070d441a43511d589a85722480a3851c7460e104509a454c0a00f083006f625912c89643281610b0853829c1960cb06502c21610cc85384b207a12d022c2c22061588ac413218409884c43d01e816f87f41ea0f50b802d026220e0f403483962860fe83d455a2ad15688383481a415b0ad889810008009e42002790d1868c28e39b0af868c4f21f10f8857c3b029314987c463c3560b303d05261940b0858455e14e12c865816a2b70b0881855e1790bc867433a19d12b85b42da2bc05485e470a19d098895c0f216d1300af02d80f510603fc33a17f0bf8b4c24e26021a0a1841820c1568ab41dc17f0d20d4456c45514e8a743882ac0800f10558279065832c5581a3042032c53415f04a04d426a1f114d07083841c209a822411231e0c707080fa29302782242c22071578abc3842a809e06843420cc1dd8440220179066867433a1a118a05b42ea2bc08800f01041f704d826c1be1de0ef09801b00d810608303ee1f704d85fc3bc1de068834472c0d80a288303b61f710908486321de10003446a825214e89483de10e087048824410e0fc8ab02441d9065876453e0da14f87642c629a110888453e1350ec838048811308983101881c9044845048841908987081881c9172094410a25116d02f01781580ac03bc1de25109f892843e11005e0a602b019d0778a2c1420a11250a542c420410207dc18e09b10f077814211e1258a541b020408c82fc26e13710f02a829a1080688be8472239175081049a24d09b884843c1cc0a689784bc3bc1e28f144a43aa1040c947541ef0870f1055812217a07e46983a20e9874c3b21d91490e943441d31c087645342921d2888453e25812c0d0c488244190844c3840c40e48b905c82441dd88f847c29814c089844c1bc0de09445e22da11f02f053015811303bc37825117889287262da17d8bec69621b1be0ce81f80a11ad0d6852a29510206283141f7168887843c1de174092c6b43c10e6873440818a19a04dc5a221e17e85345d02111088f044721cd1750ebc49a33417611405fa3bf1df89784223bc (parts 4 14)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_1 : testMixed (fun j=>(pick j).cap) 2059 1 1 0x12b09e04ac25609584ac2562f00468bc854412b095829414a1510df029437c25d121049824c2e705c02e021e0a505c02e021e10f0df02e04ba24205882c41620b10ad87ac1620b805c043c21e01d05c05743dc10f0df05742ba2a70e284c82640b105884c83d60b1033856c0b407803c02e039413b07201e020e0a805404ec27610708385741501ca10a871442a26402804c83340b106a03501aa0d511f83501a80d506a81e01460d40e504ec1aa10705180e415012312184ec0be1070cf048c24632c10a841420a0a005009a41400a009909a43340a004883501a80d506a8cc011608b0458264132099051822c1161ca073026413210705c822c1a40d212184941322d60cf06942460d20690ae428e147070838428e0a005003001803a305006501801940a7007c26819406a081829c0d503d01e811608b103066413209903d04c411613810303d41ea09905a02d006a123069034850c0f507a86401681310d206901a41cb0800400200248080051c2be0e10a389a42be0a0005830043215f07a03d00ec19407685381fc0f405a82d41262060cc853855007a05a822c02e16d05482a41322a809884c40f20790b685b01520f507f82d02620eb03c834824e2860b603d40aa0ff1c7854c3481a4093898038810008006801960cb18402101080cb0af84d41080cb0b7057c3b0135044822411218e03e81f426a089044881c31c0d603e84f016a0890660330220110066833427825712b83302da110054820810409b04d826c0f20bb13003601b00f504103fc13609b06f80841a20d106c036028a1db0ed86ac1362120d208001a20d1129043821c12202684382440e2065832c1b40da042032c2c615f06d010426a0e0070044c1880c40620224112114089844c0fa0c404a822422820705e02f01780c407783bc1de0cc09f84401780bc06680881940ef050828414216208802f010415804d826c1be0a105084781b00d805382fc17e0c904d82a81540a106883444720d80a2893417e13709b884815414d0a683444bc252104082061e10e087048824410e1a6074c2441d30658a483440da0e9818c2c629219886883a613512c0380524113089831018825804484504ee23e089814c1882580de05083782f111f02f01781580ac03bc1de1bc09f892843e11005e0d2c2b021b07786f01420a11250c5c0de18a0c5062843609b0ae0ce814211e17407341b01cd0c502fc26e1370bd02a829a14d06888444721cd0e68ba831424d09b88485fa1cc0a68978422211 (parts 4 13)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_2 : testMixed (fun j=>(pick j).cap) 2059 1 2 0x100c49c2f01270ec414a0a505282942a22b50b885c414a0a50a88a2414a2661330d603d615b0f580f42b61eb05283ec2b63460ab09983d81ec1ac03941ca1eb072856c0f007803c056c1c807803c02a01502ca07201e04cc0a8054080c32a2640cd039446619a00688fc2b619a03c01e01242990b483900f010c05402a05941690cf067833c0a80b7841420a10513204142980d304882443c619a09d02441ba0dd1a682380f033d06e8a6424a12516b02e41720a80b7849424a1f20cf02e434a21c196092020a105124030018017b132030018019a09a02441802a10cc81e80f407a06e85a83323b503d01e801413809c049405c0dc03d02e465a1380e5885024a1900c8067834a2d9035872c7860700e3092020a1bd0ec02681800c00ec07600ec07610c83f81fc13403b024c12619907f01e80f421704985f433209600481e84e407903c81e42d812507f83fc1fe0eb03c81e439616c0b609881fe0ff0a983ac0f23c80e587103401c4042021010825c042021067c1d8073821018021903e81f40fa0760ad0ae01ac07d03e84f027809306606641ac07d03d04f035a0cc06609e810408204104f010607903c82ec0a416c04102081fe32d07581e41761cb15905b03b608207f86ac2a636b0b988004001c40f387101c40e212983681080840b183681b408405b058c0b60da0b38e7403611410501f40fa09504a845022820a06b01f4278095023833019811700c099c1200ca065038c1982400b1045c1040820e0832801e07905d84782c40a705382081920c905502a815403e08f091c2c40a70ed876c1921cf05502a840011e17d08204101c417a08205e82c6071060c4a60da06d02102c616319883684fa27d0b18a5032619309704b837411408a082832607d09702546c011413b8eb45542670ff04f04c61680660bb86721170e005244360ca1458a2c5dc2400b1058838008210d886c2b815c0d3047823c2470b1029c2ee3a703208b81540aa0d304785044511460e003e81db1760bb05d80aa1a808005042fa (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_3 : testMixed (fun j=>(pick j).cap) 2059 1 3 0x12709385e024e0b8836c2e22f00b88c5456a1710b889ac1f60fb0ab05581f62f307283941ca1240728c1c4d60b207d8bcc6841561a101ec5e6195072839447e0e511f8ea047e09204905a42d210c04906602d21690c9043057c2991b706542980910488244274091048878c11c08e04882480a816904700501720b914c8bb42d21f205c82e443821c17a8bd435217b01605302f6091048878c69c13a03a885c42e19b0470a1442e13809c08501b80dc05c82e413e13810a06401b819005c8b642702d90e3071838c09a04d06442f609a1ab88641fc0fe048824c12605907f07a842e093049825812c11a08d035c12613810a02581b808f05c83ac1d61ce10a098832019015183ac1d61ce1138b8038c1c612e03b02520e704d04a443216b0738a0c2b415a07f03f83d40b0049824c6780fe0af001835a0930be89e812c1c108d020c1060bb05d885019c1360e080fc1060eb05d82ec56408109b06403822a307585cc1762f90f383881c40e20710ab84b802005b02d84b80e70b382d843220a061025412a0950f488281fc03004a825412618608b845c12009004a838c1c624008b845c4ce0900e0820c1c60bb05d829c14e0a706483241920eb04e82ec23e247053829c6260c9064873c16617308f87c07081e71c203881c4183124838830633e12e09f44fa0b614a064c3261670dd06e85281930c9886012a09514a0e644141931338ac012a1680b40bb822e1170a48240560263071819448033908b87702921c10ae05702b80bb120091c14e0a70bb832419215c0ae095423e1f01238e0014e177130832439e15c12a8f08504282 (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_4 : testMixed (fun j=>(pick j).cap) 2059 1 4 0x8c02b51438a1c56a0fb07d89ac1f60fb15a849047a0b205903ec4d60b207d8c6032a1950a4049012409213582c812409207e86483240920cc065432a1e309d04e83c613a09d024812420d0798ba41241981768bb43242e910e08703521950d48acc1ee1e309d01d40ea1e30cd84e80ea0921ac83701b80dc0fc027c13e28006e037067e19c04f88705ea09a04d02681341910f502683d407e1a702600ea1460be825812c1ea06b835c2fa09604b023c11e0d704f85f44c409606e023c31a2a30e707386b60ec07602681341910b5826802015a0b587a81600b00ad0cf02bc15e05805682fa09604b057810608304185f419c09606e023c10608301687385640ce131041854608319c07385f21e70f383d83540b605b059c1340b605b030818416705b05685c60c207d02c02381e90ea824012009001c03642fa0f004b0240120083041855c2ae2130670070120150041827413a11f15906c84c41820a8073c39e09d08f847c3ce1e719d8d6c41e2ae16a8b5416c0b6171859c2ce0b61e80b8c18416708205683d22aa08888605601680b405a05542aa04802405601680b40a5c6721dc0ee024023a0830b4055c5de1ff0bb85dc2ee1500cf895413a11f08f8ac83fe1770bb898439e1cf12a895423e3c2 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_5 : testMixed (fun j=>(pick j).cap) 2059 1 5 0x1cd08bc66e22f11e82c81640b20590c602903410a402c81641980c902c832419815982882902b306083041e60b2060866041a0f30c9017833039207b83dc5660f71ac866c0680c1122866c1e628508506603361540c906703383240c8888032222007b86441300980a3051833609806b835c1ae19b047823c11e0d711107e83f408f047835c67022207603b01d816b07606442d604805802c02d609805802c054019b0088a140ee0d7167833819c08f047835c20210106703385c208f09e84f42022f915703b01d813007606442d61300960c0c2d60fa05802c023812809403e81600d906c87541d20e9197035c03235506703381d208f0a8027413a09d0d903383041500a804f413a09d1548cec41e20f0d503b055c2d5098034049816b10c08604983031c188601f40b008e0d543aa12810c05803ac0d914b87703b80e908e847465c29714b884c19c1dc0a8047433e09d04e88e88581b20ee06082a019f1e682744742f9 (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_6 : testMixed (fun j=>(pick j).cap) 2059 1 6 0x33711e862c47a23d0aa855468215513e0ad01820c1106830418220d16f030488a0f707b83dc37e0c1060883414c0c108505502a819c08506707240f707b82601302f804c0260182245106826001810a1678e5c2a81b60ce067059e1fc14687f051a0f717c02601302f81500c2413007703b81b421610b0db01dc202101120842c5c234f0ce04042022d209804c026006109603e818a0fa0e184a01300fa06c836425012807d01dc1b20d9109818815c03306403642022130c1060830426c123040455220f107883c260130126112826012c126093c1f40fa1260c0c25012807d07581b20d91d304a045822c0eb03644042130d80b8433e19f0cf84045522131c3860830419f0cf89182e82a9 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_7 : testMixed (fun j=>(pick j).cap) 2059 1 7 0x1d705542aa15515a05540f82de0aa89f05681bf10b029814c10a16f029821410a14f03781bc1bf06f053c36c0a608504288261b60db042831828d0c489a051a0de15002f40ee07703b842c21607703b877c21610b0db01dc46e23716904b02580c506284b030a0c500f070c3c818503b81dc54010b05702b80ee0c80998a902160ae136032026624616909504a823209604b076c0c5096070c5fc1850eb07583ac2fe11605640ee1d610106c02160ae116032026620223306c060822c136091848c3ac (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_8 : testMixed (fun j=>(pick j).cap) 2059 1 8 0x1d70ad040a20510b029814c0a60530e545683760a7829814c14f15282983a22d40c486244d032a04f053c3580a6028877c3582a50bf0b503be305062831418a0c509c879006213912802b815c0ae07904cc5480ae05703c826613312a09504a80c50628f1c5fc0c509c89943c81590ac89947402fe05702b81e41330998a905480ae13609b0266457 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_9 : testMixed (fun j=>(pick j).cap) 2059 1 9 0x1a3885868e21610b03a042c2a50e887444d009e04f087413c1df15285f82fc1df13404e42721e404f04e42a40f207903c83c808707903c83be30518289a05ee13909c87903e613912807902a40f2079077c60830418203c8592382 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_10 : testMixed (fun j=>(pick j).cap) 2059 1 10 0xb945ca1d10e8827813c09e10e82783a21da04f02782a409e0f305482a41d11280f1c4b625b0f982784a01520a902b44a039c0a90aac556382 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_11 : testMixed (fun j=>(pick j).cap) 2059 1 11 0x1e3087443a2eb1a4840c20621d08187984b625b12d88742061e62278aac5562ab (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_12 : testMixed (fun j=>(pick j).cap) 2059 1 12 0x5d61e612f879869225f0f30ef45d61e6 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_13 : testMixed (fun j=>(pick j).cap) 2059 1 13 0x12f897c4be3b8 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_14 : testMixed (fun j=>(pick j).cap) 2059 1 14 0x46a (parts 4 0)=true := by decide +kernel

theorem first1 (tail : List ℕ) (mem : tail∈parts 5 14) :
    ∃p∈plans,List.Forall₂ (·≤·) (1::tail) p.cap := by
  change tail∈(List.range 15).flatMap (fun b=>(parts 4 (14-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness1_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_10 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_11 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_12 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_13 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness1_14 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_0 : testMixed (fun j=>(pick j).cap) 2059 2 0 0x38889e082041013c08ec47623b046904060c165183059447615139108ec82043b1bc049824c1650930c1888023b08484245822c11608424d9e2c82ef8b20880126183110068a34513b07b817401d08489d83dc2c11609cb43d831f0e287145901640b208cc2c816403392b80b41640d406a03501ee0720dd03501a818f8b28c8e2c117e06a047023822d87148b6336028116c2c816416c05f073016416c08d846c22a115028c1461a811b08a845437405180e446c16f2fb08a80be2c51628b1447023813509a85ba2a60bb05d854c0af0bb05d854c16416c05d85fe1d70eb845422a0dd11b08a83ae04005186a01580ac07305c02e0170307983c15827b21590ac2e017016286945b82382d189a84d42b9070822811423107082282ec2a620690342ec2ff18e807c2682b715b8adc63a1d71e5045456e2362ce15bc4541840c20f283d00ac0f407f43fa17005a02d006a1e80f40b7c3fa1fd18005c01682c52a987a056c2b61d589a85721a30d18ddc3460e104507c454c1a300585d83e216607a03d00ec1f10768c742cc0f405a82d456e31e0bc85e42f205d05a8adc02e59c05482a42f21841e509c83d01e816f87f41521790b802d02fe17f0bf849c24e2bc0fe90ac0aa31607703b82fe2d30938ad853a29d37b068087212a0d1868c5982cc04a02505981f10b7111012844416607c463c18e0b303d009e04f15c081c31c0d613a980409e1a10d0881c76817906683347941a10d08c502ea2bc01e00f019a531108037c1be3140ba8af03fa03c2988c5899a17f06f808424e5e21cb051428a72f14506ac1dc17f18c9ae456c35414e87bc3de1ef02687e42821ef0fc87e46101a316607e466a22104a01045980e007008844421c90e487241c031e0c708848881c9027975810a0850908484d741fe0e4868434208509f887c24217906680881941a118a04fc2ea21f2e080f0a620c70638cc81be314125892c3761bb08c82fc17e0c71e585fc796108084092c72c1bb0a2846417e72f18e0f2c3981cc084092c6a86ea14e8c943de1ef19294d43de1f90fc94d458c5190fc936c3441a21c0818c66a4db11086887023811a18380686321110911025c1c91a18d0c4ee321245814c44c1c9113050810a6c032204846d2369113089834252109f8c6c43e2fb0e00becbd422619903f01f843521a8c5c0de2fb17d87ec18e2d116883f034c24b1258c5c3764d508c82fc6682d10bd0f2c8f61080e411d872c4aa26a8ebc75e33419a0b447961cc1a811d88ec5bd (parts 4 13)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_1 : testMixed (fun j=>(pick j).cap) 2059 2 1 0x9e04f008d04689e070c1511c302342a2126093049870c1260a88a249ac4d621d8de024c1261a280f468a1ee00e807463e1ee0ab00743d81ec0e28714466362033819c0b434503392b80b40e400e92b863e1ee0720bf05f81ec09007140a005019b01402f8336006819c2f805a051828c1464a30f7039014603901c85bc59405f02f828c0723890b78b7438a2dd19b01402980d325115b42f81d70eb8cc01ba0dd0eb82381460a306e8f001cc1d72a7028c0723c00b7839850805f1d9869434a2dc13d8ae41c20e107083846f617b07090346f601f00f84d004c2a10eb807c26857006e85a84fc1d72a7028c0143c016f839805c0b405a00d406a3c013d95d060030005a02d006a2dc0358b7c57207015c83841c21bd118802c01637b07a03d001607607691e803e0b503b02d41da47a0eb83d016a0b500b805c1520a9004846816a27200b83e41520a92ae82d01680351e6049c24e1b505481540aa0b40a9854c7981270938b8034012a0d000c825430807084a42dc308073802c85e16e0c703d01e807615c03b41ac0d607a02d416a2b810386380860cd06682d435a01710382a41520cd06688401be0df06f8b7c0a40a909b033416821006f80840421270a2851428a0550d586ac2a60df010849c51c4ee026813434004d0950c20c2a7591298c2008204107003800b661502093500360e00c70c381e82d026a038040e18e06b07f83fc0b502384fc27e21f00c0334044022065038c27e13f10f82a47e20cd011032801e0df01d1b1443e5c105f82fc17e4cd025037c04203e0f80a3028a14505f82fc35631c0e6073039877e1aa0c9461e23c187813464a2c6163060c4a61a20d1018c0c64db0d1068808206307003806421a209704b83740e013b86380a605309714e82841421038c84c880530ff02f84c614209f84fc43e1c00e003340440ca23c148427e31b03781bc3801fb0fd91e08f00df0d30698d8a317037975017e0bf03205e82f447b0d3072039031714605143e80bf2900c702f41cc0e60d40390354 (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_2 : testMixed (fun j=>(pick j).cap) 2059 2 2 0x201854470c1512d3836c2a2289143854441603d01e8e1807a1510ab05583d81ec119919c46612401e88cc1c80e418396301c80e419981ec3d820313a08cc01a00d1198b0801a02836d03901c810c08605bc5940e42f284303d816f10195b42980d31ae05301a600d06e837411c08e36d03740a872304700502180dd0b78b283e41f20d2869434a16f25a12d035217b01605301a613409a0a84be413403a83741ba27e04704d001400a0b500b805c23511a802813e16f18000b83e42350d286940d606b03801c037a36f26586f42f607603b01d88f413403b01d85420592f904d00ec0dd0b509f801200908d00284e40f91b980b801211a0c689c87980f92ba0c006007030a9854c2a606b11386800e05e40d004a42520e707384a4e582c700981d80ec05c06b035826807615c0ae01ac0d60af001835a1ad1ae89e81ac00908d09c835a36307c814826c13600d00fc4e43201e60d740a408109b06ac3561530a985cc2e647c17006804a61a01af094c866020094894c0b60e7219806c03605b0610b400ec01b0f483581ac0300ff011c08e18600c00603fc0ca065011c1c635d13d00603001fe065003c01e1571ae81486be071219133419400f1e600f807c28c1460d7c6261ab0d5854c16617301f07c047837f11e06803061831248b183062531fd8b188664171e8016c25c12e097006c4ee6bc18704b825c1ba15c09dc51e0d60ff04b84c604718609dc3800180a485241940ca07181946ba5880e007002922d7065003c34c1a60d30d9c3fe1c02ea01900c822e23d869807c1f01460a303e81f4130819045c5a41a806986a054d (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_3 : testMixed (fun j=>(pick j).cap) 2059 2 3 0xb4e0db06d8a1c8ce0db11785582ac315233849060e12418387502ac15603d81ec4e82740a4049060e3071fd043021810c07e855821807b15f05304e814c25108d029808e04708d00a808e00a00502180540f9023802810c15f15ac35202c01605ec05814c0bd81d40ea2a104702380ea60802a0a0011c014086027c13e2800f907c867e45e04f95ac9681160d485ec05814c0bd928899607e02c86d00ea146150816411c11a08d0b005802802ae846823418d04f88886e61fa0f9046831a046307089c5c0129094839c1ce129073839c020283163839c50628315081642bc006003027035a27a1b5046800c1ad0d68d8c26c13609b00fc07e1ad01684bc10208109b041807e13d0b985cc2e62e01af03d8040020094839c040129167030818428314187a461c0300180a0c2381860ea8c3806000601c038c1c60f01f883a423439e071838c2ae27a09b0070ee203f1cf038c2ae1f02c4020426c3130b909c41660b30b987c05c01830c1892430618312480802522ce35e039c3741ba0dd0c3818477708206e83d24c108880c04c61ba1318618da01490a485244c60e303281944f43f10a4852423a26307181945de1ff0ff84d829222e11708b880c23a0f80d9c3fe5e8130898445c22e05985cc71c1f0 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_4 : testMixed (fun j=>(pick j).cap) 2059 2 4 0x14388bc50e22f09204903a812414387502901240a404900881d407e8b1057c2be1ae02882901241ae103c1e60f31a2103c1fa0f3318817857c1a91ae06a40ea07503a8cbc0680751228a001e607504f827c50015419f87e013e09f0d488803522201ae01f836807503a81f86121b403a805481e0c3185863431a09f04f87e83f430b0c6863413e22218698b0352220008004076e04800801f82bc15e03a8518d6436a00885783ca3631b18a006d415e0c6863405a02d35d87e820c10609e84f405a47c07b06a81ec1aa1af14ac1840c200807a41840c218904702381d506105780700380f483c01d20e91cf00e0032157078007003863f0c68e7805a1570d906c803810613884f47d615723e0cec6bc0f60d50d787a03a131603407a00c206104102081e9088830862410408e07a43aa1110af058007038c33c83c0bf60e908e847473c1570ab87fc3fe01c1a904740d02880ab88e83fe1b213089844c22711e68fac47447c (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_5 : testMixed (fun j=>(pick j).cap) 2059 2 5 0x22f117862c45e14836185205882c413e028814414807983cc6880f307981780bc392051052006803412283cc06834412285501e633f02f0c9044022034208801bc14618480d028c14618483cc01814611107e82a806a19f98384441fc11007f00900482958edc0901460a300440221e50a301b4cde0111ec07946fa2220fd07e895e13d09e84f44441aa0d507f03540612958c4809011c08e075406c31208e04701d201107487940320190ea81881d203306400644441b20d903a495e13d09e8fac7d633b0d50cec3540d006813fc4640d01ef893c62431208e04703aa38a0b0058023838c0ea83a41d211d08e80644044a10d803a423a11d14408e84741b20d90e1c6a411d09e8a202e823a (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_6 : testMixed (fun j=>(pick j).cap) 2059 2 6 0xc58e2c31627c1c58d100f85c410289f07241bf12286fc6881400aa055068824514f03781bc1bf06f053c61200c00609142a81540060b503181fc0c487f076e0de1b682f43ca1e503686b07b000c0f281b44821541ec079446e2370fe01840c23b7030870c30a18500f070c6121850f287940da06203100cc0660c82a889040c4188019832046e55116911943f82320308f7c49e232344070c49e1851c5099471850b1c505643ca38c10106c00c438a01983207182021c386c070e3901e68f342e8174 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_7 : testMixed (fun j=>(pick j).cap) 2059 2 7 0x13e01f040a07c0df86fc0f81bf10289f01bc0de06f06fc1bc14f13789bc5a818c0c483781bc0bd06f053c17a3d80289ad835826f0bf08dc3182d20c4870c30a01e00f02f406201e0e186b030a0c80640320a161880c4032019023716908c8464232119070c30a18500f070ca161590ac89944041b00d805641900c810106c03601881c8032046e202 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_8 : testMixed (fun j=>(pick j).cap) 2059 2 8 0x1028b9440a2050a783a029e3b2102853c3121890a786b00a20510d605f80a22d40c48624eac031018853c35803102887743580870bf0b50e143d70c4852c5ee265132856406215913286b02b21591328e206fc3900ac8e40592388 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_9 : testMixed (fun j=>(pick j).cap) 2059 2 9 0xb941d00e83b58cac1d032b0bf05f82fc1da2088cacf1e1030ee821c10e17e0ee8f5c5ee3d70f987ccc0439c0f982b43ba39c04385f85922c9 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_10 : testMixed (fun j=>(pick j).cap) 2059 2 10 0x1728b94b762300ed040c2062e208190f43b41f30f987cc15a0ad1ce07cc15a43d (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_11 : testMixed (fun j=>(pick j).cap) 2059 2 11 0xb76103081840c6921030818b8820643d (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_12 : testMixed (fun j=>(pick j).cap) 2059 2 12 0x1a48d247703b8 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_13 : testMixed (fun j=>(pick j).cap) 2059 2 13 0x3b8 (parts 4 0)=true := by decide +kernel

theorem first2 (tail : List ℕ) (mem : tail∈parts 5 13) :
    ∃p∈plans,List.Forall₂ (·≤·) (2::tail) p.cap := by
  change tail∈(List.range 14).flatMap (fun b=>(parts 4 (13-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness2_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_10 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_11 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_12 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness2_13 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_0 : testMixed (fun j=>(pick j).cap) 2059 3 0 0x100ce2208d04685942ca3290b282348763780b297542ca1090848a249ac1090848b20dea2c80b280f44ec0ba00e80742123fe05d0074212276164063c590362033819c0b46f503389d80b40ba00e84244ec3fe1ba0bf05f86cf090080c0a005016c01402f8398006819c2f805a1610b609462761cc0dd06e803901c8e447fc05f02f89fc0723892d18b74cba2dd05781405fe0d30578b602f839808a845422a2ff1cc010008011505602b01cc60002004540720ac056039850805f1d98ecc5b80ac13d8eac11408a118822811423105782285fe01f00f8b6004c2ff18e807c22a1152b805a84fc18402004540140ac056039805c1840c200d406a0ac13d8d906c86000c20ecc06a2dc035968c7560701bb8dbc11408a118802c01642f0b3059801642f076859803e60111291a41da31d0b301740ba1e000b805cade0b70048174ad246900b83e46c836418b061062c0351698b4c5a61b51b201540aa0ee07703b85a62d327c0eac87212a21c80c825409404a02282dc09404a002c11816e0b3025009e04f02783b463a16613a813c09e4692a48ed008627502e813c8d20170ba80f007803c0c208404201870c385d40a403c01e0c5862c21019000840421751b30d9807805514503b81dc319010978851c4ee026813428204d095050487233519a825008204119a85b80b60940208c28036549245859861404f027821410a12109089d461404f023821410a12100c17a80440221990cc810a17525680f00780c7011031c01e18701d05d437611901e046418e0c70251ec004203e08406ec37611908c8a2818e0ee18c8c642101082a693b861e23c1878134a321411369464e6a3f81fc018c0c63351fc0250082063104882464e3f81850c28eb02092a4922c0a6053185013c28408504284842420531b482f8a741420428c6c95a1211b48da404433207e03f01f817503781bc0781fb063831c6640fc07e10d486a1bb03784642321fb03205e82f40fc08404203904aa0dd8ebc2323af2900c702f431916d84203905bd (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_1 : testMixed (fun j=>(pick j).cap) 2059 3 1 0x468ca411a08d1bc036c6522890468c5441603d01e807403a01d144807403a43b1bc019c0ce05a01e819c0b401d00e96300b42fc00e81ec240050028014001a00d033816801a0280be016858401d01c80e40be05f02f80e407212010181400a00d302805f01a600d03385f00b42c2198128c0a80e63b3005007203913d83980be05f17e00e45b827b16e88c45ba231016069c03e01f013009803e01f19800982d427e00f8cc001400a0b500b805c23501a802806a27b07300b80be23501a80d40d606b03801c037a00b005802c46200b00583b403e01f00580981da05900f8cc044a01700b89f80120092b4802802e01707300b801223501a80d402e0f90da81540aa0551d980d45b806b11384a80640321b780c8254231005802c2dc2c7009802c85e05c13a807c4ea2252e403b408604313a8018ae001700b8ed008600910800a442001707c814864643200d00fc06a02101080840a408102a8154e06210190008404228e026813409a6c201904a808202002085b80b6041005806c03605b3eb01045a001b0769d784ea030168011c08e18600c0060044022011011c02e7521da0060300022011003c01e03a01d01486be071219008809400f010808407c6133098d7c0aa31c18e012816602101f0a3847804d0268c3c09a12a124818c0c60631fd81040820630b7016c7f6041031806cdca053029814c5a01420a1050851e05302982f817c0470a10c6c768018029808804453a0a1019463606f03787ec3f6022108003c80c03a18d81bc0de35f0fd81900c804a0bd008407c1c825501bc3e81f40fd81902f417a16d8b6c3901c8 (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_2 : testMixed (fun j=>(pick j).cap) 2059 3 2 0x8060db06d8c5407a03d01e8a2407a31510580f407a50c01e875051233303d81ec40600d006803401a028161003405058c07e8b0866607b1c4880c1a664d00680344680d300680a00a83fa00a0050f0c0541d48ea40285e51c48e2440602c016034c05864d069803446816a13f0b0801400a00500b805c01400500282d402e01708d429400a03581ac0e00700de8dbc0581bd069889444a07e02c86d044a2250b5002401200900500281f202e004802446a00a16003e46e602e00488d4ad204603581ac0e00700de8dbcfc21bd009804c02005c163804c44a22502e01643ec00600302702d427e004802400c00a16003e40a402e004806807e32001683e40a4081219006807e32019001ac44e5dd03803d80400200de816c04001b00d816c0262d000d806c0b6030018011c03604700c006006000601c011c30c01800c0024ec800f007803c1f205200c007003403f007803c07c03e02902040e23130b909c401e0b301f00f847837f11e092482e417124808082e2ce02d87b43da01b00d816c7f61ed082006c8dc28f08880c05a0047023861803001816b8b5c5ae0470328194e780180c00b5c5ae00f00781945de05209f01c40c8064032003c80c03e01f0d9c3e81f40fa01900c85a4059969007c54d (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_3 : testMixed (fun j=>(pick j).cap) 2059 3 3 0x6d836c1b6315286036c3a850c03d81ec4e827430f0fe80881d407e8b100f607b13a028846806011a015002801400a01501fa01400a01780a802c01600b088c02c11a0cbc06823402a0fe80280140fc01507523a900a07e08bc32408b00b005844601601f80b21b411a01f80b21b429800540a805918580503f02c01600dcc75230b330811808c2271868458bc82c7008004058e04800801f80b20060030018138059008801800c09c1600dcc6d403f00300fc05a02d040820420c03f01f811805a12f07b00800400200100b383660200080b3806003001819e030c059018001800c0380c303c06d403000300e0032186078007003803f01f9e1405a12f040820403810601f82cc1660b311397744920f6010008059c249010034059c2c727f813820846e08880c006010433c0618982111018001807006503283c098273f243921c80c0650328d9cc8201c1a900fc0d02880328bbc6ce0811898c4c2e427105982cc71c38e (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_4 : testMixed (fun j=>(pick j).cap) 2059 3 4 0x73d0ea062c3a838b02201101fa0440ea028814461e3aa01103a80fd16201780bc44605106bc0680342f30cbc0681f80fc03f4d7c1f802f0c9074844603f06d036807e0da00d002a01506186d00180152ec030c61606a0fc117864830d008004009001000806d009001003f004402253000a81b418601118587e005a02d120841820c10622f00b405a0f61d083d87420100080e8409001003f1ce806c03801c00e01e001129800e003201900e007003803301c006405a0f000e007020c27113880b4eea0f616683d859a0d00680e84208010082044422210408211b82221110b000e007046e078044490e16001c00645de0f000e00706a406803400b45de4a115d007020c2710340a202e82ef (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_5 : testMixed (fun j=>(pick j).cap) 2059 3 5 0xc58e2c3162c405102880f82c402f017814403401a00d006814030580d00bc05e14f02886da03401a0db484a00c00617987e806a006017831830d02401200900481b68044022744036804402200c1be81b44820110350a446fa32418681840c20480240d2806c03600f0afc022011400806403206200880cc06601900c89040c418801984080321d218683401a04ff030834049e0480680f7c49e0360b0058057e36c00885802c001900c92840c40f10198a2003228815d0ae86a43523b00a202e8174 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_6 : testMixed (fun j=>(pick j).cap) 2059 3 6 0xc581f031607c1c5982c0f83b23a6050053c0571b6803001800c137803001818c14f06b835c0bd0d701b417a00c00601b448226f0060df40da0610308184d6001e00f02f406201e036818806600c01981b40c406201980cc20470a23281840c224f0308d2849e6b000f0f7c49e2bd20719d00da06203100cc06637d1c409040c418801984082e8174 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_7 : testMixed (fun j=>(pick j).cap) 2059 3 7 0x3e01f076407c14f03a00f826f137863053c0bd19582f40a205105e89bc0a218c14f007803c03100f007817a03100f07743100870c418e4318465232852c5ee01e00f02f406201e33a0df857a40e0390e206fc1880c418e4592388 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_8 : testMixed (fun j=>(pick j).cap) 2059 3 8 0xec81d00e82000cac0a20511d901440a21da01880c4062031028821c0620510ee852c5ee14b01880c481c37e01881443ba37e04390385922c9 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_9 : testMixed (fun j=>(pick j).cap) 2059 3 9 0x7403a01d02300ed03a03ba08704387743b42f71958bdc15a0ad043821c15a1dd (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_10 : testMixed (fun j=>(pick j).cap) 2059 3 10 0x4601da17108c03b40ad0568b8815a0ad (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_11 : testMixed (fun j=>(pick j).cap) 2059 3 11 0x17115805c4560 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_12 : testMixed (fun j=>(pick j).cap) 2059 3 12 0x560 (parts 4 0)=true := by decide +kernel

theorem first3 (tail : List ℕ) (mem : tail∈parts 5 12) :
    ∃p∈plans,List.Forall₂ (·≤·) (3::tail) p.cap := by
  change tail∈(List.range 13).flatMap (fun b=>(parts 4 (12-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness3_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_10 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_11 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness3_12 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_0 : testMixed (fun j=>(pick j).cap) 2059 4 0 0x46859411a08d0b2836c212165046842441603d01e807403a01d05d007403a1090c7819c0ce05a01e819c0b401d00e84240b40ba00e81ec240050028014001a00d033816801a0280be016817401d01c80e40be05f02f80e407212010181400a00af02805f01a600d033845408004002001080a80e6020005007203905603980be04008a80e41580ac04502281140af016022803e01f013009803e01f08a80982d418400f810001400a05600b805c04001a802806a0ac07300b80be18401a80d40d606b03801c011400b005802c2cc00b00583b403e01f00580981da05900f81740ba01700b82dc01200902e802802e01707300b801205d01a80d402e0f90da81540aa05507700d41dc06b11384a806403204a00c8114094005802c118094009802c09e04f0b3007c09e04f02783b408604302e801809e01700b80f007800902e80a430e01707c80f007803c00d00fc06a02101080840a403c01e01541dc0ee0770084042175026813409a14101904a808202002085b80b6041005806c03605b04a00ec09e01b0428484242030027811c08e08500c0060044022011011c02e08501e0060078022011003c01e03a01d014807803c063808809400f010808407c1bb08c80f00aa0c7063812816602101f042047804d026850409a12a0a0818c0c606304a01040820630b7016c128041031806c412053029814c09e04f042821424205302982f809e047042821424201802980880440fc07e01941f806f01e00f018e022063803c1f803a0ba81bc0de03c08c81900c804a07e008407c1080dd81bc2321190fd81901dc17a07e04202101c8 (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_1 : testMixed (fun j=>(pick j).cap) 2059 4 1 0x11a0db046823407a01d00e807403a01d03380f407a01d00e80740b401d00e81ec0a000d006803401a02802d003403a03902d017c03a03901c81400a005000680340ce05a00680a00a805a00a005007203902f817c02803901c848040602c016007c03e02600f803404c02600f807c01400a00500b803e014005002806a02e017017c06a00a01a81ac0e000b005802c01600b00f802c01602600f807c01601700b8024012009005002802e02e004802406a00a00b805c0aa02e004815406a03500b81ac064032019002c01600b009802c01605c00f804c01602602e010c03e006003005c02e043004802400c00a00b805c0a402e004806805200400b80840a4055012806807e035010808404204d01900c8040020020810401600b00d816c02600b00d806c0b601f018000c03604700c0060044006011005c02e01800c002404400f007803c07405200c0070034022007803c04202102902040aa055011012801e02101080f809a04d026818c064063020808008206302d810401601b00d814c0a6041031806c1da05302980c017c0470238508030018011008804404700b81940de018029808804400f00780e807405203781c4092022025003c04202101f01bc0de1f402a81900c804a059808407c1c8 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_2 : testMixed (fun j=>(pick j).cap) 2059 4 2 0x6d80f407a03d01e80f407a08801e81ec01a00d006803401a02807e803405007b069803401a00d00680a002800d00a01501fa01400a01780a802c01600b001a00d0b5034c01400a00500b802800a005002805c02e00a002801406b03800b00580d301601f80b200d00001f80120090048028014009004802401400a07c80b80120090a5002808c06b03801c0046013008004002601300801700b200600300180b8009004801800c00a07c80b8012009003002805a02d02900b801201a01f811805a06b038008004002000d806c026013008006c060013018006c03601800c001800c01b0178060012009003002801e00f00c006001201a007803c01e03e029006003801a01f803c01e03e01f08f00e00f6010008037a05b010006c03605b009813803601b02d80c006004700d811c0300180180018070047032806003000916b803c01e00f032814803001c00d00fc01e00f01f00f80a408103881900c806400782cc07c03e (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_3 : testMixed (fun j=>(pick j).cap) 2059 4 3 0xdb06d81ec0f627402201101fa04403d82880c005400a005002801400a00500a802c01600b006802c02a005002801402a03f4028014015815005802c016016405807e02c80d002a01502c805001801502a016402c014023011808c1160080040090010008001800c006003004400c00600301500b2011003001805a02d040820407e00601f80b405a020010008004001000800c004001003f00c000c00600300e00b2011003001803201900e007003800601c006405a08100e007007e03f02300b41660f6010008004002006806cc04001008200c006003008206180b20300030018070065078044406000601c00640ca0f000e007007e03f03400b40ca081040807020c03f03402cc0ca227 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_4 : testMixed (fun j=>(pick j).cap) 2059 4 4 0xc5811008804405101100880fd022017814403401a00d006814007e80d00bc05e03f02880fc03400a805418600c006005418606a00600543180100080040090010008004402201000a804402200c00a80b4186011035041805a02d07b0040020048008004006c03600800e002201101c005403201c008807000201900c807003801c01980e003202d07b03401a0104008004022204800801f822203601c00e00700f0008858007001900c807003801c01980e003202d078007003810603401a005a174 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_5 : testMixed (fun j=>(pick j).cap) 2059 4 5 0xc581f00bc05e01a00d006803401a017814403401a003001800c035003001805e024012009001100881b402200c00601b402201100601780da061024012006c01e00f004402201900c804402200c00c80640c401101980cc03201906801840c2048024034006c03600f05800220110b0006403206200880cc06601900c89040c40f10198408032174 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_6 : testMixed (fun j=>(pick j).cap) 2059 4 6 0x3e01f031607c02b803001800c006003035c057036803001800c05e803001806d030807803c03100f007806600c00600cc0c403300600cc0da061030818410c01e00f02f406201e036818806600c01981b40c406201980cc204174 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_7 : testMixed (fun j=>(pick j).cap) 2059 4 7 0x1f00f80e803e02f40a205105e80dc0a201e00f007806201e00f021c06201e0c6052c03c01e018807803c0bd01880780e418804386200e418c (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_8 : testMixed (fun j=>(pick j).cap) 2059 4 8 0x7401440a205101880c4062031018814429603101880c406205104380c40a21dd (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_9 : testMixed (fun j=>(pick j).cap) 2059 4 9 0x1d00e8043821c3b40ad056821c10e0ad (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_10 : testMixed (fun j=>(pick j).cap) 2059 4 10 0xed02b415a0ad (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_11 : testMixed (fun j=>(pick j).cap) 2059 4 11 0x2e2 (parts 4 0)=true := by decide +kernel

theorem first4 (tail : List ℕ) (mem : tail∈parts 5 11) :
    ∃p∈plans,List.Forall₂ (·≤·) (4::tail) p.cap := by
  change tail∈(List.range 12).flatMap (fun b=>(parts 4 (11-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness4_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_10 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness4_11 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_0 : testMixed (fun j=>(pick j).cap) 2059 5 0 0x6523290a1850c4160ba05d02e817422b0c7863cbaa0ba05d08ac1740ba115848031e18f0330d8805002805d02e80503910dc02e84fe27f09002bc15e0af05782bc9c604002000a00840400200100084391142010008027f1b88480cba0af05782bc04c02601502bc04c026020010008002609695bc080040111888c72228414201001000802a98d006ee1161bb82bc15e1a729782bc04c02602e81740ba0260f002dc08004002e87807220b705b81000ba1e002c016036a0b70a2017410004602c13e006403201901b806408c009804c11805c14d804c7d202602e010c08605d02e8270edc04302181000520290c3861c64604300d006805200402c04bc36a28a01280685145530c3861c51c14101900c828203214b05047d208c04614bc02603b04601700d829b01d800c690281021810c0ba05d0f001d05021b702186000ba0290c380e80741b703881c403404a025012807403a0da8d980e228a0b9012809418701d0a386fe14113685040643770a089b441220919387b43da08c1048c9cefa03b2e1082441228f14d82f817c0be1048a0451e0430d8817417c10d1860a0436e6550c0195417c2700c380e80744ad09f01c4092224025012830e03a27c0d986cc5e81450a28a4004a16d8b6c5b628e (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_1 : testMixed (fun j=>(pick j).cap) 2059 5 1 0xa1882c2861431058d886520880a184800cc02801406e00500280dc0ccc0501202718d880cc06001400a0370008014138c3702841998dc42401a7013009805402601300a8520026013013009822301304b450804c0a5052844612008b045834e2cb01300980547a8000009879e3cf1e7805425a0c30260f3c44605802c06d45083cf0a5011808c05801900c8046013009817002601301300980860131f480980b804300100a40520291b2810c03401a00d00100080580da809403401a01480100b012f01900c806406e0190a580260131f481700d8013001800c0b80430219d2800609c017810c08618001480a407403a038810c03401a014801007403a0da81c404a01a025012809403a01d0dfc06403216680c852c1ed0f687b4dca52f0098138aa805c03602f817c00305f08a408604305f02f817c10d1860a3c08618005f00a421a03a01d04f80e204900d012809404a01d00e836a13e03881242e404a0250b6c07428e (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_2 : testMixed (fun j=>(pick j).cap) 2059 5 2 0x20b105822066602801400a0110028014082c05002803000a005074814800a0bee0a420506bc0c00280140130098028111813009814a015888c22c1161d20b2c0000001978a400000150260130446015111830c02c06a023011808c023009804c02601302e004c02600002e07d802637200a817003401a00d006813812f266006803401a023011825e29608b008c02601302e004c0267a402e07d80265ba04e00bc3001800c00dc813802f038806803401a1119e1025e071038806803417202309b825e37f05582ac3da0ab0f6804c02604e02e0a3c02604e186017051e1f60f6843413802f0c006000ac3e7086843461807103880680340680340c3025e13e03881c403417203403184dc38e (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_3 : testMixed (fun j=>(pick j).cap) 2059 5 3 0x2fb8110088044030011008806002207d41480600d781800881401979af805602b052045835e06000a805418642500a805402c016023005408c11602281143ec04504e00903ec01500a830c3ec37200a8270186016035011808c04608b04587481b30228d2806c03604e02703ec0361b900541380970fb198400209c097825c2e41720b9011808c12f1668458bb604e027013836604e02708a43ec036027027013836c02b01586e409c114825cc8205603401a00d012f15d0ae82e4172034011871c12f (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_4 : testMixed (fun j=>(pick j).cap) 2059 5 4 0x2201100880440d7811008832f022050035e01500a830c02a01503501a802a015022811408a02400a805404842500a805418606a0350054bb03a4022811406c036013809006c01500a830c06c0010008afc18649f03500042041d21668b347482cd0228d2806c03620a0afc6d8036324005457e0c307881a00020680340ae85740f103401a00d01d2 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_5 : testMixed (fun j=>(pick j).cap) 2059 5 5 0x274050030214002b815c19e06a03501a835c0570d7109435c0cf03501a80d42911a500d804e03601b009c06c0363980afc7e8036035040820427339a052c06c03601380d806c1970cb83c406c0f10390afc5740f103504082041d2 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_6 : testMixed (fun j=>(pick j).cap) 2059 5 6 0x5000ae0570a0015c0ae1401fa00dc2801ae02b86b82241ae0a006e4204102081052c10c14b04306b86942bd15e81c80e43f40dc84080e4102 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_7 : testMixed (fun j=>(pick j).cap) 2059 5 7 0x20013ac06e03720884489d611201b90002962bd0a584480e407215e8af40e4072 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_8 : testMixed (fun j=>(pick j).cap) 2059 5 8 0x46011208908c02961120a58448b8a400 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_9 : testMixed (fun j=>(pick j).cap) 2059 5 9 0x1181044822230 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_10 : testMixed (fun j=>(pick j).cap) 2059 5 10 0x230 (parts 4 0)=true := by decide +kernel

theorem first5 (tail : List ℕ) (mem : tail∈parts 5 10) :
    ∃p∈plans,List.Forall₂ (·≤·) (5::tail) p.cap := by
  change tail∈(List.range 11).flatMap (fun b=>(parts 4 (10-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness5_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_9 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness5_10 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_0 : testMixed (fun j=>(pick j).cap) 2059 6 0 0xa188ac2861430c7863c4560880a188ac0cc18f03306e045622b0dc09fc45627f0c7863c0cc0600210108370008021010837027f13f81086e21a70c7869c0547ae0d380a8520042021013009875d02104b482c04c040020010034011408a034e2cb397069c0541e0000078016e0b70f0010825a0b702605103c005802c02dc16e14404002000b00581b401b804606e046023053629b046023053611b0f002303c00b700100a40520291b282dc16e1440148010008058191809404a37901480100b026e1b40da052c06e046023007603b01d82300d803b001800c50206c14d80ec00607401782dc16e37901480a40e82810db82dc28822401480100b00f80db8c8c04a2241120fa87d40f807c09b44da26d13682ac52c327136823011832701d80ec1185540360a6c0760031a408a464e1b10d88f9c21a07414086dc16e1b11bc80a421a27014084f827c04902488904e027007c03e0b9813e1f101244483ea063147c1f0745 (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_1 : testMixed (fun j=>(pick j).cap) 2059 6 1 0x14325e82202860660dc01981101430fa81980c00660040020b781b80040dc46e20a4015019805429009680a80105bc096813009814a01584b434e2cb0d380a80000000150a4000012d026013101405802c105802c14a0a501600b0023037008c0dc0450d380a82360002e4000800402901480a46460020148010008004012809404a02900200100b0296037008c0dc7eb07501b000600300181b023600300180bc0d8002014800c05202f04b889044802900200100b0323012809444802900201604dc6c205582ac0dc0ab14b06cc09c04e2aa01b0fb600300188a40d85071f3800c21a02f283941c0ac0290148434b9a13e02481240920290020160d5013e09f009409222406303184dc51f (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_2 : testMixed (fun j=>(pick j).cap) 2059 6 2 0x440ca01101f5030018052006014807d41480600d781300985bc026013005602b0520000000060000000009804c0001a7402c0160a500ace70023022808c23600000000902360001b281300986693348d949980160a505280d226e01186cc0461b302283a823611b00000bcbea11b2dd16e805e09702600140023d2017825c5cc2e60a51ff44dc1d205582ac04604e027013836604e02708a4bea11b027043405e36c02b015821a10d017825c27c0561f3843421a31009f04f85cc2e6063031818c26e (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_3 : testMixed (fun j=>(pick j).cap) 2059 6 3 0xfa81800c01f5030018035e06001580ac1480570d7818079c0cf00b005805602b022811408a0240038f380486231e71a7402c01614880ac0d21b30228114366045013809100e3ce116825cc460010008f4812e01624f80040d21d22ed813809c04e022813836604e02708a40ac056027065c45209702b01580023d2114825ce8e056267133899c1d2 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_4 : testMixed (fun j=>(pick j).cap) 2059 6 4 0x27406bc3021af02b815c19e4e81e7033c08a024022809008a0cf0120a44522291022811404e024022809c048001000800493e1b900080043a4273022811410c0450138090c901970cb83c41e20010008c406d80f107880047a41d2 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_5 : testMixed (fun j=>(pick j).cap) 2059 6 5 0x6040ae057067815c0ae0cf14880dc19e02702b809c22473001386e43722910e909cc10c027043065c04e0f107881c80e40f107883c40e41d2 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_6 : testMixed (fun j=>(pick j).cap) 2059 6 6 0x2b815c06e03702b815c9d611201b9e7010c05718d02180e40720dc86e40e4072 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_7 : testMixed (fun j=>(pick j).cap) 2059 6 7 0x6e11201b80dc634072039044806e072 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_8 : testMixed (fun j=>(pick j).cap) 2059 6 8 0x89044822431a (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_9 : testMixed (fun j=>(pick j).cap) 2059 6 9 0x5c5 (parts 4 0)=true := by decide +kernel

theorem first6 (tail : List ℕ) (mem : tail∈parts 5 9) :
    ∃p∈plans,List.Forall₂ (·≤·) (6::tail) p.cap := by
  change tail∈(List.range 10).flatMap (fun b=>(parts 4 (9-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness6_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_8 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness6_9 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_0 : testMixed (fun j=>(pick j).cap) 2059 7 0 0x4bd25e8220eb606627101981104e20fa8198084042004002008441600401080840a4015019805404202100a80100420211058100080015820045022839700a800000001513880000420a20510288042096851002c0800400200680023037008c0dc3481a400a82360001a4000800437902104b42880020a20010008004012809404a0800020010680368037008c07603b01d80ec00600300181b007600300180bc0d800201d800c0e802f04b851028837900200101f01b701280945cc08000203e01f036805582ac0dc0ab21c00ec07603b2e101b00760030018d200d81b101d800c0e802f0db86c40ac27013801d04e01b7024812409227000203e01f01b71f100940923ea06303181f00f8 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_1 : testMixed (fun j=>(pick j).cap) 2059 7 1 0x440198110066033002001000800407d405402a033002001012d015002005602b052000000002a0000000054008000003802c01637200ac25a023037008c05400000000080040000968008004004002001004a002012801000800401181b8046003001800c054003000000c004002001800c05e06c0010014002004002009404a025173001000842a05581b804606e05583a80d8003001800c0d811b001800c05e06c00101580065cd017812409204902480100083102e6009404a049063001018c51f (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_2 : testMixed (fun j=>(pick j).cap) 2059 7 2 0x440ca01101f50521028ec208801580ac0000000000b2c00000000b005800002b0118000000024000000004811b0000d9402c01637200ac0d2023165808c2360000000090236000017825c00a00100080bc12e01600280040d202f01182ac0462cb05583a823601200000bc0ac05602b065c05e09702b001400278e017825c5cc056063031818c0c6 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_3 : testMixed (fun j=>(pick j).cap) 2059 7 3 0xfa829005602b052102819e01600b00ac148007003809000e0cf00b005805602b052102804e024003809c048001000800402c01600080040d227320a105010c41401380900ac0560cb81580ac0010008c4012e01602b00040d2310 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_4 : testMixed (fun j=>(pick j).cap) 2059 7 4 0x60419e18106780900480cf01200dc19e027012009c002001000809000200100089cc10c027012065c04e02400080040022010dc8004002310 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_5 : testMixed (fun j=>(pick j).cap) 2059 7 5 0x67833c06e037013978404e1b901b809c04e086013821832e0270dc86e432e197 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_6 : testMixed (fun j=>(pick j).cap) 2059 7 6 0x6e5e101b80dc10c08618d021806e326 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_7 : testMixed (fun j=>(pick j).cap) 2059 7 7 0x1b8c6806e037 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_8 : testMixed (fun j=>(pick j).cap) 2059 7 8 0x31a (parts 4 0)=true := by decide +kernel

theorem first7 (tail : List ℕ) (mem : tail∈parts 5 8) :
    ∃p∈plans,List.Forall₂ (·≤·) (7::tail) p.cap := by
  change tail∈(List.range 9).flatMap (fun b=>(parts 4 (8-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness7_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_7 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness7_8 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_0 : testMixed (fun j=>(pick j).cap) 2059 8 0 0x4401981100660210020010008004010805402a0210020010042015002005602b052000000002a0000000054008000003802c01604000ac100023037008c05400000000080040000210008004004002001004a002012801000800401180ec046003001800c054003000000c004002001800c05e06c0010014002004002009404a02504000100080f805581b804603b01d80ec076003001800c0d803b001800c05e06c00100ec006074017812409204902480100080f80db809404a049040001018c0f8 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_1 : testMixed (fun j=>(pick j).cap) 2059 8 1 0x330020010008015002001000800400ac000000000002000000000b002000000e0118000000002000000000400200000100040020020010008023001800c00600000000080040000018008004001000801004a002002800400800401181b8046003001800c054003000000c004002001800c05e0490010014002004002009404a02502480100080c6 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_2 : testMixed (fun j=>(pick j).cap) 2059 8 2 0x44029005602b00000000000160000000000000000009000000000b005800002b0118000000024000000000a001000000402c005000800405e023055808c0240000000090024000017825c00a00100080bc12e01600280040d202f (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_3 : testMixed (fun j=>(pick j).cap) 2059 8 3 0xac14801600b001c00e00700b001c056027003801c0020010008058002001000829010c027012001c04e024000800400201600b0004002069 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_4 : testMixed (fun j=>(pick j).cap) 2059 8 4 0xc080900480370120004002001000800404e02401380040020010120004002001 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_5 : testMixed (fun j=>(pick j).cap) 2059 8 5 0x6e02701b809c04e086013821806e027 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_6 : testMixed (fun j=>(pick j).cap) 2059 8 6 0x1b821806e037 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_7 : testMixed (fun j=>(pick j).cap) 2059 8 7 0x37 (parts 4 0)=true := by decide +kernel

theorem first8 (tail : List ℕ) (mem : tail∈parts 5 7) :
    ∃p∈plans,List.Forall₂ (·≤·) (8::tail) p.cap := by
  change tail∈(List.range 8).flatMap (fun b=>(parts 4 (7-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness8_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_6 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness8_7 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_0 : testMixed (fun j=>(pick j).cap) 2059 9 0 0x19400200100080bc00200100080040d004501780bc002001000e08c0020b1200e11408a062200200113b00040020258038004002025812c0d20ea03f83a80fe07403a000800407403a000800400502581d0576002002812c0d207411408a01d407f3b483a836201203a01d00040020d881d00e81b1001001409607403a0f883621b139c87400e8340 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_1 : testMixed (fun j=>(pick j).cap) 2059 9 1 0x4002001000830380200100080040038622002001000800400e00100080d200e03f81fc1d400200103a8004002002803800400200281a40d20ea03f83a8024012075000800480911680080040054041aa099800200287400d242a (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_2 : testMixed (fun j=>(pick j).cap) 2059 9 2 0x6046501182c4801c00e00708c001c0d20ea003801c00a005002801400a00503483a8024012009001c1d4005002801445a20100280140d2069 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_3 : testMixed (fun j=>(pick j).cap) 2059 9 3 0xc0801c00e007003801c00e60700381a44e6007003880400e22d10093d80d2069 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_4 : testMixed (fun j=>(pick j).cap) 2059 9 4 0x3020730c081cc4e62010398804f8a326 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_5 : testMixed (fun j=>(pick j).cap) 2059 9 5 0xc089cc302326 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_6 : testMixed (fun j=>(pick j).cap) 2059 9 6 0x326 (parts 4 0)=true := by decide +kernel

theorem first9 (tail : List ℕ) (mem : tail∈parts 5 6) :
    ∃p∈plans,List.Forall₂ (·≤·) (9::tail) p.cap := by
  change tail∈(List.range 7).flatMap (fun b=>(parts 4 (6-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness9_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_5 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_6 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_0 : testMixed (fun j=>(pick j).cap) 2059 10 0 0x19405e02f01780bc05e001c1180bc0038622007003812c00e00e08c012c09600e03f81fc62207f00388b400a0050028038576005002812c85443803f90e002401221c13b00244ec116880400a00502597c45763e2002812c3a042a (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_1 : testMixed (fun j=>(pick j).cap) 2059 10 1 0xca001c118007001c00e00708c001c01c07f003801c00a005002801400a00500701fc024012009001c45a005002801401c20100280143a01d0 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_2 : testMixed (fun j=>(pick j).cap) 2059 10 2 0x8c001c00e007003801400a0050028014024007003801400a005002801400a22d (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_3 : testMixed (fun j=>(pick j).cap) 2059 10 3 0xe007003801c00e007003880400e22d (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_4 : testMixed (fun j=>(pick j).cap) 2059 10 4 0x3981cc402073 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_5 : testMixed (fun j=>(pick j).cap) 2059 10 5 0x326 (parts 4 0)=true := by decide +kernel

theorem first10 (tail : List ℕ) (mem : tail∈parts 5 5) :
    ∃p∈plans,List.Forall₂ (·≤·) (10::tail) p.cap := by
  change tail∈(List.range 6).flatMap (fun b=>(parts 4 (5-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness10_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_4 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_5 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_0 : testMixed (fun j=>(pick j).cap) 2059 11 0 0x5e001c11800705e009600e025812c01c07f03f85e009604b007046009604b00701fc0240120090048be22bb009012c01c2bb27b012c0961d0 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_1 : testMixed (fun j=>(pick j).cap) 2059 11 1 0x7003823000e03f81fc01c07f2c48038024012009004802400e08c00483a000e (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_2 : testMixed (fun j=>(pick j).cap) 2059 11 2 0x23007308c01cc0240120090048024326 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_3 : testMixed (fun j=>(pick j).cap) 2059 11 3 0x3981cc9ec073 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_4 : testMixed (fun j=>(pick j).cap) 2059 11 4 0x73 (parts 4 0)=true := by decide +kernel

theorem first11 (tail : List ℕ) (mem : tail∈parts 5 4) :
    ∃p∈plans,List.Forall₂ (·≤·) (11::tail) p.cap := by
  change tail∈(List.range 5).flatMap (fun b=>(parts 4 (4-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness11_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_4 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_0 : testMixed (fun j=>(pick j).cap) 2059 12 0 0x7003809600e03f812c01c04b0258038024012009004802400e08c004809600e (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_1 : testMixed (fun j=>(pick j).cap) 2059 12 1 0x1c00e03f8038024012007004802400e (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_2 : testMixed (fun j=>(pick j).cap) 2059 12 2 0x398048024012 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_3 : testMixed (fun j=>(pick j).cap) 2059 12 3 0x73 (parts 4 0)=true := by decide +kernel

theorem first12 (tail : List ℕ) (mem : tail∈parts 5 3) :
    ∃p∈plans,List.Forall₂ (·≤·) (12::tail) p.cap := by
  change tail∈(List.range 4).flatMap (fun b=>(parts 4 (3-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness12_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness12_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness12_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness12_3 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_0 : testMixed (fun j=>(pick j).cap) 2059 13 0 0x62207315d81cc6222bb03987403a01d0 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_1 : testMixed (fun j=>(pick j).cap) 2059 13 1 0x3981cc3a0073 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_2 : testMixed (fun j=>(pick j).cap) 2059 13 2 0x73 (parts 4 0)=true := by decide +kernel

theorem first13 (tail : List ℕ) (mem : tail∈parts 5 2) :
    ∃p∈plans,List.Forall₂ (·≤·) (13::tail) p.cap := by
  change tail∈(List.range 3).flatMap (fun b=>(parts 4 (2-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness13_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness13_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness13_2 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_0 : testMixed (fun j=>(pick j).cap) 2059 14 0 0x1b08d846c275c (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_1 : testMixed (fun j=>(pick j).cap) 2059 14 1 0x361 (parts 4 0)=true := by decide +kernel

theorem first14 (tail : List ℕ) (mem : tail∈parts 5 1) :
    ∃p∈plans,List.Forall₂ (·≤·) (14::tail) p.cap := by
  change tail∈(List.range 2).flatMap (fun b=>(parts 4 (1-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness14_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness14_1 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness15_0 : testMixed (fun j=>(pick j).cap) 2059 15 0 0x361 (parts 4 0)=true := by decide +kernel

theorem first15 (tail : List ℕ) (mem : tail∈parts 5 0) :
    ∃p∈plans,List.Forall₂ (·≤·) (15::tail) p.cap := by
  change tail∈(List.range 1).flatMap (fun b=>(parts 4 (0-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness15_0 r hr

end ToroidalSide50PairMixed.One.Raw

namespace ToroidalSide50PairMixed.One.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

theorem everyCovered (v : List ℕ) (mem : v∈parts 6 15) :
    ∃p∈plans,List.Forall₂ (·≤·) v p.cap := by
  change v∈(List.range 16).flatMap (fun a=>(parts 5 (15-a)).map (a::·)) at mem
  obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp ha
  interval_cases a
  · exact first0 r hr
  · exact first1 r hr
  · exact first2 r hr
  · exact first3 r hr
  · exact first4 r hr
  · exact first5 r hr
  · exact first6 r hr
  · exact first7 r hr
  · exact first8 r hr
  · exact first9 r hr
  · exact first10 r hr
  · exact first11 r hr
  · exact first12 r hr
  · exact first13 r hr
  · exact first14 r hr
  · exact first15 r hr

/-- One arbitrary three-mark row and up to fifteen arbitrary two-mark rows. -/
theorem one_fifteen (R : K→Finset K) (x : K) (ys : List K) (nd : (x::ys).Nodup)
    (hx : (R x).card=3) (size : ys.length ≤ 15) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::ys).toFinset :=
  one_of_cover plans valid ready everyCovered R x ys nd hx size pairs

end ToroidalSide50PairMixed.One.Raw
theorem solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := ToroidalSide50PairMixed.One.Raw.one_fifteen
end Side50NativeLeaf2
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := Side50NativeLeaf2.solution
