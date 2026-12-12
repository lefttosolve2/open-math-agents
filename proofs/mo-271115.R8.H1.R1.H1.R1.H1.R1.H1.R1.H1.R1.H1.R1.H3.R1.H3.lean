import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Checked row placements for boards of side fifty.
Credit: @Katsurado
-/

namespace Side50NativeLeaf3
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

namespace ToroidalSide50MixInit
open ToroidalSide50PairMixed ToroidalSide50PairLayers ToroidalSide50Pairs
def digits : ℕ→ℕ→Shape
  | 0,_ => []
  | k+1,w => w%16::digits k (w/16)
def refs : List ℕ := [0x3000000000,0x2100000000,0x1200000000,0x2010000000,0x1110000000,0x1020000000,0x2001000000,0x1101000000,0x1011000000,0x1002000000,0x2000100000,0x1100100000,0x1010100000,0x1001100000,0x1000200000,0x2000010000,0x1100010000,0x1010010000,0x1001010000,0x1000110000,0x1010001000,0x1001001000]
def shape (i : Fin 22) : Shape := digits 10 (refs.getD i.val 0)
def turn (i : Fin 22) (r : ℕ) : ℕ :=
  let w:=refs.getD i.val 0
  ((w >>> (4*r))+(w <<< (4*(10-r))))%0x10000000000
private theorem covered : tripleTypes.all (fun a=> decide (a∈List.ofFn shape))=true := by decide +kernel
theorem index (a : Shape) (ha:a∈tripleTypes) : ∃i,a=shape i := by
  obtain ⟨i,h⟩:=List.mem_ofFn.mp (of_decide_eq_true (List.all_eq_true.mp covered a ha))
  exact ⟨i,h.symm⟩
set_option maxRecDepth 20000 in
private theorem rot_ok : ∀(i : Fin 22) (r : Fin 10),
    let z:=digits 10 (turn i r.val)
    canon z=shape i ∧ permitted 10 Zero z 1=true ∧ advance Zero z 1=z := by decide +kernel
def fits : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,k => decide (k<5)
  | n+1,e,z,w,k => decide (z%16+w%16 ≤ e%16) &&
      fits n (e/16) (z/16) (w/16) (k+(z%16)*(w%16))
theorem sound (n e z w k : ℕ) (ok : fits n e z w k=true) :
    k+dot (digits n z) (digits n w)<5 ∧
    List.Forall₂ (·≤·) (advance (digits n z) (digits n w) 1) (digits n e) := by
  induction n generalizing e z w k with
  | zero =>
    exact ⟨by simpa [dot,digits] using (of_decide_eq_true ok : k<5),.nil⟩
  | succ n ih =>
    obtain ⟨room,more⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨cost,rest⟩:=ih _ _ _ _ more
    have head := of_decide_eq_true room
    constructor
    · change k+((z%16*(w%16))+dot (digits n (z/16)) (digits n (w/16)))<5
      omega
    · exact .cons (by simpa using head) rest
theorem turn_start (i : Fin 22) (r : Fin 10) (e : ℕ)
    (ok : fits 10 e (turn i r.val) 0 0=true) :
    start (digits 10 e) (digits 10 (turn i r.val)) (shape i)=true := by
  let z:=digits 10 (turn i r.val)
  obtain ⟨canonEq,ready,old⟩:=rot_ok i r
  have fitsZ := (sound 10 e (turn i r.val) 0 0 ok).2
  have zeroed (d a : ℕ) : advance (digits d a) (digits d 0) 1=digits d a := by
    induction d generalizing a with
    | zero => rfl
    | succ d ih =>
      change (a%16+1*0)::advance (digits d (a/16)) (digits d 0) 1=(a%16)::digits d (a/16)
      rw [ih]
      simp
  rw [zeroed] at fitsZ
  simp only [start,canonEq,decide_true,ready,old,Bool.true_and]
  exact decide_eq_true fitsZ
theorem turn_pair (i j : Fin 22) (r t : Fin 10) (e : ℕ)
    (ok : fits 10 e (turn i r.val) (turn j t.val) 0=true) :
    let z:=digits 10 (turn i r.val)
    let w:=digits 10 (turn j t.val)
    canon z=shape i ∧ canon w=shape j ∧ run 10 Zero [(z,1),(w,1)]=true ∧
      List.Forall₂ (·≤·) (afterMoves Zero [(z,1),(w,1)]) (digits 10 e) := by
  obtain ⟨a,p,first⟩:=rot_ok i r
  obtain ⟨b,q,_⟩:=rot_ok j t
  obtain ⟨cost,cap⟩:=sound 10 e (turn i r.val) (turn j t.val) 0 ok
  have symm (z w : List ℕ) : dot z w=dot w z := by
    induction z generalizing w with
    | nil => cases w <;> rfl
    | cons x xs ih => cases w with
      | nil => rfl
      | cons y ys => simp [dot,List.zipWith,Nat.mul_comm,show (List.zipWith (·*·) xs ys).sum=(List.zipWith (·*·) ys xs).sum from ih ys]
  let z:=digits 10 (turn i r.val)
  let w:=digits 10 (turn j t.val)
  have wlen : w.length=10 := (of_decide_eq_true q).1
  have c : dot w z<5 := by simpa [z,w,symm (digits 10 (turn j t.val)) (digits 10 (turn i r.val))] using cost
  have second : permitted 10 z w 1=true := decide_eq_true ⟨wlen,by decide,rfl,by simpa using c,Or.inl rfl⟩
  refine ⟨a,b,?_,?_⟩
  · simp only [run,p,first,Bool.true_and,Bool.and_true]
    exact second
  · simpa only [afterMoves,first] using cap
end ToroidalSide50MixInit

namespace ToroidalSide50PairMixed.Two
open ToroidalSide50PairLayers ToroidalSide50Pairs

def types : List Shape := [[0,0,0,0,0,0,0,0,0,3],[0,0,0,0,0,0,0,0,1,2],[0,0,0,0,0,0,0,0,2,1],[0,0,0,0,0,0,0,1,0,2],[0,0,0,0,0,0,0,1,1,1],[0,0,0,0,0,0,0,2,0,1],[0,0,0,0,0,0,1,0,0,2],[0,0,0,0,0,0,1,0,1,1],[0,0,0,0,0,0,1,1,0,1],[0,0,0,0,0,0,2,0,0,1],[0,0,0,0,0,1,0,0,0,2],[0,0,0,0,0,1,0,0,1,1],[0,0,0,0,0,1,0,1,0,1],[0,0,0,0,0,1,1,0,0,1],[0,0,0,0,0,2,0,0,0,1],[0,0,0,0,1,0,0,0,0,2],[0,0,0,0,1,0,0,0,1,1],[0,0,0,0,1,0,0,1,0,1],[0,0,0,0,1,0,1,0,0,1],[0,0,0,0,1,1,0,0,0,1],[0,0,0,1,0,0,0,1,0,1],[0,0,0,1,0,0,1,0,0,1]]
theorem types_cover : tripleTypes.all (fun a=> decide (a∈types))=true := by decide +kernel

def early (bound a b z w : Shape) : Bool :=
  decide (canon z=a ∧ canon w=b) && run 10 Zero [(z,1),(w,1)] &&
  decide (List.Forall₂ (·≤·) (afterMoves Zero [(z,1),(w,1)]) bound)

def tryEarly (e : Shape) (hints : ℕ) (i j : ℕ) : Bool :=
  let a := types[i]?.getD []
  let b := types[j]?.getD []
  let key := (hints >>> (8*(i*22+j)))%256
  early e a b (a.rotateLeft (key%16)) (b.rotateLeft (key/16))

def earlyOK (e : Shape) (hints : ℕ) : Bool :=
  (List.range types.length).all fun i=>(List.range types.length).all fun j=> tryEarly e hints i j

theorem early_sound (e : Shape) (hints : ℕ) (h : earlyOK e hints=true)
    (a b : Shape) (ha : a∈tripleTypes) (hb : b∈tripleTypes) :
    ∃z w,early e a b z w=true := by
  have ma:=of_decide_eq_true (List.all_eq_true.mp types_cover _ ha)
  have mb:=of_decide_eq_true (List.all_eq_true.mp types_cover _ hb)
  obtain ⟨i,hi,ei⟩:=List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,ej⟩:=List.mem_iff_getElem.mp mb
  have test:=List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [tryEarly,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,ei,ej] at test
  exact ⟨_,_,test⟩


def Ready (e : Shape) : Prop := ∀a∈tripleTypes,∀b∈tripleTypes,∃z w,early e a b z w=true
def env0 : Shape := [2,1,3,0,1,1,1,3,1,0]
def env1 : Shape := [3,0,2,3,2,0,1,1,1,0]
def env2 : Shape := [1,3,2,1,0,3,0,2,1,0]
def env3 : Shape := [3,0,3,2,1,0,1,2,1,0]
def env4 : Shape := [1,1,3,1,1,2,1,3,0,0]
def env5 : Shape := [1,3,1,1,1,3,2,0,1,0]
def env6 : Shape := [1,1,3,2,3,1,0,1,1,0]
def env7 : Shape := [1,3,1,3,2,0,1,1,1,0]
def env8 : Shape := [1,1,1,2,3,3,0,1,1,0]

def seeds : List Shape := [env0,env1,env2,env3,env4,env5,env6,env7,env8]
def env (j : ℕ) : Shape := seeds.getD j env0

end ToroidalSide50PairMixed.Two

namespace ToroidalSide50PairMixed.Two
open ToroidalSide50PairLayers ToroidalSide50Pairs ToroidalSide50MixInit
private def bounds : List ℕ := [0x131110312,0x111023203,0x120301231,0x121012303,0x31211311,0x102311131,0x110132311,0x111023131,0x110332111]
private theorem decoded : ∀a : Fin 9, digits 10 (bounds.getD a.val 0)=env a.val := by decide +kernel
private def hints : List (List ℕ) := [
 [0x12123242323292321212327242124227523272827272,0x12224222224272521252127242221292527272827272,0x21213121212171314131319141212191512171817171,0x22123222322272325212127297522292521272827272,0x21214121214121514151417241214121517121817171,0x15153545252525854575359595151595751525152525,0x12123242222272324272327242121292721272827272,0x21313121312121315131819191512121517171812171,0x21123221717121515151817291518221517171817121,0x24143424342424545414149494542424741494142424,0x27273727272727574737379797272727772727872727,0x23213141212121314153319141538391712121812171,0x13214141217121814173817341931391717121817121,0x94713124712121319114819191942491717171812121,0x13234323234323531353137593231323737323132523,0x12123222222272321212127242121292521272827229,0x12224222224222521252127242221222527222127223,0x22123222322222325212127292522222521272122223,0x12123242222222324272327242121292721222122224,0x13537323234323531353137343231323531423132423,0x21214121214121514151417241214121517121817121,0x21313121312121315131819191512121517171812121],
 [0x96167626762676169616165626962696361656595996,0x35152565151565253575257535956565751575656595,0x35151525151575352515157565352595551575655695,0x35152565151565253575259535956565751595576565,0x35151525151565512551515161356161515151515161,0x63352363731363232573157363936363731573636363,0x36161626161676162616165626362696361656665669,0x36521262166262522652527262366262525272526262,0x63531323731363232353137363936363535373536393,0x32121362126262323272137232936262725372626262,0x35152565151565253575257535956565751575656565,0x31311262156262313131519131316161515171516161,0x61532121711371212151519561936161515171516161,0x32121262126262323212527232326262525272526292,0x31712162712171213112219131326161715271616161,0x36362626762676362636265626362696365656665696,0x31311262766262313131515131316161315151515191,0x61172121716771212151515121376161515151515191,0x32121262126262523212529232326262725292526262,0x31312121712171212131219131312161515171516191,0x61532121711363212151515121936161715151515161,0x63531323731363132353135323936363535353535369],
 [0x64642464641424848474742494646484646474147484,0x67274717471747478727872717671787276827178747,0x86264141411741414141864141416141616141617141,0x12244212426242424242724212426242626242627282,0x16264646267626464676764616961646267626168646,0x12222212221272424222727242421282626272627282,0x14242414241424444424742494441484646424148484,0x61212141217141414121814141416141216141617181,0x14244444247424444474744414941444247424148484,0x61212141217121414121812141416184616121617181,0x12244242921442424272724212448242647272727242,0x67272747277727474727872797476747276727778747,0x12224242227242424272724212921242227272727282,0x14242414241424444424742414441444246424148448,0x14242414241424844424742414441444246424147448,0x12244212426242424242724212426242626242728242,0x17214141217141414127814141471741217171717141,0x12222212221242424222724212421242226242728282,0x14214141217121414124814141441441217121717181,0x12224242227242424272724212921242227224728242,0x12222212221242424222724212421242226242627246,0x61212141217121414121812191416141216121718181],
 [0x37371767171767272717172737372727591797172797,0x96521262766262529652527262966262525272526272,0x31317526752525313131519131316161515171516171,0x37171727171727272717172737372727771797172779,0x61152121711571212151512561956161515171516171,0x35152565151525253575252535956565751595152595,0x32127662126262323272167232966262721672626272,0x62162262721262222672167262926262721672626272,0x63392363731323292973292363936393735973136973,0x93537323731623532653137393932623531673132673,0x32121262126227323212527262326227525272622772,0x31712122712171213152219131926161715271616171,0x61152163711321213573252161936161711571616171,0x32122262121272323272227262926292721272626972,0x92127222722272329212127263922292521272136372,0x32121262126262323212527232326262525272526292,0x31312121712171312131219161312191515171616271,0x61172121711721512151512161376121515171616771,0x32122262121262223272227232926262721272626292,0x31712122712121313112212161326191711271612171,0x61752121711321212151512161936121515171516191,0x63531323731323532353132363936323535373136973],
 [0x32323232323242323232324242323242523242324272,0x22222222224242342222424242224242224242624272,0x23632323737323832353532393535323535373637323,0x22222222222272322222222742222224522272627272,0x22222222224222822222422242224222524222627272,0x22322222322222322232222292322222525272622272,0x32222232222242323222224242423242222242327272,0x62222242227222824222822242426242226222627272,0x32222232222222323222222242423243232222622272,0x24242424242424842424242494242424292424392424,0x22223222222242324232324242222242222272324272,0x22224222224222824252424242224222227222634272,0x22223222222222324232322342222222522222632272,0x23223242222222324253324242234342222222322272,0x23232323234323832323432393234323234323384323,0x22222222222242322222224242222242222242324224,0x22222222224222822222422242224222224222624223,0x22222222222222322222222242222222522222622223,0x32222232222222323222222242423242222222322223,0x22223222222222324232324242222222222222322223,0x32322222222222322222222242222222522222622272,0x32722242222222323222222242423242222222322272],
 [0x34141434146434943414543454345434145434748484,0x13531313434343431343434313434343634343734383,0x13131313133383431313334753133383633337738383,0x13144313436343434343734313436343636343738343,0x13133313133343433343334313133343636343338383,0x16164141414141414141414151414141614141714141,0x13534343934343431353434313534343147334734343,0x13133343333343431313334313134343143344334383,0x31313131313141413131314151313141613141314181,0x31313131313131413131313151313131613131713181,0x53931313434343431343434313635383634343744343,0x33331313133343431313434313133383633343334383,0x31713131413141413141314113413141616141318141,0x31713131413131413141313113413131616141313181,0x14141414143434941414343414143434143434343449,0x13531313434343431343434313434343634343734343,0x13131313133343431313334313133343633343334384,0x13313141313141414131314151514141633143314141,0x13313141313131414131313151514141143131313181,0x33713141133131414113313113133341637143313141,0x31314131313141415141414151313143613141314141,0x31314131313131415141414151313131613131313181],
 [0x15252515251565254525757545451565456565656575,0x15251515251575161525157545251556554575657575,0x24541424641464242454147425545464545464546474,0x15251515251565251525157545251565454565556556,0x24541424641474142454145424545454545454645474,0x24547424747474145454145424548454547454457454,0x15551515251565251525157545251565454575556575,0x24541424641464145151515124515151515151515151,0x52521262626262125252525224525252525252525272,0x12521212424262141242427242424262424262526272,0x15251515251565251525157545251557454565556575,0x64544141414164144141415141414151414151415171,0x52521262626274125252525224525252525252625252,0x21612121717171212151515121515151515151515171,0x21212121214171212121415241214161414161516171,0x26264626264676174656465626264656567656467656,0x24544141414164144141415141414151514151415151,0x52521262626262125252525224525252525252525252,0x21612121717171122151515121515151515151615151,0x21212121214171122121415121214151514151415171,0x25521262256262122552525225256262525252525252,0x21612121717171212151515121515151515151515151],
 [0x26163626362686165616165626562656361656768686,0x35152535151565253575258535656565651565756585,0x25151525151585172515158555352585651567758585,0x35658535151565258595258535658565651565768565,0x25351535151565255151515151515151615151515161,0x63632363631363238373738326636363636363736363,0x35152535151565253575258535656565651565756565,0x52521262626262255252528552525262625262526262,0x23531323631363232353138353535363635363536383,0x32123232126262133272725332626262626262726262,0x38152535151565253518258535385885651565756565,0x31313131318181123131515231315161615161516161,0x21612121717163212151518151515161615161516161,0x32121232126262133212525332325262625262526282,0x31612131712181213112218131616161616161716161,0x26362626362686182636265626362656365656765686,0x31313131318181123131515131315151315151515181,0x21612121717163212151515121515151615151515181,0x32321232128262135212525332325262625362528262,0x21312121312181212131218131312161615161516181,0x21611323631363212116515121615151615361515161,0x32121232126262133212528332325262625262526262],
 [0x24541424641464142454145424545454255454545454,0x14241414241464141424145424241454444454445445,0x14241414241444241424144414241444244444544445,0x14241414241445141424145424241454254454445454,0x14241414241444141424144414241444244444444445,0x12521212424262121242425214424252424252425252,0x24241414441464141424145424241454444464445454,0x24244141414141144141414114414141414141414151,0x12521212424242121242424212424242424242424254,0x21212121214142212121415121214151414151415151,0x14541414241464141424145424241464444454445454,0x14544141414141144141414114414141414141414141,0x12521212424242121242424212424242244242424252,0x21212121214141212121414121214141214141414142,0x21212121214141212121414112214141214141514141,0x14241414241464141424144624241454444454445454,0x14244141414141144141414114414141244141414141,0x52921212424242121242424212625252424242424252,0x21212121214141122121414121214141214141414151,0x21212121214141122121414121214141214141414141,0x12521212424242121252525212424242424242424252,0x21214191414141212121414121215151214141414151]]
private def key (a : Fin 9) (i j : Fin 22) :=
  (((hints.getD a.val []).getD i.val 0) >>> (8*j.val))%256
private def fstRot (h : ℕ) : Fin 10 := ⟨(h%16)%10,Nat.mod_lt _ (by decide)⟩
private def sndRot (h : ℕ) : Fin 10 := ⟨(h/16)%10,Nat.mod_lt _ (by decide)⟩
private def test (a : Fin 9) (i j : Fin 22) : Bool :=
  let h:=key a i j
  fits 10 (bounds.getD a.val 0) (turn i (fstRot h).val) (turn j (sndRot h).val) 0
set_option maxRecDepth 12000 in
private theorem cert0 : ∀i j : Fin 22,test 0 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert1 : ∀i j : Fin 22,test 1 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert2 : ∀i j : Fin 22,test 2 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert3 : ∀i j : Fin 22,test 3 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert4 : ∀i j : Fin 22,test 4 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert5 : ∀i j : Fin 22,test 5 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert6 : ∀i j : Fin 22,test 6 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert7 : ∀i j : Fin 22,test 7 i j=true := by decide +kernel
set_option maxRecDepth 12000 in
private theorem cert8 : ∀i j : Fin 22,test 8 i j=true := by decide +kernel
private theorem certified (a : Fin 9) : ∀i j : Fin 22,test a i j=true := by
  fin_cases a
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
private theorem finite_ready (a : Fin 9) : Ready (env a.val) := by
  intro x hx y hy
  obtain ⟨i,rfl⟩:=index _ hx
  obtain ⟨j,rfl⟩:=index _ hy
  let h:=key a i j
  have ck:=turn_pair i j (fstRot h) (sndRot h) _ (certified a i j)
  obtain ⟨kindA,kindB,allowed,fit⟩:=ck
  rw [decoded a] at fit
  refine ⟨digits 10 (turn i (fstRot h).val),digits 10 (turn j (sndRot h).val),?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨kindA,kindB⟩,allowed⟩,decide_eq_true fit⟩
theorem fast_env_good (j : ℕ) : Ready (env j) := by
  by_cases h : j<9
  · exact finite_ready ⟨j,h⟩
  · have le : seeds.length ≤ j := by change 9 ≤ j;omega
    rw [env,List.getD_eq_default _ _ le]
    exact finite_ready 0
end ToroidalSide50PairMixed.Two

namespace ToroidalSide50PairMixed.Two.Raw

def checkedWord (z : ℕ) := ToroidalSide50Raw.check env z

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words0 : List ℕ := [0x2061288665c908ab64418844108920b,0x10127442888a82985436842210520b,0x810040c8e82245b2aee886010502a,0x40e060800e2109cc966882300904a,0x120ab6228240040cea6c0814880109102c,0xa1002065a088cb716e438042020906b,0xa0212044c22a03e30e2ee884210c82b,0x12088a0c10864e3a705f6e8c6108106b,0x100c12042232f03f6ee28c4310482a,0x123a0e4e040c1ed1f50c81088849,0x120c100a0e4c54723f2ea68424108a2b,0xc100e02465c77af169021188869,0x2060e103430f65b4094846218886a,0x80e0402201ecc3a24e2e4884109482b,0xe0c100a66084c3a145063408483084a6c,0x80a02102272e63a48e2e4944208482b,0x60a08025834c8376496882128886a,0x10080c0662384acf1ce6882508884a,0x60a029092888c360e145c40802208586c,0x80c0410225ec85b2aee88a110482a,0xa02162a6ec9888e1086080408506a,0x40c10486c8a828ee2741464102100522c,0x80c908e02066c5b4094846200906a,0x80a0206f034d026cea28422110a8a,0xe100c00d618d86cb2403a8841188aab,0x22a12080cead06ea2ce9022088a8a,0xc0e02083446ec6314c0846408886a,0xe120c10461ce6172e5626842109c82b,0xa0c02102268ae5a487714942108c82b,0xa5a08102e74024f14a1042309482a,0xe10088a0c863852bb4e804220106a,0x29286083c64d834a04e600842104c8b,0xa1004025e36c8763094382e842138482c,0x80c0a8e1002e03a48636e5004a108106c,0xc0e0610581cc83b16e4882119086a,0xe08049a6a8c0092ba4c3288011852ab,0x100a02083420ec6314c0846209086a,0xc02045c080e8aaada25804011102a,0x10080c0e3252c84f6e382a844420082b,0x12000e8624349452f61c54848010cacb,0x40c12102232e63f26ae840320c82a,0x4bc0c8a52f7230c4100cce8,0x100680042c2444ee495e8445084aaa,0xa900e083470b64ee22a64140c22184a2c,0x12060e10462a5decad0881200849,0xa0032063682a434f650548460284acb,0x88a108c060e483b4094800318906a,0x348680141208e9da9040104ca8,0x10000406242a6e4930c5040618484a,0x20612162890ca20dab0804120cb0a,0x60288103c5cec5b542284c1008a8a,0x81004340e48de5364e288c208082a,0x40c10086a3cf6b6da6470982210084b,0x85a8c8e824c60a6142e8081108c2a,0x2120c08b438bc2ea24ede0023284a8b,0xc86100e0a02a477162c6e940008906b,0xc080e2662d84e60be2a1e80a208c84c,0x21266060e521e9088c0a6842201106b,0x1008126a569430d55a84e010484a,0xc0e1004743cc8306cbeda6e102508084c]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords0 : words0.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words1 : List ℕ := [0xa1210340e1c42d23e94ce802608c86b,0x120a100e2054cc3f62ee888400482a,0x1004000c3c56a46d3e9e8c4300c84a,0x1012383c8e0c30662a2d5a844230084b,0xe0a02102054a42eed148c4011082a,0x8020e4c740cec5b16606e9081004a6b,0xc0e1238749a5aad70904020484a,0x1012380e064e9de79002090868,0x1002080e34561eeebacf082318882a,0x40c100e5e3ec85b14382e808318482b,0xe5e001270b404ea9e646c9c20084b0b,0x120c0e5e00ccc62ed4f68863100aca,0xe0a10044c3648e2423f64882708082b,0xa0c10082436f04e2b2c6e8c0130486b,0x80e020ca4b24162948043090a29,0x1202b48eb828861e40768801284d0a,0x20e100c581ac85b16e4888101086a,0xa063212228cb814d476960820114acb,0x8582486da6e820cb61656086008cc0b,0xa900c0e9202b8060076d488400816cb,0x120c040a2044ee524de2846600482a,0x81c1ec80210066e383716840121486b,0xc1e06120ed24c80b0584e8044084ecb,0x800066c147390ae491403084aa9,0x129008b4063c14965a1ea20021098c8b,0xc0e063860e277669c946008884a,0x40c300e6b486c9c643a980118484b,0x12040c08966b5acb8c44004aa8,0x20e040c4c3258db62945c010108482b,0xe080ae410d02b498424180c68,0x900c12461b3ae9900110caa8,0x12064e28da6e0e90e79421100d09,0x92040ed434ba2ac676300421300d0b,0x10080c0e364ef05362746e908208082b,0x604100c3c26d8453a9e802411084a,0x20c061224589c334e5414806119086b,0x69092040c304480daf03e044308124b,0xa0c041236345ef658ae94848020882b,0x1012080c2032ea26d297044011882a,0xc040e123446de3f2ea6802518882a,0xa0e0210ca16269e43768804010aca,0x12100e580c3e9e2f16a6802219486a,0xa100c04482244bb2aee880328482a,0x120e1006761ce01eba70948c2009886b,0xe06080a584c943a49c0802808486a,0x100e00120ade2ac8347650548481180ccc,0xe106a125c18b13a9c842029084a,0x841286880e480c10f09c880100984b,0x120804003834c2d69cba804228884a,0x6180c3c0220526e90ed9821008a0a,0x100a82126a3ce630d6444e8825100a0b,0x208661a0a90bcc8ced60426004c0a,0xa0e10340242edc0949004088869,0x10020a0c5e72c86d2a6a6ea02108082b,0x6126c4e0290a9218401190d08,0x100412083420de62d36e88c008882a,0xc001012463c56f6ad66904218084a,0x100412581adc213e2a5a808109484b,0xe081224064cd05a169f804201c86a,0xc020e1252345894414a6280a408482b]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords1 : words1.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words2 : List ℕ := [0x10040c0e5e6a52ba48776e986108082b,0x6841210800e76315a6466902018104b,0xa08100e64564c5a4997044500c82a,0xc1084142af236f69e8c0020cb0a,0x120c080084109a4456dae6888100504b,0xe844e0c341458db2e80a1184aea,0x128e100acc66dc3cb068761023080ccb,0x1004068e585df73a8ca0100a48,0x20908602a84edab08042188d09,0x120a080c9a6acc14d6324e882308ca0b,0x2060c4c04a2ca26ec9e8802018b0a,0x100a020e3430f66316ee8c6018886a,0x604083c4a904c30c95a804710084a,0xa0e12105830f04eab6e8c2228086a,0x12100c04226644d364e28ca200482a,0xc3002c80086234f800508cd08,0x4120c24749a455a6e66942300884b,0xe040c08483ab24726382a800430482b,0x12003c5684240c7658be9e848300c84b,0x100412023430b65a32eeaa882040082b,0x81006460c765a5c52df4e84e300086b,0x10804a20928a8216620630802110d2cb,0x2c90928e8c8a623c5280611014ea,0xe027210be1f80e30461010cc8,0xa0688e2320067258c20090c08,0xc121058448a662b4eee8c2418086a,0x2082a2e92dc34ce2c228021308a8b,0x120804022422c8201eae94800112082b,0x8103406488a3e5f64ce886508086a,0xa0204106620b62a746d649c0010882b,0xc00080e75764f1c64709c0300484a,0x206089610dbc2dc80c2004c08,0x80c1006763c4acf1c46668c0700484b,0x8126e8286d8349854368840204c0a,0x28012228ab44328768803108cc9,0x120c3a260e88e83d610463084ca9,0x1012466c008448068c70c50c0500104b,0xe0010926e3a2ef0ce68309001280acb,0x1008020470381eaeba37840040882a,0xe081086040ce22766141c842001904b,0x60e0050309234e09c2e3a806038484b,0xe100a12581af1a6c09022010869,0xc1000745684779c66ee204000484a,0x10120c007456f62d5a6466946018084b,0x10000c0e3c18a4771cf0940101484a,0x10123656dc8482f6581e84a0088d0a,0xc0e024c0860dc3a365b2e80c120082b,0x1248006c0806b81ce0a10441094a4a,0xe0412244c8cca3cec3e1e400407008b0c,0x1e9012064c08df6ece8863008a69,0xc1210042032cc3f62ee884410482a,0x12240e02ea8cca28c076300c02184d0b,0xc0a700680cce0f79442000c88,0x2e10601c0c80c802b78021284ec9,0x82c12268e061fcd8004098868,0x6083aea46b05ca24a4e844518448a,0xc0a080e6c62e64d4e606e906400086b,0x104c0a3236aa8c00d4f68841280aca,0x120e08220c60f05326ae84a010c82a,0x100e04062a585df75a8ce0080849]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords2 : words2.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words3 : List ℕ := [0xe0c0a2e10484c3f4f644a040908082b,0xa04448cae9600a58002114ce8,0x8100e0c1a18cc76279e840102484a,0xc12340ad0ea82ced68882080c09,0xe08100c7662d39660265c050000886b,0x1206043c0838b4215abe804318c84a,0x8120c58389e2e82ced68062204a0a,0x12900c0e944616ac624242002308cf0c,0xe040c108680266d3e9e8c0200d04a,0x60c182c4e36d838da645e84812844ab,0x120e02ee1ea274f6d4944000caca,0xa12325ea65ccc74d4f60cc10844ca,0xc000e826e2ecc24ceb08403208aca,0x40c10e8485e805263305004e1080b0b,0x80a040ec6346e483b382a8402380a2b,0x120c060e3c28f6595a46708c8210084b,0xa3ace240cd1759061104687,0x120c68a4663ec6aa626e942408442a,0x12045a6c062a0e35d184a0280849,0xc0804101a3ca4371c6e708c0218c84b,0xc08120e84420ad226cd802500902a,0x60a08300234a44094b7000230c86a,0x102468e2ac6448679c41084509,0x120c3cb44cf61cd6324e16042510c40b,0xa0c36c668626a95308c2120c4c9,0x400263a7042e022b0445a846310c50b,0xc3202224860ed2ae49441184429,0x8004cf442c85ace282244044708448b,0x120438c60c06f6c5669004100a49,0x80a103420825ad0631680c009086a,0xc04100a2476e65f62566494a000482b,0x8026c62dcd246b656186004e208440b,0x12001ed25ea274b0504e888208c4ca,0xa10a6048ef70cae8c001054e9,0x100a5e2476b06242e496904208c46a,0x6043ad434b84a9e326c882230450a,0x60a0e0c3458f63b4094844220886a,0x8060e3610c200b23e4f400006100eab,0xc083ce224a2731c3a160c220944aa,0xc081e4250a8b7750c41284448,0x121ee64cd81ab6988422118409,0x100c629a50e652a2ce2804c108c48a,0xa0c0e04664cb61438772e900220482b,0xe060c0038249a2d5af0884020c84a,0xa2e90c988045f8084100a27,0x40044e435165b6284a21844e8,0xc122638d416de56c63076048118c50b,0x8106002148e6c631f8480018869,0x1012542232c23abf6e8824204429,0x12003c6a1854d844bab284632044aa,0x2080c0e346c46e364968c6208886a,0x60444b8e2491c64708c25104449,0x40222a826e644435a8444090509,0x120c204708ceab8005204a08,0x4081838d6f646495e84841044a9,0xc041e22ca533aed0c6110c428,0x60e10001a262cc91c4666880410c84b,0xc4274a28a513b8861208487,0x80c5824babd7390231084a7,0x12043a2475455d8c83084447]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords3 : words3.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words4 : List ℕ := [0x124a725ab59b8441210447,0x104612366c1cb05cab8441308409,0x40c481e7537518c81184447,0xc660e2cc2586b279021110448,0x62ba023e108c9e0ee50c41084ec9,0x124836042070eb519481084448,0xc12204e302656e54d0c440884c9,0x1248003622e4551b8461098448,0xc125436eecd1b8823110407,0x2ba0e10f6ce8caf0802200e68,0xc0450c8eb1cb70c42188447,0x21248165a309c6ef59821108409,0x10125a6a3a18c55d84a3088448,0x640e4ed63a9d35042228c4e8,0x12ce101c6a0c8ed2a90441184ee9,0xe848c9082140626ec5a1e042001150b,0xe809202f64e61430464000f08,0x4061248ae10a151808208ca48,0x4000e086e43bea58406010848,0xa08107648865c3a4c5f40848508086b,0xe060c1060703b1da68420198869,0x6009092040e319e2e3a800038504a,0x10240e022a84774a1f8c01114829,0x1002e0aec9765104a3100687,0x100602083420f65b6e968c6009086a,0x12100e082054cc536ee288e100482a,0xa120e083070cceae4ce980408086a,0x1e0008bc5462cdb68065104688,0x100a0c0e665624649777182001082a,0x1008120222729fa6aa880011c829,0xc72986acc2677321c1c0108c4aa,0x80c0a10705a5f50634060052100086b,0x38940c76dae98698401046a7,0xc0e4cb61e4114ed0c0508c428,0x600040e6a34b0773a9e64140028484b,0x2086c36b4d216382f4e042140446a,0x120804108e8c1e5314e280a000d02a,0xe10000c3c18d86d70da946100884a,0x100a0e123430d040baab002240086a,0x806800c106c124c69da6e1821000eab,0x2060c121e1cd8322296a680200a486b,0xe06120038349a2d66da884030484a,0x60e100c3828e26d1ce6942018884a,0x4068c080010a6371cf0880018d04a,0x120e061031385428ba9c2e002048484b,0x100e0812743cdc551cba848210884a,0xc76102072c65362948ca100c429,0x2060c0a5a3458b714c02c006128886b,0x4240058644543ba8427104448,0x60e66c46f25d494410104c7,0x5c100ea6465296633080c11086c9,0x8107442484ebc4ada1e3e842900444b,0x120e2030b962c180442844e7,0xe0a2e1a645025e79420094468,0x123600624d1f1b802309c407,0xe724ee6b4749e6e76a00208450a,0x12106a18ac30cbba84042884a8,0xe101e586cf02b4eee9422184469,0xe649e4882a474f2307618020886ca,0x2740e24769c1f14ce540c2101c46a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords4 : words4.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words5 : List ℕ := [0x806625a584cf05ca24a4e84a500448b,0x21246944a9e42d4686c8c260084ca,0x1210309c6ecc2a98b6880130c409,0xa003eb042f4254a4e840708c489,0x2610047442d0455af08c65004449,0xe0c46de3ae43cb0ce84262004c9,0x60c5c38a232d23ab04e80423844ca,0x2704890263c9a1ca2604e042501448b,0xc003422a662d2f644541604a10904cb,0x120c3a242052d17590a0088488,0x872003874c2493a9c8c04188449,0xe0a6a5876f1c0a69c22008468,0x400226a42d066ed5a9862004449,0x100e32247094cf1d0803098428,0xe126e9466b474d4686ca4200844ca,0x5a8802586620c0166aa68c6101446a,0xe224682880c2a424f6e8806084a2a,0x80628745c22c93eda8465088449,0xc0876544d382f370423380468,0xe105e74291d49842418c4e7,0xe12485ce82ce446cc622e08641804eb,0x100c0022702af24eb0505a886218470b,0x100a20581ac83b16e48821194469,0x40c58a864a036e2d288c01844e9,0x105804bc67b7ee1421200707,0x1210743cd4e445ba88461004a8,0x65e966454b0a58480114508,0xe0238b2243e635580e1184508,0xa0c522ab8b06c98b68820388409,0xe0480de90b0e380c0100ea7,0x120e54a86ea258d2e289000844e9,0xe061e306ccdceee9006084468,0x81234f2cc5362ee90a1100428,0x60a58cc3a9e5cd6ce80c3104409,0xc1206590e3adc534080e2100869,0xe0c46cef03f2e74264a080808442a,0xe0c326e524ce048d06304c40804ca,0xc229472424eda9d04430184e9,0x81246a268f12e4226940308c429,0xa0230eaba371654649020304469,0x10045ea826c648c2b03e004610850a,0x61238a25ed21eb0ce806220c4c9,0x61030bc14f65ace1622844211448a,0x127602b6061f80a3040009ccc8,0x2104ea0ea5a1e149d0422020429,0x12082c3ce0a22a215a80821104a9,0xc423288529725804111c427,0x81054ce36ca64ba4c2e88432804ea,0x608183ef225dd8482014447,0x50064737e790232004c6,0xc083e9ea8eb370c02288447,0xa0e405e2aa4ecdd88a11084c8,0xc38203f47638086084487,0x27006562e475cf79463080408,0xc081ce6cae0e388c2008447,0x10340e54709ba788200a0447,0x80c34764c96b72f0402388468,0xc0a46646658a93788413804e8,0x1076864c4edf1f8863010467,0xc5f061eb94f8064188506]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords5 : words5.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words6 : List ℕ := [0x4262c4d63218063094507,0x610241868b2d14908631084a8,0x6127648232967940118c507,0x20e524418b5a78021218507,0x1046126caedf5d88e11004c7,0x1210383c285f6c9f88611104c8,0x12003676591f2b846028c407,0x60460349ecb3b8023308507,0x124e5a0c201cb9ab002138c488,0x206185e6eb5f79820204487,0x124e5a0047711b8c24010407,0x4401e66082ecb2584041144e8,0x10062a3c22149f6d9001098408,0x10245a80481c4a56e790820084c9,0x6e0e4eec359b8802210447,0x10600a34713d6d9c23080487,0x4a104620e6aacf8806108508,0x6125aa32971904018c506,0x4660340892ba4a06f10c22100e8a,0x40c2c766662a365984008c4e8,0x600426e2d2125840119c447,0x6124edf6f358c622004c6,0xc121e36eebf6b9803104407,0x23e002843235b808408c4c7,0xa400622d83bdd80a12084c7,0xc1226363caa597390621044a8,0x1262084e3569659c211804e7,0x1236482856c76790441004c8,0xc1022543d1d3b8023210407,0x120c3a5a1084bd458027080ca8,0xe0c0a2cee38c836524c6284622806eb,0x8020e0422469e5a48e294806401082b,0x120a10828cbc8ed4407688230014ca,0x6120e0c763eb45a4694c0842608886b,0x10000c0e24629a2d3a141e804021484b,0x410125cc61e7244e2d284c30046ea,0x810126ec83e4c42ce1656884600460b,0xc3cf6d610e9403a94231006a8,0x1086920a0800828cb6e02c0020181a8b,0xc0a32481088a72b800128cc08,0xc06801066529c6c9860368c60108a0b,0xa0806345270763716e4380c2028866b,0x12400810a68eaef19001108c28,0x10380c8e04eed66d529460080ce9,0x61862000890e75b8ca0004c08,0x4804e423423a9d04021186e8,0x9262762a9647310423284688,0xe10b64e5a9d67904108c627,0x1202065210eccb5588a3000b08,0xe10060a4c3eb03a48a6c0800710886b,0x412100e2066c61d6294884101882a,0x12566a349430ad5a8460384449,0x8265684be10b2c90044104ca9,0x42642a08a3cf84050906a7,0x41e9800908eed528c4000cee8,0x12360028480a7588e71c01100a89,0x868909a3cb6e4490c051046a8,0x60c024a9660a6246c9e884201470a,0x810c4742b5d5b04c1180687,0xc0e100a583edc5ae31680e200886a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords6 : words6.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words7 : List ℕ := [0xc0a0210485844e314c0808500886a,0x23eac476a0cb78405280627,0x6120c0e7658e64e60536e90c100086b,0xc10800412424a1aa05abe804400cc4b,0xc04100e9e1cb826e2d2160060098aeb,0x12068a0c0088e64ccea2840400928a,0x412641048cc211b840301c849,0xa1008123668f43a67eea40010082a,0x12025ccc60f256b0505a852108050a,0xc02868a1c509290b65654008008540b,0xa00f08ec61216426aec9802004cca,0x806108c8e500a5abb16806018906a,0x20e6c58349e2f26968420294469,0x120e06007434d02d5ae68c6028084a,0x63a8ef63e29358401480707,0xc100e2ecc5e1426f6d4886110c6ca,0x2120c423cd06c4c46c44e60044800068c,0xe0a08121e5874d26696a6904001486b,0x426906a1aca1c3a162104010a44aa,0x20a705c9c58e2ce6056852100440a,0xe7202b9631f84601906c6,0x126810963214dc76c30c2308c709,0xc000e1026741acf669c8c0301484a,0x5e0810341eec6316e48c80090469,0xc1220228a0874529726844002082a,0x25e68ac2663358880284508,0xa4010580602a7a18021020ac8,0x120c082a58344616b326802129066a,0x63a90501a341ee02c36804030c68b,0x1ec002edf5a001008606,0x102f3ee05e62498066180408,0x120c14d460ca56b0585a810108850a,0xc041222b2703f2ea68403190629,0xc0a108852c269278c41010ae8,0xc04725ecc74c8ee6c984300070a,0x2146e08ebca499405004687,0xc10120850544c5ab32b008130086a,0x848a0472c622b8025284408,0xe120400eab4311cba8800308a49,0x100e3258673cc84f8c27080508,0x12006ada1cb070ce1656906108c40a,0x10240a6eab37310800484467,0x100450c2a437669c884218c448,0xc006d72986aba4c326420011044aa,0xa027076b4c0743d3644100518040a,0x100e442414ee55e304e100c508,0x812669a6a9e6ed6224e982200c40a,0xc00703aaeca59ce8483200488,0x32dc12464cbe434e80291004c9,0x5c040e38749a775af09c60084449,0x20a1004242164aaed1400110829,0x52900cae223d6d9043084607,0x12064af434f6ad669402280448,0x6124cc25cbe1ca24a4e804700c48a,0x274920a809621ec9000014cc8,0xc1264a474945ece683094411084ca,0x600a35bf1908000c6c5,0x410488022725e2ada6430884220470b,0xa00673c74e0eda441000487,0xe12c418b8ee48679402108708]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords7 : words7.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words8 : List ℕ := [0x600123eb834ae1e225e4e802420868b,0xa0e442c6ee7a59801090427,0x662004f5c215980c300c447,0xe54c01ca224d2146280a10184ea,0x8123cd8349872dade88a21044a9,0x3c04166d35338c013844e7,0xc0e529438b660633080c02844c9,0xa0c6cb460e84ae23c528ca30804ea,0x100456ac30b826bab280404084a9,0xa0638cc66b236f6d490412804c9,0x85698549c361425808009c4a9,0xa560c5c6dcdc09046000467,0x104c045ea026c076c3084500c509,0x61220ca14cc46b01c4e80060944ca,0xe0a2258cf5d625281030044e8,0x612389854d044bab280623044a9,0xa103ec2a4374094800618c468,0xe0834cc325b26970061194428,0x1202265e56dcd460b0585a014008450b,0x20a3e5cecc06bb69842100408,0x12045422dcee5e1d6284c00144e9,0xc08749c5af014b6988c40114409,0x8120200aa2eb034e0b68040400a8a,0x40e4a5096259f80410244e7,0xc04163977d790801844a6,0xa106a3cf6d270d6204e944400440a,0x101e846a52bf378443208427,0xe044ca85cba62b0da3200a228050a,0x8124cc8209c2f26168003198469,0xe0c223aa96a9ef6900028c508,0x21adc1eec2516228420028489,0x232c63a34a830e300614004c9,0xa0618514dc98068004486,0xe062a5da5ad0080210446,0x82c4a4771638c84080487,0x100c605c33633f80a4180467,0x1006241a2d375d8080308447,0x100c74623aae294584243004a8,0x8005844644f22c38428008448,0xc123a362975458c042804a7,0x2065e72322c35a78420310508,0x1012385a6c5cad5784e02004a8,0x20e444c6adddb89020004c7,0x216061ad0b55b80c018c407,0x61276956121886001c506,0x6e4692344ec35f04670804c8,0xe102060433be50c232044c7,0x80e1c2f25f19000194466,0x86c260c20474eab8405208408,0xe10602eda6de7a040100467,0x124e0a263d3f358007204487,0xa08586ea2e3719880008467,0x8021c166ef5c99804008407,0xe5e642030992584201204a8,0x12081a3ac2a92380022944a7,0x105806735dbb8ca0200506,0x8001a2eca35bb8001504487,0x810462c6226b3719021208468,0xa64502c1236b52b8420500408,0xc661262e144e594a20004e7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords8 : words8.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words9 : List ℕ := [0x20e446639434f8408180507,0x12064e3a20bfc78009088467,0xa10606e9adf498884008467,0xe0c36766662e16f98a00804e8,0x63c084464b5bb8802400487,0xa0c5414b26df5a020088407,0x4104e76743add3388613004e8,0x242de1880476d9025008407,0x6002866b0a35b888018c4c7,0x1236002447312b8003404407,0x4405020f0aaa58821118508,0x20a7034a2d16384e0108487,0xa02b224dcce9b8042098607,0x8022c66a0af258800218467,0x81a2842ec681ea5880209c449,0x120e7626201084c3150403014d09,0x3812764e6ae971a801080508,0xc146157ed90e00044a6,0x100e564c6d556f9c810004e7,0xc065414d6c76d9063008407,0x10124c4e727651c38886000448,0xa08304256544da78045090488,0x20a96353d779003184606,0xa465244924eeae79825000468,0xc0430eb45278c03110446,0xe5e0c30aaef258c202104c7,0x8001404180ca5b38000218ae8,0xa82126650b6c290988442108c09,0x8062e464460e7278c42090488,0x12588a69008cbaae8c40200ce8,0x100a0020a6441c4f74521604240146eb,0x1008040a2220c83b6eaa880128c82a,0x2812d2a3667643084308c6c8,0xc08128ade9660e45c625604e0004c2b,0xe0c0086615e3a9eec8880108b09,0x612040e5dae59ba8100180848,0x4000c0e3474e26d1e643e982208484b,0x20a0022a65a3416437688230906ca,0xc0612007460d0451eba846310884a,0x121c0cae72a6d24d882408c628,0x604120e3c38b4315abe804330084a,0xc020e340846da4f6e4a2a842618082b,0xe0a080cf4f63b16e49400188a69,0x8120c0a108ec252a697004101502a,0xe08003c0c6aa44f1ebe880600c84a,0x6047250aa26254621044109c4a9,0x41206885834e84b6e3a8823200aaa,0x10080e122054f43ad3648ca010482a,0x286002a236d443768843184709,0xa02080c5e36963460eee288a018482b,0xc0e0a3602c600ead4f69041080eca,0x4120c08f24ab86ade2a5a8c62100aab,0xc6008c07456dea784a10106a8,0x6020c5e22b826da1e406c3004411146cc,0xe0046de2aa81e496c88251844c9,0x28890b40a62dd4e80a2080e88,0x20e4a0c2ac80477478c06100829,0xc100062281858455af0888308464a,0x2120a6c2e30c24c3898b6040230860b,0x100e00125c581b2a555a80e008c84a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords9 : words9.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words10 : List ℕ := [0xc00126c6b0e5a2d64669c2018084a,0x2740e946ed81e494e8c250086c9,0x10428af0601537842220c6c7,0xe0c100acc02124a3cecd48844000ecb,0x60c180880b4473b8003284c88,0x64c8a965db780822046c6,0xc0e106614a67218b0585a886009470b,0xe06081062465dbecf00a6000849,0xe0c324c88425acf148046088629,0x80c06103c4aa44f1ebe800800c84a,0xc12e65a0829230a842018cce8,0xe100c68406ea676d26662741c410046ec,0x120e54083422465326aa808118c62a,0xa1006586c8e71ceeea022000869,0x1060420eb0bbe50c213006c7,0x80026366854b446e2d284c21044ea,0x638029d3448d6ce804410c608,0x20086600f240a5ae88021146e8,0xc0a1002b85a62cace72308463180acb,0x12065ef034b86ed4406c94611804ca,0x40e544822263cccf63e1e842601050b,0x80c50204de4e388a4004487,0x100c12021e581ab32696802019c86a,0xc28881a6aa437645e8c402884a9,0xe0c34120a58de1764e288a008c82a,0xe0c42406eb66d4d9406080428,0x125086cee72e470c45080607,0x1020a444764e40d2e23c046500c4eb,0x86880c2d824deda88a20086a8,0xc10040e6a1aec273e141e880102084b,0x6000e04a24cdc495abe0066004b0a,0xc22f0566e1d4f88240144e8,0x26a0cd2226498ed9c2000c608,0xe4e02ca403cb5f68805200708,0x10021aa0a45b14c0806201c468,0x120e1004383cc2315abe804520084a,0x100c1a844800b71e463e800418ca4a,0x60e3f3a259f80030a0466,0x1002080c761e382f3716840038c86a,0xc48a302e3650c6200c6c6,0x120c0400246422f0f61b900001c84a,0x812060e2e3948d53e8064200849,0x41ef610e2dfee8cc0008627,0x4006b0c0e6d9c70ee2800004849,0xa0e34f228a64c772e90013044e9,0x10021234309c0e2696af000031486a,0xc00533824d6ceb080a21884c8,0xa023cbe6c9836b58803304488,0xe10040c6a3ca66d1ebe900400c84a,0x410509822209e5b3a80a01144e9,0x120e10063c28b4311cba800140884a,0xc085874ae4fcb88280804a7,0x540e10383ce277669c9442088449,0x126e86b6d9f11480100686,0xa5410205ea46d2ae49460108429,0xa1030d214d474633684a0208409,0x418006423c2ed94020144a7,0x1210224a6e52f042b0444e88460844cb,0x100c6898484c6d65a4020044e8,0xc0860ea666fb798402004e7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords10 : words10.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words11 : List ℕ := [0xe0a1ac8c6524ca6968025018469,0x26a58768e4e9f948c22018468,0x100a06083466ac64bab7100038086a,0x2661408201e4a25c1040401c429,0xa408e08500649cd802a000868,0x60a187139f79c00204486,0x61048d83ed26eb6988844108409,0x60a50c248ce4db6440049080489,0xe58e2dc553eda8142000448,0x10043826a13a9b80001a4447,0x608345c463e5b4edf00e4080469,0x12103a50d2dc42b660d6010210048a,0x1254106a56daf0d18d20000448,0x12080e0ce0de5362e48900000a29,0xa0e48c64cca3cceb03e000b0804ca,0xc0a706294d058cea284a2010489,0x210522ee05cd6f790c0100408,0x40c4222b2161d2780010a84e8,0x81c0c6b27f39c000144a6,0xc04206024c4bae5902210c4e8,0xe125ae09bdd8100010446,0x120618723ad9dd8500104447,0x100a742cd2dd3784a03004e7,0x6126ca32967980018c506,0x60a44eec9cd880a000466,0x12240c6c7058cb4188470044e8,0xc344a1b3bc7000428c487,0x608763771c79404180466,0x104c0e2b1dc98005190466,0x42c06393ba18000410506,0x1022720c709ba78c00024447,0x25212766218b9218440198508,0xe264e5ad9c380c5004447,0xe081ef640e34d8466008467,0x83e046034e3cb80a51004a7,0x600285321a580600a04c6,0x2123cbe334eb580053804c7,0xc0854582b47278043190487,0x120056e476cd558cc3000507,0x6002852be37b580414804c7,0x102208343e52c3278044094488,0xa1c0c5450bbeb9060204407,0xc54025e1d27759040018407,0xe06683af6e53598003004c7,0xa1236f13d598c83100486,0xe046cda261a3d358823208448,0x82c1262aeb9f10c40380487,0x120676ef2371a40000c4c6,0x40e4a16205cf5779c410084a8,0xa6e520e6aedf1ac20000467,0xe026632422930a58401310508,0x12066ca3535d88e000c4c6,0x608602e4c6cb75d88a1200448,0x65668125addd98560000447,0x12260858626adf1f88a0014468,0x60a405a44e7a59023010467,0x60c30f315258c0011c506,0xe086cc3b94f0807180446,0x60e32279735800029c506,0x10385f061fed9060090466]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords11 : words11.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words12 : List ℕ := [0x124e265682e5358c412046c7,0xc081e4464f5bb9801204407,0xa401074673d77a004000407,0x20e4c2a6a9dc98805090467,0x610464b4ff19008000506,0xe206652042830bca58422194509,0x1230ba5a04a365902018c6e7,0x104c0c56b2ad2780412904a7,0x66412b610f367a000080d08,0x124a8c70f6f52d1c02180447,0x4923a085a10dd338080280ce8,0x4603408667427b388202904e8,0x2520e2043394f8027184507,0x40e0a101e48ca524c3f62806700482b,0x6041014582e3148b7002238484a,0xa0e1004366cd2676274645c1c6008082c,0x8100c044c3d1ef6b70804188849,0xe0c10603c9a775ae69462004649,0xc02006aca5e325af6d490a10806ca,0x88c921060533d368083100c08,0x12003866de72ea9e4076a02108450a,0x10862a66882c224a485b0862104a8b,0x100a066ccc3c66ee185436942210460b,0x106808063c385c493eda846608064a,0x610240c082c5b52df5c012008486a,0x610dc982cbe37b200413846a8,0x12100802a220d21e26c10023018a2a,0x104c0c1e480e279b840002024849,0xc100e3c8284a4366c9e880208cf0a,0xa522a10965db780a02846c7,0x4005c0e084292f4345a463e8445080c4c,0x600040c7422d06d5af0986000884a,0x2004b874b032483b8801384709,0x12100400ea56dab1668c80180a49,0x83422764c541506db0481090689,0xc080e12345e60d32ea680c018882a,0x100c120806f04c1464a2444e8c04008c8c,0xc08100e383cc81e4f2e3e800810484b,0x8001272c834b2642eba4c0c023006eb,0x410e820803c0af05a6d1421008cea,0xe10601862c430b2643a84612846ab,0x26a0ad8144aa0494e84270086c9,0xc1006581a14f65ace162220046101868c,0xe10120c581a9e534e94808201486a,0x100a6c0e1a6a483a7096e4980108c66b,0xc06ea547694c7368c23108608,0x100a081e3b74444e543d042518460a,0x100c043c9a6ca27232ba8c022086aa,0x6000292888ca8743647040310148a,0xe080a025834c8634094808310886a,0x108486920e6c30803a143284002852ab,0x121000043c42b0c6453a800720084a,0xc0810605c4a96365b2e80a21846ea,0x10120a08345042ced2df00c408086a,0x12100c046c449a6a3cda6470942400484c,0x40a2e8c8825df8080110a27,0xe100c06703eec525ace606e908300086c,0xe12042246c848426ebf080800462a,0x822b454ce145b2e80a118c4e9,0x70ba26b874888a564e60104110868a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords12 : words12.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words13 : List ℕ := [0xe30425e04e5a590210906e7,0xa0e34cc566d6e97142110c428,0x60e00144ce8464e4930840710470a,0xa08100e4c6c63675464988100086a,0x4120c342282565a9d14806009c82a,0xc06121e02108a32088e2696800009546c,0xc10a8e836aadab08440400708,0x120c522068cc3e58e2e490a200442a,0x810040e204c48d32ea6806310c82a,0xc02233e542ec827802211c4c8,0x1222ea3ab0e58494002086e7,0x2061270105a30b3162c2638042038886c,0x40c4826641ce822ae743a8c011944eb,0x108a6a3d313b8403380686,0xe12106c30d2dc2a6a6240888218066b,0x100c083ac23c9c6e4ea2840510c68a,0xa1266e44aa274d4f69c420044c9,0xa66c03458ec63568ce1080409,0x121e9a82243622c0541480210a446a,0x6a000e3430e24f66141c882318c44a,0x121006341e529a50d65e4e80c208860b,0x120a10481ab03814e0163620002119868c,0x100e124c5dda9b8400c1010848,0xe08622438dc555a2e3e80c218444a,0x4602488c2cadade80a40086a8,0x1226476202bca180250146c7,0x10122ea24ad067ce90241044c8,0x600126a228c6c2d3a141e880021484b,0x122c0ed434ea6fba94202806e8,0xe90583ccff19026000706,0x1270b846de56b01c4e88641044ca,0x2064c6524f6a194010184c7,0x120238de56e41eecd48ca01084c9,0xc1200042494229b9e800002c849,0x10002ea4369470ce68308c013084ca,0x4e8ee6b400749e6e769c02084709,0x1202396632c44ec304062804c8,0x85c923aeb1c699c401044a7,0x25e47499b8027010406,0xc000a5a62b822de663e544e04a20886cc,0xa0e1a5824e7a6c09022014468,0x10023cde461cac62498047088409,0x5012e94871f4a421000707,0x60e0a20464c80be494e8009004aca,0x84402705cebdb94c1000407,0xe4e103850c3dabe8087080448,0x210040822209e5b2aa6806011882a,0xc4a366b2d32ba8c014004a8,0xc0e5ac638942ace723084423044ca,0x100e444626aea8487190031884c9,0xe06123834ae3ab0ad000058084a,0x10546a56a677669c986000c449,0xa0c3474f7e4df2060080467,0xc5f0654dbb901201804c6,0xa105ca25eda6350541601400084ca,0x64af41234bab2ad04024804a8,0x612382e503445553a8083280449,0x1000145843c54f002a004447,0xc1210006218ec1458451e844301484b,0x200706e23434f880700c507]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords13 : words13.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words14 : List ℕ := [0x61276b97367a400180506,0xc124e20762ed14d8465104488,0x100660335dbb80a03804c6,0x1034081ed2f3278c400984e7,0x210383e3ca1db80830904c7,0x12725a8c70b91b8c40190447,0x10460e42dea96d90431804a7,0x6021874705cc76d9843004408,0x80a586adab7679860180467,0x4641c16352eb784004884e8,0xe0c1e5c394f1b8023194447,0xe0440366276908c95082108cd09,0x1058421e82e9278c21018707,0x10225082afc98044204606,0x121420d26e346ad44076944108c2ca,0xc44226a18f626da5e64160c410182ab,0x46021af048b69660648c2310c269,0x6441ef624cc3a16e48c02098269,0x67022c8769c5a40948c23014269,0x46244a85ca4745a465e84c30842aa,0xa4c347054383d779424100288,0x100a060c9a3e9426b6e08042110a8a,0x1268e238d83248679841180308,0x43842a476c4361c6e70940310824a,0x4100e004c0c86ee4877940200104a,0x400c50c622b64852166280a308c2ea,0x1008120e321eea52702697082009c82b,0x12141ada521e34ce605680a111020a,0x42224201ebf62ee8843014228,0x634582c72bc26bab288213082a9,0x2874ce36d830b2ba08214002a9,0x8703a32b4766ac01626900120c26a,0x12383e9a42e41e36e08444188289,0x20125e1464c674f6d498610082c9,0x6c0e024c2c74a6d21f8c21098469,0xe1004007442b0e46d3a940220084a,0x104acc7048ee2ed46c90251002c9,0xe42289a259cf0880111c247,0x6422c3e5427a380220a02a7,0x2204503c7462493e9e844600c249,0x12227228142ad4345ab0846030830a,0xa6ababe30ee2026188c01210209,0xc080a662a90f65a0018b68820208c0b,0x12441ea24c1762e48842018228,0x45c58a036e4403aae84613042e9,0x100e808c06d86c843ab24008211812ab,0xc1a90846c12160eda00b2042008d2ab,0x8060a103466ac5a94b7084028886a,0xc10008402e856929eec58086000930b,0x12362ee838d8486794212802c8,0x3c0a4a3ab22234f6d488422842c9,0xe345876423cce1e4e643e882708424b,0xc24441a741e5314ce8463014269,0x88120c702362c1844400cae8,0x87062d8745c64ce1622908100c28a,0xe001210741aee3ec8d5086400884a,0xa4c243668e63094262e8c0128c22a,0x6c482072ee3a47184c10050882ea,0xe463eec48f41654626e904500426a,0x54ccde56c826305a80e3084309]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords14 : words14.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words15 : List ℕ := [0x5612264a5c66cc46c030760c450842cb,0x10060a0e3466ed96e4a000088869,0x246a44ac8bc6c54be04480042c9,0xc2228f462ece69c944010c248,0x63a24469e665c4af230760c241082cb,0xc0402082022c65b629480a101482a,0x100e360c84ea6ef7529840080ce9,0x120a1066aa743c50a2444e8c4408468b,0x100e02043a2a3856771f8c2019082a,0xc1820683aca38b0585a846128830a,0x6000e382482a01f4e9c000209caca,0x1270da64eade30504e681c610802ca,0x1052741e309656ec270860114209,0x632de489438ce603080433042c9,0x10424448243e5326c0806600c269,0x26101ee63e9a6a4ed68844010209,0x122610763454880ed384c0084a29,0xe0c663aa638b22ed84e5404413844cb,0x6c5c34e8c6402eba8c223002e9,0x635662a5b165104c0204287,0x126020a838142a9ef68820214309,0x2205424ca5aaa9d0061118228,0xa3e3cdc66482c25228424094289,0x10463c9c3ba180032142c6,0x4a023a266af21ff694010942c8,0xc4c52423ca676ce2c22882508c28a,0xc4232a924ecd288412882e7,0x3e0e24e654b262d2648ca1088229,0xe46f0be6ce26a166426182300826a,0x23866581cda6354568500088209,0x44101a385c984ebab280432882a9,0x361030426a1c5316a68461114269,0x2024ce726e183a1d700c0109c2ea,0xe1016b27042d848278423098509,0xe4838bc18f6761ce69002110249,0x7012445824464e542f14844318c26a,0x8100226d21ef41a36201884200a060b,0xc700e56080aa9258420190ae8,0x420362814cc6aec9e9001114309,0x12100e06342a5a556c51850010084a,0x212048e0c4c104a3cdab08044100f0b,0xc10600e0a6e5248633f84a500086a,0x6344aa4186cce1ce69003090249,0xe84100802465b0ca6aa806110902a,0xa0e0c105c4c366d172e8c2118c82a,0x122a166cc0235d8881090307,0x3e666a9ee2f6324e9043088209,0x41c26d41e2022baae6a042019c2ea,0xc666cba4c6ae4d6ce1c42080209,0x692683ab5d10460300646,0x410123c42d8453a9e802610884a,0x4c2a604eca209eec8824090309,0x10725cc6324816772e90421842e9,0x540a326024ca50d2666284e10882ea,0x824cae840c84852c204470082e9,0xc0a12043422ca3abf2e800428882a,0x1054463d6d44e69426000247,0x60e0c38609a6d70da948008484a,0x10120e6a0c3cd02d70da8c6218084a,0xc6a284a22626d3e9e902308c249]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords15 : words15.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words16 : List ℕ := [0xc2862b822b0dabe8082208248,0x2a0820d824dae4968860098268,0x105626ec30e0183a163284402902aa,0xc7444e2763828b2403a88233002aa,0x1046000e5c083ed5638103000849,0x703076eae446601636982118428a,0x42620e058b26462d284e008c2e9,0x226705c4e68a26a9ef6182101030a,0xc689aea2426ba16326410001182aa,0x124214cc341a1ce0b68042194289,0xe765a52a26660aa626e5c0ce008422b,0x80e34465c6c3b16af0421388469,0xa704c6ab03a6c376e9801280269,0x6120c10e616f24a9e646c940200cb0b,0x2e70ba76ea384e2c22940120828a,0xa5c0e9c3874bbd488602846c8,0x84a42a860a46c3ab284432842a9,0x12544ab438404c1d62806410c2e9,0x640270306cc66ad6ce9843080209,0x8722024c83e184a3cda6e08250102ab,0xa6a14a4261c21ce84020242c8,0x8743c28c8c4f0da460c26100249,0xa4874d23ed05c4ed688a5000209,0x8e0e82094366384c008c6a8,0x105236b430f24e2ae48c21380229,0x638424a58362d1eba8022388249,0x4123a808c30c5750c03200a48,0x83448241a2ed2149836802129420a,0x122ea2e000f6f198201086c7,0xc384a32ae4c3ad4f688423002c9,0xa3a4aa0704674b0ce8c051842c9,0x10163444c8daaaee8844184228,0xc0074a66cac68da465e98610844aa,0x1012223a4a5a6e551b8481094449,0x6205c14a224ce52761e1c04410202cb,0x8184adc546a24de3e5a84a300c2aa,0x38124e68dc30b26a5a528c812002ea,0x74dc44e04ebab288442002a8,0x456743850ce3e32c904651802a9,0xa061a028cec8010984036880110920b,0x4ec2ba4a244cc63044000910430a,0x104212f052b84ab0444e4004461006cb,0xe3560773ebd0c25180246,0x240e344840de5c3f2e62006610422a,0x6124a609a315af08881184649,0x10744ef65f9f8882010226,0x1a18386820a4bab21c040021c2aa,0x6225aa62014b44e163080411982ca,0x3814086a4f8cb384042846e7,0x8326c34f02b6ece9002300268,0xe489ce64ce8602a6e260c2408c22a,0x1270e09e3244ee262a620c6210822a,0x34044af4181a76deda8c820882a9,0xc56589c5ad43ad21480e010c269,0x10347648366ef02ef31c012002e9,0x106a36d5da9504c010c306,0xc366858605c5ad32a8500180229,0x12601ea25ebeaea68062114228,0x83a6ae6481e6eb64418940210c20a,0x104a4ecc70bc5630da8865100309]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords16 : words16.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words17 : List ℕ := [0x26a1a665c6eece0b69860104289,0x101c7054741a5ab7148860190269,0xe262274e45270b0ce94221082c9,0x2749ce6427626d45636104109020a,0x626282c4234a2201cba800131424a,0x125818b85c211cba804019c248,0xe34741aa6a84e3e9e8403118249,0x64a287434ed1ce69801188248,0x12447266aac7a68c05108227,0x814305e546bdb90c0084207,0x1230149c46c26a36988403194209,0x40c00107456a6773e9e904200c84a,0x12663ce41e7658ce16228c4301028a,0x2441ea224c0402aa6800311c229,0x6100e500c24304f662a1c842310ca4c,0x10301e4aa84ec662d280851042e9,0x1e0e4ce8486d2e94900310c228,0x3204603826a030d2e280a020c2e9,0x6262816de2234b0da8060290309,0xa4c76b05caa3c36566088a218028a,0x10385343f79064080205,0x586c5c7052e0632256092000428a,0x20749872166db26e200008c2a9,0x2284a56cc24c0484830804518830a,0x2224483c18ec6c1cf0900201824a,0xc3238de3af42e6cd48c603002c9,0x462365e60145ca26c581e84c009030b,0xe6e6aa65a5e70ceb094421042c9,0x638266c30ae4c366994012842a9,0x8661c426a9426cea28c03018289,0x125e703264b874d4ec9c601002c9,0x4186cae34bacb88042842a7,0x12684cca2870429e646c940508430a,0x4ca6ab6dae79841100707,0x5c02304c469a4063368084184209,0x84c607020b25aa6aa2e046119022a,0x2c0210b2ee2ada498424280628,0xc8e8a3c52aca58041110ce8,0xa301a4238d23ad6ce8063284209,0x820289a74a42632ba88003102a9,0x10080412341eba5f264a2e806120c82b,0x26c1c74f0a0cee49c0200c268,0xc56222494da1e304e161c00410a02cb,0xe041012345e30d364e288c018082a,0x86a66ba6c26185a6ea2982009028a,0x30043cea24b69ebe8404190248,0xa5c38422ade60f79081180288,0xa62322234f014b0504e844220c2ca,0x2423e1cbc20262560804301c289,0x43626e459c38484088246,0x65c3858c83e52a2564e80c408428a,0x4705c265e22f418769e64144001430b,0x6a202824186d1ebe9002094249,0x20e1a7624b45a1ec094842209c46a,0x122230be52b862aa408083204269,0x340e3ce2581ead3a8042308248,0x4006a502a2449451e842608c449,0xa204e4476704d626a64942500422a,0xe563971db90a01802c5,0xc5258a06c6316ee8cc000c268]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords17 : words17.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words18 : List ℕ := [0x474344ae26d1ce69822088248,0x302ab846c83a22444e800628428a,0x4474b448ce281e3eda082610424a,0x502c1eccde246380c208c288,0x126814e06aa05c5ab08c8010c309,0x818723c2648a2ba3e324604051102ab,0x1200f4c2212d5a884118c647,0x434509a56a46c3a9e8480190249,0x1004304256a4271e643e844309444a,0x4c0a3cbe1a3048b6e08046184289,0x101e5c2e1af6223b1816042021820a,0x127022ec1cc2626e969021018269,0xa24645edcaa624e603084c11842ca,0xc6e6c94662a6ace22ac180110c28a,0xe1e4a6e3458a84ed26284a31042ea,0x700e4a38cf3e42da460428100309,0x125c4a68ccea186c9e942300c309,0x4345c22269aa03a9c80201a0249,0x48105ec640f63e644a6242086700022b,0x1e523474be6cced69063084209,0x26ea0ba5a3474d46c98401082c9,0x6a4c5e667248ce5a3050400c6508030c,0x920c228886ac0470da884008924a,0x124a642260d430d2e284e11042e9,0x121476661eb82c6b3656142018c28a,0x10505c2236ce40e2425280a41042ea,0xc2a1428a4b6725a3230842038c30a,0x124a60d430e4323aae84613802e9,0xa42302a3aa638a2ce2c000238c28a,0x3818a0cc3a9eec8801198308,0x6080e10341eec3b14c0840221086a,0x82e3ac6583420ce9464042320c26a,0x64c34489cdeeece8845088268,0x6120e042a5addd98140080848,0x1022722cc9ef94041042e6,0x60266341a6c9e6ed6224e942208c40b,0xa20aeb9304f80043082e6,0x1272f69fcd9004010225,0x26246f032484af6505488850802ca,0xc6a384a98166db294021882a8,0x66458dc66e23a60b68cc0180289,0xe4654ca38266cba702e8c422042ea,0x127234cc566c76536e9481100229,0x4444cb646492a42648808100229,0x520c24de4aea3c4e403084451082ca,0xa72f0c86cc64c6a2664200300422a,0xc3e58465e64c8631888a3008209,0x80e7662ba71c79444080467,0xc0234229426860ab0444e8003114acb,0x646a094c826301c4e80050982c9,0x650287434966c373288204042a9,0x103c601a44b648ba14324000261882ab,0x8723cce763834bab288033802a9,0x12742a3e30dc64b6e08c61280289,0x220420283cf03a9e466c8c0318c30a,0x120e224c943cc81eb0407604060904cb,0xa42ccd86ca664204e180c2500c20a,0x3e349a2ea63a4ea28003290289,0x80c664eb64ada47bc04290804e9,0xa3242b26dcd9006100266]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords18 : words18.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words19 : List ℕ := [0x874442466db16ee946100c268,0x658e226e6ee5a54228ca0010289,0x4e66a072226a9e6e76a00100c30a,0xc644876463eeab65e18902408820a,0x4060012507434c570da8c6310084a,0x414a4de20c03042628062098309,0x1222e2621fbf8044018266,0x126ae69c96b6ee9800110267,0x105c5a945ed6624e603081011042ca,0x220a644c2adc48d4727690431042ca,0xa482acc463050d6224e806518420a,0x20c5a943256b8ce603080a12844ca,0xc1418ba4a22a4769e88010a0309,0x10326654723aeef46d2020180229,0x32b4d0604ec42e3a80433802e9,0x43630a24cd25226ae804228c229,0x5a0c342272a850baae88603042e9,0x1234225e2aef54ec94601842c8,0x125ef4eec8706c505498a10002c9,0x121cee674eeba002008206,0x340614be1cc8624ea28024098289,0x22430d014462e98b68021310209,0x27074b06ceeb6989c00188208,0xc4a4cb25abc2a54f688841002c9,0x540822e6365b2ae48c80188228,0x8726abc6c491c64669c04004249,0xc1624b632b03e622a6e882128c22a,0x866585ab8aa424ed684a3180209,0xc504a22c640ce705a6284850082ea,0x18382220963aec9e880019c309,0x8386a42b6ee4e2cf09003280249,0x3e766634f42f40368c02380209,0x63a6ea4382220ce163088012142ca,0xa10086a426c5a7014ced68c6300860b,0xc6c345ec6ceaae48c44180228,0x8527022c8f21664e2906200c229,0xe0846a42c6352679082084468,0x103a649e20aa6a54726c982010c2ca,0x200476d86abc505a64669c6100424a,0x85e1a742470d45b6e94a0008269,0x44c383a4ac8429e6c4044040810430b,0xa0070aa1aec4a25608c41094489,0x8346c4664e62ab6989001288209,0xe365ca4c24c6c4184460882e8,0xa6a24525eca5cf6d48ce10042c9,0x121028741adc215abe8462094449,0x1230661a52c638ced68483184209,0x4402ec4a5dd00631102e6,0x848149c1e2a6ab6e08841190289,0x126ec656d84ee798630002c7,0x6321e255e14d4ec5004800982c9,0xa24c2e44ade703e4e88270082c9,0x234a6c6642a1ac4604e042319028a,0x422cd822e2265ade80c110c2a9,0x12344c5eda1c1ac0265c16008209426b,0x3e0a20d8246316ee8881014268,0x23634b01ada5a14c08042210269,0x824425620385428dabe808318824a,0xc3816a256ce26769e8841098309,0x101858284abe2e36c900262042a9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords19 : words19.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words20 : List ℕ := [0x2585c9a62ee524ea284c200c289,0x10263c5ee054d6769e88c100c309,0x43666a246f6ae94900218c228,0x6767438ee1c3a66a0604e142118828b,0xe483a4cbe264a464241000a08422a,0xc54482c27c4f50c23090247,0xe465a4a3ccc70d4ec90650002c9,0x466dc3874f2369e6c9c20184309,0x12343856d0acdae688c0200248,0x838765c70aa2ecea28c22208289,0xa20d464cded1424008226,0x125c736e46f6526c746620420002ea,0x3c0246a64230ba4ea244000718828a,0xc586a2a20765ab616ee906010c26a,0x10483870529c1ad6ce848308c209,0x4706038c836aa3c323076082238030b,0x56205c1a58a44f5e1600a30102aa,0x8709e764e6ee26ba421004208,0x5a0222b8145c404376884408c2c9,0x1064503e66d422e38cc1008288,0xc702a6ef4f6e0b69c40180288,0x2e0c58e63ab86456ce8882200209,0xc165e604656a7b08081114308,0xc565c3ebac7ce8048100267,0xa4ae09c3c4c1c4980480082e8,0x222e63cc8c61e40768c0600c2c9,0x86e70ba764e466274d6986208020a,0x8743070d25a983836bc0c6120420a,0x107256385cce3ada523084a128030a,0x1228725e70b4749e646ca02010430a,0xe1c66487624ea94c09003014269,0x10323040605e5a3a945c6280c120422b,0x6a16e62636b45a3230882030c30a,0x24061a505ce068bab288802082a9,0x125070d2469a6a36988c4210c209,0x1072664458485b2aee9082100229,0x6646bc6a5e36d4ec90631002c9,0x120c5a3294b874ce72308c212884ca,0xc182c3c76262422b2ba1404012182ab,0x10247294c45c435a886400c308,0xc2260183cd06cbab288422082a9,0x628143aa42c2248209e800121c30a,0xa50e2be66d424a288a1010288,0x68103842d0771eba9022188248,0xa464c2a6a27a184020a02c7,0x10663076e2526ece605694a108020a,0x48344a44e040aeba80262802e9,0x6363ed846c8704e54648c4608026a,0x6704c1e5ad850b69884a110c209,0x86a4a344248cf6e3e8809080249,0x3406585628f770da9480180248,0x126c8e1a2c71c79804084467,0x1036306054325314e280e0188229,0x6876dc206074de2a5a94a00842aa,0x120c3a8006e461458464100aa8,0xa3494a65a2256d46c88801102c9,0x3e0a48945c586ace4056888500420a,0x2218b4507770da946008c248,0x1232561e669438d4607690601882ca,0x85c6af0c43a5b6090c1080489]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords20 : words20.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words21 : List ℕ := [0x4584aee405a4c492e4204480802ea,0x340a6c202256529726846009c229,0x6ac272ce5e773e6e20230002a9,0x320258e01ec814e300c1090268,0x6c0c74ce2c384aba16328c032842aa,0x266345c1a6056dbd00520084209,0x874604ae2491ce68c45008248,0x340e16b82698561eec882011c309,0xe46246e3ce75472769c230042c9,0xe3a4c60d4484a3cda30808518030a,0x121e4ade4cae746cd48c640842c9,0x834242adab25e4e546e5004a120426b,0xa6830e038b6262eba84204842e9,0x870aa7664f4cea29c02088288,0x12006e32f0cc74d47276a0211004ca,0xe4238c61e5e3ab01c4e80242882ca,0x2810087456a6491ebe844508c449,0x34004c3a696e30e31061200308,0x5a0c44b44c96a6ae8024190228,0x44454221ea427142e80211202e9,0x2c5c866a22ec66ec5a9480088249,0x2225ab454d66c1c9484a0094229,0x740252384ada72493088451802c9,0x26a16384ac03649308406204309,0x21a6c349e3326968400298268,0x264323874e64972769c031002c9,0x60e547458a7be9e8462018448,0x380c484ec64044d2e23c00680802ea,0x3224942ab46c20549c04402142ca,0x104844e05c5ad32a80e3100228,0x340e4c52ca5a62ec505485020802ca,0x6545670a7d988c0010246,0x74084c64e6f64856ce9844000209,0x240e4e542c44386ee2425288831042eb,0x1022695154638d000042a6,0x84e74a84ac23032ba88043002a9,0x123e3046943cc222204e800808c28a,0x10244eaab35d80822842c6,0x61c66cc506424d6ce8c6300c209,0xe3862505842553a9c80c1188249,0x624dee4a05c54f690a000c2c8,0x45234a0366d6eaa9420284228,0x25a44e61e3460ae2a26846218c22a,0x426725c30a246d2e284a21082e9,0x872c6d45cbc5aba88a31002e8,0x546aa64e665eb0445a8ca208430a,0xc1ae66a14a65b22600880018289,0xa32de2af277351020380227,0x12203252cc38a842ec88432042c9,0xa6624a072f6aaee9c0010c228,0x2665462e4b6d98ce0100287,0x5a083e2ac834bc38324e18002430420b,0x4582248f06256536e8cc2004229,0x10702a1c9a2024271884000a8209,0x81848c4366a38da643e660c2418424b,0x4636884c709a42261440880510c26a,0xe0636263860c071ec9841104509,0xe18266a3834311cba8400390249,0x3c0434e856506cdade8cc11002a9,0x6a4c5666b076ee464e982408028a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords21 : words21.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words22 : List ℕ := [0x3ec8f4d26436e08c64100288,0x844a8c3a58006110245,0x600a48a244d25214e280a400c229,0x6346cbc2028a23a9c1e080129024a,0x5a30d270246ace16568c8110820a,0x1260741614e421f6902001c308,0x105ccc5e56d44e9e7688c3004309,0x583e52da3442ced680c5080209,0x121e3458deceaaee8882184228,0x74044e26d6225030b2ba044128c2aa,0x10585ea84ea05ac300a5084509,0xe526ca474f04e70546ea04100426a,0xc5274b06cb6e4969820188268,0xe5a224c70e43cd4f694630042c9,0xc66166a9a6ee26cb69c20108209,0x25a624c3c58dca2444e5400e400428b,0xa4c3472c8f6aae49803180228,0x20e2047aad4ed0c44104427,0xa3422703e76ae3d4e8c06104209,0xc72762246baf02aee9402204229,0x12425a4622ca14ce163080241142ca,0xe5422605c76e4e2745294c00042ea,0xc2874d64a2c6cbab290213002a9,0x100ec618e6b048278802098708,0x1268201eccaeec948c02114228,0x2145e2f25b10020314266,0x240046525edc43444e80870042c9,0x61c2a3e1649b98005288287,0x2342036a8ea2a5ab02c044040430a,0xa76481a2adc38ce1622842221028a,0x105072ce746c42b2643a94231802aa,0x125820ea1c5316a6848001c268,0xe122c265671da479044084428,0xa0ce4a81814772314000946e8,0x63452b06ca23226968840194269,0x84c3a1c3442ee98b6880320c209,0xe2428da323430ba142e80204882ea,0x63c6cbe2854b62388421102a8,0x12081a3cb8714ec70c07084488,0x1002742e1c2154162784200a44c9,0x4104e267442d044b2ba84252044aa,0xc38203aca462ed4726c8c222842ca,0x124c4ae072664076c31027000309,0x70105aaa623050ce6056850110020a,0x232ba6438d84ec304252802c8,0xc641af03e4a3a25608842094289,0x2e5c54a59c5f00c00942c7,0xe0c5e38bae42eceb084224004c9,0xc0a56b91c54483b80613844c8,0x1014246296285420b2306c046019430b,0x648366a38e46c2d709401300249,0xe4c54943ca4366c9e8843090309,0x666145058c85ab65660850108428a,0x10689862d830b2643a8c602844aa,0x60a34e6149a6ce028368c2028c48a,0x3e0e34b25acf382a8044300228,0x624ca868a07030da8c62184309,0x21204103644ea14da1f842209882a,0x4660e2258c85b6eaa8ca1104429,0x103a42d81cdeeece8864088268]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords22 : words22.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words23 : List ℕ := [0x24670205a72f4771464202100822a,0xe70466072486d2ae49c22100229,0x86a201e46763b64969001190269,0xc1850ea4424c45ae68c8200c249,0x124c2a74264af254ec1e8c4308c30a,0x80234204672db629488a108c429,0x20a4ce16bc5262308042118309,0x1238d2ec30ae54625684c0280209,0x274209428a44e6c9e8c01118309,0x420343cf424771e3e900408c249,0xc324a483ac66ace28303e08052802cb,0x61458ec5af05c4e54225608e100828b,0x104e4a94484c42f61e3e40040900830b,0x8383c54e2cc20369c808218c249,0xe6cbcc234c6703e4e8c07100249,0x10262ed06c3070ce16228c2119028a,0x82e70e23a2c36b98820480288,0xe2e223814f040496c8c0410c2c9,0x6adc6ccc69daa0610002a7,0x81e4cba482e3cd6444e802810420a,0x46674a826a05e1e326c942011030a,0x5c044a205e3ae0749e6c906110830a,0x25a30ae2a6ab8d4368840400209,0xc5c1ac6bb32968022290267,0x85474bc26c4685eda8ca20082a9,0x340676a266536ece9462084268,0x103870de1bdb88a0090206,0x1036326eb43a2ace283088014802ca,0x301274bc28c4725eda8c821802a9,0xc262cd8387456dade84e01842a9,0x8709e2c323d258803114207,0x361054c63aca3f2e8045280228,0x1234f4296cb38c004802e6,0x86aa62872b0343ab290003842a9,0x10305c38284eb632aeba00224802ea,0x125c56b4384c52b01c4e80a31842ca,0x3660d8761a42da6e5e88c20842aa,0xa3414b25e72246330848020c2c9,0xc1422aa3c465aceb0804418c2c9,0x454666d65a3202000c2e6,0x1072269666d6746c9e9820014309,0x6210729614b45c6c9e9040094309,0x61a506ec9cd8828004286,0x106c2ab0702664b62060904020828a,0x84ec2a84aa2be5a4600280882a9,0x302c206aae6e243b8c00388289,0xa446c6af1ceeea403000267,0x6261a60dc213a9c806011c248,0xc1252343e1ade22a6c0804309846a,0x874764ec2284ab2ba4c08062002aa,0xe1838c254506cdeda88c11042a9,0xe085e4764294984271804e7,0x1258222c56a85cdade2a01001842aa,0x834e62a9c5aced68482204409,0x580c2c16384ab2e380a22042a8,0x121c584c5f42a6c0808500c268,0x1030543826e2569e5a3e80a210c24a,0x62430bc4ac666ac4e8806184249,0x102e30e438703ab6988800408209,0xa0630bc38e63ab6e08441400489]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords23 : words23.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words24 : List ℕ := [0x84aa4c818c25a1c5e80640142a9,0x125c665e68e0749e6e76a06000430a,0x2323cda3a2234ecd488622042c9,0x662a6ceae41e4ea2980208c289,0x81032a4644f52719423104428,0xe02120a46622a20605d6c5004c10848cc,0x10683aca5c98741eec904110c309,0x4c0c2456ba2664ce403088431882ca,0x82c167521278c000a02a6,0xa282c5c34a236d2e280a03042e9,0x16065e36e0345cb0505a80e020430a,0xa34743ec8376e968c03208268,0xc4c08466c5c16b72f0422308469,0x380436743c42315abe8444280249,0x107670c640b6aaee4a1004200229,0x360034bc18ecbe9e8803190248,0xe46305468243b6eaa8c21304229,0xe5018b824b0303a9e8020298249,0x638683442506d66da9861100249,0xe62d8a65cce549c810100c248,0x66d8065b5c504e60568921000209,0x107044e052145b5c628502004229,0xe6014d4345236633080c0208309,0xc5a3a4c38b256ce283080623802ca,0x81e44486ee34d8866004267,0xc1a506a60c026375e84a11882a9,0x2382edc5e36b476d488803002c9,0x6506e3034baae60b68460400289,0xa6644b460ba3a26ae8442288229,0xe388c6a1ac81e4f3e840610c449,0xa34dc1250c068ae563a88812804ea,0x12605ce256d8761cf08ce0008249,0x21c20a224ce4e2e948002120229,0x102a705cd076d65ae08d00080289,0xc145e3824b22ed4f6886020c2c9,0x2285e3824c04448c30027108309,0x63e5246b45cc462ce80a6080209,0x24668e6f448776ea802000228,0x10681eca50ce5a524c6284c30082ea,0x103a5844c2dac0948066088268,0x26905af45f558520008306,0x21e6cb4229a6264969020098269,0x12601e22205e2ebf268043114229,0x80c76662ab752478824280468,0x3c565b71598d01000286,0x6585230345c16dab700a0288269,0x446f24ab0a62462d204641082e9,0x104868c46c6ff0626a24220002e9,0x52cc48d8c4629880c4008208,0x272c8c247f63e8c09000227,0x42822bc5e499d00250942e7,0x10262aa24a44481f4e4000051142ca,0xa3c66e2503a58a2ce8883088289,0x2581ea236c0a6aa8022214228,0x100042e24ed044f04c5a1c046700444b,0xc182c1a58222432275e1400401202ab,0x822aeec48dc3a52168442190269,0xc6c28f56636a01c940020c248,0xa50263034aaba36e08060404289,0xe1624a030daeeaa8840210228]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords24 : words24.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words25 : List ℕ := [0x426541ac22422b2ba14002119c2aa,0x834383c28481e2e373e800438424a,0x2445842a45b16e4888300c268,0x238345c56d25ad4f689001002c9,0x276c85cf4ca525a6090c2000289,0xe1036467771c11c04080427,0x121054a64ade2aec581e848210c50a,0x10121ca22c485ce22b806128c409,0x6025cbe1cca6a254e8444014489,0x444249a3cdc3066da886308c249,0x21e3a24b01abc3832184e000221820b,0x68586a3c62491cf09044008249,0xa2a3e5a4ed0d6b500a3200208,0x66e70cc465876ced69464000209,0xa4c26a2569e6654ec8c810102c9,0x12224a3428c2ba163e5a1e002420c30b,0x3446703aae1b444e840420c209,0xc22441c484ecc3a64aa880518822a,0x8265c202474f2185e5a161c0c600182ac,0x420036b8609a76709c8c4118c249,0x1220de16a838f462305a046021030a,0x3026422aac4c47368005304289,0x80c22d4384eeee2d288a20884e9,0x410581abc26e820bab204211984aa,0x1020c6663f64cf0c07008227,0xe183c3834ac76b2ba88014042a9,0xa1242f03ed038a2ce8426108489,0x5a085266d874a6d45690c0008209,0xe185c501a1ea5be8042020248,0x2800a08c8a04062759023004c09,0xe42365460cc14b0505a80c210830a,0x30283446962eb780024842e8,0x61216e820dc389e46768c2111450a,0x3064343268a4baae180c0030c2ea,0xc42f325950c0201c305,0xc585c4ebcd6203a4c1c806508c24a,0xa326ce726eba400088206,0xc0a1af63adc38ce1622842121448a,0x10726cf43cb05c3a163290222042aa,0x26a66245a9c50b62018888009420a,0xc6a1a5026a272de165a8c800142aa,0xa0c445824e62b6ece8c23188469,0x10366854d8306fba94602002e8,0x8485c383e6ad2a2564e888408428a,0x125414e856cc345ab05804c110830a,0xc3872ea62d0445e3e5a8cc20802aa,0x12245c9416a256ac5a1e00a009830a,0xc08225c243ccf702a1c842509044a,0x106a37e571a0002002c5,0xc0a1aa2e63b26c08402198468,0xe00749a6e492d709403184448,0x10745cf06e4fdf0ca4000307,0x1002446642c65b14504e848600446a,0x100472443826a01eaeba84012944ea,0x106473261e6a52666d24200082e9,0x3618dc34d8303a9c8040310249,0x58003e5c1ede60e38121008288,0x704a68ce4c749ef69c03008309,0x63052e2485038b6e080c1280289,0xc10e4a02bed9800204606]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords25 : words25.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words26 : List ℕ := [0xa0c3aee4aa274ceb08c042044c9,0x2124c42a2b26eb0504e88251084ca,0x1024484af03c76c18c080042e8,0x10705836a65052d42f04a0284269,0x24a1660dc48c644426280a600430a,0x121c9e14a46ab6201888000a4209,0x10380e32405aed719c41100428,0x20624c4b45a1ee4968822098469,0x18726a2420de14771c14200182aa,0x10063eec26c61eb62018840309c40a,0x22a18285035b78020504307,0xe385862dc553eda8122080248,0x4444a2648e046ba702e84261842ea,0x1064525876f042d6ce9084000209,0x8104eea2642caba3e3284071844aa,0xe4416b49e98278001124307,0xa5c1a94707424e01636884011828a,0x12445e60d21f145c6280e1010229,0x242185c59565bde0141004208,0xc1c74d4763adf649480104268,0xe54a224e21ade3e5a6e04a10144ab,0x20018dc20a224b03e5a806109c50a,0x43650c8306074da2e5e88c11802aa,0x84e34a232ba94ae800140c228,0x60e54b9441ebb8041388507,0xc6cc26a9452e0b69081104489,0x220249d421a4e948003024268,0xe5a42ecd04dc08848000267,0x63e46a25a48a6c4168026014269,0xc5a58be5ee26216546e890100426a,0x8146aa65ae630362060180c6011028b,0xa02342272c86d2ae49c01184429,0x100c44c8464e966f623c0c270044ea,0x106622365c416d2a9023184228,0xc58225e5c175b2e80c0110228,0x460204c14b6501ee300a1094309,0x1208423446be5f4ee48866080469,0xc7674f014ee2e602c36942020828a,0x764d3c421ecea244040800c289,0x25c48cc22ce18b26c30042411050b,0x1246644c42b23ec4ce840a080269,0x60c50ea24ac72dade8cc00884a9,0x34041ac4387626dae68c41110249,0x504fa31f802401c2e5,0x7400261a464f213e8406014248,0x100c509a2ee63ab6e08480304489,0xe045448a63cccda463044004808450b,0x3e0676421ede39ce8424208288,0x105c5ed674645aceb088c21002c9,0xe70166846aa77426e9c03084229,0x1252d8f0625ce2561860054000420a,0xe3e0c346aec5b64969461088469,0xe12226ad2ee5cceb08c821044c9,0x106a42ad14373284024044a8,0x10081c66daea3cd65e4e8c8400440a,0xc28203624bc4c5a401d00231182ea,0xe026ea26ae648d4286c9c220844ca,0x2706ec274eda2a401008287,0x84eead02220b26e3a8c2218c2a9,0x10066014f2b266496c9423088509]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords26 : words26.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words27 : List ℕ := [0x6145c30cc6c5ace1822846211028a,0xe2646d66a1470ecd494620082c9,0x86e1a70eaa63a60b69440188289,0x22025220602eb0a780402182c8,0x41e23483aec1c948401120228,0x120e14a234ee2eceb0840230c4c9,0x122046beaec214ce800710c268,0x20a48eaec364494c08c06088469,0x120820c6f01762ee8c42014428,0x64c64b4663236b0ce8c033002c9,0x24c1ea21ae018278021028288,0xa36763070cc6a964e6e9c0210426a,0x2241ab41eb6c094800219c268,0x6744c5cc5cf84490002a6,0xe0c54286b6de43a662420100449,0x458382636a01ee2185280801942ea,0x838763c2ab49eb696040138c289,0x1252eabe30a65c18b6086118c209,0x100630bc26f052e0b68481208489,0x72085aa238d45c52706288e01042ea,0x422385e3cba48da4030804520430a,0x1214f61e9a6ace16228c01020289,0x107266ca3ca44e1ef6940400c309,0x10062a465cf7f3a0410804a7,0x40070cc7236c26aee6ca00210050a,0x406486a22f6515a6e70948100844a,0x22882ca7c38004118245,0xc526e5c5e75eda460000207,0xc72b21e52b96d14402042e7,0xe66483a6ec66ad46876a0220802ca,0x588c00661c3aae98b6844030c409,0x4224a24489e1d14621800230202ea,0x26470306cce75b6322001180209,0xa6470c274d86cced61c43000209,0xe6c74bc28b0483a16328c023042aa,0x1050643e344fd784a50802a7,0x384642f3f7a0030802a6,0x8760e631fcd8464010466,0xe102cf43ca640495e84461044a9,0xe021cb4f6405463148481110469,0xa30949a74de24ce8822114288,0x2481adc143846e02c36804320c28a,0x20c3e346ceabc6eb64e60182310048b,0x1030a2323b14c1000330c227,0xc4852cc74d0ced688c4000208,0x5c3037342d6b0c20400247,0x124a2252eadc664eb08c631042c9,0xa48a31ca6970002028226,0x5a105872d45cd052e289400002e9,0x103667746554726ca8200802c8,0x838a454ec6256ba1e1c04a018c24a,0xa38583e70da5463568901080209,0xc3026d32c62759080108207,0x8627460dcc4dae68ce2000248,0x6021450b01ef424a24e844209848a,0x86042bc4ac676c83a8827100249,0xa28602226242030aeba80203902ea,0x8605ce322563e9e80e200c248,0x102420e818ba14d05a1e04400a030a,0x2126eb220cc6ad4f698410884c9]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords27 : words27.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words28 : List ℕ := [0xe1238f240b430d2e284822804e9,0xc6822749a2826b21c3a8c002142aa,0xe745c9a6ce02c1eba8c6018c249,0x120e52a63ccc34ce723084442044ca,0x83c3824c82c72da2e5e88621882aa,0xc1a22be485b64968862014268,0xe6062b85cb0beda80e2180248,0x4a067434ecee4e2ce69802200249,0xa466a54d26d5f90e1000227,0x10769a42cc146ea0604e102400c28a,0x46a44ca3c5e4e496e4c08290002aa,0xc3e3cf6484c46a24a4e840a00428a,0x2a3a262422da321ed480601982ca,0xa1068e6a42a426d64a401084429,0xc04322258e63b62e48c80204429,0x10303ad446502f5eb60081380269,0xe384c70f24ee442f69805080309,0x1064ea66be7698b69c01108208,0xe2418a85cf6583a3e32846120c2aa,0xe263c244ca0161f6c1c04030202ca,0x44e5f6434b0e304c1200508,0x80c1c464c3ac23ca24a4e800810848b,0x5ecc42d060485b81040002c8,0xc10581e1a94daced680a2014409,0x100c48586c3aa93384214804e8,0xe1c3af034b84e2c2a2e840148426a,0x12464c665c9c1ad6ce848400c209,0x1026def0549858625a1e04e001030a,0x1244464c3e70c2a6c08808008269,0x85c1466166af65b229080010289,0xc0a7050aef32590401104e7,0x123074d014da1e4e18225e086109428b,0xc4c42525af650d6ce60050300020a,0x6734a30762e3ab910013802a8,0xc465c26d25ec462d46001020082ca,0x426641648eb4590060082a7,0x42c8763ea84c47360409100289,0x20874ae1eec271656200c2009c40a,0x72061a38b4493a9c840328c248,0xe58465cf24ee42eba88632002e9,0x6422922deed90411882a6,0xe346c6068665362ee94c0080229,0xe720a1c5de34d04e30044c7,0x104c5cbe1cda62ce5680e3008209,0xc1a662e443ab9ce8403384288,0x103666c632643cd4f694431002c9,0x120e64a2506acef1a0220044c8,0x45c70a59bca0821020246,0xa24c854f244e23c5284a40084ea,0xa20703ea4c040144a62844501022a,0x6c0e54a2244662531484c1010229,0x10021ad6701ee0a78460020488,0x1258e8d46edc52666294e00002e9,0x6a005c489a3edade6084c4004289,0xa4e244c20bf62426e882600c229,0xc5a304638be2aced68064280209,0x12745628d8313a9e8440388248,0xa762e2a66b438982c368c0040420a,0x4c54c8265e569e5a765804e200830b,0x21435aea83780005842c6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords28 : words28.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words29 : List ℕ := [0x3e0a346a42763716e49002208269,0x82e5c943e741625368441194289,0x26105c1ee22e4c5ef2306c088110c2cb,0x4290586ca872deda90a20804a9,0x3c421825964580060182a7,0xe0034a84ede2a9e466c882328450a,0x81068a048b864baae90022844e9,0x6243ef01ee43836988802194209,0x65056366e3ab5ac8440480248,0x10676ef7ea56a840000206,0x638baa0c61e54406c882220c2c9,0x8061ebe25e4df0861018467,0x80434f236cc6fe294412004e8,0x326ce854b4383a4c2e8c413002ea,0x10082aec26dc1ece1622842111c48a,0x45c58ea56a66c3a9e88a010c249,0xc1244eaf05326c08c64008468,0x104c3e7664ba4ec38c08080208,0x24c6cb85cc22ee0368862280289,0x41e7222e43026ea3a9c0c001982ea,0x4762638b0341856de325a04802882ab,0x103c1a264ec4a0c03a4c00070902aa,0x1232e0dd1c58526281201042e8,0x24c34002436e232282eb080214844cb,0x2a567048f638474e2c082618028a,0x4347052b23676a6382a2e0c4030422b,0xe5e64dc3aeaecd498801002c8,0x121a94ea661ea2ce8802020288,0x68083874e2491ebe8c25088449,0x10266068404463679482004509,0x66a9f223f27080301c206,0x480e1e58ca52976280c2010228,0x86ee69a74a024ce9802010288,0x10225dcf1b8083014245,0xa4cda36e866436c500c451004ca,0x6c901a1442c6366998030884a9,0x1c105ce072a63662d288e00882e9,0x3e1074209c5b16a6846101c268,0xc7250eb76f0daa080000247,0x43830c632ce363aae3c00034802ea,0x644422c4eca38bab24600063002aa,0x100652bc5cd46da290a1008488,0x2442246e6cf42649007004228,0xa4cb0f60e631438408464184469,0x122a3c38b0d246602c36804240028a,0x1e02340e58d05ae316810008c469,0x2096b824c4185ac2004209c309,0x101220e02cdc64aeba88403084e9,0x1046673e37c10c05200226,0xa644d1bc98407010205,0x2245274736cdd98a0004307,0xc5a325ecc38d062d481011802c9,0x320234b63a643cceb084043802c9,0x23628b834d62a5ab08060480309,0xc0474f24b26466d3e18050044a9,0x105adef05ce050426285410002c9,0xe0434a83cc83aec3e1e32040430450b,0x1206185cd968b2ba88a02044a8,0xe603c584249505abe80a7000249,0x61222ce28de66da64308c4120850a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords29 : words29.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words30 : List ℕ := [0xc1e58a6be2ab6e0180061210289,0x8387442ca1ecf3e8408088248,0x126a603c5cac44deda84e30802a9,0x106a3267e4f7ac00080266,0xc2e4858cc5f4eee88a4080268,0x103c42461448bea2444e800a00828a,0x23646b84a5c42b03e4e80281802ca,0x84838a21e68c062d288821082e9,0x1030da5c626052df620140100269,0x12746751565ae09100000287,0x658384a4248a8545abe808610024a,0x5a324a024c34d63c76d488831802ca,0x124e48162014c4c78008010228,0x20c1a3422ec5b16e48c60094469,0xa5e60a030baa6ae806030c228,0x1276d81c74403d671824004208,0xe10543850e39ebe80e2088448,0x1e42625058aa4c225e4e80a408828b,0xa0c3468a4a850e2d288c01084e9,0x1266eaec5064b62060181c4008828a,0x1258a618caae30485e808310c2a9,0x4446dc724ec852e24204870002ea,0x81e2072a4baaae49000210228,0x8006e3ecf56b58445200447,0xc0a4cd4326a77bd1425080408,0xe144eb84c462043768807088309,0x20a42b43a38f6982c3632080238440b,0xe002aa234a84e9eec880228c509,0xe125c98f0d9da8900008447,0x100e243cee4930ad0405284448,0x3018387424371cf08c00290249,0x8203c9825be9e8004020247,0x4003820eac030bb8801388508,0x21066384ac45bc304860804c8,0x12083a264b47d500670844e7,0x614de1ea02224d46c88400202c9,0x120e5e52ee3cce483584642004c9,0x106a2cb02a5db70480380247,0x64c1426e8d434769e9021094309,0x6042e6038d06cb6a1084028c4a9,0xa0c6664a5e95098400104e7,0xe36044df71f8c04090426,0x8544826b3cd8025208226,0x2106a2e5a6cb020ce40148c2211046b,0x10383a9cb24ec38006208207,0x2228c4a164ebcb0da804510c509,0x610225edcd25aceb080e21044c9,0xe186238d0311eba804038c248,0xa02164638edc39005104407,0xe122274e49466d4f6a0400084c9,0xc0840f222a442275214042301c4ea,0xa6a66a2201c6c964e2664180101426b,0xe104a3cd2b440497688470804c9,0xc5a74b02c3adf649080200268,0x8104eb85a1fdf80a2090427,0x102267af77a000184265,0x58be5e2fc98065200206,0x12565a38ee683a5270b090602802ca,0x80e3667cf479007080426,0xa0e76c64c9e4296a68805014469]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords30 : words30.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words31 : List ℕ := [0x2a30cc34625ace2822806228828a,0xe1050243c42cf1ebe802800c449,0x80c4838baaa2ece2c22800240848a,0x123038f456ac2c5ae68c80280249,0x122a36524ac6b428483080253002ca,0x100c4640cace6cd262663c0c470004eb,0xc0a623458be5f26c080c3088469,0x1048425a383632d23f8046200269,0x802662c1eeba79400098487,0x44061ed824d2a6968061020268,0x100c5eb8525abcd4ec88e20804c9,0x6105ca42a30b72d0040484448,0xa044e52a0d677390c611884e8,0x121e30229c525e172680400a4229,0x424a01e4a3abf2e8004210228,0x61246d214b620f6505484820904ca,0x120e58dd6840d2e285220004e8,0x484cea2872d630da8c63180309,0xc3860144057ed90a10842a7,0x80622341eec3b14c08402214469,0x20262460981ada5e9c00a001c2aa,0x1002581a5e761f27188440024409,0x3c2e2d35b70001580246,0x2701e34249bb24e840211c409,0x5e1224323e6ac0485d88a30842c9,0x84a1914209c25800102c2a7,0x21e6e14301aa498b622040012420a,0x420221614a61ed8630080020309,0xa0e70b06ca4aa74eea000108469,0x12384a345432acbaae80215002e9,0xc024ab86abe5bd488c30804c8,0x83a469e70541a3d368425188209,0x2a0c60b85c5e36b0505a80e028030a,0x5438606a56ed5eda10e00802a9,0x103092266ee072e2565290a01044ea,0xc102264e8ce506c5262f018810044eb,0x6c06246a504ae054da5e88e20042aa,0xa4622646a67f7a801004267,0xe062226c69e70b06c4e160c030944cb,0x10502ab41ef63a369840042130c20a,0xc126ed94e36202b8861284408,0x42c2125e5900009c2e5,0x4003496203ad69e646c8c4020c50a,0x120268ca3ccc349ef69004108509,0x1252464c4ab4444ec3002a0802c9,0x3c2371cf900500c305,0x61030f03b464eb30403400468,0xe5a103430d26e502b4e846230046a,0x301062dc504652ce1656810208420a,0x81228f4b4211cba8800294448,0x41020ca6ef44e775298420084e9,0xa0c5a76e0a05eae621488c008c42a,0x4e00761a74cc5a72642114220102aa,0x62046a5cd8453a9e8483108248,0x83e27362220193480011a02a8,0x103231383b2ece8002500267,0xc2876c43c74f23a4c3294032002aa,0x61258d05cba52a2564e54012108448b,0xe12444e98ddcd0086008507,0x1072c44c49ef98060002e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords31 : words31.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words32 : List ℕ := [0xe586642745052db4e88e3000269,0x60c5c334df79024180466,0xa107452aca127844011c4e7,0x10123162952ea28040294487,0x4006470a32c48e30c6208c508,0x120c204cc4dac12a8047104428,0x82ed04d56c98067100206,0x10188c3814a0369e526c882019850a,0x20434de4ace50631e80a3108509,0x125634ec1ce63a64969020190269,0x125ea434b22ece283080414044ca,0xc083ae8b45a46aae49022280429,0xc0e3cb860f766da9482080448,0x4224a2696664643768c05010309,0xc485f04526d478c85000427,0xe464248243fa6c0800900c268,0xa124658e6de1472e2e414a100442a,0x10723c345c1a6d3a9e902118c249,0x1222464a14c81c434e1600070142ca,0x849244b4c41800b0042e6,0x123a30e234392856528080400289,0xe185e14d448a450241e46006301830b,0x426e85e70ea9ef69c20010308,0x65458d028262a373280803842a9,0x10283436a0142ada1e302c002040c30b,0x43a34a0329ca6aa8000394228,0xa0476e6a04c22e26a649c2100c42a,0xe103628bc4c771f8c021904e8,0xe48343ec6ce944a2e8008184229,0x343c585f54db81410802c7,0xa645c865f30a584a01104c7,0xc22745452da14ed948000c268,0x1067586cafce9422200407,0xe3a38a8685452436c8c43200309,0xe5c505460a4565b5281600042e9,0x121e861c3eea38d65e4e844410c40a,0x100042983f265b228065010488,0xc00543f5beb90a3000406,0x105c5aca5ef42a761c5488e10842ca,0x60a66ba6cd838b63218902028840a,0x126e70de1c762c6275a040084209,0x127470be44e05ad26e9483000269,0x2005c3e6cc2f44ec70c28000489,0xc74382a706eba6d602c1c2020028a,0x40822ea5b67ee9c60008427,0xc6c34462ebe14b6988402290209,0x30a0646bbb9400304286,0x100a70da5e72ea6d146e244000442a,0x100470c4a45b2e94886210c428,0x461e5ec8ea3c54727690640042ca,0x85834e29e52ce165680e110840a,0x704a3a32c674d4f694421802c9,0xc0238de56e45aceb084a22004c9,0x40e5640391d49802518c4e7,0x101a3470ac333aa6880038c268,0x248166022a63cec441e842401830a,0xc221e726ea46d142e1818000942ea,0xe5c6e5463b0598540080247,0x216863335779000308466,0x66eea7177a2a800008286]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords32 : words32.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words33 : List ℕ := [0x2043cde36e034b0da8082300509,0x100e44383cdbe790830804c7,0x100236da30c126382a8023384429,0x2e3ee2267034b6e08462284289,0x61c70d0145a24b62218884009c20a,0xe6a70d876d2ceee9c62000268,0xa10302036cc1726ae8001298429,0x80e38bc62b0bad500a1300448,0x420386ae26d1cf09c2008c449,0x6521a5cd06c24ce1622848101828a,0xc0e3426d8f240d2e284c20884e9,0x670343c64be76cea29404088289,0x60944c36c842be5a1e006510830a,0xc1aa858203bc7002328c488,0xa7666c21a4638b6988c0220c209,0x70927674d0ee5a5e6098c0000289,0x105c52b076aa6a18b68c60208209,0xe0638984ed030b2ba80224044a9,0x60820344cf65b14c0846408c469,0x121c482022d216ae6a261404210a022b,0x5c2d57a580a01902a5,0x6560a35956d902020c486,0x74e69e1cc462ce904300c208,0xa226cb070e0622ae49840184269,0xa5e345830163a766ee30ca018426a,0x12664b473e42ce840b0002c7,0x60e7460a6b13eda8482188448,0x1030764c2a9e64ced68c43184209,0xc1260383c9a455ae68865084449,0x26a9a64ec48ce162220140301028a,0xa0066b2166beda800084407,0x10525caa6a1a6ca24a4e8c6308828a,0xa0066c674be6cb6989802108409,0x41a906c26a216215a6e08200244aa,0x20e7238cef04376ee1405100509,0x21e1c58945c24631880c0018209,0x46d243966d9026004206,0x34224a1ecf1b800409c247,0x46038066e5871b79440280508,0x10709e1c221aa7188800028208,0x123e38e642ae1c4ea2840518c289,0x436283834ba2ada30b2002058030a,0x2001eb86ade36b0ce88222884c9,0x100a2a3430da37402c14802140846a,0x40c2838c86ca232d22e6208413044eb,0x121cc2c64cde3c3c4e8029008209,0x87466ba6c602eeeb69820280209,0x20814cf33b50003388426,0x6104649bfb30009180466,0x632b834d23ad4f688603804c9,0x876353ab32b0400580266,0xc4e6832dc3858e2d284e11802e9,0xe625e5a6ed016483588812042c9,0xc0e38e2d066ad5a88a0280448,0xa0432222070a476aaa66e140019042b,0x4285cb46a773390403002e7,0xc0e56664f47bf042a000427,0x1002246cf0429c6eb618940209040a,0x22422145cf218ec9e8c4001c309,0x86270d038da5236566088e018028a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords33 : words33.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words34 : List ℕ := [0x2665c867424ec1cca4e600c6201048b,0x100e24726ed071e31c800044c8,0xc00282c701825b384003144e8,0x60848a2be5364ce8865008468,0x22920c6840dc50baae84622084e9,0x125058646054d7ba85201002a8,0x60222ca6ec070497694050084c9,0xc1e5c0639693b8c20384507,0x2432a03a342ace283080014882ca,0x41062bc5cf244de3e5a4604c50004ab,0xc00304cf6c62e98b68803288409,0xa385c525ee036633081002002c9,0x400423822e26d1ce69421090449,0x60a1c5f35a780602144c6,0x100c64ca72ce70772e6a24020804ea,0x12004a22cc52c0436c88460084c9,0x101ebc2068a46d521614210144ea,0x24c18ee34b0b78401408508,0xc32525e3a62dc38d84e5400e12002cb,0x2265246b44a44434e80290842c9,0x662084abecf358027200447,0x306a9868b6763ab26418002842aa,0x6464c3eb23048bc3c4e800a10020a,0xc0e74b076d34e949062088468,0x12043acab59b8002310446,0x2201c34585ae3601480e0090269,0x666144824a2261d188401028209,0xa326ae6b06cbcce9804100208,0xc12423eaecc38e02836802438048a,0x100e4c724a3d6dd494450004a8,0x500c284824a232e2185280811902ea,0x10382818bba18000318306,0x4125446a0ca50baae80632084e9,0x506236ad2e358040500247,0x63698283834b09cba000048c249,0x440a28a2465c48ae6a3a84242842ea,0x1258e056b05dda8160080247,0x2102272aac99d0804110427,0xc344ef4945e9e326c904210850a,0xa1c1c72a5f19800018226,0x45458c663cb80e50002a6,0x62083066a2d2c0a68862090268,0xc6c46c23e5f4eee8c66000268,0x61234c4b82c28f02a5a844238044a,0xa085270ec2026e26b9c4000c409,0x101220581a9e534e948082018469,0x21234dc64be1aa2564e884310c48a,0xa0614be58c248a2ce8046010489,0x1008702272c85b64aa9461104429,0x40c6836d0b446d2e284c21804e9,0xc101af03ac664ced68c43108409,0x400209e1cce2574521404210244ea,0x10747327f1a000010305,0x22642be6c1c46b62218840509420a,0x842445c4ddb4e8088000267,0x1028b41e301437aa8000508308,0xa12401574a1ec900101c4c7,0x80074e06c48f2da6e5e98820004aa,0x27624a2e69e9a6e940001c268,0x2165c42d659db0122004488]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords34 : words34.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words35 : List ℕ := [0xa1bee25f11000020205,0x60e26b860c430da2e5e16008120c4ab,0xc001ce63aac75b69400288408,0x63e1e946e6c2522188801024209,0x82224271c14192080000302a8,0x20e3a489e6eb86ab0726c18021844cb,0x4722006393230bb8400504508,0xc46bec26c2227188405018208,0x61214a422a05a1e96301c00200a84cb,0xc0e2ac76827b084032104c7,0x4e6ad8763e725a2164144200c2aa,0x120420dc38ea165a9d04601184e9,0x103276ce6a3a67eea401100268,0x1012385ac4f1c11045080427,0x120c60dc4a98323a9d00621904e9,0x1036b430b2293a2e80006002e8,0xe0a38f254c8146d2e90412044e9,0x100a66de5a68aa746d64244008042a,0x84470b43c2ea54e880418c489,0x8146133c980642044e6,0x6104644c8ced3148067008468,0x4105cc876f456beda1e0ca300444a,0xa082c7175a79c00090486,0x2463a6cb45c9a2e3618884120c20a,0x280c7222ea1e266d5294400902e9,0x10483ec21a3c6ee0b68845104289,0x20834ec5c2f16b70420408468,0x612484c9eb84ad440764404270884cb,0x1002661e2426b01ab6321884001a040b,0x1204383c5856b13a9e8061308449,0x60060d06ce82a215a8ca008c4a9,0x3c6967a59c01010305,0xa440c48586abb14c08824188469,0xc724a3ce04cc8be5a8468000309,0x10745f1fed9460010265,0x44210384a9a7766da9443084449,0xc081c74cc4bcf88090044a7,0x6c0226161624231f840002c228,0x41044c8c65314e280a5008428,0x4462dc5860d45eda81610002a9,0xc664cc65a9bb68443110408,0x60c7046c4bb4ee48c06180468,0x100a162220c8776eaa9401110429,0x60450d61c21162580600244a8,0xc0434e3a2d18100108446,0xa2a881e34a42c376e14040040c46a,0x21618ca36b5da804130c508,0x4106a62d15c215a850000c448,0x6222428c2311cba8001390248,0xc084ea64aa246aeba6604061884ea,0x83e0e2c18a5dd8081098447,0x6440a7648b43a4cc094840710846a,0x25e2fd9498084200406,0x44a44605c48c6e2d280c60002e9,0x5e12349628bc5630da8081304309,0x600589868ee6c5ec910830044a9,0x3220522ab824ceb0802230c2c9,0x3634b864822e2a54687694203002ca,0x10084af648f418da6e5e160c4400c4ab,0x20c4ab860ce62da523080c318050a]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords35 : words35.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words36 : List ℕ := [0x10002872bae642f6441e46100418450b,0x8261a6e42e64ccea28806010289,0x4fb90c33b000044002e5,0x4764838b01856da6e5e88a11842aa,0x100c423828b2ce6d528c422804e9,0x40e1622589fa780400284e7,0x82a181c1438a2c98004194288,0xa3200313bf59000400406,0x183c26907644c620ba1604040982aa,0x240e0276309e4e602f14842129046a,0x66d0024476718980300c407,0x40c1e646822a4146d2e94001144ea,0xa1064f437ac679c00280427,0x4105c6a1aa637709c8c20194449,0x104002703830ba2eb78401500429,0x12104c665e32e43cb0ce88252004ca,0xc00234e942a9ef68802118508,0x8103876372f719400380467,0xa246e3eb85e4ec38428084208,0x10005072b64671e31881080508,0xc161c2022baa42ea68000220229,0x101e203af2d83e2ea68821210229,0x120e4e1acd9fa6000501c467,0xe5c72189a5824de5a9404a00182aa,0xe4cca18a6c8666c1e8804018309,0x842625a5c14a44c4e602244008401028c,0x1260aa5e36285cda323080c030030a,0x85334c474634e84c3100408,0x49ee3f6b9407000285,0x1042cae044be4eda80690002a8,0x100a5a2e69746d5d1c800804e8,0xc0814b44a2c63c70084108488,0x100020507418ed1eba9020114449,0x100852e648e04462bd04a6000409,0x6041a58cbce4c4900490044a8,0xa48464c3ec4423d4e800c000209,0x4241820b814aa769e8800120309,0xc1c5822d26314c05400c1014269,0x20a1627621b35802021c487,0xc1032de2ab826f6d488602884c9,0x709e646cf5b6a400104287,0x6083c3adcb444474e8047180489,0x44056d067a59061010507,0xe0c745876badc53408ca2100469,0x428585c48c632ae563a80633002ea,0x120260945ca056b0585a812008850a,0x402229426d8485a4043004501450a,0x1234441e463e26ab40800520c269,0x4002c384c37e646430405300509,0xc00304a1ce3cd8085088487,0xe00282aa254a4b0da808028c509,0xe4664ea6df1ac01000266,0xe343ca84ef64432463a3e04072002ab,0x628235bf1908008c4c6,0xc0e5838481c5316e300e108c469,0x12084834e8966a5a659c211044e9,0x6006248944cd81cd43622006409048b,0xc1246d23ec23cd64ec4004a00040a,0xc6e756cbae9a8001004a7,0x106021279b802002c245]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords36 : words36.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words37 : List ℕ := [0x4269eb0506022de2e6200801182ea,0xe1018ca14e6489e46768c0401450a,0xc06149a76ca344ec7080608c489,0x60c229e5377949060014467,0x41826249ac63e362100020a44aa,0xa725e34ba6d145c2e9040284229,0x101254d844e23cda645e84e40004aa,0x100c542a9a221ca4278020124489,0x10341b8427a100000ac446,0xc12509a6af052b6e08cc0104489,0xe0c50e2d82c60f0da8920080449,0x1210463ac528c38008200447,0x4a04201ea624cc62181c80220242ea,0xe1054b826ba2ada3230806038850a,0xe483458e2506253408103080269,0x5c0e486840b858aeba84632802e9,0x10220a405c9bbb8041214407,0xe34925c5e50c1e280c41004e8,0x6366a34ee30ad3a8800500449,0x634ca32d23aceb080234004c9,0xc0458cb704e5b2e84a41004e8,0xe0c4a4eb8cc1e629d00441104e9,0x40e3658e6db14ae88a0188428,0x2046ae84aee66496c9c05000509,0xc1e6258e026d35e812000c268,0x100a6068de5d6d2e94a01004e8,0xc004a68c046ed5274661c240004ea,0x120c6ab84aad5ae69042200448,0x12025274e976dd9ca0000507,0x3000384262be52e0b680c2200289,0xa0054ca36e058d2e281211004e9,0x1234025e729e1d26aa6a0c2011842a,0x101e70525850e2ce1656850100820a,0x244a68cc664043769406004309,0x102816c63a56c9308044208509,0x120470f24aa474da6e30982210450a,0x120a4adc464cbe4ec3002b0004c9,0x10561cb466baa6c08822190268,0x10544ace264c2a9ef6882410c309,0x2283e4737c300072804c7,0xe10466854bcb0bb8443300508,0xa226a64f267f72c00004227,0xc244256581cd25216a6808101c26a,0xa0e71f4ede4b000000466,0x125ae150dc5781800002a6,0x20852645834c048635684e210040a,0x82624a22098b21c3a1600001284ab,0x20c24f2f45a1e1d148c20020429,0x127068b438aa181e6476980020830a,0x80618545026e022deda80e00144aa,0xa103f60e3dd0123000486,0x68f771c7a404000024,0x3c146a34cfc584091040a6,0x684e485adeb91b048218c0a7,0x244676c4af719803184066,0x54273670d6d988e008c046,0x54427224ba7644e598230880e8,0x5c20726e6663d98d20004047,0x6aae54c5a788440900a5,0x6c50caba98b58442308046]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords37 : words37.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words38 : List ℕ := [0x26206462e698d98cc0010047,0x626c3a4d4b1f84260900c6,0x446c1c3943cf0408184046,0x3c285aa36cf1984108c0c6,0x1c402e5074b7719821204067,0x722c4a3cbbb58403480106,0x46646036f6bce79c231000c7,0x661e424c74cb4f8c09004107,0x5ce652ebf7a480000085,0x187236dab9679440284106,0x6c483622bd3ed50466088047,0x3024c23af3659c011880e6,0x6acb3b9f88032100c4,0x2c4436585aeb5d8ce1100047,0x266424e96ae7a80000c106,0x34544cd2e3d10142080086,0x1c505af4b7719860184066,0x28721420b6756da00010c0a7,0x5a9e24d8dd690ce000c0e6,0x2e1826b6f1598c8018c086,0x42d61838d3779082104006,0x5a2e74606ccb719c430800c7,0x263836c7711b0c03190086,0x286458be4c216384c208c047,0x5416769c26395788a018c0a7,0x642858a2c33b8443288086,0x4ef6cd434b080b000105,0x6a2a385c9ec54f0446108047,0x246076364b18f1942308c107,0x32a274ddbb88803040c5,0x3a144ae85a98b5844228c107,0x265a504e2ae9358c41304107,0x326e74605a6de7a840080067,0x25743d3153046318c005,0x38465043733b8c24280106,0x16685256a5dd84e0014106,0x40526e6844dd2588830100e7,0x5a30aebab9730c204800e6,0x72354663d18501180045,0x425c6ccedf478887000066,0x3cee21616d946200c0a5,0x34caee721977980210c0a6,0x62ec174b35844320c105,0x627626295f358480384106,0x1a36a43ef460dd84c2108047,0x2a561676a4c75d088308c087,0x265a76506af367a840004107,0x30a4bae9659c002080e5,0x4c6622741ebd6d980400c087,0x6c301ebd36cd8407188086,0x4e3ac56b5d8c84100045,0x266e48cd69431008004106,0x3470582ad0d6db8520180007,0x66b0bcc73788053000c5,0x276c2eb14d840428c085,0x643aca4eb1759403280086,0x38ca741cab498405288086,0x5a6c26524b2ab584433040c7,0x1a44186a64cd498c08008007,0x244c48e930e59c031040e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords38 : words38.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words39 : List ℕ := [0x6a2e5222965149848408c087,0x3aec5a18a35d84a0114106,0x24763cce467371a004004107,0x76504336e4cd8c27100086,0x482e9c6626d95f04c110c067,0x445e38ea41c984291000e6,0x607220cc486d65a0220080e7,0x1c64262c36b52b8400508007,0x34c8df636f0cc21000c5,0x26c859672f8c61208005,0x286e34e6c5638c83180046,0x36224e76529c6add8cc10880c8,0x6816322042d92784620980a7,0x2676483c18c535840520c047,0x3b5a4365230c2318c0c5,0x3054e81cbd258443098046,0x40e45250b53784623800e6,0x5c2820d6cd5b80e30880c6,0x2260325abcece798620840c7,0x40aeb921770c0228c0e5,0x304ade9c754f8c460840a6,0x76446ecee76ba803000086,0x6a1e605adc373f8484184067,0x28266c3ea2dac3844608c047,0x6a64d660e777a860000086,0x48204ee4d9ab0883184086,0x143e76ce9f759803010006,0x5a24642e3620f4bf8c2410c068,0x6c446ececdc30c0a000086,0x4af274bb9f8c022100c5,0x4c3442161e56eef79842088008,0x58301ee0bd3b8063288086,0x3c1470b0c73788043040c6,0x30cb5b62e101031000e5,0x2e6242402771590c8208c007,0x685e4042ca397794241800a7,0x48685af0b91b8c41190046,0x42302026daf34d0c4408c107,0x26b8486adf5588e1088106,0x481e5c2eeccd4b08271040c7,0x347072484651e38902080047,0x626a3aa160d184e010c046,0x24582aceef218c221140c6,0x6cf4464eb3719c03180066,0x3e58146e326a98c98c2508c008,0x665414c4e3478486008066,0x642848b6f5bf1405180086,0x46b856a6cef190440880c6,0x256c2acb55848310c105,0x5e203e421ea925802219c107,0x4230a7285f47006418c0c6,0x701ad452b3258460198066,0x4e6844e2b56594431800e6,0x556b37518ce0180044,0x686cdad039438c64180046,0x24606c98df5d890000c106,0x624e6c5f391f84811900c6,0x4c3864962463b10881208087,0x4632646a44dd4f88670800e7,0x6c44474ebd671009000006]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords39 : words39.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words40 : List ℕ := [0x40daa36d5d0ca200c0e5,0x6ad830a7f398201100a5,0x4622566eedf1a821004066,0x3c263ac83e73358c03304107,0x506456ecb5cf0c63200046,0x306c426226b34d8425208067,0x68605e3442461d27844209c0e8,0x38e06276df1f88a01100c6,0x42301ceeb74d8805208066,0x3828224ef6d6e79842104107,0x22444c2ee6d4a788421140c7,0x1c6c46eab7719c02184066,0x225e5870bcd4db89020040c7,0x6c3aa3291f840029c0e5,0x4ceaaedd6d9862100085,0x1e2e56645c3fa58444094067,0x4e3a5a6b455d8ca4080046,0x246c4e2256f1e520410080c7,0x46e43cf1b794042000c5,0x4a5030def54f8c651000a6,0x623a744e60a15184e108c047,0x28ee434d378406300105,0x6aa29ebf278803020085,0x6e3c52aca125844111c0e6,0x1aa4384eb371900220c066,0x365624d8d56590c00880e6,0x58764360955b04c300c086,0x3aecd0c7438847100005,0x1c585aa2e36790c000c066,0x5a64463ac2d95f04e3100067,0x54509cc8f5370c62188046,0x465264742930b788214800e7,0x6a3876ceb3679c02200066,0x66163058a2e4e38cc008c087,0x2458cebd1ce70c4500c086,0x48e66aec9569200200c106,0x58386ed2a14f886408c0e6,0x4c14604664b16388a2184087,0x346068b2bd7798231800a6,0x762c62ae46a2f19442108067,0x6ab85cc5cf88480800a5,0x5ea274cfdd88c4004105,0x58221a3d715b8ca3008006,0x626c48334d5d84a41800c6,0x744627366967a00108c106,0x7052345c6acb4f8c47080107,0x28e2646ca3679c2010c106,0x344648e963150c6308c106,0x34cb641b4f840710c0a5,0x5cecbae15789201000a5,0x46745664edf1ac21000066,0x147030ac5beb9480184006,0x34a44b6d418c071040e5,0x763a5a1eaecb6104831880e7,0x466032566449bf8449080067,0x6236263c64b14d8825204087,0x542826baeb458c241880a6,0x1840374839719002304106,0x412850a349804708c0e5,0x5a6c6e363ca367982208c0c7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords40 : words40.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words41 : List ℕ := [0x6ceeceebe72c02000005,0x1e46f058a93784423840e6,0x246076ae952188201200c6,0x426236ec1ee0d184e1108047,0x38ee491b69940310c0a5,0x621872cabadcd908c21040a7,0x30501420165bf590a008c007,0x1aec68deb9490c431880a6,0x36686c98cd5d8c83088106,0x224c66c41ee329086218c107,0x70204c3d476d9407004086,0x44761c266e3ae0c38845108048,0x381452a2c36d904308c086,0x24e27642ad4b84261880a6,0x766a3e384edf1f8863090067,0x3a623e3c6448235584a308c108,0x2c1646e46a5d3788622840e7,0x3ca4ecdf5588e2008105,0x58742e503740e79442200067,0x247626463cf367a003008107,0x3aec4e1cbd358404308086,0x70ba5c4b476308860800c6,0x50a0f04fc784480080e5,0x4876a8eb70c51c04100046,0x3a4e5e5a6e9b35884128c087,0x422a68b2d92788611900a6,0x68b0debd2588431100a5,0x6ac62d27a1080119c0a5,0x562a26e47655598900088047,0x4a28446adbf198820800c6,0x4ce6a0e31d8862018065,0x66162064a59b8c00028006,0x62f44e34ad4b84452800a6,0x26f6d6cd5588c3008105,0x1e6640145e6deba421008007,0x4e4056ecb595084220c106,0x301c1a54f26b279040098047,0x4ab67661629f84a20900e6,0x4ad06abb9f88222100c5,0x3470581cc0b72b0422388067,0x16d26276a35d88c0014106,0x263874dae967a440084106,0x6c2c3a949f6b9400194006,0x50c8baf3478c461000e5,0x6a3424561ebf27842309c087,0x321c686aa7e79c000940c6,0x6adcd69d3b888020c005,0x645c34e09b3b846030c086,0x483a761b3973940120c0a6,0x1ed450a5ab8060218005,0x74462a30cfcb84091800a6,0x285c20709ba588200a4046,0x586a6949efa0240000e5,0x5cd31ba580a0020004,0x60724c44a79f84230200e6,0x50281a2ecdc98028184086,0x14a8569fa580400a80c5,0x6c1c62c2b96994421840a6,0x749db7719800190064,0x563c26daad358061388046]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords41 : words41.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words42 : List ℕ := [0x18c527b58003218044,0x4a726418e7a59801018106,0x2cd04aa5c38026110045,0x1ed4eadf2788a00180c5,0x5a3676312b398420580086,0x14a81ef5f7a000090085,0x3eac6ec9eb9806080005,0x2e6426cedf3584622880c6,0x232a9fa7800012c0c4,0x32406e63597194c1080066,0x76c89e956b9802014085,0x367622266f74e7a8000880c7,0x4a723c2cc9c7840a1000e6,0x28a163d9810010c044,0x2268742cc9e598041040e6,0xa2e5a023e9a6c35370422384469,0x4822e6daa89b8841118046,0x52665cca75eda461000086,0x264ee7592f8c62204005,0x3e586a24169fb7042119c067,0x4d64c99b8807010004,0x5c6652a86deba460080086,0x422a2d27a380012200a5,0x5e164c74f79f9821014066,0x2a70a0c7f79804088065,0x64c961f56f79042010407,0x297733b50c005000e4,0x763026a0ab478404210066,0x1af4b89f3b8800314005,0x523e403ca5a180240200c6,0x32649aa5e79800098065,0x34bc9ee93b8c02308105,0x266c4a4e6156f194a2004107,0x34745c3c1e1a144f45042708c049,0x70545e279cf59440018086,0x1c52405d69258c810140e6,0x2e56313bb98020600085,0x14525c7343258c43014106,0x74ae212977980020c0a5,0x1200764e2874df1f8c610904c8,0x14cc1b47498008014085,0x66d41ad647278843018086,0x3a7652626acb558cc3080107,0x265a38486adf558901084107,0x58242c3443155b0083110087,0x68405e3642b96d94232000a7,0x367276c73ce79c050800c6,0x52c0273175904118c005,0x623a766a34d16998801800a7,0x5416279b2380200300a5,0x6620162ef7b99400308086,0x245826363ce9679c22088107,0x225e4666d498a7886101c107,0x4e3a6c22c3d18485088046,0x5a2e2a166ccb3588233040c7,0x54eb27c58c440100a4,0x3076625426b34d8444208067,0x383c6cce4c553388632800e7,0x2a5e4aee35cf8426280106,0x1e662ec4e12784621140e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords42 : words42.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words43 : List ℕ := [0x322a14c0b56d9002288066,0x445624c84c65d510830080e7,0x6858bee3dd8542000045,0x68b24a42b96d98032000a6,0x5a764e3250b52b8461400007,0x145c3e47433780272040c6,0x1ab325e79000198064,0x80c58204c942464e388a200c489,0x12004e3a54ee6ab0df0ca1180509,0x2436cc44dd4180671040e6,0x3066d8a2cf3d0846088046,0xc5470142ac73784233044c8,0x16283c505221a580410a4107,0x1cc05d613780c12080e5,0x5cd36df5a0a0000004,0x74d621296d982018c0a5,0x624226a8a15980a1114046,0x58ac64abc98844280005,0x743826daf371a040088106,0x2a3e20d4c72780440980c6,0x4a267247636794640040c6,0x246c36383ce971a002104107,0x14503a2363558100090106,0x1a2c56eecd498847084006,0x20483fc7e30069004065,0x60462c635f5d8161080106,0x6a464eeccb719c06000106,0x16683e56a5dd84c1014106,0x42565c6ed9bb88c1200086,0x4862e6232ce5944110c0e6,0x74382a5cedf3a4401000a6,0x586c46483abd6994251000a7,0x3a143cf6e1218862094106,0x2a3e235bdd810108c0c5,0x60a401c5937679061184467,0x244676ac965cd788c11080a7,0x34221e64bb9b8800298006,0x205ca8a59b8040124045,0x4254cd65378c442000c5,0x24584eaedddf01021040c6,0x3022dcbea8e380c2188046,0x5c6e2d63a384a01900a5,0x626c364d735d90a3080106,0x18407434f7cb94051040a6,0x22602a14ed9f902009c066,0x247662462edddf05011040c7,0x42202a683027d98481114047,0x4a3858becf43804a080046,0x1e542b59a780a0194085,0x4828baee595784e12000a6,0x3c5037c76790242000c5,0x62f6236567a04000c0c5,0x3864244f4543840a084046,0x5ea02943258043194105,0x2e401537b5800148c0c5,0x3244406addbb88822800c6,0x30585447156380c308c086,0x4a7226634d1f84640140c6,0x326e4676ceb52b0c03380067,0x36723cecd3358c622800c6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords43 : words43.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words44 : List ℕ := [0x22564c2a165ddb81210880c7,0x54661e37755190a0184046,0x326e401ac9cd8409088066,0x62ba4b3597004328c105,0x1a2c567464cd498c27084007,0x526648b6d1759482100086,0x2048cf6b518c85004045,0x2e465a22f7f1a021088066,0x60406a42c5a784270100a6,0x3c284737f190042800c5,0x64403f49eb9408000005,0x34585c703cdf5b85220800c7,0x3c56284749bf002b080086,0x763aa9353384006000e5,0x50aea84dc98048180085,0x64bace9b35880230c085,0x20e4c3226ecead59081088508,0x26c2baad2380022980a5,0x3a6c162650c7438447088007,0x46225a671ba70c21020006,0x1e425640523fa58046014067,0x4652602aa7a180411200c6,0x66165cbcc73784452040c6,0x52161e5cf5f7a060008006,0x226854cc48776fa0420040e7,0x224c322acfdd8085184106,0x182a506e6cb7358c20404047,0x62ce615f5d8181000105,0x48b6b89d2b800240c005,0x74dc989d3b8840214005,0x3a4e6c20949ac78405098067,0x48e26c2cb93384224800e6,0x325652d0e14981040800e6,0x396d55338c603800e4,0x38dae06cdf4308c31000c6,0x2c1874c446212788020a00a7,0x7422602a52dd7794c0084087,0x20662b6dc79404184065,0x58743e98b75d84a2188046,0x56441535cf802520c105,0x58221c6ebbc38824208006,0x50b0cf216b0c4310c045,0x4eb6d6b9679042280105,0x24c6363cf3679c03088106,0x772161659c6000c0e4,0x2636623f1f6b9023090006,0x6e281b49cd840808c085,0x7016481b5b398461210086,0x4a263263617190c1084106,0x4622f13d779c04008085,0x38bc626ce967a421100106,0x6543233b8c0320c0c4,0x6a584b3bd584a3200105,0x34544664321bbb8421310007,0x81c0e4adceb4f8c460044a7,0x30f052a7f59440110085,0x1a2c6c567227b58820294047,0x3e5016b7352f0021488066,0x5c501eeaf33b9440208106,0x1cee39553784603880e5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords44 : words44.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words45 : List ℕ := [0x2816262177478c040940e6,0x2a66a09da588000a8065,0x626a5aa2d5518540008046,0x76622435696fa0201840e6,0x2a3e4727a180040a00c5,0x3ae974f6dd9c80100105,0x265c1eb6bf75902310c086,0x1cc03569278c011980e5,0x543070441cf5279021098047,0x64b13beb9800380084,0x70484ca2e31d8463018066,0x1652283ca1a580220a4106,0x46385640e7eda023080066,0x34e03f272f802330c005,0x247436c4dd4184661040e6,0x6a1e40525c24373f8445188068,0x263c30bae13380614040e6,0x70543a3d5b598503080086,0x5c3c182e66c5258824094047,0x6e1c282ab5b784005840c6,0x266c644874df5590e1004107,0x195cf7a3904001c0a4,0x1c2c4327cd8007094085,0x6c3a625d613384e02800e6,0x163e406339218062194106,0x28146844a59f84020a40e6,0x2eb9b13b8000680084,0x36c8352f3f8005400065,0x16522c4327a300230a0106,0x5028681ce3b584a0288046,0x263c6a466cf367a802004107,0x563aa414d91f808011c066,0x36bcf6c77198051000c5,0x22d8436f3b8c232080c5,0x5cd2ca77eba081000085,0x669638f7af9800304005,0x1c2ea937b500006040e5,0x7016201d3d258403024006,0x7240442aa7b58402310106,0x5466d6d9a788e0010045,0x1ec45652a92580611980e6,0x4230cb613b8064300105,0x429dcdb70006190064,0x504448c74eab8028200006,0x742e4c372d5d8481380046,0x7020be56a9258441198106,0x1a442a52b9c98045284086,0x48bad8eff31c421000e5,0x38504618a1bb8021298106,0x462420d652ed290c6118c0e7,0x2e5ec44025dd80c20900c6,0x3c265a1836e7598ca1108087,0x164e526339218081194106,0x3a4ecc6f6aa194030900c6,0x1c442b39c98005384085,0x26e23a422a597390811080a7,0x6058161c2edd3780a03080e7,0x3e2c66e320c78865088066,0x763a24582934d784a03040a7,0x34cc2cb7ef90014000e5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords45 : words45.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words46 : List ℕ := [0x346622d29b2784400a4086,0x32d26226d96790a0108066,0x1ee614a59b8400030005,0x54166b77cb9c240040a5,0x62183ad4b94580642840a6,0x3c6420aa68616d98610880a7,0x232eddbb808030c0c4,0x3aced6e5358c423000c5,0x44e11fa780620200e4,0x3c50233b9f802121c0c5,0x5646eef7f1a822000065,0x2460266c33312b0420488067,0x66d6b0b95b88c02800c5,0x621a3a2630b96990203080a7,0x3a5e76d09f6b986008c006,0x3c181452d9c980c5008086,0x3e661ec463b98482208086,0x1e7040acb93784024840e6,0x74de14c99d8824018065,0x1aac52c9b98044288085,0x4ca463735d8ce2004105,0x2a3e6f37b58c014800c5,0x54186644a5ef94220140e6,0x721634b2d16384e02040a6,0x38603c68b21d49882510c0e7,0xa001e4a36f6c34d08071044c8,0x521c7043393784233840c6,0x62476cdf5d89030000c5,0x2a3e6927b58c01290105,0x5a36761b15358420298086,0x386043d3779084080005,0x1ad834a7e990201180a5,0x62a638ee6967a040104106,0x28181430b3a580003980e6,0x54401c702ecb2584241140e7,0x5824322c64e3719880104067,0x265a4a4856e16790c2004107,0x701e3e483ce1378464204107,0x1a3c2c64c9cd8809084086,0x4e60749576a1902101c106,0x303e7527f39c010900a5,0x4a322e281c35bb80015840c7,0x246c383644af679402284067,0x613d2177906300c0a4,0x8281a62c89ecd804608c488,0x2e744c1622dd6d946108c087,0x46605a273f43804800c006,0x66542a1aec5b398880288087,0x6440352bed9401380005,0x38646a42f3f7a8020800a6,0x28d0236367908010c105,0x1c2c62b6f1398c40384086,0x242256cee5719c420080c6,0x34585cbc9737806228c106,0x6e50402aa1a584211200c6,0x5c146cce1c57e109010080a7,0x6ac26014b15b88a1188006,0x34601e2b33779020384066,0xe0650642a76cf358c23280448,0x265074ceb37198221840c6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords46 : words46.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words47 : List ℕ := [0x1c2c52b7352b0040504066,0x569535db80c020c0c4,0x665e5450a5af8480210006,0x685444344c1eaaa78422198108,0x6826ec6443d98c84008046,0xc002860227048441ce384a208c44a,0x46745640f7f1a423000066,0x214f75518c8300c044,0x1c52326939498c242040e6,0x26f66e42d96998620080a6,0x70545e473d6d9446000086,0x4016641c50b53784413880e7,0x766162a16594a000c0e5,0x24462ececb7190061040c6,0x224c1ab0d527806111c046,0x58384af6c3cf0829080046,0x301c6b4fcb8c080840a5,0x42542ee4d93b8881300006,0x4c383a9ab71f8001318066,0x52dcb275eda080080005,0x2a164eeccb358805284106,0x23a4c24620c88eab30821204a69,0x7248ec1ef5519482008046,0x34424c44cfef90080800e6,0x52166aa2dd77988000c086,0x6a60371de79420190065,0x205e32291b2580202200a6,0x6e323e9625c38406094006,0x72761cbab9438804288046,0x501ec4403beb9022208006,0x1ef72ee14b0c631080e5,0x70525498a3278460024106,0x461c24634b7190640080c6,0x2a56161eb9f7902028c086,0x38e45f63558540100105,0x14646abe21cf8c05014106,0x4eba2c749521880211c106,0x83e0e3234f2296384813004a8,0x42705694d95b8521008006,0x2ce4d2a349884410c0e5,0x344666326eab779c01280067,0x22de2c9fa780201280e5,0x56466064c9bf8849000066,0x5c6422dee3ad04e01880a6,0x50124e48472aa180251104c8,0x6e3267259b90000a0005,0x34227270e3d18d00084046,0x264e5a3c2ef1598ca2104087,0x676eedebb400000084,0x481e4260babd450048104047,0x50261c483af5699c211080a7,0x349b73a7900011c0a4,0x5ef4e85ddb8d400000c5,0x2e401e5f31258061214066,0x286e4525c38407090045,0x5c2670ad75371420304046,0x3ede64b5e388a2200085,0x483474dab33f8845200066,0x24b6c4d56f90621080e5,0x100446165cf7d790c10044a7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords47 : words47.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words48 : List ℕ := [0x46383256a6ecf198411080c7,0x2258367662dd4184c40840e7,0x303e545f634780e5080066,0x3ede473d49802c000005,0x5ce145e381240000a4,0x182c5f27b58060294105,0x56cd279f80430200c4,0x72a2589fa788400240e5,0x5a1c24eacb67982300c0c6,0x265ad04d69430c66004106,0x445629259f80211a00e5,0x2e18513bb58060484085,0x1ee614edeba400010005,0x20524814c0e35900e300c067,0x62264e44c7e79027004066,0x6c4448241eb9ab040238c087,0x50761461495785030040a6,0x66aa3d5bd908e3080005,0x26f65331759460188005,0x2a1642dcd95b8122084006,0x602218449fa780220280e6,0x264e0c3a5a4075458c260844a9,0x72405eb4d16385211000a6,0x50146ccf22c3882700c046,0x2c3e4034a7d780821900a6,0x1e704c16229b27840102c087,0x264e6c3f1f6b9404010006,0x583448e2f3659c620800e6,0x64264062b6236794410900c7,0x244c5ad49b4b80850100a6,0x2a526137dd8100280105,0x344c56a932f790413000a6,0x4622241b67278c01024086,0x54162044e5a590220180e6,0x42e61727a30402028105,0x624e6c315f478485180066,0x224c2030cfe590051080e6,0x266e76d6e1679ca0004106,0x50646c98b7358c20388046,0x5c387058c1b784642800e6,0x64143eac6bc99406084086,0x365a98ddd98140088045,0x1e64523044ab258422214067,0x24f6aacb558883108105,0x6248a09dcd8026018065,0x3a5a763e3cf3359023280107,0xe0232706143278463090507,0x5a6c643a3ccd2188250900c7,0x4ce6434b4f840c000105,0x46241c326344e79063088067,0x154369258c0301c104,0x44b2d4eb278c421100a5,0x48541cb6cdbd0028108086,0x4aee3654eb6da0420800a6,0x5a4676f4df5d91010000c6,0x54a59b4b804401c0a4,0x6e323125ab8400410005,0x48e2acb3b900424800e5,0x5a3238cef11b8c22190006,0x525e6ae0dd7798e0000086]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords48 : words48.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words49 : List ℕ := [0x4ed0e2a31f808201c0e5,0x74d2dd22f798a0008085,0x244e387644af679403204067,0x52bcc037b580434000c5,0x26ceaef1598c82108085,0x2046604864e33f8886004067,0x761c24363d34f394031880a7,0x4e5addf5450cc4000045,0x245a4e383cf3679c23084107,0x6276244d735d90a3004106,0x48246c7058e96fa4410040e7,0x3a144ee4b16b9802204086,0x20e6422aa9258401298106,0x3258ec40e37194a2080066,0x24b6383ce9679c02108106,0x62b6449fcd8046090065,0x421868b2d12588611140a6,0x52165cca6bf7a061004086,0x16403e56a5dd80c2014106,0x62b29c26153580403140c6,0x4a285e70b0aea588212900c7,0x145e36ee6cead594a0104107,0x50ee2163e1052000c0a5,0x224c50f6cf438848004046,0x76445a3a4d64c38c28080007,0x42741e5460b75184e1184047,0x3454f246279b84410a0046,0x763ae15d3384c03000e5,0x726aac3227e79c00110106,0x3c506925f19c21010105,0x1a507096b747882418c066,0x20c44874a93b8802388106,0x1ab8d6e75b8cc0108005,0x6ea82aa5a188001a00c5,0x3e2050543ae34780a5104067,0x344c50e44fd784c50800a6,0x625e2696b1478044190066,0x4c526064c3f79845000006,0x2a16561ca7b5802029c086,0x6ebf49f59807000084,0x80c445af014ceeb9443008408,0x564434d4955b80e110c0c6,0x4a309432eb4f8c052040a6,0x586c263c463ac2e994241040a8,0x38221f2bf79000290005,0x2cb91fb780004900e4,0x422a5173a590610900a5,0x48f66866eb519c82000046,0x24baacdd3380604080e5,0x243a484630a95780823040a7,0x301c3963e990802040a5,0x245a766018cb67944300c107,0x34cc44a7c180071100e5,0x1ac41ea7cd8005020085,0x6a60653ba190202100c5,0x224438501449c180290880e7,0x221e605c5abfe300e4008067,0x4dd6499d8028010064,0x22b22addcf8084188105,0x344224776965a8010840e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords49 : words49.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words50 : List ℕ := [0x2b22c99d8004198064,0x4218681ed9a7848101c046,0x18a159a78080024044,0x1e3044dae34d80a6084066,0x46e015316380a218c085,0x3c564267595b8d02000006,0x383c6068de1d49884508c0e7,0x6c3a4e29353384015800e6,0x504a3e21754f8c2600c0a6,0x60242c4b63679083084106,0x26ec282ebf358403388086,0x624e765933679481180066,0x1c2c66de63b988a0284086,0x486662acb93384414800e6,0x744656292177942118c0a6,0x462ea2563fc98029104066,0x6832221642b97794022080a7,0x1a763c2c28b7358401504047,0x44289ce3b58081308045,0x1c4434e0bd3b8044304086,0x34c664bb9b8801310005,0x62b6b9212d004040c0a5,0x345468484c1ba784220a0047,0x54a6baeb458c441080a5,0x62b69cf1398c40308085,0x4c583a63695d8d01080106,0x2256684c42ad2784231940a7,0x3a4816625cd92f80c1284007,0x1a3e5652b9c98065204086,0x389d3bc3800430c004,0x58b0384f4ac38049100046,0x4c5e609e9b278061024086,0x3c18b1473b8004388005,0x24876265c0616c4c7842700c469,0x481e362464d92b8861288007,0x2a625e5b5d598180080086,0x224c366d5d418c650840e6,0x22582c1ac2e6a7882209c047,0x2a3e2935b78001600105,0x24603adf429d8082114066,0x802522c6ec8b6f59822180408,0x4c22649643f79805008006,0x7438364e9df19402110066,0x7226da6e359b8820218046,0x5e322a4230a9258021390107,0x244c2aecef2194011140c6,0x56a6dae17190e0008105,0x60221644e5c990260080e6,0x265a761460c5438467008047,0x6a529822d14984a400c086,0x6843a5d18484010044,0x104c3a6a0c809b5b046108ca88,0x2a163c64edb59801284086,0x7494d6b15b88c0188005,0x26503a4830f5699c211840a7,0x483676706144ef98630800e7,0x38264c5ef2631f84a10940c7,0x2c1c503d37358023404046,0x5aaaf6a35d88c010c0c5,0x4ae82eb5bb84025000c5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords50 : words50.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words51 : List ℕ := [0x483ad9194b806510c0a5,0x2a183c3e50c7498049084007,0x36265c6e6c4298d988a208c048,0x5c2834eab33b88205000c6,0x46242ee95d7718611040e6,0xc48005a324ebf759026080408,0x685e404434d16385021000a7,0x225842e6ad278822194046,0x40162ea350c980451100e6,0x3c5c2030702a2d258421294048,0x1a6a349c27f394001180a6,0x68564e34cc776fa0221000e7,0x325ae359679100080065,0x62da44c7e79066000065,0x2e1e5c98bf25804309c006,0x483a9b3973900128c0a5,0x5f475de301430000c4,0x264ee42edf3584623040c6,0x24386cbcdf5588e2084106,0x2460685ac3d184e4004046,0x6143eac7447498409084488,0x6ae0951ef79840014085,0x2a1635b7e50c004840c5,0x64674077f5b001000005,0x60166a21776fa0200100e6,0x6a951fb7880021c0c4,0x46225640edf1a023004066,0x421e6628aa37598481304047,0xe0a405a6af7e7a821000467,0x30b963e990802800a4,0x421a44b2b94f80072840a6,0x425c3240f7cd9027080066,0x5e145242c7ed9046004066,0x5cb4a2cf1b8043118045,0x1c4427e7759c01014085,0x58741fe92790200200e5,0x5448f537518ca2180045,0x5e6a96f79f9820018065,0x2a527325dd8ca0090105,0x22582d43a78024194045,0x503c189ca125802102c046,0x3c5c2a34d2e0f790a1180087,0x182c5f25dd80e0094105,0x63c5c28200a77cd9025084488,0x7434496cd34b0c660800c6,0x4ce036f698dd88a2108106,0x544ab29675779c221040a6,0x26643aaae9359000404106,0x4ca432f2635d84e21040c6,0x502844675b6b9c81080086,0x50147349c78c280040e5,0x58444c14afc98026208006,0x72321c16352ea784003180e7,0x5a324eb8b12b8022500006,0x6276484d695d90a4000106,0x564d9fed9024010064,0x6a42385c1477f3a4210840a7,0x16be6aa1a78801028105,0x365466daf55194e0080046,0x561a2d27b58020394045]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords51 : words51.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words52 : List ℕ := [0x3d614945806a0000a4,0x2a745e4751498487080086,0x46326a313d3b8404400006,0x626cc71521882301c0c5,0x3c54ee2330bb844130c106,0x426260b766d188e1180046,0x24602acb769f88231140c6,0x6ae22d494b88271800a5,0x265a24386af371a420088107,0x503c24bae91f8c211180e6,0x3a4c6c5a6f6aa198210900c7,0x36ce18d9dd8101108045,0x662016473d779406008086,0x28404a211b2580020a80a6,0x22446063535d81610040c6,0x475d3f6380e6000084,0x36a64a173cb58003310106,0x3c2a6e54a5c584450900a6,0x5359274380c400c004,0x24ecdf43290863188105,0x554b6d478c670000e4,0x2268383c9fbb84022940c6,0xa40865937679062180466,0x2e1e5cd6d93b80e0284006,0x54bd6da390430100a4,0x173ca1a5800202c104,0x402e166e50b53784414040e7,0x4c5e6031272f804138c006,0x34464b9977900508c0a5,0x3ca33b9f800221c0c4,0x2c3e586b375d8ca1200046,0x246a42daad4b84461840a6,0x1a443c64c9cd880a004086,0x58245066d2e33308e0184067,0x3cd030f3a590221100a5,0x244c76aaf35d9481104106,0x6620146ee3d98d00008086,0x76ce3a154743080708c086,0x703058aa223d5b84c3104007,0x5e14323cd5a580a2094106,0x46a23af6d0c38846104006,0x291d3537800050c0e4,0x442c70d2af258841210066,0x5ca85b2b598120200085,0x2028f0d9e38900104045,0x6a241ec0bfb7040618c066,0x6276245f391f84801940c6,0x1a3e2e34cbcf80091840a6,0x3054506ebbeb9840280086,0x48f69ab34d8806188065,0x50cee2a147808600c0e5,0x4820769cab39880138c086,0x466e22502c49ab8425284007,0x5c20473b9b8023214005,0x48b694d92f8062308005,0x42705eba47f79445080066,0x46221e5c9bbb8041218006,0x5e203e39435b80a41840c6,0x6a585327a184800200c5,0x24384adaad438046204046]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords52 : words52.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words53 : List ℕ := [0x264e361454f5458c450880a7,0x303e22b2a79900011a40a6,0x152ec9d9808410c084,0x4a6e204317258404020106,0x5e444c6acfdd88a6000106,0x182a2c50e4212584401200a7,0x305c6e4a2c3bf59421300087,0x4c16386a6e9b498c05090087,0x663a631ee14b04c3088106,0x3454485856e53b8c812800c7,0x77615d338cc02000e4,0x12364e066e98314d8805204488,0x425666e827d98ca1010046,0x42f0295f258462190105,0x355f631d80c0190064,0x38e014529b498064110086,0x206046709ba78821024046,0x7662485d2341848500c0e6,0x762ce04c26cac38427108047,0x401664d0b7b508413840e6,0x3ce935bb8c02400104,0x56a2b4ad2780402980a5,0xc006e44de9925844201c4a7,0x5c3c1e2e1a76b6cd8825188088,0x20325cbca59700420a0106,0x246a3ae930e5a0002040e6,0x4e5a74ac364b719824100107,0xa462e0622e7f7a001088467,0x38a29cf1638c80110085,0x22dec2a96d90421880a5,0x604c1844a79f80230240e6,0x1b64c9cd880800c084,0x385c4c485a9b69906208c0a7,0x42705f259d8461020065,0x3cee54c5a584460100a5,0x684866dad1eb18c1000046,0x4a142030c7cf80091080e6,0x58d533a780a02100e4,0x426a704822ad278802198047,0x4a443854f49ebb8842288107,0x40529844b94980471840e6,0x6224364cbe695d8ca3084107,0x5ef218a5dd84c0018105,0x2c1833b52780004140e5,0x4c22705cf7af9441204006,0x4660566ef1f7a841000066,0x22d563d18160008044,0x6a9894b15b8880190005,0x205e6861516385600040a6,0x30b941b780044800e4,0x6834f0e3d18d00100045,0x1ebd4ded9007008084,0x4826703622ab1d840121c067,0x43395f5b80e31800c4,0x16e2526ccb358843208106,0x1aead338c98864108005,0x366298b5d180c0288045,0x1b52b5a7804021c084,0x624e2674b8bf1f0824110007,0x563266b0a9258820310106]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords53 : words53.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words54 : List ℕ := [0x5c30426e6af33b9821280107,0x66c85b1b39886120c085,0x4a5e3858c9c180690800e6,0x5e3e226acfdd88a5004106,0x58341ecb52cf80670880e6,0x8101c2264c9ab8804208407,0x182e50beb7358042404046,0x321c521ac9cd802808c066,0x2c1a4456b4e6a78841194047,0x301a20533d258063098006,0x6eb4e09b3b884030c085,0x5e9663591f8100014065,0x724a165cb0aaa58441214107,0x5f24ecc36514630080c5,0x3adae4b51b8840290005,0x1a562c4771278c23094086,0x30424b47cf800c0800e5,0x744c5f6d9f9461010065,0x5c3474d6d37798c0080006,0x6a4c1eeedf779c61008066,0x501422f441c9842800c0e6,0x6a58155ba184a001c0c5,0x14dbb1759080188004,0x48bad92b330062400065,0x2448603a5cd31b80c1094007,0x3ad0ce9f75904210c005,0x2e3c26b6e7598c81188086,0x40aea35d6d0c6210c0e5,0xc660a3acebd598485100487,0x58222c14dbc380a408c006,0x6e4034a21bbb8401314006,0x5822721cc3a7842401c046,0x365cdadee11b012008c0a6,0x2a5226f6e1218880098106,0x4a72502ef1a594211100c6,0x3c1a30e44fa384051140a6,0x1adf259f8060028064,0x564426dae17190c1008106,0x685616391d4984241900e6,0x68de9b3949084318c0a5,0x367224626ae567a8200840c7,0x643224cee71b9002098006,0x2850584c30a16380c118c047,0x2c3e6c22e3dd8501088046,0xe32045426f6c34d0826088508,0x3ca81ef7cd9006088085,0x744c2e514fa1046508c0a6,0x6a243b164b1f84031980c6,0x145e6cce9f6b9822010006,0x58cb49c1804b0000e4,0x6cbade4296c78826108066,0x14383e74dba188810940c6,0x2af020a59d8400128065,0x26baacb53380005880e5,0x24346c4e4b534304670840c7,0x60164642a7c580270140a6,0x382414491b6990030940a6,0x6832162aa7b58400394106,0x6ab7e567a4002000c4,0xa0e5952642b498484180467]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords54 : words54.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words55 : List ℕ := [0x48f024529b398442210086,0x20486c625e5a616f94c10040e8,0x502840aea349802618c0e6,0x4e3a764539438408200046,0x3aecc74b4308091000c5,0x4c70609e9b278441024086,0x304226bae9478c051880e6,0x2a18661eb9ed940028c086,0x2a6616209da584000ac066,0x4e3a764ab59b8403290046,0x74242e492d4b84072040a6,0x5694be259f80410280c5,0x382243bf5b8087084005,0x3c284ef6a371980308c106,0x4476634d9f8465010065,0x246a3c6e76e971ac01004107,0x2f22f7f1a000188064,0x2f5937679060300064,0x3b623ce9358c22380105,0x5652147040b1258442194067,0x503e6434d7cf84a51000a6,0x3a485a20541a94c78045094068,0x58741c6226b371944018c067,0x48a651615781420040a5,0x2ee2a767590ca010c005,0x6826da7659c388a4008046,0x1ed2d8cb4f80870080e5,0x1a505f49c78088004065,0x5c1e5042754f450c47004047,0x50b834e9e390c01800a5,0x5a3676313d4d8427200086,0x4aee1d6149846600c0e5,0x481ef6a956cd0844188106,0x22381fab6d9000214065,0x2ecb35bb80035000c4,0x4824e0e6c53d0847008046,0x1c4056645071a59441014067,0x225876563add4184a41040e7,0x5e4416436f258c240140c6,0x326e723cb5bb88024800c6,0x481e6cc4af4d8807184066,0x1c524629353780215040e6,0x2e4035df2780612900c5,0xe320626ecf1e11860088507,0x1c444339bb8004404085,0x2e185d4ded9064084085,0x4254664b4d5b84a70000c6,0x6cbab3352b0800580065,0x34d474649b3b8c2030c086,0x4a645eb49b4f844510c0a6,0x28c0216b779c0110c0a5,0x5c42282eedcd9025180086,0x305c2c6ecde388a4100086,0x6c62b54b4184471800e5,0x6c62a91fa3044019c0e5,0x486224202ebf398024308087,0x461e225cedab9041208006,0x24385abcf3719c42084106,0x6a2a465cf3f7a4410800a6,0x38ee4f211b840311c045]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords55 : words55.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words56 : List ℕ := [0x6c3a244452bd358444284087,0x22723443653b90032840c6,0x5e9643395b80c31840c5,0x74421ee0d13b84a1208086,0x2258323cd5bb80a2284106,0x4a50326acfe79825080106,0x263a4e5c30f3478c251840e7,0x6a605f1ff79480010065,0x38b15bab8080480004,0x2460366c685d9b88a0094047,0x461c602aa7a180211240c6,0x1e94c0259b8001030005,0x1e346aeedf77a060084066,0x266c5a3c2d56b58461384047,0x264ec73f43800c004005,0x74243626e79d940009c066,0x3c18d335779061188005,0x3c9422f2d4f7984200c0a6,0x627636474b6794260800c6,0x20e34d9d8064018064,0x6a60564c52dd7794e1000087,0x3c1862595be70d01004006,0x24c4e2d56f90a20080e5,0x69434d278c06010104,0x2ab35da580802900c4,0x182a4034cbed90051840a6,0x2a5696389f779040190006,0x3c1a14372d358001508046,0x264e6259712f8c81204006,0x449c225ce16381220080a6,0x5a362e243d67590c83104007,0x303e54372b478025380066,0x24604a9476aa9f88221180c7,0x1c2c5d75bb9060284085,0x6c4e361a2ef1399001384087,0x5a3624312b398020584086,0x76c85d2341886500c0e5,0x62b66939719c40200105,0x36a6686f6ae7a8001040c6,0x365a7618d9dd8520088046,0x38d043693b8c23300105,0x6046283ca1bb8023290106,0x321c401af1a5900109c066,0x5ce177d791200000a4,0x442c2f25f19001210065,0x74184c245d52f794a1008087,0x203630cd63650c631840c6,0x5c303ede2fa58042290006,0x3676ad3d358803400045,0x3c2a6461494584680800a6,0x1c326c48a65414eb9422090008,0x1ceaa29549880401c085,0x50be98b7358042388045,0x62183664ec3f358c23284087,0x44e15b52dd01620000e5,0x342058951ce380c0098086,0x30e163cb80e41000a4,0x763e205426ab47842518c067,0x34384863333f8065280066,0x24384ebcdf1f80640940c6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords56 : words56.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words57 : List ℕ := [0x243ad830bd6990232040a6,0x301c72deb96388c02040a6,0x3c5067e1379081200105,0x24b0babd7390032080a5,0x5aeace9521884201c0c5,0x593bdcaf80a0400004,0x2a163c6ed9c98885084086,0x3a5226bce1218082098106,0x3c5c561eedcd9045008086,0x76624e55236f948100c0e6,0x3c56d359498105000005,0x4a28226adbe798810840c6,0x52165149f59084004085,0x502c2648422eb6cd8026284088,0x5e1652429da58042024066,0x62f6484aad358443380046,0x524c1c6c4438cec38428104008,0x622e3ab0b97390204000a6,0x6e2e1a2c56cd498447104007,0x3cdf4fb58066200104,0x46226015316380a1190086,0x30546c4d272f842328c006,0x5e66c2a59d8822020065,0x44764e505abd358465200047,0x54c82c2aa327804119c106,0x644a1b3bb5840140c085,0x4a68381eb0f4bb8c013880c7,0x1a763a5a4816b335042138c068,0x6c1cce682443b9080518c047,0x28d6d035bb8060500105,0x20702b1da584001a4065,0x22587662de556f94e00040e7,0x70545e38db9b84c0110006,0x1a2a307622d527846011c047,0x649bb53b8800390004,0x48e258e6696fa0620000e6,0x6a58335dbb84a03800c5,0x22444c2addcf8086104106,0x643258ac49ab8444300006,0x72d650c9c788680000e5,0xe1276483274d5950c8108c508,0x28ee6abba18c00310105,0x6c3a261a42a92384022180a7,0x384a6a2e1824313b8401488088,0x313d53258063190004,0x4854366c64bf6b9c24080087,0x38c656cff19045100105,0x3c1ea830a33b80013940c6,0x5cb4ead33788a03000c5,0x584ebaf42165942210c0e6,0x24583ccedf1f80840140c6,0x26bad6ad358040488045,0x441c2f71a59001194065,0x6cb4463abd7398041800a6,0x50443b9f75902120c005,0x60c63cbba18043210105,0x724e44156335846220c106,0x5d2b47779063180084,0x562a32b4ad2780204100a6,0x5c146157f791000040a5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords57 : words57.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words58 : List ℕ := [0x763ad5236f946010c0e5,0x4eec21391b840219c045,0x6a581ed4cb3b84632080c6,0xe12686c98ddcd0c83008507,0x5cca5b1b4d80a500c085,0x44507096af258821198066,0x1ef0aacb2588031180c5,0x1c2c3d3bb58003484085,0x6ab73f9f8804190064,0x3822715b9b8c80094005,0x72d4434d278826010105,0x3a5e6ece9b35882228c086,0x3ecc38dbc38087100005,0x30425026ceaecd8027188087,0x44d4a6dadeeb0cc20080a6,0x3e2c323ae4b5630861380067,0x6a344c561ebf278424098087,0x4c74162ea45d779461108087,0x6c62a9353384405000e5,0x421e665f29258461194106,0x42d125f390620100a4,0x4e5aeb21518cc100c045,0x1c6e2e3e42df258463094067,0x603826f6c5438827088046,0x2a164b5bb580832840c5,0x315b3d4d8067180084,0x54703056a7d984e0090046,0x1a44649849cd8809008086,0x4b43532580660100c4,0x30706127b384602900e5,0x6e326775f7b000080005,0x204a4250cfc7804a0040e6,0x3c284edadf3580a3280106,0x18422151a58081020045,0x303e5414f5db90a1088006,0x626c3a4d29218423210106,0x1c4052565025f19061014067,0x80c6c501ee0b73d0463188448,0x5c2868dee3d909400800a6,0x74224246151eed9402018087,0x526e5e3c18d94984a5008007,0x2032d1616381401040a5,0x3a5e4e9cdd6b9082088086,0x5e3e3242c861278084090107,0x4c603a43a71d0025098006,0x2c3ecac3a58008090045,0x4a20367058e2c184850842e8,0x2274722ca79f88001240e6,0x54164244efa590230140e6,0x24585abce7f31c62004106,0x366826bcc77194050880c6,0x5eba636f358ca02800c5,0x36486c556b5190e1080046,0x3e142c6ec9eb9805084086,0x3a145abcf3358c42284106,0x2032d1754f8c641040a5,0x527034a2a79b0420124086,0x74ef3ba194002100c4,0x149d43a58004024004,0x266e365624444d5584a4088108]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords58 : words58.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words59 : List ℕ := [0x422e3969eda0012000a5,0x184070b0a3278801120106,0x3a6c165a1cdd6b948008c087,0x349ce0956380c0114085,0x1a562c64cdc98828084086,0x3460204856ef3b8c612840c7,0x3054506ecde388c4080086,0x5632175da580a009c105,0x1cbd49cd800b008084,0x6e3224ceb12b8402408006,0x18e034a7c580241180a5,0x222601270c2a69d882201c468,0x34221e64edab9800288006,0x2d4ae3b58082380044,0x586a2165cf942400c0e5,0x4e242c366adf5d88e1104107,0x24c081636da506a9f8841114469,0x3c26362a48d55980e3104047,0x29635f3580c0380104,0x1e305052403c73258c420940e8,0x6276244b61719483004106,0x6c622644564c969f844301c068,0x2e4056a767590ca108c006,0x164c2c6ab7dd8881284106,0x2e404d5db780842800c5,0x6aa2205ea96d98401880a6,0x1e4654eacb3b88442040c6,0x2a705cd6d95b8560080006,0x4a6e20434d4f840b004106,0x5a36bf3d358026300085,0x3527531b806019c004,0x66346a6014b3779820208067,0x20ab77c79004188064,0xa08526e4b552584830104e7,0x24606caecb6798231040c6,0x4b18b5bb8003408104,0x1ad66a6ecd498c27008006,0x265a38766a97218c200a0107,0x285c211ba580200ac045,0x1a3e303c28b7358002504047,0x264e6c6468359b8c01214047,0x5838332c49ab0024400066,0x52bd35f79043200084,0x44ded4b96381021800a5,0x24ecbcb37198021880c5,0x4a502274cff19825004106,0x56684727e794230100c5,0x36266266be9ac7882608c067,0x22605ed4d16381800040a6,0x289aecb7358800488045,0x30446614ebdb9481088006,0x2ed222f1eda020108065,0x46226a2b5d779461184086,0x56445dcd4f80a8000105,0x1aac4771278c03098085,0x14706e4361378863204106,0x503c41a125802501c0e5,0x6a6036ece571a8201000c6,0x286e2159e3850008c045,0x38ee212d63848028c0a5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords59 : words59.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words60 : List ℕ := [0x26764a4856cd5584c5004107,0x624eb9336790223000c5,0x1ebf27f59003018084,0x20b629596380e02080a5,0x28a6635f3580c0304105,0x6096775d338ca02040e5,0x1ebbd16b9060208084,0x6e123ac2e9d914621004a7,0x4274203c38d3779462104007,0x5014691fa58c200240e5,0x625a6c4b616794a3000106,0x544034f49537882130c106,0x2a3e26dae12180a1098106,0x3c1856473f49802b004006,0x543470229ba784200a8046,0x3c741434f7e9a4011040a6,0x125a0c24206ecd1b8823018408,0x521e3214eaa0ed9820094067,0x3c6e6925f1a001010105,0x384a4c56baecd588c2180107,0x2a183c705cd95b8521084007,0x3c502371db90a100c0c5,0x5e323e74d5a788a1090106,0x2e9535f7900030c084,0x626c485f615d8561000106,0x26646cf4f371b000004106,0x4e9630a4754b8c061080a6,0x4b174325800601c104,0x30422925b380014100e5,0x5a4e26713d598ca4004086,0x28404a56a5f19042090106,0x4a68642eb5bb88015000c6,0x1e403050bbf59041284006,0x6038165cd7ed90e00840a6,0x603440431537802428c106,0x6c3a5a39553384804000e6,0x301ccaf0e0e388c2088046,0x3cc737f190052000c4,0x20e83cf04d5b88850080c6,0x724cb4322c43278405190107,0x5d74a05f5b89400040c5,0x22385e5cd6196d90800900a7,0x7259e3dd8580000044,0x4a225074dbf198a10040c6,0x5c306474a0693b9820284107,0x286e20709ba58c000a4046,0x245a386c44af719422204067,0x42682a1ed1a58481098046,0x626ccb1735882320c105,0x42e8ded92788a20100a5,0x242250cef12f8c42208006,0x1c405838c9ab8025304006,0x36a4e56af1a4001080c5,0x5a364e671b398c2128c086,0x3c42281ebbd98082288086,0x74461854cbed94450040a6,0x1e48596eab370861304066,0x563c26ecad358821388046,0x1a2c6a475d3b8463284086,0x224e4c5ac3d180c6004046]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords60 : words60.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words61 : List ℕ := [0x765836b89f2b842040c006,0x2628725ab59b8440294046,0x321a5040e7a59022094066,0x264a626c2ebf358424304087,0x2abc6ed9c98885100085,0x1a1c46566095498065014087,0x64283f6bc99407080085,0x2c1c54205ef5278c600980a7,0x1c46b4e6692790021140e6,0x6a58182c3eb75d84a2204047,0x1e703ec427eb9403014086,0x7456364c5ad5518541080047,0x263874f6f371ac00084106,0x224a30ea6ed2cf8c451040e7,0x100e602c3ea7c38026090447,0x1e46327058e92790410940e7,0x385c4c486c9ed6ad0862208048,0x3e4c2c3a6ab3498806280067,0x24cadaad438046188045,0x5c6b1473edac200040a5,0x203076a6af4d880420c066,0x64282c1852a34984441100e7,0x24ce3a2edf5d80e11880c6,0x64c056b5bb88414000c5,0x469e5cbb9b8042214005,0x752d494b8c071800a4,0x2e5e14c0d9498086088066,0x3076365426af4d8424288067,0x5a4e3a1ac471398c22288087,0x30be6eaa98a58801218006,0x3246eac9bf880a080065,0x2a3e335da580812100c5,0x16c04b43258007018105,0x5624c44ed35d81030080c6,0x6248a0bfc7802a008065,0x5028442ec9cd8029180086,0x62cee4b14d8846180085,0x24ceaedddf00e21080c5,0x20422a16a59d80010ac066,0x6226361864bf358823288087,0x223876daaf719840204066,0x3cf0d4a35b88c200c0c5,0x1aa128bea58002124045,0x1eb8e0bf6380c3108085,0x385864443ecf43842a080047,0x6426621c4ecd2184250180c7,0x40aed0a349804610c0e5,0x226a5e50c9c184680040e6,0x24ec3a56ad5d84c0208046,0x4ae82a9fa584021200c5,0x145e6cceb52f8822384006,0x216084452366aa69f882109c469,0x485c243a5e16f49d884109c068,0x514973eb1c630000a4,0xe044a4026aaf6b58802308508,0x5350c3a580a4010004,0x2e563c4014b1258022218007,0x2814211ba580000b0045,0x68de5d6d4794840000e5,0x5c204d5b9b80a3014005]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords61 : words61.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words62 : List ℕ := [0x1e465438abf79021304006,0x46b256bbdd80c22800c5,0x54284ab2eb6d9c221800a6,0x265a3a1430eb739c201880a7,0x4430d575278c61110045,0x1c525a5d613781002040e6,0x38e443693b9003300105,0x6e4a1b49cd840900c085,0x764424c75d2b0464188086,0x50442a98b55b80a1288006,0x1a2c2a54cba580441140a6,0x3240b52b779002380065,0x5a4ebf5d6b9085000085,0x205c4c96af77902218c066,0x504a36e2e11f80c11100e6,0x74583adaf35d90e0100106,0x506e2e562c49cd8448100087,0x26a471592f8c6020c005,0x5c6e18b0cd378423308106,0x266e54baeb4590441040a6,0x14be74a1db88810180c5,0x3c6e55cd378484200105,0x32649ac9cd8808088065,0x6e4a4056b5bb84424000c6,0x5c1e2e3218bf25802311c007,0x4c6a24162ec9d10465108087,0x28606474e7b79c20280106,0x2662644856d5598541004047,0x1c322c5cf5bb9040304006,0x1e54566ecdf79844004066,0x1eab6db99000388084,0x624818761ebf39842420c087,0x54405c38cc1d37804230c0e7,0x2c1cf5375d8c80208045,0x36a05a4d6f430c261040c6,0x82c0c601e44704c4ae384a408444a,0x2224631de79060018065,0x2a526e40567435779841200008,0x5c146163c581040040a5,0x2a4c22c45bdd81020880c6,0x74242a454f5d8486084046,0x74464eac3671cb1406100107,0x3c505f35cf8085200105,0x246c46262acb558484108107,0x6e1e48cecd1b8407014006,0x76365a301ef5951420114087,0x5e3e161a2c1fa580210a8067,0x5cf54fc58c480000a4,0x205e6829596385001840a6,0x725e2aac27b58420390106,0x50c8bae13380a23000e5,0x74465f55a784e1010105,0x182e2159a780800a0045,0x10460c705ab6949b8441118408,0x58342c7094b72f0820408067,0x217729478c0418c0e4,0x3674c44ef1ef24030800c6,0x691d5d258c6001c0e4,0x386a504254665f5b89210800c8,0x3d351d3b800338c004]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords62 : words62.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words63 : List ℕ := [0x12644e76549b23884101c4a8,0x49194bd9006700c0a4,0x74b371eda800180064,0x189521a58000034104,0x24daaecb7190431080c5,0x5c9eaecd3780433080c5,0x6ec359bb8883200084,0x2e223840bfc9800a104066,0x6e523aceb16b9422280006,0x1cae3969498c042080e5,0x4e2c5af4cb679844080106,0x26c8ad216b0c02194045,0x3c50733bb58c21400105,0x44566ed2d52588c10100e6,0x20e84274d3278c610180c6,0x469c3cb7f190042040c5,0x74226498b13b8c0038c006,0x303e4feb4b8c090800a5,0x205e442d75278c211940a6,0x223455279b80600a4045,0x2a3e735da58c81090105,0x30426137ef90612800e5,0x48665926af5f04c1188066,0x3ede5cebdb90e2000005,0x66a2bae31d8860118065,0x4622383d49bf000b084086,0x24f6bcf367a402008105,0x266e6c2eb65f3588603840c7,0x346846669ba78c010a0046,0x48a46b2d4b8c061840a5,0x3698dab9679040288105,0x3cb335bb80025800c4,0x1c525a3969498c441840e6,0x365a3a7218cd5d84a3108107,0x3e3a2c4743a7000810c006,0x3eac38c3db8086180005,0x6abbb35d88803800c4,0x42b977f3a0021800a4,0x5f74dddb89600000c4,0x3c26366876c7719c040840c7,0xc20004d77af9003204406,0x30c427536b906110c005,0x4e3a2475455d8c84084046,0x543430224651e38121104047,0x5644473bdd80a42000c5,0x485a2429595781011840a6,0x2ed14dc98068100084,0x50e6d425af8860210005,0x6642162eb9f79401304086,0x5c14681e9ba5842002c046,0x36a45575518ce0104045,0x56b5e53b8c404000c4,0x50c443473b8047200085,0x6276df39558900180105,0x24386cab449f8802214066,0x382276ce9f2b8802290006,0x3a4c76366acb1f8c041100c7,0x395f63558140180104,0x364a76bc9735880328c106,0x686032b49b27842021c0a6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords63 : words63.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words64 : List ℕ := [0x6c54983ab93384404840e6,0x34424c50cfb380462800e6,0x49193945800718c0a4,0x203230eaa93b8800504106,0x1a2e4442716ea59402094007,0x2c4440216b278c0209c0a6,0x20324461516381410840a6,0x5527d6d98120010044,0x3c5c34581ef33b8c41288107,0xc0038224666cf1b8804094448,0x38227177af9c00284005,0x502c52ca75c99065080086,0x5cbb9d6b904020c004,0x42aa307251a58482110046,0x445e6eaed52588811100e6,0x5626f26ccd1f8c230180c6,0x18a327e79000024104,0x120e68245a74ef67a8200044c8,0x1a6c2e3e60b75d84c1204047,0x14286630d863c704a3184087,0x1eab27d98080198084,0x48545aeab33f8865180066,0x4c225c965b9b80c1018006,0x502c6e766825c38c24090047,0x3a4e765e5cd92f84c1280007,0x304826da3c73478c260880e7,0x26ecdf474308660080c5,0x42533954b780a13800c5,0x3a1476483ca3558483090107,0x2cb537e590004800e4,0x284e146d35338c014040e6,0x50a5e72f8c40210004,0x6a46154fa1840501c105,0x4622d171638ce1008085,0x663e48e34b4704690000c6,0x4a645e1c2ee14984851040e7,0x100642609e95779041014487,0x6e325056b5bb84604800c6,0x3c6e1a212d2584011a0046,0x483ad175739c611000a5,0x362676312f4d8404384066,0x3e526e322c43a58425110007,0x449c6b55278c62014045,0x101256384e9de79022090467,0x222462444eef719c230080c7,0x30765c624eb34d8446200067,0x50e9259f8c400200e4,0xc5c124eab229d8022198467,0x612aa1a78060120104,0x1e5446eadf6d9882004066,0x2e1c5a44c9cd802a084066,0x76444ebd53350466180006,0x47156321806301c0c4,0x6e404a56a5f194420100c6,0x5430c527eb0c23110045,0x761c3ad4b95784c02840a6,0x1c4426cef1759c0300c086,0x3c285f259f80610a00c5,0x384c6e2d37438405380046,0x7244403963719462180106]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords64 : words64.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words65 : List ℕ := [0x185466b05239378840404107,0x58b7d56590a02000e4,0x3676bed2b52f0842380066,0x46602ed677f1a041100066,0x58462c6ebbc38825280006,0x483a6c5169eb20610800a6,0x5e3e2274d5a788a1014106,0x6cdcba9923884011c0a5,0x2a521eb0b93780205080c6,0x1c2e44566425f19421094067,0x1b6ebbb5880040c084,0x6a465f4fdd84e5000105,0x1c524055393780813840e6,0x1ed8aecb4f80471080e5,0x284e646276a3719c2108c107,0x4a646818b5bb8801408106,0x1a3e56766827b58821214047,0x24e2c4dd4180a60080e5,0x26dab0e15781201080a5,0x66dcbcb32588421900c5,0xa103260273f43802708c407,0x3a3616261cdd6b9060110087,0x244656eca9679841184106,0x74d21622d149888400c086,0x5c6e6177d795000000a5,0x1c3e4ca2bd49800a00c086,0x4ad02a9fa580221200c5,0x50ca3baeb58041500085,0x5e14af31258020318065,0x24765a602ecb6794431040c7,0x2e6eb759719860200065,0x4220185b599500e1014086,0x6c3acb554784671000e5,0x54ce6d39338c413800e5,0x1652544339378043384106,0x5e14723ca59f84220240c6,0x3cc721bb80052100c4,0x22de556d6f9c800080e5,0x765836c71543042610c086,0x42f052a7d984c2010085,0x4c221656dbdd81410080c6,0x36756cad5d9480200045,0x34421cd24c69278c220980e7,0x20ab259d80001a8064,0x503c7347c98c290000e5,0x2e403222ede7a001108066,0x74461a454f5d8487004046,0x64283f63b58483280085,0x3e5e38ac43db80a5180006,0x38ee54f7d794c01000a5,0x5e4c16749dc98825014066,0x4660245d2b779081184086,0x624ecd65218c250100c5,0x6cbad2bd358843300085,0x23e281ce3b58081288487,0x32402274f1a798010940c6,0x342046649bbb8801294006,0x186034aa77cb90241840a6,0x743c465cc5cf844a0000a6,0x3cb49edf4f8066108105]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords65 : words65.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words66 : List ℕ := [0x42309537e1006130c105,0x30a6daf5739c401080a5,0x1060084644152ec9802610c488,0x346a56b2ad2784403100a6,0x3c6276643e24b4f398221080a8,0x2a165cd6d95b8160084006,0x3a5264ceb16b9822200006,0x263c4e362ee7598c82184087,0x1c2e2c713d258c03114006,0x14704a1ef5eda40100c086,0x2e643222bfc98408108066,0x483ab458e96f9c411800e6,0x3860142cb3c980243840e6,0xa1032c4ea5d4f84661004e7,0x434d29378006380104,0x1c2ee939498c042840e5,0x42d4186859a784a2014046,0x429858b8eebb8842304086,0x50146133c980842040e5,0x309e6e323bf59400384006,0x205eeb296d9c401840a5,0x30541a62e4b6cd8864184087,0x5822683ea7c38426014046,0x48f6392d5784823000a5,0x74582e4f455d84a6080046,0x3e9664a5c38806014005,0x564a26f6c76798240080c6,0x584c2c14c9af8025288006,0x2353635d814000c0c4,0x583e601eeeb72b0841308067,0x68564240309525842211c107,0x72b21d5d25886009c0e5,0x54cab2d96381221000a5,0x446ccf39438808180045,0x2c183e422e25cb80061140a7,0x225e684642a97794231840a7,0x5c662a98dbd90500108006,0x54c8236d659c4100c0e5,0x6e3c46d8a14f844700c0e6,0x2e5626cef1598ca2088086,0x503e2a9ec056a58062118007,0x42a4ad3acb80062880a5,0x6a6048a6df1d8482018066,0x3038be4673e390821800a6,0x35731d278c0019c0e4,0x26f6b0e15788e01080a5,0x5632727434a96d98203000a7,0x344c18ae45a780051180a6,0x3c186259534980e5004006,0x665e48271d6b9421018006,0x32c65a58dd4f80c51000e6,0x46224027671b8c02020006,0x205c2a16c7f7902408c066,0x50284ee2a31f806209c0e6,0x503c2349c1802900c0e5,0x466a2a1c1627a184010a80c7,0x244c5a4e7243d184a6004047,0x441ce0a7c38045018045,0x3c64234fe7940500c105,0x2258682adbdd85201040c6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords66 : words66.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words67 : List ℕ := [0x396373719c60180104,0x446c1eeee34d8c65008066,0x20a163248f6d0eb9842084408,0x22b66f63679c600880c5,0x6a6258454f5d84c6000046,0x6a2a44341cd5278461118047,0x68a0165cf7eb24400080a6,0x6842f0d9a78c82010045,0x3c56501cc9cd8049008086,0x3c182a59534980c5084006,0x363a98d1b58080388045,0x56442935bb8021580105,0x42201ad0d32580a101c006,0x341e225b44e2a900a22080e7,0x1c2c5a71276b9c20090006,0x5c702ac756f79463100006,0x5aa61e43395f00a31880c6,0x725e181d352784201a00e6,0x3c744a477177a005000086,0x3a3e26bcf3358c03288106,0x246a2cbadd3384604040e6,0x604c4042edcb90280000a6,0x2ecd5db780833000c4,0x70ba27592f886028c005,0x142a7460569f779460090007,0x36225aea955588c0090106,0x423066235327846109c0c6,0x426236266c66a8d98ca1184048,0x742e345c146df3a4201040a7,0x2854204214366d478c251080e8,0x58f6bd4f21084600c045,0x1e4232c4e12780631140e6,0x386e5856cfe79464080106,0x2a525cb0f3258c60190106,0x30a06ee3cd8884104085,0x364824556b518ce1084046,0x2edd59bb80e0300084,0x74182428e4494588071080a7,0x1a44184767278c04018086,0x30582047156380a3090086,0x303e14a025af800129c006,0x742a52a2dd7794a0088086,0x284a365ab59b8041310046,0x5ecc6a9fed9841010065,0x3e1c1664c3a58805018006,0x145e281ef5f7a02008c086,0x3c3824daf3679c41088106,0x5c1444e81c616385020080a7,0x3e702c1eb9e38481288086,0x321c7239637194602040c6,0x20662a16c7f7940408c066,0x20425e58cfef90650040e6,0x1ad6eeb53b8840388005,0x6222c676a9679821188106,0x24584eaacb1f80251140c6,0x752d375d8c80300044,0x1e58e62ef32790401140e6,0x15633335806038c0c4,0x425c333fa58025190065,0x642e50567225e798400900c7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords67 : words67.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words68 : List ℕ := [0x4a68506adbf19ca10000c6,0x7276da9a3d358c43204046,0x524c1c74b7dd88a12040c6,0x6630529ab3258440218066,0x50c2d6d32580e2010005,0x266476aae1218c60114106,0x2e40a2f7e7a002088065,0x68ca509fa588410200e5,0x4a5e642aa5d584a1110106,0x584c48e2a93380633800e6,0x3c50182c76b7358821404047,0x522e5e3d594980a7080006,0xa1e064976df3908631844c7,0x66203e4856b95b84c21840c7,0x6e3c1a562c49cd8429084087,0x562a2d3932c900234800a6,0x28606e74a1bb8c20290106,0x54684a9ed02aa58442118107,0x4230346f4d378c043000c6,0x3e6c16271f6b940101c006,0x120c6c5a5c44ab478446180468,0x263c3ad6ad358041484046,0x54704ac863d98523000046,0x5a406cd6b97198611800c6,0x5d2eedcd9064100084,0x6b5ce9f7ac400000a4,0x10460818f6b75d8881188447,0x2066d0ecf54f1c43004046,0x244c56f6ad5d88c1184046,0x48a62957d900e21840a5,0x3acef4cb1f88051100c5,0x4c60526e9bc98845010006,0x42203626cd9d800509c066,0x7446425c1477f3a4220040a7,0x1834aa1ec527800319c046,0x4f56b5d180c3200044,0x621836e4b14d8824284086,0x5854c24c37ef90622000e6,0x705c4ca2af779422188066,0x20b0bccd5b80851080c5,0x6a465a407695218c2201c0c7,0x522a62406ca35d88c108c0c7,0x345818f0c5278823098046,0x241ac64eb367900318c066,0x6c5838ce9f2b842230c006,0x38ee696371a060100105,0x584c696fc99c250000e5,0x729c5652b52788601940e6,0x42d6d92753010200c005,0x5c3070642ecd3788233800c7,0x1ca7f1759c00018084,0x22724c2ca79f84011240e6,0x604c2163d1812100c045,0x36769acd9f8804098065,0x2e6e4022e7f7a401088066,0x5c386adf1ecf8884088106,0x1c3040c2b74d8008204066,0x3e6c1635272f8401390006,0x36ec956143086310c105,0x34706a44a7c188060900e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords68 : words68.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words69 : List ℕ := [0x24bad0e91f8c401180e5,0x421e3240f7cd9007084066,0x6826dac3d984c4008045,0x263628762ebf358403404087,0x46d66ec9bf882a000065,0x70162eb0cb2584032140c6,0x4254e4d04d3788642000c6,0x4622342b5d6d9061204086,0x38226844402663679462088108,0x506476483ae15789011000a7,0x32445852f4552784c10900e7,0x4830445e625a616f90c20800e8,0x421edf394f8065188105,0x6aaa3452dd6d98a0100086,0x48da6b2d4b8c261800a5,0x565216e4b1258840198066,0x58221a70963d5b88a300c007,0x2a165af6cb3588432840c6,0x567224f6e571a8200080c6,0x463420e4ab6d9801208066,0x544e666d393390213800e6,0x4ad018bbb58022408105,0x1c52a9212580401a00e5,0x642e144658d53784a12840e7,0x382464492d5784832040a6,0x58c43d1f3b804420c005,0x3c503adaf3358c61300106,0x62a66a3147150443190086,0x604ab274201642f794240880a8,0x34e09b155b00a0118085,0x60406a1d5d37848120c0e6,0x50586a98f15b94c0008006,0x3c30e42a69a594011900a6,0x244c6ca8c5438808104046,0x2474485a30eff320211040e7,0x4caa1d49bd000908c005,0x3cbaf6e9359402300105,0x62ba654d218c430900c5,0x2044707662b94188451840e7,0x582236e2d56590c01040e6,0x583e385f631f80e1090066,0x5e3e726adbdd8d210000c6,0x3a3e56cee5358c432800c6,0x2aef25a18c001200c4,0x3c4a181ebbd9808220c086,0x143e2843332580042140c6,0x487036d2bd5984c4100086,0x62b6bf475d00a6100085,0x5670949da58820028065,0x72b2c2b97798022800a5,0x30662341a7840409c0e5,0x1a442ee4b53b8801484006,0x42541cd639bb8041408086,0x362456744e586571a0410840c8,0x3c3846601c37f190222840c7,0xa102e2244e45d4f84660844e8,0x471537c3000620c0c4,0x1a6c374d9f8404194065,0x3a162eecb5cb08033840c6,0x427048186825d18882014047]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords69 : words69.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words70 : List ℕ := [0x1c2c156bc99004090085,0x264eb1536b9062184005,0x4aee74d5bb8c82200105,0x2636d9712f8c60304005,0x5014611fb780802140e5,0x5c6418f0b7598ca0188046,0x76a6554b4788670040e5,0x2129596380e018c0a4,0x5a1e4b436ccd08290040c6,0x3c5c2070ae4f5988a4084047,0x22f22ce5c994041080e5,0x3622744ed86f71a0220840c7,0x3c50349ee93b8c21308106,0x58c44c6ee76394c2000086,0xc54062068b24d278823094508,0x30666137ef94602800e5,0x623a3c7628a15984a118c047,0x6a38149621db848009c0c6,0x2ad6dcd95b8160100005,0x627434bacbad04243800a6,0x22385b4eb12b0062384066,0x2cd86b21278c2011c045,0x28726e21756da40008c0a6,0x2a1852644a59c984a5084087,0x722c1c5652dd2584c00940e7,0x582c224664e76394a1084087,0x1a562c4715498027090086,0x46603471279b0c2109c086,0x54c27537518cc1180045,0x1561632180c001c104,0x52e43ca5a184420200c5,0x1c2c2e3c56e7258c41114007,0x5ccd5b9b80c3010004,0x3a522e1c4ea35d80a21100c7,0x120c3a5a2975458c242004a7,0x364eab1db50002390065,0x5422e6d1e38920008045,0x263a4e6454f54590450840a7,0xc665c10582acb4f8447100508,0x583e6a42cbcf842b0000a6,0x321e5a42a5bf8026094066,0x64d056a5f198600100c5,0x20b028e3d98100188045,0x626c48175da304a1018106,0x70523098cb258423118106,0x42ad23a780021a00a4,0x464034434b3b80082800c6,0x292aa1a580002a0104,0x5c142ad4c73780633040c6,0x205e562d75278c401940a6,0x245a223a676e9b9420098007,0x70a050dbf598c0004005,0x3ca367cf900600c104,0x7662a12947844418c0e5,0x2abc64f7b59801300085,0x6a6ee01c3ba18c202140c6,0x5644615dbb8101200105,0x5012364e1ce7759c21088488,0x1c525a735d258ca00140e6,0x1a443c64bbb58802404086]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords70 : words70.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words71 : List ℕ := [0x3676b92d438804380045,0x24383aad4ac38006304046,0x285824141cb7438024210047,0x3c569f4d6d904400c005,0x46526a6e30cb4f88281000e7,0x63292367906018c104,0x425474b8d3779881100006,0x5e70c2c7f79826000065,0x50443c2ec9cd802a100086,0x26286cf4df1f90600940c6,0x844125a3a6ef175a421080408,0x26b0baa39900002240a5,0x38e41d214f84041180e5,0x34cc73776fa8011000e5,0x38c65f63558141100105,0xe325a06406cb96798212004c8,0x2a1674475d779463084086,0x3420606a6eab779c20204087,0x4a6e226af1cf9c05004106,0x3c6462372d358421500046,0x1cda67276b9c20014005,0xc00501e4274e93b9421204508,0x24ecaecb7198031080c5,0x3a665cced92f84a2280006,0x284a4021596380e208c0a6,0x6a345cd0205f5b85400840c7,0x763e4ed4b95784c31800a6,0x606846512163850100c0a6,0x622a5a76212d39044038c0a7,0x2a5e16443048a6c7802710c068,0x6a4671b36da401180065,0x72422e664825d18882090047,0x284e3c216d478c0608c0e6,0x2aa4ef4ea18c021180c5,0x1c2c6763b98c80284085,0x244c30e2f3659c411040e6,0x34244acf709b8805094046,0x26f6473f43840a008005,0x2e18514dc98068084085,0x766162cb1f84a30100e5,0x4230a3653b8c0130c0c5,0x34e6149bdb8480118005,0x68509cc3a58444018045,0x6620163d595b84e3008006,0x6a4c162c5221a784210a4107,0x5668395be794a01800c5,0x2a5e20b0e5258c201980c6,0x622e76caad358822400046,0x4854769ccdbd0828008086,0x1cbc4056e7258c42018006,0x50382c4767638ca3100086,0x301c4f16754b8c070880a6,0x26f6d6c76798430080c5,0x2c7636505abd358463300047,0x64402ad6b1258441290006,0x1ad6b8d34980a4108005,0x3a1636d147430066184086,0x4d4b434f800d000104,0x1cc438c3bb8005308005,0x601674509fb784602140e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords71 : words71.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words72 : List ℕ := [0x624e7644c7f19427000066,0x2c401a42a3a780030a40a6,0x563226f6e1679880088106,0x422a24daad4b80452080a6,0x6e401be7259001020005,0xe32121cee3ae15d04c01884e8,0x3ca852c9d980c6080085,0x100c384a5e686e196d982108c4a9,0x26e4366adf558ce0088106,0x5c6e7569edb0200000a5,0x6c2446b652f35d10a20840e7,0x204450e472616389210040a7,0x244c36c4d56590631040e6,0x3e661eac6ba79401098086,0x22466694af6d980118c066,0x4ad9cf438089000044,0x5cd8c42fbb8081400005,0x1c2c5d4de380e4084085,0x56446127e79081010105,0x425434235327808109c0c6,0x263a4e6e60c5438448084047,0x3a4c76626ae95d98a1080107,0x485a3a296b458c252000a6,0x2848ee1624595784e20880a7,0x244c5aaae95d8cc1104106,0x1a76302e4acf358405304047,0x3c141854a3f790410180a6,0x5f436f258c630100c4,0x46ea1b15498406018085,0x1ad652b9c98064208085,0x6ca435736fa4001840e5,0x61634b7190c3000104,0x283c622e76c5358824300047,0x1a442a949f258001128006,0x522a403d59498088080006,0x56ad27b58040390044,0x58742e6c64b767a020200067,0x326e4674f7e7ac01080066,0x3d1f593b806320c004,0x36f4ceef71a4021000c5,0x582c4c14dbc380a5088006,0x62b6474b6790460800c5,0x4ae0f71cc38c46008045,0x56441535db80a120c0c5,0x2acc22ed9f9001118065,0x331ac9cd8008188064,0x582236e2dd4180c41040e6,0x224c5630efcf90251040e6,0x56ef25e79c400100c4,0x1ebd59bb8083208084,0x3e9c642863b58482284086,0xc1226365464bf759823084488,0x22462e40e7f7a003084066,0x50b53baf8040580004,0x22587243532784830140c6,0x521e464296b759008318c067,0x2054ac1cf5278c4009c046,0x5c20282ed9bb80a0384086,0x612723c3a6c5c9ed988c1088449,0x5c202fd93b8080404005]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords72 : words72.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words73 : List ℕ := [0x3ca367db908200c0c4,0x284a20669ba588010a4046,0x18404b67a59004014105,0x44b949c1800a1800e4,0x44a8141849c7800a0880e6,0x5a32246c38b12b8420504007,0x626cef2367a42000c0c5,0x2272383ce7db94820840c6,0x1c2e40735d258c610940e6,0x421e6e28564ded9425084087,0x20324a2975779c012040a6,0x1e543ede75a79042014086,0x501a6e7618b735882038c047,0x3ee6766335330862300066,0x446c303d4f358407280046,0x24ea42b6294584062080a6,0x1c6e3c4418f125900201c007,0x1e5452149ba5804002c006,0x28686e56bbb58840480106,0x6a9e706edf77a460004066,0x2129756d9c0018c0a4,0x1a621c49396990231880a6,0x6a56343c1d5cbb846128c007,0x744c3c5cede9a4420000a6,0x342074aebf278803194086,0x1e52421c2944a580231980e7,0x461b60e7278c4101c085,0x1a30561ebbb9802048c086,0x74603377f1a420180065,0x564a26f6e1719881008106,0x2ac21ef7b99001308085,0x5c2868b29b25882019c0a6,0x2a56701ed8e0a784a0098087,0x2ea6ecdf3588603080c5,0x1c44149649eb9005010086,0x72404adcf56da0430000a6,0x30a7a341800411c0e4,0x2818147735338c004080e6,0x174323278003028104,0x3c6e24ecf1e92801008106,0x5876462e6eb7719c21200067,0x42e64d5bcb04880000c5,0x56442925f19021190105,0x521e1643393780233880c6,0x1c425c6c40b74d8427184067,0x772341dd0c6400c0e4,0x6ca45a2c4ae0c38866084047,0x1e543d59bb80a3204085,0x244676bce971a403004106,0x24384af25a98f1944208c107,0x3c6e4d21cf8408010105,0x724034debd6d94441000a6,0x163e406aa1a78802024106,0x6c5d3aa341846410c0e5,0x421e5c733bb90c21384106,0x20566628a66d4790241080e7,0x3e22d03ae31f8081118066,0x4c166aaed1498865104086,0x326e1ad249cd8428088066,0x765024f4df1f8c80018066]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords73 : words73.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words74 : List ℕ := [0x1e484652376abf8826184067,0x7498949f6d980001c005,0x4c74421e16b36d940218c067,0x42301e47153780042900c6,0x26f6f4f367ac00008105,0xe0028226af1db98800844c7,0x3e3a2c5b5d6b90c1100086,0x38463c6276f371a422080107,0x4218685c4826bad984a210c048,0x1e46541bb8bb8021314006,0x42309573258c0111c105,0x2edddf2580e01100c4,0x7096389bdb8880114005,0x58be54a7d781010100a5,0x42186266149d258421028007,0x4450624ee7c79047000066,0x5440421d3937802238c0e6,0x591fab370060310064,0x2034441e6aef3b94012880c7,0x60050349ee93b8c20308507,0x70523a3044af258422290067,0x42d6b8d37790a2100005,0x749521db888001c0c4,0x3044705e16af258421218067,0x22462d43a78005194045,0x5a363a43155980a310c086,0x70cc51476388e4000085,0x6e5c1c434d3784262040c6,0x5e16e3591f80e0018065,0x64c8b69b4d880610c085,0x4c1422e4e3b1088118c086,0x2e3c26ceb14d8007208086,0x64d056bbb588604000c5,0x62b6236f719c4008c0c5,0x2004c6ad69f77984100c407,0x2a1664d037b588204840c6,0x22462f71f7a001184065,0x3cb325f190021900c4,0x20425e7761659c810040e6,0x2e40233bdd808128c0c5,0x4e6074dacb679864000106,0x264a52ceb16b9043184086,0x64282b35ed9400400085,0x365a2444b0a96b0c223040a7,0x3674ce9df19802090065,0x4a725018b5bb8421408106,0x462e3c18a271779c0208c007,0x502c5c1ecde380c4088086,0x541e484ae3d98123004046,0x6a385f1dc98464090065,0x3824146d55338c602880e6,0x5c287266e3d98d20080046,0x68401c5652b94984651840e7,0x2acedaa35d80c210c105,0x4ad074e7db98a20000c5,0x3af69cdd6b9860108085,0x58e96fc99c440000e4,0x4270187414d95b88e100c007,0x56b94ff19044180104,0x62362a4e392d21002140c0a7]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords74 : words74.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words75 : List ℕ := [0x6ad35db788e02000c4,0x705e485b3d598504000086,0x4a501a306c185470a58c41098049,0x266e56eccd558cc3004106,0x624ee523719c2200c0c5,0x6a6ea29849bf0c0700c086,0x502868d6259f88400a00e6,0x5c6e4ebaeb4590261000a6,0x4e242c6274a19508210a0107,0x32642e74f7e7ac00100066,0x4c16466ef7c39806004006,0x3abc76ee23558c8110c106,0x5a3662399b710c4028c086,0x24365a74561de79440094067,0x58c62c2e9549804518c086,0x243876bce967a402084106,0x425cae28b75980c1300046,0x503c20f047cf84290080e6,0x285c2070e3d98920084046,0x2e563f39c98027280085,0x34bd45cf800b1000a4,0x643c1eb0e13784613080e6,0x50dbe7759cc0000004,0x74585f27d58500010105,0x14664298d95b84e200c006,0x52163a44eef4c99026084067,0x446c50394f438428180046,0x4eda6b455d8ca5000045,0x345422ae95779020194086,0x301a543d53258083094006,0x344c3d69f7a0040800a5,0x6850beb5e384c2200045,0x2032eb2d278c002940a5,0x60b743d180c4180044,0x70bcb0a35b888210c0c5,0x1452282ea1a580201a40c6,0x5a367631156b942020c086,0x3acee4c3d90866100005,0x3826484c5aad5780c22040a7,0x4230cb473b80073000c5,0x126c02523618cb358423288508,0x502840d2a349806608c0e6,0x22f22eddbb84803080c5,0x705c3ac4e3478486100066,0x749727a1880002c104,0x4cba63735d8ce2080105,0x50444298d3258083018006,0x342048684663d18502084047,0x284050632367908108c106,0x581c6a42cfcb842a0040a6,0x5b3d59e70ce3000084,0x3d54c5a580470100a4,0x542c44deeb278c620900a6,0x54661e4ae3d98522004046,0x5ebe74cfdd88c5000105,0x14526ad021cf8844014106,0x641c284d433784062840c6,0x386e6018b7e79420288106,0x187242205eb96d94411880a7,0x28ce2177478c0510c0e5]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords75 : words75.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words76 : List ℕ := [0x46d856bbdd80e22000c5,0x6c1c3ad4bd2384431140a6,0x2c1c5822c3a7802409c046,0x28405056bbb58061480106,0x485c6eceab5988a3180086,0x2c503c6c262e37358421484048,0x32c66ae7a798011100c5,0x72d0d61fa588600200e5,0x3a5274f6e95d9ca0080106,0x741a4c441cd527846201c047,0x1e346ad2df6d98a0084066,0x6a341e546edf779c80084067,0x7251b5e38500200044,0x48eabadf1d8862110065,0x2140d2f7390c4218c0e5,0x26f66e2ea36798001140c6,0x42b377cd9006180064,0x50446e216b4f902500c0a6,0x542c70aacb258823190106,0x62c86915358c4120c105,0x405452462330a7804211c0e7,0x1ebace9b398002314085,0x3874646276e971ac20080107,0x70965b3d5988e3004085,0x244c6caacb1f88041140c6,0x346652a2bd779443088086,0x2a661e1c54b93784404080c7,0x3ccd21cf8009010104,0x16d26addb788a0208105,0x7418229e95779400020086,0x4a36143a5276f4d590a1104108,0xc1e0e54722ecd2784231144c8,0x34423850cfb380453000e6,0x56e171a790a0010104,0x563226eccd5588a3088106,0x68deb4bd7798431000a5,0x22603640d2ed5d0cc20840e7,0x2a3e234fdd808508c105,0x627648397367a021180106,0x3c2e1455375980e1204046,0x526ec496e3350882188066,0x389f3b9b800031c004,0x44b8ea4f9f84061100e5,0x14282a564435db80a13040c7,0x245a742e361c4b6794231080c8,0x145e281ce3b580a028c086,0x567235955b84a020c0c5,0x66163447516384e3084086,0x523e302c2075a79021114087,0x1e304050aba58041294006,0x52643e3cb7b584234000c6,0x224c325d1d4f80650900e6,0x567432b4a97794203800a6,0x60382c3ca1bb8022310106,0x30e9bd2590031100a4,0x38e72ff79c00300004,0x74561ee095779460014086,0x30689c5ebd2588430940a6,0x365ab92d438044380045,0x206656616d65a0800040e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords76 : words76.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words77 : List ℕ := [0x68325e1642d12584820940a7,0x20e33fc78068008064,0x725628509fa584600a00e6,0x42665e14c7ed9425008066,0x483a993945800528c0a5,0x32465a74e7f7a821080066,0x4e5a266aac4b679824084107,0x625a6c3971f32040180106,0x4a5e3af6ee74d594a1100107,0x6a9ddf498864010064,0x283c68449fa584030a00e6,0x124830062a5a1c396990212844a9,0x562e4f59dd8123080045,0x4a68506abb9f8c212100c6,0x2a1624eccb1f880309c0c6,0x1c445cc075bb9042204006,0x4c665ce02fed9461200006,0x6e281b3bb5840048c085,0x36c46274951f882111c0c6,0x6564a141276ad358821384448,0x705c5616c7f79444008066,0x3c282a54a3ed90411100a6,0x244c62c4dd4180a70040e6,0x4e2c3aeb30cb8c052800a6,0x58ac2f37719040380065,0x3ce925e79c02010104,0x22604a66b0bcdb88a31040c7,0x1a741ce0b75d84c018c046,0x34996dcb900410c0a4,0x36c8cd43650c081000c5,0x2e183f27b58003294085,0x446c6347f19465000065,0x36cef4d35d88e21000c5,0x5eaa1ac7c98048088065,0x3c3852c024f6a188420980c7,0x205ed963a901201840a5,0x38642256cfe79444084106,0x6c3ab5736fa0002800e5,0x5a36764014b16b9421208007,0x1c2c42d63bb98022484086,0x3ce121bb8062210104,0x423c2064d9bb8882204086,0x4a5c321e4030aaa580222940c8,0x5c28604e706a773394412800e8,0x5642481ef6ad390822308047,0x22b65d77418c640880e5,0x265030f55ae99c601040a6,0x6654483e56b95b84e21800c7,0x384c6e4f4543840b080046,0x262862aee7598cc0184086,0x544e6c6662a36f986100c0e7,0x6228c06ca367982110c106,0x224c3677556f9c610840e6,0x76613acb1f84631100e5,0x42301ce4df258861098066,0x38e0d2c3779083100085,0x42f6dab97398421800a5,0x3e2c5e6ee3b588a1280086,0x5a4e9b71398c2220c085,0x4b2ca59f80031200e4]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords77 : words77.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def words78 : List ℕ := [0x262856ecc76798430840c6,0x6c1c4eeeb52b8c02384006,0x46326014f7c39025088006,0x3a4e625264d94388a5080007,0x4a5e642ab5cf8425300106,0x58345cc42bdb80e1280006,0x342060e4bf6388c3084086,0x5466cad9e38922000045,0x504468301443a58425094047,0x7660ea3aa165984010c0e6,0x4adeeb2d490c451800a5,0x6eb14de38884180084,0x74225e16ed9f942001c066,0x58464464bbc38826200006,0x38606454c5e384e40800a6,0xc1266246c58b3a908403844e8,0x346a56b2a97794403000a6,0x72279bb58400220044,0x56321a30e8292584203140a7,0x1a565870d447278863014087,0x4a2832d4d96381211800a6,0x6a62462d375d84a1300046,0x5a2ac0236cdd88a110c0c6,0x444a26e2e11f80a20180e6,0x2e20c0a5bf8006098065,0x20b22d6b278c002180a5,0x4476bd4f358807200045,0x34bd69eda0031000a4,0x149f6deba000014004,0x224a5ae06cbcf198630040c7,0x1eb4f4cb3b88033080c5,0x4e285adceb458c850800a6,0x30502064403beb9421284007,0x72761cbaf55d9480108046,0x56cd4fdd80c7000104,0x61226761a28c5358403308448,0x4f45755d8c86000044,0x36cebcc76790071000c5,0x54401c2e7046393784224040e8,0x4c96b1372f0002488065,0x436f4d378c062000c4,0x6276486f67a3202100c0c6,0x245a38483cdf558103084107,0x465a2e381ab7719021288067,0x6a425416464bf794260040a7,0x4f4535bd0009200044,0x8101ca43d3755006318c447,0x242244e2a91f80421980e6,0x6c442ece9535840330c086,0x74cb5be798830000c4,0x224a7450c9c184490040e6,0x2a6656dcc76d9483080006,0x2260631de79080014065,0x649e434d3788062040c5,0x52dd59e381a0000084,0x56665c16a59d8440028066,0x5ec474dbdd89410000c5,0x224a6a1fd0cf84450140e6]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem goodWords78 : words78.all checkedWord=true := by decide +kernel

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

def pages : List (List ℕ) := [words0,words1,words2,words3,words4,words5,words6,words7,words8,words9,words10,words11,words12,words13,words14,words15,words16,words17,words18,words19,words20,words21,words22,words23,words24,words25,words26,words27,words28,words29,words30,words31,words32,words33,words34,words35,words36,words37,words38,words39,words40,words41,words42,words43,words44,words45,words46,words47,words48,words49,words50,words51,words52,words53,words54,words55,words56,words57,words58,words59,words60,words61,words62,words63,words64,words65,words66,words67,words68,words69,words70,words71,words72,words73,words74,words75,words76,words77,words78]

theorem pages_good : pages.all (fun ws=> ws.all checkedWord)=true := by
  simp only [pages,List.all_cons,List.all_nil,goodWords0,goodWords1,goodWords2,goodWords3,goodWords4,goodWords5,goodWords6,goodWords7,goodWords8,goodWords9,goodWords10,goodWords11,goodWords12,goodWords13,goodWords14,goodWords15,goodWords16,goodWords17,goodWords18,goodWords19,goodWords20,goodWords21,goodWords22,goodWords23,goodWords24,goodWords25,goodWords26,goodWords27,goodWords28,goodWords29,goodWords30,goodWords31,goodWords32,goodWords33,goodWords34,goodWords35,goodWords36,goodWords37,goodWords38,goodWords39,goodWords40,goodWords41,goodWords42,goodWords43,goodWords44,goodWords45,goodWords46,goodWords47,goodWords48,goodWords49,goodWords50,goodWords51,goodWords52,goodWords53,goodWords54,goodWords55,goodWords56,goodWords57,goodWords58,goodWords59,goodWords60,goodWords61,goodWords62,goodWords63,goodWords64,goodWords65,goodWords66,goodWords67,goodWords68,goodWords69,goodWords70,goodWords71,goodWords72,goodWords73,goodWords74,goodWords75,goodWords76,goodWords77,goodWords78,Bool.and_self]

def pickWord (idx : ℕ) : ℕ := (pages.getD (idx/60) []).getD (idx%60) 0
def pick (idx : ℕ) : PairTail := ToroidalSide50Raw.policy env (pickWord idx)
def plans : List PairTail := List.ofFn (fun j:Fin 4738=> pick j.val)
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
  exact fast_env_good _

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_0 : testMixed (fun j=>(pick j).cap) 4738 0 0 0x5532f793f8a5d771befd77f1154ee344da0cc295f9bd5e16ee2f6bcb6a97ee9f264ebffd1dab79537b42e3a6bc54bfab75a50f258972435e3aaa76feb0c96ff2026a832fdd3f0d364043c1430e637682b1dac2e338bc3bddadb1827c334fde7520a83dc291ff2d6b810a939bc293479f33d9d26f1b55c369debb04057c3799b00ee8538c892408a958ddb7c52eb1f0926247556ad828804009f950d97b8b521d1ceba7c7c4a559ee1182846924bab158232d7d8e509e7ec2e5db18feb67ac961f4d20784b469e254f015093975ab49bc7a0488dbd8b67512a4294b2db87b5a8460acb6d48fba26176a4b527a9e9d9905d926bc6248ac7576cc8dd950b2c5af2a8d5a8dcb608c1dd8c0ea2918c9d556ece777c340a4c4d6f796c9564e0eb26b9acf61ece357783a76064a3a52325ca026a847652591bfca0550bc742366b3c835405535cf7e4c0428148aa30627357a438ead8a237518b71dc8ca31d9e7af657ad3516208ce288fb9bd39ca5e8d73e65b62d1961bb995dcef3373840ea3c0f6c5b1bc564a4d174a946d53172534ad464928ed91650c2fa3a892e6caa56130c94f6ffc8edc46c187d1bcee488e8a774c97121cc3584230757870077c1c7da184efd48e3be52b2d01868a821f6921389c3b1a3510ac4f22f59252ce87793a621512296d23d712f6927936c16e37f1b94e3c66dd62faa67c39412e6d8a519aab1ab105a68c246a01114f64326cd28a97d539435a486fc38f9a3ba4c6f985fd48b125916d52aa5b9576bff883c2c96ad03547ac57a4290aa793bcfd5050b183d2c99322c9e74bbdb6072a9180ea8c9c1b19d65c2972478a4373c39a9954996589bb56204d514c42e51636ffb618a57931ac137294399f209b16104425a649de5a12e7e497267785b19da4aa065384959bb49705733f51d9cd898d9486153ab5150128fa4f6bef47eaa61d808f752da5323830375c4a6e56b6b758afabe545ae577612f45b989e187ab095e82d1e908c4157b6def6df462d800c2e65d476162e9ed4844799b6d0dd5a1adc19b308f48130c1eed0304a043bde44b2e7b4257dc131456c1baddf92a5a935344921ec448b3c381746c3f7dc31c24d8c0158742ad45cd667a3c72a35ee94915ae8603cfc65a246562e4b836153a1a3011904e8237d809006571c71a1fee1a93cba0627eb0a49cb55942d24f5debb6e0eb18e5d5b5fe266ad24ce29adc5128082aadd9a68c8f7f82ab93d2c994c9302e4fce3a7752ce1a96f545bdc6a94448f049e40261d2b34 (parts 4 13)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_1 : testMixed (fun j=>(pick j).cap) 4738 0 1 0x2ac15e2d4354fb7eda1abc95824485e06d9f919ab6600b1d582fad2de0117b60534417e302f65749ba146a9c6253fe9e3d11b7e43cf14d4c235613e11e50f5e571419a0f899d73f4925e90d2d63fc549a85119489bb7d5f6b017c5c295c870f95e5b93d289098490a8392c6bad602be263069998fdb03dc909077443bd1c28ac6482c1add48b3b557b049ad31cc55d3191630acc6904051f0edb072540f5aaad216924449358dce8312bc97a70436f5b765c612685f6311de6ebc486335051e2e3c78540a1432cee635c5ce4fabd4533265d74cf8a576b7b9618ed38a5c111c16ff16ae2dfa374e5591aa7aa436e3e5c3c7dde24ff269e40cd9308ec8933a355bed5d70aaeb9fcae7485ab2158be9d34753252290d0c86e313e2b0ee1534c6320a4d2669cb1a5274f8d7723dd54ead22789a4f5a9d1817cda38a01affd4c2bdfe0d29d5581a5adde2b958063f3dedee087a92fba2f922f75c314647aa514c9a3e1f18a8f87f3b2d78e8e059ab5b209aa1d6b7252d328d8154d3161d54b115cf3c8e2aae59887a8fe21cd097eb373dd36ba74f337958ad22669f43b1eb2df6491a8ed8489a1599a3f1c3096961128a5ddea416f1c3e23dcc535fc431e09ce1f6e0becd8b8ef6829ae455d723a5743f41a8cedd79929217eaffe577432a1e8dd858a33c19bca2b52a40b5776eb08a524e235ab687dec1fdac4bdc846c495b9b0f15a0c1c5ddcd119184849dd72728ffc93992abc185a49217091145a9c70d80d1f4875448d26cd1d839c68de0ce24501bf5d5010816b3c9020c2c2c5dbbdf617b1a659938c54e91da8edb4b138acd072c34b9c3adf06dbc7158a0a2c93d41c11decff73dae4d84c91b9113daa0dcd005a72699c96fb05c0ad258292748cf3ea1c20cab52b3f9dc8ee0185b3ab980e989716b5a1450ea5565a49a310b508f3c65d70ade8932c02d81d14c67dc7252d8adc57627e1e62dc95344045554c3e751c3ada6aaa0672b8ee2fcb8d5c325899e6e0464e38e11cad976bdc26d6cb20b897a459cbee29 (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_2 : testMixed (fun j=>(pick j).cap) 4738 0 2 0x66eb4ede8892b937aa25b0ed8f569b815bef0416eec18230af4b5d647a9d7d1415ec451d784d544e1ae6d3aeb0f724b5d9f7ca8b7f42d99d4d0de68da6c1d92e9a93331991cf2384fbaf2a352f9583a44e95891be89eaf415aaa0a7d0be4d240adb733ac81286901739bf1dc8c9df649b9a1428e917f22f69e112738b53291552af78c53b8a39ade08bbb09e2570e34b2a5a21faa1053c3b36222d9a6512ab5abefc156c3971c84b215e42885a4695d496b47246503f709b9f23d8ea970b2a29be6917886b695232e5e4d4b186070a9b641b3a976ce906822661be8fc44cab10d3471315c128f14ed1f84bf322602ce007313b69600cc26984739fd28f38492cbd7db06d65f2d49bdae8b67a32416e8f827a4b1f9fb2f77481b369c55017750a69dfa2b6486dbacd946bcf8a9c1c9ceeee55b5ac89d911fc85d39c5228c215c02cf930ef7c5c530ed33ea3755fab0db52b4059b3da5e9cf9c7d2ae715932698c7bde5c0ee448902ecd4a522d8ab3a79958a626d7c35dccc8f250f3c659ab108506ab158d924a6e5461dba702791ca54e0909f049ab1d23e49a45b8c7a51c8a7b757c3ddc68f9f6e140d1284a0b7fb29419a694a497b6e9c0cacd7f1295e04cb696a3a6e21d09797eec389f6ea2661c278dbb8e6e864bef234adb3906a6ca1a892267f2fa1a0edf864fbd352a2f1a8852f9d878ad76e038d9f6ad64907af8576902e67eac216492207c92a05cdb0cf4dea62942acb586c3cb135ed3d7f1a6b5b4cd3658d2c355f892a76f3d91654aff790b335a9b13965da5c537d14364d2a3a118c545f3412d6faf61533beea07d15c (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_3 : testMixed (fun j=>(pick j).cap) 4738 0 3 0x18b2a4a89bc8754d91936baaf35c98f46761c5a169ec4b6bbb18dfdb0c08943b517aaa9993c3aa2038a5f7bc30d1c370cc567272d964d14713c841c6491e529b5c5dfcafd483368d26f17f89926d1c8ac038feb83df971a0592b3ae0c8a77498c115d4ee608832449c80a8382c365137f2464bc442e094ca98f1b649398b058ff2729d32f0c8dc27f9e04ce662ec689ab2d784ab4275734ebf88ba42599e93280daef11c29a58ef3a562b4cd283c45d957aa075e343ba0df22748023ee152cfa511c4c1dcd0c14c839e9ec51755fa34555c11cf637454565693f91445c52a902a53caa4934118d8b046d9986cc16c6a44574a92892f467dddaa3191fb4593ca94d5f933f15f4d98928a6391f304f657a9f93349f962ac6f5276e0386247d59acbbe4a8313198a9244c22525f58fe652626ad22a98f4d424119e30bc47fafd928cc8c8a6a66e30ca354ba4065bd51c457aa3ade9498c66438391c69814d137595ad1797f0c1f9eaafae747abd9978c8b762be796af199631340dfa4bc084e36718fad444c14785f64c425f4bd4e2930a76f1246169a97a81e2c2d5e6baf5a43ce20411ac73aa582238910698c66130702485fc645b5ae256b2c8f9f3b2717c0be5172495b47d25f1620b1c53e291e2448f6 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_4 : testMixed (fun j=>(pick j).cap) 4738 0 4 0x5d4b8b1b2cb78845af9205310375cb5f98812055593f7950abcc8b4bded94ed858adb5259dad4f8b63beda1d0da5c82b91a70db565b4001750f6085327cdb26dbb47a48d19c89c24a0b9ad4fec5a90cb531922b06779bc7d764dd155b3fb9c6eba06673681b110478f123f96b0c797a7adea2fad704ae26d529114682631e947ac9b7eab4e963a9d65d8276a3f4bfc794c0398f6e616533bf14092414db3cda40d089786c7756e6c525f13a59ff0f0e74648859951d68b1b5f12cec887a8aa1d2c2b986e2c209674b8b474c0ae406c415b7b1cdb871894733c5e0d0fdb78e26aa0a2a7d560aaf93830c38e438b9aa518482a40d9c4ced85d52d71874af051536c9f9ac1a71cbf31fdefc24eec7ad76b14e8e3a9613d8db46473689a6eb5d679403dee113e741afaa42aa0f615ad6a1110cb48643ed890e0249f3fd1ec6e417ddb6b1e6acd8912c595d76ed163c43c9972fdf5ccb889e0f1ab559a3a23e2d27848c441818b4c (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_5 : testMixed (fun j=>(pick j).cap) 4738 0 5 0xc976c5b0bd9c31e58b0b31971f25a4fa48aa46cc45900aff5ee8b45726aa22369059632c0c5cc8b6a77d2ce5968f4c6fe41b21bea6d84fb4162e0c1b832a9257a513455233dd7f6ecf56036ad960ed66c829118bd01f84cc6c138cf9a7f5332dd24aea8f43f4e3a2c367c02f7d42696a4a73951448a425c6421e400be56eba4962c8ff57f63ad63beaa28482c7d9f3250864356d2dea9e54646c5b5d20965bb3818af20c51a379dc9cf046602fc19b712472dbd15ee6c1e84034a5b430ad8d0b885392a0066fbad14c8f8e7c8b946502f6e593b63949b1cb6854479d0f11692da7f5b90e565c73e220cef2a893ab793c4f5b517bd093f6dbc68427bd82ccb3485a71214527c9043026171264 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_6 : testMixed (fun j=>(pick j).cap) 4738 0 6 0x574ac59eb0c28530aaf1710c81572a8e13b0e846c331a22dee694e6bfcd7c72615dc44d59af277583b249568ab96ceaa4de2895781dc349434fa76ef42c182b0946cf3e82002d40862c551f729e861cc4320930cd76e40b15cebfe93037114dca276d4409596293380d3829ac69309173d999a2e1c71fc90a32ca94876b55e278cc9729a7021349f67362db21f8fb173cbf81a670ce56d3f6a384a96500bc3dc2525f7d126ea1aab616dfbc5a126e9c76943e9f529d98ba32593b715775627e9833022 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_7 : testMixed (fun j=>(pick j).cap) 4738 0 7 0x8fcbf7174496d626ab45940ca577fb0360249556ccb5d13d69b76f9346a276fa48a03a81a3f1e47cb2ca162497790f4589556d7d7a1c1f566f0108e941798049c890d3eb52ccbdd782c3cdf9ce80841b529bb70797cbc461480d2f715b831e40b77663b54de68de9619adc96f91d96b04062258fc05dca83226caef801c21597b16e760aa864a9159 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_8 : testMixed (fun j=>(pick j).cap) 4738 0 8 0x84ba7b963d25984aad29e4d0427e2ae7648ef5673ea9955fcdd579831c533d0575482aa242cc845e729cde72b968ce3b81d7920e8cd37e5662bb14fab1bd68c9d24bb2b4210cd727d5b6e591aff7531c3913a2c6a8ebbcb982f1ed (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_9 : testMixed (fun j=>(pick j).cap) 4738 0 9 0x42bd8db1b76bd39d9a5502351cb741b8f0e154baa954410d088ebb5d5909cf71eb749914ab16b53d7e2a0bd7674b1f16c0bba591ad1dc32f10 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_10 : testMixed (fun j=>(pick j).cap) 4738 0 10 0x7b3c40565acdc61ebad9f5e9d470f2a36284b545b133be2ccc2d66649fe0b89bb (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_11 : testMixed (fun j=>(pick j).cap) 4738 0 11 0x13c0e726fd33b1892c1c5acc4b5deb1c0 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_12 : testMixed (fun j=>(pick j).cap) 4738 0 12 0x742b4ad412aca (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_13 : testMixed (fun j=>(pick j).cap) 4738 0 13 0xec7 (parts 4 0)=true := by decide +kernel

theorem first0 (tail : List ℕ) (mem : tail∈parts 5 13) :
    ∃p∈plans,List.Forall₂ (·≤·) (0::tail) p.cap := by
  change tail∈(List.range 14).flatMap (fun b=>(parts 4 (13-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_0 : testMixed (fun j=>(pick j).cap) 4738 1 0 0x210ceb47e53f71decec287e40c886917c6f32c30d0c5766a82bf9c04da85742c221c917e77237c155c4401ff2cf8d986767942dd95e8d0287715c2050e0048209f11b0b6e82325f924cd3e4530b28f60d6234a3969fb458451b4409bd0e908a02af8814a1e89c46a0f0ccba7bc3b98f7472c3f13e1aca44446d929f15691142aa2dd1054fe686d15fa34c9bc3302c19550adc6c72d6972c40e34445d856d6044920fd9a40dbc8743c58760c2c4cc2df11b43d23791e61d90ad67f13a39d04fc47ea43e22dd0188a43a584c4b2a74038fa1fcdf88683960f961145ae2f4074cd6e7a10ae9df11927b426285f518e7a034ba028d482c81f213f4db10b31fb200c4124b810b9cf4c0c2933d59830fd870e10e2264b2e2cd0e14010dc885d27a8f98a043ea0e8080d9c614024b1e0455e86f2479c4ceaa34e2a314e0d2c829207960188c7b35f00b64dfe7ef317287085426b1af0608ce83411fc1fdc8c04362710d409884811a420383a86b4263911c8c67868471a2cae47127c285147aa47315b33107f66ee1b61f7917a8c024594a030635c40994251165181601350d7a67e2828a7d1b264844d934dc2e1f32b299b11945530b614982984622d918789f48403881ff4bbe51e1522314dcc41a10899891542a23b81900536472270941c9d828b36e8ce441a73c0e59d08b8872931e137d7f227129799dc8bc44d4209c80d4029e0a81c30404410233949cbc28ba3851d883ce7bd0b08f482ee6783119428e9c6093679e309943b4338a018f3a1ac3438c749d64dd4418e3ccd70ae1162070f728b62e09d94d7221f4470d0108a685385a24d1a07d54549fd055888d3309a68ba282e42a98ccf542d43831c748947492a922310d289111820883d63bc3bfa0810023d63c712d902a2334619a991646803079894bd250c4630b491bc6b03c00ae8f4a7a925299d49dc59214e1d504146892f0086d0627c125d973cb8a85b38196d0b9869819c121845c5760ef30411468d81649a105407113621f2d1906f23379b5458a8d7 (parts 4 12)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_1 : testMixed (fun j=>(pick j).cap) 4738 1 1 0x3658860c4483a2fd9b8cd5274f27c073444a7cd3269e282265f52ed15108d46c92ee9ef8d781324f39c88ab039590f8794f2e19b92b9ffcb0a5f128f9c10722a1f14387bc6780d733b21a86e87e82d80a10b526452421b942a67ae21c8724e4a12440d906c8443d036893c0a227bf1bd1544da447f05e9db01b721720c0798c361bd2aea2c4a2a80d10912bca066682a831dd08e69307218608640e528e0839dd859a2cc96888c260229d933c9ee7f0265a1121722d12d50e5ce0a69e15e99c02e22993ce0b70c4c44131216748fc0af1290f7883c6f71ef94890e05872513ff0fae6393070c8c1c25302b00ee02528390a391110e60f251b033878a6372cc16042867d40fc1214fa64b739f8fa0aee49c3c284815c23eb33d10e8a7440b1a4a1341ce73822883a8654539193116829a4462869a088fa5a40bf1cd84ce1e4326060482e8cf32f91f089e5962b118c5050524453873cdc42a9333a2d4ecc62b1fe0cc499a89825a202d810646441053ce540cf1bd95382c1063148ad542965326e31f60708c1f20e10b9d5660727b152018a4e31c18d6ceb80ef225a15e2266493ba034cb1051924c15f5f6c6500939df4ab87a605f9d581ea3e00650b90d3a1f22788528794405272c5743aa7a809d1f68f2634534da2482468581000e18b1c61a2a1175855a63837b1870c205b85431f8119a2b409613a026038221a9c08a6e6c51369938f621f938b92343dc6ba29721250d65351a793d08ca8332da9da0a4031337484e06386be14918a836e6352502cfcf2076724d14cc9827693d1192882250e11694f4dfc7f92d09ebde228d5 (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_2 : testMixed (fun j=>(pick j).cap) 4738 1 2 0x105e8002a60d44e8c7e740487a109c59e3f58f642c86301e59ca11726c80a416448b816f93590ccb58e8242883c46ca32e1020dc0df716b3dd150c9f61281d146f10047442de1f982bcf721c68e789aa49e2e69b8112e26f3d3a0d8e687321082338c8ecad40c07e85825ab1e01ff09b04b93660600ccc0ed383886479c5b61479344f9858f31ea37097846b432904cec65ed0b38da10a8136256b6f4b4e60519e8a18fac69407d136c8be5132dcc028ea06b8259900c9c90e546112309d465629a1228d4a5c34338550bec1783e41190c3240444797385343883b79e20ef216941503b86be5fa28b9c3c7e681e1ff1f70f646080af94b0af21db07d9a850c022738d0cb0d1028e22614d8ec021d2c81c2466a84f390971c93ecd432da28427a4583740e04e3242d2b183d88ee7c73a503f0ba87db1d9194cdde7183e317c87e880f14610e09f21c31dcc46873ea603259a3e142c8744e8e84de064109a9401a1e71b1109800e1a7e92b8132040c6ac4240ee894e5f43bf0ad500e12d359a1689207fb279088cffc5d03600878db85e725d0850d765c6233366c45eba41d01854d646ca0b115f02ea6553bb04dc90e61446615bc9866f53368da45885643288d08b907242df97dc9362133d61ce4c247bb (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_3 : testMixed (fun j=>(pick j).cap) 4738 1 3 0x40d18bcf3086122a05c0cc87372291ed8cfe86c32ca188ed612e38b19c89a05fd1571f24d6c48307e9c8cbc65312470e0114416e39795783fa89f2f597b0cfa4572a585548566d63e520d4d4484b0660d9c81a5892e11db8fa25d90f81ed4fc858a09fa11a4ec3a718f91b8ae25160e7194896430a0711994bde7910b5082cd0c22434905e48a02ab32d3de8b7a735065948c7a27a346915d4e380cd4130d6081859c2f11ec09a42a71fd12a49c06ce075969861a4451fa8fdcdb643c25e8e1c93251d2883d4025eaf421a22b8bfe4fc1ce84442fe7ce2610fc8ada36125f1794ad03bf0a910ed6120d43c203588b65a34530374ad2d840e60d5a1ce10e37c8f18eee85245293a42f67c42091e3ce8a63e0ecaf6468e3921b79b1899259b13987b08e07712951aa89ae86e34c99a83c43e32ef1448fa444843d1a34960a1b2b3925d07c1d221296cc3a24b108f0df88e917a3cd11d918886316390dca2879f19fa090b162c3 (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_4 : testMixed (fun j=>(pick j).cap) 4738 1 4 0x2b14321a30a4a8102448b18c2620821191c4af67ad16ba1e4a5640e1e10b6ce4c7520c220f49585450bb1c201e08851b88804be05db11a9c785604fe2148ae49505af42117611a279b40b107c9485732b31f4087e3fd1a69e24fe452959810f518263f40e928d0b80f811a0564ca854d3998e986c667b0b699081e685e31d1e789ce63635715e08f66e172d11bc46260b169a2a01d03b73988d316dc55b25a8eb8e7c75341088e1e567f527784d07629ff1ffa0103c281120b15f83762cf42610a10947141991bf504e26c4389e90d823d33c6a224cf23930b91174980df50b310205967d93758a8c7da7f84f89de0dd86293611368bd489a0908f1d0a62a8355942c8ea6ad42b1cc0f2c82c (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_5 : testMixed (fun j=>(pick j).cap) 4738 1 5 0x3cc9000a827fa10b0f6cc227830d81dd47365d53aba2f0c02494402942073069143b0d4880c3c916a9b4c3e26cd0a10c60cc65592a521f441e5d329e05ccb951ef2c10fe42ac67c2a01318746de42fe0ea85121461c807d512087b0f6974905a2bc1cd3c242d044083b1da89544a12aa836886063b1f09abc93a72e1ce1558a0260338a963424a7b83c918d0c8889e0999d0cb405e413ba2b4dda37c1b20d6899c6a70ae1a54cb83341482254c584ab09dbc9101073b46e87d059460445790bcb182a6 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_6 : testMixed (fun j=>(pick j).cap) 4738 1 6 0x40b9f08b625042f305ac9ac65722108a43f8f2f3068fbcbe645534e0accf0e6df337193c80456a06e2200732ebd11315b115883f314232c79046924421e0b283a509c91e4d1461f1aca1981ee4ae1b505d0c144a61e08d2cb9274c3680a5107647a3dba220f2a151710106504a5061b98a548281e33e29b5c6ae4431959f7d10e51a2f70af8c4081f (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_7 : testMixed (fun j=>(pick j).cap) 4738 1 7 0x167136512c3ee33017702f84011d992448123153ad8568db436d2c99e089e62cc3f08498c426fa21888a8c5a24973f8e903d44ed3e01ad4eda8863218a5c85873a37509e9904ddf2ff2358de2ec4095a0c0eb05471061fd8a5a832 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_8 : testMixed (fun j=>(pick j).cap) 4738 1 8 0x2210ef444942817009fe6582eb885512827d1b7137084c7cf2400adcd1c1632d41c9cce66a32fc0560dce74d1f11afccd275f3619cad1b6834 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_9 : testMixed (fun j=>(pick j).cap) 4738 1 9 0x14e989d16675e4580c7836c7512a79874c648b81ea07dd05683742f9d64fba2b2 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_10 : testMixed (fun j=>(pick j).cap) 4738 1 10 0x11b42a541e1484d0665e40921d43fc7e3 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_11 : testMixed (fun j=>(pick j).cap) 4738 1 11 0x45a1d75156859 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_12 : testMixed (fun j=>(pick j).cap) 4738 1 12 0x838 (parts 4 0)=true := by decide +kernel

theorem first1 (tail : List ℕ) (mem : tail∈parts 5 12) :
    ∃p∈plans,List.Forall₂ (·≤·) (1::tail) p.cap := by
  change tail∈(List.range 13).flatMap (fun b=>(parts 4 (12-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_0 : testMixed (fun j=>(pick j).cap) 4738 2 0 0x19f086043421a1a18aec3642bb10d073444a11611007fc2262200ff8c4811633b15c04f827c13209f08803fe1650b2879469419b0b28b0852c2b8102881448813e14387bc07e0d717b07204441651330a105542aa1110b082a62bf198072434a124102881c68815b0ad881c3f61860ad82143b01fb05e88881b61e90ec079818c1bd0d887a46502bf10904c426227b09889e4502026072081c3a60e50ad85742ba1fb0e985f42fa15d0ec029859002c0be87a42882d1104882442e21715e8a4c2e229910e0b704381c20988b343840af12907404061400a002443a02030e9850069c15d1578c8c1c231a0be81d02522d90a386885900f2135833830418211f88242862170fc028c5261821a407503a821c042048059a1c20a285144a82b61a485141ce1d010183a82801830c18abc29a1071600b0030618d0bf05384ce1e406186043e603416c8a7c2d816c0a605304d61f30c1073c6822a90b60a9029828d1a808444221ab151075016829b145853c41a0cf024072c2c020d0a2872c2962b608182504e403b13885402a0202101060c18a10a14f05403ce0ef0b085842ee17714f834c0661e702e85843e617709386b035816c05f85301ea07806501c44581f20d605281662a410f887c3aa21109d08b05442981560a6c2462ac10006d05162d419c883455a1cb16a097c4602300f587ac4e22b409608c02601eb11988cc53c15013688081601f91198b483dc08c15d079c6101610e305dc5a429c105082857421b10d84e06382651490a7021e20a18e869843622e11707783bc22c1648b245402a01168ce043e22e1a0077858a2c5 (parts 4 11)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_1 : testMixed (fun j=>(pick j).cap) 4738 2 1 0x43021808e073444a11308987a02261cd11284c82c8132010079414019b0a4079411216f14384c81ae0d70f783c41ae049102066c2321530a9872424812809206580cc1ef19e035c2bc0bd05e836c1b62840f302f437a0db0a984484241c910804901c80e407283941c820e12e83943ba20e06f060017a0ed06d88645a21e614786f457a0420b885c44242dc01802bc15e2520b382bc1c8136022839449820e11903841c214107d04a425214707083c81e40ce067015828e1430a183c83f00ce0b88a645ea120090055024017808582bc1ce0e707503a81540e719305341d416900403b82fc14d070879030218109485f828e26700983c81880ce07d873c55203a0a1892c3f028e0880cc439e21d034053c19e0cf0a7858019e2910a5858027a291073852c0ee0ea19503d818a0c50a683f01de0ef0eb83142fc0d306987901de181007890024e05806982fc17e0f507a83281941270f905282940bf09a83d43aa0ca09d04e868a123091880024614f100033c55a0980b0014031812d0a584b0258130098088c38e2b409600f42601f906288503dc18b13683bc45e1f91a782583dc0d30b102182ea13809c04dc24e1b70db842417e31307a84e01942e414907c836e14a11688b41a42130ea8288274283 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_2 : testMixed (fun j=>(pick j).cap) 4738 2 2 0x1a88a283d009e0b205c02c81e80a405202de16f0b203c41e212e10203c429032e09405bc25006c07e857823e0f1008057840816e13786443fa2100f004a03f41fa16085541b02c10af06001da0ed066086430006107689bc4323160f8018c42016709f84d82ce1fa02204d850c00c07d03e867a18007103b41f400b0b5082c51e22404185e42342ab0cc85502f015406585e02ce29a14d04d86020cd0b483b81dc28608e85a41f40ee0ef84882be15f075876c1f60fb113889c2be32c147076c1f609510e8cd425e1540c485e027a13d00884442fe01a07b03d80e00fc07e05a41ec0ee0a90c801f80d4073035851812a0e183742be0090e6076c1f610e0e1889c0e613509a81542f6221110887440c2060ec881868e2b515a84b425a1a409e87b025a223192087843c0f611188503c40fc10f08bc45e08810a068c2c41620ba85d451813709b870c3a216208f05d422a2c409b87046840b81638a0826a2131098b104422c3 (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_3 : testMixed (fun j=>(pick j).cap) 4738 2 3 0x2b10b805c04fc0c90b804b83802080970ab81fa0fd16b83f425c16e0b70b6c3fa2ae0c200a02aa0fd0bb05541e00cc06608042dc0df06607f43e013f09f82e427e31f0aa873839c0c7071038839c0cc0b5082c1c42240bc85e42d41f0065832c4d00cb076033419a0f811a056419a0061538a9c6140e207583ac1e616a10582c84480eb0bc8c3455612f01e04bc4620cb08885fc1d024308885fc19a23c0dc85480700d406a03581ac15206e83741a80eb06b007021c25706e89c03761cc0bd85ec21c2610ec84bc3b226c12409cc0f41ec08885fc4e61ec0b90a203c408a0b300f85961520f10a8c1a827f06b07483a41d106e847823c1cc090874821c2a80e88b1c23c1dc19f85ec4f02c3 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_4 : testMixed (fun j=>(pick j).cap) 4738 2 4 0x1588b1841020810b06fc58c2d70350b6c3081840bb03c01e017610083c046a23515806103882b916a85d80be0f00110c604021b81a688d441e2b002f05cc5720f807c05642ac0f811a05642da16d07983cc5121460b681001e61d60f688c433a0e80740b4c2d00e807c08d02b202411c036808613409a05b44700f30f083442681bb0840b3c24a1e119909b02042310998b4c30e0e80b905c86981660b305c85962a30ae05984700a11480c8826804c09d84842421e115407d05941bb16784842182a6 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_5 : testMixed (fun j=>(pick j).cap) 4738 2 5 0x14288583601b010b05ac0a218a0d808a43f806516a87c42841420f88acc28420f0b98d482e615606e09a43e21560a1041828c1460fa87d441e1ed15e05cc2d001d09c85a02ac0da06d01d41ee00d06d05d051214612f07d424a1250f684cc2662bc09989dc2d015113b86e82b815c0d083685201e30ae04ec27633405207d03e82ca09d86d424a2a6 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_6 : testMixed (fun j=>(pick j).cap) 4738 2 6 0x16705ac2d62290fe05ac2f82b308208a43f80dc06e05681b822619d018844c2cc057049827222806e04e41ee0f711305d03d40f71a5819c2e829414a0a5c2a215109c89e82a229514a878c1ee19a09585d03c60e31060af857c32b (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_7 : testMixed (fun j=>(pick j).cap) 4738 2 7 0xb382f826e0be0c542b417c0ad085421a12609308a82b401b11507a84921631660a5c24c1aa03b056045427a12484ac2561ea1060830256280 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_8 : testMixed (fun j=>(pick j).cap) 4738 2 8 0x14e824c42a21513e8c7836c2b70b1858c4fa1580ac07dc2b027515b86f02c62b2 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_9 : testMixed (fun j=>(pick j).cap) 4738 2 9 0x53a1b608c06d85d61f705b07dc3fc2b2 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_10 : testMixed (fun j=>(pick j).cap) 4738 2 10 0x1528a943fc1fe (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_11 : testMixed (fun j=>(pick j).cap) 4738 2 11 0x32d (parts 4 0)=true := by decide +kernel

theorem first2 (tail : List ℕ) (mem : tail∈parts 5 11) :
    ∃p∈plans,List.Forall₂ (·≤·) (2::tail) p.cap := by
  change tail∈(List.range 12).flatMap (fun b=>(parts 4 (11-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_0 : testMixed (fun j=>(pick j).cap) 4738 3 0 0x67c1b208e06c822c1160d907d811608b18c84581842e90100bc01403120458a5811224418c80fc07e2f60e400fc4cc0490e40ed423226614b06948401a512206580cc18601f821410a1c80c302c410a09d06303183621b1194044860627b0d2809804c27914080984943da12e86183ba08506f029805802c16805102880a606300b03620420a2185c60624501809ec48a279140809812209102289a84980911190c1063414103a01d06d60a60d100b077c0740a2015847e1a21268bc41460a312c09605ea084187021048a2540858fa40dc1a00701398154091068041c20e047004063431a14e083830c18607401a00d029c1a2009830c18841d01a067c47e03a21381fc51a0a308809603560b403402d01080480240b9c5ce04812a040c12809401d80ec0ee10304a09c807610a182841c4aa4780eb863421414e01980cc0ba05d00780d065e05806080cc5c405d03c01e00e20711740eac1660b31710a340f02df03886ac53029805a06d036830916e86d009009812f8140318329194897c20609413900ec38e3051d680f41600b0183042811808c0cc0c201601c60e3025878808c01982180ba2e10e309944ca10f087842434c1a618781e04c607119b116421e2a105986981a430f16f828866c283 (parts 4 10)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_1 : testMixed (fun j=>(pick j).cap) 4738 3 1 0x8e0a2823809e16f00800400a00100bc01122de12b0ba4040049050046423204904480d80cc06c0cb019823e2f800801245da02d08c86442240e90f00fc06aa19603302e81b01dd06f09745f01dd16803785da0611e78108084112018018c06035517f0b8008a24c02208c808a00c0a080ac1bc07d1f605045a000b02b0bcc49a24d04181082340560cc8ed806010b17f06802160aa055068008a242004002046430408e85040102e60ef848802601306203105cc05601d00e802624b062044022009503401a061c2600c484f021602a00886800ee01a0550e2c0e007700709540101d70298c80666255073003c01e12a02c1694026009062003c48032f02c00e80e624b1de81542200461c28cdc0d030916e8be413005002806301301a402806304b21c703b80f407a057183071c31618b01e92543ae08804b068c3160860430b8401e24004b0160212109043010422a26313187045d00b80848a081a40d21778288144283 (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_2 : testMixed (fun j=>(pick j).cap) 4738 3 2 0x9e1450c5c13c0c904909583803170e50eec0d8256036004002011f1bb80403221e00f000a00d80d817f847c1b001017f81840c20df0c88c580c606317002e408804400600300880c7132003003000b0058bcc0c2083041802c2341990318c6c4d000a076090848404417e847401800617e877c24411d0d98c2c0161df09102c847c083185846812a19901e06244c001100880680340110380c0403423c0dc81c007011d073039803212a0910ccc0120090cb807025425703981cc01205502a8f7012a26117c82a04c018912406900f401112c869003437f12c81c064808a05480f81100880d189d04e80e620382202541a301909d001211508a81b43820b805c01cc5041dc02a8bbc4f01c1 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_3 : testMixed (fun j=>(pick j).cap) 4738 3 3 0x13f032438027e06486fc4761c003508ec05025a01400c44b423b212037c1be07b13e02e40500b912d031c0be43e011031c4c81b806f8b585ac31b02f03b017240a0760c5000c00606389903660061d801681640270d981005ac1d601e00f033a26812183b062823c04086e407002400306e408603817906cc32e01c00e0344164270084065c0382fc13080f020407a03d092030e07a1218a2011408a01f00f851003804509fc07c0a11e68c884a004c13f865c0382fc12b8f5c4e01dc0ee02f8218278 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_4 : testMixed (fun j=>(pick j).cap) 4738 3 4 0x14286fc0d406a22b06fc0a218a0350c9c3880650e2017c04402202f86e004438c02f017838835d00b89a40be251011041860e1b802001003ac19d02f067409401d120809004824102181d404800d186010c1a22f208401006181d60810c9420418711d019030e34612086e85f60240d08284086250026013038a0a105203444a004c08406d421810c (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_5 : testMixed (fun j=>(pick j).cap) 4738 3 5 0x142814431405103281940a218a0820c9c8d00650ca89444a210619d018809a106057007403a22800e89a40ea00d00684180ea25e006819ca9232511d08e868c01d0dd0bec3421a10dd01d45f400d1aa02907120e312f06d436a0a4 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_6 : testMixed (fun j=>(pick j).cap) 4738 3 6 0x8d86421040820654642195031018821a0ae114065445001b29f86a00c406703382b85d41aa03b15841042fa0cd06686a80e307186680ce280 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_7 : testMixed (fun j=>(pick j).cap) 4738 3 7 0x137024c4dc10d1c7006c03631000d84343540760d501d803627518806f06c4280 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_8 : testMixed (fun j=>(pick j).cap) 4738 3 8 0x12609308c0ea05d61be05b06f0378275 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_9 : testMixed (fun j=>(pick j).cap) 4738 3 9 0x8c02d82300b6 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_10 : testMixed (fun j=>(pick j).cap) 4738 3 10 0x32d (parts 4 0)=true := by decide +kernel

theorem first3 (tail : List ℕ) (mem : tail∈parts 5 10) :
    ∃p∈plans,List.Forall₂ (·≤·) (3::tail) p.cap := by
  change tail∈(List.range 11).flatMap (fun b=>(parts 4 (10-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_0 : testMixed (fun j=>(pick j).cap) 4738 4 0 0x8e045811608b06100800400a0010022c11203f01f80fc04004905000fc11604904480d80cc03f01f819823e03f008012418c02d058821413a0e9013009804c02603302e804c08504280b005802c042827414c02c0160108084112018018c060026013024408a026022024408a00c03a00ac0e807d01600b00e800b02b029818c02c0418108146056042021006008403701b81c0026037024408a04700400201a014e061811c01003401a029802601306181d006803401d00e802607f051828c0680950340120090084024012012802a00880ec0ee01a04a00ec076077007011c01003b02980cc06603302e803c01e03402c00cc02600902e803c06807102c00e806607f02e81540f004603882d00d00b404201200900500280120130103028025007603b03b80f407a05701d842811808c01e82c016008804b023006603302e817401e03404b016011803304301040f007803881c421e0b805982cc1a40d203c02880e21ab (parts 4 9)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_1 : testMixed (fun j=>(pick j).cap) 4738 4 1 0x9e0100080040089010008014002002480d806c066036004002002d016804009208901b00a00d80d803302e81b0010024818405a04202101080600630180114088044006003005602b022803003000b00581f40c2083021002c0ac03003180c015400a055011401000800401140180060040378026013009802001605601d004c02608301784680ac06801e00c00540110088068034011038003801c008004014c07000e073002001e00f02c004c012009007803c0ac03a01d004c012055007811808c06803402600a005004c014005401104c00f403403d02b81c00ee00e01e802011005304b821807a086007803c12c058019004c01204100781b412c05801d01cc10c04102a828808c0a2 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_2 : testMixed (fun j=>(pick j).cap) 4738 4 2 0x4f024812409e036004002006c008004005006c01400c4020010030818402007b031811005000c006011001800c005802c0c200c00c002c016063005002817200a022003000c00606380d4018006005802c164027041810001609501e004402201a005004403401a00881c007000c0030064032038004802401200b00e01cc0e6009004815403809505400f015007a008804403401a00881c011401a01f00f80e003804502a407c01904400c8064009004845403806d05c00c80e600902a81540da095 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_3 : testMixed (fun j=>(pick j).cap) 4738 4 3 0x6483240d406a01400c405003103501ec05006501400c404402202f837c04407b02f017805000600300180be006003016804e02700301000b403c01e03b009401d040809000c00602180e004800600e0070070027027010003801c01e00f00f407a03d019011403e01f00f807002400300f8086038026013005201c00e034416404c08402f803810c (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_4 : testMixed (fun j=>(pick j).cap) 4738 4 4 0x3501440d4051032808804405f01100880bc01700b817c02e02202f810004404002f007403a02400b810c04800d006810c0ea024006810008610202f019009401d03200900480a1021813004800d050810c1a204c02601001420a4 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_5 : testMixed (fun j=>(pick j).cap) 4738 4 5 0x1440a206502881940ca051031013409a01d00e807401a00d00681d401a00d03382b803a01d03b0074104075006803414807507180340ce0a4 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_6 : testMixed (fun j=>(pick j).cap) 4738 4 6 0x82024c0c4062057006c03606200d819c15c07604101d803608207181880ce067 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_7 : testMixed (fun j=>(pick j).cap) 4738 4 7 0x12601b00d806c0ec01b00d81d803610d (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_8 : testMixed (fun j=>(pick j).cap) 4738 4 8 0x49824c2300b6 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_9 : testMixed (fun j=>(pick j).cap) 4738 4 9 0xb6 (parts 4 0)=true := by decide +kernel

theorem first4 (tail : List ℕ) (mem : tail∈parts 5 9) :
    ∃p∈plans,List.Forall₂ (·≤·) (4::tail) p.cap := by
  change tail∈(List.range 10).flatMap (fun b=>(parts 4 (9-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_0 : testMixed (fun j=>(pick j).cap) 4738 5 0 0x1f606107d81840c202e01703ec05c0e500d806c0c2058817009602d01682c413a0e901b030003c24a07c82e81620b104e8b6805a09911c82741d205902c89a80b224a05d09a805602b03481a403002b04e81f40d22f111c81e448c0d903701b81c000a037011c08e047068038008e01f01583400fa069023893c0b605b0a481fc0fe07f017816c33e1850c284f005402a037038005406e068003801c04703f014c4a600e023893c032053060808416e007127016c33e0c106081fc0fe1930c9811808c3370c282a04ec06f09e09d805406e04e038020005702b834033000e023815c0fc05304b866016e24f05602b035c0c1019066008204105601b433e2a10608a840fe0410c98e2808c2d8 (parts 4 8)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_1 : testMixed (fun j=>(pick j).cap) 4738 5 1 0x8282481241ca01b00d809602d016812c06c03606000c563204b01680b413207b07480d818008001580ac0fa01800c00ac0fa02d00c00ac48c0e9005002833800a04d02e803e01f01580d45ca01801581680fa02700100bc05e24609e00a805402a005005001c00e040814c01c00e00f806403207d0070b941e80190298e5014a23e0c800bc08c04605401bc0de02a01504f04ec02a02b815c01c00e02b815c0a609700702a40ae01902980c806404102081040da06d11e80c832804102082f808c046 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_2 : testMixed (fun j=>(pick j).cap) 4738 5 2 0x4902481241ca06000c418003100281ec05c08006000600300180d7806003007b0050028014080005026806a01800c016804e02700c06400b4087005002809400a040840446e01900c80d57d601800c806414a027027064003203705403201501a700501901520a90018bd0202016054806403203201902a405201903680c806423e0c802f80da06d (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_3 : testMixed (fun j=>(pick j).cap) 4738 5 3 0xc780c406207b13e00c40e403113101ec4f801700b80c402e05a013809c09a05a043812810204a00b82042020a7040816804e02702702400b40870d3819009408103204046fa08105e040411e029014816822802702700a417c0be (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_4 : testMixed (fun j=>(pick j).cap) 4738 5 4 0x8d80e43a9039005c02e017012805c09a04a00b805c09401700206a014e04d0480190094064025005c0c808f047871438a30704787141201da (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_5 : testMixed (fun j=>(pick j).cap) 4738 5 5 0x11b02d409a04d05a815014e0a702681344562ea041029c14e0820d4029c09a1da (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_6 : testMixed (fun j=>(pick j).cap) 4738 5 6 0x46c05402a055c10405404106a013e082 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_7 : testMixed (fun j=>(pick j).cap) 4738 5 7 0xab86f837c157 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_8 : testMixed (fun j=>(pick j).cap) 4738 5 8 0x1be (parts 4 0)=true := by decide +kernel

theorem first5 (tail : List ℕ) (mem : tail∈parts 5 8) :
    ∃p∈plans,List.Forall₂ (·≤·) (5::tail) p.cap := by
  change tail∈(List.range 9).flatMap (fun b=>(parts 4 (8-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_0 : testMixed (fun j=>(pick j).cap) 4738 6 0 0x8281700b805c12e01700962da02e012c4b801e07c80780b804b16d026413223902c81640b201e02c82ac0d20691ba82ac0d206904c81e40f20d902c816433805904d0b8c03e01f05580d40d201f02d816c29206900100bc05e05b06c86145dc05202c805013606003f01f816e09b00f81f80fc021010801c00e05b02d85240420b700380bc0b62d80c281bc0de2ee037827020010012d82705c609b12d81f80fc09705b82dc15807e056025c04207c00382b00b611711e88f43281940c982b022e2d8 (parts 4 7)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_1 : testMixed (fun j=>(pick j).cap) 4738 6 1 0x82812c15a04b12e02b4096099002812c05c08005582001fc0230d782641320ab0ce067013401f000807c06a01f00f82ac06a00200100bc05e08702900500a409b00a026c03e01f05580d413601f07a064814a0a500100bc05e03703781bc0de052037805013609b0018bd012e01600f97e435c09703e01f00520150d7025c14a07c0ca00bc5ee1ae (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_2 : testMixed (fun j=>(pick j).cap) 4738 6 2 0xc7863c00a00501702000e4080002846c05c08004d00d446e09a01a88dc6e419204382ec13408011b826806a0001a9864806a04e027024006e08706406a434e003001805802c00305e00d402c029014864814a0a502700a45ee037 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_3 : testMixed (fun j=>(pick j).cap) 4738 6 3 0x63c0e426203902d411a072012898823608705d8bb0842353002013809c04e048021c17622b0d380e417808f01480a405211402700a40521da (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_4 : testMixed (fun j=>(pick j).cap) 4738 6 4 0x3901c804a07205a8150008025048001045603901c823c072004047823c120090 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_5 : testMixed (fun j=>(pick j).cap) 4738 6 5 0x16a05402a055c16a054115891c13e1da (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_6 : testMixed (fun j=>(pick j).cap) 4738 6 6 0x2a01500a809f (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_7 : testMixed (fun j=>(pick j).cap) 4738 6 7 0x157 (parts 4 0)=true := by decide +kernel

theorem first6 (tail : List ℕ) (mem : tail∈parts 5 7) :
    ∃p∈plans,List.Forall₂ (·≤·) (6::tail) p.cap := by
  change tail∈(List.range 8).flatMap (fun b=>(parts 4 (7-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_0 : testMixed (fun j=>(pick j).cap) 4738 7 0 0x8282b415a30200f00781f201e00283e405c01e07c80781fc0230d783f80f207906c8eb060001e00083e411c0fe0bd05e829200200101e40f20d902900500a406000a094c0c017a0bd008400e0070038938042021001001c0f203706c8320138052080005020006000182704a601612d85e86c0021010801c00e01508b852404207c003893822e117 (parts 4 6)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_1 : testMixed (fun j=>(pick j).cap) 4738 7 1 0x5682b400a00501702b40460fe002808c05c00100083f800202300100080040d500a0148028052000805075e00007a03d035a00200103d006e0c802900500a4003001805802c00305e01f002c07c00a805422807c00103d002a037 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_2 : testMixed (fun j=>(pick j).cap) 4738 7 2 0x1405c00500280b811a3e7012801423602e05d8bb000000000206bc00044e01b832000600300b000c006016000000c17811400b067833c037 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_3 : testMixed (fun j=>(pick j).cap) 4738 7 3 0x8d823404a11b05d82340080251bb001017603901c891c07200408a067833c0bc (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_4 : testMixed (fun j=>(pick j).cap) 4738 7 4 0x4a00401280100720390020094072004 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_5 : testMixed (fun j=>(pick j).cap) 4738 7 5 0x188891c13e09f (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_6 : testMixed (fun j=>(pick j).cap) 4738 7 6 0x9f (parts 4 0)=true := by decide +kernel

theorem first7 (tail : List ℕ) (mem : tail∈parts 5 6) :
    ∃p∈plans,List.Forall₂ (·≤·) (7::tail) p.cap := by
  change tail∈(List.range 7).flatMap (fun b=>(parts 4 (6-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_0 : testMixed (fun j=>(pick j).cap) 4738 8 0 0x82807800a00500f007804601e002808c05c0010008078002023001000800407900a018002801e000805000e000003801c042002001001c06e09c06400500c0003001805802c00304e008400e0070038054042021001001c02a037 (parts 4 5)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_1 : testMixed (fun j=>(pick j).cap) 4738 8 1 0x14046005002800400200100100040040140008004000000002000800000201b805000600300b0004006016000000c02a07c001000802a015 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_2 : testMixed (fun j=>(pick j).cap) 4738 8 2 0x280b800a00501700000000000000010006003001800000000300b0000006037 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_3 : testMixed (fun j=>(pick j).cap) 4738 8 3 0x4a00401280100720390020094072004 (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_4 : testMixed (fun j=>(pick j).cap) 4738 8 4 0x2001004a004 (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_5 : testMixed (fun j=>(pick j).cap) 4738 8 5 0x9f (parts 4 0)=true := by decide +kernel

theorem first8 (tail : List ℕ) (mem : tail∈parts 5 5) :
    ∃p∈plans,List.Forall₂ (·≤·) (8::tail) p.cap := by
  change tail∈(List.range 6).flatMap (fun b=>(parts 4 (5-b)).map (b::·)) at mem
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

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_0 : testMixed (fun j=>(pick j).cap) 4738 9 0 0xc0804618e011800400200104700040460600008004000000011823800004f06a86a40c0060030000431008e000005402a1ad1bc013c02a015 (parts 4 4)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_1 : testMixed (fun j=>(pick j).cap) 4738 9 1 0x1180040020010008000000000000008c35200100080000000150d6800002a015 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_2 : testMixed (fun j=>(pick j).cap) 4738 9 2 0x11a0000000000352000000000000006b (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_3 : testMixed (fun j=>(pick j).cap) 4738 9 3 0x46823411a0ff (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_4 : testMixed (fun j=>(pick j).cap) 4738 9 4 0xff (parts 4 0)=true := by decide +kernel

theorem first9 (tail : List ℕ) (mem : tail∈parts 5 4) :
    ∃p∈plans,List.Forall₂ (·≤·) (9::tail) p.cap := by
  change tail∈(List.range 5).flatMap (fun b=>(parts 4 (4-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness9_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_3 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness9_4 r hr

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_0 : testMixed (fun j=>(pick j).cap) 4738 10 0 0xc7023811c0d5009004860004f027813c3100120c4023831006b047013c09e0d5 (parts 4 3)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_1 : testMixed (fun j=>(pick j).cap) 4738 10 1 0x1aa012009035402401203586b41fe06b (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_2 : testMixed (fun j=>(pick j).cap) 4738 10 2 0x18881ac1fe06b (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_3 : testMixed (fun j=>(pick j).cap) 4738 10 3 0xff (parts 4 0)=true := by decide +kernel

theorem first10 (tail : List ℕ) (mem : tail∈parts 5 3) :
    ∃p∈plans,List.Forall₂ (·≤·) (10::tail) p.cap := by
  change tail∈(List.range 4).flatMap (fun b=>(parts 4 (3-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness10_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_2 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness10_3 r hr

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_0 : testMixed (fun j=>(pick j).cap) 4738 11 0 0x31c012009013c024012035813c09e04f (parts 4 2)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_1 : testMixed (fun j=>(pick j).cap) 4738 11 1 0x9004802406b (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_2 : testMixed (fun j=>(pick j).cap) 4738 11 2 0x6b (parts 4 0)=true := by decide +kernel

theorem first11 (tail : List ℕ) (mem : tail∈parts 5 2) :
    ∃p∈plans,List.Forall₂ (·≤·) (11::tail) p.cap := by
  change tail∈(List.range 3).flatMap (fun b=>(parts 4 (2-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness11_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_1 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness11_2 r hr

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_0 : testMixed (fun j=>(pick j).cap) 4738 12 0 0x9004802406b (parts 4 1)=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_1 : testMixed (fun j=>(pick j).cap) 4738 12 1 0x12 (parts 4 0)=true := by decide +kernel

theorem first12 (tail : List ℕ) (mem : tail∈parts 5 1) :
    ∃p∈plans,List.Forall₂ (·≤·) (12::tail) p.cap := by
  change tail∈(List.range 2).flatMap (fun b=>(parts 4 (1-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness12_0 r hr
  · exact testMixed_sound _ _ _ _ _ _ witness12_1 r hr

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_0 : testMixed (fun j=>(pick j).cap) 4738 13 0 0x18e (parts 4 0)=true := by decide +kernel

theorem first13 (tail : List ℕ) (mem : tail∈parts 5 0) :
    ∃p∈plans,List.Forall₂ (·≤·) (13::tail) p.cap := by
  change tail∈(List.range 1).flatMap (fun b=>(parts 4 (0-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact testMixed_sound _ _ _ _ _ _ witness13_0 r hr

end ToroidalSide50PairMixed.Two.Raw

namespace ToroidalSide50PairMixed.Two.Raw
open ToroidalSide50PairLayers ToroidalSide50Pairs

theorem everyCovered (v : List ℕ) (mem : v∈parts 6 13) :
    ∃p∈plans,List.Forall₂ (·≤·) v p.cap := by
  change v∈(List.range 14).flatMap (fun a=>(parts 5 (13-a)).map (a::·)) at mem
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

theorem two_thirteen (R : K→Finset K) (x y : K) (ys : List K) (nd : (x::y::ys).Nodup)
    (hx : (R x).card=3) (hy : (R y).card=3) (size : ys.length ≤ 13) (pairs : ∀i∈ys,(R i).card=2) :
    ToroidalLinkedPairs.joint R (x::y::ys).toFinset := by
  apply prefix_of_cover 13 plans valid everyCovered R [x,y] ys nd _ size pairs
  intro p hp
  have ok:=ready p hp
  obtain ⟨z,w,test⟩:=ok _ (triple_type _ hx) _ (triple_type _ hy)
  obtain ⟨st,le⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨k,rt⟩:=Bool.and_eq_true_iff.mp st
  obtain ⟨kz,kw⟩:=of_decide_eq_true k
  refine ⟨[(z,1),(w,1)],?_,rt,of_decide_eq_true le⟩
  change [canon z,canon w].Perm [canon (counts 10 (R x)),canon (counts 10 (R y))]
  rw [kz,kw]


end ToroidalSide50PairMixed.Two.Raw
theorem solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := ToroidalSide50PairMixed.Two.Raw.two_thirteen
end Side50NativeLeaf3
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := Side50NativeLeaf3.solution
