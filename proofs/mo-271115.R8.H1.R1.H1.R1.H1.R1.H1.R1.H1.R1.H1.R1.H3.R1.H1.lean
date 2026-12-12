import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Checked row placements for boards of side fifty.
Credit: @Katsurado
-/

namespace Side50NativeLeaf1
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

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies0 : List Policy := [
  ([4,4,4,4,4,5],[(span00,2),(span10,1),(span21,4),(span12,1),(span52,4),(span17,1),(span44,4),(span54,1),(span36,4),(span15,1),(span05,2)]),
  ([4,4,8,4,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span26,4),(span58,1),(span12,4),(span52,1),(span25,4),(span45,1),(span09,2)]),
  ([4,4,4,8,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span16,4),(span57,1),(span39,4),(span45,1),(span23,4),(span53,1),(span08,2)]),
  ([4,8,4,4,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span15,4),(span45,1),(span27,4),(span57,1),(span12,4),(span53,1),(span08,2)]),
  ([8,4,4,4,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span06,2),(span02,2),(span52,1),(span17,4),(span58,1),(span23,4),(span45,1),(span09,2)]),
  ([4,4,4,2,8,3],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span17,4),(span35,1),(span45,4),(span59,1),(span04,2)]),
  ([4,5,2,2,4,8],[(span00,2),(span10,1),(span41,4),(span23,1),(span53,4),(span26,1),(span16,4),(span34,1),(span54,4),(span39,1),(span02,2)]),
  ([4,2,5,5,5,4],[(span00,2),(span10,1),(span21,4),(span12,1),(span42,4),(span26,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)]),
  ([4,2,4,4,2,9],[(span00,2),(span10,1),(span51,4),(span15,1),(span32,4),(span52,1),(span27,4),(span49,1),(span53,4),(span44,1),(span04,2)]),
  ([8,4,2,2,4,5],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span54,4),(span36,1),(span15,4),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([4,2,2,9,4,4],[(span00,2),(span10,1),(span31,4),(span22,1),(span52,4),(span25,1),(span35,4),(span18,1),(span49,4),(span33,1),(span06,2)]),
  ([4,9,2,2,4,4],[(span00,2),(span10,1),(span11,4),(span22,1),(span54,4),(span27,1),(span43,4),(span33,1),(span15,4),(span35,1),(span08,2)]),
  ([4,2,2,4,8,5],[(span00,2),(span10,1),(span41,4),(span23,1),(span33,4),(span24,1),(span54,4),(span18,1),(span48,4),(span52,1),(span07,2)]),
  ([4,2,8,2,4,5],[(span00,2),(span10,1),(span21,4),(span13,1),(span54,4),(span36,1),(span42,4),(span52,1),(span25,4),(span35,1),(span08,2)]),
  ([4,5,1,6,5,4],[(span00,2),(span10,1),(span11,4),(span22,1),(span34,4),(span43,1),(span53,4),(span35,1),(span45,4),(span36,1),(span06,2)]),
  ([8,2,4,5,4,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span23,4),(span53,1),(span44,4),(span54,1),(span36,4),(span16,1),(span07,2)]),
  ([4,6,6,4,4,1],[(span00,2),(span10,1),(span11,4),(span12,1),(span33,4),(span26,1),(span44,4),(span54,1),(span27,4),(span25,1),(span05,2)]),
  ([4,4,2,4,10,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span45,4),(span59,1),(span44,4),(span26,1),(span33,4),(span43,1),(span07,2)]),
  ([12,2,4,1,2,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span03,2),(span49,1),(span59,4),(span44,1),(span26,4),(span16,1),(span07,2)]),
  ([4,4,9,1,5,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span34,1),(span25,4),(span45,1),(span49,4),(span53,1),(span08,2)]),
  ([4,4,6,1,2,8],[(span00,2),(span20,1),(span11,4),(span31,1),(span54,4),(span45,1),(span25,4),(span43,1),(span53,4),(span26,1),(span06,2)]),
  ([4,2,4,8,6,1],[(span00,2),(span10,1),(span31,4),(span44,1),(span48,4),(span52,1),(span25,4),(span15,1),(span33,4),(span49,1),(span09,2)]),
  ([4,1,2,6,4,8],[(span00,2),(span10,1),(span31,4),(span22,1),(span52,4),(span27,1),(span45,4),(span35,1),(span58,4),(span33,1),(span06,2)]),
  ([4,1,12,2,2,4],[(span00,2),(span10,1),(span21,4),(span49,1),(span59,4),(span34,1),(span25,4),(span35,1),(span26,4),(span42,1),(span02,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies0_valid : policies0.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies1 : List Policy := [
  ([8,5,5,2,1,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span14,4),(span35,1),(span58,4),(span43,1),(span27,4),(span36,1),(span06,2)]),
  ([8,1,2,4,6,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span48,1),(span58,4),(span49,1),(span45,4),(span25,1),(span34,4),(span24,1),(span06,2)]),
  ([4,2,4,1,6,8],[(span00,2),(span10,1),(span41,4),(span32,1),(span52,4),(span16,1),(span24,4),(span44,1),(span58,4),(span49,1),(span09,2)]),
  ([4,8,4,1,6,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span17,4),(span44,1),(span14,4),(span45,1),(span09,2)]),
  ([4,12,4,1,2,2],[(span00,2),(span30,1),(span12,4),(span52,1),(span16,4),(span56,1),(span29,4),(span45,1),(span14,4),(span44,1),(span08,2)]),
  ([4,4,2,1,2,12],[(span00,2),(span20,1),(span52,4),(span47,1),(span51,4),(span24,1),(span14,4),(span35,1),(span58,4),(span49,1),(span09,2)]),
  ([4,4,2,12,2,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span35,4),(span26,1),(span33,4),(span43,1),(span34,4),(span54,1),(span09,2)]),
  ([4,8,1,5,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span33,4),(span53,1),(span17,4),(span34,1),(span54,4),(span45,1),(span05,2)]),
  ([4,1,4,2,12,2],[(span00,2),(span10,1),(span41,4),(span35,1),(span48,4),(span52,1),(span43,4),(span33,1),(span24,4),(span54,1),(span09,2)]),
  ([12,4,2,4,2,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span05,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span36,4),(span26,1),(span08,2)]),
  ([4,1,8,6,4,2],[(span00,2),(span10,1),(span21,4),(span33,1),(span26,4),(span35,1),(span45,4),(span59,1),(span34,4),(span57,1),(span02,2)]),
  ([8,8,1,4,3,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span34,4),(span44,1),(span18,4),(span45,1),(span05,2)]),
  ([4,6,2,8,4,1],[(span00,2),(span10,1),(span11,4),(span12,1),(span43,4),(span25,1),(span35,4),(span26,1),(span36,4),(span59,1),(span04,2)]),
  ([8,1,8,2,4,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span25,4),(span35,1),(span26,4),(span33,1),(span49,4),(span59,1),(span04,2)]),
  ([4,1,6,4,8,2],[(span00,2),(span10,1),(span21,4),(span23,1),(span45,4),(span59,1),(span34,4),(span57,1),(span42,4),(span26,1),(span08,2)]),
  ([8,3,1,8,1,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span33,4),(span24,1),(span54,4),(span45,1),(span35,4),(span17,1),(span07,2)]),
  ([8,1,4,2,2,8],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span25,4),(span43,1),(span53,4),(span44,1),(span54,4),(span36,1),(span06,2)]),
  ([4,2,5,8,1,5],[(span00,2),(span10,1),(span21,4),(span23,1),(span35,4),(span48,1),(span52,4),(span16,1),(span36,4),(span59,1),(span04,2)]),
  ([4,8,8,1,2,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span15,4),(span45,1),(span18,4),(span44,1),(span22,4),(span52,1),(span07,2)]),
  ([8,4,2,2,8,1],[(span00,2),(span20,1),(span11,4),(span31,1),(span04,2),(span06,2),(span36,1),(span45,4),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([4,5,1,2,9,4],[(span00,2),(span10,1),(span41,4),(span32,1),(span42,4),(span26,1),(span17,4),(span34,1),(span54,4),(span49,1),(span03,2)]),
  ([8,6,4,1,4,2],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span53,1),(span44,4),(span54,1),(span09,2),(span06,2),(span16,1),(span07,2)]),
  ([4,10,1,4,5,1],[(span00,2),(span10,1),(span11,4),(span22,1),(span14,4),(span45,1),(span36,4),(span16,1),(span43,4),(span53,1),(span08,2)]),
  ([4,2,10,4,4,1],[(span00,2),(span10,1),(span21,4),(span12,1),(span32,4),(span25,1),(span27,4),(span59,1),(span44,4),(span26,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies1_valid : policies1.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies2 : List Policy := [
  ([4,8,4,1,2,6],[(span00,2),(span30,1),(span23,4),(span45,1),(span59,4),(span44,1),(span17,4),(span57,1),(span11,4),(span51,1),(span06,2)]),
  ([4,1,2,2,4,12],[(span00,2),(span10,1),(span51,4),(span33,1),(span53,4),(span35,1),(span45,4),(span27,1),(span57,4),(span22,1),(span04,2)]),
  ([12,1,4,2,4,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span03,2),(span33,1),(span24,4),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([0,5,6,3,6,4],[(span10,1),(span11,4),(span42,1),(span24,4),(span44,1),(span58,4),(span23,1),(span45,4),(span27,1),(span37,3)]),
  ([4,4,3,5,1,8],[(span00,2),(span20,1),(span12,4),(span21,1),(span51,4),(span26,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)]),
  ([4,1,4,10,4,2],[(span00,2),(span10,1),(span21,4),(span33,1),(span36,4),(span59,1),(span34,4),(span57,1),(span48,4),(span35,1),(span05,2)]),
  ([4,1,2,8,8,2],[(span00,2),(span10,1),(span31,4),(span54,1),(span49,4),(span23,1),(span35,4),(span26,1),(span42,4),(span52,1),(span07,2)]),
  ([4,1,9,4,1,6],[(span00,2),(span10,1),(span21,4),(span53,1),(span35,4),(span25,1),(span57,4),(span42,1),(span24,4),(span54,1),(span09,2)]),
  ([8,2,5,1,5,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span53,4),(span44,1),(span24,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([0,6,4,6,3,5],[(span10,1),(span11,4),(span32,1),(span25,4),(span17,1),(span58,4),(span33,1),(span36,4),(span59,1),(span40,3)]),
  ([4,8,5,6,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span34,1),(span27,4),(span36,1),(span33,4),(span53,1),(span08,2)]),
  ([8,4,2,8,2,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span05,2),(span03,2),(span43,1),(span34,4),(span54,1),(span36,4),(span26,1),(span08,2)]),
  ([8,3,1,4,1,8],[(span00,2),(span10,1),(span01,2),(span03,2),(span12,1),(span52,4),(span17,1),(span35,4),(span45,1),(span59,4),(span24,1),(span06,2)]),
  ([4,12,1,3,1,4],[(span00,2),(span20,1),(span11,4),(span31,1),(span14,4),(span35,1),(span58,4),(span43,1),(span16,4),(span36,1),(span09,2)]),
  ([4,4,13,2,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span53,1),(span26,4),(span36,1),(span27,4),(span34,1),(span04,2)]),
  ([4,2,2,1,12,4],[(span00,2),(span10,1),(span41,4),(span32,1),(span52,4),(span27,1),(span49,4),(span13,1),(span44,4),(span26,1),(span06,2)]),
  ([8,2,8,4,2,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span34,4),(span44,1),(span26,4),(span15,1),(span23,4),(span49,1),(span09,2)]),
  ([4,2,1,13,1,4],[(span00,2),(span10,1),(span31,4),(span22,1),(span32,4),(span35,1),(span58,4),(span49,1),(span36,4),(span16,1),(span07,2)]),
  ([4,2,8,8,2,1],[(span00,2),(span10,1),(span21,4),(span43,1),(span34,4),(span54,1),(span39,4),(span48,1),(span26,4),(span15,1),(span05,2)]),
  ([4,2,8,2,8,1],[(span00,2),(span10,1),(span21,4),(span13,1),(span24,4),(span36,1),(span45,4),(span35,1),(span48,4),(span52,1),(span07,2)]),
  ([0,3,5,4,5,7],[(span10,1),(span21,4),(span12,1),(span52,4),(span17,1),(span44,4),(span24,1),(span36,4),(span45,1),(span55,3)]),
  ([8,8,2,1,2,4],[(span00,2),(span20,1),(span11,4),(span31,1),(span14,4),(span45,1),(span09,2),(span06,2),(span26,1),(span58,4),(span43,1),(span07,2)]),
  ([4,5,9,2,1,4],[(span00,2),(span10,1),(span11,4),(span22,1),(span24,4),(span36,1),(span27,4),(span43,1),(span53,4),(span35,1),(span05,2)]),
  ([4,4,1,9,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span33,4),(span53,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies2_valid : policies2.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies3 : List Policy := [
  ([4,8,2,2,8,1],[(span00,2),(span20,1),(span11,4),(span31,1),(span44,4),(span58,1),(span43,4),(span25,1),(span15,4),(span36,1),(span09,2)]),
  ([4,4,4,5,6,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span34,4),(span44,1),(span18,4),(span45,1),(span05,2)]),
  ([4,1,4,2,8,6],[(span00,2),(span10,1),(span41,4),(span35,1),(span58,4),(span33,1),(span42,4),(span52,1),(span27,4),(span59,1),(span04,2)]),
  ([4,6,5,1,5,4],[(span00,2),(span10,1),(span11,4),(span12,1),(span53,4),(span44,1),(span24,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([4,2,1,4,1,13],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span27,1),(span59,4),(span14,1),(span35,4),(span58,1),(span03,2)]),
  ([0,3,3,5,9,4],[(span20,1),(span42,4),(span33,1),(span53,4),(span44,1),(span34,4),(span25,1),(span41,4),(span29,1),(span19,3)]),
  ([0,10,3,5,4,2],[(span10,1),(span11,4),(span32,1),(span14,4),(span54,1),(span36,4),(span16,1),(span43,4),(span53,1),(span28,3)]),
  ([4,4,1,3,5,8],[(span00,2),(span20,1),(span52,4),(span43,1),(span13,4),(span31,1),(span51,4),(span36,1),(span45,4),(span35,1),(span08,2)]),
  ([12,4,1,1,5,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([12,1,1,5,1,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span04,2),(span54,1),(span36,4),(span26,1),(span58,4),(span43,1),(span07,2)]),
  ([0,3,9,5,3,4],[(span20,1),(span52,4),(span47,1),(span21,4),(span33,1),(span24,4),(span44,1),(span35,4),(span45,1),(span19,3)]),
  ([8,1,4,6,2,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span25,4),(span43,1),(span33,4),(span36,1),(span59,4),(span44,1),(span08,2)]),
  ([0,5,4,2,3,10],[(span30,1),(span53,4),(span17,1),(span57,4),(span32,1),(span14,4),(span54,1),(span29,4),(span51,1),(span46,3)]),
  ([4,9,1,8,1,2],[(span00,2),(span10,1),(span11,4),(span42,1),(span33,4),(span53,1),(span18,4),(span59,1),(span34,4),(span25,1),(span05,2)]),
  ([0,4,3,10,4,3],[(span30,1),(span12,4),(span52,1),(span34,4),(span54,1),(span36,4),(span56,1),(span41,4),(span35,1),(span28,3)]),
  ([4,8,1,2,1,9],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span35,1),(span58,4),(span49,1),(span59,4),(span34,1),(span07,2)]),
  ([4,1,5,2,1,12],[(span00,2),(span10,1),(span51,4),(span33,1),(span23,4),(span32,1),(span52,4),(span27,1),(span59,4),(span44,1),(span08,2)]),
  ([8,1,4,2,8,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span43,4),(span33,1),(span24,4),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([4,1,1,4,13,2],[(span00,2),(span10,1),(span31,4),(span54,1),(span45,4),(span25,1),(span43,4),(span53,1),(span48,4),(span42,1),(span06,2)]),
  ([0,3,2,8,2,9],[(span20,1),(span32,4),(span41,1),(span51,4),(span26,1),(span58,4),(span43,1),(span34,4),(span54,1),(span19,3)]),
  ([0,7,2,4,7,4],[(span10,1),(span11,4),(span12,1),(span43,4),(span25,1),(span35,4),(span18,1),(span59,4),(span24,1),(span46,3)]),
  ([8,4,9,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span34,1),(span25,4),(span45,1),(span09,2),(span03,2),(span53,1),(span08,2)]),
  ([4,6,5,4,1,5],[(span00,2),(span10,1),(span11,4),(span22,1),(span54,4),(span45,1),(span25,4),(span16,1),(span33,4),(span53,1),(span08,2)]),
  ([8,1,1,1,5,9],[(span00,2),(span10,1),(span01,2),(span04,2),(span54,1),(span45,4),(span32,1),(span52,4),(span43,1),(span53,4),(span26,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies3_valid : policies3.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies4 : List Policy := [
  ([8,1,1,9,5,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span45,4),(span59,1),(span34,4),(span43,1),(span33,4),(span26,1),(span08,2)]),
  ([0,9,6,2,3,4],[(span10,1),(span11,4),(span22,1),(span54,4),(span27,1),(span17,4),(span35,1),(span23,4),(span33,1),(span46,3)]),
  ([4,13,2,1,4,1],[(span00,2),(span10,1),(span11,4),(span22,1),(span13,4),(span53,1),(span17,4),(span25,1),(span45,4),(span36,1),(span06,2)]),
  ([8,5,1,4,5,2],[(span00,2),(span10,1),(span11,4),(span42,1),(span33,4),(span53,1),(span08,2),(span04,2),(span54,1),(span45,4),(span25,1),(span07,2)]),
  ([0,5,11,2,4,2],[(span10,1),(span21,4),(span33,1),(span42,4),(span52,1),(span27,4),(span59,1),(span14,4),(span35,1),(span28,3)]),
  ([4,2,5,12,1,1],[(span00,2),(span10,1),(span21,4),(span13,1),(span34,4),(span57,1),(span32,4),(span45,1),(span36,4),(span26,1),(span08,2)]),
  ([0,5,6,8,3,2],[(span10,1),(span21,4),(span23,1),(span32,4),(span52,1),(span34,4),(span54,1),(span18,4),(span26,1),(span46,3)]),
  ([4,5,5,1,9,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span25,4),(span43,1),(span49,4),(span59,1),(span44,4),(span26,1),(span06,2)]),
  ([0,9,2,4,2,7],[(span10,1),(span51,4),(span42,1),(span39,4),(span27,1),(span17,4),(span44,1),(span13,4),(span23,1),(span55,3)]),
  ([0,2,2,3,8,9],[(span10,1),(span41,4),(span23,1),(span53,4),(span18,1),(span59,4),(span24,1),(span42,4),(span52,1),(span37,3)]),
  ([0,3,8,3,2,8],[(span30,1),(span53,4),(span38,1),(span51,4),(span42,1),(span22,4),(span34,1),(span25,4),(span45,1),(span19,3)]),
  ([4,12,3,4,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span24,1),(span33,4),(span53,1),(span17,4),(span27,1),(span09,2)]),
  ([8,2,1,1,9,4],[(span00,2),(span10,1),(span01,2),(span03,2),(span13,1),(span44,4),(span48,1),(span52,4),(span25,1),(span45,4),(span36,1),(span06,2)]),
  ([4,6,0,4,6,5],[(span00,2),(span10,1),(span11,4),(span52,1),(span43,4),(span49,1),(span59,4),(span44,1),(span35,4),(span15,1),(span06,2)]),
  ([8,2,6,4,0,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span54,4),(span27,1),(span25,4),(span15,1),(span33,4),(span53,1),(span08,2)]),
  ([12,5,1,2,1,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span04,2),(span05,2),(span35,1),(span58,4),(span43,1),(span16,4),(span36,1),(span09,2)]),
  ([0,1,3,9,6,5],[(span10,1),(span41,4),(span35,1),(span58,4),(span43,1),(span34,4),(span54,1),(span36,4),(span42,1),(span20,3)]),
  ([4,0,6,3,4,8],[(span00,2),(span20,1),(span22,4),(span31,1),(span51,4),(span33,1),(span53,4),(span35,1),(span45,4),(span27,1),(span07,2)]),
  ([0,5,3,2,12,2],[(span10,1),(span41,4),(span35,1),(span44,4),(span54,1),(span49,4),(span33,1),(span16,4),(span57,1),(span20,3)]),
  ([4,4,9,6,1,1],[(span00,2),(span20,1),(span12,4),(span33,1),(span24,4),(span54,1),(span27,4),(span47,1),(span38,4),(span35,1),(span05,2)]),
  ([0,2,7,1,10,4],[(span10,1),(span41,4),(span14,1),(span24,4),(span36,1),(span49,4),(span43,1),(span57,4),(span48,1),(span28,3)]),
  ([4,2,12,1,4,2],[(span00,2),(span10,1),(span21,4),(span53,1),(span48,4),(span32,1),(span25,4),(span16,1),(span24,4),(span54,1),(span09,2)]),
  ([16,4,1,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span09,2),(span05,2),(span35,1),(span08,2)]),
  ([12,1,5,4,1,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span33,4),(span53,1),(span08,2),(span04,2),(span54,1),(span27,4),(span25,1),(span05,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies4_valid : policies4.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies5 : List Policy := [
  ([0,7,2,9,2,4],[(span20,1),(span12,4),(span23,1),(span35,4),(span44,1),(span34,4),(span47,1),(span51,4),(span36,1),(span19,3)]),
  ([4,1,1,12,5,2],[(span00,2),(span10,1),(span31,4),(span24,1),(span36,4),(span45,1),(span32,4),(span52,1),(span43,4),(span53,1),(span08,2)]),
  ([8,6,2,5,0,4],[(span00,2),(span10,1),(span11,4),(span12,1),(span33,4),(span24,1),(span54,4),(span27,1),(span07,2),(span05,2),(span35,1),(span08,2)]),
  ([4,4,1,6,9,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span45,4),(span36,1),(span33,4),(span53,1),(span44,4),(span34,1),(span07,2)]),
  ([4,2,0,5,4,10],[(span00,2),(span10,1),(span51,4),(span16,1),(span57,4),(span32,1),(span35,4),(span58,1),(span49,4),(span59,1),(span04,2)]),
  ([4,4,1,1,9,6],[(span00,2),(span20,1),(span42,4),(span56,1),(span41,4),(span45,1),(span59,4),(span34,1),(span17,4),(span58,1),(span03,2)]),
  ([4,1,13,4,1,2],[(span00,2),(span10,1),(span21,4),(span53,1),(span35,4),(span25,1),(span27,4),(span59,1),(span22,4),(span42,1),(span06,2)]),
  ([4,1,8,1,6,5],[(span00,2),(span10,1),(span21,4),(span33,1),(span42,4),(span52,1),(span25,4),(span45,1),(span59,4),(span44,1),(span08,2)]),
  ([8,9,5,1,1,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span43,1),(span07,2),(span04,2),(span54,1),(span18,4),(span26,1),(span06,2)]),
  ([4,0,4,8,2,7],[(span00,2),(span50,1),(span32,4),(span52,1),(span34,4),(span44,1),(span58,4),(span49,1),(span29,4),(span51,1),(span06,2)]),
  ([8,4,4,1,2,6],[(span00,2),(span30,1),(span21,4),(span51,1),(span06,2),(span02,2),(span52,1),(span17,4),(span44,1),(span54,4),(span45,1),(span05,2)]),
  ([0,1,7,10,2,4],[(span10,1),(span31,4),(span34,1),(span57,4),(span42,1),(span36,4),(span49,1),(span23,4),(span35,1),(span28,3)]),
  ([4,8,1,1,5,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span45,1),(span59,4),(span34,1),(span43,4),(span53,1),(span08,2)]),
  ([0,4,5,7,7,1],[(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span35,4),(span45,1),(span49,4),(span43,1),(span37,3)]),
  ([0,7,7,4,5,1],[(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span35,4),(span23,1),(span43,4),(span27,1),(span19,3)]),
  ([0,2,4,13,3,2],[(span10,1),(span21,4),(span53,1),(span35,4),(span32,1),(span39,4),(span59,1),(span34,4),(span16,1),(span46,3)]),
  ([8,4,5,3,5,0],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span14,4),(span35,1),(span26,4),(span36,1),(span49,4),(span43,1),(span07,2)]),
  ([12,2,0,4,4,3],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span03,2),(span53,1),(span44,4),(span54,1),(span36,4),(span15,1),(span05,2)]),
  ([4,1,8,1,2,9],[(span00,2),(span10,1),(span21,4),(span53,1),(span26,4),(span42,1),(span52,4),(span34,1),(span54,4),(span45,1),(span05,2)]),
  ([0,13,2,3,2,4],[(span10,1),(span11,4),(span22,1),(span54,4),(span45,1),(span15,4),(span26,1),(span17,4),(span43,1),(span30,3)]),
  ([4,4,6,7,0,4],[(span00,2),(span20,1),(span11,4),(span21,1),(span33,4),(span36,1),(span59,4),(span34,1),(span25,4),(span35,1),(span08,2)]),
  ([0,2,11,1,4,6],[(span10,1),(span51,4),(span16,1),(span25,4),(span32,1),(span22,4),(span54,1),(span49,4),(span53,1),(span28,3)]),
  ([4,1,2,1,16,1],[(span00,2),(span10,1),(span41,4),(span32,1),(span42,4),(span24,1),(span44,4),(span58,1),(span43,4),(span27,1),(span09,2)]),
  ([4,1,16,1,2,1],[(span00,2),(span10,1),(span21,4),(span33,1),(span26,4),(span44,1),(span22,4),(span52,1),(span25,4),(span45,1),(span09,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies5_valid : policies5.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies6 : List Policy := [
  ([4,5,4,10,0,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span36,4),(span33,1),(span23,4),(span35,1),(span08,2)]),
  ([8,1,2,4,4,6],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span34,4),(span54,1),(span45,4),(span23,1),(span53,4),(span26,1),(span06,2)]),
  ([8,1,8,1,2,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span24,4),(span54,1),(span27,4),(span43,1),(span53,4),(span35,1),(span05,2)]),
  ([8,1,5,8,1,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span33,4),(span53,1),(span35,4),(span25,1),(span27,4),(span59,1),(span04,2)]),
  ([4,4,1,1,13,2],[(span00,2),(span20,1),(span42,4),(span56,1),(span41,4),(span35,1),(span17,4),(span43,1),(span49,4),(span59,1),(span04,2)]),
  ([4,16,1,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span35,1),(span17,4),(span43,1),(span13,4),(span54,1),(span09,2)]),
  ([4,2,1,8,5,5],[(span00,2),(span10,1),(span31,4),(span14,1),(span35,4),(span58,1),(span49,4),(span27,1),(span57,4),(span42,1),(span06,2)]),
  ([4,8,0,6,4,3],[(span00,2),(span30,1),(span12,4),(span52,1),(span47,4),(span51,1),(span36,4),(span59,1),(span14,4),(span35,1),(span08,2)]),
  ([4,1,1,4,7,8],[(span00,2),(span10,1),(span31,4),(span44,1),(span58,4),(span49,1),(span45,4),(span25,1),(span57,4),(span42,1),(span06,2)]),
  ([4,5,1,4,1,10],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span25,1),(span35,4),(span58,1),(span13,4),(span54,1),(span09,2)]),
  ([0,2,4,4,11,3],[(span10,1),(span21,4),(span53,1),(span48,4),(span52,1),(span34,4),(span54,1),(span45,4),(span15,1),(span46,3)]),
  ([0,6,3,1,6,8],[(span10,1),(span41,4),(span14,1),(span54,4),(span36,1),(span16,4),(span43,1),(span53,4),(span48,1),(span20,3)]),
  ([4,10,4,2,0,5],[(span00,2),(span10,1),(span11,4),(span32,1),(span14,4),(span54,1),(span27,4),(span17,1),(span58,4),(span33,1),(span06,2)]),
  ([4,1,0,6,10,4],[(span00,2),(span10,1),(span41,4),(span32,1),(span48,4),(span44,1),(span54,4),(span36,1),(span33,4),(span43,1),(span07,2)]),
  ([0,1,10,4,7,2],[(span10,1),(span21,4),(span23,1),(span32,4),(span52,1),(span27,4),(span59,1),(span44,4),(span26,1),(span46,3)]),
  ([4,4,0,9,6,2],[(span00,2),(span30,1),(span12,4),(span52,1),(span47,4),(span51,1),(span36,4),(span45,1),(span35,4),(span44,1),(span04,2)]),
  ([4,4,10,0,2,5],[(span00,2),(span20,1),(span11,4),(span41,1),(span25,4),(span43,1),(span53,4),(span26,1),(span24,4),(span54,1),(span09,2)]),
  ([0,1,6,6,3,8],[(span10,1),(span51,4),(span33,1),(span53,4),(span35,1),(span25,4),(span27,1),(span39,4),(span22,1),(span40,3)]),
  ([4,1,1,2,1,16],[(span00,2),(span10,1),(span51,4),(span33,1),(span53,4),(span44,1),(span54,4),(span39,1),(span52,4),(span25,1),(span05,2)]),
  ([4,5,2,4,8,2],[(span00,2),(span10,1),(span31,4),(span54,1),(span49,4),(span23,1),(span15,4),(span26,1),(span48,4),(span52,1),(span07,2)]),
  ([4,1,1,16,1,2],[(span00,2),(span10,1),(span31,4),(span24,1),(span33,4),(span53,1),(span35,4),(span45,1),(span39,4),(span52,1),(span07,2)]),
  ([0,9,9,3,1,2],[(span10,1),(span11,4),(span42,1),(span24,4),(span54,1),(span18,4),(span58,1),(span23,4),(span25,1),(span37,3)]),
  ([12,4,6,0,2,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span43,1),(span07,2),(span04,2),(span54,1),(span09,2),(span06,2),(span26,1),(span08,2)]),
  ([4,3,4,1,4,9],[(span00,2),(span10,1),(span41,4),(span14,1),(span54,4),(span39,1),(span52,4),(span16,1),(span26,4),(span58,1),(span03,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies6_valid : policies6.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies7 : List Policy := [
  ([4,9,6,2,4,0],[(span00,2),(span10,1),(span11,4),(span22,1),(span13,4),(span33,1),(span26,4),(span35,1),(span45,4),(span27,1),(span07,2)]),
  ([0,10,1,1,9,3],[(span10,1),(span11,4),(span22,1),(span44,4),(span17,1),(span16,4),(span33,1),(span49,4),(span45,1),(span55,3)]),
  ([16,1,4,1,2,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span06,2),(span03,2),(span43,1),(span25,4),(span35,1),(span08,2),(span04,2),(span54,1),(span09,2)]),
  ([8,2,1,4,9,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span44,4),(span58,1),(span43,4),(span16,1),(span36,4),(span45,1),(span05,2)]),
  ([9,3,3,2,3,3],[(span45,3),(span24,3),(span55,2),(span39,2),(span07,2),(span17,1),(span08,2),(span56,1),(span00,1),(span02,1),(span01,2),(span13,2),(span03,1)]),
  ([4,1,1,8,1,10],[(span00,2),(span50,1),(span32,4),(span11,1),(span51,4),(span26,1),(span58,4),(span43,1),(span34,4),(span54,1),(span09,2)]),
  ([4,0,2,12,2,5],[(span00,2),(span20,1),(span32,4),(span41,1),(span31,4),(span54,1),(span36,4),(span26,1),(span58,4),(span43,1),(span07,2)]),
  ([4,0,5,3,9,4],[(span00,2),(span20,1),(span22,4),(span31,1),(span47,4),(span43,1),(span53,4),(span35,1),(span45,4),(span36,1),(span06,2)]),
  ([4,5,4,6,4,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span49,4),(span33,1),(span26,4),(span35,1),(span05,2)]),
  ([6,11,1,2,1,2],[(span17,4),(span11,4),(span13,3),(span59,2),(span41,1),(span09,1),(span20,1),(span00,2),(span05,2),(span33,2),(span06,1)]),
  ([4,4,4,5,2,6],[(span00,2),(span30,1),(span21,4),(span51,1),(span16,4),(span57,1),(span32,4),(span45,1),(span59,4),(span44,1),(span08,2)]),
  ([4,1,4,1,2,13],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span34,1),(span54,4),(span45,1),(span23,4),(span53,1),(span08,2)]),
  ([6,7,3,5,1,1],[(span16,4),(span32,4),(span18,3),(span29,2),(span01,1),(span37,1),(span00,2),(span22,1),(span44,1),(span04,1),(span58,1),(span03,2)]),
  ([4,0,6,7,4,4],[(span00,2),(span20,1),(span22,4),(span31,1),(span41,4),(span35,1),(span58,4),(span33,1),(span36,4),(span27,1),(span07,2)]),
  ([4,4,5,0,7,5],[(span00,2),(span20,1),(span12,4),(span43,1),(span47,4),(span51,1),(span26,4),(span44,1),(span54,4),(span45,1),(span05,2)]),
  ([4,4,8,3,6,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span14,4),(span34,1),(span27,4),(span36,1),(span42,4),(span48,1),(span08,2)]),
  ([8,4,1,5,3,4],[(span00,2),(span20,1),(span11,4),(span41,1),(span05,2),(span07,2),(span43,1),(span33,4),(span36,1),(span59,4),(span44,1),(span08,2)]),
  ([0,2,12,6,3,1],[(span10,1),(span21,4),(span33,1),(span26,4),(span17,1),(span25,4),(span32,1),(span39,4),(span59,1),(span40,3)]),
  ([4,2,4,5,10,0],[(span00,2),(span10,1),(span21,4),(span43,1),(span34,4),(span14,1),(span45,4),(span36,1),(span42,4),(span48,1),(span08,2)]),
  ([0,4,1,3,11,5],[(span20,1),(span42,4),(span56,1),(span41,4),(span45,1),(span59,4),(span44,1),(span17,4),(span43,1),(span30,3)]),
  ([8,5,2,1,0,9],[(span00,2),(span10,1),(span51,4),(span24,1),(span13,4),(span53,1),(span08,2),(span05,2),(span32,1),(span52,4),(span27,1),(span09,2)]),
  ([0,11,4,2,6,1],[(span30,1),(span21,4),(span41,1),(span14,4),(span44,1),(span48,4),(span52,1),(span16,4),(span36,1),(span19,3)]),
  ([4,5,6,0,4,6],[(span00,2),(span10,1),(span41,4),(span23,1),(span53,4),(span26,1),(span16,4),(span57,1),(span22,4),(span54,1),(span09,2)]),
  ([12,0,2,6,4,1],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span04,2),(span06,2),(span36,1),(span49,4),(span53,1),(span35,4),(span25,1),(span07,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies7_valid : policies7.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies8 : List Policy := [
  ([8,1,1,2,1,12],[(span00,2),(span10,1),(span01,2),(span05,2),(span32,1),(span52,4),(span34,1),(span54,4),(span49,1),(span53,4),(span26,1),(span06,2)]),
  ([8,1,12,1,2,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span24,4),(span34,1),(span27,4),(span45,1),(span23,4),(span53,1),(span08,2)]),
  ([8,1,1,12,1,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span33,4),(span53,1),(span35,4),(span25,1),(span34,4),(span54,1),(span09,2)]),
  ([8,1,2,1,12,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span44,4),(span58,1),(span43,4),(span25,1),(span45,4),(span36,1),(span06,2)]),
  ([12,1,2,1,8,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span04,2),(span06,2),(span36,1),(span45,4),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([4,6,4,3,0,8],[(span00,2),(span10,1),(span11,4),(span12,1),(span53,4),(span35,1),(span25,4),(span34,1),(span54,4),(span36,1),(span06,2)]),
  ([12,2,1,1,1,8],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span53,4),(span44,1),(span54,4),(span36,1),(span06,2),(span05,2),(span25,1),(span07,2)]),
  ([4,4,5,9,3,0],[(span00,2),(span20,1),(span12,4),(span33,1),(span36,4),(span45,1),(span25,4),(span47,1),(span31,4),(span44,1),(span08,2)]),
  ([0,5,1,7,3,8],[(span10,1),(span51,4),(span42,1),(span12,4),(span49,1),(span59,4),(span44,1),(span35,4),(span25,1),(span37,3)]),
  ([4,2,10,5,0,4],[(span00,2),(span10,1),(span21,4),(span12,1),(span32,4),(span35,1),(span26,4),(span24,1),(span54,4),(span27,1),(span07,2)]),
  ([4,6,10,4,0,1],[(span00,2),(span10,1),(span21,4),(span12,1),(span22,4),(span54,1),(span36,4),(span26,1),(span17,4),(span25,1),(span05,2)]),
  ([4,10,0,1,2,8],[(span00,2),(span10,1),(span11,4),(span48,1),(span58,4),(span43,1),(span16,4),(span36,1),(span59,4),(span14,1),(span05,2)]),
  ([4,8,2,5,6,0],[(span00,2),(span20,1),(span11,4),(span31,1),(span34,4),(span43,1),(span49,4),(span45,1),(span15,4),(span26,1),(span08,2)]),
  ([4,2,1,1,5,12],[(span00,2),(span10,1),(span41,4),(span32,1),(span52,4),(span43,1),(span53,4),(span18,1),(span59,4),(span24,1),(span06,2)]),
  ([8,5,0,1,6,5],[(span00,2),(span10,1),(span11,4),(span42,1),(span06,2),(span04,2),(span54,1),(span45,4),(span35,1),(span58,4),(span43,1),(span07,2)]),
  ([12,6,4,2,0,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span05,2),(span03,2),(span33,1),(span06,2),(span04,2),(span54,1),(span27,4),(span17,1),(span08,2)]),
  ([4,0,9,3,5,4],[(span00,2),(span20,1),(span22,4),(span31,1),(span41,4),(span35,1),(span58,4),(span43,1),(span27,4),(span36,1),(span06,2)]),
  ([0,12,1,7,3,1],[(span20,1),(span11,4),(span51,1),(span15,4),(span45,1),(span18,4),(span44,1),(span34,4),(span43,1),(span30,3)]),
  ([0,2,2,11,8,1],[(span10,1),(span31,4),(span22,1),(span42,4),(span15,1),(span35,4),(span58,1),(span49,4),(span27,1),(span37,3)]),
  ([4,5,0,10,2,4],[(span00,2),(span10,1),(span11,4),(span32,1),(span35,4),(span44,1),(span54,4),(span36,1),(span33,4),(span43,1),(span07,2)]),
  ([12,1,2,1,4,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span54,4),(span36,1),(span06,2),(span05,2),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([0,7,8,1,2,6],[(span30,1),(span53,4),(span44,1),(span24,4),(span56,1),(span11,4),(span52,1),(span25,4),(span45,1),(span19,3)]),
  ([0,2,14,1,3,4],[(span10,1),(span29,4),(span27,1),(span57,4),(span12,1),(span23,4),(span35,1),(span26,4),(span24,1),(span40,3)]),
  ([0,1,3,2,14,4],[(span10,1),(span41,4),(span45,1),(span59,4),(span34,1),(span43,4),(span33,1),(span42,4),(span48,1),(span28,3)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies8_valid : policies8.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies9 : List Policy := [
  ([6,3,6,5,2,1],[(span28,4),(span34,4),(span15,3),(span23,2),(span38,1),(span01,2),(span59,1),(span03,1),(span09,2),(span42,2),(span02,1)]),
  ([6,2,6,1,7,1],[(span47,4),(span40,3),(span20,2),(span14,2),(span05,1),(span27,1),(span09,2),(span03,2),(span56,1),(span02,1),(span35,1),(span26,3)]),
  ([4,0,4,5,6,6],[(span00,2),(span30,1),(span23,4),(span45,1),(span59,4),(span44,1),(span38,4),(span51,1),(span42,4),(span52,1),(span07,2)]),
  ([4,0,2,1,10,8],[(span00,2),(span20,1),(span42,4),(span33,1),(span53,4),(span44,1),(span54,4),(span27,1),(span47,4),(span41,1),(span05,2)]),
  ([4,0,2,5,2,12],[(span00,2),(span20,1),(span32,4),(span41,1),(span51,4),(span33,1),(span53,4),(span44,1),(span54,4),(span27,1),(span07,2)]),
  ([0,11,3,1,4,5],[(span10,1),(span11,4),(span52,1),(span43,4),(span33,1),(span15,4),(span14,1),(span54,4),(span18,1),(span28,3)]),
  ([4,8,6,3,0,4],[(span00,2),(span20,1),(span11,4),(span21,1),(span23,4),(span35,1),(span17,4),(span34,1),(span54,4),(span36,1),(span06,2)]),
  ([0,5,1,14,1,3],[(span10,1),(span31,4),(span22,1),(span39,4),(span36,1),(span33,4),(span43,1),(span17,4),(span35,1),(span55,3)]),
  ([0,1,5,3,5,10],[(span10,1),(span51,4),(span24,1),(span54,4),(span45,1),(span23,4),(span53,1),(span48,4),(span52,1),(span37,3)]),
  ([16,1,1,4,1,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span33,4),(span53,1),(span08,2),(span04,2),(span54,1),(span09,2),(span05,2),(span25,1),(span07,2)]),
  ([8,9,2,2,4,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span13,4),(span33,1),(span16,4),(span27,1),(span45,4),(span35,1),(span08,2)]),
  ([4,4,8,2,0,7],[(span00,2),(span30,1),(span53,4),(span35,1),(span15,4),(span56,1),(span29,4),(span59,1),(span22,4),(span52,1),(span07,2)]),
  ([0,7,3,1,1,12],[(span20,1),(span52,4),(span43,1),(span53,4),(span35,1),(span14,4),(span24,1),(span56,4),(span29,1),(span19,3)]),
  ([4,4,6,3,4,4],[(span00,2),(span20,1),(span11,4),(span21,1),(span43,4),(span34,1),(span54,4),(span36,1),(span26,4),(span35,1),(span05,2)]),
  ([4,1,4,10,0,6],[(span00,2),(span10,1),(span31,4),(span54,1),(span39,4),(span52,1),(span25,4),(span35,1),(span58,4),(span33,1),(span06,2)]),
  ([12,2,1,8,1,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span04,2),(span03,2),(span53,1),(span35,4),(span45,1),(span36,4),(span16,1),(span07,2)]),
  ([4,6,2,5,4,4],[(span00,2),(span10,1),(span11,4),(span12,1),(span53,4),(span35,1),(span45,4),(span27,1),(span34,4),(span24,1),(span06,2)]),
  ([0,1,3,7,12,1],[(span10,1),(span47,4),(span34,1),(span44,4),(span58,1),(span33,4),(span36,1),(span45,4),(span32,1),(span20,3)]),
  ([4,1,6,1,12,1],[(span00,2),(span10,1),(span21,4),(span53,1),(span44,4),(span22,1),(span42,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([4,1,12,1,6,1],[(span00,2),(span10,1),(span21,4),(span33,1),(span24,4),(span44,1),(span48,4),(span52,1),(span25,4),(span45,1),(span09,2)]),
  ([4,12,0,2,4,3],[(span00,2),(span30,1),(span12,4),(span52,1),(span47,4),(span51,1),(span15,4),(span35,1),(span18,4),(span59,1),(span04,2)]),
  ([4,0,2,14,4,1],[(span00,2),(span20,1),(span32,4),(span25,1),(span43,4),(span33,1),(span36,4),(span59,1),(span31,4),(span38,1),(span08,2)]),
  ([4,0,9,9,1,2],[(span00,2),(span20,1),(span22,4),(span34,1),(span25,4),(span45,1),(span36,4),(span56,1),(span38,4),(span58,1),(span03,2)]),
  ([8,0,6,4,4,3],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span33,4),(span53,1),(span44,4),(span54,1),(span27,4),(span25,1),(span05,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies9_valid : policies9.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies10 : List Policy := [
  ([8,2,0,8,4,3],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span43,4),(span53,1),(span35,4),(span15,1),(span36,4),(span59,1),(span04,2)]),
  ([0,6,7,1,8,2],[(span10,1),(span11,4),(span32,1),(span45,4),(span59,1),(span24,4),(span16,1),(span43,4),(span53,1),(span28,3)]),
  ([4,6,10,1,4,0],[(span00,2),(span10,1),(span11,4),(span12,1),(span49,4),(span27,1),(span25,4),(span35,1),(span26,4),(span24,1),(span04,2)]),
  ([0,3,11,4,1,5],[(span20,1),(span52,4),(span47,1),(span21,4),(span23,1),(span35,4),(span26,1),(span24,4),(span54,1),(span19,3)]),
  ([0,8,3,11,1,1],[(span20,1),(span11,4),(span41,1),(span35,4),(span58,1),(span13,4),(span24,1),(span36,4),(span27,1),(span37,3)]),
  ([0,5,0,6,7,6],[(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span45,4),(span35,1),(span58,4),(span33,1),(span46,3)]),
  ([4,6,0,2,12,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span45,4),(span59,1),(span44,4),(span17,1),(span43,4),(span33,1),(span06,2)]),
  ([4,9,2,6,0,4],[(span00,2),(span10,1),(span11,4),(span22,1),(span14,4),(span35,1),(span58,4),(span33,1),(span36,4),(span27,1),(span07,2)]),
  ([8,2,4,0,4,7],[(span00,2),(span10,1),(span51,4),(span15,1),(span05,2),(span02,2),(span52,1),(span27,4),(span59,1),(span44,4),(span58,1),(span03,2)]),
  ([0,13,7,1,2,1],[(span10,1),(span11,4),(span42,1),(span15,4),(span45,1),(span27,4),(span34,1),(span13,4),(span53,1),(span28,3)]),
  ([8,6,0,4,2,5],[(span00,2),(span10,1),(span11,4),(span52,1),(span07,2),(span03,2),(span49,1),(span59,4),(span44,1),(span35,4),(span15,1),(span06,2)]),
  ([4,10,4,5,2,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span49,1),(span36,4),(span16,1),(span17,4),(span44,1),(span04,2)]),
  ([8,5,4,6,2,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span05,2),(span03,2),(span43,1),(span34,4),(span44,1),(span26,4),(span36,1),(span09,2)]),
  ([4,6,4,3,8,0],[(span00,2),(span10,1),(span11,4),(span12,1),(span43,4),(span34,1),(span24,4),(span36,1),(span45,4),(span35,1),(span08,2)]),
  ([11,7,1,1,2,1],[(span13,4),(span34,1),(span48,2),(span06,2),(span23,1),(span02,1),(span56,1),(span01,2),(span05,2),(span00,2),(span07,2),(span18,3)]),
  ([4,4,0,1,6,10],[(span00,2),(span50,1),(span14,4),(span54,1),(span49,4),(span33,1),(span56,4),(span47,1),(span57,4),(span48,1),(span08,2)]),
  ([0,15,2,4,2,1],[(span20,1),(span11,4),(span41,1),(span35,4),(span26,1),(span16,4),(span43,1),(span13,4),(span54,1),(span19,3)]),
  ([0,2,1,11,3,6],[(span10,2),(span51,3),(span33,2),(span43,3),(span34,2),(span54,3),(span39,2),(span32,3),(span35,2),(span28,1)]),
  ([0,4,2,2,2,13],[(span10,2),(span51,3),(span42,2),(span52,3),(span34,2),(span54,3),(span18,2),(span58,3),(span23,2),(span55,1)]),
  ([0,2,7,6,5,3],[(span10,2),(span31,3),(span22,2),(span32,3),(span45,2),(span27,3),(span43,2),(span53,3),(span26,2),(span46,1)]),
  ([4,1,5,4,3,8],[(span00,2),(span10,1),(span21,4),(span43,1),(span57,4),(span48,1),(span35,4),(span45,1),(span59,4),(span24,1),(span06,2)]),
  ([0,2,9,1,1,11],[(span10,1),(span21,4),(span13,1),(span54,4),(span36,1),(span26,4),(span48,1),(span52,4),(span25,1),(span55,3)]),
  ([4,11,5,0,1,4],[(span00,2),(span10,1),(span11,4),(span12,1),(span23,4),(span15,1),(span16,4),(span27,1),(span59,4),(span44,1),(span08,2)]),
  ([4,2,4,5,0,10],[(span00,2),(span50,1),(span23,4),(span12,1),(span52,4),(span34,1),(span54,4),(span18,1),(span38,4),(span51,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies10_valid : policies10.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies11 : List Policy := [
  ([4,4,4,0,10,3],[(span00,2),(span40,1),(span22,4),(span52,1),(span47,4),(span51,1),(span15,4),(span45,1),(span49,4),(span53,1),(span08,2)]),
  ([4,6,2,0,8,5],[(span00,2),(span10,1),(span41,4),(span15,1),(span42,4),(span22,1),(span54,4),(span27,1),(span17,4),(span58,1),(span03,2)]),
  ([12,1,8,1,2,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span24,4),(span34,1),(span25,4),(span45,1),(span09,2),(span03,2),(span53,1),(span08,2)]),
  ([4,5,1,10,5,0],[(span00,2),(span10,1),(span11,4),(span22,1),(span34,4),(span43,1),(span33,4),(span36,1),(span45,4),(span35,1),(span08,2)]),
  ([8,4,4,0,6,3],[(span00,2),(span40,1),(span04,2),(span01,2),(span51,1),(span42,4),(span52,1),(span17,4),(span58,1),(span23,4),(span45,1),(span09,2)]),
  ([4,0,4,6,8,3],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span34,4),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([0,6,8,7,0,3],[(span10,1),(span11,4),(span52,1),(span27,4),(span59,1),(span24,4),(span15,1),(span35,4),(span58,1),(span30,3)]),
  ([4,4,0,7,2,8],[(span00,2),(span30,1),(span12,4),(span32,1),(span35,4),(span44,1),(span54,4),(span36,1),(span56,4),(span47,1),(span07,2)]),
  ([4,9,0,2,8,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span43,4),(span33,1),(span15,4),(span35,1),(span44,4),(span54,1),(span09,2)]),
  ([8,5,8,2,2,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span43,1),(span07,2),(span04,2),(span44,1),(span26,4),(span36,1),(span09,2)]),
  ([8,2,4,10,0,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span23,4),(span33,1),(span36,4),(span59,1),(span34,4),(span17,1),(span08,2)]),
  ([6,4,2,6,5,0],[(span43,4),(span36,4),(span14,4),(span22,1),(span02,2),(span29,1),(span35,1),(span38,1),(span01,1),(span46,1),(span00,2),(span08,1)]),
  ([0,4,15,3,2,0],[(span30,1),(span21,4),(span41,1),(span15,4),(span36,1),(span27,4),(span34,1),(span22,4),(span48,1),(span28,3)]),
  ([8,0,5,5,1,6],[(span00,2),(span20,1),(span22,4),(span54,1),(span36,4),(span56,1),(span01,2),(span05,2),(span35,1),(span58,4),(span43,1),(span07,2)]),
  ([4,8,1,4,3,5],[(span00,2),(span20,1),(span11,4),(span51,1),(span33,4),(span43,1),(span17,4),(span44,1),(span54,4),(span45,1),(span05,2)]),
  ([4,5,5,0,1,10],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span25,1),(span23,4),(span53,1),(span18,4),(span59,1),(span04,2)]),
  ([0,2,2,3,16,1],[(span10,1),(span41,4),(span23,1),(span49,4),(span18,1),(span44,4),(span24,1),(span42,4),(span52,1),(span37,3)]),
  ([6,7,1,2,5,2],[(span46,4),(span11,4),(span17,3),(span58,2),(span39,1),(span09,2),(span24,1),(span41,1),(span03,1),(span34,1),(span05,2),(span04,1)]),
  ([10,3,1,3,6,0],[(span48,4),(span14,3),(span45,2),(span28,1),(span00,2),(span01,2),(span09,1),(span03,2),(span36,1),(span06,2),(span34,2),(span07,1)]),
  ([8,4,0,2,4,7],[(span00,2),(span30,1),(span53,4),(span35,1),(span41,4),(span51,1),(span16,4),(span57,1),(span02,2),(span04,2),(span54,1),(span09,2)]),
  ([4,8,2,9,2,0],[(span00,2),(span20,1),(span11,4),(span31,1),(span34,4),(span43,1),(span33,4),(span26,1),(span18,4),(span45,1),(span05,2)]),
  ([4,1,0,2,12,6],[(span00,2),(span10,1),(span51,4),(span33,1),(span43,4),(span57,1),(span48,4),(span35,1),(span45,4),(span59,1),(span04,2)]),
  ([0,3,1,8,9,3],[(span10,1),(span31,4),(span22,1),(span48,4),(span17,1),(span43,4),(span49,1),(span36,4),(span15,1),(span55,3)]),
  ([4,7,4,2,4,4],[(span00,2),(span10,1),(span11,4),(span32,1),(span45,4),(span36,1),(span24,4),(span13,1),(span53,4),(span17,1),(span07,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies11_valid : policies11.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies12 : List Policy := [
  ([6,3,7,0,3,3],[(span22,4),(span19,3),(span21,3),(span45,2),(span53,2),(span05,1),(span57,1),(span07,2),(span46,1),(span08,1),(span06,2)]),
  ([14,2,1,2,3,1],[(span19,2),(span45,2),(span30,2),(span27,1),(span07,2),(span02,2),(span03,1),(span04,2),(span58,1),(span08,2),(span01,2),(span05,1),(span42,1),(span06,2)]),
  ([8,0,4,6,6,1],[(span00,2),(span30,1),(span21,4),(span41,1),(span05,2),(span08,2),(span44,1),(span34,4),(span57,1),(span42,4),(span36,1),(span09,2)]),
  ([0,3,9,2,9,1],[(span20,1),(span42,4),(span33,1),(span21,4),(span47,1),(span25,4),(span35,1),(span44,4),(span54,1),(span19,3)]),
  ([12,4,2,3,0,4],[(span00,2),(span20,1),(span11,4),(span21,1),(span03,2),(span05,2),(span35,1),(span08,2),(span06,2),(span36,1),(span59,4),(span34,1),(span07,2)]),
  ([0,1,3,7,1,12],[(span10,1),(span51,4),(span24,1),(span54,4),(span27,1),(span57,4),(span48,1),(span35,4),(span23,1),(span30,3)]),
  ([4,1,8,5,2,5],[(span00,2),(span10,1),(span21,4),(span33,1),(span26,4),(span44,1),(span54,4),(span45,1),(span32,4),(span52,1),(span07,2)]),
  ([4,6,12,0,0,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span27,4),(span59,1),(span24,4),(span15,1),(span23,4),(span53,1),(span08,2)]),
  ([0,7,1,6,9,1],[(span20,1),(span42,4),(span56,1),(span38,4),(span35,1),(span14,4),(span34,1),(span43,4),(span49,1),(span19,3)]),
  ([4,12,1,1,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span45,1),(span59,4),(span34,1),(span17,4),(span58,1),(span03,2)]),
  ([8,1,0,6,2,8],[(span00,2),(span10,1),(span01,2),(span03,2),(span43,1),(span57,4),(span32,1),(span35,4),(span44,1),(span54,4),(span36,1),(span06,2)]),
  ([4,1,7,8,5,0],[(span00,2),(span10,1),(span21,4),(span23,1),(span32,4),(span48,1),(span44,4),(span24,1),(span36,4),(span27,1),(span07,2)]),
  ([4,6,8,5,2,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span35,4),(span44,1),(span24,4),(span16,1),(span27,4),(span49,1),(span03,2)]),
  ([4,14,4,2,0,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span33,1),(span16,4),(span17,1),(span18,4),(span59,1),(span04,2)]),
  ([0,0,7,2,8,7],[(span50,1),(span41,4),(span51,1),(span24,4),(span34,1),(span57,4),(span39,1),(span49,4),(span53,1),(span28,3)]),
  ([4,1,2,0,8,10],[(span00,2),(span50,1),(span41,4),(span21,1),(span53,4),(span18,1),(span59,4),(span24,1),(span42,4),(span52,1),(span07,2)]),
  ([4,12,0,5,2,2],[(span00,2),(span30,1),(span12,4),(span52,1),(span16,4),(span56,1),(span31,4),(span44,1),(span18,4),(span45,1),(span05,2)]),
  ([0,3,2,16,2,1],[(span20,1),(span32,4),(span41,1),(span38,4),(span26,1),(span33,4),(span43,1),(span34,4),(span54,1),(span19,3)]),
  ([4,4,1,5,7,4],[(span00,2),(span20,1),(span12,4),(span43,1),(span47,4),(span41,1),(span35,4),(span44,1),(span54,4),(span36,1),(span06,2)]),
  ([8,0,9,3,1,4],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span24,4),(span36,1),(span27,4),(span43,1),(span53,4),(span35,1),(span05,2)]),
  ([4,6,0,2,4,9],[(span00,2),(span10,1),(span41,4),(span35,1),(span58,4),(span13,1),(span54,4),(span36,1),(span16,4),(span57,1),(span02,2)]),
  ([4,1,3,12,1,4],[(span00,2),(span10,1),(span31,4),(span22,1),(span52,4),(span25,1),(span35,4),(span26,1),(span33,4),(span49,1),(span09,2)]),
  ([4,3,4,0,14,0],[(span00,2),(span10,1),(span21,4),(span49,1),(span45,4),(span14,1),(span44,4),(span48,1),(span42,4),(span16,1),(span07,2)]),
  ([4,5,2,8,0,6],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span36,4),(span26,1),(span58,4),(span23,1),(span05,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies12_valid : policies12.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies13 : List Policy := [
  ([4,10,8,2,0,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span33,1),(span24,4),(span54,1),(span18,4),(span17,1),(span07,2)]),
  ([2,3,1,11,3,2],[(span36,4),(span38,4),(span13,3),(span40,2),(span37,3),(span57,2),(span41,1),(span02,1),(span23,1),(span05,1)]),
  ([5,3,2,3,7,2],[(span48,4),(span16,3),(span30,3),(span40,2),(span56,2),(span25,2),(span01,1),(span04,1),(span05,1),(span45,1),(span09,2)]),
  ([4,0,14,2,4,1],[(span00,2),(span20,1),(span22,4),(span31,1),(span21,4),(span53,1),(span26,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([8,0,2,2,8,5],[(span00,2),(span20,1),(span02,2),(span03,2),(span33,1),(span56,4),(span38,1),(span44,4),(span54,1),(span45,4),(span25,1),(span07,2)]),
  ([4,2,8,0,8,3],[(span00,2),(span10,1),(span21,4),(span53,1),(span44,4),(span54,1),(span27,4),(span57,1),(span42,4),(span15,1),(span05,2)]),
  ([12,2,4,5,2,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span23,4),(span49,1),(span09,2),(span06,2),(span16,1),(span34,4),(span44,1),(span08,2)]),
  ([4,10,5,0,5,1],[(span00,2),(span10,1),(span11,4),(span22,1),(span14,4),(span45,1),(span49,4),(span53,1),(span26,4),(span16,1),(span07,2)]),
  ([2,3,3,6,3,5],[(span52,4),(span36,4),(span21,3),(span41,2),(span14,3),(span37,1),(span30,1),(span58,1),(span44,1),(span00,1),(span08,1)]),
  ([2,3,3,2,5,7],[(span48,4),(span59,4),(span21,3),(span56,2),(span15,3),(span34,1),(span43,1),(span30,1),(span07,1),(span50,1),(span00,1)]),
  ([6,1,2,7,3,4],[(span58,4),(span32,4),(span47,3),(span37,2),(span14,1),(span00,1),(span39,1),(span29,1),(span04,2),(span09,1),(span26,1),(span06,2)]),
  ([14,0,2,2,1,4],[(span59,4),(span27,1),(span06,2),(span07,2),(span38,2),(span08,1),(span05,2),(span23,1),(span03,2),(span00,2),(span48,1),(span02,2),(span01,1)]),
  ([6,6,2,0,2,7],[(span58,4),(span15,4),(span57,3),(span11,2),(span27,2),(span44,1),(span46,1),(span00,2),(span09,1),(span04,2),(span01,1)]),
  ([5,2,3,3,4,5],[(span40,4),(span53,4),(span36,3),(span16,2),(span29,2),(span23,1),(span01,1),(span52,1),(span05,2),(span02,2)]),
  ([4,0,0,10,4,7],[(span00,2),(span30,1),(span53,4),(span35,1),(span32,4),(span52,1),(span47,4),(span51,1),(span36,4),(span59,1),(span04,2)]),
  ([4,8,2,0,10,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span15,4),(span26,1),(span44,4),(span54,1),(span49,4),(span43,1),(span07,2)]),
  ([8,12,2,0,2,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span05,2),(span03,2),(span43,1),(span16,4),(span26,1),(span18,4),(span59,1),(span04,2)]),
  ([2,3,7,5,3,2],[(span29,4),(span32,4),(span13,3),(span24,2),(span46,3),(span25,1),(span58,2),(span37,1),(span07,1),(span08,1)]),
  ([4,0,12,5,2,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span36,4),(span45,1),(span25,4),(span57,1),(span22,4),(span44,1),(span08,2)]),
  ([4,0,13,1,1,6],[(span00,2),(span20,1),(span52,4),(span43,1),(span23,4),(span35,1),(span26,4),(span56,1),(span29,4),(span59,1),(span04,2)]),
  ([0,3,3,9,1,8],[(span20,1),(span32,4),(span25,1),(span34,4),(span31,1),(span51,4),(span26,1),(span58,4),(span49,1),(span19,3)]),
  ([0,2,3,0,12,7],[(span10,1),(span51,4),(span15,1),(span45,4),(span59,1),(span44,4),(span58,1),(span43,4),(span57,1),(span20,3)]),
  ([4,2,2,1,0,16],[(span00,2),(span10,1),(span51,4),(span33,1),(span53,4),(span18,1),(span59,4),(span22,1),(span52,4),(span25,1),(span05,2)]),
  ([4,1,1,5,5,9],[(span00,2),(span10,1),(span31,4),(span54,1),(span45,4),(span32,1),(span52,4),(span43,1),(span53,4),(span26,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies13_valid : policies13.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies14 : List Policy := [
  ([4,2,0,5,12,2],[(span00,2),(span10,1),(span31,4),(span14,1),(span45,4),(span36,1),(span42,4),(span52,1),(span43,4),(span53,1),(span08,2)]),
  ([4,1,4,14,2,0],[(span00,2),(span10,1),(span21,4),(span43,1),(span34,4),(span44,1),(span35,4),(span32,1),(span39,4),(span36,1),(span06,2)]),
  ([4,6,8,0,4,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span25,4),(span15,1),(span24,4),(span54,1),(span49,4),(span53,1),(span08,2)]),
  ([8,2,5,0,1,9],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span25,4),(span14,1),(span54,4),(span49,1),(span53,4),(span26,1),(span06,2)]),
  ([4,5,2,4,4,6],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span45,4),(span23,1),(span53,4),(span26,1),(span06,2)]),
  ([12,5,2,0,4,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span43,4),(span23,1),(span14,4),(span54,1),(span09,2),(span06,2),(span26,1),(span08,2)]),
  ([6,6,6,3,0,2],[(span23,4),(span17,4),(span14,1),(span04,2),(span28,1),(span00,2),(span57,1),(span33,1),(span56,1),(span01,1),(span11,1),(span29,1),(span36,2),(span02,1)]),
  ([6,3,3,6,0,5],[(span32,4),(span58,4),(span24,3),(span31,2),(span01,1),(span55,1),(span18,1),(span00,2),(span09,2),(span16,2),(span07,1)]),
  ([0,1,0,3,7,13],[(span30,1),(span53,4),(span38,1),(span51,4),(span16,1),(span57,4),(span32,1),(span45,4),(span59,1),(span40,3)]),
  ([4,4,2,3,0,12],[(span00,2),(span20,1),(span52,4),(span34,1),(span14,4),(span23,1),(span53,4),(span38,1),(span51,4),(span36,1),(span09,2)]),
  ([0,3,9,10,1,1],[(span20,1),(span22,4),(span34,1),(span25,4),(span41,1),(span38,4),(span58,1),(span33,4),(span36,1),(span19,3)]),
  ([12,0,1,3,5,4],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span04,2),(span06,2),(span36,1),(span45,4),(span35,1),(span58,4),(span43,1),(span07,2)]),
  ([4,2,6,4,0,9],[(span00,2),(span10,1),(span51,4),(span26,1),(span58,4),(span12,1),(span32,4),(span25,1),(span27,4),(span59,1),(span04,2)]),
  ([4,1,9,0,3,8],[(span00,2),(span10,1),(span21,4),(span43,1),(span57,4),(span48,1),(span26,4),(span24,1),(span54,4),(span45,1),(span05,2)]),
  ([8,10,0,4,0,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span18,4),(span58,1),(span03,2),(span05,2),(span15,1),(span06,2)]),
  ([4,11,1,0,5,4],[(span00,2),(span10,1),(span11,4),(span42,1),(span15,4),(span25,1),(span43,4),(span13,1),(span54,4),(span18,1),(span08,2)]),
  ([8,5,1,9,1,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span05,2),(span03,2),(span43,1),(span34,4),(span54,1),(span36,4),(span26,1),(span08,2)]),
  ([4,4,1,0,3,13],[(span00,2),(span50,1),(span14,4),(span24,1),(span56,4),(span47,1),(span57,4),(span48,1),(span58,4),(span49,1),(span09,2)]),
  ([4,8,3,4,5,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span24,1),(span36,4),(span27,1),(span43,4),(span53,1),(span08,2)]),
  ([4,3,0,2,8,8],[(span00,2),(span10,1),(span41,4),(span32,1),(span42,4),(span36,1),(span59,4),(span13,1),(span53,4),(span17,1),(span07,2)]),
  ([4,6,4,8,0,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span36,4),(span15,1),(span23,4),(span53,1),(span08,2)]),
  ([8,6,1,1,9,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span43,4),(span34,1),(span44,4),(span26,1),(span15,4),(span45,1),(span09,2)]),
  ([12,2,5,1,5,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span03,2),(span04,2),(span44,1),(span26,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([6,7,4,2,3,1],[(span23,4),(span10,4),(span17,3),(span48,2),(span34,2),(span45,1),(span09,2),(span02,1),(span04,1),(span51,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies14_valid : policies14.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies15 : List Policy := [
  ([4,4,4,3,6,4],[(span00,2),(span30,1),(span21,4),(span47,1),(span16,4),(span36,1),(span59,4),(span44,1),(span48,4),(span32,1),(span05,2)]),
  ([4,4,12,3,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span15,4),(span36,1),(span27,4),(span34,1),(span22,4),(span48,1),(span08,2)]),
  ([0,7,1,4,3,9],[(span20,1),(span52,4),(span43,1),(span53,4),(span44,1),(span31,4),(span51,1),(span15,4),(span45,1),(span19,3)]),
  ([4,0,1,10,9,1],[(span00,2),(span20,1),(span32,4),(span41,1),(span47,4),(span34,1),(span44,4),(span58,1),(span33,4),(span36,1),(span09,2)]),
  ([0,4,7,3,5,5],[(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span58,4),(span23,1),(span45,4),(span27,1),(span37,3)]),
  ([12,0,6,2,0,5],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span54,4),(span36,1),(span06,2),(span07,2),(span25,1),(span23,4),(span53,1),(span08,2)]),
  ([0,3,16,2,0,3],[(span10,1),(span21,4),(span13,1),(span22,4),(span39,1),(span27,4),(span16,1),(span26,4),(span35,1),(span55,3)]),
  ([8,1,10,6,0,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span39,1),(span27,4),(span34,1),(span24,4),(span26,1),(span35,4),(span23,1),(span03,2)]),
  ([8,1,0,6,8,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span43,4),(span33,1),(span36,4),(span59,1),(span44,4),(span35,1),(span05,2)]),
  ([4,6,0,13,0,2],[(span00,2),(span10,1),(span11,4),(span32,1),(span35,4),(span58,1),(span33,4),(span16,1),(span34,4),(span54,1),(span09,2)]),
  ([6,2,2,4,2,7],[(span37,4),(span56,4),(span53,3),(span18,2),(span40,1),(span04,2),(span42,1),(span09,1),(span02,2),(span23,2),(span05,1)]),
  ([8,4,0,1,2,10],[(span00,2),(span30,1),(span53,4),(span44,1),(span54,4),(span45,1),(span05,2),(span06,2),(span56,1),(span11,4),(span52,1),(span07,2)]),
  ([0,0,1,7,9,7],[(span30,1),(span33,4),(span26,1),(span48,4),(span39,1),(span59,4),(span34,1),(span47,4),(span41,1),(span55,3)]),
  ([4,0,8,6,6,1],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span48,1),(span35,4),(span45,1),(span27,4),(span34,1),(span04,2)]),
  ([0,0,5,11,5,3],[(span30,1),(span21,4),(span31,1),(span34,4),(span27,1),(span36,4),(span42,1),(span48,4),(span35,1),(span55,3)]),
  ([4,0,1,1,3,16],[(span00,2),(span20,1),(span52,4),(span47,1),(span51,4),(span33,1),(span53,4),(span44,1),(span54,4),(span45,1),(span05,2)]),
  ([0,11,3,4,1,5],[(span20,1),(span11,4),(span51,1),(span15,4),(span23,1),(span53,4),(span44,1),(span34,4),(span27,1),(span19,3)]),
  ([4,8,11,0,1,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span18,4),(span27,1),(span25,4),(span23,1),(span03,2)]),
  ([4,4,5,4,7,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span35,4),(span45,1),(span49,4),(span43,1),(span07,2)]),
  ([4,12,1,1,7,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span44,1),(span17,4),(span43,1),(span49,4),(span36,1),(span06,2)]),
  ([0,3,6,4,11,0],[(span10,1),(span21,4),(span12,1),(span48,4),(span18,1),(span45,4),(span25,1),(span34,4),(span24,1),(span46,3)]),
  ([4,9,3,0,1,8],[(span00,2),(span10,1),(span11,4),(span22,1),(span54,4),(span49,1),(span53,4),(span26,1),(span15,4),(span25,1),(span07,2)]),
  ([8,2,9,1,5,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span23,4),(span45,1),(span27,4),(span34,1),(span44,4),(span26,1),(span06,2)]),
  ([4,14,0,3,4,0],[(span00,2),(span10,1),(span11,4),(span12,1),(span13,4),(span34,1),(span16,4),(span36,1),(span45,4),(span35,1),(span08,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies15_valid : policies15.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies16 : List Policy := [
  ([2,2,3,1,3,11],[(span53,4),(span51,4),(span57,3),(span20,2),(span40,3),(span36,1),(span14,2),(span27,1),(span09,1),(span05,1)]),
  ([6,7,3,2,1,4],[(span51,4),(span23,3),(span13,2),(span32,2),(span46,1),(span07,2),(span00,2),(span04,1),(span17,1),(span18,4),(span02,1)]),
  ([0,17,1,0,3,3],[(span40,1),(span13,4),(span21,1),(span11,4),(span42,1),(span16,4),(span17,1),(span18,4),(span45,1),(span55,3)]),
  ([4,0,2,4,12,3],[(span00,2),(span20,1),(span42,4),(span56,1),(span31,4),(span54,1),(span45,4),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([4,2,0,0,16,3],[(span00,2),(span10,1),(span41,4),(span15,1),(span42,4),(span52,1),(span43,4),(span53,1),(span44,4),(span54,1),(span09,2)]),
  ([4,3,0,14,4,0],[(span00,2),(span10,1),(span31,4),(span13,1),(span43,4),(span16,1),(span36,4),(span39,1),(span32,4),(span35,1),(span08,2)]),
  ([4,1,6,12,0,2],[(span00,2),(span10,1),(span21,4),(span23,1),(span32,4),(span52,1),(span34,4),(span54,1),(span36,4),(span26,1),(span08,2)]),
  ([12,5,0,6,0,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span03,2),(span33,1),(span36,4),(span59,1),(span14,4),(span35,1),(span08,2)]),
  ([2,3,10,1,3,3],[(span23,4),(span22,4),(span17,3),(span47,2),(span56,3),(span49,1),(span20,1),(span36,1),(span09,1),(span28,1),(span00,1)]),
  ([1,2,6,2,7,3],[(span28,4),(span41,4),(span43,3),(span12,2),(span22,2),(span54,3),(span36,2),(span06,1)]),
  ([1,3,2,7,5,3],[(span36,4),(span44,4),(span37,3),(span52,2),(span12,3),(span23,2),(span56,1),(span41,1),(span01,1)]),
  ([2,7,1,7,3,2],[(span17,4),(span33,4),(span14,3),(span41,2),(span54,2),(span39,3),(span46,1),(span20,1),(span00,1),(span01,1)]),
  ([1,10,2,3,3,2],[(span10,4),(span12,4),(span36,3),(span15,2),(span25,2),(span59,2),(span44,3),(span07,1)]),
  ([4,0,8,6,0,7],[(span00,2),(span50,1),(span23,4),(span53,1),(span38,4),(span51,1),(span24,4),(span34,1),(span57,4),(span39,1),(span09,2)]),
  ([0,8,3,2,6,5],[(span30,1),(span12,4),(span52,1),(span47,4),(span41,1),(span15,4),(span36,1),(span59,4),(span44,1),(span28,3)]),
  ([12,4,0,1,2,6],[(span00,2),(span30,1),(span03,2),(span01,2),(span51,1),(span06,2),(span02,2),(span52,1),(span17,4),(span44,1),(span54,4),(span45,1),(span05,2)]),
  ([8,0,4,10,2,1],[(span00,2),(span30,1),(span03,2),(span01,2),(span41,1),(span32,4),(span52,1),(span34,4),(span44,1),(span26,4),(span36,1),(span09,2)]),
  ([4,4,5,5,1,6],[(span00,2),(span20,1),(span32,4),(span35,1),(span58,4),(span43,1),(span16,4),(span56,1),(span29,4),(span59,1),(span04,2)]),
  ([8,4,5,4,3,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span33,4),(span43,1),(span25,4),(span45,1),(span09,2),(span04,2),(span44,1),(span08,2)]),
  ([4,4,7,0,9,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span25,4),(span27,1),(span49,4),(span53,1),(span44,4),(span24,1),(span06,2)]),
  ([16,2,0,0,4,3],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span03,2),(span53,1),(span08,2),(span04,2),(span54,1),(span45,4),(span15,1),(span06,2)]),
  ([8,9,1,0,3,4],[(span00,2),(span10,1),(span11,4),(span42,1),(span06,2),(span03,2),(span49,1),(span59,4),(span44,1),(span17,4),(span25,1),(span05,2)]),
  ([1,2,2,7,3,6],[(span52,4),(span38,4),(span54,2),(span36,3),(span13,2),(span46,2),(span41,1),(span23,2),(span00,1)]),
  ([2,6,7,3,2,2],[(span26,4),(span10,4),(span23,3),(span49,2),(span39,3),(span57,2),(span14,2),(span04,1),(span07,1)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies16_valid : policies16.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies17 : List Policy := [
  ([6,3,1,2,6,5],[(span45,4),(span53,4),(span11,3),(span42,2),(span31,2),(span55,1),(span00,2),(span04,1),(span27,1),(span07,2),(span06,1)]),
  ([2,3,3,2,11,1],[(span46,4),(span49,4),(span17,3),(span44,2),(span22,3),(span32,2),(span51,1),(span47,1),(span05,1),(span01,1)]),
  ([0,3,2,14,0,5],[(span50,1),(span35,4),(span26,1),(span33,4),(span21,1),(span31,4),(span34,1),(span57,4),(span39,1),(span19,3)]),
  ([8,4,0,0,10,3],[(span00,2),(span40,1),(span04,2),(span01,2),(span51,1),(span42,4),(span52,1),(span43,4),(span53,1),(span18,4),(span45,1),(span05,2)]),
  ([8,0,4,3,10,0],[(span00,2),(span30,1),(span03,2),(span01,2),(span41,1),(span25,4),(span34,1),(span44,4),(span48,1),(span42,4),(span36,1),(span09,2)]),
  ([8,0,1,9,1,6],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span33,4),(span53,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)]),
  ([4,1,6,0,4,10],[(span00,2),(span10,1),(span51,4),(span26,1),(span58,4),(span23,1),(span45,4),(span59,1),(span22,4),(span52,1),(span07,2)]),
  ([4,1,10,2,0,8],[(span00,2),(span10,1),(span51,4),(span26,1),(span58,4),(span23,1),(span25,4),(span34,1),(span22,4),(span39,1),(span09,2)]),
  ([4,6,0,1,2,12],[(span00,2),(span10,1),(span51,4),(span15,1),(span14,4),(span34,1),(span57,4),(span48,1),(span58,4),(span49,1),(span09,2)]),
  ([4,2,14,1,0,4],[(span00,2),(span10,1),(span21,4),(span23,1),(span25,4),(span17,1),(span26,4),(span24,1),(span54,4),(span39,1),(span02,2)]),
  ([0,3,13,0,5,3],[(span10,1),(span21,4),(span13,1),(span24,4),(span42,1),(span48,4),(span18,1),(span27,4),(span25,1),(span55,3)]),
  ([4,9,6,4,0,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span25,4),(span23,1),(span13,4),(span54,1),(span36,4),(span26,1),(span08,2)]),
  ([0,7,3,8,6,0],[(span10,1),(span11,4),(span42,1),(span33,4),(span43,1),(span34,4),(span14,1),(span45,4),(span18,1),(span28,3)]),
  ([4,14,2,1,0,4],[(span00,2),(span10,1),(span11,4),(span12,1),(span53,4),(span35,1),(span14,4),(span24,1),(span16,4),(span27,1),(span09,2)]),
  ([8,2,10,1,0,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span23,4),(span35,1),(span26,4),(span24,1),(span54,4),(span27,1),(span07,2)]),
  ([1,7,1,3,6,3],[(span19,4),(span48,4),(span16,3),(span51,2),(span31,3),(span43,2),(span50,1),(span23,1),(span05,1)]),
  ([2,2,7,2,2,7],[(span51,4),(span23,4),(span52,3),(span17,2),(span39,2),(span28,3),(span40,2),(span09,1),(span04,1)]),
  ([1,6,3,2,3,6],[(span53,4),(span14,4),(span20,3),(span52,2),(span47,3),(span19,2),(span33,1),(span36,1),(span06,1)]),
  ([4,4,0,3,14,0],[(span00,2),(span30,1),(span12,4),(span48,1),(span44,4),(span34,1),(span47,4),(span41,1),(span45,4),(span36,1),(span06,2)]),
  ([8,0,4,1,6,6],[(span00,2),(span30,1),(span03,2),(span01,2),(span51,1),(span42,4),(span52,1),(span25,4),(span45,1),(span59,4),(span44,1),(span08,2)]),
  ([4,0,2,9,6,4],[(span00,2),(span20,1),(span32,4),(span41,1),(span51,4),(span33,1),(span49,4),(span27,1),(span34,4),(span44,1),(span08,2)]),
  ([8,8,1,1,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span53,1),(span17,4),(span34,1),(span54,4),(span45,1),(span05,2)]),
  ([12,8,1,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span18,4),(span35,1),(span05,2)]),
  ([8,1,2,4,0,10],[(span00,2),(span10,1),(span51,4),(span26,1),(span58,4),(span23,1),(span05,2),(span02,2),(span52,1),(span34,4),(span54,1),(span09,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies17_valid : policies17.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies18 : List Policy := [
  ([4,2,4,7,0,8],[(span00,2),(span10,1),(span51,4),(span33,1),(span53,4),(span18,1),(span39,4),(span32,1),(span25,4),(span34,1),(span04,2)]),
  ([4,1,1,4,3,12],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span25,1),(span35,4),(span44,1),(span54,4),(span49,1),(span03,2)]),
  ([4,1,4,1,10,5],[(span00,2),(span10,1),(span41,4),(span35,1),(span26,4),(span42,1),(span52,4),(span43,1),(span49,4),(span59,1),(span04,2)]),
  ([0,1,10,8,2,3],[(span10,1),(span21,4),(span49,1),(span39,4),(span48,1),(span26,4),(span24,1),(span34,4),(span25,1),(span55,3)]),
  ([4,1,5,8,3,4],[(span00,2),(span10,1),(span21,4),(span43,1),(span57,4),(span48,1),(span35,4),(span45,1),(span36,4),(span24,1),(span04,2)]),
  ([4,1,9,2,9,0],[(span00,2),(span10,1),(span21,4),(span23,1),(span25,4),(span34,1),(span44,4),(span48,1),(span42,4),(span36,1),(span09,2)]),
  ([4,5,5,8,1,2],[(span00,2),(span10,1),(span11,4),(span42,1),(span33,4),(span53,1),(span35,4),(span25,1),(span27,4),(span59,1),(span04,2)]),
  ([0,8,4,1,11,0],[(span10,1),(span11,4),(span12,1),(span43,4),(span17,1),(span26,4),(span36,1),(span45,4),(span14,1),(span40,3)]),
  ([9,1,1,3,2,7],[(span50,4),(span38,3),(span47,2),(span09,2),(span07,1),(span16,1),(span20,1),(span06,2),(span02,2),(span59,1),(span04,1),(span58,2),(span03,1)]),
  ([0,8,7,2,0,7],[(span50,1),(span14,4),(span31,1),(span51,4),(span36,1),(span27,4),(span57,1),(span12,4),(span53,1),(span28,3)]),
  ([4,2,0,11,0,8],[(span00,2),(span30,1),(span53,4),(span38,1),(span51,4),(span16,1),(span34,4),(span14,1),(span32,4),(span39,1),(span09,2)]),
  ([12,4,5,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span25,4),(span35,1),(span08,2),(span04,2),(span54,1),(span09,2)]),
  ([8,8,2,0,6,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span05,2),(span03,2),(span43,1),(span16,4),(span26,1),(span44,4),(span54,1),(span09,2)]),
  ([4,4,6,6,4,1],[(span00,2),(span20,1),(span11,4),(span31,1),(span24,4),(span36,1),(span49,4),(span53,1),(span35,4),(span25,1),(span07,2)]),
  ([0,1,3,0,1,19],[(span10,1),(span51,4),(span24,1),(span54,4),(span27,1),(span57,4),(span48,1),(span58,4),(span23,1),(span55,3)]),
  ([0,6,0,6,0,11],[(span10,2),(span51,3),(span33,2),(span53,3),(span18,2),(span59,3),(span14,2),(span32,3),(span52,2),(span37,1)]),
  ([4,3,0,8,10,0],[(span00,2),(span10,1),(span31,4),(span13,1),(span43,4),(span16,1),(span42,4),(span48,1),(span35,4),(span45,1),(span09,2)]),
  ([8,5,0,5,6,1],[(span00,2),(span10,1),(span11,4),(span42,1),(span06,2),(span03,2),(span43,1),(span34,4),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([4,5,0,7,4,5],[(span00,2),(span10,1),(span11,4),(span32,1),(span35,4),(span58,1),(span43,4),(span34,1),(span54,4),(span36,1),(span06,2)]),
  ([4,13,1,6,1,0],[(span00,2),(span10,1),(span11,4),(span22,1),(span14,4),(span35,1),(span17,4),(span43,1),(span33,4),(span36,1),(span09,2)]),
  ([4,7,8,0,6,0],[(span00,2),(span10,1),(span11,4),(span12,1),(span49,4),(span45,1),(span25,4),(span16,1),(span24,4),(span44,1),(span08,2)]),
  ([2,1,6,1,6,6],[(span25,4),(span59,4),(span42,4),(span31,1),(span49,1),(span21,2),(span58,2),(span46,1),(span10,1),(span00,1),(span08,1)]),
  ([6,2,8,3,1,3],[(span21,4),(span37,3),(span55,2),(span15,2),(span27,2),(span58,1),(span08,2),(span09,1),(span06,1),(span42,1),(span02,1),(span22,2),(span04,1)]),
  ([1,2,3,6,7,2],[(span33,4),(span45,4),(span22,3),(span44,2),(span52,2),(span37,2),(span47,1),(span10,2),(span08,1)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies18_valid : policies18.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies19 : List Policy := [
  ([1,7,6,2,2,3],[(span21,4),(span16,4),(span54,3),(span40,2),(span20,2),(span17,1),(span15,1),(span32,2),(span18,1),(span08,1)]),
  ([10,1,3,6,0,3],[(span36,4),(span23,3),(span32,2),(span51,1),(span02,1),(span07,2),(span19,1),(span00,2),(span04,2),(span01,2),(span53,2),(span08,1)]),
  ([1,10,3,1,3,3],[(span13,4),(span19,4),(span41,3),(span51,2),(span26,3),(span17,2),(span52,1),(span32,1),(span02,1)]),
  ([2,3,3,10,1,3],[(span36,4),(span30,4),(span57,3),(span25,2),(span14,3),(span31,2),(span28,1),(span48,1),(span08,1),(span01,1)]),
  ([5,1,3,3,7,3],[(span43,4),(span29,3),(span51,2),(span46,3),(span39,2),(span08,2),(span34,1),(span02,1),(span50,1),(span14,1),(span05,1),(span04,1)]),
  ([1,3,2,3,9,3],[(span46,4),(span49,4),(span52,3),(span32,2),(span24,1),(span17,2),(span21,1),(span14,1),(span44,1),(span31,1),(span01,1)]),
  ([5,6,1,7,1,2],[(span11,4),(span35,4),(span34,3),(span54,2),(span09,1),(span16,2),(span06,1),(span21,1),(span46,1),(span00,1),(span03,2)]),
  ([4,4,2,0,8,7],[(span00,2),(span50,1),(span14,4),(span24,1),(span56,4),(span29,1),(span49,4),(span53,1),(span48,4),(span52,1),(span07,2)]),
  ([0,0,7,2,2,13],[(span40,1),(span54,4),(span36,1),(span56,4),(span47,1),(span57,4),(span32,1),(span23,4),(span53,1),(span28,3)]),
  ([4,8,0,0,6,7],[(span00,2),(span40,1),(span54,4),(span45,1),(span41,4),(span51,1),(span16,4),(span57,1),(span12,4),(span53,1),(span08,2)]),
  ([0,3,1,1,17,2],[(span30,1),(span43,4),(span25,1),(span41,4),(span51,1),(span42,4),(span48,1),(span44,4),(span54,1),(span19,3)]),
  ([4,0,4,2,6,9],[(span00,2),(span30,1),(span23,4),(span41,1),(span51,4),(span36,1),(span59,4),(span44,1),(span48,4),(span52,1),(span07,2)]),
  ([0,0,1,17,3,3],[(span20,1),(span39,4),(span36,1),(span33,4),(span43,1),(span34,4),(span44,1),(span38,4),(span41,1),(span55,3)]),
  ([4,0,5,1,13,2],[(span00,2),(span20,1),(span42,4),(span56,1),(span41,4),(span35,1),(span44,4),(span54,1),(span27,4),(span43,1),(span03,2)]),
  ([0,0,11,5,8,0],[(span20,1),(span22,4),(span31,1),(span41,4),(span23,1),(span43,4),(span27,1),(span36,4),(span26,1),(span28,3)]),
  ([8,0,1,5,5,6],[(span00,2),(span20,1),(span02,2),(span03,2),(span53,1),(span35,4),(span45,1),(span59,4),(span34,1),(span47,4),(span51,1),(span06,2)]),
  ([0,11,4,8,0,1],[(span20,1),(span12,4),(span21,1),(span38,4),(span26,1),(span15,4),(span25,1),(span34,4),(span54,1),(span19,3)]),
  ([4,4,7,4,1,5],[(span00,2),(span20,1),(span11,4),(span41,1),(span25,4),(span27,1),(span59,4),(span24,1),(span33,4),(span53,1),(span08,2)]),
  ([4,3,4,1,0,13],[(span00,2),(span10,1),(span51,4),(span33,1),(span53,4),(span18,1),(span59,4),(span14,1),(span25,4),(span57,1),(span02,2)]),
  ([4,3,0,0,2,16],[(span00,2),(span10,1),(span51,4),(span42,1),(span52,4),(span43,1),(span53,4),(span18,1),(span59,4),(span14,1),(span05,2)]),
  ([12,1,6,0,0,6],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span05,2),(span23,1),(span53,4),(span26,1),(span24,4),(span54,1),(span09,2)]),
  ([8,6,6,0,4,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span23,4),(span25,1),(span16,4),(span26,1),(span44,4),(span54,1),(span09,2)]),
  ([12,6,0,3,4,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span03,2),(span04,2),(span34,1),(span16,4),(span36,1),(span45,4),(span35,1),(span08,2)]),
  ([2,3,9,3,3,2],[(span25,4),(span28,4),(span12,3),(span49,2),(span36,3),(span51,2),(span44,1),(span01,1),(span22,1),(span04,1)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies19_valid : policies19.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies20 : List Policy := [
  ([5,5,3,2,0,7],[(span13,4),(span57,4),(span50,3),(span28,2),(span38,2),(span16,1),(span01,1),(span06,2),(span29,1),(span09,2)]),
  ([6,5,3,2,3,4],[(span11,4),(span50,4),(span27,3),(span43,2),(span36,2),(span14,1),(span06,1),(span03,1),(span04,2),(span48,1),(span08,2)]),
  ([1,3,7,2,6,2],[(span27,4),(span44,4),(span12,3),(span32,2),(span50,2),(span21,2),(span26,1),(span46,2),(span01,1)]),
  ([1,7,3,6,2,2],[(span30,4),(span15,4),(span18,3),(span59,2),(span22,3),(span38,2),(span47,1),(span47,1),(span07,1)]),
  ([4,4,0,3,2,12],[(span00,2),(span30,1),(span53,4),(span38,1),(span51,4),(span42,1),(span52,4),(span34,1),(span14,4),(span45,1),(span09,2)]),
  ([0,4,6,0,4,10],[(span20,1),(span52,4),(span17,1),(span58,4),(span23,1),(span41,4),(span51,1),(span24,4),(span54,1),(span19,3)]),
  ([8,0,2,2,4,9],[(span00,2),(span20,1),(span52,4),(span25,1),(span41,4),(span31,1),(span54,4),(span36,1),(span06,2),(span03,2),(span53,1),(span08,2)]),
  ([0,0,4,1,7,12],[(span20,1),(span52,4),(span34,1),(span54,4),(span29,1),(span41,4),(span23,1),(span53,4),(span26,1),(span46,3)]),
  ([4,0,1,2,13,5],[(span00,2),(span20,1),(span52,4),(span47,1),(span41,4),(span35,1),(span44,4),(span54,1),(span49,4),(span33,1),(span06,2)]),
  ([4,0,17,1,1,2],[(span00,2),(span20,1),(span22,4),(span34,1),(span25,4),(span45,1),(span29,4),(span51,1),(span26,4),(span58,1),(span03,2)]),
  ([4,8,1,7,1,4],[(span00,2),(span20,1),(span11,4),(span31,1),(span34,4),(span43,1),(span53,4),(span35,1),(span15,4),(span36,1),(span09,2)]),
  ([8,4,6,1,2,4],[(span00,2),(span20,1),(span02,2),(span01,2),(span31,1),(span14,4),(span45,1),(span27,4),(span43,1),(span53,4),(span26,1),(span06,2)]),
  ([16,4,2,3,0,0],[(span00,2),(span20,1),(span02,2),(span01,2),(span21,1),(span13,4),(span34,1),(span07,2),(span05,2),(span35,1),(span08,2),(span06,2),(span36,1),(span09,2)]),
  ([4,6,0,1,10,4],[(span00,2),(span10,1),(span41,4),(span32,1),(span42,4),(span16,1),(span17,4),(span44,1),(span54,4),(span49,1),(span03,2)]),
  ([4,1,2,12,6,0],[(span00,2),(span10,1),(span31,4),(span24,1),(span36,4),(span49,1),(span43,4),(span25,1),(span32,4),(span48,1),(span08,2)]),
  ([4,3,4,13,0,1],[(span00,2),(span10,1),(span21,4),(span33,1),(span36,4),(span18,1),(span35,4),(span14,1),(span34,4),(span57,1),(span02,2)]),
  ([4,1,7,8,1,4],[(span00,2),(span10,1),(span21,4),(span23,1),(span35,4),(span48,1),(span52,4),(span27,1),(span36,4),(span24,1),(span04,2)]),
  ([4,1,11,8,1,0],[(span00,2),(span10,1),(span21,4),(span23,1),(span32,4),(span48,1),(span26,4),(span24,1),(span34,4),(span27,1),(span09,2)]),
  ([4,6,8,1,0,6],[(span00,2),(span10,1),(span11,4),(span52,1),(span25,4),(span14,1),(span54,4),(span36,1),(span26,4),(span58,1),(span03,2)]),
  ([12,2,0,0,8,3],[(span00,2),(span10,1),(span01,2),(span02,2),(span52,1),(span07,2),(span03,2),(span53,1),(span44,4),(span54,1),(span45,4),(span15,1),(span06,2)]),
  ([8,1,5,0,9,2],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span24,4),(span54,1),(span45,4),(span25,1),(span43,4),(span53,1),(span08,2)]),
  ([4,17,3,0,1,0],[(span00,2),(span10,1),(span11,4),(span22,1),(span13,4),(span49,1),(span18,4),(span26,1),(span15,4),(span25,1),(span07,2)]),
  ([5,2,2,11,2,0],[(span34,4),(span36,4),(span35,3),(span48,2),(span12,2),(span03,1),(span20,1),(span00,2),(span29,1),(span01,2)]),
  ([6,4,3,7,3,0],[(span15,4),(span39,4),(span43,3),(span21,2),(span35,1),(span08,2),(span01,1),(span24,1),(span04,2),(span37,2),(span00,1)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies20_valid : policies20.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies21 : List Policy := [
  ([2,5,3,2,7,3],[(span17,4),(span45,4),(span56,3),(span46,2),(span20,3),(span31,2),(span43,1),(span12,1),(span03,1),(span04,1)]),
  ([2,0,2,2,2,14],[(span59,4),(span55,4),(span53,4),(span38,1),(span39,1),(span24,1),(span42,2),(span56,1),(span25,1),(span01,1),(span52,1),(span07,1)]),
  ([2,7,2,2,2,7],[(span17,4),(span54,4),(span12,3),(span20,2),(span55,3),(span41,2),(span33,2),(span01,1),(span06,1)]),
  ([4,0,4,5,10,2],[(span00,2),(span30,1),(span23,4),(span45,1),(span36,4),(span56,1),(span47,4),(span57,1),(span48,4),(span44,1),(span04,2)]),
  ([4,12,4,2,2,1],[(span00,2),(span30,1),(span12,4),(span42,1),(span15,4),(span35,1),(span17,4),(span47,1),(span29,4),(span59,1),(span04,2)]),
  ([12,0,0,9,2,2],[(span00,2),(span30,1),(span03,2),(span01,2),(span51,1),(span06,2),(span02,2),(span52,1),(span34,4),(span44,1),(span35,4),(span45,1),(span09,2)]),
  ([4,0,8,11,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span35,4),(span48,1),(span39,4),(span36,1),(span24,4),(span34,1),(span07,2)]),
  ([4,0,10,2,4,5],[(span00,2),(span20,1),(span22,4),(span54,1),(span27,4),(span25,1),(span41,4),(span38,1),(span58,4),(span33,1),(span06,2)]),
  ([4,8,1,10,1,1],[(span00,2),(span20,1),(span12,4),(span33,1),(span15,4),(span35,1),(span38,4),(span47,1),(span34,4),(span54,1),(span09,2)]),
  ([4,12,5,3,1,0],[(span00,2),(span20,1),(span11,4),(span31,1),(span13,4),(span43,1),(span25,4),(span35,1),(span18,4),(span36,1),(span06,2)]),
  ([4,4,7,9,1,0],[(span00,2),(span20,1),(span11,4),(span21,1),(span33,4),(span26,1),(span35,4),(span45,1),(span27,4),(span34,1),(span04,2)]),
  ([8,1,0,2,12,2],[(span00,2),(span10,1),(span01,2),(span04,2),(span54,1),(span45,4),(span35,1),(span48,4),(span52,1),(span43,4),(span33,1),(span06,2)]),
  ([4,1,0,13,2,5],[(span00,2),(span10,1),(span31,4),(span34,1),(span57,4),(span42,1),(span33,4),(span53,1),(span35,4),(span45,1),(span09,2)]),
  ([4,3,4,1,8,5],[(span00,2),(span10,1),(span21,4),(span53,1),(span44,4),(span14,1),(span45,4),(span39,1),(span52,4),(span16,1),(span06,2)]),
  ([4,2,14,4,0,1],[(span00,2),(span10,1),(span21,4),(span12,1),(span22,4),(span54,1),(span27,4),(span25,1),(span35,4),(span26,1),(span06,2)]),
  ([4,6,0,6,8,1],[(span00,2),(span10,1),(span11,4),(span39,1),(span45,4),(span15,1),(span33,4),(span53,1),(span44,4),(span34,1),(span07,2)]),
  ([4,5,12,2,0,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span27,4),(span59,1),(span24,4),(span33,1),(span23,4),(span35,1),(span08,2)]),
  ([0,9,2,4,7,2],[(span10,1),(span11,4),(span52,1),(span16,4),(span26,1),(span35,4),(span23,1),(span49,4),(span59,1),(span40,3)]),
  ([12,1,1,5,5,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span07,2),(span43,1),(span33,4),(span26,1),(span44,4),(span54,1),(span09,2)]),
  ([4,10,0,6,0,5],[(span00,2),(span10,1),(span11,4),(span32,1),(span14,4),(span54,1),(span36,4),(span33,1),(span53,4),(span17,1),(span07,2)]),
  ([20,1,1,1,1,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span09,2),(span06,2),(span26,1),(span08,2)]),
  ([8,9,0,6,2,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span05,2),(span03,2),(span43,1),(span34,4),(span44,1),(span18,4),(span36,1),(span06,2)]),
  ([16,2,2,0,0,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span53,4),(span26,1),(span06,2),(span04,2),(span54,1),(span09,2),(span05,2),(span25,1),(span07,2)]),
  ([12,2,8,3,0,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span03,2),(span04,2),(span34,1),(span25,4),(span35,1),(span26,4),(span36,1),(span09,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies21_valid : policies21.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies22 : List Policy := [
  ([5,1,7,1,1,7],[(span54,4),(span26,4),(span52,3),(span14,1),(span20,2),(span05,2),(span00,1),(span33,1),(span29,1),(span01,1),(span43,1),(span03,1)]),
  ([2,2,3,3,1,11],[(span52,4),(span55,4),(span51,3),(span31,2),(span26,2),(span23,1),(span39,1),(span13,2),(span49,1),(span08,1),(span09,1)]),
  ([1,2,3,3,6,6],[(span48,4),(span54,4),(span30,3),(span10,2),(span43,2),(span51,2),(span25,3),(span06,1)]),
  ([5,1,11,2,2,1],[(span23,4),(span24,4),(span29,3),(span39,2),(span47,2),(span07,1),(span02,1),(span50,1),(span00,1),(span17,1),(span08,2)]),
  ([6,3,4,2,7,1],[(span47,4),(span20,4),(span18,3),(span36,2),(span50,1),(span06,1),(span05,2),(span43,1),(span03,2),(span44,2),(span04,1)]),
  ([6,3,2,7,2,3],[(span36,4),(span34,3),(span14,2),(span55,3),(span28,2),(span01,2),(span08,1),(span11,1),(span02,2),(span43,2),(span03,1)]),
  ([6,10,3,3,0,1],[(span12,4),(span15,4),(span38,3),(span29,2),(span55,1),(span09,1),(span00,2),(span22,1),(span04,2),(span17,2),(span07,1)]),
  ([1,2,1,7,7,3],[(span30,4),(span41,4),(span42,3),(span39,2),(span59,3),(span37,1),(span16,1),(span26,1),(span17,1),(span08,1)]),
  ([2,7,7,2,3,1],[(span11,4),(span23,4),(span44,3),(span26,2),(span16,3),(span37,2),(span29,1),(span54,1),(span00,1),(span09,1)]),
  ([4,9,2,0,0,10],[(span00,2),(span50,1),(span15,4),(span24,1),(span54,4),(span18,1),(span58,4),(span21,1),(span11,4),(span52,1),(span07,2)]),
  ([4,8,0,4,2,7],[(span00,2),(span40,1),(span54,4),(span45,1),(span15,4),(span56,1),(span38,4),(span58,1),(span12,4),(span52,1),(span07,2)]),
  ([0,8,0,11,4,1],[(span40,1),(span13,4),(span53,1),(span35,4),(span45,1),(span36,4),(span42,1),(span11,4),(span47,1),(span37,3)]),
  ([4,16,0,2,2,1],[(span00,2),(span30,1),(span13,4),(span34,1),(span16,4),(span56,1),(span11,4),(span48,1),(span18,4),(span45,1),(span05,2)]),
  ([8,4,0,10,0,3],[(span00,2),(span30,1),(span12,4),(span52,1),(span34,4),(span54,1),(span09,2),(span05,2),(span35,1),(span38,4),(span51,1),(span06,2)]),
  ([4,4,4,2,2,9],[(span00,2),(span30,1),(span21,4),(span51,1),(span15,4),(span45,1),(span59,4),(span34,1),(span57,4),(span48,1),(span08,2)]),
  ([12,0,4,1,6,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span07,2),(span04,2),(span44,1),(span08,2),(span05,2),(span45,1),(span09,2)]),
  ([8,0,8,2,6,1],[(span00,2),(span30,1),(span21,4),(span41,1),(span05,2),(span04,2),(span44,1),(span48,4),(span52,1),(span27,4),(span36,1),(span06,2)]),
  ([8,0,8,6,2,1],[(span00,2),(span30,1),(span21,4),(span41,1),(span05,2),(span02,2),(span52,1),(span34,4),(span44,1),(span26,4),(span36,1),(span09,2)]),
  ([4,4,2,4,4,7],[(span00,2),(span20,1),(span52,4),(span25,1),(span41,4),(span51,1),(span33,4),(span53,1),(span18,4),(span59,1),(span04,2)]),
  ([4,0,2,6,4,9],[(span00,2),(span20,1),(span52,4),(span25,1),(span41,4),(span31,1),(span54,4),(span36,1),(span33,4),(span53,1),(span08,2)]),
  ([8,0,2,0,2,13],[(span00,2),(span20,1),(span52,4),(span47,1),(span51,4),(span24,1),(span54,4),(span45,1),(span05,2),(span03,2),(span53,1),(span08,2)]),
  ([4,0,1,5,15,0],[(span00,2),(span20,1),(span42,4),(span33,1),(span49,4),(span45,1),(span41,4),(span47,1),(span34,4),(span44,1),(span08,2)]),
  ([4,0,9,1,7,4],[(span00,2),(span20,1),(span42,4),(span33,1),(span21,4),(span47,1),(span25,4),(span45,1),(span59,4),(span44,1),(span08,2)]),
  ([8,0,2,8,4,3],[(span00,2),(span20,1),(span02,2),(span03,2),(span53,1),(span35,4),(span25,1),(span47,4),(span51,1),(span36,4),(span59,1),(span04,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies22_valid : policies22.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies23 : List Policy := [
  ([4,4,9,1,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span54,1),(span27,4),(span43,1),(span53,4),(span35,1),(span05,2)]),
  ([0,8,9,3,3,1],[(span20,1),(span11,4),(span51,1),(span24,4),(span44,1),(span18,4),(span45,1),(span23,4),(span43,1),(span37,3)]),
  ([8,4,1,5,1,6],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span53,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)]),
  ([12,0,6,0,4,3],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span06,2),(span03,2),(span53,1),(span44,4),(span54,1),(span27,4),(span25,1),(span05,2)]),
  ([12,4,1,5,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span34,4),(span54,1),(span09,2),(span05,2),(span35,1),(span08,2)]),
  ([16,0,1,1,5,2],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span06,2),(span03,2),(span43,1),(span07,2),(span04,2),(span54,1),(span45,4),(span35,1),(span08,2)]),
  ([4,2,0,18,0,1],[(span00,2),(span10,1),(span38,4),(span35,1),(span32,4),(span52,1),(span34,4),(span13,1),(span33,4),(span36,1),(span09,2)]),
  ([0,5,4,5,4,6],[(span10,1),(span51,4),(span16,1),(span43,4),(span53,1),(span35,4),(span32,1),(span22,4),(span54,1),(span19,3)]),
  ([0,10,4,0,3,7],[(span10,1),(span51,4),(span15,1),(span25,4),(span57,1),(span12,4),(span53,1),(span18,4),(span59,1),(span40,3)]),
  ([8,2,0,0,8,7],[(span00,2),(span10,1),(span51,4),(span15,1),(span05,2),(span02,2),(span52,1),(span43,4),(span53,1),(span44,4),(span54,1),(span09,2)]),
  ([4,1,0,1,10,9],[(span00,2),(span10,1),(span41,4),(span45,1),(span59,4),(span44,1),(span58,4),(span33,1),(span42,4),(span52,1),(span07,2)]),
  ([0,2,7,9,0,6],[(span10,1),(span31,4),(span54,1),(span36,4),(span16,1),(span57,4),(span32,1),(span23,4),(span53,1),(span28,3)]),
  ([4,1,0,6,8,6],[(span00,2),(span10,1),(span31,4),(span54,1),(span45,4),(span35,1),(span58,4),(span33,1),(span42,4),(span52,1),(span07,2)]),
  ([4,5,1,4,11,0],[(span00,2),(span10,1),(span31,4),(span24,1),(span42,4),(span48,1),(span17,4),(span43,1),(span49,4),(span45,1),(span05,2)]),
  ([4,5,13,0,3,0],[(span00,2),(span10,1),(span21,4),(span43,1),(span25,4),(span45,1),(span18,4),(span48,1),(span22,4),(span24,1),(span06,2)]),
  ([4,2,10,1,8,0],[(span00,2),(span10,1),(span21,4),(span12,1),(span42,4),(span24,1),(span44,4),(span35,1),(span25,4),(span27,1),(span09,2)]),
  ([8,1,5,4,3,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span48,1),(span58,4),(span43,1),(span25,4),(span45,1),(span36,4),(span24,1),(span04,2)]),
  ([4,5,4,6,2,4],[(span00,2),(span10,1),(span11,4),(span32,1),(span25,4),(span43,1),(span33,4),(span36,1),(span59,4),(span44,1),(span08,2)]),
  ([4,6,4,7,4,0],[(span00,2),(span10,1),(span11,4),(span12,1),(span33,4),(span36,1),(span27,4),(span34,1),(span44,4),(span35,1),(span05,2)]),
  ([0,3,0,3,1,14],[(span58,4),(span51,4),(span50,4),(span11,1),(span18,1),(span39,2),(span43,1),(span14,1),(span52,1),(span54,1),(span34,1)]),
  ([1,7,3,1,7,2],[(span45,4),(span11,4),(span13,3),(span58,2),(span26,3),(span40,2),(span47,1),(span37,1),(span07,1)]),
  ([5,4,7,3,3,0],[(span23,4),(span24,3),(span38,3),(span18,2),(span40,2),(span12,1),(span00,1),(span02,2),(span09,1),(span47,1),(span16,1),(span07,1)]),
  ([6,0,11,0,3,2],[(span27,4),(span22,4),(span23,3),(span58,2),(span41,2),(span08,1),(span01,1),(span40,1),(span06,2),(span00,2)]),
  ([8,8,4,0,2,3],[(span00,2),(span40,1),(span04,2),(span01,2),(span51,1),(span15,4),(span45,1),(span27,4),(span57,1),(span12,4),(span53,1),(span08,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies23_valid : policies23.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies24 : List Policy := [
  ([12,0,4,4,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span06,2),(span02,2),(span52,1),(span25,4),(span45,1),(span09,2),(span03,2),(span53,1),(span08,2)]),
  ([0,0,0,5,0,19],[(span30,1),(span53,4),(span38,1),(span51,4),(span36,1),(span59,4),(span34,1),(span57,4),(span32,1),(span55,3)]),
  ([4,4,0,2,12,3],[(span00,2),(span30,1),(span13,4),(span54,1),(span45,4),(span35,1),(span48,4),(span52,1),(span47,4),(span51,1),(span06,2)]),
  ([4,0,8,2,10,1],[(span00,2),(span30,1),(span21,4),(span41,1),(span45,4),(span36,1),(span24,4),(span44,1),(span48,4),(span52,1),(span07,2)]),
  ([12,0,2,2,0,9],[(span00,2),(span20,1),(span52,4),(span25,1),(span05,2),(span01,2),(span31,1),(span54,4),(span36,1),(span06,2),(span03,2),(span53,1),(span08,2)]),
  ([4,0,2,0,6,13],[(span00,2),(span20,1),(span52,4),(span43,1),(span53,4),(span26,1),(span56,4),(span41,1),(span45,4),(span59,1),(span04,2)]),
  ([4,0,3,9,9,0],[(span00,2),(span20,1),(span32,4),(span25,1),(span47,4),(span31,1),(span44,4),(span26,1),(span33,4),(span49,1),(span09,2)]),
  ([4,0,5,9,3,4],[(span00,2),(span20,1),(span32,4),(span41,1),(span31,4),(span44,1),(span58,4),(span43,1),(span27,4),(span36,1),(span06,2)]),
  ([4,0,9,8,3,1],[(span00,2),(span20,1),(span22,4),(span44,1),(span38,4),(span51,1),(span33,4),(span43,1),(span25,4),(span45,1),(span09,2)]),
  ([4,4,1,6,1,9],[(span00,2),(span20,1),(span12,4),(span53,1),(span35,4),(span41,1),(span51,4),(span36,1),(span59,4),(span34,1),(span07,2)]),
  ([4,4,5,2,5,5],[(span00,2),(span20,1),(span12,4),(span33,1),(span56,4),(span47,1),(span25,4),(span35,1),(span44,4),(span54,1),(span09,2)]),
  ([0,7,5,5,5,2],[(span20,1),(span11,4),(span51,1),(span33,4),(span43,1),(span25,4),(span35,1),(span44,4),(span54,1),(span19,3)]),
  ([8,0,5,5,7,0],[(span00,2),(span20,1),(span02,2),(span01,2),(span41,1),(span35,4),(span44,1),(span24,4),(span36,1),(span49,4),(span43,1),(span07,2)]),
  ([8,4,1,1,3,8],[(span00,2),(span20,1),(span02,2),(span01,2),(span41,1),(span15,4),(span36,1),(span59,4),(span44,1),(span58,4),(span43,1),(span07,2)]),
  ([4,12,2,0,6,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span54,1),(span49,4),(span43,1),(span16,4),(span26,1),(span08,2)]),
  ([4,12,7,0,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span53,1),(span18,4),(span27,1),(span16,4),(span24,1),(span04,2)]),
  ([4,4,7,1,5,4],[(span00,2),(span20,1),(span11,4),(span21,1),(span53,4),(span44,1),(span24,4),(span36,1),(span45,4),(span25,1),(span07,2)]),
  ([0,7,12,5,0,0],[(span20,1),(span11,4),(span21,1),(span23,4),(span35,1),(span26,4),(span24,1),(span34,4),(span27,1),(span19,3)]),
  ([12,8,3,1,1,0],[(span00,2),(span20,1),(span11,4),(span21,1),(span13,4),(span34,1),(span07,2),(span05,2),(span45,1),(span09,2),(span06,2),(span26,1),(span08,2)]),
  ([0,14,0,3,0,7],[(span10,1),(span51,4),(span15,1),(span14,4),(span54,1),(span18,4),(span58,1),(span12,4),(span52,1),(span37,3)]),
  ([4,6,1,0,5,9],[(span00,2),(span10,1),(span41,4),(span14,1),(span54,4),(span49,1),(span53,4),(span26,1),(span16,4),(span57,1),(span02,2)]),
  ([4,1,1,12,3,4],[(span00,2),(span10,1),(span31,4),(span24,1),(span33,4),(span43,1),(span57,4),(span48,1),(span35,4),(span45,1),(span09,2)]),
  ([4,3,2,8,4,4],[(span00,2),(span10,1),(span31,4),(span22,1),(span52,4),(span16,1),(span33,4),(span23,1),(span45,4),(span18,1),(span08,2)]),
  ([4,1,12,3,0,5],[(span00,2),(span10,1),(span21,4),(span53,1),(span26,4),(span36,1),(span59,4),(span34,1),(span25,4),(span32,1),(span02,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies24_valid : policies24.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies25 : List Policy := [
  ([4,2,4,10,4,1],[(span00,2),(span10,1),(span21,4),(span33,1),(span42,4),(span32,1),(span35,4),(span17,1),(span34,4),(span54,1),(span09,2)]),
  ([4,1,7,4,5,4],[(span00,2),(span10,1),(span21,4),(span23,1),(span35,4),(span48,1),(span42,4),(span24,1),(span54,4),(span27,1),(span07,2)]),
  ([4,3,18,0,0,0],[(span00,2),(span10,1),(span21,4),(span12,1),(span22,4),(span24,1),(span26,4),(span18,1),(span27,4),(span25,1),(span05,2)]),
  ([4,13,2,4,0,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span34,4),(span54,1),(span18,4),(span26,1),(span15,4),(span23,1),(span03,2)]),
  ([4,9,0,5,2,5],[(span00,2),(span10,1),(span11,4),(span42,1),(span33,4),(span53,1),(span17,4),(span34,1),(span54,4),(span45,1),(span05,2)]),
  ([8,13,0,1,2,1],[(span00,2),(span10,1),(span11,4),(span42,1),(span06,2),(span03,2),(span43,1),(span17,4),(span35,1),(span14,4),(span54,1),(span09,2)]),
  ([8,2,4,1,10,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span45,4),(span49,1),(span43,4),(span16,1),(span24,4),(span44,1),(span08,2)]),
  ([8,5,2,4,2,4],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span14,4),(span45,1),(span36,4),(span26,1),(span58,4),(span43,1),(span07,2)]),
  ([12,1,3,4,5,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span04,2),(span05,2),(span25,1),(span43,4),(span49,1),(span36,4),(span26,1),(span08,2)]),
  ([8,3,13,0,1,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span12,1),(span23,4),(span45,1),(span27,4),(span17,1),(span26,4),(span24,1),(span04,2)]),
  ([0,13,6,1,0,3],[(span10,2),(span11,3),(span12,2),(span23,3),(span14,2),(span54,3),(span18,2),(span26,3),(span16,2),(span37,1)]),
  ([2,2,7,6,2,3],[(span31,4),(span23,4),(span52,3),(span37,2),(span28,3),(span18,2),(span42,2),(span09,1),(span06,1)]),
  ([1,3,11,0,3,3],[(span26,4),(span20,4),(span43,3),(span23,2),(span14,3),(span54,2),(span51,1),(span29,1),(span01,1)]),
  ([5,1,3,3,1,9],[(span51,4),(span50,4),(span27,3),(span14,1),(span39,2),(span04,2),(span02,1),(span38,1),(span43,1),(span58,1),(span03,1),(span08,1)]),
  ([1,6,5,2,5,2],[(span26,4),(span49,4),(span10,4),(span11,1),(span52,2),(span32,2),(span44,1),(span25,1),(span14,1),(span04,1)]),
  ([1,2,3,3,10,2],[(span46,4),(span45,4),(span22,3),(span11,2),(span38,3),(span58,2),(span43,2),(span07,1)]),
  ([2,0,2,2,14,2],[(span44,4),(span45,4),(span43,4),(span57,1),(span38,1),(span33,1),(span42,2),(span20,2),(span51,1),(span01,1),(span00,1)]),
  ([1,2,6,5,6,1],[(span40,4),(span21,4),(span36,3),(span42,2),(span27,2),(span17,2),(span50,1),(span35,2),(span02,1)]),
  ([4,2,8,1,0,10],[(span00,2),(span50,1),(span25,4),(span16,1),(span56,4),(span38,1),(span58,4),(span12,1),(span22,4),(span54,1),(span09,2)]),
  ([4,0,2,10,0,9],[(span00,2),(span30,1),(span53,4),(span35,1),(span32,4),(span52,1),(span34,4),(span24,1),(span56,4),(span29,1),(span09,2)]),
  ([0,0,0,14,7,3],[(span30,1),(span43,4),(span57,1),(span32,4),(span35,1),(span38,4),(span51,1),(span36,4),(span59,1),(span40,3)]),
  ([0,0,7,16,0,1],[(span30,1),(span33,4),(span56,1),(span31,4),(span34,1),(span27,4),(span39,1),(span32,4),(span35,1),(span28,3)]),
  ([0,4,7,7,2,4],[(span30,1),(span13,4),(span34,1),(span25,4),(span41,1),(span51,4),(span36,1),(span39,4),(span48,1),(span28,3)]),
  ([12,0,0,2,10,1],[(span00,2),(span30,1),(span03,2),(span01,2),(span41,1),(span45,4),(span36,1),(span42,4),(span52,1),(span07,2),(span04,2),(span44,1),(span08,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies25_valid : policies25.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies26 : List Policy := [
  ([4,8,8,3,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span15,4),(span36,1),(span18,4),(span48,1),(span22,4),(span34,1),(span07,2)]),
  ([4,4,4,7,6,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span32,4),(span48,1),(span44,4),(span34,1),(span16,4),(span36,1),(span09,2)]),
  ([8,0,6,0,4,7],[(span00,2),(span20,1),(span52,4),(span25,1),(span05,2),(span01,2),(span51,1),(span24,4),(span54,1),(span49,4),(span53,1),(span08,2)]),
  ([4,0,4,1,0,16],[(span00,2),(span20,1),(span52,4),(span34,1),(span54,4),(span29,1),(span51,4),(span26,1),(span58,4),(span23,1),(span05,2)]),
  ([4,0,2,3,0,16],[(span00,2),(span20,1),(span52,4),(span34,1),(span54,4),(span29,1),(span51,4),(span33,1),(span53,4),(span35,1),(span05,2)]),
  ([0,0,5,5,7,7],[(span20,1),(span42,4),(span33,1),(span53,4),(span44,1),(span31,4),(span47,1),(span27,4),(span45,1),(span55,3)]),
  ([4,0,2,15,0,4],[(span00,2),(span20,1),(span32,4),(span35,1),(span38,4),(span21,1),(span33,4),(span36,1),(span59,4),(span34,1),(span07,2)]),
  ([4,0,7,1,5,8],[(span00,2),(span20,1),(span22,4),(span31,1),(span51,4),(span26,1),(span58,4),(span49,1),(span45,4),(span25,1),(span07,2)]),
  ([4,8,5,0,3,5],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span45,1),(span27,4),(span43,1),(span53,4),(span44,1),(span04,2)]),
  ([8,0,6,8,0,3],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span33,4),(span53,1),(span35,4),(span25,1),(span27,4),(span59,1),(span04,2)]),
  ([4,4,5,1,3,8],[(span00,2),(span20,1),(span11,4),(span41,1),(span25,4),(span43,1),(span53,4),(span44,1),(span54,4),(span36,1),(span06,2)]),
  ([4,12,1,5,3,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span14,4),(span44,1),(span17,4),(span43,1),(span33,4),(span36,1),(span09,2)]),
  ([8,8,7,0,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span53,1),(span08,2),(span04,2),(span24,1),(span16,4),(span27,1),(span09,2)]),
  ([0,4,11,1,1,7],[(span20,1),(span11,4),(span21,1),(span53,4),(span44,1),(span24,4),(span36,1),(span27,4),(span25,1),(span55,3)]),
  ([4,4,2,3,12,0],[(span00,2),(span20,1),(span11,4),(span21,1),(span43,4),(span34,1),(span44,4),(span35,1),(span45,4),(span36,1),(span06,2)]),
  ([4,12,3,1,5,0],[(span00,2),(span20,1),(span11,4),(span21,1),(span13,4),(span44,1),(span17,4),(span25,1),(span45,4),(span36,1),(span06,2)]),
  ([0,4,0,4,4,11],[(span10,2),(span51,3),(span33,2),(span53,3),(span17,2),(span57,3),(span32,2),(span45,3),(span59,2),(span40,1)]),
  ([4,1,0,6,2,12],[(span00,2),(span10,1),(span51,4),(span42,1),(span32,4),(span35,1),(span58,4),(span49,1),(span59,4),(span34,1),(span07,2)]),
  ([4,1,4,6,6,4],[(span00,2),(span10,1),(span21,4),(span33,1),(span42,4),(span48,1),(span35,4),(span45,1),(span59,4),(span34,1),(span07,2)]),
  ([4,1,11,4,5,0],[(span00,2),(span10,1),(span21,4),(span23,1),(span25,4),(span27,1),(span39,4),(span48,1),(span44,4),(span24,1),(span06,2)]),
  ([8,6,0,4,4,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span07,2),(span03,2),(span53,1),(span44,4),(span54,1),(span36,4),(span15,1),(span05,2)]),
  ([4,5,1,14,1,0],[(span00,2),(span10,1),(span11,4),(span32,1),(span35,4),(span44,1),(span34,4),(span27,1),(span36,4),(span33,1),(span03,2)]),
  ([12,5,4,3,0,1],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span23,4),(span53,1),(span08,2),(span04,2),(span34,1),(span16,4),(span36,1),(span09,2)]),
  ([4,5,9,1,5,1],[(span00,2),(span10,1),(span11,4),(span32,1),(span23,4),(span43,1),(span27,4),(span59,1),(span44,4),(span26,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies26_valid : policies26.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies27 : List Policy := [
  ([16,1,0,6,2,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span03,2),(span43,1),(span34,4),(span44,1),(span08,2),(span06,2),(span36,1),(span09,2)]),
  ([8,5,3,4,5,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span14,4),(span25,1),(span43,4),(span49,1),(span36,4),(span26,1),(span08,2)]),
  ([16,5,3,0,1,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span04,2),(span03,2),(span49,1),(span09,2),(span05,2),(span25,1),(span16,4),(span26,1),(span08,2)]),
  ([4,10,2,8,0,1],[(span00,2),(span10,1),(span11,4),(span12,1),(span13,4),(span54,1),(span36,4),(span26,1),(span35,4),(span25,1),(span07,2)]),
  ([6,2,1,2,0,11],[(span56,4),(span57,4),(span58,3),(span13,2),(span35,2),(span05,1),(span29,1),(span09,2),(span04,1),(span00,2)]),
  ([9,0,3,0,3,6],[(span51,4),(span43,3),(span25,2),(span08,2),(span24,1),(span55,2),(span04,2),(span02,2),(span00,1),(span09,1),(span09,1)]),
  ([1,3,1,3,3,10],[(span50,4),(span59,4),(span16,3),(span43,2),(span58,2),(span38,3),(span20,1),(span42,1),(span02,1)]),
  ([0,4,7,4,0,9],[(span50,1),(span25,4),(span34,1),(span54,4),(span39,1),(span12,4),(span33,1),(span56,4),(span38,1),(span28,3)]),
  ([4,0,0,1,18,2],[(span00,2),(span40,1),(span44,4),(span58,1),(span49,4),(span36,1),(span42,4),(span52,1),(span47,4),(span41,1),(span05,2)]),
  ([0,1,0,12,4,6],[(span40,2),(span34,3),(span47,2),(span51,3),(span33,2),(span53,3),(span35,2),(span32,3),(span39,2),(span19,1)]),
  ([4,16,0,0,2,3],[(span00,2),(span40,1),(span13,4),(span53,1),(span17,4),(span57,1),(span11,4),(span51,1),(span15,4),(span45,1),(span09,2)]),
  ([4,4,0,5,6,6],[(span00,2),(span30,1),(span53,4),(span44,1),(span14,4),(span45,1),(span39,4),(span52,1),(span47,4),(span51,1),(span06,2)]),
  ([4,0,4,3,2,12],[(span00,2),(span30,1),(span23,4),(span41,1),(span51,4),(span36,1),(span59,4),(span34,1),(span57,4),(span48,1),(span08,2)]),
  ([0,19,0,1,2,2],[(span30,1),(span13,4),(span44,1),(span17,4),(span57,1),(span11,4),(span51,1),(span15,4),(span45,1),(span19,3)]),
  ([4,8,0,3,10,0],[(span00,2),(span30,1),(span12,4),(span42,1),(span16,4),(span34,1),(span44,4),(span38,1),(span41,4),(span45,1),(span09,2)]),
  ([8,0,0,13,4,0],[(span00,2),(span30,1),(span03,2),(span01,2),(span47,1),(span34,4),(span44,1),(span35,4),(span45,1),(span39,4),(span42,1),(span06,2)]),
  ([12,8,0,2,0,3],[(span00,2),(span30,1),(span03,2),(span01,2),(span51,1),(span06,2),(span02,2),(span52,1),(span17,4),(span35,1),(span14,4),(span54,1),(span09,2)]),
  ([16,0,4,2,0,3],[(span00,2),(span30,1),(span21,4),(span51,1),(span06,2),(span02,2),(span52,1),(span07,2),(span04,2),(span54,1),(span09,2),(span05,2),(span35,1),(span08,2)]),
  ([12,0,8,3,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span05,2),(span02,2),(span48,1),(span08,2),(span04,2),(span34,1),(span27,4),(span36,1),(span06,2)]),
  ([4,5,2,1,0,13],[(span00,2),(span20,1),(span52,4),(span16,1),(span56,4),(span21,1),(span53,4),(span35,1),(span14,4),(span54,1),(span09,2)]),
  ([0,3,3,2,9,6],[(span20,2),(span52,3),(span47,2),(span51,3),(span33,2),(span49,3),(span45,2),(span14,3),(span44,2),(span28,1)]),
  ([4,0,1,9,11,0],[(span00,2),(span20,1),(span42,4),(span33,1),(span43,4),(span47,1),(span31,4),(span44,1),(span35,4),(span45,1),(span09,2)]),
  ([4,0,6,0,12,3],[(span00,2),(span20,1),(span42,4),(span56,1),(span21,4),(span53,1),(span44,4),(span54,1),(span45,4),(span25,1),(span07,2)]),
  ([4,0,5,12,3,1],[(span00,2),(span20,1),(span32,4),(span45,1),(span29,4),(span51,1),(span33,4),(span43,1),(span34,4),(span44,1),(span08,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies27_valid : policies27.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies28 : List Policy := [
  ([8,0,1,1,13,2],[(span00,2),(span20,1),(span02,2),(span05,2),(span35,1),(span44,4),(span54,1),(span49,4),(span43,1),(span47,4),(span51,1),(span06,2)]),
  ([8,0,1,5,3,8],[(span00,2),(span20,1),(span32,4),(span41,1),(span01,2),(span06,2),(span36,1),(span59,4),(span44,1),(span58,4),(span43,1),(span07,2)]),
  ([0,0,16,5,3,0],[(span20,1),(span22,4),(span34,1),(span27,4),(span29,1),(span21,4),(span23,1),(span35,4),(span26,1),(span46,3)]),
  ([4,0,13,1,5,2],[(span00,2),(span20,1),(span22,4),(span34,1),(span47,4),(span51,1),(span26,4),(span58,1),(span23,4),(span45,1),(span09,2)]),
  ([0,7,3,8,1,5],[(span20,1),(span12,4),(span23,1),(span35,4),(span26,1),(span56,4),(span47,1),(span34,4),(span54,1),(span19,3)]),
  ([0,11,2,9,2,0],[(span20,1),(span12,4),(span23,1),(span35,4),(span44,1),(span31,4),(span47,1),(span16,4),(span36,1),(span19,3)]),
  ([4,12,1,0,3,5],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span45,1),(span59,4),(span44,1),(span17,4),(span43,1),(span03,2)]),
  ([4,8,2,0,8,3],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span25,1),(span43,4),(span53,1),(span44,4),(span54,1),(span09,2)]),
  ([4,8,3,4,1,5],[(span00,2),(span20,1),(span11,4),(span51,1),(span15,4),(span23,1),(span53,4),(span44,1),(span34,4),(span27,1),(span09,2)]),
  ([12,0,10,0,0,3],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span06,2),(span04,2),(span54,1),(span27,4),(span25,1),(span23,4),(span53,1),(span08,2)]),
  ([4,4,2,12,0,3],[(span00,2),(span20,1),(span11,4),(span51,1),(span33,4),(span53,1),(span35,4),(span25,1),(span34,4),(span54,1),(span09,2)]),
  ([16,0,5,0,3,1],[(span00,2),(span20,1),(span02,2),(span01,2),(span51,1),(span06,2),(span03,2),(span43,1),(span25,4),(span45,1),(span09,2),(span04,2),(span44,1),(span08,2)]),
  ([12,4,1,0,3,5],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span07,2),(span05,2),(span45,1),(span59,4),(span44,1),(span08,2)]),
  ([8,8,1,5,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span34,4),(span54,1),(span18,4),(span35,1),(span05,2)]),
  ([8,4,1,8,3,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span34,4),(span44,1),(span35,4),(span45,1),(span09,2)]),
  ([4,4,6,1,10,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span45,4),(span49,1),(span43,4),(span34,1),(span24,4),(span26,1),(span08,2)]),
  ([8,4,5,6,1,1],[(span00,2),(span20,1),(span02,2),(span01,2),(span41,1),(span14,4),(span34,1),(span27,4),(span36,1),(span33,4),(span53,1),(span08,2)]),
  ([4,8,7,0,1,5],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span53,1),(span17,4),(span27,1),(span59,4),(span24,1),(span06,2)]),
  ([8,4,9,2,1,1],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span53,1),(span08,2),(span04,2),(span34,1),(span27,4),(span36,1),(span06,2)]),
  ([4,8,6,6,0,1],[(span00,2),(span20,1),(span11,4),(span31,1),(span13,4),(span53,1),(span35,4),(span25,1),(span27,4),(span36,1),(span06,2)]),
  ([0,1,0,0,4,19],[(span10,1),(span51,4),(span42,1),(span52,4),(span43,1),(span53,4),(span44,1),(span54,4),(span45,1),(span55,3)]),
  ([0,5,3,0,15,0],[(span10,2),(span41,3),(span45,2),(span49,3),(span43,2),(span16,3),(span24,2),(span44,3),(span48,2),(span20,1)]),
  ([4,2,0,4,10,5],[(span00,2),(span10,1),(span31,4),(span44,1),(span58,4),(span49,1),(span45,4),(span15,1),(span42,4),(span52,1),(span07,2)]),
  ([4,6,4,1,2,8],[(span00,2),(span10,1),(span11,4),(span48,1),(span58,4),(span43,1),(span25,4),(span14,1),(span54,4),(span36,1),(span06,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies28_valid : policies28.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies29 : List Policy := [
  ([4,6,4,4,4,3],[(span00,2),(span10,1),(span11,4),(span52,1),(span43,4),(span53,1),(span35,4),(span15,1),(span24,4),(span54,1),(span09,2)]),
  ([12,9,2,0,0,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span07,2),(span03,2),(span23,1),(span14,4),(span54,1),(span09,2),(span06,2),(span26,1),(span08,2)]),
  ([8,5,1,0,7,4],[(span00,2),(span10,1),(span11,4),(span42,1),(span06,2),(span04,2),(span44,1),(span58,4),(span49,1),(span45,4),(span25,1),(span07,2)]),
  ([8,1,1,8,7,0],[(span00,2),(span10,1),(span01,2),(span02,2),(span42,1),(span33,4),(span49,1),(span45,4),(span25,1),(span34,4),(span44,1),(span08,2)]),
  ([16,2,0,2,0,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span32,1),(span05,2),(span04,2),(span54,1),(span09,2),(span06,2),(span33,1),(span53,4),(span17,1),(span07,2)]),
  ([8,1,2,9,0,5],[(span00,2),(span10,1),(span01,2),(span02,2),(span22,1),(span54,4),(span36,1),(span33,4),(span53,1),(span35,4),(span25,1),(span07,2)]),
  ([4,14,1,0,5,1],[(span00,2),(span10,1),(span11,4),(span22,1),(span14,4),(span45,1),(span49,4),(span53,1),(span17,4),(span16,1),(span06,2)]),
  ([2,3,10,3,1,3],[(span23,4),(span20,4),(span31,3),(span56,2),(span16,3),(span27,2),(span58,1),(span44,1),(span09,1),(span08,1)]),
  ([3,3,3,7,4,2],[(span49,4),(span34,4),(span10,3),(span28,2),(span35,3),(span56,2),(span06,1),(span22,1),(span02,2)]),
  ([6,1,3,0,3,10],[(span55,4),(span57,4),(span21,3),(span49,2),(span40,1),(span04,2),(span17,1),(span09,1),(span08,2),(span51,2),(span06,1)]),
  ([2,5,1,5,2,7],[(span52,4),(span14,4),(span38,4),(span55,1),(span56,1),(span27,1),(span53,1),(span49,2),(span19,1),(span33,1),(span06,1),(span00,1)]),
  ([0,4,2,0,0,15],[(span54,4),(span55,4),(span52,4),(span10,1),(span16,1),(span18,1),(span13,1),(span58,2),(span21,1),(span26,1),(span51,1)]),
  ([1,1,1,1,2,14],[(span57,4),(span56,4),(span55,4),(span34,1),(span12,1),(span26,1),(span54,2),(span49,2),(span08,1)]),
  ([5,2,5,3,2,5],[(span56,4),(span27,4),(span30,3),(span12,2),(span48,2),(span22,1),(span04,2),(span55,1),(span08,1),(span05,2)]),
  ([4,9,0,2,0,10],[(span00,2),(span50,1),(span15,4),(span33,1),(span53,4),(span18,1),(span59,4),(span31,1),(span11,4),(span52,1),(span07,2)]),
  ([4,1,0,2,8,10],[(span00,2),(span50,1),(span41,4),(span31,1),(span54,4),(span18,1),(span58,4),(span33,1),(span42,4),(span52,1),(span07,2)]),
  ([4,4,0,8,2,7],[(span00,2),(span40,1),(span54,4),(span45,1),(span35,4),(span58,1),(span33,4),(span56,1),(span11,4),(span52,1),(span07,2)]),
  ([4,0,4,0,10,7],[(span00,2),(span40,1),(span54,4),(span45,1),(span23,4),(span53,1),(span48,4),(span52,1),(span47,4),(span51,1),(span06,2)]),
  ([4,0,4,4,6,7],[(span00,2),(span40,1),(span54,4),(span45,1),(span23,4),(span53,1),(span38,4),(span51,1),(span42,4),(span52,1),(span07,2)]),
  ([0,1,6,12,4,0],[(span40,2),(span34,3),(span47,2),(span21,3),(span33,2),(span26,3),(span35,2),(span32,3),(span39,2),(span19,1)]),
  ([0,12,0,3,4,5],[(span40,1),(span14,4),(span45,1),(span18,4),(span58,1),(span12,4),(span42,1),(span56,4),(span47,1),(span37,3)]),
  ([4,0,0,16,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span33,4),(span53,1),(span35,4),(span45,1),(span39,4),(span52,1),(span07,2)]),
  ([4,0,4,8,6,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span33,4),(span53,1),(span48,4),(span52,1),(span25,4),(span45,1),(span09,2)]),
  ([8,0,8,4,2,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span06,2),(span02,2),(span52,1),(span27,4),(span45,1),(span23,4),(span53,1),(span08,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies29_valid : policies29.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies30 : List Policy := [
  ([8,0,8,0,6,3],[(span00,2),(span40,1),(span04,2),(span01,2),(span51,1),(span42,4),(span52,1),(span27,4),(span45,1),(span23,4),(span53,1),(span08,2)]),
  ([16,4,0,0,2,3],[(span00,2),(span40,1),(span04,2),(span01,2),(span51,1),(span06,2),(span02,2),(span52,1),(span07,2),(span03,2),(span53,1),(span18,4),(span45,1),(span05,2)]),
  ([8,4,0,4,6,3],[(span00,2),(span40,1),(span31,4),(span51,1),(span06,2),(span02,2),(span52,1),(span43,4),(span53,1),(span18,4),(span45,1),(span05,2)]),
  ([4,4,4,2,4,7],[(span00,2),(span30,1),(span53,4),(span35,1),(span41,4),(span51,1),(span16,4),(span57,1),(span22,4),(span54,1),(span09,2)]),
  ([0,6,0,8,8,1],[(span30,2),(span13,3),(span44,2),(span38,3),(span47,2),(span16,3),(span42,2),(span39,3),(span45,2),(span55,1)]),
  ([4,0,16,2,0,3],[(span00,2),(span30,1),(span21,4),(span51,1),(span26,4),(span35,1),(span25,4),(span57,1),(span22,4),(span54,1),(span09,2)]),
  ([4,8,4,5,2,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span15,4),(span45,1),(span39,4),(span52,1),(span17,4),(span44,1),(span04,2)]),
  ([4,0,12,6,0,3],[(span00,2),(span30,1),(span21,4),(span51,1),(span24,4),(span54,1),(span39,4),(span52,1),(span25,4),(span35,1),(span08,2)]),
  ([4,4,8,1,6,2],[(span00,2),(span30,1),(span21,4),(span51,1),(span42,4),(span52,1),(span25,4),(span45,1),(span18,4),(span44,1),(span04,2)]),
  ([4,0,4,3,14,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span45,4),(span36,1),(span42,4),(span48,1),(span44,4),(span34,1),(span07,2)]),
  ([4,0,8,3,10,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span25,4),(span34,1),(span44,4),(span48,1),(span42,4),(span36,1),(span09,2)]),
  ([4,8,4,3,6,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span14,4),(span34,1),(span17,4),(span48,1),(span42,4),(span36,1),(span09,2)]),
  ([8,8,4,3,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span05,2),(span02,2),(span48,1),(span18,4),(span36,1),(span16,4),(span34,1),(span04,2)]),
  ([4,8,4,7,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span32,4),(span48,1),(span18,4),(span36,1),(span16,4),(span34,1),(span04,2)]),
  ([12,0,4,7,2,0],[(span00,2),(span30,1),(span21,4),(span41,1),(span32,4),(span48,1),(span08,2),(span04,2),(span34,1),(span07,2),(span06,2),(span36,1),(span09,2)]),
  ([0,1,9,0,11,3],[(span20,1),(span48,4),(span44,1),(span24,4),(span16,1),(span43,4),(span49,1),(span29,4),(span41,1),(span55,3)]),
  ([4,0,7,0,1,13],[(span00,2),(span20,1),(span52,4),(span27,1),(span59,4),(span24,1),(span56,4),(span41,1),(span23,4),(span53,1),(span08,2)]),
  ([8,4,6,0,0,7],[(span00,2),(span20,1),(span52,4),(span25,1),(span05,2),(span01,2),(span51,1),(span24,4),(span54,1),(span18,4),(span58,1),(span03,2)]),
  ([8,4,1,0,11,1],[(span00,2),(span20,1),(span02,2),(span04,2),(span44,1),(span17,4),(span43,1),(span49,4),(span45,1),(span41,4),(span51,1),(span06,2)]),
  ([4,4,10,0,4,3],[(span00,2),(span20,1),(span12,4),(span53,1),(span26,4),(span56,1),(span41,4),(span25,1),(span27,4),(span59,1),(span04,2)]),
  ([4,4,15,0,1,1],[(span00,2),(span20,1),(span12,4),(span23,1),(span25,4),(span47,1),(span29,4),(span59,1),(span24,4),(span26,1),(span08,2)]),
  ([4,8,9,1,1,2],[(span00,2),(span20,1),(span11,4),(span51,1),(span24,4),(span34,1),(span25,4),(span45,1),(span18,4),(span58,1),(span03,2)]),
  ([8,12,1,0,3,1],[(span00,2),(span20,1),(span11,4),(span51,1),(span06,2),(span03,2),(span43,1),(span17,4),(span44,1),(span14,4),(span45,1),(span09,2)]),
  ([8,4,2,0,6,5],[(span00,2),(span20,1),(span11,4),(span41,1),(span45,4),(span59,1),(span04,2),(span06,2),(span26,1),(span58,4),(span43,1),(span07,2)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies30_valid : policies30.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def policies31 : List Policy := [
  ([4,4,2,5,10,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span45,4),(span49,1),(span33,4),(span26,1),(span44,4),(span34,1),(span07,2)]),
  ([4,4,1,9,7,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span35,4),(span44,1),(span34,4),(span43,1),(span49,4),(span36,1),(span06,2)]),
  ([4,4,9,5,3,0],[(span00,2),(span20,1),(span11,4),(span41,1),(span23,4),(span43,1),(span34,4),(span44,1),(span26,4),(span36,1),(span09,2)]),
  ([0,2,1,1,1,19],[(span10,1),(span51,4),(span42,1),(span52,4),(span34,1),(span54,4),(span18,1),(span58,4),(span23,1),(span55,3)]),
  ([4,1,1,4,11,4],[(span00,2),(span10,1),(span41,4),(span45,1),(span36,4),(span24,1),(span44,4),(span48,1),(span52,4),(span43,1),(span03,2)]),
  ([4,1,4,6,4,6],[(span00,2),(span10,1),(span31,4),(span54,1),(span27,4),(span57,1),(span42,4),(span33,1),(span53,4),(span35,1),(span05,2)]),
  ([4,9,5,4,1,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span25,4),(span45,1),(span36,4),(span24,1),(span13,4),(span53,1),(span08,2)]),
  ([4,5,8,2,4,2],[(span00,2),(span10,1),(span11,4),(span52,1),(span25,4),(span35,1),(span26,4),(span33,1),(span49,4),(span59,1),(span04,2)]),
  ([2,1,0,0,1,17],[(span54,4),(span55,4),(span52,4),(span51,4),(span18,1),(span43,1),(span03,1),(span58,1),(span08,1)])]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem policies31_valid : policies31.all valid18=true := by decide +kernel

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

def families : List (List Policy) := [policies0,policies1,policies2,policies3,policies4,policies5,policies6,policies7,policies8,policies9,policies10,policies11,policies12,policies13,policies14,policies15,policies16,policies17,policies18,policies19,policies20,policies21,policies22,policies23,policies24,policies25,policies26,policies27,policies28,policies29,policies30,policies31]

theorem families_valid : families.all (fun ps=> ps.all valid18)=true := by
  simp only [families,List.all_cons,List.all_nil,policies0_valid,policies1_valid,policies2_valid,policies3_valid,policies4_valid,policies5_valid,policies6_valid,policies7_valid,policies8_valid,policies9_valid,policies10_valid,policies11_valid,policies12_valid,policies13_valid,policies14_valid,policies15_valid,policies16_valid,policies17_valid,policies18_valid,policies19_valid,policies20_valid,policies21_valid,policies22_valid,policies23_valid,policies24_valid,policies25_valid,policies26_valid,policies27_valid,policies28_valid,policies29_valid,policies30_valid,policies31_valid, Bool.and_self]


private theorem getD_ok {α : Type*} (p : α→Bool) (l : List α) (d : α) (j : ℕ)
    (ok : l.all p=true) (fallback : p d=true) : p (l.getD j d)=true := by
  induction l generalizing j with
  | nil => exact fallback
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => exact ha
    | succ j => exact ih j hl

def pick18 (idx : ℕ) : Policy :=
  (families.getD (idx/24) []).getD (idx%24) ([0,0,0,0,0,0],[])

theorem pick18_valid (idx : ℕ) : valid18 (pick18 idx)=true :=
  getD_ok valid18 _ _ _ (getD_ok _ families [] _ families_valid rfl) rfl

def plans18 : List Policy := List.ofFn (fun j:Fin 753=> pick18 j.val)

def test18 (a b : ℕ) : ℕ→List (List ℕ)→Bool
  | _,[] => true
  | blob,t::ts =>
    decide (List.Forall₂ (·≤·) (a::b::t) (pick18 (blob%1024)).1) &&
      (decide (blob%1024<753) && test18 a b (blob/1024) ts)

theorem test18_sound (a b blob : ℕ) (tails : List (List ℕ)) (ok : test18 a b blob tails=true) :
    ∀v∈tails,∃p∈plans18,List.Forall₂ (·≤·) (a::b::v) p.1 := by
  induction tails generalizing blob with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨room,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hk,rest⟩ := Bool.and_eq_true_iff.mp good
    intro v hv
    rcases List.mem_cons.mp hv with rfl|inside
    · exact ⟨_,List.mem_ofFn.mpr ⟨⟨_,of_decide_eq_true hk⟩,rfl⟩,of_decide_eq_true room⟩
    · exact ih _ rest v inside

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_0 : test18 0 0 0x969e97a5e95b88f23c8f23d6e451145b88f23d6ea888f7a56e81914819144ed6e3588f358d64ecd6358d635aa21f87e4507e1f93b4ec7e5b93b358d6358d66893b358d63594b2e4b92e4b91f87e2e4b91fa574ecb905c1705ceb1d47505c1752ceb3ac753581752d4b7c4b92e4b92e54a2e4b91f8f3758b9528f33cdd61906405c173cceb3ac64234172348d758eb6888d2348d2367d6cdb36ccb92e5b32e4b9528c90bc2f278f33249e0bc9e6ccf33cc9e278647fc173cd9f2789e2788d2348d2359f7589e279a22348d2367d67cee3b8ee6ccee3b8b92e4ee6cdd614852148522782f148520dc372789e27852148370dc9e2789e340527fc3767d232789e3408d2348d4150548d2327a263408d2355d41505568ee3b842108ee920423b90e08822089b36357508822148524989e27822148520dc372789e278d01486a0dc6a10c43278d00340d1a86a1a92310c9e1fc7f0348d1a86a22a4348d3d4f47f1fc8d5746a229057f88320c8320c834ac4220c834ae4820c8320d030882220c836357540c22148524998d2789e27903149260dd8d7589e278d03416c1a86a1a92310c9e4b8d00352e1a86a740741d0741d0741fc8d4b86a22905b7c741d0741d07f4b92e5748a41505619fe6188320c83b2c8320c834ac661988320d2b2d46620c838cd7540c2228483284a17597540cb5148a1284a109826099032d4a1284a12857c098260cc331c4711a86a5717c48c264b8334b8711c46a741d03a8741d0741d07f4b8711c48a415053a8ea1d0741d12e4b92e1c59e679057426d194655d8655d97620c8320d765d88320c834ad76198830a429214852d4b520c298cc85215032d4a1284a1285d62167501c07284a1284a15f02609a7501c44110442855c5f0af098af0cc44110441a8e03817c90caf2bcaf4b8441107138058160ea3a8741d0744b92e11071380e016058754ea754741d12e4b92e380e0381d0161d05448721c871948721c8721d760d4350d48320d760d43520c8339815054355d8810a481214155d8b52d4812048143485435032d43920481284ba4350d36807368a1204a141c9a26826268da1104411008021072689a2689a2bcda110441c40838294080200809a1284a128441c45415058161d5080201d0741284a0681a29c542cc582cd3675420268746c84a4b81a380e079cb32ce739b5519b48721c8721c8721d355d88721d354d5760d43515883398701c035158701c0e6918151c0561c070204813a4851c0701c07020481494e93a50d1c0701c0a1204a1494ba1344d1344d1c0da284a1495072689a1344d134701104428408495253a49a2684d13675368441c4e038125494d7080202684d1284a4b8e03805474058740d735c20268746c84a4b81a380e0600b32ce73ad4d735cd735d4d5352e79dd3381e779cb36f9be4c5314c4ed3b59a21c8721d9a3b48721cae2b8d2348872b8ae2b8d234835158832b8e6348701c00a028705314c0d8360d8700287016c5b16ce90d8361c0701c19616c5b16ce93a436434701c0160581616d253a4e91344d13470368160585b370dc3a49a2684d0300c3684405a23370dc371183a49a2684d030691a4691a4e0370dc9d0d735c20268d7a704a1a4691a4310c431409f92388e35c3f0fcdb36c691a469380310c4b37e54e2388e35cd70fd4d36cdb1a4694bde70c6457e5be539d4290a44c4a4290ed3b4a437ced21c87104411e4791e4ae104ae348791e5012b8ae404d234879159012b9019acd2348701c00a1c1015314c478360d8701c0704045b16c5b3a4e90d91e1c0705d0c816c5b2b4e93a51e435741c1740581616cad494e93a5fb1344d5d0da53c1653cdc370dc1685a1689a1340c260982614f6c4dc1304c4605a1689a2ecbb1a4691a469381b13704c9d11835c5a35cbb2ed741a4691a4e00c431408a22888e238d735c3f2ecdb36c691a5e7334315dd77288a27488e748d735d4d534db36c694bde7336455dd77289be8b9d475131290a475131291d43b4ed750df66a6c3b48775041669ee1e479750ae2ba91348d21e576404ae405ba348d29b17651901405466e96b34a6c1c0701c1015194c9adc047836478701c1465185b16cad3a4e94791e5d0705d1463205b2b5253a4e92749d274f53d57405a23a0525496253a5502744d5d0f55d14f1f07c370dc906251685a2689d5d1742609853c7c6c4dc1324146118169832ecbb5d0691a46938158561588ee414611835cd735cbb475741a469561580c5587e4a2289d2239d235cd74751d36cdb1a558560cd561775dca29069074984610d77a11d534db8c92f56158562b45dd776f9be (parts 4 18)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_1 : test18 0 1 0x9688f23c8f4508f23c8f23d6e451145b88f23cd63588f358d61f87e1f9140f87e3588f1f8d6688d6358d6358b91f87e2e47e1f8b905c1705c751d41705c173ac751d41705e572e4b92e4b91f87e2e4b91f8f31906405c1705ceb1906405c17234eb3ac64234172348d6ccb92e4b92e4c90bc2f1f8c90bc2f278f33249e0bc6405c173cc9e27864234172348d2789e2788d2348d2359f5695a568b91cdb314852148520bc2f148370dc9e0bc52148370dc9e27864148170dc372789e04c8d1488d0dd0548c9e279a22348d235054155a1084210842438220882243822088221485227822088010dc372789e08852148370dc4310c9e0340d034371a84310c7f1fc0d0346a1a86a48c432787f1fc0d2346a1a88a20c8320c42108834ac4220c83088220888320d0308822148524989e21822148520dc372789e279031486a0dc6a10c43279030340d1a86a1a87410c741d0740348d1a86a228741d0741d0741fc8d5746a229056188320c8320c8319842198834ac661988320d030882220c832866940c2214852284a10982609903148a10dca109826098330cca11a86a1a923098260cc33034a11a86a570741d0261d0331fc8d28414229053a8741d0741d07f7159e2848a4150519465194831948331c8320c834ac66198290a4852146620c290a48521422284830a4a12148501c0701ca1284a1098260980701c44110442857c098260cc07110441106a3817c48c2662433110441106a160583a8741d0741d07f110442848a160583a8ea1d0741d0b671444380e038058160871946521c6521c350d43520c350d43520c83054150d4020a429054150d5b420c29398850550340c390e4a1284ba2144901c070e4a1284a1268260989a01c0011008020082689a0989a0cc44110440200838020080200144a12844110540205416020080201d04a1281a0681a15054160584d820080741d04a1281a068a7150b3160b35448721c871948721c8721d350d4350d45620c700d435158701c01505435158700a4e6214151c0561c070495253a4851c0701c039284a12844d1344d134071c0a12843441c9a134261344d1104411008021072689a1344d13470110442840838125080200804d1284a128443805415058160d7080201d04d1284a0681a29c542cc582ccd735c20268745344a5341a380e0600b32cdbe4c5314c48721c8721c1e21d353488721d354d4d20d43515883398701c00a0280a1c0e60d8150d80a0285b16c5b0d8360d8700287016c5b16ce90d8361c070058160581616cba134361344d1c0160581616d07268111340c0300c1101605808495253a49a2684d0300c1a4440586938125494d7080202684d0304a1a4690c4310c4314088e238200fc3f6c84a1a41a1a4310c41d2cd4e2388e35c3f0fd4d534691a469380310c4b36f94e290a429131290a421c87104411e4791e441104791e47940441404d21e43515883404e6348701c00a0287011d4c0d8360d8700287016c5b16ce90d8361c0701c0c816c5b16ce91ec36478701c0160581616cad3a4e91344d1347053c160585b2b5251685a1684d0300c260440594f6c44c1305a1685a2684d030691a44f1a4e06c44c130d716820268bb2ec4a1a4691a4310c431130a22388e1683f0fcbb1f4691a469334310c4b3288a22388e35cd70fcbb5354d1a4694bccd0c561b10a228a2e290a44c4a4291854c4a437d8521c87104411e4791e6041059a348791e50140501404d23487915901405016e8d2348701c00a1c1015314c478360d8701c0704045b16c5b3a4e90d91e1c070a44c816c5b2b4e92749d2749d1c0f50581616cad494e93a49d1344d3d4f553c161f07c495251685a1689a1340c260982607c1f1b11304c4605a1689a274bb1a4691a4691f1585604c8ed1835c5a35cbb2ed1d1a4691a4e00c431408a22888e238d735c3f2ed1d8c8691a4ff33431562c4288a27488e610d735d1d4754d8c8694bd5833558ad1db289be (parts 4 17)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_2 : test18 0 2 0x16e451145b914358d6358d6359140f83e3583e358d6358d6358b92e4b92e43e5b8751d475358751d475358d62e4b92e4b92e4f319064190f3190641908d235a2190642348d234b92e4b90bc2f3242f0bcf33242f0bc643ccc98dc2f1908d2348d8dda21908d2348d2355a1cc73148521482f0bc521482f0bc521485248c2f14852118f348c1304c521488d2352348c13234522348d41442108421084243852108521482f0bc01004522dc2f148011486a10c430340d0340d1a84310c130340d0346a1a84310d3d4f40d0346a1a86a56842108421090e2e44240d0340c5214852148860bc52004523ccb721903148521a86a10c4340c0d0340d1a86a10c431d0740340d1a86a1a87410c741d0740348d1a86a4155a5695a108421986610866231031986640c8c40d031485214a335f08640c52148f35717c0cc330cc331a86a1a84310c330cc0d0346a1a86a1d0431d0330cc0d23414051051d0741d0740cd6c235e505105414651946531c658cc66108290a485198660a42921485199030a4292140701c0701c29644852140701c07110441117c2143301c07110441106a48c436243301c0d110441a95c1d0671d0740cc4411044051054157c1d0741d0742d844111e579505414651946521c6521c8721c878cc15054020082905415198020a429054152c0390e4296c0850540701c070e4b241c9a2144901c0000008020082689a2683301c0011008020082689a014050cc4411044020081509a1d074014740681a0681a0205441536268741d0742d81a0681a15054415da21c651948719487158561585615856158565301505456008290a4150545615a6e0a54c2141540c560e4395314c1344d1240701c392c8340d04d1344d1340700044020080209a1344d134331104411008021071c872134051358e1104415008152111c8721c84d136050681a06854150e4391361c8721d04d5354d0681a29c54600e47693121c870781e21c870788766856158561599a3480a0280a0294c054150280a0282916c850558a0280a16c5b16cd2215c740c0a0e45b16c5b1344d1344d01e2f6585b0d05b044110300c0300c110440200841c9a0444d0300c030441106902211564721c8721340c030691100615054409024603f0fc3f0fc0c1a41a068691501d07502461180fc3f0fd4d1a4690686979580075025393137cdf21c411048707841104d221c8710441348561585610501348d20280a0284711cd2054960280a16c4716cd22151e2580a2585b16c5b1ec7b4791e038963205b16c5b2e84d1344d134968bcc816c5b41c9a0444d0300c03044110c80204c131182689a1340c030691104f1a68e1304c460721c89a0b00c1a46913c69151021304c460940fc3f0fc7d1a46906869334cd0744c53918460940fc3f2ec7d1a4691a4cd334cd40aeb539314c5314c4df37c8721c411058521c8710441348d221d0110501348d21585634d01404d227c9f0280a40447530d23489f2580a2585b16c5b478d24791e258963205b16c5b7007b478f53d4963d4c816c5b6fd505404d1344d3d4f51f07c16c7c6fd502689a1340c030f51107c1f07c1304c461182689a1340c1a46913c691f1e41304c461181c89a2ecbb1a4691a4691f2804084c8ed18460940fc3f2ec7d1a4691a4cd334cd40a3b53918461846103f2ed4d534691a4ff334cd585db76d4e (parts 4 16)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_3 : test18 0 3 0x451144516e0f83e0f9140f96e4503e0f9140f96e689a2689273ccf33cc640f86419064190f319064190f33ce513ccca450f33cc64190643cc64190643ccf368864190a0280a01cc521485214852148521485219052148461181304c13148463cd2304c131485228228438731cc521485214801004012dc5200401148b719052004461a8b704c13148521a86a48d2304d521486a1a86a5695a43a6e1cd0e148521485221852004011488621852004521a8b721864148521a86a3c4f104d6c1486a1a86a3c4f13c56c5b16c1a86a1a95a19866198661986619866231bd14852148522181014801148f30cc330cc330cc6a1a9230cc330cc331a86a1a8f13c4330cc335b0140501448cf13c4330ccbe2f814051e5568c75686619866198661988c2146619a6e23085214521485264485110441104411044214330cc330cc441104448c850cc330cc44110441a86719cf10cc331104405014a3d7c19cf12d833110441101445d177bd5a240c756890198020080221466008022308521439008390e449124490e4390e4b2214491100000000110443f4850cc3300000110441a923014050143300044110541517c19c05014331104411014150544d908420052d8b61104415054151da7bcf43d056158561585615856158560080253085158560094c53085214560e4390e54c134491244d0e4390d0341344d1244400000110340d04d1344d0cc330004411034a3c7213405014331104411054150541c872134051349b1104415054150e41c8721c84d134b626c4426c54150e4391310781e0781e6685607856158561585615878690241580216c5b214851585616c5b16c852158a158390e45b16c4d134491344d0e45b0d034044111344d11000110440d05b044111344d0cc441104416c5b564720444d0144d638440180615054408721c8721344d8149b110061501d0741d4d8721c9081350973c9b26ca71501d0750237cdf37c1e078df4e41e37cdf15856158566690b158561584711d1e478561585b11c4721485478563205b11c5b1ec7b4780e0383916c5b16c4d1344d1340e8bcc816c3416c110444d1344d110441105b16c992ec111344d134bb1104413c5b265591c8721c82c0b0bba70440185415102408941c8722ec2c1f47d26c4f29c540741d40936250722ecbb1f47d73c9b951e55841d40ac34c4df37d3137cdf6141e37cdf615394e4df6690b15856158d36689f27c561587811c474789f27c569585b11c5b4788527d1e708c816c5b16c7b1ecf53d40e3d4c816c5b16dc01344d1344d3d4f53205b16dbf5f0111344d1346d110443205b265bf6a8bb2ec4d134bb3d44413d6a791e4565aa1c8722ec2c2ecf558c4f4d05440902409aa250722ecbb1f47d58c9b3fcffa001d40a3b749d2252422ecbb1f56358cff3fe805850276ddb (parts 4 15)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_4 : test18 0 4 0x4503e0f83e0f83e0f9140f9274503e0f8640f864190641912732914328640f864190641927d19064190a0280731cc734507329464190461181304c131184604c1304ca0118a01cc731cc01004012dc010040119064004011181304c1300446354b704c13548a0280d5438731cd2c1cd0e218010040121886004015b086190640044638cb704c135b0d5354d53c4f104d525b0a0354e3198661986619866198661988c04010004012303304033004335b0330cc330cc335b0e33c43304c330cc14050143c4f10cc330ccbe05014050c71986619866198661986623085198666448c21410198011785e0cc330cc330cc5e644850cc330cc335b19138c6719c330cc335b0140501419c672d8330ccb62f81405117240c72400200802198020080221439008020e44912439008390e4491240000000000b2214330cc00000002c8c50140501405000001505415067014050143300054050141510819c05014332d8be15014150543d0561585615856158020080215856008022308515839008390e449124490e4390d0342144912400000000d0343f4850cc33000002c8340d072014050143300054150341507219c050143326c9b15014150541c8721c8052d89b26c9b15054150e40781e0781e078561581e1585609024008021e08509056008784dc85214560e4390e53721449124560e4390d034044111245c000001a0340d0110445c0cc33001541a0345641104405014335b00601806150541c8111c8051709b26c060181d0741d1c8721c908424b626c9b018540741d074df0781e0781e37c5607856158561585611c4742c241580211c4721485158561e04711c7b1ec0e0380e0e4473207b1ec490380e0e4b20d034044111705c03800320680d0990441128c5c0cc4f13c4f13c99264720442c0142c2ec4f0180615054408721c8720b02c1f47d13c061501d0741d250721c8bb0b07d1f49b13de51501d0750237cdf37c1e078df86c1e37cdf158561585634c9f158561584711c9f27c561587811c472148527c56320c811cc81ec7b27c0e03839320c83207b1ecf53d40e3d4c8320346fc11044a31705c1b4f5320c8264992ec112ecbb1706d13c4f13d6a265591c8721c82c0b0bb3d44f0185415102408941c8722ec2c1f47d26c4f3fc540741d409aa250722ecbb1f47d73c9b3fcff5841d40ac3 (parts 4 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_5 : test18 0 5 0x8da088d9271906419064190643286419064190641906419127328a52946411846190641184619064190461190e4b0ca4b0a52946419046118641902a1184671064190d5118d54392c438862190e218862950e1906419046118861906435446354f121864548d5354d5198661986619866040101990e040100cc330cc33040330cc336e4330cc330cc33354d53c4330cc330ccbe2f9b919866198660e866198661990e040101985e17833040330cc33178330cc330cc33179b919c330cc330ccd5355b919c670cc330ccbe2f91745c901986619866198390e4390e4b00e4390e439218100e4030e4390cc330cc330cc39314fd0cc330cc330e4541506719c1b0cc330e4301505419c673c4330ccbe1505415054240f42406619866198661990e2c0390e4390e5a4138390e4390e5a42184e0e4390e62f3f4330cc330cc398bcc51c8720cc330cc39150541506719c720cc3326c54150541507219c727e03326c9b15054150543d0f4240781e078090241987809024198781e1a4090390e4390e4cc92c4e0e4390e5371705c1705c0e4391a06828c5c0cc330cc391a068314721205c0cc3301806018061507219c721703326c0601806150541c8721c9091709b26c0601854150e437cdf37d0b37c9042c781e07809024198781e10b090661e078321280380e0380e0e4c84a1280380e0383907cc828c5c1700e038391a0682652828c5c0cc0e550c81a099264720b02c0b02c6380601806150541c8720b02c0b09b2100601854150e41c8721c82c0b10926c9b01854150e4390df37cdf86cdf37d0b34cd334d0b86c781e07842c24198781e137692d4708c81e0c8320f53d40e0380e0e4c8321283d4f50380e0e4c8320c84a0a31705c0386d32068264998d52828c5c0cc6d3d4c832099264721c82c0b02c1b4f501806150546fc721c8720b02c3d49b26c0615054390e4ad4721c9ed0b1093d49b26d34151a03929b (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_6 : test18 0 6 0x1279457949cca3c8ca3c97949ca5294a53c8a5294f28a4a549cca294a54b0a5294f20a82a354f25482a354d54388621886218a5218862950e218860a8d535486218f1354d53550e4b10e0401043810040a53781004061184612181018461184d53c4863c461184d53550e0e83a4b03a438100405e17810041971785e21810184611785e3c44b12c4b12c5e354f13c44b12c4b354d56e5648e90e0e4390e4390e4390e4100400300c39218100e4030e4392f48647c390e439314f106c1b12c390c030314f13c41b12c4b0e4308c0c53d0f43d1a43d10e0e4390e439138390e4390e4860403900c390e4fd2184e0e4390e4c53f4bd6391f0e4396a4c53c4f106c4b12c390c09b26db73c4f126c4b26c9b26c9b390f41e078090241e024090781e024090390e439330240e4390e4391705c138390e4391a05c1705c170390e4681a0481205c1700b0e4681a0c56dc481705c12c9b26c6826ce451d473c45c1709b26c9b26ce4390f43d0f41e0781e024090551e024090781e0784a0240e4390e43933128138390e41f07c5c1705c170390e41f1a0fd1705c1705c0e4681a0c54a0481705c1718e5a86815c576dca92a45c170842109b26c57391b751ca92a45c26c8426c9b5a8e4391713d0f486cf45c61b1e0781e024090781e0786902462c781e2a44a12825c390e4396fd284a24b25c390e41f6fd281705c1705c0e4681a16a4a1281705c1706d5a8685a96a3d8f64405c1706d4d1344d0576fcf63d8a92a45c1b48426c9b4d0e4390f63d9ed2a5094249b26c9b4d1a0390e4 (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_7 : test18 0 7 0x5e6515e579294a529629294a5294a52942a0a82a7102a0a8d52188621886218a52182a0a8d5218860a8d53565121886218862946118461184861842a184612188618461184d50e83a0e8860e9a321886294de2186118461184862186118461355c421a4b18461354d57603a0e8fb0ea4b2180300c032188600c03378862186100c612701b06c1b184300c0306dc1b06d1f184300c1b93d0f43d1a40e9e31384e13aa41384e00c035e0861384e00d785e0bd2184e184615e1b96dc1b06cdd184300c0e46de3c06d8e374dd0c0e4390781e0781e0781e1a41e0781e04e1384e1e0781704e13803170681705c1385c170681a0481205c02c0b1a0681a0481201b1700b374301a0e451c481705c170dd8c068390e43d0781e0781545534478154784a0d11e0781e0cc1384e1e01f07c5c0b84e1705c07c1f1705c1705c1706807c68120481705c02d161a05715ca91205c1705c210841a05715d472a4a91705c210845a96a15ce43d0f43d0781e0786907815478690d11e0781e12825c971e07882ccc4a04e25c7807c1f1705c1705c1706807c684a05c1705c171161a0685a9281205c1705c6396a1a05715db72a4a91705c210845a8cb15ce46dd472a4a91718e211d15a96a390e4 (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_8 : test18 0 8 0x5e4a5294a52942a0a82a0a82a294a52942a0a82a8a42a0a9b968ca529461184611842a0a8612a0610a8611843a0e83a8a43a2946118461184a81842a184614fd3f18461185b90e83a0e80300c038a40300c032a06100c031841b06c1b00c300c01b06c1b184300c0303d03a0e84e0e84e1380300c031384e00c03378bd1384e00c612701b06c1b184300c0306dc1b06cdd184300c17d3d0f43d11c0e8f71384e138f71384e00c031a0cc1384e00c681a0481200b02c0b1a0681201b06c0b02c300c0681204806d8e02cdd0c0685f4f41545534455154d1344553dc4e1384e07c1f0b82e1380307c1f3302e139161a01f07c481218e02c0b1a01f15c481201b2100b2103015c572a4482a4a9210842106815c573d0f43d11c15455344d1155ea25c9725c973dccc1384e25c1f07ccc0b84e25c6807c1f82609824974586807c68120484418e02d161a05715ca9120a92a484210841a05715d472a4a92a58e21084744cb15e19 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_9 : test18 0 9 0x294a5294a5294a5294f9294a5294611846118461184611846168ca5294611846118461184612a06118461184fb3eda33eca52946118461184a81841c184612f4bd184611849c7604e1384e1384e1384e139781384e13861184bd1384e18461270bd2f44e184613757d762a53dc4e1384e1384e138681384e138681a0bd02c0b02c0b1a0bd2f40b02c0b1a068824bd8240b02c681a06815455154d1154551384e138f70b82e138681a02e0b84e1a03d1a0bd0b80b02c0b1a0682a4a92a40b02c681a0682a4a92a4a902cdd1a0685f6a51545534455154d1344553dc4e1384e970f70b82e138681a0688242e13acc1a0681a1102f51002c0b1a0681a0a92a4a92a40b374681a0cb2a4a92a4a957cdd8c06832e19 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_10 : test18 0 10 0x1383e4f93e5383e4f93e4f998a01805383e4f99893f3e506418fb3edd82f4bd270bd0701c270bd2f41c4189c1384e1384e1384e1384e1389c1384e070dd270bd1384e374dd271d81384e1384e1384e1384e22c4e1384e22c8b2f44e1388b22c9c2f4bd138dd22cdd8c0d1344d11384e1382e0b84e5e02e0b84e0f43d0b82e1388b0f49c2a42e138a922cdd4a4a92a4a92a4dd375298c1d8344d1344d182c4e1384e82c2e0b84e5e1780b82e1388b0f5782f42e138ec22d7894ca92a4a92a4dd32ccb32ca92a4a92a4dd374cb32ccb (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_11 : test18 0 11 0x3e4f93e4f9804f93e4f93e506760bd2f41c0701c2f41c071061ac6b1acbd1ad782f41c070dd2f4bd070dd375d81ac6b22c6b22cbd22c8b22c621881c22c8b2f4623748b22cdd344d1344d11ad783448b0f43d2f4bd22c3d0f4bd188dd22c3d374bd2f4dd3748b37529344d1344d134530344d14c1785fcd122c3d0f4bd2f4ec22c3d5e0bd2f4dd3748b375295ecbd57cdd374dd4a653 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_12 : test18 0 12 0x3e4f93e4f94b41c0701c0701c1ac6b1ac1c0701c9fc1c072621ac6b1ac8b1ac8b1881c0708b188620708b22cd11ac6b22c3d0f4d122c3d0f4621881c0f43d5ec626088b0f529344d1344d11ad303448b0f43d3b0d122c3d0f57b188ec22c3d4a57b938ec3b08b4a529 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_13 : test18 0 13 0x3e4f93e4f94b4f93e4f93e66222c8b22c621888b1886222c8b4008b22c8b22c8b1886222c8b1886222c8b22dc34010022c8b22d7f22c8b22c621888b22c8baf8626088b22e53 (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_14 : test18 0 14 0x12d4b5f54b5004010040100695004010040095255824009560900401004010094d7f400956957f60982609a5 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_15 : test18 0 15 0x7d500401004009525500254954010040100254956090025582 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_16 : test18 0 16 0x7d49525495870952558225495 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_17 : test18 0 17 0x60a9560982 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness0_18 : test18 0 18 0x295 (parts 4 0)=true := by decide +kernel

theorem first0 (tail : List ℕ) (mem : tail∈parts 5 18) :
    ∃p∈plans18,List.Forall₂ (·≤·) (0::tail) p.1 := by
  change tail∈(List.range 19).flatMap (fun b=>(parts 4 (18-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness0_0 r hr
  · exact test18_sound _ _ _ _ witness0_1 r hr
  · exact test18_sound _ _ _ _ witness0_2 r hr
  · exact test18_sound _ _ _ _ witness0_3 r hr
  · exact test18_sound _ _ _ _ witness0_4 r hr
  · exact test18_sound _ _ _ _ witness0_5 r hr
  · exact test18_sound _ _ _ _ witness0_6 r hr
  · exact test18_sound _ _ _ _ witness0_7 r hr
  · exact test18_sound _ _ _ _ witness0_8 r hr
  · exact test18_sound _ _ _ _ witness0_9 r hr
  · exact test18_sound _ _ _ _ witness0_10 r hr
  · exact test18_sound _ _ _ _ witness0_11 r hr
  · exact test18_sound _ _ _ _ witness0_12 r hr
  · exact test18_sound _ _ _ _ witness0_13 r hr
  · exact test18_sound _ _ _ _ witness0_14 r hr
  · exact test18_sound _ _ _ _ witness0_15 r hr
  · exact test18_sound _ _ _ _ witness0_16 r hr
  · exact test18_sound _ _ _ _ witness0_17 r hr
  · exact test18_sound _ _ _ _ witness0_18 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_0 : test18 1 0 0x7a48f23c8fb548f23c8f23de98193b4ec8f23da14ec8f7a5a11f87e1f93b0f87e4ec8f1f94b4ed3ba8d4b52d4a1f87e5287e1f93b05c1705c751d41705c173ac751d41705d4b7c54a5294a1f87ea0d4a1fa574ed3b05c1705ceb1d47505c1752ceb3ac759901752d4b7c5f1b5d4a528c90bc2f1f8c90bc2f52abf326830bdff05c1767ceb3ac756201752d4b8dceba8dff7fca052d9f3b8ee3ba481ccee9214a3b8c90bc2f528370dcd00bcd0340370ddb5340d0340170dc376d4eb04cd0341ff0dd9f6d626898d03415d5755d574ee10842108423b822088226342208822498c95d422088010dc372dcd0088d0340370dc4310cd00340d0343738c4310c7f1fc0d0348a2288a6d4434f47f1fc0d5748a2288a7f8ee3b842108ee4ac423b9f008822089f06352b0882249926499755d422965260dc37b6975340d0341260dd8d10c43788d00340d6a1a867db510e261fc7f036772288a22a4364d3d4f47f1fe775748a22a6a619fe619fe3b8ee4ac423b9f02d4b52d4b52312b088222d4b5635755d4222d4b54998d09826098b52d5260dd5c09826098d01c4711c4711c5b509826624d0034711c471570ea3a8266247f1fc711c41422a6a3a8eaa793d8987f714711c48a67ae019465195fe1958631e473ba474adb46d0290a52b2d4b52d4290a5755d4222d4b50a58d9317501c0701d264558d098260980701d0441104410af098262bc071c4711c471572432bc262bcaf928711c471160583a8ea2bcaf2bc7f714711c48a160583a8ea754af2bcb6716771c59e67858161511946554465618350d435398350d43591ce6054150d4020a429054150d4b5204292050d0550d2d4b520481204ba4344901c0736881205072e826098da01c0036808020082e8af098af2bcda1c4710200841c20080200144a1284a1c4710205816020080202bc4a1281a0681a29cb3160584d820081082bc4a1281a068a7678b3160b3545517bd5119535a7e9f4d5350d4350d53539a460d43591d3539815054356d0810a48191815b38b52d481204814350d4350d2d540204816c0ba4350d36807368da2043441cba7ec26434da368da4100802107b65fb2bcaf2bcda368711c4088461108020080af1284a129411c5d3a5058161d5080206c8af1284a0681a29d802cc582cd3675420a79b26c84ab241a74d9e600b32ce739d8ed3b4ed3b6763b41e2b8ae3b4ed2b8ae2b9ee0d4352b8ae2b9ac6b00a0280a2b8e60d8150d80a02881204810d8360d98a02996204816c2460d836435ac058160581688cba7ec36434da3681605816370dc60c1160c0c0300c3681605808370dc60d8360caf0300c36aca05a23370dc372680802060caf0304a74dd30c4310c4317e48e238200fc3f36c4a36c1a74c310c41d2cd4e2388e7543f0fcdb36cdb36d2f4bc310c4b37e54e290a4290ed290a43b4ed104411e4791e441104791e4792b8412b96b1e435954ae2b8e65ad6b1e40a028ae11e6b0d8360d89602896204812b56b0d8366b09625996204ad2b69d1ec36435ac25816058162b4ad895fb7ed0d4c8da36816058dc2b4dc1685a169830300c260980594f3704c1305a1685a60caf030982604f53db13704c132251682060de87a04a2609853c310c431130a22388e1683f0fcdb1f4db261d3334310c4b3288a22388e9a1e80fde836cdb36d2f4bccd0c5615dca228a2e290a4b34a4290ed3b4a49d8ed3b604104411e4791e4ae104ae7b8791e6552b8ae6e96b5ac79519462b9465196b5ac9f6b00a51946519ba5ac360d9ac25896518812b4ad7016b0da176b0965194643cad2b69d2749d2749d8d2340581688cada05505409d2749d8d0da53c161f07c370dc1685a1689d2740c260982607c1f0dc1304c6a85a16983276b68d0982614f1f1b13704c9d2259a05a4751d4751d58c9874ec70c4317e4a22888e23a687a03f474db36cdb8c8ff334315dd77288a2a408e611847a11d474db36d2f4be45336455dd7728af0 (parts 4 17)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_1 : test18 1 1 0x8f23c8f23e0623c8f23c8f6847e0f83e23c3e1fa3623c7e6847e1f87e05c1705c7505c1705c751d41705c177c47e1f9691f87ea0c1705c171d47505c1705ceb1d47505c1795d6f7c4c90bc2f1f82f0bc7e3242f0bc1705c173ac2f1d41705d9f3aceb1d58805ca067df11cc73ba8733242f0bc370dc2f0bddf0dc376d42f77c1705c373ac1304d8805c370ddb53ac13b8d5d2803757442108420882208822088223242208801004372dc22088010dc3710c430340d0340d0dc4310c130340d034372284310c7f1fc0d0348a2288a8084210842109f008822089f008822089263252b08822004370dcb796422965260dc3710c437880d0340d0dce310c431fc7f0340d2288a2299310d3d1fc7f0355d2288a2298680986108426192b109f023022088227c08c4ac2208926499260982608a59498370dc2609826394e54983757026098266240d035a86a15c3a8260987f1fc0d714140508a3a8ea0993d1fc7f2f95d0508a678651946531c65618c7108290a52b6d1b40a4294ac22089b40a4299a40701c0701c29644260980701c0741037410260982601c0741104411046d4260998901c0d41104160583a867099891fc7f7150405058160ea3a9f44f4b61fdc5679042285816065194650d4350d4350d435398150540200829054150d4020a42905415089b414c29398ba0540701c072c8b241c260982601c0000008020082e8260996801c00410080200808020014051284a129040200816020080200144a0681a0681a0205816020080204204a1281a0681a29cb3160585446519551195350d4350d4e60d4350d5353981505435008290a415054356d1b40a4e671c1571e8250140bb5b02e9c71240701d402c8340d0ba09826a08070010402008020ba99c267316884a12410080210708020080051284a12941410081605808020081b21284a0681a068a72cc581613608020421b21284a0681a29d802cc582cd51545ef0781e4d5ee079354d4350d4354d4e67b80a0280a028e6054150280a0282939836054360280a659966c0360d8366280a05816058162e8360da8201c160581605907044110300c0300c058160200841e7e045cd0300c03212058160221156420080207340c0304a504060c4310c431238200803f0fc0c1281a068310c41d074b32388e0803f0fdb21292f0692f0c431074b3538a4290a4544411047907841104791e479104411e4350d655104e67b8600280a0284711c36054360280a258472b4360d8362580a259962b4ad1ec360da170381605816058ad2e87b0d9324c89605816058ad2b45a0445a0300c03098058160204c1305a1685a7340c0309813c1653db11304c16820082ec0b00c1289813c310c4310c44c2385a0803f0fc7d128980685f0c4310744c2888e2385a0fc3f6c87d4bc984bccd0c4312cca2288a4290a4544a42918581041104791e479104411e4791e604105ba7b8790d65534e0439ae927c790280a810476e8360d8362580a25ac82b4ad700360da17258966590f2b4ad2747b0d89d2749605816058ad2b5502749d2749d8d14f058161f07ca045a1685a2740c03098260161f07c1304c1685a1689d2740c2609813c7c1f1b11304c6a85a0811d2751d128982614f0c4310c44c2888e2385a0fc3f4747d58c983fccd0c4312cca22888e239846103f4751d8c92f4bcff33431585db288a2 (parts 4 16)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_2 : test18 1 2 0x969a1b91a10f83e0fa360f9a15a43e0f8750f8751d4751d52781969819690fa081d4751d5a11d4751d664684c90bc2f0bc2f3242f0bebf3242f0bc75620c98dc2f1d4a0280a01cc731cc2f0bcc90bc2f77cc90bc2f77c461181304c13620468a23704c13620a0282281084210842108c90bc01004010bc2f00401324430340d0040d0344304c0d0340d034e310c4304c0d0340d8a0e3108421084210a6352442524c90bc2f00401324b70bd49005d97644310c0d0340d034e310c4304c0d0340d6a0e310c434f53d0340d6a1a89aa021084210842231bd10a63231bd5254998c8c9a410524017646e2de69394e5395d95704310d890340d035a838c4310d896240d034140501464c434f53d9400d2f8140515c19465194420a42931c420a4296f5bd98c290a40701c0701c070a57a01c0701c070a55c5e97a01c0701ec56455c10c436240701c0d6a1a85706710d89624070367a05014572af19d3d2d8b62d8be9e81445d1719465194c719490054020080205415008020a415054b0008290a41501c0701c070a4b22e81501c0000000020082e97a124070000002008020ba0140501407002d302008020ba19c050141a0681a06808021074d908420052d81a0681a0680845dda19465196581949031e5872dcb05415008020a415056c0008290a415054b0501400a5b02e81501c0701cb20d0342e97a124070000002008020ba99dc75a0070021202008020ba66405015685054150408021076659999c058141a0681a06808601804d99942108814b60681a068a760180769ef0781e0781eaaa58079cb72c0a0280a0280a0540a0280202829054150280a028294ddc70558a0280a501966c0ba71c4901c07500b20d0340440c0300c01c005500802008044110300c0300c552220200841d99045cd0140c0314101806022115643f0fc3f0fc0c0301a0680629c1d0741d4d83f0fc3f0fc0c73c1a068a76001d0754ea14411041e078414e41e1044142d394e4411050b0280a0280a11c150540a0280a0a44785c152580a0289611db01ec7b71c0e0289665a496c07b1ed324c80725996b083441c110440c0300c03154888080204c8d4117340c0300c13c4f13c081304c9f99999c2c0300c8484f01a8ea384c130940fc3f0fc2c0307d0681a29ccd0741d131362503f0fc3f1f47d73c1a334cd3341d1314e8b9858b985104416141e10441615394e4411050b9613934c416e89f27c0a0280a11c47700152580a0289611dba7021727c960289643d0f43c7b1edc785c0e2599643d0f924ba1ed504c9322587c1f07c1f07c540115400c0300ca4c7c1f0081304c54150541cd0300c8484f13c7c1f04c131aa3d9509082c0316358c4f1f07c7904c131aa2503f0fc3f1f47d58c1a3347c3341d1314e611842503f0feb61f56358cff334cd3356176d4e (parts 4 15)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_3 : test18 1 3 0x9683e0f83e0f83e0f9690f9275a43e0f9690fa088da649912732969329690fa083c988621883c988280a0280731cc735a47377ddf77c461181304c131184604c1304ca0118a01cc731cc01004012dc01004012dddf004011181304c130044638cb704c13548a0280e3808731cd2c1cd4952401004012dd4900401764b7789490044638cb704c1362250764e364d9304d52940a08a0e380a02231bd1cc8c524d85248c0401000401230b7040e5004e5764b7788e5394e5764e3abde204ce5394140501464d9378a502f8be05014050c731db631db6230c76f5b6231bd525496448c5e810524011785e2dd7a394e53945e6457a5e9e2394e59299138c6719de212c4b928140501419c672d8b612cb62f81405117240c7240020080231c02008022c0b0008022304912449008b22c8491240000000000b23f44912400000002c8c50140501405000002ca1e31467014050144b000a70501429d0819c05014b62d8a729c1429d177bdcb240c772c9031c02008028eac000802232712c0b0009405004912449500b20d0345e84912400000000d0343f57a12568000002c8340d199014050154100141504348799919c0501568504a729c1429dda4d908420052d8b6504a729ca745dda0781e0781e0789031c1e72dcb09024008024dd8a0918a00a564de71628b05014050137ba049124e83a0b20d034044111258a000002c8340d011044a35a1680015488834564110440501568504060180687959664117340581605504060181d0741d4d99942108424b673d41018a70741d075ef0781e0781e4e50b0793972d0b4e53911c4742c244e40209c479c58a6298a9584711c7b1ec0e0380e500479247b1ec490380e500b20d0340441128d3203800552220d0990441128d324c84f13c4f13c99265990442c0142c6604f018068789956494250940b02c1f47d13c0629c1d0741d25094251080b07d1f5cf13ca75841d07561615855c41e079714e41e4e6aa42d3934cd334c9f27c9f34c4711c9f27c9f958d311c477009f27d8a7090f11d0f1ec7b27c0e0394043d0f43c7b1ed324c80e70a9343c3492411044a34c86d1b5548890f264996a811735cd4c86d13c4f13de4265593d8f69082c0b16358c4f01934791e456494250947b42c1f47d3fc4f29cff0741d7693625094909ed1f47d58cff3fcff5841d585db (parts 4 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_4 : test18 1 4 0xf83e0f83e0f83e0f9690f9273283e0f8f20fa083c8a0280a01cc731cd690f84604c1304c4604c1304c46118730040100401004b7004010041304c010044604c1304c01118a01cc731cc01004012dc01004012de18004011181304c130044638cb704c13548a0280e3230731cd2c1cc8c04001004010401000401230b7040e50044638cb704c13394140501464d9304cbe2f8140501431cc7230c70e88c31dbd6448c040100040117888040e50045e178b75e8e5394e5178e319c6704c4b12c140501419c672d84b12cb605014050900080200802008b00080200849124020088c1240000000000001244900000000002c8050140500000000b2314050140501400000140501419c050140512c002f81405117240c7240020080231c02008022c0b0008022304912449008340d0491240000000000343f44912400000000d0340140501405000002c8340d067014050144b001a9050148790819c05014b62d8be9e81445d170781e0781e078900900200802090240080223113090b000a394dc49124493a0b20d0340441112400000000d0340441112568000002c8340d0110140501568000060180656411044050156892806018060741d9f811420052d8b673c060181d0741d0781e0781e0789031c1e11c47090240080211d0b0918b0084711c7b0380e0380e11c471ec490380e038b207c34044111240e000002c8340d011044a34c80e0004f13c3426411044050142c13c060180615c99250110b0050b07d13c060181d0741d250942502c0b07d1f44f019610741d075710781e0781e5c50b078d334c9f27c9f11c4727c2427c0211c4727c9f27dc234c4711c7b1ec0e0380e43c4743c7b1ec490380e708b20d0340441128c6d038005510f0d0990441128d321b44f13c4f13c99264f60442c0142c1b44f018064d09956494250940b02c1f47d13c063fc1d0741d25094251080b07d1f4ff13cff3fc1d07561 (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_5 : test18 1 5 0x1278217949cca3c8ca3c97949cca118463c846118f2a1c46118ca4b0ca44446118f20a82a118f25482a118464b12c3292c65d9786197118463ca180a846119c454952548467cab34b2b30401068c1004197378100419711846a1c10bbdc8119f2712872f8be2f8be2f9b60e83a4b03a6d8100405e17810041971785e99810999c80605e19c4b12c4b12c5e7c86719c4b12c4b2f8be45c906d8902c03a240b02c0b0590100400300c5e3f4102c0031785e3f6662c11f47c5e3146706c1b12c4b0c0303146719c1b12c4b2f83045cc5241b62423a6d8902c0b02c1642c0b02c2398e562040b000c5e178fd588b0ae239178c53f5f87e11f47da96a4c519c6706c4b12da90c2b73146719df87e04b2f8beadd1745c90470900902424024091b64dc24090b08e4f7330242c0e83a13728ca328ce83a05e4dca328ca33a0e85515431448120a37e006018060180619c4828df812c0601806018bc51c6728d0942509018060191745e8542c9042d6024024090554dc240918b7a9370380e0380e039373300e0380e0381f07ca328c0e0380e4581f264a328ca30380e45954264990b02c0b02c0380601806018578d42c0b02c0b08401806018572663551c2c0b02c424840180695099a6d71a157134cd32410b34cd334c24090d334cd342c2462cd334d3781c0e0380e039c24de077040e0380e7081fb08a328c6d0380e1b554264998d4a328c6d0386d5521a264993d82c0b02c0b06d0180601857264f63d82c0b02c1b484018064d099680f63d9ed0b02c425d1744064d1a0681a0 (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_6 : test18 1 6 0x49cca3c8ca328f2328f25e5273292c3282a0a82a3c82a0a9273292c3292c65d973c82a0a9f23c9520a9527c92c04010040103781004197378100402a720de7101054952ac5f20e83a0e8100405e040101785e0401065c5e1784b0404b12c4b179c412c4b12c4b179f25903a0e8fb0e9640400300c030401000c03178fd0411f00c5e1781b06c1b12c300c0303f41b06c4b12c300c0c55923a591e30e9648e9e378d640401000c03178fd042b800c5e178fd5891f47d1f178c53f41b06c4b12c300c0c53f63c06c4b12da90c17d3151c090240902459024091e33dc24090e83a07a330103a0031785e331623a0e83a05e314481226602c0b6a5a9314481201b12c0b6a4307e8c551c484250912d096a5445f6198011c800240905509024155640902462dea3dccc090e83a01f07ccc0b8e83a0e807c1f3f5a769ce83a11607cc51204869da702d166a45715d651223c69c4b210847e85715d4751d0942509210849525415e195c6005c51c8017109024155640902462dea7aa070909725dea82ccc81c9725ce807c1f81c6d1b46d1b46d07e1a3f6071b46d1b46d86a1a314f6121101b46d1b5344d05715cf63d9107b46d1b4844d0cb15da03d8f67b5094246d211344d134681a0 (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_7 : test18 1 7 0x5e6e55e5794e02a0a82a0a82a9c2184e02a0a82a7102a0aab168e70378a8720de2a02a0a8de2a2180a9c83783a0e83a9c03a378a8721c8378a88602a720de4fd3f9e1c841a780e83a0e80300c03b6c0300c032a11f00c032701b06c1b00c300c01b06c1b47c300c030b743a0e8fb0e9e35880300c035896200c033796247d1f00d1f2701b06c1b47c300c0308f01b06d1f47c300c17d4711ca2d1c0e8f7331e378cf73316200c033dccc5898c00ea8aa0481200b02c0b7e9fa1201b06c0b02c300c1fa1204806ea702e780c17d5f51c15455470551558b62c553dccc62d8b07c1f0b82e4580307c1f3302e69d164581f07c481211902c0b4581f15c481201b2100b2103015c5751c488f1a721084211fa15c578011c8011c1545562d8b155ea25c9725c973dccc25c9725c1f07ccc0b89725d1607c1fa59a769c974591607e1a12048441a702d167e85715e961211069c842108432c5715d4751d10a9dd121084744cb15e19 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_8 : test18 1 8 0x5e42a0a82a4e02a0a82a0a82a378a83782a0a82a2a02a0a8de0e83a0e8a80e8de2a02a0a8de2a13f0a9063783a00c0300c0300ca800c0300c1b06c0300c3006c1b06c030c0300e83a0e80300c035880300c032a16200c032701b06c1b00c300c01b06c1b728300c0304703a0e8cc0e8f73300300c033316200c033784802c0b00c0b2701b06c0b02c0b0c0301201b06c0b02c300c17d154551551c0e855332d607c1f0b82300c0307c2e0b91600c1f07c480b80b02c0b07c1f1201b06c0b02c3007c571204806c8402c840c05715d1c15455470551549725c5525c9725c9707c1f0b82e25c0307c1f3302e25c974581f07c481211002c0b4581f15c481201b2100b2103015c5751c48441d121084210cb15c57 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_9 : test18 1 9 0x1384e24f4e0a82a1382a24f68da32a1382a08068ca84fd06418fb3eda32a1fc270a80701c270a84fc1c4189c3ec6b1acfb1ada32a1fcbb89c2a1ca071ca2713f4fdca72906270f73ecf73ec6b3dd8c6318c3dc0b02c0b02c0b9fc0b02c0b02c9c9393f02c0b02d7d5f455154553ec551542e0b8553dc2e0b98c0f43d0b80b02c0b02c9c5ec2e02c0b02d294a57b9395f02c0ba99295f45515455834551567b4c0553dc2e0b930970f70b82e6325c0f60b4402e02c0b02e5cb19104411002c0b32ccb32d104411057c0ba98cb32ccb (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_10 : test18 1 10 0x4e13893d384e2014e13f419063ecfb2701c0701c4fc1c0709c1ac6b1acfb1ac9c7281c0709c4fd3f07106270fb1ac6b3ec6b6318c6318c270621881c7289c4fc62631ca4189c70cfba2c2e0ba5b0b82e0f43d0b82e6303d0f42e0b98c7283d2717b0b95f57d5f4a529a2dc382cfb4c1300b82e4c15e0b82e4c03d0f42e0b8ec3b03d2717b0b8ec3b0cb32ccb5ee4e57cec57ccb32ccb (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_11 : test18 1 11 0x93e01419064b41c0701c0701c1ac6b1ac1c0701c9fc1c071061ac6b1adfc1ae5b1881c071a51886207106419c31ac6b9ec3d0f67b7f03d0f4621881c0f43d57c6257d5f0f52970d304c1301ad305fd300f43d3b0ec3b03d0f57b188ec3b03d4a57b57cec3b15f4a529 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_12 : test18 1 12 0x8041c0701c1ac1c0701c0701c1ac6b1ac1c0701c1881c071a51ac3d0f5fc0f43d1881c0703d188620703d0f5301ac6b4c03d0f4ec3b03d0f4621881c0f43d5ec623b0ec0f529 (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_13 : test18 1 13 0x12d4b5f54b52d1886218862695c370d2d188622546218895695c35fe5b5fe1c96c62188956946218a92a49a5 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_14 : test18 1 14 0x4b52d7d52d4b495256be254955fd7f4b57f254955fe1c255a5 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_15 : test18 1 15 0x7d49525495870952561c25495 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_16 : test18 1 16 0x2549525495 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness1_17 : test18 1 17 0x1f5 (parts 4 0)=true := by decide +kernel

theorem first1 (tail : List ℕ) (mem : tail∈parts 5 17) :
    ∃p∈plans18,List.Forall₂ (·≤·) (1::tail) p.1 := by
  change tail∈(List.range 18).flatMap (fun b=>(parts 4 (17-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness1_0 r hr
  · exact test18_sound _ _ _ _ witness1_1 r hr
  · exact test18_sound _ _ _ _ witness1_2 r hr
  · exact test18_sound _ _ _ _ witness1_3 r hr
  · exact test18_sound _ _ _ _ witness1_4 r hr
  · exact test18_sound _ _ _ _ witness1_5 r hr
  · exact test18_sound _ _ _ _ witness1_6 r hr
  · exact test18_sound _ _ _ _ witness1_7 r hr
  · exact test18_sound _ _ _ _ witness1_8 r hr
  · exact test18_sound _ _ _ _ witness1_9 r hr
  · exact test18_sound _ _ _ _ witness1_10 r hr
  · exact test18_sound _ _ _ _ witness1_11 r hr
  · exact test18_sound _ _ _ _ witness1_12 r hr
  · exact test18_sound _ _ _ _ witness1_13 r hr
  · exact test18_sound _ _ _ _ witness1_14 r hr
  · exact test18_sound _ _ _ _ witness1_15 r hr
  · exact test18_sound _ _ _ _ witness1_16 r hr
  · exact test18_sound _ _ _ _ witness1_17 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_0 : test18 2 0 0x8f23c8f23d3b23c8f23c8f6847e0f83e23c3e1f93b23c7e52c7e1f87e05c1705c7505c1705c751d41705c175287e1f94a1f87e4ec1705c171d47505c1705ceb1d47505c1752d6f528c90bc2f1f82f0bc7e3242f0bc1705c173ac2f1d41705d4b3aceb1d58805ca052cee1cc73528733242f0bc370dc2f0bcd00dc373402f3401705c373ac1304cd005c370ddb53ac13340d02803757442108420882208822088223242208801004372dc22088010dc3710c430340d0340d0dc4310c130340d034372284310c7f1fc0d0348a2288a3b84210842108ee088220898d08822089263252b08822004370dcb734022340d00dc3710c433400d0340d0dce310c431fc7f0340d2288a2299310d3d1fc7f0355d2288a229863b8ee108423b8b5108b523022088222d48c4ac22088b52d52609826088b52d4370dc26098261c4711c4371c426098263400d034711c4713a8260987f1fc0d1c4140508a3a8ea0993d1fc7f1c4710508a678651946531c653b8c7108290a4b52d4b50a4294ac22088b50a4295d40701c0701c29454260980701c0741037410260982601c071c4711c4712bc26098af01c0d1c471160583a867098af1fc7f1c47105058160ea3a8af2bcaf1fdc51c4712285816065194650d4350d4350d435398150540200829054150d4020a42905415088b514c29204ba0540701c0720481204260982601c0000008020082bc26098af01c001c4080200808020014051284a128710200816020080200144a0681a0681a0205816020080202bc4a1281a0681a29cb3160585446519551195350d4350d4e60d4350d5353981505435008290a415054352d4810a48143415434b52d481204812e90d1240701cda204340d0ba0982636807000da02008020ba2bc262bcaf368711c4080210708020080051284a128711c4081605808020080af1284a0681a068a72cc581613608020420af1284a0681a29d802cc582cced3b4ed0781e2b8ed078ae2b8350d4352b8ae6b00a0280a028ae054150280a0282920436054360280a20481204360d8364340a05816058162e8360d8da01c1605816058dc044110300c0300c058160200837183044af0300c030da05816020dc37020080202bc0c0304a504060c4310c431238200803f0fc0c1281a068310c41d074b32388e0803f0fcdb128db0692f0c431074b3538a4290a43b4411047907841104791e479104411e4350d4ae104ae5ac600280a0284711c36054360280a20447204360d8362580a25881204ad1ec360d90d0381605816058ad2e87b0d90d3689605816058ad2b45a0445a0300c03098058160204c1305a1685a2bc0c0309813c1653cdc1304c16820081830b00c1289813c310c4310c44c2385a0803f0fc7d128980685f0c4310744c2888e2385a0fc3f36c7d36c984bccd0c4312cca2288a4290a43b4a4290ed3b441104791e479104411e4791e4ae104ae5ac790d5462b8ae3996b27c790280a2b847518360d8362580a25881204ad5ac360d9ac25896518812b4ad2747b0d89d2749605816058ad2b5502749d2749d368da058161f07c3705a1685a2740c03098260161f07c1304c1685a1689d2740c2609813c7c1f0dc1304c6a85a0811d2751d128982614f0c4310c44c2888e2385a0fc3f36c7d36c983fccd0c4312cca22888e239846103f474db36cdb4bcff3343158577288a2 (parts 4 16)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_1 : test18 2 1 0x23c8f23c8f0f83e0f88f0f87e1f81705c1705c171d41705c171f87e1f81705c171d41705c171d47505c1705cc90bc2f0bc2f1f82f05c1705c2f0bc1705c173ac2f1d41705ca01cc731cc2f0bc370bc2f0dc370bc2f05c1705c1304c1305c170dceb04c13574170dc37108220882208822088010040108822004010dc430340d0040d0344304c0d0340d0343710c4304c0d0340d0dc8a10842108220882208822088c908822004010dcb708822004370dc4310c0d0340d0343710c4304c0d0340d0dc8a10c431fc7f0340d2288a229861084210842230220882223022088224988c09810088010dc3709826088e5394370dc26098260340d0343738c26098261fc0d03414050143a8260987f1fc0d2f8140508a19465194420a42931c420a42908822088290a40701c0701c070a42601c0701c070a4370982601c0701d040dd04098260980701c0d4105816067098261fc070350405014160ea19c262d87f1fcbe4101416058194350d4350d435054020080205415008020a41505422008290a41501c0701c070a4b20981501c000000002008098260980700000020080202001405014070004a0200802020080050141a0681a068080205808020080051281a0681a068081605819465194350d4350d4350d4e605415008020a41505435008290a41505422500530a4e62e81501c0701cb20d03409826098070000002008020ba098265a007001040200802020080050144a1284a410080205808020080051281a0681a068081605808020081081284a0681a068a72cc58161510781e0781e4d435078353980a0280a0280a0540a0280202829054150280a0282939836054360280a05816058360d83601c0705816058160440c0300c01c000580802008044110300c0300c058160200841c20044200140c0304a01806020310c420080200fc0c0301a068060c41d0741d238200803f0fc0c1281a068310c41d074b3290411041e078411e41e104410d4350d441104600280a0280a11c150540a0280a0a4470d8150d80a0289611cad0d8360d80e02816058160587b0d8364c80705816058162b4110440c0300c03016058080204c168111680c0300c13c16058081304c080200802c0300c1284f018310c4310c45a080200fc2c0304a0681a0c4310741d1308e168200fc3f1f44a2601a17c310c41d130a2290a429151104411e41e104411e4791e441104790d43534c413989f1800a0280a11c470d8150d80a0289611cad0d8360d8960289643cad2b47b0d8362740e05816058162b49d1ec362749d25816058161f07c168111680c0300c26016058081304c1685a1689d0300c2604f0587c1f04c1305a080202742c0304a2604f0c4310c4311308e168200fc3f1f44a2601a17c310c41d130a22388e1683f0fd1d1f52f260ff334310c4b3288a2 (parts 4 15)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_2 : test18 2 2 0x6843e0f83e0f83e0f8750f8755a43e0f8750f8751d4751d5270bc2f0bc2f0bcc90bc2f1d4c90bc2f1d4a0280730bc2f0bc2f3242f0bc461181304c131184604c1304ca0118a01084210801004010bc01004010340d00401034130340d0040d0344304c0d0340d034e31084210842108c90bc01004010bc2f00401324430340d0040d0344304c0d0340d034e310c4304c0d0340d6a0e310842108421088c524425248c04010004011b8b7040e5004e51b84310c0d0340d034e310c4304c0d0340d0501410c434f53d0340d05014050650a429108290a4c7108290a40701c0701c0701c0701c0101c292dc0701c0701c295704310c0701c070359138c4310ed801c07034140501419c432d8b601c0d2f81405117194651940200802054020080205415008020a40701c07008070a41501c0000000000082e81501c000000002008014050140500000020080206701405014070001a02008020ba19c050141a0681a068080210719465194c719490054020080205415008020a415054b0008290a41501c0701c070a4342e81501c0000000020082e97a124070000002008020ba01405014070014102008020ba19c050141a0681a06808021074d908420052d81a0681a0680845d800781e0781e078900280a0280a0280a00802028150280a0080a0a4150540a0280a0a5372e81501c0701cb20d0340300c030070000002008020110300c03007001540200802011044050140c0300601806021070fc110fc050300c06806018080741d0fc3f0fc3f0300c0681a018a70741d074410781e0781e1050b078411040a0280a0280a0540a0280202829054150280a0282911c7b0540e0280a258476c07b1ec4901c07258b20d0340440c0300c01c005500802008044110300c0300c13c4f02008131990442c0140c0304f018060204c1303f0fc3f0b00c0301a0680629c1d0741d2503f0fc3f0b00c1f41a068a73341d0744c614411041e078414e41e1044142d3934c411049f0280a0280a11c150540a0280a0a447700152580a0289611d0f1ec7b27c0e0289643d0f43c7b1ed324c8071f07c1f0341f0110440c0300c0307c1f0080204c540115400c0300c13c4f13c081304c3d8f65402c0300c58c4f0187c1f04c130940fc3f0fc2c0307d0681a1f07c0741d131362503f0fc3f1f47d58c1a3347c3341d1314e (parts 4 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_3 : test18 2 3 0xf83e0f83e0f83e0f9690f9273283e0f8f20f9883c8a0280a01cc731cd690f84604c1304c4604c1304c46118730040100401004b7004010041304c010044604c1304c01118a01cc731cc01004012dc01004012dd49004011181304c130044638cb704c13480a0280e3230731ccd81cc8c04001004010401000401230b7040e50044638cb704c13394140501464d9304cbe2f8140501431cc7230c70e88c31cd85248c040100040117888040e50045e178b75e8e5394e5178e319c6704c4b12c140501419c672d84b12cb605014050900080200802008b00080200849124020088c1240000000000001244900000000002c8050140500000000b2314050140501400000140501419c050140512c0029c14050a7240c7240020080231c02008022c0b0008022304912449008340d0491240000000000343f44912400000000d0340140501405000002c8340d067014050144b000a70501429d0819c05014b62d8a729c1429d170781e0781e078900900200802090240080223113090b0009404dc49124493a0b20d0340441112400000000d0340441112568000002c8340d0110140501541000060180656411044050156850406018060741d4d811420052d8b6504060181d0741d0781e0781e0789031c1e11c47090240080209d0b091390082711c7b0380e0380e11c471ec490380e038b207c34044111240e000002c8340d011044a34c80e0004f13c3426411044050142c13c060180615c99250110b0050b07d13c060181d0741d250942502c0b07d1f44f018a70741d075710781e0781e4e50b078d334c9f27c9f11c4727c2427c0209c4727c9f27dc234c4711c7b1ec0e0380e43c4743c7b1ec490380e500b20d0340441128c6d038005510f0d0990441128d321b44f13c4f13c99264f60442c0142c1b44f018064d09956494250940b02c1f47d13c0629c1d0741d25094251080b07d1f4ff13ca73fc1d07561 (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_4 : test18 2 4 0x3e0f83e0f83e0f83e2803e280730f83e04c1304c1304c1311801004010040100413004010041304c01004461cc0100401004012dc010040104c13004011181304c1300446280731cc7300401004100040100410040010044604c1004c01050142dc1304cbe050140508c0e83a31c3a230100040100410040010045e22010394010605e19c1304c4b050140506719c1312c4b0501405002008020080200849008020080000000000001240000000000000140500000000002c80501405000000001405005014050140000014050142400200802008022c0020080212449008020d0490000000000000491240000000000340140501400000000d0340140501405000000501405067014050144b000be0501445c1e0781e00802008240080200824090020088c12424124020d0340441100000000000d0110444900000000340d00501405014000000601806044050140512c00018060181d04411014052d8b6018060181d0741e0781e0781e11c24008020082409002008470380e03802038471240e0380e0381f07c110440e000000001f0d01104449038000004f0d034044050140503800018060185704411014050b04f018060181d074940442c0142c1f44f018060741d0741e0781e0781e2409f0784711c24090020084727c2427c0211c471ec0e0380e0384711c7b1240e0380e2c81f0d0110444903800000b20d0340441128c6d0380013c4f0d09904411014050b04f0180601857264940442c0142c1b44f018060741d07494250940b02c1f47d13c063fc1d0741d (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_5 : test18 2 5 0x49cca3c8ca11846118f211846328461182a0a82a3c82a0a8463292c32911118463c82a0a8463c9520a8461192c04010040103781004046118100402a11846710102f8be118be0e83a0e8100405e040101785e0401065c180604b0404b12c181786712c4b12c4b178be2403a0e8b00e8900400300c030401000c03178fd040b000c181781b06c1b12c300c03019c1b06c4b12c300c0c5241b6240b00e8902c0b02c1640401000c03178fd040b000c5e178fd588b047d1f178c519c1b06c4b12c300c0c519c6706c4b12cbe0c11731490090240902424024090b03dc24090b03a07a28c1028c031785e28ca328ce83a05e31448120a30180601806018481201b12c06018060180619c4828d0912c0601806018bc2410b240240905509024155370380e0380e0380e0380e0380e07ca30380e0380e07c1f28ca30380e0391607c990b02c0b00e01806018060182c0b02c0b00e018060180615d470b02c0b02c210060180615c995c4d3240d334c9009024154d30902434cd334c0e0380e0380e4dccc0380e0380e07c1f28c6d0380e0386d07c9928ca31b40e0386d550992642c0b02c0b00e018060180615cf60b02c0b02c1b4060180615c993d8f60b02c0b06d2100601934265a0 (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_6 : test18 2 6 0x328ca3c8ca3282a0a82a0a82a3292c3282a0a82a3c82a0a9270401004010040de040100a8de040100a9523783a0401004010178100405e178100402a12c4b12c1012c4b12c5e0e83a0e80300c030400300c030401000c031781b0401b00c300c01b06c1b12c300c0305903a0e8fb0e9640400300c030401000c03178fd0411f00c5e1781b06c1b12c300c0303f41b06c4b12c300c0c50902409024090f7090243a07a0401000c03178cc040e800c5e178481200b02c0b178c51201b06c0b02c300c0c51204806c4b02d090c1443151c090240902415424090553dc24090e807c1f0b8103a00307c1f3302e3a0e83a01f07c481211902c0b4581f15c481201b12c0b2103015c5751c484250912c842114415c575c51c5c4240905509024155640902425c973dccc0909725c1f07c6d0b86d1b46d07c1f3f46d1b46d1b46d07cc5120481b46d02c6d4d05715cf6121101b44b1b48432c5715cf63d9094246d1b4844d0cb15da0 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_7 : test18 2 7 0x5e42a0a82a4e02a0a82a0a82a378a83782a0a82a2a02a0a8de0e83a0e8a80e8de2a02a0a8de2a13f0a9063783a00c0300c0300ca800c0300c1b06c0300c3006c1b06c030c0300e83a0e80300c035880300c032a11f00c032701b06c1b00c300c01b06c1b47c300c0304703a0e8cc0e8f73300300c033316200c033784802c0b00c0b2701b06c0b02c0b0c0301201b06c0b02c300c17d154551551c0e8553318b07c1f0b82300c0307c2e0b91600c1f07c480b80b02c0b07c1f1201b06c0b02c3007c571204806c8402c840c05715d1c15455470551549725c5525c9725c9707c1f0b82e25c0307c1f3302e25c974581f07c481211002c0b4581f15c481201b2100b2103015c5751c48441d121084210cb15c57 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_8 : test18 2 8 0x2a0a82a0a8a80a82a0a82a0a83a0e83a0a82a0a8a80a82a3780300c0300c0300c1b00c0300c1b06c0300c300e80300c0300c032a00300c0306c1b00c030c01b06c1b00c300c03a0e83a00c0300ccc00c0300c0b02c0300c0b06c0b02c0302c3006c1b02c0b02c300c0550e83a3301f07c2300c0300c2e08c0300c1f0b80b02c0302c1f06c1b02c0b02c1f07c4806c1b02c0b0c01f15c551545525c3a1549725c1f07c2e08c0300c1f0b82e25c0307c1f1202e02c0b02c1f07c4806c1b02c0b0c01f15c481201b2100b2103015c57 (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_9 : test18 2 9 0x4e0a82a1382a080200a8201063eca82701c0701c2a01c0709c1ac6b1aca81ac9c2a01c0709c2a13f07106270f71ac6b3ec6b3dc0b02c0b02c0b02c0b02c0b4fc0b02c0b02c9c154551542e0b8550b82e0f43d02c0b02c0b02c2e02c0b02c0b2717b0b80b02c0b4a52915455154fb154550b82e154f70b82e4c03d0f42e02c0b02c0b271100b80b02c0b32ccb441104400b02ccb32ccb (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_10 : test18 2 10 0x4e138419062701c0701c0701c1ac6b1ac1c0701c4fc1c0709c1ac6b1acfb1ac9c1881c0709c1886207106270fb0b82e0b82e0f42e0b83d0f42e0b81c0f43d0b82e57d5f0f49c70cfb4c02e0b9300b82e0f43d0b82e3b03d0f42e0b8ec32c3d2717b0b8ec3b0cb32ccb (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_11 : test18 2 11 0x4181c0701c1ac1c0701c0701c1ac6b1ac1c0701c1881c071061ac3d0f5fc0f43d1881c0703d188620703d0f5301ac6b4c03d0f4ec3b03d0f4621881c0f43d57c623b0ec0f529 (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_12 : test18 2 12 0x1c0701c0706b0701c0701c0703d0f43d0701c070620701c0f46b0f43d3b03d0f4620701c0f4621881c0f43d (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_13 : test18 2 13 0x4b462188624b46218862188955fd7f4b4621889518862255a5 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_14 : test18 2 14 0x4b495254954b4952557f25495 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_15 : test18 2 15 0x2549525495 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness2_16 : test18 2 16 0x95 (parts 4 0)=true := by decide +kernel

theorem first2 (tail : List ℕ) (mem : tail∈parts 5 16) :
    ∃p∈plans18,List.Forall₂ (·≤·) (2::tail) p.1 := by
  change tail∈(List.range 17).flatMap (fun b=>(parts 4 (16-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness2_0 r hr
  · exact test18_sound _ _ _ _ witness2_1 r hr
  · exact test18_sound _ _ _ _ witness2_2 r hr
  · exact test18_sound _ _ _ _ witness2_3 r hr
  · exact test18_sound _ _ _ _ witness2_4 r hr
  · exact test18_sound _ _ _ _ witness2_5 r hr
  · exact test18_sound _ _ _ _ witness2_6 r hr
  · exact test18_sound _ _ _ _ witness2_7 r hr
  · exact test18_sound _ _ _ _ witness2_8 r hr
  · exact test18_sound _ _ _ _ witness2_9 r hr
  · exact test18_sound _ _ _ _ witness2_10 r hr
  · exact test18_sound _ _ _ _ witness2_11 r hr
  · exact test18_sound _ _ _ _ witness2_12 r hr
  · exact test18_sound _ _ _ _ witness2_13 r hr
  · exact test18_sound _ _ _ _ witness2_14 r hr
  · exact test18_sound _ _ _ _ witness2_15 r hr
  · exact test18_sound _ _ _ _ witness2_16 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_0 : test18 3 0 0x23c8f23c8f0f83e0f88f0f87e1f81705c1705c171d41705c171f87e1f81705c171d41705c171d47505c1705cc90bc2f0bc2f1f82f05c1705c2f0bc1705c173ac2f1d41705ca01cc731cc2f0bc370bc2f0dc370bc2f05c1705c1304c1305c170dceb04c13340170dc37108220882208822088010040108822004010dc430340d0040d0344304c0d0340d0343710c4304c0d0340d0dc8a10842108220882208822088c908822004010dcb708822004370dc4310c0d0340d0343710c4304c0d0340d0dc8a10c431fc7f0340d2288a228ee1084210842230220882223022088222d48c09810088010dc3709826088711c4370dc26098260340d034371c426098261fc0d03414050143a8260987f1fc0d1c4140508a19465194420a4292d4420a42908822088290a40701c0701c070a42601c0701c070a4370982601c0701c710dc71098260980701c0d1c45816067098261fc070347105014160ea19c262bc7f1fc711c41416058194350d4350d435054020080205415008020a41505422008290a41501c0701c070a4810981501c000000002008098260980700000020080202001405014070004a0200802020080050141a0681a068080205808020080051281a0681a068081605819465194350d4350d4350d4e605415008020a41505435008290a415054222d4530a4812e81501c0701c810d03409826098070000002008020af098262bc07000710200802020080050144a1284a1c4080205808020080051281a0681a068081605808020080af1284a0681a068a72cc58160ed0781e0781e2b835078352b80a0280a0280a0540a0280202829054150280a0282920436054360280a05816058360d83601c0705816058160440c0300c01c000580802008044110300c0300c058160200837020044200140c0304a01806020310c420080200fc0c0301a068060c41d0741d238200803f0fc0c1281a068310c41d074b3290411041e078411e41e104410d4350d441104600280a0280a11c150540a0280a0a4470d8150d80a0288111c810d8360d80e02816058160587b0d8363680705816058162b4110440c0300c03016058080204c168111680c0300c13c16058081304c080200802c0300c1284f018310c4310c45a080200fc2c0304a0681a0c4310741d1308e168200fc3f1f44a2601a17c310c41d130a2290a4290ed104411e41e104411e4791e441104790d4352b8412b89f1800a0280a11c470d8150d80a0288111c810d8360d89602896204812b47b0d8362740e05816058162b49d1ec362749d25816058161f07c168111680c0300c26016058081304c1685a1689d0300c2604f0587c1f04c1305a080202742c0304a2604f0c4310c4311308e168200fc3f1f44a2601a17c310c41d130a22388e1683f0fcdb1f4db260ff334310c4b3288a2 (parts 4 15)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_1 : test18 3 1 0x23c3e0f83e05c1705c1705c171f81705c1705c171d41705c170bc2f0bc1705c170bc1705c170bc2f05c1705c730bc2f0bc2f0dc2f05c1705c1304c1305c1704c1304c1705c3708822088010040108801004010340d00401034130340d0040d0344304c0d0340d03437108220882208822088010040108822004010dc430340d0040d0344304c0d0340d0343710c4304c0d0340d0dc8a108421082208822088220888c04010004010dc2604022004370dc260980d0340d034370982604c0d0340d05014098260987f0340d05014050650a429108290a422088220a40701c0701c0701c0701c0101c290980701c0701c290dc260980701c0703437160260982601c07034140501419c260987f01c0d2f814050580d4350d40200802054020080205415008020a40701c07008070a41501c0000000000080981501c000000002008014050140500000020080202001405014070001a0200802020080050141a0681a0680802058194350d4350d435054020080205415008020a41505422008290a41501c0701c070a4340981501c000000002008098260980700000020080202001405014070004a0200802020080050141a0681a068080205808020080051281a0681a06808160580781e0781e078350280a0280a0280a00802028150280a0080a0a4150540a0280a058160d81501c0701c16058160300c030070000002008020110300c03007000160200802011044050140c03006018060203108011080050300c06806018080741d080200803f0300c0681a018310741d074410781e0781e10435078351040a0280a0280a0540a0280202829054150280a0282911c360540e0280a05816058360d83601c0705816058160440c0300c01c000580802008044110300c0300c058160200813020044200140c0304a01806020310c420080200b00c0301a068060c41d0741d168200803f0b00c1281a068310c41d0744c290411041e078411e41e104410d4350d441104600280a0280a11c150540a0280a0a4470d8150d80a0289611cad0d8360d80e02816058160587b0d8362740705816058161f0110440c0300c03016058080204c168111680c0300c13c16058081304c080200802c0300c1284f018310c4310c45a080200fc2c0304a0681a0c4310741d1308e168200fc3f1f44a2601a17c310c41d130a2 (parts 4 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_2 : test18 3 2 0xf83e0f83e0f83e0f8750f8750bc2f0bc2f0bc750bc2f1d4a00bc2f0bc2f0bc4604c1304c4604c1304c461184200401004010040d004010040d034010040d04c0d034010340d1084210801004010bc01004010340d00401034130340d0040d0344304c0d0340d034e310842108421088c040010040104010004011b8430340d0040d0344304c0d0340d0341410c4304c0d0340d050140a4290a4420a42901c0701c0701c070040101c0701c07004070a44301c0701c07034e310c4301c0701c0d0501410c432d80701c0d0501405065008020080200815008020080701c020080701c00000000000005407000000000002005014050000000008020050140501400000080200819c050140501c000680802008194651940200802054020080205415008020a40701c07008070a41501c0000000000082e81501c000000002008014050140500000020080206701405014070001a02008020ba19c050141a0681a06808021070781e0780a0280a02802008020280a00802028150280a0080a0a41501c0701c070a4340300c01c0000000020080300c030070000002008020110140501407000060180602011044050140c03006018060201d0fc110fc050300c06806018080741d0781e0781e078410280a0280a0280a00802028150280a0080a0a4150380a0280a0a4471ec1501c0701c9607c340300c030070000002008020110300c030070004f0200802011044050140c03006018060204c0fc110b0050300c06806018080741d0fc3f0fc2c0300c0681a018a70741d074410781e0781e1050b078411040a0280a0280a0540a0280202829054150280a0282911c7b0540e0280a2584743c7b1ec4901c071f07c0d0340440c0300c01c001f00802008044110300c0300c13c4f02008130f60442c0140c0304f018060204c1303f0fc3f0b00c0301a068061f01d0741d2503f0fc3f0b00c1f41a0687c1f01d0744c (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_3 : test18 3 3 0x3e0f83e0f83e0f83e2803e280730f83e04c1304c1304c1311801004010040100413004010041304c01004461cc0100401004012dc010040104c13004011181304c1300446280731cc7300401004100040100410040010044604c1004c01050142dc1304cbe050140508c0e83a31c3a230100040100410040010045e22010394010605e19c1304c4b050140506719c1312c4b0501405002008020080200849008020080000000000001240000000000000140500000000002c80501405000000001405005014050140000014050142400200802008022c0020080212449008020d0490000000000000491240000000000340140501400000000d0340140501405000000501405067014050144b000a70501429c1e0781e00802008240080200824090020088c12424124020d0340441100000000000d0110444900000000340d00501405014000000601806044050140512c00018060181d04411014052d8b6018060181d0741e0781e0781e11c24008020082409002008270380e03802038471240e0380e0381f07c110440e000000001f0d01104449038000004f0d034044050140503800018060185704411014050b04f018060181d074940442c0142c1f44f018060741d0741e0781e0781e2409f0784711c24090020082727c2427c0209c471ec0e0380e0384711c7b1240e0380e2c81f0d0110444903800000b20d0340441128c6d0380013c4f0d09904411014050b04f0180601857264940442c0142c1b44f018060741d07494250940b02c1f47d13c0629c1d0741d (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_4 : test18 3 4 0xf83e0f83e0f81304c1304c1300401004010040104c010040100401004010040104c010040104c1300401118730040100401004100040100410040010041404c1004c01050140e83a0e80100401040010040104010004010601304013004140506704c1312c1405014008020080200802000000000000000000000000500000000000000501400000000001401405014000000005014008020080200802124020080200000000000004900000000000000501400000000003401405014000000005014014050140500000050140501e008020080200824008020082409002008340440000000000000441100000000000d0050140500000000060180501405014000000601806044050140512c00018060181d0781e078020080209002008020380e008020380e0380e0080e07c1103800000000001f04411038000000007c340140501405000000180601811014050140e000060180607411044050142c13c06018060741d0781e0781e078470900200802090240080211c0e0380e0080e11c490380e0380e07c1f04411038000000007c34044111240e0000013c340d011014050140e000060180615c11044050142c13c06018060741d250110b0050b06d13c060181d0741d (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_5 : test18 3 5 0x32846118461182a0a82a0a82a328461182a0a82a3c82a0a846040100401004046040100a846040100a8461183a04010040101781004018060100402a0601812c1012c4b0605e0e83a0e80300c030400300c030401000c030601b0401b00c180c01b06c1b12c300c0302403a0e8b00e8900400300c030401000c03178fd040b000c181781b06c1b12c300c03019c1b06c4b12c300c0c5090240902409090090242c07a0401000c03178a3040a300c5e178481200601806018061201b06c0601806018061204806c4b01806018060189009024090241540e0380e0380e0380e0380e0380e038030381f28c0e0380e0381f07c2c0b00e01806018060182c0b01b0380601806018060b02c0b02c038060180601857240d3240240905509024154d30380e0380e0380e0380e0380e07c6d0380e0380e07c1f28c6d0380e0386d07c990b02c0b00e01806018060182c0b02c0b00e018060180615cf60b02c0b02c1b4060180615c99 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_6 : test18 3 6 0x3282a0a82a3282a0a82a0a82a04010040100402a040100a8de04010040100405e040100a84b040100a84b12c3a00c0300c0300c1000c0300c100400300c3006c1006c030c0300e83a0e80300c030400300c030401000c031781b0401b00c300c01b06c1b12c300c03009024090240907a0400300c030401000c031784802c0b00c0b1781b06c0b02c0b0c0301201b06c0b02c300c0c50902409024090550902407c1f0401000c0307c2e040e800c1f07c480b80b02c0b07c1f1201b06c0b02c3007c571204806c4b02c840c05715d1c0902409024154240905525c240909707c1f0b8101b40307c1f1b42e1b46d1b41f07c481206d02c0b1b41f15c481201b12c0b1b43015c573d8484246d12c6d210cb15c57 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_7 : test18 3 7 0x2a0a82a0a8a80a82a0a82a0a83a0e83a0a82a0a8a80a82a3780300c0300c0300c1b00c0300c1b06c0300c300e80300c0300c032a00300c0306c1b00c030c01b06c1b00c300c03a0e83a00c0300ccc00c0300c0b02c0300c0b06c0b02c0302c3006c1b02c0b02c300c0550e83a3301f07c2300c0300c2e08c0300c1f0b80b02c0302c1f06c1b02c0b02c1f07c4806c1b02c0b0c01f15c551545525c3a1549725c1f07c2e08c0300c1f0b82e25c0307c1f1202e02c0b02c1f07c4806c1b02c0b0c01f15c481201b2100b2103015c57 (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_8 : test18 3 8 0xa82a0a82a0e82a0a82a0a82a00c0300c0300c0306c0300c0300c0300c0300c0306c0300c0306c1b00c030c03a00c0300c0300c0b00c0300c0b02c0300c0b06c0b02c0302c300e81f07c0300c0308c0300c0302c0b00c0302c1b02c0b00c0b07c1b06c0b02c0b07c1f1543a0e89707c1f08c0300c030b82300c0307c2e02c0b00c0b07c1b06c0b02c0b07c1f1201b06c0b02c3007c57 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_9 : test18 3 9 0x2a080200802701c0701c0701c1ac6b1ac1c0701c2a01c0709c1ac6b1ac0b02c0b02c0b02c0b02c0b02c0b02c550b82e0b82e0f40b02c0b02c0b02c0b02c0b0b80b02c0b02c9c154551542e0b8550b82e0f43d02c0b02c0b02c2e02c0b02c0b271100b80b02c0b32ccb (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_10 : test18 3 10 0x4181c0701c1ac1c0701c0701c1ac6b1ac1c0701c1881c0709c0b82e0b82e0b83d0b81c0703d0b82e0703d0f4fb0b82e0b82e0f42e0b83d0f42e0b81c0f43d0b82e3b0cb0f49c (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_11 : test18 3 11 0x1c0701c0706b0701c0701c0703d0f43d0701c070620701c0f46b0f43d3b03d0f4620701c0f4621881c0f43d (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_12 : test18 3 12 0x701c0701c0f41c0701c0701c0f43d0f41c0701c1881c0703d (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_13 : test18 3 13 0x18862188624b4621886218895 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_14 : test18 3 14 0x2549525495 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness3_15 : test18 3 15 0x95 (parts 4 0)=true := by decide +kernel

theorem first3 (tail : List ℕ) (mem : tail∈parts 5 15) :
    ∃p∈plans18,List.Forall₂ (·≤·) (3::tail) p.1 := by
  change tail∈(List.range 16).flatMap (fun b=>(parts 4 (15-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness3_0 r hr
  · exact test18_sound _ _ _ _ witness3_1 r hr
  · exact test18_sound _ _ _ _ witness3_2 r hr
  · exact test18_sound _ _ _ _ witness3_3 r hr
  · exact test18_sound _ _ _ _ witness3_4 r hr
  · exact test18_sound _ _ _ _ witness3_5 r hr
  · exact test18_sound _ _ _ _ witness3_6 r hr
  · exact test18_sound _ _ _ _ witness3_7 r hr
  · exact test18_sound _ _ _ _ witness3_8 r hr
  · exact test18_sound _ _ _ _ witness3_9 r hr
  · exact test18_sound _ _ _ _ witness3_10 r hr
  · exact test18_sound _ _ _ _ witness3_11 r hr
  · exact test18_sound _ _ _ _ witness3_12 r hr
  · exact test18_sound _ _ _ _ witness3_13 r hr
  · exact test18_sound _ _ _ _ witness3_14 r hr
  · exact test18_sound _ _ _ _ witness3_15 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_0 : test18 4 0 0x23c3e0f83e05c1705c1705c171f81705c1705c171d41705c170bc2f0bc1705c170bc1705c170bc2f05c1705c730bc2f0bc2f0dc2f05c1705c1304c1305c1704c1304c1705c3708822088010040108801004010340d00401034130340d0040d0344304c0d0340d03437108220882208822088010040108822004010dc430340d0040d0344304c0d0340d0343710c4304c0d0340d0dc8a108421082208822088220888c04010004010dc2604022004370dc260980d0340d034370982604c0d0340d05014098260987f0340d05014050650a429108290a422088220a40701c0701c0701c0701c0101c290980701c0701c290dc260980701c0703437160260982601c07034140501419c260987f01c0d1c414050580d4350d40200802054020080205415008020a40701c07008070a41501c0000000000080981501c000000002008014050140500000020080202001405014070001a0200802020080050141a0681a0680802058194350d4350d435054020080205415008020a41505422008290a41501c0701c070a4340981501c000000002008098260980700000020080202001405014070004a0200802020080050141a0681a068080205808020080051281a0681a06808160580781e0781e078350280a0280a0280a00802028150280a0080a0a4150540a0280a058160d81501c0701c16058160300c030070000002008020110300c03007000160200802011044050140c03006018060203108011080050300c06806018080741d080200803f0300c0681a018310741d074410781e0781e10435078351040a0280a0280a0540a0280202829054150280a0282911c360540e0280a05816058360d83601c0705816058160440c0300c01c000580802008044110300c0300c058160200813020044200140c0304a01806020310c420080200b00c0301a068060c41d0741d168200803f0b00c1281a068310c41d0744c290411041e078411e41e104410d4350d441104600280a0280a11c150540a0280a0a4470d8150d80a0288111c810d8360d80e02816058160587b0d8362740705816058161f0110440c0300c03016058080204c168111680c0300c13c16058081304c080200802c0300c1284f018310c4310c45a080200fc2c0304a0681a0c4310741d1308e168200fc3f1f44a2601a17c310c41d130a2 (parts 4 14)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_1 : test18 4 1 0xf81705c1705c1705c1705c170bc1705c1705c170bc1705c170bc2f0bc1705c1704c1304c1704c1304c1705c2200401004010040d004010040d034010040d04c0d034010340d08822088010040108801004010340d00401034130340d0040d0344304c0d0340d03437108220882208822040010040104010004010dc260340d0040d0342604c0d0340d034140982604c0d0340d050140a4290a4220882201c0701c0701c070040101c0701c07004070a42601c0701c07034370982601c0701c0d05014098260980701c0d0501405035008020080200815008020080701c020080701c000000000000054070000000000020050140500000000080200501405014000000802008080050140501c0006808020080d4350d40200802054020080205415008020a40701c07008070a41501c0000000000080981501c000000002008014050140500000020080202001405014070001a0200802020080050141a0681a06808020580781e0780a0280a02802008020280a00802028150280a0080a0581501c0701c07058160300c01c0000000020080300c030070000002008020110140501407000060180602011044050140c03006018060201d08011080050300c06806018080741d0781e0781e078350280a0280a0280a00802028150280a0080a0a4150380a0280a058160d81501c0701c16058160300c030070000002008020110300c03007000160200802011044050140c03006018060203108011080050300c06806018080741d080200802c0300c0681a018310741d074410781e0781e10435078351040a0280a0280a0540a0280202829054150280a0282911c360540e0280a05816058360d83601c0705816058160440c0300c01c000580802008044110300c0300c058160200813020044200140c0304a01806020310c420080200b00c0301a068060c41d0741d168200803f0b00c1281a068310c41d0744c (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_2 : test18 4 2 0x3e0f83e0f82f0bc2f0bc2f1d42f0bc2f04c1304c1304c131180100401004010040d004010040d034010040d10801004010040103401004010340d00401034130340d0040d03442108420040100410004010040d034010040d04c0d034010340d10c130340d0340d050290a42901c0701c07004010040701c010040701c0701c0101c0d10c0701c0701c0d0504310c0701c0703414050020080200802008070080200800000000000001c000000000000014050000000000020050140500000000080200501405014000000802008194020080200802054020080201c070080201c0700000000000001501c00000000000801405014000000002008014050140500000020080206701405014070001a020080201e0280a008020080a008020080a028020080a01c0701c0201c290300700000000000200c0300700000000080200501405014000000601806044050140501c00018060180804411014050300c01806018080741e0781e0280a0280a008020080a028020080a0380a02802028290540701c0701c1f07c0c0300700000000080200c0300c01c000000802008044050140501c00018060180804411014050300c01806018080743f0442c0140c0301a018060201d0741e0781e0781e1040a0280a0280a028020080a0540a02802028290540e0280a0282911c7b0540701c071f01f0d00c0300c01c0000008020080440c0300c01c0013c080200804411014050300c01806018081303f0442c0140c0301a018060201d0743f0fc3f0b00c0301a068061f01d0741d (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_3 : test18 4 3 0xf83e0f83e0f81304c1304c1300401004010040104c010040100401004010040104c010040104c1300401118730040100401004100040100410040010041404c1004c01050140e83a0e80100401040010040104010004010601304013004140506704c1312c1405014008020080200802000000000000000000000000500000000000000501400000000001401405014000000005014008020080200802124020080200000000000004900000000000000501400000000003401405014000000005014014050140500000050140501e008020080200824008020082409002008340440000000000000441100000000000d0050140500000000060180501405014000000601806044050140512c00018060181d0781e078020080209002008020380e008020380e0380e0080e07c1103800000000001f04411038000000007c340140501405000000180601811014050140e000060180607411044050142c13c06018060741d0781e0781e078470900200802090240080209c0e0380e0080e11c490380e0380e07c1f04411038000000007c34044111240e0000013c340d011014050140e000060180615c11044050142c13c06018060741d250110b0050b06d13c060181d0741d (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_4 : test18 4 4 0xf81304c1300401004010040100401004010040104c0100401004010040100401040010040104010004010503a0040100401004100040100410040010041404c1004c01050140080200800000000000000000000000000000005000000000000005014000000000014008020080200802000000000000000000000000500000000000000501400000000001401405014000000005014008020080200802090020080200000000000001100000000000000501400000000000601405014000000001806014050140500000018060181e00802008020080e008020080e038020080e0380000000000000440e000000000007c050140500000000060180501405014000000601806044050140503800018060181d0781e078020080209002008020380e008020380e0380e0080e07c1103800000000001f04411038000000007c340140501405000000180601811014050140e000060180607411044050142c13c06018060741d (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_5 : test18 4 5 0x1182a0a82a1182a0a82a0a82a04010040100402a040100a8460401004010040180401006018040100a8180603a00c0300c0300c1000c0300c100400300c1806c1006c03060300e83a0e80300c030400300c030401000c030601b0401b00c180c01b06c1b12c300c03009024090240907a0400300c030401000c03178480180600c060181b06c0601806018061201b06c060180601806090240900e0380e0380e0380e0380e00c030380e0380e00c0e07c2c0380601806018060b01b0380601806018060b02c06c0e01806018060189009024090241540e0380e0380e0380e0380e0380e038030381f1b40e0380e0381f07c2c0b00e01806018060182c0b01b0380601806018060b02c0b02c038060180601857 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_6 : test18 4 6 0x2a0a82a0a81004010040100a81004010040100a8100402a12c0300c0300c0300c1000c0300c100400300c300e80300c0300c030400300c030401000c030c01b0401b00c300c0240902400c0300c1000c0300c0b02c0300c0b06c0b02c0302c3006c1b02c0b02c300c024090240901f07c1000c0300c100400300c1f0b80b02c0302c1f06c1b02c0b02c1f07c4806c1b02c0b0c01f15c240902409024154240901f07c100400300c1f0b8101b40307c1f1202e02c0b02c1f07c4806c1b02c0b0c01f15c481201b12c0b1b43015c57 (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_7 : test18 4 7 0xa82a0a82a0e82a0a82a0a82a00c0300c0300c0306c0300c0300c0300c0300c0306c0300c0306c1b00c030c03a00c0300c0300c0b00c0300c0b02c0300c0b06c0b02c0302c300e81f07c0300c0308c0300c0302c0b00c0302c1b02c0b00c0b07c1b06c0b02c0b07c1f1543a0e89707c1f08c0300c030b82300c0307c2e02c0b00c0b07c1b06c0b02c0b07c1f1201b06c0b02c3007c57 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_8 : test18 4 8 0xa82a0a82a00c0300c0300c0300c0300c0300c0306c0300c0300c0300c0300c0302c0300c0302c0b00c0302c1f00c0300c0300c0b00c0300c0b02c0300c0b06c0b02c0302c1f0e81f07c0300c0308c0300c0302c0b00c0302c1b02c0b00c0b07c1b06c0b02c0b07c1f (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_9 : test18 4 9 0x2001c0701c1ac1c0701c0701c1ac0b02c0b02c0b02c0b02c0b0b82e0b80b02c0b02c0b02c0b02c0b02c0b02c550b82e0b82e0f40b02c0b02c0b02c0b02c0b0b80b02c0b02c9c (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_10 : test18 4 10 0x1c0701c0706b0701c0701c0702e0b82e0701c0702e0701c0f42e0b82e0b82e0f42e0701c0f42e0b81c0f43d (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_11 : test18 4 11 0x701c0701c0f41c0701c0701c0f43d0f41c0701c1881c0703d (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_12 : test18 4 12 0x701c0701c0f41c0701c0701c (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_13 : test18 4 13 0x1886218862 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness4_14 : test18 4 14 0x95 (parts 4 0)=true := by decide +kernel

theorem first4 (tail : List ℕ) (mem : tail∈parts 5 14) :
    ∃p∈plans18,List.Forall₂ (·≤·) (4::tail) p.1 := by
  change tail∈(List.range 15).flatMap (fun b=>(parts 4 (14-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness4_0 r hr
  · exact test18_sound _ _ _ _ witness4_1 r hr
  · exact test18_sound _ _ _ _ witness4_2 r hr
  · exact test18_sound _ _ _ _ witness4_3 r hr
  · exact test18_sound _ _ _ _ witness4_4 r hr
  · exact test18_sound _ _ _ _ witness4_5 r hr
  · exact test18_sound _ _ _ _ witness4_6 r hr
  · exact test18_sound _ _ _ _ witness4_7 r hr
  · exact test18_sound _ _ _ _ witness4_8 r hr
  · exact test18_sound _ _ _ _ witness4_9 r hr
  · exact test18_sound _ _ _ _ witness4_10 r hr
  · exact test18_sound _ _ _ _ witness4_11 r hr
  · exact test18_sound _ _ _ _ witness4_12 r hr
  · exact test18_sound _ _ _ _ witness4_13 r hr
  · exact test18_sound _ _ _ _ witness4_14 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_0 : test18 5 0 0x984c1304c184cc1304c13063e5be1384cc1305a68f8c18f9a65bd334ce134cd335f8c1175335fa3e8f9334cd6f10040100404cc25094254cc2509425248925f82509492248925be2188440102cf8f4404cd3309425095334cd7e094252489224a20880254809224a109e621884d8362793bc403bc6e3bcef3bcef1ba20094253bd331b8d9364253bc9224a10364d9b40ef9c8928421024c9324e2124c93930d824d153bcef3bcef1b8883bcef3bd151ba20880253be3845515364d90e0380e092456107d0d97d0380e2729c95354d1224c936409324d2214c5314c0f03c0f14c534880f03c0414c6e4892203cef14d1545459164593be380a0280a059164590e0386ac280a028670591650c0e0f83e0280a153449904499024c937dd9024e794892214c5314d2203c0f14c53455224880f3bc534551567122730ef515454566516459165cc515450a0280a19c164596ac38515ab0a0289959c7d059731ab6acf83e02854ec17d99044990642bd89c3b24e2789d4250942509132fd4214c5355d224880f5085345515930190641906491245726713a0641906491245726bd9c0ac5906419024910a0286bcc330c594f0194f09179828799af30cc37d13c4f13c6acf8799e689224308c230990308c2180603099d1806089c2709c6018142508276752218227508536759d9312275dd72e1d7456a12acab06419064912443c0f0ab2ad3a06419244915c83c6bd9c2ac594f0194f09179828300c030cc31b06c1b13c17c5f17c5f300c030cc3a806c1b13c6ac5f17c5f890c030297308c27d8c230a97640c287460181fd6759d180603c0f009d9daec603c0f05099d67570489703c1424a92a4a9705c17075dd775d2a4a92a2acab5c019064912452a0f1af670ab5c1cc065d7246a14aa656be0380e034f13c4f1d746de6798c0300c330e031b06c4f1ab17c5f17d73300c0a80c380d9b1b13c8c63117c5fb062430224 (parts 4 13)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_1 : test18 5 1 0xc1304c13056f304c1304c16996f84e133045d1757e3045d69840100400942509425094252482509425248925bc4010040101c609425095c609425094922497e09425248922496f360d8100401ba3d101c61b825094257186e36425094922486e364d909520248927709324c933609324d92100771b88864a387186e22025096380606e36438094380e092840d9364380e0382495354c9324c9314c5314c0f03c0f14c0f03c04010532200f03c0414c6e1645903e380a0280a059164380e0380a0280a059164590e0383e0280a0284489324df724c937dc5314c5303c0f03c5314e6003c0f010531b9cc7300f51453516651645916545514280a02816459164380e1450a0280a1f416459430383e0f80a02854d127d9120ec3b24d420ec93509135085314c5344c0f03c5314d570641903c19064912453a0641906419244915c82b0ac1906409024280a02830c2b1641906409244280a0bc30cc3165cc066e7244f80a1536bcc2308c218060308600ec2709c601814209c27180605085309d57aec6003cb814c518a8ab06419064192443c0f0ab2ac1906419244910f03c2ac2b1641906409244280a0c030c6c1646c0645f17c5f0a05f300c330c6c1b06c6605f17c5f17cc0300c2308c27d8c230860180c287460180f009c27180603c0f009ebd5c0603c0f014d2a4a9705c1703c0b84a92a4a8ab2ac1906419244910f03c2acab4e819064912452a0f1af80cab165cc065982451b0a0c0300c330c6c1b06c3385f17c5f17cc0300c330d9b1b06c8c63117c5f17d73300c0 (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_2 : test18 5 2 0x985a6985a6ac85d1757e1745d10040100401005d5f840175a61004010040101c65f840175a65f92048120698d810040100401ba3d101c61b8d9365eb7186e364d9481207ac6eac0d8360401006e220407186e22192b1418060380e0380e0181b8d90e0380e03854d53448fc4480f03c0f03c040100403c0f010041b88803c0f010181b8d90e00f0e01220882364d90e0380e082208f8449f7448fcac15703c0f03d5703c0f010041b88803c0f011451ba148500f2b145515e0364d90e0380e082209e0978d9430380e0f8208f854d120ec3b0ec3b855130ee1555c0f03c0f8547a44c0f03c045c86e4e93a03d45515455c82b0ad3a02409025725c82b0ad3a0e009024825c8bc9782b4e90c0e0093e0f854cbc449604483b09c277dc3b09c2744eae8542709d1303c0f2e02755cab18c0f2e0b80f03c2acab18d452e1450f03c0ac2b4e998024095c83c0f06c0ac6c1b0380264d5c83c2f25e1b06c1b06c660f83e24d54e8c7d9f6449f65821d3c03b09c273c0f03c02709d133c0f03c02755dc17040f2e0b88aa2a2acab18c892e0fa0f03c2acab4ead2515455c83c0f0ab0ad3a661980251b46c3ca325e1b06c1b06c3391b46d735cd73b899b1b06c1b0ce8c4f8935735ce8c (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_3 : test18 5 3 0x9845d1745d4445d175111745d8f511ac9111745d4812017520360d8360d8361568f4d8175eb77520481207acd8360d8220d8558883601806088649eb06018221dd48120062e13f0d8360040100422004010042216701004060880b42d010182090c4302d43082208827dcfc55cd82d1576480401004221920100455c88850ac0101855e148502d2b082208828510c4310c78482209e00ec3b0ec3b0ed5744c3b8547a44d92010041e8884e93a0125f55c2b0ac0902409025e00ac2b4e80902409208bc0ac2b4310c02409209442f16009c270ec2709d130ec2709d132e0b809c2718c6318c0409c3c4686318cb82e03c0f02b0ac63024090243c0f02b0ad3a66009024820f03c5942b4e90c66009935440f0bc875605803b09c277dc3b09c2744eae8542709d13704b82e02755dc118c632e0b80f03c4e93a18e842e0fa0f03c0ac2b4e9980240946c3c0f1650ad3a338ce0251b46c3c2f19b66d9b66cce3391b46d735cd73 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_4 : test18 5 4 0x1745d1745d4445d175111745d55911559111745d774a6175eb6488855888060182219206018221927ac18060fc010040100401088010040102d0b404010182202d0b404060823f0b42d0040100422004010042216701004060880b42d010182090c4302d43082208820ec3b0ec3b0ec7a44c040100422192010041e82b02409010090242b0ac0902409024820ac2b4300902409208bc0ec3b0ec3b0edce2e03b2e07a18c23010041e86318c63010b88a82b0ac0902409025e00ac2b1400902409208bc0ac2b4310c02409209442f1600ec3b0ec3b739130edce875132e0b82e07a18c6318c042e0fa7046318cb82e0fa8a82b0ac63024090251b46c2b0acce338090248246cbc5942b66cce3380946d1b5ccbc (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_5 : test18 5 5 0x111445119f11144556445dd559560601844418061dd77418060fc3f1563f0180602d0b4180602d0b42d060182d0b42d0fc2d15659d67060180b42d0b418062890b42d78418780fc2d07a3f0b41ea8997e5f1e8e259de106018a242d0b445060bc6f1bc0b5e1115442f1603f1603f0b41e82308c631e86308c6397c7a18c6318de1061e0594630b5e1115ad2f1656f063ae995511442f160581603f16061dc1705ce1e86308c633e87a18c6318cfa3e8fa7046318de13e8fa7816533863338ce339ad2f165ae8ce338ce33944510bc (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_6 : test18 5 6 0x9f1567755655880201dd201565596733c2d0b42d0b42d0b63f2d0b42d1672d1560b42d0b5810b42d0b5816047a2d07ab70b41e8e259d811e82d0b42d114456f02d0b44511544738b41e82308c7a08c237387a38823465811e9190b42d114456b5654642d6544551144739ce73a0d2d07a08c233e87a778233e8fa1e919465193e8fa3e9654642da10453e9ad595bc46684654fa51144 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_7 : test18 5 7 0x9f0802008059c80201672023f2d0b42d1672018159d67605812d0b42d0e22d18138845114453896711445114b408c2308c23ab42308cb1604e208c45114454651946445115ad834b42d02308d5e08c23ab55e38823465816051946519114456b5bc46519654456b5ad (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_8 : test18 5 8 0x2008020080858802023f2023f858e28584511445388451144508c2308c2308cb108c231144538823114451160d08c2308c235782308cb1578e208c45114456f1bc65445115ad (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_9 : test18 5 9 0x8020080200e22008038880ae6162c4b1388802c4e2520b16555e8355e388b12c4e2974b1578e26559565595 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_10 : test18 5 10 0x85a16521482c4b12c5482c4b1578b12c65d2c4b1b99482c55e (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_11 : test18 5 11 0x520b12c4b12c4b12c5482c4b1 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_12 : test18 5 12 0x5225d52148 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness5_13 : test18 5 13 0x25d (parts 4 0)=true := by decide +kernel

theorem first5 (tail : List ℕ) (mem : tail∈parts 5 13) :
    ∃p∈plans18,List.Forall₂ (·≤·) (5::tail) p.1 := by
  change tail∈(List.range 14).flatMap (fun b=>(parts 4 (13-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness5_0 r hr
  · exact test18_sound _ _ _ _ witness5_1 r hr
  · exact test18_sound _ _ _ _ witness5_2 r hr
  · exact test18_sound _ _ _ _ witness5_3 r hr
  · exact test18_sound _ _ _ _ witness5_4 r hr
  · exact test18_sound _ _ _ _ witness5_5 r hr
  · exact test18_sound _ _ _ _ witness5_6 r hr
  · exact test18_sound _ _ _ _ witness5_7 r hr
  · exact test18_sound _ _ _ _ witness5_8 r hr
  · exact test18_sound _ _ _ _ witness5_9 r hr
  · exact test18_sound _ _ _ _ witness5_10 r hr
  · exact test18_sound _ _ _ _ witness5_11 r hr
  · exact test18_sound _ _ _ _ witness5_12 r hr
  · exact test18_sound _ _ _ _ witness5_13 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_0 : test18 6 0 0xc1304c13056f304c1304c1699334cd333045d1757e3045d4cc40100400942509425094252482509425248925bc401004010133094250953309425094922497e09425248922496f360d8100401b8ef100ef1b825094253bc6e36425094922486e364d9094ef248927709324c933609324cef100771b8883bcef3bc6e22025094ef0606e36438094380e092454d9364380e0382491554c9324c9314c5314c0f03c0f14c0f03c04010532200f03c0414c6e1645903cef0a0280a059164380e0380a0280a059164590e0383e0280a0284489324d9024c934885314c5303c0f03c5314d2203c0f010531b9224880f3bc534551516459164ef784280a02816459164380e1ab0a0280a19c16459430383e0f80a02854d12641120ec3b24d420ec93508bf2fc5314c5344c0f03c5314d150641903c19064912459c0641906419244915c82b0ac1906409024280a02830c2b1641906409244280a0bc30cc31653c0653c244f80a1536bcc2308c218060308600ec2709c601814209c27180605085309d574886003cb814c51454ab06419064192443c0f0ab2ac1906419244910f03c2ac2b1641906409244280a0c030c6c1646c0645f17c5f0a05f300c330c6c1b06c4f05f17c5f17cc0300c2308c2640c230860180c267460180f009c27180603c0f009d9d488603c0f014d2a4a970489703c0b84a9154a8ab2ac1906419244910f03c2acab5c019064912452a0f1af670ab1653c0653c2451b0a0c0300c330c6c1b06c3385f17c5f17cc0300c330d9b1b06c4f1ab17c5f17d73300c0 (parts 4 12)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_1 : test18 6 1 0x304c1304c15bc5d174c11745d100250942509425094250949210040100250942509425094920942509492248d810040100401b825094251b825094252486e36425094922486e24c9324c401006e220401dc6e094250941806038094250e0181b8d90e0250e0382495324c5314c0f03c0f03c040100403c0f0100414c5903c0f010180a0590e00f0e0120a028164590e0380e0280a02824c9324c5314c5303c0f03c5303c0f0100414c8803c0f010531b8591640f2b0280a028164590e0380e0280a02816459164380e0f80a0280a1120ec3b0ec3b24d130ec5314c0f03c0f14c530640f03c040646e0641903c19064912442b0641902409024280a02b0ac1906409024280a02830c2b1641906409244280a0bc308601803b09c271803b09c271806014c2709c6003c0f14c27144190640f064190f03c2ac1906419064910f03c0ac2b06419024090a0280a06c0ac59064190245f0a02817cc31b0591b01917c5f17c2817cc0308c230860180c21803b09c27180603c02709c60180f014c274a9701800f2e0531452a2ac1906419064910f03c2acab06419064912443c0f0ab0ac5906419024910a028300c31b0591b01917c5f17c2817cc030cc31b06c1b0ce17c5f17c5f300c0 (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_2 : test18 6 2 0x6985d1745d10040100401005d10040100401005d480401752010040100401006e364401746e364d9481201b8d810040100401b88810018060380e038060180e0380e0380606e3f00f03c040100403c040100403c0f010040603803c0f010121b8d90e00f0e01220882448fc4480f03c0f03c040100403c0f010041b88803c0f010181b8d90e00f0e01220882364d90e0380e082208f80ec3b0ec3b0ed5703c0f03c7a03c0f010041b88803c0f011721b82b0ac0902409025720ac2b0e00902409208bc0ac2b4303802409208f82f11209c270ec2709d130ec2709c0f03c0f09c2718c0f03c0409c3c2ac6303cb82e03c0f02b0ac63024090243c0f02b0ac6c0e009024820f03c1b02b1b06c0e0093e0f80f0bc449604483b09c273c03b09c273c0f03c02709d1303c0f2e02755cab18c0f224b80f03c2acab18c892e0fa0f03c0ac2b661980240946c3c0f06c0ac6c1b0380251b46c3c2f19b1b06c1b06c338f83e17354d73 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_3 : test18 6 3 0x1745d1745d4445d175111745d360d8360d81745d480a617520360883608806018220d8060182212048018060d8010040100401088010040102d0b404010182202d0b404060823f0b42d004010042200401004220ac01004060880b42d010182090c4302d2b082208820ec3b0ec3b0ec7a44c040100422192010041e82b02409010090242b0ac0902409024820ac2b4300902409208bc09c2709c3b09c272e03b09c2718c230100409c6318c63010270f02b0ac09024090243c0ac2b14009024090f03c0ac2b4310c024092083c0f16009c270ec2709d130ec2709d132e0b809c2718c6318c0409c3c4686318cb82e03c0f02b0ac63024090243c0f02b0acce33809024820f03c5942b66cce3380946d1b0f0bc (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_4 : test18 6 4 0x5d1745d175111745d2985d17488060182201806088298180600401004010040102d010040102d0b404010182d004010040100422004010040b42d01004060880b42d010182083b0ec3b0100401088010040100902404010090ac0902404024090ac2b02409024092083b0ec3b0ec3b1e823010040106308c040107a0ac0902404024090ac2b02409024092082b0ac5002409024822f03b0ec3b0ec3b61cb80ecb81e86308c040107a18c6318c042e0fa0ac2b024090240946c2b0ac5002409024822f02b0acce338090248246cbc (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_5 : test18 6 5 0x44511445560601806111060183f0180602d060180b42d060182d0b42d0fc060180b42d060180b42d0b4180607a2d07a3f0b41e8e259c180602d0b42d060186f02d0b445060bc3f0b41e82308c6308c2318c7a18c2318c18060630b42d114182f16518c2d65445510bc580fc580fc2d07a08c2318c7a18c2318cfa1e86318c633e8183e8ce18c2d33845338bc594ce18cce338ce510bc (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_6 : test18 6 6 0x558802008033c2d0b42d0b42d2d0b42d02d0b42d0b42d0b5811e8b41e8e22d07a0b42d0b4450b42d0b4451147a08c2308c231e82308cb11e82d08c2d114454642d0b44511544834b41e82308c7a08c233e87a388233e8fa1e9190b42d114453e9654642d654453e944 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_7 : test18 6 7 0x20080200802d08020167201812d0b42d04511445388451144508c2308c2308cb108c23114453882311445114b408c2308c235782308cb1578e208c45114454651946445115ad (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_8 : test18 6 8 0x8020080200e211445114451142308c2308c231142308c451142308c2308c232c42308c45114e208c4511445 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_9 : test18 6 9 0x20080200802c480200e2200b1578b12c4e2200b1389482c55e (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_10 : test18 6 10 0x520b12c4b12c4b12c5482c4b1 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_11 : test18 6 11 0x2c4b12c4b1 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness6_12 : test18 6 12 0x148 (parts 4 0)=true := by decide +kernel

theorem first6 (tail : List ℕ) (mem : tail∈parts 5 12) :
    ∃p∈plans18,List.Forall₂ (·≤·) (6::tail) p.1 := by
  change tail∈(List.range 13).flatMap (fun b=>(parts 4 (12-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness6_0 r hr
  · exact test18_sound _ _ _ _ witness6_1 r hr
  · exact test18_sound _ _ _ _ witness6_2 r hr
  · exact test18_sound _ _ _ _ witness6_3 r hr
  · exact test18_sound _ _ _ _ witness6_4 r hr
  · exact test18_sound _ _ _ _ witness6_5 r hr
  · exact test18_sound _ _ _ _ witness6_6 r hr
  · exact test18_sound _ _ _ _ witness6_7 r hr
  · exact test18_sound _ _ _ _ witness6_8 r hr
  · exact test18_sound _ _ _ _ witness6_9 r hr
  · exact test18_sound _ _ _ _ witness6_10 r hr
  · exact test18_sound _ _ _ _ witness6_11 r hr
  · exact test18_sound _ _ _ _ witness6_12 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_0 : test18 7 0 0x304c1304c14cc5d174c11745d1002509425094250942509492100401002509425094250949209425094922496f10040100401b825094251b825094252486e5f825094922486e24c9324c401006e220401dc6e094250941806038094250e0181b9f40e0250e0382491524c5314c0f03c0f03c040100403c0f0100414c5903c0f010180a0590e00f0e0120a028164590e0380e0280a02824c9324c5314c5303c0f03c5303c0f0100414c8803c0f010531b8591640f2b0280a028164590e0380e0280a02816459164380e0f80a0280a1120ec3b0ec3b24cbf0ec5314c0f03c0f14c530640f03c040646e0641903c19064912442b0641902409024280a02b0ac1906409024280a02830c2b1641906409244280a0bc308601803b09c271803b09c271806014c2709c6003c0f14c27144190640f064190f03c2ac1906419064910f03c0ac2b06419024090a0280a06c0ac59064190245f0a02817cc31b0591b01917c5f17c2817cc0308c230860180c21803b09c27180603c02709c60180f014c274a9221800f2e053145152ac1906419064910f03c2acab06419064912443c0f0ab0ac5906419024910a028300c31b0591b01917c5f17c2817cc030cc31b06c1b0ce17c5f17c5f300c0 (parts 4 11)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_1 : test18 7 1 0x3045d1745d0942509425094251002509425094250942509492100401002509425094250946e09425094921b89310040100401b825094180602509425060180e025094380606e14c0f03c040100403c040100403c0f010040603803c0f010120a0590e00f0e0120a02824c5314c0f03c0f03c040100403c0f0100414c5903c0f010180a0590e00f0e0120a028164590e0380e0280a0280ec3b0ec3b0ec5303c0f03c5303c0f010040641903c0f010191b8190640902409024280ac1906409024090a0280ac2b06419024090a0280a06009c270ec2709c600ec2709c0f03c0f09c270640f03c040643c0641903c190643c0f02b0641902409024280a02b0ac1906409024280a0281b02b164190640917c280a05f308601803b09c271803b09c271806014c2709c6003c0f14c27144190640f064190f03c2ac1906419064910f03c0ac2b06419024090a0280a06c0ac59064190245f0a02817cc31b0591b01917c5f17c2817cc0 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_2 : test18 7 2 0x174401004010040100401005d10040100401005d5f8401746e1004010040060180e038060180e0380e0180600f01004010040100f010040100f03c04010120e00f03c040486e3f00f03c040100403c040100403c0f010040603803c0f010121b90c0e00f0e012208820ec3b0ec0f03c0f03c040100403c0f010041b82b02409010090242b0ac0902409024820ac2b0e00902409208bc09c2709c3b09c2703c0f03c2703c0f0100409c6303c0f010270f02b0ac09024090243c0ac2b0e009024090f03c0ac2b1b038024092083c0f11209c270ec2709cf00ec2709c0f03c0f09c2718c0f03c0409c3c2ac6303c892e03c0f02b0ac63024090243c0f02b0ac6c0e009024820f03c1b02b1b06c0e0093e0f80f0bc (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_3 : test18 7 3 0x5d1745d175111745d2985d17488060182201806088298180600401004010040102d010040102d0b404010183f004010040100422004010040b42d01004060880b42d010182083b0ec3b0100401088010040100902404010090ac0902404024090ac2b02409024092082709c270ec2709c23010040106308c04010270ac0902404024090ac2b02409024090f02b0ac50024090243c0f02709c270ec2709cb80ec2709c6308c040102718c6318c0409c3c0ac2b02409024090f02b0ac50024090243c0f02b0acce33809024820f03c (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_4 : test18 7 4 0x1745d1745d0601806088060180100401004010040b404010040100401004010040b404010040b42d010040603b010040100401009010040100902404010090ac0902404024090ec3b0ec040100408c040100402409010040242b02409010090242b0ac0902409024820ec3b0ec3b0ec7a08c040100418c23010041e82b02409010090242b0ac0902409024820ac2b1400902409208bc (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_5 : test18 7 5 0x4441806018060180602d060183f0180602d060180b42d060181e8fc1e8e2060180b42d060180b42d0b4180607a08c2308c2318c2308c180602d08c2d0601818c2d0b445060bc3f0fc1e82308c6308c2318c7a18c2318c18060630b42d114182f0ce18c2d33845338bc (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_6 : test18 7 6 0x2002d0b42d33c2d0b42d0b42d1e8e21e82d0b42d0b42d0b44508c2308c2308c7a08c230b4450b4230b4451147a08c2308c231e82308cfa1e82d08c2d114455942d0b445114fa (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_7 : test18 7 7 0x8020080200e211445114451142308c2308c231142308c451142308c2308c235782308c45114e208c4511445 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_8 : test18 7 8 0x200451144508c2308c2308c4508c2308c2308c4508c2311445 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_9 : test18 7 9 0x200802008038880200e22015e (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_10 : test18 7 10 0x5215e52148 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness7_11 : test18 7 11 0x148 (parts 4 0)=true := by decide +kernel

theorem first7 (tail : List ℕ) (mem : tail∈parts 5 11) :
    ∃p∈plans18,List.Forall₂ (·≤·) (7::tail) p.1 := by
  change tail∈(List.range 12).flatMap (fun b=>(parts 4 (11-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness7_0 r hr
  · exact test18_sound _ _ _ _ witness7_1 r hr
  · exact test18_sound _ _ _ _ witness7_2 r hr
  · exact test18_sound _ _ _ _ witness7_3 r hr
  · exact test18_sound _ _ _ _ witness7_4 r hr
  · exact test18_sound _ _ _ _ witness7_5 r hr
  · exact test18_sound _ _ _ _ witness7_6 r hr
  · exact test18_sound _ _ _ _ witness7_7 r hr
  · exact test18_sound _ _ _ _ witness7_8 r hr
  · exact test18_sound _ _ _ _ witness7_9 r hr
  · exact test18_sound _ _ _ _ witness7_10 r hr
  · exact test18_sound _ _ _ _ witness7_11 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_0 : test18 8 0 0x3045d1745d0942509425094251002509425094250942509492100401002509425094250946e09425094921b89310040100401b825094180602509425060180e025094380606e14c0f03c040100403c040100403c0f010040603803c0f010120a0590e00f0e0120a02824c5314c0f03c0f03c040100403c0f0100414c5903c0f010180a0590e00f0e0120a028164590e0380e0280a0280ec3b0ec3b0ec5303c0f03c5303c0f010040641903c0f010191b8190640902409024280ac1906409024090a0280ac2b06419024090a0280a06009c270ec2709c600ec2709c0f03c0f09c270640f03c040643c0641903c190643c0f02b0641902409024280a02b0ac1906409024280a0281b02b164190640917c280a05f308601803b09c271803b09c271806014c2709c6003c0f14c27144190640f064190f03c2ac1906419064910f03c0ac2b06419024090a0280a06c0ac59064190245f0a02817cc31b0591b01917c5f17c2817cc0 (parts 4 10)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_1 : test18 8 1 0x1742509425094250942509425100250942509425094250946e100401002506018094250601809425094180600f01004010040100f010040100f03c04010120e00f03c040482814c0f03c040100403c040100403c0f010040603803c0f010120a0590e00f0e0120a0280ec3b0ec0f03c0f03c040100403c0f01004064190240901009024190640902409024280ac1906409024090a02809c2709c3b09c2703c0f03c2703c0f010040641903c0f010190f0190640902409024280ac1906409024090a0280ac2b06419024090a0280a06009c270ec2709c600ec2709c0f03c0f09c270640f03c040643c0641903c190643c0f02b0641902409024280a02b0ac1906409024280a0281b02b164190640917c280a05f (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_2 : test18 8 2 0x401004010040100401004017440060180e018060380e0180600401004010040100f010040100f03c040101203c04010040100403c040100403c0f010040483803c0f010121b83b03c0f010040100f010040100902404010090ac0902404024090ac2b02409024092082709c2703c0f03c0f010040100f03c04010270ac0902404024090ac2b02409024090f02b0ac38024090243c0f02709c270ec2709c0f03c0f09c0f03c040102718c0f03c0409c3c0ac2b02409024090f02b0ac38024090243c0f02b0ac6c0e009024820f03c (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_3 : test18 8 3 0x1745d1745d0601806088060180100401004010040b404010040100401004010040b404010040b42d010040603b010040100401009010040100902404010090ac09024040240909c2709c040100408c040100402409010040242b02409010090242b0ac09024090243c09c2709c3b09c2708c040100418c230100409c2b02409010090242b0ac09024090243c0ac2b14009024090f03c (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_4 : test18 8 4 0x17418060180100401004010040100401004010040b40401004010040100401004024040100402409010040243b010040100401009010040100902404010090ac0902404024090ec3b0ec040100408c040100402409010040242b02409010090242b0ac090240902482 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_5 : test18 8 5 0x601806018060180602d060181e8180602d060180b42d0601808c2308c230601808c23060180b4230b4180607a08c2308c2318c2308c180602d08c2d0601818c2d0b445060bc (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_6 : test18 8 6 0x2d0b42d0b47a0b42d0b42d0b42308c2308c230b42308c2d1142308c2308c231e82308c2d1142d08c2d11445 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_7 : test18 8 7 0x200451144508c2308c2308c4508c2308c2308c4508c2311445 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_8 : test18 8 8 0x1142308c2308c2308c2308c45 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_9 : test18 8 9 0x2008020080 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness8_10 : test18 8 10 0x148 (parts 4 0)=true := by decide +kernel

theorem first8 (tail : List ℕ) (mem : tail∈parts 5 10) :
    ∃p∈plans18,List.Forall₂ (·≤·) (8::tail) p.1 := by
  change tail∈(List.range 11).flatMap (fun b=>(parts 4 (10-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness8_0 r hr
  · exact test18_sound _ _ _ _ witness8_1 r hr
  · exact test18_sound _ _ _ _ witness8_2 r hr
  · exact test18_sound _ _ _ _ witness8_3 r hr
  · exact test18_sound _ _ _ _ witness8_4 r hr
  · exact test18_sound _ _ _ _ witness8_5 r hr
  · exact test18_sound _ _ _ _ witness8_6 r hr
  · exact test18_sound _ _ _ _ witness8_7 r hr
  · exact test18_sound _ _ _ _ witness8_8 r hr
  · exact test18_sound _ _ _ _ witness8_9 r hr
  · exact test18_sound _ _ _ _ witness8_10 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_0 : test18 9 0 0xaa50a4290a83d0a4290a42aa983e9a5b50a4296d8aca68ad6d1dc771de9a1dc775990a1dd6d59a2b8ae2b5b53e1dc774f8771dc320c8325b4320c81204812598320c8120496d7253e7253e1dc77982401ddc90c8320c8ac5b5660c832048125b61f87c322b012a35dcb78bf2fcbf2fdc92fc211ddc92fcbf90240492600c8322b1435b4c4310322b01235244310c487cd4350d4a364439ce739cbf2fdc92fcbf144512fcbf900511451a2fd5b56c511451a56c322b15b145b8310c4140d4350d4318c6310c487d5b350d46e0c6319fd39ce77f4e77f4bf2fdfd724bf2fdfd144518288922489144514695b2248956c516e26f9bd5b2255b6e1b86e0c43121f56cd43518f318c69bcc47cdf356cd4a35b831a44 (parts 4 9)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_1 : test18 9 1 0x10a4290a42a0f4290a298a6770771dc77428771dd6629877770771dc770c8320c83204812048320c812048124f8771dd3e1dc770c8320c8ac0c83204812049660c83204812771c94f9c9084211de6008477490320c8322b124310320c812048d4310c40c8ac048d4770e739ce74f8511460a084511451a829b814451468320c8ac14451310500c8ac04851318c431050350d4350c6318e739ce7a20e761e0a8285114489224891445146889224891445146a0a0c8896e0516e0c431050224d4350c6318c4311f37ccd43518f318c6 (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_2 : test18 9 2 0x83e0f298a683d666eca6299bb4f93e33c120481259812048124f93ea18ac2b0ac2b01204812598ac048120493e0842108421490ac084ac2b1662b01204812599552b01204a0e39ce739c210862c468218b124468ac2b06f1bc5014050048123191a140502b012318c639ce739d3e39d87224212248922489224894911a224892246faf11a1405022412318c67cdf314089ab18f318c6 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_3 : test18 9 3 0x299bb298a633dbb33ca6299bba18ac2b0ac2b0ac2b0a62b0ac0842108421084ac2b0212b0ac554ac2b0ac4922c0842108421490ac0846f1bc50140501bc6f14050140ac1beac61e2c61c2108587468218b124468ac2b06f1bc50140502b06f63d1a140502b18f63d8f (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_4 : test18 9 4 0x298cf298a633dbb33ca6299bb084210842108524554215552408421084210846f140211406f140501406f1bd870842108421491de0846f1bc50140501bc6f140501418f1bd8f (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_5 : test18 9 5 0xcf33e5233ccf948cf55555556861bc6f3f86f1bd553f86f1bd87779877786f1bdde3f86f1bd55555551bc6f (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_6 : test18 9 6 0x33ccf948cf33cfe33cfe3f9ae779de33cfe3f9ae778fe6ba98 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_7 : test18 9 7 0x948fe3f8fea60fe3f8fe3f9ae (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_8 : test18 9 8 0x6b9ae6b9ae (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness9_9 : test18 9 9 0x2b9 (parts 4 0)=true := by decide +kernel

theorem first9 (tail : List ℕ) (mem : tail∈parts 5 9) :
    ∃p∈plans18,List.Forall₂ (·≤·) (9::tail) p.1 := by
  change tail∈(List.range 10).flatMap (fun b=>(parts 4 (9-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness9_0 r hr
  · exact test18_sound _ _ _ _ witness9_1 r hr
  · exact test18_sound _ _ _ _ witness9_2 r hr
  · exact test18_sound _ _ _ _ witness9_3 r hr
  · exact test18_sound _ _ _ _ witness9_4 r hr
  · exact test18_sound _ _ _ _ witness9_5 r hr
  · exact test18_sound _ _ _ _ witness9_6 r hr
  · exact test18_sound _ _ _ _ witness9_7 r hr
  · exact test18_sound _ _ _ _ witness9_8 r hr
  · exact test18_sound _ _ _ _ witness9_9 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_0 : test18 10 0 0x10a4290a4296d4290a298a65b4771dc77428771dd66298775b4771dc770c8320c83204812048320c812048124f8771dd3e1dc770c8320c96d0c83204812049660c832048125b4bf2fcbf084211dcbf08477490320c83250d24310320c812048d4310c40c8d4048d4770e72fcbf2fc51144bf08451144bf2fd5b14451468320c95b14451310500c8d404851318c431050350d4350c6318e739ce72fcbf61cbf2fc511448922489144514688922489144514695b0c88956c51910c431050224d4350c6318c4311f356cd43518f318c6 (parts 4 8)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_1 : test18 10 1 0x4290a298a61dc771dca61dc771dc320c812048120c812048121dc771dc320c8320c812048120c832048120493e08421084211dc3208432490320c81204812310320c812048d439c51144210845146821144510c8320c851144500c83204812144c41403235012144c639ce739d3e14451224211445122489224511451a0c83222451144c41403222412144c6310c414089350d4318c6 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_2 : test18 10 2 0x29966298a633c1204812048124f93e33c1204812598120481208421084210852459812048125555504812048e708421084214911a0846f1bc5014012048121405014012048c639ce739c21084892242122489224892246f1bc5014050048123191a1405022412318c6 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_3 : test18 10 3 0x298cf298a633dbb33ca6299bb084210842108524554215552408421084210846f140211406f140501406f1bd8708421084214911a0846f1bc50140501bc6f140501418f1bd8f (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_4 : test18 10 4 0xa633ca629821084210842149021084210842114050084501bc2108421084211bc50084501bc50140501bc6f (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_5 : test18 10 5 0x33ccf554cf1bc6f1bcfe1bc6f61c6f1bcfe1bc6f554fe1bc6f (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_6 : test18 10 6 0x33ccf3f8cf33cfe33cfe3f9ae (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_7 : test18 10 7 0x3f8fe3f8fe (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness10_8 : test18 10 8 0x1ae (parts 4 0)=true := by decide +kernel

theorem first10 (tail : List ℕ) (mem : tail∈parts 5 8) :
    ∃p∈plans18,List.Forall₂ (·≤·) (10::tail) p.1 := by
  change tail∈(List.range 9).flatMap (fun b=>(parts 4 (8-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness10_0 r hr
  · exact test18_sound _ _ _ _ witness10_1 r hr
  · exact test18_sound _ _ _ _ witness10_2 r hr
  · exact test18_sound _ _ _ _ witness10_3 r hr
  · exact test18_sound _ _ _ _ witness10_4 r hr
  · exact test18_sound _ _ _ _ witness10_5 r hr
  · exact test18_sound _ _ _ _ witness10_6 r hr
  · exact test18_sound _ _ _ _ witness10_7 r hr
  · exact test18_sound _ _ _ _ witness10_8 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_0 : test18 11 0 0x4290a298a61dc771dca61dc771dc320c812048120c812048121dc771dc320c8320c812048120c83204812048bf08421084211dc3208432490320c81204812310320c812048d42fc5114421084512fc21144510c8320c851144500c83204812144c41403235012144c639cbf2fcbf14451224211445122489224511455b0c83222451144c41403222412144c6310c414089350d4318c6 (parts 4 7)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_1 : test18 11 1 0x298771dc770c81204812048121dc320c812048120c812048120842108421084320c812048120c832048120485108421084211443208432144320c81204812140320c8120485139c51144210845122421144510c8320c851144500c83204812144c41403222412144c6 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_2 : test18 11 2 0x298120481233c120481204812084210841204812554120481208421084210846f14012048121405004812048e70842108421224890846f1bc5014012048121405014012048c6 (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_3 : test18 11 3 0xa633ca629821084210842149021084210842114050084501bc2108421084211bc50084501bc50140501bc6f (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_4 : test18 11 4 0x2982108421084210842108450084210842108450140211406f (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_5 : test18 11 5 0x33c6f1bc6f1bc6f1bcfe1bc6f (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_6 : test18 11 6 0x33ccf3f8cf (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness11_7 : test18 11 7 0xfe (parts 4 0)=true := by decide +kernel

theorem first11 (tail : List ℕ) (mem : tail∈parts 5 7) :
    ∃p∈plans18,List.Forall₂ (·≤·) (11::tail) p.1 := by
  change tail∈(List.range 8).flatMap (fun b=>(parts 4 (7-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness11_0 r hr
  · exact test18_sound _ _ _ _ witness11_1 r hr
  · exact test18_sound _ _ _ _ witness11_2 r hr
  · exact test18_sound _ _ _ _ witness11_3 r hr
  · exact test18_sound _ _ _ _ witness11_4 r hr
  · exact test18_sound _ _ _ _ witness11_5 r hr
  · exact test18_sound _ _ _ _ witness11_6 r hr
  · exact test18_sound _ _ _ _ witness11_7 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_0 : test18 12 0 0x298771dc770c81204812048121dc320c812048120c812048120842108421084320c812048120c832048120485108421084211443208432144320c81204812140320c812048512fc51144210845122421144510c8320c851144500c83204812144c41403222412144c6 (parts 4 6)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_1 : test18 12 1 0x1dc12048120c81204812048120842108412048120c812048120842108421084320c812048120c832048120485108421084211443208432144320c81204812140320c81204851 (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_2 : test18 12 2 0x120481204821048120481204821084210481204850048120482108421084211bc5004812048501401204812 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_3 : test18 12 3 0x2982108421084210842108450084210842108450140211406f (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_4 : test18 12 4 0x842108421084210842108450 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_5 : test18 12 5 0x1bc6f1bc6f (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness12_6 : test18 12 6 0xcf (parts 4 0)=true := by decide +kernel

theorem first12 (tail : List ℕ) (mem : tail∈parts 5 6) :
    ∃p∈plans18,List.Forall₂ (·≤·) (12::tail) p.1 := by
  change tail∈(List.range 7).flatMap (fun b=>(parts 4 (6-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness12_0 r hr
  · exact test18_sound _ _ _ _ witness12_1 r hr
  · exact test18_sound _ _ _ _ witness12_2 r hr
  · exact test18_sound _ _ _ _ witness12_3 r hr
  · exact test18_sound _ _ _ _ witness12_4 r hr
  · exact test18_sound _ _ _ _ witness12_5 r hr
  · exact test18_sound _ _ _ _ witness12_6 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_0 : test18 13 0 0xaacaa2a8aaa64aa2a8aa2aa997b14350caa2a943aacaa50d43384e138521384e1484aa1d9438b5218b54350e88384e1a20e138521484e150e2d4862d50d438b5946519450e0e (parts 4 5)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_1 : test18 13 1 0xaa2a8aa2a9ec2a8aa2a8aa838e1384e12a8761d9212a876838e1384e1484e1385212a876af194485946520e (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_2 : test18 13 2 0xa29eca2a0e484761d9211d8767b121485211d876485211d994 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_3 : test18 13 3 0x7b0761d8767b0761dad11d876 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_4 : test18 13 4 0x1d8761d876 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness13_5 : test18 13 5 0x28a (parts 4 0)=true := by decide +kernel

theorem first13 (tail : List ℕ) (mem : tail∈parts 5 5) :
    ∃p∈plans18,List.Forall₂ (·≤·) (13::tail) p.1 := by
  change tail∈(List.range 6).flatMap (fun b=>(parts 4 (5-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness13_0 r hr
  · exact test18_sound _ _ _ _ witness13_1 r hr
  · exact test18_sound _ _ _ _ witness13_2 r hr
  · exact test18_sound _ _ _ _ witness13_3 r hr
  · exact test18_sound _ _ _ _ witness13_4 r hr
  · exact test18_sound _ _ _ _ witness13_5 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_0 : test18 14 0 0xaa2a8aa2a9432a8aa2a8aa50ce1384e12a8761d9212a87650ce1384e1484e1385212a87650d944859450d43 (parts 4 4)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_1 : test18 14 1 0x2a8aa2a8aa384761d8aa1d876384e1384aa1d876484aa1d994 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_2 : test18 14 2 0x7b0761d876484761d9211d876 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_3 : test18 14 3 0x1d8761d876 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness14_4 : test18 14 4 0x76 (parts 4 0)=true := by decide +kernel

theorem first14 (tail : List ℕ) (mem : tail∈parts 5 4) :
    ∃p∈plans18,List.Forall₂ (·≤·) (14::tail) p.1 := by
  change tail∈(List.range 5).flatMap (fun b=>(parts 4 (4-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness14_0 r hr
  · exact test18_sound _ _ _ _ witness14_1 r hr
  · exact test18_sound _ _ _ _ witness14_2 r hr
  · exact test18_sound _ _ _ _ witness14_3 r hr
  · exact test18_sound _ _ _ _ witness14_4 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness15_0 : test18 15 0 0x2a8aa2a8aa384761d8aa1d876384e1384aa1d876650aa1d994 (parts 4 3)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness15_1 : test18 15 1 0x2a8761d876384761d8aa1d876 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness15_2 : test18 15 2 0x1d8761d876 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness15_3 : test18 15 3 0x76 (parts 4 0)=true := by decide +kernel

theorem first15 (tail : List ℕ) (mem : tail∈parts 5 3) :
    ∃p∈plans18,List.Forall₂ (·≤·) (15::tail) p.1 := by
  change tail∈(List.range 4).flatMap (fun b=>(parts 4 (3-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness15_0 r hr
  · exact test18_sound _ _ _ _ witness15_1 r hr
  · exact test18_sound _ _ _ _ witness15_2 r hr
  · exact test18_sound _ _ _ _ witness15_3 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness16_0 : test18 16 0 0x2a8761d876384761d8aa1d876 (parts 4 2)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness16_1 : test18 16 1 0x1d8761d876 (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness16_2 : test18 16 2 0x76 (parts 4 0)=true := by decide +kernel

theorem first16 (tail : List ℕ) (mem : tail∈parts 5 2) :
    ∃p∈plans18,List.Forall₂ (·≤·) (16::tail) p.1 := by
  change tail∈(List.range 3).flatMap (fun b=>(parts 4 (2-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness16_0 r hr
  · exact test18_sound _ _ _ _ witness16_1 r hr
  · exact test18_sound _ _ _ _ witness16_2 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness17_0 : test18 17 0 0x8320c8320c (parts 4 1)=true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness17_1 : test18 17 1 0x20c (parts 4 0)=true := by decide +kernel

theorem first17 (tail : List ℕ) (mem : tail∈parts 5 1) :
    ∃p∈plans18,List.Forall₂ (·≤·) (17::tail) p.1 := by
  change tail∈(List.range 2).flatMap (fun b=>(parts 4 (1-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness17_0 r hr
  · exact test18_sound _ _ _ _ witness17_1 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem witness18_0 : test18 18 0 0x20c (parts 4 0)=true := by decide +kernel

theorem first18 (tail : List ℕ) (mem : tail∈parts 5 0) :
    ∃p∈plans18,List.Forall₂ (·≤·) (18::tail) p.1 := by
  change tail∈(List.range 1).flatMap (fun b=>(parts 4 (0-b)).map (b::·)) at mem
  obtain ⟨b,hb,z⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp z
  have lt := List.mem_range.mp hb
  interval_cases b
  · exact test18_sound _ _ _ _ witness18_0 r hr

end ToroidalSide50Pairs

namespace ToroidalSide50Pairs
open ToroidalSide50PairLayers


private theorem everyCovered18 (v : List ℕ) (mem : v∈parts 6 18) :
    ∃p∈plans18,List.Forall₂ (·≤·) v p.1 := by
  change v ∈ (List.range 19).flatMap (fun a=>(parts 5 (18-a)).map (a::·)) at mem
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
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
  · exact first16 r hr
  · exact first17 r hr
  · exact first18 r hr

/-- Any eighteen two-mark rows on the fifty-cycle have disjoint translates. -/
theorem eighteen (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (limit : ids.length ≤ 18) (pair : ∀i∈ids,(R i).card=2) :
    ToroidalLinkedPairs.joint R ids.toFinset := by
  apply of_cover 18 plans18 _ everyCovered18 R ids nd limit pair
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (pick18_valid j.val)
  exact ⟨of_decide_eq_true eq,ok⟩

end ToroidalSide50Pairs
theorem solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := ToroidalSide50Pairs.eighteen
end Side50NativeLeaf1
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := Side50NativeLeaf1.solution
