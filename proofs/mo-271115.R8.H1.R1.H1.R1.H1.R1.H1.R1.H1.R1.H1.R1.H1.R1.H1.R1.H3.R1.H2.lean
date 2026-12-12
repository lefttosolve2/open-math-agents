import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Place all maximal families with 3 to 5 triples on the board of side 52.
Credit: @Katsurado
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

namespace ToroidalSide52Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 52
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t

/-- At four residue classes, a batch uses a greedy step or the prime-field
coefficient bound for its pairwise forbidden shifts. -/
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=4 ∧ dot t e+(k-1)*w<13 ∧ (k=1 ∨ k*w<13))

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

end ToroidalSide52Layers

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

namespace ToroidalSide52Layers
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

end ToroidalSide52Layers

namespace ToroidalSide52Layers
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

private theorem negative_coords (L : ℕ) (good : L=4) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 52 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel

theorem counts_rotate (L : ℕ) (good : L=4) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 52 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 52 q.val)) i ((i+q.val)%L)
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
theorem orient_to (L : ℕ) (good : L=4) (A : Finset K) (t : List ℕ)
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

end ToroidalSide52Layers

namespace ToroidalSide52Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The two encodings of the physical residue counts. -/
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 4 13 A)=counts 4 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<4 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]

theorem ofFn_dot (t u : Fin 4→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 4 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]

private theorem repr (t : List ℕ) (len:t.length=4) :
    List.ofFn (fun r:Fin 4=> t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

/-- Place one equal-vector batch of oriented rows and keep every residue count. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 4 (R i))=canon t)
    (ok : permitted 4 (counts 4 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 4 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 4) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 4 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 4 a (ToroidalPrimeFibers.counts 4 13 old)=dot t (counts 4 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 4 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 4 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 4 13 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 4 a a ≤ 2*u) ∧ s.card*u<13 ∧
      ToroidalPrimeFibers.dot 4 a (ToroidalPrimeFibers.counts 4 13 old)+(s.card-1)*u<13 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 4 13 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]

theorem batches (R : K→Finset K) : Batches 4 R := fun s old t same ok=> batch R s old t same ok

theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 4 (R i)))))
    (ok : run 4 (List.replicate 4 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 4 R (batches R) ids nd moves shapes ok

end ToroidalSide52Layers

namespace ToroidalSide52Packing
open Finset ToroidalSide52Layers
abbrev Shape := List ℕ

def pairTypes : List Shape := [[0,0,0,2],[0,0,1,1],[0,1,0,1]]
def tripleTypes : List Shape := [[0,0,0,3],[0,0,2,1],[0,1,0,2],[0,0,1,2],[0,1,1,1]]
def tag (R : K→Finset K) (i : K) := canon (counts 4 (R i))

def Rainbow : Prop := ∀(R : K→Finset K) (T : Finset K), T.card=8 →
  (∀i∈T,tag R i=[0,1,1,1]) → ToroidalLinkedPairs.joint R T

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem shape_of (A : Finset K) (r : ℕ) (keys : List Shape) (size : A.card=r)
    (ok : (parts 4 r).all (fun v=> decide (canon v∈keys))=true) : canon (counts 4 A)∈keys := by
  have mem:=parts_mem (counts 4 A)
  rw [counts_length,counts_sum 4 (by decide),size] at mem
  exact of_decide_eq_true (List.all_eq_true.mp ok _ mem)

def freq (keys l : List Shape) := keys.map (fun k=> l.count k)
def copies : List Shape → List ℕ → List Shape
  | k::ks,v::vs => List.replicate v k ++ copies ks vs
  | _,_ => []

theorem grouped (l keys : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    l.Perm (copies keys (freq keys l)) := by
  apply List.perm_iff_count.mpr
  intro x
  have aux (ks : List Shape) (hn : ks.Nodup) :
      (copies ks (freq ks l)).count x = if x∈ks then l.count x else 0 := by
    induction ks with
    | nil => simp [copies]
    | cons y ys ih =>
      obtain ⟨out,nodup⟩:=List.nodup_cons.mp hn
      change (List.replicate (l.count y) y ++ copies ys (freq ys l)).count x=_
      rw [List.count_append,List.count_replicate,ih nodup]
      by_cases e : y=x
      · subst y
        simp [out]
      · simp [e,Ne.symm e]
  rw [aux keys nd]
  by_cases h : x∈keys
  · simp [h]
  · have hx : x∉l := fun e=> h (known x e)
    simp [h,List.count_eq_zero.mpr hx]

theorem freq_total (keys l : List Shape) (nd : keys.Nodup) (known : ∀k∈l,k∈keys) :
    (freq keys l).sum=l.length := by
  have lengths (ks : List Shape) : (copies ks (freq ks l)).length=(freq ks l).sum := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change (List.replicate (l.count k) k ++ copies ks (freq ks l)).length=_
      simp [freq] at ih ⊢
      omega
  exact (lengths keys).symm.trans (grouped l keys nd known).length_eq.symm

def expected (v : List ℕ) : List Shape :=
  copies pairTypes (v.take 3) ++ copies tripleTypes (v.drop 3)

def missing (v : List ℕ) : Bool :=
  v==[0,0,0,0,0,0,0,8]

def Evidence (v : List ℕ) : Prop := missing v=true ∨
  ∃ms, (inventory ms).Perm (expected v) ∧ run 4 [0,0,0,0] ms=true

def Coverage (p t : ℕ) : Prop :=
  ∀a ≤ p,∀b ≤ p-a,∀v∈parts 5 t,Evidence ([a,b,p-a-b]++v)

def alphabet : List Shape :=
  [[2,0,0,0],[0,0,0,2],[0,0,2,0],[0,2,0,0],[1,1,0,0],[1,0,0,1],[0,0,1,1],[0,1,1,0],[1,0,1,0],[0,1,0,1],[3,0,0,0],[0,0,0,3],[0,0,3,0],[0,3,0,0],[2,1,0,0],[1,0,0,2],[0,0,2,1],[0,2,1,0],[2,0,1,0],[0,1,0,2],[1,0,2,0],[0,2,0,1],[2,0,0,1],[0,0,1,2],[0,1,2,0],[1,2,0,0],[1,1,1,0],[1,1,0,1],[1,0,1,1],[0,1,1,1]]

def readMoves : ℕ → ℕ → List Move
  | 0,_ => []
  | n+1,w => (alphabet.getD ((w/16)%32) [],(w%16)+1)::readMoves n (w/512)

def decode (w : ℕ) := readMoves (w%32) (w/32)
def wordOK (v : List ℕ) (w : ℕ) : Bool :=
  if w=0 then missing v else
  decide ((inventory (decode w)).Perm (expected v)) && run 4 [0,0,0,0] (decode w)

def readBlock (a b c : ℕ) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => wordOK ([a,b,c]++v) w && readBlock a b c vs ws
  | _,_ => false

theorem block_sound (a b c : ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (ok : readBlock a b c vs ws=true) : ∀v∈vs,Evidence ([a,b,c]++v) := by
  induction vs generalizing ws with
  | nil => simp
  | cons u vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨first,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl|more
      · by_cases zero : w=0
        · exact Or.inl (by simpa [wordOK,zero] using first)
        · have both := Bool.and_eq_true_iff.mp (show (decide ((inventory (decode w)).Perm (expected ([a,b,c]++v))) &&
              run 4 [0,0,0,0] (decode w))=true from by simpa [wordOK,zero] using first)
          exact Or.inr ⟨decode w,of_decide_eq_true both.1,both.2⟩
      · exact ih ws rest v more

end ToroidalSide52Packing

namespace ToroidalSide52Packing
open Finset ToroidalSide52Layers

def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

/-- A placement theorem for the largest requested number of pairs at a fixed triple count. -/
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)

/-- Unused row labels can carry artificial pairs. Restriction afterwards preserves all original rows. -/
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 52)
    (R : K→Finset K) (P T : Finset K) (dis : Disjoint P T) (pc : P.card ≤ p) (tc : T.card=t)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3) : Placed R (P∪T) := by
  classical
  have subset : P⊆Tᶜ := fun _ hi=> mem_compl.mpr (disjoint_left.mp dis hi)
  have room : p ≤ Tᶜ.card := by rw [card_compl,Fintype.card_fin,tc]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset pc room
  let RR (i:K) : Finset K := if i∈P∪T then R i else {0,1}
  have same (i : K) (hi:i∈P∪T) : RR i=R i := if_pos hi
  have clear : Disjoint U T := disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=solver RR U T clear uc tc (by
    intro i hi
    by_cases inside:i∈P
    · rw [same i (mem_union_left _ inside)]
      exact two i inside
    · have outside : i∉P∪T := fun hx=>(mem_union.mp hx).elim inside (disjoint_left.mp clear hi)
      rw [show RR i=({0,1}:Finset K) from if_neg outside]
      decide) (fun i hi=> by rw [same i (mem_union_right _ hi)]; exact three i hi)
  have keep : P∪T⊆U∪T := fun _ hi=>(mem_union.mp hi).elim
    (fun hp=> mem_union_left _ (sub hp)) (mem_union_right _)
  refine ⟨h,fun i hi j hj ne=>?_⟩
  simpa only [same i hi,same j hj] using hh i (keep hi) j (keep hj) ne

theorem place_of_coverage (rainbow : Rainbow) {p t : ℕ} (cover : Coverage p t) : ExactRows t p := by
  classical
  intro R P T dis pc tc pairs triples
  let pl:=P.toList.map (tag R)
  let tl:=T.toList.map (tag R)
  have ps (u) (hu : u∈pl) : u∈pairTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 2 pairTypes (pairs _ (mem_toList.mp hi)) (by decide +kernel)
  have ts (u) (hu : u∈tl) : u∈tripleTypes := by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
    exact shape_of _ 3 tripleTypes (triples _ (mem_toList.mp hi)) (by decide +kernel)
  let a:=pl.count [0,0,0,2]
  let b:=pl.count [0,0,1,1]
  let c:=pl.count [0,1,0,1]
  let d:=tl.count [0,0,0,3]
  let e:=tl.count [0,0,2,1]
  let f:=tl.count [0,1,0,2]
  let g:=tl.count [0,0,1,2]
  let h:=tl.count [0,1,1,1]
  have pcount : a+(b+c)=p := by
    have h0:=freq_total pairTypes pl (by decide) ps
    simpa [a,b,c,pairTypes,freq,pl,pc] using h0
  have tcount : d+(e+(f+(g+h)))=t := by
    have h0:=freq_total tripleTypes tl (by decide) ts
    simpa [d,e,f,g,h,tripleTypes,freq,tl,tc] using h0
  have porder : pl.Perm (copies pairTypes [a,b,c]) := grouped pl pairTypes (by decide) ps
  have torder : tl.Perm (copies tripleTypes [d,e,f,g,h]) := grouped tl tripleTypes (by decide) ts
  have inside := parts_mem [d,e,f,g,h]
  have sz : [d,e,f,g,h].sum=t := by simpa using tcount
  rw [sz] at inside
  have ev:=cover a (by omega) b (by omega) [d,e,f,g,h] inside
  rw [show p-a-b=c by omega] at ev
  rcases ev with miss|⟨ms,perm,run⟩
  · have codes : [a,b,c,d,e,f,g,h]=[0,0,0,0,0,0,0,8] := by
      simpa only [missing,beq_iff_eq,List.cons_append,List.nil_append] using miss
    simp only [List.cons.injEq,and_true] at codes
    obtain ⟨za,zb,zc,zd,ze,zf,zg,zh⟩:=codes
    have empty : P=∅ := card_eq_zero.mp (by omega)
    rw [empty,empty_union]
    apply rainbow R T (by omega)
    intro i hi
    have eq : tl.Perm (List.replicate h [0,1,1,1]) := by
      simpa [tripleTypes,copies,zd,ze,zf,zg] using torder
    exact (List.mem_replicate.mp (eq.mem_iff.mp (List.mem_map_of_mem (f:=tag R) (mem_toList.mpr hi)))).2
  · let ids:=P.toList++T.toList
    have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
      intro i hi j hj eq
      subst j
      exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)⟩
    have ordered : (inventory ms).Perm (ids.map (fun i=> canon (counts 4 (R i)))) := by
      rw [List.map_append]
      exact perm.trans (porder.append torder).symm
    change ToroidalLinkedPairs.joint R (P∪T)
    simpa [ids] using execute R ids nd ms ordered run

end ToroidalSide52Packing

namespace ToroidalSide52Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private def mask (i:Fin 8) (r:Fin 4) : ℕ := if r.val=i.val%4 then 0 else 1
private def price (i:Fin 8) : ℕ := if i.val<4 then 1 else 2

/-- Two triples omit each layer. One of each such pair has weight one, and
the other has weight two. Distinct weight-one triples share only two layers. -/
theorem rainbow_eight (R:K→Finset K) (s:Finset K) (sz:s.card=8)
    (rain:∀i∈s,canon (counts 4 (R i))=[0,1,1,1]) : ToroidalLinkedPairs.joint R s := by
  classical
  let e:=Fintype.equivFinOfCardEq (α:=s) (n:=8) (by simpa using sz)
  let A (i:Fin 8):=R (e.symm i)
  have canonical : ∀i:Fin 8,canon (List.ofFn (mask i))=[0,1,1,1] := by decide +kernel
  have rot (i:Fin 8) : ∃o:K,counts 4 (shift (A i) o)=List.ofFn (mask i) := by
    apply orient_to 4 rfl (A i) (List.ofFn (mask i)) (by simp)
    exact (rain (e.symm i) (e.symm i).property).trans (canonical i).symm
  choose o ho using rot
  let B (i:Fin 8):=shift (A i) (o i)
  have profile (i:Fin 8) : ToroidalPrimeFibers.counts 4 13 (B i)=mask i := by
    apply List.ofFn_injective
    exact (ofFn_counts (B i)).trans (ho i)
  have total : (∑i:Fin 8,price i)=12 := by decide +kernel
  have overlap : ∀i j:Fin 8,i < j→ToroidalPrimeFibers.dot 4 (mask i) (mask j) ≤ price i+price j := by
    decide +kernel
  obtain ⟨v,_,apart,_⟩:=ToroidalPrimeFibers.weighted_batch 4 13 B univ ∅ price
    (by rw [total];decide)
    (by intro i hi; rw [total]; simp [ToroidalPrimeFibers.dot,ToroidalPrimeFibers.counts,
           ToroidalPrimeFibers.layer] <;> omega)
    (by intro i hi j hj lt; rw [profile,profile];exact overlap i j lt)
  let h (i:K):=if hi:i∈s then o (e ⟨i,hi⟩)+v (e ⟨i,hi⟩) else 0
  have moved (i:K) (hi:i∈s) : shift (R i) (h i)=shift (B (e ⟨i,hi⟩)) (v (e ⟨i,hi⟩)) := by
    simp only [h,dif_pos hi,B,A,e.symm_apply_apply,ToroidalLinkedPairs.shift_twice]
  refine ⟨h,fun i hi j hj ij=>?_⟩
  rw [moved i hi,moved j hj]
  exact apart _ (mem_univ _) _ (mem_univ _) (fun eq=> ij (congrArg Subtype.val (e.injective eq)))

end ToroidalSide52Layers

namespace ToroidalSide52Packing.Fast
open ToroidalSide52Layers

structure Lane where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
def Lane.repr (e : Lane) := [e.a,e.b,e.c,e.d]
def Lane.dot (e f : Lane) := e.a*f.a+(e.b*f.b+(e.c*f.c+e.d*f.d))
def Lane.add (e f : Lane) (k : ℕ) : Lane := ⟨e.a+k*f.a,e.b+k*f.b,e.c+k*f.c,e.d+k*f.d⟩
private theorem dot_repr (x y : Lane) : dot x.repr y.repr=x.dot y := by
  simp [dot,Lane.repr,Lane.dot,List.zipWith]
private theorem advance_repr (e x : Lane) (k : ℕ) :
    advance e.repr x.repr k=(e.add x k).repr := rfl

structure Form where
  row : Lane
  kind : Fin 8
  weight : ℕ

def form (j : Fin 32) : Form :=
  match j.val with
  | 0 => ⟨⟨2,0,0,0⟩,0,2⟩
  | 1 => ⟨⟨0,0,0,2⟩,0,2⟩
  | 2 => ⟨⟨0,0,2,0⟩,0,2⟩
  | 3 => ⟨⟨0,2,0,0⟩,0,2⟩
  | 4 => ⟨⟨1,1,0,0⟩,1,1⟩
  | 5 => ⟨⟨1,0,0,1⟩,1,1⟩
  | 6 => ⟨⟨0,0,1,1⟩,1,1⟩
  | 7 => ⟨⟨0,1,1,0⟩,1,1⟩
  | 8 => ⟨⟨1,0,1,0⟩,2,1⟩
  | 9 => ⟨⟨0,1,0,1⟩,2,1⟩
  | 10 => ⟨⟨3,0,0,0⟩,3,5⟩
  | 11 => ⟨⟨0,0,0,3⟩,3,5⟩
  | 12 => ⟨⟨0,0,3,0⟩,3,5⟩
  | 13 => ⟨⟨0,3,0,0⟩,3,5⟩
  | 14 => ⟨⟨2,1,0,0⟩,4,3⟩
  | 15 => ⟨⟨1,0,0,2⟩,4,3⟩
  | 16 => ⟨⟨0,0,2,1⟩,4,3⟩
  | 17 => ⟨⟨0,2,1,0⟩,4,3⟩
  | 18 => ⟨⟨2,0,1,0⟩,5,3⟩
  | 19 => ⟨⟨0,1,0,2⟩,5,3⟩
  | 20 => ⟨⟨1,0,2,0⟩,5,3⟩
  | 21 => ⟨⟨0,2,0,1⟩,5,3⟩
  | 22 => ⟨⟨2,0,0,1⟩,6,3⟩
  | 23 => ⟨⟨0,0,1,2⟩,6,3⟩
  | 24 => ⟨⟨0,1,2,0⟩,6,3⟩
  | 25 => ⟨⟨1,2,0,0⟩,6,3⟩
  | 26 => ⟨⟨1,1,1,0⟩,7,2⟩
  | 27 => ⟨⟨1,1,0,1⟩,7,2⟩
  | 28 => ⟨⟨1,0,1,1⟩,7,2⟩
  | 29 => ⟨⟨0,1,1,1⟩,7,2⟩
  | _ => ⟨⟨2,0,0,0⟩,0,2⟩
def keys := pairTypes++tripleTypes
def key (j : Fin 8) := keys.getD j.val []
private theorem form_tag : ∀j:Fin 32, canon (form j).row.repr=key (form j).kind := by decide +kernel
private theorem form_weight : ∀j:Fin 32, ((form j).row.dot (form j).row+1)/2=(form j).weight := by decide +kernel
private theorem key_known : ∀j:Fin 8,key j∈keys := by decide +kernel
private theorem key_unique : ∀i j:Fin 8,key i=key j ↔ i=j := by decide +kernel

def idx (w : ℕ) : Fin 32 := ⟨(w/16)%32,Nat.mod_lt _ (by decide)⟩
def num (w : ℕ) := w%16+1

def expand : ℕ→ℕ→List Move
  | 0,_=>[]
  | n+1,w=>((form (idx w)).row.repr,num w)::expand n (w/512)

def safe : ℕ→ℕ→Lane→Bool
  | 0,_,_=> true
  | n+1,w,e=>
    let f:=form (idx w)
    let k:=num w
    decide (f.row.dot e+(k-1)*f.weight<13 ∧ (k=1 ∨ k*f.weight<13)) &&
      safe n (w/512) (e.add f.row k)

def tally : ℕ→ℕ→Fin 8→ℕ
  | 0,_,_=>0
  | n+1,w,i=>(if (form (idx w)).kind=i then num w else 0)+tally n (w/512) i

private theorem safe_sound (n w : ℕ) (e : Lane) (ok:safe n w e=true) :
    run 4 e.repr (expand n w)=true := by
  induction n generalizing w e with
  | zero=> rfl
  | succ n ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      obtain ⟨space,room⟩:=of_decide_eq_true head
      have pos : 0 < num w := Nat.succ_pos _
      refine ⟨rfl,pos,rfl,?_,?_⟩
      · rw [dot_repr,dot_repr,form_weight]
        exact space
      · rw [dot_repr,form_weight]
        exact room
    · simpa only [advance_repr] using ih _ _ tail

private theorem tag_count (n w : ℕ) (i : Fin 8) :
    (inventory (expand n w)).count (key i)=tally n w i := by
  induction n generalizing w with
  | zero=> rfl
  | succ n ih=>
    change (List.replicate (num w) (canon (form (idx w)).row.repr) ++ inventory (expand n (w/512))).count (key i)=_
    rw [List.count_append,form_tag,ih]
    by_cases eq : (form (idx w)).kind=i
    · simp [tally,eq]
    · have ne : key (form (idx w)).kind≠key i := fun z=> eq ((key_unique _ _).mp z)
      simp [List.count_replicate,tally,eq,ne]

private theorem tags_known (n w : ℕ) : ∀x∈inventory (expand n w),x∈keys := by
  induction n generalizing w with
  | zero=> simp [expand,inventory]
  | succ n ih=>
    intro x hx
    change x∈List.replicate (num w) (canon (form (idx w)).row.repr) ++ inventory (expand n (w/512)) at hx
    rcases List.mem_append.mp hx with head|tail
    · rw [(List.mem_replicate.mp head).2,form_tag]
      exact key_known _
    · exact ih _ _ tail

private theorem total_tags (n w : ℕ) :
    freq keys (inventory (expand n w))=List.ofFn (tally n w) := by
  have list : keys=List.ofFn key := by decide
  rw [freq,list,List.map_ofFn]
  congr 1
  funext i
  exact tag_count n w i

def test (v : List ℕ) (word : ℕ) : Bool :=
  if word=0 then missing v else
    let n:=word%32
    let w:=word/32
    (List.ofFn (tally n w)==v) && safe n w ⟨0,0,0,0⟩

private theorem test_sound (v : List ℕ) (word : ℕ) (ok:test v word=true) : Evidence v := by
  by_cases z:word=0
  · exact Or.inl (by simpa [test,z] using ok)
  rw [test,if_neg z] at ok
  obtain ⟨tags,proven⟩:=Bool.and_eq_true_iff.mp ok
  let ms:=expand (word%32) (word/32)
  refine Or.inr ⟨ms,?_,safe_sound _ _ _ proven⟩
  have same : freq keys (inventory ms)=v := (total_tags _ _).trans (beq_iff_eq.mp tags)
  rw [←same]
  have g := grouped (inventory ms) keys (by decide) (tags_known _ _)
  simpa only [expected,keys,pairTypes,tripleTypes,freq,copies,List.cons_append,List.nil_append,
    List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.append_nil,List.append_assoc] using g

def check (pre : List ℕ) : List (List ℕ)→List ℕ→Bool
  | [],[]=> true
  | v::vs,w::ws=> test (pre++v) w && check pre vs ws
  | _,_=> false

theorem check_sound (pre : List ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (ok:check pre vs ws=true) : ∀v∈vs,Evidence (pre++v) := by
  induction vs generalizing ws with
  | nil=> simp
  | cons x vs ih=>
    cases ws with
    | nil=> contradiction
    | cons w ws=>
      obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
      intro v hv
      rcases List.mem_cons.mp hv with rfl|mem
      · exact test_sound _ w head
      · exact ih ws tail v mem

theorem divide (pre : List ℕ) (k : ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (first : check pre (vs.take k) (ws.take k)=true)
    (rest : check pre (vs.drop k) (ws.drop k)=true) : check pre vs ws=true := by
  induction k generalizing vs ws with
  | zero=> exact rest
  | succ k ih=>
    cases vs with
    | nil=> cases ws <;> first | rfl | contradiction
    | cons v vs=>
      cases ws with
      | nil=> contradiction
      | cons w ws=>
        obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp first
        exact Bool.and_eq_true_iff.mpr ⟨head,ih vs ws tail rest⟩

/-- Each numerical kernel reduction checks at most k candidate schedules. -/
def piece (pre : List ℕ) (vs : List (List ℕ)) (ws : List ℕ) (k i : ℕ) :=
  check pre ((vs.drop (i*k)).take k) ((ws.drop (i*k)).take k)

theorem assemble (pre : List ℕ) (vs : List (List ℕ)) (ws : List ℕ) (k n : ℕ)
    (vl : vs.length ≤ n*k) (wl : ws.length ≤ n*k)
    (chunks : ∀i < n,piece pre vs ws k i=true) : check pre vs ws=true := by
  have aux (m i : ℕ) (hi : i+m=n) : check pre (vs.drop (i*k)) (ws.drop (i*k))=true := by
    induction m generalizing i with
    | zero=>
      have eq:i=n := by omega
      subst i
      rw [List.drop_eq_nil_iff.mpr vl,List.drop_eq_nil_iff.mpr wl]
      rfl
    | succ m ih=>
      apply divide _ k
      · exact chunks i (by omega)
      · simpa only [List.drop_drop,Nat.succ_mul,Nat.add_comm k] using ih (i+1) (by omega)
  simpa using aux n 0 (by omega)
end ToroidalSide52Packing.Fast

namespace ToroidalSide52Packing.Fast.P12T3
private def tails := parts 5 3
private def w0x0 : List ℕ := [0x49ec90e3,0x93b86c50e4,0x12590d85c1105,0x92c85c5104,0x13048ec5124,0x2a091d85c1125,0x120c0581364,0x90e81363,0xa0d81363,0x489362,0x93886c50e4,0x12590e83c1105,0x92885c5104,0x2a091e83c1125,0x12130c83c1145,0xa0b81363,0x12510e83c1105,0x92c83c5104,0x12080381364,0x92883c5104,0xb048ec5124,0x1a091d85c1125,0x18050581364,0x14050681364,0x140c0281364,0x60485363,0x1a091e83c1125,0x12190583c1145,0x14080281364,0x10050381364,0x50e81363,0xc0285363,0xa0285363,0x80285363,0x60285363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,12] tails w0x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x1 : List ℕ := [0x12260486c90e5,0x244e090b86c50e6,0x2472050e85c1106,0x12240c85c5105,0x1014028685325,0x242a040d85c1126,0x202818020581326,0x151306c1144,0x2a040985c1145,0x131204c1144,0x244c090886c50e6,0x248c1d0c83c10e6,0x2408090885c5106,0x242a040e83c1126,0x242a060c83c1126,0x2a070983c1145,0x2462060d83c1106,0x240e090c83c5106,0x202810028381326,0x12270883c5105,0x1006050685325,0x24080b0d85c1126,0x203006050581326,0x2a070586c1145,0x8130585c1145,0x2a040982c1145,0x24080b0e83c1126,0x200c18050381326,0xe130583c1145,0x202007050381326,0x7058ec1144,0x4058dc1144,0x40982c5144,0x7058bc1144,0xd0202c5144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,11] tails w0x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x2 : List ℕ := [0x9130ec90e4,0x10261b06852e5,0x10271d05852e5,0x1239038dc50e5,0x1215030ec5105,0x2024180d0145306,0x1215020dc5105,0x131e8105124,0x26170a8105125,0xa1105323,0x10251806852e5,0x409830040e03812e7,0x12041885c5105,0x2024100e0105306,0x203012028b81306,0x13178105124,0x10261e03852e5,0x12071c83c5105,0x1215038bc5105,0x1231020bc50e5,0x120d030ec5105,0x20300a0d0145306,0x120d020dc5105,0x240c0e0105325,0x2818050105325,0xb098905124,0x20200a0e0105306,0x20300a028b81306,0x2810050105325,0x120d038bc5105,0xb1e8105124,0x17068905124,0x15020ac5124,0xf068905124,0xd020ac5124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,10] tails w0x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x3 : List ℕ := [0x81296892c4,0x204a16038e852c6,0x10072d05852e5,0x203024028d812e6,0x10140296852e5,0x26170e8109105,0x150b8909104,0x131e8109104,0x26170a8109105,0xa1109303,0x204a10020e852c6,0x409c201c0b01052c7,0x10072805852e5,0x2a110e8149105,0x543207030bc1106,0x13178109104,0x10062e03852e5,0x10062c03852e5,0x13088949104,0x202025020b812e6,0x100c0296852e5,0x2e0d0e8109105,0xd0b8909104,0x260b0e8109105,0x2617068109105,0xb098909104,0x220b0e8149105,0x640e0b030bc1106,0x260f068109105,0xb088949104,0xb1e8109104,0x1617068109105,0x15058909104,0x160f068109105,0xd058909104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,9] tails w0x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x4 : List ℕ := [0x8121f092a4,0x10073e0d812c5,0x10073d05852c5,0x200c38020d852c6,0x28070296852e5,0x28180d014d2e5,0x120c094d2e4,0x141e010d2e4,0x141c010d2e4,0xa110d2e3,0x10063d0b812c5,0x4018701c020b812c7,0x200e30020d852c6,0x28100e010d2e5,0x24100c010d2e5,0x1009090d2e4,0x10063e03852c5,0x200c38028b852c6,0x1208090d2e4,0x200e30028b852c6,0x18070296852e5,0x18180d014d2e5,0xa0c094d2e4,0x18140e010d2e5,0x281805010d2e5,0xc0a090d2e4,0x18100e010d2e5,0x201805010d2e5,0x201405010d2e5,0xa08090d2e4,0xc1e010d2e4,0x181805010d2e5,0x181206010d2e5,0x181005010d2e5,0xd05890d0e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,8] tails w0x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x5 : List ℕ := [0x1007029e892a5,0x101603a7052a5,0x10181d01512a5,0x80c11512a4,0x2806021f052c5,0x28180d01512c5,0x161a01d12c4,0x121e01d12c4,0x121b01d12c4,0xa11512c3,0x10100227052a5,0x40186c0e0d01c92a7,0x201c051316052a6,0x28100e01112c5,0x500e18029b812c6,0x121701d12c4,0x10101e01112a5,0x2030061293852a6,0xe1a01912c4,0x80811112a4,0x18061e09092c5,0x18180d01512c5,0xa0b09d12c4,0x18140d01512c5,0x18180a01512c5,0xa0909d12c4,0x18100e01112c5,0x18180801512c5,0x18140801512c5,0xa0709912c4,0xa1e01d12c4,0xa1b01d12c4,0xa1901d12c4,0xa1701d12c4,0x2c0c0d05810d0c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,7] tails w0x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x6 : List ℕ := [0x1206022749085,0x20ae1c0e82488a6,0x171e82148a4,0xb92148a3,0x20f8091e84c08a6,0x20ee1c0982448a6,0x171a82148a4,0x131e82148a4,0x2e130a82148a5,0x992148a3,0x24a01d0e02088a6,0x246e100e820c8a6,0x12171802108a5,0x24e01d0a02048a6,0x26170802148a5,0x131802148a4,0x101e02548a4,0x10101b82508a5,0x101902548a4,0x812548a3,0x16091e8a0c8a5,0x16170e82148a5,0xb0b8a148a4,0x16130e82148a5,0x16170982148a5,0xb098a148a4,0x18100e02548a5,0x16170802148a5,0x16130802148a5,0xc080a548a4,0xb1e82148a4,0xb1b82148a4,0xb1982148a4,0xb1802148a4,0x140d148a0cca5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,6] tails w0x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x7 : List ℕ := [0xc08049f088a5,0x2c08049f04ec5,0x161e0250ec4,0xc9210cc3,0xc130427448a5,0x2c120e0250ec5,0x16190250ec4,0xc131e82108a5,0x131b0210ec4,0x60992108a4,0x1e09041ec4ec5,0x241e160d820cec6,0x16178250ec4,0x1e130d8210ec5,0x24ac081903c0ec6,0x12178250ec4,0xf1d8210ec4,0xf1b0210ec4,0xf198210ec4,0x71250cc3,0x16091d8a08ec5,0x14160e0250ec5,0x16160b8210ec5,0x16130d8210ec5,0x1616098210ec5,0xb098a10ec4,0x160f0d8210ec5,0x160f0b0210ec5,0x1613078210ec5,0xb078a10ec4,0xb1d8210ec4,0xb1b0210ec4,0xb198210ec4,0xb178210ec4,0x2c120c05820c8c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,5] tails w0x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x8 : List ℕ := [0x5141ec8ea4,0x3008049684ae5,0x181d024cae4,0xc124cae3,0xc083e8cc08c5,0x30140d024cae5,0x150c0a0cae4,0xc083e04c48c5,0x180a8a0cae4,0x519920cea4,0x2209041744ae5,0x22180e820cae5,0x110c0a0cae4,0x22150e820cae5,0x22180a820cae5,0x110a8a0cae4,0x111e820cae4,0x111c020cae4,0x111a820cae4,0x8920cae3,0x1808049684ae5,0x1a180e820cae5,0xd0c0a0cae4,0x1a150e820cae5,0x2a1906020cae5,0xc0a8a0cae4,0x1a110e820cae5,0x221906020cae5,0x2a1106020cae5,0xd088a0cae4,0xd1e820cae4,0x1a1806820cae5,0x1a1506020cae5,0x1a1106020cae5,0xc058a0c8e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x8 : check [0,8,4] tails w0x8=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x9 : List ℕ := [0x51416c8ec4,0xa160416c4ee5,0x171e8208904,0xb9208903,0x145012048ec4ec6,0x2e130e8208905,0x17198208904,0xa092d8484ee5,0x17098a08904,0xa29298484ec5,0xa0f0416c4ee5,0x2e100e8208905,0x2e100b8208905,0x20130e8208905,0x2e13080208905,0x10098a08904,0x101e8208904,0x17080a08904,0x10198208904,0x81208903,0xa0b0416c4ee5,0x2e0b0e8208905,0xb0b8a08904,0x260c0e8208905,0x2e13060208905,0xc098a08904,0x200b0e8208905,0x2e10060208905,0x2610060208905,0xb080a08904,0xb1e8208904,0x2e0c058208905,0x1613060208905,0x10058a08904,0xc058a08904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x9 : check [0,9,3] tails w0x9=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x10 : List ℕ := [0x6148f088e4,0xc17048f04905,0x191d8204d24,0xb1204f23,0x1c523d0d0500ae6,0x182e130e8204906,0x191a8204d24,0xe291e8504ae5,0xc17040cc4905,0xc281a04c48e5,0xc10048f04905,0x30110e8204b25,0xe0c8a04d24,0x1820130e8204906,0x22150c0204b25,0xc10040cc4905,0xe1d8204d24,0x19070a04d24,0x1c15070204d25,0x79204f23,0xc0c048f04905,0x300d0e8204b25,0xa0c8a04d24,0x18260c0e8204906,0x3015060204b25,0xc0c040cc4905,0x220d0e8204b25,0x2218068204b25,0x2215060204b25,0xd070a04d24,0xd1d8204d24,0x19048a84d24,0x15050a04d24,0x9170284d24,0xd048a84d24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x10 : check [0,10,2] tails w0x10=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x11 : List ℕ := [0xc290307088e5,0xc17048704925,0x161406c0f44,0x16148580f44,0xc480987048e5,0x182e080e04c0926,0x2c090b0480f45,0x18681c0484c0906,0x1017038cc4905,0xc280a04c4905,0xc10048704925,0x2c0f0406c0f45,0x161403c0f44,0x1820080e04c0926,0x1e090b0480f45,0x2008030cc4905,0xf1406c0f44,0x2c0f0403c0f45,0xf148480f44,0xf1403c0f44,0xc09060704925,0x2c080586c0f45,0x2c090b0280f45,0x18100b0e04c0926,0x1216050480f45,0x1808030cc4905,0x1e080586c0f45,0x1e090b0280f45,0x1e09050480f45,0xf148280f44,0x8058ec0f44,0x90b0284f44,0x9050c80f44,0xf048284f44,0xd048284d44]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x11 : check [0,11,1] tails w0x11=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x12 : List ℕ := [0x31f088e3,0x17030f04924,0xc8e80d63,0x648d62,0x63987048e4,0xc370e04c0925,0xc8c80d63,0xc540e04c0905,0x190a8480d64,0x62a04c4904,0x10030f04924,0x19070680d64,0x70644d63,0x20061e04c0925,0xe0c8480d64,0xe0a8480d64,0x70e80d63,0xc8384d63,0x70c80d63,0x388d62,0xb030f04924,0x19050680d64,0x50644d63,0x18061e04c0925,0x190a8280d64,0x15050480d64,0xe050680d64,0xe0c8280d64,0xe0a8280d64,0x68384d63,0x50e80d63,0xc8284d63,0xa8284d63,0x70284d63,0x68284d63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x12 : check [0,12,0] tails w0x12=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 12) : ∀v∈tails,Evidence ([0,b,12-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
  · exact check_sound _ _ _ k0x1
  · exact check_sound _ _ _ k0x2
  · exact check_sound _ _ _ k0x3
  · exact check_sound _ _ _ k0x4
  · exact check_sound _ _ _ k0x5
  · exact check_sound _ _ _ k0x6
  · exact check_sound _ _ _ k0x7
  · exact check_sound _ _ _ k0x8
  · exact check_sound _ _ _ k0x9
  · exact check_sound _ _ _ k0x10
  · exact check_sound _ _ _ k0x11
  · exact check_sound _ _ _ k0x12
private def w1x0 : List ℕ := [0x10496c90e4,0x6092b86c50e5,0x412390d85c1106,0x6091c85c5105,0x1002090685325,0x2406150d85c1126,0x6130c85c1145,0x3098ec1144,0x10a8dc1144,0x184c9143,0x2092886c50e5,0x412390e83c1106,0x6091885c5105,0x2406150e83c1126,0x6130c83c1145,0x10a8bc1144,0x412310e83c1106,0x6091c83c5105,0x6130883c1145,0x6091883c5105,0x1002050685325,0x24020d0d85c1126,0x6190585c1145,0x6150586c1145,0x2150c82c1145,0x10684c5144,0x24020d0e83c1126,0x6190583c1145,0x2150882c1145,0x6110583c1145,0x3058ec1144,0x30c82c5144,0x30a82c5144,0x30882c5144,0x30682c5144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,11] tails w1x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x1 : List ℕ := [0x240e090086c90e6,0x401810000b06852e7,0x400830040e0581307,0x2408010c85c5106,0x2806000685325,0x500c000d0581326,0x5432070085c1126,0x500c120d0001326,0x4c0c030c84c1126,0x2806000485325,0x401410020806852e7,0x4098001c0c03812e7,0x1012010885c5106,0x500c000e0381326,0x500c000c0381326,0x4c0a030884c1126,0x400820050d0381307,0x1c12010c83c5106,0x5422040083c1126,0x240e010883c5106,0xc00050685325,0x18000a0d0581326,0x600c00050581326,0x500c0a0d0001326,0x540e010c82c1126,0x406050485325,0x18000a0e0381326,0x1c02190583c1126,0x5408010882c1126,0x400e00050381326,0x300c0a0d0001326,0xc000c0285325,0x4060a0285325,0xe00080285325,0x1a040182c5125]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,10] tails w1x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x2 : List ℕ := [0x1002028e892e5,0x2000061b06852e6,0x2004071d05852e6,0x200018030d852e6,0x615030ec5105,0xc26170e8105106,0x615020dc5105,0x2131e8105105,0x426170a8105106,0x412030c85305,0x2000051806852e6,0x80300030040e03812e8,0x2041885c5105,0xc26110e8145106,0x83012028b81306,0x613178105105,0x2004061e03852e6,0x2071c83c5105,0x615038bc5105,0x200010038b852e6,0x20d030ec5105,0x42e0d0e8105106,0x20d020dc5105,0x42a0b0e8105106,0x42617068105106,0x60b020cc5105,0xc220b0e8145106,0xc320b030bc1106,0x4260f068105106,0x20d038bc5105,0x60b1e8105105,0x6071c82c5105,0x615020ac5105,0x6041882c5105,0x60d020ac5105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,9] tails w1x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x3 : List ℕ := [0x10020296892c5,0x40180016038e852c7,0x4072d05852e5,0x83024028d812e6,0x4140296852e5,0x426170e81090e6,0x120c09492e5,0x4141e01092e5,0x141c01092e5,0xa11092e4,0x40180010020e852c7,0x803800201c0b01052c8,0x72805852e5,0x42a110e81490e6,0x24100c01092e6,0x4100909092e5,0x4062e03852e5,0x62c03852e5,0x120809092e5,0x82025020b812e6,0xc0296852e5,0x42e0d0e81090e6,0x40a0c09492e5,0xc260b0e81090e6,0x828180501092e6,0xc0a09092e5,0xc220b0e81490e6,0x820180501092e6,0x820140501092e6,0x40a0809092e5,0xc1e01092e5,0x818180501092e6,0x120609092e5,0x818100501092e6,0xa0609092e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,8] tails w1x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x4 : List ℕ := [0x1002029e892a5,0x4053d0e012c5,0x53e06052c5,0x80c38020d852c6,0x80c120e09092c6,0x828180d014d2c6,0x4120c094d2c5,0x4141e010d2c5,0x141c010d2c5,0x20a110d2c4,0x4043e0c012c5,0x145c1c038e012c7,0xa2e030e052c6,0x828100e010d2c6,0xc260f0b81cd0c6,0x121701cd2c5,0x43d04052c5,0x836038c052c6,0x41208090d2c5,0x80e30028b852c6,0x300c000e09092c6,0x18180d014d2c6,0x40a0c094d2c5,0x18140e010d2c6,0x8281805010d2c6,0xc0a090d2c5,0x18100e010d2c6,0x2c0e0601cd2c6,0x240e0601cd2c6,0x40a08090d2c5,0xc1e010d2c5,0x8181805010d2c6,0x181206010d2c6,0x8181005010d2c6,0x40a06090d2c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,7] tails w1x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x5 : List ℕ := [0x206021f490a5,0x2170227450a5,0x4181d01512a5,0x30b91110a4,0x40c130e890d0a6,0x828180d01512a6,0x4181901512a5,0x4141e01112a5,0x4141b81112a5,0x10991110a4,0x61102a7450a5,0x1c5c160e01892a7,0x1c051316052a6,0x828100e01112a6,0x828100b81112a6,0x121781d12a5,0x4101e01112a5,0x2c041394052a6,0x4101901112a5,0x10891510a4,0x2c0c030e890d0a6,0x18180d01512a6,0x60b0b89110a5,0x818140e01112a6,0x18140b81112a6,0x40b0989110a5,0x18100e01112a6,0x18100b81112a6,0x14120781d12a6,0x20d0889510a5,0xc1e01112a5,0xc1b81112a5,0xc1a01112a5,0xc1801112a5,0x6018020a06010d2a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,6] tails w1x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x6 : List ℕ := [0x408049f088a5,0xc12190d8a0cca6,0x6191d8210ca5,0x10b92108a4,0x6150426c4ca5,0xc32150d8210ca6,0x2171982108a5,0x6151d8210ca5,0x42e130a82108a6,0x20992108a4,0x100e0d0a4cca6,0x4800321b08820cca7,0x2171802108a5,0x1c120d0250ca6,0xc2a110c0210aa6,0x2131802108a5,0xe1d0250ca5,0x4101b82508a5,0x426100782108a6,0x812508a4,0x3412000d8a0cca6,0xc1a190d8210ca6,0x20d0c8a10ca5,0x1a150d8210ca6,0x816130b82108a6,0xd0a8a10ca5,0x140e0d0250ca6,0x416170802108a6,0x416100982108a6,0x41a0e088210ca6,0xd1d8210ca5,0xd1c8210ca5,0xd1a8210ca5,0x20d170210ca5,0x5824060c05820c8a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,5] tails w1x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x7 : List ℕ := [0xc01041f488a5,0xc32090d8a08cc6,0x6191d820ccc5,0x10b920c8c4,0x93d0c80cc5,0xc32150d820ccc6,0x2130b0a0cec5,0x93d8484cc5,0x216098a0cec5,0xc010a124c8a5,0xc120e0d8a08cc6,0xc320e0d820ccc6,0x20f0b0a0cec5,0xc2a0e0d820ccc6,0xc320e0a820ccc6,0xf098a0cec5,0xe1d024ccc5,0x20f1b020cec5,0xf19820cec5,0x208124c8c4,0x3412000d8a08cc6,0x1a190d820ccc6,0xd0c8a0ccc5,0x1a150d820ccc6,0x42e1306020c8c6,0x60a0a8a0ccc5,0xc1a0e0d820ccc6,0x42e0f06020c8c6,0x4260f06020c8c6,0x60d070a0ccc5,0xd1d820ccc5,0xc1a1905020ccc6,0xc1a1505020ccc6,0x1a0e06820ccc6,0x60a068a0ccc5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x7 : check [1,7,4] tails w1x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x8 : List ℕ := [0x800049688cc5,0x418049684ae5,0x2171e82088e5,0x30c1208ae4,0x20240015040e84cc7,0x42c130d8208ee6,0x6150c0a08ae5,0x4082e04c48e5,0x417098a088e5,0x1000092a8484cc6,0x411049684ae5,0x41e160d8208ee6,0x6110c0a08ae5,0x1e130d8208ee6,0x42c13078208ee6,0x4110a8a08ae5,0x2101e82088e5,0x217080a088e5,0x213080a088e5,0x2089208ae4,0x40c049684ae5,0x42c0b0d8208ee6,0x60d0c0a08ae5,0x4260a0d8208ee6,0x42616050208ee6,0x60c0a8a08ae5,0x1e0b0d8208ee6,0x41e16050208ee6,0x4260f050208ee6,0x40d088a08ae5,0x40b1e82088e5,0x42e0c0582088e6,0x416130602088e6,0x410058a088e5,0x40c068a08ae5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x8 : check [1,8,3] tails w1x8=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x9 : List ℕ := [0xa01040ec8ee5,0x417048f04905,0x2171e8204905,0x417040dc4905,0x2000123b0d0480ce7,0xc30150e8204b06,0x417198204905,0x1402091d8484ee6,0x417040cc4905,0x140009198484ee6,0x410048f04905,0xc30110e8204b06,0x210040dc4905,0x822150e8204b06,0x822150c0204b06,0x410040cc4905,0x2101e8204905,0x417048c04905,0x42013080204906,0x210048c04905,0x20c048f04905,0x8300d0e8204b06,0x40b040dc4905,0xc2a0c0e8204b06,0x42e13060204906,0x20c040cc4905,0x8220d0e8204b06,0x82e10058204906,0x42013060204906,0x40b048c04905,0x40b1e8204905,0x4081b82c4905,0x213060a04905,0x410040ac4905,0x40c040ac4905]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x9 : check [1,9,2] tails w1x9=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x10 : List ℕ := [0x1410050086c8ee6,0x2e09010704925,0x6010030e8640b26,0x618048604b25,0x1850010987048e6,0x6012020e8500b26,0x5c12020a05c0926,0x200c2a1b040480d07,0x2408000c8484d06,0x1012000a8484d06,0x2009010704925,0x6012020d0400b26,0x20080085c4925,0x4412020e8500b26,0xc30090a0440b26,0x101203070484d06,0x4412020d0400b26,0x2e09010404925,0x401001098400926,0x411040444b25,0x1202060704925,0x20060d0e8640b26,0x4080585c4925,0x24040c0e8500b26,0x24040c0a05c0926,0x101200068484d06,0x24040c0d0400b26,0x82e080802c0926,0x20020b098400926,0x209060404925,0x34120c0d0080b26,0x6090c0304b25,0x1203060d00b25,0x609088304b25,0x18080102c4925]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x10 : check [1,10,1] tails w1x10=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x11 : List ℕ := [0x296c8ee4,0xa010b06c4f25,0x30c0e80b44,0x18608b43,0x4062987048e5,0x1402160d8480f26,0xc8c80d44,0x8350d8480d06,0x190a8480d45,0x6041a8484d05,0xa000786c4f25,0x418088680b45,0x70644d44,0x14020f0d8480f26,0x6180a8400b45,0x60e0a8480d45,0x2088e80b44,0x30c8384d44,0x60e090440d45,0x10448b43,0xa010506c4f25,0x618060680b45,0x3050644d44,0x14000b0d8480f26,0x190a8280d45,0x615050480d45,0x611060680b45,0x60e0c8280d45,0x60e0a8280d45,0x68384d44,0x3060e80b44,0x30c0304b44,0x30a8304b44,0x3088304b44,0x3068284d44]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x11 : check [1,11,0] tails w1x11=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 11) : ∀v∈tails,Evidence ([1,b,11-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k1x0
  · exact check_sound _ _ _ k1x1
  · exact check_sound _ _ _ k1x2
  · exact check_sound _ _ _ k1x3
  · exact check_sound _ _ _ k1x4
  · exact check_sound _ _ _ k1x5
  · exact check_sound _ _ _ k1x6
  · exact check_sound _ _ _ k1x7
  · exact check_sound _ _ _ k1x8
  · exact check_sound _ _ _ k1x9
  · exact check_sound _ _ _ k1x10
  · exact check_sound _ _ _ k1x11
private def w2x0 : List ℕ := [0x9108ec90e4,0x1036010e852e5,0x2432011d85c1106,0x1018000d85305,0x15008ec5124,0x24021d0581325,0x2a19008dc1125,0x2151d8041125,0x2a19098045125,0x10c89323,0x1030000e852e5,0x2030001e0381306,0x1211008dc5105,0x24021e0381325,0x2818000b81325,0x2a11098045125,0x2422011e83c1106,0x1219008bc5105,0x2a11008bc1125,0x1010000b85305,0xd008ec5124,0x14021d0581325,0x1a19008dc1125,0x240c0d0001326,0x2818050005325,0xb018cc5124,0x14021e0381325,0x1818000b81325,0x2810050005325,0x1a11008bc1125,0x20d1d8041125,0x31c82c5124,0x31a82c5124,0x31882c5124,0xd018ac5124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,10] tails w2x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x1 : List ℕ := [0xc08000e892e5,0x1810001b06852e6,0x6000240e0581306,0x819008dc5105,0x2806000e85305,0x500c001d0581306,0xe14000d85305,0x1800320d0481306,0x1404340c0481306,0x6040084c9105,0x1410021806852e6,0x4018003c0c03812e7,0xe10000d85305,0x500c001e0381306,0x183012000b81306,0x100434080481306,0x4000250d0381306,0xc18000b85305,0xc14000b85305,0xe11008bc5105,0x1806000e85305,0x1830001d0281306,0xe0c000d85305,0x1828001d0281306,0x300c18090005306,0x1806000c85305,0x1c20001e0281306,0x300c18000b81306,0x300e10090005306,0xc0c000b85305,0x300c001d0281306,0x80c000c0285306,0x4260a0285305,0x80e00080285306,0xc08010682c5106]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,9] tails w2x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x2 : List ℕ := [0x6100e892e4,0xc201b06852e5,0xe201d05852e5,0x3006100d852e5,0x2800128e852e5,0x84c2e1d0181050e7,0x2807100d852e5,0x8243c0101052e6,0x68180901052e6,0x2130c892e4,0xa221806852e5,0x386402250e83c10e7,0xe30000d852e5,0xc661d0781050e6,0x4c2e031881050e6,0x4300909052e5,0xc201e03852e5,0xc38000b852e5,0x2806100b852e5,0x2007100b852e5,0x1806100e852e5,0x182c2e1d0181050e7,0x1807100d852e5,0x340e330d80450e6,0x681026060c80450e7,0x1806100c852e5,0x34023d0781050e6,0x2c2e0f0189050e6,0x681026050880450e7,0x1806100b852e5,0x30141c0101052e7,0x438030a852e5,0x434030a852e5,0x430038a852e5,0x62d020ac50e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,8] tails w2x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x3 : List ℕ := [0x21296892c4,0x182e03120ec50c6,0x6242d85c50c5,0x1c3006100d852c6,0x2330e89090c5,0x681c0c01092c6,0x2350b89090c5,0x4263d0181090c6,0x2370a89090c5,0x4000314892c5,0x1c2201128ec50c6,0x3840003c0b01052c7,0x851008dc50c5,0x1050201c0001092c7,0x64100c01092c6,0x4660f0a81090c6,0x6272e83c50c5,0xe59008bc50c5,0x2330889490c5,0x182007100b852c6,0x16031e89090c5,0x28043c0c01092c6,0x16031b89090c5,0x30241c0101092c7,0x3028180009092c6,0x16031989090c5,0x30201c0001092c7,0x3020180009092c6,0x3028100009092c6,0x1a011889490c5,0x834161d0081090c7,0x16370189090c5,0x6350589090c5,0x162f0189090c5,0xc020d0589090c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,7] tails w2x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x4 : List ℕ := [0x1121f490a4,0x360e09cd2a5,0x2c3c0101cd2a6,0x31b910d0a4,0x4340d094d2a5,0x868180d014d2a6,0x4320c094d2a5,0x8283a00014d2a6,0x43809094d2a5,0x2000991cd0a5,0x2e0d098d2a5,0x20082c1c0801c92a8,0x5848021801c92a6,0x8681a08014d2a6,0x8701009014d2a6,0x8681009014d2a6,0x1c3a01018d2a6,0x28581c021801c92a7,0x681008814d2a6,0x31791cd0a4,0x42c0d094d2a5,0x1030301a00014d2a7,0x18001c094d2a5,0x1030281a00014d2a7,0x30281800094d2a6,0xc000c0a094d2a6,0x30003a08014d2a6,0x30301100094d2a6,0x30281100094d2a6,0x30201100094d2a6,0x2c1d014d2a5,0x183800094d2a5,0x183400094d2a5,0x183100094d2a5,0x8020d05890d0a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,6] tails w2x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x5 : List ℕ := [0x1122749084,0x360e0a50e85,0x361e0250e85,0x11c9191084,0x2330d8a10e85,0xc72150d8210c86,0x466170b0210e86,0x2331d8210e85,0x2637000a10e85,0x2199111084,0x22f0d8a10e85,0xc721b088210c86,0x2c2f010a50e85,0xc6a1b088210c86,0xc6a19070210c86,0x262f000a10e85,0x22f1d8210e85,0x1e36018a10e85,0x1e33018a10e85,0x31791d1084,0x22b0d8a10e85,0x18041a190d8210c87,0x2c2e16018a10e86,0x18001a150d8210c87,0x342a19000a10c86,0x1600198a10e85,0x8001a1b088210c87,0x34320e008a10c86,0x342213000a10c86,0x1603178a10e85,0xc000b1d8210e86,0x1637000a10e85,0x1633000a10e85,0x162f000a10e85,0x5824140b018a0ce87]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,5] tails w2x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x6 : List ℕ := [0x2149f088a4,0x2370e8a0c8a5,0x42e3d01020c8a6,0x6010b920c8a5,0x2330e8a0c8a5,0xc72150d820cca6,0x8021719820c8a6,0x4263d01020c8a6,0x437098a0c8a5,0x219920c8a4,0x4300e0a4c8a5,0xc721b08820cca6,0x23718020c8a5,0xc6a0e0d820cca6,0xc6a0e0c820cca6,0x230098a0c8a5,0x8203c00824c8a6,0x237080a0c8a5,0x233080a0c8a5,0x40008124c8a5,0x22b0e8a0c8a5,0x1834321b00020cca7,0xc040b0b8a0c8a6,0x18342a1b00020cca7,0x343215000a0cca6,0x1801198a0c8a5,0x34003b08820cca6,0x343211000a0cca6,0x342213000a0cca6,0x22b080a0c8a5,0x42b1e820c8a5,0x1637010a0c8a5,0x1633010a0c8a5,0x162f010a0c8a5,0xc020c058a0c8a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x6 : check [2,6,4] tails w2x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x7 : List ℕ := [0x11416c8ec4,0x2360d8a08ec5,0x46c1b0b8208ec6,0x200049588ec5,0x202401148ec4ec6,0x18642a1b000208cc7,0x2330b0a08ec5,0x2292d8484ec5,0x36098a08ec5,0x1253000c84ec5,0x22f0d8a08ec5,0x721b088208cc6,0x22f0b0a08ec5,0xc6a0e0d8208cc6,0xc5c150c8208cc6,0x2f098a08ec5,0x41e3b000208ec6,0x45e16078208ec6,0x5e13078208ec6,0x2000413c8ec5,0x16001d8a08ec5,0x1834321b000208cc7,0x22b0b0a08ec5,0x342a1b000208cc7,0x343215000a08cc6,0x1600198a08ec5,0x28063b088208cc6,0x343211000a08cc6,0x342a11000a08cc6,0x1600178a08ec5,0x828161b008208ec7,0x36058a08ec5,0x1633000a08ec5,0x162f000a08ec5,0xc000a068a08cc6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x7 : check [2,7,3] tails w2x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x8 : List ℕ := [0x8108ec8ee4,0x39048e84ce5,0x12201d0584ce5,0x1148d88ee4,0x24403b0d0480ce6,0x46c130d8204ee6,0x72150c8204ce6,0x12201d8484ce5,0x3209100c84ce5,0x1233000c84ee5,0x1c03148e84ce5,0x5e1b0b8204ee6,0x62e040e44ce5,0x83c261b000204ee7,0x6c13078204ee6,0x1231000c84ce5,0x10231d8444ce5,0x39048b84ce5,0x635070a04ce5,0x140bc8ee4,0x1a09100e84ce5,0x2c12360d8004ee6,0x1408118e44ce5,0x2c261b000204ee7,0x58242c08098004ee7,0x1a09100c84ce5,0x28102f0d8044ee6,0x583c2c08048004ee7,0x50201e09090044ee7,0x1a09100b84ce5,0x34141b018204ce7,0x639048a84ce5,0x6291a8284ce5,0x631048a84ce5,0x62d048a84ce5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x8 : check [2,8,2] tails w2x8=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x9 : List ℕ := [0x1207010e88ae5,0x3209000e84d05,0x6412000d0640d07,0x4080085c8905,0x1010031a8684ce6,0x2002370e04c0906,0x18641200090640d07,0x54003b040480d06,0x1219000c84d05,0x1014008cc4905,0x1200170684d05,0x85c12020e0400907,0x1c08018644d06,0x4010011e04c0906,0x200237098400906,0x1211000c84d05,0x24002e0d0380d06,0xc3209000384d06,0x3810030a8380d07,0x209010408905,0x1a09000e84d05,0x102002170e02c0907,0x1408018e44d05,0x3010011e04c0906,0x302e080a0044906,0x120d000c84d05,0x4010011e02c0906,0x301017080044906,0x2c2009098084906,0x1a09000b84d05,0x3412001d0280d06,0x6290c8284d05,0xc12000a8284d06,0xc1203070284d06,0xc1200068284d06]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x9 : check [2,9,1] tails w2x9=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x10 : List ℕ := [0x7110e88ae4,0x16008ec4f24,0x2c011d85c0f25,0x10dc8923,0xc33010f048e5,0x2c011d8480f25,0x16190044f24,0x1426001d8480f06,0x2616000c80f25,0x815000c84d05,0xf000ec4f24,0x2c011e0380f25,0xf000d84f24,0x1e001d8480f25,0x1e130b0004f25,0x1e13000c80f25,0x1e001e0380f25,0x16008bc4f24,0xf198004f24,0x8c08923,0xb000ec4f24,0x16001d85c0f25,0xa008d84f24,0x14011d8480f25,0x16130b0004f25,0x1613000c80f25,0x14011e0380f25,0x1e17050004f25,0x1e13050004f25,0xb000bc4f24,0xb1d8000f25,0x11b0284f24,0x1198284f24,0x1178284f24,0xb008a84f24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x10 : check [2,10,0] tails w2x10=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 10) : ∀v∈tails,Evidence ([2,b,10-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k2x0
  · exact check_sound _ _ _ k2x1
  · exact check_sound _ _ _ k2x2
  · exact check_sound _ _ _ k2x3
  · exact check_sound _ _ _ k2x4
  · exact check_sound _ _ _ k2x5
  · exact check_sound _ _ _ k2x6
  · exact check_sound _ _ _ k2x7
  · exact check_sound _ _ _ k2x8
  · exact check_sound _ _ _ k2x9
  · exact check_sound _ _ _ k2x10
private def w3x0 : List ℕ := [0x80016892e4,0x10160116852e5,0x32012d85c1105,0x18001585304,0x150096c5104,0x2a012d85c1105,0x150095c5104,0x426031d84c1106,0xc2a19098045106,0x11489303,0x10100016852e5,0x32012e83c1105,0x110095c5104,0x2a012e83c1105,0x2a190093c1105,0xc2a11098045106,0x22012e83c1105,0x190093c5104,0x150093c5104,0x10001385304,0xd0096c5104,0x32012d82c1105,0xd0c8849104,0x2a012d82c1105,0x1a19098049105,0xd0a8849104,0x22012d82c1105,0x1a190093c1105,0x1a11098049105,0xd088849104,0x16032d82c1105,0xd1c8049104,0xd1a8049104,0xd188049104,0x20d018ac5105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,9] tails w3x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x1 : List ℕ := [0x60016892e4,0xc002b06852e5,0x1c04001d05852e6,0xe180015852e5,0xc140016852e5,0x1004580e04812e6,0xe140015852e5,0x101828120d00052e7,0xc180014852e5,0x4260004892e5,0xa022806852e5,0x18005c0c03812e6,0xe100015852e5,0x1004500d04812e6,0x1830002704812e6,0xe100014852e5,0x1804001e03852e6,0xc180013852e5,0xc140013852e5,0xc100013852e5,0x18060016852e5,0x601800180d00052e7,0xe0c0015852e5,0x601800140d00052e7,0x300c180900092e6,0x300c140900092e6,0x601800100d00052e7,0x3020180200052e7,0x300e100900092e6,0xc0c0013852e5,0x304c000d00052e6,0x101800020c02852e7,0x18260900092e5,0x101c00020802852e7,0xc48010682c50e6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,8] tails w3x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x2 : List ℕ := [0x71096c90c4,0x2e03220ec50c5,0xc08211d85c50c6,0x32071095c50c5,0xe350096c50c5,0x181c72130d80450c7,0x8350095c50c5,0x181c6a130d80450c7,0xe390094c50c5,0x203120cc90c5,0x2201228ec50c5,0x85c063d0881050c7,0x8310095c50c5,0x181062130e80450c7,0x84c06310b81050c7,0x8310094c50c5,0xc0e211e83c50c6,0xe390093c50c5,0xe350093c50c5,0x22041093c50c5,0x1a071096c50c5,0xd038040c190d80450c8,0x1a041095c50c5,0xd0205402060d80450c8,0x183432130288450c7,0x1a041094c50c5,0xd0200422060d80450c8,0x83422190288450c7,0x685402110288450c7,0x1a071093c50c5,0x689002060d80450c7,0x659038ac50c5,0x655020ac50c5,0x651020ac50c5,0x4062d020ac50c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,7] tails w3x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x3 : List ℕ := [0x42097490a4,0x42e031e89090a6,0x46e3d0181090a6,0x12316490a4,0x2530e89090a5,0x4ae1d0a81090a6,0xc02350b89c90a6,0x1804661d0981090a7,0x426360189c90a6,0xc04010214c90a6,0xc22011e89490a6,0x49e1b0c81c90a6,0x6591781890a5,0x84c063d0801090a7,0x186422011981890a7,0xc2a2e0089890a6,0x49e1d0881090a6,0x186422011781890a7,0xc02330889890a6,0x12294490a4,0x416031e89090a6,0x4ae1d0681090a6,0x16171191c90a5,0x80c661d0581090a7,0x2c26160191c90a6,0x16131191090a5,0x49e1d0681090a6,0x34320e0091890a6,0x342a0e0091890a6,0x160f1191c90a5,0x34025d0581090a6,0x16360191c90a5,0x16330191090a5,0x162f0191c90a5,0x1804000b0689890a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,6] tails w3x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x4 : List ℕ := [0x2221f09284,0x560e09cd285,0x6c3c0101cd286,0x22b11cd284,0x4540e090d285,0x8a81c0b810d286,0x2c320111cd285,0x800641c0901cd287,0x560a09cd285,0x319118d285,0x4500e090d285,0x1040003c0b810d287,0x2c2e0111cd285,0x8601c0a010d287,0x8a01709010d286,0x45009090d285,0x8603c00010d286,0x203800110d285,0x203400110d285,0x227118d284,0x42c0e090d286,0x8b01c05010d286,0x14161111cd285,0xa41a06018d286,0x30301400114d286,0x814011909cd286,0x8a01c05010d286,0x30201800110d286,0x30201400110d286,0x140e1111cd285,0x828043c0501cd287,0x14360111cd285,0x14320111cd285,0x142e0111cd285,0x8140116090d286]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,5] tails w3x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x5 : List ℕ := [0x249f08e84,0x4580d0a4ca85,0x8701a0c024ca87,0x21b124ce85,0x4540d0a4ca85,0x1808681a0c024ca87,0x6550c0a0ca85,0x1854043d09820ca87,0x2a3901120ca85,0x29920ce84,0x6510e8a0ca85,0x8b01a08824ca86,0xc22011c0a0ca86,0x8a81a08824ca86,0x83c2616018a0ce87,0x2a3101120ca85,0x80c621d08820ca87,0xc2238008a0ca86,0x82235008a0ca86,0x1e02170a4ce86,0xc042c0d0a4ca86,0xcb21d06020ca86,0xc18001c0a4ca86,0x8a81a06824ca86,0x342a1901120ca86,0x1a1511120ca85,0xca21d06020ca86,0x8342219010a0ca87,0x34221301120ca86,0x181011924ca85,0x834043d06820ca87,0x183801924ca85,0x1a3501120ca85,0x183001924ca85,0xc1801168a0ca86]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x5 : check [3,5,4] tails w3x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x6 : List ℕ := [0x82096c8ea4,0x6580e8a08aa5,0xcb01d0c8208aa6,0x80200049588ea6,0xc2a021e8a08aa6,0xcb01d0a8208aa6,0x6550c0a08aa5,0xc6a3d010208aa6,0xc04380a8a08aa6,0x1249488ea4,0x6510e8a08aa5,0xca21d0c0208aa6,0x6510c0a08aa5,0x1808621d0a8208aa7,0x180868110c0248aa7,0x4510a8a08aa5,0x100c621d088208aa7,0x80c6218088208aa7,0xc2233010a08aa6,0xc02000413c8ea6,0xc1a021e8a08aa6,0x100c701d068208aa7,0x1a19111208aa5,0xcaa1d060208aa6,0x343213011208aa6,0x1a15111208aa5,0x1808621d068208aa7,0x8342219010a08aa7,0x342213011208aa6,0x1a11111208aa5,0x34045d068208aa6,0x1a39011208aa5,0x1a35011208aa5,0x1a31011208aa5,0x1808020c058a088a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x6 : check [3,6,3] tails w3x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x7 : List ℕ := [0x81096c8ec4,0x83003148e84ac6,0x810231e8644ac6,0x1148d88ec5,0x2a02240e84ac5,0x1854043d0c0204ac7,0x655040e04ac5,0xc12221e8504ac6,0x1239011504ac5,0x1233001484ec5,0x1231011684ac5,0x182462180d0084ac7,0xc1231010e04ac6,0x8a21d0a8204ac6,0x18087015088204ac7,0x1231011504ac5,0xc12221d0404ac6,0x81038018c44ac6,0x454048c44ac5,0x200140bc8ec5,0x1a09111684ac5,0xd0480832080e8084ac8,0x1a09111604ac5,0xd0480810150e8084ac8,0x18342a18040884ac7,0x1a09111504ac5,0xd0484404080e8084ac8,0x18342218040884ac7,0x68440415040884ac7,0x1808119444ac5,0x68a404080e8084ac7,0x659048b04ac5,0x6491a8304ac5,0x651048b04ac5,0x8062d048b04ac6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x7 : check [3,7,2] tails w3x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x8 : List ℕ := [0x90117088e4,0x83008018e84ae6,0x810031e8644ae6,0x4280085c88e5,0x10032a8684ae5,0x2006550d0600ae6,0x10032a8604ae5,0x2406021e8504ae6,0x1219011504ae5,0x10140094c48e5,0x1211011684ae5,0x182422180d0084ae7,0xc1211010e04ae6,0x2404540e8440ae6,0x182404380a0440ae7,0x1211011504ae5,0xc12021d0404ae6,0x81018018c44ae6,0x12022a0444ae5,0x2290104088e5,0x1a09011684ae5,0x183412180d0084ae7,0x3412190c0088ae6,0x682404150d0084ae7,0x3412150c0088ae6,0x120d011504ae5,0x682404110d0084ae7,0x3412110c0088ae6,0x3010140880c8ae6,0x3010100880c8ae6,0x3452020d0084ae6,0x1a290c0088ae5,0xc52020a8304ae6,0x18280880c8ae5,0x850010602c48e6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x8 : check [3,8,1] tails w3x8=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x9 : List ℕ := [0x4001688ce4,0x18019684b04,0x830031d0600b06,0x9588f03,0x815001684ce5,0x32022e8500b05,0x14019644b04,0x2a022e8500b05,0x19011504b04,0x13001484f04,0x11011684b04,0x830031d0440b06,0x611010e04b05,0x2a022d0400b05,0xc22150c0084b06,0x11011504b04,0xc22021d0440b06,0x418018c44b05,0x15011404b04,0x13c8f03,0xd011684b04,0x32022d0300b05,0xd0c8888b04,0x2a022d0300b05,0x1a150c0088b05,0xd0a8888b04,0x22022d0300b05,0x1a110c0088b05,0x1a110a8088b05,0xd088888b04,0x18032d0300b05,0xd1c0088b04,0xd1a8088b04,0xd188088b04,0x20c010ac4905]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x9 : check [3,9,0] tails w3x9=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 9) : ∀v∈tails,Evidence ([3,b,9-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k3x0
  · exact check_sound _ _ _ k3x1
  · exact check_sound _ _ _ k3x2
  · exact check_sound _ _ _ k3x3
  · exact check_sound _ _ _ k3x4
  · exact check_sound _ _ _ k3x5
  · exact check_sound _ _ _ k3x6
  · exact check_sound _ _ _ k3x7
  · exact check_sound _ _ _ k3x8
  · exact check_sound _ _ _ k3x9
private def w4x0 : List ℕ := [0x9ec90e3,0x16011e852e4,0x23d05852e4,0x6190095c50e5,0x4140016852e5,0x868180d00052e6,0x4140015852e5,0x4341d00052e5,0x4180014852e5,0x19cc90e3,0x10001e852e4,0x7c0c03812e5,0x4100015852e5,0x868100d00052e6,0x864180800052e6,0x4100014852e5,0x23e03852e4,0x4180013852e5,0x4140013852e5,0x6110093c50e5,0xc001e852e4,0x3030001d00052e6,0xc0c080d2e4,0x3028001d00052e6,0x18180a000d2e5,0xc0a080d2e4,0x3020001d00052e6,0x181808000d2e5,0x181408000d2e5,0xc08080d2e4,0x2c1d00052e5,0xc1c000d2e4,0xc1a000d2e4,0xc18000d2e4,0x23602852e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,8] tails w4x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x1 : List ℕ := [0x6001e892c4,0xa16011e852c5,0x101c04001d05852c7,0x1c04180015852c6,0x80c140016852c6,0x109830120d00052c7,0x80c181900092c6,0x109828120d00052c7,0x80c180014852c6,0x4460004892c5,0xc10001e852c5,0x203008003a0b03812c8,0x1c04100015852c6,0x109820120d00052c7,0x102c023804812c6,0x80e100014852c6,0x101804001e03852c7,0x1804180013852c6,0x80e101900092c6,0x1804100013852c6,0xc0c001e852c5,0x601830001d00052c7,0x1c040c0015852c6,0x601828001d00052c7,0x109830140500052c7,0x80c0c0014852c6,0x601820001d00052c7,0x109830100500052c7,0x109c28100500052c7,0x18040c0013852c6,0x304c001d00052c6,0x109800020c02852c7,0x4660a02852c5,0x109c00020802852c7,0xc88010682c50c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,7] tails w4x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x2 : List ℕ := [0x4109f490a4,0x18040e390d88450a7,0x27d028e450a5,0xc0206108e490a6,0x181c6a010d88450a7,0x3008106a1b0c00450a8,0x40c330196450a6,0xe213d85450a5,0x18102a250c00490a7,0xc0401128d490a6,0x18040e310d88450a7,0x38e4023d0700450a7,0x41e061196450a6,0x30081c6a1d0700450a8,0x18c432130288450a7,0x181c2a260700490a7,0x27b030c450a5,0x42e051194450a6,0x40a330194450a6,0xc0205108c490a6,0x10041a041d88450a7,0x189c721a0580450a7,0x416061196450a6,0x18906a1a0580450a7,0x30103432130288450a8,0x816051195450a6,0x1890621a0580450a7,0x30083422180288450a8,0x30684404130288450a8,0x416051194450a6,0x2661d83450a5,0xc0257028b450a6,0x80253028b450a6,0x8024f028b450a6,0x1004062d020ac50a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,6] tails w4x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x3 : List ℕ := [0x6201e89284,0x6c021d0989286,0x2030607a05020009288,0x329609284,0x800520e09c9286,0x203860281d028809288,0x18b023090009286,0x1818a81d090009287,0x3038186817090009288,0x80001121509286,0x5c021d0989286,0x203040301d020809288,0x85617808d285,0x203040281d020809288,0x1018ae11090009287,0x10301c6811090009288,0x2038407a05020009288,0xa4e1c808d285,0x1ca021090009286,0x321409284,0x54021e09c9286,0xc03004301d020809288,0x8181818120809287,0xc03004281d020809288,0x1030302818020809288,0x8181814120809287,0xc03840021d020809288,0x1806008143011020009289,0x3038302810028809288,0x181c1810128809287,0x6098021d020809287,0xc1305c0a03020009288,0x1834001949285,0xc130040a11020009288,0x10001803150989287]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,5] tails w4x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x4 : List ℕ := [0x107a1d81cc265,0x18f01d0d024c066,0xc781d024c065,0x10781c810c265,0x18fa140d024c066,0x10ea1a0c020c266,0x12750c098c065,0x1ce81d09824c066,0xe770a0a4c065,0xe720a8a0c265,0x1ce01d0e024c066,0x20f01a08810c266,0x12710c098c065,0x20e2120e810c266,0x4160220909010c267,0xc710a0a4c065,0x30c00e310d024c067,0x12711c018c065,0xc74088a4c065,0x107008890c265,0x18093e890c065,0x20f01a06810c266,0x126d0c098c065,0x20e81a06810c266,0x20f01406810c266,0x1a063a0a4c065,0x20e21d05010c266,0x4160220905010c267,0x20e01406810c266,0x127116018c065,0x38300c5d05824c067,0xd04860100915818c068,0x38d01a0615824c067,0x24e20c05818c066,0x3414083601cc266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x4 : check [4,4,4] tails w4x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x5 : List ℕ := [0x9201f08e84,0x46e001d8a08e86,0x495c041d0b0008e87,0x40002149588e86,0x64011e0a48e86,0x10484c2e1d040808e88,0x8242e35040808e87,0x4663b000a08e86,0x2637001a08e85,0x3414c8e84,0x24f0d8a08e86,0x10249e1d0b0008e87,0x125718000ce85,0x10484c1e1d040808e88,0x824aa100b0008e87,0x262f001a08e85,0x8124f1e0008e86,0x104e1c804ce85,0x1048bc2a10040008e88,0x400031413c8e86,0x456001d8a08e86,0xb0480c2e1d040808e88,0x18241617140808e87,0xb0484c061d040808e88,0x282416009a48e86,0x1613101a08e85,0xb0480c1e1d040808e88,0x30482c1e17040808e88,0x281c12009a48e86,0x1824160f140808e87,0x58a4061d040808e87,0x1637001a08e85,0x1633001a08e85,0x162f001a08e85,0x10041803158a08887]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x5 : check [4,5,3] tails w4x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x6 : List ℕ := [0x9111f088a4,0x10a030090e08448a7,0x12223e05c48a5,0xc0202140dc88a6,0x100410340e88448a7,0x10a06e1d0900448a7,0x810340095c48a6,0x824443d0085048a7,0x830081094c48a6,0x80208110cc88a6,0x10a020090e08448a7,0x40e0023c0880448a7,0x18081030008dc48a7,0x4080085038090880448a9,0x10c030120488448a7,0x810300094c48a6,0x452221e04048a6,0x8001237010c048a7,0x12330114048a6,0x80001148c088a6,0x180418081e08448a7,0x10a0701a0580448a7,0xc18081095c48a6,0x10a0681a0580448a7,0x20083030120488448a8,0x818081094c48a6,0x10a0601a0580448a7,0x20003020170488448a8,0x20604002120488448a8,0x16091114048a6,0x4681d02c48a5,0x40458040ac48a6,0x40454040ac48a6,0xc0450040ac48a6,0x1000022b048a84ea7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x6 : check [4,6,2] tails w4x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x7 : List ℕ := [0x8009ec8ec4,0x412170117048c6,0x82402021e06048c7,0x249000588ec5,0x1213011f048c5,0x10a028170e80448c7,0x810140095c48c6,0x102004011e04c48c7,0x2004180094c48c6,0x240213001484ec6,0x86008008f048c6,0x10a020170e00448c7,0x85010008dc48c6,0x10c012140e00448c7,0x2030013984008c6,0x2004100094c48c6,0x102004011e83c48c7,0x45217010c048c6,0x412130114048c6,0x480083c8ec5,0x1808009f048c5,0x602030011e00448c7,0x8100c0095c48c6,0x602028011e00448c7,0x10a030140580448c7,0x20040c0094c48c6,0x602020011e00448c7,0x10a030100580448c7,0x10a028100580448c7,0x4120b0114048c6,0x3050011e00448c6,0x10a002020c02c48c7,0x10a002020a02c48c7,0x4680802c48c5,0x49200058284ec6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x7 : check [4,7,1] tails w4x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x8 : List ℕ := [0x1ec8ee3,0x18009f048e4,0x13e06048e4,0x9d88ee3,0x13011f048e4,0xc72150d0004ce6,0x4140095c48e5,0x23e04c48e4,0x4180094c48e5,0x213001484ee5,0x4100097048e5,0xc720e0d0004ce6,0x430008dc48e5,0xc6a0e0d0004ce6,0xc7215070004ce6,0x4100094c48e5,0x23e83c48e4,0x237010c048e5,0x2130114048e5,0x1bc8ee3,0xc009f048e4,0x3432001d0004ce6,0xc0c084c8e4,0x342a001d0004ce6,0x1a190a800cce5,0xc0a084c8e4,0x3422001d0004ce6,0x1a1908800cce5,0x1a1508800cce5,0xc08084c8e4,0x22c1e00448e5,0xc1c004c8e4,0xc1a004c8e4,0xc18004c8e4,0x3368304ae4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x8 : check [4,8,0] tails w4x8=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 8) : ∀v∈tails,Evidence ([4,b,8-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k4x0
  · exact check_sound _ _ _ k4x1
  · exact check_sound _ _ _ k4x2
  · exact check_sound _ _ _ k4x3
  · exact check_sound _ _ _ k4x4
  · exact check_sound _ _ _ k4x5
  · exact check_sound _ _ _ k4x6
  · exact check_sound _ _ _ k4x7
  · exact check_sound _ _ _ k4x8
private def w5x0 : List ℕ := [0x2001e892c4,0x160126852c4,0x24d05852c4,0x4380015852c5,0x4340016852c5,0x8b0120d00052c6,0x4381900092c5,0x8a8120d00052c6,0x4380014852c5,0x11c892c4,0x100026852c4,0x49a0b03812c5,0x4300015852c5,0x868100d00052c7,0x864180800052c7,0x4300014852c5,0x24e03852c4,0x4380013852c5,0x4301900092c5,0x4300013852c5,0xc0026852c4,0x103030001d00052c7,0xc0c08112c4,0x103028001d00052c7,0x18180a00112c5,0xa0124852c4,0x103020001d00052c7,0x18180800112c5,0x18100a00112c5,0xc0808112c4,0x28047a0102812c6,0xc1c00112c4,0xc1a00112c4,0xc1800112c4,0x2033682c50c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,7] tails w5x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x1 : List ℕ := [0x803009f490a5,0x1806590d88450a6,0xe191d00510a5,0x70c90510a4,0x189004150d88450a7,0x3120042a1b0c00450a8,0x1032150c00510a6,0x181004151d80490a7,0x30200832150980490a8,0xc00019cc90a5,0x189c02110d88450a7,0x303864023d0700450a8,0x1032110c00510a6,0x3138042a1d0700450a8,0x30384432000980490a8,0xc6a260700490a6,0x8111d00510a5,0x1c22190700510a6,0x1c22150700510a6,0x40890510a4,0x30681004010d88450a8,0x340e190d00510a6,0x3408190c00510a6,0x3408150d00510a6,0x101a150c00510a6,0xd0200800150980490a8,0x3408110d00510a6,0x1c1a190700510a6,0x1c1a150700510a6,0x340e110700510a6,0x1a240d00510a5,0x1a240c00510a5,0x689004000980490a7,0x1a270700510a5,0x1002023602852a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,6] tails w5x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x2 : List ℕ := [0x614a748084,0xc380e8a50085,0xe391d0210285,0x61c1250084,0x18521d1a024c086,0x1c721a0a8210286,0x146c120c8250486,0x1c523a090a08286,0x20a42c1209824c487,0x1007149cc8085,0xe300e8a50085,0x38e4101a07020c287,0x836178250485,0x10621a0a8210286,0x20a4321207824c487,0x20a41c1209824c487,0x8311d0210285,0x105c16078250486,0x105c12078250486,0x7181250084,0x18061e8a50085,0x38a4301a05020c287,0x240c2c0c0a4c086,0xd020240e1a09020c288,0x1454120c8250486,0x704818181409824c088,0x7088240e1a05020c288,0x105416078250486,0x105412078250486,0x240e2c080a4c086,0x7068240e1a05020c288,0x20a0320c06820c287,0x70401c1a1505020c288,0x38a0220a06820c287,0x10520b050a4c486]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,5] tails w5x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x3 : List ℕ := [0x62e924c084,0xa570e0a0c685,0x14ae1c0b820c686,0x62c124c084,0xa5c19820c685,0x305c0a3c09020c687,0x18ae130b020c686,0x18a61c09020c686,0x18a61609020c686,0x6249d48084,0xc4f0e0a0c685,0x14ae1c08020c686,0x1820051b0a0c686,0x189e1c09020c686,0x14ac1308020c686,0x14a61009020c686,0x189e1c07820c686,0x142c06180a0c686,0x149e1308020c686,0x728124c084,0x107c158148685,0x305c0a3c05020c687,0x14062b8a0c685,0x18a61c05020c686,0x14ae1405820c686,0x302c0a3309020c687,0x189e1c05020c686,0x305c200515020c687,0x189e1205820c686,0x1805278a0c685,0x2c0c5c05020c686,0x18ae0a05820c686,0x14a60c05020c686,0x18a00a05820c686,0x1a06260a4c085]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x3 : check [5,3,4] tails w5x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x4 : List ℕ := [0x82d11cc284,0x10580d090c285,0x20ac1a0c01cc286,0x20ac190c01cc286,0xe7a190208285,0x20b21a0a01cc286,0x10520c89cc285,0xe7a090a08285,0x1c7207190a08286,0x7341488284,0x105a18010c285,0x209c1a0c81cc286,0x104e0c89cc285,0x20a41a0881cc286,0x24a61607810c486,0x1c2204290a08286,0x209c1a0701cc286,0x104e1c81cc285,0x209c120881cc286,0x82711cc284,0xe7a150208285,0x20b21a0601cc286,0x104a0c89cc285,0x20a41a0681cc286,0x20ac140681cc286,0x1a082909cc285,0x209c1a0681cc286,0x20b20e0601cc286,0x209c120681cc286,0x209c110501cc286,0x30105a05010c286,0x2832082601cc286,0x20a40d0501cc286,0x209c0d0601cc286,0x1a082509cc285]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x4 : check [5,4,3] tails w5x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x5 : List ℕ := [0xc081e114c685,0x10360e0990685,0x10361e0190685,0x81b1190684,0x1810340e094c686,0x3820701a09010c287,0x2068180b8150686,0x18503c0a0948686,0x182e0819094c686,0xa48128d08685,0x10300e0950685,0x205c1a0b01d0286,0x1036178190685,0x409c281a08810c287,0x206818088110286,0x18200819094c686,0x10301e0150685,0x10301b8150685,0x20640e078190686,0x8181150684,0x18081e0950685,0x3860103a05010c287,0x2058180b8150686,0x803820281a06810c288,0x2810390a01d0286,0x204c0b0a094c686,0x3820621a05010c287,0x205818088110286,0x301032088110286,0x20540e078190686,0x3030103c05014c687,0x30206e0a06014c687,0x4094280b06014c687,0x3040160815014c687,0x204c0b05098c686]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x5 : check [5,5,2] tails w5x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x6 : List ℕ := [0x1203011e88aa5,0x8a400170d8804ea7,0x12171e8010ea5,0x90c9090aa4,0x2002530d8804ea6,0x10485c003c0a8004ea8,0x2024160c8050ea6,0x104804003b008484ea8,0x240237001484ea6,0x18240401018d08aa7,0x8a4040f0d8804ea7,0x10485c003b080004ea8,0x10480c040f000d84ea8,0x10484c003b080004ea8,0x20240e0c8050ea6,0x24022f001484ea6,0x100e1d0050ea5,0x400c0416008bc4ea8,0x24260f080010ea6,0x80810d0aa4,0x10582404000d8804ea8,0x2c12170e8010ea6,0x2014160c8050ea6,0x2810120d0050ea6,0x2c12170a8010ea6,0x2c12130a8010ea6,0x2c120f0e8010ea6,0x241617080010ea6,0x2c1213080010ea6,0x24160f080010ea6,0x16290e8010ea5,0x14280c8050ea5,0x16290a8010ea5,0x1629080010ea5,0x200601358284ea6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x6 : check [5,6,1] tails w5x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x7 : List ℕ := [0x2009f088c4,0x1800a7048c4,0x14e06048c4,0x1011dc88c4,0x130127048c4,0x8a8170e00448c6,0x4340095c48c5,0x24e04c48c4,0x4341b80488c5,0x4340094c48c5,0x4300097048c5,0x80860180e00448c7,0x450008dc48c5,0x80860140e00448c7,0x100460180a00448c7,0x2331800888c5,0x24e83c48c4,0x257010c048c5,0x2330114048c5,0x2009c088c4,0xc00a7048c4,0x103030011e00448c7,0xc0c08508c4,0x103028011e00448c7,0x18180a00508c5,0xc0a08508c4,0x103020011e00448c7,0x18180800508c5,0x18140800508c5,0xb0788908c4,0x2c047c0102c08c6,0xc1c00508c4,0xc1a00508c4,0xc1800508c4,0x2023602c48c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x7 : check [5,7,0] tails w5x7=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([5,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
  · exact check_sound _ _ _ k5x3
  · exact check_sound _ _ _ k5x4
  · exact check_sound _ _ _ k5x5
  · exact check_sound _ _ _ k5x6
  · exact check_sound _ _ _ k5x7
private def w6x0 : List ℕ := [0x42e882a3,0x32082d0a082a5,0x191d02142a4,0xc92142a3,0x105a1a82082a5,0x20721a0a820c2a6,0x10191a82102a5,0x109a0484842a5,0x642a0819020c2a6,0x15042c842a4,0x22082d0a082a5,0x20b4190882082a6,0x32110c02142a5,0x20621a0a820c2a6,0x64220819020c2a6,0x442a0819020c2a6,0x111d02142a4,0x22190702142a5,0x10111a82102a5,0x892142a3,0x201a1a14820c2a6,0x1a190d02142a5,0xd0c8a142a4,0x201a1a0a82102a6,0x1a190a82142a5,0x342a0819020c2a6,0x1a110d02142a5,0x1a190882142a5,0x1a110a82142a5,0xd088a142a4,0xd1d02142a4,0xd1c82142a4,0xd1a82142a4,0xd1882142a4,0x122b050a4c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,6] tails w6x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x1 : List ℕ := [0x604a7480a4,0xe190d0a102a5,0xe191d02102a5,0x60c12500a4,0x10101a1a820c2a6,0x1c321a0a82102a6,0xe191a82102a5,0x382074150902082a7,0x3820321509020c2a7,0xe08049cc80a5,0x8110d0a102a5,0x1032110d02102a6,0xe191882102a5,0x10221a0a82102a6,0x2058120e09824c4a7,0x2020221509020c2a7,0x8111d02102a5,0x8111c82102a5,0x8111a82102a5,0x70812500a4,0x80d0d0a102a5,0x1c1a190d02102a6,0xe0d0c8a102a5,0x101a1a0a82102a6,0x1818180a02500a6,0x401c1a1509020c2a7,0x101a110d02102a6,0x1818180882500a6,0x1c18100a02500a6,0x80d088a102a5,0x1a240d02102a5,0x80d1c02102a5,0x200e12068a0c2a6,0xe0d1702102a5,0x240e0b060a4c0a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,5] tails w6x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x2 : List ℕ := [0x41d120c2a4,0x8360d8a4c4a5,0x106c1b0b024c4a6,0x71c920c2a4,0x83b19024c4a5,0x600c3d09824c0a6,0x83619824c4a5,0x40481036120982484a8,0x106c1209824c4a6,0x7141c882a4,0xa2e0d8a4c4a5,0x18701d08024c0a6,0x82e0b0a4c4a5,0x1c601d09824c0a6,0x1c601809824c0a6,0x105c1209824c4a6,0x145c1b07024c4a6,0xa36070a4c4a5,0xa2e19824c4a5,0x418920c2a4,0x14041d8a4c4a5,0x600c3d05824c0a6,0x1a051b0a4c4a5,0x300e3d09824c0a6,0x18701306024c0a6,0x28083209824c4a6,0x1c601d05824c0a6,0x186e1106024c0a6,0x1c601306024c0a6,0x1604170a4c4a5,0x28083b05824c4a6,0x282c0b020a4c4a6,0x833050a4c4a5,0x281c0b020a4c4a6,0x1604150a4c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x2 : check [6,2,4] tails w6x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x3 : List ℕ := [0x82216882a4,0x10570e09486a5,0x105c0b89486a5,0x82216082a4,0x10540e09486a5,0x20b8170a01486a6,0x10540b89486a5,0xc5c090a086a5,0x10570a09486a5,0x72414882a4,0x10500e09486a5,0x20b8160801486a6,0x10500b89486a5,0x20b8140801486a6,0x40502e0f0409486a7,0x104f0a09486a5,0x105c0809486a5,0x10560809486a5,0x10520809486a5,0x82393882a4,0x104c0e09486a5,0x20b8160601486a6,0x2018081b89486a6,0x4050161c0409486a7,0x20ae120601486a6,0x16082a09486a5,0x20b80f0601486a6,0x40302e0f0409486a7,0x4040240b0409486a7,0x104a0809486a5,0x30161c0411486a6,0x10570609486a5,0x6020240b0409486a7,0x1e082609486a5,0x16082609486a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x3 : check [6,3,3] tails w6x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x4 : List ℕ := [0x91d910c4a4,0x123b1b810c4a5,0x24721b0c814c4a6,0x246c170c810c4a6,0x12330d890c4a5,0x246c1b0a810c4a6,0x12330b090c4a5,0x14123b0989084a6,0x123609890c4a5,0x829120cc84a5,0x122f0d890c4a5,0x245e1b0b010c4a6,0x122f0b090c4a5,0x24661b07810c4a6,0x24661607810c4a6,0x1e091a890c4a5,0x245e1b07810c4a6,0x122f1b010c4a5,0x123307890c4a5,0x917910c4a4,0x16091d890c4a5,0x246c1b06810c4a6,0x16091b090c4a5,0x24661b05010c4a6,0x246c1505810c4a6,0x140919890c4a5,0x245e1b05010c4a6,0x245e1905810c4a6,0x24660e05810c4a6,0x122b07890c4a5,0x2c123b05010c4a6,0x246c0d05810c4a6,0x2c260a04890c4a6,0x122e05890c4a5,0x1a0816090c2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x4 : check [6,4,2] tails w6x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x5 : List ℕ := [0x12050d910c4a5,0x12190d89504a5,0x12191d81504a5,0x90c91504a4,0x12130d89104a5,0x2432150d81504a6,0x2426160b81104a6,0x2824261b09810c4a7,0x2426160981104a6,0x8290214c84a5,0x120f0d89104a5,0x24321b0881504a6,0x12191701504a5,0x242a1b0881504a6,0x241e160a81104a6,0x242a0e0a81504a6,0x120f1d81104a5,0x120f1b01104a5,0x241e150781104a6,0x90791104a4,0x120b0d89104a5,0x241a190d81504a6,0x2416160b81104a6,0x3412150d81504a6,0x2416160981104a6,0x2c12130a81104a6,0x241a1b0881504a6,0x24160f0b01104a6,0x2c12150781104a6,0x120b0789104a5,0x1a290d81504a5,0x120b1b01104a5,0x16290a81104a5,0x120d1701504a5,0x14100b06094c6a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x5 : check [6,5,1] tails w6x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x6 : List ℕ := [0x71d110c2a4,0xe180d09102a5,0x181d01142a4,0xc11142a3,0xe140d09102a5,0x1c30140d01102a6,0x181901142a4,0x141d01142a4,0x30140901142a5,0xa11142a3,0x80e0d09d02a5,0x1c301a0801102a6,0x8181801102a5,0x1c281a0801102a6,0x28180881142a5,0x141881142a4,0xe1d01d42a4,0xe0e1b01d02a5,0xe1a01d42a4,0x711d42a3,0xe0c0d09102a5,0x18180d01142a5,0xc0c09142a4,0x14120d01d42a5,0x18180a01142a5,0xc0a09142a4,0x140e0d01d42a5,0x18180881142a5,0x18140881142a5,0xa0709d42a4,0xc1d01142a4,0xc1c01142a4,0xc1a01142a4,0xc1881142a4,0x140616094c6a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x6 : check [6,6,0] tails w6x6=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([6,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
  · exact check_sound _ _ _ k6x2
  · exact check_sound _ _ _ k6x3
  · exact check_sound _ _ _ k6x4
  · exact check_sound _ _ _ k6x5
  · exact check_sound _ _ _ k6x6
private def w7x0 : List ℕ := [0x10427086a4,0x4180e8a500a5,0x4181e82500a5,0xb92106a4,0x24041d1a024c0a6,0x2c1b0902504a6,0x2181a02500a5,0x10247a140982480a7,0x4808301409824c0a7,0x209041c886a5,0x4100e8a500a5,0x2c0e0d82504a6,0x2181802500a5,0x1c1b0902504a6,0x58120e09824c4a7,0x4808201409824c0a7,0x4101e82500a5,0x4101c02500a5,0x6101a02500a5,0x20792106a4,0x40c0e8a500a5,0x14160d82504a6,0x20c0c0a500a5,0x141b0902504a6,0x418180a02500a6,0x4808181409824c0a7,0x140e0d82504a6,0x418180802500a6,0xc18100a02500a6,0x60c080a500a5,0x20c1e82500a5,0x20c1c02500a5,0x20c1a02500a5,0x60c1802500a5,0x20020a058a0c6a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,5] tails w7x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x1 : List ℕ := [0xc020e924c0a5,0x1c06190d0a0c2a6,0x20002c1b0b024c4a7,0xc010c124c0a5,0x10061a1a820c2a6,0x3008301d09824c0a7,0x14021719020c6a6,0x90200036120982484a8,0x28042e1309020c6a7,0xe02049cc80a5,0x1006110d0a0c2a6,0x3804301d08024c0a7,0x18000f0b8a0c6a6,0x3808201d09824c0a7,0x20002c0e09824c4a7,0x30041e1309020c6a7,0x28001c1b07024c4a7,0x140417078a0c6a6,0x18020f19020c6a6,0xe0308124c0a5,0x1c000d0d0a0c2a6,0x3808301d05824c0a7,0x10060c0c8a0c2a6,0x3808181d09824c0a7,0x30002e1205820c6a7,0x20081a1509020c2a7,0x3808201d05824c0a7,0x30002c1005820c6a7,0x30041e1205820c6a7,0x1c060a088a0c2a6,0x2004141b05024c4a7,0x2000320b05024c4a7,0x140613050a4c4a6,0x20001c0b05024c4a7,0x10060b050a4c4a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x1 : check [7,1,4] tails w7x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x2 : List ℕ := [0x6041416882a5,0x40a370e0a086a6,0xa3c0b8a086a6,0x41416082a5,0x40c3c1902086a6,0x81478120b82086a7,0xe340c8a082a6,0x40c3c090a086a6,0xc3207190a082a6,0x6071414882a5,0xc2f0e0a086a6,0x101478170782086a7,0xe310c8a082a6,0x81478140782086a7,0x81c66180802480a7,0xc2207190a082a6,0xc3c078a086a6,0x80839088a082a6,0x80832088a082a6,0x4071413882a5,0x816051e0a086a6,0x85c141c030a086a7,0x14061b8a086a6,0x1878120582086a7,0x2c2e14028a086a7,0x41606190a086a6,0x83c181c028a086a7,0x302e0f028a086a7,0x1050160f028a086a7,0x41805178a086a6,0x80a3c058a086a6,0xc36058a086a6,0x82805158a086a6,0xa30058a086a6,0x41a06160a480a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x2 : check [7,2,3] tails w7x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x3 : List ℕ := [0x2091216c84a5,0x810370e09486a6,0x103a0c09082a6,0x2091215884a5,0x410340e09486a6,0x10247a180a81880a7,0xc10320c09082a6,0xc103a0a09082a6,0xc10380a09082a6,0x100009120cc84a6,0x410300e09486a6,0x18247a170881880a7,0x8102e0c09082a6,0x10247a150881880a7,0x10502e0f0409486a7,0xc22081a09082a6,0x8103a0889082a6,0x10380889082a6,0x10340889082a6,0x2091293884a5,0x418081e09486a6,0x834301d0489880a7,0x18081b89486a6,0x1854181d0489880a7,0x10601a130489880a7,0x416081a09486a6,0x10247a100681880a7,0x83430100489880a7,0x1844260c0489880a7,0x4102a0809486a6,0xc103a0609082a6,0xc32081609082a6,0x30280d0409082a7,0xc102e0609082a6,0x16081609486a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x3 : check [7,3,2] tails w7x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x4 : List ℕ := [0x10020e114c6a5,0x24021b1b810c4a6,0x4804321b0c814c4a7,0x40082e180b014c6a7,0x2400130d890c4a6,0x480c301d09818c0a7,0x2402130b090c4a6,0x4800261b09810c4a7,0x24001609890c4a6,0x1410010314886a6,0x24020f0d890c4a6,0x480c221d0c018c0a7,0x24020f0b090c4a6,0x48082a1d08818c0a7,0x48042a1808818c0a7,0x24000f09890c4a6,0x48041e1b07810c4a7,0x24060f1b010c4a6,0x24001307890c4a6,0x100008114c6a5,0x24000b0d890c4a6,0x480c301d05818c0a7,0x24060b0b090c4a6,0x48082a1d05818c0a7,0x48002c1505810c4a7,0x24020a09890c4a6,0x4808221d05818c0a7,0x48001e1905810c4a7,0x48001e1505810c4a7,0x24000b07890c4a6,0x4800161b05810c4a7,0x24001905890c4a6,0x4804260a05810c4a7,0x24000e05890c4a6,0x20000d06090c2a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x4 : check [7,4,1] tails w7x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x5 : List ℕ := [0xe020d110c2a5,0x6190d89504a5,0x6191d81504a5,0xc11102a4,0x2130d89104a5,0x8281c0c01506a6,0x426160b81104a6,0x2131d81104a5,0x426160981104a6,0x30a11102a4,0x20f0d89104a5,0x8201c0c01506a6,0x2191701504a5,0x828100e01506a6,0x820170901506a6,0x131781104a5,0x20f1d81104a5,0x20f1b01104a5,0x41e150781104a6,0x20711d02a4,0x20b0d89104a5,0x181c0c01506a6,0xc16160b81104a6,0x418140e01506a6,0x416160981104a6,0xb0989104a5,0x18100e01506a6,0xc160f0b01104a6,0x16130781104a6,0x60b0789104a5,0xb1d81104a5,0x60b1b01104a5,0xb1981104a5,0x60b1781104a5,0x10020a05890c4a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x5 : check [7,5,0] tails w7x5=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([7,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
  · exact check_sound _ _ _ k7x1
  · exact check_sound _ _ _ k7x2
  · exact check_sound _ _ _ k7x3
  · exact check_sound _ _ _ k7x4
  · exact check_sound _ _ _ k7x5
private def w8x0 : List ℕ := [0x1d924c4a4,0x360d8a4c4a5,0x2c3b018a4c4a5,0x31b124c4a4,0x3b19024c4a5,0xc721a09020c2a6,0x642c12008a4c4a6,0x480076120982484a7,0x58240319824c4a6,0x149cc84a4,0x2e0d8a4c4a5,0x44301a000a0c2a6,0x62e0b0a4c4a5,0xc621a09020c2a6,0x443015000a0c2a6,0x5c1209824c4a6,0x1c3b008a4c4a5,0x236070a4c4a5,0x1c32008a4c4a5,0x117124c4a4,0x2a0d8a4c4a5,0x34301a000a0c2a6,0x1a001b0a4c4a5,0xc5a1a09020c2a6,0x642a0c000a0c2a6,0x28240319824c4a6,0x34221a000a0c2a6,0x64220c000a0c2a6,0x442a0c000a0c2a6,0x1600170a4c4a5,0x143b008a4c4a5,0x28320a008a4c4a6,0x633050a4c4a5,0x281c0d008a4c4a6,0x1a01150a4c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x0 : check [8,0,4] tails w8x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x1 : List ℕ := [0x1002000496c84a6,0x1c30011e8a480a6,0x1c023d0c0a480a6,0xa031495884a5,0x1c043d1982480a6,0x305c3813000a086a7,0x1800320b8a086a6,0x1c043d098a480a6,0x142e02190a086a6,0x8001494c84a5,0x1c22011e8a480a6,0x305c201c000a086a7,0x141e021b8a086a6,0x30403813000a086a7,0x38443014008a480a7,0x141e02190a086a6,0x18063d080a480a6,0x182e00178a086a6,0x140434078a086a6,0x8011493884a5,0x1c18011e8a480a6,0x305c161c000a086a7,0x1c18011c0a480a6,0x302c3813000a086a7,0x30282817008a086a7,0x1c1802198a480a6,0x3040161c000a086a7,0x303c2e0c000a086a7,0x2830240f008a086a7,0x181803180a480a6,0x1c023d060a480a6,0x182e03160a480a6,0x180633060a480a6,0x1c2201160a480a6,0x101a01150a484a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x1 : check [8,1,3] tails w8x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x2 : List ℕ := [0x1224100ec84a5,0x247007108f440a6,0x244e3d008e040a6,0xa29118d884a5,0x1c5235008f440a6,0xc0247a130388440a7,0x1c5233018dc40a6,0x244c3d010d440a6,0x1c7009110cc40a6,0x1224100cc84a5,0x441226108f440a6,0x48e03a110308440a7,0x246007118dc40a6,0x88247a130308440a7,0x48d420180388440a7,0x186209110cc40a6,0x18523d008c440a6,0x186e09118c040a6,0x246606118c040a6,0x829108b884a5,0x301227108f440a6,0xc0247a0b0388440a7,0x301226118dc40a6,0x48d43a0c0388440a7,0x38e02a0b0488840a7,0x245607110cc40a6,0x48c43a0c0388440a7,0x585c0e310488840a7,0x30c42a0b0488840a7,0x245606118c040a6,0x30a43a08008b440a7,0x1c7009110ac40a6,0x186809108b440a6,0x400c29108b440a6,0x340e28110a842a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x2 : check [8,2,2] tails w8x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x3 : List ℕ := [0x2404030317480a6,0x202e001e09486a6,0x20043c0b89486a6,0x2404030395c80a6,0x2028011e09486a6,0xc0242a1d0089880a7,0x2024021b89486a6,0x20023c0a09486a6,0x2002370a09486a6,0x12021394c80a5,0x4010001e09486a6,0x88243a190089880a7,0x2020001b89486a6,0x88242a1d0089880a7,0x484c22190109880a7,0x20022f0909886a6,0x4004001c0809486a7,0x400404160809486a7,0x2028001789886a6,0x12011394080a5,0x3010001e09486a6,0x48303a190089880a7,0x2014021b89486a6,0x4854181d0089880a7,0x48302e150189880a7,0x2018011a09486a6,0x4844181d0089880a7,0x4844300c0089880a7,0x484c18110189880a7,0x2810021809486a6,0x20023c0609486a6,0x2002360609486a6,0x2024011609486a6,0x20022f0609486a6,0x2416021689880a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x3 : check [8,3,1] tails w8x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x4 : List ℕ := [0x11d910c4a4,0x4380d090c2a5,0x303a00090c2a5,0x46c170c810c4a6,0x4340d090c2a5,0x46c1b0a810c4a6,0x4320c090c2a5,0x283a01890c2a5,0x6380a090c2a5,0x19910c4a4,0x43a18010c2a5,0x3c2c1b01890c4a6,0x303100090c2a5,0x4c1e1b00090c4a6,0x4c321100094c4a6,0x4310a090c2a5,0x1c3a0109cc2a5,0x300018890c2a5,0x280018890c2a5,0x317910c4a4,0x42c0d090c2a5,0x2c2c1b01890c4a6,0x18001c090c2a5,0x2c261b00090c4a6,0x642a0b00094c4a6,0x1a021a090c2a5,0x2c1e1b00090c4a6,0x64220b00094c4a6,0x54220b00094c4a6,0x140218890c2a5,0x143a0109cc2a5,0x6380509cc2a5,0x28240d0109cc2a6,0x4310509cc2a5,0x1a0015890c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x4 : check [8,4,0] tails w8x4=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row8 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([8,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k8x0
  · exact check_sound _ _ _ k8x1
  · exact check_sound _ _ _ k8x2
  · exact check_sound _ _ _ k8x3
  · exact check_sound _ _ _ k8x4
private def w9x0 : List ℕ := [0x82097086a4,0x12590d88084a5,0x125b0c88084a5,0x82095886a4,0x2426091d88084a6,0x24b6190980084a6,0x2426091c88084a6,0x125b0988084a5,0x12590988084a5,0x82094886a4,0x124f0d88084a5,0x24b6190780084a6,0x241e091c88084a6,0x24b60f0980084a6,0x484c320f0488084a7,0x124f0a88084a5,0x125b0788084a5,0x2432091788084a6,0x242a091788084a6,0x82113c86a4,0x2416091d88084a6,0x24b6190580084a6,0x16092c88084a5,0x4854161b0488084a7,0x4864260b0488084a7,0x124d0988084a5,0x24b60e0580084a6,0x4864160f0488084a7,0x483c2a0d0488084a7,0x1a092788084a5,0x34161b0490084a6,0x32092588084a5,0x12550588084a5,0x124e0588084a5,0x180d1410082a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x0 : check [9,0,3] tails w9x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w9x1 : List ℕ := [0x12240016c84a5,0x1032081d08882a6,0x10103a0c88882a6,0xa091195884a5,0x10103a1a80882a6,0x285838130408886a7,0x1c10340c88082a6,0x202074150900882a7,0x386012080a08082a7,0x8091014c84a5,0x101c081d08882a6,0x28581e1c0408886a7,0x1c22081c08082a6,0x283c38130408886a7,0x8030202c100900486a8,0x203812080908882a7,0x10103a0888882a6,0x1c30081888082a6,0x1010320888882a6,0x8091093884a5,0x101a081d08882a6,0x2858161c0408886a7,0x1c1a081c08082a6,0x282838130408886a7,0x2858280c0408486a7,0x203412080908882a7,0x283c161c0408886a7,0x285818100408486a7,0x3040280b0408086a7,0x1c18081888082a6,0x1c103a0688082a6,0x386412080508882a7,0x1024081688882a6,0x204412080508882a7,0x101a091588084a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x1 : check [9,1,2] tails w9x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w9x2 : List ℕ := [0xe280016882a5,0x6012061e88480a6,0x1c501a0c08082a6,0x10041116482a5,0x1c7a280a80480a6,0x30a43a180980c80a7,0x242a071b88880a6,0x70401c34150a00082a8,0x242e071a88880a6,0x10071194882a5,0x4412061e88480a6,0xb8243a0f0388c80a7,0x240e310b88880a6,0x30a43a130800c80a7,0xb82426100388c80a7,0x2422061988880a6,0x200e3a0888082a6,0x240c370888880a6,0x2426061888880a6,0x10071014482a5,0x2418071e88480a6,0x485c181d0308c80a7,0x241a071b88880a6,0x6048183a140580c80a8,0x483030130308c80a7,0x2416071988880a6,0x48303a0f0388c80a7,0x582420180308c80a7,0x484c200c0308c80a7,0x2416061888880a6,0x200e3a0688082a6,0x640e280608082a6,0x1050150608082a6,0x4408280608082a6,0x241a041588084a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x2 : check [9,2,1] tails w9x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w9x3 : List ℕ := [0x72016882a4,0xa5c1c00486a5,0xc5c0b08486a5,0x42116482a4,0x28052e08486a5,0x482c1c0310486a6,0x28161310486a5,0x283c0290486a5,0x28380290486a5,0x72194882a4,0xc5c1700486a5,0x18b8160700486a6,0x186c240800486a6,0x50201c0290486a6,0xa01820160288486a7,0x20141290086a5,0xa5c0808486a5,0x18ac0e0800486a6,0x20340290086a5,0x72014482a4,0x18052e08486a5,0x58181c0310486a6,0x18161310486a5,0x48181c0290486a6,0x50300a0290486a6,0x18141290486a5,0x40141c0290486a6,0x304014160288486a7,0x50200a0290486a6,0x14101290486a5,0x183c0290486a5,0x30300a0290486a6,0x240c1290486a5,0x30200a0290486a6,0x160c1290086a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x3 : check [9,3,0] tails w9x3=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row9 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([9,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k9x0
  · exact check_sound _ _ _ k9x1
  · exact check_sound _ _ _ k9x2
  · exact check_sound _ _ _ k9x3
private def w10x0 : List ℕ := [0x91d900c4a4,0x123b1b800c4a5,0x323b04884c4a5,0x12370c880c4a5,0x26091d880c4a5,0x64123b09004c4a6,0x26091c880c4a5,0x263b04880c4a5,0x123909880c4a5,0x919900c4a4,0x123b18800c4a5,0x641c1b04884c4a6,0x122f0c880c4a5,0x38123b09004c4a6,0x641c1204884c4a6,0x122f0a880c4a5,0x1c3b04884c4a5,0x123907880c4a5,0x2a0917880c4a5,0x123107880c4a5,0x16091d880c4a5,0x64141b04884c4a6,0x16091c880c4a5,0x28123b09004c4a6,0x64240d04884c4a6,0x1a0919880c4a5,0x38141b04884c4a6,0x38320a04884c4a6,0x38240d04884c4a6,0x1a0917880c4a5,0x143b04884c4a5,0x320915084c4a5,0x123505084c4a5,0x122e05084c4a5,0x1a0916084c0a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x0 : check [10,0,2] tails w10x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w10x1 : List ℕ := [0x1810010017086a6,0x1032090d884c4a6,0x2064121b0c804c4a7,0x200c180b084c6a6,0x10121b19004c4a6,0x206436080a804c4a7,0x240a130c880c4a6,0x4810261b09800c4a7,0x48142a1909800c4a7,0xc0809104c6a5,0x101c090d884c4a6,0xc824081b07004c4a7,0x241e060c880c4a6,0x203836080a804c4a7,0x484c081907800c4a7,0x48102a0f09800c4a7,0x20241c1b07004c4a7,0x24320707880c4a6,0x24081507880c4a6,0x200a0e08084c6a6,0x10120a0d884c4a6,0x2024321b05004c4a7,0x10120a0c884c4a6,0x202836080a804c4a7,0x4810321305800c4a7,0x10100d0a884c4a6,0x48101c1b05004c4a7,0x4814321105800c4a7,0x48102a1105800c4a7,0x24080a07084c4a6,0x4810141b05004c4a7,0x24081905084c4a6,0x24081505084c4a6,0x24080e05084c4a6,0x1c1a0906080c2a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x1 : check [10,1,1] tails w10x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w10x2 : List ℕ := [0x41d904c4a4,0x32041d088c2a5,0x323a02088c2a5,0x41c904c4a4,0x83a1a808c2a5,0x480c3c0b004c6a6,0xe340c880c2a5,0x10641a0a808c2a6,0x30041a080c2a5,0x8320a884c4a5,0x1c041d088c2a5,0x3c2c1c03088c6a6,0x22041c080c2a5,0x480a3c08004c6a6,0x5c201403080c6a6,0x1c0719088c2a5,0x1c3a02088c2a5,0xe3808880c2a5,0x83208888c2a5,0x417104c4a4,0x14041d088c2a5,0x280c3c0b004c6a6,0x14041c888c2a5,0x48181c02884c6a6,0x5c181403080c6a6,0x1a0419088c2a5,0x280a3c08004c6a6,0x302e0f03080c6a6,0x2c201403080c6a6,0x1a0417088c2a5,0x34141a02088c2a6,0x320415088c2a5,0x83505088c2a5,0x220415088c2a5,0x1a0415880c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x2 : check [10,2,0] tails w10x2=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row10 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([10,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k10x0
  · exact check_sound _ _ _ k10x1
  · exact check_sound _ _ _ k10x2
private def w11x0 : List ℕ := [0x10000d10cc2a5,0x6410030d088c2a6,0x32280d00902a5,0x30280c00102a5,0x10120d08d02a5,0x20281a0b00d02a6,0x30290a00102a5,0x10121d00d02a5,0x2024180900d02a6,0x80910d02a4,0x3810030d088c2a6,0x6022080d00102a6,0x30280880102a5,0x20241a0800d02a6,0x2024180700d02a6,0x20280e0a00d02a6,0x1c280d00902a5,0x30080888102a5,0x22290a00102a5,0x22080888102a5,0x100a0d08d02a5,0x20181a0b00d02a6,0x30290600102a5,0x20280a0d00d02a6,0x2030120500d02a6,0x100c0908d02a5,0x20141a0800d02a6,0x20300a0700d02a6,0x2028100500d02a6,0x100d0888102a5,0x100d1d00902a5,0x32090508902a5,0x120a1900902a5,0x22090508902a5,0x1a090608500a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x0 : check [11,0,1] tails w11x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w11x1 : List ℕ := [0xa000d90cc4a5,0xa160d88d04a5,0x8191d80504a5,0x40c90504a4,0x5408010d880c4a6,0x10321b0900504a6,0x8191a80504a5,0x26240d80104a5,0x1032120a80504a6,0x2a040988104a5,0xa0f0d88d04a5,0x10321b0880504a6,0x80e0c88504a5,0x101c1b0900504a6,0x54320f0300104a6,0x101c120a80504a6,0x101c1b0880504a6,0x8190708504a5,0x101c150700504a6,0x40710504a4,0xa0a0d88d04a5,0x10320a0d80504a6,0x80a0c88504a5,0x101a1b0900504a6,0x1032150500504a6,0x10240d0a80504a6,0x10141b0880504a6,0x101c190500504a6,0x102a0e0500504a6,0x80d0708504a5,0x80a1d80504a5,0x8190508504a5,0x8150508504a5,0x80e0508504a5,0xe0d0608500a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x1 : check [11,1,0] tails w11x1=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row11 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([11,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k11x0
  · exact check_sound _ _ _ k11x1
private def w12x0 : List ℕ := [0x21e904c0a4,0x4170e88d00a5,0x181d00540a4,0xc10540a3,0x6130e88900a5,0xc301d0a00500a6,0x26190b80940a5,0x131d80940a4,0x151b80940a4,0x990940a3,0x2100e88d00a5,0x30110d00540a5,0x110c08540a4,0xc221d0a00500a6,0x30110a00540a5,0x151780940a4,0x111d00540a4,0x180888540a4,0x26110780940a5,0x890540a3,0x40b0e88d00a5,0x300c0d00540a5,0x320b0b80940a5,0x2a0b0d80940a5,0x2a190580940a5,0xd0988940a4,0x220c0d00540a5,0x30110600540a5,0x2a110580940a5,0x220b0780940a5,0xb1d80940a4,0x190588940a4,0x150588940a4,0x110588940a4,0xd0608142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x0 : check [12,0,0] tails w12x0=true := by
  apply assemble _ _ _ 24 2 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row12 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([12,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k12x0
theorem coverage : Coverage 12 3 := by
  intro a ha
  interval_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
end ToroidalSide52Packing.Fast.P12T3

namespace ToroidalSide52Packing.Fast.P10T4
private def tails := parts 5 4
private def w0x0 : List ℕ := [0x49ecd0a3,0x83b06892a4,0x12590e8dc10c5,0x12390d85c50e5,0x90c8dc5104,0x91986c90e4,0x12350b86c50e5,0x2426190d85c1106,0x12190985c5105,0x98ec5123,0x141d0581324,0x2a190985c1125,0x996c1123,0x131c84c1124,0x4cd122,0x83806892a4,0x12570886c50c5,0x12310d85c50e5,0x12390885c50e5,0x12330886c50e5,0x2426190e83c1106,0x12150885c5105,0x141e0381324,0x121c0381324,0x131884c1124,0x12510d8bc10c5,0x12390e83c50e5,0x92c8bc50c4,0x2426110e83c1106,0x12150c83c5105,0x2a110983c1125,0x12310e83c50e5,0x12310c83c50e5,0x12110983c5105,0x9088bc5104,0x91586c90e4,0x12370686c50e5,0x24320b0d85c1106,0x12190585c5105,0x14050685324,0x260d0d85c1125,0x3012050581325,0xc090e81324,0x2818090281325,0x684c9123,0x12310586c50e5,0x24320b0e83c1106,0x12110585c5105,0x260d0e83c1125,0x2a190583c1125,0x2810090281325,0x24220b0e83c1106,0x12190583c5105,0x2810050381325,0x12110583c5105,0x58ec5123,0xc1d0581324,0x19058dc1124,0x14050e81324,0x18090285324,0xa8ac5123,0xc1e0381324,0x18050b81324,0x10090285324,0x11058bc1124,0xd058ec1124,0xd0c82c5124,0x150682c5124,0xd0882c5124,0x60a85323]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,10] tails w0x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x1 : List ℕ := [0x102504068d2a5,0x204c080b06892a6,0x2448190e8dc10c6,0x2448190d85c50c6,0x12191285c50e5,0x12070986c90e5,0x240e130b86c50e6,0x5432050e85c1106,0x28070c0585305,0x26070986c5105,0x5408130d85c1106,0x4098dc5104,0x24260d0481305,0x24250c0481305,0x132204c1104,0x204a080806892a6,0x2488170886c50a6,0x200e100d05852e6,0x2448190885c50c6,0x240c150886c50e6,0x48540c1d0c83c10e7,0x8130885c5105,0x5408130e83c1106,0x4c0e190983c1106,0x2424080481305,0x244c110d8bc10c6,0x200c180e03852e6,0x240c090c8bc50c6,0x5422060d83c1106,0xe130c83c5105,0x7098bc5104,0x2448110e83c50c6,0x244c110c83c50c6,0x2806080385305,0x12111303c50e5,0xe090586c90e5,0x1c120b0b86c50e6,0x6416050e85c1106,0xe18050585305,0xe130586c5105,0x4c0e190d82c1106,0x26040685c5105,0xe131d82c1105,0x26270c82c1105,0xc030489304,0x18120d0886c50e6,0x481c161d0c83c10e7,0x8110585c5105,0x4c08110e82c1106,0x1c32130583c1106,0x26240882c1105,0x4416060d83c1106,0xe190583c5105,0x26070683c5105,0xc10050385305,0x7058ec5104,0x1c320b0d82c1106,0x80b0685c5105,0x1c2a0b0d82c1106,0xe190982c5105,0x8150982c5105,0x10220b0e82c1106,0xe19058bc1105,0x8110982c5105,0xe0b0683c5105,0x340e0b0d82c1106,0x1a070c82c5105,0x1a040a82c5105,0x1a040882c5105,0x1a040682c5105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,9] tails w0x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x2 : List ℕ := [0x8128e8d2a4,0x12271b86c90a5,0x12241d8dc50a5,0x12241d85c90a5,0x1018120d852c5,0x15030ec90e4,0x24061b06852e5,0x28071d05852e5,0x2619038dc50e5,0x15130ec50e4,0x243c0c01052e5,0x4198dc50e4,0x132e81050e4,0x132b81050e4,0xa19052e3,0x12261886c90a5,0x489808190787450a7,0x2408310d85c50c6,0x481c32250b83c10c7,0x24051806852e5,0x901830040e03812e7,0xe300905852e5,0x24300e01052e5,0x5020120b01052e6,0x132881050e4,0x12241e8bc50a5,0x240e390e83c50c6,0x12061c8bc50c5,0x28061e03852e5,0xc380903852e5,0x7198bc50e4,0x12271e83c90a5,0x481022260b83c10c7,0x2611020bc50e5,0x1010128b852c5,0xd030ec90e4,0x14061b06852e5,0x18071d05852e5,0x320b038dc50e5,0x280a028e852e5,0x50141c0c01052e6,0x280a038d852e5,0x18121e01052e5,0x28380501052e5,0x340e130284c50e6,0x14051806852e5,0x306014040e03812e7,0xe300505852e5,0x50200a0e01052e6,0x50200a0b01052e6,0x18100909052e5,0x18061e03852e5,0xc380503852e5,0x280a030b852e5,0x220b020bc50e5,0x7158ec50e4,0x30141c0c01052e6,0xd120dc50e4,0x28280c0e01052e6,0xc380902852e5,0x8350982c50e5,0x30200a0e01052e6,0x20180509052e5,0xe300902852e5,0xd138bc50e4,0x140c1e01052e5,0x1818030a852e5,0x1814030a852e5,0x1810038a852e5,0xc130a852e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,8] tails w0x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x3 : List ℕ := [0x802170d2a4,0x10062b06892a5,0x10062d0d852a5,0x10052e06092a5,0x10180315892a5,0x150316c90c4,0x5408051e8dc10c6,0x8530d85c50c5,0x1c3213028dc50c6,0x131e89090c4,0x54481d0b81450c6,0x4298dc50c4,0x132e81090c4,0x1c2a131b81450c6,0xa19092c3,0x10052806892a5,0x20301a1293c12a6,0x200a5c0706052a6,0x10052786092a5,0x540e061d8bc10c6,0x1ca61b0b83c10c6,0x102213028dc50c6,0x4c4a1d0881050c6,0x4c6e070881050c6,0x1826151881050c6,0x10062e0b852a5,0x200c5c0c03852a6,0x10161394052a5,0xe530e83c50c5,0x1c3213030bc50c6,0x7298bc50c4,0x10042d04092a5,0x10042c84092a5,0x102213030bc50c6,0x10100393892a5,0xd0316c90c4,0x182e0d020ec50c6,0x1a042d85c50c5,0x340e19028dc50c6,0x16130e89090c5,0x2c2e150e81090c6,0x1a130b89090c5,0x16151e81090c5,0x16170a89090c5,0xb0a91090c4,0x1c220b028ec50c6,0x58142e1d0881050c7,0x340811028dc50c6,0x2c2a1d0781090c6,0x3426170781090c6,0x16151781090c5,0x1a072e83c50c5,0x340e19030bc50c6,0x16150889490c5,0x340811030bc50c6,0xb1e89090c4,0x2c2e0d0e81090c6,0x160d0b89090c5,0x2c260d0e81090c6,0x2c2e130681090c6,0xb1a89090c4,0x34161d0781090c6,0x2c2e0f0681090c6,0x2c1e150681090c6,0x1a0b0889490c5,0x1a0b1e81090c5,0x16370681090c5,0x16330681090c5,0x162f0681090c5,0x300c0c0509052c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,7] tails w0x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x4 : List ℕ := [0x8021f0d284,0x200a36038e89286,0xc7d0d86450a5,0x63e86490a4,0x8190395c90a5,0x8530307490a5,0x1032130317450a6,0xc750e86450a5,0xc130296490a5,0xc131216c50a5,0x182e151d81090a6,0xe151295c50a5,0xc552206c10a5,0x152c014d0a4,0x62a99010a4,0x200a30020e89286,0x109e060e8e010a6,0x185e071d86450a6,0x63806490a4,0x141e150397450a6,0x304c1e1d0216410a7,0x185e15038e450a6,0x1c22131d81490a6,0x544c2f0b01c50a6,0x1527018d0a4,0xa7b0e84450a5,0x1c72061d83c50a6,0xc4f1206450a5,0xa750d84450a5,0x146e15020c450a6,0x8151313c50a5,0x53d84490a4,0x53b04490a4,0xa130314490a5,0xe110213c90a5,0xb021f490a4,0x16170e890d0a5,0x681c321d0b81490a7,0xb0c918d0a4,0x1a150e894d0a5,0x3432130d818d0a6,0x3426190c014d0a6,0x342a130e814d0a6,0x2a3805814d0a5,0x16130a890d0a5,0x160f0d89cd0a5,0x58142e1d0881090a7,0x2c2e270881090a6,0x3422130e814d0a6,0x34321307018d0a6,0x1a1109894d0a5,0x58181e1d0881090a7,0x585c0e0f0881090a7,0x2c2a0f08010d0a6,0xb08914d0a4,0xd1e894d0a4,0x58182e1d0681090a7,0x34321805814d0a6,0x1a330e814d0a5,0x342a1805814d0a6,0xb1a890d0a4,0x58181e1d0681090a7,0x2c1e160681cd0a6,0x342a1105814d0a6,0x1a0b08894d0a5,0x304c1c0501092a6,0x183705010d2a5,0x183405010d2a5,0x183005010d2a5,0x16261689050a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,6] tails w0x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x5 : List ℕ := [0x126604014f465,0x1259040e88c85,0x1239141684c85,0x24b2081d0584c86,0x1259040d88c85,0x20f4090a86c4c86,0x203012049f44a86,0x246a181d0208a86,0x10320c9248c85,0x129b0d0484c85,0x24b21d040d04a86,0x1259140c84c85,0x94d8488c84,0x94c8488c84,0x94a8488c84,0x126e040688c85,0x20b011048f44a86,0x20a0091e8644a86,0x1251040d88c85,0x206811049744a86,0x39643a13078145087,0x202810049e44a86,0x24a21d040d04a86,0x24a218040d04a86,0x9470488c84,0x201c09378684c86,0x24b2081d0404a86,0x24b2081c0384c86,0x2068111e8248a86,0x242a19041c04a86,0x9470c84c84,0x209c091d8444c86,0x1056048c48c85,0x1235071208c85,0x104e048c48c85,0xa04a688c84,0x18180d0a50a85,0x30123d0c8a08a86,0x100d049d88c85,0x18140d0a50a85,0x58142a1b0b01cd087,0x3412130c0a0ca86,0x34125d040d04a86,0x342a18098210a86,0x9468488c84,0x1a110e8a10a85,0x305c1e1d06810d087,0x241a110c0a0ca86,0x283c261b0681cd087,0x342218098151086,0x302812088250a86,0x24623d060208a86,0x201818088a4ca86,0x24223306020ca86,0x120a041c48c85,0xd1d8a10c84,0x4834321d06020ca87,0x241a1915020cc86,0x68242a1d06020ca87,0x1a38098210a85,0x68242a1305020cc87,0x4834221d06020ca87,0x4834221906020ca87,0x1832088250a85,0x241a0a088a0cc86,0x34521b05020cc86,0x249a19040a84c86,0x34521305020cc86,0x249a11040a84c86,0x58a40c0d06020c867]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,5] tails w0x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x6 : List ℕ := [0x6041f4c884,0x10590486c8ca5,0x1219141684ca5,0x2072360d8244ca6,0x1219141584ca5,0x181034048f48886,0x2024190496c4ca6,0x2024191d8248ca6,0x1929820cca4,0x127b0d0484ca5,0x12790d0484ca5,0x1259140484ca5,0x93d8488ca4,0x93c8488ca4,0x93a8488ca4,0x124e040688ca5,0x24720e040e84ca6,0x48e41c1a0b0204ca7,0x24322e0b0208ca6,0x242a0e041684ca6,0x48e41c1b090204ca7,0x24722e090204ca6,0x126e0d8484ca5,0x126e0c8484ca5,0x9370488ca4,0x245c08188684ca6,0x40b8321b088244ca7,0x1016149444ca5,0x242a0e1d0208ca6,0x24720e190204ca6,0x9370c84ca4,0x245c310d0204ca6,0x201c39088248ca6,0xe2a024cca4,0x100e149444ca5,0xa049e88ca4,0x1a190d8a0cca5,0x24323b050208ca6,0xd049d88ca4,0x1a150d8a0cca5,0x2824190d024cca6,0x323305020cca5,0x34125b040484ca6,0x2824190a024cca6,0xa0a920cca4,0x140e0d0a4cca5,0x34320e0d820cca6,0x140e0c8a4cca5,0x342a0e0d820cca6,0x34320e09820cca6,0x342a0e09820cca6,0x34120e1d8208ca6,0x1a19070a0cca5,0x1a15070a0cca5,0xa041c48ca4,0xd1d8a0cca4,0x14390d024cca5,0x1a1915020cca5,0x68242a1b050208ca7,0x34321505020cca6,0x1a0a0a8a0cca5,0x1a2e0d820cca5,0x34321105020cca6,0x34221305020cca6,0xd170a0cca4,0x34521b050208ca6,0x1a3905020cca5,0x1a3505020cca5,0x1a3105020cca5,0x1a29150a04ca5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,4] tails w0x6=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x7 : List ℕ := [0x604970c8a4,0x16049708ec4,0x171e8a088c4,0x162e0248ec4,0xb1a48ec3,0x18125d0a07048a6,0x10570e8cc08c5,0x206e290e04c08c6,0x581012048dc4ec6,0xc082e0cc48a5,0x10570e04c48c5,0x82b8cc48c4,0xc082e04c88a5,0x2636041480ec5,0xc082a04c88a5,0xf0416c8ec4,0x242e10040f048c6,0x206e290e83c08c6,0x202c0f048dc4ec6,0x12500e0d008c5,0x20ae1d0983c08c6,0x40c02e090985c08c7,0x12500e85048c5,0x10570804c48c5,0x242f0494c0ec5,0x101e0a488c4,0x40402e091e83c08c7,0x203017048bc48c6,0x4028092e03c08c6,0x48dc20080a04008c7,0x9280d048c4,0xf2d8208ec4,0x241e16040b84ec6,0x3c1213040b84ec6,0x79a08ec3,0xb0416c8ec4,0x16170e8a088c5,0x2e2c0e82088c5,0xb0b1208ec4,0x24260c040f048c6,0x3028170e02488c6,0x18140b8a488c5,0x18082e04c48c5,0x1817098a088c5,0x1253050484ec5,0x16100e8a088c5,0x2c2e100e82088c6,0x18100b8a488c5,0x2c26100e82088c6,0x302e130782088c6,0x26300602088c5,0x2c201d0782088c6,0x1617080a088c5,0x1613080a088c5,0xf250208ec4,0xb1e8a088c4,0x2c2e0c0e82088c6,0x16171602088c5,0x2c260c0e82088c6,0x2c26170602088c6,0x160c098a088c5,0x30161d0782088c6,0x2c2e100602088c6,0x2c26100602088c6,0xb180a088c4,0x180b1e82088c5,0x16370602088c5,0x16330602088c5,0x16300602088c5,0x2c120b060a048c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,3] tails w0x7=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x8 : List ℕ := [0x5140eccea4,0x18048e88ae4,0x18148e84ae4,0x30081e8644ae5,0x18140e44ae4,0x1452080906c8ea6,0x60123d0d0500ae6,0x30350e8204ae5,0x182a8204ae4,0xa291d8c84ea5,0x12380e8504ae5,0x91c0d04ae4,0x12251d8488ea5,0x30091a8504ae5,0x1233028c88ea5,0x11040f48ae4,0x3011048e84ae5,0x303a080244ae5,0x3011040e44ae5,0x44123d0d0500ae6,0x44301d040d00ae6,0x6022150c8204ae6,0x22091e8504ae5,0x2218048d04ae5,0x22091a8504ae5,0x2209180684ae5,0x223d0c8204ae5,0x3019048c04ae5,0x22350e8204ae5,0x442a18080204ae6,0x11148d04ae4,0x22091d0404ae5,0x2218048c04ae5,0x112a8204ae4,0x11148c04ae4,0xc048e88ae4,0x300d048e84ae5,0x18081e8644ae5,0x341218040604ae6,0x30123d0d0500ae6,0x601a150e8204ae6,0x1a150c0a04ae5,0x1a091e8504ae5,0x1a18048d04ae5,0x1235060504ae5,0x1811048e84ae5,0x44181d0c8204ae6,0x200d040e44ae5,0x442a0c0e8204ae6,0x342a18080204ae6,0x220c048d04ae5,0x1a091d0404ae5,0x320c048c04ae5,0x2235060204ae5,0x301011048444ae6,0x9160e84ae4,0x34181d0c8204ae6,0x12390c0304ae5,0x342a0c0e8204ae6,0x2a19060a04ae5,0xd148d04ae4,0x30220d0e8204ae6,0x12310c0304ae5,0x2a11060a04ae5,0x1030088344ae5,0x180b1e82048e5,0x1818040ac48e5,0x18081a02c48e5,0x1810040ac48e5,0xd148a84ce4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x8 : check [0,8,2] tails w0x8=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x9 : List ℕ := [0xe09030e8caa5,0x2c080306c8ee5,0x17148704904,0x2e280e05c0905,0x17148604904,0xe480a0748aa5,0x142c090906c4ee6,0x2e280e04c0905,0x2e290a05c0905,0x1452130e0c80ec6,0x5c281c0484c0906,0x80b8cc4904,0x1452130d8484ec6,0x2e080a04c4905,0x1215039508aa5,0xa080786c8ee5,0x2e09080704905,0x2e290e0400905,0x2e09080604905,0x141e090906c4ee6,0x4010170e04c0906,0x2e28098400905,0x40281c0484c0906,0x10170804c4905,0x20080a04c4905,0x2009080704905,0x5c20080e8400906,0x171403c4904,0x20280e04c0905,0x20290a05c0905,0x20080804c4905,0x20290e0400905,0x20080b83c4905,0x2028098400905,0x101403c4904,0x10050586c8ee5,0x2e09060704905,0x10171e82c0905,0xc0405c8904,0x14120a0906c4ee6,0x3010170e04c0906,0x2e280a02c0905,0x50161c0484c0906,0x2e080604c4905,0x10140584c4905,0x1210060704905,0x4010170e02c0906,0x1e09060604905,0x40100b0e04c0906,0x402e090a02c0906,0x20080604c4905,0x20280e02c0905,0x30080583c4905,0x20290a02c0905,0xb048408904,0x9060f04904,0x3010170e02c0906,0x10180b82c4905,0x30100b0e04c0906,0x2e09098304905,0x100b0604c4905,0x40100b0e02c0906,0x10100b82c4905,0x20080a02c4905,0x101402c4904,0x2c120a0d8280f06,0x16090b0284f05,0x1609098284f05,0x1609078284f05,0x1a09068304b05]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x9 : check [0,9,1] tails w0x9=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x10 : List ℕ := [0x39e8caa3,0x17038f088e4,0xc0e84b23,0x161d85c0f24,0x64cd22,0x73a8688aa4,0x30061a8684ae5,0x191d8480d24,0x16198580f24,0xe550d0d00ac5,0x182e140e04c0906,0x30150c0500b25,0xc340e04c48e5,0xc140b84c4905,0x60a0cc4904,0x61807088e4,0x19070684d24,0x191d8440d24,0x78588f23,0x22061a8684ae5,0x30110e8500b25,0x191a8380d24,0x1820140e04c0906,0x3215070480d25,0xc100a04c4905,0x88e84b23,0x320e0d8440d25,0xc0c44b23,0xe1d8480d24,0x320e0a8380d25,0x111a8500b24,0xf1e0380f24,0xb03c8f23,0xf1903c0f24,0x38cd22,0xb038f088e4,0x19050684d24,0x320d0d0580d25,0x58588f23,0xe35060684ae5,0x300d0e8500b25,0x191a8280d24,0x18280b0e04c0906,0x3215050480d25,0xc140584c4905,0xe050684d24,0x300d0d0400b25,0xe068644d24,0x220d0e8500b25,0x22150c0300b25,0x2a0e050480d25,0x1c0a0d8440d25,0x19050384d24,0xe1a8280d24,0x503c8f23,0x60e84b23,0xd1d0580d24,0x190c0304b24,0xd1d8480d24,0x190a8284d24,0x15060d00b24,0xa1d8440d24,0x19070284d24,0x15070284d24,0x88b04b23,0xd050e80d24,0x19068284d24,0xd0a8284d24,0xd070284d24,0x68a84d23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x10 : check [0,10,0] tails w0x10=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 10) : ∀v∈tails,Evidence ([0,b,10-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
  · exact check_sound _ _ _ k0x1
  · exact check_sound _ _ _ k0x2
  · exact check_sound _ _ _ k0x3
  · exact check_sound _ _ _ k0x4
  · exact check_sound _ _ _ k0x5
  · exact check_sound _ _ _ k0x6
  · exact check_sound _ _ _ k0x7
  · exact check_sound _ _ _ k0x8
  · exact check_sound _ _ _ k0x9
  · exact check_sound _ _ _ k0x10
private def w1x0 : List ℕ := [0x104168d2a4,0x4082b06892a5,0x412390e8dc10c6,0x2406190d85c50e6,0x10c8dc5104,0x12030986c90e5,0x2406150b86c50e6,0xc26190d85c1106,0x418090585305,0x3098ec5104,0x2151d85c1105,0x30a8dc5104,0x141d0481305,0x4121c0481305,0x184cd103,0x82806892a5,0x412370886c50c6,0x2004100d05852e6,0x2402190885c50e6,0x2402130886c50e6,0xc26190e83c1106,0x6150885c5105,0x2151e83c1105,0x42a190983c1106,0x412180481305,0x412310d8bc10c6,0x2004180e03852e6,0x2091c8bc50c5,0xc26110e83c1106,0x6150c83c5105,0x30a8bc5104,0x2406110e83c50e6,0x2402110c83c50e6,0x410090385305,0x1088bc5104,0x12030586c90e5,0x2402170686c50e6,0xc320b0d85c1106,0x418050585305,0x6150586c5105,0x42a190d82c1106,0x2150685c5105,0x6151d82c1105,0xc2a190982c1106,0x60489304,0x2406110586c50e6,0xc320b0e83c1106,0x6110585c5105,0x42a110d82c1106,0xc32130583c1106,0xc2a110982c1106,0xc220b0e83c1106,0x6190583c5105,0x2150683c5105,0x410050385305,0x3058ec5104,0xc320b0d82c1106,0x30c8ac5104,0xc260d0d82c1106,0x6190982c5105,0x30a8ac5104,0xc220b0d82c1106,0x619058bc1105,0x6110982c5105,0x3088ac5104,0x20d1d82c1105,0x60d0c82c5105,0x6150682c5105,0x60d0882c5105,0x1068ac5104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,9] tails w1x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x1 : List ℕ := [0xc00040e8d2a5,0xc0e091b86c90a6,0x401c00180e0d812c7,0x481002190d85c50c7,0x6191285c50e5,0xe010986c90e5,0x1c02130b86c50e6,0x1002150d85c50e6,0x1002190985c50e6,0xc00090e852e5,0x104808180e04812e7,0x8010a8dc50e5,0x80c121d04812e6,0x40c151c84c10e6,0x30204cd0e4,0x40c091886c90a6,0x409800180707052a7,0x1002110d85c50e6,0x481002190885c50c7,0x1806150886c50e6,0x500a1c0c03812e7,0x1002110985c50e6,0x184c0a110d84c10e7,0x380426190784c10e7,0x40a151884c10e6,0x401800100d0b812c7,0x1800180e03852e6,0x1c12010c8bc50c6,0x1800140e03852e6,0x1c02190983c50e6,0xe010a8bc50e5,0x481002110e83c50c7,0x481c02110c83c50c7,0x1c02130883c50e6,0x6111303c50e5,0xe010586c90e5,0xc0e0b0b86c50e6,0x3408030d85c50e6,0xc08190585c50e6,0x1c02150586c50e6,0x300024180d02812e7,0x1002130685c50e6,0xc0e131d82c10e6,0xc0e190584c50e6,0x1a040084c90e5,0x40c0d0886c50e6,0x3000141c0c03812e7,0x1006110585c50e6,0x10480c100d02812e7,0x184c0a190882c10e7,0xc08110584c50e6,0x340e030e83c50e6,0x1c06190583c50e6,0x1c02130683c50e6,0xc0e110583c50e6,0xc02050e852e5,0x1018300a0d02812e7,0xc000c0a852e5,0x1018280a0d02812e7,0xc0e190a82c50e6,0x4060a0a852e5,0x1018200a0d02812e7,0x8141a190882c10e7,0xc08110a82c50e6,0xe00080a852e5,0x40c0d1d82c10e6,0x340e010c82c50e6,0xc1a040a82c50e6,0x3408010882c50e6,0x3408010682c50e6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,8] tails w1x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x2 : List ℕ := [0x1002028e8d2a5,0x2402051c87490a6,0x2000041e0e052a6,0x2000051e06092a6,0x619128dc50c5,0x615030ec90c5,0xc2617020ec50c6,0xc2a041d85c50c6,0xc3213028dc50c6,0x207198ec50c5,0xc263d0b81050c6,0x2041a8dc50c5,0x8283c0901052c6,0x6132b81050c5,0x3020ccd0c4,0x2402041787490a6,0x80300008180707052a8,0x408310d85c50c6,0x380432250b83c10c7,0xc2611028ec50c6,0x1050201c0b01052c7,0xc2213028dc50c6,0x4263d0881050c6,0x426310b81050c6,0x2132881050c5,0x2000041d0c052a6,0x40e390e83c50c6,0x6061c8bc50c5,0xc2a071e83c50c6,0xc3213030bc50c6,0x2071a8bc50c5,0x2000041d04092a6,0x200422260b83c10c7,0xc2213030bc50c6,0x611130bc50c5,0x20d030ec90c5,0x42e0d020ec50c6,0x41a041d85c50c6,0xc1a19028dc50c6,0xc2a0b030ec50c6,0x1050301c0501052c7,0xc2a0b020dc50c6,0x4263d0681050c6,0x41a19030cc50c6,0x342a01028cc50c6,0xc220b028ec50c6,0x30201c0b01052c7,0xc1a11028dc50c6,0x1050201c0501052c7,0x84c1a110b81050c7,0x41a11028cc50c6,0x41a071e83c50c6,0xc1a19030bc50c6,0xc2a0b038bc50c6,0xc1a11030bc50c6,0x607158ec50c5,0x82c2e1d0681050c7,0x2071c8ac50c5,0x834261d0581050c7,0xc0e390a82c50c6,0x6041a8ac50c5,0x82c1e1d0681050c7,0x42e0f0689050c6,0xc08310a82c50c6,0x204188ac50c5,0x182c1a1d0581050c7,0x41a19038ac50c6,0x342a01020ac50c6,0x41a11020ac50c6,0x20d120ac50c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,7] tails w1x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x3 : List ℕ := [0x202170d2a4,0x4042c07092a5,0x2052e8e450a5,0x4072d05892a5,0x4180315892a5,0x4140217092a5,0x830120297052a6,0x1050301c0b01092a7,0x120296092a5,0x2131e89090a5,0x8283c0b01092a6,0xc2a390b81490a6,0x285c0081092a5,0x4142b01092a5,0x303148d2a4,0x72707092a5,0x8201c1216412a6,0x80a5c0706052a6,0x52786092a5,0x1c140317052a6,0x1050201c0b01092a7,0x830320701492a6,0x820121d01092a6,0x828300b01092a6,0x4122781c92a5,0x2052d8c450a5,0xc5c0c03852a6,0x20f1396450a5,0x1050201a0701492a7,0x820320b01092a6,0xc262f0801090a6,0x4062e03892a5,0x4062b83892a5,0x120214092a5,0x4100393892a5,0xc0217092a5,0x18180d09492a6,0x30301c0b01092a7,0xa0296092a5,0x18140e09092a6,0x1030281c0b01092a7,0x41a130b89090a6,0x8283c0501092a6,0x2c2e020a89090a6,0x20c0911092a5,0x18100e09092a6,0x30201c0b01092a7,0x182c1e170c81c90a7,0x30241c0801092a7,0x104030120501092a7,0x2c1e000a89c90a6,0x8203c0501092a6,0xc160f1c81c90a6,0x41a130789c90a6,0xa0214092a5,0x60b1e89090a5,0x1030301c0501092a7,0xc160d0b89090a6,0x1030281c0501092a7,0x585c04130681090a7,0x40b1a89090a5,0x1030201c0501092a7,0x82c1e160681c90a7,0x584c060f0681c90a7,0x8160d0789090a6,0x34163d0101090a6,0xc16370681090a6,0x816330681090a6,0xc16300681090a6,0x1018261082852a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,6] tails w1x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x4 : List ℕ := [0x2029e8d284,0x80838028f09286,0x43e0e05285,0x2063e8649085,0x180016021609286,0xe34028f09286,0x203860241a0e0149288,0x303854321d0b8149088,0x100414031589286,0x100414129705286,0x8283c0b810d286,0x41819094d285,0x80c132d8109086,0x101828320b0109287,0x1021d0d284,0x8082e030f09286,0x145c071c0705287,0x1810621b030dc5087,0xa2e028e09286,0x203040241c0d0109288,0x1030bc2a1b0c81c5088,0x20304030120b0109288,0x4263d08010d086,0x20304028120b0109288,0x80c10091109286,0x43d0c05285,0x106c1a030c05287,0x418129b85285,0x203850201a070149288,0x104064050b0109287,0x41019090d285,0x2053d8449085,0xc38030b89286,0x100012029409286,0x1c000e029409286,0x40c021f09285,0x18180d094d286,0x42e3d06810d086,0x40a0c114d285,0x3028000e090d286,0x85c261d06810d087,0x182c2a170b01cd087,0x10342a1d09814d087,0xc1a1809894d086,0x4181409090d286,0x18100e090d286,0x85c1e1d06810d087,0x42e3006810d086,0x182c261d08010d087,0x30201709010d287,0x416100a890d086,0xc223d05814d086,0x41e360681cd086,0xc223505814d086,0x40a08110d285,0xc1e090d285,0x830301c05010d287,0x4180a0c090d286,0x830281c05010d287,0x102c261706810d087,0x20c19090d285,0x1030201c05010d287,0x82c1e160681cd087,0x82c201306810d087,0x6040021005010d287,0x8163d06810d086,0x16370681cd086,0x16330681cd086,0x162f0681cd086,0x81625120b45086]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,5] tails w1x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x5 : List ℕ := [0x3041f4ca84,0x1239040e88c86,0x83d8dc4e85,0x2093e0608885,0x49e0ca84,0x1235040e88c86,0x2040502e1c0e8248888,0x2c3c0a024ce86,0xc1235040d88c86,0x93d8c84e85,0x1020701c048cc4887,0x4141b8a4c885,0x2093e8508885,0xc1239048c88c86,0x4093a8508a85,0x9370688c85,0x8241057080744887,0x40581c1c0b8248e88,0x41208270648c86,0x10484c201d0e0208888,0x10485c201c0a8208888,0x10484c2e100c0208888,0x8245e1b040c84e87,0x8246e10040d04887,0x1231048c88c86,0x93e0b84e85,0x204040301c078248888,0x102012570b0404887,0x8203c09024c886,0x10484c1e100c0208888,0x213180a0c885,0x4083e83c8885,0x810092c8388c86,0x1032048c48c86,0x1041c4ca84,0xa049e88c85,0x2c2e020e8a0c886,0x824141b0b8a08e87,0x40d049d88c85,0x816130e8a0c886,0x84c2e1d06020c887,0x42e3506020c886,0x4263b05020ce86,0x4263706020c886,0x60a0a920cc85,0x3020010e0a4c886,0x182c2e1d08020c887,0x18100b8a4c886,0x84c1e1d06020c887,0x585c041508020c887,0x4262f06020c886,0x8241e3b050208e87,0xc1617080a0c886,0xc1613080a0c886,0x20a041c48c85,0xb1d8a0ce85,0x82c2e1d06020c887,0x60b1b0a0ce85,0x82c261d06020c887,0x182c2e1306020c887,0x584c061305020ce87,0x82c1e1d06020c887,0x182c2e0f06020c887,0x82c1e1506020c887,0xc160f15020ce86,0xc163d06020c886,0xc163706020c886,0xc163306020c886,0xc162f06020c886,0x305020048ac4886]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,4] tails w1x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x6 : List ℕ := [0x4968cca4,0x4092c07088a5,0x2171e8a088a5,0x82d85c8ea5,0x104164cca4,0x8125d0a07048a6,0x8246c080906c4ea7,0x426161e0208ea6,0x19298208ca5,0x4082e0cc48a5,0x4105c0c04c48a6,0x42c330a8208ea6,0x2092d8488ea5,0x619049488ca5,0x6092a8488ca5,0x4100497088a5,0x202c0f048ec4ea7,0x581c1c0b8248ea7,0x611049588ca5,0x240f0496c4ea6,0x1844301d098208aa7,0x2c2f0a0248ea6,0x249e1b000484ea6,0x42636070208ea6,0x609270488ca5,0x4101e0a488a5,0x1040301c0782488a7,0x217141384ea5,0x426101e02088a6,0x41e360a8208ea6,0x1e330a8208ea6,0x2092e0388ea5,0x16041448ca5,0x615071208ca5,0x204938cca4,0x20c0497088a5,0x416160d8a08ea6,0x2c2c1b0b8208ea7,0xb0496088a5,0x16130d8a08ea6,0x1034301d0a8208aa7,0x2c26030b0a08ea6,0x4263b050208ea6,0x42636050208ea6,0x20c0414c88a5,0x160f0d8a08ea6,0x6844041d0c0208aa7,0xc160f0b0a08ea6,0x10342a1d080208aa7,0x84c2e100602088a7,0x4140f098a08ea6,0x41e3b050208ea6,0x82c1e16070208ea7,0x41e35050208ea6,0x20c0413c88a5,0x40b1e8a088a5,0x82c2e1d0602088a7,0xc16171602088a6,0x82c261d0602088a7,0x2c2e15050208ea7,0x8160c098a088a6,0x82c1e1d0602088a7,0x82c1e16050208ea7,0x584c060f050208ea7,0x60b180a088a5,0x28163b018208ea6,0xc1636050208ea6,0x1633050208ea6,0xc162f050208ea6,0x201629118284ea6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,3] tails w1x6=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x7 : List ℕ := [0xc02048f0c8a5,0x217040f488c5,0x217140f048c5,0x42e091e06048c6,0x2040dcc8c4,0x282404080a07488a7,0x3215040e84cc6,0x323b0a8204cc6,0x42e13040e048c6,0x1802091e8d048a6,0x810370e04c48c6,0x4081b8cc48c5,0x1c04081d0548aa6,0x82e081a04c48c6,0x180414040cc88a6,0x410048f088c5,0x1c19048e84cc6,0xc122e0d0584cc6,0x42e10040e048c6,0xc1c15040e84cc6,0x8206e130e84008c7,0xc2a0e040d84cc6,0xc122e0d8484cc6,0xc320e048c84cc6,0x420081a04c48c6,0x209180f048c5,0x810370e83c48c6,0x4081b8bc48c5,0x4203d0982048c6,0x2419048c44cc6,0x4091a0bc48c5,0x820081e83c48c6,0x82017048bc48c6,0x82014048bc48c6,0x1048c0c8c4,0x20c048f088c5,0x1419048e84cc6,0x1a091d0584cc6,0x810380585c48c6,0xc2a0a040e84cc6,0x85c261d0602048c7,0xc1412048e44cc6,0x1a091d8484cc6,0xc320a048c84cc6,0x810340584c48c6,0x1c0d048e84cc6,0x85c1e1d0602048c7,0x281c03048e44cc6,0x102c261d0802048c7,0x341c160a8204cc7,0x1a0e048c84cc6,0xc14081d8444cc6,0x343200040b84cc6,0x1a15040b84cc6,0x4122f0604048c6,0x408158f048c5,0x8302e1d0582048c7,0x2081c0ac48c5,0x82c261d0602048c7,0x810340b82c48c6,0x20c140cc48c5,0x82c1e1d0602048c7,0x810380802c48c6,0x412330803048c6,0x408180ac48c5,0x102c181d0582048c7,0x41818040ac48c6,0x418081a02c48c6,0x302001040ac48c6,0xd148a84cc5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x7 : check [1,7,2] tails w1x7=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x8 : List ℕ := [0x1200020e8cca5,0x4170487088e5,0x12020c0e84ae5,0x6412000d0584ce6,0x304860cae4,0x1850010a07488a6,0x42c090906c4ee6,0x186010150d0600ae7,0x42e080986048e6,0x202400150d0c80cc7,0xc12180e8504ae6,0x12030c0d04ae5,0x302002140e04c48c7,0x6412000a8484ce6,0xc1215020c88ca6,0x12020807088e5,0x42c080786c4ee6,0x810110e8644ae6,0x5c12020786048e6,0x3c12000906c4ee6,0x105c10130e04008e7,0x1e090905c4ee6,0x2404110e8504ae6,0xc1218088504ae6,0x4010010a04c48e6,0x441202080684ae6,0xc12180d0404ae6,0x418148444ae5,0x104412140e8440ae7,0xc30080a8404ae6,0x1202088d04ae5,0x3810030d8444ce6,0x3810030b0444ce6,0x1c09090444ce6,0x204044cae4,0x12020607088e5,0x2404170607048e6,0x3010030e8644ae6,0x18080085c88e5,0x8100b0987048e6,0x85812130e0280ee7,0x4120c0a05c48e6,0x3412030e8504ae6,0x240418068504ae6,0x810140584c48e6,0x820080587048e6,0x83c12160d8280ee7,0x810100585c48e6,0x83c10130d8280ee7,0x3c1017098280ee7,0x420080604c48e6,0x3412020d0404ae6,0x81018068444ae6,0xc120c0a0444ae6,0x16090104088e5,0x1203060e84ae5,0x1824320c0d0300ae7,0x12020c8b04ae5,0x18242a0c0d0300ae7,0xc12150c0304ae6,0xc120c068504ae6,0x1824220c0d0300ae7,0xc1219088304ae6,0xc22090a8304ae6,0x609088b04ae5,0x1824180d0d0300ae7,0xc120d0c0304ae6,0x3412020a8304ae6,0xc1a09088304ae6,0x2c1200058284ee6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x8 : check [1,8,1] tails w1x8=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x9 : List ℕ := [0x302970cea4,0x8000c8688ce5,0x20b8f04904,0x4171e05c0905,0x64cd03,0x4062987088a5,0x1402160906c4ee6,0x4171e04c0905,0x217098604905,0x40c340e8cc08c6,0x82e140e04c0906,0x20b8cc4904,0x1006150d8484ce6,0x4140b84c4905,0xa8c84d04,0x803070688ce5,0x19070684d05,0x4171e0400905,0x20805c8904,0x14020f0906c4ee6,0x82e140e83c0906,0x60e0a8584d05,0x420140e04c0906,0x60e0c8484d05,0x4100a04c4905,0x1080f04904,0x420170e0400906,0x10b8c04904,0x420140e83c0906,0x19090444d05,0x2080cc4904,0x2101e0400905,0x10b8408904,0x4100a03c4905,0x1838cd03,0x803050688ce5,0x619050684d05,0x4171e02c0905,0x10605c8904,0x1400120586c4ee6,0x82e140e02c0906,0x615050584d05,0x8280b0e04c0906,0x19068484d05,0x4140584c4905,0x60e050684d05,0x820170e02c0906,0xe068644d05,0x420140e02c0906,0xc3215070280d06,0x60e068484d05,0x4101e02c0905,0x619050384d05,0x12068444d05,0x1058408904,0x2058f04904,0x82e0c0e02c0906,0x20c0ac4904,0x8280b0e02c0906,0x4140b82c4905,0x20a0ac4904,0x4200c0e02c0906,0x4100b82c4905,0x4100a02c4905,0x2080ac4904,0x20c1e02c0905,0x40c0b82c4905,0x40c0a02c4905,0x4100602c4905,0x68a84d04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x9 : check [1,9,0] tails w1x9=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 9) : ∀v∈tails,Evidence ([1,b,9-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k1x0
  · exact check_sound _ _ _ k1x1
  · exact check_sound _ _ _ k1x2
  · exact check_sound _ _ _ k1x3
  · exact check_sound _ _ _ k1x4
  · exact check_sound _ _ _ k1x5
  · exact check_sound _ _ _ k1x6
  · exact check_sound _ _ _ k1x7
  · exact check_sound _ _ _ k1x8
  · exact check_sound _ _ _ k1x9
private def w2x0 : List ℕ := [0x200040e8d2a5,0x6291b86c90a5,0x2432011e8dc10c6,0x32011d85c50e5,0x1c0d852e4,0x31986c90e4,0x28001b06852e5,0x28001d05852e5,0x3215008dc50e5,0x3198ec50e4,0x64180e04812e6,0x31a8dc50e4,0x2351d84c10e5,0x6330c84c50e5,0x10c8d2e3,0x2291886c90a5,0x242e031886c50c6,0x20001d05852e5,0x3211008dc50e5,0x24021806852e5,0x8641c0c03812e6,0x2810000d852e5,0x64100d04812e6,0x68180704812e6,0x6330884c50e5,0x2422011d8bc10c6,0x30001e03852e5,0x12011c8bc50c5,0x28001e03852e5,0x2818000b852e5,0x31a8bc50e4,0x22011e83c50e5,0x2219008bc50e5,0x2a11008bc50e5,0x180b852e4,0xd008ec90e4,0x1416010e852e5,0x18001d05852e5,0x1a19008dc50e5,0x1814000e852e5,0x3030120e00052e6,0x1814000d852e5,0x3028120d00052e6,0x1818000c852e5,0x6010684c90e5,0x1810000e852e5,0x30003c0c03812e6,0x1810000d852e5,0x3020120d00052e6,0x64180802812e6,0x1810000c852e5,0x18001e03852e5,0x1818000b852e5,0x1814000b852e5,0x1a11008bc50e5,0x3158ec50e4,0x3030001d02812e6,0x31c8ac50e4,0x18320d00052e5,0x4380a02852e5,0x31a8ac50e4,0x3020001d02812e6,0x4380802852e5,0x4300a02852e5,0x3188ac50e4,0x2c1d02812e5,0x42c0c02852e5,0x4340602852e5,0x42c0802852e5,0x400060a852e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,8] tails w2x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x1 : List ℕ := [0xe09008ecd0a5,0x1412031c87490a6,0x1c30001e0d812c6,0x1830001d05852c6,0x3227008dc50c5,0xa021906892c5,0x1828001b06852c6,0x1c28001d05852c6,0x1c2818000d852c6,0x80c00090e852c6,0x2008281c0c04812c8,0x80e000a0d852c6,0x1404141d04812c7,0x101800120c04852c7,0x31204cd0c4,0x1012011787490a6,0x20401800180707052a8,0x1c20001d05852c6,0x1c3010000d852c6,0x1424021806852c6,0x3864023d0784c10c7,0x1c2810000d852c6,0x2008281a0804812c8,0x380068160804812c7,0x101c00120804852c7,0x1820001d0b812c6,0x1830001e03852c6,0xc001c0b852c5,0x1828001e03852c6,0x182818000b852c6,0x80c000a0b852c6,0x1820001e03852c6,0x182018000b852c6,0x182810000b852c6,0x2224008bc50c5,0x1806000e892c5,0x142c021606852c6,0x1c18001d05852c6,0x300e18000d852c6,0x101800140506852c7,0x302004261d0c82c10c8,0x1c1814000d852c6,0x1018283a0002812c7,0x84c180504852c6,0x84c140504852c6,0x1820001506852c6,0x303804321d0583c10c8,0x1c1810000d852c6,0x302004261b0882c10c8,0x10280c2a190882c10c8,0x84e100504852c6,0x1818001e03852c6,0x181818000b852c6,0x181814000b852c6,0x300c10000b852c6,0x80c02050e852c6,0x6018003c0c02812c7,0x80c000c0a852c6,0xc03050001a0002812c8,0x84c180a02852c6,0x4260a0a852c5,0x6018003a0802812c7,0x101800180802852c7,0x84e100a02852c6,0x80e00080a852c6,0x6098001a0002812c7,0x1018000c0c02852c7,0x84c0c0902852c6,0x101c000c0802852c7,0x60a00e010002852a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,7] tails w2x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x2 : List ℕ := [0x7100f0d2a4,0xa231c87490a5,0x6241d8dc50a5,0x6241d85c90a5,0x438038d892a5,0x233020f490a5,0xc6617020f450a6,0x4661d028e450a6,0x233030e490a5,0xc0204198f450a6,0x10300c08190e84c50a8,0xc0206198e450a6,0xc265b0101050a6,0x10305c2a040005450a8,0x602030c8d2a5,0x8211787490a5,0x300c48190787450a7,0x18463d0786450a6,0x2261806490a5,0xc660f020f450a6,0x8dc2a1d0881050a7,0x146610018e450a6,0x10300c080f0e85450a8,0x180426310b81050a7,0x81c660f0005450a7,0x6241e8bc50a5,0x14463b0b84450a6,0xe21178e450a5,0xc6a1d020bc50a6,0x106a18008bc50a6,0xc0205198c450a6,0x6271e83c90a5,0x6271c03c90a5,0x233028c490a5,0x430030b892a5,0x1603120f490a5,0x2c2e03120f450a6,0x2c063d028e450a6,0x22b030e490a5,0x2c2603120f450a6,0x8cc2e1d0681050a7,0x2c2606118e450a6,0xb0280c08020d85450a8,0x182c2e02020d450a7,0x10342a01028cc50a7,0x2c1e03120f450a6,0x585c063d0881050a7,0x2c1e06118e450a6,0x8cc1e1d0681050a7,0x8dc1e150681050a7,0x1808160f020d450a7,0x2c063b030c450a6,0x2c2e05118c450a6,0x2c2605118c450a6,0x22b028c490a5,0x624158f450a5,0xc4e390d02c50a6,0xc02051b8b450a6,0xc6a041d02c50a6,0x8000c370983450a7,0xc04041a8ac50a6,0xc48310d02c50a6,0x180408390882c50a7,0x10040a330783450a7,0xc0206178b450a6,0x18041a041d02c50a7,0x10041a19020ac50a7,0x10342a01020ac50a7,0x68440401020ac50a7,0x8020d120ac50a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,6] tails w2x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x3 : List ℕ := [0x31316cd084,0x1c3000128f09286,0x242e0e05285,0x252e0609285,0x237029649085,0x434029689285,0x8dc2a1d0d8109087,0x18042e350d8109087,0x32029609285,0x243a118189286,0x46e151e8109086,0x864360c8189286,0x245c018989285,0x100216038d09287,0x212954d084,0x101c02130f09286,0x3038043205178745088,0x46e3d088109086,0x14040e028e09287,0x18c4261d0d8149087,0x10c8201c0b8109287,0xc6a17180109086,0x1804263d080109087,0xc6637080109086,0x14060e030d09287,0x242d0c05285,0x45e3b0c81c9086,0x438129385285,0x18cc1e1d080109087,0x8dc1e15088109087,0x8642e0781c9286,0x242d0409285,0x10180018030b89287,0x32021409285,0x22f031449085,0x8000c029689286,0x3432011e8949086,0x46e3d068109086,0x8000a029609286,0x182c261d110109087,0x50502c1c018989287,0x2c2a021c8949086,0x34263b010949086,0x343202198949086,0x280807108d09286,0x3422011e8949086,0x10c0301c050109287,0x46e30068109086,0x50501c1a0089c9287,0x50503010008909287,0x342631010949086,0x34023d078909086,0x583c06310b8109087,0x2c2a11110949086,0x8000a021409286,0x42a1d0989285,0x585c1a1b010909087,0x2818031b0989286,0x6854161b010949087,0x68642a0b010949087,0x22c190909285,0x583c1a1b010909087,0x583c2e0d010909087,0x6844260b010949087,0x28180e118989286,0x28183a008909286,0x30700a008909286,0x28640c0089c9286,0x30600a008909286,0x50101407108b05287]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,5] tails w2x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x4 : List ℕ := [0x2121a4f864,0x6c1c1d024ce66,0x10002c3c0d024ce67,0x6c3c0b824ce66,0x14994f064,0x4661b1e020ce66,0x18e4261b0d020cc67,0x18d4321b0b020cc67,0xc66170b0a0ce66,0x800263b0e020ce67,0xc6a3b0b020cc66,0x46c170a8a0ce66,0x332e020ce65,0x46c130a8a0ce66,0x1121a4e864,0x45e1b1e820ce66,0x18a4221b1b0208c67,0xc723b07820cc66,0x8001628024ce66,0x18d41c1b0e820cc67,0x18d4321d08020ca67,0xc723307820cc66,0xc6a3b07820cc66,0xc720e098a0cc66,0x5e130a8a0ce66,0x18041e3b0e820ce67,0x18e4221b07820cc67,0x45e360c820ce66,0xc6a0e1e820cc66,0xc6619070a0cc66,0x4000f1a8a0ce66,0x45e3b07020ce66,0xc020f2c820ce66,0x45e3507020ce66,0x14990e064,0x1804161b1e020ce67,0x83432000d8a0cc67,0x4723d05020cc66,0x2c2e031b0a0ce66,0x685402000d8a0cc67,0x6060241c018a4ca67,0xc661915020cc66,0x6854261b000a0cc67,0x343200198a0cc66,0x2c26001a8a0ce66,0x8001a110d8a0cc67,0x6060221a000a4ca67,0xc722e05820cc66,0x6050221d000a4ca67,0x10e0221405024ca67,0x342200198a0cc66,0x68441c1b008a0cc67,0x343201170a0cc66,0x342a01170a0cc66,0x41e4006820ce66,0xc000b1d8a0ce66,0x6864023b05020cc67,0x62b1b0a0ce65,0x34661b000a0cc66,0x68642a0b000a0cc67,0x2b1a8a0ce65,0x345c1a008a0cc66,0x6864220b000a0cc67,0x68442a0b000a0cc67,0x34160f100a0ce66,0xc563b05020ce66,0x2c6e0d000a0ce66,0x2c660d000a0ce66,0x2c5e0d000a0ce66,0x824060d141284c67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,4] tails w2x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x5 : List ℕ := [0x14970ce84,0x36049708e85,0x2c3c110248e86,0x282d85c8e85,0x214958ce84,0x242600140f08e86,0xc8321a0d8248c87,0x1800323b098208c87,0x5012048dc8e86,0x282e0cc4e85,0xe42a1b098208c87,0x46c320a0248e86,0x2292d8488e85,0x360414c8e85,0x8240013048c88e87,0x4800020f040f08e87,0x48641c08110ec4c87,0x18e4221b0b0208c87,0x124f010d88e85,0x18d41c1b0d0208c87,0xd81e1c0a0248e87,0xc82c19088248c87,0x18b82a1b098208c87,0x6439088248c86,0x104f010cc8e85,0x41e3b118208e86,0xb82c1a088248c87,0x3048041e08180584e88,0x18b8221b098208c87,0xc5c360a0248c86,0x5e320a0248e86,0x2292e0388e85,0x1056018bc8e85,0x45213040b88e86,0x31413cce84,0x4000a049708e86,0x34321b108208c87,0x64541a008a08c86,0x2c1208118d88e86,0x342a001d8a08c86,0x5858261c018a08e87,0xc7233050208c86,0xc6a3b050208c86,0x283215108a08c86,0x4000a0414c8e86,0x3422001d8a08c86,0x583c2c1c018a08e87,0x684432001b0208c87,0x8cc1e1b050208e87,0x503c2e13018a08e87,0xc6a2e050208c86,0x28063b088a08c86,0x343201170a08c86,0x341c35008a08c86,0x281009110bc8e86,0x2b1d8a08e85,0x6864141a008a08c87,0x62b1b0a08e85,0x6854141a008a08c87,0x68642a0a008a08c87,0x281612110a48e86,0x6844141a008a08c87,0x6844320a008a08c87,0x68541c0a008a08c87,0x2c1e2a018a08e86,0x281a3a008a08c86,0x34720a008a08c86,0x346a0a008a08c86,0x34620a008a08c86,0x58241608118a84e87]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,3] tails w2x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x6 : List ℕ := [0x9110f0c8a4,0x10211b06c8ea5,0x281d8dc4ea5,0x281d85c8ea5,0x602040dcc8a5,0x82400080906c8ea7,0x7212048e84ca6,0x30480010120d8644ca8,0x50090905c8ea6,0x2291d8c84ea5,0x1824721b000484ca7,0x2291b0c84ea5,0x2291d8488ea5,0x12211b0488ea5,0x434040cc88a5,0x22f040ec8ea5,0x5c19048e84ca6,0x1824621a000584ca7,0x2e040dc8ea5,0xc5c12048e84ca6,0x8cc2c1b070204ea7,0x245c12010644ca7,0x24403b088484ca6,0x247211000c84ca6,0x22f048c88ea5,0x2291e0b84ea5,0x206c1b018444ca7,0x2400280b8b84ea6,0x30480010150d0384ca8,0x18207215008384ca7,0x1021198b84ea5,0x2291e0388ea5,0x237048b88ea5,0x45208098388ea6,0x200048c0c8a5,0x1600140ec8ea5,0x282c03148e84ca6,0xa0400c12020d8644ca8,0x2a040dc8ea5,0x282403148e84ca6,0x584c003b0b0204ea7,0x18282402048e44ca7,0x1834123b000484ca7,0x343209100c84ca6,0x22b048c88ea5,0x281c03148e84ca6,0x8bc2e1b050204ea7,0x50380602048e44ca7,0x8bc261b050204ea7,0x8cc1e16050204ea7,0x342209100c84ca6,0xd0480010010d0384ca8,0x8343200040b84ca7,0x68540200040b84ca7,0x22b048b88ea5,0x229150ec4ea5,0xc52390d0284ca6,0x400091b8a84ea6,0xc52350d0284ca6,0x180812390a8284ca7,0x45208098a84ea6,0xc52310d0284ca6,0x18247200088284ca7,0x18001235088284ca7,0x80209178a84ea6,0x183412210d0284ca7,0x10343200048a84ca7,0x10001a15048a84ca7,0x68440400048a84ca7,0x8000d148a84ca6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x6 : check [2,6,2] tails w2x6=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x7 : List ℕ := [0x1207010e8caa5,0x12021b87088c5,0x86e080b87048c6,0x242e021e06048c6,0x114858cec4,0x101001198708ea6,0x82400160906c4ec7,0x8d8101c098580ec7,0x2002370986048c6,0x2028011e8cc08c6,0x242e001d8484ec6,0x810020b8cc48c6,0x2028011e04c48c6,0x202818008cc48c6,0x481c04030a8508aa7,0x12021807088c5,0x2002360786c4ec6,0x201c011d85c4ec6,0x452100b86048c6,0x83c12000906c4ec7,0x2040042e1c0984008c8,0x20020f098584ec7,0x241e001d8484ec6,0x241e17000c84ec6,0x202014008cc48c6,0x41202080f048c6,0x242e001e0384ec6,0x4280b8bc48c5,0xbc121b0903c0ec7,0x82400160903c4ec7,0x12021a0bc48c5,0x2020011e83c48c6,0x850170803c48c6,0x2404300a03c48c6,0x1403ccec4,0x1609010f088c5,0x452160506c4ec6,0x2810011d85c4ec6,0x850180585c48c6,0x2024011586c4ec6,0x2040042e1d0a02c08c8,0x45213050584ec6,0x2416001d8484ec6,0x241617000c84ec6,0x301014008cc48c6,0x45e080506c4ec6,0x8c0101c0c02c08c7,0x4520f050584ec6,0x8c0101d0a02c08c7,0x10c012140b82c08c7,0x24160f000c84ec6,0x2c12001e0384ec6,0x50160583c4ec6,0x50120583c4ec6,0x4520f0604048c6,0x428058f048c5,0x5824003b0b8280ec7,0x810010c0ac48c6,0x5824003c098280ec7,0x8240017098284ec7,0x30100c008cc48c6,0xb0483c001b000280ec8,0x45217078284ec6,0x45213078284ec6,0x428080ac48c5,0x60a0021c0082c08c7,0x1020020c0c02c48c7,0x103010010a02c48c7,0x102018100082c48c7,0x68a40e01000304aa7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x7 : check [2,7,1] tails w2x7=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x8 : List ℕ := [0x6100eccea4,0x11b06c8ee4,0x11b0ec4ee4,0x2c011d85c4ee5,0x18e0cae3,0x8221a0748aa5,0x390a8684ce5,0x2a001d0584ce5,0x236098584ee5,0x1426001e0c80ec6,0x32001d8484ce5,0x11b0c84ee4,0x26001d8484ee5,0x2617000c84ee5,0x21a8d04ae4,0x1786c8ee4,0x39070684ce5,0x22001d0584ce5,0x1178588ee4,0x1c031a8684ce5,0x46c120d83c0ee6,0x62e090644ce5,0x22001d8484ce5,0x3211000c84ce5,0x260f000c84ee5,0x178ec4ee4,0x2c031d8444ce5,0x2000b0bc4ee5,0x24031d8444ce5,0x390a8384ce5,0x1178c84ee4,0x1e001e0384ee5,0x1b03c8ee4,0x2f0903c4ee5,0x10c4cae3,0xb000ec8ee4,0x1a19000e84ce5,0x1a001d0584ce5,0x200058588ee5,0x1a15000e84ce5,0x2c26160e0004ee6,0x1412018e44ce5,0x1a001d8484ce5,0x1a19000c84ce5,0x1613000c84ee5,0x140e018e84ce5,0x2c1e160d8004ee6,0x140e018e44ce5,0x28240f0d8044ee6,0x46c13078280ee6,0x1a11000c84ce5,0x14031d8444ce5,0x1a19000b84ce5,0x1a15000b84ce5,0x2000503c8ee5,0x1150ec4ee4,0x14390d00c4ce5,0x11b8a84ee4,0x342a001d0280ce6,0x6350c8284ce5,0x1198a84ee4,0x1a2e0d0004ce5,0x6310c8284ce5,0x635070284ce5,0x1178a84ee4,0x2d1d0280ce5,0x639068284ce5,0x62d0a8284ce5,0x62d070284ce5,0x600068a84ce5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x8 : check [2,8,0] tails w2x8=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 8) : ∀v∈tails,Evidence ([2,b,8-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k2x0
  · exact check_sound _ _ _ k2x1
  · exact check_sound _ _ _ k2x2
  · exact check_sound _ _ _ k2x3
  · exact check_sound _ _ _ k2x4
  · exact check_sound _ _ _ k2x5
  · exact check_sound _ _ _ k2x6
  · exact check_sound _ _ _ k2x7
  · exact check_sound _ _ _ k2x8
private def w3x0 : List ℕ := [0x1001000e8d2a5,0x1016010e892a6,0x32012e8dc10c5,0xc32011d85c50c6,0x181015852c4,0x32986c90c4,0xc2a011b86c50c6,0xc2a011d85c50c6,0x32150095c50c5,0x3298ec50c4,0x1804661d0c84c10c7,0x32a8dc50c4,0xc02351d84c10c6,0x406330c84c50c6,0x1148d2c3,0x81010000e892a6,0x2e032886c50c5,0xc22011d85c50c6,0x32110095c50c5,0x426031886c50c6,0x1864023d0784c10c7,0xc2a11008dc50c6,0x1804661b0884c10c7,0x18046a170884c10c7,0x406330884c50c6,0x22012d8bc10c5,0xc32011e83c50c6,0x191093c50c4,0xc2a011e83c50c6,0xc2a19008bc50c6,0x32a8bc50c4,0xc22011e83c50c6,0x22190093c50c5,0x22150093c50c5,0x101013852c4,0xd0096c90c4,0x16170196c50c5,0xc1a011d85c50c6,0x1a190095c50c5,0x1a150096c50c5,0x18046a1d0c82c10c7,0x1a150095c50c5,0xc6a3b0082c10c6,0x1a190094c50c5,0x6550584c50c5,0x1a110096c50c5,0xcb21d0583c10c6,0x1a110095c50c5,0x18046a1b0882c10c7,0x180466190882c10c7,0x1a110094c50c5,0xc1a011e83c50c6,0x1a190093c50c5,0x1a150093c50c5,0x1a110093c50c5,0xd1096c50c4,0x2c065d0c82c10c6,0x32c8ac50c4,0x306854021b0082c10c8,0x6590a82c50c5,0x32a8ac50c4,0x2c065b0882c10c6,0x6590882c50c5,0x6510a82c50c5,0x3288ac50c4,0x1a212d82c10c5,0x4062d0c82c50c6,0x64d0982c50c5,0x4062d0882c50c6,0xd0480802000682c50a8]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,7] tails w3x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x1 : List ℕ := [0x70096cd0a4,0x8190097490a5,0x81406010e8e450a7,0x40c011e86490a6,0x181002030c85c90a7,0xc032986c90a5,0x1032012987450a6,0x10300c261d0086450a8,0x181000030a85c90a7,0xc03298ec50a5,0x8142e031d85450a7,0xa032a8dc50a5,0x30200802150d84c50a8,0x181004010c84c90a7,0xc08020004cd0a6,0xa0f0197490a5,0x1032012787450a6,0x1c025d0786450a6,0x81806010806490a7,0x141e032a87450a6,0x303864023d0784c10a8,0x1426100196450a6,0x8141e031e85450a7,0x3120042a170785410a8,0x181c02000884c90a7,0x81406010d8c450a7,0x10025b0b84450a6,0xc0f1196450a5,0x10280c261b0084450a8,0x1426160194450a6,0xc032a8bc50a5,0x40a011d84490a6,0x81406010b04490a7,0x181c04030a83c90a7,0x181c02030883c90a7,0xe0d0096c90a5,0x103034321b0d00450a8,0x5818063d0086450a7,0xa032685c90a5,0xd0a8040c1b0d00450a8,0xd0a8040a1b0c00450a8,0x101a150095c50a6,0x681004011d84c50a7,0x189004190584c50a7,0x681004010004c90a7,0x1068440c1b0d00450a8,0x103034321d0700450a8,0x18160f0196450a6,0xd0a8040c1d0700450a8,0xd0c84c0c020700450a8,0x189c00110584c50a7,0x5814063b0084450a7,0x1416170194450a6,0x1c1a150093c50a6,0xc032683c90a5,0x8181a3b0d00450a7,0x48a170d83450a6,0xc032c8ac50a5,0xc88150d02c50a6,0x189004190a82c50a7,0x181004000a8ac50a7,0x894040f0d83450a7,0x189002190882c50a7,0x189c00150882c50a7,0xa03288ac50a5,0x109c020c0d02852a7,0x20380400180602852a8,0x20601806010a02852a8,0x20300c00100602852a8,0xd0200802000682c50a8]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,6] tails w3x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x2 : List ℕ := [0x710170d284,0xe38001709285,0x441e0e05285,0x451e0609285,0x836008e09286,0x82805118f09286,0x184c2e04100f45087,0x18661c019645086,0x2404108e09286,0xa22290e85285,0x146e1c019545086,0x836111505285,0x1010641a008d05287,0x80a36018d09286,0x4108d0d285,0x82e011709285,0x107201278745086,0x185e1c019645086,0x1c05108e09286,0x184c2205100f45087,0x30a8443a17030805088,0x146610019645086,0x185e1c019545086,0x84c720f020885087,0x8082e008d09286,0x441d0c05285,0x146e1c019445086,0xc38101385285,0x14661c019445086,0x146616019445086,0xa2e111505285,0x441d0409285,0x83006108b89286,0x2405118c09286,0xa2e018c09286,0xe2c001709285,0x83432061d0845087,0x2c0c3c019645086,0x1404108e09286,0x685402051d0845087,0x3020d4301b058045088,0x2c0c33019645086,0x82c0e3d000d45087,0x185616019545086,0x1407108d09286,0x83422051d0845087,0x3020c4301b058045088,0x2c1e06119645086,0x2020c42a1b058045088,0x3020d4300e058045088,0x145610019545086,0x2c0a3c019445086,0x2c2e05119445086,0x2c0a33019445086,0x1405118c09286,0x4461e8a85285,0x85c0a3d000b45087,0xe202b0b05285,0x818661d000b45087,0x84c2e07100b45087,0x821190b05286,0x8185e1d000b45087,0x85c1e07100b45087,0x84c1e07100b45087,0xc20270b05285,0x82c0c3d000b45087,0x182c2e06100b45087,0x584c0606100b45087,0x82c1e07100b45087,0x80821160a85286]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,5] tails w3x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x3 : List ℕ := [0x420920fa64,0x859009749065,0x5c3a38021009066,0x1c025d028e49066,0x620920f264,0x2a06201749065,0x64261b131089066,0x14ae3d0a00c9066,0x2605211649065,0x263b121089065,0x39643413090049067,0x1cb233090049066,0xc04252e0549066,0xa56011549065,0x620120ea64,0x84e009749065,0x5c3a31021009066,0x5c7a11021009066,0x141e06111649066,0x4c3a30021009066,0x39643a0e090049067,0x109c18198049066,0x39543a0e090049067,0x3954320e090049067,0x141e04111549066,0x443a30029009066,0x447a17029009066,0x5c6210021009066,0x189e3b0900c9066,0x1cb00e198049066,0x10a2330a0049066,0x10025b030c49066,0x182e05101449066,0x2606201449065,0x520920e264,0x1407209749065,0x1cb20a0e8849066,0x585c2c1c0390c9067,0x1605211649065,0x1caa0a0e8849066,0x39603413050049067,0x10b033050049066,0x39543413050049067,0x39543013050049067,0x1804209549065,0x10a20c0d8849066,0x6844301a029049067,0x342218129049066,0x39443413050049067,0x39443213050049067,0x39442a13050049067,0x583c201c0210c9067,0x34320e131049066,0x1c9c33060049066,0x1606201449065,0x163b121089065,0x34701a029049066,0x341819129049066,0x7068107413050049068,0x68642a0c029049067,0x3016131210c9066,0x345c1a031049066,0x6864220c029049067,0x68442a0c029049067,0x34222c029049066,0x50900e3b058089267,0x30700b021009266,0x30680b021009266,0x30600b021009266,0x28160d131089066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,4] tails w3x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x4 : List ℕ := [0x821914fa64,0x2e08219708865,0x2c3b149088e65,0x406282d05c8866,0x820918f264,0x1253011708865,0x5838340490c8e66,0x98583619041088e67,0x10540195c8865,0x400331e0a08e66,0x4c7616041088e66,0x2636141088e65,0x824861d008508867,0x2e09219508865,0x820118ea64,0x40042009118f08867,0x5838300490c8e66,0x41583819088048e67,0x10500195c8865,0x481e1c1490c8e66,0x78543616041088e67,0x20a419178048e66,0x784c3615041088e67,0x581e15141088e66,0x4124f018d08866,0x1e3b141088e65,0x4158340f088048e67,0x495c2016088008e67,0x3c7615041088e66,0x8190383209078048e68,0x1e35141088e65,0x800292d8408866,0x1257001408865,0x1253001408865,0x820914e264,0x1a08209708865,0x24ae0c0d8808e66,0x20ac3c068048e66,0x14092115c8865,0x28241c1490c8e66,0x585c2a1d041008e67,0xa0405828091c0048e68,0x5048281a049048e67,0x2c2e15141008e66,0x1609219508865,0x249e0c0d8808e66,0x4158340f068048e67,0x20b22f060048e66,0x5038281a049048e67,0x4158280f068048e67,0x58242a30040808e67,0x4138340f068048e67,0x817064120f060048e68,0x41481c0f068048e67,0x1a08209408865,0x143b149088e65,0xa04058123a060048e68,0x341617141008e66,0x28681a049048e66,0x50482c0c049048e67,0x1635141008e65,0xa04038123a060048e68,0x50382c0c049048e67,0x50481c0c049048e67,0x34160f141008e66,0x50a0123a060048e67,0x286c0c049048e66,0x28640c049048e66,0x285c0c049048e66,0x34140b141088e66]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,3] tails w3x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x5 : List ℕ := [0x910170ce84,0x105c1009000f48887,0x4481e8e44a85,0x481d85c8e85,0x209110d8ce85,0x1034009748885,0x105c2608100f44887,0x24445d0905c4886,0x41034018dc8886,0x6491e8d04a85,0x24721b011504a86,0x180810200a8e04a87,0x2491d8488e85,0x42e09118d08886,0x253048c88e85,0x82009100f48886,0x10402e09100f44887,0x820601c018dc4887,0x30480810000805c8888,0x8402608100f44887,0x20805c3a13048804888,0x2068110095c4886,0x245e1b011504886,0x245e17011504886,0x41e09118d08886,0x6491d0c04a85,0x1820701a008c44a87,0x81220188e04a86,0x24445d090444a86,0x246616011404886,0x180812210a0c44a87,0x2491e0388e85,0x30480010010b8408888,0x81233000c08886,0x8118bcce85,0x102c009748885,0x1020700b0d0844887,0x1030123d000dc4887,0x81809100dc8886,0x83028091d0844887,0x2040e0241d058044888,0x1020680b018dc4887,0x2c123b011504886,0x2c1237011504886,0x41609118d08886,0x604002091d0844887,0x2040e0221c058044888,0x2058110095c4886,0x2040d0221c058044888,0x3048c43013050004c88,0x2c1e09111504886,0x82c103c018c04887,0x245616011404886,0x824660c000c04887,0x8122b000c08886,0x6491d8b04a85,0x1020701a008b44a87,0x180812210c8b04a87,0x18246a1d000b04a87,0x10602809100b44a87,0x12222a0b44a85,0x1040103d000b44a87,0x10602009100b44a87,0x10402809100b44a87,0xc1220188b04a86,0x1030103d000ac4887,0x10303009100ac4887,0x10302809100ac4887,0x10302009100ac4887,0x81220160ac4886]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x5 : check [3,5,2] tails w3x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x6 : List ℕ := [0x900168cca4,0x10012b06c8ea5,0x102006020e8e44aa7,0x50000d85c8ea6,0x100200864cca6,0x10120096c8ea5,0x242a022c0684aa6,0x18242a021d0604aa7,0x8240400098588ea7,0x182404030e8d04aa7,0x480c043d0c8504aa7,0x1219111504aa5,0x412011d8488ea6,0x412011b0488ea6,0x182400030a8488ca7,0x2000011786c8ea6,0x18240438088684aa7,0x18c410010d0604aa7,0x50010705c8ea6,0x242a02280684aa6,0x21400c221a0a8600aa8,0x20400c2215008604aa8,0x304808221d018504aa8,0x243211011504aa6,0x8240601078488ea7,0x182404030d0c04aa7,0x20400c02180d0444aa8,0x10605201000444aa7,0x102028031e8444aa7,0x3048083014000444aa8,0x10032a8c04aa5,0x452010e0388ea6,0x452000b8388ea6,0x2006010903c8ea7,0xc120200838cca6,0x16090016c8ea5,0x206864101d0d8084aa8,0x682402021d0604aa7,0x58240602000588ea7,0x2040342a1d0d8084aa8,0x206864101a098084aa8,0x18a40015060604aa7,0x6824043d018504aa7,0x241a19011504aa6,0x8240001058488ea7,0xd08808101d0d8084aa8,0x304864043d088300aa8,0x3048040011060604aa8,0x2068543a08070084aa8,0x304854320e060084aa8,0x241a11011504aa6,0x602002031d0444aa7,0x2040040018068444aa8,0x10a00214068444aa7,0x502006020083c8ea7,0x10201a3d0d8084aa7,0x18a402190d0304aa7,0x182404010c8b04aa7,0xc92150d0304aa6,0x18a404190a8304aa7,0x10032a8b04aa5,0x18a402110d0304aa7,0x18a40219088304aa7,0x18a40015088304aa7,0x18240200088b04aa7,0x10a0020c0d02c48a7,0x20602002000c02c48a8,0x20400c02140602c48a8,0x20602006000802c48a8,0xc0400c02000602c48a8]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x6 : check [3,6,1] tails w3x6=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x7 : List ℕ := [0x60016ccea4,0x12b06c8ec4,0x32c0e84ac4,0x2c011d85c4ec6,0x164ccc3,0x80e14018f48aa6,0x830031a8684ac6,0x828031e8644ac6,0x236098584ec6,0x2a022d0d00ac5,0xc32021e8504ac6,0x19111504ac4,0x426001d8484ec6,0x2617001484ec5,0x15101484cc4,0x2786c8ec4,0xc0438088684ac6,0x820031e8644ac6,0x4002f0b8584ec6,0x2a02280684ac5,0xcb01d0a0440ac6,0xc04310a8604ac6,0xc22021e8504ac6,0xc2219010d04ac6,0x260f001484ec5,0x2288e84ac4,0xc32021d0404ac6,0x19111404ac4,0xc2a021d0404ac6,0x806380a0444ac6,0x15111404ac4,0x41e001e0384ec6,0x2360703c4ec6,0x4002f0903c4ec6,0x1938ccc3,0xb0016c8ec4,0x1818019684ac5,0x818031e8644ac6,0x1617001584ec5,0x1a15011684ac5,0xcb01a0a8300ac6,0x1a15011604ac5,0xc1a021e8504ac6,0x1a19011504ac5,0x1613001484ec5,0x1a11011684ac5,0x1808621d0c8300ac7,0x651060604ac5,0x1808621a0a8300ac7,0x100c7015088300ac7,0x1a11011504ac5,0xc1a021d0404ac6,0x458068444ac5,0x1814019444ac5,0x140e0093c4ec5,0xd111684ac4,0x30065d0c8300ac6,0x32c8b04ac4,0x30065a0a8300ac6,0x6590a8304ac5,0x32a8b04ac4,0x306844041a010300ac8,0x659088304ac5,0x655088304ac5,0x3288b04ac4,0x1a222d0300ac5,0x8062d0c8304ac6,0x8062d0a8304ac6,0xc5a11010304ac6,0xb0280c0400058284ea8]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x7 : check [3,7,0] tails w3x7=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([3,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k3x0
  · exact check_sound _ _ _ k3x1
  · exact check_sound _ _ _ k3x2
  · exact check_sound _ _ _ k3x3
  · exact check_sound _ _ _ k3x4
  · exact check_sound _ _ _ k3x5
  · exact check_sound _ _ _ k3x6
  · exact check_sound _ _ _ k3x7
private def w4x0 : List ℕ := [0x30096cd0a4,0x17019ec90a4,0x33d8dc50a4,0x33d85c90a4,0x33c85c90a4,0x2032986c90a5,0x42e032a86c50a6,0x80c6a1b0185c50a7,0x33a85c90a4,0x203298ec50a5,0xc72011e84c50a6,0x32a8dc50a5,0x100406350d84c50a7,0x802031c84c90a6,0x194cd0a4,0x11009ec90a4,0x42e032886c50a6,0x27d0786450a5,0x33705c90a4,0xc22012986c50a6,0x18e4023d0784c10a7,0xc2a0e0095c50a6,0xc62011d84c50a6,0x1804a6190884c10a7,0x400031884c90a6,0x33e8bc50a4,0x67d0c83c50a5,0x6191093c50a5,0x80c6a1d0183c50a7,0xc2a180093c50a6,0x2032a8bc50a5,0x33e83c90a4,0x33c03c90a4,0x33a83c90a4,0x33883c90a4,0xd009ec90a4,0x10041a190d88450a7,0x1834023b0185c50a7,0x4000d018dc90a6,0x10342a010d88450a7,0xd0c84c3a020000450a8,0xc1a150095c50a6,0x18081a011d84c50a7,0x81a190094c50a6,0x180802000684c90a7,0x684404010d88450a7,0x6864023d0700450a7,0xc1a110095c50a6,0xd0884c36020000450a8,0x20083432130700450a8,0x1a110094c50a6,0x1834023d0183c50a7,0xc1a190093c50a6,0xc1a150093c50a6,0x8020d018bc90a6,0x8020d1d88450a6,0x6790d02c50a5,0x2032c8ac50a5,0x6750d02c50a5,0x806590a82c50a6,0x32a8ac50a5,0x6710d02c50a5,0x406590882c50a6,0x6550882c50a6,0x3288ac50a5,0x4044c0d02852a6,0x80004380602852a7,0x180404340602852a7,0x180004300602852a7,0x18080200060a852a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,6] tails w4x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x1 : List ℕ := [0xe0200170d285,0x819009f49085,0x89406010e8e45087,0x89404010e8649087,0x30000418018d89287,0x1c0233000f49086,0x20300024180e8805288,0x2800241b011605287,0x8140213010e49087,0xa03298f45086,0x3804301d001485287,0x80e191094c5086,0x3804661d000d45087,0x140639010cc9086,0xc0e02008c8d286,0xa0f019f49085,0x10183000270705287,0x28001c1b011605287,0x814060f010e49087,0x20380024100e8805288,0x60700854301b070045089,0x2000240f011605287,0x300c201d001485287,0x1203060240e018845288,0x10022f010d49086,0x89406010d8c45087,0x3008301d001385287,0x18020f119645086,0x3008281d001385287,0x30082817001385287,0x80c0f119545086,0x89400010d8449087,0x8140617000c49087,0x8180213000c49087,0x38000410008b89287,0x80d009f49085,0x10300018180d0805288,0x2800141b011605287,0x1018060b008e49087,0x10303028000d0805288,0xd0384c3a18000845088,0x28001412011605287,0x3804181d001485287,0x3038302817090009288,0x2c0a02100d49086,0x30380018100e0805288,0x7088643a0b000845088,0x2800140e011605287,0x7088543a0b000845088,0x203834320e098049088,0x1030302811090009288,0x2000141b011405287,0x20001416011405287,0x20001412011405287,0x14060b008c49087,0x89406010e0b45087,0x203808301a008a85288,0x80c032c8ac5086,0x2000241a008b05288,0x30602403108a85287,0x101c06001a8ac5087,0x203808201a008a85288,0x2038003011008a85288,0x28382803108b05287,0xa03288ac5086,0x20380c181a008a85288,0x60183003108a85287,0x60182803108a85287,0x601c2003108a85287,0x181c0001160a85287]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,5] tails w4x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x2 : List ℕ := [0xc0932000fa65,0x83a2c024c265,0x83a1c0a4c265,0x1072181d820c266,0x100614104f265,0x28041d124c265,0x4830041d0a4c266,0x1c723a09020c266,0x1072150c0a0c266,0xe3a190a4c265,0x10701a090a4c266,0x20e42a180a020c267,0x1c681a090a4c266,0x300419124c265,0x514188ea64,0xe3a27024c265,0x1c743907024c266,0x38e0320e0d820c267,0x1072110c0a0c266,0x481c071d0a4c266,0xa060340e020a4c267,0x105c150c0a0c266,0x105c1a0a0a4c266,0x38d4300e09020c267,0xe3109124c265,0xe3a170a4c265,0x38c4320e0d820c267,0x1c7019070a0c266,0x10623a0a020c266,0x1c7015070a0c266,0x38c42a0e09020c267,0x1c620e1e820c266,0x1c6219070a0c266,0x1c6215070a0c266,0x614980e264,0x18041d124c265,0x6014041d0a4c266,0x38e4301a05020c267,0x1c701915020c266,0x5014041d0a4c266,0x38d4301a05020c267,0x106a0a0c0a0c266,0x30083a090a4c266,0x1c700a0a8a0c266,0x180419124c265,0x3818071d0a4c266,0x38c4321a05020c267,0x10620a0c0a0c266,0x38c42a1a05020c267,0x38c42a1905020c267,0x1c620a0a8a0c266,0x20c41c1a06020c267,0x1c720c070a0c266,0x1c6a0c070a0c266,0x105c1116020c266,0xe3a150a4c265,0x681c701a05020c267,0x3414071c0a0c266,0x38b42a1a05020c267,0x38d4320c05020c267,0x30082a0a8a0c266,0xd03844340605020c268,0xd088600c0405020c268,0x20d4220c05020c267,0x341804170a0c266,0x609c3a0405824c067,0x60601a0615824c067,0x60501a0615824c067,0x60400e2d05824c067,0x34182615824c066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,4] tails w4x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x3 : List ℕ := [0xc2922000fa65,0x182e08220f08666,0x295836190d0248467,0x105c0215c8665,0x823104f264,0x202805248f08666,0x495436160d0148467,0x24a61b0b0908466,0x30a40c14040d88667,0x10a41b198248466,0x484c7616040908467,0x484c6e16040908467,0xa5c049508665,0xa56041508665,0x624100ea64,0x141050020f08666,0x4964361d070148467,0x249c1b0b8908466,0xc50041588665,0x4954360e0d0148467,0x90983c3616040908468,0x24aa0f0b0908466,0x4854760e040948467,0x484c5e16040908467,0xc50041488665,0x149c3b0d0248466,0x24ae1b070908466,0x1257170908465,0x24a61b070908466,0x24ae13070908466,0xa4e1a8a48465,0x14105c020c08666,0xa56041408665,0x28a40a12040c08667,0x822104e264,0x181608220f08666,0x4834321b140948467,0x24961b0b0908466,0x104a0295c8665,0x6824261b140948467,0x9098343616040908468,0x24aa0a0b8908466,0x58242a3b040908467,0x58242c081a8908467,0x281009131508666,0x48343631040948467,0x90785c360d040908468,0x249e0d0b0908466,0x494c360f050108467,0x90983c2c0d040908468,0x48bc14080a8908467,0x2c125b070908466,0x249617070908466,0x2c1255070908466,0x141604141408666,0x20280a3b158248467,0xb0485c360d040908468,0x249a0a0b8908466,0xb0484c360d040908468,0xb04858260d040908468,0x502016091a8908467,0xb0483c360d040908468,0x90583c2c0d040908468,0xb0483c2a0d040908468,0x6824160f140908467,0x50a0340c0489c8267,0x50a0320c0489c8267,0x50a0280c0489c8267,0x6020142e0489c8267,0x68241828150108267]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,3] tails w4x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x4 : List ℕ := [0x10122513008f666,0x123d2c010c065,0x103c1b89cc665,0x246e3d0c01cc066,0x81218cee64,0x123d2a010c065,0x60343504094c266,0x2064191e01cc266,0x2466190c098c066,0x2078330a010c666,0xc82034090a094c267,0x2e281a090c665,0xc7d040d48065,0x6028091a894c066,0x80812108e665,0x20091e910c065,0x4430081d094c266,0x20621a0c094c266,0x12310c114c065,0x4410340d094c266,0x40c830110e810c267,0x20640e0c89cc266,0x882034090a094c267,0x6422081a094c266,0x4028091a894c066,0x103c17890c665,0x20701a08894c266,0x2060370b014c666,0x2068111e010c266,0x40b828190881cc267,0x1e281a090c665,0x24623d08018c066,0x123808914c065,0x24660f0809cc066,0x80912108de65,0x18091e910c065,0x6418081d094c266,0x2054191e01cc266,0x24720b0c098c066,0x20680d0d094c266,0x40e0241a06810c267,0x20640d0b09cc266,0x403434090a094c267,0x502032090a09cc267,0x3028091a894c066,0x4418081d094c266,0x40e0221d05010c267,0x205c0c0c89cc266,0x40c0241a06810c267,0x40c8201806810c267,0x6020220909090c267,0x205c3c0681cc266,0x403872090601cc267,0x20640e1681cc266,0x245e0d0809cc066,0x103c15890c665,0x5020721a0601cc267,0x30102a0b894c666,0xa0404834090601cc268,0xa0406412120601cc268,0x30160819094c666,0xa0403834090601cc268,0x40d81c0d0601cc267,0xc04044121405010c268,0x20602b05014c666,0x50a034090601cc267,0x50581a081601cc267,0x5020640d0601cc267,0x50381a081601cc267,0x34182815010c266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x4 : check [4,4,2] tails w4x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x5 : List ℕ := [0x120100170ce85,0x46c08018f08e86,0xa002000d8dc4e87,0xa006000d85c8e87,0xc1201010d8ce86,0x1213001f08e85,0x1048002c120d0844e88,0x4808261d001584e87,0x8240013010d88e87,0x8a400010d8c84e87,0x48042e1d001484e87,0xa00202098d84e87,0x8a406010d8488e87,0x5016010cc8e86,0x8240013018c88e87,0x5c09008f08e86,0x40046c0f018f04e87,0x1048001e1b010d84e88,0x1824020f010d88e87,0x40041e130e8804e88,0xf0485836120108c4e88,0x8242610001584e87,0x48041e1d001484e87,0x48042e0f001484e87,0x4520f018c88e86,0x8a400010e0b84e87,0x48006c1b010bc4e87,0x182400021b0bc4e87,0x400c241a0093c4e87,0x2024190093c4e87,0x8a40003090bc4e87,0x8a404010e0388e87,0x240036010bc8e86,0x200212018bc8e87,0x81000018bcce86,0x120b001f08e85,0x30480016170e0804e88,0x4808161d001584e87,0x2c1203110d88e86,0x8a4260a0e8804e87,0x90985c360a010804e88,0x58240415001584e87,0x4804161d001484e87,0x48041617001484e87,0x1824000b008c88e87,0x30482c1e000e0804e88,0xb048583810018804e88,0x30482c2e100b0008e88,0x90983c360a010804e88,0x11485c2a10050004e88,0x4000140e0094c4e87,0x400c141a0093c4e87,0x30482c1e100b0008e88,0x502006140093c4e87,0x281003110bc8e86,0x8a400010e8a84e87,0x1048042e1b010a84e88,0x8a400030b8a84e87,0x104804261b010a84e88,0xb0202403110ac4e87,0xc1200290ac4e86,0x1048041e1b010a84e88,0x40581e03110ac4e87,0x48005c12010ac4e87,0x18240202178a84e87,0x3048041a1d000b04a88,0x68243001100b04a87,0x68242a01100b04a87,0x68242201100b04a87,0x18240400160ac4887]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x5 : check [4,5,1] tails w4x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x6 : List ℕ := [0x200970c8a4,0x18009f088a4,0x13e0e048a4,0x13e06088a4,0x115cc8a4,0x13011f088a4,0x830012987048a6,0x868011e85c48a6,0xc02021a05c88a6,0x23e0cc48a4,0x47c0c04c48a5,0x4181094c48a5,0x23e04c88a4,0x23b84c88a4,0x23a04c88a4,0x4012807088a5,0x842370807048a6,0x180404300e05c48a7,0xc00021805c88a6,0x426022807048a6,0x1004a01d0a05c08a7,0x180802300a05c48a7,0x808601c0104c48a7,0x830100094c48a6,0x23804c88a4,0x23e8bc48a4,0x180802370e04048a7,0x180802000b8c048a7,0x466021e04048a6,0x80004370984048a7,0x4141093c48a5,0x23e83c88a4,0xc00011b84088a6,0x800011984088a6,0x940c8a4,0xc009f088a4,0x606006010e08448a7,0x180818011e05c48a7,0x180802000605c88a7,0x180418140e08448a7,0x6060023d0900448a7,0xc18140095c48a6,0x1030023c0104c48a7,0x818180094c48a6,0x4000c010cc88a6,0x183020010e08448a7,0x6060023c0880448a7,0x18001810008dc48a7,0x6050023c0880448a7,0x10d030110580448a7,0x818100094c48a6,0x180416021e04048a7,0x18001617010c048a7,0x16130114048a6,0x180802000584088a7,0xc020c1e08448a6,0x4780d02c48a5,0x22c0ac48a5,0x4740d02c48a5,0x404580a02c48a6,0x2022a0ac48a5,0x4700d02c48a5,0x4580802c48a6,0xc04540802c48a6,0x2280ac48a5,0x8024b0d8284ea6,0x18000237058284ea7,0x10000233058284ea7,0x1808022f058284ea7,0x18080200058a84ea7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x6 : check [4,6,0] tails w4x6=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([4,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k4x0
  · exact check_sound _ _ _ k4x1
  · exact check_sound _ _ _ k4x2
  · exact check_sound _ _ _ k4x3
  · exact check_sound _ _ _ k4x4
  · exact check_sound _ _ _ k4x5
  · exact check_sound _ _ _ k4x6
private def w5x0 : List ℕ := [0x4268c283,0x84b0708684,0x103a1c0a48285,0x84e0588684,0x4260c283,0x10320e1248685,0x2472130d8a08486,0x48d836120c8248487,0x5c521609020c686,0x103a190a48285,0x58103b0a8a48486,0xc8243008090a08287,0x103c049488685,0x1217041c88685,0x111148d284,0x8478708684,0x24720f0d8a08486,0x24760f0c8a08486,0x8480588684,0x245e150d8a08486,0x40e81c18090248287,0x48e42c12078248487,0x38103b098a48486,0x70202c09098a48487,0x120f041c88685,0x103a170a48285,0x247619078a08486,0x1038170a48285,0x48b83612078248487,0x48bc1c120c8248487,0x2229190a08285,0x84e03c8684,0x84b03c8684,0x3c600809020c686,0x4238c283,0xb042708684,0x14160d8a50485,0x58501b06824c486,0x2c2e080b0a0c686,0x24141b19024c486,0x6864121a09020c287,0x58521206824c486,0x28103b098a48486,0x48282c1209824c487,0x1609041c88685,0x140e0d8a50485,0x6864101a07020c287,0x282c19078250486,0x6844121a09020c287,0x4034301507020c287,0x48281c1209824c487,0x38501b05824c486,0x281c19078250486,0x38521205824c486,0x2c1e08080a0c686,0xd1d0a10284,0x5020321b05824c487,0x100d1c0a0c285,0x28501b09824c486,0x48282c1205824c487,0x201a3509020c286,0x5038101b05824c487,0x1439078250485,0x48281c1205824c487,0x100d170a0c285,0x28501b05824c486,0x50202c0d05824c487,0x24143205824c486,0x50201c0d05824c487,0x30500d05824c086]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,5] tails w5x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x1 : List ℕ := [0x5041f0c684,0x101236048ec8486,0x1012161d8a48486,0x8093d8588485,0x6041d8c684,0x8093986c8485,0x2058101b1a8248487,0x102c3b09824c486,0x81629824c485,0x24081b198a08486,0x2058241b0a824c487,0x2058241909824c487,0x24081b0414c8486,0x816049cc8485,0xc0804948c685,0x14122e048ec8486,0x2024320f0d8a08487,0x5048583619070248488,0x142c0f0c8a4c486,0x2038101b198248487,0x20382c1b09824c487,0x28581c1909824c487,0x2038241b09824c487,0x20381016098a48487,0x80e049cc8485,0x14120e1d8a48486,0x404838360f0b0248488,0x103216078a4c486,0x141c3b09824c486,0x141c3909824c486,0x2038240f09824c487,0xa093d8388485,0x101c19078a4c486,0xa0e29824c485,0x6041bcc684,0x14040d924c485,0x481014160d8a48487,0x2058321b05824c487,0x102c0b0c8a4c486,0x2028101b198248487,0x2858241b06824c487,0x20642c1205824c487,0x2028241b09824c487,0x2828241909824c487,0x80a049cc8485,0x4814140e0d8a48487,0x20382c1b05824c487,0x141c0b0c8a4c486,0x2038241b05824c487,0x2038241905824c487,0x2028240f09824c487,0x101c3b05824c486,0x102c0d078a4c486,0x101c3205824c486,0x101c0d078a4c486,0x2028101b158248487,0x20282c1b05824c487,0xa0a1c8a4c485,0x2028241b05824c487,0x2058240d05824c487,0x101213150a48486,0x20281c1b05824c487,0x20581c0d05824c487,0x2838240d05824c487,0x80a178a4c485,0x18163c05020c686,0x282c2e0c05020c687,0x282c260c05020c687,0x302c1e0c05020c687,0x60181a0b06024c087]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,4] tails w5x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x2 : List ℕ := [0x414168c284,0xa37041708685,0xe391d0a08285,0x105a030e48285,0x414160c284,0xc28290708685,0x18701d198248086,0x30e03a130c0248087,0xc33049608085,0xe3a190a48285,0x1c721a090a08286,0xc38198a48085,0x83a049508285,0xc38049548085,0x714948c284,0xc2f041708685,0x5c0e310e8a08086,0x1c621d0b8a48086,0x124f038e08085,0x1c601d198248086,0x20d83613070248487,0x187035080248086,0x1c601d098a48086,0x1c6018098a48086,0x2006149548085,0x8311d0a08285,0x1c701a070a08286,0xc37188a48085,0x20c43412088208287,0x38e02013080248087,0xe30198a48085,0x105a028c48285,0xc37049448085,0xc29298448085,0x714138c284,0x200a2b040f08686,0x1c58170e8a48086,0x2c0e3d0c0a48086,0x280a060415c8686,0x300e3d198248086,0x20d83615058248487,0x187035058248086,0x300e3d098a48086,0x303007198a48086,0x1605141508685,0x1858110e8a48086,0x20b83616058248487,0x2c0e300c0a48086,0x70147615058248487,0x30e02811058248087,0x302007198a48086,0x340c3d080a48086,0x340c38080a48086,0x38c02811058248087,0xa2a041408685,0x340e3a150208286,0x38e0340a068208287,0x601c080d0c8a08287,0x20d4340c050208287,0x38e02a0b060248087,0xe32168a08285,0x38c4340a068208287,0x68602006158248087,0x30c0260d060248087,0x50100e0d088a08287,0x340c3d060a48086,0x681c0c17060a48087,0x1c6a0b060a48086,0x58180e11060a48087,0x681c0c0b060a48087]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,3] tails w5x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x3 : List ℕ := [0x913174c084,0x1038021688285,0x12371e89c8085,0x103a031648285,0x913160c084,0x1c1034020e88286,0x246a180e8988086,0x246a1d0c0988086,0x1032039648285,0xc491e8d44085,0x60123d0a8948086,0x1238198988085,0x85a048d08285,0x103208120d08286,0x6240d4c084,0x102e039688285,0x24621d1b8188086,0x44123d0b8988086,0x1030021648285,0x246a1d180188086,0x48cc3a18088188087,0x2466110c0988086,0x40123d0a8948086,0x48d430100a8188087,0x102208120d08286,0x12311e8988085,0x24721d080988086,0x12311b8988085,0x246a1d080988086,0x247213080988086,0x1235180988085,0x103a029448285,0x1036039448285,0x1032021448285,0x913144c084,0x10102c020e88286,0x245a180e8988086,0x245a1d0c0988086,0x102a039648285,0x246a1d160188086,0xc0247a13058188087,0x24660d0c0988086,0x30123d0a8988086,0x48d43213060188087,0x1c1a08138c88286,0x24621d160188086,0x48c43a18058188087,0x24620b0c0988086,0x88247a13058188087,0x48e02a10058188087,0x3012310a8988086,0x34123d080988086,0x341239080988086,0x342a09180988086,0x102a021448285,0x34123d158188086,0x48dc3a0d0601c8087,0x122d1c0988085,0x48cc3a0c0581c8087,0x48d42e0c0581c8087,0x341809198988086,0x48bc3a0d0601c8087,0x48dc200d0601c8087,0x48cc220c0581c8087,0x1230168988085,0x28123b068948486,0x24720a058908486,0x584c122d050108487,0x48bc1a0a058108487,0x301a29158188086]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x3 : check [5,3,2] tails w5x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x4 : List ℕ := [0x8021e8c284,0x2408190296c8486,0x2008181d0908286,0x242e3d0c01cc086,0x8039e4c284,0x1412130216c8486,0x481426160d8908487,0x4854321b0b014c487,0x485432180b818c087,0x1050071d0c84286,0x3860101a090908287,0x10121c89cc285,0x1892060e8548086,0x182e09039548086,0x829020d0c285,0x240a0f0216c8486,0x48141e1b1c8108487,0x24323b07814c486,0x12172881cc085,0x28241e150d8908487,0x4854221b0b014c487,0x64521307814c486,0x283c121b0a8908487,0x242a2e0b014c486,0x1c22090314c8086,0x200e0e1d09c8286,0x201c3a0c01cc286,0x201c390c01cc286,0x40481c1a0881cc287,0x24261907094c486,0x101418890c285,0x24223d08018c086,0x12112b818c085,0x24223308018c086,0x8021c4c284,0x1a090d914c485,0x481016160d8908487,0x64521b05814c486,0x324905814c485,0x282c12150d8908487,0x4854321b05014c487,0x24261915014c486,0x242a3b05014c486,0x24320a09894c486,0x280809029548486,0x2024160f0d8908487,0x48641c1b05814c487,0x24322e05814c486,0x4854221b05014c487,0x484c1e1705010c487,0x34120e09894c486,0x6824221b07814c487,0x24320b07094c486,0x242a0b07094c486,0x4834220e07814c487,0x60200e1a150108287,0x5020321a0601cc287,0x100a1c89cc285,0x5020241a0601cc287,0x4854320c05818c087,0x28100d0a09cc286,0x50201c1a0601cc287,0x4844320c05818c087,0x4854220c05818c087,0x201c2d0601cc286,0x28501a0601cc286,0x40282c0d0601cc287,0x5020240d0601cc287,0x40281c0d0601cc287,0x58241a0a05810c487]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x4 : check [5,4,1] tails w5x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x5 : List ℕ := [0x226cc483,0x64b0708684,0xc3c1b09c8685,0xa3c0215c8685,0x2a64c483,0xc34029708685,0x18681c1b0148686,0x18681c0b0948686,0x305030170b014c687,0xc341e0948685,0x18283c0b014c686,0xa161a098c685,0x54e0508684,0x182e1409094c686,0x2a54c483,0x6478708684,0x18601c1b0148686,0x3040301c0b014c687,0x2c4608018c685,0x1860120e0948686,0x3860281a07010c287,0x142c3408018c686,0x18283c07814c686,0x142c0f0a098c686,0x18201409094c686,0xa3c1789c8685,0x28581c1c08018c687,0xa36180988685,0x500c3c078948686,0x28581e1408018c687,0x242607898c685,0xa3c021408685,0x20450b014c685,0x40640507814c686,0x223cc483,0x18060e114c685,0x14160e0990685,0x3030301c0b014c687,0x601830170b014c687,0x18140e0950685,0x3860281a05010c287,0x142c3206018c686,0x3050241c05814c687,0x302817090150686,0x18280b09094c686,0x18100e0950685,0x3860221a05010c287,0x142c2e06018c686,0x3850221a05010c287,0x303012088110286,0x282414078190686,0x18203c05014c686,0x28581c0f06018c687,0x14240c07898c686,0x204505014c685,0xc1e0950684,0x30302e1c05014c687,0x58480c05818c686,0x3030281c05014c687,0x1837090150685,0xa0a1a098c685,0x3030201c05014c687,0x3040300b05014c687,0x1434078190685,0xc0a17898c685,0x284a1c05818c686,0x3030300b05014c687,0x3030280b05014c687,0x6018200b05014c687,0x6018160a06014c687]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x5 : check [5,5,0] tails w5x5=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([5,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
  · exact check_sound _ _ _ k5x3
  · exact check_sound _ _ _ k5x4
  · exact check_sound _ _ _ k5x5
private def w6x0 : List ℕ := [0x41f0c6a3,0x1236048ec84a5,0x12161d8a484a5,0x2c3b0c824c4a5,0x41d8c6a3,0x93986c84a4,0x5836280a82484a6,0x2c3b09824c4a5,0x1629824c4a4,0x125b1404c44a5,0x485836120982484a7,0x58321209824c4a6,0x127b0904c44a5,0x16049cc84a4,0x13041c886a4,0x122e048ec84a5,0x246c0e048ec44a6,0x485836190702484a7,0x2c0f0c8a4c4a5,0x3836280982484a6,0x382c1b09824c4a6,0x581c1909824c4a6,0x483836120982484a7,0x581c09098a484a6,0xe049cc84a4,0x120e1d8a484a5,0x4838360f0b02484a7,0x3216078a4c4a5,0x1c3b09824c4a5,0x1c3609824c4a5,0x1c3209824c4a5,0x1c3b07824c4a5,0x1c19078a4c4a5,0xe29824c4a4,0x41bcc6a3,0xa0d924c4a4,0x14160d8a4c4a5,0x58321b05824c4a6,0xd0b124c4a4,0x141b19024c4a5,0x282c1b09824c4a6,0x642c1205824c4a6,0x482836120982484a7,0x282c1209824c4a6,0xa049cc84a4,0x140e0d8a4c4a5,0x382c1b05824c4a6,0x1c0b0c8a4c4a5,0x281c1b09824c4a6,0x38321205824c4a6,0x281c1209824c4a6,0x1c3b05824c4a5,0x2c0d078a4c4a5,0x1c3205824c4a5,0xb07124c4a4,0xa1d8a4c4a4,0x282c1b05824c4a6,0x1a0a0b0a4c4a5,0x143b09824c4a5,0x58240d05824c4a6,0x143209824c4a5,0x281c1b05824c4a6,0x581c0d05824c4a6,0x38240d05824c4a6,0x160a070a4c4a5,0x143b05824c4a5,0x28320b05024c4a6,0x28240d05824c4a6,0x281e0d05024c4a6,0x1a0b050a4c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,4] tails w6x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x1 : List ℕ := [0x404168c2a4,0xc180497480a5,0xa171e0a086a5,0xe092e85c80a5,0x404160c2a4,0xe092987480a5,0x142e1c1902086a6,0x285c38120b82086a7,0x8082906082a5,0xc082e0c846a5,0x182e1c090a086a6,0xe19190a082a5,0x1c123d0404c80a6,0xe190414882a5,0xe150414882a5,0xe100497480a5,0x28202e0f040f046a7,0x18201c0b0a086a6,0x80e0416082a5,0x181e1c1902086a6,0x30603a150802480a7,0x142e340782086a6,0x181e1c090a086a6,0x181e17090a086a6,0xe110414882a5,0xc0f1e0a086a5,0x142c1c080a086a6,0x818170a082a5,0x303c38140782086a7,0x305c1e120782086a7,0x811190a082a5,0xe092e84080a5,0xe180413882a5,0xe082a03882a5,0x704138c2a4,0xc0c0497480a5,0x1416170e0a086a6,0x18141c0b8a086a6,0xe0c0495c80a5,0x18161c1902086a6,0x38603a150582480a7,0x1c280d0c8a082a6,0x18161c090a086a6,0x1c1a19090a082a6,0xe0c0494c80a5,0x18160f0e0a086a6,0x38603a100582480a7,0x1018110c8a082a6,0x38403a150582480a7,0x303c2e140502086a7,0x1c220d090a082a6,0x14181c078a086a6,0x1c1419088a082a6,0x10240d088a082a6,0xc0d0494080a5,0x18161c1502086a6,0x305c380a0582086a7,0x18160a0b8a086a6,0x18241c058a086a6,0x102418068a082a6,0xc12158a086a5,0x3040380a0582086a7,0x2064220c0502082a7,0x1c280e068a082a6,0x14160c078a086a6,0x1c161d060a480a6,0x182e0d060a480a6,0x1c2a0b060a480a6,0x1c220b060a480a6,0x101a0b050a484a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,3] tails w6x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x2 : List ℕ := [0x9130f4c0a4,0x1239028ec84a5,0x10261e0d846a5,0x8291d85884a5,0x9138dcc0a4,0x1233020ec84a5,0x247015030f440a6,0x246a1d038dc40a6,0x2a05148d884a5,0xc281e0c846a5,0x24701d038cc40a6,0x10251b8c846a5,0x8291d84c84a5,0x2c09120cc84a5,0xe280484cc0a5,0x122f020ec84a5,0x246218030f440a6,0x24621d038dc40a6,0x1231028d884a5,0x246611030f440a6,0x48e03a130881840a7,0x246611038dc40a6,0x24601d038cc40a6,0x247010038cc40a6,0x1c09120cc84a5,0xc281e0bc46a5,0x247a19030c040a6,0x10261b0bc46a5,0x1c6a1d048c040a6,0x187015048c040a6,0x10251a0bc46a5,0xa291d83884a5,0x1237020b884a5,0x2604148b884a5,0x7148c0c0a4,0x122b020ec84a5,0x246e0d030f440a6,0x245a1d038dc40a6,0x1a04148d884a5,0x246a0c030f440a6,0x48e03a130681840a7,0x246a0c038dc40a6,0x30123d038cc40a6,0x303009138cc40a6,0x1409120cc84a5,0x24600d030f440a6,0x48c43a170681840a7,0x24600d038dc40a6,0x60443a130489840a7,0xc054200b0489840a7,0x302009138cc40a6,0x340c3d048c040a6,0x1c6e0d048c040a6,0x342a06148c040a6,0x1605148b884a5,0xc281e0a846a5,0x60123d038ac40a6,0x10261b8a846a5,0x1c7a14048ac40a6,0x601235038ac40a6,0x1852080a0a846a6,0x44123d030ac40a6,0x602209138ac40a6,0x441235030ac40a6,0xc28180a846a5,0x30123d038ac40a6,0x601a09138ac40a6,0x246a0c038ac40a6,0x401a09138ac40a6,0x105208060a842a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x2 : check [6,2,2] tails w6x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x3 : List ℕ := [0x903174c0a4,0x10180216882a5,0x10161e09886a5,0x10042d06082a5,0x90395cc0a4,0x10140216882a5,0x2028170e09486a6,0x20281c0b89486a6,0x10120216082a5,0x1410061e0c846a6,0x202e1c0909486a6,0x10171909486a5,0x1c50070d04882a6,0x30080214882a5,0x72484cc0a4,0x100e0396882a5,0x20201c1b01486a6,0x20201c0b09486a6,0x100e0216082a5,0x2020120e09486a6,0x405038160801486a7,0x2024100b89486a6,0x40101c0909486a6,0x202e100909486a6,0x22080214882a5,0x10101e09486a5,0x404038160801486a7,0x10101b09486a5,0x20281c0789486a6,0x2028180789486a6,0x20280909486a5,0x10072d03882a5,0x10180393882a5,0x10140393882a5,0x903940c0a4,0x100c0216882a5,0x2018170e09486a6,0x20181c0b89486a6,0x100a0216082a5,0x3010120e09486a6,0x405c38140501486a7,0x20240c0b89486a6,0x20161c0a09486a6,0x5c100c0909486a6,0x100d0394882a5,0x2018100e09486a6,0x404038170501486a7,0x20200a0b89486a6,0x802038140501486a7,0x405c28100501486a7,0x3c100c0a09486a6,0x20141c0809486a6,0x202c0c0809486a6,0x20280c0789486a6,0x100c0393882a5,0x30101c1501486a6,0x405c380a0601486a7,0x202c170609486a6,0x4048380b0601486a7,0xb820280a0601486a7,0x20180b0a09486a6,0x201e1c0609486a6,0x40402e0b0501486a7,0x3c10120609486a6,0x100f1609486a5,0x20161c0609486a6,0x202c0b0609486a6,0x20240b0609486a6,0x4040160a0601486a7,0x24180b0689880a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x3 : check [6,3,1] tails w6x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x4 : List ℕ := [0x29f0c6a3,0x8190296c84a5,0xa191d89484a5,0x323b0b014c4a5,0x31d8c6a3,0xa130216c84a5,0x1426160d89084a6,0x323b09814c4a5,0x4c2c170c810c4a6,0xa131d89084a5,0x263b0b010c4a5,0x131b090c4a4,0x43d84c84a4,0x2c130a890c4a5,0x31c8c6a3,0xa0f0216c84a5,0x141e1b1c81084a6,0x323b07814c4a5,0x1927814c4a4,0x141e150d89084a6,0x3c261b0c810c4a6,0x260f0b090c4a5,0x263b07010c4a5,0x1e160a890c4a5,0x1e130a890c4a5,0x80f1d89084a5,0x1e3b0c810c4a5,0x1e360c810c4a5,0x1e3b0a810c4a5,0x4c1e1607010c4a6,0xf1a890c4a4,0x1e3b07010c4a5,0xf2c810c4a4,0xf2a810c4a4,0x31bcc6a3,0xb0d910c4a4,0x161b1b810c4a5,0x323b05814c4a5,0x2c2c170c810c4a6,0x16130d890c4a5,0x4c2c1b06810c4a6,0x260d0b090c4a5,0x263b05010c4a5,0x16160a890c4a5,0xa09910c4a4,0x160f0d890c4a5,0x3c2c1b06810c4a6,0x1e0d0b090c4a5,0x4c1e1b05010c4a6,0x4c1e1705010c4a6,0x1e0a0a890c4a5,0x1e3b06810c4a5,0x1e3606810c4a5,0x260f15010c4a5,0xd07910c4a4,0xb1d890c4a4,0x2c2c1b06810c4a6,0xb1b090c4a4,0x2c261b05010c4a6,0x4c2e0d05010c4a6,0x160a09890c4a5,0x2c1e1b05010c4a6,0x3c2e0d05010c4a6,0x4c1e0d05010c4a6,0x1a0b07890c4a5,0x183a05010c2a5,0x30300d05010c2a6,0x30240d06010c2a6,0x30220a06010c2a6,0x1a0a05890c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x4 : check [6,4,0] tails w6x4=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([6,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
  · exact check_sound _ _ _ k6x2
  · exact check_sound _ _ _ k6x3
  · exact check_sound _ _ _ k6x4
private def w7x0 : List ℕ := [0x304168c2a4,0x160496c84a5,0x171e0a086a5,0x125b0185884a5,0x4160c2a4,0x92986c84a5,0x2c1b1982484a6,0x85c38120b82086a7,0x4092a85c80a5,0x2082e0c846a5,0x42e1c090a086a6,0x217190a086a5,0x2476000404c84a6,0x4180494c80a5,0x6150414882a5,0xe0496c84a5,0x48042c0e048ec44a7,0x4201c0b0a086a6,0x4110495c80a5,0x1c1b1982484a6,0x10603a150802480a7,0x2e340782086a6,0x41e1c090a086a6,0x41e17090a086a6,0x4100494c80a5,0x40f1e0a086a5,0x42c1c080a086a6,0x216180a086a5,0x83c38140782086a7,0x105c1e120782086a7,0x20f190a086a5,0x125b0083884a5,0x6092b84080a5,0x6150494080a5,0x204138c2a4,0xa0496c84a5,0xc14160d8a484a6,0x4141c0b8a086a6,0xd0495884a5,0x141b1982484a6,0x85c38140502086a7,0xc2a0a0b0a484a6,0x4161c090a086a6,0x1416098a484a6,0xa0494c84a5,0x4140e0d8a484a6,0x85c380f0502086a7,0x41a0e0b0a484a6,0x83c38140502086a7,0x83c2e140502086a7,0x1c0a098a484a6,0x4181c078a086a6,0xc1616070a484a6,0x4260a070a484a6,0xb0493884a5,0xb1e0a086a5,0x105c380a0582086a7,0x8160a0b8a086a6,0x8241c058a086a6,0xc2a17060a480a6,0x412158a086a5,0x840380a0582086a7,0x1060200d0582480a7,0x42611060a480a6,0x160c078a086a6,0xc161b050a484a6,0xc320b050a484a6,0xc2a0b050a484a6,0x41e0d050a484a6,0x180a068a082a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,3] tails w7x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x1 : List ℕ := [0x803040e8c2a5,0x100016048ec84a6,0x1000081d0e042a6,0x10103a0006082a6,0x800040e0c2a5,0x1000091986c84a6,0x28042e12040f046a7,0x302078010a05846a7,0x180214040d886a6,0x1c06081d0c842a6,0x305c3801040c846a7,0x1402081b8c846a6,0x1c103a0184882a6,0x180217040c886a6,0x1c120204048c2a6,0x14000e048ec84a6,0x30002e0f040f046a7,0x30403801040d846a7,0x180210040d886a6,0x30041e12040f046a7,0x70906806190882042a8,0x3004280f040d846a7,0x303c3802040c846a7,0x30041e17040c846a7,0x18020f040c886a6,0x1c04081d0b842a6,0x302078020b03c46a7,0x1804081b0bc46a6,0x30503801040bc46a7,0x30002e14040bc46a7,0x1402081a0bc46a6,0x1c103a0103882a6,0x1804081b03c86a6,0x140414040bc86a6,0xe02040b8c2a5,0x10020a048ec84a6,0x30042e0a040f046a7,0x30303801040d846a7,0x10020d048d884a6,0x3004240b040f046a7,0x70c06800120682042a8,0x3008280b040d846a7,0x302c3801040c846a7,0x30042e0b040c846a7,0x10000a048cc84a6,0x3004200a040f046a7,0x70c068000e0682042a8,0x2808200b040d846a7,0x70886800120682042a8,0x70105c22130602440a8,0x2804200b040c846a7,0x30303800040bc46a7,0x30042c0c040bc46a7,0x3004280a040bc46a7,0x10020b048b884a6,0x1c06081d0a842a6,0x305c3801040a846a7,0x1c06081c0a842a6,0x30043813040a846a7,0x30042e14040a846a7,0x382404080a0a842a7,0x30403801040a846a7,0x30042017040a846a7,0x30042014040a846a7,0x1c0408188a842a6,0x38303403040a842a7,0x3808300d040a842a7,0x380c280d040a842a7,0x3808220d040a842a7,0x100609158a844a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x1 : check [7,1,2] tails w7x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x2 : List ℕ := [0x1002020e8c2a5,0x240219028ec84a6,0x2004061e0d846a6,0x20083a0006082a6,0x1000020e0c2a5,0x240013020ec84a6,0x48043015030f440a7,0x40503801030d846a7,0x240415038dc80a6,0x2002061e0c846a6,0xb8203800030c846a7,0x2004051b8c846a6,0x38200e1a0184882a7,0x240418038cc80a6,0xe2801848c2a5,0x24020f020ec84a6,0x48042218030f440a7,0x40403800030d846a7,0x240611038dc80a6,0x48082611030f440a7,0x90c07402130881840a8,0x48082611038dc40a7,0x78203802030c846a7,0x48043010038cc40a7,0x240410038cc80a6,0x2000061e0bc46a6,0x40083818028bc46a7,0x2004061b0bc46a6,0x40503800030bc46a7,0x480c2e15038c040a7,0x2004051a0bc46a6,0x200e3a0103882a6,0x240619030c080a6,0x240215038c080a6,0x1002038b8c2a5,0x24000b020ec84a6,0x48082e0d030f440a7,0x60203800030d846a7,0x24020d020d884a6,0x48082a0b030f440a7,0x180487402130681840a8,0x48082a0b038dc40a7,0x402c3800030c846a7,0x4808300b038cc40a7,0x24000a020cc84a6,0x4804200d030f440a7,0x9010443a170681840a8,0x4804200d038dc40a7,0x90987404100681840a8,0x90086026100681840a8,0x4808200b038cc40a7,0x40303800030bc46a7,0x48042e0d038c040a7,0x480c2a0b038c040a7,0x24060b028b884a6,0x2002061e0a846a6,0x40583801028b046a7,0x2004061b8a846a6,0x50401438010903046a8,0x48082a18038ac40a7,0x1850010a0a846a6,0x78203800028b046a7,0x48083011038ac40a7,0x48082a10038ac40a7,0x200206180a846a6,0x40343402038a842a7,0x400c320c038a842a7,0x400c280d038a842a7,0x400c220c038a842a7,0x240604158a844a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x2 : check [7,2,1] tails w7x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w7x3 : List ℕ := [0x10216cc4a4,0x6190296c84a5,0x181d09082a5,0x85b0185884a5,0x302158c4a4,0x2130216c84a5,0x828170e09486a6,0x8281a0c89082a6,0x6130215884a5,0x6141d09082a5,0x8301a0909082a6,0x6181909082a5,0x85b0004c84a5,0x160214c84a5,0x214cc4a4,0x20f0216c84a5,0x8201c1b01486a6,0x1060340e0c01082a7,0x6110295884a5,0x820120e09486a6,0x105038160801486a7,0x24100b89486a6,0x8221a0909082a6,0x82e100909486a6,0xe0214c84a5,0x40e1d09c82a5,0x8301a0709082a6,0x4181709082a5,0x281a0889082a6,0x828180789486a6,0x141889082a5,0xa5b0083884a5,0x2170213884a5,0x6130293884a5,0x102938c4a4,0xb0216c84a5,0x18170e09486a6,0x8141a0c09082a6,0x60b0215884a5,0x418140e09486a6,0x105c38140501486a7,0x240c0b89486a6,0x81a1a0a09082a6,0x42e0c0909486a6,0xa0214c84a5,0x18100e09486a6,0x104038170501486a7,0x8200a0b89486a6,0x84038140501486a7,0x105022180501082a7,0x41e0c0a09486a6,0x181a0889082a6,0x2c0c0809486a6,0x414140809486a6,0x60b0293884a5,0xc1d09082a5,0x321a0609082a6,0x191609082a5,0x1048340d0601082a7,0xc32120609082a6,0x180d0a09082a6,0xc1c1a0609082a6,0x1060220d0501082a7,0x1844280a0601082a7,0x60e1609082a5,0x4141c0609486a6,0x42e0a0609486a6,0x240b0609486a6,0x41e0a0609486a6,0x160a0609486a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x3 : check [7,3,0] tails w7x3=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([7,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
  · exact check_sound _ _ _ k7x1
  · exact check_sound _ _ _ k7x2
  · exact check_sound _ _ _ k7x3
private def w8x0 : List ℕ := [0x9100ecc4a4,0x2c09118ec84a5,0x103c108d846a5,0xc123b0185884a6,0x9118d8c4a4,0x1233000ec84a5,0x641032010e842a6,0x20641a018e042a6,0x1233018d884a5,0x103c108c846a5,0x20701a018c842a6,0x10211b8c846a5,0x123b0004c84a6,0x1239000cc84a5,0x10031484cc4a5,0x1c09108ec84a5,0x443008100e842a6,0x20621a000e042a6,0x122f018d884a5,0x441034000e842a6,0xb83c38140408046a7,0x441032000e042a6,0x88203409010c842a7,0x207011018c842a6,0x122e000cc84a5,0x103c110bc46a5,0x20721a010b842a6,0x10221b0bc46a5,0x20681a018b842a6,0x641032010b842a6,0x10211a0bc46a5,0x4123b0083884a6,0x1239008b884a5,0x1235008b884a5,0x9108b8c4a4,0x122b000ec84a5,0x641808100e842a6,0x34103a000e042a6,0x122b018d884a5,0x20680d000e842a6,0x585c38140408046a7,0x20640d000e042a6,0x20581a018c842a6,0x20720c018c842a6,0x1409100cc84a5,0x441808100e842a6,0xb83c380c0408046a7,0x342208100e042a6,0x583c38140408046a7,0x583c28170408046a7,0x205c0c018c842a6,0x34103a010b842a6,0x343208110b842a6,0x20640d010b842a6,0x122d008b884a5,0x103c108a846a5,0xc8203409010a842a7,0x10211b8a846a5,0x20681a018a842a6,0x642a08110a842a6,0x2404280a0a846a6,0x88203409010a842a7,0x642208110a842a6,0x442a08110a842a6,0x1021180a846a5,0x34123b008a844a6,0x343209108a844a6,0x342a09108a844a6,0x245c0b008a844a6,0x1223160ac40a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x0 : check [8,0,2] tails w8x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x1 : List ℕ := [0xe09008f4c0a5,0x1c1018000e882a6,0x18121d118dc40a6,0x3824061d0185c80a7,0xe09018dcc0a5,0x1c1012018e882a6,0x38242a18008f440a7,0x481c2a1d008e040a7,0x101213018d884a6,0x240e1d110cc40a6,0x2020301a018c842a7,0x1810001b8c846a6,0x481c041d0104c80a7,0x240819000cc84a6,0xe09010ccc0a5,0x200e11000e882a6,0x481c3011008f440a7,0x3024221d008e040a7,0x10120f018d884a6,0x38242a10008f440a7,0x6048603a150880440a8,0x38242013018dc40a7,0x3840121d008d440a7,0x30242218010cc40a7,0x24080e000cc84a6,0x240c1d118c040a6,0x401c321a010b842a7,0x200c021b0bc46a6,0x3820281a018b842a7,0x481c2e13018c040a7,0x1810001a0bc46a6,0x3024061d0184080a7,0x141219008b884a6,0x101215008b884a6,0x1206018c0c0a5,0x200e0d000e882a6,0x3824300c008f440a7,0x48181a1d008e040a7,0x20080d000e082a6,0x481c2a0c008f440a7,0x60c0243a130580c40a8,0x481c260c018dc40a7,0x481c161d010d440a7,0x481c2e0d010cc40a7,0x10100c018c882a6,0x481c220c008f440a7,0x9030603a100580c40a8,0x3824200b018dc40a7,0x7080243a130580c40a8,0x60486026100580c40a8,0x3024200d010cc40a7,0x3024181d008c440a7,0x3024300b018c040a7,0x3024260c018c040a7,0x200e0d010b882a6,0x240e1d110ac40a6,0x3864101a010a842a7,0x1812031c0ac40a6,0x38203415010a842a7,0x40182e14008a846a7,0x1c12021a8ac40a6,0x3844101a010a842a7,0x30202e10008a846a7,0x40182810008a846a7,0x240e02188ac40a6,0x20241a1b008a844a7,0x2824320d008a844a7,0x20242a0d008a844a7,0x20241c0b008a844a7,0x101003160a842a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x1 : check [8,1,1] tails w8x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w8x2 : List ℕ := [0x7108f4c0a4,0x3205108ec84a5,0xa3c110d846a5,0x4083b0185884a6,0x7118dcc0a4,0x2604100ec84a5,0x602a06108f440a6,0x1c6a1d008e040a6,0x2604118d884a5,0xc3c108c846a5,0x18701d018cc40a6,0xc201b8c846a5,0x83b0004c84a6,0x3205100cc84a5,0x7110ccc0a4,0x82e008ec84a5,0x443006108f440a6,0x18621d008e040a6,0x82f018d884a5,0x442a06108f440a6,0xa8603a100308440a7,0x1c6013018dc40a6,0x1c601d008d440a6,0x186218010cc40a6,0x82e000cc84a5,0xa3c110bc46a5,0x18701d008c440a6,0xc221b0bc46a5,0x4c0c3d010c440a6,0x1c6e13018c040a6,0xc201a0bc46a5,0xc0a3b0083884a6,0xa39008b884a5,0x2a05108b884a5,0x7108c0c0a4,0x1604100ec84a5,0x343006108f440a6,0x340c3d008e040a6,0x1a05118d884a5,0x541806108f440a6,0x68543a180308440a7,0x1c660c018dc40a6,0x2c0e3d010d440a6,0x1c6e0d010cc40a6,0x1a05100cc84a5,0x441806108f440a6,0x68603a110308440a7,0x440c2b018dc40a6,0x60443a130388440a7,0xc054200b0388440a7,0x342206110cc40a6,0x18581d008c440a6,0x2c2e07118c040a6,0x2c2607118c040a6,0x1604108b884a5,0xc3c108a846a5,0x1c7a19010ac40a6,0xa221b8a846a5,0x1c6a1d010ac40a6,0x543006110ac40a6,0xc211a0a846a5,0x1c621d010ac40a6,0x443006110ac40a6,0x542206110ac40a6,0xc21180a846a5,0x340e3a010a842a6,0x343207110a842a6,0x106a0c010a842a6,0x342207110a842a6,0x823158a844a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x2 : check [8,2,0] tails w8x2=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row8 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([8,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k8x0
  · exact check_sound _ _ _ k8x1
  · exact check_sound _ _ _ k8x2
private def w9x0 : List ℕ := [0x801968c2a4,0x2e080017086a5,0x24321b1b80084a6,0x20023c0105886a6,0x801960c2a4,0x10120097086a5,0x2426190d88084a6,0x24261b0c88084a6,0x10140095886a5,0x12131d88084a5,0x484c36190980084a7,0x12131c88084a5,0x20023c0084886a6,0x2e090114886a5,0x801948c2a4,0x20080017086a5,0x4864360f0e80084a7,0x241e1b0c88084a6,0x10100095886a5,0x242a0f0d88084a6,0xb02436130700c84a7,0x241e130c88084a6,0x4854360f0980084a7,0x48541e190980084a7,0x10100094886a5,0x241e1b1880084a6,0x24321b0788084a6,0x12191788084a5,0x242a1b0788084a6,0x2432150788084a6,0x12151788084a5,0x20043c0103c86a6,0x10160113c86a5,0x10120113c86a5,0x801938c2a4,0x100b0017086a5,0x24320b0d88084a6,0x24161b0c88084a6,0x100b0115886a5,0x242a0b0d88084a6,0x485836130500c84a7,0x24260b0c88084a6,0x241a1b0988084a6,0x24320b0988084a6,0x100c0094886a5,0x241e0d0d88084a6,0x483c36160500c84a7,0x241e0d0c88084a6,0x782436130500c84a7,0x4864260e0580084a7,0x241e0d0a88084a6,0x241a1b0788084a6,0x24320b0788084a6,0x242a0d0788084a6,0x100a0113c86a5,0x120b1d88084a5,0x24321b0508484a6,0x12191588084a5,0x242a1b0508484a6,0x2432150588084a6,0x12151588084a5,0x4838360d0500484a7,0x24320e0588084a6,0x242a0e0588084a6,0x120f1688084a5,0x20181a0688082a6,0x3432080608082a6,0x201a150608082a6,0x3422080608082a6,0x120d1608480a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x0 : check [9,0,1] tails w9x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w9x1 : List ℕ := [0x40096cc4a4,0x8190096c84a5,0xc171e08086a5,0x10023b0086484a6,0x501958c4a4,0x26040016c84a5,0x1032120d08882a6,0x206434120c80882a7,0xa130195884a5,0x18281c1980086a6,0x10321a0908882a6,0xc171a08086a5,0x14003b0005484a6,0x8190014c84a5,0x40014cc4a4,0x80e0096c84a5,0x10320e0d08882a6,0x101c1a0c88882a6,0xa0f0195884a5,0x101c120d08882a6,0x305c38140800086a7,0x1c28110c88082a6,0x101c1a0908882a6,0x1c30110a08082a6,0xa0e0194c84a5,0xc101e08086a5,0x10321a0708882a6,0xa171808086a5,0x10241a0888882a6,0x1c30140888082a6,0xc141788086a5,0x10023b0083884a6,0x8190093884a5,0x8150093884a5,0x400938c4a4,0x80b0016c84a5,0x10320a0d08882a6,0x10141a0c88882a6,0x80b0195884a5,0x10240d0d08882a6,0x285c38120500886a7,0x1c280d0c88082a6,0x101a1a0908882a6,0x1c300d0a08082a6,0x80d0014c84a5,0x101c0a0d08882a6,0x283c38160500886a7,0x10220c0c08082a6,0x283c38120500886a7,0x304028160500486a7,0x101c0d0908882a6,0x101a1a0708882a6,0x1c300d0888082a6,0x10240d0888882a6,0x80d0093884a5,0xc0a1e08486a5,0x1c321a0508882a6,0xa161608486a5,0x10241a0688882a6,0x1c32150608082a6,0xc141508486a5,0x10221a0508882a6,0x1032110608082a6,0x1022150508882a6,0xc101508486a5,0x101a1b0588084a6,0x10320d0588084a6,0x102a0d0588084a6,0x101a0e0588084a6,0xc0d1608480a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x1 : check [9,1,0] tails w9x1=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row9 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([9,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k9x0
  · exact check_sound _ _ _ k9x1
private def w10x0 : List ℕ := [0x10016cc4a4,0x190d904c4a4,0x191d884c4a4,0x323b0c804c4a5,0x19d8c4a3,0x130d900c4a4,0x2a1b1b800c4a5,0x323b0a804c4a5,0x26170c880c4a5,0x131d880c4a4,0x642a1b09004c4a6,0x131c880c4a4,0x2a3b09800c4a5,0x261909880c4a5,0x1ccc4a3,0xe0d904c4a4,0x320e0d884c4a5,0x323b07004c4a5,0x322f0b800c4a5,0x261b18800c4a5,0x4c321b07800c4a6,0x1e150c880c4a5,0x2a3b07800c4a5,0x54320f09800c4a6,0x260f0a880c4a5,0xe1d884c4a4,0x3c2c1b0780cc4a6,0x1917084c4a4,0x3c261b0700cc4a6,0x321307880c4a5,0x1517880c4a4,0x1c3b07004c4a5,0x1e3908800c4a5,0x2a1107880c4a5,0x9b8c4a3,0xb0d900c4a4,0x1a1b1b800c4a5,0x64161b0b800c4a6,0x2e0d0c880c4a5,0x2a0b0d880c4a5,0x54321b05800c4a6,0x260b0c880c4a5,0x2a3b05800c4a5,0x320b09880c4a5,0xd09900c4a4,0x161b18800c4a5,0x64161b07800c4a6,0x1e0d0c880c4a5,0x4c1e1b06800c4a6,0x4c321105800c4a6,0x1e0d0a880c4a5,0x3c1a1b08800c4a6,0x320b07880c4a5,0x2a0d07880c4a5,0x220b07880c4a5,0xb1d880c4a4,0x58161b0500cc4a6,0x1915880c4a4,0x4c141b0500cc4a6,0x26160508cc4a5,0x1515880c4a4,0x3c161b0500cc4a6,0x1e160508cc4a5,0x260f0508cc4a5,0xf16880c4a4,0x1a3d06004c0a5,0x1a1806084c0a5,0x1a1506084c0a5,0x220d06084c0a5,0xd16080c2a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x0 : check [10,0,0] tails w10x0=true := by
  apply assemble _ _ _ 24 3 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row10 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([10,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k10x0
theorem coverage : Coverage 10 4 := by
  intro a ha
  interval_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
end ToroidalSide52Packing.Fast.P10T4

namespace ToroidalSide52Packing.Fast.P7T5
private def tails := parts 5 5
private def w0x0 : List ℕ := [0x25b882,0x12370d8e85085,0x485c3a1b0c86810a7,0x10180d0d852a5,0x12190d85c90a5,0x90c8dc90a4,0x90986cd0a4,0x12150b86c90a5,0x24180e0d812c5,0x28180d05852c5,0x120c0d852c4,0x90e892c3,0x141b06852c4,0x141d05852c4,0x19098dc50c4,0x996c50c3,0x2a3b0b84c10c5,0xa95c50c3,0x91e812c3,0x142b04812c4,0x100919824e465,0x122f0e8e85085,0x242e1b1886810a6,0x12110d8dc50a5,0x12110d85c90a5,0x12190705c90a5,0x12130886c90a5,0x26170886c50c5,0x2a110d85c50c5,0x24180805852c5,0x121806852c4,0x2a3b0b83c10c5,0x28100905852c5,0x283c0704812c5,0x142b03812c4,0x142704812c4,0x483c361d0886810a7,0x12190e8bc50a5,0x242e3b0883810a6,0x9088dc90a4,0x24100d0b812c5,0x28180e03852c5,0x120c0b852c4,0x141e03852c4,0x28180903852c5,0xa93c50c3,0x10100e0b852a5,0x10180e03892a5,0x80c0b892a4,0x2a110e83c50c5,0x26110c83c50c5,0x11098bc50c4,0x12110e83c90a5,0x12110c03c90a5,0x12080b852c4,0x9088bc90a4,0x90586cd0a4,0x12170686c90a5,0x300a0e0d812c5,0x18180d05852c5,0xa0c0d852c4,0x140506892c4,0x2a0b0b86c50c5,0x1a150d85c50c5,0x30140505852c5,0xc090e852c4,0x2c2a1d0c84c10c6,0xc0a0d852c4,0x142d02812c4,0x14141c04812c5,0x6048d2c3,0x12110586c90a5,0x2e0d0886c50c5,0x1a110d85c50c5,0x30100505852c5,0x260d0886c50c5,0x34321d0784c10c6,0x2a110585c50c5,0x2c2a1b0884c10c6,0x3426170884c10c6,0x14141804812c5,0x200a0d0b812c5,0x1a190e83c50c5,0xa0c0b852c4,0x1a150e83c50c5,0x2a190583c50c5,0xc0a0b852c4,0x18100e03852c5,0x20180503852c5,0x28100503852c5,0xa080b852c4,0xc0506892c4,0x16060e852c4,0xc1d05852c4,0x18180505852c5,0x14050e852c4,0x30241c0c02812c6,0x181902852c4,0x18121d02812c5,0x18180504852c5,0xa12852c3,0x10050e852c4,0x30301c0503812c6,0x18100505852c5,0x30241a0802812c6,0x2828180802812c6,0x18100504852c5,0xc1e03852c4,0x18180503852c5,0x101902852c4,0x18100503852c5,0xc050e852c4,0x28181c0c02812c6,0xc0c0a852c4,0x30280a0d02812c6,0x18180a02852c5,0xc0a0a852c4,0x28181a0802812c6,0x18180802852c5,0x18100a02852c5,0xc080a852c4,0x140c1d02812c5,0xc1c02852c4,0xc1a02852c4,0xc1802852c4,0x30140d0492c5066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,7] tails w0x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x1 : List ℕ := [0x20217a83,0x240c170d8e85086,0x48182e1d0c86c5087,0xc180d0d852a5,0x8190d85c90a5,0x40c8dc90a4,0x70986cd0a4,0xc140b06892a5,0xc140d0d852a5,0xe140d05892a5,0x8190a85c90a5,0x6090e892a4,0x1c2a130b86c50a6,0xe141d05852a5,0x40a8dc90a4,0x60916852a4,0x1c283c0b04812a6,0x40a95c50a4,0x7099ec10a4,0x50a9dc10a4,0xc0819020ea65,0x24080f0e8e85086,0x240819078749086,0xe100d0d852a5,0xe100d05892a5,0x8190705c90a5,0xa120806892a5,0x384c3a1b0c83c10a7,0x1c281a0805852a6,0x8150705c90a5,0x1424140806852a6,0x18283a0b03812a6,0x811098dc50a5,0x18283a0704812a6,0x102a131b83c10a6,0x60a9bc10a4,0x4818221d0786c5087,0xe190e8bc50a5,0x3060340e0b03c12a7,0x4088dc90a4,0x8150e8bc50a5,0x1c2a1d0c83c50a6,0xe130c8bc50a5,0xc141e03852a5,0xe19098bc50a5,0x70a93c50a4,0xe100e0b852a5,0xc180e03892a5,0x70c8bc90a4,0xc140e03892a5,0xe190983c90a5,0x70a8bc90a4,0xe110e83c90a5,0x8110c03c90a5,0xe150883c90a5,0x7088bc90a4,0x70586cd0a4,0xa160606892a5,0x18060d0d852a5,0xe0c0d05892a5,0x8190685c90a5,0xc140506892a5,0x182e150686c50a6,0x300e140d05852a6,0x8150685c90a5,0xa0c090e852a5,0x18283a0b02812a6,0xa0d0a8dc50a5,0x28440e82812a5,0xe190992c10a5,0xb0a99010a4,0xc100506892a5,0x142e0d0886c50a6,0x10181a0805852a6,0x80d0705c90a5,0x1c22130586c50a6,0x3854321d0782c10a7,0x1022150585c50a6,0x18283c0702812a6,0x1c2a390782c10a6,0x8110992c10a5,0x18060e0b852a5,0x14181c0c03852a6,0xe0b0c8bc50a5,0x300c140e03852a6,0x1c32150583c50a6,0xc0d0a8bc50a5,0xc0c0e03892a5,0xe0d0c03c90a5,0xe150683c90a5,0xe110683c90a5,0xa0c0506892a5,0xe19058ec50a5,0xe191d02c50a5,0x4060d892a4,0xe15058ec50a5,0x1c2a190d02c50a6,0xe191982c50a5,0x8151d02c50a5,0x1c32150982c50a6,0x60a12852a4,0xe11058ec50a5,0x1c22190d82c50a6,0x1032110c02c50a6,0x102a110d02c50a6,0x1c2a190702c50a6,0xe151702c50a5,0x8111d02c50a5,0x1c22190702c50a6,0x1c2a110702c50a6,0x5060b892a4,0xe0d058ec50a5,0x340e190d02c50a6,0xc0d0c8ac50a5,0x3408150d02c50a6,0x342a060c82c50a6,0x101a150982c50a6,0x3408110d02c50a6,0x3432050882c50a6,0x342a050882c50a6,0xa0d088ac50a5,0x1a240d02c50a5,0xc0d1c82c50a5,0x1a240982c50a5,0xa0d1882c50a5,0x18102a068ac5066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,6] tails w0x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x2 : List ℕ := [0x30a13683,0x61d9e01084,0x386034050b0705287,0xa370e8e45085,0x32071d85c9085,0x41c8dc9084,0x71986cd084,0xa330c8749085,0xa330e8e45085,0x8350d85c9085,0x2a19028dc9085,0x6190e89284,0x1466150c8745086,0x2a3b030dc5085,0x71a0d89284,0x71996c5084,0x265b0c0105085,0x41a95c5084,0x8332d04c1085,0x133c0105084,0x10100709020e666,0x71d9c01084,0x1c721d078705086,0x8310d8dc5085,0xc2f0e8649085,0x2219028dc9085,0x835078749085,0x20642606078745087,0x185e1d0a8645086,0x2a11028dc9085,0x106a13078745086,0x4c7a19080105086,0x831098dc5085,0x26510e0105085,0x2659080105085,0x15380145084,0x20383406080705287,0xa370d8c45085,0x1c721b0c03c5086,0x7180d89284,0x8350e8bc5085,0x1c721d0983c5086,0xe330c8bc5085,0x2a3d028bc5085,0xe39098bc5085,0x61a1385284,0xc2f0d8c45085,0xa370d8449085,0x71c8bc9084,0xe350e83c9085,0x3215030bc9085,0x71a8bc9084,0x22041e83c9085,0x3211030bc9085,0x2a11030bc9085,0x7188bc9084,0xd030ecd084,0x839058749085,0x16051e8e45085,0x1a041d85c9085,0x1a19020dc9085,0xe350586c9085,0x2c2a16038f45086,0x342a1b030dc5086,0x1a15020dc9085,0x1a06198ec5085,0x1c721a0584c5086,0x16071c8cc5085,0x16152e0105085,0x340a330c04c5086,0xc0b0a9901085,0xa2f068749085,0x343205178745086,0x2c1e1d020e45086,0x1a11020dc9085,0x34260e030f45086,0x6060241a070145287,0x342215028dc5086,0x10621a0584c5086,0x2c2e15188105086,0x340c330704c5086,0x16051d8c45085,0x2c2e1b038c45086,0x1a061c8bc5085,0x342a1d028bc5086,0x343215030bc5086,0x1604188cc5085,0x1a071e83c9085,0x1a19038bc9085,0x1a15038bc9085,0x1a11038bc9085,0x1805150689285,0xe390d0ac5085,0x323a030ac5085,0x4160d89284,0x8350d0ac5085,0x642a1a030ac5086,0x3235030ac5085,0x106a1a0982c5086,0x8351c02c5085,0x61a1285284,0x8310d0ac5085,0x44321a028ac5086,0x3231030ac5085,0x442a1a028ac5086,0x106a180702c5086,0xe351702c5085,0x223a028ac5085,0x2239028ac5085,0x2235028ac5085,0x5160b89284,0x1a041d0ac5085,0x34321a028ac5086,0x1a061c8ac5085,0x342a1a028ac5086,0x342a19028ac5086,0x1a15128ac5085,0x34221a028ac5086,0x343211028ac5086,0x342a11028ac5086,0x1a05188ac5085,0x183d020a85285,0x1838020a85285,0x1834020a85285,0x1830020a85285,0x3824080b060a85267]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,5] tails w0x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x3 : List ℕ := [0x2120fa83,0x62b024f464,0x1032061b0749066,0x62e8e49064,0x62e020f264,0x1803124ec64,0x629024f464,0xa59098749065,0xa530e8e45065,0xc5c0a8649065,0xe14038a4ec65,0x7298ec9064,0x1c0a360d0d05266,0x20580e3a0b8505267,0x13139649064,0x1808330d0cc5066,0x20640c3d0904c5067,0x100c370b0549066,0x52e020ea64,0x62b020ea64,0x729824e464,0x627824f464,0x180839078749066,0xc4f0e8e45065,0xc5d078649065,0x1103124ec64,0xc510986c9065,0x3010720f098745067,0x541c1b0315c5066,0x1e13039649065,0x100c310d8cc5066,0x4c76100c0109066,0x1c0a300c8cc5066,0x18a61d070545066,0x1c0a36080549066,0x728024e464,0x141e07170749066,0x8560d0c05265,0x85a0b0c05265,0xf139649064,0x8520d0c05265,0x48321a031405266,0x2419131405265,0x30105c1b080505267,0x180839080c85266,0x18082f080549066,0x52d8c49064,0xa5b0b8449065,0x17121449064,0xa5c0a8449065,0x2e13021449065,0x151313c9064,0x52d820e264,0x1603120e264,0xa13028a0e265,0x1003924dc64,0xc02924f464,0x1a180296c9065,0x34321b1b0189066,0x18161d028e49066,0xc03924ec64,0x260c0216c9065,0x3430130d8949066,0x34261b0c0949066,0x1613039649065,0x18131d8909065,0x6854261a0b8149067,0x2c2e151c0109066,0x1816041e0549066,0x1616039549065,0xd03124e464,0x16100216c9065,0x34221d1b8149066,0x6844301b0b8149067,0x160f039649065,0x342a1d180149066,0x6060241d070149267,0x2c2a110c0949066,0x6854261d080149067,0x343213180149066,0x1610021549065,0x34221b178189066,0x68641c1d078189067,0x160f139645065,0x34261d070989066,0x2c2a19070989066,0x1615180909065,0x14161b030c49066,0x1617021449065,0x1613021449065,0xc03124dc64,0x180b0216c9065,0x282c1a160189266,0x30141c0c8989266,0xb139649064,0x28240d0e0989266,0x50643614060189267,0x28240c0c8989266,0x60503a12050109267,0x30300b090909266,0x180b021549065,0x281c0d0e0989266,0x5038321a060189267,0x281c0c0c8989266,0x50383614060189267,0x50383214060189267,0x30200b090909266,0x301c3c068189266,0x50581c0c088189267,0x38680d060189266,0xb121449064,0x1a0c1e0949265,0x58343a19050189067,0x30302d050149266,0x347413058189066,0x68642a0a058189067,0x1a0a1a0989265,0x345c1b058189066,0x6864220a058189067,0x68442a0a058189067,0x140c188949265,0x34163b060109066,0x2c6e0c068109066,0x2c660c068109066,0x2c5e0c068109066,0x180d1292c5065]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,4] tails w0x3=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x4 : List ℕ := [0x4110fa83,0x82b01cf664,0x82c8ec8c64,0x92d0d88c64,0x92d814f064,0x82b018f264,0x12081901cf665,0x2410320c86c8c66,0x2012330e0d84e66,0x20123a0a8588c66,0x10091981cec65,0x12149748c64,0x12570d8c84e65,0x4024661d090584e67,0x13141608864,0x92d8c88c64,0x12590d8488c65,0x92c8d08a64,0x92d814e864,0x101804090e665,0x101404094ea65,0x82781cf664,0x2410380706c8c66,0x2012300d8d84e66,0x44101a048d88c66,0x92801cec64,0x2410320886c8c66,0x40247012088744a67,0x587614080248e66,0x201233070608a66,0x124f0d8c84e65,0x483c2e1d040c84e67,0x40245e120a8584e67,0x104e0d0548c65,0x10500c0548a65,0x121104898e465,0x1208170ec8c65,0x2012360d0bc4e66,0x48206c1a0b83c4e67,0x2410300705c8866,0x2410320d8bc4e66,0x4474130b8208a66,0x48205e15080584e67,0x4820641a0983c4e67,0x48206c130a03c4e67,0x8280cc8864,0x82d8c48c64,0x58121b040c48c66,0x2410380b0448a66,0x24103b090448c66,0x241037090448a66,0x15141408a64,0x92d810e064,0x82c01cde64,0x12081901cde65,0x827814e264,0xb0411cf664,0x2012380506c8c66,0x18161d8a48e65,0x2014091e0648c66,0xd04110ee64,0x14140496c8c65,0x3426180d0a08a66,0x5058281b0b8248e67,0x18120495c8865,0x48780b0d8248e66,0x2c2c1c0a8a08e66,0x16161a8a08e65,0x14082d0548c65,0x10580504c8865,0xc04110e664,0x1c0c0496c8c65,0x34321d180208a66,0x50581e1a0b8248e67,0x20122e0605c8866,0x342a1d180208a66,0x6864261a080208a67,0x60602219090248a67,0x281e1b0a0a48e66,0x302219098a08a66,0x124f068508865,0x281c1c180248e66,0x50381e1a0b8248e67,0x1a082b0bc4e65,0x503c3614080248e67,0x60402219090248a67,0x140f1a0a48e65,0x241a081e8388c66,0x241039058408866,0x1615041408865,0xd0411cde64,0x160d041688c65,0x30300a0e8a48a66,0x68643618060208a67,0x180a049648c65,0x30280a0e8a48a66,0x5058281c058248e67,0x342a0b0c0a08a66,0x34181d090a48a66,0x30300d090a48a66,0x9268c88c64,0x30220a0e8a48a66,0x583c3a16050208e67,0x34220b0c0a08a66,0x5048340f058248e67,0x583c2a16050208e67,0x30200d090a48a66,0x44581a058208a66,0x34222c0b8208a66,0x30280a088a48a66,0x160d041388c65,0x160d1d0a08a65,0x347618060208a66,0x160d1c0a08a65,0x34661d060208a66,0x68642a0b060208a67,0x180d198a08a65,0x6844181a058208a67,0x6864220b060208a67,0x6854220b060208a67,0x341611160208a66,0x301a3a058208a66,0x34720b060208a66,0x346a0b060208a66,0x34620b060208a66,0x160d141304a65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,3] tails w0x4=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x5 : List ℕ := [0x48953483,0x91b870c884,0x12370c0708885,0x12370e0e04885,0x12370e0608885,0x17140e08884,0x123d0e1480885,0x206e1d0a8704886,0x10371a8704885,0x206e130e8604886,0x2e13040e08885,0x484c3a080a0704887,0x10380e0cc4885,0x20701c0b84c4886,0x8198e08884,0x20681c0e84c4886,0x10380e04c8885,0x81c0cc8884,0x10340e04c8885,0x10380a04c8885,0x81a0cc8884,0x918070c884,0x485c101c088704887,0x122f0e0e04885,0x1e091e0608885,0x2e0f040e08885,0x4040121d098704887,0x48543008080684a87,0x2460140d0644a86,0x260f040e08885,0x10300e0cc4885,0x24621d0c0504a86,0x10300b8cc4885,0x10300e04c8885,0x10380804c8885,0x10300a04c8885,0x9180f08884,0x10380e8bc4885,0x20701d0b83c4886,0xf140e08884,0x40401213088704887,0x2072150e8404a86,0x12381a03c4885,0x12341e83c4885,0x12370a0bc4885,0x8180cc8884,0x10300e8bc4885,0x30081e83c8885,0x18148bc8884,0x2460140e03c4886,0x2818048bc8885,0x91a0bc8884,0x10300e83c8885,0x2018048bc8885,0x2810048bc8885,0x10148bc8884,0xc048f0c884,0x1237060708885,0x16091e0e04885,0x16091e0608885,0x1617040e08885,0x1233060708885,0x343013040e84a86,0x34103a098604a86,0x1613040e08885,0x18081e0cc4885,0x34321d040d04a86,0x18081b8cc4885,0x18081e04c8885,0x1818040cc8885,0x1814040cc8885,0x241610040708886,0x24720c080684a86,0x40103c068644a86,0x160f040e08885,0x48441013060684a87,0x584038150c0204887,0x246a0e060604a86,0x34221d040d04a86,0x342218040d04a86,0x1810040cc8885,0x18081e8bc4885,0x64123a060404a86,0x16081c0bc4885,0x30123d090444a86,0x206817068444a86,0x18091a0bc4885,0x18081e83c8885,0x1818048bc8885,0x1814048bc8885,0x1810048bc8885,0x1809158708885,0x10380d0ac4885,0x20701a0b82c4886,0x8158e08884,0x20681a0e82c4886,0x54321b040b04a86,0x3032048ac4885,0x283a048ac4885,0x2838048ac4885,0x8160cc8884,0x10300d0ac4885,0x24721b088304a86,0x10381802c4885,0x54221b040b04a86,0x48641013088304a87,0x2830048ac4885,0x20601c0882c4886,0x2060180882c4886,0x2060110a02c4886,0x9160bc8884,0x18081d0ac4885,0x34321b040b04a86,0x1818148ac4885,0x342a1b040b04a86,0x343215040b04a86,0x18091a0ac4885,0x34221b040b04a86,0x342219040b04a86,0x342215040b04a86,0x1810148ac4885,0x1a3b040b04a85,0x1a39040b04a85,0x1a35040b04a85,0x1a31040b04a85,0x181a08158a84e66]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,2] tails w0x5=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x6 : List ℕ := [0x48117883,0x90c068caa4,0x12190b0688ca5,0x12190d0d84ca5,0x10160d85c8ea5,0x10180b8648aa5,0x1812130e0e84886,0x32080906c8ca5,0x10161986c4ea5,0x64101a0a8584ca6,0x2e080986088a5,0x3024261d0a0704887,0x12170d8c84ea5,0x242e160d8484ea6,0x90a0e48aa4,0x242a1b0d0484ca6,0x12190d8488ca5,0x90c8d08aa4,0x12130d8488ea5,0x10180904c88a5,0x90a8d08aa4,0x908868caa4,0x32090d13c0ca5,0x100e0d8dc4ea5,0x12110d0588ca5,0x2e090786088a5,0x1c090a8688ca5,0x242e100a07048a6,0x241c120e05c4ea6,0x22080a8588ca5,0x120f0d8c84ea5,0x241e1b0b8484ea6,0x120f0b0c84ea5,0x12110d8488ca5,0x1219070488ca5,0x10140804c88a5,0x9070e88ca4,0x12170e0b84ea5,0x242e160e0384ea6,0x1010088648aa5,0x1e280906c4ea5,0x2430140e03c48a6,0x483c2c120b8380ea7,0x120f1d8484ea5,0x1016098b84ea5,0x9088d08aa4,0x100e0d8c44ca5,0x10160d8448ca5,0x12190c0408aa5,0x38121b090444ca6,0x2c09090448ca5,0x80a8c08aa4,0x120f0e0388ea5,0x30080803c88a5,0x20090a03c88a5,0x1211070408aa5,0x906068caa4,0x1219050688ca5,0x14080d8dc4ea5,0x1a090d0588ca5,0x18080c0648aa5,0x1215050688ca5,0x20300b0987048a6,0x24141b0905c4ea6,0x120c0a0648aa5,0x16090d8c84ea5,0x2c121b0b8484ea6,0x120b0b0c84ea5,0x120d0d8488ca5,0x120d0c0508aa5,0x1215068508aa5,0x1a0e040688ca5,0x241e0c0c07048a6,0x28100e0d85c4ea6,0x1808080648aa5,0x2426100607048a6,0x4040301c0982c08a7,0x3c12130606048a6,0x2c120f0d8484ea6,0x2030100584c48a6,0x1211068508aa5,0x16090e0b84ea5,0x2c12170e0384ea6,0x120a0b8b84ea5,0x20161c098384ea6,0x6010140583c48a6,0x100b098b84ea5,0x14080d8448ca5,0x1a090c8408aa5,0x100d0a8408aa5,0x1a09088408aa5,0x120d050688ca5,0x1018058f048a5,0x12191d0304aa5,0x8068d88ca4,0x1213060f048a5,0x2426170e0284ea6,0x30290902c48a5,0x1a290e8504aa5,0x2018180584c48a6,0x9068c88ca4,0x1010058f048a5,0x242e0f0d8284ea6,0x2030100b82c48a6,0x24260f0e0284ea6,0x242617080284ea6,0x2018100584c48a6,0x12111d0304aa5,0x2020180882c48a6,0x2028100882c48a6,0x9050c48ca4,0x120d050e84ca5,0x241a190d0284ca6,0x241a190c0284ca6,0x3412150d0284ca6,0x3432080a8284ca6,0x100d0a8a84ca5,0x241a110d0284ca6,0x241a19070284ca6,0x3422080a8284ca6,0x241a11070284ca6,0x1a290d0304aa5,0x1a290c0304aa5,0x100d1a8304aa5,0x1a29070304aa5,0x201a05160ac4866]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,1] tails w0x6=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x7 : List ℕ := [0x11ba82,0x60b870c8a4,0xc8e88cc3,0xc9684cc3,0x181e8644ac4,0xc1644ac3,0x8320d8f44c85,0xc170a07488a5,0x32160a8684cc5,0x32150d0584cc5,0x181a0644ac4,0x304c3a1c0a06808a7,0x32150d0c80cc5,0x191d8484cc4,0xc9484cc3,0xc140e0cc48a5,0x32150d8484cc5,0x191a8484cc4,0xc140e04c88a5,0x180a8d04ac4,0x5098c88ea4,0x608070c8a4,0xc170e14408a5,0x320e0b0684cc5,0x32110d0584cc5,0x18180644ac4,0xc100987088a5,0x1c190a8684cc5,0x323b090380cc5,0x3215070584cc5,0x1c150d0c80cc5,0x320e0d8484cc5,0x19170484cc4,0x2a0e0d8484cc5,0x320e0a8484cc5,0x110a8d04ac4,0x70e88cc3,0x1c190886c4cc5,0x2c190d8444cc5,0x190b0c44cc4,0xe1a8684cc4,0x1c3a0a8640cc5,0x3216090444cc5,0xe1d0544cc4,0x19090c44cc4,0x15070c84cc4,0x71684cc3,0x1c160d8444cc5,0xe0b0c44cc4,0x1c120d8444cc5,0x1c120c8444cc5,0xe090c44cc4,0x111d0404ac4,0x111c8404ac4,0x111a8404ac4,0x89404ac3,0x705870c8a4,0x19050688cc4,0xa0c8e84cc4,0x1a190d0584cc5,0x6860cac3,0xc130607088a5,0x2c0d0a8684cc5,0x1a150d0584cc5,0x3215050584cc5,0x2a0a0d0c80cc5,0x1a190d8484cc5,0xd0c8c84cc4,0x1a150d8484cc5,0x3215050484cc5,0xc0a8d04ac4,0xe068688cc4,0x1a0e0b0684cc5,0x1a110d0584cc5,0x3211050584cc5,0x1c0d0a8684cc5,0x28321a0a8380cc6,0x2215050584cc5,0x1a0e0d8484cc5,0x3211050484cc5,0x2a11050484cc5,0xd070e84cc4,0x14160d8444cc5,0xa0b0c44cc4,0x14120d8444cc5,0x2c12068444cc5,0xa090c44cc4,0x140e0d8444cc5,0x2c0e068444cc5,0x1c12068444cc5,0x6044cac3,0xd050688cc4,0x19050e84cc4,0xd1d0584cc4,0xc9284cc3,0x15050e84cc4,0x28321b090340cc6,0x1412068644cc5,0xd1d8484cc4,0x121c8344cc4,0x1a15050484cc5,0xe068e84cc4,0x34320e0d0280cc6,0x140e068644cc5,0x341c1a0a8280cc6,0x283215088280cc6,0x15170284cc4,0xa1d8444cc4,0x1a19050384cc5,0x1a15050384cc5,0x11170284cc4,0xd060e84ac4,0x301a1d0c8300ac6,0xd0c8b04ac4,0x301a1a0a8300ac6,0x1a190a8304ac5,0xd0a8b04ac4,0x34220c0d0300ac6,0x1a19088304ac5,0x1a15088304ac5,0xd088b04ac4,0x160c1e02c08c5,0xc1c02c48c4,0xc1a02c48c4,0xc1802c48c4,0x34140c0312c4866]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,0] tails w0x7=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([0,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
  · exact check_sound _ _ _ k0x1
  · exact check_sound _ _ _ k0x2
  · exact check_sound _ _ _ k0x3
  · exact check_sound _ _ _ k0x4
  · exact check_sound _ _ _ k0x5
  · exact check_sound _ _ _ k0x6
  · exact check_sound _ _ _ k0x7
private def w1x0 : List ℕ := [0x8217a83,0x2402170d8e85086,0x1060341c0b06c12a7,0x4180d0d852a5,0x6190d85c90a5,0x30c8dc90a4,0x30986cd0a4,0x4140b06892a5,0x4140d0d852a5,0x4140d05892a5,0x6190a85c90a5,0x2090e892a4,0x2151b86c50a5,0x283a0005852a5,0x30a8dc90a4,0x20916852a4,0x8283a0b04812a6,0xa95c50a4,0x3099ec10a4,0x152b84c10a5,0x20819020ea65,0x24020f0e8e85086,0x8301c1706c12a6,0x4100d0d852a5,0x4100d05892a5,0x6190705c90a5,0x120806892a5,0xc26170886c50a6,0x8281a0805852a6,0x6150705c90a5,0x121806852a5,0x8283a0b03812a6,0x611098dc50a5,0x8283c0704812a6,0x426390884c10a6,0x4152784c10a5,0x1040381a0706c12a7,0x6190e8bc50a5,0x303c0703c12a6,0x3088dc90a4,0x6150e8bc50a5,0xc2a1d0c83c50a6,0x6130c8bc50a5,0x283c0003852a5,0x619098bc50a5,0x20a93c50a4,0x4100e0b852a5,0x4180e03892a5,0x30c8bc90a4,0x4140e03892a5,0x6190983c90a5,0x30a8bc90a4,0x6110e83c90a5,0x6110c03c90a5,0x6150883c90a5,0x3088bc90a4,0x30586cd0a4,0x160606892a5,0x40c0d0d852a5,0x40c0d05892a5,0x6190685c90a5,0x4140506892a5,0x42e150686c50a6,0x30281a0005852a6,0x6150685c90a5,0xc090e852a5,0x8283a0b02812a6,0xd0a8dc50a5,0x2142d02812a5,0x6190992c10a5,0x684cd0a4,0x4100506892a5,0x42e0d0886c50a6,0x181a0805852a6,0x60d0705c90a5,0xc22130586c50a6,0x1854321d0782c10a7,0xc22150585c50a6,0x8283c0702812a6,0x82a390782c10a6,0x6110992c10a5,0x40c0e0b852a5,0x181c0c03852a6,0x60b0c8bc50a5,0x30281c0003852a6,0xc32150583c50a6,0x20d0a8bc50a5,0x40c0e03892a5,0x60d0c03c90a5,0x6150683c90a5,0x6110683c90a5,0xc0506892a5,0x619058ec50a5,0x6191d02c50a5,0x60d892a4,0x615058ec50a5,0xc2a190d02c50a6,0x6191982c50a5,0x6151d02c50a5,0xc32150982c50a6,0x10a12852a4,0x611058ec50a5,0xc22190d82c50a6,0xc32110c02c50a6,0xc2a110d02c50a6,0xc2a190702c50a6,0x6151702c50a5,0x6111d02c50a5,0xc22190702c50a6,0xc2a110702c50a6,0x60b892a4,0x60d058ec50a5,0x41a190d02c50a6,0x20d0c8ac50a5,0xc1a150d02c50a6,0x81a190a82c50a6,0xd0a8ac50a5,0x41a110d02c50a6,0x41a190882c50a6,0x1a150882c50a6,0xd088ac50a5,0x20d1d02c50a5,0x20d1c82c50a5,0xd1a82c50a5,0xd1882c50a5,0x4102a068ac5066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,6] tails w1x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x1 : List ℕ := [0x7008213684,0x1002190e8f05086,0x3800301a0b0705287,0x1406170e8e45086,0x1006190d85c9086,0x8010c8dc9085,0xe020986cd085,0x1002130c8749086,0x40a130e8e45086,0x1c04140d0589286,0x1006150c85c9086,0xc01090e89285,0x1002131c8745086,0x38002a1b0a85c5087,0x8030a8dc9085,0x8020996c5085,0x38002a3b0b84c1087,0xa030a95c5085,0x1c00132d04c1086,0x1004152b84c1086,0x200e0309020e666,0x1c02110d8f05086,0x100219078749086,0x18060f0e8e45086,0x1c04100d0589286,0x1006110c85c9086,0x140615078749086,0x30003012070705287,0x28001c1c0a0605287,0x10060e0a85c9086,0x100215178745086,0x40084c3618078541088,0x100611098dc5086,0x3804283c070481287,0x300026390884c1087,0x1800152784c1086,0x38001c1a080705287,0x1c02190e8bc5086,0x38041e1b080645087,0x803088dc9085,0xc08150e8bc5086,0x3008301c090385287,0x1c04130c8bc5086,0x20082a1d0a83c5087,0x1c0619098bc5086,0xc030a93c5085,0x18060f0d8c45086,0x1c06190e83c9086,0xc030c8bc9085,0x1c06150e83c9086,0x1c06180a83c9086,0xe030a8bc9085,0x1c06110e83c9086,0x1806190883c9086,0x1c06150883c9086,0xe01088bc9085,0xe030586cd085,0x140619058749086,0x14060b0e8e45086,0x1c040c0d0589286,0x1406190685c9086,0x1c04150586c9086,0x38003213058745087,0x200c2a1a0585c5087,0x1000150685c9086,0x1c020d098ec5086,0x2008321a0584c5087,0x18060b0c8cc5086,0x200418120e8485287,0x20041a130c04c5087,0xe000684cd085,0x10020f068749086,0x1810320b078745087,0x30041e1c068645087,0x10020d0705c9086,0x20042a0e058745087,0x6018503416080281288,0x200c2a0e0585c5087,0x3800221a0584c5087,0x400854300e0982c1088,0x38041a130704c5087,0x14060b0d8c45086,0x28042e1b068445087,0x1c060b0c8bc5086,0x380c2a1a0583c5087,0x200c2a180583c5087,0x14060b088cc5086,0x18040c0e0389286,0x1c020d0c03c9086,0x1c04150683c9086,0x1806110683c9086,0x18000c050689286,0x1c02190d0ac5086,0x1018301a0b8285287,0xe00060d89285,0xc08150d0ac5086,0x3804301d0a0285287,0x38002a180c82c5087,0x3008281d090285287,0x1000151c02c5086,0xe010a1285285,0x1002110d0ac5086,0x3008301c088285287,0x1c02191882c5086,0x300c201d0a0285287,0x18102a180702c5087,0x1004151702c5086,0x1018201c088285287,0x1002111c82c5086,0x20082a0e0882c5087,0xc00060b89285,0x10020d0d0ac5086,0x300c181a0b8285287,0x1c020d0c8ac5086,0x3804181d0a0285287,0x280c18140c0285287,0x1c000d0a8ac5086,0x3804181c088285287,0x20041818080285287,0x20041814080285287,0x10020d088ac5086,0x18000d1d02c5086,0x14040d1c82c5086,0x18000d1a82c5086,0x18000d1882c5086,0x481c000b060a85267]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,5] tails w1x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x2 : List ℕ := [0x1020a0fa84,0x61b024f465,0x2c071b8689266,0x4071d0d89265,0x6041d020ee65,0x217030a0f265,0x619024f465,0xc0c380986c9066,0x40a330e8e45066,0xa3b0a0609266,0x414038a4ec65,0x206190e89265,0x408380d8cc5066,0x18640c3d0b04c5067,0x206198e49065,0xc320d8d05266,0x1814641b0c0505267,0xc370b0549066,0x4041d020e665,0x61b020ea65,0x619020ea65,0x617824f465,0xc0c370886c9066,0x40c2f0e8e45066,0xa3c070609266,0x410038a4ec65,0xc0c310986c9066,0x18700e090705267,0x1040281a020d85267,0x4260f038e49066,0x80a300d8d45066,0x83c0e3c0c8545067,0x80a300c8cc5066,0x380c3c0a8505267,0x80a36080549066,0x20718024e465,0x82004178689266,0x40e390e8bc5066,0x4083b088dc5066,0x205180e49065,0x808350e8bc5066,0x1854321a030bc5067,0x40e330c8bc5066,0x83c0e3d070545067,0x40838078d45066,0x4082f080549066,0x4061e0b89265,0x80c3c0c0389266,0x6041c0bc9065,0x80c3d090389266,0x42617020c49066,0x5198c49065,0x6071d020de65,0x217028a0e265,0x213028a0e265,0x20f028a0e265,0xc028a4f465,0x41a18028ec9066,0x816051e8e45066,0x4141c020e09266,0x40c038a4ec65,0x4260c020ec9066,0x184c320a030f45067,0x18342a1a028dc5067,0x81613030e49066,0x418051d8d45066,0x85c3804168545067,0x418051c8cc5066,0x418041e8489266,0x42e0a038d49066,0x20d030a4e465,0xc1610020ec9066,0x18641c0b030f45067,0x834221a028dc5067,0x8160f030e49066,0x184c220a030f45067,0x20a05c3811050105268,0x102c260f038e45067,0x83c3807168545067,0x85c2004150545067,0x41e0c020d49066,0x816051d8c45066,0x82c2e1b020c45067,0x41a06178e45066,0x82c261b020c45067,0x2c2e13020c45067,0x41804178d45066,0xc141a028c09266,0x1617028c49066,0x1613028c49066,0x40c030a4dc65,0x160c020e89266,0x40e390d0ac5066,0xc083b0c0ac5066,0x404160d89265,0x808350d0ac5066,0x1854301a028ac5067,0x426071b0b45066,0x8083a0a8ac5066,0xc36098b45066,0x1a0a030d09266,0x408310d0ac5066,0x1844321a028ac5067,0x4082f0b8b45066,0x18443415028ac5067,0x105c260f020b45067,0xc2f098b45066,0xc0e3d070ac5066,0xc37078b45066,0x42604180b45066,0x205160b89265,0x816051e0b45066,0x585c3802020b45067,0x16041b8b45066,0x102c3813020b45067,0x84c2e0c020b45067,0x1805198b45066,0x583c3802020b45067,0x85c1e0c020b45067,0x84c1e0c020b45067,0x41805178b45066,0x347402028ac5066,0x834320c020ac5067,0xc32068ac5066,0x34220c020ac5067,0x81604160a85266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,4] tails w1x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x3 : List ℕ := [0x304118b684,0x20001804898b666,0x4092b894b445,0x2082e098b245,0x24021b04094b066,0x1604914b065,0x20001404898b666,0xc2a1704114b446,0xc30330d8a08a46,0x8241c04918b246,0x20001204890ae66,0x61314114b445,0x84c7a1c0c0208847,0xc2a3a0b8a08a46,0x6131411cac45,0x4052e0a0aa45,0x82e1c02120aa46,0x41712120aa45,0x10061b030a4a866,0x100219028a4a866,0x21302124a865,0x2000100489cb666,0x48042e1104094b447,0x30c074321b078208a48,0x4105c07818b246,0x20061104090ae66,0x4261104114b446,0x84c20180d8909047,0x18442a1a0b8a08a47,0x426110411cac46,0x18547a1a080208a47,0x18547618080208a47,0xc2a2f0c0a08a46,0x4201c02120aa46,0x8300527820aa46,0x1c000e038a0a666,0x928094b445,0x1080741e1b0c8208848,0xc323b080a08a46,0x92809cac45,0x420350d8a08846,0x84c2e1d0709c9047,0x2e33088a08846,0xc2a3b080a08a46,0xc2a39080a08a46,0x21012124a445,0x2082e094a245,0x4105c0b014a246,0x2082b094a245,0x8241c04914a246,0x8281604914a246,0x41214914a245,0x24061b04090a066,0x24001604890a066,0x24001504090a066,0xe04910a065,0x40b0411cb665,0x42e0d04114b446,0x83432170d0a08a47,0x8141c04918b246,0xd04110ae65,0xc2a0b04114b446,0x85c2a0c0d8a08847,0x834261b0c0a08a47,0xc2a0b0411cac46,0x81a131d0a08a46,0x1034301a098a08a47,0x1a18198a08a46,0x8161c02120aa46,0x42e0c02120aa46,0xc02120a665,0xc220b04114b446,0x82c20180d8a08847,0x1834221a0b8a08a47,0xc220b0411cac46,0x104016150d8a08847,0x10985c36110501c9048,0x182c1e130c0a08847,0x18547410058208a47,0x18302219098a08a47,0x8200b02124a446,0x416111d0a08a46,0x834321b080a08a47,0x834220f0c0a08a47,0x18342a1b080a08a47,0x8343215080a08a47,0x1a15180a08a46,0x8141c04914a246,0x2c0c04914a246,0x8280a04914a246,0x40d0411c9e65,0x180b02124b446,0x8300b1d8a08846,0x41a3d0b0a08c46,0x41a0b0411cac46,0x102c260c0d8a08847,0x10b84c360d060208848,0x16330c0a08846,0x18281a1a098a08c47,0x1034320a098a08c47,0x4180b02124a446,0x182c1e0c0d8a08847,0x10b83c360d060208848,0xc162f0c0a08846,0x10983c380d060208848,0x10985c200d060208848,0x102c1e0c0a8a08847,0x182c1a1d070a08c47,0x42e0d170a08c46,0x10342a0b070a08c47,0x41a0b041189c46,0x8160d1d0a08a46,0x30602c3a19068208a48,0x160d1c0a08a46,0x20682c3a14068208a48,0x585c260d060208848,0x180d198a08a46,0x1068303a0f068208a48,0x30585c1e0d060208848,0x20584c1e0d060208848,0x34222c058208a47,0x834181a058a08847,0x2c6e0d060208847,0x2c660d060208847,0x102c5e0d060208847,0x140c1492c4846]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,3] tails w1x3=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x4 : List ℕ := [0x104090fa84,0x4091b814f465,0x4081c8ec8c65,0x6091d0d88c65,0x6081d010ee65,0x4091b81cec65,0x40919814f465,0x410320b8748866,0x12330d0e04a66,0x8123a0a8588c66,0x60819010ee65,0x9190f48c65,0x410380e0cc4866,0x246a1d090604a67,0x6081a8d88c65,0x6091d8c88c65,0x24721b008488c66,0x2091c8d08a65,0x4081d010e665,0x2170489ce465,0x2130489ce465,0x40918014f465,0x41036080748866,0x410310d8e04a66,0xc221a048d88c66,0x60817010ee65,0x41034078748866,0x246e12080744867,0x1050123d0705c4867,0x410320885c8866,0x12310e8d04a66,0x844321b040d04a67,0x182060130905c4867,0x205c1a010548c66,0x10380804c8866,0xe0409ce665,0x608170ec8c65,0x410370d8c04866,0x24621a078604a67,0x4102e080648c66,0x12330e0c04866,0x246e1d090404867,0x2460120885c4867,0x820681a098444a67,0x246e120a8404867,0x8170d48c65,0x81d8c48c65,0x2c1b040c48c66,0x410380b0448a66,0x103b090448c66,0x12360a8408866,0x6081a8c08a65,0x6081d01cde65,0x4091b818dc65,0x40919818dc65,0x40918018dc65,0x20c04894f465,0x1236060748866,0x122b0d0e04a66,0x814091e0648c66,0x20c0489cec65,0x41812048f48866,0x105c280a048f44867,0x10247a140505c4867,0x1812048dc8866,0x1a091e8d04a66,0x8343a19040d04a67,0x122b0a0dc4866,0x20541a000548c66,0x1818040cc8866,0x20b0489ce465,0x8200a048f48866,0x10402e0a048f44867,0x8080243a030505c4868,0x122e0605c8866,0x840280a048f44867,0x10b8403814068204868,0x104012330505c4867,0x182c3a0f040d04867,0x83c2e0d040d04867,0x8160f048d08866,0x816081d0c44a66,0x80c0243a01050444a68,0x1a08180dc4866,0x10247a14050444a67,0x85c2a08150404867,0x4102a098c04866,0x41a081e8388c66,0x41039058408866,0x1615040c08866,0x20c04898dc65,0xc180a048ec8c66,0x410380d0ac4866,0x8123d0c8a84c66,0x180a048e48c66,0x410340d0ac4866,0x1050301a048ac4867,0x410320c0b44a66,0x8123a098a84c66,0x410390a8b04a66,0x9168c88c65,0x810300d0ac4866,0x60201c048ac4867,0x41239170304a66,0x10503410048ac4867,0x10482018048ac4867,0x122e0a8b04a66,0x447a01040a84c66,0x1236088b04a66,0x41032080b44a66,0x8160d040b88c66,0x1a091d8b04a66,0x68643601040b04a67,0x122b0c8b04a66,0x68543601040b04a67,0x1050300a048ac4867,0x1a081a8b04a66,0x8343611040b04a67,0x1040300a048ac4867,0x1040280a048ac4867,0x41409188b04a66,0x307400048ac4866,0x41039060ac4866,0x830280d040ac4867,0x122e060ac4866,0x1a08160ac4866]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,2] tails w1x4=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x5 : List ℕ := [0x8000113a84,0x12000c868cc85,0x12020b8f08885,0x412170e0e04886,0x2404190d0588c86,0x12020c8d88c85,0x2400150d0f04c86,0x240418098708886,0x2404130e0e04886,0x2002140e8648a86,0x2006150c8588c86,0x4808261d0a0704887,0x2002180e0cc4886,0x1824321b0c8484c87,0x1001098e08885,0x2002140e0cc4886,0x2004180e04c8886,0x10020c0cc8885,0x2406150d8488c86,0x2406190a8488c86,0x12000a8c88c85,0x120107068cc85,0x48082e1c088704887,0x24040f0e0e04886,0x810100e8648a86,0x240419088588c86,0x240410098708886,0x40042e14078744887,0x4800261c080604887,0x200213078608886,0x810100e0cc4886,0x4008201c0b84c4887,0x240219170484c86,0x2406110e8508a86,0x240619088508a86,0x2406110a8488c86,0x1201080f08885,0x2002180e8bc4886,0x202c1b0c8444c87,0x1202078e08885,0x2002140e8bc4886,0x400c281d0b83c4887,0x2002120c8c44c86,0x2400121d8444c86,0x240019090c44c86,0x1002080cc8885,0x810100e8bc4886,0x810180e83c8886,0x10010c0bc8885,0x2006140e83c8886,0x2404140c03c8886,0x12020a0bc8885,0x20020e0d8448c86,0x20020e0b0448c86,0x240012070448c86,0x1001070c48c85,0x120305068cc85,0x240418058708886,0x24040b0e0e04886,0x20020c0e8648a86,0x100105064cc85,0x240413060708886,0x48082e15060704887,0x400c281a0585c4887,0x20020b098608886,0x20020c0e0cc4886,0x4008301a0584c4887,0x24040b0a0dc4886,0x24060d0e8508a86,0x24060d0c0508a86,0x240015068488c86,0x240410058708886,0x48041e0c0c0704887,0x4800181c0885c4887,0x20020f058608886,0x8242610060704887,0x80085038110b82c0888,0x102028110585c4887,0x4008201a0584c4887,0x400830100584c4887,0x2000100604c8886,0x20020c0e8bc4886,0x400c161d0b0404887,0x8100b0c0bc4886,0x4800261b060404887,0x8242616060404887,0x20020c098c04886,0x24000d0d0408a86,0x200619068408a86,0x20060d0a8408a86,0x120206838cc85,0x24040c058708886,0xc12190e8a84c86,0x480c321b0c0284c87,0x1001058e08885,0x2400150e8a84c86,0x1020301d0902c4887,0x182432180a8284c87,0x48082a1a098284c87,0x48002a180a8284c87,0x1001060cc8885,0x2400110e8a84c86,0x1020301a0802c4887,0x480432110c0284c87,0x400c281a0802c4887,0x400c20120c02c4887,0x200615188284c86,0x480c221d070284c87,0x412111c8284c86,0x48002213088284c87,0x1202060bc8885,0x24000d0e8a84c86,0x48081a1d0c8284c87,0x24040d0c8a84c86,0x48081a1a098284c87,0x480018180a02c4887,0x8100d0a8a84c86,0x48081a1d070284c87,0x400c18100c02c4887,0x480018100a02c4887,0x24000d088a84c86,0x24000c1d02c4886,0x24000c1c02c4886,0x24000c1a02c4886,0x24000c1802c4886,0x3824000c058a84e67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,1] tails w1x5=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x6 : List ℕ := [0x197683,0xc868cca4,0x10b0ec8ea4,0x160d8dc4ea5,0x6190d0588ca5,0x20c0e48aa4,0x1400130e0e84e86,0x16098708ea5,0x6150d0d84ca5,0x120d85c8ea5,0x4140b8648aa5,0x84c361c090680ea7,0x6190d8c84ca5,0x323b000484ca5,0x1098e088a4,0x2130d8c84ea5,0x2170d8488ea5,0x10b8c88ea4,0x6150d8488ca5,0x619098508aa5,0x30a8d08aa4,0x307068cca4,0x160d9400ea5,0x6110d0d84ca5,0xe0d85c8ea5,0x418080648aa5,0x20f0906c8ea5,0xc3015080684aa6,0xc2a0e0d0584ca6,0x2130806088a5,0x6110d8c84ca5,0xc321b088484ca6,0x619170484ca5,0x20f0d8488ea5,0x4100b84c88a5,0x615088508aa5,0x78ec8ea4,0x160d8c44ca5,0x2c3b018444ca5,0x1078e088a4,0x120d8c44ca5,0xc2a180d0404aa6,0x120c8c44ca5,0xc220e0d8484ca6,0x19090c44ca5,0x2080cc88a4,0x20f0e0b84ea5,0x2170e0388ea5,0x10b8b88ea4,0x2130e0388ea5,0x4140b83c88a5,0x1098b88ea4,0xe0d8448ca5,0x619088408aa5,0x615070408aa5,0x3088c08aa4,0x305068cca4,0x2170506c8ea5,0x60d0d0d84ca5,0xa0d85c8ea5,0x105064cca4,0x120586c8ea5,0xc2a18060684aa6,0x1a1a0a8584ca6,0xa0905c8ea5,0x60d0d8c84ca5,0x34321b000484ca6,0xd0c8c84ca5,0x20b0d8488ea5,0x20b0b0488ea5,0x615068488ca5,0x20f0506c8ea5,0xc320c080684aa6,0x34221a000584ca6,0xe0505c8ea5,0xc2a0c080684aa6,0x18642a1d080300aa7,0x82810068644aa6,0x1a1b088484ca6,0xc3211060504aa6,0x20f058488ea5,0xa0d8c44ca5,0x282c1b018444ca6,0x60a0b0c44ca5,0xc141b090444ca6,0xc2a19060404aa6,0x60a090c44ca5,0x20b0e0388ea5,0x217058388ea5,0x20b098388ea5,0x106838cca4,0xb0506c8ea5,0x619050e84ca5,0x2171d8284ea5,0x50dc8ea4,0x615050e84ca5,0xc2a190d0304aa6,0x619198284ca5,0x2131d8284ea5,0xc3215098284ca6,0x58c88ea4,0x611050e84ca5,0xc22190d8304aa6,0xc32110c0284ca6,0xc2a110d0304aa6,0x828180882c48a6,0x615170284ca5,0x20f1d8284ea5,0xc2219070284ca6,0xc2a11070284ca6,0x58b88ea4,0x60d050e84ca5,0x41a190d0284ca6,0x20d0c8a84ca5,0xc1a150d0284ca6,0x418180a02c48a6,0xd0a8a84ca5,0x41a110d0284ca6,0x18180802c48a6,0xc18140802c48a6,0xd088a84ca5,0x20c1d02c48a5,0xc1c02c48a5,0x20c1a02c48a5,0xc1802c48a5,0x1604168b04a66]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,0] tails w1x6=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([1,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k1x0
  · exact check_sound _ _ _ k1x1
  · exact check_sound _ _ _ k1x2
  · exact check_sound _ _ _ k1x3
  · exact check_sound _ _ _ k1x4
  · exact check_sound _ _ _ k1x5
  · exact check_sound _ _ _ k1x6
private def w2x0 : List ℕ := [0x8a13683,0x2e031d8e85085,0x60003a0b0705286,0x2370e8e45085,0x6390d85c9085,0x31c8dc9084,0x13010ecd084,0x2330c8749085,0x2330e8e45085,0x6350d85c9085,0x3213000dc9085,0x1190e89284,0x2a37000f45085,0x2a3d000dc5085,0x21a0d89284,0x21996c5084,0x547a17098005086,0x1a95c5084,0x133e8005084,0x2a57098005085,0x1012018a0e665,0x1e031e8e85085,0x3201178749085,0x6310d8dc5085,0x22f0e8649085,0x2219000dc9085,0x635078749085,0x4c2e11000f45086,0x4c1e1b010e45086,0x2215000dc9085,0x2631000f45085,0x884c2e1b098005087,0x2200198dc5085,0x547a10098005086,0x442637098005086,0x2a50098005085,0x38043a080705286,0x2370d8c45085,0x3c063b080645086,0x2180d89284,0x6350e8bc5085,0x4c2e1d000c45086,0x26021c8bc5085,0x2a3b010bc5085,0x3202198bc5085,0x11a1385284,0x22f0d8c45085,0x2370d8449085,0x31c8bc9084,0x6350e83c9085,0x3215010bc9085,0x31a8bc9084,0x6310e83c9085,0x3211010bc9085,0x2213010bc9085,0x3188bc9084,0xd008ecd084,0x639058749085,0x22b0e8e45085,0x62d0d85c9085,0x1a19000dc9085,0x2a0b010ec9085,0x541617000f45086,0x342a1a008dc5086,0x2a0d000dc9085,0x1a02198ec5085,0xc721a0584c5086,0x16021c8cc5085,0x8001a130d04c5087,0x342618000cc5086,0xd000ccd084,0x22f068749085,0x5c1a11000f45086,0x2c1e1c018e45086,0x1a11000dc9085,0x4c1a11000f45086,0x90603411050045287,0x342a11008dc5086,0xc621a0584c5086,0x546e11058005086,0x34260e010cc5086,0x22b0d8c45085,0x2c2e1c018c45086,0x1a011c8bc5085,0x342a1a008bc5086,0x342a19008bc5086,0x1600188cc5085,0x62d0e83c9085,0x1a19010bc9085,0x2a0d010bc9085,0x1a11010bc9085,0x180a008e89285,0x6390d0ac5085,0x323b010ac5085,0x3160d89284,0x6350d0ac5085,0x642a1b010ac5086,0x543218000ac5086,0x2a3d000ac5085,0x2a38000ac5085,0x11a1285284,0x6310d0ac5085,0x44321d000ac5086,0x322e010ac5085,0x442a1d000ac5086,0x542218000ac5086,0x442a13000ac5086,0x223d000ac5085,0x2238000ac5085,0x2235000ac5085,0x1160b89284,0x62d0d0ac5085,0x34321d000ac5086,0x1a021c8ac5085,0x342a1d000ac5086,0x343015000ac5086,0x1a001a8ac5085,0x34221d000ac5086,0x342218000ac5086,0x342a11000ac5086,0x1a00188ac5085,0x183a008a85285,0x1838008a85285,0x1834008a85285,0x1831008a85285,0x201a01160a85266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,5] tails w2x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x1 : List ℕ := [0x6000a4f484,0xc17000a4f465,0x1830001c8709266,0xe021d0d89265,0xc011e020f265,0xe18010a4ec65,0xa0219024f465,0x103201198749066,0x300002130e8e45067,0x18023c0a8649066,0xc14018a4ec65,0xc03190f09265,0x1004370d8d45066,0x305c003b0c0545067,0xa00190e09265,0x1004320d8d05266,0x285c063d090545067,0x1406380b8489266,0xc001e020ea65,0xc17000a0ea65,0xc0319824e465,0xc10000a4f465,0x103201178749066,0x1c022f0e8e45066,0x18023d078649066,0xe11010a4ec65,0x101c01198749066,0x3860241d178005267,0x2038281a008e05267,0x141e13010e49066,0x1002300d8d45066,0x2858063b080505267,0x14062e0b8d45066,0x284c043d070545067,0x100236080549066,0xe11008a4e465,0x101c02188709266,0x1002370d8c45066,0x1c023d078e45066,0x100400078e09266,0x300002130d8c45067,0x285c2a1d000c45067,0x180633078e45066,0x283c043d070545067,0x140638078d45066,0x14062e078509266,0xc021e0b89265,0x10023b0b8449066,0x1c00020b8b89266,0x14023c0a8449066,0x142e13000c49066,0x800190c09265,0xa011d820e265,0xa16008a0e265,0xa13000a0e265,0xc10010a4dc65,0xc0b000a4f465,0x1c0039058749066,0x10022b0e8e45066,0x3804161d008649067,0xe0c010a4ec65,0x1c2a0b000f49066,0x409064341c058085268,0x5010241a008e05267,0x14260b010e49066,0x1018011d8d45066,0x38007416058505267,0x181a001b8d45066,0x1c16001e0549066,0x101616010d49066,0xe0c008a4e465,0x14062e058749066,0x38282c1b180085267,0x50101c1a008e05267,0x2c0a0f010e49066,0x407050341b058085268,0x70884c3618050045068,0x20481c0c008e05267,0x5018383402058505268,0x2038320b010d05267,0x1c1610000d49066,0x10022b0d8c45066,0x3030301d000b85267,0x1c1801178e45066,0x30303a14000b85267,0x3050300b000b85267,0x141a02178d45066,0x2004161b008449067,0x2c0a17000c49066,0x18260b000c49066,0xc0b010a4dc65,0x300c0d000f09266,0x1806390d0ac5066,0x10063b0c0ac5066,0x180001050e09266,0x380006150d0ac5067,0x3854301d000ac5067,0x102a001c0ac5066,0x1c003a0a8ac5066,0x1c30001a8ac5066,0x28080d008d09266,0x1406310d0ac5066,0x38443a19000ac5067,0x1004310c8ac5066,0x38442a1d000ac5067,0x38543011000ac5067,0x1c22001a8ac5066,0x18063d070ac5066,0x180039088ac5066,0x102a02170ac5066,0x1c0003050c09266,0x10042c0e8a85266,0x302c2e1d000b45067,0x1018011c0a85266,0x302c261d000b45067,0x285c260c000b45067,0x1c18011a0a85266,0x302c3a0f000b45067,0x303c2e0c000b45067,0x303c260c000b45067,0x141a02180a85266,0x181a3d000ac5066,0x3034300d000ac5067,0x100432068ac5066,0x6810220c000ac5067,0x3804040a068ac5067]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,4] tails w2x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x2 : List ℕ := [0x4108a0ba84,0xe38000a4b865,0xc231b0a0ba45,0x8231d0a0ae45,0x63a028a0ae65,0xc37008a0b265,0x82219024b865,0x38540a17000a0ba47,0x480e211e0e05246,0x18681c018a4ac46,0x2605110a0b265,0xe20198a0ba45,0x1070011e0c85246,0x10423b0c0c85246,0x821190a4b045,0xe201d0a0a645,0x10721a008a4a846,0xe211b0a0aa45,0x43a028a0a665,0x3205108a4a865,0x2804108a0aa65,0x2206100a4b865,0x146e0317020ba46,0x380e211e0e05246,0x1c601c018a4ac46,0x2005108a0b265,0x304c0811000a0ba47,0x20b82a180e8845047,0x784c3607110e45047,0x14660f010a0b246,0x105c011e0d05246,0x28d83810018d05247,0x105c021b8d45046,0x1c621a008a4a446,0x18700017820aa46,0x2005100a0aa65,0xe21170a0ba45,0x6008211e0b85246,0x18403c0c0b85246,0x24178a4b045,0x5008211e0b85246,0xc0503405108b85247,0x184633078e45046,0x1c423d070d05246,0x1c7000178d45046,0xe21170a4a845,0xc231d0a09e45,0x106c1c018a4a046,0x2261b0a0a245,0x10641c018a4a046,0x146e13000a0a246,0xc20198a0a245,0x63a030a09e65,0x3205100a4a065,0x2404118a4a065,0xa2f008a0a265,0x1804118a4b865,0x30340817000a0ba47,0x2808211e0e05246,0x300c3c018a4ac46,0x1604100a4b065,0x1c6a0b000a0ba46,0x681466180d0845047,0x584c3607110e45047,0x1c680b008a0b246,0x3008211d8d05246,0x581c7a19000d05247,0x340c201b8d45046,0x30083a008a4a446,0x18700b000a0aa46,0x1a05108a4a865,0x382c0a11000a0ba47,0x506422061e8845047,0x583c3607110e45047,0x2c1e05110a0b246,0x6818660e0d0845047,0xd0c8741c14028845048,0x583c2604110e45047,0x501c7410008d45047,0x20d81811008d45047,0x1c600b000a0aa46,0x2808211d0c05246,0x50583807118c05247,0x2c0822178e45046,0x50483807118c05247,0x585c2607100c45047,0x340a22178d45046,0x300c3a008a49c46,0x2c2e06100a0a246,0x10640b008a0a246,0x1a05100a4a065,0x68100c0b000a0ba47,0x1072011d8b05246,0x14463b0b0b05246,0x426158a0b245,0x480e211d8b05246,0xb0483606118b05247,0x1c6a001b0b05246,0x14403c0a8b05246,0x106c011a8b05246,0x58140e0c000a0aa47,0x380e211d8b05246,0x70583607108b05247,0x105c011b0b05246,0x28c8380f018b05247,0x28d8260f010b45047,0x380a211a8b05246,0x10423b070b05246,0x146c03170b05246,0x186600170b05246,0x24158a0a245,0x2c0c201e0b45046,0x50187818008b45047,0x2c0e201b8b45046,0x584c3807100b45047,0x409018300b008b45048,0x2c08211a0b45046,0x6014780e008b45047,0x30e0140f008b45047,0x60a0101c0b008b45048,0x2c0822178b45046,0x18403a058b45046,0x187000158b45046,0x86804158b45046,0x1c6000158b45046,0x300024168ac5046]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,3] tails w2x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x3 : List ℕ := [0x810890ba84,0x2c0911090ba65,0x12221b090ba45,0x12201e098b245,0x43c04898b265,0x2e0810098b265,0x103200890ba65,0x20641800890ba46,0x246a021e0d84e46,0x20641a00898b246,0x103400898b265,0x122219090ba45,0x5c10231d8c84e46,0x1004103a098d84e47,0x122219098b245,0x10221d094aa45,0x20701d00094aa46,0x10201c094aa45,0x103c00018aa66,0x2c0811098aa65,0x103201094aa65,0x4000817810ba66,0x58043004890ba46,0x245e021e8d84e46,0x1004103c07818b247,0x1e0811098b265,0x4040121300090ba47,0x40c8300f0d88c4c47,0x40c83411008e44c47,0x4040121300098b247,0x245e021d8c84e46,0x90c8203411008c84c48,0x206003198d84e46,0x20601d00094aa46,0x20701000094aa46,0x1c0811098aa65,0x42817890ba45,0x246c021d0bc4e46,0x24443a078d84e46,0x42817898b245,0xc6a081e0bc4e46,0x48d43616010b84c47,0x540428178d84e46,0x1000123d090bc4e47,0x247202190bc4e46,0x102018094aa45,0x12201e094a245,0x24443c0b014a246,0x12221b094a245,0x20641a00894a246,0x20641800894a246,0x122219094a245,0x3c04894a265,0x2e0810094a265,0x103200894a265,0x1e0811094a265,0x160810090ba65,0x246e0c00090ba46,0x2812221e8d84e46,0x2c103d00098b246,0x102c00898b265,0x4830101300090ba47,0x80b024280d0e08c4c48,0x48cc181c000e44c47,0x4830101300098b247,0x2c12221d8c84e46,0x48e4340a008c84c47,0x281222198d84e46,0x30103d00094aa46,0x30300810094aa46,0x102c00098aa65,0x205c0c00890ba46,0x80505812100d88c4c48,0x60247a0f000e44c47,0x205c0c00898b246,0x40c81e0d0e08c4c47,0xc0a0682e0e048844848,0x60481c09108e44c47,0x40b8360d010d44c47,0x50581c09110d44c47,0x30200810094aa46,0x2812221d0bc4e46,0x58207818018b84c47,0x340428178d84e46,0x40c8161d018b84c47,0x40e42a0c008b84c47,0x2c1023190bc4e46,0x2c103d00094a246,0x246e0c00094a246,0x4830101300094a247,0x160810094a265,0x6020120b00090ba47,0x5c10231e8a84e46,0x1000123d0b8a84e47,0x6020120b00098b247,0x2466021e8a84e46,0x40d83414008b44c47,0x246a021b8a84e46,0x24443d098a84e46,0x207001198a84e46,0x2816094aa45,0x245e021e8a84e46,0x40b83418008b44c47,0x80012310b8a84e47,0x40c8340e008b44c47,0x40d02c0e008b44c47,0x206003198a84e46,0x24423b080a84e46,0x247201180a84e46,0x8001233080a84e47,0x6020120b00094a247,0x2c12221e8a84e46,0x58207818000b44c47,0x2c10231b8a84e46,0x40c8161d000b44c47,0x40c8300a008b44c47,0x2c1023198a84e46,0x40b8340c008b44c47,0x40d81c0c008b44c47,0x808024260a000b44c48,0x2c1223180a84e46,0x20423c068a84c46,0x207001168a84c46,0x4c0428168a84c46,0x245e02168a84c46,0x340028160ac4846]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,2] tails w2x3=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x4 : List ℕ := [0x800890fa84,0x12021b814f465,0x12001c0f48a65,0x2400010e0e08866,0x10031d010ee65,0x10011b018f265,0x121301094f465,0x2024031c86c8c66,0x2404320e8dc4866,0x24043d0a0648a66,0x101201890ee65,0x10031a8f08a65,0x480002170e8d04867,0x405038031985c4867,0x12021a0e48a65,0x12011e8d08865,0x20043c0c04c8866,0x12011c8d08a65,0x10001d01ce665,0x12170189ce465,0x101201094ea65,0x24040308014f466,0x201e031c8688c66,0x2002300d0dc4866,0x20023c088648a66,0x100317010ee65,0x2024031886c8c66,0x4058281b188044e67,0x484c043d070584e67,0x2404320885c8866,0x400c04100e0cc4867,0x483c2e1d010d04867,0x404006330905c4867,0x20043a080548a66,0x241e17018d08866,0x101000090e665,0x81000088f48a66,0x2404370d8c04866,0x404038031705c4867,0x242200178608a66,0x2006330e0c04866,0x9000042e1d090404868,0x4050220e008dc4867,0x484c3602190404867,0x40046e120a8404867,0x1000180d48a65,0x2006020e8bc8866,0x20063a0b83c8866,0x2030011b0448a66,0x24043d0a03c8866,0x2002360a8408866,0x10031a8c08a65,0x10031d01cde65,0x12021b818dc65,0x121301098dc65,0x20020207814e266,0x120c00894f465,0x24320a010ec8c66,0x400c040b0d0dc4867,0x241a001d8608a66,0x120c0089cec65,0x48000215050688c67,0x90a8603a1b050084a68,0x48087a140505c4867,0x400c0012058648c67,0x20022b0e8d04866,0x6020301d000cc4867,0x201a01190e44c66,0x20181a010548a67,0x341219008c88c66,0x120b0089ce465,0x201c0d008e88c66,0x4034321d178084a67,0x8008403a030505c4868,0x201c0c008e48c66,0x90884c3a1a050084a68,0x90b8543610050004e68,0x484c220c000e04a67,0x482c1e1b010d04867,0x4060200d000d44a67,0x28100e010d48c66,0x400c040b0d8c04867,0x90105c3a03050404868,0x400c040b0c8b84c67,0x10484c3a02050404868,0x4860280b000c44a67,0x2418001a8b84c66,0x2418001e0448a66,0x201a18008b88c66,0x48000215060388c67,0x120c00898dc65,0x34120a010f48a66,0x400404180d0ac4867,0x60521d000ac4866,0x34120b000e08a66,0x2404340d0ac4866,0x484c2e1d000b04867,0x2006330b8a84e66,0x24043d090ac4866,0x240039090ac4e66,0x200600060d48a66,0x400c04100d0ac4867,0x485c1e1b000b04867,0x5c500f018a84e66,0x484c3a0f000b04867,0x484c1e17000b04867,0x20062e090ac4e66,0x20063a080ac4866,0x240437078a84e66,0x242602178a84e66,0x30100b000c48a66,0x24002a0e0b44c66,0x6020301d000b44a67,0x2418011c8a84c66,0x48303a14000b44a67,0xc020280b000b44a67,0x4808020a090b44c67,0x6020201d000b44a67,0x4040300b000b44a67,0x4050220b000b44a67,0x201a01188a84c66,0x24183d000ac4866,0x240039060ac4866,0x6020280d000ac4867,0x20062e060ac4866,0x4808020a068b04a67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,1] tails w2x4=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x5 : List ℕ := [0x993683,0x17018f0c884,0x21b8f08884,0x2370e0e04885,0x2370e0608885,0x21c0e48a84,0x26021e0e84885,0x2370a0748885,0x2330e0e04885,0x2330e0608885,0x2617000e08885,0x50023c098744886,0x2370e8d04885,0x602e1d000cc4886,0x1198e08884,0x4340e0cc4885,0x4380e04c8885,0x21c0cc8884,0x4340e04c8885,0x2817000cc8885,0x31a8d08a84,0x10018f0c884,0x4601c0b0744886,0x22f0e0e04885,0x22f0e0608885,0x2e10000e08885,0x2801178748885,0x383215010ec4c86,0x442a1d000d84c86,0x2610000e08885,0x4300e0cc4885,0x382c1b010d44c86,0x20001b8cc4885,0x4300e04c8885,0x3010000cc8885,0x2014000cc8885,0x1180f08884,0x4380e8bc4885,0x303a008bc4885,0x1178e08884,0x4340e8bc4885,0x58241c018c44c86,0x28031b8bc4885,0x8283d0083c4886,0x2e031a0bc4885,0x2180cc8884,0x4300e8bc4885,0x4380e83c8885,0x21c0bc8884,0x4340e83c8885,0x2817018bc8885,0x21a0bc8884,0x4300e83c8885,0x2017018bc8885,0x2810018bc8885,0x3188c08a84,0xc008f0c884,0x2e0c018f08885,0x22b0e0e04885,0x22b0e0608885,0xc000dcc884,0x434058748885,0x581a15010ec4c86,0x641c068644c86,0x1613000e08885,0x22b0e8d04885,0x34321d000c84c86,0x16031a0dc4885,0x42c0e04c8885,0x1818000cc8885,0x1814000cc8885,0x200b018f08885,0x341c16010ec4c86,0x28063a078644c86,0x1610000e08885,0x381a15010ec4c86,0x88603a13060004a87,0x640f068644c86,0x34221d000c84c86,0x343211000c84c86,0x200c000cc8885,0x42c0e8bc4885,0x34003b0c0384c86,0x18011c0bc4885,0xc6a1d050384c86,0xc6a18050384c86,0x1800198c04885,0x42c0e83c8885,0x1817018bc8885,0x1814018bc8885,0xb000c0c884,0x180b018f08885,0x4380d0ac4885,0x303d000ac4885,0x158e08884,0x4340d0ac4885,0x54321b010a84c86,0x602817000ac4886,0x283c018ac4885,0x2837018ac4885,0x160cc8884,0x4300d0ac4885,0x44321a008a84c86,0x3030000ac4885,0x442a1a008a84c86,0x642213010a84c86,0x2830018ac4885,0x203d000ac4885,0x403011000ac4886,0x402811000ac4886,0x3160bc8884,0x42c0d0ac4885,0x30301d000ac4886,0x18001c0ac4885,0x30281d000ac4886,0x343213000b04a86,0x18031a0ac4885,0x30201d000ac4886,0x342218000b04a86,0x342215000b04a86,0x1800180ac4885,0x1a3a008a84c85,0x1a39008a84c85,0x1a35008a84c85,0x1a31008a84c85,0x141a02158a84e66]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,0] tails w2x5=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([2,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k2x0
  · exact check_sound _ _ _ k2x1
  · exact check_sound _ _ _ k2x2
  · exact check_sound _ _ _ k2x3
  · exact check_sound _ _ _ k2x4
  · exact check_sound _ _ _ k2x5
private def w3x0 : List ℕ := [0x120fa83,0x1700124f464,0x32012b0749065,0x12e8e49064,0x12e020f264,0x1701120f264,0x1200924f464,0x3201198749066,0x261b1c8889065,0x25c0a8649065,0x1401924ec64,0x131116c9064,0x28360e08c9265,0x283c0b08c9265,0x13111649064,0x132d8889064,0x547616098089066,0x4370b0549066,0x2001e020ea65,0x1700120ea64,0x1200920ea64,0x1000124f464,0xc3201178749066,0x1e1b1c8889065,0x25d078649065,0x1001924ec64,0x822011986c9066,0x4c320f0d8889066,0x4c1e1b0c8889066,0x1e13011649065,0x2a2f0d8889065,0x884c3a17098009067,0x322f098889065,0x54760f098089066,0x236080549066,0x1100924e464,0x1e03270749065,0x2c1c1808c9265,0x2c3c0808c9265,0xf111649064,0x241c1808c9265,0x482c1c0808c9266,0x24161808c9265,0x283a070849265,0x1c380a0849265,0x4002f080549066,0x12d8c49064,0x25b0b8449065,0x17101449064,0x25c0a8449065,0x2e13001449065,0x13101449064,0x12d820e264,0x1700120e264,0x1300120e264,0xf00120e264,0xb00124f464,0x1a180096c9065,0x161b1c8889065,0x2c043d008649066,0xd01124ec64,0x2a0b0116c9065,0x64260b0d8889066,0x647413060049066,0x260b011649065,0x1a1d198809065,0x68643413090049067,0x68643013090049067,0x816001e0549066,0x1616011549065,0xc00924e464,0x16100196c9065,0x64160f0d8889066,0x2c1e1b0c8889066,0x160f011649065,0x3c2a0d0d8889066,0x5058340f098089267,0x6864300e090049067,0x68543a0e090049067,0x6854300e090049067,0x1610001549065,0x1a1b178889065,0x34321b078889066,0x1619178889065,0x447413050049066,0x6844300e090049067,0x68441c130a0049067,0x2c003b008449066,0x1617001449065,0x260b001449065,0xb01124dc64,0x180d0096c9065,0x282c0b0d0889266,0x5058321a058089267,0xb111649064,0x28240b0d0889266,0x50643614058089267,0x28240b0c8889266,0x60503a12058009267,0x60502e12068009267,0x180a009549065,0x281c0b0d0889266,0x5038321a058089267,0x281c0b0c8889266,0x50383614058089267,0x50383214058089267,0x60502212058009267,0x50381e1c068089267,0x282c0d078889266,0x28240d078889266,0xb101449064,0x180b1d88c9065,0x306e1c068009266,0x180b1b08c9065,0x307a12058009266,0x6060280d058009267,0x34180a0a8849066,0x30621a058009266,0x6060200d058009267,0x6040280d058009267,0x140b1808c9065,0x1a3d058809065,0x34720c050049066,0x346a0c050049066,0x34620c050049066,0x1a0c150849265]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,4] tails w3x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x1 : List ℕ := [0x100604880ba85,0x8082c004b465,0xe092b880ba45,0xc092d880b045,0xc082e004b265,0x200c1804084b266,0xe1204904b465,0x1c2a1704100ba46,0x206430140d8a08247,0x1c125b0a808ac46,0x200c1404084b266,0xe1314100ba45,0x206434330a0208247,0x1c323d090a08246,0x81214904b045,0xa092d88ca845,0x142c1c0490ca846,0xa1914108a645,0xc082e000aa65,0xc1704100aa65,0x18121404080aa66,0xe0827004b465,0x48182e1104080ba47,0x10302e0d8a08246,0x4810123b08808ac47,0xc1004104b265,0x18261104100ba46,0x40c8682a1d080208248,0x70c0503417078248048,0x3820201204084b247,0x20443433090208247,0x3844321d090a08247,0x1c322e0a0a08246,0x1c221a04904a446,0x18201704900aa46,0xc1004100aa65,0x80928080ba45,0x101c380e8a08246,0x40c8383418080208248,0x80e14104b045,0x1022340d8a08246,0x4070543418080208248,0x38645c12080208247,0x10223d090a08246,0x102238090a08246,0xe0e14904a845,0xa082d88ca045,0x142c1b0410ca046,0x819149089e45,0x14241c0490ca046,0x20202c1404084a247,0x815141089e45,0x18101c04880a266,0xc1704100a265,0xc1304100a265,0xc0f04100a265,0xe0a04904b465,0x182e0d04100ba46,0x101a181d8a08246,0x4898121b06808ac47,0xe0d04908ac65,0x1c2a0b04100ba46,0x38501a190d8a08247,0x2054141a0c0a08247,0x6018121204084b247,0x38342a140d8a08247,0x3834321d090a08247,0x181a19190a08246,0x10181a04904a446,0x102c0b04108aa46,0xe0d04904a465,0x1c220b04100ba46,0x203022190d8a08247,0x28341c1a0c0a08247,0x2020181004084b247,0x203022150d8a08247,0x70c8543a10050208248,0x40c8543010050208248,0x6810221d090a08247,0x30343211090a08247,0x141e0a04108aa46,0x20441c0c0d8a08247,0x3034301a070a08247,0x40c8443010050208248,0x3854181a070a08247,0x70a8601c10050208248,0x68440c11090a08247,0x1c181d041049c46,0x3820141604084a247,0x5010121404084a247,0xe0c049049c65,0x181a0b04100ba46,0x601c1a190d8a08247,0x6810141b0c0a08247,0x80826084b245,0x20342a0c0d8a08247,0x70a864340c050208248,0x68540a0a0c0a08247,0x344e1d090a08246,0x344818090a08246,0x18180b04100aa46,0x2034220c0d8a08247,0x708864360c050208248,0x2834220a0c0a08247,0x40a844340c050208248,0x70a8641c0c050208248,0x181a31090a08246,0x6810181d070a08247,0x3034320c070a08247,0x68540c0c070a08247,0xc0825084a245,0x2c0a0a1d0a48446,0xd0506c0c17050248448,0x18160a1c8a48446,0x505048340d058248448,0xa0901c2c0d058248448,0x6810140b090a48447,0xb0506c0e11050248448,0xa0b0181c0d058248448,0xa090181c0d058248448,0x1c1a0a178a48446,0xc03034141b068208248,0x3034720c050208247,0x6890260c050208247,0x2834620c050208247,0x101a0c150a48246]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,3] tails w3x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x2 : List ℕ := [0x24080803000ba86,0x123802880ba65,0xe281b880ba45,0xc281d084b245,0xa3c04888b265,0xc3804084b265,0xe3304080ba65,0x1c6a1704080ba46,0x2466051e8e04046,0x20681a03084b246,0xc3404084b265,0x102719880ba45,0x206e071e8d44046,0x9020200c1d098e04048,0x10261a084b245,0x10251d888aa45,0x4058121c02088aa47,0x10271b880aa45,0x103c02088aa65,0x103803080aa65,0x103403080aa65,0x123002080ba65,0x24720618000ba46,0x245e041e8e04046,0x20601c02084b246,0xc3004084b265,0x18661104080ba46,0x48cc3010020f44047,0x48d43a0f030e04047,0x1c601204084b246,0x1860081e8d44046,0x30c03818048d44047,0x246004198e04046,0x205e1c02088aa46,0x205e1602088aa46,0x103003080aa65,0x82918080ba45,0x186e091e8c44046,0x244c3b088e04046,0x82818084b245,0x1866081e8c44046,0x30dc3a14048c44047,0x246605188e04046,0x9020200c1d080d44048,0x247005180d44046,0xc2818080aa45,0xa281d084a245,0x206c1a03084a246,0xe281b084a245,0x20641c02084a246,0x106c1404084a246,0x102419084a245,0x103c02084a265,0x242e0803080a266,0x260614080a265,0x241e0803080a266,0x180912080ba65,0x246e0c02080ba46,0x3012241e8dc4046,0x28123b03088b246,0x180614084b265,0x24660c02080ba46,0x48e4260c030f44047,0x609810360c048e04048,0x2c260812888b246,0x2c10271e8d44046,0x80c024340b030d44048,0x301224198e04046,0x2c103c03880aa46,0x30300913080aa46,0x180813080aa65,0x482c200802080ba47,0x9068641010030f44048,0x581c601b048e04047,0x2c1e0812888b246,0x40c42a0b030f44047,0x14080682c0b048944648,0x5078540e0c048e04048,0x808024380d030d44048,0x40e0220b030d44047,0x30200913080aa46,0x3012251e8c44046,0x6818701b048c04047,0x2c1225188e04046,0x70a814360c048c04048,0x20e02a0b048c04047,0x301224180d44046,0x30123d02880a246,0x2c2e0813080a246,0x2c260813080a246,0x160913080a265,0x30122b02080ba46,0x2472061d8b04046,0x18523c0b8b44046,0x102416084b245,0x1c66091d8b04046,0x90b8203a14030b44048,0x1868091b8b44046,0x207807198b44046,0x207006198b44046,0x122515088aa45,0x2462061d8b04046,0x80603809128b44047,0x1860081b8b44046,0x8080243813030b44048,0x40c02e13030b44047,0x206006198b44046,0x244c3c080b44046,0x186e09180b44046,0x186608180b44046,0x102615084a245,0x3012261e0b44046,0x8058243818030b44048,0x2c10271b8b44046,0x9060203813030b44048,0x40e01613030b44047,0x301026198b44046,0x9060203a0f030b44048,0x6060122f030b44047,0x6050122f030b44047,0x301225180b44046,0x10523a060ac4046,0x247204160ac4046,0x246a04160ac4046,0x246204160ac4046,0x341224160ac4046]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,2] tails w3x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x3 : List ℕ := [0x80903080ba85,0x101903104b465,0x242e1802100ba46,0x12072d888ac45,0x10101a0288cae66,0x101802904b265,0x18120419004b466,0x64101203104b446,0x2024181e8908246,0x24261d02108ac46,0x101403104b265,0x100729880ba45,0x2024390d89c8246,0x80905834190a81c8248,0x121312108ac45,0x12072d084a445,0x202e1c03900aa46,0x121812104a445,0x20081a02888a666,0x101603108aa65,0x101403100aa65,0x101102904b465,0x3020300417004b447,0x80c8682c1c0801c8248,0x24221d02908ac46,0x101002904b265,0x44101402904b446,0x405022190e0908247,0x80b05034190881c8248,0x20280e03104b246,0x4038281c1a81c8247,0x90f032090881c8247,0x98d810100c8108447,0x24221a03104a446,0x60101002900aa46,0x100e03108aa65,0x121012100ba45,0x4038342f0c01c8247,0x202c3c0889c8246,0x121112908ac45,0x20280e1d89c8246,0x40482c1c0889c8247,0x242e35070908446,0x90704834140801c8248,0x9098582a10070108448,0x24221002104a446,0x1810071d0849c46,0x242e1c03900a246,0x203019031049c46,0x3024261c03880a247,0x5c101303900a246,0x1214121049c45,0x12042d0089e65,0x2e0902900a265,0x101202904a265,0x100e03104a265,0x100d02904b465,0x20300d02904b446,0x2014181e8908246,0x24161d02108ac46,0x120d03908ac65,0x20280d02904b446,0x484c2c0d0e0908447,0x5824261c0c8908447,0x242a0b02108ac46,0x3412141e0908246,0x80c0503a15050108248,0x201a151b8988046,0x24181d02104a446,0x34300802104a446,0x120b0310ca465,0x30220902904b446,0x4864160f0e0908447,0x58241e1c0c8908447,0x24220b02108ac46,0x483c2a0a0e8908447,0x80705834150601c8248,0x58242a110b0908447,0x484c7610050108447,0x484c6c11050108447,0x24220c02104a446,0x2018111e0908246,0x6020301d070908247,0x4834220f0c0988047,0x6020281d070908247,0x58242a17070908447,0x68242a13080988047,0x201a1a031049c46,0x20300d031049c46,0x20280d031049c46,0x120b031089c65,0x24180b02100ba46,0x4030300d0e0908247,0x5020181c0c89c8247,0x20180a03104b246,0x6020240d0e0908247,0x80a0603a0d050108248,0x3452130b0948446,0x50201a1b0a09c8247,0x6864100a098948447,0x20160a02108aa46,0x4030200d0e0908247,0x808060340d050108248,0x90c844300b050148448,0x80a0403a0d050108248,0x90985c200d050108448,0x6844100a098948447,0x28501c0889c8246,0x58241a19070948447,0x201a35078948446,0x20180a02104a246,0x34120b1e0908446,0xb0485c360d050108448,0x58241a19150148447,0xd0586c1012058108448,0xb0b820260d050108448,0x20140d198948446,0xb0483c360d050108448,0x90585c200d050108448,0xb07820260d050108448,0x2c120d170948446,0xc04034141b0501c8248,0x50a0320d0601c8247,0x4828640d0601c8247,0x50a01e0d0601c8247,0x20140d160948246]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,1] tails w3x3=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x4 : List ℕ := [0x110fa83,0x1700110fa64,0x17101748864,0x12e0e08864,0x2001e018f265,0x1700118f264,0x1200910fa64,0x824011b8748866,0x2e340e08c8865,0x25c098608865,0x1200918f264,0x141096c8864,0x301d198808865,0x2e3c0a08c8865,0x13101608864,0x12e8d08864,0x46e1d018508866,0x17119508864,0x2d018ea64,0x1601118ea64,0x1201118ea64,0x1000110fa64,0x42c02180748866,0x201c1b08c8865,0x25b080608865,0x1000118f264,0x82801178748866,0x5c280f0e08c8866,0x40281c0b08c8866,0x4320885c8866,0x201d198808865,0x40301d098808866,0x282f0b88c8865,0x8601c0004c8866,0x1e17019508865,0xe01118ea64,0x10101748864,0x2e1d188808865,0x2e3d088808865,0x820031705c8866,0x20330e8808865,0x5c261d088808866,0x5c2a18080808866,0x203d098808865,0x2638080808865,0xf119508864,0x22e8bc8864,0x45a0b83c8865,0x42e001c8408866,0x45d0a03c8865,0x2360a8408866,0x141193c8864,0x2001e014e265,0x1700114e264,0x1200914e264,0x1000114e264,0xb00110fa64,0x1616011748865,0x181c1b88c8865,0xc18001d05c8866,0xb00118f264,0x1812009748865,0x502e0b0e08c8866,0x605034170c8048867,0x18120195c8865,0x181d198808865,0x584c38150c8088867,0x605024170c8048867,0x2c063d008508866,0x2e0b019508865,0xc00118ea64,0x200b001748865,0x302e0f0e08c8866,0x60603417070048867,0x200d0015c8865,0x50160f0e08c8866,0x60603a12070048867,0x606024110c8048867,0x60503a12070048867,0x605024110c8048867,0x160f019508865,0x161c1808c8865,0x60403417070048867,0x60602217070048867,0x60403a12070048867,0x60602212070048867,0x60502212070048867,0xc16001d8408866,0x2e0d001408865,0x1615001408865,0xb00114e264,0x140c009748865,0x2c2e0d0e0888866,0x60603417050048867,0x1a0a0115c8865,0x2c260d0e0888866,0x585c2a1d050088867,0x60602417068048867,0x584c2a1d050088867,0x2c2e0a0a8888866,0xb119508864,0x2c1e0d0e0888866,0x585c3610050088867,0x60602217050048867,0x584c3610050088867,0x585c2a10050088867,0x2c1e0a0a8888866,0x6040221d050048867,0x30300a088848866,0x30280a088848866,0x1a0a009408865,0x180a1d8848e65,0x34701a058008c66,0x341617160008e66,0x34661b060008c66,0x6854320c058008c67,0x1a0a1a0848e65,0x347a0e058008c66,0x6844320c058008c67,0x6854220c058008c67,0x34180b078808e66,0x183d058808865,0x30700d050048866,0x30680d050048866,0x30600d050048866,0x180d150848c65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,0] tails w3x4=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([3,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k3x0
  · exact check_sound _ _ _ k3x1
  · exact check_sound _ _ _ k3x2
  · exact check_sound _ _ _ k3x3
  · exact check_sound _ _ _ k3x4
private def w4x0 : List ℕ := [0x4900fa83,0x92b008f664,0x82b0f08664,0x82e0d88664,0x92d800f064,0x101804084f265,0x100919808f665,0x202816048f08666,0x5c78120d8208666,0x20281c048d88666,0x121504888ec65,0x1009190f08665,0x28360e0a48665,0x2e3c090a08665,0x12081a8dc8065,0x92e0c88664,0x2e1c049488665,0x19141488264,0x92d004e864,0x1804100e664,0x12081a000ea65,0x927008f664,0x202c10048f08666,0x201c1b0a48665,0x20201c048d88666,0x121104888ec65,0x202410048f08666,0x60240e0d0a48266,0x4038140b0a48666,0x241c12040e08266,0x24300e0a48665,0x5c1e1c090a08666,0x2e2f090a08665,0x201c049488665,0x2218041488265,0x1104904e464,0x8278f08664,0x2c1c180a48665,0x20361d8208665,0x111495c8064,0x3c78140e8208666,0x603414070a48266,0x2416180a48665,0x1e3c0a0a08665,0x1e370a0a08665,0x101494c8064,0x82e0bc8664,0x105c0b03c8665,0x18141388264,0x105c0a03c8665,0x243014040b88266,0x10091a0b88265,0x92d800e064,0x1904908de64,0x10091a808de65,0x1004900e264,0xa04908f664,0x202c0c048f08666,0x2e3c150208665,0x20181c048d88666,0xd04900ee64,0x20280a048f08666,0x34321a190208266,0x5c7814050208666,0x201a15048dc8066,0x2c261c190208666,0x2c2e1c090a08666,0x1617190a08665,0x161c049488665,0x300c0494c8065,0xc04100e664,0x20200a048f08666,0x8860340a0d8208267,0x2c201c0b0a08666,0x220c0495c8065,0x34221a190208266,0xc054340e050208267,0x606a0e050208266,0x2c1e1c090a08666,0x343211090a08266,0x18110494c8065,0x1e3c160208665,0x2c2c1c080a08666,0x1616180a08665,0x784c3810060208667,0x447214050208266,0x160f190a08665,0x105c0603c8665,0x241a19048c08066,0x341213048c08066,0xd04908de64,0x20180a048f08666,0x34301a150208266,0x281a1a0c0a08266,0x180b041588665,0x342a1a150208266,0x585c3814050208667,0x342a0a0c0a08266,0x1a3a090a08265,0x1a39090a08265,0xb141488664,0x34221a150208266,0x585c3810050208667,0x34220a0c0a08266,0x584c3810050208667,0x605c260f050208667,0x1a31090a08265,0x301a1a070a08266,0x34320c070a08266,0x342a0c070a08266,0x8260bc8664,0x143b158248465,0x5058360d058248467,0x160a1c8a48465,0x5048360d058248467,0x50482c0d058248467,0x281a0b090a48466,0x5038360d058248467,0x50581c0d058248467,0x50481c0d058248467,0x1a0a178a48465,0x30141a068a08266,0x34720c050208266,0x346a0c050208266,0x34620c050208266,0x1a0c150a48265]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,3] tails w4x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x1 : List ℕ := [0x404084f484,0xe091b800fa65,0xc081b0f08665,0x8081d0e08265,0xc081d004f265,0xc1804084f265,0xe0919800fa65,0x1c2a17040f48066,0x1c12350e8dc4066,0x1c2a1d040dc8066,0xc1404084f265,0xc09190f08665,0x1c30091e8cc4066,0x1c103d0a8dc4066,0xc091a0d88665,0xe091d0c88265,0x1c301d040cc8066,0x8091c0c88265,0xc081e000ea65,0xc1704080ea65,0xc081a000ea65,0xe0918000fa65,0x182e11040f48066,0x1c22091e8dc4066,0x1c221d040dc8066,0xe1004084f265,0x182611040f48066,0x38442e13040f44067,0x38443a14048dc4067,0x1c2215048dc8066,0x1820091e8d44066,0x3040301d048d44067,0x1c12300c0cc4066,0x1c221d040cc8066,0x1c2018048cc8066,0xc1004080ea65,0xc08178f08665,0x1812390e8c04066,0x18123d088dc4066,0xc08180d88665,0x1c12350e8c04066,0x38247a170a8404067,0x1c2a091b8c04066,0x1c123d080cc4066,0x1c12370a8c04066,0xc08178c88665,0xe081d0b88265,0x10123d0b8408066,0xe081c0b88265,0x1c123d0a8408066,0x1812390a8408066,0xe091a0b88265,0xc091e000e265,0xc1704880e265,0xc0919800e265,0xc1004880e265,0xe0915800fa65,0x182e0d040f48066,0x1c18091e8dc4066,0x1c1a1d040dc8066,0x180604084f265,0x1c2a0b040f48066,0x3860280b048f44067,0x38343a14048dc4067,0x1c2a0c048dc8066,0x1818091e8d44066,0x3030301d048d44067,0x1c122b0c0cc4066,0x1c181d040cc8066,0x1c300c048cc8066,0xc0c04080ea65,0x1c220b040f48066,0x3060220b048f44067,0x3844181d048dc4067,0x1c220c048dc8066,0x3844280b048f44067,0x60b870240e058204668,0x38541810048dc4067,0x3830201d048cc4067,0x3060200d048cc4067,0x1c1811048cc8066,0x1816091e8c44066,0x305c181d048c44067,0x1c1a091b8c04066,0x302c3a14048c44067,0x38602a0b048c04067,0x1c122b0a8c04066,0x4818121d068408067,0x181a19048c08066,0x181a15048c08066,0xc0b04880e265,0x14180a048f08666,0x1c30081e8ac4066,0x1c123d0c0ac4066,0xa09160d88665,0x1c2a081e8ac4066,0x38603a14048ac4067,0x1c12350c0ac4066,0x1c103a0a8ac4066,0x1c30081a8ac4066,0xc08158c88665,0x1c22081e8ac4066,0x38603410048ac4067,0x1c22091c0ac4066,0x38443a14048ac4067,0x38442818048ac4067,0x1c22081a8ac4066,0x1c103d088ac4066,0x1c3009188ac4066,0x1c2809188ac4066,0xa08160bc8665,0x1c1a081e8ac4066,0x38303a19048ac4067,0x1c18091c0ac4066,0x38303a14048ac4067,0x38602a0c048ac4067,0x1c18081a8ac4066,0x38303410048ac4067,0x3860220c048ac4067,0x38442a0c048ac4067,0x1c1809188ac4066,0x10123a060a84266,0x1c3209160a84266,0x101235060a84266,0x102209160a84266,0x101a09160a84266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,2] tails w4x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x2 : List ℕ := [0x903080fa84,0x10041c004f465,0x12071b8f48065,0x12051e8e08065,0x10051d00cee65,0x121903888ec65,0x10100709004f466,0x243013020f48066,0x38240e150e8dc4067,0x24261d028e08066,0x1c12070a800ee66,0x1c1007098f48066,0x30240e180e8cc4067,0x38200e1d0b8d44067,0x1005190dc8665,0x10061e8d48065,0x64121a030c88266,0x12061b0d08665,0x10041d008e665,0x12170308ce465,0x1c12070a804e466,0x100717004f465,0x242e07188748066,0x2422061e8dc4066,0x241e1d020e08066,0x121103880ee65,0x242013020f48066,0x40602411028e84267,0x40483410038e44267,0x242a0f030e08066,0x38240e100e8cc4067,0x40643411030c84267,0x240e30098e04066,0x40101d028d48066,0x401218038d48066,0x100e02088e665,0x1207180f48065,0x2432061e8c04066,0x240c3b080e04066,0x1006170dc8665,0x2426071e8c04066,0x40503416020c44267,0x242604180e04066,0x240c3d080d44066,0x240e37080d44066,0x141005078d08666,0x12041e8c08065,0x20301a030b88266,0x10051b0c08665,0x38200e1a0a0388267,0x5c1213038c48066,0x141205090c08666,0x12041d008de65,0x101803884dc65,0x1c10070a004dc66,0x101003884dc65,0x1c100705004f466,0x24300b020f48066,0x3412061e8dc4066,0x24161d028e08066,0x120d02088ec65,0x24260c020f48066,0x484c320c030f44067,0x4854161d030e04067,0x242a0b030e08066,0x2418071e8cc4066,0x40601a1a020c84267,0x38240e0b098e04067,0x30101d028d48066,0x241818030d48066,0x1a0903884e465,0x24200b020f48066,0x4844300b030f44067,0x48343a0f030e04067,0x241e0d030e08066,0x484c220c030f44067,0x8070683015060104268,0x4844260b030e04067,0x48303a0f038d44067,0x48302e11030d44067,0x241810030d48066,0x2c12071e8c44066,0x6020301a020b84267,0x241604180e04066,0x6020281a020b84267,0x484c2e0c030c44067,0x38240e0b080d44067,0x24181d028c48066,0x2c1217038c48066,0x2c1213038c48066,0x180803884dc65,0x24180b020f48066,0x242e041e8b04066,0x240e3d0c0ac4066,0x1207158e08065,0x2426041e8b04066,0x40603415038a84267,0x200e350c0a84266,0x200e3a0a8ac4066,0x2432071a0a84266,0x1206160d48065,0x2422051e8b04066,0xc0203410020a84267,0x20200e110c0a84267,0x8820281d038a84267,0x485c2014030b44067,0x2422071a0a84266,0x38200e1d088ac4067,0x203004188a84266,0x38200e14088a84267,0x1c1006058c48066,0x2418071d0a84266,0x402c3818030a84667,0x201a071c0a84266,0x60203813030a84667,0x484c320b020a84467,0x3412071a0a84266,0x4040161c030a84667,0x485c1e0d020a84467,0x484c220b020a84467,0x301004188a84266,0x24083b058a84466,0x243204158a84466,0x242a04158a84466,0x242204158a84466,0x341204160a84266]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,1] tails w4x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x3 : List ℕ := [0x2108f683,0x42c004f464,0x42c0e88264,0x62e0d88664,0x72d808ec64,0x1603108f264,0x729004f464,0x183013020f48066,0x241c1b89c8665,0x241a031648265,0x120210cee64,0x7290e88264,0x4878170d8188666,0x506e1d0b0148666,0x12139648264,0x52e0d08664,0x10321a028d08266,0x16131508664,0x62e00ce464,0x170290ce464,0xa1202888ea65,0x727004f464,0x182e07188748066,0x5878100d0188666,0x1c1a029608265,0x1102100ee64,0x182013020f48066,0x402e130e8908066,0x442a1d0b8988066,0x1e13039608065,0x50780f0e8148666,0x547a18080188066,0x242e0b8988665,0x10221a028d08266,0x182e10038d48066,0xe02908e664,0x7270e88264,0x4078160d0148666,0x2c3c080988665,0x10121648264,0x281c178908665,0x54321d080988066,0x20340b0948665,0x485e1b080188666,0x2838078948665,0xe139508264,0x52e0c08664,0x102c1a030c48266,0x181293c8664,0x241a029448265,0x3215031408065,0x12131408664,0x62d808dc64,0x1803104dc64,0x1302908dc64,0x527004e264,0xc02104f464,0x18300b020f48066,0x30301c1b0148666,0x141a031648265,0xd02108ec64,0x18260c020f48066,0x342a1d1b8188066,0x34261d0c0988066,0x280a0295c8665,0x283c158148665,0x34301d098988066,0x1817190948665,0x101a1a028d08266,0x2c0b031508665,0xb0310ce464,0x1c200b020f48066,0x34321d180188066,0x34221d0b8988066,0x140e0315c8665,0x342a1d180188066,0x985c36100601c8067,0x2c2a110c0988066,0x88543413058188067,0x302219098988066,0x1e0a031508665,0x203c150148665,0x34321d080988066,0x1818178948665,0x342a1d080988066,0x343215080988066,0x1814178948665,0x141a029448265,0x2c0a031408665,0x1412031408665,0xb02908dc64,0x101a0c028e88266,0x282c1c158188666,0x143c0b8988665,0x180a039648265,0x28241c158188666,0xc0343412050108267,0x30280a0b8948666,0x2c141c0a0988666,0x30300b090948666,0x1a0a039508265,0x281c1c158188666,0x60603411050108267,0x30200a0b8948666,0x60503411050108267,0x8864260c058188067,0x30200b090948666,0x30141c078988666,0x1838078948665,0x1834078948665,0x180a021448265,0x1a3b150148465,0x585c360d050108467,0x1a0b1b0908465,0x584c360d050108467,0x585c260d050108467,0x140b1a8908465,0x583c360d050108467,0x585c1e0d050108467,0x584c1e0d050108467,0x2c1a0f150108466,0x30161d068988066,0x34700c058188066,0x346a0c058188066,0x34620c058188066,0x160d150988465]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,0] tails w4x3=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([4,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k4x0
  · exact check_sound _ _ _ k4x1
  · exact check_sound _ _ _ k4x2
  · exact check_sound _ _ _ k4x3
private def w5x0 : List ℕ := [0x48893683,0x81c068c284,0x91b8f48084,0x81d0e08284,0x81d060c284,0x19040e0c284,0x819068c284,0x3009198748085,0x12350e8dc4085,0x123d0a85c8085,0x819060c284,0x1d240cc4084,0x30091e8cc4085,0x123d0c0cc4085,0x9198e08084,0x103a1a8484285,0x301d040cc8085,0x81c8c88284,0x91d048c284,0x18048c8c284,0x4081a000e665,0x817068c284,0x1237088748085,0x22091e8dc4085,0x123d0885c8085,0xe040e0c284,0x1235080748085,0x246e15080744086,0x247a150885c4086,0x2215048dc8085,0x20091e8cc4085,0x60201d048cc4086,0x12300c0cc4085,0x221d040cc8085,0x2018048cc8085,0x11048c8c284,0x9180f48084,0x123d1b8404085,0x123d0b8c04085,0x9188dc8084,0x12350e8c04085,0x247a170a8404086,0x2a091b8c04085,0x123d0a8c04085,0x12370a8c04085,0x9180cc8084,0x81d0b88284,0x123d0b8408085,0x81c0b88284,0x123d0a8408085,0x1239098408085,0x8190c48284,0x81d038c284,0x18040b8c284,0x81a038c284,0x11040b8c284,0xd040e8c284,0x3009158748085,0x18091e8dc4085,0x123d0685c8085,0xa040e0c284,0x1233060748085,0x303013048f44086,0x247a150605c4086,0x2a0c048dc8085,0x18091e8cc4085,0x30301d048cc4086,0x18091c0cc4085,0x181d040cc8085,0x300c048cc8085,0xd048c8c284,0x1231058748085,0x60220b048f44086,0x44181d048dc4086,0x220c048dc8085,0x302013048f44086,0xc0403a15058244087,0x541810048dc4086,0x30201d048cc4086,0x60200d048cc4086,0x1810048cc8085,0x1a091e8c04085,0x247a17068404086,0x1a091b8c04085,0x247a13068404086,0x602a0b048c04086,0x18091a8c04085,0x123d068408085,0x1237068408085,0x1a15048c08085,0xc040b8c284,0x1809158748085,0x30091e8ac4085,0x123d0c0ac4085,0xd148dc8084,0x12350d0ac4085,0x603a14048ac4086,0x12350c0ac4085,0x103d0a8ac4085,0x30081a8ac4085,0x9160cc8084,0x22091e8ac4085,0x44301d048ac4086,0x22091c0ac4085,0x443a14048ac4086,0x602811048ac4086,0x22081a8ac4085,0x123d080ac4085,0x3009188ac4085,0x1235080ac4085,0x9168c08084,0x18091e8ac4085,0x60181d048ac4086,0x18091c0ac4085,0x303a14048ac4086,0x602a0c048ac4086,0x18081a8ac4085,0x44181d048ac4086,0x60220c048ac4086,0x442a0c048ac4086,0x1809188ac4085,0x123a060a84285,0x3209160a84285,0x2808168a84285,0x2209160a84285,0x1a09160a84285]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,2] tails w5x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x1 : List ℕ := [0x8020053484,0x12070b874c085,0x12070b8f48085,0x8090d8d88485,0x10060e058c685,0x10040c860c285,0x120709874c085,0x240c18098748086,0x240e150e8dc4086,0x20081a090608286,0x100409060c285,0xe09098f48085,0x240e180e8cc4086,0x240c1d0c0cc4086,0xe090a8dc8085,0x8080d8cc8485,0x10121b0b04c8486,0x8090c0c88285,0x12060e048c685,0xe080c04cc085,0xe080a848c285,0xe0908074c085,0x240c17088748086,0x240e110e8dc4086,0x20081a070608286,0x100407060c285,0x240c15080748086,0x481c2e15080744087,0x40103412070604287,0x101211098588486,0x240e100e8cc4086,0x481c3a100c04c4087,0x24080e0b0cc4486,0x1c101a088488286,0x2408160704c8486,0xe0908848c285,0xe09080f48085,0x1c121d1b8404086,0x240e1d0b8c04086,0x1207088dc8085,0x1c12150e8c04086,0x481c3a170a8404087,0x1012130b0b84486,0x240c1d0a8c04086,0x101216098b84486,0x1207080cc8085,0xa090d8b88485,0x14121b0b0388486,0x10070c0b88285,0x14121b098388486,0x1412170a8388486,0xe080a0b88285,0xc080e03cc685,0xe090c840c085,0xe090a840c085,0x100708838c285,0x120705874c085,0x240e18058748086,0x240e0d0e8dc4086,0x20081a050608286,0x12070685cc085,0x1c1215058748086,0x282432130506c4487,0x48103613068584487,0x1c12150685c8086,0x240e0c0e8cc4086,0x38243a180604c4087,0x240e0b0c0cc4086,0x200e1a068488286,0x240e180604c8086,0xe090604cc085,0x240e11058748086,0x2024320f0506c4487,0x2024360f068584487,0x240e110685c8086,0x20241e150506c4487,0x90387426180882c0088,0x28241c13068584487,0x2024360e0504c4487,0x28241c190504c4487,0x240e110604c8086,0x18120d0e8c04086,0x38243a17068404087,0x240e0d0b8c04086,0x48183a13068404087,0x20242c15058384487,0x240e0b0a8c04086,0x200e1a060388286,0x1c1217068408086,0x1c1213068408086,0xe0906840c085,0x240e0c058748086,0x240e180e8ac4086,0x240e1d0c0ac4086,0xc09068dc8085,0x1c10150e8ac4086,0x38243a150c02c4087,0x200e140c8a84286,0x200e1d0a8ac4086,0x240e180a0a84286,0x1207060cc8085,0x1c12110e8ac4086,0x481c3a180882c4087,0x200e110c0a84286,0x38203a150882c4087,0x20241e19098284487,0x1c12110a0a84286,0x1c121d088ac4086,0x200e18088a84286,0x200e14088a84286,0x1206068c08085,0x1c120c0d0a84286,0x481c3a180602c4087,0x200e0d0c0a84286,0x481c3a150602c4087,0x481c30150602c4087,0x1c100d0a0a84286,0x481c3a110602c4087,0x481c30110602c4087,0x481c2a110602c4087,0x200e0c088a84286,0x240e1d060ac4086,0x1c1218060ac4086,0x240e15060ac4086,0x1c1211060ac4086,0x24080d058a84486]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,1] tails w5x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w5x2 : List ℕ := [0x20853483,0x41c068c284,0x71b8f48084,0x71e8dc8084,0x41d060c284,0x19028e0c284,0x719068c284,0x8360986c8485,0x26041d8d84485,0x2a1b038d88485,0x12020e0c284,0x7198f48084,0x2c041d8d44485,0x83b0b0cc4485,0x71a8dc8084,0x71e8cc8084,0x83b0b04c8485,0x71c0cc8084,0x71d048c284,0x19038c8c284,0x71a848c284,0x717068c284,0x32051786c8485,0x83b170584485,0x83b070588485,0xe020e0c284,0x26041706c8485,0x1c6e15080744086,0x442a1d030dc4086,0x2213028d88485,0x1c051d8cc4485,0x1c7a100c04c4086,0x82e0b0cc4485,0x83b0704c8485,0x320e028cc8485,0x11038c8c284,0x7180f48084,0xa3b1b0384485,0xa3b0c8b84485,0x7188dc8084,0x26051d8b84485,0x543a19030c04086,0x26041b0b84485,0x83b098b84485,0x836098b84485,0x7180cc8084,0x71e8c08084,0xa3b0b0388485,0xe390b8408085,0x261b030b88485,0x2e15020b88485,0x71a8c08084,0x71d038c284,0x18038b8c284,0x14038b8c284,0x11030b8c284,0xc020e8c284,0xa390506c8485,0x16051d8e44485,0x1a1b038d88485,0xa020e0c284,0x26041506c8485,0x602a0b030f44086,0x342a1d030dc4086,0x260d020d88485,0x14041d8cc4485,0x601a1d030cc4086,0x1a041b0cc4485,0x83b0504c8485,0x1416020cc8485,0xd038c8c284,0x82f0506c8485,0x44300b030f44086,0x34221d030dc4086,0x1a11028d88485,0x442a0b030f44086,0xa8603a10058184087,0x442a0b038dc4086,0x44181d030cc4086,0x60220b038cc4086,0x140e020cc8485,0x1a041d8bc4485,0x343a19030c04086,0x16041b0b84485,0x54161d038c04086,0x5c2a0d038c04086,0x1604198b84485,0x161b030b88485,0x1617020b88485,0x2a0b028b88485,0xc038b8c284,0x1a06158748085,0xa390d8a84485,0xa3b0c8a84485,0x6168dc8084,0x26041d8a84485,0x5c261d038b44086,0x26051c8a84485,0x83b098a84485,0x3205198a84485,0x7160cc8084,0x82f0d8a84485,0x5c3a0f038b44086,0x1e061c8a84485,0x40261d038b44086,0x602a10038ac4086,0x1e041a8a84485,0x83b078a84485,0x3207178a84485,0x2a04178a84485,0x6168c08084,0x18071e8ac4085,0x601a1d038ac4086,0x1a071c0ac4085,0x54181d030ac4086,0x54300c038ac4086,0x18071a8ac4085,0x44181d038ac4086,0x343010038ac4086,0x541810038ac4086,0x1807188ac4085,0xe3d060ac4085,0xe38060ac4085,0x2a07160ac4085,0x2207160ac4085,0x1a04160a84285]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,0] tails w5x2=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([5,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
private def w6x0 : List ℕ := [0x406902a3,0x80c068c2a4,0x90b0ec84a4,0x90d8d884a4,0x80e058c6a4,0x80c860c2a4,0x809068c2a4,0x12160986c84a5,0x10140e0d846a5,0x121b0a85884a5,0x90a85cc0a4,0x9098ec84a4,0x10170e0c846a5,0x101c0b8c846a5,0x8090e082a4,0x1b1404c84a4,0x121b0b04c84a5,0x80c8c882a4,0x101c0984886a5,0x180484cc0a4,0x80a848c2a4,0x807068c2a4,0x12190786c84a5,0x10100e0d846a5,0x121b0705884a5,0x90885cc0a4,0x12130706c84a5,0x242e150807440a6,0x2038140805846a6,0x12150705884a5,0x100f0e0c846a5,0x20380f0b84846a6,0x100f0b8c846a5,0x121b0704c84a5,0x12160704c84a5,0x100484cc0a4,0x9070ec84a4,0x101c1b03c46a5,0x101c0b0bc46a5,0x8070e082a4,0x10140e0bc46a5,0x243a170a84040a6,0x10140b0bc46a5,0x101c0a0bc46a5,0x10160a0bc46a5,0x8088c882a4,0x90d8b884a4,0x121b0b03884a5,0x80c0b882a4,0x121b0983884a5,0x12130b03884a5,0x80a0b882a4,0x80e03cc6a4,0x90c840c0a4,0x90a840c0a4,0x808838c2a4,0x805068c2a4,0x12190506c84a5,0x100c0e0d846a5,0x121b0685884a5,0x805060c2a4,0x12130506c84a5,0x242a180587440a6,0x2038140605846a6,0x10120506082a5,0x100b0e0c846a5,0x2038170584846a6,0x100a0b8c846a5,0x121b0504c84a5,0x10180684882a5,0x806848c2a4,0x120f0506c84a5,0x2430110587440a6,0x20380f0605846a6,0x100e0506082a5,0x242a100587440a6,0x487426180882c00a7,0x242a100685c40a6,0x2038100584846a6,0x242e110604c40a6,0x10110684882a5,0x100c0e0bc46a5,0x2038160603c46a6,0x100c0b0bc46a5,0x2038120603c46a6,0x242e130684040a6,0x100a0a0bc46a5,0x121b0583884a5,0x10180603882a5,0x10140603882a5,0x806038c2a4,0x120b0506c84a5,0x12180e8ac40a5,0x101a0c0a842a5,0x9068d884a4,0x3a280a82c40a5,0x2038140b82846a6,0x12150c0ac40a5,0x2034150a02842a6,0x30090a8ac40a5,0x9050cc84a4,0x12110e8ac40a5,0x2038170802846a6,0x12110c0ac40a5,0x2038140782846a6,0x2028170802846a6,0x20090a8ac40a5,0x101a088a842a5,0x1218088ac40a5,0x1215080ac40a5,0x9058b884a4,0x120b0d8a844a5,0x2436190582844a6,0x120b0c8a844a5,0x2436150582844a6,0x2432150582844a6,0x120d098a844a5,0x24360e0582844a6,0x24320e0582844a6,0x242a0e0582844a6,0x120d078a844a5,0x101a068a842a5,0x3208060a842a5,0x1015060a842a5,0x2208060a842a5,0x120d060ac40a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,1] tails w6x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w6x1 : List ℕ := [0x206902a3,0x40b06cc4a4,0x40b0ec84a4,0x40d0e082a4,0x40d858c4a4,0x40c858c4a4,0x40986cc4a4,0x8160986c84a5,0xc140e0d846a5,0x81b0a85884a5,0x70a85cc0a4,0x4098ec84a4,0xc170e0c846a5,0xa1c0b8c846a5,0x4090e082a4,0x70d0c882a4,0xe1a0c04882a5,0x40c0c882a4,0x40d84cc4a4,0x70c04cc0a4,0x40904cc4a4,0x50706cc4a4,0x8190786c84a5,0xc100e0d846a5,0x81b0705884a5,0x70885cc0a4,0x8130706c84a5,0x182c140787046a6,0x1838140805846a6,0x8150705884a5,0xc0f0e0c846a5,0x18380f0b84846a6,0xc0f0b8c846a5,0x81b0704c84a5,0x8160704c84a5,0x70804cc0a4,0x5070ec84a4,0xc1c1b03c46a5,0xc1c0b0bc46a5,0x4070e082a4,0xc140e0bc46a5,0x1c3a170a84040a6,0xc140b0bc46a5,0xa1c0a0bc46a5,0xc160a0bc46a5,0x7088c882a4,0x70d0b882a4,0xe1a0c03882a5,0x70c0b882a4,0xe1a0a03882a5,0xa130b03884a5,0x70a0b882a4,0x50d838c4a4,0x70c840c0a4,0x70a840c0a4,0x507838c4a4,0x40506cc4a4,0xa190506c84a5,0xc0c0e0d846a5,0x81b0685884a5,0x406858c4a4,0x8130506c84a5,0x1828170507046a6,0x1438140605846a6,0xe150685c80a5,0xc0b0e0c846a5,0x1838170584846a6,0xe0b0c0cc40a5,0x81b0504c84a5,0xe180604c80a5,0x40504cc4a4,0x80f0506c84a5,0x142e100507046a6,0x18380f0605846a6,0xe110685c80a5,0x18280f0507046a6,0x387426180882c00a7,0x18280f0605846a6,0x1438100584846a6,0x182c100584846a6,0xe110604c80a5,0xa0c0e0bc46a5,0x1838160603c46a6,0xe0d0b8c040a5,0x1438120603c46a6,0x182c120603c46a6,0xe0b0a8c040a5,0x81b0583884a5,0xe170684080a5,0xe130684080a5,0x505838c4a4,0x80b0506c84a5,0xc170e0a846a5,0xe1a0c0a842a5,0x5068d884a4,0xc140e0a846a5,0x1c3a150c02c40a6,0xe150c0ac40a5,0xe1a0a0a842a5,0xe180a8ac40a5,0x4050cc84a4,0xc100e0a846a5,0x1c3a180882c40a6,0xe110c0ac40a5,0x1c3a150882c40a6,0x1828170802846a6,0xe100a8ac40a5,0xe1a088a842a5,0xe18088ac40a5,0xe15080ac40a5,0x4058b884a4,0xc0b0e0a846a5,0x1c34180602842a6,0xc0c0b8a846a5,0x1c34140602842a6,0x1c32140602842a6,0xc0b0a0a846a5,0x1c34110602842a6,0x1030110602842a6,0x1c22140602842a6,0xc0b080a846a5,0x81b058a844a5,0x819058a844a5,0x815058a844a5,0x80e058a844a5,0xe0d060ac40a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,0] tails w6x1=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([6,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
private def w7x0 : List ℕ := [0x6902a3,0x30b06cc4a4,0xc0e882a4,0x30d8d884a4,0x30d858c4a4,0x30c858c4a4,0x986cc4a4,0x6160986c84a5,0x2140e0d846a5,0x61b0a85884a5,0x30a858c4a4,0x3090e882a4,0x2170e0c846a5,0x1c0b8c846a5,0x3090e082a4,0xd8cc84a4,0x1b0b04c84a5,0x30b0cc84a4,0xd84cc4a4,0xb04cc4a4,0x904cc4a4,0x10706cc4a4,0x190786c84a5,0x4100e0d846a5,0x61b0705884a5,0x308858c4a4,0x130706c84a5,0xc24180706842a6,0xc34120706042a6,0x6150705884a5,0x20f0e0c846a5,0xc34180884842a6,0x40f0b8c846a5,0x1b0704c84a5,0x160704c84a5,0x704cc4a4,0x2070e882a4,0x41c1b03c46a5,0x41c0b0bc46a5,0x70e082a4,0x4140e0bc46a5,0xc34140c03842a6,0x4140b0bc46a5,0x1c0a0bc46a5,0x4160a0bc46a5,0x3088c882a4,0x10d8b884a4,0x21b0b03884a5,0x2170c83884a5,0x21b0983884a5,0x2130b03884a5,0x1098b884a4,0x10d838c4a4,0x10b838c4a4,0x109838c4a4,0x107838c4a4,0x10506cc4a4,0x2190506c84a5,0x20c0e0d846a5,0x21b0685884a5,0x306858c4a4,0x6130506c84a5,0xc30140506842a6,0xc34120506042a6,0x6130685884a5,0x40b0e0c846a5,0x34180684842a6,0x20a0b8c846a5,0x1b0504c84a5,0x190504c84a5,0x504cc4a4,0x60f0506c84a5,0x30110506842a6,0xc340e0506042a6,0x60f0685884a5,0xc28110506842a6,0x87024170802806a7,0xc24110506042a6,0x834110684842a6,0x81c180684842a6,0x60e0504c84a5,0xc0e0bc46a5,0xc34180603842a6,0x40c0b0bc46a5,0xc34140603842a6,0xc28190603842a6,0x20a0a0bc46a5,0x21b0583884a5,0x2190583884a5,0x6130583884a5,0x105838c4a4,0x60c0506882a5,0x4170e0a846a5,0x41c0b8a846a5,0x3050e082a4,0x2140e0a846a5,0xc34140c02842a6,0x2140b8a846a5,0x21c0a0a846a5,0x2170a0a846a5,0x2068c882a4,0x2100e0a846a5,0x834180882842a6,0x4100b8a846a5,0xc34140882842a6,0xc28180882842a6,0x20f0a0a846a5,0x21c080a846a5,0x217080a846a5,0x414078a846a5,0x3060b882a4,0x60b0d8a844a5,0xc36190582844a6,0x20b0c8a844a5,0xc36150582844a6,0x432150582844a6,0x20d098a844a5,0xc360e0582844a6,0x4320e0582844a6,0xc2a0e0582844a6,0x60d078a844a5,0x61d060ac40a5,0x618060ac40a5,0x615060ac40a5,0x611060ac40a5,0x60d060a842a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,0] tails w7x0=true := by
  apply assemble _ _ _ 24 6 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([7,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
theorem coverage : Coverage 7 5 := by
  intro a ha
  interval_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
end ToroidalSide52Packing.Fast.P7T5

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro R P T dis cases pairs triples
  rcases cases with ⟨pc,tc⟩|⟨pc,tc⟩|⟨pc,tc⟩
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P12T3.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P10T4.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P7T5.coverage R P T dis pc tc pairs triples
