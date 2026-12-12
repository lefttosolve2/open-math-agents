import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Place all maximal families with 0 to 2 triples on the board of side 52.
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

namespace ToroidalSide52Packing.Fast.P17T0
private def tails := parts 5 0
private def w0x0 : List ℕ := [0x251162]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,17] tails w0x0=true := by decide +kernel
private def w0x1 : List ℕ := [0x49901163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,16] tails w0x1=true := by decide +kernel
private def w0x2 : List ℕ := [0x8230101364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,15] tails w0x2=true := by decide +kernel
private def w0x3 : List ℕ := [0x1026040105345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,14] tails w0x3=true := by decide +kernel
private def w0x4 : List ℕ := [0x8130905344]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,13] tails w0x4=true := by decide +kernel
private def w0x5 : List ℕ := [0x8130909324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,12] tails w0x5=true := by decide +kernel
private def w0x6 : List ℕ := [0x8031109324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,11] tails w0x6=true := by decide +kernel
private def w0x7 : List ℕ := [0x803110d304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,10] tails w0x7=true := by decide +kernel
private def w0x8 : List ℕ := [0x3190d303]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x8 : check [0,8,9] tails w0x8=true := by decide +kernel
private def w0x9 : List ℕ := [0x49a0cd03]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x9 : check [0,9,8] tails w0x9=true := by decide +kernel
private def w0x10 : List ℕ := [0x604920c904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x10 : check [0,10,7] tails w0x10=true := by decide +kernel
private def w0x11 : List ℕ := [0x7049208b24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x11 : check [0,11,6] tails w0x11=true := by decide +kernel
private def w0x12 : List ℕ := [0x6148a08924]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x12 : check [0,12,5] tails w0x12=true := by decide +kernel
private def w0x13 : List ℕ := [0x6148a04944]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x13 : check [0,13,4] tails w0x13=true := by decide +kernel
private def w0x14 : List ℕ := [0xc29030204945]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x14 : check [0,14,3] tails w0x14=true := by decide +kernel
private def w0x15 : List ℕ := [0x7248200b64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x15 : check [0,15,2] tails w0x15=true := by decide +kernel
private def w0x16 : List ℕ := [0x39a00b63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x16 : check [0,16,1] tails w0x16=true := by decide +kernel
private def w0x17 : List ℕ := [0x190962]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x17 : check [0,17,0] tails w0x17=true := by decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 17) : ∀v∈tails,Evidence ([0,b,17-b]++v) := by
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
  · exact check_sound _ _ _ k0x13
  · exact check_sound _ _ _ k0x14
  · exact check_sound _ _ _ k0x15
  · exact check_sound _ _ _ k0x16
  · exact check_sound _ _ _ k0x17
private def w1x0 : List ℕ := [0x824d163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,16] tails w1x0=true := by decide +kernel
private def w1x1 : List ℕ := [0x9220041164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,15] tails w1x1=true := by decide +kernel
private def w1x2 : List ℕ := [0x1226018101165]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,14] tails w1x2=true := by decide +kernel
private def w1x3 : List ℕ := [0x200c08000105346]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,13] tails w1x3=true := by decide +kernel
private def w1x4 : List ℕ := [0x1000030905345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,12] tails w1x4=true := by decide +kernel
private def w1x5 : List ℕ := [0x1002030909325]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,11] tails w1x5=true := by decide +kernel
private def w1x6 : List ℕ := [0x31109324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,10] tails w1x6=true := by decide +kernel
private def w1x7 : List ℕ := [0x103110d104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x7 : check [1,7,9] tails w1x7=true := by decide +kernel
private def w1x8 : List ℕ := [0x3049210ae4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x8 : check [1,8,8] tails w1x8=true := by decide +kernel
private def w1x9 : List ℕ := [0x104920c904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x9 : check [1,9,7] tails w1x9=true := by decide +kernel
private def w1x10 : List ℕ := [0x1049208924]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x10 : check [1,10,6] tails w1x10=true := by decide +kernel
private def w1x11 : List ℕ := [0x803048a08d25]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x11 : check [1,11,5] tails w1x11=true := by decide +kernel
private def w1x12 : List ℕ := [0x800048a04d45]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x12 : check [1,12,4] tails w1x12=true := by decide +kernel
private def w1x13 : List ℕ := [0x101204000204d46]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x13 : check [1,13,3] tails w1x13=true := by decide +kernel
private def w1x14 : List ℕ := [0xc29010200965]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x14 : check [1,14,2] tails w1x14=true := by decide +kernel
private def w1x15 : List ℕ := [0x4248000d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x15 : check [1,15,1] tails w1x15=true := by decide +kernel
private def w1x16 : List ℕ := [0x101ccb63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x16 : check [1,16,0] tails w1x16=true := by decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 16) : ∀v∈tails,Evidence ([1,b,16-b]++v) := by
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
  · exact check_sound _ _ _ k1x12
  · exact check_sound _ _ _ k1x13
  · exact check_sound _ _ _ k1x14
  · exact check_sound _ _ _ k1x15
  · exact check_sound _ _ _ k1x16
private def w2x0 : List ℕ := [0xa09363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,15] tails w2x0=true := by decide +kernel
private def w2x1 : List ℕ := [0x8130005364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,14] tails w2x1=true := by decide +kernel
private def w2x2 : List ℕ := [0x1006000901365]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,13] tails w2x2=true := by decide +kernel
private def w2x3 : List ℕ := [0xc09018905145]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,12] tails w2x3=true := by decide +kernel
private def w2x4 : List ℕ := [0x6100905344]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,11] tails w2x4=true := by decide +kernel
private def w2x5 : List ℕ := [0x6100909324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,10] tails w2x5=true := by decide +kernel
private def w2x6 : List ℕ := [0x610090d304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x6 : check [2,6,9] tails w2x6=true := by decide +kernel
private def w2x7 : List ℕ := [0x41089910e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x7 : check [2,7,8] tails w2x7=true := by decide +kernel
private def w2x8 : List ℕ := [0x9110a108e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x8 : check [2,8,7] tails w2x8=true := by decide +kernel
private def w2x9 : List ℕ := [0x9110a0c904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x9 : check [2,9,6] tails w2x9=true := by decide +kernel
private def w2x10 : List ℕ := [0x9110a08924]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x10 : check [2,10,5] tails w2x10=true := by decide +kernel
private def w2x11 : List ℕ := [0x9110a04944]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x11 : check [2,11,4] tails w2x11=true := by decide +kernel
private def w2x12 : List ℕ := [0x1205000a04f45]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x12 : check [2,12,3] tails w2x12=true := by decide +kernel
private def w2x13 : List ℕ := [0xc09010a00965]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x13 : check [2,13,2] tails w2x13=true := by decide +kernel
private def w2x14 : List ℕ := [0x4148004d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x14 : check [2,14,1] tails w2x14=true := by decide +kernel
private def w2x15 : List ℕ := [0x908d63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x15 : check [2,15,0] tails w2x15=true := by decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 15) : ∀v∈tails,Evidence ([2,b,15-b]++v) := by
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
  · exact check_sound _ _ _ k2x11
  · exact check_sound _ _ _ k2x12
  · exact check_sound _ _ _ k2x13
  · exact check_sound _ _ _ k2x14
  · exact check_sound _ _ _ k2x15
private def w3x0 : List ℕ := [0x40809363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,14] tails w3x0=true := by decide +kernel
private def w3x1 : List ℕ := [0x8030009364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,13] tails w3x1=true := by decide +kernel
private def w3x2 : List ℕ := [0x6019101164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,12] tails w3x2=true := by decide +kernel
private def w3x3 : List ℕ := [0x6001105344]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,11] tails w3x3=true := by decide +kernel
private def w3x4 : List ℕ := [0x6001109324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,10] tails w3x4=true := by decide +kernel
private def w3x5 : List ℕ := [0x601910d104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x5 : check [3,5,9] tails w3x5=true := by decide +kernel
private def w3x6 : List ℕ := [0xe000109512e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x6 : check [3,6,8] tails w3x6=true := by decide +kernel
private def w3x7 : List ℕ := [0x1200018a14cc5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x7 : check [3,7,7] tails w3x7=true := by decide +kernel
private def w3x8 : List ℕ := [0x1200008a10ee5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x8 : check [3,8,6] tails w3x8=true := by decide +kernel
private def w3x9 : List ℕ := [0x900120cf04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x9 : check [3,9,5] tails w3x9=true := by decide +kernel
private def w3x10 : List ℕ := [0x9011208924]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x10 : check [3,10,4] tails w3x10=true := by decide +kernel
private def w3x11 : List ℕ := [0x9001204d44]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x11 : check [3,11,3] tails w3x11=true := by decide +kernel
private def w3x12 : List ℕ := [0x9001200f64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x12 : check [3,12,2] tails w3x12=true := by decide +kernel
private def w3x13 : List ℕ := [0x5048008f64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x13 : check [3,13,1] tails w3x13=true := by decide +kernel
private def w3x14 : List ℕ := [0x28808f63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x14 : check [3,14,0] tails w3x14=true := by decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 14) : ∀v∈tails,Evidence ([3,b,14-b]++v) := by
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
  · exact check_sound _ _ _ k3x10
  · exact check_sound _ _ _ k3x11
  · exact check_sound _ _ _ k3x12
  · exact check_sound _ _ _ k3x13
  · exact check_sound _ _ _ k3x14
private def w4x0 : List ℕ := [0x4804d163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,13] tails w4x0=true := by decide +kernel
private def w4x1 : List ℕ := [0x2004d163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,12] tails w4x1=true := by decide +kernel
private def w4x2 : List ℕ := [0x3080d343]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,11] tails w4x2=true := by decide +kernel
private def w4x3 : List ℕ := [0x3100d323]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,10] tails w4x3=true := by decide +kernel
private def w4x4 : List ℕ := [0x298cd103]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x4 : check [4,4,9] tails w4x4=true := by decide +kernel
private def w4x5 : List ℕ := [0x119112e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x5 : check [4,5,8] tails w4x5=true := by decide +kernel
private def w4x6 : List ℕ := [0x119552c3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x6 : check [4,6,7] tails w4x6=true := by decide +kernel
private def w4x7 : List ℕ := [0x9a14ec3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x7 : check [4,7,6] tails w4x7=true := by decide +kernel
private def w4x8 : List ℕ := [0x19a10ce3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x8 : check [4,8,5] tails w4x8=true := by decide +kernel
private def w4x9 : List ℕ := [0x4980cf03]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x9 : check [4,9,4] tails w4x9=true := by decide +kernel
private def w4x10 : List ℕ := [0x4908cb23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x10 : check [4,10,3] tails w4x10=true := by decide +kernel
private def w4x11 : List ℕ := [0x4888cb43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x11 : check [4,11,2] tails w4x11=true := by decide +kernel
private def w4x12 : List ℕ := [0x4808cb63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x12 : check [4,12,1] tails w4x12=true := by decide +kernel
private def w4x13 : List ℕ := [0x3808cb63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x13 : check [4,13,0] tails w4x13=true := by decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 13) : ∀v∈tails,Evidence ([4,b,13-b]++v) := by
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
  · exact check_sound _ _ _ k4x9
  · exact check_sound _ _ _ k4x10
  · exact check_sound _ _ _ k4x11
  · exact check_sound _ _ _ k4x12
  · exact check_sound _ _ _ k4x13
private def w5x0 : List ℕ := [0x51162]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,12] tails w5x0=true := by decide +kernel
private def w5x1 : List ℕ := [0x30011343]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,11] tails w5x1=true := by decide +kernel
private def w5x2 : List ℕ := [0x20851123]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,10] tails w5x2=true := by decide +kernel
private def w5x3 : List ℕ := [0x31011303]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x3 : check [5,3,9] tails w5x3=true := by decide +kernel
private def w5x4 : List ℕ := [0x298d10e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x4 : check [5,4,8] tails w5x4=true := by decide +kernel
private def w5x5 : List ℕ := [0x2a0d10c3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x5 : check [5,5,7] tails w5x5=true := by decide +kernel
private def w5x6 : List ℕ := [0xa2148a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x6 : check [5,6,6] tails w5x6=true := by decide +kernel
private def w5x7 : List ℕ := [0x4a010ec3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x7 : check [5,7,5] tails w5x7=true := by decide +kernel
private def w5x8 : List ℕ := [0x418508e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x8 : check [5,8,4] tails w5x8=true := by decide +kernel
private def w5x9 : List ℕ := [0x41050903]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x9 : check [5,9,3] tails w5x9=true := by decide +kernel
private def w5x10 : List ℕ := [0x40850923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x10 : check [5,10,2] tails w5x10=true := by decide +kernel
private def w5x11 : List ℕ := [0x48010d43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x11 : check [5,11,1] tails w5x11=true := by decide +kernel
private def w5x12 : List ℕ := [0x90b62]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x12 : check [5,12,0] tails w5x12=true := by decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 12) : ∀v∈tails,Evidence ([5,b,12-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
  · exact check_sound _ _ _ k5x3
  · exact check_sound _ _ _ k5x4
  · exact check_sound _ _ _ k5x5
  · exact check_sound _ _ _ k5x6
  · exact check_sound _ _ _ k5x7
  · exact check_sound _ _ _ k5x8
  · exact check_sound _ _ _ k5x9
  · exact check_sound _ _ _ k5x10
  · exact check_sound _ _ _ k5x11
  · exact check_sound _ _ _ k5x12
private def w6x0 : List ℕ := [0x15342]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,11] tails w6x0=true := by decide +kernel
private def w6x1 : List ℕ := [0x30015323]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,10] tails w6x1=true := by decide +kernel
private def w6x2 : List ℕ := [0x30815303]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x2 : check [6,2,9] tails w6x2=true := by decide +kernel
private def w6x3 : List ℕ := [0x310152e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x3 : check [6,3,8] tails w6x3=true := by decide +kernel
private def w6x4 : List ℕ := [0x298d50c3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x4 : check [6,4,7] tails w6x4=true := by decide +kernel
private def w6x5 : List ℕ := [0x222544a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x5 : check [6,5,6] tails w6x5=true := by decide +kernel
private def w6x6 : List ℕ := [0x421142a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x6 : check [6,6,5] tails w6x6=true := by decide +kernel
private def w6x7 : List ℕ := [0x49894ac3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x7 : check [6,7,4] tails w6x7=true := by decide +kernel
private def w6x8 : List ℕ := [0x49094ae3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x8 : check [6,8,3] tails w6x8=true := by decide +kernel
private def w6x9 : List ℕ := [0x48814f03]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x9 : check [6,9,2] tails w6x9=true := by decide +kernel
private def w6x10 : List ℕ := [0x48094b23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x10 : check [6,10,1] tails w6x10=true := by decide +kernel
private def w6x11 : List ℕ := [0x94b42]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x11 : check [6,11,0] tails w6x11=true := by decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 11) : ∀v∈tails,Evidence ([6,b,11-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
  · exact check_sound _ _ _ k6x2
  · exact check_sound _ _ _ k6x3
  · exact check_sound _ _ _ k6x4
  · exact check_sound _ _ _ k6x5
  · exact check_sound _ _ _ k6x6
  · exact check_sound _ _ _ k6x7
  · exact check_sound _ _ _ k6x8
  · exact check_sound _ _ _ k6x9
  · exact check_sound _ _ _ k6x10
  · exact check_sound _ _ _ k6x11
private def w7x0 : List ℕ := [0x10015323]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,10] tails w7x0=true := by decide +kernel
private def w7x1 : List ℕ := [0x6010015304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x1 : check [7,1,9] tails w7x1=true := by decide +kernel
private def w7x2 : List ℕ := [0x30208550e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x2 : check [7,2,8] tails w7x2=true := by decide +kernel
private def w7x3 : List ℕ := [0x20310152c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x3 : check [7,3,7] tails w7x3=true := by decide +kernel
private def w7x4 : List ℕ := [0x2031a540a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x4 : check [7,4,6] tails w7x4=true := by decide +kernel
private def w7x5 : List ℕ := [0x4a1104a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x5 : check [7,5,5] tails w7x5=true := by decide +kernel
private def w7x6 : List ℕ := [0x20419546a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x6 : check [7,6,4] tails w7x6=true := by decide +kernel
private def w7x7 : List ℕ := [0x3049014cc4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x7 : check [7,7,3] tails w7x7=true := by decide +kernel
private def w7x8 : List ℕ := [0x3048814ce4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x8 : check [7,8,2] tails w7x8=true := by decide +kernel
private def w7x9 : List ℕ := [0x9018094b04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x9 : check [7,9,1] tails w7x9=true := by decide +kernel
private def w7x10 : List ℕ := [0x10054923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x10 : check [7,10,0] tails w7x10=true := by decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 10) : ∀v∈tails,Evidence ([7,b,10-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
  · exact check_sound _ _ _ k7x1
  · exact check_sound _ _ _ k7x2
  · exact check_sound _ _ _ k7x3
  · exact check_sound _ _ _ k7x4
  · exact check_sound _ _ _ k7x5
  · exact check_sound _ _ _ k7x6
  · exact check_sound _ _ _ k7x7
  · exact check_sound _ _ _ k7x8
  · exact check_sound _ _ _ k7x9
  · exact check_sound _ _ _ k7x10
private def w8x0 : List ℕ := [0x10815303]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x0 : check [8,0,9] tails w8x0=true := by decide +kernel
private def w8x1 : List ℕ := [0x40188550e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x1 : check [8,1,8] tails w8x1=true := by decide +kernel
private def w8x2 : List ℕ := [0x41188550c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x2 : check [8,2,7] tails w8x2=true := by decide +kernel
private def w8x3 : List ℕ := [0x21312540a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x3 : check [8,3,6] tails w8x3=true := by decide +kernel
private def w8x4 : List ℕ := [0x2131a500a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x4 : check [8,4,5] tails w8x4=true := by decide +kernel
private def w8x5 : List ℕ := [0x21419102a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x5 : check [8,5,4] tails w8x5=true := by decide +kernel
private def w8x6 : List ℕ := [0x21411142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x6 : check [8,6,3] tails w8x6=true := by decide +kernel
private def w8x7 : List ℕ := [0x9108814ec4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x7 : check [8,7,2] tails w8x7=true := by decide +kernel
private def w8x8 : List ℕ := [0x9018894ae4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x8 : check [8,8,1] tails w8x8=true := by decide +kernel
private def w8x9 : List ℕ := [0x8814f03]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x9 : check [8,9,0] tails w8x9=true := by decide +kernel
private theorem row8 (b : ℕ) (h:b ≤ 9) : ∀v∈tails,Evidence ([8,b,9-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k8x0
  · exact check_sound _ _ _ k8x1
  · exact check_sound _ _ _ k8x2
  · exact check_sound _ _ _ k8x3
  · exact check_sound _ _ _ k8x4
  · exact check_sound _ _ _ k8x5
  · exact check_sound _ _ _ k8x6
  · exact check_sound _ _ _ k8x7
  · exact check_sound _ _ _ k8x8
  · exact check_sound _ _ _ k8x9
private def w9x0 : List ℕ := [0x110152e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x0 : check [9,0,8] tails w9x0=true := by decide +kernel
private def w9x1 : List ℕ := [0x4060108152c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x1 : check [9,1,7] tails w9x1=true := by decide +kernel
private def w9x2 : List ℕ := [0x404118a142a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x2 : check [9,2,6] tails w9x2=true := by decide +kernel
private def w9x3 : List ℕ := [0x2212504a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x3 : check [9,3,5] tails w9x3=true := by decide +kernel
private def w9x4 : List ℕ := [0x221a4c4a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x4 : check [9,4,4] tails w9x4=true := by decide +kernel
private def w9x5 : List ℕ := [0x22411506a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x5 : check [9,5,3] tails w9x5=true := by decide +kernel
private def w9x6 : List ℕ := [0x81009d42a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x6 : check [9,6,2] tails w9x6=true := by decide +kernel
private def w9x7 : List ℕ := [0x209008814ec5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x7 : check [9,7,1] tails w9x7=true := by decide +kernel
private def w9x8 : List ℕ := [0x110548e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x8 : check [9,8,0] tails w9x8=true := by decide +kernel
private theorem row9 (b : ℕ) (h:b ≤ 8) : ∀v∈tails,Evidence ([9,b,8-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k9x0
  · exact check_sound _ _ _ k9x1
  · exact check_sound _ _ _ k9x2
  · exact check_sound _ _ _ k9x3
  · exact check_sound _ _ _ k9x4
  · exact check_sound _ _ _ k9x5
  · exact check_sound _ _ _ k9x6
  · exact check_sound _ _ _ k9x7
  · exact check_sound _ _ _ k9x8
private def w10x0 : List ℕ := [0x118152c3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x0 : check [10,0,7] tails w10x0=true := by decide +kernel
private def w10x1 : List ℕ := [0x8010012544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x1 : check [10,1,6] tails w10x1=true := by decide +kernel
private def w10x2 : List ℕ := [0x4051092106a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x2 : check [10,2,5] tails w10x2=true := by decide +kernel
private def w10x3 : List ℕ := [0x832904c6a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x3 : check [10,3,4] tails w10x3=true := by decide +kernel
private def w10x4 : List ℕ := [0x53490cc4a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x4 : check [10,4,3] tails w10x4=true := by decide +kernel
private def w10x5 : List ℕ := [0x91191504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x5 : check [10,5,2] tails w10x5=true := by decide +kernel
private def w10x6 : List ℕ := [0x12000191544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x6 : check [10,6,1] tails w10x6=true := by decide +kernel
private def w10x7 : List ℕ := [0x9814ec3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x7 : check [10,7,0] tails w10x7=true := by decide +kernel
private theorem row10 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([10,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k10x0
  · exact check_sound _ _ _ k10x1
  · exact check_sound _ _ _ k10x2
  · exact check_sound _ _ _ k10x3
  · exact check_sound _ _ _ k10x4
  · exact check_sound _ _ _ k10x5
  · exact check_sound _ _ _ k10x6
  · exact check_sound _ _ _ k10x7
private def w11x0 : List ℕ := [0x122540a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x0 : check [11,0,6] tails w11x0=true := by decide +kernel
private def w11x1 : List ℕ := [0x10440408d02a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x1 : check [11,1,5] tails w11x1=true := by decide +kernel
private def w11x2 : List ℕ := [0x8280490504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x2 : check [11,2,4] tails w11x2=true := by decide +kernel
private def w11x3 : List ℕ := [0x42490504a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x3 : check [11,3,3] tails w11x3=true := by decide +kernel
private def w11x4 : List ℕ := [0x43488504a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x4 : check [11,4,2] tails w11x4=true := by decide +kernel
private def w11x5 : List ℕ := [0xa480288906a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x5 : check [11,5,1] tails w11x5=true := by decide +kernel
private def w11x6 : List ℕ := [0x21d42a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x6 : check [11,6,0] tails w11x6=true := by decide +kernel
private theorem row11 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([11,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k11x0
  · exact check_sound _ _ _ k11x1
  · exact check_sound _ _ _ k11x2
  · exact check_sound _ _ _ k11x3
  · exact check_sound _ _ _ k11x4
  · exact check_sound _ _ _ k11x5
  · exact check_sound _ _ _ k11x6
private def w12x0 : List ℕ := [0x4a0144a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x0 : check [12,0,5] tails w12x0=true := by decide +kernel
private def w12x1 : List ℕ := [0x93200940a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x1 : check [12,1,4] tails w12x1=true := by decide +kernel
private def w12x2 : List ℕ := [0x10460200d42a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x2 : check [12,2,3] tails w12x2=true := by decide +kernel
private def w12x3 : List ℕ := [0x8490400544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x3 : check [12,3,2] tails w12x3=true := by decide +kernel
private def w12x4 : List ℕ := [0x53400946a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x4 : check [12,4,1] tails w12x4=true := by decide +kernel
private def w12x5 : List ℕ := [0x220544a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x5 : check [12,5,0] tails w12x5=true := by decide +kernel
private theorem row12 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([12,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k12x0
  · exact check_sound _ _ _ k12x1
  · exact check_sound _ _ _ k12x2
  · exact check_sound _ _ _ k12x3
  · exact check_sound _ _ _ k12x4
  · exact check_sound _ _ _ k12x5
private def w13x0 : List ℕ := [0x418d42a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x0 : check [13,0,4] tails w13x0=true := by decide +kernel
private def w13x1 : List ℕ := [0x12440080940a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x1 : check [13,1,3] tails w13x1=true := by decide +kernel
private def w13x2 : List ℕ := [0x244c030200940a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x2 : check [13,2,2] tails w13x2=true := by decide +kernel
private def w13x3 : List ℕ := [0x8490000942a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x3 : check [13,3,1] tails w13x3=true := by decide +kernel
private def w13x4 : List ℕ := [0x218544a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x4 : check [13,4,0] tails w13x4=true := by decide +kernel
private theorem row13 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([13,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k13x0
  · exact check_sound _ _ _ k13x1
  · exact check_sound _ _ _ k13x2
  · exact check_sound _ _ _ k13x3
  · exact check_sound _ _ _ k13x4
private def w14x0 : List ℕ := [0x11490144a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x0 : check [14,0,3] tails w14x0=true := by decide +kernel
private def w14x1 : List ℕ := [0x1c12021400540a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x1 : check [14,1,2] tails w14x1=true := by decide +kernel
private def w14x2 : List ℕ := [0x8290008942a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x2 : check [14,2,1] tails w14x2=true := by decide +kernel
private def w14x3 : List ℕ := [0x21390540a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x3 : check [14,3,0] tails w14x3=true := by decide +kernel
private theorem row14 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([14,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k14x0
  · exact check_sound _ _ _ k14x1
  · exact check_sound _ _ _ k14x2
  · exact check_sound _ _ _ k14x3
private def w15x0 : List ℕ := [0x91090144a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k15x0 : check [15,0,2] tails w15x0=true := by decide +kernel
private def w15x1 : List ℕ := [0x12040090144a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k15x1 : check [15,1,1] tails w15x1=true := by decide +kernel
private def w15x2 : List ℕ := [0x71110540a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k15x2 : check [15,2,0] tails w15x2=true := by decide +kernel
private theorem row15 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([15,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k15x0
  · exact check_sound _ _ _ k15x1
  · exact check_sound _ _ _ k15x2
private def w16x0 : List ℕ := [0x90118142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k16x0 : check [16,0,1] tails w16x0=true := by decide +kernel
private def w16x1 : List ℕ := [0x40098144a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k16x1 : check [16,1,0] tails w16x1=true := by decide +kernel
private theorem row16 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([16,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k16x0
  · exact check_sound _ _ _ k16x1
private def w17x0 : List ℕ := [0x120540a3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k17x0 : check [17,0,0] tails w17x0=true := by decide +kernel
private theorem row17 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([17,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k17x0
theorem coverage : Coverage 17 0 := by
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
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
end ToroidalSide52Packing.Fast.P17T0

namespace ToroidalSide52Packing.Fast.P16T1
private def tails := parts 5 1
private def w0x0 : List ℕ := [0x41e81363,0x41d81363,0x9020d363,0x41b81363,0x5020d363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,16] tails w0x0=true := by decide +kernel
private def w0x1 : List ℕ := [0x93306c1144,0x92205c1164,0x13049101164,0x92383c1164,0x92202c1164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,15] tails w0x1=true := by decide +kernel
private def w0x2 : List ℕ := [0x93e8105124,0x92b8105144,0x2408130101365,0x9288145144,0x1026050101365]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,14] tails w0x2=true := by decide +kernel
private def w0x3 : List ℕ := [0x10460e0105325,0x82c0149324,0x1026090105345,0x8280109324,0x200c08050105346]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,13] tails w0x3=true := by decide +kernel
private def w0x4 : List ℕ := [0x204c080e0109306,0x82c014d304,0x1012030905345,0x828010d304,0x100a030905345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,12] tails w0x4=true := by decide +kernel
private def w0x5 : List ℕ := [0x10261e0109305,0x10270c014d305,0x1014030909325,0x102608010d305,0x100c030909325]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,11] tails w0x5=true := by decide +kernel
private def w0x6 : List ℕ := [0x10261e010d2e5,0x200a080b01d12e6,0x13031109124,0x2008080701912e6,0xb031109124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,10] tails w0x6=true := by decide +kernel
private def w0x7 : List ℕ := [0x12062e810d0e5,0x12061b81110e5,0x1403110d304,0x12071881510e5,0xc03110d304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,9] tails w0x7=true := by decide +kernel
private def w0x8 : List ℕ := [0xc092e82108c5,0x19049210ce4,0x140311112e4,0x9270210ce4,0xd049210ce4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x8 : check [0,8,8] tails w0x8=true := by decide +kernel
private def w0x9 : List ℕ := [0xa092d820cee5,0x1704920c904,0xa09198210ee5,0x1004920c904,0xb04920c904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x9 : check [0,9,7] tails w0x9=true := by decide +kernel
private def w0x10 : List ℕ := [0xc291e820c8e5,0x19049208d24,0x1812060982108e6,0xe049208d24,0xa049208d24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x10 : check [0,10,6] tails w0x10=true := by decide +kernel
private def w0x11 : List ℕ := [0xc291e8208905,0xc17048a08925,0xc2909820c905,0xc10048a08925,0xc0b048a08925]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x11 : check [0,11,5] tails w0x11=true := by decide +kernel
private def w0x12 : List ℕ := [0x1852060e8208906,0xc17048a04945,0x629820c904,0xc10048a04945,0xc0b048a04945]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x12 : check [0,12,4] tails w0x12=true := by decide +kernel
private def w0x13 : List ℕ := [0xc490e8204925,0x182e09030204946,0x6298208924,0xc29080204945,0x181206060204946]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x13 : check [0,13,3] tails w0x13=true := by decide +kernel
private def w0x14 : List ℕ := [0x63e8204924,0x3204148200d65,0x6298204944,0x1c04148200d65,0x829050200d65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x14 : check [0,14,2] tails w0x14=true := by decide +kernel
private def w0x15 : List ℕ := [0x6348700944,0x18039200b64,0x7248500b64,0x11039200b64,0x7248300b64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x15 : check [0,15,1] tails w0x15=true := by decide +kernel
private def w0x16 : List ℕ := [0x39e80b63,0xc01ccb63,0x39d00b63,0x881ccb63,0x601ccb63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x16 : check [0,16,0] tails w0x16=true := by decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 16) : ∀v∈tails,Evidence ([0,b,16-b]++v) := by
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
  · exact check_sound _ _ _ k0x13
  · exact check_sound _ _ _ k0x14
  · exact check_sound _ _ _ k0x15
  · exact check_sound _ _ _ k0x16
private def w1x0 : List ℕ := [0x10496c1164,0x30495c1164,0x3098249164,0x30493c1164,0x3058249164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,15] tails w1x0=true := by decide +kernel
private def w1x1 : List ℕ := [0x12470086c1145,0x12240085c1165,0x2a09120041165,0x12270083c1165,0x12240082c1165]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,14] tails w1x1=true := by decide +kernel
private def w1x2 : List ℕ := [0x2092e8105125,0x81c0145345,0x242606018101166,0x8180105345,0x240c03068101166]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,13] tails w1x2=true := by decide +kernel
private def w1x3 : List ℕ := [0x204c000e0105326,0x4081c0149325,0x200c00090105346,0x408180109325,0x181000050105346]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,12] tails w1x3=true := by decide +kernel
private def w1x4 : List ℕ := [0x401810000e0109307,0x4081c014d305,0x412030905345,0x40818010d305,0x40a030905345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,11] tails w1x4=true := by decide +kernel
private def w1x5 : List ℕ := [0x2004061e0109306,0x200e000c014d306,0x14030909325,0x200c0008010d306,0xc030909325]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,10] tails w1x5=true := by decide +kernel
private def w1x6 : List ℕ := [0x2402061e810d0e6,0x1812030b81110e6,0x41403090d305,0x1412030781d10e6,0xc03090d305]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,9] tails w1x6=true := by decide +kernel
private def w1x7 : List ℕ := [0x4062e010d2e5,0x51b01d12e5,0x120289d12e5,0x4061801112e5,0xa0289d12e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x7 : check [1,7,8] tails w1x7=true := by decide +kernel
private def w1x8 : List ℕ := [0x6092e820cae5,0x618048a10ae5,0x6091a8210ae5,0x611048a10ae5,0x40d048a10ae5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x8 : check [1,8,7] tails w1x8=true := by decide +kernel
private def w1x9 : List ℕ := [0x1802091e820c8e6,0x217048a0c905,0x240c020982108e6,0x210048a0c905,0x40b048a0c905]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x9 : check [1,9,6] tails w1x9=true := by decide +kernel
private def w1x10 : List ℕ := [0x1402091d8208f06,0x19048a08d25,0x14120009820cf06,0x60e048a08d25,0xd048a08d25]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x10 : check [1,10,5] tails w1x10=true := by decide +kernel
private def w1x11 : List ℕ := [0x202408000d8208d07,0x19048a04d45,0x6041a820cd05,0x60e048a04d45,0x60a048a04d45]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x11 : check [1,11,4] tails w1x11=true := by decide +kernel
private def w1x12 : List ℕ := [0x1452000d8204f26,0x641204000204d46,0x205198208f25,0x101200070204d46,0x240800050204d46]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x12 : check [1,12,3] tails w1x12=true := by decide +kernel
private def w1x13 : List ℕ := [0x2052d8204f25,0x182e09010200966,0x206198204945,0x182009010200966,0x181202060200966]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x13 : check [1,13,2] tails w1x13=true := by decide +kernel
private def w1x14 : List ℕ := [0xa480086c0f45,0x3007148080b65,0xe29010500b65,0x2207148080b65,0xe29010300b65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x14 : check [1,14,1] tails w1x14=true := by decide +kernel
private def w1x15 : List ℕ := [0x2039680b64,0x30c01c8b64,0x3039500b64,0x20881c8b64,0x30601c8b64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x15 : check [1,15,0] tails w1x15=true := by decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 15) : ∀v∈tails,Evidence ([1,b,15-b]++v) := by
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
  · exact check_sound _ _ _ k1x12
  · exact check_sound _ _ _ k1x13
  · exact check_sound _ _ _ k1x14
  · exact check_sound _ _ _ k1x15
private def w2x0 : List ℕ := [0x9108ec1164,0x91c8045164,0x15048845164,0x9188045164,0xd048845164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,14] tails w2x0=true := by decide +kernel
private def w2x1 : List ℕ := [0x1026000e81345,0x1007000d81365,0x1014030005365,0x1006000b81365,0x1006050005365]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,13] tails w2x1=true := by decide +kernel
private def w2x2 : List ℕ := [0x10221e0105325,0x1018000945345,0x2806000901365,0x1010000905345,0x1806000901365]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,12] tails w2x2=true := by decide +kernel
private def w2x3 : List ℕ := [0x200c001e0105326,0x1018000949325,0xc12000905345,0x1010000909325,0x1806000905345]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,11] tails w2x3=true := by decide +kernel
private def w2x4 : List ℕ := [0x1812031e8109106,0x121701890d105,0xc14000909325,0x121100894d105,0x1806000909325]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,10] tails w2x4=true := by decide +kernel
private def w2x5 : List ℕ := [0xc231e8109105,0xc1701890d105,0xc1301890d105,0xe1100894d105,0xc0b01890d105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,9] tails w2x5=true := by decide +kernel
private def w2x6 : List ℕ := [0xa231d81cd0e5,0xc170189110e5,0xa130189d10e5,0xa0f0189d10e5,0xa0b0189d10e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x6 : check [2,6,8] tails w2x6=true := by decide +kernel
private def w2x7 : List ℕ := [0x241d01912c5,0x1404000b01d52c6,0xa000901d52c6,0x1800020801152c6,0x1404000501d52c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x7 : check [2,7,7] tails w2x7=true := by decide +kernel
private def w2x8 : List ℕ := [0x12201d820cee5,0x412010b0210ee6,0x1213000a10ee5,0x120f000a10ee5,0x120b000a10ee5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x8 : check [2,8,6] tails w2x8=true := by decide +kernel
private def w2x9 : List ℕ := [0x12201d8208f05,0x2400010b020cf06,0x1213000a0cf05,0x120f000a0cf05,0x120b000a0cf05]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x9 : check [2,9,5] tails w2x9=true := by decide +kernel
private def w2x10 : List ℕ := [0x2408001d8208d06,0x12001b0208f25,0x815000a0cd05,0x120f000a08f25,0x1609000a08f25]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x10 : check [2,10,4] tails w2x10=true := by decide +kernel
private def w2x11 : List ℕ := [0x1412001d8204f26,0x2e09010a04945,0xa13000a08f25,0x1210010a04945,0x1609010a04945]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x11 : check [2,11,3] tails w2x11=true := by decide +kernel
private def w2x12 : List ℕ := [0xc211e8204925,0x3209000a00d65,0xe15010a04b45,0x1c09000a00d65,0x1a09000a00d65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x12 : check [2,12,2] tails w2x12=true := by decide +kernel
private def w2x13 : List ℕ := [0xa28008ec0f45,0xe18048084b65,0xe09010d00b65,0xe11048084b65,0xe09060084b65]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x13 : check [2,13,1] tails w2x13=true := by decide +kernel
private def w2x14 : List ℕ := [0x6108f00964,0x61b8044964,0x61a0044964,0x10030844964,0xc030844964]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x14 : check [2,14,0] tails w2x14=true := by decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 14) : ∀v∈tails,Evidence ([2,b,14-b]++v) := by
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
  · exact check_sound _ _ _ k2x11
  · exact check_sound _ _ _ k2x12
  · exact check_sound _ _ _ k2x13
  · exact check_sound _ _ _ k2x14
private def w3x0 : List ℕ := [0x8001681364,0x80c0009364,0x80a0009364,0x8080009364,0x8060009364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,13] tails w3x0=true := by decide +kernel
private def w3x1 : List ℕ := [0x1006001681345,0x7001581364,0x14030009364,0x6001381364,0xc030009364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,12] tails w3x1=true := by decide +kernel
private def w3x2 : List ℕ := [0x10022e0105325,0x17019105144,0x15020849144,0x11009145144,0xd020849144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,11] tails w3x2=true := by decide +kernel
private def w3x3 : List ℕ := [0xc032e8105125,0x17019109124,0x15021049124,0x11009149124,0xd021049124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,10] tails w3x3=true := by decide +kernel
private def w3x4 : List ℕ := [0xa022e01c9305,0x160111cd304,0x120111cd304,0x1000110d304,0xc0011cd304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,9] tails w3x4=true := by decide +kernel
private def w3x5 : List ℕ := [0x1402031d81cd0e6,0x6190089910e5,0x6150089910e5,0x20f0189d10e5,0x20d0189910e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x5 : check [3,5,8] tails w3x5=true := by decide +kernel
private def w3x6 : List ℕ := [0x101800020e01112c7,0x2b01d52c4,0x22a01152c4,0x22801152c4,0xc0109152c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x6 : check [3,6,7] tails w3x6=true := by decide +kernel
private def w3x7 : List ℕ := [0x82400010d8210ec7,0x12b0214ec4,0x1298214ec4,0x1278214ec4,0xb008a14ec5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x7 : check [3,7,6] tails w3x7=true := by decide +kernel
private def w3x8 : List ℕ := [0x2402021e820c8e6,0x217010a108e5,0x213010a108e5,0x12802108e4,0x40b008a108e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x8 : check [3,8,5] tails w3x8=true := by decide +kernel
private def w3x9 : List ℕ := [0x12022e8208b05,0x618018a0cb05,0x1501120cb04,0x1101120cb04,0xc01920cb04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x9 : check [3,9,4] tails w3x9=true := by decide +kernel
private def w3x10 : List ℕ := [0x12022e8204b25,0x180410c8b24,0x15011208b24,0x11049088b24,0xd049088b24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x10 : check [3,10,3] tails w3x10=true := by decide +kernel
private def w3x11 : List ℕ := [0xa012d8204f25,0x17048888944,0x13011204944,0x10040848944,0xc040848944]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x11 : check [3,11,2] tails w3x11=true := by decide +kernel
private def w3x12 : List ℕ := [0x809001680d45,0x19048008d64,0x9001480d64,0xe0400c8d64,0xd048008d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x12 : check [3,12,1] tails w3x12=true := by decide +kernel
private def w3x13 : List ℕ := [0x50016c0f64,0x50b0008f64,0x5098008f64,0x5078008f64,0x5058008f64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x13 : check [3,13,0] tails w3x13=true := by decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 13) : ∀v∈tails,Evidence ([3,b,13-b]++v) := by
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
  · exact check_sound _ _ _ k3x10
  · exact check_sound _ _ _ k3x11
  · exact check_sound _ _ _ k3x12
  · exact check_sound _ _ _ k3x13
private def w4x0 : List ℕ := [0x9ec1163,0xc804d163,0xa804d163,0x8804d163,0x6804d163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,12] tails w4x0=true := by decide +kernel
private def w4x1 : List ℕ := [0x7009ec1144,0x4009dc1144,0x1502004d144,0x7009bc1144,0xd02004d144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,11] tails w4x1=true := by decide +kernel
private def w4x2 : List ℕ := [0x13e8105124,0x17019905124,0x1502084d124,0xf019905124,0xd02084d124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,10] tails w4x2=true := by decide +kernel
private def w4x3 : List ℕ := [0x23e0109304,0x18001909304,0x414031009305,0x10001909304,0xc03100d304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,9] tails w4x3=true := by decide +kernel
private def w4x4 : List ℕ := [0x13e810d0e4,0x21701910d0e5,0x21301910d0e5,0x20f01910d0e5,0xb0298cd0e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x4 : check [4,4,8] tails w4x4=true := by decide +kernel
private def w4x5 : List ℕ := [0x23d01512c4,0x4380009512c5,0x4340009512c5,0x4300009512c5,0x18001109512c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x5 : check [4,5,7] tails w4x5=true := by decide +kernel
private def w4x6 : List ℕ := [0x13e82148a4,0x13b82148a4,0x13982148a4,0x13802148a4,0x4000c010a548a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x6 : check [4,6,6] tails w4x6=true := by decide +kernel
private def w4x7 : List ℕ := [0x13d8210ec4,0x237000a10ec5,0x233000a10ec5,0x22f000a10ec5,0x1600108a10ec5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x7 : check [4,7,5] tails w4x7=true := by decide +kernel
private def w4x8 : List ℕ := [0x13e820c8e4,0x21701120c8e5,0x21301120c8e5,0x20f01120c8e5,0xc04184c8e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x8 : check [4,8,4] tails w4x8=true := by decide +kernel
private def w4x9 : List ℕ := [0x33d8208d04,0x619049008d05,0x15001a08d04,0x609270008d05,0xd04900cd04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x9 : check [4,9,3] tails w4x9=true := by decide +kernel
private def w4x10 : List ℕ := [0x13d8204f24,0x1604084cf24,0x13001a04f24,0xf04880cf24,0xb04880cf24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x10 : check [4,10,2] tails w4x10=true := by decide +kernel
private def w4x11 : List ℕ := [0x9011e80b44,0x180400ccb44,0x9011d00b44,0x1104808cb44,0xd04808cb44]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x11 : check [4,11,1] tails w4x11=true := by decide +kernel
private def w4x12 : List ℕ := [0x11e80b63,0xc808cb63,0xa808cb63,0x8808cb63,0x6808cb63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x12 : check [4,12,0] tails w4x12=true := by decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 12) : ∀v∈tails,Evidence ([4,b,12-b]++v) := by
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
  · exact check_sound _ _ _ k4x9
  · exact check_sound _ _ _ k4x10
  · exact check_sound _ _ _ k4x11
  · exact check_sound _ _ _ k4x12
private def w5x0 : List ℕ := [0xa6c1143,0xc8051143,0xa8051143,0x88051143,0x68051143]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,11] tails w5x0=true := by decide +kernel
private def w5x1 : List ℕ := [0xe013d8041125,0x70c8051124,0x40a8051124,0x4088051124,0xd020051124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,10] tails w5x1=true := by decide +kernel
private def w5x2 : List ℕ := [0x14e8105104,0x71c8051104,0x41a8051104,0x4188051104,0xd020851104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,9] tails w5x2=true := by decide +kernel
private def w5x3 : List ℕ := [0x4e01c92e4,0x42b00912e4,0x42900912e4,0x52700912e4,0xa0210912e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x3 : check [5,3,8] tails w5x3=true := by decide +kernel
private def w5x4 : List ℕ := [0x34e814d0c4,0x53b80d10c4,0x53980d10c4,0x63780d10c4,0xb0298d10c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x4 : check [5,4,7] tails w5x4=true := by decide +kernel
private def w5x5 : List ℕ := [0x44d00510a4,0xe590208510a5,0x44a80510a4,0x8510388510a5,0x1a011189910a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x5 : check [5,5,6] tails w5x5=true := by decide +kernel
private def w5x6 : List ℕ := [0x94d8090aa4,0x94c8090aa4,0x454018a50aa5,0x9470090aa4,0x1803110a50aa6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x6 : check [5,6,5] tails w5x6=true := by decide +kernel
private def w5x7 : List ℕ := [0x14e820c8c4,0x83c00508c4,0x23301120c8c5,0x83800508c4,0xc0418508c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x7 : check [5,7,4] tails w5x7=true := by decide +kernel
private def w5x8 : List ℕ := [0x14e82088e4,0x82c00508e4,0x213011a088e5,0x82800508e4,0xc0410508e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x8 : check [5,8,3] tails w5x8=true := by decide +kernel
private def w5x9 : List ℕ := [0x14e8204904,0x81c0050904,0x13012204904,0x8180050904,0xc040850904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x9 : check [5,9,2] tails w5x9=true := by decide +kernel
private def w5x10 : List ℕ := [0x10013e0040925,0x80c0050924,0x800a4c0924,0x8080050924,0xc040050924]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x10 : check [5,10,1] tails w5x10=true := by decide +kernel
private def w5x11 : List ℕ := [0x2680d43,0xc8010d43,0xa8010d43,0x88010d43,0x68010d43]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x11 : check [5,11,0] tails w5x11=true := by decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 11) : ∀v∈tails,Evidence ([5,b,11-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
  · exact check_sound _ _ _ k5x3
  · exact check_sound _ _ _ k5x4
  · exact check_sound _ _ _ k5x5
  · exact check_sound _ _ _ k5x6
  · exact check_sound _ _ _ k5x7
  · exact check_sound _ _ _ k5x8
  · exact check_sound _ _ _ k5x9
  · exact check_sound _ _ _ k5x10
  · exact check_sound _ _ _ k5x11
private def w6x0 : List ℕ := [0x34d8041124,0xc8055123,0xa8055123,0x88055123,0x68055123]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,10] tails w6x0=true := by decide +kernel
private def w6x1 : List ℕ := [0xa024d0001305,0x60c0015304,0x60a0015304,0x7080015304,0x6060015304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,9] tails w6x1=true := by decide +kernel
private def w6x2 : List ℕ := [0xc4e211d80450e6,0x190388550e4,0x41a80550e4,0x110208550e4,0xd0208550e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x2 : check [6,2,8] tails w6x2=true := by decide +kernel
private def w6x3 : List ℕ := [0x47a0101492c6,0xa160208952c5,0x42900952c4,0x80e0288952c5,0xa0210952c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x3 : check [6,3,7] tails w6x3=true := by decide +kernel
private def w6x4 : List ℕ := [0x53e02146a4,0xc170292146a5,0x53982146a4,0xa0f0312146a5,0xb029a146a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x4 : check [6,4,6] tails w6x4=true := by decide +kernel
private def w6x5 : List ℕ := [0x94d81104a4,0x12560489104a5,0x94981104a4,0x94781104a4,0x94581104a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x5 : check [6,5,5] tails w6x5=true := by decide +kernel
private def w6x6 : List ℕ := [0x83d01142a4,0x83c01142a4,0x83a01142a4,0x83881142a4,0xc0419142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x6 : check [6,6,4] tails w6x6=true := by decide +kernel
private def w6x7 : List ℕ := [0x8027d0082088c6,0x82c00548c4,0x82a00548c4,0x82800548c4,0xc0410548c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x7 : check [6,7,3] tails w6x7=true := by decide +kernel
private def w6x8 : List ℕ := [0x850211e00448e6,0x180408548e4,0x81a00548e4,0x81800548e4,0xc0408548e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x8 : check [6,8,2] tails w6x8=true := by decide +kernel
private def w6x9 : List ℕ := [0x12024e0040905,0x80c0054904,0x80a0054904,0x8080054904,0x8060054904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x9 : check [6,9,1] tails w6x9=true := by decide +kernel
private def w6x10 : List ℕ := [0x24e0040924,0xc0054923,0xa0054923,0x80054923,0x60054923]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x10 : check [6,10,0] tails w6x10=true := by decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 10) : ∀v∈tails,Evidence ([6,b,10-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
  · exact check_sound _ _ _ k6x2
  · exact check_sound _ _ _ k6x3
  · exact check_sound _ _ _ k6x4
  · exact check_sound _ _ _ k6x5
  · exact check_sound _ _ _ k6x6
  · exact check_sound _ _ _ k6x7
  · exact check_sound _ _ _ k6x8
  · exact check_sound _ _ _ k6x9
  · exact check_sound _ _ _ k6x10
private def w7x0 : List ℕ := [0x25d0001304,0x20c0015304,0x20a0015304,0x2080015304,0x2060015304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,9] tails w7x0=true := by decide +kernel
private def w7x1 : List ℕ := [0x109804001d00052e7,0xc020c00152e5,0xc020a00152e5,0xe020800152e5,0x4060600152e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x1 : check [7,1,8] tails w7x1=true := by decide +kernel
private def w7x2 : List ℕ := [0xc8e211d80450c6,0x6190388550c5,0x6041a80550c5,0x6110208550c5,0x60d0208550c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x2 : check [7,2,7] tails w7x2=true := by decide +kernel
private def w7x3 : List ℕ := [0x42d82544a5,0x160212544a5,0x42902544a5,0xe0292544a5,0xa0212544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x3 : check [7,3,6] tails w7x3=true := by decide +kernel
private def w7x4 : List ℕ := [0x87b0002504a5,0xa160212504a6,0x2043902504a5,0x80e0292504a6,0x20a021a504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x4 : check [7,4,5] tails w7x4=true := by decide +kernel
private def w7x5 : List ℕ := [0x107a0101102a5,0x810380409102a6,0x6083a01102a5,0x810310409102a6,0x60c0419102a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x5 : check [7,5,4] tails w7x5=true := by decide +kernel
private def w7x6 : List ℕ := [0x4082d01142a5,0x4180411142a5,0x4082a01142a5,0x4082881142a5,0x40c0411142a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x6 : check [7,6,3] tails w7x6=true := by decide +kernel
private def w7x7 : List ℕ := [0xc92201d0004cc6,0x6091c8014cc5,0x6091a8014cc5,0x611048814cc5,0x60d048814cc5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x7 : check [7,7,2] tails w7x7=true := by decide +kernel
private def w7x8 : List ℕ := [0x8a402001d8004ee7,0x12010b8014ee5,0x209098014ee5,0x1201078014ee5,0x209058014ee5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x8 : check [7,8,1] tails w7x8=true := by decide +kernel
private def w7x9 : List ℕ := [0x25e0040904,0x20c0054904,0x20a0054904,0x2080054904,0x2060054904]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x9 : check [7,9,0] tails w7x9=true := by decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 9) : ∀v∈tails,Evidence ([7,b,9-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
  · exact check_sound _ _ _ k7x1
  · exact check_sound _ _ _ k7x2
  · exact check_sound _ _ _ k7x3
  · exact check_sound _ _ _ k7x4
  · exact check_sound _ _ _ k7x5
  · exact check_sound _ _ _ k7x6
  · exact check_sound _ _ _ k7x7
  · exact check_sound _ _ _ k7x8
  · exact check_sound _ _ _ k7x9
private def w8x0 : List ℕ := [0x35d80450e4,0x31c80550e4,0x31a80550e4,0x31880550e4,0xd0188550e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x0 : check [8,0,8] tails w8x0=true := by decide +kernel
private def w8x1 : List ℕ := [0xc035d80450c5,0xc0e030c80550c6,0xc08030a80550c6,0xc08030880550c6,0xc08030680550c6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x1 : check [8,1,7] tails w8x1=true := by decide +kernel
private def w8x2 : List ℕ := [0x241d82544a5,0x36020a544a5,0x241902544a5,0x2e020a544a5,0x2a020a544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x2 : check [8,2,6] tails w8x2=true := by decide +kernel
private def w8x3 : List ℕ := [0x8085a0182102a6,0x6390392102a5,0xe55000a102a5,0x6310212102a5,0x1a021212102a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x3 : check [8,3,5] tails w8x3=true := by decide +kernel
private def w8x4 : List ℕ := [0x107a01890c2a5,0x63804190c2a5,0x20680811890c2a6,0x43104190c2a5,0x1a0214190c2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x4 : check [8,4,4] tails w8x4=true := by decide +kernel
private def w8x5 : List ℕ := [0x8125d0181900a6,0x12580089900a5,0x2426091109d00a6,0x124f0109d00a5,0x16021491d00a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x5 : check [8,5,3] tails w8x5=true := by decide +kernel
private def w8x6 : List ℕ := [0x4281d01142a5,0x10201c81d42a5,0x4340409142a5,0x2e0409d42a5,0x2a0409d42a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x6 : check [8,6,2] tails w8x6=true := by decide +kernel
private def w8x7 : List ℕ := [0x192406001d0004cc7,0xc12030c8014cc6,0xc12030a8014cc6,0xc1203088014cc6,0xc1203068014cc6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x7 : check [8,7,1] tails w8x7=true := by decide +kernel
private def w8x8 : List ℕ := [0x35d0004ce4,0x31c8014ce4,0x31a8014ce4,0x3188014ce4,0xd018814ce4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x8 : check [8,8,0] tails w8x8=true := by decide +kernel
private theorem row8 (b : ℕ) (h:b ≤ 8) : ∀v∈tails,Evidence ([8,b,8-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k8x0
  · exact check_sound _ _ _ k8x1
  · exact check_sound _ _ _ k8x2
  · exact check_sound _ _ _ k8x3
  · exact check_sound _ _ _ k8x4
  · exact check_sound _ _ _ k8x5
  · exact check_sound _ _ _ k8x6
  · exact check_sound _ _ _ k8x7
  · exact check_sound _ _ _ k8x8
private def w9x0 : List ℕ := [0x25d00052c5,0x22c00152c4,0x22a00152c4,0x22800152c4,0x22600152c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x0 : check [9,0,7] tails w9x0=true := by decide +kernel
private def w9x1 : List ℕ := [0xc08031d02142a6,0x181004030c82142a7,0x1c00031a82142a6,0x181c00030882142a7,0x181c00030682142a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x1 : check [9,1,6] tails w9x1=true := by decide +kernel
private def w9x2 : List ℕ := [0x84c3d0102500a6,0x83007108a500a6,0x80e34008a500a6,0x82206108a500a6,0x81807108a500a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x2 : check [9,2,5] tails w9x2=true := by decide +kernel
private def w9x3 : List ℕ := [0x80a5c008a0c6a6,0x2e0520120c6a5,0xc5300120c6a5,0x200520120c6a5,0x180520920c6a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x3 : check [9,3,4] tails w9x3=true := by decide +kernel
private def w9x4 : List ℕ := [0xc105a01090c2a6,0x32082111cc2a5,0x20280811910c2a6,0x1c082111cc2a5,0x1a082011cc2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x4 : check [9,4,3] tails w9x4=true := by decide +kernel
private def w9x5 : List ℕ := [0x4523b0081104a6,0x412370009104a6,0x426091009104a6,0x4122f0009104a6,0x416091009104a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x5 : check [9,5,2] tails w9x5=true := by decide +kernel
private def w9x6 : List ℕ := [0x810021d01142a6,0x10001c81d42a6,0x102006020a01142a7,0x2004000701d42a7,0x2006000501d42a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x6 : check [9,6,1] tails w9x6=true := by decide +kernel
private def w9x7 : List ℕ := [0x15d8004ec5,0x12b8014ec4,0x1298014ec4,0x1278014ec4,0x1258014ec4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x7 : check [9,7,0] tails w9x7=true := by decide +kernel
private theorem row9 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([9,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k9x0
  · exact check_sound _ _ _ k9x1
  · exact check_sound _ _ _ k9x2
  · exact check_sound _ _ _ k9x3
  · exact check_sound _ _ _ k9x4
  · exact check_sound _ _ _ k9x5
  · exact check_sound _ _ _ k9x6
  · exact check_sound _ _ _ k9x7
private def w10x0 : List ℕ := [0x3d82544a4,0x3b02544a4,0x3902544a4,0x3702544a4,0xc020a000a544a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x0 : check [10,0,6] tails w10x0=true := by decide +kernel
private def w10x1 : List ℕ := [0x103000021c0082106a8,0x142e02100a106a6,0x142602100a106a6,0x181e02100a106a6,0x181600108a106a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x1 : check [10,1,5] tails w10x1=true := by decide +kernel
private def w10x2 : List ℕ := [0x8283d808c2a5,0x320414188c2a5,0x83504188c2a5,0x82e04188c2a5,0x1a0414188c2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x2 : check [10,2,4] tails w10x2=true := by decide +kernel
private def w10x3 : List ℕ := [0xc492e80cc0a5,0x125903108c0a5,0x2a0923108c0a5,0x125103108c0a5,0x1a0923108c0a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x3 : check [10,3,3] tails w10x3=true := by decide +kernel
private def w10x4 : List ℕ := [0x87b04884c4a5,0x10320912904c4a6,0x87204884c4a5,0x101c0912104c4a6,0x10140912104c4a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x4 : check [10,4,2] tails w10x4=true := by decide +kernel
private def w10x5 : List ℕ := [0x204004041c0101506a8,0x202c021089906a6,0x2024021089906a6,0x201c021089906a6,0x2014011009906a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x5 : check [10,5,1] tails w10x5=true := by decide +kernel
private def w10x6 : List ℕ := [0x23d01142a4,0x3c81d42a4,0x3901d42a4,0x3701d42a4,0xc040a0009d42a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x6 : check [10,6,0] tails w10x6=true := by decide +kernel
private theorem row10 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([10,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k10x0
  · exact check_sound _ _ _ k10x1
  · exact check_sound _ _ _ k10x2
  · exact check_sound _ _ _ k10x3
  · exact check_sound _ _ _ k10x4
  · exact check_sound _ _ _ k10x5
  · exact check_sound _ _ _ k10x6
private def w11x0 : List ℕ := [0x84d00d02a4,0x84c00d02a4,0x10120418d02a5,0x84700d02a4,0x100a0418d02a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x0 : check [11,0,5] tails w11x0=true := by decide +kernel
private def w11x1 : List ℕ := [0x12640d80104a5,0x1032080490504a6,0x2466040488104a6,0x101c080490504a6,0x10100d0490504a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x1 : check [11,1,4] tails w11x1=true := by decide +kernel
private def w11x2 : List ℕ := [0x12441e80104a5,0x32041490504a5,0x8320490504a5,0x1c041490504a5,0x14041490504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x2 : check [11,2,3] tails w11x2=true := by decide +kernel
private def w11x3 : List ℕ := [0xe481e80102a5,0x32042408902a5,0x8550408902a5,0x101c041408902a6,0x1a042408902a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x3 : check [11,3,2] tails w11x3=true := by decide +kernel
private def w11x4 : List ℕ := [0xe680d00102a5,0x1c70080388102a6,0xe690a00102a5,0x1c62080388102a6,0x1c500d0388102a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x4 : check [11,4,1] tails w11x4=true := by decide +kernel
private def w11x5 : List ℕ := [0x44d80504a4,0x8190218504a5,0x8550288504a5,0x80e0218504a5,0x80a0218504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x5 : check [11,5,0] tails w11x5=true := by decide +kernel
private theorem row11 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([11,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k11x0
  · exact check_sound _ _ _ k11x1
  · exact check_sound _ _ _ k11x2
  · exact check_sound _ _ _ k11x3
  · exact check_sound _ _ _ k11x4
  · exact check_sound _ _ _ k11x5
private def w12x0 : List ℕ := [0x93d80940a4,0x93b80940a4,0x130498940a4,0x93780940a4,0xb0498940a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x0 : check [12,0,4] tails w12x0=true := by decide +kernel
private def w12x1 : List ℕ := [0x208e1a0000d02a6,0x10470b00d42a5,0x28082200d42a5,0x10460700d42a5,0x10460500d42a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x1 : check [12,1,3] tails w12x1=true := by decide +kernel
private def w12x2 : List ℕ := [0x412241e80104a6,0x580a290400d44a6,0x4c12260200144a6,0x3c0a290400d44a6,0x14520a0400d44a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x2 : check [12,2,2] tails w12x2=true := by decide +kernel
private def w12x3 : List ℕ := [0x10921b0000504a6,0x2c052400d44a5,0xa490900d44a5,0x1e052400d44a5,0xa490500d44a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x3 : check [12,3,1] tails w12x3=true := by decide +kernel
private def w12x4 : List ℕ := [0x43d00544a4,0x160298d44a4,0x53900d44a4,0xf0298d44a4,0xa0298d44a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x4 : check [12,4,0] tails w12x4=true := by decide +kernel
private theorem row12 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([12,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k12x0
  · exact check_sound _ _ _ k12x1
  · exact check_sound _ _ _ k12x2
  · exact check_sound _ _ _ k12x3
  · exact check_sound _ _ _ k12x4
private def w13x0 : List ℕ := [0x2092d80940a5,0x6092b80940a5,0x6130490940a5,0x6092780940a5,0x60b0490940a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x0 : check [13,0,3] tails w13x0=true := by decide +kernel
private def w13x1 : List ℕ := [0x1c12221d00500a6,0x2448010b80940a6,0x5412240080940a6,0x244e010780940a6,0x2448010580940a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x1 : check [13,1,2] tails w13x1=true := by decide +kernel
private def w13x2 : List ℕ := [0x38a0061a0180102a7,0x6408290000942a6,0x1052000900942a6,0x3808290000942a6,0x1052000500942a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x2 : check [13,2,1] tails w13x2=true := by decide +kernel
private def w13x3 : List ℕ := [0x52d80d44a5,0x190210544a5,0x6042900544a5,0x60e0210544a5,0x60a0210544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x3 : check [13,3,0] tails w13x3=true := by decide +kernel
private theorem row13 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([13,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k13x0
  · exact check_sound _ _ _ k13x1
  · exact check_sound _ _ _ k13x2
  · exact check_sound _ _ _ k13x3
private def w14x0 : List ℕ := [0x12211d80940a5,0x6012021400540a6,0x2a091088940a5,0x4412021400540a6,0x3412021400540a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x0 : check [14,0,2] tails w14x0=true := by decide +kernel
private def w14x1 : List ℕ := [0x3820063a0180102a7,0x1032090008942a6,0x1012001900942a6,0x101c090008942a6,0x10120a0008942a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x1 : check [14,1,1] tails w14x1=true := by decide +kernel
private def w14x2 : List ℕ := [0xe221d00540a5,0xe380108540a5,0x4c0c031200940a6,0x22071108540a5,0x2c0c031200940a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x2 : check [14,2,0] tails w14x2=true := by decide +kernel
private theorem row14 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([14,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k14x0
  · exact check_sound _ _ _ k14x1
  · exact check_sound _ _ _ k14x2
private def w15x0 : List ℕ := [0x12012d80144a5,0x12190090144a5,0x12150090144a5,0x12110090144a5,0x120d0090144a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k15x0 : check [15,0,1] tails w15x0=true := by decide +kernel
private def w15x1 : List ℕ := [0xe022d00540a5,0xe180110540a5,0xe150110540a5,0xe110110540a5,0xe0d0110540a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k15x1 : check [15,1,0] tails w15x1=true := by decide +kernel
private theorem row15 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([15,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k15x0
  · exact check_sound _ _ _ k15x1
private def w16x0 : List ℕ := [0x13d80144a4,0x190098144a4,0x150098144a4,0x110098144a4,0xd0098144a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k16x0 : check [16,0,0] tails w16x0=true := by decide +kernel
private theorem row16 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([16,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k16x0
theorem coverage : Coverage 16 1 := by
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
  · exact row13
  · exact row14
  · exact row15
  · exact row16
end ToroidalSide52Packing.Fast.P16T1

namespace ToroidalSide52Packing.Fast.P14T2
private def tails := parts 5 2
private def w0x0 : List ℕ := [0x49ec5123,0x93d85c1124,0x81c0581364,0x12040e81364,0x14040d81364,0x40c85363,0x93e83c1124,0x92c83c1144,0x14040b81364,0x8180381364,0xa040e81364,0x81c0281364,0x14050205364,0x8180281364,0x40a85363]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,14] tails w0x0=true := by decide +kernel
private def w0x1 : List ℕ := [0x8228685324,0x10460d0581325,0x1058020581325,0x2a091306c1145,0x12150205c1165,0x9098901164,0x10460e0381325,0x12460c83c1125,0x12150383c1165,0x1050028381325,0x12270586c1145,0x12040585c1165,0x12150202c1165,0x12070583c1165,0x90202c5164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,13] tails w0x1=true := by decide +kernel
private def w0x2 : List ℕ := [0x8228e85304,0x10580d0145305,0x1007140d85305,0x26091e8105125,0x12130b8105145,0x13130101164,0x10500e0105305,0x1058028b81305,0x1213088145145,0x1006140b85305,0x16091e8105125,0x1217068105145,0x2806050101365,0x1211058145145,0x6068901164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,12] tails w0x2=true := by decide +kernel
private def w0x3 : List ℕ := [0x92316c50e4,0x10380d0149305,0x81c0949304,0x2028060e0105326,0x1018090149325,0x26060a8105145,0x10300e0109305,0x207006028b81306,0x1010090109325,0x8180909304,0x200c0a0e0105326,0x1018050149325,0xc12050105345,0x1010050109325,0x6068905144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,11] tails w0x3=true := by decide +kernel
private def w0x4 : List ℕ := [0x10270296852e5,0x10380d014d2e5,0x80c094d304,0x200c120e0109306,0x101809014d305,0x60a8909124,0x10300e010d2e5,0x10300c010d2e5,0x101009010d305,0x808090d304,0x18100a0e0109306,0x101805014d305,0xc13068109125,0x101005010d305,0x1606068109125]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,10] tails w0x4=true := by decide +kernel
private def w0x5 : List ℕ := [0x10261e09092c5,0x200e5a028d812e6,0x80b09d12e4,0x26061e8109105,0x26060b810d105,0x60a890d104,0x200c5c020b812e6,0x200c58020b812e6,0x2a0708814d105,0x80709912e4,0x16061e8109105,0xc1706810d105,0x260605810d105,0xe1105814d105,0xc0d05810d105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,9] tails w0x5=true := by decide +kernel
private def w0x6 : List ℕ := [0x1007129e852c5,0x200a160e01d12c6,0x80b09d52c4,0x26061e810d0e5,0x8130c81910e5,0x40a89910e4,0x200c100e01112c6,0x200c100c01112c6,0xa150781d10e5,0x80709952c4,0x16061e810d0e5,0x1a040c81910e5,0x1a040a81910e5,0x16050781d10e5,0x1a040681910e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x6 : check [0,6,8] tails w0x6=true := by decide +kernel
private def w0x7 : List ℕ := [0x12062e890d0a5,0x2c081e0250ec5,0x80b0a54ec4,0x127b041480ec5,0x12130b0214ec5,0x40909952c4,0x1e091d8210ec5,0x120f0b0214ec5,0x1213078214ec5,0x9078a14ec4,0x16091d8210ec5,0x120b0b0214ec5,0x1609098214ec5,0x120f058214ec5,0x1609058214ec5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x7 : check [0,7,7] tails w0x7=true := by decide +kernel
private def w0x8 : List ℕ := [0xc08149f048c5,0x12380e820cae5,0x80c0a50ae4,0x1812130e82108c6,0x12180a8210ae5,0x6098a148c4,0x22091e820cae5,0x12110c0210ae5,0x22090a8210ae5,0x9088a10ae4,0x1a091e820cae5,0x120d0c0210ae5,0x1a090a8210ae5,0x1a09088210ae5,0x1a09068210ae5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x8 : check [0,8,6] tails w0x8=true := by decide +kernel
private def w0x9 : List ℕ := [0xa291d8a08ec5,0x2e091e8208905,0x2e090b820c905,0x14125b040c80ee6,0x2e0909820c905,0x5098a10ee4,0x20091e8208905,0x12100b820c905,0x200909820c905,0x9080a0c904,0x16091e8208905,0x2e0905820c905,0x121306020c905,0x200905820c905,0x120c05820c905]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x9 : check [0,9,5] tails w0x9=true := by decide +kernel
private def w0x10 : List ℕ := [0xe28049684ae5,0x5c12060e8208906,0x32090c8208d25,0xe350e820cae5,0xc1709820c905,0x6098a0c904,0x1812100e8208906,0x1c090c8208d25,0xc1308020c905,0x9070a08d24,0x240c0c0e8208906,0x1219050208d25,0xc1306020c905,0x120e050208d25,0x1a09050208d25]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x10 : check [0,10,4] tails w0x10=true := by decide +kernel
private def w0x11 : List ℕ := [0x62497048e4,0x182e090e8204926,0x2c090b0204f45,0xc330e8208905,0xc17098208925,0x6198a08904,0x1820090e8204926,0x1e090b0204f45,0xc13080208925,0xf148204f44,0x18120c0e8204926,0x1216050204f45,0xc13060208925,0x1e09050204f45,0x9050a04f44]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x11 : check [0,11,3] tails w0x11=true := by decide +kernel
private def w0x12 : List ℕ := [0x6248f04904,0x2e061e8204925,0x19148200d64,0xc530e8204905,0xc17098204945,0xc08130cc4905,0xc300e8204925,0x320e048200d65,0xc10098204945,0xe148200d64,0x16061e8204925,0x3209050200d65,0xc13060204945,0x1c09050200d65,0x9050a00d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x12 : check [0,12,2] tails w0x12=true := by decide +kernel
private def w0x13 : List ℕ := [0x6248704924,0x2e06148700945,0x40c8a00d64,0xc480e04c0925,0x819048480d65,0xc080314c4905,0x2006148700945,0x80e0c8200d65,0x80e048480d65,0x4070a00d64,0xc29060700945,0x819048280d65,0x809050480d65,0x80e048280d65,0x4048284d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x13 : check [0,13,1] tails w0x13=true := by decide +kernel
private def w0x14 : List ℕ := [0x31f04923,0x19020e80d64,0x20e44d63,0x63e04c0924,0x19020c80d64,0x41a8480d64,0xe020e80d64,0x19070104d64,0xe020c80d64,0x20b84d63,0xa020e80d64,0x19050104d64,0x41a8280d64,0xe050104d64,0x20a84d63]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x14 : check [0,14,0] tails w0x14=true := by decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 14) : ∀v∈tails,Evidence ([0,b,14-b]++v) := by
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
  · exact check_sound _ _ _ k0x13
  · exact check_sound _ _ _ k0x14
private def w1x0 : List ℕ := [0x41685324,0x4082d0581325,0x12010c85c1165,0x12030986c1165,0x12030a85c1165,0x90184c5164,0x4082e0381325,0x2091c83c1145,0x12030a83c1165,0x12010883c1165,0x12030586c1165,0x12030c82c1165,0x12030a82c1165,0x12030882c1165,0x90182c5164]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,13] tails w1x0=true := by decide +kernel
private def w1x1 : List ℕ := [0x12270086c5125,0x2448010d85c1126,0x2472070085c1126,0x202806000681346,0x2a040085c1165,0x14130001364,0x2448010e83c1126,0x204c000c0381326,0x2a070083c1165,0x2462040083c1126,0x200c00050681346,0xe00050581365,0x2806000281365,0xc00050381365,0x6000285364]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,12] tails w1x1=true := by decide +kernel
private def w1x2 : List ℕ := [0x408128e85305,0x10380d0145306,0x407140d85305,0x2004140e0105326,0x4120c0145345,0x1098905144,0x10300e0105306,0xc1239030bc1106,0x412080105345,0x406140b85305,0x20000c0e0105326,0x217068105145,0x215058105145,0x611058145145,0x3020ac5144]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,11] tails w1x2=true := by decide +kernel
private def w1x3 : List ℕ := [0x4081296852e5,0x2004180d0149306,0x10000c0949305,0x500c000e0105326,0x418090149325,0x20a0909324,0x2004100e0109306,0x40600c00028b81307,0x410090109325,0x1000080909305,0x18000a0e0105326,0x418050149325,0x412060109325,0x410050109325,0x60909324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,10] tails w1x3=true := by decide +kernel
private def w1x4 : List ℕ := [0x200e000296852e6,0x2004180d014d2e6,0xc094d304,0x1800120e0109306,0x41809014d305,0x20a090d304,0x2004100e010d2e6,0x2000100c010d2e6,0x41009010d305,0x8090d304,0x80c0a0e0109306,0x41805014d305,0x1406010d305,0x41005010d305,0x6090d304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,9] tails w1x4=true := by decide +kernel
private def w1x5 : List ℕ := [0x2004061e09092c6,0xa5c038e012e6,0x20c09512e4,0x1404120e01cd2e6,0x2170981110e5,0x20a09112e4,0x85a030c012e6,0xc0c4f020e410e6,0x20f0981d10e5,0x20809112e4,0x280a000e01cd2e6,0xc0c01512e5,0x4140601112e5,0xc0801112e5,0x609112e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x5 : check [1,5,8] tails w1x5=true := by decide +kernel
private def w1x6 : List ℕ := [0x406121f052c5,0x1c00180d01512c6,0x20c09552c4,0x80c140e01112c6,0x2170981150c5,0x20a09152c4,0x1800100e01112c6,0x1806170781110c6,0x20f0981d50c5,0x20809152c4,0x18000c0e01112c6,0x40c0c01552c5,0x4140601152c5,0x40c0801152c5,0x609152c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x6 : check [1,6,7] tails w1x6=true := by decide +kernel
private def w1x7 : List ℕ := [0x408149f048c5,0x412170e82108c6,0x10b8a148c4,0x2404130e82108c6,0x6150c0214ac5,0x1098a148c4,0x810100e02508c6,0x6110c0214ac5,0x615088214ac5,0x2080a548c4,0x24040b0e82108c6,0x2170582148c5,0x20b0982148c5,0x20b0802148c5,0x1058a148c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x7 : check [1,7,6] tails w1x7=true := by decide +kernel
private def w1x8 : List ℕ := [0x1006091d8a08cc6,0xc12180e820cae6,0x20c0a50ae4,0xc125d040d00ae6,0x6180a8210ae5,0x30a8a10ae4,0x2404110e820cae6,0x6110c0210ae5,0x615088210ae5,0x3088a10ae4,0x3412030e820cae6,0x60d0c0210ae5,0x40d0a8210ae5,0x611068210ae5,0x2068a10ae4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x8 : check [1,8,5] tails w1x8=true := by decide +kernel
private def w1x9 : List ℕ := [0x1412000416c4ee6,0x5c12020e8208906,0x30c8a0cd04,0x1402130d820cee6,0x6190a820cd05,0xa8a0cd04,0x2404100e8208906,0x60e0c820cd05,0x61507020cd05,0x3070a0cd04,0x4120c0e8208906,0x21705820c905,0x21306020c905,0x21005820c905,0x68a0cd04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x9 : check [1,9,4] tails w1x9=true := by decide +kernel
private def w1x10 : List ℕ := [0x407149684ae5,0x6012020e8204b26,0x10b0a08f24,0x1402130d8208f06,0x217098208925,0xa00098a08f05,0x4412020e8204b26,0x2100b8208925,0x213080208925,0x1078a08f24,0x24040c0e8204b26,0x618068208b25,0x615060208b25,0x411068208b25,0x58a08f24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x10 : check [1,10,3] tails w1x10=true := by decide +kernel
private def w1x11 : List ℕ := [0x4148e84d05,0x1402160d8204f26,0x10b8a04944,0x8350d8204d06,0x417098204945,0x609120c84d05,0x14020f0d8204f26,0x2100b8204945,0x210098204945,0x1080a04944,0x14000b0d8204f26,0x417058204945,0x213060204945,0x210058204945,0x2040ac4944]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x11 : check [1,11,2] tails w1x11=true := by decide +kernel
private def w1x12 : List ℕ := [0xa280086c4f25,0x103209000680d46,0x19148000d64,0x1452000d8480f26,0x3009010500b65,0x609021484d05,0x101c09000680d46,0x3011048080b65,0x2209010500b65,0xe148000d64,0x101200050680d46,0x3209000280d65,0x1200050480d65,0x1c09000280d65,0x9000284d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x12 : check [1,12,1] tails w1x12=true := by decide +kernel
private def w1x13 : List ℕ := [0x296c4f24,0x8000c8680d65,0x4000644d64,0x2052d8480f25,0xe030c0500b65,0x8000a8480d65,0x803070680d65,0xe020c0440b65,0xe03088500b65,0x4018384d64,0x803050680d65,0x8030c8280d65,0x8030a8280d65,0x803070280d65,0x4018284d64]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x13 : check [1,13,0] tails w1x13=true := by decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 13) : ∀v∈tails,Evidence ([1,b,13-b]++v) := by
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
  · exact check_sound _ _ _ k1x12
  · exact check_sound _ _ _ k1x13
private def w2x0 : List ℕ := [0x8100e85324,0x12231d85c1125,0x19008dc1164,0x14000e81364,0x140c0005364,0x18cc5163,0x12231e83c1125,0x1219008bc1145,0x14080005364,0x11008bc1164,0xc000e81364,0x18050005364,0x14060005364,0x10050005364,0x18ac5163]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,12] tails w2x0=true := by decide +kernel
private def w2x1 : List ℕ := [0x1006000e85325,0x200c001d0581326,0x203006000d81326,0x2806000e81345,0xe12000d81345,0x2a04098045145,0x200c001e0381326,0x200c18000b81326,0xc12000b81345,0x202007000b81326,0x1806000e81345,0x1807000d81345,0x2806050005345,0x1806000b81345,0x6040082c5145]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,11] tails w2x1=true := by decide +kernel
private def w2x2 : List ℕ := [0x1006100e85305,0x2030001d0145306,0x1007100d85305,0x2a011e8105125,0x2617018905125,0x14130805324,0x2020001e0105306,0x200c38000b81306,0x260f018905125,0x1006100b85305,0x1a011e8105125,0x1617018905125,0x2a0b020845125,0x160f018905125,0x2130a85324]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,10] tails w2x2=true := by decide +kernel
private def w2x3 : List ℕ := [0x10021296852e5,0x2e031e8109105,0x1c0949304,0x26031e8109105,0x2617018909105,0x21a0909304,0x22011e8149105,0x640e01130bc1106,0x260f018909105,0x180909304,0x1a011e8109105,0x1617018909105,0x1a13008909105,0x160f018909105,0x160909304]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,9] tails w2x3=true := by decide +kernel
private def w2x4 : List ℕ := [0x8011316c50e5,0x30001d014d2e5,0x11c898d0e4,0x28001d014d2e5,0x301400094d2e5,0x31a898d0e4,0x20001e010d2e5,0x301000094d2e5,0x281000094d2e5,0x11789cd0e4,0x18001d014d2e5,0x181800094d2e5,0x181400094d2e5,0x181000094d2e5,0x116898d0e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x4 : check [2,4,8] tails w2x4=true := by decide +kernel
private def w2x5 : List ℕ := [0xa231d89c90c5,0x360e01d12c5,0x31c89910c4,0x320d01912c5,0x320b01912c5,0x31a89910c4,0x2e0d01912c5,0x1c160109912c5,0x1c120109912c5,0x11789d10c4,0x2a0d01912c5,0x14160109912c5,0x14120109912c5,0x140e0109912c5,0x11689910c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x5 : check [2,5,7] tails w2x5=true := by decide +kernel
private def w2x6 : List ℕ := [0x2291e8a0c8a5,0x360e0254ea5,0x11b8a148a4,0x320e0254ea5,0x36090254ea5,0x1198a148a4,0x22f0d8214ea5,0x36078254ea5,0x32078254ea5,0x2180a548a4,0x2a0e0254ea5,0x22b0b0214ea5,0x32050254ea5,0x22f058214ea5,0x401058a148a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x6 : check [2,6,6] tails w2x6=true := by decide +kernel
private def w2x7 : List ℕ := [0x12221e8a088c5,0x360e0250ec5,0x11b8a108c4,0x2330d8210ec5,0x2617000a10ec5,0x1198a108c4,0x22f0d8210ec5,0x22f0b0210ec5,0x260f000a10ec5,0x2300782108c5,0x22b0d8210ec5,0x1617000a10ec5,0x1613000a10ec5,0x160f000a10ec5,0x2158a108c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x7 : check [2,7,5] tails w2x7=true := by decide +kernel
private def w2x8 : List ℕ := [0x12001416c4ee5,0x32001d820cce5,0x11b0a0cee4,0x2a001d820cce5,0x3215000a0cce5,0x198a0cee4,0x62e0d820cce5,0x3211000a0cce5,0x2a11000a0cce5,0x1178a0cee4,0x1a001d820cce5,0x1a19000a0cce5,0x1a15000a0cce5,0x1a11000a0cce5,0x158a0cee4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x8 : check [2,8,4] tails w2x8=true := by decide +kernel
private def w2x9 : List ℕ := [0xa011416c4ee5,0x32001d8208d05,0x11b0a08f04,0x2a001d8208d05,0x3215000a08d05,0x198a08f04,0x62e0d8208d05,0x3211000a08d05,0x2a00170208d05,0x1178a08f04,0x14031d8208d05,0x1419018a08d05,0x1a15000a08d05,0x1a11000a08d05,0x158a08f04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x9 : check [2,9,3] tails w2x9=true := by decide +kernel
private def w2x10 : List ℕ := [0xa08108ec4f05,0x2c011d8204f25,0x16140844f24,0x102a001d8204d06,0x2616000a04f25,0xa09100c84f05,0x1e001d8204f25,0x1e16048804f25,0x1e13000a04f25,0xf148804f24,0x14011d8204f25,0x1616048804f25,0x1613000a04f25,0x1e0a048804f25,0x1148a84f24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x10 : check [2,10,2] tails w2x10=true := by decide +kernel
private def w2x11 : List ℕ := [0xe09010e84b25,0x2e09010f00945,0x17140044944,0x1c12021e8500b26,0x1017008cc0945,0x1207110d04b05,0x2009010f00945,0x20080b8044945,0x2008008cc0945,0x10140044944,0x1609010f00945,0x18080b8044945,0x1808008cc0945,0x2008058044945,0x4080082c4945]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x11 : check [2,11,1] tails w2x11=true := by decide +kernel
private def w2x12 : List ℕ := [0x5100ec4f24,0x19000e80d64,0x10dc4963,0xc221e04c0925,0x190a8004d64,0x14008cc0964,0xe000e80d64,0xe0c8004d64,0xe0a8004d64,0x8c04963,0xd000e80d64,0x19068004d64,0x15050004d64,0xe068004d64,0x10ac4963]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x12 : check [2,12,0] tails w2x12=true := by decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 12) : ∀v∈tails,Evidence ([2,b,12-b]++v) := by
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
  · exact check_sound _ _ _ k2x11
  · exact check_sound _ _ _ k2x12
private def w3x0 : List ℕ := [0x8001685324,0x10022d0581325,0x190095c1144,0x150096c1144,0x150c8049144,0xa8849143,0x10022e0381325,0x190093c1144,0x15088049144,0x110093c1144,0xd0096c1144,0xd0c8049144,0x15068049144,0xd088049144,0x68849143]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,11] tails w3x0=true := by decide +kernel
private def w3x1 : List ℕ := [0x70096c5124,0x8012d85c1125,0x32070095c1125,0x540e011d8041126,0x2a070c8049125,0x2a04098049125,0x8012e83c1125,0xe190093c1125,0x2a04088049125,0x22040093c1125,0x340e011d8041126,0x1a070c8049125,0x1a040a8049125,0x1a04088049125,0xd120049124]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,10] tails w3x1=true := by decide +kernel
private def w3x2 : List ℕ := [0x71096c5104,0x2e032e8105105,0x41095c5104,0x26032e8105105,0xc26071c8045106,0x41094c5104,0x22012e8145105,0xe390093c1105,0xc2604188045106,0x71093c5104,0x1a012e8105105,0x1a071c8049105,0x1a15020849105,0x1a04188049105,0xd120849104]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,9] tails w3x2=true := by decide +kernel
private def w3x3 : List ℕ := [0x72096c50e4,0x2e032e81090e5,0x171191090e4,0x26032e81090e5,0x2e130191090e5,0x131191090e4,0x22012e81490e5,0x2e0f0191090e5,0x4260f0189090e6,0x111091490e4,0x1a012e81090e5,0x16170191090e5,0x1a042980490e5,0x160f0191090e5,0xb1191090e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x3 : check [3,3,8] tails w3x3=true := by decide +kernel
private def w3x4 : List ℕ := [0x80c001e09092c6,0x830001d014d2c6,0x161111cd2c4,0x828001e010d2c6,0x2c120111cd2c5,0x2909cd2c4,0x820001e010d2c6,0x201800110d2c5,0x201400110d2c5,0x1010110d2c4,0x818001e010d2c6,0x14160111cd2c5,0x14120111cd2c5,0x140e0111cd2c5,0xa1111cd2c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x4 : check [3,4,7] tails w3x4=true := by decide +kernel
private def w3x5 : List ℕ := [0x1404000e09cd2a7,0x560e01d12a5,0x22c09512a4,0x4540d01512a5,0x828170009112a6,0x2909912a4,0x4500e01112a5,0x820170009112a6,0x240f0109d12a6,0x22809112a4,0x44c0d01512a5,0x818170009112a6,0x14120109d12a6,0x8200c0009112a6,0x21509912a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x5 : check [3,5,6] tails w3x5=true := by decide +kernel
private def w3x6 : List ℕ := [0x82400010d8a0cea7,0x560e0250ea5,0x2560b8210ea5,0x2530d8210ea5,0x42617000a10ea6,0x1298a10ea4,0x24f0d8210ea5,0x24f0b0210ea5,0x4260f000a10ea6,0x1278a10ea4,0x24b0d8210ea5,0x41617000a10ea6,0x4260b000a10ea6,0x4160f000a10ea6,0x200158a10ea5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x6 : check [3,6,5] tails w3x6=true := by decide +kernel
private def w3x7 : List ℕ := [0xc12021e8a08ac6,0x6580e820cac5,0x32c0a0cac4,0xc2a021e820cac6,0x2a1901120cac5,0x1511120cac4,0xc22021e820cac6,0xc2219010a0cac6,0x2a1101120cac5,0x3288a0cac4,0xc1a021e820cac6,0x1a1901120cac5,0x1a1501120cac5,0x1a1101120cac5,0xd11120cac4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x7 : check [3,7,4] tails w3x7=true := by decide +kernel
private def w3x8 : List ℕ := [0x9211684ae4,0x6580e8208ae5,0x32c0a08ae4,0x2a022e8208ae5,0x2a19011208ae5,0x15111208ae4,0x22022e8208ae5,0xc2219010a08ae6,0x2a11011208ae5,0x11111208ae4,0x18032e8208ae5,0x1a092c0088ae5,0x1a15011208ae5,0x18082880c8ae5,0xd111208ae4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x8 : check [3,8,3] tails w3x8=true := by decide +kernel
private def w3x9 : List ℕ := [0x9111684b04,0x830031e8204b06,0x9111604b04,0x2a022e8204b05,0xc2a18010a04b06,0x9111504b04,0x22022e8204b05,0xc2218048884b06,0x2215011204b05,0x8119444b04,0x18032e8204b05,0x1a091c0088b05,0x1a15011204b05,0x1a11048888b05,0xd148888b04]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x9 : check [3,9,2] tails w3x9=true := by decide +kernel
private def w3x10 : List ℕ := [0x9011684b24,0x10032e8640b25,0x181400c8b24,0x12022e8500b25,0x12022a05c0925,0xa09001484f05,0x12022d0400b25,0x20080b8048925,0x1001298400925,0x11148088b24,0x3412021d0080b26,0x1a090c0088b25,0x1a09011500b25,0x1a09088088b25,0xd148088b24]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x10 : check [3,10,1] tails w3x10=true := by decide +kernel
private def w3x11 : List ℕ := [0x50016c4f24,0x17011700944,0xb8888943,0xa012d8480f25,0x17098088944,0x140094c0944,0x10009700944,0x100b8048944,0x100a0048944,0x80848943,0xc009700944,0xc0b8048944,0xc0a0048944,0x10060048944,0x60848943]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x11 : check [3,11,0] tails w3x11=true := by decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 11) : ∀v∈tails,Evidence ([3,b,11-b]++v) := by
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
  · exact check_sound _ _ _ k3x10
  · exact check_sound _ _ _ k3x11
private def w4x0 : List ℕ := [0x9ec5123,0x33d85c1124,0x19009dc1124,0x2a012d8041125,0x150c804d124,0xa884d123,0x33e83c1124,0x19009bc1124,0x1508804d124,0x11009bc1124,0x16032d8041125,0xd0c804d124,0xd0a804d124,0xd08804d124,0x6884d123]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,10] tails w4x0=true := by decide +kernel
private def w4x1 : List ℕ := [0x7009ec5104,0x8013d85c1105,0x8030095c5105,0xc033d84c1105,0xc0e19098049106,0xc0815098049106,0x8013e83c1105,0xe19009bc1105,0xc0811098049106,0xe030093c5105,0x1c06012d82c1106,0x1a070c804d105,0x1a040a804d105,0x1a0408804d105,0x1a0406804d105]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,9] tails w4x1=true := by decide +kernel
private def w4x2 : List ℕ := [0x7109ec50e4,0x1c72011d80450e6,0x6041095c50e5,0x1c6a011d80450e6,0xc0e390980490e6,0xc08350980490e6,0x1062011e80450e6,0x2e0f0199050e5,0xc08310980490e6,0x6071093c50e5,0x340e211d80450e6,0x1a1903884d0e5,0x1a1502084d0e5,0x1a1102084d0e5,0xd12084d0e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x2 : check [4,2,8] tails w4x2=true := by decide +kernel
private def w4x3 : List ℕ := [0x23e09092c4,0x8b01a0001492c6,0x161119c92c4,0x1000681a0101492c7,0x80c580900092c6,0x80c540900092c6,0x47a0801492c5,0x30100019492c5,0x80e500900092c6,0x101019092c4,0x28045a0101492c6,0x18180019492c5,0x18140019492c5,0x18100019492c5,0xc1019092c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x3 : check [4,3,7] tails w4x3=true := by decide +kernel
private def w4x4 : List ℕ := [0x13d89cd0a4,0xcb21b00818d0a6,0x21711910d0a5,0x1804661b0081cd0a7,0x8750c004d0a5,0x40129890d0a5,0x67b08818d0a5,0xe7907004d0a5,0xe7507004d0a5,0x41e1001910d0a6,0x82c063b0081cd0a7,0x42e0b01910d0a6,0x4161301910d0a6,0x4161001910d0a6,0x20b11910d0a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x4 : check [4,4,6] tails w4x4=true := by decide +kernel
private def w4x5 : List ℕ := [0x3d0991284,0x10006c1c0001d1287,0x87017000911286,0x808681c010111287,0x86e14000911286,0x2002909d1285,0x7c0701d1285,0x6c0f0109d1286,0x86014000911286,0x2280911285,0x200800181c010111288,0x303001100911286,0x2824021089d1286,0x302001100911286,0x4211509d1285]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x5 : check [4,5,5] tails w4x5=true := by decide +kernel
private def w4x6 : List ℕ := [0x13e8a0c8a4,0x10046e1d00820c8a7,0x12770b008c8a5,0x4a61d01020c8a6,0x8301200924c8a6,0x21311120c8a5,0x27d07820c8a5,0x107808804c8a5,0x41e1501120c8a6,0x107008804c8a5,0x82c043d00820c8a7,0x4161701120c8a6,0x4260b01120c8a6,0x4160f01120c8a6,0x20b11120c8a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x6 : check [4,6,4] tails w4x6=true := by decide +kernel
private def w4x7 : List ℕ := [0x13e8a088c4,0x10046e1d0082088c7,0x810580b80488c6,0x4a61d0102088c6,0x2617011a088c5,0x13111a088c4,0x27d0782088c5,0x810500b80488c6,0x260f011a088c5,0x4124f0800888c6,0x30025d0082088c6,0x1617011a088c5,0x1613011a088c5,0x160f011a088c5,0xb111a088c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x7 : check [4,7,3] tails w4x7=true := by decide +kernel
private def w4x8 : List ℕ := [0x9111f048e4,0x2472001d0004ce6,0x810380b80488e6,0x1854003b000204ce7,0x72091a8004ce6,0x4081094c48e5,0x2462001d0004ce6,0xc1239070008ce6,0xc5c091a8004ce6,0x4122f0800888e6,0x3412201d0004ce6,0x1a1904880cce5,0x1a091a800cce5,0x1a1104880cce5,0xc14084c8e4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x8 : check [4,8,2] tails w4x8=true := by decide +kernel
private def w4x9 : List ℕ := [0x9001e84d04,0x12003d0640d05,0x619148008d05,0x12003d8480d05,0xc32090a8008d06,0x1203001484d05,0x12003d0380d05,0xc1219070008d06,0x1c080900c8d06,0xc1211070008d06,0x2406002d0280d06,0x1a090c800cd05,0x1a090a800cd05,0x1a0908800cd05,0x1a0906800cd05]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x9 : check [4,9,1] tails w4x9=true := by decide +kernel
private def w4x10 : List ℕ := [0x1ec4f23,0x3d85c0f24,0xb084cf23,0x13d8480f24,0x1609004cf24,0x13001c80f24,0x13e0380f24,0xf0b800cf24,0xf09800cf24,0x7880cf23,0x14012d8000f25,0xb0b800cf24,0xb09800cf24,0xb07800cf24,0x5880cf23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x10 : check [4,10,0] tails w4x10=true := by decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 10) : ∀v∈tails,Evidence ([4,b,10-b]++v) := by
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
  · exact check_sound _ _ _ k4x9
  · exact check_sound _ _ _ k4x10
private def w5x0 : List ℕ := [0xa6c5103,0x34d85c1104,0xc8851103,0x34d84c1104,0x6150c804d105,0x30a884d104,0x34e83c1104,0x1900a3c1104,0x61508804d105,0x88851103,0x34d82c1104,0xd0c8051104,0xd0a8051104,0xd088051104,0x68851103]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,9] tails w5x0=true := by decide +kernel
private def w5x1 : List ℕ := [0x700a6c50e4,0x181c32011d80450e7,0x70c88510e4,0x181c2a011d80450e7,0xe190a80510e5,0x6040a884d0e5,0x181022011d80450e7,0x184432011280450e7,0x8110a80510e5,0x40888510e4,0x181c1a011d80450e7,0x1a070c80510e5,0x1a040a80510e5,0x1a040880510e5,0x1a040680510e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x1 : check [5,1,8] tails w5x1=true := by decide +kernel
private def w5x2 : List ℕ := [0x61026852c4,0x101870001d00052c7,0x61c08112c4,0x101868001d00052c7,0xe390a80510c5,0x4061a080d2c5,0x101860001d00052c7,0xca2190288450c6,0x8310a80510c5,0x71808112c4,0x10300c201d00052c7,0x18180308112c5,0x18061a00112c5,0x18100388112c5,0xc1308112c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x2 : check [5,2,7] tails w5x2=true := by decide +kernel
private def w5x3 : List ℕ := [0x24d09492a4,0x8560d80912a5,0x42b08912a4,0x8520d80912a5,0xa520c80912a5,0x6062a080d2a5,0xa4e0d80912a5,0x8560780912a5,0x8520780912a5,0x52708912a4,0x14042d80912a5,0x14052c80912a5,0x18300c410900092a7,0x14042780912a5,0xa1119892a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x3 : check [5,3,6] tails w5x3=true := by decide +kernel
private def w5x4 : List ℕ := [0x43d8a50484,0x8760d8250485,0x43b0a50484,0x87b090250485,0xa720c8250485,0x2124081209824c487,0xa6e0d8250485,0x876078250485,0x872078250485,0x5370a50484,0x129b05010c485,0x1414042c8250486,0x129305010c485,0x101405278250486,0x140945810c485]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x4 : check [5,4,5] tails w5x4=true := by decide +kernel
private def w5x5 : List ℕ := [0x83e0950684,0x107c0c0150685,0x10780b8150685,0x18107c0a014c686,0x10770a0150685,0xc9309020c685,0x10700e0150685,0x10700b8150685,0x106f090190685,0x8380950684,0x18107c05014c686,0x106c0b8150685,0x4118101405814c687,0x106a078190685,0x4118100b06014c687]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x5 : check [5,5,4] tails w5x5=true := by decide +kernel
private def w5x6 : List ℕ := [0x14d8a08ea4,0x12570e8010ea5,0x92b8810ea4,0x27b098208ea6,0x10520c8050ea5,0x213101a08ea5,0x124f0e8010ea5,0x1257080010ea5,0x1253080010ea5,0x124f080010ea5,0x16092e8010ea5,0x14082c8050ea5,0x16092a8010ea5,0x1609280010ea5,0x20b101a08ea5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x6 : check [5,6,3] tails w5x6=true := by decide +kernel
private def w5x7 : List ℕ := [0x810a7048c4,0x102070011e00448c7,0x81c08508c4,0x21400412140e00448c8,0x850340b80488c6,0x10221094c48c5,0x102060011e00448c7,0x10380800508c5,0x452330800888c6,0x91788908c4,0x103010211e00448c7,0x18180408508c5,0x18081a00508c5,0x18081800508c5,0xc1408508c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x7 : check [5,7,2] tails w5x7=true := by decide +kernel
private def w5x8 : List ℕ := [0x800a7048e4,0x102030011e00448e7,0x80c08508e4,0x102028011e80448e7,0x850140b80488e6,0x10021094c48e5,0x102020011e00448e7,0x10180800508e5,0x860080a00488e6,0x90788908e4,0x602004011e00448e7,0x18080c00508e5,0x18080a00508e5,0x18080800508e5,0x18080600508e5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x8 : check [5,8,1] tails w5x8=true := by decide +kernel
private def w5x9 : List ℕ := [0xa704903,0x24e05c0904,0xc0850903,0x24e04c0904,0x21709808c905,0xa0850903,0x14e0400904,0x4100c004c905,0x4100a004c905,0x78890903,0x24e02c0904,0xc0c0050904,0xc0a0050904,0xc080050904,0x60850903]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x9 : check [5,9,0] tails w5x9=true := by decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 9) : ∀v∈tails,Evidence ([5,b,9-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
  · exact check_sound _ _ _ k5x1
  · exact check_sound _ _ _ k5x2
  · exact check_sound _ _ _ k5x3
  · exact check_sound _ _ _ k5x4
  · exact check_sound _ _ _ k5x5
  · exact check_sound _ _ _ k5x6
  · exact check_sound _ _ _ k5x7
  · exact check_sound _ _ _ k5x8
  · exact check_sound _ _ _ k5x9
private def w6x0 : List ℕ := [0x300a6c50e4,0xc72011d80450e6,0xc88550e3,0xc6a011d80450e6,0x190a80550e4,0x31a884d0e4,0xc62011d80450e6,0x190880550e4,0x110a80550e4,0x888550e3,0xc5a011d80450e6,0xd0c80550e4,0xd0a80550e4,0xd0880550e4,0x688550e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x0 : check [6,0,8] tails w6x0=true := by decide +kernel
private def w6x1 : List ℕ := [0xc020026852c5,0x20300830001d00052c8,0x60c08152c4,0x20300828001d00052c8,0xc180a00152c5,0x4260a080d2c5,0x109820001d00052c7,0xc180800152c5,0xe100a00152c5,0x70808152c4,0x109818001d00052c7,0xc0c0c00152c5,0xc0c0a00152c5,0xe0c0800152c5,0x18060600152c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x1 : check [6,1,7] tails w6x1=true := by decide +kernel
private def w6x2 : List ℕ := [0x10521b14024c4a6,0x8360d82544a5,0x41b0a544a4,0x10521b0902504a6,0x8360902544a5,0x10640919824c4a6,0xa2e0d82544a5,0x8360702544a5,0xa2e0902544a5,0x5170a544a4,0x14041d82544a5,0x1416020a544a5,0x14041902544a5,0x140e020a544a5,0xa120a544a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x2 : check [6,2,6] tails w6x2=true := by decide +kernel
private def w6x3 : List ℕ := [0x42d0a102a4,0x1032071d02102a6,0x72c8a102a4,0x85a0a82102a5,0xe590a82102a5,0x20a00e1509020c2a7,0x1c22041d02102a6,0x8590882102a5,0x8510a82102a5,0x4288a102a4,0x1a042d02102a5,0x1c1a19020a102a6,0x1c1a041a82102a6,0x101a11038a102a6,0x1004268a0c2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x3 : check [6,3,5] tails w6x3=true := by decide +kernel
private def w6x4 : List ℕ := [0x93d890c4a4,0x127b0b010c4a5,0x93b090c4a4,0x127b09810c4a5,0x127609810c4a5,0x87209824c4a5,0x127b07810c4a5,0x245e1604890c4a6,0x127307810c4a5,0x937890c4a4,0x127b05810c4a5,0x127605810c4a5,0x24660a04890c4a6,0x245e0a04890c4a6,0x160a04990c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x4 : check [6,4,4] tails w6x4=true := by decide +kernel
private def w6x5 : List ℕ := [0x92d89104a4,0x125b0b81104a5,0x12560b81104a5,0x12530d81104a5,0x12560981104a5,0xa0929890c4a5,0x124f0d81104a5,0x124f0b01104a5,0x12530781104a5,0x92789104a4,0x16092d81104a5,0x2c12160489104a6,0x16092a81104a5,0x124f0581104a5,0x2c0a0a04910c4a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x5 : check [6,5,3] tails w6x5=true := by decide +kernel
private def w6x6 : List ℕ := [0xe081d09102a5,0x10380d01142a5,0x81c09142a4,0x10320d01d42a5,0x10380a01142a5,0xe081a09102a5,0x102e0d01d42a5,0x10380881142a5,0x10340881142a5,0x81709d42a4,0x14081d01d42a5,0x18180409142a5,0x18140409142a5,0x18081881142a5,0xc1409142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x6 : check [6,6,2] tails w6x6=true := by decide +kernel
private def w6x7 : List ℕ := [0x40800a7048c5,0x10a030011e00448c7,0x80c08548c4,0x10a028011e00448c7,0x10180a00548c5,0x810021094c48c6,0x10a020011e00448c7,0x10180800548c5,0x10140800548c5,0x90788948c4,0x10a018011e00448c7,0x100c0c00548c5,0x18080a00548c5,0x100c0800548c5,0x18080600548c5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x7 : check [6,7,1] tails w6x7=true := by decide +kernel
private def w6x8 : List ℕ := [0x200a7048e4,0x870011e00448e6,0xc08548e3,0x868011e00448e6,0x180a00548e4,0xa08548e3,0x860011e00448e6,0x180800548e4,0x140800548e4,0x788948e3,0x858011e00448e6,0xc0c00548e4,0xc0a00548e4,0xc0800548e4,0x608548e3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k6x8 : check [6,8,0] tails w6x8=true := by decide +kernel
private theorem row6 (b : ℕ) (h:b ≤ 8) : ∀v∈tails,Evidence ([6,b,8-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k6x0
  · exact check_sound _ _ _ k6x1
  · exact check_sound _ _ _ k6x2
  · exact check_sound _ _ _ k6x3
  · exact check_sound _ _ _ k6x4
  · exact check_sound _ _ _ k6x5
  · exact check_sound _ _ _ k6x6
  · exact check_sound _ _ _ k6x7
  · exact check_sound _ _ _ k6x8
private def w7x0 : List ℕ := [0x21026852c4,0x8b0001d00052c6,0x20c08152c4,0x8a8001d00052c6,0x6190a80550c5,0x22a080d2c4,0x8a0001d00052c6,0x6190880550c5,0x6110a80550c5,0x20808152c4,0x898001d00052c6,0x40c0c00152c5,0x40c0a00152c5,0x40c0800152c5,0x20608152c4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x0 : check [7,0,7] tails w7x0=true := by decide +kernel
private def w7x1 : List ℕ := [0x2024001b14024c4a7,0x1000160d82544a6,0x8000b0a544a5,0x2024001b0902504a7,0x1402170982146a6,0x2000240919824c4a7,0x14000e0d82544a6,0x40a170782146a6,0x18020f0982146a6,0xa00070a544a5,0x80a0d82544a6,0x1406160502544a6,0x10020a0902544a6,0x10020e0502544a6,0x801050a544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x1 : check [7,1,6] tails w7x1=true := by decide +kernel
private def w7x2 : List ℕ := [0x41d8a504a5,0x106c1b0002504a6,0x41b0a504a5,0x83b0902504a6,0x80c380a02500a6,0x404810001209824c4a8,0x145c1b0002504a6,0x80c380802500a6,0x40e300a02500a6,0x5170a504a5,0x14041d82504a6,0x41416020a504a6,0x414041902504a6,0x4140e020a504a6,0x204150a504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x2 : check [7,2,5] tails w7x2=true := by decide +kernel
private def w7x3 : List ℕ := [0x2052e0a0c6a5,0x28082e1c028a0c6a7,0x4052b8a0c6a5,0x40c5c09020c6a6,0x42e0529020c6a6,0x40c5309020c6a6,0x30001e1c030a0c6a7,0x10182e0f028a0c6a7,0x41e0629020c6a6,0x6278a0c6a5,0x1018161c028a0c6a7,0x161603120c6a6,0xc5205820c6a6,0x8161002920c6a6,0x4180b02920c6a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x3 : check [7,3,4] tails w7x3=true := by decide +kernel
private def w7x4 : List ℕ := [0x4082d090c2a5,0x400c301a04090c2a7,0x6082c090c2a5,0xc105a0a010c2a6,0x48002c1304890c4a7,0x6082a090c2a5,0x8105a08810c2a6,0x8241e1604890c4a7,0x125307810c4a6,0x40828890c2a5,0x6020061a04090c2a7,0x4008300d04090c2a7,0x1020280d04090c2a7,0xc181104110c2a6,0x81a0c04110c2a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x4 : check [7,4,3] tails w7x4=true := by decide +kernel
private def w7x5 : List ℕ := [0x2091d89104a5,0x4123b0b81104a6,0x412360b81104a6,0x412330d81104a6,0x412360981104a6,0x91989104a5,0x245e1b0081104a6,0x4122f0b01104a6,0x12330781104a6,0x2091789104a5,0x16091d81104a6,0x416160489104a6,0x16130489104a6,0x160f0489104a6,0x91589104a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x5 : check [7,5,2] tails w7x5=true := by decide +kernel
private def w7x6 : List ℕ := [0x2008000d09d02a6,0x2004180d01142a6,0x10020c09142a5,0x810140d01142a6,0x2000120c81d42a6,0x10030a09142a5,0x20000e0d01d42a6,0x20000e0c81d42a6,0x2004140881142a6,0x10000709d42a5,0x8100c0d01142a6,0x810180601142a6,0x2006140601142a6,0x20040c0881142a6,0x10030609142a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x6 : check [7,6,1] tails w7x6=true := by decide +kernel
private def w7x7 : List ℕ := [0x11026c4ec4,0x4ae001d8004ec6,0x10b8814ec4,0x4a6001d8004ec6,0x6190a8094ac5,0x1098814ec4,0x49e001d8004ec6,0x619088094ac5,0x615088094ac5,0x70854ec4,0x496001d8004ec6,0x20b0b8014ec5,0x20b098014ec5,0x20b078014ec5,0x1058814ec4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k7x7 : check [7,7,0] tails w7x7=true := by decide +kernel
private theorem row7 (b : ℕ) (h:b ≤ 7) : ∀v∈tails,Evidence ([7,b,7-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k7x0
  · exact check_sound _ _ _ k7x1
  · exact check_sound _ _ _ k7x2
  · exact check_sound _ _ _ k7x3
  · exact check_sound _ _ _ k7x4
  · exact check_sound _ _ _ k7x5
  · exact check_sound _ _ _ k7x6
  · exact check_sound _ _ _ k7x7
private def w8x0 : List ℕ := [0x24003b14024c4a6,0x6390d02142a5,0x1b0a544a4,0x20063a0a82102a6,0x6390a82142a5,0x640919824c4a6,0x6310d02142a5,0x6390882142a5,0x6310a82142a5,0x170a544a4,0x62d0d02142a5,0x6390682142a5,0x62d0a82142a5,0x6310682142a5,0x200050a544a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x0 : check [8,0,6] tails w8x0=true := by decide +kernel
private def w8x1 : List ℕ := [0x80c020e8a500a6,0x3804301d0102500a7,0xe011c0a500a5,0x3804041d0a02500a7,0x103212008a504a6,0x481c043409824c0a7,0x300c201d0102500a7,0x101c16008a504a6,0x101c12008a504a6,0xc03180a500a5,0x3804181d0102500a7,0x1c300c008a500a6,0x1c1814008a500a6,0x1c1810008a500a6,0xe01160a500a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x1 : check [8,1,5] tails w8x1=true := by decide +kernel
private def w8x2 : List ℕ := [0x241d8a4c4a5,0x600c3d008a4c0a6,0xa231b0a4c4a5,0x1c443d09824c0a6,0x600c34008a4c0a6,0x14640319824c4a6,0x1c601d008a4c0a6,0x602206108a4c0a6,0x440c34008a4c0a6,0x821170a4c4a5,0x300e3d008a4c0a6,0x1c700b010a4c0a6,0x1c680d008a4c0a6,0x1c620b010a4c0a6,0x821150a4c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x2 : check [8,2,4] tails w8x2=true := by decide +kernel
private def w8x3 : List ℕ := [0x2282e09486a5,0xc701a0411082a6,0x4371411486a5,0x4050103a0189082a7,0x20b0140189082a6,0x2282a09486a5,0x8621a0411082a6,0x20a2180009082a6,0xc62140411082a6,0x2301411486a5,0x34043a0411082a6,0xc720c0411082a6,0x8680d0411082a6,0xc620c0411082a6,0x800180b0411486a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x3 : check [8,3,3] tails w8x3=true := by decide +kernel
private def w8x4 : List ℕ := [0x4281d090c2a5,0x246c1b01890c4a6,0x800081c090c2a6,0x24661b00090c4a6,0x24721500094c4a6,0x10231a090c2a5,0x245e1b00090c4a6,0x24721100094c4a6,0x246a1100094c4a6,0x102218890c2a5,0x2c123b00090c4a6,0x34320910094c4a6,0x24660a01894c4a6,0x24620b00094c4a6,0x10231509cc2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x4 : check [8,4,2] tails w8x4=true := by decide +kernel
private def w8x5 : List ℕ := [0x810020e09506a6,0x4800021b0b81104a7,0x810000b09906a6,0x4800261b0081104a7,0x2426170009104a6,0x10011909906a5,0x8241e1b0081104a7,0x241e160189104a6,0x24260f0009104a6,0x201e0e0109906a6,0x4800161b0081104a7,0x2416170009104a6,0x24260b0009104a6,0x24160f0009104a6,0x10011509906a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x5 : check [8,5,1] tails w8x5=true := by decide +kernel
private def w8x6 : List ℕ := [0x80c020e09506a6,0x4380d01142a5,0x1b09946a4,0x4340d01142a5,0x4380a01142a5,0x21a09546a4,0x2e0d01d42a5,0x4380881142a5,0x4340881142a5,0x21809546a4,0x42c0d01142a5,0x4380601142a5,0x4340601142a5,0x42c0881142a5,0x2000509946a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k8x6 : check [8,6,0] tails w8x6=true := by decide +kernel
private theorem row8 (b : ℕ) (h:b ≤ 6) : ∀v∈tails,Evidence ([8,b,6-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k8x0
  · exact check_sound _ _ _ k8x1
  · exact check_sound _ _ _ k8x2
  · exact check_sound _ _ _ k8x3
  · exact check_sound _ _ _ k8x4
  · exact check_sound _ _ _ k8x5
  · exact check_sound _ _ _ k8x6
private def w9x0 : List ℕ := [0x12e0a106a4,0x46e1c0082106a6,0x12b8a106a4,0x25c0982106a5,0x42e13000a106a6,0x20025309020c6a6,0x45e1c0082106a6,0x42e0f000a106a6,0x42013000a106a6,0x1278a106a4,0x800161c0082106a7,0x42e0b000a106a6,0x41613000a106a6,0x4160f000a106a6,0x400158a106a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x0 : check [9,0,5] tails w9x0=true := by decide +kernel
private def w9x1 : List ℕ := [0x1002001d8a4c4a6,0x380c301a000a0c2a7,0x81910924c4a5,0x2008063a09020c2a7,0x1c301500120c2a6,0x2800240319824c4a7,0x380c221a000a0c2a7,0x1c301100120c2a6,0x1c221500120c2a6,0x80e10924c4a5,0x380c1a1a000a0c2a7,0x1c300d00120c2a6,0x1c2a0c00120c2a6,0x1c220d00120c2a6,0x80a10924c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x1 : check [9,1,4] tails w9x1=true := by decide +kernel
private def w9x2 : List ℕ := [0x12461e88880a5,0x20b8180288486a6,0xe292b88880a5,0x40500a3c0408486a7,0x6008350410082a6,0x1c68092a80480a6,0x20a01c0288486a6,0x6022041410082a6,0x380e350410882a6,0xe311490480a5,0x300a3c0410486a6,0x60180a160410486a7,0x18680a0410486a6,0x50140c100410486a7,0x681c0c0b0490880a7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x2 : check [9,2,3] tails w9x2=true := by decide +kernel
private def w9x3 : List ℕ := [0x10252e08486a5,0x206c1c0310486a6,0x10361310486a5,0x50103c0290486a6,0x2068180290486a6,0x10341290486a5,0x20601c0290486a6,0x409820160288486a7,0x2060120290486a6,0x10301290486a5,0x30103c0290486a6,0x20700a0290486a6,0x3028081290486a6,0x20600a0290486a6,0x102c1290486a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x3 : check [9,3,2] tails w9x3=true := by decide +kernel
private def w9x4 : List ℕ := [0x2006021d090c2a6,0x400c301a00090c2a7,0x10191111cc2a5,0x4008281a01890c2a7,0x2024160191cc2a6,0x101411910c2a5,0x1020221a00090c2a7,0x3810190111cc2a6,0x20281001910c2a6,0x38100e0111cc2a6,0x6020041a00090c2a7,0x202c0d0111cc2a6,0x20280c01910c2a6,0x201c0d0111cc2a6,0x28100d0111cc2a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x4 : check [9,4,1] tails w9x4=true := by decide +kernel
private def w9x5 : List ℕ := [0x12d89104a4,0x25b0b81104a5,0x42c170189104a6,0x4661b0081104a6,0xc2a190009504a6,0x12989104a4,0x45e1b0081104a6,0xc320e0089504a6,0xc2a110009504a6,0x12789104a4,0x800161b0081104a7,0x416170009104a6,0x4260b0009104a6,0x4160f0009104a6,0x6001589104a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k9x5 : check [9,5,0] tails w9x5=true := by decide +kernel
private theorem row9 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([9,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k9x0
  · exact check_sound _ _ _ k9x1
  · exact check_sound _ _ _ k9x2
  · exact check_sound _ _ _ k9x3
  · exact check_sound _ _ _ k9x4
  · exact check_sound _ _ _ k9x5
private def w10x0 : List ℕ := [0x93d880c4a4,0x32093d004c4a5,0x93c880c4a4,0x24661b04880c4a6,0x24661904880c4a6,0x121314900c4a5,0x1c093d004c4a5,0x127907800c4a5,0x246a0f04880c4a6,0x937880c4a4,0x14093d004c4a5,0x24720b04880c4a6,0x242a0b04900c4a6,0x245e0d04880c4a6,0x1a0b04980c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x0 : check [10,0,4] tails w10x0=true := by decide +kernel
private def w10x1 : List ℕ := [0x12440d880c4a5,0x1032092d804c4a6,0x81914904c4a5,0x10125b09004c4a6,0x48142a1904880c4a7,0x24080919880c4a6,0x101c092d804c4a6,0x24881907800c4a6,0x4810260f04880c4a7,0x80e14904c4a5,0x10125b05004c4a6,0x10320a04904c4a6,0x10240d04904c4a6,0x101c0a04904c4a6,0x80a14904c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x1 : check [10,1,3] tails w10x1=true := by decide +kernel
private def w10x2 : List ℕ := [0x10503a0d808c2a6,0x204c3c0b004c6a6,0x8281c888c2a5,0x50103c02884c6a6,0x5c0c3304080c6a6,0x106a0819008c2a6,0x204a3c08004c6a6,0x5c200813080c6a6,0x400c3304080c6a6,0x82818888c2a5,0x30103c02884c6a6,0x5c180813080c6a6,0x18660c04080c6a6,0x2c200813080c6a6,0x102416888c2a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x2 : check [10,2,2] tails w10x2=true := by decide +kernel
private def w10x3 : List ℕ := [0xc490e88cc0a5,0x2064101a02088c2a7,0x12072b888c0a5,0x10b40909008c2a6,0x20281802904c6a6,0x121513108c0a5,0x2038101a02088c2a7,0x200c5607004c6a6,0x20281002904c6a6,0x120628888c0a5,0x20201a1a02088c2a7,0x20320d03908c2a6,0x20a0081505008c2a7,0x341c0802108c2a6,0x2c120c0310cc0a6]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x3 : check [10,3,1] tails w10x3=true := by decide +kernel
private def w10x4 : List ℕ := [0x53d88cc4a4,0x10721b02084c4a6,0x161218cc4a4,0x87b0a804c4a5,0x321502984c4a5,0x53988cc4a4,0x105c1b02084c4a6,0x1c1902984c4a5,0x1c1502984c4a5,0xf1218cc4a4,0x10541b02084c4a6,0x320d02984c4a5,0x2a0a02984c4a5,0x1c0d02984c4a5,0x1a0a02184c4a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k10x4 : check [10,4,0] tails w10x4=true := by decide +kernel
private theorem row10 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([10,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k10x0
  · exact check_sound _ _ _ k10x1
  · exact check_sound _ _ _ k10x2
  · exact check_sound _ _ _ k10x3
  · exact check_sound _ _ _ k10x4
private def w11x0 : List ℕ := [0x82d08d02a4,0x105a0b00d02a5,0x181410102a4,0x24082d00d02a5,0x30150410102a5,0x121410d02a4,0x105a0800d02a5,0x30110410102a5,0x22150410102a5,0x111410102a4,0x14082d00d02a5,0x300d0410102a5,0x2a0c0410102a5,0x220d0410102a5,0xd1410102a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x0 : check [11,0,3] tails w11x0=true := by decide +kernel
private def w11x1 : List ℕ := [0x2448010d880c4a6,0x1032091d00504a6,0x8191488504a5,0x4c12240d80104a6,0x1032120488504a6,0x12240988104a5,0x101c091d00504a6,0x10320e0488504a6,0x101c120488504a6,0x80e1488504a5,0x1014091d00504a6,0x10320a0488504a6,0x10240d0488504a6,0x101c0a0488504a6,0x8091508504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x1 : check [11,1,2] tails w11x1=true := by decide +kernel
private def w11x2 : List ℕ := [0x481076010e800c4a7,0x6408290d80504a6,0x32290208504a5,0x2426041e80104a6,0x2426170208104a6,0x12131208104a5,0x3808290d80504a6,0x641c090208504a6,0x24260f0208104a6,0x8290708504a5,0x2416041e80104a6,0x64120a0208504a6,0x10500d0a80504a6,0x381a090208504a6,0x12041508504a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x2 : check [11,2,1] tails w11x2=true := by decide +kernel
private def w11x3 : List ℕ := [0x52e08906a4,0x30072d00102a5,0x161290906a4,0xe5a0a80102a5,0x1032120388902a6,0x141290506a4,0xe5a0800102a5,0x320e0390902a5,0x101c120388902a6,0xf1290906a4,0x18072d00102a5,0x320a0210902a5,0x10240d0388902a6,0x1c0d0210902a5,0xc1290506a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k11x3 : check [11,3,0] tails w11x3=true := by decide +kernel
private theorem row11 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([11,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k11x0
  · exact check_sound _ _ _ k11x1
  · exact check_sound _ _ _ k11x2
  · exact check_sound _ _ _ k11x3
private def w12x0 : List ℕ := [0x2091e88900a5,0x830091d00500a6,0x12390b80940a5,0x26091d80940a5,0x2a091b80940a5,0x91988940a4,0x822091d00500a6,0x6022090400540a6,0x2a091780940a5,0x12310780940a5,0x16091d80940a5,0x12390580940a5,0x2a0b0488940a5,0x12310580940a5,0x91588940a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x0 : check [12,0,2] tails w12x0=true := by decide +kernel
private def w12x1 : List ℕ := [0x200e001d08cc2a6,0x3860101a0180102a7,0x8191400942a5,0x3820061a0a80102a7,0x2028070b00d42a6,0x10141200d42a5,0x3844101a0180102a7,0x1c30110400142a6,0x2028060700d42a6,0x80e1400942a5,0x38201a1a0180102a7,0x200e0a0b00d42a6,0x2028060500d42a6,0x200c0a0700d42a6,0x10060508d42a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x1 : check [12,1,1] tails w12x1=true := by decide +kernel
private def w12x2 : List ℕ := [0x51d88d04a5,0x2c051d80d44a5,0x41c88544a4,0x426041e80104a6,0x2c051900d44a5,0x8350900544a5,0x1e051d80d44a5,0x2c0f0288d44a5,0x1e051900d44a5,0x41708544a4,0x14051d80d44a5,0x2c0a0288d44a5,0xa330500d44a5,0x1e0a0288d44a5,0x51508d44a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k12x2 : check [12,2,0] tails w12x2=true := by decide +kernel
private theorem row12 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([12,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k12x0
  · exact check_sound _ _ _ k12x1
  · exact check_sound _ _ _ k12x2
private def w13x0 : List ℕ := [0x12011e88900a5,0x20043a0b00d02a6,0x30290100540a5,0x2004120d00d42a6,0x6412000900942a6,0x12030988940a5,0x20003a0800d02a6,0x3832090000942a6,0x3812000900942a6,0x22290100540a5,0x20040a0d00d42a6,0x6412000500942a6,0x24000a0900942a6,0x3812000500942a6,0x12030588940a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x0 : check [13,0,1] tails w13x0=true := by decide +kernel
private def w13x1 : List ℕ := [0xc011e88d00a5,0x1c06180d00540a6,0xe030c08540a5,0x1c063d0a00500a6,0x5408010b80940a6,0x2a240080940a5,0x1c04110d00540a6,0x1c04180880540a6,0x540e010780940a6,0xe020888540a5,0x1c060c0d00540a6,0x10020b0b80940a6,0x5408010580940a6,0x1c020b0780940a6,0x8010588940a5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k13x1 : check [13,1,0] tails w13x1=true := by decide +kernel
private theorem row13 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([13,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k13x0
  · exact check_sound _ _ _ k13x1
private def w14x0 : List ℕ := [0x22d08102a4,0x30021d00540a5,0x31c08142a4,0x2a011d80940a5,0x30150108540a5,0x2a021a00142a5,0x22021d00540a5,0x30110108540a5,0x22150108540a5,0x21888142a4,0x1a021d00540a5,0x300d0108540a5,0x2a0c0108540a5,0x220d0108540a5,0x31608142a4]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k14x0 : check [14,0,0] tails w14x0=true := by decide +kernel
private theorem row14 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([14,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k14x0
theorem coverage : Coverage 14 2 := by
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
  · exact row13
  · exact row14
end ToroidalSide52Packing.Fast.P14T2

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro R P T dis cases pairs triples
  rcases cases with ⟨pc,tc⟩|⟨pc,tc⟩|⟨pc,tc⟩
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P17T0.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P16T1.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P14T2.coverage R P T dis pc tc pairs triples
