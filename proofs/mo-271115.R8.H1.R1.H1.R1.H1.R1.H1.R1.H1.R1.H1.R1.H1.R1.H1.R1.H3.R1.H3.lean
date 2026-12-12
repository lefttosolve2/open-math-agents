import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Place all maximal families with 6 to 8 triples on the board of side 52.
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

namespace ToroidalSide52Packing.Fast.P5T6
private def tails := parts 5 6
private def w0x0 : List ℕ := [0x2534a2,0x91c020b684,0xc0a53663,0x303c0b06c5285,0x303a0b0ec1285,0x191d85c9084,0xc1589283,0x14040a4b684,0x24180e0ec5285,0x60241a0b06c5286,0x24160c0ec5285,0x30140d0589285,0x181a0589284,0x141d0ec5284,0x243c0c06c5285,0x283a0e8585285,0x141d0589284,0x3014090589285,0x283a0906c5285,0x132b8685084,0x152d05c5084,0xa1589283,0xa1ec5283,0x123d85c1284,0x143c8581284,0x12330e824a465,0x123809824a465,0x1009098a4a465,0x918020b684,0x101607024fa65,0x12110d95c5065,0x301a1b0bc1285,0x30100d0589285,0x18188589284,0x24100d0ec5285,0x5c2a1b088685086,0x4c3217078685086,0x5c2a191d03c1086,0x2818088589285,0x243a0806c5285,0x24380806c5285,0x283a088585285,0x14188589284,0x122806c5284,0x285d0b0381285,0x14288585284,0x123e83c1284,0x143c83c1284,0x123109824a465,0x80a53663,0x12190e93c5065,0x2430190d8bc5066,0x303c070d81285,0x3037070d81285,0x40241c0706c5286,0x48300e0806c5286,0x5034100b0bc1286,0x2810088589285,0x283c0e8385285,0x283a0b8385285,0x28310b0b81285,0x142e8385284,0x142b8385284,0x14378381284,0x203a0706c5285,0x221d178d81085,0x223b0b8bc1085,0x12190c0bc9065,0x2611078e85085,0xa864360f0803c1087,0x2a190c03c9085,0x151e83c9084,0x151c03c9084,0xa1389283,0x203c070ec1285,0x20180e0389285,0x20310b0b81285,0x20140e0389285,0x28100b8389285,0x2014090389285,0x111e83c9084,0x111c03c9084,0x111a83c9084,0x81389283,0x906020f684,0x300a0e0ec5285,0x303c0506c5285,0x18180d0d85285,0x18180d0589285,0xc0c0d89284,0x280a0d0ec5285,0x28281a0b8685286,0x18140d0d85285,0x18140d0589285,0x18140c0589285,0x283a0506c5285,0x14141b8685285,0x283d050585285,0xc0a0d89284,0xc0916c5284,0x605024160d8481287,0x1814090d85285,0xc091ec1284,0xa0a1dc1284,0x121306024e465,0x200a0d0ec5285,0x30301c0706c5286,0x18100d0d85285,0x18100d0589285,0x18100c0589285,0x30241a078685286,0x2c2a190806c5086,0x34221b0985c5086,0x18110a0589285,0x1812178685285,0x585436180704c1087,0x1810090d85285,0x6050240e0d8481287,0x282837088481286,0xc091bc1284,0x203a0506c5285,0x18180e0b85285,0x303c050385285,0xc080d89284,0x18140e0b85285,0x30301c090385286,0x303017090385286,0x283d050385285,0x1818090b85285,0x1814090b85285,0x18100e0b85285,0x18180e0389285,0xc0c0b89284,0x18140e0389285,0x18170a0389285,0xc0a0b89284,0x18100e0389285,0x1818080389285,0x1814080389285,0xc080b89284,0xc05068d284,0x30141a0b8685286,0xc1d0d85284,0xc1d0589284,0xc1c0589284,0x28281a0606c5286,0x30280a0b0685286,0x30281a050585286,0xc1a0589284,0x14150ec5284,0x60503a120b0281287,0xc190d85284,0x3028121506c1286,0x2824141605c1286,0x120c05020e665,0x28181a078685286,0x282c0c080685286,0x30201a050585286,0xc188589284,0x28240c080685286,0x686434130782c1087,0x302811050585286,0x60503a12070281287,0x60502e12070281287,0x3028121503c1286,0xc1e0b85284,0x30301c050385286,0x180a0c0b85285,0x30281c050385286,0x302817050385286,0xc190b85284,0xc1e0389284,0xc1b8389284,0xc1a0389284,0xc180389284,0x30141a0606c5286,0x18180e8a85285,0x30301a0b8285286,0x1838050585285,0x18140e8a85285,0x30281a0b8285286,0x303017090285286,0x30281d090285286,0x302817090285286,0x24180a0684c9066,0x18100e8a85285,0x30301c088285286,0x303017088285286,0x30281c088285286,0x302817088285286,0x302811090285286,0x30201c088285286,0x302017088285286,0x302011090285286,0x1830050385285,0xc1e8a85284,0x183a0b8285285,0x1838050d81285,0x183d090285285,0x1837090285285,0x24180a0a8ac5066,0x183c088285285,0x1837088285285,0x1831090285285,0x1830050b81285,0x201a3d0502c5066,0x4834320c0502c5067,0x4854180a0682c5067,0x4834220c0502c5067,0x24180a068ac5066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,5] tails w0x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x1 : List ℕ := [0x2020faa3,0x12040b020ba85,0x50c0a4f664,0x10321b0e8dc5066,0x60e0a4f264,0xc170e020f265,0x60b8a0f264,0x80809024ba85,0xc180a024f665,0x8150b8e89065,0xe140d0d89265,0xa120d824f065,0xc130b820f265,0x60a0a4f664,0xa170a8e89065,0x8151d0dc5065,0x18261c0a8649066,0x6098a0f264,0x50a9689064,0xa170a9685065,0x8142e8585265,0x40a95c9064,0xa080e0a0aa65,0x18103c0b0206a66,0x1c12170c024a466,0x200c120e020aa66,0x14101709020aa66,0xc08090a0aa65,0x120507020ba85,0x201802024f665,0x8110d95c5065,0xe100d0d89265,0xa0f0d824f065,0xc100b820f265,0xe100a024f665,0x182416070749266,0x1026110d0dc5066,0x18201c0a8649066,0xe1408824ec65,0xc0f0a8e89065,0x182639070745066,0x18263b080645066,0xc10098e49065,0xe100916c5265,0x30506c1b088481267,0x101c15098dc5066,0x10123b078246866,0x14101608020aa66,0x200a1009020aa66,0x4080a4f664,0x8190e93c5065,0x1c30190d8bc5066,0xc0f1e8649065,0x5080a0f264,0xc15078e89065,0x1c26190d0bc5066,0x14261b080e45066,0xa13080e49065,0xc151d0bc5065,0x2054301a0983c5067,0x813180e45065,0xc152d03c5065,0x103015098bc5066,0x14101007820aa66,0x1c221d0d8bc5066,0xe190e8bc9065,0xc181e0389265,0xa0f080e49065,0xe150e8bc9065,0x1c301a0983c9066,0x8150c0bc9065,0x18281d090389266,0xa16098c49065,0x70a93c9064,0x50e0a4e264,0xa170d820e265,0x60b8a4dc64,0xa130d820e265,0xa130b020e265,0x60a0a4dc64,0xa0f0d820e265,0xa1607820e265,0xa1307820e265,0x5078a0e264,0x405020fa84,0xe1805820f665,0x10320b0b0749066,0xe0c0d0d89265,0xa0a0d824f065,0xc1705820f265,0xe1306020f665,0x1018120c8709266,0x342a050d8dc5066,0x18161c0a8649066,0xc1306020f265,0x80a098f49065,0x20542617050745067,0x18161c0a8e45066,0xc0b098e49065,0xc0d091705265,0x60c0483a13090281268,0x205430170504c5067,0x24080b0d824a866,0xc1705020ea65,0xc1205820ea65,0xe1105820f665,0x102c0e060749266,0x141a110d8dc5066,0x18161d078649066,0xc1005820f265,0x1c1414088709266,0x204c2e11050745067,0x303c2a1b060645067,0x181e13060649066,0x284c2a11050745067,0x205474180782c1067,0x28341c180b84c5067,0x40884c34120982c1068,0x10300e0992c1066,0xc1005020ea65,0x141e0d070749066,0x181a190e8bc5066,0x10161b080e45066,0xe0d070dc9065,0x342a050e8bc5066,0x2054301a0583c5067,0x10260a0b8c45066,0x1c1a1a098bc5066,0x3034300e0784c5067,0x284c2011050545067,0xc0c0e0b89265,0x18181c0c0389266,0xc0b0b0c49065,0x18181d090389266,0x142e13050449066,0xa0a098c49065,0x80a0d024e065,0xa1605820e265,0xa1305020e265,0xa0f05820e265,0xe0c05820f665,0x101616068749066,0x1c32180d8ac5066,0xc0b1e8649065,0x4068a0ee64,0x102a0a058749066,0x1030150d8ac5066,0x1c323a0902c5066,0x14260c058649066,0x141a0c0d8cc5066,0x386434130902c5067,0x206430150902c5067,0x385434130902c5067,0x181a180504c9066,0x80c05020e665,0x141a0e058749066,0x1022180d8ac5066,0x2064301d0702c5067,0x141a0e0685c9066,0x1c22150d8ac5066,0x2054301a0702c5067,0x102a0e0c0ac5066,0x38543a0e0902c5067,0x205422180902c5067,0x141a0e0604c9066,0x8111d8ac5065,0x20441c1b0c02c5067,0x1c3019070ac5066,0x38443a0e0902c5067,0x1c3015070ac5066,0x1022350902c5066,0x80b1d8449065,0x181a180683c9066,0x102a0c0683c9066,0x7068a0de64,0x34080c0586c9066,0x181a190d0ac5066,0x101a1b0c0ac5066,0x34080a0685c9066,0x342a050d0ac5066,0x386034130502c5067,0x102a0a0c0ac5066,0x385434130502c5067,0x1c300a0a8ac5066,0x34080c0504c9066,0x141a110d0ac5066,0x38443a190502c5067,0x10220a0c0ac5066,0x384434130502c5067,0x205430110502c5067,0x1c220a0a8ac5066,0x1c1a1d070ac5066,0x1c320c070ac5066,0x1c2a0c070ac5066,0x34080c0683c9066,0xa0d1d0ac5065,0x38343a190502c5067,0x141a0c0c8ac5066,0x383434130502c5067,0x38642a0c0502c5067,0x10180a0a8ac5066,0x3834221d0502c5067,0x2064220c0502c5067,0x20442a0c0502c5067,0x181a0a088ac5066,0x181a3d0502c5066,0x3034300a0682c5067,0x2054180a0682c5067,0x28341c0c0682c5067,0x6810180a0682c5067]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,4] tails w0x1=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x2 : List ℕ := [0x20a0baa3,0x51b824b484,0xc370b024b465,0x51416cb044,0x41d0a0ae64,0x2e1c038a0b265,0x71c0a4ac64,0x13028a0b484,0xa3709024b465,0xe350b0a0ba45,0xe340d0a4ac45,0x281d020a4ac65,0x2e13028a0b265,0x5198a0b464,0xa360a8a0ba45,0xc391e0cc5045,0x18661d0a020b246,0x71a0a4ac64,0xc040496ca845,0x32061d8a0a845,0x10721b0b824a846,0x614154ac44,0x41d0a0a664,0x242e1d020a46466,0x8380c820a665,0xc320e020aa65,0xa3709020aa65,0x7198a4a464,0x617824b484,0xa3608024b465,0x1808110b0a0ba46,0xe300d0a4ac45,0x201d020a4ac65,0x2017028a0b265,0xc2f09024b465,0x106c1308820ba46,0x1466100e8e45046,0x18661c08020b246,0x2214030a4ac65,0x82e098a0ba45,0x30dc381b070545047,0x28dc3818070545047,0x2005198a0b245,0x22051e8a0a445,0x186e1c07020aa46,0x8310b8a4a445,0x24221d028a46466,0xc3708824a465,0xa3009020aa65,0xa2f08024b465,0x180817070a0ba46,0xc2f1e8e45045,0x1e3c038a0b245,0x6188a4ac64,0xc33070a0ba45,0x106a180e8bc5046,0x1c6a1d070dc5046,0xa33080a0b245,0xc2f1d0d45045,0x30bc3818070545047,0x146c19080d45046,0x14601c07020aa46,0x180818078a0aa46,0xc3108024a465,0x41416ca044,0x8360d0a4a045,0x2c3b038a4a045,0x614144ac44,0x8320d0a4a045,0x1c6a1a0c0209e46,0xa320c8a4a045,0x10641a0a824a046,0x3205190a4a045,0x514944a444,0x71d0a09e64,0x301d028a49c65,0x41c0a09e64,0x281d028a49c65,0x2e14038a49c65,0x71a8a09e64,0x1e1c020a0a265,0x2c0f030a0a265,0x1e13030a0a265,0x6180a49c64,0x515824b484,0x2e0a038a4b465,0x82a0c0a4b845,0x18071d0a4ac45,0x181d020a4ac65,0x1617030a0b265,0xc3205824b465,0x186e1405024b446,0x2c26041e8e45046,0x30281d020a4ac46,0x1814038a4ac65,0x1a06190a4b845,0x302e041d8d45046,0x280e3a0b8d45046,0x1604190a4b045,0x2c0e3d0d024a446,0x186e1c05020aa46,0xe2d0b8a4a445,0x161d020a4a465,0x1a18028a4a465,0x280b020a0aa65,0x1e0c020a4b465,0x18700f05024b446,0x2c1e041e8e45046,0x30221a030a4ac46,0x1810038a4ac65,0x18601305024b446,0x38d41c16058745047,0x68543a0e028dc5047,0x302810020a4ac46,0x281e071e8d45046,0x30bc3a18050545047,0x401a051b0d45046,0x18621a05824a446,0x1c721005824a446,0x1610020a4a465,0xe2c070a4b845,0x2c2e041d8c45046,0x3010181d078e45047,0x1404178a4b045,0x2c26041d8c45046,0x584c3a16020c45047,0x1c660c078e45046,0x30083a078d45046,0x581a06180d45046,0x1607170a4a845,0x18061e0a49c45,0x2c2c1b030a0a246,0x18071b8a49c45,0x2c261c020a0a246,0x2c2617020a0a246,0x16071a0a49c45,0x181d028a49c65,0x1818030a49c65,0x1814030a49c65,0x160f028a0a265,0x180b020a4b465,0x1c720b05020ba46,0xc391d0ac5045,0x30161d028a0b246,0x7160a4ac64,0x106a0b05020ba46,0x106a180d0ac5046,0x106a1a0c0ac5046,0xc34058a0b245,0x83a1a8ac5045,0x1c721d090ac5046,0xe39190ac5045,0x30161c020a0aa46,0x18700b05020aa46,0x180b020a4a465,0x10620b05020ba46,0x1070110d8ac5046,0x105c1b0c0ac5046,0xe30058a0b245,0x1c6a0e0d0ac5046,0x804c3816020b45047,0x106a0e0c0ac5046,0x44083d090ac5046,0x642206190ac5046,0x1c600b05020aa46,0x8311d0ac5045,0x1c701d070ac5046,0x838170ac5045,0x1c6a1a070ac5046,0x1c6a18070ac5046,0x831190ac5045,0x28161b030a0a246,0x836058a0a245,0x832058a0a245,0x6160a49c64,0x30101a0b05020ba47,0x2c2e041e0b45046,0x280c3c0b8b45046,0x18080c058a0b246,0x2c26041e0b45046,0x98303816020b45047,0x10640b0b8b45046,0x2c0c3d090b45046,0x2c2e06190b45046,0x3010180b05020aa47,0x2c1e041e0b45046,0x785c380c020b45047,0x281e071b8b45046,0x784c380c020b45047,0x9858200c020b45047,0x2c1e06190b45046,0x300a3c078b45046,0x302e04178b45046,0x1c680b078b45046,0x18080a058a0a246,0xa2d1d0ac5045,0x68283618038ac5047,0x30103016068ac5047,0x18641a068ac5046,0x1c6816068ac5046,0xc32168ac5045,0x68303a0e020ac5047,0x6844320c028ac5047,0x18680e068ac5046,0x3010200e068ac5047,0x300a3a068ac5046,0x18700a068ac5046,0x18680a068ac5046,0x1c600a068ac5046,0x3010180a068ac5047]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,3] tails w0x2=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x3 : List ℕ := [0x4090baa3,0x91b814b484,0x10360b810ba65,0x120803974ac45,0x91e89cac64,0x12380e81cac65,0x91c09cac64,0x919814b484,0x2012170a814b466,0x10340c894ba45,0x12350d098ac45,0x2a1d04098ac65,0x10320b818b265,0x919098ba64,0x12390a094ba45,0x12321e8e44c45,0x20641c09818b246,0x91a094b264,0x912174a444,0x10380d094aa45,0x20701a0b014aa46,0x91215ca444,0x91e898a464,0x123d0c818a465,0x91c898a464,0x2a091e818a465,0x12390a818a465,0x91a898a464,0x917818b484,0x123708814b465,0x20120e0c094ba46,0x12310d098ac45,0x12310e81cac65,0x103608018b265,0x123308014b465,0x48202e1407010ba47,0x2068110d8dc4846,0x48201e120d018b247,0x12350801cac65,0x123109094ba45,0x24720e0e8c84c46,0x8048483413080644c48,0x122f0a098b245,0x122f0d89ca445,0x24721d08818a446,0x2462170c818a446,0x12310e818a465,0x123908818a465,0x10300a014aa65,0x102e08814ba65,0x20121807094ba46,0x2472180e0b84c46,0x4820201c07018b247,0x818098b264,0x103208894ba45,0x482032130e0b84c47,0x40b83413080644c47,0x103407898b245,0x10351e0b84c45,0x9040543a120b8384c48,0x48202813070e44c47,0x20601c07014aa46,0x20700e08014aa46,0x818094aa64,0x1208031749c45,0x10360d898a245,0x48202c1c0c014a247,0x12080395c9c45,0x10320d898a245,0x48202e120d014a247,0x10320b894a245,0x20641c09814a246,0x123709094a245,0x81314c9c44,0x91e8989c64,0x12370e8189c65,0x91b8989c64,0x261d0409c9c65,0x1238098189c65,0x81989c9c64,0x12300e8189c65,0x12310b8189c65,0x1233080189c65,0x9180989c64,0x915814b484,0x2c0c04890ba65,0x14091c094ba45,0x4820161d0d01cac47,0x1a1d0409cac65,0x24101606018b266,0x141404890ba65,0x246a1705018b446,0x2c2a081d0e04a46,0x24661b0601cac46,0x181204898b265,0x20120d09094ba46,0x3432081d8c84c46,0x4820161d090e44c47,0x20120b09098b246,0x1a091d898a445,0x24721a05818a446,0x122b0c898a445,0x1a091e818a465,0x1a1904898a465,0x181404094aa65,0x24101005010ba66,0x48202c1105818b447,0x48201e0d0d0e04a47,0x4024221a0581cac47,0x200a04898b265,0x246a0f05018b446,0x9040541c16060744a48,0x48d43610050604a47,0x2462140581cac46,0x3020091d0d44a46,0x6060340e048d44a47,0x48201c0c0a8e04a47,0x24621a05818a446,0x24721105818a446,0x181004094aa65,0x180917094ba45,0x48202e0d0d0b84c47,0x30123c0c8b84c46,0x102c07898b245,0x2c2a081d0b84c46,0x48e43414058384c47,0x4024280b0c8b84c47,0x4024181c0a8b84c47,0x4820300a0a8b84c47,0x102a08094aa45,0x4820161d0d0189c47,0x24701a058189c46,0x1a081b8989c45,0x24661b060189c46,0x207015058189c46,0x24100c098989c46,0x161d040989c65,0x2e0d040989c65,0x1615040989c65,0x24101005014a266,0x180a04890ba65,0x20700b05010ba46,0x123d1c8a84c45,0x30141c04898b246,0x140c04898b265,0x4024280b05010ba47,0x482032130e8a84c47,0x246a1b0c0a84c46,0x4024280b05018b247,0x10351e8a84c45,0x24701a098a84c46,0x1238198a84c45,0x20541a05018aa46,0x103805098aa45,0x816094aa64,0x20600b05010ba46,0x246e110d0a84c46,0x44123a0b8a84c46,0x20600b05018b246,0x482022130e8a84c47,0x98443a18040a84c47,0x246a0f0c0a84c46,0x44103a098a84c46,0x48203011098a84c47,0x103005098aa45,0x12311e8a84c45,0x24721b080a84c46,0x24620f0c0a84c46,0x246a1b080a84c46,0x247215080a84c46,0x1031198a84c45,0x30141c04894a246,0x20700b05014a246,0x4024280b05014a247,0x180a04894a265,0x4820180b05010ba47,0x3432081e8a84c46,0x245a1b0c0a84c46,0x4820180b05018b247,0x342a081e8a84c46,0x68643a13040a84c47,0x24660d0c0a84c46,0x30123d0a8a84c46,0x343008198a84c46,0x24100a06094aa46,0x3422081e8a84c46,0x88643a0b040a84c47,0x245e0d0c0a84c46,0x88543a0b040a84c47,0xa844300b040a84c47,0x20600d0a8a84c46,0x4820161d088a84c47,0x48202e0d088a84c47,0x2c2a08188a84c46,0x4820180b05014a247,0x102d1e8a84c45,0x40242e1c068a84c47,0x1037168a84c45,0x68303413048a84c47,0x246e14068a84c46,0x48202813068a84c47,0x24601c068a84c46,0x4820300f068a84c47,0x206013068a84c46,0x1230168a84c45,0x30123a058a84e46,0x24720c058a84e46,0x48202a0c058a84e47,0x24620c058a84e46,0x48201a0c058a84e47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,2] tails w0x3=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x4 : List ℕ := [0x4814f4a3,0x8080c018b685,0x90b890f464,0x30290c06c8a65,0x90d898f064,0x10180e014f265,0x80c89cee64,0x10070a018b685,0x10120c818fa65,0x12130b0e88e65,0x10140e8e48a65,0x12150d018ec65,0x12150c018ec65,0x809890f464,0x10180a8f08a65,0x12191e8c84c65,0x12141e8648a65,0x80a898ec64,0x242a1d0d0d04a66,0x12190e8d08a65,0x24321b0c0508a66,0x12191c0508a65,0x90d89ce864,0x10180d010e665,0x90c894e864,0x10140d014ea65,0x10180a014ea65,0x80a090e664,0xa080801cb685,0x101907018fa65,0x120f0b0e88e65,0x10100e8e48a65,0x12110d018ec65,0x121808818ec65,0x1c0909018fa65,0x5c1013080688866,0x2020130d8e04866,0x3c101c098608866,0x20090a014f265,0x100f098e88e65,0x2020170d0cc4866,0x406034170784c4867,0x120e090dc8e65,0x12110e8d08a65,0x20201a0b84c8866,0x2426110c0d04a66,0x12110d818e465,0x121908818e465,0x12110a818e465,0x908090f464,0x242218088708a66,0x12161d0c44c65,0x20201c088648a66,0x908898ec64,0x202215088708a66,0x2030150d8c04a66,0x20203a098644a66,0x12101a0648a65,0x241c110e8c84c66,0x48643413090404a67,0x40583212098444c67,0x12111e8508a65,0x40642a13090404a67,0x908898e464,0x80896c8a64,0x12190d0c08a65,0x24321b0c0408a66,0x12191c0408a65,0x12150d0c08a65,0x64101a0a8408a66,0x10191a8408a65,0x10151d0408a65,0x10190a8c08a65,0x9089508a64,0x90d89ce064,0x10180d010de65,0x90c894e064,0x10140e810de65,0x30090a010de65,0x80a894e064,0x100f0d818e265,0x100f0b018e265,0x101207818e265,0x808890de64,0x806018f684,0x101705010fa65,0x120c0b0ec8e65,0x100c0e8e48a65,0x120d0d018ec65,0x12180581cec65,0x101205810fa65,0x20300b0a8708866,0x2016130e0e04866,0x20161c098608866,0x101205818f265,0x100b098e88e65,0x3030090e0cc4866,0x20181a0b8cc4866,0x120a090dc8e65,0x120d0e8d08a65,0x20181c0c04c8866,0x120b0c8d08a65,0x120d0d818e465,0x121905818e465,0x121506818e465,0x100f06010fa65,0x241e17060688866,0x2c1e080e0e04866,0x2c121b080608866,0x100f06018f265,0x24260c088708866,0x40402e13050744867,0x48403815050604867,0x24260f050608866,0x3020090e0cc4866,0x405c38110504c4867,0x201e0c098e04866,0x2018100e04c8866,0x2030100504c8866,0x101005014ea65,0x100c078ec8e65,0x3030090e8bc4866,0x30101a0b8bc4866,0x120a070dc8e65,0x2418140e8bc4866,0x40603a120583c4867,0x485c2a18050404867,0x24283a0583c4866,0x24300b0a0bc4866,0x120b078c88e65,0x120d0d0c08a65,0x30101a0b83c8866,0x100d0c8c08a65,0x24181d0a03c8866,0x2030140683c8866,0x100d0a8c08a65,0x120b0e01cdc65,0x121805818dc65,0x121306018dc65,0x121006818dc65,0x120c05814f465,0x20300b068688a66,0x2430190d8a84c66,0x120c1e8648a65,0x120c0581cec65,0x30100d098688a66,0x2432130d0b04a66,0x24323a098304a66,0x301014058648a66,0x12151d0a84c65,0x64101a098b04a66,0x12151c0a84c65,0x120d1e8508a65,0x241a19058508a66,0x906898e464,0x24220b060688a66,0x24320e0e8b04a66,0x48643618078304a67,0x24220b050608a66,0x2426110d0b04a66,0x4864261d070304a67,0x645013078304a66,0x547608070304a66,0x203211098b04a66,0x24220b068508a66,0x12111d8a84c65,0x48443618078304a67,0x48642218080284c67,0x242a1d070b04a66,0x242619070b04a66,0x1011198a84c65,0x100d1d0408a65,0x20300b050448a66,0x341215050408a66,0x120c05818dc65,0x34120b060688a66,0x3432080d8b04a66,0x48643618050304a67,0x34120b050608a66,0x201a150d8b04a66,0x48543a19050304a67,0x242619150304a66,0x201a1a098b04a66,0x24320a098b04a66,0x34120b068508a66,0x3422080d8b04a66,0x48443618050304a67,0x645011058304a66,0x4844261d050304a67,0x484c3211050304a67,0x24220a098b04a66,0x241a1d070b04a66,0x242c0d088b04a66,0x24260a088b04a66,0x30100b050448a66,0x100d1e8a84c65,0x4834301a058284c67,0x24180b0c8a84c66,0x40343415058284c67,0x48642a0b050304a67,0x100d198a84c65,0x68243a0e058284c67,0x4864220b050304a67,0x4854220b050304a67,0x201a0b088a84c66,0x241a3d050304a66,0x4834320b050304a67,0x68242a0b050304a67,0x4844160a068304a67,0x6824160a068304a67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x4 : check [0,4,1] tails w0x4=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x5 : List ℕ := [0x113aa2,0x41c018b684,0x171e0e84884,0x2c3b0b8684e85,0x303d0e0644a85,0x181e8648a84,0xb9608883,0x71a018b684,0x30140e8ec4a85,0x2e3c098684885,0x182a06c4a84,0x64303d0b8500a86,0x30140b8648a85,0x90993a63,0x60281a0a86c4a86,0x2e3d0d8504885,0x182e0544a84,0x2e381904c0885,0x263c090684e85,0x30150a0ec4a85,0x181d0548a84,0xc9488c83,0x2a1d1a0c80a85,0x2a190e8508a85,0x32130c0508a85,0x151e8508a84,0x151c0508a84,0xa14c8883,0x51801cb684,0x30110d0ec4a85,0x2e3c080684885,0x182886c4a84,0x20180e8648a85,0x30100b8648a85,0x22140e8ec4a85,0x5c201d0a0684886,0x5c3013078684886,0x1e130e0608885,0x2817088648a85,0x4c201d0a0684886,0x2017098e84885,0x303c098bc0885,0x3037098bc0885,0x22150a0ec4a85,0xb8503a120a83c0887,0x32330a0c00a85,0x2a110e8508a85,0x2219098508a85,0x15188508a84,0x200f0e8e84885,0x40221d0c86c4a86,0x2e18078e84885,0x101e8648a84,0xf1b8608884,0x223d0a06c4a85,0x402e13078684886,0x60780f0a83c0886,0x2014088648a85,0x203c0d04c4885,0x805c3a120a83c0887,0x502e310983c0886,0x111e8508a84,0x4432130a0c00a86,0x101904c8884,0x1e3c070684e85,0x2218080ec4a85,0x191d0408a84,0xb1448c83,0x22340806c4a85,0x30140e83c8885,0x32150c0408a85,0x112d8504a84,0x447013090400a86,0x71548c83,0x223a0d8404a85,0x32110d0408a85,0x19188408a84,0x447a0e0a0400a86,0x2a0e0c0408a85,0x112a0c00a84,0x111d0408a84,0x2219070408a85,0x2215070408a85,0x813c8883,0x406018f684,0x300d0d0ec4a85,0x302e1c0b0744886,0x18180e8e44a85,0x18180e8648a85,0xc0c0e48a84,0x280d0e8ec4a85,0x302e1c0a8704886,0x16130e0e04885,0x16130e0608885,0x18140c0648a85,0x263c060684885,0x18180e0cc4885,0x303c0584c4885,0xb098e08884,0x1a150e8d04a85,0x18180e04c8885,0xd0c8d08a84,0x1a150e8508a85,0x1a190a8508a85,0xd0a8d08a84,0x200d0d0ec4a85,0x5c1e1c060684886,0x160f0e0e04885,0x160f0e0608885,0x1818080648a85,0x2c201c090744886,0x302e13088704886,0x3c261b060604886,0x1613078608885,0x18100e0cc4885,0x30201c0b84c4886,0x18100b8cc4885,0x18100e04c8885,0x18180804c8885,0x1a110a8508a85,0x2c201c088704886,0x18180e8bc4885,0x303a0583c4885,0xb078e08884,0x18140e8bc4885,0x60281a0583c4886,0x18140b8bc4885,0x283d0583c4885,0x1617080d04885,0xc080cc8884,0x1a110d0c04a85,0x18180e83c8885,0xd0c8c08a84,0x18140e83c8885,0x18140c03c8885,0xd0a8c08a84,0x1a110d0408a85,0x1a110c8408a85,0x1a15088408a85,0xd088c08a84,0xc05870c884,0x301a1a0b8684a86,0xb1e0e04884,0xc1e8648a84,0xb1b8608884,0x34181a098684a86,0x30300b098704886,0x2c261b060604886,0xc1a0648a84,0xc1e0cc4884,0x30301a0584c4886,0xc1b8cc4884,0xd1e8508a84,0xd1c0508a84,0xc1a04c8884,0x34181a070744a86,0x2c1e0c0c0704886,0x2c1e1b060604886,0xc180648a84,0x30200b098704886,0x605034170782c0887,0x2c260f060604886,0x30201a0584c4886,0x28310b82c4885,0xd188508a84,0xc1e8bc4884,0x30301a0583c4886,0x180b0c0bc4885,0x30281a0583c4886,0x3028180583c4886,0x180b0a0bc4885,0xd1d0408a84,0xd1c8408a84,0xd1a8408a84,0xc1803c8884,0x301a1a0606c4a86,0x18180d0ac4885,0x30301a0b82c4886,0x1837068644a85,0x18140d0ac4885,0x30301d0902c4886,0x3030120b82c4886,0x30281d0902c4886,0x3028120b82c4886,0x1a35060504a85,0x18100d0ac4885,0x30301c0882c4886,0x3030110b82c4886,0x30281c0882c4886,0x3030120882c4886,0x3028120882c4886,0x30201c0882c4886,0x3020110b82c4886,0x3020120882c4886,0x1a2e060404a85,0xd1d8b04a84,0x1a3b0c0304a85,0x1837068e40a85,0x1a3a098304a85,0x1a330c0304a85,0x1a35060d00a85,0x1a3d070304a85,0x1a2e0c0304a85,0x1a33070304a85,0x1a2e060c00a85,0x10163b060284e66,0x282c2e0d060284e67,0x202c2a0c058284e67,0x283c1a0c058284e67,0x181a0a060ac4866]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x5 : check [0,5,0] tails w0x5=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 5) : ∀v∈tails,Evidence ([0,b,5-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
  · exact check_sound _ _ _ k0x1
  · exact check_sound _ _ _ k0x2
  · exact check_sound _ _ _ k0x3
  · exact check_sound _ _ _ k0x4
  · exact check_sound _ _ _ k0x5
private def w1x0 : List ℕ := [0x20faa3,0x12000b020ba85,0xc0a4f664,0xc321b0e8dc5066,0x20e0a4f264,0x2170e020f265,0x10b8a0f264,0x100009024ba85,0x4180a024f665,0x2130c8f09065,0x4140d0d89265,0x120d824f065,0x2130b820f265,0x20a0a4f664,0x619098f09065,0x151d0dc5065,0xc2a1a0985c9066,0x1098a0f264,0x10a9709064,0x2170a9685065,0x245b008605265,0xa95c9064,0x10000e0a0aa65,0x8103c0b0206a66,0x2406170c024a466,0x20241c00820aa66,0x20001709020aa66,0x1001090a0aa65,0x120007020ba85,0x1808024f665,0x6110d95c5065,0x4100d0d89265,0xf0d824f065,0x2100b820f265,0x4100a024f665,0x2816070749266,0xc26110d0dc5066,0xc1c1a0985c9066,0x41408824ec65,0x611098f09065,0x2a370806c5066,0x4263b080645066,0x210098e49065,0xe0a1745265,0x8506c1b088481267,0xc1c15098dc5066,0xc123b078246866,0x20001608020aa66,0x20021009020aa66,0x80a4f664,0x6190e93c5065,0xc30190d8bc5066,0x223b0005c9065,0x1080a0f264,0x213088f09065,0xc26190d0bc5066,0x4261b080e45066,0x213080e49065,0x2151d0bc5065,0x1854301a0983c5067,0x13180e45065,0x2a5a0103c5065,0xc3015098bc5066,0x20001007820aa66,0xc221d0d8bc5066,0x6190e8bc9065,0x303c008389265,0x20f080e49065,0x6150e8bc9065,0xc301a0983c9066,0x6150c0bc9065,0x8281d090389266,0x216098c49065,0x20a93c9064,0xe0a4e264,0x2170d820e265,0x20b8a4dc64,0x2130d820e265,0x2130b020e265,0x10a0a4dc64,0x20f0d820e265,0x21607820e265,0x21307820e265,0x1078a0e264,0x105020fa84,0x61805820f665,0xc320b0b0749066,0x40c0d0d89265,0xa0d824f065,0x21705820f265,0x61306020f665,0x414140b8689266,0x1a150d8dc5066,0x1a1a0985c9066,0x21306020f265,0x60a098f49065,0x426390606c5066,0x8161c0a8e45066,0x40b098e49065,0x40b091685265,0x20c0483a13090281268,0x185430170504c5067,0x24161b00024a866,0x41705020ea65,0x41205820ea65,0x41105820f665,0x2c0e060749266,0x1a110d8dc5066,0x1a1b0885c9066,0x21005820f265,0x1812078689266,0x184c320f0606c5067,0x83c2a1b060645067,0x41e13060649066,0x42a2f0606c5066,0x5474180782c1067,0x4322f0604c5066,0x30884c34120982c1068,0xc300e0992c1066,0x21005020ea65,0x41e0d070749066,0x41a190e8bc5066,0xc161b080e45066,0x60d070dc9065,0x1a150e8bc5066,0x1854301a0583c5067,0xc260a0b8c45066,0x81a1a098bc5066,0x422370504c5066,0x84c2011050545067,0x40c0e0b89265,0x4181c0c0389266,0x20b0b0c49065,0x4181d090389266,0x42e13050449066,0x20a098c49065,0xa0d024e065,0x21605820e265,0x21305020e265,0xf05820e265,0x60c05820f665,0x1616068749066,0xc32180d8ac5066,0x1a3b0005c9065,0x68a0ee64,0xc2a0a058749066,0xc30150d8ac5066,0x6476020902c5066,0x4260c058649066,0x1a0b0d0cc5066,0x186434130902c5067,0x186430150902c5067,0x185434130902c5067,0x41a180504c9066,0x60c05020e665,0x1a0e058749066,0xc22180d8ac5066,0x1864301d0702c5067,0x1a0e0685c9066,0x822150d8ac5066,0x1854301a0702c5067,0xc2a0e0c0ac5066,0x18543a0e0902c5067,0x185422180902c5067,0x1a0e0604c9066,0x111d8ac5065,0x18441c1b0c02c5067,0xc3019070ac5066,0x18443a0e0902c5067,0xc3015070ac5066,0x22350902c5066,0x1a3d0103c9065,0x41a180683c9066,0xc2a0c0683c9066,0x2068a0de64,0x4180d0586c9066,0x41a190d0ac5066,0x1a1b0c0ac5066,0x20a068dc9065,0x1a150d0ac5066,0x186034130502c5067,0xc2a0a0c0ac5066,0x185434130502c5067,0xc300a0a8ac5066,0x4180a0684c9066,0x1a110d0ac5066,0x18443a190502c5067,0xc220a0c0ac5066,0x184434130502c5067,0x185430110502c5067,0x8220a0a8ac5066,0x81a1d070ac5066,0xc320c070ac5066,0xc2a0c070ac5066,0x20c068bc9065,0xd1d0ac5065,0x10343a190502c5067,0x1a0c0c8ac5066,0x103434130502c5067,0x18642a0c0502c5067,0xc180a0a8ac5066,0x68443a020502c5067,0x1864220c0502c5067,0x18442a0c0502c5067,0x41a0a088ac5066,0x347a020502c5066,0x834300a0682c5067,0x1854180a0682c5067,0x341c0c0682c5067,0x4180a068ac5066]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,4] tails w1x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x1 : List ℕ := [0x401824b8a4,0x8000b020ba85,0x1404170b024b466,0xa010416cb045,0xc010e0a0b265,0x182e1c00820b266,0xc010b8a0b265,0x80009024ba85,0x18001709024b466,0x1806150b0a0ba46,0x1c04140d0a4ac46,0x14001b09024b066,0x1c04140c024ac66,0xa03098a0b465,0x1800160a8a0ba46,0x1c02191e0cc5046,0x3808281a0a824ac47,0xc02098a0b265,0xc000496ca845,0x1406190d8a0a846,0x2004321b0b824a847,0xa0104964a845,0xc000e0a0aa65,0x2820041c0b0206a67,0x1404160b820aa66,0x18241c00820aa66,0x18001709020aa66,0xc01090a0aa65,0xa0007020ba85,0x18001608024b466,0x1002110b0a0ba46,0x1c04100d0a4ac46,0x141e1b00024b066,0x1c04110c024ac66,0x18020f09024b466,0x20042c1308820ba47,0x280026100e8e45047,0x3008281a08824ac47,0x1c041408824ac66,0x1c000e098a0ba46,0x700840381a0c8485248,0x60186434160804c5048,0x180210098a0b246,0x1406110e8a0a446,0x3800321a08020a647,0x1c00110b8a4a446,0x2024061b078246867,0x1c021708824a466,0x1c021109824a466,0x18000f08024b466,0x100217070a0ba46,0x1c020f1e8e45046,0x3808201a08824ac47,0xa01080a0b265,0x1c0213070a0ba46,0x20002a180e8bc5047,0x300c2a1d070dc5047,0x140213080a0b246,0x1c020f1d0d45046,0x70083c3818070545048,0x20042c19080d45047,0x3804221d07824a447,0x180018078a0aa46,0x18001007820aa66,0x8030416ca045,0x1000160d0a4a046,0x20002c1a0c824a047,0xa0104164a045,0x1000120d0a4a046,0x2000241a0c824a047,0x1006150c0a09e46,0x2000241a0a824a047,0x1004180a8a09e46,0x80004154a045,0xa010e0a0a265,0x142c1c00820a266,0xa010b0a0a265,0x14021c09820a266,0x1402130b020a266,0xa00098a0a265,0x141e1c00820a266,0x14021607820a266,0x14001307820a266,0xa01078a0a265,0x80105020ba85,0x18021705024b466,0x1c020d0b0a0ba46,0x1c040c0d0a4ac46,0x14141b00024b066,0x18041705820b266,0x14041205824b466,0x280c2a1705020ba47,0x300016130e8e45047,0x3008281a06824ac47,0x1c041406824ac66,0x1c000a098a0ba46,0x2004320c0e0c85247,0x2004181c0c8cc5047,0x14020c098a0b246,0x2008161d0d024a447,0x300c301a05020a647,0x14060a0c0a0a646,0x141a1b00824a866,0x14041705020aa66,0x18021405020aa66,0x18021005024b466,0x20002c1105820ba47,0x2008160f0e8e45047,0x3804221a06024ac47,0x1c041106024ac66,0x300c2a0f05020ba47,0x4010541c16058745048,0x5018443a150505c5048,0x2808201305820b247,0x30001c0b0e8d45047,0x7000583411058505248,0x3808220b0b0d45047,0x3804221a05824a447,0x3004300f05020aa47,0x1c041105824a466,0x18060b070a0ba46,0x200418180e0b85247,0x2004141b088dc5047,0x10020b080a0b246,0x200418140e0b85247,0x60186436150603c5048,0x300c260c0c8bc5047,0x3804141c088cc5047,0x2000320b080d45047,0x1c000c078a0aa46,0x1c020c0e0a49c46,0x300c301a068209e47,0x14060d0c0a09e46,0x200c2a1a060209e47,0x30002c1305820a247,0x10060c0a8a09e46,0x10141b00024a066,0x14021605820a266,0x14021305020a266,0x14000f05820a266,0x18040a05824b466,0x300c320b05020ba47,0x1c02191d0ac5046,0x2004181a06024ac47,0xe03060a4ac65,0x38002a0b05020ba47,0x20002a180d0ac5047,0x20002a1a0c0ac5047,0x1c0214058a0b246,0x1c001a1a8ac5046,0x380c321d090ac5047,0x180619190ac5046,0x2004181a05824a447,0x2808300b05020aa47,0x18040d05824a466,0x280c220b05020ba47,0x380030110d8ac5047,0x200c1c1b0c0ac5047,0x100410058a0b246,0x20082a0e0d0ac5047,0x60186434120882c5048,0x300426100b0b45047,0x200c221d090ac5047,0x30041e17090b45047,0x2008200b05020aa47,0x1002111d0ac5046,0x380c301d070ac5047,0x100218170ac5046,0x38082a1a070ac5047,0x20082a18070ac5047,0x100211190ac5046,0x3808161c060249c47,0x1c0016058a0a246,0x100212058a0a246,0xc01060a49c65,0x30001a0b05020ba47,0x28081a190d0ac5047,0x280c181a0c8ac5047,0x18000c058a0b246,0x30001a150d0ac5047,0x700060241b0682c5048,0x3800240b0b8b45047,0x380c1a1d090ac5047,0x38042e0b090b45047,0x3000180b05020aa47,0x30001a110d0ac5047,0x70006434100682c5048,0x30001c0b0b8b45047,0x401048221b0682c5048,0x60005c280e058345048,0x280c1610090b45047,0x300c141a088ac5047,0x3000300b078b45047,0x2008280b078b45047,0x18000a058a0a246,0x18000d1d0ac5046,0x601860340a0682c5048,0x30003016068ac5047,0x2808241a068ac5047,0x20082816068ac5047,0x1c0212168ac5046,0x700844340a0682c5048,0x401064200a0682c5048,0x2808280e068ac5047,0x3000200e068ac5047,0x3008141a068ac5047,0x2808300a068ac5047,0x3804280a068ac5047,0x2008200a068ac5047,0x3000180a068ac5047]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,3] tails w1x1=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x2 : List ℕ := [0x20409876a4,0x4081c0187685,0x9130e47865,0x208130f0b245,0x208130f07265,0x42e1c040987266,0x8130dc7265,0x6081a0187685,0xc3015028a47866,0x42608138e47846,0xc2a08130f46c46,0x503801048987266,0xc30140489c6c66,0x208120d47865,0x1237020c87a46,0x408291d0c86e26,0x103c020cc7046,0x209130d07265,0x404140f0aa45,0x1038028f06a46,0x8103a030d86a46,0x209128e4a845,0x405140f06a65,0x583802038a06a66,0x406140d86a65,0x8281c028a06a66,0x82418028a06a66,0x8130c86a65,0x408188187685,0xc2218028a47866,0x4102f038e47846,0x41031038f46c46,0x403800048987266,0xc30100489c6c66,0x82215028a47866,0x582810048907a47,0x18382406148e86e27,0x84c360e040947047,0x822140489c6c66,0x41030020d47846,0x105c082e048ec6827,0x10403a04140d86a27,0x41e08130d07246,0x1231030f46446,0x1060340e028a06647,0xc2206148dc6446,0x403800020a06a66,0xc2e10020a46466,0xc2611030a46466,0x9120c47865,0x41038028b87a46,0x410241e8b86e26,0x4083b040bc7046,0x208128c07265,0x82809128b87a46,0x84c1036020f06227,0x30cc3602040d86227,0x2409130c07246,0x410261d0b86626,0x10603a05140b86627,0x40829190e05e26,0xc123d020bc6846,0x2c06140c06a46,0x5140c06a65,0x208128f0a245,0x41036028f06246,0xc3c048d86246,0x208128e4a045,0x2409130f06246,0x483817048946247,0x2409138e05e46,0x123b030c86246,0xc3208138d05e46,0x8120d4a045,0x208128f06265,0x583802048946266,0x208128d86265,0x483801048946266,0x42c13040946266,0x209128c86265,0x41e1c040946266,0x41e16040946266,0x1e13040946266,0x8128bc6265,0x60c040987685,0xc320b0409c7866,0x41a08130e47846,0x1a08120e86e46,0x8161c040987266,0x42e0c040987266,0xc2a0b0409c7866,0x18541416030a07a47,0x184c102a020e86e27,0x84c360a040947047,0x8280d0489c6c66,0x81a05140d47846,0x105c082a048ec6827,0x8303a04140d86a27,0x1609130d07246,0x1804140e86646,0x1060340a028a06647,0x41404140e06646,0x181c028a06a66,0x8300a028a06a66,0x8280a028a06a66,0xc220b0409c7866,0x341c16030a07a47,0x1024600a020e86e27,0x83c360d040947047,0x8200d0489c6c66,0x481e0c048907a47,0x2090601c0b048907a28,0x9068200b048987228,0x840280a048987247,0x840082a040e86627,0x6044321b028a06628,0x83c1a08128d07227,0x1838360b030a46847,0x105c200a020a06a47,0xc220b030a46466,0x41a08128c47846,0x10246e0a020ec6027,0x10247a0a030d86227,0x81608128c07246,0x184c102a020ec6027,0x109874320a040906028,0x184c102a028c07227,0x182c3a08128c86227,0x581a06140c06a27,0x81405140c06a46,0x41a08138e85e46,0x1060340a0489c5e47,0x41a08120e05e46,0x50340d0489c5e47,0x858240c048946247,0x1a09138d05e46,0x161c040946266,0x42e0a040946266,0x4260a040946266,0x41e0a040946266,0x208128b47865,0x81239030a87a46,0x40a291e8e05426,0xc103a028ac7046,0x205148a87065,0xc2a08130a87a46,0x10602409120e85627,0x38d03a00040e45627,0x42608128b07246,0x410261e8d45426,0x8048603401030d45428,0x12261b0d05a26,0x123b030b46846,0x2c09128b06a46,0x609120ac6865,0x1231030a87a46,0x207011020e85627,0x10107410040e45627,0x41e08128b07246,0x10482009120e85627,0x20a05c1e1b040945a28,0x10502205140e45627,0x48c43400020d05627,0x8207211020d05627,0x1c09128b06a46,0x12261e8c45426,0x48dc3602030c45427,0x410251b0c05a26,0x84c3a08130c45427,0x642406140c45627,0x1225190c05a26,0x4103c020b46046,0x2c06140ac6246,0x2406140ac6246,0x604148a86065,0x41a08130a87a46,0x10601409128f05a27,0x8283807140dc5a27,0x1806140ac7246,0x10501409128f05a27,0x10b874280a040945a28,0x8302804140e45627,0x8247a0a028d05a27,0x8343208120d05627,0x41808130a86a46,0x10401409128f05a27,0x605c1e1a040945a28,0x302004140e45627,0x20804c380a040945a28,0x20805c260a040945a28,0x342208120d05627,0x10283809128c05a27,0x10282c07140c45627,0x8282407140c45627,0x81609130a86246,0x80a281d0b45626,0x187416040b45627,0x12271c0a85626,0x10503804140b45627,0x8582608128b05a27,0xc28190b45626,0x18780e040b45627,0x83c2c08128b05a27,0x3c2608128b05a27,0x41027188a85626,0x102c3a08130a85a27,0x85c1808130a85a27,0x84c1808130a85a27,0x83c1808130a85a27,0x81026158a85a26]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,2] tails w1x2=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x3 : List ℕ := [0x801018b6a4,0x10000b010ba85,0x2402170c014b466,0x12000296cb045,0x12000d894b065,0x20321a01010ae66,0x12030b094b065,0x100109010ba85,0x2400190981cb866,0x2400130c094b446,0x2400120d09cae46,0x20241a0181cae66,0x2404130c01cac66,0x100109890b465,0x24041709090ba46,0x2404141d8dc4846,0x4808261d0a01cac47,0x10030a898ac65,0x12010216ca845,0x2402170d890a846,0x48042e1d0c810a847,0x120102964a845,0x12010d890a865,0x24021b0b810a866,0x10000c094aa65,0x20281a01010a666,0x2000180a014aa66,0x120109890a865,0x100007014ba85,0x2400190781cb866,0x2006110b894b446,0x24000e0d09cae46,0x20060e0d010ae66,0x2404170881cac66,0x2400130701cb866,0x4808301507814b447,0x400428110d8dc4847,0x48001e150d014b047,0x2404150801cac66,0x2002100a894b446,0x48041e160e8c84e47,0x90105034130705c4848,0x24000f0a098b246,0x2004100d090a646,0x4000301c08010a647,0x480c22170c818a447,0x201c1a0101ca666,0x24021908818a466,0x2402110a818a466,0x24020f07018b466,0x20001807890ba46,0x48042e160d0c04847,0x4808221d0781cac47,0x12020889cac65,0x20061407890ba46,0x48002e150d0c04847,0x90005c3a120c8404848,0x20061407898b246,0x2002131d0c04846,0x80084c3a120c8404848,0x48002a12080dc4847,0x480c221d07818a447,0x4008300e08014aa47,0x120108898a465,0x12000216ca045,0x2406190d094a046,0x4800321b0b810a047,0x120002964a045,0x2400150d094a046,0x48002c150d010a047,0x2002140c89c9e46,0x4800261b09010a047,0x2400190a09c9e46,0x100002154a045,0x12000d890a065,0x2400190d810a066,0x10010b094a265,0x242a1b00014a066,0x20021709014a266,0x120009098a265,0x20221a0001c9e66,0x2002100b014a266,0x20021207814a266,0x120107090a065,0x100105010ba85,0x2400160681cb866,0x20060d0b894b446,0x4800181a0d810ae47,0x201a1a00010ae66,0x24001905814b066,0x2402150501cb866,0x48082e1405010ba47,0x48002a0c0e0dc4847,0x4808261b05014b047,0x2402150601cac66,0x20060c09894b446,0x400c16170d8c84e47,0x40041a1b0a0dc4847,0x20060c0989cac46,0x20000c0d090a646,0x4008301a05010a647,0x20040a0c090a646,0x20141a0001ca666,0x24021706810a866,0x24061305810a866,0x24000f0681cb866,0x4004300f05010ba47,0x48001c0c0e8dc4847,0x48001c1a05814b047,0x2402110601cac66,0x4004201305010ba47,0x800860240e058744848,0x8018403a150505c4848,0x4004201305018b247,0x480018100e0cc4847,0x801858360e060544c48,0x4800220b0a0dc4847,0x48041e1b06810a847,0x4008301005014aa47,0x24061105818a466,0x24000d08094b446,0x4808300a0d8bc4e47,0x480c141a0b8c04847,0x24000d0809cac46,0x480018120d8bc4e47,0x9010643414058384c48,0x400c2a0a080dc4847,0x4808141a098c04847,0x48002c0c098c04847,0x24060b08898a446,0x4800181a0d81c9e47,0x4808301a0501c9e47,0x24000a0c09c9e46,0x4004241a0681c9e47,0x48082e1405014a247,0x24040d0909c9e46,0x201a1a0101c9e66,0x24021905010a066,0x24021505010a066,0x24000f06810a066,0x24060c05814b466,0x4808320c05814b447,0x2002181d0ac4846,0x480c181a0581cac47,0x24020d0601cac66,0x400c2a0c05814b447,0x480830120d0ac4847,0x4008281c0c8ac4847,0x400c2a0c0581cac47,0x2404141d0ac4846,0x4808301d090ac4847,0x240018198a84c46,0x4808161b06818a447,0x24001706898a446,0x120106898a465,0x4800220c05814b447,0x400022180e0ac4847,0x4008201c0c8ac4847,0x4800220c0581cac47,0x400428110d0ac4847,0x80184034190a02c4848,0x400820140c8ac4847,0x400c221d090ac4847,0x48082218090ac4847,0x2400110589ca446,0x20061a180ac4846,0x4008301d070ac4847,0x480c220f0c0a84c47,0x4000281c088ac4847,0x40082816088ac4847,0x200611198a84c46,0x480c181a058189c47,0x4808320c058189c47,0x400c2a0c058189c47,0x24060c058189c66,0x48001a0c05814b447,0x480018180d0ac4847,0x48041a1b0c0a84c47,0x48001a0c0581cac47,0x480018140d0ac4847,0x801860241b0602c4848,0x480814140c0ac4847,0x4800181d0a8a84c47,0x4800320c0a0ac4847,0x24000b06898a446,0x480018100d0ac4847,0x80186434100602c4848,0x48001c0c0c0ac4847,0x801848221b0602c4848,0x80186424100602c4848,0x4808220c090ac4847,0x400c161d088a84c47,0x40002c0c088ac4847,0x4004240c088ac4847,0x48001a0c058189c47,0x24000c1d0ac4846,0x4800321a060ac4847,0x200219160ac4846,0x800848340d0602c4848,0x48003212060ac4847,0x48002a12060ac4847,0x48001c1a060ac4847,0x48002c11060ac4847,0x400c1c15060ac4847,0x24040e160ac4846,0x480c141a060ac4847,0x4808320a060ac4847,0x400c2a0a060ac4847,0x4800220a060ac4847,0x48001a0c058a84e47]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x3 : check [1,3,1] tails w1x3=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x4 : List ℕ := [0x10faa3,0xe000c018b685,0x30c094f864,0x30c1708a64,0x10e09cf264,0x6180d018ec65,0xc89cee64,0x8020a018b685,0x6150c818f865,0x82e130b8688866,0x6150d0d88c65,0x4140e014f265,0x6150c018ec65,0x20a894f864,0x417098e88865,0xc30190d8d04a66,0x263c000608865,0x909cee64,0xc2a1d0d0d04a66,0x4180e0cc8865,0x323b008488c65,0x6171b0488e65,0xe09cea64,0x4180d014ea65,0xc090e664,0x2130d81ce465,0x160901ce665,0x20a090e664,0xc000801cb685,0x60e0c818f865,0x42e100b8688866,0x6110d0d88c65,0x4100e014f265,0x61808818ec65,0x61507018f865,0x420130b8688866,0x420140d0e44a66,0x41e1c098608866,0x61508818ec65,0x210098e88865,0x820170d0cc4866,0x10403a12098644a67,0x4110a8d88c65,0x6110d8c88c65,0xc321d070488c66,0x42630090604866,0x4100d014ea65,0x21908818e465,0x20f0981ce465,0x308894f864,0x217080e88865,0xc32180d8c04a66,0x41e1b080608866,0x709cee64,0x213080e88865,0x82e140d0bc4866,0x407803098644a66,0x111a8588c65,0x2111d8d04a65,0x18643413090404a67,0x10502210098644a67,0x203c0004c8865,0x2439098444c66,0x8090e664,0x2089708a64,0x4180e8bc8865,0x2c1c0c8448c66,0xb9388e64,0x4140e8bc8865,0x8301d0a03c8866,0x2181a03c8865,0x243b008448c65,0x6180a0bc8865,0x3079488e64,0x10e090e264,0x160d818e265,0x20c090de64,0x120d818e265,0x4140c010de65,0x20a090de64,0x2100e01cdc65,0x4110c010de65,0x41408810de65,0x208890de64,0x6018f684,0x190581cf865,0x40d0b8f08865,0x60d0d0d88c65,0x40c0e014f265,0x6180581cec65,0x6130501cf865,0x8300b0a8708866,0x418140e8e44a66,0x161c098608866,0x41206810ee65,0x20c098e88865,0x41a190e8d04a66,0x10503a12058644a67,0x60c0a8d88c65,0x60d0d8c88c65,0x34321b008488c66,0x60b0c8c88c65,0x40c0d014ea65,0x61905818e465,0x2130581ce465,0x60e0581cf865,0x41e17060688866,0x18100e8e44a66,0x161b080608866,0x41105010ee65,0x4260c088708866,0x10402e13050744867,0x10443a12058644a67,0x4260f050608866,0x1a110e8d04a66,0x18603a0e058504a67,0x82a30050604a66,0x30201c0004c8866,0x830100504c8866,0x41005010e665,0x20d080f08865,0x41a190d0c04a66,0x4181c088e44a66,0xd088d88c65,0x1a150d0c04a66,0x10603a120583c4867,0x43033050444a66,0x181c088d44a66,0x82839058444a66,0x40a070d48c65,0xa0d8c48c65,0x141c0c8448c66,0x20a0b0c48c65,0x4141b090448c66,0x830140683c8866,0x20a090c48c65,0xa0d818e265,0x61805818dc65,0x61306018dc65,0x41105818dc65,0x60c05810f865,0x42e0d060708866,0xc30190d8a84c66,0x163c000608865,0x60b05014f065,0x81615060708866,0xc32130d0b04a66,0xc2a1b0c0a84c66,0x18120685c8866,0x2151d0a84c65,0x1854301a098284c67,0x218190ac4865,0x183c0004c8865,0x818180504c8866,0x305890e864,0x8200d058708866,0xc320e0e8b04a66,0x18643618080284c67,0x8200d0505c8866,0xc26110d0b04a66,0x1060241c0882c4867,0x83235078304a66,0xc221a098a84c66,0xc320e098b04a66,0x8200a0604c8866,0x2111d8a84c65,0x18643a0e080284c67,0x30300702c4866,0x4223a098284c66,0xc2619070b04a66,0x14188ac4865,0x183d0183c8865,0x42e0d050408866,0x81615050408866,0x60b05010e065,0x41a0c058708866,0x18180d0ac4866,0x85c3a16060284e67,0x41a0a0605c8866,0x418140d0ac4866,0x84c3617060284e67,0xc2619150304a66,0x8161c0a8a84e66,0xc320a098b04a66,0x20a060cc8865,0x18100d0ac4866,0x83c3a16060284e67,0x3231058304a66,0x83c2a1b060284e67,0x186028100502c4867,0xc220a098b04a66,0xc161b080a84e66,0x320b088b04a66,0xc260a088b04a66,0x41a0a058408866,0xd1d8b04a65,0x8343a19050304a67,0x1a0b0c8b04a66,0x68543a01050304a67,0x1060280d0502c4867,0x41a0a0a8b04a66,0x68443a01050304a67,0x1060200d0502c4867,0x1050200d0502c4867,0xc160a088b04a66,0x307a030502c4866,0x1030300d0502c4867,0x30240d0602c4867,0x10401a0a0602c4867,0x1a0c058a84e66]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x4 : check [1,4,0] tails w1x4=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 4) : ∀v∈tails,Evidence ([1,b,4-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k1x0
  · exact check_sound _ _ _ k1x1
  · exact check_sound _ _ _ k1x2
  · exact check_sound _ _ _ k1x3
  · exact check_sound _ _ _ k1x4
private def w2x0 : List ℕ := [0xa0baa3,0x17000a4b484,0x4370b024b465,0x11416cb044,0x31d0a0ae64,0x42e1c00820b266,0x21c0a4ac64,0x13018a0b484,0x23709024b465,0x6350b0a0ba45,0x28031d0a4ac45,0x43d0a024ac65,0x2617010a0b265,0x1198a0b464,0x360a8a0ba45,0x371d0d45045,0x263b010a0b245,0x31a0a4ac64,0x2000496ca845,0x321b108a0a845,0x721b0b824a846,0x214154ac44,0x1d0a0a664,0x125d0c0046465,0x30001c820a665,0x8241c00820aa66,0x2e0019020aa65,0x2198a4a464,0xf010a4b484,0x23608024b465,0x22011b0a0ba45,0x20031d0a4ac45,0x8221d01024ac66,0x2e0f010a0b265,0x1e0219024b465,0x6c1308820ba46,0x4c20001e8e45046,0x4661c08020b246,0x2810018a4ac65,0x2e098a0ba45,0x10dc381b070545047,0x8dc3818070545047,0x230098a0b245,0x221d108a0a445,0x86e1c07020aa46,0x6310b8a4a445,0x24221d048846466,0x2e0318824a465,0x200019020aa65,0x2f08024b465,0x2e03170a0ba45,0x371d8c45045,0x1e3b010a0b245,0x2188a4ac64,0x233070a0ba45,0x5430001e8bc5046,0xc6a1d070dc5046,0x233080a0b245,0x42f1d0d45045,0x8bc3818070545047,0x46c19080d45046,0x4601c07020aa46,0x3000178a0aa45,0x220118024a465,0x31416ca044,0x2c031d0a4a045,0x2c3c018a4a045,0x114144ac44,0x24031d0a4a045,0xc6a1a0c0209e46,0x320c8a4a045,0x243c018a4a045,0x39090a4a045,0x114944a444,0x31d0a09e64,0x82e1d010249c66,0x31c0a09e64,0x43d0a0249c65,0x2818008a49c65,0x21a8a09e64,0x1e1c00820a266,0x2e0f000a0a265,0x260f000a0a265,0x2180a49c64,0xb000a4b484,0x1616010a4b465,0x14031c0a4b845,0x18031d0a4ac45,0xc181d01024ac66,0x1817008a0b265,0x43205824b465,0x46e1405024b446,0x2c26001e8e45046,0x30281c018a4ac46,0x1814018a4ac65,0x1a02190a4b845,0x6016001d8d45046,0x28063a0b8d45046,0x1401190a4b045,0x2c043d0d024a446,0x86e1c05020aa46,0x1a021b8a4a445,0x81a1d00824a466,0x1a18008a4a465,0x280a008a0aa65,0x1610000a4b465,0x60022f05024b446,0x2c20001e8e45046,0x30201c018a4ac46,0x1810018a4ac65,0x8601305024b446,0x6854300e0e0845047,0x8854340b000dc5047,0x302810018a4ac46,0x3816021e8d45046,0x8bc3a18050545047,0x3022011b0d45046,0x8621a05824a446,0x64043005824a446,0x1610018a4a465,0x1803170a4b845,0x2c2e001d8c45046,0x30023d078e45046,0x2a078a4b045,0x2c26001d8c45046,0xb84c380d000c45047,0xc660c078e45046,0x30063a078d45046,0x283201180d45046,0x1603170a4a845,0x18011e0a49c45,0x2c2e1d000a0a246,0x42c0b8a49c45,0x2c261d000a0a246,0x2c2e13000a0a246,0x18011a0a49c45,0x4181d010249c66,0x1818008a49c65,0x1814008a49c65,0x140f008a0a265,0x180a008a4b465,0xc720b05020ba46,0x4391d0ac5045,0x163b010a0b245,0x3160a4ac64,0xc6a0b05020ba46,0x5430001d0ac5046,0x54003a0c0ac5046,0x434058a0b245,0x3a1a8ac5045,0xc721d090ac5046,0x639190ac5045,0x30161d000a0aa46,0x8700b05020aa46,0x180d008a4a465,0xc620b05020ba46,0x6022001d8ac5046,0xc5c1b0c0ac5046,0x430058a0b245,0x541c021d0ac5046,0xb8403815000b45047,0x54002e0c0ac5046,0xc621d090ac5046,0x642202190ac5046,0x8600b05020aa46,0x311d0ac5045,0xc701d070ac5046,0x638170ac5045,0x54043a070ac5046,0x540438070ac5046,0x631190ac5045,0x163d000a0a245,0x36058a0a245,0x32058a0a245,0x1160a49c64,0x8001a0b05020ba47,0x2c2e001e0b45046,0x28023c0b8b45046,0x4000c058a0b246,0x2c26001e0b45046,0x584c3818000b45047,0x640b0b8b45046,0x4561d090b45046,0x2c2e02190b45046,0x800180b05020aa47,0x2c20001e0b45046,0x585c3a10000b45047,0x3816021b8b45046,0x584c3a10000b45047,0x985c200c000b45047,0x2c1e02190b45046,0x30023c078b45046,0x601600178b45046,0x8680b078b45046,0x4000a058a0a246,0x2d1d0ac5045,0x68643a0c000ac5047,0x600036068ac5046,0x8641a068ac5046,0x86816068ac5046,0x432168ac5045,0x68443a0c000ac5047,0x6864220c000ac5047,0x8680e068ac5046,0x40002e068ac5046,0x30003a068ac5046,0x8700a068ac5046,0x8680a068ac5046,0x8600a068ac5046,0x800180a068ac5047]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,3] tails w2x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x1 : List ℕ := [0x4040807aa4,0xc17048807485,0xe09100d87a65,0x809110f4ac45,0xe091e8886c65,0x1c123d0c0086c66,0xc09118e06c65,0xc13048807485,0x102416048887a66,0x102a08110d87a46,0x1012350e8886c46,0x1c123d0a8086c66,0x182e14040847266,0xc09100c87a65,0x103208108c87a46,0x1412231d0dc6426,0x14123b010d07246,0xc08108d07265,0x809108f4a445,0x1c32081e8846446,0x1c123a008dc6446,0x809118dca445,0xe091e8846465,0x1c123d0c0046466,0xc09118dc6465,0x1c123d0a8046466,0x1c3015048846466,0xc09118cc6465,0xc10048807485,0x1c1037070007a66,0x10122e010d87a46,0x1012310e8886c46,0x1c221d048886c66,0x182017040847266,0x14240e048887a66,0x40903213080007a47,0x304820091d0847227,0x284c3610040887247,0x182014040847266,0x1c102e008c87a46,0x409032110e8846427,0x20443408108dc6427,0x141030008d07246,0x1022081e8846446,0x20443a18040846447,0x102208108dc6446,0x1c221d048846466,0x1c2218048846466,0x182014040806a66,0xc09100b87a65,0x101038008b87a46,0x10123b110dc5c26,0x18123d000c07246,0xa08108c07265,0x101034008b87a46,0x386024091e8845c27,0x20543608110dc5c27,0x204812008c07246,0x1412221d0cc5c26,0x30603a09100cc5c27,0x1412231a0dc5c26,0x14103b010c06a46,0x102c09110c06a46,0xa08100c06a65,0xe08108f49c45,0x1830091e8845c46,0x18103c018dc5c46,0x809110dc9c45,0x1c28091e8845c46,0x30603a12048845c47,0x244815010dc5c46,0x1c103a008cc5c46,0x1c1037010cc5c46,0xc08110cc9c45,0xc081e8845c65,0x18301d048845c66,0xc09110dc5c65,0x18281d048845c66,0x182818048845c66,0xc09110cc5c65,0x1c201d048845c66,0x183010048845c66,0x1c2810048845c66,0xe09108c05c65,0x80b040847485,0x1c1237050047466,0x101409110d87a46,0x24480d0e8886c46,0x1c1a1d048886c66,0x18300b040847266,0x1c2608150047466,0x38207214058007a47,0x305014091d0847227,0x282c3815040887247,0x1c2a0c048886c66,0x101a08108c87a46,0x303432081e8846427,0x30247a0a018dc6427,0x1c1608108d07246,0x1c1a091e8846446,0x3034301a048846447,0x1c1608118dc6446,0x1c1a1d048846466,0x1c320c048846466,0x18280b040806a66,0x1c1230050047466,0x38205c18058007a47,0x304014091d0847227,0x282c3610040887247,0x10220c048886c66,0x38481231058007a47,0x7098641e0c040807a28,0x60a070220a048847228,0x584c080f040887247,0x30281c091e0886a27,0xb02840301a040806a28,0x3824600a008d07227,0x30281e1b040886a47,0x285c140e040886a47,0x10220c048846466,0x10102c008b87a46,0x386014091e8845c27,0x28343608110dc5c27,0x18102a008c07246,0x385014091e8845c27,0x70c0682a0b040845c28,0x20541608110dc5c27,0x30247a0a010cc5c27,0x38246e0a010cc5c27,0x181409100c06a46,0x1c18081e8845c46,0x38303417048845c47,0x14122d010dc5c46,0x38303a12048845c47,0x60500818048845c47,0x141809110cc5c46,0x18181d048845c66,0x18300c048845c66,0x181814048845c66,0x181e0b040806266,0xe08108a87a65,0x1c3009108a87a46,0x18103d118dc5426,0x14123d000b07246,0xa08110ac7265,0x1c2809108a87a46,0x38602a08108f45427,0x38543a08108e05427,0x142409108b07246,0x10123d110cc5426,0x30247a19010cc5427,0x1c1021198e05426,0x18103a008a86a46,0x141236000b06a46,0xc08110a86a65,0x1c2208108a87a46,0x38443008108f45427,0x4890221d008e05427,0x10102f008b07246,0x38442a08108f45427,0x70c0682a10048845428,0x384c2208108e05427,0x30247a0f010d45427,0x20246e10010d45427,0x141e08100b06a46,0x18103d108c45426,0x3020701d008c45427,0x141221188e05426,0x30247a14008c45427,0x38501237008c45427,0x1c1021180d45426,0x14123b010a86246,0x141038000ac6246,0x204814000ac6246,0xc08108a86265,0x1c1a08108a87a46,0x38641808108f45427,0x3820740b018dc5427,0x18102a010ac7246,0x38541808108f45427,0x60c074240d048845428,0x38541608108e05427,0x382c3a08110d45427,0x305c1a08110d45427,0x141809110a86a46,0x20441808108f45427,0x7080682e0d048845428,0x38441608108e05427,0x708074240d048845428,0x60a060220d048845428,0x303c1a08110d45427,0x3820740b008c45427,0x28303009108c45427,0x60500809108c45427,0x1c1608108a86246,0x1c123a110ac5426,0x38643a08110ac5427,0x1810231c0ac5426,0x38543a08110ac5427,0x20602a09110ac5427,0x1c12231a0ac5426,0x38443409110ac5427,0x20443009110ac5427,0x38442a09110ac5427,0x101222188ac5426,0x30303a08108a85a27,0x30601608108a85a27,0x38501608108a85a27,0x38401608108a85a27,0x181022158a85a26]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,2] tails w2x1=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x2 : List ℕ := [0x8020807aa4,0x1217030807485,0x1206100e07665,0x1204110f4ac45,0x12041d0806e65,0x24321d030886c66,0x1005110dc7265,0x1213030807485,0x202416020847a66,0x20240815010d87a47,0x2028041e0847246,0x20281c030847266,0x242619038886c66,0x1007108d07665,0x203205108c87a46,0x2408201e0e06626,0x240a3b010d07246,0x1004118c86e65,0x1204108f4a445,0x2432061e8846446,0x240e3a008dc6446,0x1204118dca445,0x10071d0806665,0x20301c028806a66,0x1004100e06665,0x242a1d038846466,0x242619038846466,0x1005110c86a65,0x120f038807485,0x30240817070007a67,0x24082e010d87a46,0x2020041e0847246,0x20201c028847266,0x243211030886c66,0x20240e020847a66,0x40640c33080007a47,0x405022051e0847227,0x40503811028847247,0x202410030847266,0x202205108c87a46,0x48382c061e0886a27,0x483c3a07100d07227,0x28200810008d07247,0x201c061e0886a46,0x40383819030886a47,0x202006100d86a46,0x20201c028806a66,0x203010028806a66,0x242611038846466,0x1207100c07665,0x203005108b87a46,0x20083c118e05e26,0x240c3d000c07246,0x1004118b86e65,0x202804108b87a46,0x40401430140e8845c28,0x4040142a1b010dc5c28,0x202406108c07246,0x2008231e8d05e26,0xc0243a06100cc5c27,0x200c201a8e05e26,0x200a3b010c06a46,0x202c05110c06a46,0x1004110b86665,0x1007108f49c45,0x2030041e8845c46,0x200c3c018dc5c46,0x1204110dc9c45,0x30240e140e8845c47,0x48603a14020845c47,0x242a05110dc5c46,0x200e3a008cc5c46,0x30240817010cc5c47,0x1006110cc9c45,0x12041d0885e65,0x5c101c028806266,0x1004118e05e65,0x240c3c090006266,0x202e13028806266,0x1007118d05e65,0x40121d038845c66,0x243010030845c66,0x242214030845c66,0x1006100bc6265,0x100b020847485,0x242e04150007a66,0x341205110d87a46,0x2018061e0847246,0x20181c030847266,0x24320b038886c66,0x30240e13050007a67,0xc8200c34058007a47,0x483028041e0847227,0x60483409030847247,0x20280a030847266,0x241407108c87a46,0x40581a061e0886a27,0x48187a0a008d07227,0x241805108d07246,0x2810061e0886a46,0x40283819030886a47,0x30240c0a010d86a47,0x20181c030806a66,0x20300a030806a66,0x242a0b038846466,0x242004150007a66,0x6048101c18058007a48,0x604012041e0847227,0x4040141a030847247,0x20200a030847266,0x88202805158007a47,0x90b840280d020807a28,0x809068200b038847228,0x6020240e030847247,0x40381a061e0886a27,0x80b02c201a020886a28,0x4840082a008d07227,0x40281c1b030886a47,0x50381216030886a47,0x20200a030806a66,0x201407108b87a46,0x505812071e0846227,0x50203406108c07227,0x201804108c07246,0x402c26041e8806227,0x80a0682c0b020846228,0x48282407108c07227,0x48187a0a000c06a27,0x485c082a000c06a27,0x30240c0a000c06a47,0x2014041e0846246,0x4058181a028846247,0x201406108d86246,0x50503409028846247,0x50202818028846247,0x241406108c86246,0x20161c028806266,0x242e0c028806266,0x201613028806266,0x20200d030845c66,0x1206100b07665,0x601204108a87a46,0x20083a110e45626,0x240a3d000b07246,0x1007118a86e65,0x240e34008a87a46,0x48602804108f45427,0x48187a14018dc5427,0x240a32008b07246,0x200c3a118c85626,0x48187a19010cc5427,0x240e201a0e45626,0x20083a008b06a46,0x240a36000b06a46,0x1007110a86665,0x202206108a87a46,0x48602004108f45427,0x80243a04118dc5427,0x20082f008b07246,0x48442804108f45427,0x80a0682c10028845a28,0x48402804118dc5427,0x48443a05110cc5427,0x48443005110cc5427,0x2820080f000b06a47,0x200c3a100c45626,0xc0243a05108c45427,0x200c22170e45626,0x48187a14008c45427,0x485c2804108c45427,0x200c231a0b85626,0x20083b010ac6246,0x203005100ac6246,0x202804100ac6246,0x1004118b05e65,0x241804108a87a46,0x40601a04108f45427,0x48303a04118dc5427,0x201804110ac7246,0x48302804108f45427,0x80a0682e0a028845a28,0x48302804118dc5427,0x58243a04110d45427,0x68641006110cc5427,0x241805110a86a46,0x40401a04108f45427,0x80b0681e0c030845a28,0x40401604118dc5427,0x80a070220a028845a28,0x80c048200a028845a28,0x583c1007110d45427,0x48303a04108c45427,0x40601604108c45427,0x48302804108c45427,0x201607108a86246,0x200c3a100b45626,0x40583406110b45627,0x200c231c0a85626,0x40503406100b45627,0x40602406100ac5a27,0x200822190b45626,0x40383406110b45627,0x40581c06110ac5a27,0x40482006100ac5a27,0x240822188a85626,0x60203807108b45427,0x68641007110ac5427,0x48302806108b45427,0x60401206108b45427,0x200c22158a85a26]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x2 : check [2,2,1] tails w2x2=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x3 : List ℕ := [0x1890b8a3,0x1701894b484,0x2c021b810ba65,0x2000296cb045,0x21e89cac64,0x82e1c00018b266,0x11c09cac64,0x1301094b484,0x2360a010ba65,0x2330c094b445,0x24031d09cae45,0x8281c00814b266,0x24011b818b265,0x1909cba64,0x23709090ba45,0x4331d0d84e45,0x8641c09818b246,0x11a094b264,0x11216ca844,0x2e031d89ca445,0x2e3c0189ca445,0x312148ae44,0x11e89ca464,0x2c1c01018aa66,0x31b89ca464,0x241c00018aa66,0x301400094aa65,0x31a898a464,0xf01898b484,0x3608010ba65,0x6310b894b445,0x2e0d09cae45,0x4201c00018b266,0x2c0218018b265,0x43207810ba65,0x46e1407010ba46,0x4024031d8dc4846,0x3c04320d018b246,0x280117818b265,0x4300a894b445,0x5c20031d8d04846,0x10d034130705c4847,0x4300a89cac45,0x1c021d09ca645,0x58043a07018aa46,0x581c190109ca646,0x3c07018aa65,0x1c1601098aa65,0x281000094aa65,0x1c0218814ba65,0x300017890ba45,0x3c20031d0d84e46,0x4601c07018b246,0x18098b264,0x43407890ba45,0x6426021e0b84c46,0xb83413080644c47,0x43407898b245,0x6321e8bc4e45,0x18d43a120b8384c47,0x540434078d84e46,0x203d00094aa45,0x40301100094aa46,0x18094aa64,0x2000216ca045,0x2370e09c9c45,0x86e1d0c8189c46,0x20003938ae45,0x26021e09c9c45,0x86e150d0189c46,0x2330c0989c45,0xc661d0a0189c46,0x438098989c45,0x213138a644,0x11e8989c64,0x42c1c01014a266,0x31b8989c64,0x241c00818a266,0x2e0019014a265,0x21989c9c64,0x1e1c01014a266,0x20001b014a265,0x240117814a265,0x3180989c64,0xb01094b484,0x43705010ba65,0x1a021b894b445,0x30003a0d810ae46,0x181c00818b266,0x161601098b265,0x141400890ba65,0x46e1405010ba46,0x2828031e8dc4846,0x8641a05818b246,0x181200898b265,0x180319894b445,0x2c2e001e8d04846,0x34023b0a0dc4846,0x18031989cac45,0x18001d090a645,0x30301d00094aa46,0x18001c090a645,0x8141c00018aa66,0x141601098aa65,0x141401094aa65,0x140f01090ba65,0x60022f05010ba46,0x5c0c0e8dc4846,0x4601c05018b246,0x200b00098b265,0x8601305010ba46,0x585c2a100d0804e47,0x8cc360e060584e47,0x8601305018b246,0x2c1e031e8d04846,0xb83c380a018c84e47,0x4416001a0dc4846,0x30201d00094aa46,0x30301000094aa46,0x140e01098aa65,0x1a0118094b445,0xc720b0e0c04846,0x34003a080dc4846,0x1a011809cac45,0x4816031e8c04846,0xc834170683c4e47,0xc6a0a080dc4846,0x28043a098c04846,0x581803198c04846,0x1a0118898a445,0x30003a0d81c9e46,0x86e1c05014a246,0x14031c09c9e45,0x8641a05814a246,0x46e1405014a246,0x1a021909c9e45,0x8161c00014a266,0x2c0b01094a265,0x141400894a265,0x161000094a265,0x1a0c00094ba65,0x8700b05010ba46,0x6371e8a84e45,0x30161d00098b246,0x140c00898b265,0x8680b05010ba46,0x6426021e8a84c46,0x46a1b0c0a84c46,0x8680b05018b246,0x4331e8a84e45,0xc701a098a84c46,0x4371a8a84e45,0x183d00094aa45,0x3606094aa45,0x16094aa64,0x8600b05010ba46,0x5c06310d0a84c46,0xc621a0b8a84c46,0x8600b05018b246,0xc62130e8a84c46,0xc0403415000ac4847,0xc6a0f0c0a84c46,0x8621a098a84c46,0xc7011098a84c46,0x2e06094aa45,0x43d178a84e45,0xc721b080a84c46,0x5c0639080a84e46,0xc6a1b080a84c46,0x642a01180a84c46,0x633180a84e45,0x30161d00094a246,0x8700b05014a246,0x8680b05014a246,0x180b00094a265,0x8001a0c05014ba47,0x282c021e0b44c46,0x30003c0b0b44c46,0x800180b05018b247,0x2824011e0b44c46,0x60603415000ac4847,0x3024011b0b44c46,0x2c003c090b44c46,0x2c2c02190b44c46,0x4000c05098aa46,0x281c011e0b44c46,0x60603a11000ac4847,0x8600a0b0b44c46,0x60503a11000ac4847,0x68602810000ac4847,0x281c011a0b44c46,0x30003a078b44c46,0x282c02178b44c46,0x282402178b44c46,0x800180b05014a247,0x42b1e8a84e45,0x86e1c068a84c46,0x638158a84e45,0x6854340c008a84c47,0x46e14068a84c46,0x540434058a84e46,0x4601c068a84c46,0x60022f068a84c46,0x86013068a84c46,0x431158a84e45,0x34003a060ac4846,0xc720a060ac4846,0xc6a0a060ac4846,0xc620a060ac4846,0x8001a0a060ac4847]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x3 : check [2,3,0] tails w2x3=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([2,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k2x0
  · exact check_sound _ _ _ k2x1
  · exact check_sound _ _ _ k2x2
  · exact check_sound _ _ _ k2x3
private def w3x0 : List ℕ := [0x904000baa4,0x217048807485,0x81c884ba64,0x911174ac44,0x91e888ac64,0x123d0c808ac65,0x91c888ac64,0x213048807485,0x26160408cb465,0x12330c080ba45,0x12350d888ac45,0x12350e808ac65,0x10380a004b265,0x819084ba64,0x103809880ba45,0x2410151d8d84446,0x20681a0a004b246,0x81a084b264,0x120800974a445,0x10360d888aa45,0x2c3c04888aa45,0x12080195ca445,0x91e884a464,0x123d0c804a465,0x91c084a464,0x12350e804a465,0x301504884a465,0x12080a884a465,0x210048807485,0x2e0f0408cb465,0x2410110b880ba46,0x12310d888ac45,0x12310e808ac65,0x103808004b265,0x26100408cb465,0x4024301507800ba47,0x2062150e8dc4046,0x20601a0a004b246,0x12310a808ac65,0x10300a880ba45,0x206c0f0d8d44446,0x48201c1c098e44447,0x103009084b245,0x12310d084a445,0x44321d04084a446,0x12310c084a445,0x22091e804a465,0x221804884a465,0x201404080aa65,0x817084ba64,0x123908080ba45,0x123b188d84445,0x20601c07004b246,0x818084b264,0x123508080ba45,0x246e150d8b84446,0x24661b070e44446,0x103208084b245,0x2410131d8b84446,0x48202e1b070d44447,0x205c0f098e44446,0x205c1b07808aa46,0x103607888aa45,0x818080aa64,0x8109749c44,0x10360d084a245,0x206c1c0c004a246,0x91115c9c44,0x10320d084a245,0x206c1a09004a246,0x10340b084a245,0x20641a09004a246,0x10360a084a245,0x12080114c9c45,0x81e8849c64,0x301d040849c65,0x10090c0849c65,0x20121d0a0049c66,0x2818048849c65,0x91a0849c64,0x10300e8049c65,0x2018048849c65,0x2811048849c65,0x1208080849c65,0x60b040847485,0x24101805800ba66,0x1a081b880ba45,0x1a091d888ac45,0x1a091e808ac65,0x181804084b265,0x123306000ba65,0x20701505004b446,0x2824091d0e04246,0x24661b06808ac46,0x181404084b265,0x24100c09880ba46,0x282c091d8d44446,0x4820141b098e44447,0x20120c0a084b246,0x1a091d084a445,0x34301a04884a446,0x1a091c084a445,0x1a091e804a465,0x320c04884a465,0x280b04080aa65,0x103105800ba65,0x4820321005004b447,0x281c091d0e04246,0x24621a05808ac46,0x181004084b265,0x24621405004b446,0x90601c0d048e84247,0xa040340a048e44247,0x246a0f06808ac46,0x3422081d0c84246,0x68603a0e040c84247,0x3422081c0c84246,0x34221d04084a446,0x30221904884a446,0x200b04080aa65,0x122d08080ba45,0x246e0d0d8b84446,0x2c123b0c8b84446,0x102a08084b245,0x4820260d0d8b84447,0x985c360d040b84447,0x2c26091c8b84446,0x2c103b0a8b84446,0x20720b098b84446,0x140817888aa45,0x18091d0849c45,0x30301a048849c46,0x18091c0849c45,0x30281a048849c46,0x303015040849c46,0x18091a0849c45,0x181d040849c65,0x300c048849c65,0x1814048849c65,0x161004080a265,0x1a0b04080ba65,0x24720c05800ba46,0x123b1b8a84445,0x20541a06004b246,0x816084b264,0x48202a0c05800ba47,0x246e150d8a84446,0x246a1b0b8a84446,0x20121206084b246,0x12331d8a84445,0x247617090b44446,0x12351b8a84445,0x2c181d04080aa46,0x123706080aa45,0x120806080aa65,0x24620c05800ba46,0x246e110d8a84446,0x2476110b8a84446,0x102e06084b245,0x2462130d8a84446,0x48e43a0f098284447,0x2462150b8a84446,0x24621b098a84446,0x48cc3211098284447,0x122f06080aa45,0x123d178a84445,0x206c1b078b44446,0x1239178a84445,0x4820241b078b44447,0x246c12078b44446,0x1235178a84445,0x30161c04880a246,0x103805880a245,0x20121405880a246,0x815880a264,0x48201a0c05800ba47,0x24720b0d8a84446,0x34123b0b8a84446,0x24100a06084b246,0x246a0b0d8a84446,0x48e43a15058284447,0x342a091b8a84446,0x245a1b098a84446,0x24720b098a84446,0x24100b06080aa46,0x24620b0d8a84446,0x48e43a11058284447,0x3422091b8a84446,0x48c43615058284447,0x48e42213058284447,0x24620b098a84446,0x34123d078a84446,0x343209178a84446,0x342a09178a84446,0x24100c05880a246,0x122b1d8a84445,0x24721a058a84446,0x1239158a84445,0x246a1a058a84446,0x247215058a84446,0x241015158a84446,0x24621a058a84446,0x247211058a84446,0x246a11058a84446,0x1231158a84445,0x34123a060ac4046,0x343209160ac4046,0x342a09160ac4046,0x342209160ac4046,0x24100d160ac4046]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,2] tails w3x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x1 : List ℕ := [0x12060000474a5,0x1812010b8007486,0x8080c884ba65,0x120401174ac45,0x12070d080ae65,0x1c121d0c808ac66,0xa080c084b265,0x240c01098007486,0x10101909004ba66,0x240a130c080ba46,0x200c140d084b246,0x1810140e004b266,0x1c12190a808ac66,0x100409084ba65,0x200e1809880ba46,0x481c32180d0c84247,0x4018281a0a004b247,0x10060a084b265,0x80800974a445,0x1c12180d084a446,0x481c321a0c004a447,0x240e00018dca446,0x10070d080a665,0x200c1c0c000aa66,0x10070c080a665,0x240e150e804a466,0x240e180a804a466,0xc080a080aa65,0x181201080007486,0x10101907004ba66,0x1010110b880ba46,0x1810100d084b246,0x1810100e004b266,0x18121908808ac66,0x20081207004ba66,0x3024301507800ba47,0x401c22150e8dc4047,0x4010201a0a004b247,0x1810100a004b266,0x200c100a880ba46,0x401830110e8cc4047,0x3820201a0a8dc4047,0x200e1009084b246,0x14100f0d888aa46,0x28201c1c0b008aa47,0x40102c0f0b008aa47,0x200c100e000aa66,0x18101708000aa66,0x240e1508804a466,0x80807084ba65,0x24081908080ba46,0x6052050d0b84246,0x3820201c07004b247,0x100408084b265,0x24081508080ba46,0x481c30140d0b84247,0x4018281a070e44247,0x10101208084b246,0x1c101d190b84246,0x3820321d0a0b84247,0x401c2011090e44247,0x40141c1b07808aa47,0x20081607888aa46,0x100608080aa65,0x1007009749c45,0x1812180d0849c46,0x3024301a0c0049c47,0x12040115c9c45,0x240e140d0849c46,0x3820281d0c0049c47,0x481c30140c0049c47,0x401c281a0a8049c47,0x240e180a0849c46,0x181200010cc9c46,0x12040d0889e65,0x240c170e000a266,0x8080c8889e65,0x18101c09800a266,0x200c130b800a266,0x10040a8889e65,0x200e100e8049c66,0x1c12100c0049c66,0x240e14080049c66,0xc0807880a265,0x1c1000058047486,0x10101805800ba66,0x200e0d0b880ba46,0x14100c0d084b246,0x18100c0e004b266,0x10121805808ac66,0x24081306000ba66,0x401c301505800ba47,0x48102a0c0e8dc4047,0x4018241a06004b247,0x14101406004b266,0x10100c09880ba46,0x4018300d0e8cc4047,0x481c181a0a8dc4047,0x10120c0a084b246,0x200a0a0d888aa46,0x28202c1b05008aa47,0x240c0a0b088aa46,0x200c0c0e000aa66,0x200c1706000aa66,0x1c121506804a466,0x200e1105800ba66,0x3820321005800ba47,0x4810220c0e8dc4047,0x4018201a05004b247,0x14101006004b266,0x481c221405800ba47,0x4040543010058744048,0x8038403a150685c4048,0x4018280e06004b247,0x401c200b0e8d44047,0x90303c3a18060544048,0x3020200d0b8d44047,0x40141e1b05008aa47,0x28202e0e05008aa47,0x200c1006000aa66,0x240a0d08080ba46,0x481c320b0e8c04047,0x20241a1a080dc4047,0x200e0a08084b246,0x20202a0b0e8c04047,0x90304c3618068404048,0x2820260b088e04047,0x30241a1a080cc4047,0x2020300b080d44047,0x20080a07888aa46,0x14100a0d084a246,0x40102c1a06004a247,0x20080c0b084a246,0x4018241a05004a247,0x401c281605004a247,0x18120a09084a246,0x18100b0e000a266,0x200c1705800a266,0x240a1306000a266,0x181211060049c66,0x24080c05800ba66,0x481c320c05800ba47,0x200e1d1c8a84246,0x4018141a06004b247,0x100506084b265,0x20202a0c05800ba47,0x38242a180d0a84247,0x38202a1a0c0a84247,0x10121206084b246,0x240e1d1a0a84246,0x481c3a190a0a84247,0x1012181a0a84246,0x4818141b05008aa47,0x240a1705088aa46,0xa0806080aa65,0x4810220c05800ba47,0x481c30110d0a84247,0x481c221a0c0a84247,0x200a0e06084b246,0x38202a100d0a84247,0x9038603a14088284248,0x401c22150c0a84247,0x481c221d0a0a84247,0x382430110a0a84247,0x240c0f05088aa46,0x240e1a180a84246,0x3024301a088a84247,0x605205088a84246,0x3820281d088a84247,0x30203014070b44247,0x200e15180a84246,0x4018141a05004a247,0x200c1805084a246,0x18121405084a246,0x100605880a265,0x68240a0c05800ba47,0x3824300c0d0a84247,0x30241a1a0c0a84247,0x28100606084b246,0x481c2a0c0d0a84247,0x9038543418060284248,0x48102a0c0c0a84247,0x481c1a1d0a0a84247,0x481c300d0a0a84247,0x2c120406080aa46,0x481c220c0d0a84247,0x7040643a11060284248,0x4810220c0c0a84247,0x7040543411060284248,0x4040543011060284248,0x481c220d0a0a84247,0x481c181a088a84247,0x4018300d088a84247,0x4018280d088a84247,0x30100405880a246,0x10120c1d0a84246,0x3824321a060a84247,0x240e19160a84246,0x48102a1a060a84247,0x481c3215060ac4047,0x101015160a84246,0x2024221a060a84247,0x20243211060ac4047,0x48102a11060ac4047,0x240811160a84246,0x20241a1a060a84247,0x481c320d060a84247,0x20202a0d060a84247,0x4810220d060a84247,0x68240a0d060ac4047]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x1 : check [3,1,1] tails w3x1=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w3x2 : List ℕ := [0x602004b4a4,0x217030807485,0x41c884ba64,0x710970b244,0x41e888ac64,0xe3d0c808ac65,0x61c888ac64,0x213030807485,0x2c140288cba65,0xc340c884b445,0x24061d08cae45,0x281c03884b265,0x241803084b265,0x419084ba64,0xe3809880ba45,0x106c190d8cc4446,0x283c02084b245,0x61a084b264,0x610170aa44,0x32061d084a445,0x323a03084a445,0xc0401158aa45,0x71e884a464,0x2e1d0288ca465,0x41c084a464,0xe350e804a465,0x2a1803084a465,0x71a884a464,0x20f038807485,0x2c0f0308cba65,0x82e0c084b445,0x1c061d08cae45,0xc300e004b265,0x301002884b265,0x240f0308cba65,0x18701507800ba46,0x185e150e8e04046,0x50201c02084b246,0x241003084b265,0xe3109084b445,0x1870110e8cc4046,0x4434061b8cc4046,0x83109888ac45,0x82e0d088a645,0x581c1b03088aa46,0x303002080a645,0xa3c07008aa65,0x301002880aa65,0x281002880aa65,0x417084ba64,0x18081908080ba46,0x1808191d8bc4446,0x203c02084b245,0xc0408084b265,0x83508080ba45,0x146e150d8b84446,0x18661b070e44446,0x240718084b245,0x83a198bc4445,0x146e1b0a8b84446,0x145c0f098e44446,0x203d02880aa45,0x203802880aa45,0x618080aa64,0x610170a244,0xc380d0849c45,0x303d020849c45,0x710958a244,0xe340d0849c45,0x60281d020849c46,0x602817020849c46,0x1c681a0a8049c46,0xe380a0849c45,0xc0400948a245,0x71e8849c64,0x30061e8049c65,0x61c0849c64,0xe3d0a0049c65,0x3014030849c65,0x71a0849c64,0xe300e8049c65,0x3011030849c65,0x2214030849c65,0x7180849c64,0x40b020847485,0x83805800ba65,0x82a0c084b445,0x1a071d080ae45,0x181c03884b265,0x300a03084b265,0x83306000ba65,0x1c701505800ba46,0x342a061e8dc4046,0x2c261c02088b246,0x280a03084b265,0x1a0619084b445,0x3030041e8cc4046,0x3434061b8cc4046,0x1a051a888ac45,0x18071d080a645,0x282c1b03088aa46,0x18041c080a645,0x141c02088aa65,0x181803080aa65,0x181403080aa65,0xe3105800ba65,0x1c721005800ba46,0x3422061e8dc4046,0x2c1e1c02088b246,0x200a03084b265,0x1c621405800ba46,0x8860280a028e84247,0x60503811020e44247,0x281e1303088b246,0x3020051e8d44046,0x8860340a030c84247,0x1c620b098e04046,0x281e1c02088aa46,0x281e1702088aa46,0x181003080aa65,0xe2c07084b445,0x3432051e8c04046,0x2c0c3b088e04046,0x1a0518888ac45,0x342a051e8c04046,0x50483819038c44247,0x2c2605188e04046,0x2c3807188d44046,0x10700b080d44046,0x1a0618884a445,0x1a041d0889e45,0x2c2e1c03880a246,0x1a051c8889e45,0x2c261c03880a246,0x302e1302880a246,0x14071a8889e45,0x16061e000a265,0x161703080a265,0x161303080a265,0x160f03080a265,0x180b02080ba65,0x1c720c05800ba46,0x83a1b0ac4445,0x28181a03084b246,0x516084b264,0x106a0c05800ba46,0x4c32061d8a84446,0x5436071b8a84446,0x83206084b245,0x83b190ac4445,0x3010321d098a84447,0x839190ac4445,0x2c141c02088aa46,0xa3705088aa45,0x516080aa64,0x10620c05800ba46,0x30102e110d8a84447,0x1076110b8a84446,0xa2e06084b245,0x4c22061d8a84446,0xc8383412028ac4447,0x4c22041b8a84446,0x3010221b098a84447,0x4c6217020a84446,0xc2f05088aa45,0x83b188ac4445,0x1c7a19078a84446,0x180819170ac4446,0x543a04178a84446,0x4c3207178a84446,0x832188ac4445,0x30141c02084a246,0xc3805084a245,0xc3405084a245,0x615880a264,0x30101a0c05800ba47,0x5816061d8b44446,0x3436071b8a84446,0x18080a06084b246,0x4816061d8b44446,0x985c3a0d020a84447,0x5416041b8a84446,0x340c3b098a84446,0x343205198a84446,0x18080b06080aa46,0x3816061d8b44446,0x585c3a11020a84447,0x4416041b8a84446,0x983c3a0d020a84447,0xb83c2a0d020a84447,0x342205198a84446,0x343a04178a84446,0x641607178a84446,0x541607178a84446,0x18080c05880a246,0x82c1d0ac4045,0x1c721a060ac4046,0xe39160ac4045,0x54083a060ac4046,0x1c7215060ac4046,0x835160ac4045,0x10621a060ac4046,0x107211060ac4046,0x106a11060ac4046,0x831160ac4045,0x34083a060ac4046,0x343204160ac4046,0x342a04160ac4046,0x342204160ac4046,0x18080d160ac4046]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x2 : check [3,2,0] tails w3x2=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([3,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k3x0
  · exact check_sound _ _ _ k3x1
  · exact check_sound _ _ _ k3x2
private def w4x0 : List ℕ := [0x4004f4a3,0x1018008807685,0x12010b880b465,0x80c16c8264,0x12010d880b065,0x10180d004f265,0x90c080ee64,0x1014008807685,0x20001909004ba66,0x10120b8f08665,0x20241a0d8608266,0x12150d808ec65,0x12190a808ec65,0x120109880b465,0x32080a0e88265,0x12161d0cc4465,0x12121d0608265,0x90a888ec64,0x80a16c8264,0x12180d0c88265,0x24321a0c0488266,0x90c1488264,0x12030d884a865,0x10180d000e665,0x90c884e864,0x10140e800ea65,0x10140b800ea65,0x90a080e664,0x1011008807685,0x20001907004ba66,0x10100b0f08665,0x100e0d0e08265,0x12110d808ec65,0x121908808ec65,0x20001207004ba66,0x242017098688066,0x2426110d0dc4066,0x44121d0a85c8066,0x10100a004f265,0x1e080a0f08665,0x2430100e8cc4066,0x44121a0b8cc4066,0x12100a0d88665,0x12110d0c88265,0x60101d0804c8066,0x12110c0c88265,0x12110d004e465,0x121808804e465,0x22080a804e465,0x120108080b465,0x1018070e88265,0x121b1b8b84465,0x201c1a070608266,0x908888ec64,0x1012088e88265,0x2030140e8b84266,0x20281a0c8b84266,0x1c28090608265,0x12131d8b84465,0x24301a090b84266,0x242c170a8b84466,0x44101a088488266,0x202219088488266,0x908884e464,0x80896c8264,0x10180d0b88265,0x20301a0c0388266,0x80c1388264,0x20281a0e8388266,0x60101a0a0388266,0x30280a0388265,0x12141d0388265,0x12180a0b88265,0x90a1388264,0x12030d880a065,0x12190d008de65,0x90c880e064,0x12150d008de65,0x32080a808de65,0x90a880e064,0x12100e000e265,0x12100b800e265,0x121308000e265,0x907088de64,0x120c000887685,0x121805800fa65,0x18080b0f08665,0x14080d0e08265,0x120d0d808ec65,0x121905808ec65,0x121306000fa65,0x601215058748066,0x242a0c0e8dc4066,0x242a1d0605c8066,0x101406004f265,0x100b090f08665,0x20300d0e8cc4066,0x24181a0b8cc4066,0x100b0a0d88665,0x1a090d0c88265,0x24301d0604c8066,0x1a090c0c88265,0x120d0d004e465,0x121806804e465,0x121506004e465,0x121006800fa65,0x242e11058688066,0x24220c0e8dc4066,0x24221d0605c8066,0x101005004f265,0x242611060748066,0x48602a10058744067,0x48443a150605c4067,0x242a110605c8066,0x20200d0e8cc4066,0x48443a170604c4067,0x24200d0c0cc4066,0x20201d0684c8066,0x2030100684c8066,0x200806000ea65,0x100c078f08665,0x24320b0e8c04066,0x241a1d0b8c04066,0x20200f060588666,0x242a0b0e8c04066,0x484c3a18068404067,0x242a0d0b8c04066,0x34121d098c04066,0x24300b0a8c04066,0x120c078c88665,0x18080d0b88265,0x24321d058408066,0x203019060388266,0x24261d068408066,0x242a17068408066,0x100d0a0b88265,0x18080d004dc65,0x300806004dc65,0x101406804dc65,0x101106004dc65,0x120c05004f465,0x20300d050688266,0x121b1b8a84465,0x24141a050608266,0x906888ec64,0x20280d050688266,0x2430140d0a84266,0x20281d0c8a84266,0x20240d050608266,0x12131d8a84465,0x24301a0a0a84266,0x12131c8a84465,0x24181a068488266,0x1018068c88265,0x806884e464,0x302209050688266,0x6010110d0a84266,0x44101a0c0a84266,0x201c0d050608266,0x2422140d0a84266,0x48603414088284267,0x2022150c0a84266,0x24221a0a0a84266,0x2430110a0a84266,0x302209068488266,0x121b188a84465,0x20301a088a84266,0x1219178a84465,0x203415080a84266,0x202a18080a84266,0x1215178a84465,0x24181a060388266,0x20300d060388266,0x20280d060388266,0x906084dc64,0x201a0c050688266,0x24300c0d0a84266,0x201a1a0c0a84266,0x100d050e08265,0x2418140d0a84266,0x48643414060284267,0x201a150c0a84266,0x241a1a0a0a84266,0x24300d0a0a84266,0x100c068c88265,0x24220c0d0a84266,0x48443418060284267,0x24220c0c0a84266,0x48443414060284267,0x40602a11060284267,0x44120d0a0a84266,0x30101a088a84266,0x20300d088a84266,0x20280d088a84266,0x100d060b88265,0x120b1d8a84465,0x24321b058a84466,0x1219158a84465,0x242a1b058a84466,0x242a18060a84266,0x1215158a84465,0x24221b058a84466,0x243211060a84266,0x242a0e060a84266,0x1211158a84465,0x241a1a060a84266,0x341219060a84266,0x201a15060a84266,0x341211060a84266,0x100d160a84265]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x0 : check [4,0,1] tails w4x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w4x1 : List ℕ := [0x2004f4a3,0xa17010807485,0x8000c884ba65,0x70c9708264,0x8030e888ac65,0xe190d808ec65,0x50c084f264,0xa13010807485,0x10001909004ba66,0xa120b8f08665,0x8120d0e08265,0xc140d004f265,0xc180a004f265,0x80009084ba65,0xc17090f08665,0x1032160d8cc4466,0x18281d090588666,0x60a084f264,0xe15090f08265,0xe180d0c88265,0x1c321a0c0488266,0x40c1488264,0xe030e884a465,0xe180d004e465,0x40c084e464,0xe150d004e465,0xe150c004e465,0x60a080ea64,0xc0f010807485,0x1c001907004ba66,0xc100b0f08665,0x80e0d0e08265,0xc100d004f265,0x201802004f265,0x1c001207004ba66,0x1c2017098688066,0x1c22150e8dc4066,0x1c221d0a85c8066,0xe100a004f265,0xa0f0a0f08665,0x1c30100e8cc4066,0x1c221a0b8cc4066,0xc100a0d88665,0xe110d0c88265,0x1c301d0804c8066,0x8110c0c88265,0xc100e000ea65,0xc1708000ea65,0xc1408000ea65,0xe0007084ba65,0xa16080f08665,0x81b1b8b84465,0x18201c080588666,0x408084f264,0xc14078f08665,0x1026170d8b84466,0x1c261b0b0b84466,0x182014080588666,0x8131d8b84465,0x204c3616098384467,0x142c170a8b84466,0x18201c078488666,0xc17078c88665,0x608080ea64,0x4089708264,0xe180d0b88265,0x1c301a0c0388266,0x40c1388264,0xe140d0b88265,0x1c301a0a0388266,0x1c30140c0388266,0x1c281d090388266,0xe180a0b88265,0x70a1388264,0xe020e8849c65,0xe180d004dc65,0x70c084dc64,0xe140d004dc65,0xe140c004dc65,0x70a084dc64,0xe100d004dc65,0xe110c004dc65,0xe1408804dc65,0x508080e264,0xe0b000847485,0xe1805800fa65,0xc0c0b0f08665,0x80a0d0e08265,0xc0c0d004f265,0xc1805004f265,0xe1306000fa65,0x1c3015058748066,0x1c2a0c0e8dc4066,0x1c2a1d0605c8066,0xc1206004f265,0xc0b090f08665,0x18300d0e8cc4066,0x1c181a0b8cc4066,0xc0b0a0d88665,0xe0d0d0c88265,0x1c301d0604c8066,0x80d0c0c88265,0xc0c0e000ea65,0xc1706000ea65,0xc1405800ea65,0xe1105800fa65,0x182e11058688066,0x10220c0e8dc4066,0x1c221d0685c8066,0xe1005004f265,0x182611060748066,0x38602a10058744067,0x38403a150685c4067,0x1c2a110605c8066,0x18200d0e8cc4066,0x38443a170604c4067,0x1c220b0c0cc4066,0x1c221d0604c8066,0x1830100684c8066,0xc1006000ea65,0xa0c078f08665,0x1c320b0e8c04066,0x1c1a1d0b8c04066,0xa0c080d88665,0x1c2a0b0e8c04066,0x304c3a18068404067,0x1c2a0d0b8c04066,0x1c1a1d098c04066,0x1c300b0a8c04066,0xc0c078c88665,0xe0c0d0b88265,0x1c321d058408066,0x80c0c0b88265,0x1c261d068408066,0x1c2a17068408066,0xe0d0a0b88265,0xc0b0e000e265,0xc1705800e265,0xc1306000e265,0xc1005800e265,0xe0c05800fa65,0x142e0c050708666,0x81b1b8a84465,0x18161c060588666,0x406084f264,0x18280b050708666,0x102a170d8a84466,0x18261b0c8a84466,0x18280b060588666,0x8131d8a84465,0x28543619098284467,0xa131c8a84465,0x18161c058488666,0x142e0c058488666,0x606080ea64,0x18200b050708666,0x10320f0e8a84466,0x181e1b0c8a84466,0xc0f060d88665,0x1c2a0f0d8a84466,0x3864360f098284467,0x181e130c8a84466,0x2054360f098284467,0x204c1e19098284467,0xc10058c88665,0xa1b188a84465,0x1c321b078a84466,0xc19178a84465,0x1c2a1b078a84466,0x1c3215078a84466,0x815178a84465,0x18141c0603c8666,0xa16060bc8665,0xa12060bc8665,0x605880e264,0x14180b050708666,0x1c320b0d8a84466,0x18161b0c8a84466,0xa0b060d88665,0x102a0b0d8a84466,0x20643613058284467,0x142a0b0c8a84466,0x141a1b098a84466,0x10320b098a84466,0xa0c058c88665,0x10220b0d8a84466,0x3864360f058284467,0x181e0d0c8a84466,0x20443613058284467,0x20642213058284467,0x10220b098a84466,0x1c1a1b078a84466,0x1c320b078a84466,0x10260d078a84466,0xa0a060bc8665,0x80b1d8a84465,0x10321b058a84466,0x819158a84465,0x102a1b058a84466,0x1c2a19060a84266,0x815158a84465,0x10221b058a84466,0x103211060a84266,0x102a11060a84266,0x811158a84465,0x101a1a060a84266,0x1c320d060a84266,0x101a15060a84266,0x10220d060a84266,0xa0c158a84665]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k4x1 : check [4,1,0] tails w4x1=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row4 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([4,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k4x0
  · exact check_sound _ _ _ k4x1
private def w5x0 : List ℕ := [0x13aa2,0x418008807685,0xe9dc4083,0x1c2c0584684,0x190d0e08284,0x190d060c284,0xc0dcc083,0x414008807685,0x30140d0ec4285,0x130c0f48084,0x120d0e08284,0x120d060c284,0x1909060c284,0xe9cc4083,0x190a0e88284,0x181e8cc4084,0x121d0608284,0xa8dcc083,0x1c298484684,0x180d0c88284,0x321a0c0488285,0xb14c8483,0xa1ec4283,0x180d048c284,0xc0c8c283,0x150d048c284,0x150c048c284,0x20a080e664,0x411008807685,0x30110d0ec4285,0x110b8f48084,0xe0d0e08284,0xe0d060c284,0x1907060c284,0x22140d0ec4285,0x543a17080744086,0x22150e8dc4085,0x221d0a85c8085,0x1207060c284,0x100a8f48084,0x30100e8cc4085,0x221d0b8cc4085,0x110a8dc8084,0x110d0c88284,0x301d0804c8085,0x110c0c88284,0x110d048c284,0x1808848c284,0x110a848c284,0xe9c04083,0x18070e88284,0x171e8c44084,0x1c1a070608285,0x88dcc083,0x12088e88284,0x2a1d1b8404085,0x2a1d0b8c04085,0x1c12070608285,0x151e8c04084,0x543a170a8404086,0x151b8c04084,0x221a088488285,0x2218088488285,0x80ccc083,0x201c1d03c4685,0x180d0b88284,0x301a0c0388285,0xc93c8483,0x140d0b88284,0x2a1d0b8408085,0x30140c0388285,0x141d0388284,0x180a0b88284,0x99388483,0x110d0b88284,0x180d038c284,0xc0b8c283,0x140d038c284,0x140c038c284,0xa0b8c283,0x110d038c284,0x110c038c284,0x1408838c284,0x88c0c083,0x20c000887685,0x1805068c284,0xd0b8f48084,0xa0d0e08284,0xa0d060c284,0x1905060c284,0x1206868c284,0x3015058748085,0x2a0c0e8dc4085,0x2a1d0605c8085,0x1206860c284,0xc098f48084,0x300d0e8cc4085,0x181d0b8cc4085,0xc0a8dc8084,0xd0d0c88284,0x301d0604c8085,0xd0c0c88284,0xd0d048c284,0x1806848c284,0x1506048c284,0x1105068c284,0x443a17058744086,0x220c0e8dc4085,0x221d0685c8085,0xe05060c284,0x2611060748085,0x602a10058744086,0x403a150685c4086,0x2a110605c8085,0x200d0e8cc4085,0x443a170604c4086,0x220b0c0cc4085,0x221d0604c8085,0x30100684c8085,0x1106848c284,0xd080f48084,0x1a1d1b8404085,0x1a1d0b8c04085,0xd088dc8084,0x2a0b0e8c04085,0x4c3a18068404086,0x2a0d0b8c04085,0x1a1d098c04085,0x300b0a8c04085,0xd080cc8084,0xc0d0b88284,0x321d058408085,0xc0c0b88284,0x261d068408085,0x2a17068408085,0xd0a0b88284,0xc0d038c284,0x1806038c284,0x1406838c284,0x1106038c284,0xc05874c084,0x320c050688285,0x181e8ac4084,0x141a050608285,0x68dcc083,0x280d050688285,0x30150e8ac4085,0x603a150c02c4086,0x240d050608285,0x2a1d1a02c4085,0x301d0a8ac4085,0x181a8ac4084,0x181a068488285,0x18068c88284,0x60ccc083,0x220c050688285,0x30110e8ac4085,0x221d0c0ac4085,0x11050e08284,0x22150e8ac4085,0x603a150882c4086,0x22150c0ac4085,0x201d0a8ac4085,0x20180a8ac4085,0x220c068488285,0x111e8ac4084,0x301d088ac4085,0x18188ac4084,0x2a1d080ac4085,0x3015080ac4085,0x15180ac4084,0x181a060388285,0x19060b88284,0x280d060388285,0x68c0c083,0x1a0c050688285,0x300c0e8ac4085,0x1a1d0c0ac4085,0xd050e08284,0x2a0c0e8ac4085,0x603a150602c4086,0x2a0c0c0ac4085,0x181d0a8ac4085,0x300c0a8ac4085,0xc068c88284,0x220c0e8ac4085,0x443a180602c4086,0x220c0c0ac4085,0x443a150602c4086,0x602a110602c4086,0x220c0a8ac4085,0x181d088ac4085,0x300d088ac4085,0x2a0c080ac4085,0xd060b88284,0xc1d0a84284,0x321a060a84285,0x19160a84284,0x2a1a060a84285,0x2a18060a84285,0x14168a84284,0x221a060a84285,0x3211060a84285,0x2a0e060a84285,0x11160a84284,0x1a1a060a84285,0x320d060a84285,0x1a15060a84285,0x220d060a84285,0xd160a84284]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k5x0 : check [5,0,0] tails w5x0=true := by
  apply assemble _ _ _ 24 9 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row5 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([5,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k5x0
theorem coverage : Coverage 5 6 := by
  intro a ha
  interval_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
end ToroidalSide52Packing.Fast.P5T6

namespace ToroidalSide52Packing.Fast.P3T7
private def tails := parts 5 7
private def w0x0 : List ℕ := [0x496838a3,0xc020b6a3,0xc0a4b683,0x4158ba63,0x496cb063,0x190d0a0ae64,0x181e824ac64,0x4960ac63,0x90a02076a4,0x1709820b484,0x120b0a4ba64,0x1504174ac44,0x140e8a4ac64,0x301d0a024ac65,0x2e130b820b265,0xa0a4b683,0x160a0a4ba64,0x24380b024ba45,0x151e8a0ac44,0x281c0a024b265,0x180a0a4ac64,0x4948ba63,0x92b874a444,0x1d1c8a0a444,0x92d048ae44,0x4950b263,0x496ca863,0x92b8746464,0x92e85c6464,0x4964a863,0x1012040e86665,0x20241a0c0206666,0x1012040e06665,0x92e84c6464,0x1218048cc6465,0x494ca463,0x8020b6a3,0x1707820b484,0x8270587a64,0x1104174ac44,0x110e8a4ac64,0x30110e824ac65,0x2e100b820b265,0xf09820b484,0x241607024ba65,0x2c3408024ba45,0x28110e8a4ac45,0x201c09820b265,0x22140c024ac65,0xe0a0a4ba64,0x243608024ba45,0x50221c1a8585246,0x4c1e1c0a020b246,0x10098a0b264,0x927874a444,0x2e110d8a0a445,0x221d0b8a0a445,0x110495ca444,0x9288746464,0x202c1c080206a66,0x110495c6464,0x24261d088246466,0x242217098246466,0x1010040c86a65,0x80a4b683,0x82b0387a64,0x82b8b87a44,0x20110d0a4ac45,0x101e020b264,0x18088a4ac64,0x12070a4ba64,0x382c1408024ba46,0xb85836150d0445047,0x1e3d0a020b245,0x13080a0b264,0x243007024ba45,0x502e1a198385246,0x7050380f098605247,0x4c1e100a020b246,0x1d178a0a444,0x2e1d088a0a445,0x17188a0a444,0x82e0406a64,0x16041406a64,0x1213048c46465,0x4138ba63,0x17041749c44,0x30170e0a49c45,0x92d038ae44,0x4140b263,0x13041749c44,0x28170e8a49c45,0x303c098249c45,0x1304144ac44,0x131e8a09c44,0x50301d098249c46,0x503017098249c46,0x82d038a644,0x1804138a644,0x4140aa63,0x496ca063,0x170e8a49c64,0x171e8249c64,0x4964a063,0x140e8a49c64,0x2e1d0a0249c65,0x140b8a49c64,0x261d098209c65,0x170a0a49c64,0x4154a063,0x110d0a09e64,0x22180d0209e65,0x110c0a09e64,0x221a0a8209e65,0x3015088209e65,0x110a8a09e64,0x101e8249c64,0x2017080249c65,0x2014080249c65,0x49409c63,0x6020b6a3,0xb0b820b484,0xa0b0a4ba64,0xd04174ac44,0xc0e8a4ac64,0x300c0e824ac65,0xc0c0a4ac64,0x1305820b484,0x2c1206024ba65,0x18120b0a4ba45,0x18140d0a4ac45,0x161c09820b265,0x281806824ac65,0xa090a4ba64,0x16170a8a0b445,0x181d190d85245,0x2a3a05020ae45,0xc098a0b264,0x925874a444,0x2e0d0e8a0a445,0x1a1d0b8a0a445,0xd0495ca444,0x120b048f46465,0x242e1d068246466,0x2e0d0c024a465,0x242a1d058246466,0x16150c024a465,0xc098a4a464,0xb07820b484,0x2c0e06024ba65,0x581c1906024ba46,0x18100d0a4ac45,0x200b0e020b265,0x201806824ac65,0x240e06024ba65,0x482c0f06024ba46,0x2c2a100e0e45046,0x4c1e1c06020b246,0x260f06020b265,0x140e0a0a4ba45,0x60140e0e0d45246,0x38161b0a0e05246,0x263006020b245,0x220b0e8a0a445,0x443a1705820a446,0x220b0b8a0a445,0x20201c050206a66,0x202017050206a66,0x1a1308024a465,0xa070a4ba64,0x3c2e1006820b446,0x18111e0d85245,0x223a05020ae45,0xb080a0b264,0x1a13078a0b445,0x3024170e8b85246,0xc0483417058385247,0x1814088a4ac45,0x181d190b85245,0x581a1b0a0c05246,0x140f1a0e05245,0x181a070a4a645,0x300a070a4a645,0x200a07820aa65,0xb041749c44,0x18180e0a49c45,0x303a058249c45,0xd0415c9c44,0x18140e0a49c45,0x60281c058249c46,0x18140b8a49c45,0x283a058249c45,0x602812058249c46,0xc0414c9c44,0xc0e8a49c64,0x2e0c0e8249c65,0xc0b8a49c64,0x181d0a0249c65,0x2818058249c65,0xb0a0a49c64,0x200c0e8249c65,0x3010058249c65,0x2810058249c65,0xc080a49c64,0x60a4b683,0x181706820b665,0x180a0c0a4b645,0xc1d0a4ac44,0xa1d824b064,0x300d06024ac65,0x181206024b665,0x2c2e1306820b446,0x2c330d0b05245,0x342a1a05020ae46,0x1a1505020ae65,0xc190a4b644,0x5836340a8305246,0x2c3a098b05245,0x1a0a0a8a0ae45,0xb1e8a0a444,0x30161d0c824a446,0x19158a0a444,0x1a0b0d824a865,0x161606824a865,0x2a0c05824a465,0x181105820b665,0x2c2e0f06820b446,0x322f0e0b05245,0x34221a05020ae46,0xe068a0ae64,0x2c260f06820b446,0xc8682a1d0802c5047,0xc85434180802c5047,0x30281006824ac46,0x383634098305246,0x44321d090ac5046,0x2c2f0a8b05245,0x34141a08020a646,0x3011050a4a645,0x181105020a665,0x180a080a4b645,0x1e390d0b05245,0xb03c3619088305247,0xd170a0ae44,0x381e130d0b05246,0x78483619088305247,0x58660e088305246,0x1c3a098b05245,0x1c39098b05245,0x10150a4a644,0xc1e0a49c44,0x30301a058249c46,0xc1b8a49c44,0x30281a058249c46,0x303014058249c46,0x180b0a0a49c45,0xa1d824a064,0x19050a4a064,0x141206824a065,0x200b060249c65,0x180a05824b465,0x183805024b645,0x18171d0a85245,0x30161c05820b246,0xd060a4ac64,0x183405024b645,0x4c18180d0a85246,0x501a1d0b8a85246,0x1a3505020ae45,0x3028130d0a85246,0x30301a098a85246,0x1818198a85245,0x30161c05020aa46,0x1817050a4aa45,0x180d05824a465,0x183005024b645,0x2c20180d0a85246,0x30221a0b8a85246,0x1a3105020ae45,0x3020130d0a85246,0xc8543a100502c5047,0x606215058285246,0x30201a098a85246,0x302018098a85246,0x1811050a4a645,0x40220b0d0a85246,0x302e1c088a85246,0x1817188a85245,0x50161d088a85246,0x80502219058285247,0x1810198a85245,0x2c141b05820a246,0x163705020a245,0x163305020a245,0xb060a49c64,0x1a0b041307645,0x30300b0d0a85246,0x34181a0b8a85246,0x1a0c050a4ae45,0x260c1d0a85245,0xa864340c0502c5047,0x30280d0b8a85246,0x183a098a85245,0x1838098a85245,0xc150a4a644,0x30200b0d0a85246,0x8864360c0502c5047,0x30200d0b8a85246,0xa844340c0502c5047,0xa8641c0c0502c5047,0x1831098a85245,0x2c181c088a85246,0x30300b088a85246,0x30280b088a85246,0x1a0a060a49e45,0x180d1d8ac5045,0x683034160682c5047,0x140d1c0ac5045,0x602834150682c5047,0x68642a0c0502c5047,0x34180a0a8ac5046,0x682834100682c5047,0x6864220c0502c5047,0x6854220c0502c5047,0x180d170ac5045,0x30141a068ac5046,0x34720c0502c5046,0x346a0c0502c5046,0x34620c0502c5046,0x180d158a09425]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,3] tails w0x0=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x1 : List ℕ := [0x5040e83aa4,0x40b0207aa4,0x4040d87a84,0x5040e0b664,0x7048f4ac64,0xe18048f46c65,0xc081e05c7265,0x6040dcb264,0x4090207aa4,0x816090247a85,0xc12048e07665,0xe15040f4ac45,0xe14048f46c65,0x182e1c0a0207266,0xc081a05c7265,0x4048c87a84,0xe091b8507665,0x1024091a85c7446,0xc091e0d07245,0xa1b040cc7065,0xc17040d07265,0x6048d0b664,0xe081b070aa45,0x8091e8dc6445,0xc091d850b245,0x6048d0b264,0x6048f4a464,0xe091b8746465,0xe091e85c6465,0x7048dca464,0xe13048f46465,0x1c2a1d0b8246466,0xe15048dc6465,0xc081e0486a65,0xc17040c86a65,0x6040c8aa64,0x5070207aa4,0x816070247a85,0xc08178607665,0xe11040f4ac45,0xe11048f46c65,0x18201c0b8207266,0xa10040dc7265,0xa0e090247a85,0x183010090247666,0x182409178607646,0x182610040f07246,0x14241b078247066,0x1c20150c0246c66,0x809180507665,0x1010360804c7446,0x101e081d0e06626,0x181e1d040d07246,0xa10040d07265,0xe0917874a445,0x14300e048e86646,0x10221d040dc6446,0xc0f048e4a845,0xc09188746465,0x182e1d088246466,0xc10040d86a65,0x14241c080206a66,0x182016090206a66,0xa10040c86a65,0x5040b87a84,0x8081c0407665,0xc09170dc7445,0xa091e0c07245,0x81b040bc7065,0xa17040c07265,0xe12048c07665,0x1026081c03c7446,0x1c26081e0d86226,0x14123c090407246,0xc14048c46c65,0x14102e0804c7446,0x182e091d8c86226,0x18103a098d86226,0x142608190407246,0x8081e0c06a45,0x102c1c048c06a46,0xa081c0b86645,0x8091d83c6865,0xa16040c06a65,0xa12040c06a65,0x4040c0b664,0xa16048f0a245,0xe081e8dc5c45,0xa081d840b245,0x5040c0b264,0xa13040f0a245,0x103212048ec6046,0x10103b098646046,0xa13040c0b245,0xc081e8cc5c45,0x102c1a048d46046,0x1828091a85c5c46,0xa081d040aa45,0x816040c0aa45,0x5040c0aa64,0x6048f49c64,0xc17048f45c65,0xc1d040dc5c65,0x7048dc9c64,0xc14048f45c65,0x14261c0b0206266,0xc14048dc5c65,0xc1d040cc5c65,0xc17048cc5c65,0x6040cc9c64,0xc10048f45c65,0x182e1d080245c66,0xe10048dc5c65,0x18201d098245c66,0x142e12078206266,0xc10048cc5c65,0xa081e03c6265,0xa16040bc6265,0xa081903c6265,0x5040bca264,0x4050207aa4,0x80a0b0207a85,0x80b040e07665,0xc0d040f4ac45,0xe0c048f46c65,0x182e1c058207266,0xc0b040dc7265,0x80a090207a85,0x1c3014058207666,0x181414048e07646,0x14260c040f07246,0x14241b058247066,0x182817058207266,0x80c048d07665,0x102c0c048cc7446,0x1c16081d0d86a26,0x14161d040d07246,0xc0b040d07265,0x80915874a445,0x10320b040ec6846,0x101a1d040dc6446,0xa0b048d0b245,0xe0b048f46465,0x182e1d068246466,0xe0d048dc6465,0x18281c050206a66,0x182e14050206a66,0xc0b040c86a65,0xa0a070207a85,0x183011058207666,0x141230050607646,0x181e0c040f07246,0x141e1b050247066,0x182e10058207266,0x1c2811058207666,0x20543010050247847,0x38442a0b040f46c27,0x38443413060246c47,0x1c2215060246c66,0x10220b040d07646,0x3864160f040f46427,0x38443a0a048dc6427,0x18160f040d07246,0x18200a048f06a46,0x2858360c080206a47,0x18140e040e06646,0x141e1b068246866,0x142017050206a66,0x142014050206a66,0xa0d040c07665,0x1412390603c7446,0x1018091e0d86226,0x18141c048c07246,0xa0b040c07265,0x181a13040bc7446,0x20602a0b040e85e27,0x20543a0a040e05e27,0x101613040c07246,0x1816091d8c86226,0x2064360c048d05e27,0x101808198d86226,0x10141c048c06a46,0x181416040c06a46,0xa0a040c06a65,0xc0b040f49c45,0x102c0d048ec6046,0x181a1d040dc5c46,0x80b040c0b245,0x10240d048ec6046,0x38603a12068205e47,0x141412048e46046,0x18181c048cc5c46,0x101416048d46046,0x80a040c0aa45,0xc0c048f45c65,0x182e1d060245c66,0xc0c048dc5c65,0x18281d058245c66,0x142c12058206266,0xc0c048cc5c65,0x141e1c058206266,0x141e16058206266,0x14240f058206266,0xc0a040bc6265,0x6048a87a84,0x8091b0307665,0x8091c0ac7445,0xc091d8a87045,0xa091d8287065,0xc18040ac7265,0x813040b07665,0x102418048ac7446,0x1828091e0d85a26,0x18103a0a02c7246,0xc14040ac7265,0xe09190ac7445,0x1c30081e8cc5426,0x14103c090dc5a26,0xc081a0ac7245,0x8091d0ac6845,0x10321a048ac6846,0x8091c8ac6845,0x8091d82c6865,0xc17040a86a65,0xc14040a86a65,0xa09170307665,0x10300e048ac7446,0x1820081e0d85a26,0x18103a0802c7246,0xc10040ac7265,0x1c280e048ac7446,0x30402c12048f05a27,0x38403412048e45627,0x102213048b06c46,0x1420091e0c85a26,0x38443a19040c85627,0x101230098e05426,0x18201d040a86a46,0x103011048ac6446,0xc10040a86a65,0xe09170ac7445,0x1812390e8c05426,0x14103a080dc5a26,0x808180ac7245,0x1012350e8c05426,0x30603812048bc5a27,0x142609188e05426,0x14103c078d05a26,0x1c1237080d45426,0xc08180a86a45,0xe091d8a86045,0x10123d0c8286046,0xc091c8a86045,0x1c123b0a8286046,0x103212048b05e46,0x8091a8a86045,0x8091d8286065,0xc17040a86265,0xc13040a86265,0xa10040a86265,0x80c048a87a65,0x10320b040b07646,0x1018091e8dc5426,0x18123b058287046,0xc0c040ac7265,0x102a0b040b07646,0x3860280b048f45427,0x38343a14048dc5427,0x141a15048b06c46,0x1c16081e8d45426,0x3060340b048d45427,0x1c18081b8d45426,0x101a1a048ac6846,0x18300d040a86646,0xc0c040a86a65,0x141e0d040b07646,0x3060220b048f45427,0x38343410048dc5427,0x141a11048b06c46,0x3850220b048f45427,0x40986c3010060245428,0x30481c0b040dc5a27,0x3840380d048cc5427,0x303c2e0a040d05a27,0x10220c048ac6446,0x1816091e8c45426,0x302c3818048c45427,0x141609188e05426,0x30303813048c45427,0x305c280a040bc5a27,0x101809180d45426,0x18123b068286046,0x1c320a048b05e46,0x10240d048b05e46,0xc0b040a86265,0x101a0b040b07646,0x1c30091d0ac5426,0x1c123a0c0ac5426,0xc08168a86e45,0x1c28091d0ac5426,0x38543a18040ac5427,0x1828091b8a85a26,0x1c123d0a0ac5426,0x182e08198a85a26,0x809160a86645,0x1c22091d0ac5426,0x38603a11040ac5427,0x1820081b8a85a26,0x38443a15040ac5427,0x38543011040a85627,0x182008198a85a26,0x1c123a088ac5426,0x182e09180a85a26,0x182608180a85a26,0x808168b05e45,0x1818091e0a85a26,0x305c3a0b040a85a27,0x1c16081b8a85a26,0x304c3a0c040a85a27,0x38602a0d040a85627,0x181808198a85a26,0x30403a0b040a85a27,0x3044300d040a85627,0x38402a0d040a85627,0x181609180a85a26,0x10123a060ac5426,0x1c3209160ac5426,0x102a09160ac5426,0x102209160ac5426,0x101a09160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x1 : check [0,1,2] tails w0x1=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x2 : List ℕ := [0x8028e83aa4,0x80b0107aa4,0x8020d87a84,0x8038d8ba64,0x9038f4ac64,0x1218038f46c65,0x101c038dc7265,0x8030dcb264,0x8090107aa4,0x12170a8147485,0x1207190587a65,0x12051906cb045,0x1214028f07265,0x202e1c0a0187266,0x1213038e06c65,0x9020c87a84,0x1017020cc7465,0x2008350a0587a46,0x12061e0d07245,0x12061e0507265,0x1217030d07265,0x9020c8ba64,0x1217020eca845,0x12061d8e46845,0x12061d864a845,0x9030d0b264,0x9030f4a464,0x1018028f06a65,0x101c038d86a65,0x9038dca464,0x1215030f46465,0x20301c090146a66,0x1215038dc6465,0x101c038c86a65,0x1018028c86a65,0x8030c8aa64,0x8070107aa4,0x120f0b8107485,0x1011028d87a65,0x100f020ecb045,0x1010030f07265,0x20201c0b0187266,0x1211030e06c65,0x1213080147485,0x201c140b8107a66,0x242214028d87a46,0x202215030f46c46,0x242a1d0801c6c66,0x202e12080187266,0x120e030c87a65,0x243206178487a46,0x201e041d0e06626,0x241e1c038d07246,0x120f030d07265,0x1211028eca845,0x203004170686646,0x201c1c038e06646,0x120f028e4a845,0x1010028f06a65,0x24221d0b8186466,0x1010030d86a65,0x20201c090146a66,0x2020160a0146a66,0x1211030cc6465,0x8028b87a84,0x1217020bc7465,0x1005188d87a45,0x12051e0c07245,0x10051e0407265,0x1017028c07265,0x10071983c7465,0x242e14020b87a46,0x200e330e0d86226,0x240a3c090407246,0x1007198446c65,0x242205178487a46,0x242e051d8c86226,0x200c3a098d86226,0x202612038c07246,0x10041e0c06a45,0x202c1a030c06a46,0x1004180d86a45,0x101c020c06a65,0x1016028c06a65,0x1012028c06a65,0x8030b8ba64,0x1019028eca045,0x10051d8e46045,0x10051d864a045,0x8028c0b264,0x12041906ca045,0x243014020e85e46,0x24083a090605e46,0x120519064a045,0x10041d8d46045,0x24321a030d05e46,0x242413038e46046,0x10051d054a045,0x1016020d4a045,0x8028c0aa64,0x9030f49c64,0x1016028f06265,0x10051e0586265,0x9038dc9c64,0x1212030f06265,0x202e1c090146266,0x1206190586265,0x12051e0486265,0x1217028c86265,0x8030cc9c64,0x1210030f45c65,0x202c1c080146266,0x1211030dc5c65,0x201e1c090146266,0x202c14078146266,0x1010030cc5c65,0x101c020bc6265,0x1016030bc6265,0x1012028bc6265,0x8028bca264,0x8050107aa4,0x120b0b8147485,0x100b020dc7465,0x100b020ecb045,0x100b030f07265,0x202e1c060187266,0x120b038e06c65,0x100b098147485,0x242617060147466,0x20280d028d87a46,0x242a0c030f46c46,0x242a1d0601c6c66,0x202817058187266,0x120c028cc7465,0x241616038c87a46,0x2418061d0d86a26,0x20161d028d07246,0x120c038d46c65,0x120b020eca845,0x242e0d020ec6846,0x24161d028e46846,0x120d020c8ae45,0x100c028f06a65,0x24321d058186466,0x100c030d86a65,0x20241c060146a66,0x202c14060146a66,0x120b038cc6465,0x120b080147485,0x202e0f068147466,0x24220a030d87a46,0x24220c030f46c46,0x24221d0601c6c66,0x201e17060187266,0x24260f060147466,0x40382818058107a47,0x4050220b028f07227,0x4050380e058187247,0x2426110601c6c66,0x241a0e030c87a46,0x405c1e0d020f46427,0x4844340b020dc6427,0x20160f030d07246,0x24220b030f46446,0x48443a19058186447,0x24220b038dc6446,0x24221d058186466,0x242e11068186466,0x202410060146a66,0x100d030bc7465,0x242e0a038b87a46,0x201a061e0d86226,0x20161c020c07246,0x120c030c46c65,0x20280b020b87a46,0x4860280b020e85e27,0x40343612030e05e27,0x20240b030c07246,0x2016061d8c86226,0x4834301b020d05e27,0x201406198d86226,0x20141a028c06a46,0x202c0c028c06a46,0x120b030c46465,0x100d028eca045,0x24320a028ec6046,0x24141b030e46046,0x120c020b8ae45,0x242a0a028ec6046,0x405034160681c5e47,0x24260a020e46046,0x24141a028d46046,0x241416020d46046,0x100c030b8a645,0x120a028f06265,0x24301d058185c66,0x100b028d86265,0x24261d060185c66,0x243014058185c66,0x100b028c86265,0x201e1c050146266,0x202e0f050146266,0x202013050146266,0x120b030c05c65,0x9030a87a84,0x1018028ac7465,0x10061b0b47845,0x10061d0ac7245,0x101c038ac7265,0x1018030ac7265,0x12071902c7465,0x203214028ac7446,0x2426051e8e05426,0x242a1d020b06c46,0x1215038b06c65,0x1206190b47845,0x202e071e8d45426,0x240c3d098e05426,0x1205198a87045,0x10061e0a86a45,0x202e1c038a86a46,0x10071b8a86a45,0x101c038a86a65,0x1018030a86a65,0x1014030a86a65,0x1011028ac7465,0x2030041702c7446,0x241e041e8e05426,0x24221d028b06c46,0x1211038b06c65,0x202214028ac7446,0x4060240f028f05a27,0x4050380e028dc5a27,0x242213020b06c46,0x2020071e8d45426,0x405c380f038c85a27,0x242004198e05426,0x24221d020ac6446,0x243011020ac6446,0x1211038ac6465,0x1007178b47845,0x242e051e8c45426,0x240c3b088e05426,0x1207178a87045,0x2026071e8c45426,0x40583612030c05a27,0x242605188e05426,0x240c3d080d45426,0x242e04180d45426,0x1207170ac6845,0x12061e0a86245,0x242e1d028a86246,0x12061b8a86245,0x24261c038a86246,0x202e13028a86246,0x1006198a86245,0x12061e0286265,0x1217030a86265,0x1013030a86265,0x120f030a86265,0x100d030a87a65,0x24300b020a87a46,0x2014041e0dc5a26,0x20181a030ac7246,0x100c030ac7265,0x24260c020a87a46,0x4860280a020e85627,0x4050141a038e45627,0x20240c030ac7246,0x2016051e0d05a26,0x4864360c020d05627,0x2418051b8c85a26,0x24181c038a86a46,0x241818030a86a46,0x100c030a86a65,0x24200b020a87a46,0x4860200a020e85627,0x4030380e038e45627,0x201c0c030ac7246,0x4844280a020e85627,0x90b8742811068185428,0x4040240a038e45627,0x48443a0a020d05627,0x4844300a020d05627,0x241810030a86a46,0x2414051e0c05a26,0x40303416020c45627,0x201404180dc5a26,0x4050141a020c45627,0x4060240a020c45627,0x241805178d05a26,0x20161d028a86246,0x201617030a86246,0x201613030a86246,0x100b030a86265,0x24180b020a87a46,0x2430071d0a85626,0x240e3a0c0a85626,0x1004160ac7245,0x202a061d0a85626,0x485c3a14030b45427,0x202a061c0a85626,0x243a041a0a85626,0x2432071a0a85626,0x1205160a86a45,0x2422071d0a85626,0x405c3a10028b45427,0x2422041c0a85626,0x40403813030b45427,0x485c280f030b45427,0x2422071a0a85626,0x200e3a088a85626,0x203006188a85626,0x242804188a85626,0x1006158a86245,0x2418071d0a85626,0x402c3818030b45427,0x201a071c0a85626,0x48303813030b45427,0x40502e0b030b45427,0x241a071a0a85626,0x48303a0f030b45427,0x4060160f030b45427,0x484c200c030b45427,0x241807188a85626,0x24083a060ac5426,0x243204160ac5426,0x242a04160ac5426,0x242204160ac5426,0x241a04160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x2 : check [0,2,1] tails w0x2=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w0x3 : List ℕ := [0x316836a3,0xb010baa3,0xb890b483,0x3958ba63,0x3974ac63,0x180e898ac64,0x301d0c818ac65,0x3960ac63,0x9010baa3,0x130b810b484,0x120c898ba64,0x72a074ac44,0x2a1d0d018ac65,0x2a180e818ac65,0x150c098ac64,0x9890b483,0x1909098ba64,0x2c330901cba45,0x1d1a090ac44,0x151d018ac64,0x170a094b264,0x2148ba63,0x1702174a444,0x161e09caa44,0x62d054ac44,0x3150b263,0x3174a463,0x190e898a464,0x171d81ca464,0x395ca463,0x150e898a464,0x2a1d0c818a465,0x130c898a464,0x151e818a464,0x1909898a464,0x394ca463,0x7014baa3,0xf0b810b484,0xe0c898ba64,0x1002174ac44,0x110e898ac64,0x221d0c818ac65,0x110c098ac64,0x1308010b484,0x2c120781cba65,0x58241908818ba46,0x221a19818ac45,0x22150e818ac65,0x301508818ac65,0xe09098ba64,0x243908818ba45,0x44261a190584c46,0x283d07814b245,0x100a094b264,0x1102974a444,0x201c1b010aa45,0x303c07014aa45,0x110215ca444,0x221d0d818a465,0x2e1d08010a465,0x110b890a464,0x22130e818a465,0x261908818a465,0x1109898a464,0x7890b483,0xe1c818ba64,0x581c1908818ba46,0x111d098ac44,0x111e818ac64,0x201708014b265,0xe19018ba64,0x48320f08818ba46,0x1e320e8e04845,0x40281d07814b246,0x201408014b265,0x1c3509018ba45,0x1c3c1c0544c45,0x5876140a8444c46,0x20330a014b245,0x111e894a444,0x44321b07818a446,0x1918094a444,0x111d818a464,0x1708090a464,0x1208094aa64,0x3138ba63,0x18029749c44,0x161d898a244,0x62e044ac44,0x2940b263,0x6298749c44,0x2e1c1a81c9c45,0x2e3d0a01c9c45,0x629844ac44,0x1c19890a244,0x5c261d0a01c9c46,0x2c3309018a245,0x62d844a444,0x1702944a444,0x2940aa63,0x31749c63,0x170e89c9c64,0x171e81c9c64,0x395c9c63,0x261d0e01c9c65,0x2e130e81c9c65,0x2e130b81c9c65,0x131e01c9c64,0x170989c9c64,0x314c9c63,0xf0e89c9c64,0x2e1d0781c9c65,0x2e100b81c9c65,0x26100e81c9c65,0x20130b81c9c65,0x100989c9c64,0x201d0781c9c65,0x170809c9c64,0x130809c9c64,0x31409c63,0x5010baa3,0x1705810b484,0xa0c898ba64,0xc02174ac44,0xd0e898ac64,0x1a1d0c818ac65,0xb0c09cac64,0xb09810b484,0x2c120581cba65,0x14120c898ba45,0x1a150d098ac45,0x2a0c0e818ac65,0x280b0b018b265,0xa09098ba64,0x58241406818ba46,0x342a140d8d84c46,0x283a05814b245,0xb0a094b264,0xb02174a444,0x18180d094aa45,0x303a05014aa45,0xd0215ca444,0xd0e898a464,0x1a1d0c818a465,0xb0c898a464,0x260d0e818a465,0x321505818a465,0xd0a898a464,0xb08010b484,0x2c0e0581cba65,0x140e0c898ba45,0x1a110d098ac45,0x220d0e818ac65,0x301005814b265,0x240e0581cba65,0x482c0f0581cba46,0x2c1e120e8e04846,0x40281a05814b246,0x1e0c09018b265,0x1a0e09098ba45,0x34320f0d0c84c46,0x88643617050484c47,0x16100a094b245,0x1a110d898a445,0x44321b05818a446,0x64221805818a446,0x220b0e818a465,0x321105818a465,0x201405014aa65,0xa07098ba64,0x382c0f06818ba46,0x1a1d170d84c45,0x203a05814b245,0xa08098b264,0x481c0f06818ba46,0x282c130d0c44c46,0x48161c0c8c44c46,0x50201105814b246,0x1a1d170c84c45,0xb0383410068544c47,0x50501e13088644c47,0x203a05014aa45,0x40301105014aa46,0xa08094aa64,0xc029749c44,0x14160d898a245,0x2c3a05818a245,0xc0215c9c44,0x14120d898a245,0x58241a05818a246,0x2c3405818a245,0x243a05818a245,0x161609098a245,0xc0314c9c44,0xb0e89c9c64,0x2e0b0e81c9c65,0xd0b8989c64,0x260c0e81c9c65,0x300b0a8189c65,0xc0989c9c64,0x161d0781c9c65,0x1e170601c9c65,0x260c088189c65,0xd080989c64,0x5890b483,0x141906014ba65,0xa1c898ba44,0xd1d098ac44,0x1a0c0e81cac65,0x2e0a06018b265,0x141405810ba65,0x30301406814b646,0x32340e0ac4e45,0x30141a0a810ae46,0x181205818b265,0x140d09098ba45,0x24380d8ac4e45,0x243b0c0ac4e45,0x180b0a094b245,0xd1d898a444,0x34321a05818a446,0x1a0b0c898a445,0xd1e818a464,0x1a1905818a465,0x1206094aa64,0x140f06010ba65,0x30301006814b646,0xc8682c1c0802c4e47,0x34141a08010ae46,0x200a05818b265,0x30281006814b646,0x5022190e0ac4846,0x50201c0c8ac4846,0x28240e0681cae46,0x48741b0882c4e46,0x5078110c82c4846,0x24300c8ac4e45,0x30201a05010a646,0x30301005010a646,0x181005014aa65,0x140e16818ba45,0x38342f0c02c4e46,0x2c3c088ac4e45,0x181015814b245,0x280e1d8ac4e45,0x482c1c088ac4e46,0x2c34088ac4e45,0x243c088ac4e45,0x2436088ac4e45,0x140c07098aa45,0xb1e09c9c44,0x30161d0c8189c46,0x16171601c9c45,0x34161d0a0189c46,0x2c2e130601c9c46,0x160c0989c9c45,0x180b0e8189c65,0x2e0d060189c65,0x1615060189c65,0x1e0c05014a265,0x180b05010ba65,0x143606818ba45,0x3432170d0a84c46,0x30161c05018b246,0x140c05818b265,0x143206818ba45,0x54300b0d0a84c46,0x34261b0c0a84c46,0x183405814b245,0x1a131d0a84c45,0x34301a098a84c46,0x1a18198a84c45,0x30141a06014aa46,0x183805014aa45,0xa06094aa64,0x142e06818ba45,0x5c1a110d0a84c46,0x34221a0b8a84c46,0x183005814b245,0x2c2a110d0a84c46,0xc8543a10058284c47,0x342a0f0c0a84c46,0x547410058284c46,0x302219098a84c46,0x183005014aa45,0x16111d0a84c45,0x34321b080a84c46,0x34220f0c0a84c46,0x342a1b080a84c46,0x343215080a84c46,0x1a15180a84c45,0x30161c05014a246,0x143605818a245,0x143205818a245,0x180b05014a265,0x180b021287a45,0x2e0d1d0a84c45,0x2c1a1b0c0a84c46,0x180a0589cb245,0x342a0b0d0a84c46,0xa864340c058284c47,0x342a0b0c0a84c46,0x301a1a098a84c46,0x34320c098a84c46,0x160a06090aa45,0x34220b0d0a84c46,0x8864360c058284c47,0x1e0d1c0a84c45,0xa844340c058284c47,0xa8641c0c058284c47,0x34220c098a84c46,0x1a3b080a84c45,0x1a39080a84c45,0x1a35080a84c45,0x180a05890a245,0x160d1d0a84c45,0x602c3a19068284c47,0x160d1c0a84c45,0x682c3a14068284c47,0x68642a0c058284c47,0x180d198a84c45,0x68303a0f068284c47,0x6864220c058284c47,0x6854220c058284c47,0x34222c058284c46,0x30161c068a84c46,0x34720c058284c46,0x346a0c058284c46,0x34620c058284c46,0x1a0c158909425]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x3 : check [0,3,0] tails w0x3=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 3) : ∀v∈tails,Evidence ([0,b,3-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
  · exact check_sound _ _ _ k0x1
  · exact check_sound _ _ _ k0x2
  · exact check_sound _ _ _ k0x3
private def w1x0 : List ℕ := [0x40e83aa4,0xb0207aa4,0x3040d87a84,0x1040e0b664,0x2048f4ac64,0x418048f46c65,0x103c0105c7265,0x2040dcb264,0x90207aa4,0x16090247a85,0x412048e07665,0x415040f4ac45,0x414048f46c65,0x42e1c0a0207266,0x2081a05c7265,0x48c87a84,0x4091b8507665,0x24091a85c7446,0x2091e0d07245,0x1b040cc7065,0x217040d07265,0x1048d0b664,0x4081b070aa45,0x6091e8dc6445,0x2091d850b245,0x1048d0b264,0x1048f4a464,0x6091b8746465,0x123d0185c6465,0x3048dca464,0x613048f46465,0xc2a1d0b8246466,0x615048dc6465,0x103c010486a65,0x417040c86a65,0x1040c8aa64,0x70207aa4,0x16070247a85,0x208178607665,0x611040f4ac45,0x411048f46c65,0x4201c0b8207266,0x210040dc7265,0xe090247a85,0x83010090247666,0x82409178607646,0x42610040f07246,0x241b078247066,0x820150c0246c66,0x9180507665,0xc10360804c7446,0x1e081d0e06626,0x41e1d040d07246,0x210040d07265,0x60917874a445,0x300e048e86646,0xc221d040dc6446,0x20f048e4a845,0x209188746465,0x42e1d088246466,0x410040d86a65,0x241c080206a66,0x82016090206a66,0x210040c86a65,0x1040b87a84,0x6081c0407665,0x409170dc7445,0x91e0c07245,0x1b040bc7065,0x217040c07265,0x412048c07665,0xc26081c03c7446,0xc26081e0d86226,0x4123c090407246,0x414048c46c65,0x4102e0804c7446,0x82e091d8c86226,0x8103a098d86226,0x42608190407246,0x81e0c06a45,0x2c1c048c06a46,0x81c0b86645,0x123b0183c6865,0x16040c06a65,0x12040c06a65,0x3040c0b664,0x16048f0a245,0x6081e8dc5c45,0x2081d840b245,0x1040c0b264,0x13040f0a245,0x3212048ec6046,0x103b098646046,0x13040c0b245,0x4081e8cc5c45,0x2c1a048d46046,0x828091a85c5c46,0x81d040aa45,0x16040c0aa45,0x40c0aa64,0x2048f49c64,0x417048f45c65,0x21d040dc5c65,0x2048dc9c64,0x214048f45c65,0x4261c0b0206266,0x414048dc5c65,0x41d040cc5c65,0x417048cc5c65,0x2040cc9c64,0x410048f45c65,0x82e1d080245c66,0x410048dc5c65,0x8201d098245c66,0x42e12078206266,0x410048cc5c65,0x103c0003c6265,0x216040bc6265,0x2081903c6265,0x40bca264,0x50207aa4,0x60a0b0207a85,0xb040e07665,0x40d040f4ac45,0x60c048f46c65,0x82e1c058207266,0x40b040dc7265,0x20a090207a85,0xc3014058207666,0x41414048e07646,0x4260c040f07246,0x241b058247066,0x42817058207266,0xc048d07665,0x2c0c048cc7446,0x816081d0d86a26,0x4161d040d07246,0x20b040d07265,0x60915874a445,0xc320b040ec6846,0xc1a1d040dc6446,0x20b048d0b245,0x60b048f46465,0x42e1d068246466,0x60d048dc6465,0x4281c050206a66,0x82e14050206a66,0x40b040c86a65,0x20a070207a85,0x83011058207666,0x1230050607646,0x41e0c040f07246,0x1e1b050247066,0x82e10058207266,0x82811058207666,0x18543010050247847,0x10442a0b040f46c27,0x10443413060246c47,0x82215060246c66,0xc220b040d07646,0x1864160f040f46427,0x18443a0a048dc6427,0x4160f040d07246,0x8200a048f06a46,0x58360c080206a47,0x4140e040e06646,0x41e1b068246866,0x2017050206a66,0x42014050206a66,0xd040c07665,0x12390603c7446,0x18091e0d86226,0x4141c048c07246,0x20b040c07265,0x81a13040bc7446,0x18602a0b040e85e27,0x18543a0a040e05e27,0x1613040c07246,0x816091d8c86226,0x1864360c048d05e27,0x1808198d86226,0x141c048c06a46,0x41416040c06a46,0xa040c06a65,0x40b040f49c45,0x2c0d048ec6046,0x41a1d040dc5c46,0xb040c0b245,0x240d048ec6046,0x18603a12068205e47,0x41412048e46046,0x8181c048cc5c46,0x1416048d46046,0xa040c0aa45,0x20c048f45c65,0x42e1d060245c66,0x40c048dc5c65,0x8281d058245c66,0x42c12058206266,0x40c048cc5c65,0x1e1c058206266,0x1e16058206266,0x240f058206266,0x20a040bc6265,0x2048a87a84,0x91b0307665,0x91c0ac7445,0x2091d8a87045,0x123b008287065,0x418040ac7265,0x613040b07665,0x2418048ac7446,0x828091e0d85a26,0x8103a0a02c7246,0x414040ac7265,0x409190ac7445,0xc30081e8cc5426,0x4103c090dc5a26,0x2081a0ac7245,0x6091d0ac6845,0x321a048ac6846,0x91c8ac6845,0x123b0182c6865,0x417040a86a65,0x214040a86a65,0x9170307665,0x300e048ac7446,0x420081e0d85a26,0x8103a0802c7246,0x410040ac7265,0x8280e048ac7446,0x10402c12048f05a27,0x10403412048e45627,0xc2213048b06c46,0x420091e0c85a26,0x18443a19040c85627,0x1230098e05426,0x4201d040a86a46,0xc3011048ac6446,0x410040a86a65,0x409170ac7445,0x412390e8c05426,0x103a080dc5a26,0x8180ac7245,0x12350e8c05426,0x10603812048bc5a27,0x42609188e05426,0x4103c078d05a26,0x81237080d45426,0x208180a86a45,0x6091d8a86045,0xc123d0c8286046,0x2091c8a86045,0xc123b0a8286046,0xc3212048b05e46,0x91a8a86045,0x123b018286065,0x217040a86265,0x213040a86265,0x210040a86265,0xc048a87a65,0xc320b040b07646,0xc18091e8dc5426,0x4123b058287046,0x40c040ac7265,0x2a0b040b07646,0x1860280b048f45427,0x10343a14048dc5427,0x1a15048b06c46,0x816081e8d45426,0x1060340b048d45427,0xc18081b8d45426,0x1a1a048ac6846,0x8300d040a86646,0x20c040a86a65,0x41e0d040b07646,0x1060220b048f45427,0x10343410048dc5427,0x41a11048b06c46,0x1050220b048f45427,0x30986c3010060245428,0x10481c0b040dc5a27,0x1040380d048cc5427,0x83c2e0a040d05a27,0xc220c048ac6446,0x816091e8c45426,0x102c3818048c45427,0x41609188e05426,0x8303813048c45427,0x105c280a040bc5a27,0x1809180d45426,0x4123b068286046,0xc320a048b05e46,0x240d048b05e46,0x20b040a86265,0x1a0b040b07646,0x830091d0ac5426,0x8123a0c0ac5426,0x408168a86e45,0x828091d0ac5426,0x18543a18040ac5427,0x828091b8a85a26,0x247a030a0ac5426,0x82e08198a85a26,0x609160a86645,0x822091d0ac5426,0x18603a11040ac5427,0x420081b8a85a26,0x10443a15040ac5427,0x10543011040a85627,0x82008198a85a26,0x8123a088ac5426,0x82e09180a85a26,0x42608180a85a26,0x8168b05e45,0x418091e0a85a26,0x105c3a0b040a85a27,0x816081b8a85a26,0x84c3a0c040a85a27,0x10602a0d040a85627,0x41808198a85a26,0x8403a0b040a85a27,0x1044300d040a85627,0x10402a0d040a85627,0x81609180a85a26,0xc123a060ac5426,0xc3209160ac5426,0xc2a09160ac5426,0xc2209160ac5426,0xc1a09160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x0 : check [1,0,2] tails w1x0=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x1 : List ℕ := [0x1005000683aa5,0x1004000583aa5,0x1007000587a85,0x12040005cb465,0x100600870b265,0x200c020b8707266,0x200a1c0105c7266,0xa080105cb265,0x1004000483aa5,0x2408000b0483a86,0x2408000985c7466,0x240a010906cb046,0x200c010a0707266,0x401838010a05c3267,0x1c12020a8606c66,0x809000487a85,0x240a020b04c7466,0x401c0214098647847,0x240c010e0d07246,0x200a1b0004c7066,0x200c010b8507266,0x10060004cb465,0x1012030b86ca846,0x240c010d8e46846,0x240c010d864a846,0x120600850b265,0xc0800070aa65,0x1812030b8746466,0x1c121d0185c6466,0xe090185ca465,0x141002090706a66,0x302038020b0482a67,0x1810020a0586a66,0x200a1c010486a66,0x1410020b8486a66,0x100601048aa65,0x1005000383aa5,0x200c000b0383a86,0x2408010705c7466,0x240a000786cb046,0x200c01080707266,0x302038010b8403267,0x240e01088606c66,0x240a00090383a86,0x481c00170983c3467,0x401c0212088587a47,0x481002120786c7047,0x481436000983c3067,0x481804150c0442c67,0x2008020784c7466,0x401c0219078487a47,0x481002110d0c86e27,0x481c041a080546c47,0x200c01078507266,0x1812030786ca846,0x401c0016080706a47,0x2820041a080586a47,0x200a0007060a646,0x141000080706a66,0x302038000b0402a67,0x141002080586a66,0x30203800080482a67,0x302406170884c2467,0x240e010884c6466,0x1006000387a85,0x200c030b83c7466,0x240a03080e47846,0x2008010e0c07246,0x24081b0003c7066,0x200c000b8407266,0x2408020983c7466,0x401c02120b8387a47,0x481004130d0b86e27,0x4010001b0a83c7047,0x200c01090407266,0x481c0010070547847,0x481400160d0c06a27,0x481c001a080d86a27,0x28200213090407247,0x2008000e0c06a46,0x2820001a0b0406a47,0x200e00080d86a46,0x10121b0183c6866,0x1410000b0406a66,0x141000090406a66,0x12070103cb465,0x2408000c86ca046,0x240a000d8e46046,0x240a000d864a046,0x100500840b265,0x2408030906ca046,0x401004150c0685e47,0x4810061a090605e47,0x240a0109064a046,0x2008000d8d46046,0x4014021b0b8486247,0x20240012098646047,0x200a000d054a046,0x2008000b054a046,0xa0800040aa65,0x120500070a265,0x240c020b8745c66,0x240c1d0105c5c66,0x12070105c9c65,0x240c02098745c66,0x48183a020985c1c67,0x200c01090586266,0x200c1d0104c5c66,0x200a010b8486266,0x10060104c9c65,0x200a00078706266,0x401838000b03c2267,0x181001078586266,0x401438010903c2267,0x401402120b03c2267,0x200a01078486266,0x200a1c0003c6266,0x200c000b03c6266,0x200c000903c6266,0xc080003ca265,0x1004000283aa5,0x240e000b0283a86,0x240e010505c7466,0x240a010506cb046,0x200c02058707266,0x302038020b82c3267,0x200c000605c7266,0x181200090283a86,0x481404160a82c3467,0x48100015060587a47,0x401002130506c7047,0x48143601098283067,0x481806180a8302c67,0x200c010504c7466,0x481c0019058487a47,0x4810020d0d0c86e27,0x4810041d060546c47,0x200c01058507266,0x2408030586ca846,0x40140418050706a47,0x4010041c060586a47,0x240a0105864a846,0x181002050706a66,0x282038020b8282a67,0x141002060586a66,0x401438020a0282a67,0x282004170a0282a67,0x200c00060486a66,0x240c00070283a86,0x302400180782c3467,0x4814060e060587a47,0x4810020f0506c7047,0x48103601078283067,0x30240618088302c67,0x481000130802c3467,0x9030003013070283a48,0x60480020130506c7028,0x8038043a15088302c48,0x38240415088302c67,0x4018060e058487a47,0x6048003010050706a28,0x9030003811060546c28,0x4814040f058507247,0x481406110586c6847,0x8020003418070302648,0x481002110685c6447,0x202436030702c2867,0x382406170882c2467,0x481c02110a82c2467,0x2408020583c7466,0x40180018058387a47,0x4810040b0d0b86e27,0x4810021d060446c47,0x200c00058407266,0x481c0014058387a47,0x9038002e13050706228,0x9020083a12058586228,0x48180012058407247,0x4018020c0d0b86627,0x60480036180683c6828,0x4810020d090e05e27,0x4810021d058446447,0x40100416050406a47,0x181000050406a66,0x2408030506ca046,0x40100217050706247,0x4010041c058586247,0x240a0105064a046,0x28200213050706247,0x90300038160902c2248,0x481c0012068605e47,0x4010021c058486247,0x40100618068505e47,0x20080005054a046,0x200a01050706266,0x401438010b8282267,0x200c00058586266,0x48143801090282267,0x401402120b8282267,0x200a01058486266,0x40143801078282267,0x40180017078282267,0x40180212078282267,0x1810010503c6266,0x1007008287a85,0x2408000c02c7466,0x2408000c0ac7446,0x1810020d0ac7246,0x14121b008287066,0x1810020b82c7266,0x200c030902c7466,0x401c0218098287a47,0x481004150e8dc5427,0x401c061a0a8286e47,0x1c12030a8306c66,0x240e03090ac7446,0x401804170e8d45427,0x401c021d098e05427,0x2008020a0ac7246,0x240c020e0a86a46,0x4018041c0b8286a47,0x2408020c0a86646,0x24081b0182c6866,0x200c020b8286a66,0x200c020a0286a66,0x2408020702c7466,0x481c0219080287a47,0x401806110e8dc5427,0x481c061a088286e47,0x181203088306c66,0x401c0215080287a47,0x80300c2418070685628,0x803008340e0a0645628,0x401c00100a02c7247,0x401804110e8cc5427,0x80300c3a100c04c5428,0x4010040f090dc5a27,0x4018041a088286647,0x40180417080286a47,0x240e030882c6466,0x240e02070ac7446,0x401802170e8c45427,0x4818021b088e05427,0x1c1000080ac7246,0x401802130e8c45427,0x9028083a130b8445428,0x40100012080dc5a27,0x401c021d080d45427,0x48140416078d05a27,0x240a02080a86a46,0x240c010e0a86246,0x4818021c0b8286247,0x2008030c8b05e46,0x4018021c098286247,0x401802130b8286247,0x2008000a8b05e46,0x10121b018286066,0x200c010b8286266,0x200c01098286266,0x200c01078286266,0x240802058287a66,0x40180618058287a47,0x4810040d0e8dc5427,0x4018001a0602c7247,0x1410020602c7266,0x481c0614058287a47,0x9020082a18058745428,0x8038043a15058605428,0x401004120602c7247,0x4018060c0e8cc5427,0x90280c3a180604c5428,0x4018020a090dc5a27,0x4018021c060286a47,0x48140417060286a47,0x200c02060286a66,0x48100411058287a47,0x8038043011058745428,0x9020043a11058605428,0x2820040e0602c7247,0x90300c2811058745428,0x12040107426180882c1429,0x9020081c12060645628,0x9020043a10060545428,0x902000300e068505628,0x40180210060286a47,0x4814040b0e8c45427,0x9020083a17058445428,0x4018040c0b0bc5a27,0x8030083a13058445428,0x9020003014050445628,0x4018020a0a0bc5a27,0x4018021c058286247,0x48140417058286247,0x40180413058286247,0x200c01058286266,0x4810060c058287a47,0x481804170e0a85a27,0x4014021b0b0b05a27,0x200800060ac7246,0x481804130e0a85a27,0x8030043a140b8285a28,0x481004150c0a85627,0x48143601090b05a27,0x481c06180a0a85627,0x240a01060a86a46,0x481802100e0a85a27,0x8030043817080285a28,0x401806110c0a85627,0x9030083813080285a28,0x5048043211098305428,0x401c0010090b45627,0x4014001b078b05a27,0x48100418088a85627,0x30200414070b45627,0x200c02058a86246,0x3020040a0d0b45627,0x4040083818050345628,0x4810040d0c0a85627,0x5040083414050345628,0x80380c2a180602c5428,0x481c060d0a0a85627,0x4040083410050345628,0x90200c30110602c5428,0x9020082a110602c5428,0x4018060c088a85627,0x2024061a060ac5427,0x481c0619060ac5427,0x48100615060ac5427,0x48100611060ac5427,0x4810060d060ac5427]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x1 : check [1,1,1] tails w1x1=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w1x2 : List ℕ := [0x3020e838a4,0xb0107aa4,0x30e07684,0x1030e4b864,0x2038f4ac64,0x417030f07265,0x1b030d87065,0x2020e4ae64,0x90107aa4,0x418090187685,0x7198647865,0x40619870b245,0x12038e86e65,0x8301d0a81c6c66,0x613038e06c65,0x3030d07684,0x618028d47865,0xc0c34098647846,0x2061e0d07245,0x83a018486e65,0x418038d46c65,0x2020d4b864,0x18028f0aa45,0x4071e0d86a45,0x51d04cb045,0x28ccb064,0x3030f4a464,0x217020ec6865,0x61d020dc6465,0x2030d8aa64,0x414028f06a65,0x8301c090146a66,0x213028e46865,0x1b038cc6865,0x418020c86665,0x2038c8a664,0x70107aa4,0x418080107685,0x210020e47865,0x410028f0b245,0x60e020e86e65,0x8221d0b81c6c66,0x611030e06c65,0x414088187685,0xc3213080107866,0xc2214028d87a46,0x82215030f46c46,0x82a1d0801c6c66,0x830130881c6c66,0x411028d47865,0xc3206178487a46,0xc22051d0dc6426,0x1c1b030cc7046,0x20f030d07265,0x10020f0aa45,0x42e04188746446,0xc221b030dc6446,0x20f028d0b245,0x10020e86665,0xc221d0b8186466,0xe020e06665,0xc221d098186466,0xc22170a8186466,0x611030cc6465,0x38c07684,0x19030c47865,0x204180e47845,0x2051e0c07245,0x83a018386e65,0x618030c46c65,0x4198447865,0x2c13038c47846,0xe320d8bc7026,0x83b0a83c7046,0x407198446c65,0x82004170547846,0x42c041d0d46026,0xc3a098c46c26,0x42612038c07246,0x41e0c06a45,0x2c1a030c06a46,0x204188dc6445,0x41a030b86665,0x217030c46465,0x213030c46465,0x28c4b864,0x17020f0a245,0x61e0d86245,0x41d03cb045,0x20bcb064,0x20519070a245,0x42c12030f06246,0x40a3c0a0586246,0x40619858a245,0x2051e0c86245,0x42e1c020c86246,0x42614020d86246,0x6041d03ca845,0x217028c8a245,0x3020bca864,0x1030f49c64,0x19020ec6065,0xc3d0105c5c65,0x1030d8a264,0x15028ec6065,0x8321a0a01c5e66,0x4198646065,0xc3d0104c5c65,0x16020d46065,0x1028c8a264,0xf028f06265,0x2c1c080146266,0xf020e46065,0x41e1c090146266,0xc30120881c5e66,0xe020d46065,0x1b038b86065,0x418020c45e65,0x412038c45e65,0x38c49e64,0x50107aa4,0xc0c0187685,0xd030e47865,0x20c028f0b245,0x60a020e86e65,0x4301d0681c6c66,0x40a020e46e65,0x60c0a0187685,0xc3015058107866,0x8280d028d87a46,0xc2a0c030f46c46,0xc2a1d0601c6c66,0x42a180601c6c66,0xc020d47865,0xc1616038c87a46,0xc16041d0dc6426,0x4141c020cc7046,0xa028cc7065,0xc020f0aa45,0x8300a028f06a46,0x41a1b038dc6446,0x60d020c8ae45,0xc020e86665,0xc321d058186466,0xc030d86a65,0x4261d068186466,0x2418060106666,0x40a038c86665,0xc088187685,0xc2218058107866,0xc220a030d87a46,0xc220c030f46c46,0x4221d0601c6c66,0x420180681c6c66,0x82215058107866,0x83c2a19060147447,0x84c200a020ec7027,0x84c3611050147047,0xc26110601c6c66,0x41a0e030c87a46,0x18641c0b030f46427,0x30221c030d46c27,0x160f030d07246,0xc220b030f46446,0x83c3617068106847,0xc220b038dc6446,0xc221d058186466,0x42e11068186466,0x42611068186466,0xb020c47865,0x42e0a038b87a46,0x18041e8dc5c26,0x4141b038bc7046,0x20a020bc7065,0x8280b020b87a46,0x1860280b028f45c27,0x8303813020c46c27,0x240b030c07246,0x18061d0cc5c26,0x834301b020bc6827,0xc1605190e46026,0x41a1d020bc6846,0x2c0c028c06a46,0x20d020bc6865,0xb020f0a245,0x2c0b030f06246,0x4181d020dc5c46,0x60c020b8ae45,0x240b030f06246,0x84c3a19060185c47,0x8280b028d86246,0x4181c038cc5c46,0x1617028c86246,0x40c030b8a645,0x60c038e85e65,0x8301d058185c66,0x40b028d86265,0x4261d060185c66,0x32150601c5e66,0x20b028c86265,0x8201d058185c66,0x32110601c5e66,0x81c150601c5e66,0x40a038c45e65,0x1020b07684,0x417020b47865,0x4061b0b47845,0x4061d0ac7245,0xe3a018286e65,0x217028a87065,0x6190347865,0x42e14020b47846,0xc26051e8e05426,0x241b038ac7046,0x213028a87065,0x206190b47845,0xc30061e8cc5426,0xc0c3d098e05426,0x404190b46e45,0x51d8b06a45,0x2c1c020b06a46,0x51b0b06a45,0x41a030a86665,0x619020ac6865,0x615020ac6865,0x210020b47865,0x83005178347846,0x41e041e8e05426,0x1c1a028ac7046,0x20f028a87065,0x4280f020b47846,0x85c2a0e020ec5827,0x18543a0f030e05427,0x42014038b46c46,0x420071e8d45426,0x10603a10028d45427,0x420041c0cc5426,0xc1c1b038ac6846,0x42017028b46446,0x611020ac6865,0x7178b47845,0xc32051e8c05426,0x40c3b088e05426,0x7188a86e45,0xc26041e8c05426,0x18543617028b85827,0x42605188e05426,0xc0c3d080d45426,0x82e04180d45426,0x4170b06645,0x51d0ac6245,0x2c1a030ac6246,0x61b8a86245,0x241c020ac6246,0x42e15028b05c46,0x406198a86245,0x83a018305e65,0x219020a86065,0x615020a86065,0x211020a86065,0xc028b47865,0x2e0c020b47846,0xc16051e8e05426,0xc161d028a87046,0x60b028a87065,0x8280b020b47846,0x85c2a0a020ec5827,0x1854161b030e05427,0x4260d020b06c46,0x18061e8d45426,0x1060340b030d45427,0x1a06198e05426,0x1a1b038ac6846,0x81a19038ac6446,0x60d020ac6865,0x200b020b47846,0x83c2c0d020ec5827,0x8343a0f030e05427,0xc220b020b06c46,0x184c1e0a020ec5827,0x10b8742811068185428,0x184c1e0a028e45827,0x1040380d030d45427,0x38320b028d45827,0x1a11038ac6446,0xc16041e8c05426,0x8343617038c05427,0xc1a041b8c05426,0x1854161b038c05427,0x184c320a020bc5827,0x1a06180d45426,0x41a1d020a86046,0x1818038ac5c46,0xc1814038ac5c46,0x20d020a86065,0x1a0c028ac7446,0xc30071d0ac5426,0xc0e3a0c0ac5426,0x205168b06c45,0x82a061d0ac5426,0x10603415038ac5427,0x426041b0b45826,0xc3a041a0ac5426,0x42e05190b45826,0x406168ac6445,0x822071d0ac5426,0x10443a18020ac5427,0x1e061b0b45826,0x18443a14038ac5427,0x105c280f030b45427,0x41e05190b45826,0x80e3a088ac5426,0x42c04178b45826,0x2406178b45826,0x604160ac5c45,0x414051d8b45826,0x8283617028b45827,0x16051b0b45826,0x2c3612028b45827,0x18542e0b020b05427,0x41605190b45826,0x2c380e028b45827,0x18442e0b020b05427,0x84c200c030b45427,0x41405178b45826,0xc083a060ac5426,0xc3204160ac5426,0xc2a04160ac5426,0xc2204160ac5426,0xc1a04160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k1x2 : check [1,2,0] tails w1x2=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row1 (b : ℕ) (h:b ≤ 2) : ∀v∈tails,Evidence ([1,b,2-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k1x0
  · exact check_sound _ _ _ k1x1
  · exact check_sound _ _ _ k1x2
private def w2x0 : List ℕ := [0x8000e83aa4,0x8000d83aa4,0x9000d87a84,0x9010d8ba64,0x9010f4ac64,0x12190e8886c65,0x20001c0105c7266,0x8010dcb264,0x9000c83aa4,0x1217098007485,0x1012018d87a65,0x1213000ecb045,0x10140e0847265,0x202e1c090047266,0x1015008e06c65,0x9000c87a84,0x1217000cc7465,0x242a001a0587a46,0x12011e0d07245,0x20021c008507266,0x1017008d07265,0x9008c8ba64,0x1219008eca845,0x12011d8e46845,0x12011d864a845,0x9008d0b264,0x9008f4a464,0x10180e0806a65,0x20041c010586a66,0x9018dca464,0x12150e8846465,0x202e1c090006a66,0x1213018dc6465,0x20001c010486a66,0x1016010c86a65,0x9010c8aa64,0x8000b83aa4,0x1217080007485,0x1211000d87a65,0x100e008ecb045,0x10100e0847265,0x20201c0b8047266,0x1210018e06c65,0x1210098007485,0x202419070047a66,0x242a10000d87a46,0x2422130e8886c46,0x242a1d088086c66,0x202817080047266,0x100e008c87a65,0x242e11000c87a46,0x201c011d0e06626,0x241e1b010d07246,0x1010008d07265,0x1211008eca845,0x20320e0e0886646,0x201c1b010e06646,0x120117864a845,0x10100e0806a65,0x24221d0c0046466,0x1010000d86a65,0x20281c080006a66,0x202817080006a66,0x1210018cc6465,0x9000b87a84,0x1018008bc7465,0x1200188d87a45,0x10011e0c07245,0x20001c008407266,0x1217000c07265,0x1213010bc7465,0x243013000b87a46,0x2426021e0d86226,0x20023c090407246,0x1213010c46c65,0x241e0e010c87a46,0x242e021d8c86226,0x20043a098d86226,0x242600190407246,0x10001e0c06a45,0x202c1b010c06a46,0x10001b0c06a45,0x20001c000406a66,0x1016010c06a65,0x1012000c06a65,0x8008b8ba64,0x1016018eca045,0x12001d8e46045,0x12001d864a045,0x8008c0b264,0x1215000eca045,0x2030150d8885e46,0x20063a090605e46,0x1213000e4a045,0x10001d8d46045,0x24321b010d05e46,0x202401198646046,0x10001d054a045,0x10001b054a045,0x8000c0aa64,0x8008f49c64,0x12170e0806265,0x20001c008586266,0x9010dc9c64,0x10130e0806265,0x20261c0b0006266,0x1012008d86265,0x20021c008486266,0x1016008c86265,0x8010cc9c64,0x10100e8845c65,0x202e1c078006266,0x1011008dc5c65,0x20261c080006266,0x202e13078006266,0x1210010cc5c65,0x20001c0003c6266,0x1017000bc6265,0x1012008bc6265,0x8000bca264,0x9050007aa4,0x1217058007485,0x120b000dc7465,0x120b000ecb045,0x100c0e0847265,0x202e1c050047266,0x100b018e06c65,0x1213058007485,0x242e15058007466,0x242a0a010d87a46,0x201a150e8886c46,0x242a1d058086c66,0x202e12060047266,0x100b000cc7465,0x242e0a018c87a46,0x2016021d0d86a26,0x24161b010d07246,0x120c010d46c65,0x100d008eca845,0x201a190d8846846,0x24161c018e46846,0x100d018c8ae45,0x100c0e0806a65,0x24301d058046466,0x100a010d86a65,0x20281c050006a66,0x202e12060006a66,0x100b018cc6465,0x120b080007485,0x242e11058007466,0x241a0e010d87a46,0x241a110e8886c46,0x24221d058086c66,0x202016060047266,0x242610058007466,0x485c280d070007a47,0x4840280a0d0847227,0x40403a14050047247,0x242213068086c66,0x24220a008c87a46,0x4844300b0d0846427,0x48443a0b000dc6427,0x241e0b010d07246,0x201a110e8846446,0x48643a0e060046447,0x20220d008dc6446,0x24221d058046466,0x242217068046466,0x202012060006a66,0x120c008bc7465,0x20300a008b87a46,0x24181a108d86226,0x20161d000c07246,0x120b010c46c65,0x241812008b87a46,0x484c320a0d0885e27,0x4854360c000e05e27,0x241414008c07246,0x2418011d8c86226,0x48603a0b000d05e27,0x241402198d86226,0x20141b010c06a46,0x242c0a010c06a46,0x120b008c46465,0x120d000eca045,0x2414160d88c6046,0x24141a008e46046,0x120d010b8ae45,0x201a150d8806046,0x48643413050085e47,0x201615000e46046,0x20141c018d46046,0x202c0a018d46046,0x120c010b8a645,0x100b0e0806265,0x20301d058045c66,0x100a008d86265,0x20281d058045c66,0x243013060045c66,0x120a008c86265,0x24201c050006266,0x202c10058006266,0x201e12058006266,0x120c008c05c65,0x8008a87a84,0x1218000ac7465,0x12021b0b47845,0x10021d0ac7245,0x20041c0102c7266,0x1017000ac7265,0x1012018ac7465,0x203015000ac7446,0x242a1b110dc5426,0x242a1a008b06c46,0x1213018b06c65,0x1001190b47845,0x20301c118cc5426,0x24043a0a8dc5426,0x1001198a87045,0x12021e0a86a45,0x20301a008a86a46,0x10021b8a86a45,0x20041c010286a66,0x1017010a86a65,0x1014008a86a65,0x1211000ac7465,0x2430001702c7446,0x24221b110dc5426,0x24221a008b06c46,0x1211008b06c65,0x201c15010ac7446,0x485c280f000f05a27,0x40383614010dc5a27,0x242a11008b06c46,0x20201a108d45426,0x483c3617010c85a27,0x2020031b8d45426,0x24221b010ac6446,0x242219010ac6446,0x1211018ac6465,0x1002178b47845,0x24321a108c05426,0x20023d088dc5426,0x1203178a87045,0x242a1a108c05426,0x40483416008c05a27,0x200233088e05426,0x20063a080cc5426,0x203001180d45426,0x1203170ac6845,0x12011e0a86245,0x242e1b010a86246,0x10011b8a86245,0x24261b010a86246,0x242e13010a86246,0x1202198a86245,0x20021c008286266,0x1017008a86265,0x1213010a86265,0x1010008a86265,0x120c008a87a65,0x24320c008a87a46,0x24181c100dc5a26,0x20181d000ac7246,0x100a010ac7265,0x20280d008a87a46,0x4854300c000e85627,0x4048380d010e45627,0x241414010ac7246,0x24141c108d05a26,0x4028321c018d05627,0x2016001b8c85a26,0x20181a008a86a46,0x20300c008a86a46,0x100b010a86a65,0x24220c008a87a46,0x48641810000e85627,0x4038360c010e45627,0x201c0c010ac7246,0x4050220d000e85627,0x90884c3a18060045428,0x4838240c010e45627,0x4038360c018d05627,0x48382c0c018d05627,0x241e0c010a86a46,0x20161c100c05a26,0x40603a0a000c45627,0x2016001b0c05a26,0x4050380d000c45627,0x4860280a000c45627,0x241401190c05a26,0x24161b010a86246,0x20300b008a86246,0x20280b008a86246,0x100b008a86265,0x201a0c008a87a46,0x24321a110a85626,0x20063a0c0a85626,0x1200160ac7245,0x242a1a110a85626,0x48643413010ac5427,0x242a021c0a85626,0x480c3a030a0a85627,0x2430031a0a85626,0x1001160a86a45,0x24221a110a85626,0x48443a19010ac5427,0x2422021c0a85626,0x48443415010ac5427,0x48543011010ac5427,0x2422031a0a85626,0x24043a088a85626,0x203003188a85626,0x202803188a85626,0x1202158a86245,0x241a1a110a85626,0x4864360c010ac5427,0x2418031c0a85626,0x4854360c010ac5427,0x48642a0c010ac5427,0x2418031a0a85626,0x4844360c010ac5427,0x4844320c010ac5427,0x48442a0c010ac5427,0x201a02188a85626,0x24063a060ac5426,0x240639060ac5426,0x200635060ac5426,0x240631060ac5426,0x201a03160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x0 : check [2,0,1] tails w2x0=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private def w2x1 : List ℕ := [0x5000e83aa4,0x4000d83aa4,0x4008dc7484,0x4010d8ba64,0x5000ecb064,0xe190d0806e65,0x1c021d018606c66,0x6018e0ac64,0x4000c83aa4,0xc17098007485,0xc12018d87a65,0x815010f4ac45,0xe150e8886c65,0x1c301d098086c66,0xe15008e06c65,0x4008cc7484,0x819008c87a65,0x143216010c87a46,0xc011e0d07245,0x18021c008507266,0xc17008d07265,0x4008c8ba64,0xe19008f4a445,0x8031e8dc6445,0xc011d850b245,0x6008d0b264,0x4008eca864,0xe180d0806665,0x10001a000606666,0x5008e4a864,0xe140d0806665,0x1c301d098046466,0xe12000e06665,0x1c021d0184c6466,0xc17018cc6465,0x6018cca464,0x5000b83aa4,0xc17080007485,0xc11000d87a65,0xc10018f4ac45,0xe110e8886c65,0x10221d0c0086c66,0xc10018e06c65,0xc10098007485,0x102c12070087a66,0x1c2a10000d87a46,0x1022130e8886c46,0x1c2a1d088086c66,0x142817080047266,0x80e008c87a65,0x182e11000c87a46,0x1022011d0dc6426,0x141e1b010d07246,0xa10008d07265,0x811008f4a445,0x1c30110d8846446,0x10221a008dc6446,0x8031885ca445,0xe110e8846465,0x10221d0c0046466,0xe11008dc6465,0x1c2a1d088046466,0x182a18088046466,0xc10018cc6465,0x7008bc7484,0xc17000b87a65,0xe001b8b87a45,0x8011e0c07245,0x18001c008407266,0xc17000c07265,0xe12008b87a65,0x183013000b87a46,0x1c26001e0e46026,0x10023c090407246,0xc12008c07265,0x1826001a0387a46,0x1c30011d0cc5c26,0x18063b0a0dc5c26,0x182600190407246,0x8001e0c06a45,0x102c1b010c06a46,0xe00180d86a45,0x14001c000406a66,0xa16010c06a65,0xc12000c06a65,0x7008b8ba64,0xc18008f49c45,0x8021e8dc5c45,0xc001d840b245,0x5008c0b264,0xe14008f49c45,0x102c140e0846246,0x10023c0a0586246,0xc13000c0b245,0xa021e8cc5c45,0x182e1d000c86246,0x1c28011a85c5c46,0xa001d040aa45,0x8001b040aa45,0x5000c0aa64,0x4000eca064,0xe190d0885e65,0x1c001a018605e66,0x5000e4a064,0x8150d0885e65,0x1c281d0b8045c66,0xe12018e05e65,0x1c061a018505e66,0x818018d05e65,0x4000d4a064,0x8110d0885e65,0x18301d080045c66,0xe11000e05e65,0x18281d088045c66,0x183014080045c66,0xe11018d05e65,0x1c021d008405c66,0xe18008c05c65,0xa13010c05c65,0x7008c09c64,0x6050007aa4,0xc17058007485,0xe0c000d87a65,0x80d010f4ac45,0xe0d0e8886c65,0x1c301d058086c66,0xe0b018e06c65,0xc13058007485,0x102c13050087a66,0x102a0a010d87a46,0x141a150e8886c46,0x1c2a1d058086c66,0x1c3013068086c66,0xe0b000c87a65,0x182e0a018c87a46,0x1016031d0dc6426,0x14161b010d07246,0xc0b008d07265,0x80d008f4a445,0x181a190e8846446,0x1c1a1a008dc6446,0xa0d018dca445,0xe0d0e8846465,0x1c301d058046466,0xe0b018dc6465,0x1c2a1d058046466,0x1c3013068046466,0xe0b018cc6465,0xc0b080007485,0x10320f050087a66,0x141a0e010d87a46,0x141a110e8886c46,0x1c221d058086c66,0x1c2217068086c66,0x101c13050087a66,0x305c280d070007a47,0x3044280a0e0847227,0x303c3815050087247,0x142012060047266,0x1c220a008c87a46,0x2044300b0d0846427,0x3844340a008dc6427,0x141e0b010d07246,0x141a110e8846446,0x38643a0e060046447,0x10220d008dc6446,0x1c221d058046466,0x1c2217068046466,0x182213068046466,0xe0b000b87a65,0x1c300a008b87a46,0x141a1b110dc5c26,0x18161d000c07246,0xc0a008c07265,0x101812008b87a46,0x3860280b0d0845c27,0x3050340b018dc5c27,0x181414008c07246,0x1016021d0cc5c26,0x305c380a018cc5c27,0x1016031a0dc5c26,0x14141b010c06a46,0x102c0a010c06a46,0xc0a000c06a65,0x80c008f49c45,0x1018180e8845c46,0x18181c018dc5c46,0x80d010dc9c45,0x1018140e8845c46,0x30603a12068045c47,0x141a13010dc5c46,0x1c181a008cc5c46,0x1c300c008cc5c46,0x80c010cc9c45,0xc0c0e8845c65,0x1c301d058045c66,0xe0b010dc5c65,0x1c281d058045c66,0x183013060045c66,0xe0b010cc5c65,0x1c221d058045c66,0x182e11060045c66,0x1c2013060045c66,0xe0c008c05c65,0x7000ac7484,0x818008a87a65,0xc031b8a87a45,0xa021d0ac7245,0x14041c0102c7266,0xc17000ac7265,0x813010a87a65,0x142619010a87a46,0x18261c118e05426,0x14261d000b07246,0xc12010ac7265,0x802198a87a45,0x18301c118cc5426,0x1c023d098e05426,0x8021a0ac7245,0xc021e0a86a45,0x18301a008a86a46,0x8021b8a86a45,0x18041c010286a66,0xc17010a86a65,0xc14008a86a65,0xe11008a87a65,0x1c3201180287a46,0x181e1c118e05426,0x181e1d000b07246,0xc10000ac7265,0x1c2214008a87a46,0x384c320f000ec5827,0x284c3a0f000e45827,0x181e13000b07246,0x1c201a108d45426,0x20383416008d45827,0x1c22011c0cc5426,0x1c201a008a86a46,0x1c2018008a86a46,0xa10010a86a65,0xa03180a87a45,0x1c321a108c05426,0x18023b088e05426,0xe00180ac7245,0x1c2a1a108c05426,0x38643413008c05427,0x140233088e05426,0x1c023d080d45426,0x103001180d45426,0xa02180a86a45,0xc011e0a86245,0x142e1b010a86246,0xe011b8a86245,0x14261b010a86246,0x142e13010a86246,0xa02198a86245,0x18021c008286266,0xc17008a86265,0xa13010a86265,0xa10008a86265,0x80c008a87a65,0x1c320c008a87a46,0x141a1d108e05426,0x18181d000ac7246,0xc0a010ac7265,0x1c280d008a87a46,0x2054300c008f45427,0x2054360c008e05427,0x181414010ac7246,0x10161d110d45426,0x305c380d010d45427,0x101801198e05426,0x18181a008a86a46,0x18300c008a86a46,0xc0b010a86a65,0x10220c008a87a46,0x20641810008f45427,0x3844340b008e05427,0x141c0c010ac7246,0x3050220d008f45427,0x40884c3a18060045428,0x38442a0b008e05427,0x382c201b010d45427,0x2044300b010cc5427,0x141e0c010a86a46,0x10161d118c05426,0x305c380d018c05427,0x101601188e05426,0x284c360c018c05427,0x3860280b008c45427,0x101801180d45426,0x14161b010a86246,0x18300b008a86246,0x1c280b008a86246,0xc0b008a86265,0x101a0c008a87a46,0x1c321a110ac5426,0x18063a0c0ac5426,0xc00160ac7245,0x1c2a1a110ac5426,0x38643413010ac5427,0x102a021c0ac5426,0x380c3a030a0ac5427,0x1c30031a0ac5426,0x801160a86a45,0x1c221a110ac5426,0x38443a19010ac5427,0x1022021c0ac5426,0x38443415010ac5427,0x38502e10008b45427,0x142002198b45426,0x10043a088ac5426,0x183003188ac5426,0x142602180b45426,0x802158a86245,0x1c1a1b108b05426,0x3864340b008b05427,0x1016021b8b45426,0x2054340b008b05427,0x3854320b008b05427,0x181602198b45426,0x2044340b008b05427,0x2064220b008b05427,0x20442a0c010ac5427,0x101801180b45426,0x10063a060ac5426,0x180639060ac5426,0x100635060ac5426,0x100631060ac5426,0x141a03160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k2x1 : check [2,1,0] tails w2x1=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row2 (b : ℕ) (h:b ≤ 1) : ∀v∈tails,Evidence ([2,b,1-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k2x0
  · exact check_sound _ _ _ k2x1
private def w3x0 : List ℕ := [0x116836a3,0x1583aa3,0x95c7483,0x1158ba63,0x1174ac63,0x190e888ac64,0x181e80cac64,0x1960ac63,0x1483aa3,0x217098007485,0x120c884ba64,0x1501174ac44,0x150e888ac64,0x2a1d0c808ac65,0x130c888ac64,0x94c7483,0x1909084ba64,0x161a08cba44,0x151d888ac44,0x151e808ac64,0x1809084b264,0x948ba63,0x1900974a444,0x161d888aa44,0x22d054ac44,0x950b263,0x974a463,0x190e884a464,0x32180e804a465,0x195ca463,0x150e884a464,0x2a180e804a465,0x150c084a464,0x151e804a464,0x180a884a464,0x194ca463,0x1383aa3,0x217080007485,0xe0c884ba64,0x1001974ac44,0x110e888ac64,0x22190d808ac65,0x100c08cac64,0x210098007485,0x2c0f0900cba65,0x280e0c884ba45,0x22130d888ac45,0x2a110e808ac65,0x261908808ac65,0xe09084ba64,0x320e0a084ba45,0x2a2f0d0d84445,0x283c07004b245,0x1009084b264,0x1100974a444,0x581e1b0d008aa46,0x303d07800aa45,0x32885ca444,0x110e884a464,0x221d0c804a465,0x110c084a464,0x22150e804a465,0x2a1808804a465,0x110a884a464,0x93c7483,0xe1c804ba64,0x1917888ba44,0x101e08cac44,0x111e808ac64,0xf1b808b264,0x1207084ba64,0x581c1507008ba46,0x261b1c0c04045,0x50201c07004b246,0x1208084b264,0xe19888ba44,0x3c2c0e0d0d44446,0x263b0c8b84445,0x282e08004b245,0x111d084a444,0x44321a08004a446,0x64221808004a446,0x111e804a464,0x111c004a464,0x101a000aa64,0x938ba63,0x18009749c44,0x171e080a244,0x12e044ac44,0x940b263,0x14009749c44,0x301d190049c45,0x303a0a8049c45,0x1400944ac44,0x121d084a244,0x60281a0a8049c46,0x2e3409800a245,0x12d844a444,0x12b844a444,0x140aa63,0x9749c63,0x180e8849c64,0x181e8049c64,0x115c9c63,0x140e8849c64,0x301d0a0049c65,0x30140b8049c65,0x131e8089c64,0x180a0849c64,0x114c9c63,0x100e8849c64,0x30100e8049c65,0x18180049c64,0x28110e8049c65,0x3014080049c65,0x110a0849c64,0x101e8049c64,0x18080849c64,0x14088849c64,0x9409c63,0x1050007aa4,0x217058007485,0xa0c884ba64,0xd01174ac44,0xd0e888ac64,0x1a1d0c808ac65,0xb0c888ac64,0x213058007485,0x2c140500cba65,0x280a0c884ba45,0x1a150d888ac45,0x1a150e808ac65,0x301405004b265,0xa09084ba64,0x320a0a084ba45,0x14151e8d84445,0x283a05004b245,0xc0a084b264,0xd00974a444,0x18180e080aa45,0x303a05800aa45,0xd018dca445,0xd0e884a464,0x1a1d0c804a465,0xd0c084a464,0x1a150e804a465,0x321506004a465,0xc0a884a464,0x20b080007485,0x2c100500cba65,0x1c0c0c884ba45,0x1a110d888ac45,0x1a110e808ac65,0x301005004b265,0x240f0500cba65,0x581c140580cba46,0x442a0b0d0dc4046,0x4c1e1c05008b246,0x281005004b265,0x220a09084ba45,0x38320b0e0d44446,0x2c380e0a8e44446,0x181009084b245,0x1a110d084a445,0x44321b06004a446,0x1a110c084a445,0x1a110e804a465,0x321106004a465,0x201405800aa65,0xa07084ba64,0x300a07084ba45,0x161b188d84445,0x203a05004b245,0xa08084b264,0x181207084ba45,0x4c2e0a0e8b84446,0x2c261b070e44446,0x141408084b245,0x14131e8b84445,0x703c3617068544447,0x1613170e44445,0x203a05800aa45,0x40301105800aa46,0xc08080aa64,0xc009749c44,0x16170e080a245,0x2e3b06000a245,0xd0115c9c44,0x16130e080a245,0x5c261b06000a246,0x2e3506000a245,0x243a06004a245,0x14160a084a245,0xc010cc9c45,0xc0e8849c64,0x18180e8049c65,0xc0c0849c64,0x181d0a0049c65,0x2818068049c65,0xc0a0849c64,0x18100e8049c65,0x3010068049c65,0x2810068049c65,0xc080849c64,0x2000ac7484,0x1805084ba64,0x140d0b088ba45,0xd1d888ac44,0xd1e808ac64,0x181705004b265,0x240d05004ba65,0x321206084b645,0x241b1b8b04645,0x342a1a06000ae46,0x181206004b265,0x1315088ba44,0x28360d0ac4645,0x283a0b0ac4645,0xc19084b244,0xd1d084a444,0x34321a06004a446,0xd1c084a444,0xd1e804a464,0x1a1806804a465,0x280b06000aa65,0x1105084ba64,0x60220d05004b646,0x1c1b1b8b04645,0x34221a06000ae46,0x200a06004b265,0x44280a06004b646,0x602a100d0ac4046,0x5436110b8b04046,0x342a1106000ae46,0x24300d0ac4645,0x547617078304046,0x20121b0ac4645,0x30201a06800a646,0x30301006800a646,0x181005800aa65,0x140b07088ba45,0x301c170ac4645,0x60780e0782c4646,0x180a08084b245,0x281c170ac4645,0x503818070ac4646,0x2418170ac4645,0x283c070ac4645,0x3012170ac4645,0x181015800aa45,0xc1d0849c44,0x30301a068049c46,0x1818168049c45,0x30281a068049c46,0x303014068049c46,0x180d0a0849c45,0xc1e8049c64,0x1818068049c65,0x1814068049c65,0x1e0c05800a265,0x1a0c05800ba65,0x320c05084ba45,0x1a1b1b8a84445,0x30141a06004b246,0xa06084b264,0x280d05084ba45,0x5c2a0d0d8a84446,0x342a1b0b8a84446,0x183405004b245,0x1a131d8a84445,0x547617058284446,0x1a151b8a84445,0x30161c06000aa46,0x183805800aa45,0xb06080aa64,0x220c05084ba45,0x5c1a110d8a84446,0x3436110b8a84446,0x183005004b245,0x44260b0d8a84446,0xa8643a0f058284447,0x442a0b0b8a84446,0x547a0f058284446,0x54720f058284446,0x183005800aa45,0x1a1d178a84445,0x343a19078a84446,0x1619178a84445,0x342a1d078a84446,0x642a0b078a84446,0x1a15178a84445,0x30161c05800a246,0x163706000a245,0x163306000a245,0xc05880a264,0x1a0c05084ba45,0x320b1d8a84445,0x323a058a84445,0xc15880b244,0x2a0b1d8a84445,0x54321a058a84446,0x3233058a84445,0x2a3a058a84445,0x642a13058a84446,0xc15084aa44,0x220b1d8a84445,0x44321b058a84446,0x642218058a84446,0x54221a058a84446,0x54320e058a84446,0x2a2e058a84445,0x223a058a84445,0x44320e058a84446,0x54220e058a84446,0xb15088a244,0x1a0b1d8a84445,0x34321a058a84446,0x1a19158a84445,0x342a1a058a84446,0x343215058a84446,0x1a15158a84445,0x34221a058a84446,0x343211058a84446,0x342a11058a84446,0x1a11158a84445,0x1a3a058a84445,0x1a39058a84445,0x1a35058a84445,0x1a31058a84445,0x1a03160ac5426]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k3x0 : check [3,0,0] tails w3x0=true := by
  apply assemble _ _ _ 24 14 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row3 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([3,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k3x0
theorem coverage : Coverage 3 7 := by
  intro a ha
  interval_cases a
  · exact row0
  · exact row1
  · exact row2
  · exact row3
end ToroidalSide52Packing.Fast.P3T7

namespace ToroidalSide52Packing.Fast.P0T8
private def tails := parts 5 8
private def w0x0 : List ℕ := [0x0,0xb86c34a3,0x587aa2,0x5cb482,0x68ee62,0xb870b263,0xe8e06c63,0x1d0c8606c64,0x60ec62,0x986c34a3,0xc85438a3,0xb8cc3483,0x180a05c7664,0xa868ac63,0x140b8707264,0x130d8587064,0xa860ac63,0x487aa2,0x130b04c3484,0xb8d47463,0x150a074ac44,0xe8d46c63,0x180e8546c64,0xa8e06c63,0x4cb482,0x17090547464,0x180b070aa44,0xd0dcaa43,0x1d0a0546c64,0xc054ac63,0x68e662,0xc070a663,0xd8e46863,0x1a0b0606664,0xc85ca463,0x9070aa63,0x190986c6864,0x130d8646864,0xa058aa63,0xe8cc6463,0x1d0c84c6464,0x180b84c6464,0x150e84c6464,0xc04ca463,0x4ce462,0x786c34a3,0xc84438a3,0xb8bc3483,0x7860b663,0x8874ac63,0x17080707264,0xf0d8587064,0x8860ac63,0xa84438a3,0x170a83c3484,0x10098587464,0x1009870b244,0x130706c7064,0x321a090382e65,0x12070646e64,0x98bc3483,0x17078547464,0xf0c8d07a44,0xf0e0d07244,0x110d0486e64,0x110c8486e64,0x10098487664,0x170886ca444,0x110e8dc6444,0x100d054ac44,0x8848ae63,0x886ca463,0x16080706a64,0x100e0586a64,0x885ca463,0x10090706a64,0x1e1b0c84c2865,0x100a0586a64,0x1b0884c6864,0x190704c6864,0x884ca463,0x387aa2,0x78dc3483,0x160c8407464,0x88f4ac43,0xe8c46c63,0x180e8446c64,0xc0c46c63,0x130803c3484,0x16098407464,0x150b0c07444,0x150e8c06c44,0x1d0a0446c64,0x18098446c64,0x98c07463,0x19090bc7a44,0x5034150d85c5c26,0x281d098446c45,0x14098446c64,0x1107874a444,0x170e8c46444,0x2e1b0b8446445,0x80d4ac43,0xe8c46463,0x170e8446464,0xb8c46463,0x130e8446464,0x17098446464,0x88cc6463,0x3cb482,0xc03cb463,0xb0f0a243,0x2e1c0d8586245,0x100e8446c64,0xb844ac63,0x13078407464,0x170a0749c44,0x150d8d86044,0x130d8609c44,0xa840ac63,0x1309070a244,0x160d8d46044,0x241b098646045,0x1409858a244,0xe0cca243,0x170d848a244,0xb8c8a243,0x1d078446464,0xb844a463,0x9844a463,0x68de62,0xc0689e63,0xd8e46063,0x190d0605e64,0x5cdc62,0xa0749e63,0x17098745c64,0x1d0a05c5c64,0xa0649e63,0xd8d46063,0x160d8546064,0x12098646064,0x1a0a8505e64,0xc8509e63,0xa04c9c63,0x7870a263,0x190706c6064,0xe0d8646064,0x8058a263,0x150706c6064,0x321b0a8382065,0xe098646064,0xe0d8546064,0x16070546064,0x7848a263,0xe8c05c63,0x170e8405c64,0xb8c05c63,0x130e8405c64,0x17098405c64,0x98c05c63,0x1d078405c64,0xb8409c63,0x98409c63,0x40dc62,0x586c34a3,0xc83438a3,0x585c7483,0x5060b663,0x6074ac63,0x17058707264,0xb0d8587064,0x6860ac63,0xa83438a3,0xb0b84c3484,0x130505c7464,0x1506074ac44,0x130506c7064,0x34150c8282e65,0x12060646e64,0x584c7483,0x170504c7464,0x320b0b0487a45,0xb0e0d07244,0xd0d0486e64,0x19068486e64,0x5850b663,0x1905874a444,0xd0e8dc6444,0xc0d054ac44,0x6848ae63,0x5874a463,0x18050706a64,0xc0e0586a64,0x685ca463,0x14050706a64,0x321b0a82c2865,0x14060586a64,0xd0d84c6864,0x160684c6864,0x684ca463,0x883438a3,0xb0b83c3484,0xe0585c7464,0x1106074ac44,0xf0506c7064,0x221a0c8282e65,0x11050646e64,0xb0983c3484,0x2e10098283465,0x2a10050587a45,0x2213060746c45,0x2a1d088302c65,0x3015088302c65,0x100504c7464,0x2e11050487a45,0x1e0c0d8e46825,0x1e1b060507245,0x11060546c64,0x1105874a444,0x2e0d088746445,0x221a0585c6445,0x1006054ac44,0x110586c6864,0x34100c0282665,0xf058646864,0x34100a0282665,0x30110a0282665,0xe060486664,0x583c7483,0x180583c7464,0xa0b8b87a44,0xb0e0c07244,0xd0d0386e64,0x18050386e64,0x130603c7464,0x3013050387a45,0x260c0e0c46c25,0x281d058446c45,0x13060446c64,0x260c090387a45,0x2e0c0d8c46425,0x1a1d070dc6425,0x1613090407245,0xa0e0c06a44,0x2e1c068446445,0xa0b0c06a44,0xc0d0386664,0x18060386664,0x14060386664,0x5040b663,0x18058749c44,0xc0e8dc5c44,0xb0e044ac44,0x6838ae63,0x14058749c44,0x2817058745c45,0x281d0685c5c45,0x1405844ac44,0xc0e8cc5c44,0x2e1d050486245,0x18140a85c5c45,0xb0d844a444,0x1705844a444,0x6038a663,0x58749c63,0x17050706264,0xb0e0586264,0x605c9c63,0x13050706264,0x2a1b0c8282065,0x12058586264,0xb0e0486264,0x16058486264,0x604c9c63,0xf050706264,0x36110c8282065,0x10050586264,0x36110a8282065,0x1c150c8282065,0xf058486264,0xd0d8386064,0x16068386064,0x15050386064,0x58409c63,0x287aa2,0x58dc3483,0xb0505c7464,0xc05870b244,0xe8b06c63,0x190d0286e64,0xc8b06c63,0x58cc3483,0x2e150502c3465,0x130c0a87a44,0x150d8b06c44,0x150e8306c64,0x190a8306c64,0xb0504c7464,0x190a0ac7444,0x2c190d8cc5825,0x2a1b0a8306c45,0xa8b06c63,0xc05070aa44,0x180d0ac6444,0x321a0c02c6445,0x68c8ae43,0xe8ac6463,0x1d0c82c6464,0xc0ac6463,0x140d0286664,0x140c0286664,0xa8ac6463,0x58bc3483,0x2e110502c3465,0x110b8a87a44,0x110d8b06c44,0x110e8306c64,0x19088306c64,0x26100502c3465,0x3015078287a45,0x22130d8d85825,0x221b0a8306c45,0x110a8306c64,0x100a8a87a44,0x1c190d8cc5825,0x221b0b0cc5825,0x10090ac7244,0x110d0ac6444,0x321d0882c6445,0x110c0ac6444,0x110e82c6464,0x180882c6464,0x150882c6464,0xc0583c7464,0x18070ac7444,0x1b1b8b85824,0x221d078306c45,0x88b06c63,0x12088ac7444,0x32130e8c05425,0x2a1a0b8c05425,0x13088b06c44,0x131d8b85824,0x2e1b0a8b85825,0x2e160a8b85825,0x221a0882c6445,0x22180882c6445,0x88ac6463,0xb05070a244,0x180d0ac5c44,0x301a0c02c5c45,0xd06038ae44,0x140d0ac5c44,0x281d0c02c5c45,0x30140c02c5c45,0x281a0a82c5c45,0x180a0ac5c44,0x60b8a643,0xe8ac5c63,0x180e82c5c64,0xc0ac5c63,0x1d0a02c5c64,0x140c02c5c64,0xa0ac5c63,0x110d0305e64,0x110c8305e64,0x15088305e64,0x80ac5c63,0x141a058283a65,0x180502c7464,0xd0b8a87a44,0xd0d8b06c44,0xd0d0286e64,0x18058306c64,0x120682c7464,0x30150502c7445,0x2a0b0d8d85825,0x241a0602c7245,0x15068306c64,0xc098a87a44,0x2c0d0d8cc5825,0x1a1a0b0cc5825,0xc0a0ac7244,0xd0d0ac6444,0x301a0682c6445,0xd0c0ac6444,0xc0d0286664,0x18060286664,0x150682c6464,0x110502c7464,0x32100502c7445,0x220b0d8d85825,0x201a0502c7245,0x11068306c64,0x22140502c7445,0x543010058745426,0x403a150685c5426,0x2a0f068306c45,0x1c0d0d8cc5825,0x4436160504c5826,0x220a0b0cc5825,0x201c060286a45,0x300f060286a45,0x110682c6464,0xd080a87a44,0x2e0d0d8b85825,0x161b0c8b85825,0xa080ac7244,0x260d0d8b85825,0x543616058385826,0x260b0c8b85825,0x161b0a8b85825,0x320b098b85825,0xc080a86a44,0xc0d0ac5c44,0x301a0602c5c45,0xc0c0ac5c44,0x281a0682c5c45,0x30150602c5c45,0xd0a0ac5c44,0xd0d0305e64,0x19068305e64,0x15050305e64,0x110602c5c64,0xc0502c7464,0x320c0502c7445,0x1b1b8a85824,0x161b068306c45,0x68b06c63,0x2a0c0502c7445,0x2a180d0ac5425,0x2a1b0b8a85825,0x13068b06c44,0x131d8a85824,0x321d098a85825,0x151b8a85824,0x181a0682c6445,0x18068ac6444,0x68ac6463,0x220c0502c7445,0x30110d0ac5425,0x36110b8a85825,0xf068b06c44,0x2a100d0ac5425,0x603a140882c5426,0x22150c0ac5425,0x221b098a85825,0x4c3211098285826,0x10068ac6444,0x1d178a85824,0x3a19078a85825,0x19178a85824,0x2a1d078a85825,0x3215078a85825,0x15178a85824,0x181a0602c5c45,0x19060ac5c44,0x15060ac5c44,0x60ac5c63,0x1a0c0502c7445,0x300c0d0ac5425,0x1a1a0c0ac5425,0xb068b06c44,0x2a0c0d0ac5425,0x5434180602c5426,0x2a0c0c0ac5425,0x1a1d0a0ac5425,0x300d0a0ac5425,0xc068ac6444,0x220c0d0ac5425,0x643a110602c5426,0x220c0c0ac5425,0x5434110602c5426,0x5430110602c5426,0x220d0a0ac5425,0x181a088ac5425,0x300d088ac5425,0x280d088ac5425,0xd060ac5c44,0xc1d0ac5424,0x321a060ac5425,0x19160ac5424,0x2a1a060ac5425,0x3215060ac5425,0x15160ac5424,0x221a060ac5425,0x3211060ac5425,0x2a11060ac5425,0x11160ac5424,0x1a1a060ac5425,0x320d060ac5425,0x2a0d060ac5425,0x220d060ac5425,0xd160ac5424]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem k0x0 : check [0,0,0] tails w0x0=true := by
  apply assemble _ _ _ 24 21 (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide +kernel
private theorem row0 (b : ℕ) (h:b ≤ 0) : ∀v∈tails,Evidence ([0,b,0-b]++v) := by
  interval_cases b
  · exact check_sound _ _ _ k0x0
theorem coverage : Coverage 0 8 := by
  intro a ha
  interval_cases a
  · exact row0
end ToroidalSide52Packing.Fast.P0T8

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro R P T dis cases pairs triples
  rcases cases with ⟨pc,tc⟩|⟨pc,tc⟩|⟨pc,tc⟩
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P5T6.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P3T7.coverage R P T dis pc tc pairs triples
  · exact ToroidalSide52Packing.place_of_coverage ToroidalSide52Layers.rainbow_eight
      ToroidalSide52Packing.Fast.P0T8.coverage R P T dis pc tc pairs triples
