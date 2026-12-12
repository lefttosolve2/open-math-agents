import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Construct disjoint translates of fifteen pairs and two triples on the 54-cycle.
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

namespace ToroidalSide54Lane
open Finset
abbrev K := Fin 54
abbrev L := Fin 3
abbrev F := Fin 18
def lane (x:K) : L := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
def site (x:K) : F := ⟨x.val/3,by have:=x.isLt;omega⟩
def make (r:L) (v:F) : K := ⟨r.val+3*v.val,by have:=r.isLt;have:=v.isLt;omega⟩
def spin (v:F) : K := make 0 v

theorem make_lane_site : ∀x:K,make (lane x) (site x)=x := by decide +kernel
theorem lane_make : ∀(r:L)(x:F),lane (make r x)=r := by decide +kernel
theorem site_make : ∀(r:L)(x:F),site (make r x)=x := by decide +kernel
theorem lane_spin : ∀(x:K)(t:F),lane (x+spin t)=lane x := by decide +kernel
theorem site_spin : ∀(x:K)(t:F),site (x+spin t)=site x+t := by decide +kernel
theorem make_spin : ∀(r:L)(x t:F),make r x+spin t=make r (x+t) := by decide +kernel
theorem lane_add : ∀x y:K,lane (x+y)=lane x+lane y := by decide +kernel
theorem same {x y:K} (r:lane x=lane y) (v:site x=site y) : x=y := by
  rw [←make_lane_site x,←make_lane_site y,r,v]

def slice (O:Finset K) (r:L) : Finset F := (O.filter (fun x=> lane x=r)).image site
theorem mem_slice {O:Finset K} {r:L} {v:F} : v∈slice O r ↔ make r v∈O := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩:=mem_image.mp h
    obtain ⟨ho,eq⟩:=mem_filter.mp hx
    simpa [←eq,←e,make_lane_site] using ho
  · intro h
    exact mem_image.mpr ⟨make r v,mem_filter.mpr ⟨h,lane_make ..⟩,site_make ..⟩

theorem slice_card (O:Finset K) (r:L) : (slice O r).card=(O.filter (fun x=> lane x=r)).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  exact same ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

theorem member_slice {O:Finset K} {x:K} (mem:x∈O) : site x∈slice O (lane x) := by
  rw [mem_slice,make_lane_site];exact mem
end ToroidalSide54Lane

namespace ToroidalSide54OneSchedule
structure Step where
  a : Fin 3
  b : Fin 3
  k : ℕ

def pattern (t r : Fin 3) : ℕ :=
  if t=0 then (if r=0 then 3 else 0)
  else if t=1 then (if r=0 then 2 else if r=1 then 1 else 0)
  else 1

def pure_room (k b : ℕ) : Prop :=
  (b ≤ 1 ∧ k ≤ 7) ∨ (b=2 ∧ k ≤ 5) ∨ (b=3 ∧ k ≤ 4) ∨ 2*(b+2*(k-1)) < 18

def cross_room (k a b : ℕ) : Prop :=
  (a=0 ∧ k+b < 18) ∨ (b=0 ∧ k+a < 18) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 16) ∨
    a+b+2*(k-1) < 18

instance (k b : ℕ) : Decidable (pure_room k b) := by unfold pure_room; infer_instance
instance (k a b : ℕ) : Decidable (cross_room k a b) := by unfold cross_room; infer_instance

def advance (o : Fin 3 → ℕ) (s : Step) (r : Fin 3) : ℕ :=
  o r + (if r=s.a then s.k else 0) + (if r=s.b then s.k else 0)

def run (occ : Fin 3 → ℕ) (p c : ℕ) : List Step → Bool
  | [] => decide (p=0 ∧ c=0)
  | s::rest =>
    if s.a=s.b then
      decide (0 < s.k ∧ s.k ≤ p ∧ pure_room s.k (occ s.a)) &&
        run (advance occ s) (p-s.k) c rest
    else
      decide (s.a < s.b ∧ 0 < s.k ∧ s.k ≤ c ∧ cross_room s.k (occ s.a) (occ s.b)) &&
        run (advance occ s) p (c-s.k) rest

def plan (t : Fin 3) (c : Fin 17) : List Step :=
  match t.val,c.val with
  | 0,0 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,3⟩]
  | 0,1 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 0,2 => [⟨1,1,7⟩,⟨2,2,6⟩,⟨0,2,2⟩,⟨0,0,2⟩]
  | 0,3 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,2,3⟩,⟨0,0,2⟩]
  | 0,4 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,4⟩,⟨2,2,2⟩]
  | 0,5 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,5⟩,⟨2,2,1⟩]
  | 0,6 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,6⟩]
  | 0,7 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,7⟩]
  | 0,8 => [⟨1,1,7⟩,⟨1,2,3⟩,⟨0,2,5⟩,⟨0,0,1⟩,⟨2,2,1⟩]
  | 0,9 => [⟨0,1,8⟩,⟨0,2,1⟩,⟨2,2,7⟩,⟨1,1,1⟩]
  | 0,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 0,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 0,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 0,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 0,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 0,15 => [⟨1,2,15⟩,⟨0,0,2⟩]
  | 0,16 => [⟨1,2,16⟩,⟨0,0,1⟩]
  | 1,0 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,3⟩]
  | 1,1 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 1,2 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 1,3 => [⟨1,1,7⟩,⟨2,2,6⟩,⟨0,1,1⟩,⟨0,2,2⟩,⟨0,0,1⟩]
  | 1,4 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 1,5 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,5⟩]
  | 1,6 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,6⟩]
  | 1,7 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,7⟩]
  | 1,8 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,8⟩]
  | 1,9 => [⟨1,1,7⟩,⟨0,0,1⟩,⟨0,2,9⟩]
  | 1,10 => [⟨0,2,10⟩,⟨1,1,7⟩]
  | 1,11 => [⟨0,2,11⟩,⟨1,1,6⟩]
  | 1,12 => [⟨0,2,12⟩,⟨1,1,5⟩]
  | 1,13 => [⟨0,2,13⟩,⟨1,1,4⟩]
  | 1,14 => [⟨0,2,14⟩,⟨1,1,3⟩]
  | 1,15 => [⟨0,2,15⟩,⟨1,1,2⟩]
  | 1,16 => [⟨1,2,16⟩,⟨0,0,1⟩]
  | 2,0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,3⟩]
  | 2,1 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 2,2 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 2,3 => [⟨0,0,7⟩,⟨1,1,6⟩,⟨0,2,1⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 2,4 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 2,5 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 2,6 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨0,2,1⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 2,7 => [⟨0,0,7⟩,⟨1,1,2⟩,⟨0,2,1⟩,⟨1,2,6⟩,⟨2,2,1⟩]
  | 2,8 => [⟨0,0,7⟩,⟨0,1,1⟩,⟨1,2,6⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 2,9 => [⟨0,0,6⟩,⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 2,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 2,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 2,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 2,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 2,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 2,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 2,16 => [⟨0,1,16⟩,⟨2,2,1⟩]
  | _,_ => []

theorem plan_ok : ∀(t : Fin 3) (c : Fin 17), run (pattern t) (17-c.val) c.val (plan t c)=true := by
  decide +kernel

private def labelled (t : Fin 10) (r : Fin 3) : ℕ :=
  match t.val,r.val with
  | 0,2 => 3
  | 1,1 => 1
  | 1,2 => 2
  | 2,1 => 2
  | 2,2 => 1
  | 3,1 => 3
  | 4,0 => 1
  | 4,2 => 2
  | 5,0 => 1
  | 5,1 => 1
  | 5,2 => 1
  | 6,0 => 1
  | 6,1 => 2
  | 7,0 => 2
  | 7,2 => 1
  | 8,0 => 2
  | 8,1 => 1
  | 9,0 => 3
  | _,_ => 0

private def labelledPlan (t : Fin 10) (c : Fin 18) : List Step :=
  match t.val,c.val with
  | 0,0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,3⟩]
  | 0,1 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 0,2 => [⟨0,0,7⟩,⟨1,1,6⟩,⟨1,2,2⟩,⟨2,2,2⟩]
  | 0,3 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 0,4 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨1,2,4⟩,⟨1,1,2⟩]
  | 0,5 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨1,2,5⟩,⟨1,1,1⟩]
  | 0,6 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨1,2,6⟩]
  | 0,7 => [⟨0,0,7⟩,⟨0,1,3⟩,⟨1,2,3⟩,⟨1,1,2⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 0,8 => [⟨0,0,7⟩,⟨0,1,3⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 0,9 => [⟨0,2,8⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,7⟩]
  | 0,10 => [⟨0,2,10⟩,⟨1,1,7⟩]
  | 0,11 => [⟨0,2,11⟩,⟨1,1,6⟩]
  | 0,12 => [⟨0,2,12⟩,⟨1,1,5⟩]
  | 0,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 0,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 0,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 0,16 => [⟨0,1,16⟩,⟨2,2,1⟩]
  | 0,17 => [⟨0,1,17⟩]
  | 1,0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,3⟩]
  | 1,1 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 1,2 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨1,2,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 1,3 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 1,4 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 1,5 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨0,1,2⟩,⟨1,2,3⟩,⟨1,1,1⟩]
  | 1,6 => [⟨0,0,7⟩,⟨2,2,3⟩,⟨0,1,2⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 1,7 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,2,4⟩,⟨2,2,2⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 1,8 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 1,9 => [⟨1,1,7⟩,⟨1,2,1⟩,⟨0,2,8⟩,⟨0,0,1⟩]
  | 1,10 => [⟨0,2,10⟩,⟨1,1,7⟩]
  | 1,11 => [⟨0,2,11⟩,⟨1,1,6⟩]
  | 1,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 1,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 1,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 1,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 1,16 => [⟨0,1,16⟩,⟨2,2,1⟩]
  | 1,17 => [⟨0,2,1⟩,⟨0,1,16⟩]
  | 2,0 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨1,1,3⟩]
  | 2,1 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨1,1,2⟩]
  | 2,2 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨1,2,1⟩,⟨0,1,1⟩,⟨1,1,1⟩]
  | 2,3 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 2,4 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨0,2,2⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 2,5 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 2,6 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨0,2,2⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 2,7 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨1,2,4⟩,⟨1,1,2⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 2,8 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨1,2,5⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 2,9 => [⟨2,2,7⟩,⟨1,1,1⟩,⟨0,1,9⟩]
  | 2,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 2,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 2,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 2,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 2,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 2,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 2,16 => [⟨0,2,16⟩,⟨1,1,1⟩]
  | 2,17 => [⟨0,1,1⟩,⟨0,2,16⟩]
  | 3,0 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨1,1,3⟩]
  | 3,1 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨1,1,2⟩]
  | 3,2 => [⟨0,0,7⟩,⟨2,2,6⟩,⟨1,2,2⟩,⟨1,1,2⟩]
  | 3,3 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,2,3⟩,⟨1,1,2⟩]
  | 3,4 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,4⟩,⟨2,2,2⟩]
  | 3,5 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 3,6 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,6⟩]
  | 3,7 => [⟨0,0,7⟩,⟨0,2,3⟩,⟨1,2,3⟩,⟨1,1,2⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 3,8 => [⟨0,0,7⟩,⟨0,2,3⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 3,9 => [⟨0,1,8⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,7⟩]
  | 3,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 3,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 3,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 3,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 3,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 3,15 => [⟨0,2,15⟩,⟨1,1,2⟩]
  | 3,16 => [⟨0,2,16⟩,⟨1,1,1⟩]
  | 3,17 => [⟨0,2,17⟩]
  | 4,0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,3⟩]
  | 4,1 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 4,2 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 4,3 => [⟨0,0,7⟩,⟨1,1,6⟩,⟨0,2,1⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 4,4 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 4,5 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,2,5⟩]
  | 4,6 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨2,2,2⟩,⟨1,2,2⟩,⟨1,1,2⟩]
  | 4,7 => [⟨0,0,7⟩,⟨2,2,3⟩,⟨1,2,7⟩]
  | 4,8 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,2,6⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 4,9 => [⟨0,0,7⟩,⟨0,2,1⟩,⟨1,2,8⟩,⟨1,1,1⟩]
  | 4,10 => [⟨1,2,10⟩,⟨0,0,7⟩]
  | 4,11 => [⟨1,2,11⟩,⟨0,0,6⟩]
  | 4,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 4,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 4,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 4,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 4,16 => [⟨0,1,16⟩,⟨2,2,1⟩]
  | 4,17 => [⟨1,2,1⟩,⟨0,1,16⟩]
  | 5,0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,3⟩]
  | 5,1 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 5,2 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 5,3 => [⟨0,0,7⟩,⟨1,1,6⟩,⟨0,2,1⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 5,4 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 5,5 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 5,6 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨0,2,1⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 5,7 => [⟨0,0,7⟩,⟨1,1,2⟩,⟨0,2,1⟩,⟨1,2,6⟩,⟨2,2,1⟩]
  | 5,8 => [⟨0,0,7⟩,⟨0,1,1⟩,⟨1,2,6⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 5,9 => [⟨0,0,6⟩,⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 5,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 5,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 5,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 5,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 5,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 5,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 5,16 => [⟨0,1,16⟩,⟨2,2,1⟩]
  | 6,0 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨1,1,3⟩]
  | 6,1 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨1,1,2⟩]
  | 6,2 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 6,3 => [⟨0,0,7⟩,⟨2,2,6⟩,⟨0,1,1⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 6,4 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 6,5 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,5⟩]
  | 6,6 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,6⟩]
  | 6,7 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨1,2,7⟩]
  | 6,8 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨1,2,6⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 6,9 => [⟨0,0,7⟩,⟨0,1,1⟩,⟨1,2,8⟩,⟨2,2,1⟩]
  | 6,10 => [⟨1,2,10⟩,⟨0,0,7⟩]
  | 6,11 => [⟨1,2,11⟩,⟨0,0,6⟩]
  | 6,12 => [⟨0,2,12⟩,⟨1,1,5⟩]
  | 6,13 => [⟨0,2,13⟩,⟨1,1,4⟩]
  | 6,14 => [⟨0,2,14⟩,⟨1,1,3⟩]
  | 6,15 => [⟨0,2,15⟩,⟨1,1,2⟩]
  | 6,16 => [⟨0,2,16⟩,⟨1,1,1⟩]
  | 6,17 => [⟨1,2,1⟩,⟨0,2,16⟩]
  | 7,0 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,3⟩]
  | 7,1 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 7,2 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 7,3 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,3⟩,⟨2,2,2⟩]
  | 7,4 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨1,2,2⟩,⟨0,2,2⟩,⟨2,2,1⟩]
  | 7,5 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨1,2,2⟩,⟨0,2,3⟩,⟨2,2,1⟩]
  | 7,6 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨1,2,2⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 7,7 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨1,2,2⟩,⟨0,2,5⟩,⟨2,2,1⟩]
  | 7,8 => [⟨1,1,7⟩,⟨1,2,2⟩,⟨0,2,5⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 7,9 => [⟨2,2,7⟩,⟨0,0,1⟩,⟨0,1,9⟩]
  | 7,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 7,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 7,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 7,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 7,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 7,15 => [⟨0,1,15⟩,⟨2,2,2⟩]
  | 7,16 => [⟨1,2,16⟩,⟨0,0,1⟩]
  | 7,17 => [⟨0,1,1⟩,⟨1,2,16⟩]
  | 8,0 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,3⟩]
  | 8,1 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 8,2 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 8,3 => [⟨1,1,7⟩,⟨2,2,6⟩,⟨0,1,1⟩,⟨0,2,2⟩,⟨0,0,1⟩]
  | 8,4 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 8,5 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,5⟩]
  | 8,6 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,6⟩]
  | 8,7 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,7⟩]
  | 8,8 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,8⟩]
  | 8,9 => [⟨1,1,7⟩,⟨0,0,1⟩,⟨0,2,9⟩]
  | 8,10 => [⟨0,2,10⟩,⟨1,1,7⟩]
  | 8,11 => [⟨0,2,11⟩,⟨1,1,6⟩]
  | 8,12 => [⟨0,2,12⟩,⟨1,1,5⟩]
  | 8,13 => [⟨0,2,13⟩,⟨1,1,4⟩]
  | 8,14 => [⟨0,2,14⟩,⟨1,1,3⟩]
  | 8,15 => [⟨0,2,15⟩,⟨1,1,2⟩]
  | 8,16 => [⟨1,2,16⟩,⟨0,0,1⟩]
  | 8,17 => [⟨0,2,1⟩,⟨1,2,16⟩]
  | 9,0 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,3⟩]
  | 9,1 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 9,2 => [⟨1,1,7⟩,⟨2,2,6⟩,⟨0,2,2⟩,⟨0,0,2⟩]
  | 9,3 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,2,3⟩,⟨0,0,2⟩]
  | 9,4 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,4⟩,⟨2,2,2⟩]
  | 9,5 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,5⟩,⟨2,2,1⟩]
  | 9,6 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,6⟩]
  | 9,7 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,7⟩]
  | 9,8 => [⟨1,1,7⟩,⟨1,2,3⟩,⟨0,2,5⟩,⟨0,0,1⟩,⟨2,2,1⟩]
  | 9,9 => [⟨0,1,8⟩,⟨0,2,1⟩,⟨2,2,7⟩,⟨1,1,1⟩]
  | 9,10 => [⟨0,1,10⟩,⟨2,2,7⟩]
  | 9,11 => [⟨0,1,11⟩,⟨2,2,6⟩]
  | 9,12 => [⟨0,1,12⟩,⟨2,2,5⟩]
  | 9,13 => [⟨0,1,13⟩,⟨2,2,4⟩]
  | 9,14 => [⟨0,1,14⟩,⟨2,2,3⟩]
  | 9,15 => [⟨1,2,15⟩,⟨0,0,2⟩]
  | 9,16 => [⟨1,2,16⟩,⟨0,0,1⟩]
  | 9,17 => [⟨1,2,17⟩]
  | _,_ => []

set_option maxRecDepth 5000 in
private theorem covers_label : ∀(b : Fin 3 → Fin 4), (∑i,(b i).val)=3 →
    ∃t : Fin 10, ∀r : Fin 3, labelled t r=(b r).val := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem labelled_ok : ∀(t : Fin 10) (c : Fin 18),
    ¬(c.val=17 ∧ labelled t=fun _=>1) →
    run (labelled t) (17-c.val) c.val (labelledPlan t c)=true := by decide +kernel

/-- Every labelled distribution of three marked sites is covered, except the
separately proved case of seventeen crossing pairs and one site in every lane. -/
theorem profile_ok (o : Fin 3 → ℕ) (mass : (∑i,o i)=3)
    (c : ℕ) (size : c ≤ 17) (other : ¬(c=17 ∧ o=fun _=>1)) :
    ∃steps,run o (17-c) c steps=true := by
  have small (i : Fin 3) : o i ≤ 3 := by
    rw [←mass]
    exact Finset.single_le_sum (fun j _=> Nat.zero_le (o j)) (Finset.mem_univ i)
  let b (i : Fin 3) : Fin 4 := ⟨o i,by have:=small i;omega⟩
  obtain ⟨t,ht⟩:=covers_label b mass
  have eq : labelled t=o := funext ht
  let k : Fin 18 := ⟨c,by omega⟩
  refine ⟨labelledPlan t k,?_⟩
  simpa only [eq] using labelled_ok t k (by simpa only [eq] using other)

end ToroidalSide54OneSchedule

namespace Toroidal54Execute
open Finset ToroidalSide54Lane ToroidalSide54OneSchedule ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def occ (O:Finset K) (r:L) := (slice O r).card
def increment (a b r:L) : ℕ := (if r=a then 1 else 0)+(if r=b then 1 else 0)

theorem grow (O:Finset K) (s:Finset I) (E:I→Finset K) (t:Step)
    (size:s.card=t.k) (away:∀i∈s,Disjoint O (E i))
    (apart:∀i∈s,∀j∈s,i≠j→Disjoint (E i) (E j))
    (count:∀i∈s,∀r,occ (E i) r=increment t.a t.b r) :
    occ (O∪s.biUnion E)=advance (occ O) t := by
  classical
  funext r
  let keep (B:Finset K):=B.filter (fun x=> lane x=r)
  have filtered : keep (O∪s.biUnion E)=keep O ∪ s.biUnion (fun i=> keep (E i)) := by
    ext x
    simp only [keep,mem_filter,mem_union,mem_biUnion]
    grind
  have one : Disjoint (keep O) (s.biUnion (fun i=> keep (E i))) := by
    refine disjoint_left.mpr ?_
    intro x old fresh
    obtain ⟨i,hi,inside⟩:=mem_biUnion.mp fresh
    exact disjoint_left.mp (away i hi) (mem_filter.mp old).1 (mem_filter.mp inside).1
  have two : (s:Set I).PairwiseDisjoint (fun i=> keep (E i)) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  have per (i) (hi:i∈s): (keep (E i)).card=increment t.a t.b r :=
    (slice_card (E i) r).symm.trans (count i hi r)
  change (slice (O∪s.biUnion E) r).card=_
  rw [slice_card]
  change (keep (O∪s.biUnion E)).card=_
  rw [filtered,card_union_of_disjoint one,card_biUnion two,sum_congr rfl per,sum_const,nsmul_eq_mul,size]
  have old : (keep O).card=occ O r := (slice_card O r).symm
  rw [old]
  simp only [Nat.cast_id]
  unfold increment advance
  by_cases a:r=t.a <;> by_cases b:r=t.b
  · simp only [if_pos a,if_pos b,Nat.mul_add,Nat.mul_one] <;> omega
  · simp only [if_pos a,if_neg b,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg a,if_pos b,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg a,if_neg b,Nat.mul_add,Nat.mul_zero] <;> omega

theorem mono_occ (E:Finset K) (a r:L) (size:E.card=2) (mono:∀x∈E,lane x=a) :
    occ E r=increment a a r := by
  unfold occ
  rw [slice_card]
  by_cases eq:r=a
  · subst r
    rw [filter_eq_self.mpr mono,size]
    simp [increment]
  · have empty : E.filter (fun x=> lane x=r)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx e
      exact eq (e.symm.trans (mono x hx))
    rw [empty];simp [increment,eq]

theorem cross_occ (a b r:L) (u v:F) (ne:a≠b) :
    occ {make a u,make b v} r=increment a b r := by
  have diff : make a u ≠ make b v := fun h=> ne (by simpa only [lane_make] using congrArg lane h)
  unfold occ
  rw [slice_card]
  by_cases e:r=a <;> by_cases f:r=b
  · exact False.elim (ne (e.symm.trans f))
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,ne,ne.symm]
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,ne,ne.symm]
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,Ne.symm e,Ne.symm f]

def Clear (R:I→Finset K) (s:Finset I) (old:Finset K) : Prop :=
  ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem glue (R : I→Finset K) (s t : Finset I) (old : Finset K) (h : I→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : Clear R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    Clear R (s∪t) old := by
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

end Toroidal54Execute

namespace ToroidalSide54Lane
open Finset
def pair (d:F) : Finset K := {make 0 0,make 1 d}

theorem cross_of_mod (A:Finset K) (h:Set.InjOn (fun x:K=> x.val%3) (A:Set K)) :
    Set.InjOn lane (A:Set K) := by
  intro x hx y hy eq
  exact h hx hy (congrArg Fin.val eq)

theorem make_inj (r s:L) (a b:F) : make r a=make s b ↔ r=s ∧ a=b := by
  constructor
  · intro h
    exact ⟨by simpa only [lane_make] using congrArg lane h,
      by simpa only [site_make] using congrArg site h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem plus_one_way : ∀x y:K,lane x≠lane y → lane (y-x)=1 ∨ lane (x-y)=1 := by
  decide +kernel

private theorem directed (x y:K) (h:lane (y-x)=1) :
    ({x,y}:Finset K)=(pair (site (y-x))).map (Equiv.addRight x).toEmbedding := by
  have dif : make 1 (site (y-x))=y-x := by rw [←h,make_lane_site]
  have zero : make 0 0=0 := by decide
  simp [pair,zero,dif,sub_add_cancel,Equiv.coe_addRight]

theorem cross_pair (A:Finset K) (card:A.card=2) (cross:Set.InjOn lane (A:Set K)) :
    ∃(d:F)(v:K),A=(pair d).map (Equiv.addRight v).toEmbedding := by
  classical
  obtain ⟨x,y,ne,rfl⟩:=card_eq_two.mp card
  have split:lane x≠lane y := fun e=> ne (cross (by simp) (by simp) e)
  rcases plus_one_way x y split with h|h
  · exact ⟨_,_,directed x y h⟩
  · exact ⟨_,_,(Finset.pair_comm x y).trans (directed y x h)⟩
end ToroidalSide54Lane

namespace ToroidalSide54Lane
open Finset ToroidalThreeHorizontal

def rainbow (u v w:F) : Finset K := {make 0 u,make 1 v,make 2 w}

theorem rainbow_coords (A:Finset K) (size:A.card=3) (cross:Set.InjOn lane (A:Set K)) :
    ∃u v w:F,A=rainbow u v w := by
  classical
  have covers : A.image lane=univ := eq_univ_of_card _ ((card_image_of_injOn cross).trans size)
  have hit (r:L) : ∃a:F,make r a∈A := by
    have mem:r∈A.image lane := covers ▸ mem_univ _
    obtain ⟨x,hx,e⟩:=mem_image.mp mem
    exact ⟨site x,by rw [←e,make_lane_site];exact hx⟩
  obtain ⟨u,hu⟩:=hit 0
  obtain ⟨v,hv⟩:=hit 1
  obtain ⟨w,hw⟩:=hit 2
  refine ⟨u,v,w,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro x hx
    rcases (show x=make 0 u ∨ x=make 1 v ∨ x=make 2 w by simpa only [rainbow,mem_insert,mem_singleton] using hx) with rfl|rfl|rfl <;> assumption
  · rw [size]
    simp [rainbow,make_inj,show (1:L)≠2 by decide,show (0:L)≠2 by decide,show (0:L)≠1 by decide]

theorem shift_shift54 (A:Finset K) (h k:K) : shift (shift A h) k=shift A (h+k) := by
  ext z
  constructor
  · rintro hz
    obtain ⟨y,hy,ey⟩:=mem_map.mp hz
    obtain ⟨x,hx,ex⟩:=mem_map.mp hy
    exact mem_map.mpr ⟨x,hx,show x+(h+k)=z by rw [←add_assoc,←show y=x+h from ex.symm];exact ey⟩
  · rintro hz
    obtain ⟨x,hx,ex⟩:=mem_map.mp hz
    exact mem_map.mpr ⟨x+h,mem_map.mpr ⟨x,hx,rfl⟩,show x+h+k=z by rw [add_assoc];exact ex⟩

private theorem move1 : ∀a:F,make 0 a-1=make 2 (a-1) ∧
    make 1 a-1=make 0 a ∧ make 2 a-1=make 1 a := by decide +kernel
private theorem move2 : ∀a:F,make 0 a-2=make 1 (a-1) ∧
    make 1 a-2=make 2 (a-1) ∧ make 2 a-2=make 0 a := by decide +kernel

theorem rotate_first (u v w:F) : shift (rainbow u v w) (-1)=rainbow v w (u-1) := by
  ext x
  simp only [shift,rainbow,map_insert,map_singleton,Function.Embedding.coeFn_mk,Equiv.coe_addRight,
    ←sub_eq_add_neg,(move1 u).1,(move1 v).2.1,(move1 w).2.2,mem_insert,mem_singleton]
  tauto

theorem rotate_second (u v w:F) : shift (rainbow u v w) (-2)=rainbow w (u-1) (v-1) := by
  ext x
  simp only [shift,rainbow,map_insert,map_singleton,Function.Embedding.coeFn_mk,Equiv.coe_addRight,
    ←sub_eq_add_neg,(move2 u).1,(move2 v).2.1,(move2 w).2.2,mem_insert,mem_singleton]
  tauto

theorem spin_rainbow (u v w b:F) :
    shift (rainbow u v w) (spin b)=rainbow (u+b) (v+b) (w+b) := by
  simp [shift,rainbow,Equiv.coe_addRight,make_spin]

theorem shift_pair0 (d a:F) : shift (pair d) (make 0 a)={make 0 a,make 1 (a+d)} := by
  change shift (pair d) (spin a)=_
  simp [shift,pair,Equiv.coe_addRight,make_spin,add_comm]

private theorem other : ∀(d a:F),make 1 d+make 1 a=make 2 (a+d) ∧
    make 1 d+make 2 a=make 0 (a+d+1) := by decide +kernel

theorem shift_pair1 (d a:F) : shift (pair d) (make 1 a)={make 1 a,make 2 (a+d)} := by
  simp [shift,pair,show make 0 0=0 by decide,Equiv.coe_addRight,(other d a).1]

theorem shift_pair2 (d a:F) : shift (pair d) (make 2 a)={make 2 a,make 0 (a+d+1)} := by
  simp [shift,pair,show make 0 0=0 by decide,Equiv.coe_addRight,(other d a).2]

end ToroidalSide54Lane

namespace ToroidalSide54Lane
open Finset ToroidalThreeHorizontal Toroidal54Execute

theorem mixed_of_two (A:Finset K) (size:A.card=3) (two:∃r,occ A r=2) :
    (¬Set.InjOn lane (A:Set K)) ∧ ¬∃r:L,∀x∈A,lane x=r := by
  obtain ⟨r,n⟩:=two
  rw [occ,slice_card] at n
  constructor
  · intro inj
    obtain ⟨x,y,ne,eq⟩:=card_eq_two.mp n
    have hx:x∈A.filter (fun z=> lane z=r):=eq ▸ mem_insert_self _ _
    have hy:y∈A.filter (fun z=> lane z=r):=eq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ne (inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  · rintro ⟨s,one⟩
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<(A.filter (fun z=> lane z=r)).card by omega)
    have eq:s=r:=(one _ (mem_filter.mp hx).1).symm.trans (mem_filter.mp hx).2
    rw [filter_eq_self.mpr (fun z hz=>(one z hz).trans eq),size] at n
    omega

private theorem sub_lane : ∀x y:K,lane (x-y)=lane x-lane y := by decide +kernel

/-- The single mark is at the start of one lane, and both other marks lie in lane two. -/
theorem mixed_coords (A:Finset K) (size:A.card=3) (bad:¬Set.InjOn lane (A:Set K))
    (nonmono:¬∃r:L,∀x∈A,lane x=r) :
    ∃(t:K)(k:L)(v w:F),k≠2 ∧ v≠w ∧ shift A t={make k 0,make 2 v,make 2 w} := by
  classical
  have dup:∃a∈A,∃b∈A,a≠b ∧ lane a=lane b := by
    by_contra! none
    apply bad
    intro x hx y hy e
    by_contra ne
    exact none x hx y hy ne e
  obtain ⟨a,ha,b,hb,ne,same⟩:=dup
  let B:Finset K:={a,b}
  have sub:B⊆A:=by
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact ha
    · exact mem_singleton.mp m ▸ hb
  have szB:B.card=2:=by simp [B,ne]
  have sz:(A\B).card=1:=by rw [card_sdiff_of_subset sub,size,szB]
  obtain ⟨c,eq⟩:=card_eq_one.mp sz
  have split : A={c,a,b} := by
    have e:=sdiff_union_of_subset sub
    rw [eq] at e
    simpa only [B,singleton_union] using e.symm
  have different:lane c≠lane a := by
    intro e
    apply nonmono
    refine ⟨lane a,?_⟩
    intro x hx
    rw [split,mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact e
    · rfl
    · exact same.symm
  let k:=lane c+(2-lane a)
  let t:=make k 0-c
  have off:k≠2 := by
    intro e
    apply different
    change lane c+(2-lane a)=2 at e
    exact sub_eq_zero.mp (by calc
      lane c-lane a = (lane c+(2-lane a))-2 := by abel
      _ = 0 := by rw [e,sub_self])
  have singleton:c+t=make k 0:=by dsimp [t];abel
  have da:lane (a+t)=2 := by
    rw [lane_add,show t=make k 0-c from rfl,sub_lane,lane_make]
    dsimp [k];abel
  have db:lane (b+t)=2 := by rw [lane_add,←same,←lane_add,da]
  have pa : a+t=make 2 (site (a+t)) := by rw [←da,make_lane_site]
  have pb : b+t=make 2 (site (b+t)) := by rw [←db,make_lane_site]
  have diff:site (a+t)≠site (b+t):=fun h=> ne (add_right_cancel (pa.trans ((congrArg (make 2) h).trans pb.symm)))
  refine ⟨t,k,_,_,off,diff,?_⟩
  rw [split]
  simp only [shift,map_insert,map_singleton,Equiv.toEmbedding_apply,Equiv.coe_addRight]
  exact congrArg₂ insert singleton (congrArg₂ insert pa (congrArg (fun z:K=>({z}:Finset K)) pb))

theorem spin_mixed (k:L) (v w b:F) :
    shift {make k 0,make 2 v,make 2 w} (spin b)={make k b,make 2 (v+b),make 2 (w+b)} := by
  simp [shift,Equiv.coe_addRight,make_spin]

end ToroidalSide54Lane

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

namespace ToroidalSide54TwoGeometry
open Finset ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalLinkedPairs

theorem lane_sum (A:Finset K) : (∑r,occ A r)=A.card := by
  simp only [occ,slice_card]
  simpa using sum_card_fiberwise_eq_card_filter A (univ:Finset L) lane

theorem mono_pair (A:Finset K) (size:A.card=2) (bad:¬Set.InjOn lane (A:Set K)) :
    ∃r:L,∀x∈A,lane x=r := by
  have small:(A.image lane).card ≤ 1 := by
    have h: (A.image lane).card < A.card := by
      apply lt_of_le_of_ne card_image_le
      intro e
      exact bad (card_image_iff.mp e)
    omega
  obtain ⟨r,sub⟩:=card_le_one_iff_subset_singleton.mp small
  exact ⟨r,fun x hx=> mem_singleton.mp (sub (mem_image_of_mem lane hx))⟩

theorem rainbow_occ (A:Finset K) (one:occ A=fun _=>1) : Set.InjOn lane (A:Set K) := by
  intro x hx y hy e
  have cnt:(A.filter (fun z=> lane z=lane x)).card ≤ 1:=by
    rw [←slice_card];exact (congrFun one (lane x)).le
  exact card_le_one.mp cnt x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,e.symm⟩)

private theorem translated (A:Finset K) (t:K) (r:L) : occ (shift A t) r=occ A (r-lane t) := by
  let B:=A.filter (fun x=> lane x=r-lane t)
  have eq : (shift A t).filter (fun x=> lane x=r)=shift B t := by
    ext x
    constructor
    · intro hx
      obtain ⟨src,e⟩:=mem_filter.mp hx
      obtain ⟨z,hz,eq⟩:=mem_map.mp src
      change z+t=x at eq
      apply mem_map.mpr
      refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,eq⟩
      apply eq_sub_iff_add_eq.mpr
      simpa only [←lane_add,eq] using e
    · intro hx
      obtain ⟨z,hz,eq⟩:=mem_map.mp hx
      obtain ⟨mem,e⟩:=mem_filter.mp hz
      change z+t=x at eq
      exact mem_filter.mpr ⟨mem_map.mpr ⟨z,mem,eq⟩,by rw [←eq,lane_add,e,sub_add_cancel]⟩
  simp only [occ,slice_card]
  rw [eq]
  exact card_map _

theorem sum_occ (A B:Finset K) (sep:Disjoint A B) (r:L) :
    occ (A∪B) r=occ A r+occ B r := by
  simp only [occ,slice_card,filter_union]
  exact card_union_of_disjoint (sep.mono (filter_subset ..) (filter_subset ..))

/-- Prescribing the relative lane rotation rules out at most nine of eighteen translations. -/
theorem place (A B:Finset K) (ha:A.card=3) (hb:B.card=3) (e:L) :
    ∃t:K,Disjoint A (shift B t) ∧ occ (A∪shift B t)=(fun r=> occ A r+occ B (r-e)) := by
  let cand:Finset K:=(univ:Finset F).image (make e)
  have cnt:cand.card=18 := by
    rw [card_image_of_injOn];rfl
    intro x hx y hy eq
    simpa only [site_make] using congrArg site eq
  have ban:=diff_le A B
  rw [ha,hb] at ban
  obtain ⟨t,ht,free⟩:=exists_mem_notMem_of_card_lt_card
    (show (ToroidalSide35Difference.diff A B).card < cand.card by omega)
  have apart:=avoid free
  obtain ⟨x,_,eq⟩:=mem_image.mp ht
  have rot:lane t=e:=by rw [←eq,lane_make]
  exact ⟨t,apart,funext (fun r=> by rw [sum_occ _ _ apart,translated,rot])⟩
end ToroidalSide54TwoGeometry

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

namespace ToroidalPairDegree
open Finset

private theorem fiber_one {I V : Type*} [DecidableEq V]
    (s : Finset I) (x : I → V) (one : Set.InjOn x (s : Set I)) (r : V) :
    (s.filter (fun i=> x i=r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨sa,ea⟩:=mem_filter.mp ha
  obtain ⟨sb,eb⟩:=mem_filter.mp hb
  exact one sa sb (ea.trans eb.symm)

private theorem deg_bound {I V : Type*} [DecidableEq I] [DecidableEq V]
    (s : Finset I) (x y : I → V) (r : V) :
    deg s x y r ≤ (s.filter (fun i=> x i=r)).card+(s.filter (fun i=> y i=r)).card := by
  apply le_trans (card_le_card (t:=(s.filter (fun i=> x i=r)) ∪ (s.filter (fun i=> y i=r))) ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨js,lo|hi⟩:=mem_filter.mp hj
  · exact mem_union_left _ (mem_filter.mpr ⟨js,lo⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨js,hi⟩)

/-- Place at most m prescribed differences on the quotient cycle of size m.
All vertices have degree at most two, apart from a single possible degree-three
vertex. A loop contributes one to its vertex degree. -/
theorem orient {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
    (s : Finset I) (d : I → Fin m) (size : s.card ≤ m) :
    ∃x : I → Fin m, ∃q : Fin m, deg s x (fun i=> x i+d i) q ≤ 3 ∧
      ∀r,r≠q → deg s x (fun i=> x i+d i) r ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨fun _=>0,0,by simp [deg],by simp [deg]⟩
  let t:=s.erase i
  have lt : t.card < m := lt_of_lt_of_le (card_lt_card (erase_ssubset hi)) size
  obtain ⟨x,xi,yi⟩ := ToroidalCrossLayer.prescribed t d (by simpa using lt)
  have room : (t.image x).card < (univ : Finset (Fin m)).card := by
    simpa only [card_univ,Fintype.card_fin] using card_image_le.trans_lt lt
  obtain ⟨v,_,free⟩:=exists_mem_notMem_of_card_lt_card room
  let X:=Function.update x i v
  let Y (j : I) := X j+d j
  let q:=Y i
  have unchanged (j : I) (away:j≠i) : X j=x j := Function.update_of_ne away ..
  have apart (j : I) (hs:j∈s) (away:j≠i) : X j≠v := by
    rw [unchanged j away]
    exact fun e=> free (e ▸ mem_image_of_mem x (mem_erase.mpr ⟨away,hs⟩))
  have xi' : Set.InjOn X (s : Set I) := by
    intro a sa b sb eq
    by_cases ea:a=i  <;> by_cases eb:b=i
    · exact ea.trans eb.symm
    · subst a; exact (apart b sb eb (by simpa [X] using eq.symm)).elim
    · subst b; exact (apart a sa ea (by simpa [X] using eq)).elim
    · exact xi (mem_erase.mpr ⟨ea,sa⟩) (mem_erase.mpr ⟨eb,sb⟩)
        (by simpa only [unchanged a ea,unchanged b eb] using eq)
  let F (r : Fin m) := t.filter (fun j=> x j+d j=r)
  have one (r : Fin m) : (F r).card ≤ 1 := fiber_one t (fun j=> x j+d j) yi r
  have old {j : I} {r : Fin m} (hj : j∈s.filter (fun j=> Y j=r)) (ne:j≠i) : j∈F r := by
    obtain ⟨hs,eq⟩:=mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hs⟩,by simpa only [Y,unchanged j ne] using eq⟩
  refine ⟨X,q,?_,?_⟩
  · have sub : s.filter (fun j=> Y j=q) ⊆ insert i (F q) := by
      intro j hj
      by_cases eq:j=i
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (old hj eq)
    have head := (card_le_card sub).trans (card_insert_le _ _)
    have f := one q
    have tail := fiber_one s X xi' q
    have both := deg_bound s X Y q
    change deg s X Y q ≤ 3
    omega
  · intro r notHub
    have sub : s.filter (fun j=> Y j=r) ⊆ F r := by
      intro j hj
      apply old hj
      intro eq
      subst j
      exact notHub (mem_filter.mp hj).2.symm
    have head := (card_le_card sub).trans (one r)
    have tail := fiber_one s X xi' r
    exact (deg_bound s X Y r).trans (by omega)

end ToroidalPairDegree

namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- On a cycle of length 3m, any family of at most m two-point sets admits
pairwise disjoint translates. Repeated shapes are allowed. -/
theorem pairs (R : I→Finset (K m)) (s : Finset I) (small : s.card≤ m)
    (size : ∀i∈s,(R i).card=2) : ToroidalLinkedPairs.joint R s := by
  classical
  have choosePair (i:I) : ∃a b : K m, i∈s → R i={a,b} := by
    by_cases mem:i∈s
    · obtain ⟨a,b,_,rep⟩:=card_eq_two.mp (size i mem)
      exact ⟨a,b,fun _=> rep⟩
    · exact ⟨0,0,fun h=> False.elim (mem h)⟩
  choose A B rep using choosePair
  let a := fun i=> residue m 3 (A i)
  let b := fun i=> residue m 3 (B i)
  let u:=s.filter (fun i=> a i≠b i)
  let loops:=s \ u
  have sub:u⊆s:=filter_subset .. 
  have usmall:= (card_le_card sub).trans small
  obtain ⟨x,q,hub,low⟩:=ToroidalPairDegree.orient u (fun i=> b i-a i) usmall
  obtain ⟨v,away⟩:=physical u A B (fun i hi=>(mem_filter.mp hi).2) x q hub low
  let old:=u.biUnion (fun i=> shift (R i) (v i))
  have each (i) (hi:i∈u) : shift (R i) (v i)⊆old := fun _ hy=> mem_biUnion.mpr ⟨i,hi,hy⟩
  have occ : old.card ≤ 2*u.card := calc
    _ ≤ ∑i∈u,(shift (R i) (v i)).card := card_biUnion_le
    _ = _ := by simp [shift,Finset.sum_congr rfl (fun j hj=> size j (sub hj)),Nat.mul_comm]
  have sum : u.card+loops.card≤ m := by
    rw [Nat.add_comm,show loops.card+u.card=s.card from card_sdiff_add_card_eq_card sub];exact small
  have mono (i) (hi:i∈loops) : ∃q:Fin m,∀z∈R i,residue m 3 z=q := by
    obtain ⟨mem,notin⟩:=mem_sdiff.mp hi
    have eq : a i=b i := by
      by_contra no
      exact notin (mem_filter.mpr ⟨mem,no⟩)
    refine ⟨a i,?_⟩
    rw [rep i mem]
    intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  obtain ⟨h,avoid,apart⟩:=ToroidalPairLoops.place R loops old occ sum
    (fun i hi=>(size i (mem_sdiff.mp hi).1).le) mono
  refine ⟨fun i=> if i∈u then v i else h i,?_⟩
  intro i hi j hj ne
  by_cases ii:i∈u <;> by_cases jj:j∈u
  · simpa [ii,jj,rep i hi,rep j hj] using away i ii j jj ne
  · simpa [ii,jj] using (avoid j (mem_sdiff.mpr ⟨hj,jj⟩)).mono_left (each i ii)
  · simpa [ii,jj] using ((avoid i (mem_sdiff.mpr ⟨hi,ii⟩)).mono_left (each j jj)).symm
  · simpa [ii,jj] using apart i (mem_sdiff.mpr ⟨hi,ii⟩) j (mem_sdiff.mpr ⟨hj,jj⟩) ne

end ToroidalTripleCycle

namespace Toroidal54Mono
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal
abbrev F := Fin 18
variable {I : Type*} [LinearOrder I]

def Fits (k b : ℕ) : Prop :=
  (k ≤ 7 ∧ b ≤ 1) ∨ (k ≤ 6 ∧ b ≤ 1) ∨ (k ≤ 5 ∧ b ≤ 2) ∨ (k ≤ 4 ∧ b ≤ 3) ∨ 2*(b+2*(k-1))<18

def Seven (I : Type*) [LinearOrder I] : Prop :=
  ∀(s:Finset I) (R:I→Finset F),s.card ≤ 7 → (∀i∈s,(R i).card=2) →
  (∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) → joint R s

def Free (R:I→Finset F) (s:Finset I) (O:Finset F) : Prop :=
  ∃h:I→F,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
  ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem mass (R:I→Finset F) (s:Finset I) (h:I→F) (pair:∀i∈s,(R i).card=2) :
    (s.biUnion (fun i=> shift (R i) (h i))).card ≤ 2*s.card := calc
  _ ≤ ∑i∈s,(shift (R i) (h i)).card := card_biUnion_le
  _ = ∑_i∈s,2 := sum_congr rfl (fun i hi=>(card_map _).trans (pair i hi))
  _ = _ := by simp [Nat.mul_comm]

private theorem translate_apart {A B:Finset F} (z:F) (ok:Disjoint A B) :
    Disjoint (shift A z) (shift B z) := (disjoint_map _).mpr ok

private theorem undo (R:I→Finset F) (s:Finset I) (O:Finset F) (t:F) (h:I→F)
    (away:∀i∈s,Disjoint (shift O t) (shift (R i) (h i)))
    (apart:∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) : Free R s O := by
  refine ⟨fun i=> h i+ -t,?_,?_⟩
  · intro i hi
    have := translate_apart (-t) (away i hi)
    rw [shift_twice,add_neg_cancel,shift_twice] at this
    have zero : shift O 0=O := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha,eq⟩:=mem_map.mp hz
        change a+0=z at eq
        rw [add_zero] at eq
        exact eq ▸ ha
      · intro hz
        exact mem_map.mpr ⟨z,hz,show z+0=z from add_zero z⟩
    rwa [zero] at this
  · intro i hi j hj ne
    simpa only [shift_twice] using translate_apart (-t) (apart i hi j hj ne)

private theorem one_blocker (R:I→Finset F) (s:Finset I) (O:Finset F) (k:s.card ≤ 7)
    (b:O.card ≤ 1) (pairs:∀i∈s,(R i).card=2) (packed:joint R s) : Free R s O := by
  obtain ⟨h,apart⟩:=packed
  let U:=s.biUnion (fun i=> shift (R i) (h i))
  have bound: (ToroidalSide35Difference.diff O U).card<18 := calc
    _ ≤ O.card*U.card := diff_le _ _
    _ ≤ 1*(2*s.card) := Nat.mul_le_mul b (mass R s h pairs)
    _ < _ := by omega
  obtain ⟨t,free⟩:=any_shift O U (by simpa using bound)
  refine ⟨fun i=> h i+t,?_,?_⟩
  · intro i hi
    rw [←shift_twice]
    exact free.mono_right (Finset.map_subset_map.mpr (subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hi))
  · intro i hi j hj ne
    simpa only [shift_twice] using translate_apart t (apart i hi j hj ne)

private theorem greedy (R:I→Finset F) (s:Finset I) (O:Finset F)
    (bound:2*(O.card+2*(s.card-1))<18) (pairs:∀i∈s,(R i).card=2) : Free R s O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp,by simp⟩
  | @insert i s fresh ih =>
    rw [card_insert_of_notMem fresh] at bound
    have ps (j) (hj:j∈s):=(pairs j (mem_insert_of_mem hj))
    obtain ⟨h,away,apart⟩:=ih (by omega) ps
    let U:=s.biUnion (fun j=> shift (R j) (h j))
    have size: (O∪U).card ≤ O.card+2*s.card := (card_union_le ..).trans (Nat.add_le_add_left (mass R s h ps) _)
    have diff := diff_le (O∪U) (R i)
    rw [pairs i (mem_insert_self ..),Nat.mul_comm] at diff
    obtain ⟨t,free⟩:=any_shift (O∪U) (R i) (by rw [Fintype.card_fin];omega)
    let g:=Function.update h i t
    have keep j (hj:j∈s):shift (R j) (h j)⊆O∪U := (subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hj).trans (subset_union_right (s₁:=O))
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · simpa [g] using free.mono_left (show O⊆O∪U from subset_union_left)
      · have ne:j≠i:=fun e=> fresh (e ▸ mem)
        simpa [g,ne] using away j mem
    · intro j hj l hl ne
      rcases mem_insert.mp hj with rfl|jm <;> rcases mem_insert.mp hl with rfl|lm
      · exact (ne rfl).elim
      · simpa [g,ne.symm] using (free.mono_left (keep l lm)).symm
      · simpa [g,ne] using free.mono_left (keep j jm)
      · have ji:j≠i:=fun e=> fresh (e ▸ jm)
        have li:l≠i:=fun e=> fresh (e ▸ lm)
        simpa [g,ji,li] using apart j jm l lm ne

theorem blocked (seven:Seven I) (R:I→Finset F) (s:Finset I) (O:Finset F)
    (pairs:∀i∈s,(R i).card=2) (fits:Fits s.card O.card)
    (good:6 < s.card → ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) : Free R s O := by
  classical
  rcases fits with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|room
  · apply one_blocker R s O k b pairs
    by_cases le:s.card ≤ 6
    · exact ToroidalTripleCycle.pairs (m:=6) R s le pairs
    · exact seven s R k pairs (good (by omega))
  · exact one_blocker R s O (by omega) b pairs (ToroidalTripleCycle.pairs (m:=6) R s k pairs)
  · obtain ⟨D,sub,_,sz⟩:=exists_subsuperset_card_eq (subset_univ O) b (by decide : 2≤(univ:Finset F).card)
    letI : LinearOrder (Option I) := inferInstanceAs (LinearOrder (WithBot I))
    let Q : Option I→Finset F:=fun i=> i.elim D R
    have pair : ∀i∈s.insertNone,(Q i).card=2 := by
      rintro (_|i) hi
      · exact sz
      · exact pairs i (some_mem_insertNone.mp hi)
    obtain ⟨h,all⟩:=ToroidalTripleCycle.pairs (m:=6) Q s.insertNone (by rw [card_insertNone];omega) pair
    apply undo R s O (h none) (fun i=> h (some i))
    · intro i hi
      exact (all none none_mem_insertNone (some i) (some_mem_insertNone.mpr hi) (by simp)).mono_left (Finset.map_subset_map.mpr sub)
    · intro i hi j hj ne
      exact all _ (some_mem_insertNone.mpr hi) _ (some_mem_insertNone.mpr hj) (fun e=> ne (Option.some.inj e))
  · obtain ⟨D,sub,_,sz⟩:=exists_subsuperset_card_eq (subset_univ O) b (by decide : 3≤(univ:Finset F).card)
    obtain ⟨t,h,away,apart⟩:=ToroidalOneTriple.one (m:=6) R s D pairs sz (by omega)
    exact undo R s O t h (fun i hi=>(away i hi).mono_left (Finset.map_subset_map.mpr sub)) apart
  · exact greedy R s O room pairs

end Toroidal54Mono

namespace Toroidal54Mono
open Finset ToroidalThreeHorizontal ToroidalSide54Lane
variable {I:Type*} [LinearOrder I]

private theorem same_lane_gap : ∀x y:K,lane x=lane y → x.val%18≠y.val%18 →
    (site x-site y).val≠6 ∧ (site x-site y).val≠12 := by decide +kernel

/-- Move within a quotient layer and then change the target residue.
The digit correction is independent of the within-layer position. -/
private theorem physical_shift (b r:L) (x u:F) :
    make b x+(make r u-make b 0)=make r (x+u) := by
  have bx : make b x=make b 0+spin x := by simpa only [zero_add] using (make_spin b 0 x).symm
  have ru : make r u=make r 0+spin u := by simpa only [zero_add] using (make_spin r 0 u).symm
  rw [bx,ru,←make_spin r x u]
  rw [show make r x=make r 0+spin x by simpa only [zero_add] using (make_spin r 0 x).symm]
  abel

/-- Place same-layer pairs in any chosen layer of the 54-cycle.
Each pair may begin in a different layer. -/
theorem batch (seven:Seven I) (R:I→Finset K) (s:Finset I) (O:Finset K) (r:L)
    (sizes:∀i∈s,(R i).card=2) (mono:∀i∈s,∃b:L,∀x∈R i,lane x=b)
    (fits:Fits s.card (slice O r).card)
    (good:6 < s.card → ∀i∈s,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,∀z∈shift (R i) (h i),lane z=r := by
  classical
  have src(i:I):∃b:L,i∈s → ∀x∈R i,lane x=b := by
    by_cases hi:i∈s
    · obtain ⟨b,all⟩:=mono i hi
      exact ⟨b,fun _=> all⟩
    · exact ⟨0,fun mem=>(hi mem).elim⟩
  choose b atB using src
  let E(i:I):=(R i).image site
  have card (i:I) (hi:i∈s) : (E i).card=2 := by
    apply Eq.trans (card_image_of_injOn _) (sizes i hi)
    intro x hx y hy eq
    exact same ((atB i hi x hx).trans (atB i hi y hy).symm) eq
  have dist (big:6 < s.card) (i:I) (hi:i∈s) (x:F) (hx:x∈E i) (y:F) (hy:y∈E i) (ne:x≠y) :
      (x-y).val≠6 ∧ (x-y).val≠12 := by
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨b',hb,rfl⟩:=mem_image.mp hy
    apply same_lane_gap a b' ((atB i hi a ha).trans (atB i hi b' hb).symm)
    exact fun eq=> ne (congrArg site (good big i hi ha hb eq))
  obtain ⟨u,avoid,apart⟩:=blocked seven E s (slice O r) card fits dist
  let h (i:I):=make r (u i)-make (b i) 0
  have pos (i:I) (hi:i∈s) (z:K) (hz:z∈shift (R i) (h i)) :
      lane z=r ∧ site z∈shift (E i) (u i) := by
    obtain ⟨x,hx,ex⟩:=mem_map.mp hz
    change x+h i=z at ex
    have digit : make (b i) (site x)=x := by rw [←atB i hi x hx,make_lane_site]
    have point : z=make r (site x+u i) := by
      rw [←ex,←physical_shift (b i) r (site x) (u i),digit]
    rw [point,lane_make,site_make]
    exact ⟨rfl,mem_map.mpr ⟨site x,mem_image_of_mem site hx,rfl⟩⟩
  refine ⟨h,?_,?_,fun i hi z hz=>(pos i hi z hz).1⟩
  · intro i hi
    apply disjoint_left.mpr
    intro z old hz
    obtain ⟨rz,inside⟩:=pos i hi z hz
    exact disjoint_left.mp (avoid i hi) (rz ▸ member_slice old) inside
  · intro i hi j hj ne
    exact disjoint_left.mpr (fun z a b'=> disjoint_left.mp (apart i hi j hj ne)
      (pos i hi z a).2 (pos j hj z b').2)
end Toroidal54Mono

namespace Toroidal54Cross
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def Fits (n a b:ℕ) : Prop := n=0 ∨ (a=0 ∧ n+b<18) ∨ (b=0 ∧ n+a<18) ∨
  (a ≤ 1 ∧ b ≤ 1 ∧ n ≤ 16) ∨ a+b+2*(n-1)<18

private def Good (s:Finset I) (d:I→F) (A B:Finset F) (x:I→F) : Prop :=
  Set.InjOn x (s:Set I) ∧ Set.InjOn (fun i=> x i+d i) (s:Set I) ∧
    ∀i∈s,x i∉A ∧ x i+d i∉B

private theorem greedy (s:Finset I) (d:I→F) (A B:Finset F)
    (room:A.card+B.card+2*(s.card-1)<18) : ∃x:I→F,Good s d A B x := by
  classical
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp [Good]⟩
  | @insert i s fresh ih=>
    rw [card_insert_of_notMem fresh,Nat.add_sub_cancel] at room
    obtain ⟨x,lr,rr,safe⟩:=ih (by omega)
    let U:=A∪s.image x
    let V:=B∪s.image (fun j=> x j+d j)
    let ban:=U∪V.image (fun v=> v-d i)
    have cu : U.card ≤ A.card+s.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have cv : V.card ≤ B.card+s.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have total : ban.card<(univ:Finset F).card := by
      have card : ban.card ≤ U.card+V.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
      rw [card_univ,Fintype.card_fin];omega
    obtain ⟨y,_,no⟩:=exists_mem_notMem_of_card_lt_card total
    have u : y∉U := fun h=> no (mem_union_left _ h)
    have v : y+d i∉V := fun h=> no (mem_union_right _ (mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩))
    let f:=Function.update x i y
    have lx : ∀j∈s,y≠x j:=fun j hj eq=> u (mem_union_right _ (eq ▸ mem_image_of_mem _ hj))
    have rx : ∀j∈s,y+d i≠x j+d j:=fun j hj eq=> v (mem_union_right _ (eq ▸ mem_image_of_mem _ hj))
    refine ⟨f,?_,?_,?_⟩
    · intro j hj l hl eq
      by_cases ji:j=i <;> by_cases li:l=i
      · exact ji.trans li.symm
      · exact False.elim (lx l ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq))
      · exact False.elim (lx j ((mem_insert.mp hj).resolve_left ji) (by simpa [f,ji,li] using eq.symm))
      · exact lr ((mem_insert.mp hj).resolve_left ji) ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq)
    · intro j hj l hl eq
      by_cases ji:j=i <;> by_cases li:l=i
      · exact ji.trans li.symm
      · exact False.elim (rx l ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq))
      · exact False.elim (rx j ((mem_insert.mp hj).resolve_left ji) (by simpa [f,ji,li] using eq.symm))
      · exact rr ((mem_insert.mp hj).resolve_left ji) ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq)
    · intro j hj;by_cases ji:j=i
      · subst j
        simpa [f] using And.intro (fun h : y∈A=> u (mem_union_left _ h)) (fun h : y+d i∈B=> v (mem_union_left _ h))
      · simpa [f,ji] using safe j ((mem_insert.mp hj).resolve_left ji)

private theorem choose (s:Finset I) (d:I→F) (A B:Finset F) (room:Fits s.card A.card B.card) :
    ∃x:I→F,Good s d A B x := by
  classical
  rcases room with nil|⟨a,cap⟩|⟨b,cap⟩|⟨la,lb,cap⟩|rough
  · have e:=card_eq_zero.mp nil;subst s;exact ⟨0,by simp [Good]⟩
  · have e:=card_eq_zero.mp a;subst A
    obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.prescribed_in s d Bᶜ (by rw [card_compl,Fintype.card_fin];omega)
    exact ⟨x,xi,yi,fun i hi=>⟨by simp,mem_compl.mp (free i hi)⟩⟩
  · have e:=card_eq_zero.mp b;subst B
    obtain ⟨y,yi,xi,free⟩:=ToroidalCrossLayer.prescribed_in s (fun j=> - d j) Aᶜ (by rw [card_compl,Fintype.card_fin];omega)
    refine ⟨fun j=> y j+ -d j,xi,by simpa using yi,fun i hi=>⟨mem_compl.mp (free i hi),by simp⟩⟩
  · obtain ⟨a,ha⟩:=Finset.card_le_one_iff_subset_singleton.mp la
    obtain ⟨b,hb⟩:=Finset.card_le_one_iff_subset_singleton.mp lb
    obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.avoid_two s d a b (by rw [Fintype.card_fin];omega)
    exact ⟨x,xi,yi,fun i hi=>⟨fun mem=>(free i hi).1 (mem_singleton.mp (ha mem)),fun mem=>(free i hi).2 (mem_singleton.mp (hb mem))⟩⟩
  · exact greedy s d A B rough

def carry (r:L) : F := if r=2 then 1 else 0

private theorem model : ∀(r:L)(x d:F), make 1 d+make r x=make (r+1) (x+(d+carry r)) := by
  decide +kernel
private theorem zero_make : make 0 0=0 := rfl
private theorem next_ne : ∀r:L,r≠r+1 := by decide +kernel

/-- Move every two-class pair to lanes r and r+1, avoiding the old sites
and occupying exactly one site per row in each selected lane. -/
theorem batch (R:I→Finset K) (s:Finset I) (O:Finset K) (r:L) (sizes:∀i∈s,(R i).card=2)
    (cross:∀i∈s,Set.InjOn lane (R i:Set K)) (fits:Fits s.card (slice O r).card (slice O (r+1)).card) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i)))∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))∧
      ∀i∈s,∃a b:F,shift (R i) (h i)={make r a,make (r+1) b} := by
  classical
  have form (i:I) : ∃(d:F)(v:K),i∈s→R i=shift (pair d) v := by
    by_cases mem:i∈s
    · obtain ⟨d,v,e⟩:=cross_pair (R i) (sizes i mem) (cross i mem)
      exact ⟨d,v,fun _=> e⟩
    · exact ⟨0,0,fun h=> False.elim (mem h)⟩
  choose d v rep using form
  let D:=fun i=> d i+carry r
  obtain ⟨x,xi,yi,safe⟩:=choose s D (slice O r) (slice O (r+1)) fits
  let h:=fun i=> make r (x i)-v i
  have placed (i) (hi:i∈s) : shift (R i) (h i)={make r (x i),make (r+1) (x i+D i)} := by
    rw [rep i hi,ToroidalLinkedPairs.shift_twice,show v i+h i=make r (x i) by dsimp [h];abel]
    simp [shift,pair,zero_make,model,D]
  have split (a b:F):make r a≠make (r+1) b := by
    intro e
    exact next_ne r (by simpa [lane_make] using congrArg lane e)
  refine ⟨h,?_,?_,fun i hi=>⟨_,_,placed i hi⟩⟩
  · intro i hi;rw [placed i hi];apply disjoint_left.mpr;intro z hz mem
    rcases mem_insert.mp mem with eq|eq
    · exact (safe i hi).1 (mem_slice.mpr (eq ▸ hz))
    · exact (safe i hi).2 (mem_slice.mpr ((mem_singleton.mp eq) ▸ hz))
  · intro i hi j hj ne;rw [placed i hi,placed j hj]
    apply disjoint_left.mpr;intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact ne (xi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
    · exact split _ _ (hz.symm.trans hz')
    · exact split _ _ (hz'.symm.trans hz)
    · exact ne (yi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
end Toroidal54Cross

namespace Toroidal54Execute
open Finset ToroidalSide54Lane ToroidalSide54OneSchedule ToroidalThreeHorizontal
variable {I:Type*} [LinearOrder I]

private theorem cyclic : ∀a b:L,a≠b → a+1=b ∨ b+1=a := by decide +kernel

private theorem cross_step (R:I→Finset K) (s:Finset I) (O:Finset K) (a b:L) (ne:a≠b)
    (sizes:∀i∈s,(R i).card=2) (cross:∀i∈s,Set.InjOn lane (R i:Set K))
    (room:cross_room s.card (occ O a) (occ O b)) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
     (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
     ∀i∈s,∀r,occ (shift (R i) (h i)) r=increment a b r := by
  have use (l r:L) (adj:l+1=r) (lr:l≠r) (fits:cross_room s.card (occ O l) (occ O r)) :
      ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
       (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
       ∀i∈s,∀q,occ (shift (R i) (h i)) q=increment l r q := by
    have f : Toroidal54Cross.Fits s.card (slice O l).card (slice O (l+1)).card := by
      rw [adj]
      exact Or.inr fits
    obtain ⟨h,away,apart,shape⟩:=Toroidal54Cross.batch R s O l sizes cross f
    refine ⟨h,away,apart,?_⟩
    intro i hi q
    obtain ⟨u,v,eq⟩:=shape i hi
    rw [eq,adj]
    exact cross_occ l r q u v lr
  rcases cyclic a b ne with fwd|back
  · exact use a b fwd ne room
  · have rev : cross_room s.card (occ O b) (occ O a) := by unfold cross_room at *;omega
    obtain ⟨h,away,apart,cnt⟩:=use b a back ne.symm rev
    exact ⟨h,away,apart,fun i hi r=> by simpa only [increment,Nat.add_comm] using cnt i hi r⟩

/-- Execute a certified list of placements while avoiding all previously occupied sites. -/
theorem execute (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (P C:Finset I) (O:Finset K)
    (steps:List Step) (sep:Disjoint P C) (pairs:∀i∈P∪C,(R i).card=2)
    (mono:∀i∈P,∃b:L,∀x∈R i,lane x=b) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:run (occ O) P.card C.card steps=true) : Clear R (P∪C) O := by
  classical
  induction steps generalizing P C O with
  | nil =>
    obtain ⟨p,c⟩ : P.card=0 ∧ C.card=0 := of_decide_eq_true ok
    rw [card_eq_zero.mp p,card_eq_zero.mp c,empty_union]
    exact ⟨0,by simp,by simp⟩
  | cons t rest ih =>
    have finish (s P' C':Finset I) (subP:P'⊆P) (subC:C'⊆C) (split:s∪(P'∪C')=P∪C)
        (dis:Disjoint s (P'∪C')) (h:I→K)
        (away:∀i∈s,Disjoint O (shift (R i) (h i)))
        (apart:∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
        (fill:∀i∈s,∀r,occ (shift (R i) (h i)) r=increment t.a t.b r)
        (sz:s.card=t.k) (tail:run (advance (occ O) t) P'.card C'.card rest=true) :
        Clear R (P∪C) O := by
      let newO:=O∪s.biUnion (fun i=> shift (R i) (h i))
      have eq:occ newO=advance (occ O) t := grow O s _ t sz away apart fill
      have later:=ih P' C' newO (sep.mono subP subC)
        (fun i hi=> pairs i (union_subset_union subP subC hi))
        (fun i hi=> mono i (subP hi)) (fun i hi=> cross i (subC hi)) (fun i hi=> good i (subP hi))
        (by rwa [eq])
      rw [←split]
      exact glue R s (P'∪C') O h dis away apart later
    by_cases eq:t.a=t.b
    · simp only [run,if_pos eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,bound,room⟩,tail⟩:=ok
      obtain ⟨s,sub,sz⟩:=exists_subset_card_eq bound
      have sizes (i) (hi:i∈s) := pairs i (mem_union_left _ (sub hi))
      have fits : Toroidal54Mono.Fits s.card (slice O t.a).card := by
        unfold pure_room at room
        unfold Toroidal54Mono.Fits
        unfold occ at room
        omega
      obtain ⟨h,away,apart,here⟩:=Toroidal54Mono.batch seven R s O t.a sizes
        (fun i hi=> mono i (sub hi)) fits (fun _ i hi=> good i (sub hi))
      apply finish s (P\s) C sdiff_subset Subset.rfl _ _ h away apart _ sz _
      · ext i;simp only [mem_union,mem_sdiff];by_cases m:i∈s <;> grind
      · exact disjoint_left.mpr (fun i hi hj=> by rcases mem_union.mp hj with a|b;exact (mem_sdiff.mp a).2 hi;exact disjoint_left.mp sep (sub hi) b)
      · intro i hi r
        rw [←eq]
        exact mono_occ _ t.a r ((card_map _).trans (sizes i hi)) (here i hi)
      · simpa only [card_sdiff_of_subset sub,sz] using tail
    · simp only [run,if_neg eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,_,bound,room⟩,tail⟩:=ok
      obtain ⟨s,sub,sz⟩:=exists_subset_card_eq bound
      have sizes (i) (hi:i∈s) := pairs i (mem_union_right _ (sub hi))
      obtain ⟨h,away,apart,fill⟩:=cross_step R s O t.a t.b eq sizes (fun i hi=> cross i (sub hi))
        (by rwa [sz])
      apply finish s P (C\s) Subset.rfl sdiff_subset _ _ h away apart fill sz _
      · ext i;simp only [mem_union,mem_sdiff];by_cases m:i∈s <;> grind
      · exact disjoint_left.mpr (fun i hi hj=> by rcases mem_union.mp hj with a|b;exact disjoint_left.mp sep a (sub hi);exact (mem_sdiff.mp b).2 hi)
      · simpa only [card_sdiff_of_subset sub,sz] using tail
end Toroidal54Execute

namespace Toroidal54TwoSchedule
open ToroidalSide54OneSchedule

def Exceptional (a b:Fin 3→ℕ) (c:ℕ) : Prop :=
  (a=(fun _=>1) ∧ b=(fun _=>1) ∧ 10 ≤ c) ∨
  (((a=(fun _=>1) ∧ ∃r,b r=2) ∨ (b=(fun _=>1) ∧ ∃r,a r=2)) ∧ 13 ≤ c)

instance (a b:Fin 3→ℕ) (c:ℕ) : Decidable (Exceptional a b c) := by
  unfold Exceptional;infer_instance

private def shape (t:Fin 10) : Fin 3→ℕ :=
  match t.val with
  | 0 => ![0,0,3]
  | 1 => ![0,1,2]
  | 2 => ![0,2,1]
  | 3 => ![0,3,0]
  | 4 => ![1,0,2]
  | 5 => ![1,1,1]
  | 6 => ![1,2,0]
  | 7 => ![2,0,1]
  | 8 => ![2,1,0]
  | 9 => ![3,0,0]
  | _ => fun _=>0
private theorem covers (b:Fin 3→Fin 4) (mass:(∑i,(b i).val)=3) :
    ∃j:Fin 10,∀i,shape j i=(b i).val := by
  revert b
  decide +kernel

private def schedule (j:ℕ) : List Step :=
  match j with
  | 0 => [⟨0,0,7⟩,⟨1,1,7⟩,⟨2,2,1⟩]
  | 1 => [⟨0,0,7⟩,⟨2,2,2⟩,⟨0,1,1⟩,⟨1,1,5⟩]
  | 2 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,1,5⟩,⟨2,2,1⟩]
  | 3 => [⟨0,0,7⟩,⟨0,1,3⟩,⟨1,1,4⟩,⟨2,2,1⟩]
  | 4 => [⟨0,0,7⟩,⟨0,1,3⟩,⟨1,1,4⟩,⟨1,2,1⟩]
  | 5 => [⟨0,0,7⟩,⟨0,1,3⟩,⟨1,1,3⟩,⟨1,2,2⟩]
  | 6 => [⟨0,0,7⟩,⟨1,2,6⟩,⟨1,1,2⟩]
  | 7 => [⟨0,0,7⟩,⟨1,2,7⟩,⟨1,1,1⟩]
  | 8 => [⟨0,2,8⟩,⟨1,1,7⟩]
  | 9 => [⟨0,2,9⟩,⟨1,1,6⟩]
  | 10 => [⟨0,2,10⟩,⟨1,1,5⟩]
  | 11 => [⟨0,2,11⟩,⟨1,1,4⟩]
  | 12 => [⟨0,2,11⟩,⟨1,1,3⟩,⟨0,1,1⟩]
  | 13 => [⟨0,1,13⟩,⟨2,2,2⟩]
  | 14 => [⟨0,1,14⟩,⟨2,2,1⟩]
  | 15 => [⟨0,1,15⟩]
  | 16 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,1⟩,⟨2,2,2⟩]
  | 17 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,1,4⟩,⟨2,2,2⟩]
  | 18 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,1,4⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 19 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,1,3⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 20 => [⟨0,0,7⟩,⟨1,2,3⟩,⟨2,2,1⟩,⟨1,2,2⟩,⟨1,1,2⟩]
  | 21 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,2,3⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 22 => [⟨0,0,7⟩,⟨0,1,2⟩,⟨1,2,5⟩,⟨1,1,1⟩]
  | 23 => [⟨0,2,12⟩,⟨1,1,3⟩]
  | 24 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨2,2,3⟩]
  | 25 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,2⟩,⟨2,2,2⟩]
  | 26 => [⟨0,0,7⟩,⟨2,2,3⟩,⟨1,2,3⟩,⟨1,1,2⟩]
  | 27 => [⟨0,0,7⟩,⟨2,2,3⟩,⟨0,1,1⟩,⟨1,2,3⟩,⟨1,1,1⟩]
  | 28 => [⟨0,0,7⟩,⟨2,2,2⟩,⟨0,1,1⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 29 => [⟨0,0,7⟩,⟨0,1,1⟩,⟨1,2,4⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 30 => [⟨0,0,6⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,2,3⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 31 => [⟨1,1,5⟩,⟨0,1,5⟩,⟨0,2,3⟩,⟨0,0,1⟩,⟨2,2,1⟩]
  | 32 => [⟨1,1,5⟩,⟨0,1,5⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 33 => [⟨0,1,12⟩,⟨2,2,3⟩]
  | 34 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨2,2,4⟩]
  | 35 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨0,2,1⟩,⟨2,2,3⟩]
  | 36 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨0,2,1⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 37 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 38 => [⟨0,0,7⟩,⟨1,1,2⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 39 => [⟨0,0,7⟩,⟨0,1,1⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 40 => [⟨0,0,6⟩,⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 41 => [⟨1,1,4⟩,⟨0,1,6⟩,⟨2,2,3⟩,⟨0,2,2⟩]
  | 42 => [⟨1,1,4⟩,⟨0,1,6⟩,⟨0,2,3⟩,⟨2,2,2⟩]
  | 43 => [⟨1,1,4⟩,⟨0,1,6⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 44 => [⟨0,1,11⟩,⟨2,2,4⟩]
  | 45 => [⟨0,1,14⟩,⟨0,2,1⟩]
  | 46 => [⟨0,0,7⟩,⟨1,1,6⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 47 => [⟨0,0,7⟩,⟨1,1,5⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 48 => [⟨0,0,7⟩,⟨1,1,4⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 49 => [⟨0,0,7⟩,⟨1,2,3⟩,⟨1,1,2⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 50 => [⟨0,0,7⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 51 => [⟨1,2,8⟩,⟨0,0,7⟩]
  | 52 => [⟨1,2,9⟩,⟨0,0,6⟩]
  | 53 => [⟨1,2,10⟩,⟨0,0,5⟩]
  | 54 => [⟨1,2,11⟩,⟨0,0,4⟩]
  | 55 => [⟨1,2,12⟩,⟨0,0,3⟩]
  | 56 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 57 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 58 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨2,2,1⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 59 => [⟨0,0,6⟩,⟨0,2,1⟩,⟨0,1,2⟩,⟨1,2,5⟩,⟨1,1,1⟩]
  | 60 => [⟨0,0,5⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,2,5⟩,⟨1,1,1⟩]
  | 61 => [⟨0,0,4⟩,⟨0,2,3⟩,⟨0,1,3⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 62 => [⟨0,2,4⟩,⟨2,2,1⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨0,0,1⟩,⟨0,1,2⟩,⟨1,1,2⟩]
  | 63 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨1,1,2⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 64 => [⟨0,0,7⟩,⟨1,2,5⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 65 => [⟨0,0,6⟩,⟨0,1,2⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 66 => [⟨0,0,5⟩,⟨0,1,3⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 67 => [⟨1,1,5⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨0,2,5⟩,⟨0,0,1⟩]
  | 68 => [⟨1,1,4⟩,⟨1,2,3⟩,⟨0,1,2⟩,⟨0,2,5⟩,⟨0,0,1⟩]
  | 69 => [⟨1,2,5⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨0,2,3⟩,⟨1,1,1⟩,⟨0,1,2⟩,⟨0,0,2⟩]
  | 70 => [⟨1,2,3⟩,⟨2,2,2⟩,⟨1,2,2⟩,⟨0,2,3⟩,⟨0,1,4⟩,⟨0,0,1⟩]
  | 71 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨2,2,3⟩]
  | 72 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 73 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,2⟩,⟨2,2,2⟩]
  | 74 => [⟨1,1,7⟩,⟨2,2,3⟩,⟨0,2,3⟩,⟨0,0,2⟩]
  | 75 => [⟨1,1,7⟩,⟨2,2,3⟩,⟨0,1,1⟩,⟨0,2,3⟩,⟨0,0,1⟩]
  | 76 => [⟨1,1,7⟩,⟨2,2,2⟩,⟨0,1,1⟩,⟨0,2,4⟩,⟨0,0,1⟩]
  | 77 => [⟨1,1,7⟩,⟨0,1,1⟩,⟨0,2,4⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 78 => [⟨0,2,6⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,7⟩]
  | 79 => [⟨0,0,5⟩,⟨0,1,5⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 80 => [⟨0,0,5⟩,⟨0,1,5⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 81 => [⟨1,1,7⟩,⟨0,0,5⟩,⟨0,2,2⟩,⟨2,2,1⟩]
  | 82 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,3⟩,⟨2,2,1⟩]
  | 83 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 84 => [⟨1,1,7⟩,⟨0,2,4⟩,⟨0,0,2⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 85 => [⟨1,1,7⟩,⟨0,2,5⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 86 => [⟨1,1,6⟩,⟨0,1,2⟩,⟨0,2,4⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 87 => [⟨0,0,5⟩,⟨0,1,3⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 88 => [⟨0,0,4⟩,⟨0,2,3⟩,⟨0,1,2⟩,⟨1,2,5⟩,⟨1,1,1⟩]
  | 89 => [⟨0,2,5⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨0,0,1⟩,⟨0,1,2⟩,⟨1,1,2⟩]
  | 90 => [⟨0,2,3⟩,⟨2,2,2⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 91 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨2,2,4⟩]
  | 92 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨0,2,1⟩,⟨2,2,3⟩]
  | 93 => [⟨1,1,7⟩,⟨0,0,4⟩,⟨1,2,1⟩,⟨0,2,2⟩,⟨2,2,1⟩]
  | 94 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨1,2,1⟩,⟨0,2,3⟩,⟨2,2,1⟩]
  | 95 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨1,2,1⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 96 => [⟨1,1,7⟩,⟨0,1,1⟩,⟨0,2,4⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 97 => [⟨1,1,6⟩,⟨0,1,2⟩,⟨0,0,1⟩,⟨1,2,1⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 98 => [⟨0,0,4⟩,⟨0,1,6⟩,⟨2,2,3⟩,⟨1,2,2⟩]
  | 99 => [⟨0,0,4⟩,⟨0,1,6⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 100 => [⟨0,0,4⟩,⟨0,1,6⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 101 => [⟨0,1,14⟩,⟨1,2,1⟩]
  | 102 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,1,3⟩]
  | 103 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,2,1⟩,⟨1,1,2⟩]
  | 104 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨1,2,2⟩,⟨1,1,2⟩]
  | 105 => [⟨0,0,7⟩,⟨1,1,3⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 106 => [⟨0,0,7⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 107 => [⟨0,0,6⟩,⟨0,1,1⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 108 => [⟨2,2,5⟩,⟨0,2,5⟩,⟨0,1,3⟩,⟨0,0,1⟩,⟨1,1,1⟩]
  | 109 => [⟨2,2,5⟩,⟨0,2,5⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 110 => [⟨0,1,10⟩,⟨2,2,5⟩]
  | 111 => [⟨0,2,14⟩,⟨1,1,1⟩]
  | 112 => [⟨0,2,15⟩]
  | 113 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 114 => [⟨0,0,7⟩,⟨2,2,5⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 115 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨2,2,2⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 116 => [⟨0,0,7⟩,⟨1,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 117 => [⟨0,0,6⟩,⟨0,2,2⟩,⟨1,2,4⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 118 => [⟨0,0,5⟩,⟨0,2,3⟩,⟨0,1,1⟩,⟨1,2,3⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 119 => [⟨2,2,5⟩,⟨1,2,2⟩,⟨0,1,2⟩,⟨0,2,1⟩,⟨0,1,4⟩,⟨0,0,1⟩]
  | 120 => [⟨1,2,5⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨0,1,3⟩,⟨2,2,1⟩,⟨0,2,2⟩,⟨0,0,2⟩]
  | 121 => [⟨1,2,3⟩,⟨1,1,2⟩,⟨1,2,2⟩,⟨0,1,3⟩,⟨0,2,4⟩,⟨0,0,1⟩]
  | 122 => [⟨0,0,5⟩,⟨1,1,5⟩,⟨2,2,5⟩]
  | 123 => [⟨0,0,5⟩,⟨1,1,5⟩,⟨0,2,1⟩,⟨2,2,4⟩]
  | 124 => [⟨0,0,5⟩,⟨1,1,5⟩,⟨0,2,2⟩,⟨2,2,3⟩]
  | 125 => [⟨0,0,5⟩,⟨1,1,5⟩,⟨0,2,2⟩,⟨1,2,1⟩,⟨2,2,2⟩]
  | 126 => [⟨0,0,5⟩,⟨1,1,4⟩,⟨1,2,3⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 127 => [⟨0,0,5⟩,⟨0,1,2⟩,⟨1,1,3⟩,⟨1,2,3⟩,⟨2,2,2⟩]
  | 128 => [⟨0,0,5⟩,⟨0,1,2⟩,⟨1,1,3⟩,⟨0,2,1⟩,⟨1,2,3⟩,⟨2,2,1⟩]
  | 129 => [⟨0,0,5⟩,⟨0,1,2⟩,⟨1,1,2⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 130 => [⟨0,0,5⟩,⟨0,1,2⟩,⟨0,2,1⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 131 => [⟨0,0,4⟩,⟨0,1,3⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 132 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,0,3⟩]
  | 133 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 134 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,2,2⟩,⟨0,0,1⟩]
  | 135 => [⟨1,1,7⟩,⟨0,2,4⟩,⟨2,2,2⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 136 => [⟨1,1,7⟩,⟨0,2,5⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 137 => [⟨1,1,6⟩,⟨1,2,2⟩,⟨0,2,4⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 138 => [⟨1,1,5⟩,⟨1,2,3⟩,⟨0,1,1⟩,⟨0,2,3⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 139 => [⟨2,2,5⟩,⟨0,2,2⟩,⟨0,1,2⟩,⟨1,2,1⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 140 => [⟨0,2,5⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨0,1,3⟩,⟨2,2,1⟩,⟨1,2,2⟩,⟨1,1,2⟩]
  | 141 => [⟨0,2,3⟩,⟨0,0,2⟩,⟨0,2,2⟩,⟨0,1,3⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 142 => [⟨0,0,7⟩,⟨2,2,7⟩,⟨1,1,1⟩]
  | 143 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨2,2,4⟩,⟨1,1,2⟩]
  | 144 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨2,2,4⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 145 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨2,2,3⟩,⟨1,2,2⟩,⟨1,1,1⟩]
  | 146 => [⟨0,0,7⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,2⟩,⟨2,2,2⟩]
  | 147 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 148 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 149 => [⟨0,1,8⟩,⟨2,2,7⟩]
  | 150 => [⟨0,1,9⟩,⟨2,2,6⟩]
  | 151 => [⟨0,2,13⟩,⟨1,1,2⟩]
  | 152 => [⟨0,0,7⟩,⟨2,2,6⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 153 => [⟨0,0,7⟩,⟨2,2,4⟩,⟨1,2,3⟩,⟨1,1,1⟩]
  | 154 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,2⟩]
  | 155 => [⟨0,0,7⟩,⟨1,2,4⟩,⟨1,1,1⟩,⟨1,2,2⟩,⟨2,2,1⟩]
  | 156 => [⟨0,0,7⟩,⟨1,2,7⟩,⟨2,2,1⟩]
  | 157 => [⟨0,0,6⟩,⟨0,1,1⟩,⟨0,2,2⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 158 => [⟨0,0,5⟩,⟨0,1,2⟩,⟨0,2,2⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 159 => [⟨0,0,4⟩,⟨0,1,3⟩,⟨0,2,3⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 160 => [⟨0,1,4⟩,⟨1,1,1⟩,⟨0,1,2⟩,⟨1,2,3⟩,⟨0,0,1⟩,⟨0,2,2⟩,⟨2,2,2⟩]
  | 161 => [⟨2,2,7⟩,⟨0,0,5⟩,⟨1,1,3⟩]
  | 162 => [⟨2,2,7⟩,⟨0,0,5⟩,⟨0,1,1⟩,⟨1,1,2⟩]
  | 163 => [⟨2,2,7⟩,⟨0,0,5⟩,⟨0,1,2⟩,⟨1,1,1⟩]
  | 164 => [⟨2,2,7⟩,⟨0,0,4⟩,⟨0,1,3⟩,⟨1,1,1⟩]
  | 165 => [⟨2,2,7⟩,⟨0,0,3⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 166 => [⟨2,2,7⟩,⟨0,1,4⟩,⟨0,0,2⟩,⟨0,1,1⟩,⟨1,1,1⟩]
  | 167 => [⟨2,2,7⟩,⟨0,1,5⟩,⟨1,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 168 => [⟨2,2,6⟩,⟨0,2,2⟩,⟨0,1,4⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩]
  | 169 => [⟨0,0,5⟩,⟨0,2,3⟩,⟨1,2,4⟩,⟨2,2,1⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 170 => [⟨0,0,4⟩,⟨0,1,3⟩,⟨0,2,2⟩,⟨1,2,5⟩,⟨2,2,1⟩]
  | 171 => [⟨0,1,5⟩,⟨1,1,1⟩,⟨0,1,1⟩,⟨1,2,3⟩,⟨0,0,1⟩,⟨0,2,2⟩,⟨2,2,2⟩]
  | 172 => [⟨0,1,3⟩,⟨1,1,2⟩,⟨0,1,2⟩,⟨1,2,3⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 173 => [⟨2,2,7⟩,⟨1,1,5⟩,⟨0,0,3⟩]
  | 174 => [⟨2,2,7⟩,⟨1,1,5⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 175 => [⟨2,2,7⟩,⟨1,1,5⟩,⟨0,1,2⟩,⟨0,0,1⟩]
  | 176 => [⟨2,2,7⟩,⟨0,1,4⟩,⟨1,1,2⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 177 => [⟨2,2,7⟩,⟨0,1,5⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩]
  | 178 => [⟨2,2,6⟩,⟨1,2,2⟩,⟨0,1,4⟩,⟨1,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 179 => [⟨1,1,5⟩,⟨1,2,3⟩,⟨0,2,4⟩,⟨2,2,1⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 180 => [⟨1,1,5⟩,⟨0,1,2⟩,⟨0,2,2⟩,⟨1,2,1⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 181 => [⟨0,1,5⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,2,3⟩,⟨1,1,1⟩,⟨1,2,2⟩,⟨2,2,2⟩]
  | 182 => [⟨0,1,3⟩,⟨0,0,2⟩,⟨0,1,2⟩,⟨0,2,3⟩,⟨1,2,4⟩,⟨2,2,1⟩]
  | 183 => [⟨0,0,7⟩,⟨1,1,2⟩,⟨0,2,1⟩,⟨2,2,5⟩]
  | 184 => [⟨0,0,7⟩,⟨0,2,2⟩,⟨2,2,5⟩,⟨1,1,1⟩]
  | 185 => [⟨0,0,7⟩,⟨0,2,3⟩,⟨2,2,4⟩,⟨1,1,1⟩]
  | 186 => [⟨0,0,7⟩,⟨0,2,3⟩,⟨2,2,4⟩,⟨1,2,1⟩]
  | 187 => [⟨0,0,7⟩,⟨0,2,3⟩,⟨2,2,3⟩,⟨1,2,2⟩]
  | 188 => [⟨0,0,7⟩,⟨1,2,6⟩,⟨2,2,2⟩]
  | 189 => [⟨0,1,11⟩,⟨2,2,3⟩,⟨0,2,1⟩]
  | 190 => [⟨0,0,7⟩,⟨1,2,3⟩,⟨2,2,2⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨2,2,1⟩]
  | 191 => [⟨2,2,7⟩,⟨0,0,4⟩,⟨0,1,2⟩,⟨1,1,2⟩]
  | 192 => [⟨2,2,7⟩,⟨1,1,3⟩,⟨0,1,3⟩,⟨0,0,2⟩]
  | 193 => [⟨2,2,7⟩,⟨1,1,3⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,1,2⟩,⟨0,0,1⟩]
  | 194 => [⟨2,2,7⟩,⟨1,1,2⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,1,3⟩,⟨0,0,1⟩]
  | 195 => [⟨2,2,7⟩,⟨0,1,1⟩,⟨0,2,1⟩,⟨0,1,3⟩,⟨1,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
  | 196 => [⟨0,1,6⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,7⟩]
  | 197 => [⟨0,0,5⟩,⟨0,2,5⟩,⟨1,2,3⟩,⟨1,1,1⟩,⟨2,2,1⟩]
  | 198 => [⟨0,0,5⟩,⟨0,2,5⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 199 => [⟨2,2,7⟩,⟨0,0,4⟩,⟨1,1,4⟩]
  | 200 => [⟨2,2,7⟩,⟨0,0,4⟩,⟨0,1,1⟩,⟨1,1,3⟩]
  | 201 => [⟨2,2,7⟩,⟨0,0,4⟩,⟨1,2,1⟩,⟨0,1,2⟩,⟨1,1,1⟩]
  | 202 => [⟨2,2,7⟩,⟨0,0,3⟩,⟨1,2,1⟩,⟨0,1,3⟩,⟨1,1,1⟩]
  | 203 => [⟨2,2,7⟩,⟨0,0,2⟩,⟨1,2,1⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 204 => [⟨2,2,7⟩,⟨0,2,1⟩,⟨0,1,4⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩]
  | 205 => [⟨2,2,6⟩,⟨0,2,2⟩,⟨0,0,1⟩,⟨1,2,1⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 206 => [⟨0,0,4⟩,⟨0,2,6⟩,⟨1,1,3⟩,⟨1,2,2⟩]
  | 207 => [⟨0,0,4⟩,⟨0,2,6⟩,⟨1,2,3⟩,⟨1,1,2⟩]
  | 208 => [⟨0,0,4⟩,⟨0,2,6⟩,⟨1,2,4⟩,⟨1,1,1⟩]
  | 209 => [⟨0,2,14⟩,⟨1,2,1⟩]
  | 210 => [⟨1,1,7⟩,⟨2,2,5⟩,⟨0,2,1⟩,⟨0,0,2⟩]
  | 211 => [⟨1,1,7⟩,⟨2,2,4⟩,⟨0,2,2⟩,⟨0,0,2⟩]
  | 212 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,3⟩,⟨2,2,2⟩]
  | 213 => [⟨1,1,7⟩,⟨0,0,3⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨0,2,2⟩,⟨2,2,1⟩]
  | 214 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨0,2,3⟩,⟨2,2,1⟩]
  | 215 => [⟨1,1,7⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 216 => [⟨0,2,6⟩,⟨0,1,1⟩,⟨1,1,7⟩,⟨2,2,1⟩]
  | 217 => [⟨2,2,5⟩,⟨1,2,5⟩,⟨0,1,3⟩,⟨0,0,1⟩,⟨1,1,1⟩]
  | 218 => [⟨2,2,5⟩,⟨1,2,5⟩,⟨0,1,4⟩,⟨0,0,1⟩]
  | 219 => [⟨1,2,14⟩,⟨0,0,1⟩]
  | 220 => [⟨1,2,15⟩]
  | 221 => [⟨1,1,7⟩,⟨2,2,7⟩,⟨0,0,1⟩]
  | 222 => [⟨1,1,7⟩,⟨2,2,6⟩,⟨0,2,1⟩,⟨0,0,1⟩]
  | 223 => [⟨1,1,7⟩,⟨2,2,4⟩,⟨0,2,3⟩,⟨0,0,1⟩]
  | 224 => [⟨1,1,7⟩,⟨0,2,4⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,2⟩]
  | 225 => [⟨1,1,7⟩,⟨0,2,4⟩,⟨0,0,1⟩,⟨0,2,2⟩,⟨2,2,1⟩]
  | 226 => [⟨0,1,7⟩,⟨2,2,7⟩,⟨1,1,1⟩]
  | 227 => [⟨1,1,6⟩,⟨0,1,1⟩,⟨0,2,2⟩,⟨1,2,1⟩,⟨0,2,4⟩,⟨2,2,1⟩]
  | 228 => [⟨1,1,5⟩,⟨0,1,2⟩,⟨1,2,2⟩,⟨0,2,5⟩,⟨2,2,1⟩]
  | 229 => [⟨0,1,4⟩,⟨0,0,1⟩,⟨0,1,2⟩,⟨0,2,3⟩,⟨2,2,3⟩,⟨1,2,1⟩,⟨1,1,1⟩]
  | 230 => [⟨0,1,4⟩,⟨0,0,1⟩,⟨0,1,2⟩,⟨0,2,3⟩,⟨1,1,1⟩,⟨1,2,2⟩,⟨2,2,2⟩]
  | 231 => [⟨1,2,13⟩,⟨0,0,2⟩]
  | 232 => [⟨2,2,7⟩,⟨1,1,5⟩,⟨0,1,1⟩,⟨0,0,2⟩]
  | 233 => [⟨2,2,7⟩,⟨1,1,4⟩,⟨0,1,2⟩,⟨0,0,2⟩]
  | 234 => [⟨2,2,7⟩,⟨0,0,3⟩,⟨0,1,3⟩,⟨1,1,2⟩]
  | 235 => [⟨2,2,7⟩,⟨0,0,3⟩,⟨0,1,1⟩,⟨1,2,1⟩,⟨0,1,2⟩,⟨1,1,1⟩]
  | 236 => [⟨2,2,7⟩,⟨0,0,2⟩,⟨0,1,1⟩,⟨1,2,1⟩,⟨0,1,3⟩,⟨1,1,1⟩]
  | 237 => [⟨2,2,7⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨1,2,1⟩,⟨0,1,4⟩,⟨1,1,1⟩]
  | 238 => [⟨0,1,6⟩,⟨0,2,1⟩,⟨2,2,7⟩,⟨1,1,1⟩]
  | 239 => [⟨1,1,5⟩,⟨1,2,5⟩,⟨0,2,3⟩,⟨0,0,1⟩,⟨2,2,1⟩]
  | 240 => [⟨1,1,5⟩,⟨1,2,5⟩,⟨0,2,4⟩,⟨0,0,1⟩]
  | 241 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,2⟩,⟨2,2,4⟩]
  | 242 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,3⟩,⟨2,2,3⟩]
  | 243 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,4⟩,⟨2,2,2⟩]
  | 244 => [⟨1,1,7⟩,⟨0,2,3⟩,⟨0,0,1⟩,⟨0,2,2⟩,⟨2,2,2⟩]
  | 245 => [⟨1,1,7⟩,⟨0,2,2⟩,⟨0,0,1⟩,⟨1,2,1⟩,⟨0,2,3⟩,⟨2,2,1⟩]
  | 246 => [⟨1,1,7⟩,⟨0,2,3⟩,⟨2,2,2⟩,⟨0,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]
  | 247 => [⟨1,1,7⟩,⟨0,2,6⟩,⟨2,2,2⟩]
  | 248 => [⟨0,2,7⟩,⟨1,1,7⟩,⟨2,2,1⟩]
  | 249 => [⟨1,1,7⟩,⟨0,0,2⟩,⟨0,2,1⟩,⟨2,2,5⟩]
  | 250 => [⟨1,1,7⟩,⟨1,2,3⟩,⟨2,2,4⟩,⟨0,0,1⟩]
  | 251 => [⟨1,1,7⟩,⟨1,2,3⟩,⟨2,2,4⟩,⟨0,2,1⟩]
  | 252 => [⟨1,1,7⟩,⟨1,2,3⟩,⟨2,2,3⟩,⟨0,2,2⟩]
  | 253 => [⟨0,1,11⟩,⟨2,2,3⟩,⟨1,2,1⟩]
  | _ => []
private def word0_0 : ℕ := 0xb42a09c240841e06c180541203c0c0240600c00
private def word0_1 : ℕ := 0xb42a09c450841e06c181083f0f0390d8330c000
private def word0_2 : ℕ := 0xb42a09c630841e1805d16857150511384b0c048
private def word0_3 : ℕ := 0x21c2a09c63210811f87b1e0751c86f1b04b1a466
private def word0_4 : ℕ := 0xb42a09ca52889f2709905412258932408d22800
private def word0_5 : ℕ := 0xb42a09c632e8b72d0b1054ae2aca82408d22800
private def word0_6 : ℕ := 0xb82b0a0d233ccc324c630cc02f4a82408d0c048
private def word0_7 : ℕ := 0xb42a09c632889f3c0ed3a8e7390e1378db360d5
private def word0_8 : ℕ := 0xb82b0a10e42d082d105408ff3f0f93d8f3360d5
private def word0_9 : ℕ := 0x4bc2a09c632112c4a52648d204751a45cdb45111
private def word1_0 : ℕ := 0xb42a09c450841e06c181083f0f0390d8330c000
private def word1_1 : ℕ := 0xb42a09c630841e1805d16857150511384b0c048
private def word1_2 : ℕ := 0x21c2a09c63210811f87b1e0751c86f1b04b1a466
private def word1_3 : ℕ := 0x5414d09c632114a51d445053e1c86f4ed384d532
private def word1_4 : ℕ := 0xb42a09c632e8b72d0b1054ae2aca82408d22800
private def word1_5 : ℕ := 0xd233ccc324c630cc02f4a82408d0c048
private def word1_6 : ℕ := 0xb82b0a16b5a0cc5956257d5c564a82415654d32
private def word1_7 : ℕ := 0xbc2c0a50e42d082d105408ff3f0f93d8f3360d5
private def word1_8 : ℕ := 0x2202b0a064214826258660d805f57a5dd745c56e
private def word1_9 : ℕ := 0x5454e0a1a7691086859e66d98654f93d99263d8c
private def word2_0 : ℕ := 0xb42a09c630841e1805d16857150511384b0c048
private def word2_1 : ℕ := 0x21c2a09c63210811f87b1e0751c86f1b04b1a466
private def word2_2 : ℕ := 0x5414d09c632114a51d445053e1c86f4ed384d532
private def word2_3 : ℕ := 0x5414d714632114a709bf6f1b96d9b36c1ad4d5aa
private def word2_4 : ℕ := 0x5494f0a4d233ccc324c630cc02f4a82408d0c048
private def word2_5 : ℕ := 0x16b5a0cc5956257d5c564a82415654d32
private def word2_6 : ℕ := 0x5414d71445781dd769d7751d1738a872d56721aa
private def word2_7 : ℕ := 0x5454e71846785de6258660d805f57a5dd745c56e
private def word2_8 : ℕ := 0x5454e0a204805fe769fb7e1f57c9ef7b1e9799e3
private def word2_9 : ℕ := 0x5454e71a2287dfe8721985a13841ef7b20d82a07
private def word3_0 : ℕ := 0x21c2a09c63210811f87b1e0751c86f1b04b1a466
private def word3_1 : ℕ := 0x5414d09c632114a51d445053e1c86f4ed384d532
private def word3_2 : ℕ := 0x5414d714632114a709bf6f1b96d9b36c1ad4d5aa
private def word3_3 : ℕ := 0x5414d716372114a709bf752348c62e8ae28895aa
private def word3_4 : ℕ := 0x5454e7196b5a0cc5956257d5c564a82415654d32
private def word3_5 : ℕ := 0x5414d71445781dd769d7751d1738a872d56721aa
private def word3_6 : ℕ := 0x5414d714a52889f27099752346da3a72d56721aa
private def word3_7 : ℕ := 0x5454e71a04805fe769fb7e1f57c9ef7b1e9799e3
private def word3_8 : ℕ := 0x5414d714452889f94a4f9324991a439023d799e3
private def word3_9 : ℕ := 0x9cd4d71445086709b66a99e649865e96e3d96255
private def word4_0 : ℕ := 0xb42a09ca52889f2709905412258932408d22800
private def word4_1 : ℕ := 0xb42a09c632e8b72d0b1054ae2aca82408d22800
private def word4_2 : ℕ := 0xb82b0a0d233ccc324c630cc02f4a82408d0c048
private def word4_3 : ℕ := 0xb82b0a16b5a0cc5956257d5c564a82415654d32
private def word4_4 : ℕ := 0xb42a09c632889f3c0ed3a8e7390e1378db360d5
private def word4_5 : ℕ := 0x10e42d082d105408ff3f0f93d8f3360d5
private def word4_6 : ℕ := 0xb82b0a0642ecb86258660d805f57a5dd745c56e
private def word4_7 : ℕ := 0x4bc2a09c632112c4a52648d204751a45cdb45111
private def word4_8 : ℕ := 0xbc2c0a5a7691086859e66d98654f93d99263d8c
private def word4_9 : ℕ := 0xa529109c632114aa3a8ba2285a0a7f9f2799d98c
private def word5_0 : ℕ := 0xb42a09c632e8b72d0b1054ae2aca82408d22800
private def word5_1 : ℕ := 0xd233ccc324c630cc02f4a82408d0c048
private def word5_2 : ℕ := 0x16b5a0cc5956257d5c564a82415654d32
private def word5_3 : ℕ := 0x5414d71445781dd769d7751d1738a872d56721aa
private def word5_4 : ℕ := 0x10e42d082d105408ff3f0f93d8f3360d5
private def word5_5 : ℕ := 0x6258660d805f57a5dd745c56e
private def word5_6 : ℕ := 0x204805fe769fb7e1f57c9ef7b1e9799e3
private def word5_7 : ℕ := 0x1a7691086859e66d98654f93d99263d8c
private def word5_8 : ℕ := 0x22287dfe8721985a13841ef7b20d82a07
private def word5_9 : ℕ := 0xa5291ad4a5acaafab2a9a9aa3a80f9a7592a6a97
private def word6_0 : ℕ := 0xa5692718d233ccc324c630cc02f4a82408d0c048
private def word6_1 : ℕ := 0x5494f71d6b5a0cc5956257d5c564a82415654d32
private def word6_2 : ℕ := 0x5414d71445781dd769d7751d1738a872d56721aa
private def word6_3 : ℕ := 0x5414d714a52889f27099752346da3a72d56721aa
private def word6_4 : ℕ := 0x9d14e7184608a716258660d805f57a5dd745c56e
private def word6_5 : ℕ := 0x204805fe769fb7e1f57c9ef7b1e9799e3
private def word6_6 : ℕ := 0x5414d714452889f94a4f9324991a439023d799e3
private def word6_7 : ℕ := 0x5454e71a2287dfe8721985a13841ef7b20d82a07
private def word6_8 : ℕ := 0x9cd4d71445086709b66a99e649865e96e3d96255
private def word6_9 : ℕ := 0xa5291714450841eb42cdb2ac7b12c1afabbae207
private def word7_0 : ℕ := 0xb42a09c632889f3c0ed3a8e7390e1378db360d5
private def word7_1 : ℕ := 0xa56920a10e42d082d105408ff3f0f93d8f3360d5
private def word7_2 : ℕ := 0x4c02b0a0642152d6258660d805f57a5dd745c56e
private def word7_3 : ℕ := 0xb82b0a204805fe769fb7e1f57c9ef7b1e9799e3
private def word7_4 : ℕ := 0x4bc2a09c632112c4a52648d204751a45cdb45111
private def word7_5 : ℕ := 0x1a7691086859e66d98654f93d99263d8c
private def word7_6 : ℕ := 0xa5a930a62287dfe8721985a13841ef7b20d82a07
private def word7_7 : ℕ := 0xa529109c632114aa3a8ba2285a0a7f9f2799d98c
private def word7_8 : ℕ := 0xa5291ad4a5acaafab2a9a9aa3a80f9a7592a6a97
private def word7_9 : ℕ := 0xa5291ad4632114a709bfa9adfb72d9b5ad39da97
private def word8_0 : ℕ := 0xa5692ad90e42d082d105408ff3f0f93d8f3360d5
private def word8_1 : ℕ := 0xa5692ad8a6aceb06258660d805f57a5dd745c56e
private def word8_2 : ℕ := 0xa5a9371e04805fe769fb7e1f57c9ef7b1e9799e3
private def word8_3 : ℕ := 0x5414d714452889f94a4f9324991a439023d799e3
private def word8_4 : ℕ := 0xa5692719a7691086859e66d98654f93d99263d8c
private def word8_5 : ℕ := 0x22287dfe8721985a13841ef7b20d82a07
private def word8_6 : ℕ := 0x9cd4d71445086709b66a99e649865e96e3d96255
private def word8_7 : ℕ := 0xa5291ad4a5acaafab2a9a9aa3a80f9a7592a6a97
private def word8_8 : ℕ := 0xa5291714450841eb42cdb2ac7b12c1afabbae207
private def word8_9 : ℕ := 0xa5291ad4450841e06c18ba2e5b72e2a7592a6a97
private def word9_0 : ℕ := 0x4bc2a09c632112c4a52648d204751a45cdb45111
private def word9_1 : ℕ := 0xa5692ad9a7691086859e66d98654f93d99263d8c
private def word9_2 : ℕ := 0xa56920a22287dfe8721985a13841ef7b20d82a07
private def word9_3 : ℕ := 0x9cd4d71445086709b66a99e649865e96e3d96255
private def word9_4 : ℕ := 0xa529109c632114aa3a8ba2285a0a7f9f2799d98c
private def word9_5 : ℕ := 0xa5291ad4a5acaafab2a9a9aa3a80f9a7592a6a97
private def word9_6 : ℕ := 0xa5291714450841eb42cdb2ac7b12c1afabbae207
private def word9_7 : ℕ := 0xa5291ad4632114a709bfa9adfb72d9b5ad39da97
private def word9_8 : ℕ := 0xa5291ad4450841e06c18ba2e5b72e2a7592a6a97
private def word9_9 : ℕ := 0xa5291ad6f72114a709bfa9ae5bd2f1bbad3bae97
private def table (i j:Fin 10) : ℕ :=
  match i.val,j.val with
  | 0,0 => word0_0
  | 0,1 => word0_1
  | 0,2 => word0_2
  | 0,3 => word0_3
  | 0,4 => word0_4
  | 0,5 => word0_5
  | 0,6 => word0_6
  | 0,7 => word0_7
  | 0,8 => word0_8
  | 0,9 => word0_9
  | 1,0 => word1_0
  | 1,1 => word1_1
  | 1,2 => word1_2
  | 1,3 => word1_3
  | 1,4 => word1_4
  | 1,5 => word1_5
  | 1,6 => word1_6
  | 1,7 => word1_7
  | 1,8 => word1_8
  | 1,9 => word1_9
  | 2,0 => word2_0
  | 2,1 => word2_1
  | 2,2 => word2_2
  | 2,3 => word2_3
  | 2,4 => word2_4
  | 2,5 => word2_5
  | 2,6 => word2_6
  | 2,7 => word2_7
  | 2,8 => word2_8
  | 2,9 => word2_9
  | 3,0 => word3_0
  | 3,1 => word3_1
  | 3,2 => word3_2
  | 3,3 => word3_3
  | 3,4 => word3_4
  | 3,5 => word3_5
  | 3,6 => word3_6
  | 3,7 => word3_7
  | 3,8 => word3_8
  | 3,9 => word3_9
  | 4,0 => word4_0
  | 4,1 => word4_1
  | 4,2 => word4_2
  | 4,3 => word4_3
  | 4,4 => word4_4
  | 4,5 => word4_5
  | 4,6 => word4_6
  | 4,7 => word4_7
  | 4,8 => word4_8
  | 4,9 => word4_9
  | 5,0 => word5_0
  | 5,1 => word5_1
  | 5,2 => word5_2
  | 5,3 => word5_3
  | 5,4 => word5_4
  | 5,5 => word5_5
  | 5,6 => word5_6
  | 5,7 => word5_7
  | 5,8 => word5_8
  | 5,9 => word5_9
  | 6,0 => word6_0
  | 6,1 => word6_1
  | 6,2 => word6_2
  | 6,3 => word6_3
  | 6,4 => word6_4
  | 6,5 => word6_5
  | 6,6 => word6_6
  | 6,7 => word6_7
  | 6,8 => word6_8
  | 6,9 => word6_9
  | 7,0 => word7_0
  | 7,1 => word7_1
  | 7,2 => word7_2
  | 7,3 => word7_3
  | 7,4 => word7_4
  | 7,5 => word7_5
  | 7,6 => word7_6
  | 7,7 => word7_7
  | 7,8 => word7_8
  | 7,9 => word7_9
  | 8,0 => word8_0
  | 8,1 => word8_1
  | 8,2 => word8_2
  | 8,3 => word8_3
  | 8,4 => word8_4
  | 8,5 => word8_5
  | 8,6 => word8_6
  | 8,7 => word8_7
  | 8,8 => word8_8
  | 8,9 => word8_9
  | 9,0 => word9_0
  | 9,1 => word9_1
  | 9,2 => word9_2
  | 9,3 => word9_3
  | 9,4 => word9_4
  | 9,5 => word9_5
  | 9,6 => word9_6
  | 9,7 => word9_7
  | 9,8 => word9_8
  | 9,9 => word9_9
  | _,_ => 0
private def lookup (i j:Fin 10) (c:Fin 16) := ((table i j) >>> (10*c.val))%1024
private def orient (i j:Fin 10) (c:Fin 16) : Fin 3 := ⟨lookup i j c%3,Nat.mod_lt _ (by decide)⟩
private def steps (i j:Fin 10) (c:Fin 16) := schedule (lookup i j c/3)
private def Valid (i j:Fin 10) (c:Fin 16) : Prop :=
  ¬Exceptional (shape i) (shape j) c.val →
    run (fun r=> shape i r+shape j (r-orient i j c)) (15-c.val) c.val (steps i j c)=true
private instance (i j:Fin 10) (c:Fin 16) : Decidable (Valid i j c) := by unfold Valid;infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid0 : ∀j c,Valid 0 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid1 : ∀j c,Valid 1 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid2 : ∀j c,Valid 2 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid3 : ∀j c,Valid 3 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid4 : ∀j c,Valid 4 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid5 : ∀j c,Valid 5 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid6 : ∀j c,Valid 6 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid7 : ∀j c,Valid 7 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid8 : ∀j c,Valid 8 j c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem valid9 : ∀j c,Valid 9 j c := by decide +kernel
private theorem valid : ∀i j c,Valid i j c := by
  intro i
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
private theorem label (a:Fin 3→ℕ) (mass:(∑r,a r)=3) : ∃j,shape j=a := by
  have cap (r:Fin 3) : a r ≤ 3 := by
    rw [←mass]; exact Finset.single_le_sum (fun i _=> Nat.zero_le (a i)) (Finset.mem_univ r)
  let v (r:Fin 3) : Fin 4 := ⟨a r,by have:=cap r;omega⟩
  obtain ⟨j,h⟩:=covers v mass
  exact ⟨j,funext h⟩

theorem choose (a b : Fin 3 → ℕ) (ma : (∑r,a r)=3) (mb : (∑r,b r)=3)
    (c:ℕ) (hc:c ≤ 15) (ok:¬Exceptional a b c) :
    ∃e:Fin 3,∃s,run (fun r=> a r+b (r-e)) (15-c) c s=true := by
  obtain ⟨i,rfl⟩:=label a ma
  obtain ⟨j,rfl⟩:=label b mb
  let k:Fin 16:=⟨c,by omega⟩
  exact ⟨orient i j k,steps i j k,valid i j k ok⟩
end Toroidal54TwoSchedule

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

namespace ToroidalSide54Two
open Finset ToroidalThreeHorizontal Toroidal54Execute ToroidalSide54Lane ToroidalLinkedPairs
open ToroidalSide54TwoGeometry
variable {I:Type*} [LinearOrder I]

def Used (R:I→Finset K) (U:Finset I) (h:I→K) := U.biUnion (fun i=> shift (R i) (h i))
def Apart (R:I→Finset K) (U:Finset I) (h:I→K) : Prop :=
  ∀i∈U,∀j∈U,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))
def WithRoom (R:I→Finset K) (C:Finset I) (a b:I) (d:ℕ) : Prop :=
  ∃h:I→K,Apart R (insert a (insert b C)) h ∧ occ (Used R (insert a (insert b C)) h) 2 ≤ d

private theorem extend (R:I→Finset K) (U M:Finset I) (h:I→K) (dis:Disjoint U M)
    (old:Apart R U h) (extra:Clear R M (Used R U h)) : joint R (U∪M) := by
  have both:=glue R U M ∅ h dis (fun _ _=> by simp) old (by simpa [Used] using extra)
  obtain ⟨g,_,ok⟩:=both
  exact ⟨g,ok⟩

theorem finish_lane (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (M C:Finset I) (a b:I) (d:ℕ)
    (dis:Disjoint (insert a (insert b C)) M) (pairs:∀i∈M,(R i).card=2)
    (mono:∀i∈M,∃r:L,∀x∈R i,lane x=r) (good:∀i∈M,Toroidal54Loops.Good (R i))
    (cap:(M.card ≤ 5 ∧ d ≤ 2) ∨ (M.card ≤ 4 ∧ d ≤ 3)) (old:WithRoom R C a b d) :
    joint R ((insert a (insert b C))∪M) := by
  obtain ⟨h,apart,bound⟩:=old
  let O:=Used R (insert a (insert b C)) h
  have fits:Toroidal54Mono.Fits M.card (slice O 2).card := by
    change (slice O 2).card ≤ d at bound
    unfold Toroidal54Mono.Fits
    omega
  obtain ⟨g,away,added,_⟩:=Toroidal54Mono.batch seven R M O 2 pairs mono fits (fun _ i hi=> good i hi)
  exact extend R _ M h dis apart ⟨g,away,added⟩

private theorem two_rows (R:I→Finset K) (a b:I) (ab:a≠b) (t:K) (sep:Disjoint (R a) (shift (R b) t)) :
    ∃h:I→K,Apart R {a,b} h ∧ Used R {a,b} h=R a∪shift (R b) t := by
  classical
  let h:I→K:=fun i=> if i=b then t else 0
  have z:shift (R a) 0=R a:=by
    ext x
    constructor
    · intro mem
      obtain ⟨u,hu,eq⟩:=mem_map.mp mem
      change u+0=x at eq
      rw [add_zero] at eq
      exact eq ▸ hu
    · intro hx
      exact mem_map.mpr ⟨x,hx,show x+0=x from add_zero x⟩
  have left:shift (R a) (h a)=R a:=by simpa [h,ab] using z
  have right:shift (R b) (h b)=shift (R b) t:=by simp [h]
  refine ⟨h,?_,?_⟩
  · intro i hi j hj ne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ne rfl).elim
    · simpa only [left,right] using sep
    · simpa only [left,right] using sep.symm
    · exact (ne rfl).elim
  · simp [Used,left,right]

theorem scheduled (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (M C:Finset I) (a b:I)
    (ab:a≠b) (dis:Disjoint M C) (fresh:Disjoint ({a,b}:Finset I) (M∪C))
    (total:M.card=15-C.card) (small:C.card ≤ 15) (two:∀i∈M∪C,(R i).card=2)
    (sizeA:(R a).card=3) (sizeB:(R b).card=3)
    (mono:∀i∈M,∃r:L,∀x∈R i,lane x=r) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (good:∀i∈M,Toroidal54Loops.Good (R i))
    (regular:¬Toroidal54TwoSchedule.Exceptional (occ (R a)) (occ (R b)) C.card) :
    joint R (({a,b}:Finset I)∪(M∪C)) := by
  obtain ⟨e,steps,ok⟩:=Toroidal54TwoSchedule.choose (occ (R a)) (occ (R b))
    ((lane_sum _).trans sizeA) ((lane_sum _).trans sizeB) C.card small regular
  obtain ⟨t,sep,counts⟩:=place (R a) (R b) sizeA sizeB e
  obtain ⟨h,old,used⟩:=two_rows R a b ab t sep
  apply extend R {a,b} (M∪C) h fresh old
  rw [used]
  exact execute seven R M C _ steps dis two mono cross good (by rwa [counts,total])

end ToroidalSide54Two

namespace ToroidalSide18Seven
open Finset ToroidalThreeHorizontal
abbrev G := Fin 18
abbrev D := Fin 8

def gap (d : D) : G := Fin.ofNat 18 (d.val+1+(if d.val < 5 then 0 else 1))
def digit (w : ℕ) (i : Fin 7) : ℕ := w >>> (8*i.val)
def rankOf (w : ℕ) (i : Fin 7) : D := Fin.ofNat 8 (digit w i >>> 5)
def start (w : ℕ) (i : Fin 7) : G := Fin.ofNat 18 (digit w i%32)
def point (w : ℕ) (j : Fin 14) : G :=
  let i:=Fin.ofNat 7 j.val
  if j.val < 7 then start w i else start w i+gap (rankOf w i)
def supply (w : ℕ) (d : D) : ℕ := (univ.filter (fun i=> rankOf w i=d)).card
def valid (w : ℕ) : Bool := decide (List.ofFn (point w)).Nodup
def audit : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => decide (List.ofFn (supply w)=v) && valid w && audit vs ws
  | _,_ => false

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem audit_sound {vs : List (List ℕ)} {ws : List ℕ} (ok : audit vs ws=true) :
    ∀v∈vs,∃w, List.ofFn (supply w)=v ∧ Function.Injective (point w) := by
  induction vs generalizing ws with
  | nil => simp
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ex,rest⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨cv,good⟩:=Bool.and_eq_true_iff.mp ex
      intro y hy
      rcases List.mem_cons.mp hy with rfl|later
      · exact ⟨w,of_decide_eq_true cv,List.nodup_ofFn.mp (of_decide_eq_true good)⟩
      · exact ih rest y later

private theorem normalize : ∀u v:G,u≠v → (u-v).val≠6 → (u-v).val≠12 →
    ∃d:D,v=u+gap d ∨ u=v+gap d := by decide +kernel

private theorem positions (w : ℕ) (i : Fin 7) (z : G)
    (hit : z∈shift ({0,gap (rankOf w i)}:Finset G) (start w i)) :
    ∃a:Fin 14,Fin.ofNat 7 a.val=i ∧ point w a=z := by
  obtain ⟨b,hb,e⟩:=mem_map.mp hit
  change b+start w i=z at e
  have small:=i.isLt
  rcases mem_insert.mp hb with zero|last
  · let a:Fin 14:=⟨i.val,by omega⟩
    have id : Fin.ofNat 7 a.val=i := Fin.ext (Nat.mod_eq_of_lt small)
    refine ⟨a,id,?_⟩
    simpa [point,a,small,id,zero] using e
  · let a:Fin 14:=⟨i.val+7,by omega⟩
    have id : Fin.ofNat 7 a.val=i := Fin.ext (by change (i.val+7)%7=i.val; simp [Nat.mod_eq_of_lt small])
    refine ⟨a,id,?_⟩
    have h:a.val ≥ 7 := by dsimp [a];omega
    simp only [point,if_neg (Nat.not_lt_of_ge h),id]
    simpa [mem_singleton.mp last,add_comm] using e

/-- A finite occupancy record supplies enough disjoint slots for arbitrary
row labels, including multiplicities of identical gaps. -/
theorem of_cover (cover : ∀v∈parts 8 7,∃w,List.ofFn (supply w)=v ∧ Function.Injective (point w))
    {I : Type*} [DecidableEq I] (s : Finset I) (R : I → Finset G) (small : s.card ≤ 7)
    (pairs : ∀i∈s,(R i).card=2)
    (good : ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) :
    ToroidalLinkedPairs.joint R s := by
  classical
  have norm (i : I) : ∃d:D,∃o:G, i∈s → shift (R i) o=({0,gap d}:Finset G) := by
    by_cases hi:i∈s
    · obtain ⟨a,b,ne,ab⟩:=card_eq_two.mp (pairs i hi)
      have eq := good i hi a (ab ▸ mem_insert_self a _) b (ab ▸ mem_insert_of_mem (mem_singleton_self b)) ne
      obtain ⟨d,e|e⟩:=normalize a b ne eq.1 eq.2
      · refine ⟨d,-a,fun _=>?_⟩
        rw [ab,e];ext z
        simp [shift,Equiv.toEmbedding_apply,add_comm,add_left_comm]
      · refine ⟨d,-b,fun _=>?_⟩
        rw [ab,e];ext z
        simp [shift,Equiv.toEmbedding_apply,add_comm,add_left_comm,or_comm]
    · exact ⟨0,0,fun h=>(hi h).elim⟩
  choose k o same using norm
  let used (d:D):=s.filter (fun i=> k i=d)
  let demand (d:D):=(used d).card+if d=0 then 7-s.card else 0
  have mass : (∑d:D,(used d).card)=s.card := by
    simpa [used] using sum_card_fiberwise_eq_card_filter s (univ : Finset D) k
  have length : (List.ofFn demand).length=8 := by simp
  have total : (List.ofFn demand).sum=7 := by
    rw [List.sum_ofFn]
    simp only [demand,sum_add_distrib,mass]
    simp [small]
  have mem:=parts_mem (List.ofFn demand)
  rw [length,total] at mem
  obtain ⟨w,eq,inject⟩:=cover _ mem
  have cap (d:D) : (used d).card ≤ supply w d := by
    have e:=List.ofFn_injective eq
    have t:=congrFun e d
    change supply w d=(used d).card+_ at t
    omega
  let avail (d:D):=univ.filter (fun j:Fin 7=> rankOf w j=d)
  have chooseSlots (d:D) : ∃f:used d ↪ Fin 7, Set.range f⊆(avail d : Set _) :=
    Function.Embedding.exists_of_card_le_finset (by simpa [avail,supply] using cap d)
  choose f ff using chooseSlots
  let slot (i:I):Fin 7:=if hi:i∈s then f (k i) ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩ else 0
  have kind (i:I) (hi:i∈s) : rankOf w (slot i)=k i := by
    dsimp only [slot];rw [dif_pos hi]
    exact (mem_filter.mp (ff _ ⟨_,rfl⟩)).2
  have castSlot (i:I) (hi:i∈s) (d:D) (e:k i=d) :
      slot i=f d ⟨i,mem_filter.mpr ⟨hi,e⟩⟩ := by
    subst d;dsimp only [slot];rw [dif_pos hi]
  have slots : Set.InjOn slot (s : Set I) := by
    intro i hi j hj eq
    have sameKind : k i=k j := (kind i hi).symm.trans ((congrArg (rankOf w) eq).trans (kind j hj))
    let a:used (k j):=⟨i,mem_filter.mpr ⟨hi,sameKind⟩⟩
    let b:used (k j):=⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    have left : slot i=f (k j) a := castSlot i hi (k j) sameKind
    have right : slot j=f (k j) b := castSlot j hj (k j) rfl
    exact congrArg Subtype.val ((f _).injective (left.symm.trans (eq.trans right)))
  refine ⟨fun i=> o i+start w (slot i),?_⟩
  intro i hi j hj ne
  rw [←ToroidalLinkedPairs.shift_twice,←ToroidalLinkedPairs.shift_twice,same i hi,same j hj,←kind i hi,←kind j hj]
  apply disjoint_left.mpr
  intro z iz jz
  obtain ⟨a,aa,ea⟩:=positions w (slot i) z iz
  obtain ⟨b,bb,eb⟩:=positions w (slot j) z jz
  have eq:=inject (ea.trans eb.symm)
  exact ne (slots hi hj (aa.symm.trans ((congrArg (fun z:Fin 14=> Fin.ofNat 7 z.val) eq).trans bb)))

end ToroidalSide18Seven

namespace ToroidalSide18Seven
def prefixCover (pre : List ℕ) (k s : ℕ) : Prop :=
  ∀v∈parts k s,∃w,List.ofFn (supply w)=pre++v ∧ Function.Injective (point w)
theorem prefix_of_audit {pre : List ℕ} {k s : ℕ} {ws : List ℕ}
    (h : audit ((parts k s).map (pre++·)) ws=true) : prefixCover pre k s := by
  intro v hv
  exact audit_sound h _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
theorem prefix_step {pre : List ℕ} {k s : ℕ}
    (h : ∀ a:ℕ,a ≤ s → prefixCover (pre++[a]) k (s-a)) : prefixCover pre (k+1) s := by
  intro v hv
  obtain ⟨a,ha,hs⟩:=List.mem_flatMap.mp hv
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
  simpa only [List.append_assoc,List.singleton_append] using
    h a (by have := List.mem_range.mp ha; omega) t ht
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000000 : prefixCover [0,0,0,0,0,0] 2 7 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2e1e0,0xe6e5e4e3e2e1c0,0xe6e5e4e3e2c1c0,0xe6e5e4e3c2c1c0,0xe6e5e4c3c2c1c0,0xe6e5c4c3c2c1c0,0xe6c5c4c3c2c1c0,0xc6c5c4c3c2c1c0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000001 : prefixCover [0,0,0,0,0,1] 2 6 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2e1a0,0xe6e5e4e3e2c1a0,0xe6e5e4e3c2c1a0,0xe6e5e4c3c2c1a0,0xe6e5c4c3c2c1a0,0xe6c5c4c3c2c1a0,0xc6c5c4c3c2c1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000002 : prefixCover [0,0,0,0,0,2] 2 5 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2a1a0,0xe6e5e4e3c2a1a0,0xe6e5e4c3c2a1a0,0xe6e5c4c3c2a1a0,0xe6c5c4c3c2a1a0,0xc6c5c4c3c2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000003 : prefixCover [0,0,0,0,0,3] 2 4 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3a2a1a0,0xe6e5e4c3a2a1a0,0xe6e5c4c3a2a1a0,0xe6c5c4c3a2a1a0,0xc6c5c4c3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000004 : prefixCover [0,0,0,0,0,4] 2 3 := by
  apply prefix_of_audit (ws:=[0xe6e5e4a3a2a1a0,0xe6e5c4a3a2a1a0,0xe6c5c4a3a2a1a0,0xc6c5c4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000005 : prefixCover [0,0,0,0,0,5] 2 2 := by
  apply prefix_of_audit (ws:=[0xe6e5a4a3a2a1a0,0xe6c5a4a3a2a1a0,0xc6c5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000006 : prefixCover [0,0,0,0,0,6] 2 1 := by
  apply prefix_of_audit (ws:=[0xe6a5a4a3a2a1a0,0xc6a5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000007 : prefixCover [0,0,0,0,0,7] 2 0 := by
  apply prefix_of_audit (ws:=[0xa6a5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00001 : prefixCover [0,0,0,0,1] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e4e3e2e180,0xe7e6e4e3e2c180,0xe7e6e4e3c2c180,0xe7e6e4c3c2c180,0xe7e6c4c3c2c180,0xe7c6c4c3c2c180,0xc7c6c4c3c2c180,0xe7e6e4e3e2a180,0xe7e6e4e3c2a180,0xe7e6e4c3c2a180,0xe7e6c4c3c2a180,0xe7c6c4c3c2a180,0xc7c6c4c3c2a180,0xe7e6e4e3a2a180,0xe7e6e4c3a2a180,0xe7e6c4c3a2a180,0xe7c6c4c3a2a180,0xc7c6c4c3a2a180,0xe7e6e4a3a2a180,0xe7e6c4a3a2a180,0xe7c6c4a3a2a180,0xc7c6c4a3a2a180,0xe7e6a4a3a2a180,0xe7c6a4a3a2a180,0xc7c6a4a3a2a180,0xe7a6a4a3a2a180,0xc7a6a4a3a2a180,0xa7a6a4a3a2a180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00002 : prefixCover [0,0,0,0,2] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3e28180,0xe8e7e4e3c28180,0xe8e7e4c3c28180,0xe8e7c4c3c28180,0xe8c7c4c3c28180,0xc8c7c4c3c28180,0xe8e7e4e3a28180,0xe8e7e4c3a28180,0xe8e7c4c3a28180,0xe8c7c4c3a28180,0xc8c7c4c3a28180,0xe8e7e4a3a28180,0xe8e7c4a3a28180,0xe8c7c4a3a28180,0xc8c7c4a3a28180,0xe8e7a4a3a28180,0xe8c7a4a3a28180,0xc8c7a4a3a28180,0xe8a7a4a3a28180,0xc8a7a4a3a28180,0xa8a7a4a3a28180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00003 : prefixCover [0,0,0,0,3] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2848180,0xe7e4e2c9838180,0xe4e3c9c8828180,0xe4c9c8c3828180,0xc9c8c4c3828180,0xe8e4e3a9828180,0xe4e3c9a8828180,0xe4c9c8a3828180,0xc9c8c4a3828180,0xe8e4a9a3828180,0xe4c9a8a3828180,0xc9c8a4a3828180,0xe8a9a4a3828180,0xc9a8a4a3828180,0xa9a8a4a3828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00004 : prefixCover [0,0,0,0,4] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e4e389828180,0xe8e4c389828180,0xe3cec988828180,0xc9c4c388828180,0xe8e4a389828180,0xe3c8aa84828180,0xc8c3aa84828180,0xe4aaa983828180,0xc4aaa983828180,0xaaa9a483828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00005 : prefixCover [0,0,0,0,5] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38a84828180,0xe4c98a83828180,0xc9c48a83828180,0xe4aa8983828180,0xc4aa8983828180,0xaaa48983828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00006 : prefixCover [0,0,0,0,6] 3 1 := by
  apply prefix_of_audit (ws:=[0xe48a8983828180,0xc48a8983828180,0xaa8b8483828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00007 : prefixCover [0,0,0,0,7] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b8a8483828180])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00010 : prefixCover [0,0,0,1,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e3e2e160,0xe7e6e5e3e2c160,0xe7e6e5e3c2c160,0xe7e6e5c3c2c160,0xe7e6c5c3c2c160,0xe7c6c5c3c2c160,0xc7c6c5c3c2c160,0xe7e6e5e3e2a160,0xe7e6e5e3c2a160,0xe7e6e5c3c2a160,0xe7e6c5c3c2a160,0xe7c6c5c3c2a160,0xc7c6c5c3c2a160,0xe7e6e5e3a2a160,0xe7e6e5c3a2a160,0xe7e6c5c3a2a160,0xe7c6c5c3a2a160,0xc7c6c5c3a2a160,0xe7e6e5a3a2a160,0xe7e6c5a3a2a160,0xe7c6c5a3a2a160,0xc7c6c5a3a2a160,0xe7e6a5a3a2a160,0xe7c6a5a3a2a160,0xc7c6a5a3a2a160,0xe7a6a5a3a2a160,0xc7a6a5a3a2a160,0xa7a6a5a3a2a160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00011 : prefixCover [0,0,0,1,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3e28160,0xe8e7e5e3c28160,0xe8e7e5c3c28160,0xe8e7c5c3c28160,0xe8c7c5c3c28160,0xc8c7c5c3c28160,0xe8e7e5e3a28160,0xe8e7e5c3a28160,0xe8e7c5c3a28160,0xe8c7c5c3a28160,0xc8c7c5c3a28160,0xe8e7e5a3a28160,0xe8e7c5a3a28160,0xe8c7c5a3a28160,0xc8c7c5a3a28160,0xe8e7a5a3a28160,0xe8c7a5a3a28160,0xc8c7a5a3a28160,0xe8a7a5a3a28160,0xc8a7a5a3a28160,0xa8a7a5a3a28160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00012 : prefixCover [0,0,0,1,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2858160,0xe7e5e2c9838160,0xe5e3c9c8828160,0xe5c9c8c3828160,0xc9c8c5c3828160,0xe8e5e3a9828160,0xe5e3c9a8828160,0xe5c9c8a3828160,0xc9c8c5a3828160,0xe8e5a9a3828160,0xe5c9a8a3828160,0xc9c8a5a3828160,0xe8a9a5a3828160,0xc9a8a5a3828160,0xa9a8a5a3828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00013 : prefixCover [0,0,0,1,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e38a828160,0xe5e3c988828160,0xe3c9c885828160,0xc9c8c385828160,0xe8e3a985828160,0xe3c9a885828160,0xc9c3a885828160,0xe5aaa983828160,0xc5aaa983828160,0xaaa9a583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00014 : prefixCover [0,0,0,1,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38985828160,0xe5c98a83828160,0xc9c58a83828160,0xe5a98a83828160,0xc5aa8983828160,0xaaa58983828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00015 : prefixCover [0,0,0,1,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe58b8a83828160,0xc98b8583828160,0xa98c8583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00016 : prefixCover [0,0,0,1,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b898583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00020 : prefixCover [0,0,0,2,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3e26160,0xe8e7e6e3c26160,0xe8e7e6c3c26160,0xe8e7c6c3c26160,0xe8c7c6c3c26160,0xc8c7c6c3c26160,0xe8e7e6e3a26160,0xe8e7e6c3a26160,0xe8e7c6c3a26160,0xe8c7c6c3a26160,0xc8c7c6c3a26160,0xe8e7e6a3a26160,0xe8e7c6a3a26160,0xe8c7c6a3a26160,0xc8c7c6a3a26160,0xe8e7a6a3a26160,0xe8c7a6a3a26160,0xc8c7a6a3a26160,0xe8a7a6a3a26160,0xc8a7a6a3a26160,0xa8a7a6a3a26160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00021 : prefixCover [0,0,0,2,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe7e6e3e2886160,0xe7e6e2c9836160,0xe6e3c9c8826160,0xe6c9c8c3826160,0xc9c8c6c3826160,0xe8e6e3a9826160,0xe8e6c3a9826160,0xe6c9c8a3826160,0xc9c8c6a3826160,0xe8e6a9a3826160,0xe8c6a9a3826160,0xc9c8a6a3826160,0xe8a9a6a3826160,0xc9a8a6a3826160,0xa9a8a6a3826160])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00022 : prefixCover [0,0,0,2,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e389826160,0xe6e3c988826160,0xe3c9c886826160,0xcdc9c886826160,0xe8e3a986826160,0xe3c9a886826160,0xc9c8a386826160,0xe6aaa983826160,0xc6aaa983826160,0xaaa9a683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00023 : prefixCover [0,0,0,2,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38986826160,0xe6c98b83826160,0xc9c68a83826160,0xe6aa8983826160,0xd0aa8983826160,0xaaa98683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00024 : prefixCover [0,0,0,2,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe68b8983826160,0xc98a8683826160,0xaa898683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00025 : prefixCover [0,0,0,2,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a898683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0003 : prefixCover [0,0,0,3] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2666160,0xe8e3e2c7666160,0xe6e2c9c8636160,0xe3c9c8c7626160,0xc9c8c7c3626160,0xe8e6e2a9636160,0xe7e3c9a8626160,0xe3c9c8a7626160,0xc9c8c7a3626160,0xe8e3a9a7626160,0xe7c9a8a3626160,0xc9c8a7a3626160,0xe8a9a7a3626160,0xc9a8a7a3626160,0xa9a8a7a3626160,0xe8e7e389626160,0xe7e3c988626160,0xe7c9c388626160,0xc9c8c387626160,0xe7e3aa88626160,0xe8c3a987626160,0xc9c8a387626160,0xe8a9a387626160,0xc7aaa983626160,0xaaa9a783626160,0xe7e38988626160,0xe7c98a83626160,0xc9c78b83626160,0xe7aa8983626160,0xc7aa8983626160,0xaaa98783626160,0xe78a8983626160,0xc98a8783626160,0xaa898783626160,0x8a898783626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0004 : prefixCover [0,0,0,4] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e369626160,0xe8e7c369626160,0xe3c9c867626160,0xcdc9c867626160,0xe8e3a967626160,0xe3c9a867626160,0xc9c8a367626160,0xe8a9a367626160,0xc9a8a367626160,0xaaa9a863626160,0xe8e38967626160,0xe3c98867626160,0xc9c88a63626160,0xe8a98a63626160,0xc8aa8963626160,0xaaa98863626160,0xe88a8963626160,0xc98a8863626160,0xaa898863626160,0x8a898863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0005 : prefixCover [0,0,0,5] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e36967626160,0xe3c86967626160,0xc9c86a63626160,0xe8a96a63626160,0xc8aa6963626160,0xaaa96863626160,0xe88a6963626160,0xc98a6863626160,0xaa896863626160,0x8a896863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0006 : prefixCover [0,0,0,6] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6963626160,0xc96a6863626160,0xaa696863626160,0x8a696863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0007 : prefixCover [0,0,0,7] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00100 : prefixCover [0,0,1,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e2e140,0xe7e6e5e4e2c140,0xe7e6e5e4c2c140,0xe7e6e5c4c2c140,0xe7e6c5c4c2c140,0xe7c6c5c4c2c140,0xc7c6c5c4c2c140,0xe7e6e5e4e2a140,0xe7e6e5e4c2a140,0xe7e6e5c4c2a140,0xe7e6c5c4c2a140,0xe7c6c5c4c2a140,0xc7c6c5c4c2a140,0xe7e6e5e4a2a140,0xe7e6e5c4a2a140,0xe7e6c5c4a2a140,0xe7c6c5c4a2a140,0xc7c6c5c4a2a140,0xe7e6e5a4a2a140,0xe7e6c5a4a2a140,0xe7c6c5a4a2a140,0xc7c6c5a4a2a140,0xe7e6a5a4a2a140,0xe7c6a5a4a2a140,0xc7c6a5a4a2a140,0xe7a6a5a4a2a140,0xc7a6a5a4a2a140,0xa7a6a5a4a2a140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00101 : prefixCover [0,0,1,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e28140,0xe8e7e5e4c28140,0xe8e7e5c4c28140,0xe8e7c5c4c28140,0xe8c7c5c4c28140,0xc8c7c5c4c28140,0xe8e7e5e4a28140,0xe8e7e5c4a28140,0xe8e7c5c4a28140,0xe8c7c5c4a28140,0xc8c7c5c4a28140,0xe8e7e5a4a28140,0xe8e7c5a4a28140,0xe8c7c5a4a28140,0xc8c7c5a4a28140,0xe8e7a5a4a28140,0xe8c7a5a4a28140,0xc8c7a5a4a28140,0xe8a7a5a4a28140,0xc8a7a5a4a28140,0xa8a7a5a4a28140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00102 : prefixCover [0,0,1,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e2848140,0xe8e7e5c2848140,0xe5e4c9c8828140,0xe5c9c8c4828140,0xc9c8c5c4828140,0xe8e5e4a9828140,0xe5e4c9a8828140,0xe5c9c8a4828140,0xc9c8c5a4828140,0xe8e5a9a4828140,0xe5c9a8a4828140,0xc9c8a5a4828140,0xe8a9a5a4828140,0xc9a8a5a4828140,0xa9a8a5a4828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00103 : prefixCover [0,0,1,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e48a828140,0xe8e4cf89828140,0xe4c9c885828140,0xc9c8c485828140,0xe8e4a985828140,0xe5c8aa84828140,0xc8c5aa84828140,0xe5aaa884828140,0xc8aaa584828140,0xaaa8a584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00104 : prefixCover [0,0,1,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e58a84828140,0xe8c58a84828140,0xc8c58a84828140,0xe5aa8884828140,0xcfaa8884828140,0xaaa58884828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00105 : prefixCover [0,0,1,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe88b8584828140,0xc88c8584828140,0xa88b8584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00106 : prefixCover [0,0,1,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b888584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00110 : prefixCover [0,0,1,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e26140,0xe8e7e6e4c26140,0xe8e7e6c4c26140,0xe8e7c6c4c26140,0xe8c7c6c4c26140,0xc8c7c6c4c26140,0xe8e7e6e4a26140,0xe8e7e6c4a26140,0xe8e7c6c4a26140,0xe8c7c6c4a26140,0xc8c7c6c4a26140,0xe8e7e6a4a26140,0xe8e7c6a4a26140,0xe8c7c6a4a26140,0xc8c7c6a4a26140,0xe8e7a6a4a26140,0xe8c7a6a4a26140,0xc8c7a6a4a26140,0xe8a7a6a4a26140,0xc8a7a6a4a26140,0xa8a7a6a4a26140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00111 : prefixCover [0,0,1,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2846140,0xe8e7e6c2846140,0xe6e4c9c8826140,0xe6c9c8c4826140,0xc9c8c6c4826140,0xe8e6e4a9826140,0xe8e6c4a9826140,0xe6c9c8a4826140,0xc9c8c6a4826140,0xe8e6a9a4826140,0xe8c6a9a4826140,0xc9c8a6a4826140,0xe8a9a6a4826140,0xc9a8a6a4826140,0xa9a8a6a4826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00112 : prefixCover [0,0,1,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e489826140,0xe8e6c489826140,0xe4c9c886826140,0xc9c8c486826140,0xe8e4a986826140,0xe6c8aa84826140,0xc8c6aa84826140,0xe4a9a886826140,0xc8aaa684826140,0xaaa8a684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00113 : prefixCover [0,0,1,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e68b84826140,0xe8c68a84826140,0xc8c68a84826140,0xe6aa8884826140,0xc8aa8684826140,0xaaa88684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00114 : prefixCover [0,0,1,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe88a8684826140,0xc88a8684826140,0xaa888684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00115 : prefixCover [0,0,1,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a888684826140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0012 : prefixCover [0,0,1,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e2666140,0xe7e6e2c9646140,0xe7e6c9c2646140,0xe4c9c8c7626140,0xc9c8c7c4626140,0xe7e6e2aa646140,0xe7e4c9a8626140,0xe4c9c8a7626140,0xc9c8c7a4626140,0xe8e4a9a7626140,0xe7c9a8a4626140,0xc9c8a7a4626140,0xe8a9a7a4626140,0xc9a8a7a4626140,0xa9a8a7a4626140,0xe8e7e489626140,0xe8e7c489626140,0xe4c9c887626140,0xcec9c887626140,0xe8e4a987626140,0xe4c9a887626140,0xc8c7aa84626140,0xe7aaa884626140,0xc8aaa784626140,0xaaa8a784626140,0xe8e78a84626140,0xe8c78b84626140,0xd1c88a84626140,0xe7aa8884626140,0xc8aa8784626140,0xaaa88784626140,0xe88a8784626140,0xc88a8784626140,0xaa888784626140,0x8a888784626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0013 : prefixCover [0,0,1,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e46a626140,0xe7e4c968626140,0xe4c9c867626140,0xc9c8c467626140,0xe8e4a967626140,0xe4c9a867626140,0xc9c4a867626140,0xe4a9a867626140,0xc7aaa964626140,0xaaa9a764626140,0xe8e48967626140,0xe7c98a64626140,0xc9c78b64626140,0xe7aa8964626140,0xc7aa8964626140,0xaaa98764626140,0xe78a8964626140,0xc98a8764626140,0xaa898764626140,0x8a898764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0014 : prefixCover [0,0,1,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a67626140,0xe7c96a64626140,0xc9c76a64626140,0xe7aa6964626140,0xc7aa6964626140,0xaaa96764626140,0xe78a6964626140,0xc98a6764626140,0xaa896764626140,0x8a896764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0015 : prefixCover [0,0,1,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76a6964626140,0xc96a6764626140,0xaa696764626140,0x8a696764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0016 : prefixCover [0,0,1,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00200 : prefixCover [0,0,2,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e24140,0xe8e7e6e5c24140,0xe8e7e6c5c24140,0xe8e7c6c5c24140,0xe8c7c6c5c24140,0xc8c7c6c5c24140,0xe8e7e6e5a24140,0xe8e7e6c5a24140,0xe8e7c6c5a24140,0xe8c7c6c5a24140,0xc8c7c6c5a24140,0xe8e7e6a5a24140,0xe8e7c6a5a24140,0xe8c7c6a5a24140,0xc8c7c6a5a24140,0xe8e7a6a5a24140,0xe8c7a6a5a24140,0xc8c7a6a5a24140,0xe8a7a6a5a24140,0xc8a7a6a5a24140,0xa8a7a6a5a24140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00201 : prefixCover [0,0,2,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2854140,0xe8e7e2c6854140,0xe6e5c9c8824140,0xe6c9c8c5824140,0xc9c8c6c5824140,0xe8e6e5a9824140,0xe8e6c5a9824140,0xe6c9c8a5824140,0xc9c8c6a5824140,0xe8e6a9a5824140,0xe8c6a9a5824140,0xc9c8a6a5824140,0xe8a9a6a5824140,0xc9a8a6a5824140,0xa9a8a6a5824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00202 : prefixCover [0,0,2,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e58b824140,0xe6e5c988824140,0xe6c9c885824140,0xc9c8c685824140,0xe8e6a985824140,0xe8c6a985824140,0xc9c8a685824140,0xe8a9a685824140,0xc9a8a685824140,0xa9a8a685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00203 : prefixCover [0,0,2,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e68985824140,0xe6c98885824140,0xc9c88685824140,0xe8a98685824140,0xc9a88685824140,0xa9a88685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00204 : prefixCover [0,0,2,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8898685824140,0xc9888685824140,0xa9888685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00205 : prefixCover [0,0,2,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89888685824140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0021 : prefixCover [0,0,2,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2654140,0xe8e7e6c2654140,0xe8e7c6c2654140,0xe5c9c8c7624140,0xc9c8c7c5624140,0xe8e7e2a6654140,0xe7e5c9a8624140,0xe7c9c5a8624140,0xc9c8c7a5624140,0xe7e5aaa8624140,0xe7c9a8a5624140,0xc9c8a7a5624140,0xe8a9a7a5624140,0xc9a8a7a5624140,0xa9a8a7a5624140,0xe8e7e58a624140,0xe7e5c988624140,0xe5c9c887624140,0xc9c8c785624140,0xe8e5a987624140,0xe7c9a885624140,0xc9c8a785624140,0xe8a9a785624140,0xc9a8a785624140,0xa9a8a785624140,0xe8e78985624140,0xe7c98885624140,0xc9c88785624140,0xe8a98785624140,0xc9a88785624140,0xa9a88785624140,0xe8898785624140,0xc9888785624140,0xa9888785624140,0x89888785624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0022 : prefixCover [0,0,2,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569624140,0xe7e5c968624140,0xe5c9c867624140,0xc9c8c567624140,0xe8e5a967624140,0xe5c9a867624140,0xc8c7aa65624140,0xe7aaa865624140,0xc8aaa765624140,0xaaa8a765624140,0xe8e78a65624140,0xe8c78b65624140,0xd1c88a65624140,0xe7aa8865624140,0xc8aa8765624140,0xaaa88765624140,0xe88a8765624140,0xc88a8765624140,0xaa888765624140,0x8a888765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0023 : prefixCover [0,0,2,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65624140,0xe8c76a65624140,0xc8c76a65624140,0xe7aa6865624140,0xc8aa6765624140,0xaaa86765624140,0xe88a6765624140,0xc88a6765624140,0xaa886765624140,0x8a886765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0024 : prefixCover [0,0,2,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765624140,0xc86a6765624140,0xaa686765624140,0x8a686765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0025 : prefixCover [0,0,2,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0030 : prefixCover [0,0,3,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e2464140,0xe7e6e2c9454140,0xe7e6c9c2454140,0xe7c9c6c2454140,0xc9c8c7c6424140,0xe7e6e2aa454140,0xe7e2c9a6454140,0xe6c9c8a7424140,0xc9c8c7a6424140,0xe8e6a9a7424140,0xe7c9a8a6424140,0xc9c8a7a6424140,0xe8a9a7a6424140,0xc9a8a7a6424140,0xa9a8a7a6424140,0xe8e7e689424140,0xe7e6c988424140,0xe6c9c887424140,0xc9c8c786424140,0xe8e6a987424140,0xe7c9a886424140,0xc9c8a786424140,0xe8a9a786424140,0xc9a8a786424140,0xa9a8a786424140,0xe8e78986424140,0xe7c98886424140,0xc9c88786424140,0xe8a98786424140,0xc9a88786424140,0xa9a88786424140,0xe8898786424140,0xc9888786424140,0xa9888786424140,0x89888786424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0031 : prefixCover [0,0,3,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669424140,0xe7e6c968424140,0xe6c9c867424140,0xc9c8c766424140,0xe8e6a967424140,0xe7c9a866424140,0xc9c8a766424140,0xe8a9a766424140,0xc9a8a766424140,0xa9a8a766424140,0xe8e78966424140,0xe7c98866424140,0xc9c88766424140,0xe8a98766424140,0xc9a88766424140,0xa9a88766424140,0xe8898766424140,0xc9888766424140,0xa9888766424140,0x89888766424140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0032 : prefixCover [0,0,3,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966424140,0xe7c96866424140,0xc9c86766424140,0xe8a96766424140,0xc9a86766424140,0xa9a86766424140,0xe8896766424140,0xc9886766424140,0xa9886766424140,0x89886766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0033 : prefixCover [0,0,3,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766424140,0xc9686766424140,0xa9686766424140,0x89686766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0034 : prefixCover [0,0,3,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node004 : prefixCover [0,0,4] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649424140,0xe7e6c948424140,0xe6c9c847424140,0xc9c8c647424140,0xe8e6a947424140,0xe8c6a947424140,0xc8c7aa46424140,0xe7aaa846424140,0xc8aaa746424140,0xaaa8a746424140,0xe8e78a46424140,0xe8c78b46424140,0xd1c88a46424140,0xe7aa8846424140,0xc8aa8746424140,0xaaa88746424140,0xe88a8746424140,0xc88a8746424140,0xaa888746424140,0x8a888746424140,0xe8e76a46424140,0xe8c76a46424140,0xc8c76a46424140,0xe7aa6846424140,0xc8aa6746424140,0xaaa86746424140,0xe88a6746424140,0xc88a6746424140,0xaa886746424140,0x8a886746424140,0xe86a6746424140,0xc86a6746424140,0xaa686746424140,0x8a686746424140,0x6a686746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node005 : prefixCover [0,0,5] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46424140,0xe8c74a46424140,0xc8c74a46424140,0xe7aa4846424140,0xc7aa4846424140,0xaaa74846424140,0xe88b4746424140,0xc88c4746424140,0xa88b4746424140,0x8b884746424140,0xe86b4746424140,0xc86b4746424140,0xa86c4746424140,0x8b684746424140,0x6b684746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node006 : prefixCover [0,0,6] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746424140,0xc84b4746424140,0xa84b4746424140,0x8c484746424140,0x6c484746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node007 : prefixCover [0,0,7] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01000 : prefixCover [0,1,0,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e3e120,0xe7e6e5e4e3c120,0xe7e6e5e4c3c120,0xe7e6e5c4c3c120,0xe7e6c5c4c3c120,0xe7c6c5c4c3c120,0xc7c6c5c4c3c120,0xe7e6e5e4e3a120,0xe7e6e5e4c3a120,0xe7e6e5c4c3a120,0xe7e6c5c4c3a120,0xe7c6c5c4c3a120,0xc7c6c5c4c3a120,0xe7e6e5e4a3a120,0xe7e6e5c4a3a120,0xe7e6c5c4a3a120,0xe7c6c5c4a3a120,0xc7c6c5c4a3a120,0xe7e6e5a4a3a120,0xe7e6c5a4a3a120,0xe7c6c5a4a3a120,0xc7c6c5a4a3a120,0xe7e6a5a4a3a120,0xe7c6a5a4a3a120,0xc7c6a5a4a3a120,0xe7a6a5a4a3a120,0xc7a6a5a4a3a120,0xa7a6a5a4a3a120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01001 : prefixCover [0,1,0,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e38120,0xe8e7e5e4c38120,0xe8e7e5c4c38120,0xe8e7c5c4c38120,0xe8c7c5c4c38120,0xc8c7c5c4c38120,0xe8e7e5e4a38120,0xe8e7e5c4a38120,0xe8e7c5c4a38120,0xe8c7c5c4a38120,0xc8c7c5c4a38120,0xe8e7e5a4a38120,0xe8e7c5a4a38120,0xe8c7c5a4a38120,0xc8c7c5a4a38120,0xe8e7a5a4a38120,0xe8c7a5a4a38120,0xc8c7a5a4a38120,0xe8a7a5a4a38120,0xc8a7a5a4a38120,0xa8a7a5a4a38120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01002 : prefixCover [0,1,0,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3848120,0xe7e5e4c9838120,0xe7e5c9c4838120,0xe7c9c5c4838120,0xc9c7c5c4838120,0xe7e5e4aa838120,0xe7e5c9a4838120,0xe7c9c5a4838120,0xc9c7c5a4838120,0xe7e5aaa4838120,0xe7c9a5a4838120,0xc9c7a5a4838120,0xe7aaa5a4838120,0xc9a7a5a4838120,0xa9a7a5a4838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01003 : prefixCover [0,1,0,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e5e48a838120,0xe7e4c985838120,0xe7c9c485838120,0xc9c7c485838120,0xe7e5aa84838120,0xe7c5aa84838120,0xc7c5aa84838120,0xe7aaa584838120,0xc7aaa584838120,0xaaa7a584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01004 : prefixCover [0,1,0,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e58a84838120,0xe7c58a84838120,0xd1c58a84838120,0xe5aa8784838120,0xc5aa8784838120,0xb0aa8784838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01005 : prefixCover [0,1,0,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78c8584838120,0xc78b8584838120,0xa78b8584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01006 : prefixCover [0,1,0,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b878584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01010 : prefixCover [0,1,0,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e36120,0xe8e7e6e4c36120,0xe8e7e6c4c36120,0xe8e7c6c4c36120,0xe8c7c6c4c36120,0xc8c7c6c4c36120,0xe8e7e6e4a36120,0xe8e7e6c4a36120,0xe8e7c6c4a36120,0xe8c7c6c4a36120,0xc8c7c6c4a36120,0xe8e7e6a4a36120,0xe8e7c6a4a36120,0xe8c7c6a4a36120,0xc8c7c6a4a36120,0xe8e7a6a4a36120,0xe8c7a6a4a36120,0xc8c7a6a4a36120,0xe8a7a6a4a36120,0xc8a7a6a4a36120,0xa8a7a6a4a36120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01011 : prefixCover [0,1,0,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3846120,0xe7e6e4c9836120,0xe7e6c9c4836120,0xe7c9c6c4836120,0xc9c7c6c4836120,0xe7e6e4aa836120,0xe7e6c9a4836120,0xe7c9c6a4836120,0xc9c7c6a4836120,0xe7e6aaa4836120,0xe7c9a6a4836120,0xc9c7a6a4836120,0xe7aaa6a4836120,0xc9a7a6a4836120,0xa9a7a6a4836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01012 : prefixCover [0,1,0,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e489836120,0xe7e4c986836120,0xe7c9c486836120,0xc9c7c486836120,0xe7e6aa84836120,0xe7c6aa84836120,0xc7c6aa84836120,0xe7aaa684836120,0xc7aaa684836120,0xaaa7a684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01013 : prefixCover [0,1,0,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68c84836120,0xe7c68a84836120,0xd1c68a84836120,0xe7aa8684836120,0xc7aa8684836120,0xaaa78684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01014 : prefixCover [0,1,0,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78a8684836120,0xd18a8684836120,0xaa878684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01015 : prefixCover [0,1,0,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a878684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0102 : prefixCover [0,1,0,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3666120,0xe7e6e3c9646120,0xe6e4c9c8636120,0xe6c9c8c4636120,0xc9c8c6c4636120,0xe8e6e4a9636120,0xe8e6c4a9636120,0xe6c9c8a4636120,0xc9c8c6a4636120,0xe8e6a9a4636120,0xe8c6a9a4636120,0xc9c8a6a4636120,0xe8a9a6a4636120,0xc9a8a6a4636120,0xa9a8a6a4636120,0xe8e6e489636120,0xe8e6c489636120,0xe4c9c886636120,0xc9c8c486636120,0xe8e4a986636120,0xe6c8aa84636120,0xc8c6aa84636120,0xe4a9a886636120,0xc8aaa684636120,0xaaa8a684636120,0xe8e68b84636120,0xe8c68a84636120,0xc8c68a84636120,0xe6aa8884636120,0xc8aa8684636120,0xaaa88684636120,0xe88a8684636120,0xc88a8684636120,0xaa888684636120,0x8a888684636120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0103 : prefixCover [0,1,0,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e46a636120,0xe6e4c968636120,0xe4c9c866636120,0xc9c8c466636120,0xe8e4a966636120,0xe4c9a866636120,0xc9c8a466636120,0xe6aaa964636120,0xc6aaa964636120,0xaaa9a664636120,0xe8e48966636120,0xe6c98b64636120,0xc9c68a64636120,0xe6aa8964636120,0xd0aa8964636120,0xaaa98664636120,0xe68b8964636120,0xc98a8664636120,0xaa898664636120,0x8a898664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0104 : prefixCover [0,1,0,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46b66636120,0xe6c96a64636120,0xd0c96a64636120,0xe6aa6964636120,0xc6aa6964636120,0xa9a66a64636120,0xe68b6964636120,0xc98b6664636120,0xa98c6664636120,0x8b896664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0105 : prefixCover [0,1,0,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe66a6964636120,0xc96b6664636120,0xa96b6664636120,0x8b696664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0106 : prefixCover [0,1,0,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b696664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01100 : prefixCover [0,1,1,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e34120,0xe8e7e6e5c34120,0xe8e7e6c5c34120,0xe8e7c6c5c34120,0xe8c7c6c5c34120,0xc8c7c6c5c34120,0xe8e7e6e5a34120,0xe8e7e6c5a34120,0xe8e7c6c5a34120,0xe8c7c6c5a34120,0xc8c7c6c5a34120,0xe8e7e6a5a34120,0xe8e7c6a5a34120,0xe8c7c6a5a34120,0xc8c7c6a5a34120,0xe8e7a6a5a34120,0xe8c7a6a5a34120,0xc8c7a6a5a34120,0xe8a7a6a5a34120,0xc8a7a6a5a34120,0xa8a7a6a5a34120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01101 : prefixCover [0,1,1,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3854120,0xe7e6e5c9834120,0xe7e6c9c5834120,0xe7c9c6c5834120,0xc9c7c6c5834120,0xe7e6e5aa834120,0xe7e6c9a5834120,0xe7c9c6a5834120,0xc9c7c6a5834120,0xe7e6aaa5834120,0xe7c9a6a5834120,0xc9c7a6a5834120,0xe7aaa6a5834120,0xc9a7a6a5834120,0xa9a7a6a5834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01102 : prefixCover [0,1,1,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e58c834120,0xe7e6c985834120,0xe7c9c685834120,0xc9c7c685834120,0xe7e5aa86834120,0xe7c9a685834120,0xc9c7a685834120,0xe6a9a785834120,0xc9a7a685834120,0xa9a7a685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01103 : prefixCover [0,1,1,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68985834120,0xe7c98685834120,0xc9c78685834120,0xe6a98785834120,0xc9a78685834120,0xa9a78685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01104 : prefixCover [0,1,1,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe7898685834120,0xc9878685834120,0xa9878685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01105 : prefixCover [0,1,1,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89878685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0111 : prefixCover [0,1,1,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3654120,0xe8e7e6c3654120,0xe6e5c9c8634120,0xe6c9c8c5634120,0xc9c8c6c5634120,0xe8e6e5a9634120,0xe8e6c5a9634120,0xe6c9c8a5634120,0xc9c8c6a5634120,0xe8e6a9a5634120,0xe8c6a9a5634120,0xc9c8a6a5634120,0xe8a9a6a5634120,0xc9a8a6a5634120,0xa9a8a6a5634120,0xe8e6e58b634120,0xe6e5c988634120,0xe6c9c885634120,0xc9c8c685634120,0xe8e6a985634120,0xe8c6a985634120,0xc9c8a685634120,0xe8a9a685634120,0xc9a8a685634120,0xa9a8a685634120,0xe8e68985634120,0xe6c98885634120,0xc9c88685634120,0xe8a98685634120,0xc9a88685634120,0xa9a88685634120,0xe8898685634120,0xc9888685634120,0xa9888685634120,0x89888685634120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0112 : prefixCover [0,1,1,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569634120,0xe6e5c968634120,0xe5c9c866634120,0xc9c8c566634120,0xe8e5a966634120,0xe6c8aa65634120,0xc8c6aa65634120,0xe8a9a566634120,0xc8aaa665634120,0xaaa8a665634120,0xe8e68b65634120,0xe8c68a65634120,0xc8c68a65634120,0xe6aa8865634120,0xc8aa8665634120,0xaaa88665634120,0xe88a8665634120,0xc88a8665634120,0xaa888665634120,0x8a888665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0113 : prefixCover [0,1,1,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65634120,0xe6c86a65634120,0xc8c66b65634120,0xe6aa6865634120,0xc6aa6865634120,0xaaa66865634120,0xe88b6665634120,0xc88c6665634120,0xa88b6665634120,0x8b886665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0114 : prefixCover [0,1,1,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665634120,0xc86b6665634120,0xa86c6665634120,0x8b686665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0115 : prefixCover [0,1,1,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0120 : prefixCover [0,1,2,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3464120,0xe7e6e3c9454120,0xe7e6c9c3454120,0xe5c9c8c7434120,0xc9c8c7c5434120,0xe7e6e3aa454120,0xe7e5c9a8434120,0xe7c9c5a8434120,0xc9c8c7a5434120,0xe7e5aaa8434120,0xe7c9a8a5434120,0xc9c8a7a5434120,0xe8a9a7a5434120,0xc9a8a7a5434120,0xa9a8a7a5434120,0xe8e7e58a434120,0xe7e5c988434120,0xe5c9c887434120,0xc9c8c785434120,0xe8e5a987434120,0xe7c9a885434120,0xc9c8a785434120,0xe8a9a785434120,0xc9a8a785434120,0xa9a8a785434120,0xe8e78985434120,0xe7c98885434120,0xc9c88785434120,0xe8a98785434120,0xc9a88785434120,0xa9a88785434120,0xe8898785434120,0xc9888785434120,0xa9888785434120,0x89888785434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0121 : prefixCover [0,1,2,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569434120,0xe7e5c968434120,0xe5c9c867434120,0xc9c8c567434120,0xe8e5a967434120,0xe5c9a867434120,0xc8c7aa65434120,0xe7aaa865434120,0xc8aaa765434120,0xaaa8a765434120,0xe8e78a65434120,0xe8c78b65434120,0xd1c88a65434120,0xe7aa8865434120,0xc8aa8765434120,0xaaa88765434120,0xe88a8765434120,0xc88a8765434120,0xaa888765434120,0x8a888765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0122 : prefixCover [0,1,2,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65434120,0xe8c76a65434120,0xc8c76a65434120,0xe7aa6865434120,0xc8aa6765434120,0xaaa86765434120,0xe88a6765434120,0xc88a6765434120,0xaa886765434120,0x8a886765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0123 : prefixCover [0,1,2,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765434120,0xc86a6765434120,0xaa686765434120,0x8a686765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0124 : prefixCover [0,1,2,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765434120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node013 : prefixCover [0,1,3] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549434120,0xe7e5c948434120,0xe5c9c847434120,0xc9c8c547434120,0xe8e5a947434120,0xe5c9a847434120,0xc9c8a547434120,0xe8a9a547434120,0xc7aaa945434120,0xaaa9a745434120,0xe8e58b47434120,0xe7c98a45434120,0xc9c78b45434120,0xe7aa8945434120,0xc7aa8945434120,0xaaa98745434120,0xe78a8945434120,0xc98a8745434120,0xaa898745434120,0x8a898745434120,0xe8e56947434120,0xe7c96a45434120,0xc9c76a45434120,0xe7aa6945434120,0xc7aa6945434120,0xaaa96745434120,0xe78a6945434120,0xc98a6745434120,0xaa896745434120,0x8a896745434120,0xe76a6945434120,0xc96a6745434120,0xaa696745434120,0x8a696745434120,0x6a696745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node014 : prefixCover [0,1,4] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947434120,0xe7c94a45434120,0xc9c74a45434120,0xe7aa4945434120,0xc7aa4945434120,0xaaa74945434120,0xe78a4945434120,0xc98b4745434120,0xa98c4745434120,0x8b894745434120,0xe76a4945434120,0xc96b4745434120,0xa96b4745434120,0x8b694745434120,0x6b694745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node015 : prefixCover [0,1,5] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945434120,0xc94b4745434120,0xa94b4745434120,0x8b494745434120,0x6b494745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node016 : prefixCover [0,1,6] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02000 : prefixCover [0,2,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e42120,0xe8e7e6e5c42120,0xe8e7e6c5c42120,0xe8e7c6c5c42120,0xe8c7c6c5c42120,0xc8c7c6c5c42120,0xe8e7e6e5a42120,0xe8e7e6c5a42120,0xe8e7c6c5a42120,0xe8c7c6c5a42120,0xc8c7c6c5a42120,0xe8e7e6a5a42120,0xe8e7c6a5a42120,0xe8c7c6a5a42120,0xc8c7c6a5a42120,0xe8e7a6a5a42120,0xe8c7a6a5a42120,0xc8c7a6a5a42120,0xe8a7a6a5a42120,0xc8a7a6a5a42120,0xa8a7a6a5a42120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02001 : prefixCover [0,2,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5842120,0xe8e7e6c5842120,0xe8e7c6c5842120,0xe8c7c6c5842120,0xc8c7c6c5842120,0xe8e7e6a5842120,0xe8e7c6a5842120,0xe8c7c6a5842120,0xc8c7c6a5842120,0xe8e7a6a5842120,0xe8c7a6a5842120,0xc8c7a6a5842120,0xe8a7a6a5842120,0xc8a7a6a5842120,0xa8a7a6a5842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02002 : prefixCover [0,2,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e685842120,0xe8e7c685842120,0xe8c7c685842120,0xc8c7c685842120,0xe8e7a685842120,0xe8c7a685842120,0xc8c7a685842120,0xe8a7a685842120,0xc8a7a685842120,0xa8a7a685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02003 : prefixCover [0,2,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e78685842120,0xe8c78685842120,0xc8c78685842120,0xe8a78685842120,0xc8a78685842120,0xa8a78685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02004 : prefixCover [0,2,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8878685842120,0xc8878685842120,0xa8878685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02005 : prefixCover [0,2,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x88878685842120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0201 : prefixCover [0,2,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4652120,0xe7e6e5c9642120,0xe7e6c9c5642120,0xe7c9c6c5642120,0xc9c7c6c5642120,0xe7e6e5aa642120,0xe7e6c9a5642120,0xe7c9c6a5642120,0xc9c7c6a5642120,0xe7e6aaa5642120,0xe7c9a6a5642120,0xc9c7a6a5642120,0xe7aaa6a5642120,0xc9a7a6a5642120,0xa9a7a6a5642120,0xe7e6e58c642120,0xe7e6c985642120,0xe7c9c685642120,0xc9c7c685642120,0xe7e5aa86642120,0xe7c9a685642120,0xc9c7a685642120,0xe6a9a785642120,0xc9a7a685642120,0xa9a7a685642120,0xe7e68985642120,0xe7c98685642120,0xc9c78685642120,0xe6a98785642120,0xc9a78685642120,0xa9a78685642120,0xe7898685642120,0xc9878685642120,0xa9878685642120,0x89878685642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0202 : prefixCover [0,2,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e569642120,0xe7e5c966642120,0xe7c9c566642120,0xc9c7c566642120,0xe7e6aa65642120,0xe7c6aa65642120,0xc7c6aa65642120,0xe7aaa665642120,0xc7aaa665642120,0xaaa7a665642120,0xe7e68c65642120,0xe7c68a65642120,0xd1c68a65642120,0xe7aa8665642120,0xc7aa8665642120,0xaaa78665642120,0xe78a8665642120,0xd18a8665642120,0xaa878665642120,0x8a878665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0203 : prefixCover [0,2,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe7e66a65642120,0xe6d16a65642120,0xd0c76a65642120,0xe6aa6765642120,0xc6aa6765642120,0xaaa66765642120,0xe78c6665642120,0xc78b6665642120,0xa78b6665642120,0x8b876665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0204 : prefixCover [0,2,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76b6665642120,0xd16b6665642120,0xa76b6665642120,0x8c676665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0205 : prefixCover [0,2,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6c676665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0210 : prefixCover [0,2,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4462120,0xe7e6e4c9452120,0xe6e5c9c8442120,0xe6c9c8c5442120,0xc9c8c6c5442120,0xe8e6e5a9442120,0xe8e6c5a9442120,0xe6c9c8a5442120,0xc9c8c6a5442120,0xe8e6a9a5442120,0xe8c6a9a5442120,0xc9c8a6a5442120,0xe8a9a6a5442120,0xc9a8a6a5442120,0xa9a8a6a5442120,0xe8e6e58b442120,0xe6e5c988442120,0xe6c9c885442120,0xc9c8c685442120,0xe8e6a985442120,0xe8c6a985442120,0xc9c8a685442120,0xe8a9a685442120,0xc9a8a685442120,0xa9a8a685442120,0xe8e68985442120,0xe6c98885442120,0xc9c88685442120,0xe8a98685442120,0xc9a88685442120,0xa9a88685442120,0xe8898685442120,0xc9888685442120,0xa9888685442120,0x89888685442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0211 : prefixCover [0,2,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569442120,0xe6e5c968442120,0xe5c9c866442120,0xc9c8c566442120,0xe8e5a966442120,0xe6c8aa65442120,0xc8c6aa65442120,0xe8a9a566442120,0xc8aaa665442120,0xaaa8a665442120,0xe8e68b65442120,0xe8c68a65442120,0xc8c68a65442120,0xe6aa8865442120,0xc8aa8665442120,0xaaa88665442120,0xe88a8665442120,0xc88a8665442120,0xaa888665442120,0x8a888665442120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0212 : prefixCover [0,2,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65442120,0xe6c86a65442120,0xc8c66b65442120,0xe6aa6865442120,0xc6aa6865442120,0xaaa66865442120,0xe88b6665442120,0xc88c6665442120,0xa88b6665442120,0x8b886665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0213 : prefixCover [0,2,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665442120,0xc86b6665442120,0xa86c6665442120,0x8b686665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0214 : prefixCover [0,2,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node022 : prefixCover [0,2,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e549442120,0xe6e5c948442120,0xe6c9c548442120,0xc9c6c548442120,0xe6e5a948442120,0xe5c8aa46442120,0xc8c5aa46442120,0xe6aaa945442120,0xc6aaa945442120,0xaaa9a645442120,0xe8e58a46442120,0xe6c98b45442120,0xc9c68a45442120,0xe6aa8945442120,0xd0aa8945442120,0xaaa98645442120,0xe68b8945442120,0xc98a8645442120,0xaa898645442120,0x8a898645442120,0xe8e56b46442120,0xe6c96a45442120,0xd0c96a45442120,0xe6aa6945442120,0xc6aa6945442120,0xa9a66a45442120,0xe68b6945442120,0xc98b6645442120,0xa98c6645442120,0x8b896645442120,0xe66a6945442120,0xc96b6645442120,0xa96b6645442120,0x8b696645442120,0x6b696645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node023 : prefixCover [0,2,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a46442120,0xe6c94a45442120,0xc9c64a45442120,0xe6aa4945442120,0xc6aa4945442120,0xaaa64945442120,0xe68b4945442120,0xc68a4945442120,0xaa8b4645442120,0x8b8a4645442120,0xe66a4945442120,0xd06a4945442120,0xaa6b4645442120,0x8b6a4645442120,0x6b6a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node024 : prefixCover [0,2,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe64a4945442120,0xc64a4945442120,0xaa4b4645442120,0x8b4a4645442120,0x6b4a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node025 : prefixCover [0,2,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b4a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0300 : prefixCover [0,3,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4272120,0xe7e5e4c9262120,0xe6e4c9c8252120,0xe5c9c8c7242120,0xc9c8c7c5242120,0xe8e6e4a9252120,0xe7e5c9a8242120,0xe7c9c5a8242120,0xc9c8c7a5242120,0xe7e5aaa8242120,0xe7c9a8a5242120,0xc9c8a7a5242120,0xe8a9a7a5242120,0xc9a8a7a5242120,0xa9a8a7a5242120,0xe8e7e58a242120,0xe7e5c988242120,0xe5c9c887242120,0xc9c8c785242120,0xe8e5a987242120,0xe7c9a885242120,0xc9c8a785242120,0xe8a9a785242120,0xc9a8a785242120,0xa9a8a785242120,0xe8e78985242120,0xe7c98885242120,0xc9c88785242120,0xe8a98785242120,0xc9a88785242120,0xa9a88785242120,0xe8898785242120,0xc9888785242120,0xa9888785242120,0x89888785242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0301 : prefixCover [0,3,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569242120,0xe7e5c968242120,0xe5c9c867242120,0xc9c8c567242120,0xe8e5a967242120,0xe5c9a867242120,0xc8c7aa65242120,0xe7aaa865242120,0xc8aaa765242120,0xaaa8a765242120,0xe8e78a65242120,0xe8c78b65242120,0xd1c88a65242120,0xe7aa8865242120,0xc8aa8765242120,0xaaa88765242120,0xe88a8765242120,0xc88a8765242120,0xaa888765242120,0x8a888765242120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0302 : prefixCover [0,3,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65242120,0xe8c76a65242120,0xc8c76a65242120,0xe7aa6865242120,0xc8aa6765242120,0xaaa86765242120,0xe88a6765242120,0xc88a6765242120,0xaa886765242120,0x8a886765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0303 : prefixCover [0,3,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765242120,0xc86a6765242120,0xaa686765242120,0x8a686765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0304 : prefixCover [0,3,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node031 : prefixCover [0,3,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549242120,0xe7e5c948242120,0xe5c9c847242120,0xc9c8c547242120,0xe8e5a947242120,0xe5c9a847242120,0xc9c8a547242120,0xe8a9a547242120,0xc7aaa945242120,0xaaa9a745242120,0xe8e58b47242120,0xe7c98a45242120,0xc9c78b45242120,0xe7aa8945242120,0xc7aa8945242120,0xaaa98745242120,0xe78a8945242120,0xc98a8745242120,0xaa898745242120,0x8a898745242120,0xe8e56947242120,0xe7c96a45242120,0xc9c76a45242120,0xe7aa6945242120,0xc7aa6945242120,0xaaa96745242120,0xe78a6945242120,0xc98a6745242120,0xaa896745242120,0x8a896745242120,0xe76a6945242120,0xc96a6745242120,0xaa696745242120,0x8a696745242120,0x6a696745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node032 : prefixCover [0,3,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947242120,0xe7c94a45242120,0xc9c74a45242120,0xe7aa4945242120,0xc7aa4945242120,0xaaa74945242120,0xe78a4945242120,0xc98b4745242120,0xa98c4745242120,0x8b894745242120,0xe76a4945242120,0xc96b4745242120,0xa96b4745242120,0x8b694745242120,0x6b694745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node033 : prefixCover [0,3,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945242120,0xc94b4745242120,0xa94b4745242120,0x8b494745242120,0x6b494745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node034 : prefixCover [0,3,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node040 : prefixCover [0,4,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e529242120,0xe7e5c928242120,0xe7c9c528242120,0xc9c7c528242120,0xe8e7a529242120,0xe5c8aa27242120,0xc8c5aa27242120,0xe5aaa827242120,0xc8aaa527242120,0xaaa9a825242120,0xe8e58a27242120,0xe8c58a27242120,0xc9c88a25242120,0xe8a98a25242120,0xc8aa8925242120,0xaaa98825242120,0xe88a8925242120,0xc98a8825242120,0xaa898825242120,0x8a898825242120,0xe8e56b27242120,0xe8c56a27242120,0xc9c86a25242120,0xe8a96a25242120,0xc8aa6925242120,0xaaa96825242120,0xe88a6925242120,0xc98a6825242120,0xaa896825242120,0x8a896825242120,0xe86a6925242120,0xc96a6825242120,0xaa696825242120,0x8a696825242120,0x6a696825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node041 : prefixCover [0,4,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a27242120,0xe5c84a27242120,0xc9c84a25242120,0xe8a94a25242120,0xc8aa4925242120,0xaaa94825242120,0xe88a4925242120,0xc98a4825242120,0xaa894825242120,0x8a894825242120,0xe86a4925242120,0xc96a4825242120,0xaa694825242120,0x8a694825242120,0x6a694825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node042 : prefixCover [0,4,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4925242120,0xc94a4825242120,0xaa494825242120,0x8a494825242120,0x6a494825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node043 : prefixCover [0,4,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494825242120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node05 : prefixCover [0,5] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e52a27242120,0xe8c52a27242120,0xc9c82a25242120,0xe8a92a25242120,0xc8aa2925242120,0xaaa82925242120,0xe88a2925242120,0xc98b2825242120,0xa98c2825242120,0x8b892825242120,0xe86a2925242120,0xc96b2825242120,0xa96b2825242120,0x8b692825242120,0x6b692825242120,0xe84a2925242120,0xc94b2825242120,0xa94b2825242120,0x8b492825242120,0x6b492825242120,0x4b492825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node06 : prefixCover [0,6] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2925242120,0xc92b2825242120,0xa92b2825242120,0x8c292825242120,0x6c292825242120,0x4c292825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node07 : prefixCover [0,7] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10000 : prefixCover [1,0,0,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e3e200,0xe7e6e5e4e3c200,0xe7e6e5e4c3c200,0xe7e6e5c4c3c200,0xe7e6c5c4c3c200,0xe7c6c5c4c3c200,0xc7c6c5c4c3c200,0xe7e6e5e4e3a200,0xe7e6e5e4c3a200,0xe7e6e5c4c3a200,0xe7e6c5c4c3a200,0xe7c6c5c4c3a200,0xc7c6c5c4c3a200,0xe7e6e5e4a3a200,0xe7e6e5c4a3a200,0xe7e6c5c4a3a200,0xe7c6c5c4a3a200,0xc7c6c5c4a3a200,0xe7e6e5a4a3a200,0xe7e6c5a4a3a200,0xe7c6c5a4a3a200,0xc7c6c5a4a3a200,0xe7e6a5a4a3a200,0xe7c6a5a4a3a200,0xc7c6a5a4a3a200,0xe7a6a5a4a3a200,0xc7a6a5a4a3a200,0xa7a6a5a4a3a200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10001 : prefixCover [1,0,0,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4e38200,0xe8e6e5e4c38200,0xe8e6e5c4c38200,0xe8e6c5c4c38200,0xe8c6c5c4c38200,0xc8c6c5c4c38200,0xe8e6e5e4a38200,0xe8e6e5c4a38200,0xe8e6c5c4a38200,0xe8c6c5c4a38200,0xc8c6c5c4a38200,0xe8e6e5a4a38200,0xe8e6c5a4a38200,0xe8c6c5a4a38200,0xc8c6c5a4a38200,0xe8e6a5a4a38200,0xe8c6a5a4a38200,0xc8c6a5a4a38200,0xe8a6a5a4a38200,0xc8a6a5a4a38200,0xa8a6a5a4a38200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10002 : prefixCover [1,0,0,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e3848200,0xe6e5e4c9838200,0xe6e5c9c4838200,0xe6c9c5c4838200,0xc9c6c5c4838200,0xe6e5e4a9838200,0xe6e5c9a4838200,0xe6c9c5a4838200,0xc9c6c5a4838200,0xe6e5a9a4838200,0xe6c9a5a4838200,0xc9c6a5a4838200,0xe6a9a5a4838200,0xc9a6a5a4838200,0xa9a6a5a4838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10003 : prefixCover [1,0,0,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe6e5e48b838200,0xe6e4c985838200,0xe6c9c485838200,0xc9c6c485838200,0xe6e5aa84838200,0xe6c5aa84838200,0xc6c5aa84838200,0xe6aaa584838200,0xc6aaa584838200,0xaaa6a584838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10004 : prefixCover [1,0,0,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe6e58b84838200,0xe5d08a84838200,0xc6c58a84838200,0xe5aa8684838200,0xc5aa8684838200,0xaaa58684838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10005 : prefixCover [1,0,0,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe68b8584838200,0xc68b8584838200,0xa68b8584838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10006 : prefixCover [1,0,0,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8c868584838200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10010 : prefixCover [1,0,0,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e36200,0xe8e7e5e4c36200,0xe8e7e5c4c36200,0xe8e7c5c4c36200,0xe8c7c5c4c36200,0xc8c7c5c4c36200,0xe8e7e5e4a36200,0xe8e7e5c4a36200,0xe8e7c5c4a36200,0xe8c7c5c4a36200,0xc8c7c5c4a36200,0xe8e7e5a4a36200,0xe8e7c5a4a36200,0xe8c7c5a4a36200,0xc8c7c5a4a36200,0xe8e7a5a4a36200,0xe8c7a5a4a36200,0xc8c7a5a4a36200,0xe8a7a5a4a36200,0xc8a7a5a4a36200,0xa8a7a5a4a36200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10011 : prefixCover [1,0,0,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3846200,0xe7e5e4c9836200,0xe7e5c9c4836200,0xe7c9c5c4836200,0xc9c7c5c4836200,0xe7e5e4aa836200,0xe7e5c9a4836200,0xe7c9c5a4836200,0xc9c7c5a4836200,0xe7e5aaa4836200,0xe7c9a5a4836200,0xc9c7a5a4836200,0xe7aaa5a4836200,0xc9a7a5a4836200,0xa9a7a5a4836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10012 : prefixCover [1,0,0,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e5e48a836200,0xe7e4c985836200,0xe7c9c485836200,0xc9c7c485836200,0xe7e5aa84836200,0xe7c5aa84836200,0xc7c5aa84836200,0xe7aaa584836200,0xc7aaa584836200,0xaaa7a584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10013 : prefixCover [1,0,0,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e58a84836200,0xe7c58a84836200,0xd1c58a84836200,0xe5aa8784836200,0xc5aa8784836200,0xb0aa8784836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10014 : prefixCover [1,0,0,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78c8584836200,0xc78b8584836200,0xa78b8584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10015 : prefixCover [1,0,0,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b878584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1002 : prefixCover [1,0,0,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3656200,0xe7e5e3c9646200,0xe5e4c9c8636200,0xe5c9c8c4636200,0xc9c8c5c4636200,0xe8e5e4a9636200,0xe5e4c9a8636200,0xe5c9c8a4636200,0xc9c8c5a4636200,0xe8e5a9a4636200,0xe5c9a8a4636200,0xc9c8a5a4636200,0xe8a9a5a4636200,0xc9a8a5a4636200,0xa9a8a5a4636200,0xe8e5e48a636200,0xe8e4cf89636200,0xe4c9c885636200,0xc9c8c485636200,0xe8e4a985636200,0xe5c8aa84636200,0xc8c5aa84636200,0xe5aaa884636200,0xc8aaa584636200,0xaaa8a584636200,0xe8e58a84636200,0xe8c58a84636200,0xc8c58a84636200,0xe5aa8884636200,0xcfaa8884636200,0xaaa58884636200,0xe88b8584636200,0xc88c8584636200,0xa88b8584636200,0x8b888584636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1003 : prefixCover [1,0,0,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e46b636200,0xe5e4c968636200,0xe4cfc968636200,0xcec9c568636200,0xe5e4a968636200,0xe4c8aa65636200,0xc8c4aa65636200,0xe5aaa964636200,0xc5aaa964636200,0xaaa9a564636200,0xe8e48a65636200,0xe5c98a64636200,0xc9c58a64636200,0xe5a98a64636200,0xc5aa8964636200,0xaaa58964636200,0xe58b8a64636200,0xc98b8564636200,0xa98c8564636200,0x8b898564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1004 : prefixCover [1,0,0,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a65636200,0xe5c96b64636200,0xc9c56a64636200,0xe5aa6964636200,0xcfaa6964636200,0xaaa56964636200,0xe58a6964636200,0xcf8b6964636200,0xaa8b6564636200,0x8b8a6564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1005 : prefixCover [1,0,0,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe56b6964636200,0xcf6a6964636200,0xaa6b6564636200,0x8b6a6564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1006 : prefixCover [1,0,0,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b6a6564636200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10100 : prefixCover [1,0,1,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e34200,0xe8e7e6e4c34200,0xe8e7e6c4c34200,0xe8e7c6c4c34200,0xe8c7c6c4c34200,0xc8c7c6c4c34200,0xe8e7e6e4a34200,0xe8e7e6c4a34200,0xe8e7c6c4a34200,0xe8c7c6c4a34200,0xc8c7c6c4a34200,0xe8e7e6a4a34200,0xe8e7c6a4a34200,0xe8c7c6a4a34200,0xc8c7c6a4a34200,0xe8e7a6a4a34200,0xe8c7a6a4a34200,0xc8c7a6a4a34200,0xe8a7a6a4a34200,0xc8a7a6a4a34200,0xa8a7a6a4a34200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10101 : prefixCover [1,0,1,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3844200,0xe7e6e4c9834200,0xe7e6c9c4834200,0xe7c9c6c4834200,0xc9c7c6c4834200,0xe7e6e4aa834200,0xe7e6c9a4834200,0xe7c9c6a4834200,0xc9c7c6a4834200,0xe7e6aaa4834200,0xe7c9a6a4834200,0xc9c7a6a4834200,0xe7aaa6a4834200,0xc9a7a6a4834200,0xa9a7a6a4834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10102 : prefixCover [1,0,1,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e489834200,0xe7e4c986834200,0xe7c9c486834200,0xc9c7c486834200,0xe7e6aa84834200,0xe7c6aa84834200,0xc7c6aa84834200,0xe7aaa684834200,0xc7aaa684834200,0xaaa7a684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10103 : prefixCover [1,0,1,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68c84834200,0xe7c68a84834200,0xd1c68a84834200,0xe7aa8684834200,0xc7aa8684834200,0xaaa78684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10104 : prefixCover [1,0,1,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78a8684834200,0xd18a8684834200,0xaa878684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10105 : prefixCover [1,0,1,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a878684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1011 : prefixCover [1,0,1,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3664200,0xe7e6e3c9644200,0xe6e4c9c8634200,0xe6c9c8c4634200,0xc9c8c6c4634200,0xe8e6e4a9634200,0xe8e6c4a9634200,0xe6c9c8a4634200,0xc9c8c6a4634200,0xe8e6a9a4634200,0xe8c6a9a4634200,0xc9c8a6a4634200,0xe8a9a6a4634200,0xc9a8a6a4634200,0xa9a8a6a4634200,0xe8e6e489634200,0xe8e6c489634200,0xe4c9c886634200,0xc9c8c486634200,0xe8e4a986634200,0xe6c8aa84634200,0xc8c6aa84634200,0xe4a9a886634200,0xc8aaa684634200,0xaaa8a684634200,0xe8e68b84634200,0xe8c68a84634200,0xc8c68a84634200,0xe6aa8884634200,0xc8aa8684634200,0xaaa88684634200,0xe88a8684634200,0xc88a8684634200,0xaa888684634200,0x8a888684634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1012 : prefixCover [1,0,1,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e46a634200,0xe6e4c968634200,0xe4c9c866634200,0xc9c8c466634200,0xe8e4a966634200,0xe4c9a866634200,0xc9c8a466634200,0xe6aaa964634200,0xc6aaa964634200,0xaaa9a664634200,0xe8e48966634200,0xe6c98b64634200,0xc9c68a64634200,0xe6aa8964634200,0xd0aa8964634200,0xaaa98664634200,0xe68b8964634200,0xc98a8664634200,0xaa898664634200,0x8a898664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1013 : prefixCover [1,0,1,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46b66634200,0xe6c96a64634200,0xd0c96a64634200,0xe6aa6964634200,0xc6aa6964634200,0xa9a66a64634200,0xe68b6964634200,0xc98b6664634200,0xa98c6664634200,0x8b896664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1014 : prefixCover [1,0,1,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe66a6964634200,0xc96b6664634200,0xa96b6664634200,0x8b696664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1015 : prefixCover [1,0,1,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b696664634200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1020 : prefixCover [1,0,2,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3464200,0xe8e7e4c3464200,0xe6e3c9c8444200,0xe4c9c8c7434200,0xc9c8c7c4434200,0xe8e6e3a9444200,0xe7e4c9a8434200,0xe4c9c8a7434200,0xc9c8c7a4434200,0xe8e4a9a7434200,0xe7c9a8a4434200,0xc9c8a7a4434200,0xe8a9a7a4434200,0xc9a8a7a4434200,0xa9a8a7a4434200,0xe8e7e489434200,0xe8e7c489434200,0xe4c9c887434200,0xcec9c887434200,0xe8e4a987434200,0xe4c9a887434200,0xc8c7aa84434200,0xe7aaa884434200,0xc8aaa784434200,0xaaa8a784434200,0xe8e78a84434200,0xe8c78b84434200,0xd1c88a84434200,0xe7aa8884434200,0xc8aa8784434200,0xaaa88784434200,0xe88a8784434200,0xc88a8784434200,0xaa888784434200,0x8a888784434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1021 : prefixCover [1,0,2,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e46a434200,0xe7e4c968434200,0xe4c9c867434200,0xc9c8c467434200,0xe8e4a967434200,0xe4c9a867434200,0xc9c4a867434200,0xe4a9a867434200,0xc7aaa964434200,0xaaa9a764434200,0xe8e48967434200,0xe7c98a64434200,0xc9c78b64434200,0xe7aa8964434200,0xc7aa8964434200,0xaaa98764434200,0xe78a8964434200,0xc98a8764434200,0xaa898764434200,0x8a898764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1022 : prefixCover [1,0,2,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a67434200,0xe7c96a64434200,0xc9c76a64434200,0xe7aa6964434200,0xc7aa6964434200,0xaaa96764434200,0xe78a6964434200,0xc98a6764434200,0xaa896764434200,0x8a896764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1023 : prefixCover [1,0,2,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76a6964434200,0xc96a6764434200,0xaa696764434200,0x8a696764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1024 : prefixCover [1,0,2,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node103 : prefixCover [1,0,3] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e449434200,0xe7e4c948434200,0xe4c9c847434200,0xc9c8c447434200,0xe8e4a947434200,0xe4c9a847434200,0xc9c8a447434200,0xe8a9a447434200,0xc9a8a447434200,0xaaa9a844434200,0xe8e48947434200,0xe8c48947434200,0xc9c88a44434200,0xe8a98a44434200,0xc8aa8944434200,0xaaa98844434200,0xe88a8944434200,0xc98a8844434200,0xaa898844434200,0x8a898844434200,0xe8e46b47434200,0xe4c96847434200,0xc9c86a44434200,0xe8a96a44434200,0xc8aa6944434200,0xaaa96844434200,0xe88a6944434200,0xc98a6844434200,0xaa896844434200,0x8a896844434200,0xe86a6944434200,0xc96a6844434200,0xaa696844434200,0x8a696844434200,0x6a696844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node104 : prefixCover [1,0,4] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e44947434200,0xe4c94847434200,0xc9c84a44434200,0xe8a94a44434200,0xc8aa4944434200,0xaaa94844434200,0xe88a4944434200,0xc98a4844434200,0xaa894844434200,0x8a894844434200,0xe86a4944434200,0xc96a4844434200,0xaa694844434200,0x8a694844434200,0x6a694844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node105 : prefixCover [1,0,5] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4944434200,0xc94a4844434200,0xaa494844434200,0x8a494844434200,0x6a494844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node106 : prefixCover [1,0,6] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494844434200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11000 : prefixCover [1,1,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e32200,0xe8e7e6e5c32200,0xe8e7e6c5c32200,0xe8e7c6c5c32200,0xe8c7c6c5c32200,0xc8c7c6c5c32200,0xe8e7e6e5a32200,0xe8e7e6c5a32200,0xe8e7c6c5a32200,0xe8c7c6c5a32200,0xc8c7c6c5a32200,0xe8e7e6a5a32200,0xe8e7c6a5a32200,0xe8c7c6a5a32200,0xc8c7c6a5a32200,0xe8e7a6a5a32200,0xe8c7a6a5a32200,0xc8c7a6a5a32200,0xe8a7a6a5a32200,0xc8a7a6a5a32200,0xa8a7a6a5a32200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11001 : prefixCover [1,1,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3852200,0xe7e6e5c9832200,0xe7e6c9c5832200,0xe7c9c6c5832200,0xc9c7c6c5832200,0xe7e6e5aa832200,0xe7e6c9a5832200,0xe7c9c6a5832200,0xc9c7c6a5832200,0xe7e6aaa5832200,0xe7c9a6a5832200,0xc9c7a6a5832200,0xe7aaa6a5832200,0xc9a7a6a5832200,0xa9a7a6a5832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11002 : prefixCover [1,1,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e58c832200,0xe7e6c985832200,0xe7c9c685832200,0xc9c7c685832200,0xe7e5aa86832200,0xe7c9a685832200,0xc9c7a685832200,0xe6a9a785832200,0xc9a7a685832200,0xa9a7a685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11003 : prefixCover [1,1,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68985832200,0xe7c98685832200,0xc9c78685832200,0xe6a98785832200,0xc9a78685832200,0xa9a78685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11004 : prefixCover [1,1,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe7898685832200,0xc9878685832200,0xa9878685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11005 : prefixCover [1,1,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89878685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1101 : prefixCover [1,1,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3652200,0xe8e7e6c3652200,0xe6e5c9c8632200,0xe6c9c8c5632200,0xc9c8c6c5632200,0xe8e6e5a9632200,0xe8e6c5a9632200,0xe6c9c8a5632200,0xc9c8c6a5632200,0xe8e6a9a5632200,0xe8c6a9a5632200,0xc9c8a6a5632200,0xe8a9a6a5632200,0xc9a8a6a5632200,0xa9a8a6a5632200,0xe8e6e58b632200,0xe6e5c988632200,0xe6c9c885632200,0xc9c8c685632200,0xe8e6a985632200,0xe8c6a985632200,0xc9c8a685632200,0xe8a9a685632200,0xc9a8a685632200,0xa9a8a685632200,0xe8e68985632200,0xe6c98885632200,0xc9c88685632200,0xe8a98685632200,0xc9a88685632200,0xa9a88685632200,0xe8898685632200,0xc9888685632200,0xa9888685632200,0x89888685632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1102 : prefixCover [1,1,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569632200,0xe6e5c968632200,0xe5c9c866632200,0xc9c8c566632200,0xe8e5a966632200,0xe6c8aa65632200,0xc8c6aa65632200,0xe8a9a566632200,0xc8aaa665632200,0xaaa8a665632200,0xe8e68b65632200,0xe8c68a65632200,0xc8c68a65632200,0xe6aa8865632200,0xc8aa8665632200,0xaaa88665632200,0xe88a8665632200,0xc88a8665632200,0xaa888665632200,0x8a888665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1103 : prefixCover [1,1,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65632200,0xe6c86a65632200,0xc8c66b65632200,0xe6aa6865632200,0xc6aa6865632200,0xaaa66865632200,0xe88b6665632200,0xc88c6665632200,0xa88b6665632200,0x8b886665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1104 : prefixCover [1,1,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665632200,0xc86b6665632200,0xa86c6665632200,0x8b686665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1105 : prefixCover [1,1,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665632200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1110 : prefixCover [1,1,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3462200,0xe7e6e3c9452200,0xe7e6c9c3452200,0xe5c9c8c7432200,0xc9c8c7c5432200,0xe7e6e3aa452200,0xe7e5c9a8432200,0xe7c9c5a8432200,0xc9c8c7a5432200,0xe7e5aaa8432200,0xe7c9a8a5432200,0xc9c8a7a5432200,0xe8a9a7a5432200,0xc9a8a7a5432200,0xa9a8a7a5432200,0xe8e7e58a432200,0xe7e5c988432200,0xe5c9c887432200,0xc9c8c785432200,0xe8e5a987432200,0xe7c9a885432200,0xc9c8a785432200,0xe8a9a785432200,0xc9a8a785432200,0xa9a8a785432200,0xe8e78985432200,0xe7c98885432200,0xc9c88785432200,0xe8a98785432200,0xc9a88785432200,0xa9a88785432200,0xe8898785432200,0xc9888785432200,0xa9888785432200,0x89888785432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1111 : prefixCover [1,1,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569432200,0xe7e5c968432200,0xe5c9c867432200,0xc9c8c567432200,0xe8e5a967432200,0xe5c9a867432200,0xc8c7aa65432200,0xe7aaa865432200,0xc8aaa765432200,0xaaa8a765432200,0xe8e78a65432200,0xe8c78b65432200,0xd1c88a65432200,0xe7aa8865432200,0xc8aa8765432200,0xaaa88765432200,0xe88a8765432200,0xc88a8765432200,0xaa888765432200,0x8a888765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1112 : prefixCover [1,1,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65432200,0xe8c76a65432200,0xc8c76a65432200,0xe7aa6865432200,0xc8aa6765432200,0xaaa86765432200,0xe88a6765432200,0xc88a6765432200,0xaa886765432200,0x8a886765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1113 : prefixCover [1,1,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765432200,0xc86a6765432200,0xaa686765432200,0x8a686765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1114 : prefixCover [1,1,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node112 : prefixCover [1,1,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549432200,0xe7e5c948432200,0xe5c9c847432200,0xc9c8c547432200,0xe8e5a947432200,0xe5c9a847432200,0xc9c8a547432200,0xe8a9a547432200,0xc7aaa945432200,0xaaa9a745432200,0xe8e58b47432200,0xe7c98a45432200,0xc9c78b45432200,0xe7aa8945432200,0xc7aa8945432200,0xaaa98745432200,0xe78a8945432200,0xc98a8745432200,0xaa898745432200,0x8a898745432200,0xe8e56947432200,0xe7c96a45432200,0xc9c76a45432200,0xe7aa6945432200,0xc7aa6945432200,0xaaa96745432200,0xe78a6945432200,0xc98a6745432200,0xaa896745432200,0x8a896745432200,0xe76a6945432200,0xc96a6745432200,0xaa696745432200,0x8a696745432200,0x6a696745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node113 : prefixCover [1,1,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947432200,0xe7c94a45432200,0xc9c74a45432200,0xe7aa4945432200,0xc7aa4945432200,0xaaa74945432200,0xe78a4945432200,0xc98b4745432200,0xa98c4745432200,0x8b894745432200,0xe76a4945432200,0xc96b4745432200,0xa96b4745432200,0x8b694745432200,0x6b694745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node114 : prefixCover [1,1,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945432200,0xc94b4745432200,0xa94b4745432200,0x8b494745432200,0x6b494745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node115 : prefixCover [1,1,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745432200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1200 : prefixCover [1,2,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e3272200,0xe7e5e3c9262200,0xe6e3c9c8252200,0xe6c9c8c3252200,0xc9c8c7c6232200,0xe8e6e3a9252200,0xe8e6c3a9252200,0xe6c9c8a7232200,0xc9c8c7a6232200,0xe8e6a9a7232200,0xe7c9a8a6232200,0xc9c8a7a6232200,0xe8a9a7a6232200,0xc9a8a7a6232200,0xa9a8a7a6232200,0xe8e7e689232200,0xe7e6c988232200,0xe6c9c887232200,0xc9c8c786232200,0xe8e6a987232200,0xe7c9a886232200,0xc9c8a786232200,0xe8a9a786232200,0xc9a8a786232200,0xa9a8a786232200,0xe8e78986232200,0xe7c98886232200,0xc9c88786232200,0xe8a98786232200,0xc9a88786232200,0xa9a88786232200,0xe8898786232200,0xc9888786232200,0xa9888786232200,0x89888786232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1201 : prefixCover [1,2,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669232200,0xe7e6c968232200,0xe6c9c867232200,0xc9c8c766232200,0xe8e6a967232200,0xe7c9a866232200,0xc9c8a766232200,0xe8a9a766232200,0xc9a8a766232200,0xa9a8a766232200,0xe8e78966232200,0xe7c98866232200,0xc9c88766232200,0xe8a98766232200,0xc9a88766232200,0xa9a88766232200,0xe8898766232200,0xc9888766232200,0xa9888766232200,0x89888766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1202 : prefixCover [1,2,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966232200,0xe7c96866232200,0xc9c86766232200,0xe8a96766232200,0xc9a86766232200,0xa9a86766232200,0xe8896766232200,0xc9886766232200,0xa9886766232200,0x89886766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1203 : prefixCover [1,2,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766232200,0xc9686766232200,0xa9686766232200,0x89686766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1204 : prefixCover [1,2,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node121 : prefixCover [1,2,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649232200,0xe7e6c948232200,0xe6c9c847232200,0xc9c8c647232200,0xe8e6a947232200,0xe8c6a947232200,0xc8c7aa46232200,0xe7aaa846232200,0xc8aaa746232200,0xaaa8a746232200,0xe8e78a46232200,0xe8c78b46232200,0xd1c88a46232200,0xe7aa8846232200,0xc8aa8746232200,0xaaa88746232200,0xe88a8746232200,0xc88a8746232200,0xaa888746232200,0x8a888746232200,0xe8e76a46232200,0xe8c76a46232200,0xc8c76a46232200,0xe7aa6846232200,0xc8aa6746232200,0xaaa86746232200,0xe88a6746232200,0xc88a6746232200,0xaa886746232200,0x8a886746232200,0xe86a6746232200,0xc86a6746232200,0xaa686746232200,0x8a686746232200,0x6a686746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node122 : prefixCover [1,2,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46232200,0xe8c74a46232200,0xc8c74a46232200,0xe7aa4846232200,0xc7aa4846232200,0xaaa74846232200,0xe88b4746232200,0xc88c4746232200,0xa88b4746232200,0x8b884746232200,0xe86b4746232200,0xc86b4746232200,0xa86c4746232200,0x8b684746232200,0x6b684746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node123 : prefixCover [1,2,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746232200,0xc84b4746232200,0xa84b4746232200,0x8c484746232200,0x6c484746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node124 : prefixCover [1,2,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746232200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node130 : prefixCover [1,3,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e629232200,0xe7e6c928232200,0xe7c9c628232200,0xc9c7c628232200,0xe8e7a629232200,0xe6c8aa27232200,0xc8c6aa27232200,0xe6a9a728232200,0xc7aaa926232200,0xaaa9a726232200,0xe8e68b27232200,0xe7c98a26232200,0xc9c78b26232200,0xe7aa8926232200,0xc7aa8926232200,0xaaa98726232200,0xe78a8926232200,0xc98a8726232200,0xaa898726232200,0x8a898726232200,0xe8e66a27232200,0xe7c96a26232200,0xc9c76a26232200,0xe7aa6926232200,0xc7aa6926232200,0xaaa96726232200,0xe78a6926232200,0xc98a6726232200,0xaa896726232200,0x8a896726232200,0xe76a6926232200,0xc96a6726232200,0xaa696726232200,0x8a696726232200,0x6a696726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node131 : prefixCover [1,3,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e64a27232200,0xe7c94a26232200,0xc9c74a26232200,0xe7aa4926232200,0xc7aa4926232200,0xaaa74926232200,0xe78a4926232200,0xc98b4726232200,0xa98c4726232200,0x8b894726232200,0xe76a4926232200,0xc96b4726232200,0xa96b4726232200,0x8b694726232200,0x6b694726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node132 : prefixCover [1,3,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4926232200,0xc94b4726232200,0xa94b4726232200,0x8b494726232200,0x6b494726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node133 : prefixCover [1,3,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node14 : prefixCover [1,4] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e62a27232200,0xe7c92a26232200,0xc9c72a26232200,0xe7aa2926232200,0xc7aa2926232200,0xaaa72926232200,0xe78a2926232200,0xd18a2926232200,0xaa8b2726232200,0x8b8a2726232200,0xe76a2926232200,0xc76a2926232200,0xaa6b2726232200,0x8b6a2726232200,0x6b6a2726232200,0xe74a2926232200,0xc74a2926232200,0xaa4b2726232200,0x8b4a2726232200,0x6b4a2726232200,0x4b4a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node15 : prefixCover [1,5] 6 1 := by
  apply prefix_of_audit (ws:=[0xe72a2926232200,0xc72a2926232200,0xaa2b2726232200,0x8b2a2726232200,0x6b2a2726232200,0x4b2a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node16 : prefixCover [1,6] 6 0 := by
  apply prefix_of_audit (ws:=[0x2b2a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20000 : prefixCover [2,0,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e40200,0xe8e7e6e5c40200,0xe8e7e6c5c40200,0xe8e7c6c5c40200,0xe8c7c6c5c40200,0xc8c7c6c5c40200,0xe8e7e6e5a40200,0xe8e7e6c5a40200,0xe8e7c6c5a40200,0xe8c7c6c5a40200,0xc8c7c6c5a40200,0xe8e7e6a5a40200,0xe8e7c6a5a40200,0xe8c7c6a5a40200,0xc8c7c6a5a40200,0xe8e7a6a5a40200,0xe8c7a6a5a40200,0xc8c7a6a5a40200,0xe8a7a6a5a40200,0xc8a7a6a5a40200,0xa8a7a6a5a40200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20001 : prefixCover [2,0,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5840200,0xe8e7e6c5840200,0xe8e7c6c5840200,0xe8c7c6c5840200,0xc8c7c6c5840200,0xe8e7e6a5840200,0xe8e7c6a5840200,0xe8c7c6a5840200,0xc8c7c6a5840200,0xe8e7a6a5840200,0xe8c7a6a5840200,0xc8c7a6a5840200,0xe8a7a6a5840200,0xc8a7a6a5840200,0xa8a7a6a5840200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20002 : prefixCover [2,0,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e685840200,0xe8e7c685840200,0xe8c7c685840200,0xc8c7c685840200,0xe8e7a685840200,0xe8c7a685840200,0xc8c7a685840200,0xe8a7a685840200,0xc8a7a685840200,0xa8a7a685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20003 : prefixCover [2,0,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e78685840200,0xe8c78685840200,0xc8c78685840200,0xe8a78685840200,0xc8a78685840200,0xa8a78685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20004 : prefixCover [2,0,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8878685840200,0xc8878685840200,0xa8878685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20005 : prefixCover [2,0,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x88878685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2001 : prefixCover [2,0,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4650200,0xe7e6e5c9640200,0xe7e6c9c5640200,0xe7c9c6c5640200,0xc9c7c6c5640200,0xe7e6e5aa640200,0xe7e6c9a5640200,0xe7c9c6a5640200,0xc9c7c6a5640200,0xe7e6aaa5640200,0xe7c9a6a5640200,0xc9c7a6a5640200,0xe7aaa6a5640200,0xc9a7a6a5640200,0xa9a7a6a5640200,0xe7e6e58c640200,0xe7e6c985640200,0xe7c9c685640200,0xc9c7c685640200,0xe7e5aa86640200,0xe7c9a685640200,0xc9c7a685640200,0xe6a9a785640200,0xc9a7a685640200,0xa9a7a685640200,0xe7e68985640200,0xe7c98685640200,0xc9c78685640200,0xe6a98785640200,0xc9a78685640200,0xa9a78685640200,0xe7898685640200,0xc9878685640200,0xa9878685640200,0x89878685640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2002 : prefixCover [2,0,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e569640200,0xe7e5c966640200,0xe7c9c566640200,0xc9c7c566640200,0xe7e6aa65640200,0xe7c6aa65640200,0xc7c6aa65640200,0xe7aaa665640200,0xc7aaa665640200,0xaaa7a665640200,0xe7e68c65640200,0xe7c68a65640200,0xd1c68a65640200,0xe7aa8665640200,0xc7aa8665640200,0xaaa78665640200,0xe78a8665640200,0xd18a8665640200,0xaa878665640200,0x8a878665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2003 : prefixCover [2,0,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe7e66a65640200,0xe6d16a65640200,0xd0c76a65640200,0xe6aa6765640200,0xc6aa6765640200,0xaaa66765640200,0xe78c6665640200,0xc78b6665640200,0xa78b6665640200,0x8b876665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2004 : prefixCover [2,0,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76b6665640200,0xd16b6665640200,0xa76b6665640200,0x8c676665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2005 : prefixCover [2,0,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6c676665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2010 : prefixCover [2,0,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4460200,0xe7e6e4c9450200,0xe6e5c9c8440200,0xe6c9c8c5440200,0xc9c8c6c5440200,0xe8e6e5a9440200,0xe8e6c5a9440200,0xe6c9c8a5440200,0xc9c8c6a5440200,0xe8e6a9a5440200,0xe8c6a9a5440200,0xc9c8a6a5440200,0xe8a9a6a5440200,0xc9a8a6a5440200,0xa9a8a6a5440200,0xe8e6e58b440200,0xe6e5c988440200,0xe6c9c885440200,0xc9c8c685440200,0xe8e6a985440200,0xe8c6a985440200,0xc9c8a685440200,0xe8a9a685440200,0xc9a8a685440200,0xa9a8a685440200,0xe8e68985440200,0xe6c98885440200,0xc9c88685440200,0xe8a98685440200,0xc9a88685440200,0xa9a88685440200,0xe8898685440200,0xc9888685440200,0xa9888685440200,0x89888685440200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2011 : prefixCover [2,0,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569440200,0xe6e5c968440200,0xe5c9c866440200,0xc9c8c566440200,0xe8e5a966440200,0xe6c8aa65440200,0xc8c6aa65440200,0xe8a9a566440200,0xc8aaa665440200,0xaaa8a665440200,0xe8e68b65440200,0xe8c68a65440200,0xc8c68a65440200,0xe6aa8865440200,0xc8aa8665440200,0xaaa88665440200,0xe88a8665440200,0xc88a8665440200,0xaa888665440200,0x8a888665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2012 : prefixCover [2,0,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65440200,0xe6c86a65440200,0xc8c66b65440200,0xe6aa6865440200,0xc6aa6865440200,0xaaa66865440200,0xe88b6665440200,0xc88c6665440200,0xa88b6665440200,0x8b886665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2013 : prefixCover [2,0,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665440200,0xc86b6665440200,0xa86c6665440200,0x8b686665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2014 : prefixCover [2,0,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node202 : prefixCover [2,0,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e549440200,0xe6e5c948440200,0xe6c9c548440200,0xc9c6c548440200,0xe6e5a948440200,0xe5c8aa46440200,0xc8c5aa46440200,0xe6aaa945440200,0xc6aaa945440200,0xaaa9a645440200,0xe8e58a46440200,0xe6c98b45440200,0xc9c68a45440200,0xe6aa8945440200,0xd0aa8945440200,0xaaa98645440200,0xe68b8945440200,0xc98a8645440200,0xaa898645440200,0x8a898645440200,0xe8e56b46440200,0xe6c96a45440200,0xd0c96a45440200,0xe6aa6945440200,0xc6aa6945440200,0xa9a66a45440200,0xe68b6945440200,0xc98b6645440200,0xa98c6645440200,0x8b896645440200,0xe66a6945440200,0xc96b6645440200,0xa96b6645440200,0x8b696645440200,0x6b696645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node203 : prefixCover [2,0,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a46440200,0xe6c94a45440200,0xc9c64a45440200,0xe6aa4945440200,0xc6aa4945440200,0xaaa64945440200,0xe68b4945440200,0xc68a4945440200,0xaa8b4645440200,0x8b8a4645440200,0xe66a4945440200,0xd06a4945440200,0xaa6b4645440200,0x8b6a4645440200,0x6b6a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node204 : prefixCover [2,0,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe64a4945440200,0xc64a4945440200,0xaa4b4645440200,0x8b4a4645440200,0x6b4a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node205 : prefixCover [2,0,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b4a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2100 : prefixCover [2,1,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4270200,0xe7e5e4c9260200,0xe6e4c9c8250200,0xe5c9c8c7240200,0xc9c8c7c5240200,0xe8e6e4a9250200,0xe7e5c9a8240200,0xe7c9c5a8240200,0xc9c8c7a5240200,0xe7e5aaa8240200,0xe7c9a8a5240200,0xc9c8a7a5240200,0xe8a9a7a5240200,0xc9a8a7a5240200,0xa9a8a7a5240200,0xe8e7e58a240200,0xe7e5c988240200,0xe5c9c887240200,0xc9c8c785240200,0xe8e5a987240200,0xe7c9a885240200,0xc9c8a785240200,0xe8a9a785240200,0xc9a8a785240200,0xa9a8a785240200,0xe8e78985240200,0xe7c98885240200,0xc9c88785240200,0xe8a98785240200,0xc9a88785240200,0xa9a88785240200,0xe8898785240200,0xc9888785240200,0xa9888785240200,0x89888785240200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2101 : prefixCover [2,1,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569240200,0xe7e5c968240200,0xe5c9c867240200,0xc9c8c567240200,0xe8e5a967240200,0xe5c9a867240200,0xc8c7aa65240200,0xe7aaa865240200,0xc8aaa765240200,0xaaa8a765240200,0xe8e78a65240200,0xe8c78b65240200,0xd1c88a65240200,0xe7aa8865240200,0xc8aa8765240200,0xaaa88765240200,0xe88a8765240200,0xc88a8765240200,0xaa888765240200,0x8a888765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2102 : prefixCover [2,1,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65240200,0xe8c76a65240200,0xc8c76a65240200,0xe7aa6865240200,0xc8aa6765240200,0xaaa86765240200,0xe88a6765240200,0xc88a6765240200,0xaa886765240200,0x8a886765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2103 : prefixCover [2,1,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765240200,0xc86a6765240200,0xaa686765240200,0x8a686765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2104 : prefixCover [2,1,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node211 : prefixCover [2,1,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549240200,0xe7e5c948240200,0xe5c9c847240200,0xc9c8c547240200,0xe8e5a947240200,0xe5c9a847240200,0xc9c8a547240200,0xe8a9a547240200,0xc7aaa945240200,0xaaa9a745240200,0xe8e58b47240200,0xe7c98a45240200,0xc9c78b45240200,0xe7aa8945240200,0xc7aa8945240200,0xaaa98745240200,0xe78a8945240200,0xc98a8745240200,0xaa898745240200,0x8a898745240200,0xe8e56947240200,0xe7c96a45240200,0xc9c76a45240200,0xe7aa6945240200,0xc7aa6945240200,0xaaa96745240200,0xe78a6945240200,0xc98a6745240200,0xaa896745240200,0x8a896745240200,0xe76a6945240200,0xc96a6745240200,0xaa696745240200,0x8a696745240200,0x6a696745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node212 : prefixCover [2,1,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947240200,0xe7c94a45240200,0xc9c74a45240200,0xe7aa4945240200,0xc7aa4945240200,0xaaa74945240200,0xe78a4945240200,0xc98b4745240200,0xa98c4745240200,0x8b894745240200,0xe76a4945240200,0xc96b4745240200,0xa96b4745240200,0x8b694745240200,0x6b694745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node213 : prefixCover [2,1,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945240200,0xc94b4745240200,0xa94b4745240200,0x8b494745240200,0x6b494745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node214 : prefixCover [2,1,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node220 : prefixCover [2,2,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e529240200,0xe7e5c928240200,0xe7c9c528240200,0xc9c7c528240200,0xe8e7a529240200,0xe5c8aa27240200,0xc8c5aa27240200,0xe5aaa827240200,0xc8aaa527240200,0xaaa9a825240200,0xe8e58a27240200,0xe8c58a27240200,0xc9c88a25240200,0xe8a98a25240200,0xc8aa8925240200,0xaaa98825240200,0xe88a8925240200,0xc98a8825240200,0xaa898825240200,0x8a898825240200,0xe8e56b27240200,0xe8c56a27240200,0xc9c86a25240200,0xe8a96a25240200,0xc8aa6925240200,0xaaa96825240200,0xe88a6925240200,0xc98a6825240200,0xaa896825240200,0x8a896825240200,0xe86a6925240200,0xc96a6825240200,0xaa696825240200,0x8a696825240200,0x6a696825240200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node221 : prefixCover [2,2,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a27240200,0xe5c84a27240200,0xc9c84a25240200,0xe8a94a25240200,0xc8aa4925240200,0xaaa94825240200,0xe88a4925240200,0xc98a4825240200,0xaa894825240200,0x8a894825240200,0xe86a4925240200,0xc96a4825240200,0xaa694825240200,0x8a694825240200,0x6a694825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node222 : prefixCover [2,2,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4925240200,0xc94a4825240200,0xaa494825240200,0x8a494825240200,0x6a494825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node223 : prefixCover [2,2,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node23 : prefixCover [2,3] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e52a27240200,0xe8c52a27240200,0xc9c82a25240200,0xe8a92a25240200,0xc8aa2925240200,0xaaa82925240200,0xe88a2925240200,0xc98b2825240200,0xa98c2825240200,0x8b892825240200,0xe86a2925240200,0xc96b2825240200,0xa96b2825240200,0x8b692825240200,0x6b692825240200,0xe84a2925240200,0xc94b2825240200,0xa94b2825240200,0x8b492825240200,0x6b492825240200,0x4b492825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node24 : prefixCover [2,4] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2925240200,0xc92b2825240200,0xa92b2825240200,0x8c292825240200,0x6c292825240200,0x4c292825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node25 : prefixCover [2,5] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3000 : prefixCover [3,0,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4080200,0xe6e5e4c9070200,0xe5e4c9c8060200,0xe4c9c8c7050200,0xc9c8c7c6040200,0xe8e5e4a9060200,0xe7e4c9a8050200,0xe6c9c8a7040200,0xc9c8c7a6040200,0xe8e6a9a7040200,0xe7c9a8a6040200,0xc9c8a7a6040200,0xe8a9a7a6040200,0xc9a8a7a6040200,0xa9a8a7a6040200,0xe8e7e689040200,0xe7e6c988040200,0xe6c9c887040200,0xc9c8c786040200,0xe8e6a987040200,0xe7c9a886040200,0xc9c8a786040200,0xe8a9a786040200,0xc9a8a786040200,0xa9a8a786040200,0xe8e78986040200,0xe7c98886040200,0xc9c88786040200,0xe8a98786040200,0xc9a88786040200,0xa9a88786040200,0xe8898786040200,0xc9888786040200,0xa9888786040200,0x89888786040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3001 : prefixCover [3,0,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669040200,0xe7e6c968040200,0xe6c9c867040200,0xc9c8c766040200,0xe8e6a967040200,0xe7c9a866040200,0xc9c8a766040200,0xe8a9a766040200,0xc9a8a766040200,0xa9a8a766040200,0xe8e78966040200,0xe7c98866040200,0xc9c88766040200,0xe8a98766040200,0xc9a88766040200,0xa9a88766040200,0xe8898766040200,0xc9888766040200,0xa9888766040200,0x89888766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3002 : prefixCover [3,0,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966040200,0xe7c96866040200,0xc9c86766040200,0xe8a96766040200,0xc9a86766040200,0xa9a86766040200,0xe8896766040200,0xc9886766040200,0xa9886766040200,0x89886766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3003 : prefixCover [3,0,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766040200,0xc9686766040200,0xa9686766040200,0x89686766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3004 : prefixCover [3,0,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node301 : prefixCover [3,0,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649040200,0xe7e6c948040200,0xe6c9c847040200,0xc9c8c647040200,0xe8e6a947040200,0xe8c6a947040200,0xc8c7aa46040200,0xe7aaa846040200,0xc8aaa746040200,0xaaa8a746040200,0xe8e78a46040200,0xe8c78b46040200,0xd1c88a46040200,0xe7aa8846040200,0xc8aa8746040200,0xaaa88746040200,0xe88a8746040200,0xc88a8746040200,0xaa888746040200,0x8a888746040200,0xe8e76a46040200,0xe8c76a46040200,0xc8c76a46040200,0xe7aa6846040200,0xc8aa6746040200,0xaaa86746040200,0xe88a6746040200,0xc88a6746040200,0xaa886746040200,0x8a886746040200,0xe86a6746040200,0xc86a6746040200,0xaa686746040200,0x8a686746040200,0x6a686746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node302 : prefixCover [3,0,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46040200,0xe8c74a46040200,0xc8c74a46040200,0xe7aa4846040200,0xc7aa4846040200,0xaaa74846040200,0xe88b4746040200,0xc88c4746040200,0xa88b4746040200,0x8b884746040200,0xe86b4746040200,0xc86b4746040200,0xa86c4746040200,0x8b684746040200,0x6b684746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node303 : prefixCover [3,0,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746040200,0xc84b4746040200,0xa84b4746040200,0x8c484746040200,0x6c484746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node304 : prefixCover [3,0,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node310 : prefixCover [3,1,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e629040200,0xe7e6c928040200,0xe7c9c628040200,0xc9c7c628040200,0xe8e7a629040200,0xe6c8aa27040200,0xc8c6aa27040200,0xe6a9a728040200,0xc7aaa926040200,0xaaa9a726040200,0xe8e68b27040200,0xe7c98a26040200,0xc9c78b26040200,0xe7aa8926040200,0xc7aa8926040200,0xaaa98726040200,0xe78a8926040200,0xc98a8726040200,0xaa898726040200,0x8a898726040200,0xe8e66a27040200,0xe7c96a26040200,0xc9c76a26040200,0xe7aa6926040200,0xc7aa6926040200,0xaaa96726040200,0xe78a6926040200,0xc98a6726040200,0xaa896726040200,0x8a896726040200,0xe76a6926040200,0xc96a6726040200,0xaa696726040200,0x8a696726040200,0x6a696726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node311 : prefixCover [3,1,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e64a27040200,0xe7c94a26040200,0xc9c74a26040200,0xe7aa4926040200,0xc7aa4926040200,0xaaa74926040200,0xe78a4926040200,0xc98b4726040200,0xa98c4726040200,0x8b894726040200,0xe76a4926040200,0xc96b4726040200,0xa96b4726040200,0x8b694726040200,0x6b694726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node312 : prefixCover [3,1,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4926040200,0xc94b4726040200,0xa94b4726040200,0x8b494726040200,0x6b494726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node313 : prefixCover [3,1,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494726040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node32 : prefixCover [3,2] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e62a27040200,0xe7c92a26040200,0xc9c72a26040200,0xe7aa2926040200,0xc7aa2926040200,0xaaa72926040200,0xe78a2926040200,0xd18a2926040200,0xaa8b2726040200,0x8b8a2726040200,0xe76a2926040200,0xc76a2926040200,0xaa6b2726040200,0x8b6a2726040200,0x6b6a2726040200,0xe74a2926040200,0xc74a2926040200,0xaa4b2726040200,0x8b4a2726040200,0x6b4a2726040200,0x4b4a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node33 : prefixCover [3,3] 6 1 := by
  apply prefix_of_audit (ws:=[0xe72a2926040200,0xc72a2926040200,0xaa2b2726040200,0x8b2a2726040200,0x6b2a2726040200,0x4b2a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node34 : prefixCover [3,4] 6 0 := by
  apply prefix_of_audit (ws:=[0x2b2a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node400 : prefixCover [4,0,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e609040200,0xe8e7c609040200,0xe8c7c609040200,0xc8c7c609040200,0xe7e6aa08040200,0xe7c6aa08040200,0xc7c6aa08040200,0xe6aaa907040200,0xc6aaa907040200,0xaaa9a806040200,0xe7e68c08040200,0xe6c98b07040200,0xc9c88a06040200,0xe8a98a06040200,0xc8aa8906040200,0xaaa98806040200,0xe88a8906040200,0xc98a8806040200,0xaa898806040200,0x8a898806040200,0xe7e66a08040200,0xe6c96a07040200,0xc9c86a06040200,0xe8a96a06040200,0xc8aa6906040200,0xaaa96806040200,0xe88a6906040200,0xc98a6806040200,0xaa896806040200,0x8a896806040200,0xe86a6906040200,0xc96a6806040200,0xaa696806040200,0x8a696806040200,0x6a696806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node401 : prefixCover [4,0,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe7e64a08040200,0xe6c94a07040200,0xc9c84a06040200,0xe8a94a06040200,0xc8aa4906040200,0xaaa94806040200,0xe88a4906040200,0xc98a4806040200,0xaa894806040200,0x8a894806040200,0xe86a4906040200,0xc96a4806040200,0xaa694806040200,0x8a694806040200,0x6a694806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node402 : prefixCover [4,0,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4906040200,0xc94a4806040200,0xaa494806040200,0x8a494806040200,0x6a494806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node403 : prefixCover [4,0,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node41 : prefixCover [4,1] 6 2 := by
  apply prefix_of_audit (ws:=[0xe7e62a08040200,0xe6c92a07040200,0xc9c82a06040200,0xe8a92a06040200,0xc8aa2906040200,0xaaa82906040200,0xe88a2906040200,0xc98b2806040200,0xa98c2806040200,0x8b892806040200,0xe86a2906040200,0xc96b2806040200,0xa96b2806040200,0x8b692806040200,0x6b692806040200,0xe84a2906040200,0xc94b2806040200,0xa94b2806040200,0x8b492806040200,0x6b492806040200,0x4b492806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node42 : prefixCover [4,2] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2906040200,0xc92b2806040200,0xa92b2806040200,0x8c292806040200,0x6c292806040200,0x4c292806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node43 : prefixCover [4,3] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292806040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node5 : prefixCover [5] 7 2 := by
  apply prefix_of_audit (ws:=[0xe7e60a08040200,0xe6c90a07040200,0xc9c80a06040200,0xe8a90a06040200,0xc9a80a06040200,0xa9a80a06040200,0xe88b0906040200,0xc88c0906040200,0xaa8b0806040200,0x8b8a0806040200,0xe86b0906040200,0xc86b0906040200,0xaa6b0806040200,0x8b6a0806040200,0x6b6a0806040200,0xe84b0906040200,0xc84b0906040200,0xaa4b0806040200,0x8b4a0806040200,0x6b4a0806040200,0x4b4a0806040200,0xe82b0906040200,0xc82b0906040200,0xaa2b0806040200,0x8b2a0806040200,0x6b2a0806040200,0x4b2a0806040200,0x2b2a0806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node6 : prefixCover [6] 7 1 := by
  apply prefix_of_audit (ws:=[0xe80b0906040200,0xc80b0906040200,0xaa0b0806040200,0x8c0a0806040200,0x6c0a0806040200,0x4c0a0806040200,0x2c0a0806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node7 : prefixCover [7] 7 0 := by
  apply prefix_of_audit (ws:=[0xc0a0806040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
theorem node00000 : prefixCover [0,0,0,0,0] 3 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node000000
  · exact node000001
  · exact node000002
  · exact node000003
  · exact node000004
  · exact node000005
  · exact node000006
  · exact node000007
theorem node0000 : prefixCover [0,0,0,0] 4 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00000
  · exact node00001
  · exact node00002
  · exact node00003
  · exact node00004
  · exact node00005
  · exact node00006
  · exact node00007
theorem node0001 : prefixCover [0,0,0,1] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00010
  · exact node00011
  · exact node00012
  · exact node00013
  · exact node00014
  · exact node00015
  · exact node00016
theorem node0002 : prefixCover [0,0,0,2] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00020
  · exact node00021
  · exact node00022
  · exact node00023
  · exact node00024
  · exact node00025
theorem node000 : prefixCover [0,0,0] 5 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0000
  · exact node0001
  · exact node0002
  · exact node0003
  · exact node0004
  · exact node0005
  · exact node0006
  · exact node0007
theorem node0010 : prefixCover [0,0,1,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00100
  · exact node00101
  · exact node00102
  · exact node00103
  · exact node00104
  · exact node00105
  · exact node00106
theorem node0011 : prefixCover [0,0,1,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00110
  · exact node00111
  · exact node00112
  · exact node00113
  · exact node00114
  · exact node00115
theorem node001 : prefixCover [0,0,1] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0010
  · exact node0011
  · exact node0012
  · exact node0013
  · exact node0014
  · exact node0015
  · exact node0016
theorem node0020 : prefixCover [0,0,2,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00200
  · exact node00201
  · exact node00202
  · exact node00203
  · exact node00204
  · exact node00205
theorem node002 : prefixCover [0,0,2] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0020
  · exact node0021
  · exact node0022
  · exact node0023
  · exact node0024
  · exact node0025
theorem node003 : prefixCover [0,0,3] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0030
  · exact node0031
  · exact node0032
  · exact node0033
  · exact node0034
theorem node00 : prefixCover [0,0] 6 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node000
  · exact node001
  · exact node002
  · exact node003
  · exact node004
  · exact node005
  · exact node006
  · exact node007
theorem node0100 : prefixCover [0,1,0,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01000
  · exact node01001
  · exact node01002
  · exact node01003
  · exact node01004
  · exact node01005
  · exact node01006
theorem node0101 : prefixCover [0,1,0,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01010
  · exact node01011
  · exact node01012
  · exact node01013
  · exact node01014
  · exact node01015
theorem node010 : prefixCover [0,1,0] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0100
  · exact node0101
  · exact node0102
  · exact node0103
  · exact node0104
  · exact node0105
  · exact node0106
theorem node0110 : prefixCover [0,1,1,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01100
  · exact node01101
  · exact node01102
  · exact node01103
  · exact node01104
  · exact node01105
theorem node011 : prefixCover [0,1,1] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0110
  · exact node0111
  · exact node0112
  · exact node0113
  · exact node0114
  · exact node0115
theorem node012 : prefixCover [0,1,2] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0120
  · exact node0121
  · exact node0122
  · exact node0123
  · exact node0124
theorem node01 : prefixCover [0,1] 6 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node010
  · exact node011
  · exact node012
  · exact node013
  · exact node014
  · exact node015
  · exact node016
theorem node0200 : prefixCover [0,2,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node02000
  · exact node02001
  · exact node02002
  · exact node02003
  · exact node02004
  · exact node02005
theorem node020 : prefixCover [0,2,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0200
  · exact node0201
  · exact node0202
  · exact node0203
  · exact node0204
  · exact node0205
theorem node021 : prefixCover [0,2,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0210
  · exact node0211
  · exact node0212
  · exact node0213
  · exact node0214
theorem node02 : prefixCover [0,2] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node020
  · exact node021
  · exact node022
  · exact node023
  · exact node024
  · exact node025
theorem node030 : prefixCover [0,3,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0300
  · exact node0301
  · exact node0302
  · exact node0303
  · exact node0304
theorem node03 : prefixCover [0,3] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node030
  · exact node031
  · exact node032
  · exact node033
  · exact node034
theorem node04 : prefixCover [0,4] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node040
  · exact node041
  · exact node042
  · exact node043
theorem node0 : prefixCover [0] 7 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00
  · exact node01
  · exact node02
  · exact node03
  · exact node04
  · exact node05
  · exact node06
  · exact node07
theorem node1000 : prefixCover [1,0,0,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10000
  · exact node10001
  · exact node10002
  · exact node10003
  · exact node10004
  · exact node10005
  · exact node10006
theorem node1001 : prefixCover [1,0,0,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10010
  · exact node10011
  · exact node10012
  · exact node10013
  · exact node10014
  · exact node10015
theorem node100 : prefixCover [1,0,0] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1000
  · exact node1001
  · exact node1002
  · exact node1003
  · exact node1004
  · exact node1005
  · exact node1006
theorem node1010 : prefixCover [1,0,1,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10100
  · exact node10101
  · exact node10102
  · exact node10103
  · exact node10104
  · exact node10105
theorem node101 : prefixCover [1,0,1] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1010
  · exact node1011
  · exact node1012
  · exact node1013
  · exact node1014
  · exact node1015
theorem node102 : prefixCover [1,0,2] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1020
  · exact node1021
  · exact node1022
  · exact node1023
  · exact node1024
theorem node10 : prefixCover [1,0] 6 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node100
  · exact node101
  · exact node102
  · exact node103
  · exact node104
  · exact node105
  · exact node106
theorem node1100 : prefixCover [1,1,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node11000
  · exact node11001
  · exact node11002
  · exact node11003
  · exact node11004
  · exact node11005
theorem node110 : prefixCover [1,1,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1100
  · exact node1101
  · exact node1102
  · exact node1103
  · exact node1104
  · exact node1105
theorem node111 : prefixCover [1,1,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1110
  · exact node1111
  · exact node1112
  · exact node1113
  · exact node1114
theorem node11 : prefixCover [1,1] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node110
  · exact node111
  · exact node112
  · exact node113
  · exact node114
  · exact node115
theorem node120 : prefixCover [1,2,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1200
  · exact node1201
  · exact node1202
  · exact node1203
  · exact node1204
theorem node12 : prefixCover [1,2] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node120
  · exact node121
  · exact node122
  · exact node123
  · exact node124
theorem node13 : prefixCover [1,3] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node130
  · exact node131
  · exact node132
  · exact node133
theorem node1 : prefixCover [1] 7 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10
  · exact node11
  · exact node12
  · exact node13
  · exact node14
  · exact node15
  · exact node16
theorem node2000 : prefixCover [2,0,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node20000
  · exact node20001
  · exact node20002
  · exact node20003
  · exact node20004
  · exact node20005
theorem node200 : prefixCover [2,0,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2000
  · exact node2001
  · exact node2002
  · exact node2003
  · exact node2004
  · exact node2005
theorem node201 : prefixCover [2,0,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2010
  · exact node2011
  · exact node2012
  · exact node2013
  · exact node2014
theorem node20 : prefixCover [2,0] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node200
  · exact node201
  · exact node202
  · exact node203
  · exact node204
  · exact node205
theorem node210 : prefixCover [2,1,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2100
  · exact node2101
  · exact node2102
  · exact node2103
  · exact node2104
theorem node21 : prefixCover [2,1] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node210
  · exact node211
  · exact node212
  · exact node213
  · exact node214
theorem node22 : prefixCover [2,2] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node220
  · exact node221
  · exact node222
  · exact node223
theorem node2 : prefixCover [2] 7 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node20
  · exact node21
  · exact node22
  · exact node23
  · exact node24
  · exact node25
theorem node300 : prefixCover [3,0,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node3000
  · exact node3001
  · exact node3002
  · exact node3003
  · exact node3004
theorem node30 : prefixCover [3,0] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node300
  · exact node301
  · exact node302
  · exact node303
  · exact node304
theorem node31 : prefixCover [3,1] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node310
  · exact node311
  · exact node312
  · exact node313
theorem node3 : prefixCover [3] 7 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node30
  · exact node31
  · exact node32
  · exact node33
  · exact node34
theorem node40 : prefixCover [4,0] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node400
  · exact node401
  · exact node402
  · exact node403
theorem node4 : prefixCover [4] 7 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node40
  · exact node41
  · exact node42
  · exact node43
theorem node : prefixCover [] 8 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0
  · exact node1
  · exact node2
  · exact node3
  · exact node4
  · exact node5
  · exact node6
  · exact node7
end ToroidalSide18Seven

namespace ToroidalSide18Seven
open Finset
theorem cover : ∀v∈parts 8 7,∃w,List.ofFn (supply w)=v ∧ Function.Injective (point w) := by
  simpa only [prefixCover,List.nil_append] using node

theorem pack {I : Type*} [DecidableEq I] (s : Finset I) (R : I → Finset G)
    (small : s.card ≤ 7) (pairs : ∀i∈s,(R i).card=2)
    (good : ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) :
    ToroidalLinkedPairs.joint R s := of_cover cover s R small pairs good
end ToroidalSide18Seven

namespace ToroidalSide54Two
open Finset ToroidalThreeHorizontal ToroidalSide54Lane Toroidal54Execute ToroidalLinkedPairs
open ToroidalSide54TwoGeometry
variable {I:Type*} [LinearOrder I]

/-- Arbitrary fifteen pair rows and two triple rows can occupy disjoint positions on the 54-cycle. -/
theorem of_exceptions
    (rainPair:∀(A:I→Finset K)(C:Finset I)(a b:I),a≠b→a∉C→b∉C→C.card ≤ 15→
      (∀i∈C,(A i).card=2)→(∀i∈C,Set.InjOn lane (A i:Set K))→(A a).card=3→(A b).card=3→
      Set.InjOn lane (A a:Set K)→Set.InjOn lane (A b:Set K)→WithRoom A C a b 2)
    (mixedPair:∀(A:I→Finset K)(C:Finset I)(a b:I),a≠b→a∉C→b∉C→C.card ≤ 15→
      (∀i∈C,(A i).card=2)→(∀i∈C,Set.InjOn lane (A i:Set K))→(A a).card=3→(A b).card=3→
      Set.InjOn lane (A a:Set K)→(¬Set.InjOn lane (A b:Set K))→
      (¬∃r:L,∀x∈A b,lane x=r)→WithRoom A C a b 3)
    (R:I→Finset K) (P T:Finset I) (dis:Disjoint P T) (pc:P.card=15) (tc:T.card=2)
    (pairs:∀i∈P,(R i).card=2) (tri:∀i∈T,(R i).card=3) : joint R (P∪T) := by
  classical
  apply Toroidal54Loops.withoutLoops R P T dis pairs tri (by omega)
  intro A pair triple good
  obtain ⟨a,b,ab,rfl⟩:=card_eq_two.mp tc
  have ha:=triple a (mem_insert_self _ _)
  have hb:=triple b (mem_insert_of_mem (mem_singleton_self _))
  have fa:a∉P:=fun h=> disjoint_left.mp dis h (mem_insert_self _ _)
  have fb:b∉P:=fun h=> disjoint_left.mp dis h (mem_insert_of_mem (mem_singleton_self _))
  let C:=P.filter (fun i=> Set.InjOn lane (A i:Set K))
  let M:=P\C
  have sub:C⊆P:=filter_subset _ _
  have small:C.card ≤ 15:=(card_le_card sub).trans pc.le
  have split:M∪C=P:=sdiff_union_of_subset sub
  have total:M.card=15-C.card:=by rw [card_sdiff_of_subset sub,pc]
  have separate:Disjoint M C:=disjoint_left.mpr (fun i hi h=>(mem_sdiff.mp hi).2 h)
  have pure (i) (hi:i∈M):∃r:L,∀x∈A i,lane x=r :=
    mono_pair (A i) (pair i (mem_sdiff.mp hi).1)
      (fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩))
  have ok (i) (hi:i∈M):=(good i (mem_sdiff.mp hi).1)
  have all (i) (hi:i∈C):Set.InjOn lane (A i:Set K):=(mem_filter.mp hi).2
  have clear:Disjoint ({a,b}:Finset I) (M∪C):=by rw [split];exact dis.symm
  by_cases e:Toroidal54TwoSchedule.Exceptional (occ (A a)) (occ (A b)) C.card
  · have packed (d:ℕ) (cap:(M.card ≤ 5 ∧ d ≤ 2) ∨ (M.card ≤ 4 ∧ d ≤ 3)) (w:WithRoom A C a b d) :
        joint A (P∪{a,b}) := by
      have f:Disjoint (insert a (insert b C)) M := by
        apply disjoint_left.mpr
        intro i hi im
        rcases mem_insert.mp hi with rfl|h
        · exact fa (mem_sdiff.mp im).1
        rcases mem_insert.mp h with rfl|h
        · exact fb (mem_sdiff.mp im).1
        · exact (mem_sdiff.mp im).2 h
      have s:insert a (insert b C) ∪ M=P∪{a,b} := by
        rw [←split]
        ext i
        simp only [mem_union,mem_insert,mem_singleton]
        tauto
      rw [←s]
      exact finish_lane ToroidalSide18Seven.pack A M C a b d f (fun i hi=> pair i (mem_sdiff.mp hi).1) pure ok cap w
    have ac:a∉C:=fun h=> fa (sub h)
    have bc:b∉C:=fun h=> fb (sub h)
    have sizes (i) (hi:i∈C):=(pair i (sub hi))
    rcases e with ⟨ra,rb,c⟩|⟨orient,c⟩
    · apply packed 2 (Or.inl ⟨by omega,le_rfl⟩)
      exact rainPair A C a b ab ac bc small sizes all ha hb (rainbow_occ _ ra) (rainbow_occ _ rb)
    · apply packed 3 (Or.inr ⟨by omega,le_rfl⟩)
      rcases orient with ⟨ra,tb⟩|⟨rb,ta⟩
      · obtain ⟨bad,nm⟩:=mixed_of_two _ hb tb
        exact mixedPair A C a b ab ac bc small sizes all ha hb (rainbow_occ _ ra) bad nm
      · obtain ⟨bad,nm⟩:=mixed_of_two _ ha ta
        have w:=mixedPair A C b a ab.symm bc ac small sizes all hb ha (rainbow_occ _ rb) bad nm
        unfold WithRoom at w ⊢
        rwa [Finset.insert_comm a b]
  · rw [union_comm,←split]
    exact scheduled ToroidalSide18Seven.pack A M C a b ab separate clear total small
      (fun i hi=> pair i (split ▸ hi)) ha hb pure all ok e
end ToroidalSide54Two

namespace ToroidalTwoTriple
open Finset ToroidalSide54Lane
variable {I G:Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Negating and exchanging the first two layers preserves every prescribed
gap. A collision in both solutions would contradict the given sumset test. -/
theorem reflect (s:Finset I) (a b:I) (d:I→G) (U V:Finset G)
    (room:s.card < Fintype.card G)
    (test:∀u∈U,∀u'∈U,∀v∈V,∀v'∈V,d b-d a≠v+v'-u-u') :
    ∃x:I→G, Set.InjOn x (s:Set I) ∧ Set.InjOn (fun i=> x i+d i) (s:Set I) ∧
      ∀u∈U,∀v∈V,x a+u≠x b+v := by
  classical
  obtain ⟨x,xi,yi⟩:=ToroidalCrossLayer.prescribed s d room
  by_cases good:∀u∈U,∀v∈V,x a+u≠x b+v
  · exact ⟨x,xi,yi,good⟩
  push Not at good
  obtain ⟨u,hu,v,hv,hit⟩:=good
  let y (i:I):= -(x i+d i)
  have swap (i:I) : y i+d i = -x i := by dsimp [y];abel
  refine ⟨y,?_,?_,?_⟩
  · intro i hi j hj eq
    exact yi hi hj (neg_inj.mp eq)
  · intro i hi j hj eq
    change y i+d i=y j+d j at eq
    rw [swap,swap] at eq
    exact xi hi hj (neg_inj.mp eq)
  · intro q hq r hr eq
    apply test u hu q hq v hv r hr
    calc
      _ = ((x a+u)-(x b+v))+((y a+q)-(y b+r))+(v+r-u-q) := by dsimp [y];abel
      _ = _ := by rw [hit,eq];abel

/-- The physical choice of which of a rainbow triple's marks goes in layer
2 changes its reflection invariant even after reduction modulo 3. -/
theorem orient (u v w target:F) :
    (w-u)+(w-u)-(v-u)≠target ∨
    (u-1-v)+(u-1-v)-(w-v)≠target := by
  have never : ∀u v w:F,(w-u)+(w-u)-(v-u)≠(u-1-v)+(u-1-v)-(w-v) := by decide +kernel
  by_cases h:(w-u)+(w-u)-(v-u)=target
  · exact Or.inr (fun eq=> never u v w (h.trans eq.symm))
  · exact Or.inl h

/-- Any specified three residues can be avoided when choosing the dummy
edge of a mixed triple. -/
theorem choose_fake (d u v w:F) : ∃e:F,∀a∈({v,w}:Finset F),∀b∈({v,w}:Finset F),e-d≠a+b-u-u := by
  classical
  let Q:Finset F:={v+v-u-u+d,v+w-u-u+d,w+w-u-u+d}
  have small : Q.card ≤ 3 := by
    calc
      _ ≤ (insert (v+w-u-u+d) ({w+w-u-u+d}:Finset F)).card+1 := card_insert_le _ _
      _ ≤ (({w+w-u-u+d}:Finset F).card+1)+1 := Nat.add_le_add_right (card_insert_le _ _) 1
      _ = 3 := by simp
  have room : Q.card<(univ:Finset F).card := by simp only [card_univ,Fintype.card_fin];omega
  obtain ⟨e,_,out⟩:=exists_mem_notMem_of_card_lt_card room
  refine ⟨e,?_⟩
  intro a ha b hb eq
  have val:e=a+b-u-u+d := by rw [←eq];abel
  apply out
  rcases (mem_insert.mp ha) with rfl|h <;> rcases (mem_insert.mp hb) with rfl|k
  · simp [Q,val]
  · rw [mem_singleton.mp k] at val; simp [Q,val]
  · rw [mem_singleton.mp h] at val; simp [Q,val,add_comm]
  · rw [mem_singleton.mp h,mem_singleton.mp k] at val; simp [Q,val]

end ToroidalTwoTriple

namespace ToroidalTwoTriple
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def shell (d:F) (V:Finset F) (x:F) : Finset K :=
  {make 0 x,make 1 (x+d)} ∪ V.image (fun z=> make 2 (x+z))

private theorem member (d x:F) (V:Finset F) (y:K) : y∈shell d V x ↔
    y=make 0 x ∨ y=make 1 (x+d) ∨ ∃z∈V,y=make 2 (x+z) := by
  simp only [shell,mem_union,mem_insert,mem_singleton,mem_image]
  grind

private theorem spin_member {d x:F} {V:Finset F} {y:K} (hy:y∈shell d V 0) :
    y+spin x∈shell d V x := by
  apply (member ..).mpr
  rcases (member ..).mp hy with rfl|rfl|⟨z,hz,rfl⟩
  · exact Or.inl (by simp [make_spin])
  · exact Or.inr (Or.inl (by simp [make_spin,add_comm]))
  · exact Or.inr (Or.inr ⟨z,hz,by simp [make_spin,add_comm]⟩)

private theorem apart {d e x y:F} {U V:Finset F} (left:x≠y) (right:x+d≠y+e)
    (top:∀u∈U,∀v∈V,x+u≠y+v) : Disjoint (shell d U x) (shell e V y) := by
  refine disjoint_left.mpr ?_
  intro k hx hy
  have l01:(0:L)≠1:=by decide
  have l02:(0:L)≠2:=by decide
  have l12:(1:L)≠2:=by decide
  rcases (member ..).mp hx with h|h|⟨u,hu,h⟩ <;>
    rcases (member ..).mp hy with k'|k'|⟨v,hv,k'⟩ <;>
    have same := (make_inj ..).mp (h.symm.trans k') <;> grind

def PlacedWith (R:I→Finset K) (s:Finset I) (m:ℕ) : Prop :=
    ∃h:I→K,(∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      (slice (s.biUnion (fun i=> shift (R i) (h i))) 2).card ≤ m

theorem boxes (R:I→Finset K) (s:Finset I) (a b:I) (d:I→F) (U V:Finset F)
    (size:s.card<18) (ne:a≠b)
    (fits:∀i∈s,∃h:K,shift (R i) h⊆shell (d i) (if i=a then U else if i=b then V else ∅) 0)
    (test:∀u∈U,∀u'∈U,∀v∈V,∀v'∈V,d b-d a≠v+v'-u-u') :
    PlacedWith R s (U.card+V.card) := by
  classical
  let E (i:I):Finset F:=if i=a then U else if i=b then V else ∅
  obtain ⟨x,xi,yi,cross⟩:=reflect s a b d U V (by simpa only [Fintype.card_fin] using size) test
  have allFits (i:I) : ∃h:K,i∈s→shift (R i) h⊆shell (d i) (E i) 0 := by
    by_cases hi:i∈s
    · obtain ⟨h,H⟩:=fits i hi; exact ⟨h,fun _=> H⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose q good using allFits
  let h (i:I):K:=q i+spin (x i)
  have inc (i:I) (hi:i∈s) : shift (R i) (h i)⊆shell (d i) (E i) (x i) := by
    rw [show h i=q i+spin (x i) by rfl,←shift_shift54]
    intro y hy
    obtain ⟨z,hz,rfl⟩:=mem_map.mp hy
    exact spin_member (good i hi hz)
  have eab (i:I) (u:F) (hu:u∈E i) : (i=a ∧ u∈U) ∨ (i=b ∧ u∈V) := by
    by_cases ia:i=a <;> by_cases ib:i=b <;> simp_all [E]
  refine ⟨h,?_,?_⟩
  · intro i hi j hj ij
    apply Disjoint.mono (inc i hi) (inc j hj)
    apply apart (fun eq=> ij (xi hi hj eq)) (fun eq=> ij (yi hi hj eq))
    intro u hu v hv
    rcases eab i u hu with ⟨rfl,memU⟩|⟨rfl,memU⟩ <;>
      rcases eab j v hv with ⟨rfl,memV⟩|⟨rfl,memV⟩
    · exact (ij rfl).elim
    · exact cross u (by assumption) v (by assumption)
    · exact (cross v (by assumption) u (by assumption)).symm
    · exact (ij rfl).elim
  let Z:=(U.image (fun u=> x a+u)) ∪ (V.image (fun v=> x b+v))
  have sub:slice (s.biUnion (fun i=> shift (R i) (h i))) 2 ⊆ Z := by
    intro z hz
    obtain ⟨i,hi,mem⟩:=mem_biUnion.mp (mem_slice.mp hz)
    rcases (member ..).mp (inc i hi mem) with eq|eq|⟨u,hu,eq⟩
    · exact (show (2:L)≠0 by decide) ((make_inj ..).mp eq).1 |>.elim
    · exact (show (2:L)≠1 by decide) ((make_inj ..).mp eq).1 |>.elim
    have fine:=((make_inj ..).mp eq).2
    rcases eab i u hu with ⟨rfl,m⟩|⟨rfl,m⟩
    · exact mem_union_left _ (mem_image.mpr ⟨u,m,fine.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨u,m,fine.symm⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

end ToroidalTwoTriple

namespace ToroidalTwoTriple
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def Fits (A:Finset K) (d:F) (U:Finset F) := ∃h:K,shift A h⊆shell d U 0

theorem fits_rain (A:Finset K) (q:K) (u v w:F) (shape:shift A q=rainbow u v w) :
    Fits A (v-u) {w-u} := by
  refine ⟨q+spin (-u),?_⟩
  rw [←shift_shift54,shape,spin_rainbow]
  simp [shell,rainbow,sub_eq_add_neg]

theorem fits_mixed (A:Finset K) (q:K) (k:L) (v w:F) (low:k≠2) (d u:F)
    (shape:shift A q={make k 0,make 2 v,make 2 w}) :
    ∃e:F,∃V:Finset F,Fits A e V ∧ V.card ≤ 2 ∧
      ∀z∈V,∀z'∈V,e-d≠z+z'-u-u := by
  classical
  obtain ⟨f,test⟩:=choose_fake d u v w
  have cap (a b:F):({a,b}:Finset F).card ≤ 2 := by
    calc
      _ ≤ ({b}:Finset F).card+1 := card_insert_le .. 
      _ = 2 := by simp
  by_cases zero:k=0
  · subst k
    refine ⟨f,{v,w},⟨q,?_⟩,cap ..,test⟩
    rw [shape]
    simp [shell]
    intro z hz
    simp only [mem_insert,mem_singleton] at hz ⊢
    tauto
  · have one:k=1 := by fin_cases k <;> simp_all
    subst k
    refine ⟨-f,{v+ -f,w+ -f},⟨q+spin (-f),?_⟩,cap ..,?_⟩
    · rw [←shift_shift54,shape]
      simp [shift,Equiv.coe_addRight,make_spin,shell]
      intro z hz
      simp only [mem_insert,mem_singleton] at hz ⊢
      tauto
    · intro z hz z' hz' eq
      have choose (y:F) (hy:y∈({v + -f,w + -f}:Finset F)) : ∃a∈({v,w}:Finset F), y=a+ -f := by
        rcases mem_insert.mp hy with h|h
        · exact ⟨v,by simp,h⟩
        · exact ⟨w,by simp,mem_singleton.mp h⟩
      obtain ⟨a,ha,rfl⟩:=choose z hz
      obtain ⟨b,hb,rfl⟩:=choose z' hz'
      apply test a ha b hb
      calc
        f-d = (-f-d)+(f+f) := by abel
        _ = _ := by rw [eq]; abel

theorem assemble (R:I→Finset K) (C:Finset I) (a b:I) (ab:a≠b)
    (freshA:a∉C) (freshB:b∉C) (cap:C.card ≤ 15)
    (pairs:∀i∈C,(R i).card=2) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (d e:F) (U V:Finset F) (A:Fits (R a) d U) (B:Fits (R b) e V)
    (test:∀u∈U,∀u'∈U,∀v∈V,∀v'∈V,e-d≠v+v'-u-u') :
    PlacedWith R (insert a (insert b C)) (U.card+V.card) := by
  classical
  have pairRep (i:I) : ∃g:F,i∈C → Fits (R i) g ∅ := by
    by_cases hi:i∈C
    · obtain ⟨g,q,h⟩:=cross_pair _ (pairs i hi) (cross i hi)
      refine ⟨g,fun _=>⟨-q,?_⟩⟩
      change R i=shift (pair g) q at h
      rw [h,shift_shift54,add_neg_cancel]
      simp [shift,shell,pair]
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose g pick using pairRep
  let D (i:I):F:=if i=a then d else if i=b then e else g i
  have n:(insert a (insert b C)).card<18 := by
    rw [card_insert_of_notMem (by simp [ab,freshA]),card_insert_of_notMem freshB];omega
  apply boxes R _ a b D U V n ab
  · intro i hi
    rcases mem_insert.mp hi with rfl|m
    · simpa [D,Fits] using A
    rcases mem_insert.mp m with rfl|m
    · simpa [D,Fits,ab.symm] using B
    · have ia:i≠a:=fun h=> freshA (h ▸ m)
      have ib:i≠b:=fun h=> freshB (h ▸ m)
      simpa [D,Fits,ia,ib] using pick i m
  · simpa [D,ab.symm] using test

omit [DecidableEq I] in
theorem PlacedWith.mono {R:I→Finset K} {s:Finset I} {c d:ℕ} (h:PlacedWith R s c) (cd:c ≤ d) :
    PlacedWith R s d := by
  obtain ⟨f,free,cap⟩:=h
  exact ⟨f,free,cap.trans cd⟩

end ToroidalTwoTriple

namespace ToroidalTwoTriple
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

private theorem no_shift (A:Finset K):shift A 0=A  := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩:=mem_map.mp hx
    change y+0=x at eq
    simpa [←eq] using hy
  · intro hx;exact mem_map.mpr ⟨x,hx,add_zero x⟩

private theorem orient_fit (A:Finset K) (u v w:F) (shape:A=rainbow u v w) (target:F) :
    ∃d z:F,Fits A d {z} ∧ z+z-d≠target := by
  rcases orient u v w target with first|second
  · exact ⟨_,_,fits_rain A 0 u v w ((no_shift A).trans shape),first⟩
  · have h:shift A (-1)=rainbow v w (u-1) := by rw [shape,rotate_first]
    exact ⟨_,_,fits_rain A (-1) v w (u-1) h,second⟩

theorem rain_pair (R:I→Finset K) (C:Finset I) (a b:I) (ab:a≠b)
    (freshA:a∉C) (freshB:b∉C) (cap:C.card ≤ 15)
    (pairs:∀i∈C,(R i).card=2) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (sizeA:(R a).card=3) (sizeB:(R b).card=3)
    (rainA:Set.InjOn lane (R a:Set K)) (rainB:Set.InjOn lane (R b:Set K)) :
    PlacedWith R (insert a (insert b C)) 2 := by
  obtain ⟨u,v,w,A⟩:=rainbow_coords _ sizeA rainA
  obtain ⟨u',v',w',B⟩:=rainbow_coords _ sizeB rainB
  let e:=v'-u'
  let y:=w'-u'
  obtain ⟨d,x,fa,neq⟩:=orient_fit (R a) u v w A (y+y-e)
  have fb:Fits (R b) e {y} := fits_rain _ 0 u' v' w' ((no_shift _).trans B)
  have test : ∀u∈({x}:Finset F),∀u'∈({x}:Finset F),∀v∈({y}:Finset F),∀v'∈({y}:Finset F),e-d≠v+v'-u-u' := by
    simp only [mem_singleton,forall_eq]
    intro eq
    apply neq
    calc
      x+x-d = x+x+(e-d)-e := by abel
      _ = _ := by rw [eq];abel
  exact (assemble R C a b ab freshA freshB cap pairs cross d e {x} {y} fa fb test).mono (by simp)

theorem mixed_pair (R:I→Finset K) (C:Finset I) (a b:I) (ab:a≠b)
    (freshA:a∉C) (freshB:b∉C) (cap:C.card ≤ 15)
    (pairs:∀i∈C,(R i).card=2) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (sizeA:(R a).card=3) (sizeB:(R b).card=3)
    (rainA:Set.InjOn lane (R a:Set K)) (bad:¬Set.InjOn lane (R b:Set K))
    (nonmono:¬∃r:L,∀x∈R b,lane x=r) : PlacedWith R (insert a (insert b C)) 3 := by
  obtain ⟨u,v,w,A⟩:=rainbow_coords _ sizeA rainA
  obtain ⟨q,k,v',w',low,_,B⟩:=mixed_coords _ sizeB bad nonmono
  let d:=v-u
  let x:=w-u
  have fa:Fits (R a) d {x} := fits_rain _ 0 u v w ((no_shift _).trans A)
  obtain ⟨e,V,fb,sz,anti⟩:=fits_mixed _ q k v' w' low d x B
  have test : ∀u∈({x}:Finset F),∀u'∈({x}:Finset F),∀v∈V,∀v'∈V,e-d≠v+v'-u-u' := by
    simpa only [mem_singleton,forall_eq] using anti
  exact (assemble R C a b ab freshA freshB cap pairs cross d e {x} V fa fb test).mono (by simp only [card_singleton];omega)

end ToroidalTwoTriple

namespace ToroidalSide54Two
open Finset ToroidalSide54Lane ToroidalLinkedPairs
/-- Arbitrary fifteen pair rows and two triple rows can occupy disjoint positions on the 54-cycle. -/
theorem pack {I:Type*} [LinearOrder I] (R:I→Finset K) (P T:Finset I) (dis:Disjoint P T)
    (pc:P.card=15) (tc:T.card=2) (pairs:∀i∈P,(R i).card=2) (tri:∀i∈T,(R i).card=3) :
    joint R (P∪T) :=
  of_exceptions ToroidalTwoTriple.rain_pair ToroidalTwoTriple.mixed_pair R P T dis pc tc pairs tri
end ToroidalSide54Two

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro R P T sep pc tc pairs triples
  exact ToroidalSide54Two.pack R P T sep pc tc pairs triples
