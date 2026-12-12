import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1
import Mathlib

/-! Pack 57 marks using three residue classes of size 19 and preserve a pair of distinct residues in the two exceptional vertical profiles.
Credit: @Katsurado
-/

namespace ToroidalR8FiniteBand
section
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
end
section
namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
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
end
section
namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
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
end
section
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
end
section
namespace ToroidalSide57Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 57
abbrev Move := List ℕ × ℕ
def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=> x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=> min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=> x+k*y) e t
def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  let w := (dot t t + 1)/2
  decide (t.length=L ∧ 0 < k ∧ L=3 ∧ dot t e+(k-1)*w<19 ∧ (k=1 ∨ k*w<19))
def inventory (moves : List Move) := moves.flatMap (fun (t,k)=> List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest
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
end ToroidalSide57Layers
end
section
namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]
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
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd
end ToroidalSide35Difference
end
section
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
end
section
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
end
section
namespace ToroidalSide57Layers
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
end ToroidalSide57Layers
end
section
namespace ToroidalSide57Layers
open Finset ToroidalThreeHorizontal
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
private theorem negative_coords (L : ℕ) (good : L=3) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 57 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  subst L
  decide +kernel
theorem counts_rotate (L : ℕ) (good : L=3) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 57 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 57 q.val)) i ((i+q.val)%L)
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
theorem orient_to (L : ℕ) (good : L=3) (A : Finset K) (t : List ℕ)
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
end ToroidalSide57Layers
end
section
namespace ToroidalSide57Layers
open Finset ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
theorem ofFn_counts (A : Finset K) :
    List.ofFn (ToroidalPrimeFibers.counts 3 19 A)=counts 3 A := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i<3 := by simpa [counts] using hj
    simp only [List.getElem_ofFn,counts,List.getElem_map,List.getElem_range]
    unfold ToroidalPrimeFibers.counts ToroidalPrimeFibers.layer layer
    congr 1
    ext x
    simp [ToroidalPrimeFibers.residue,Fin.ext_iff]
theorem ofFn_dot (t u : Fin 3→ℕ) :
    dot (List.ofFn t) (List.ofFn u)=ToroidalPrimeFibers.dot 3 t u := by
  simp [dot,ToroidalPrimeFibers.dot,Fin.sum_univ_succ,List.ofFn_succ,List.zipWith]
private theorem repr (t : List ℕ) (len:t.length=3) :
    List.ofFn (fun r:Fin 3=> t.getD r.val 0)=t := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (s : Finset I) (old : Finset K)
    (t : List ℕ) (same : ∀i∈s,canon (counts 3 (R i))=canon t)
    (ok : permitted 3 (counts 3 old) t s.card=true) :
    ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,counts 3 (shift (R i) (h i))=t := by
  classical
  let a (r : Fin 3) := t.getD r.val 0
  let w := (dot t t+1)/2
  obtain ⟨len,pos,_,avail,room⟩ := of_decide_eq_true ok
  have list : List.ofFn a=t := repr t len
  have sq : ToroidalPrimeFibers.dot 3 a a=dot t t := by rw [←ofFn_dot,list]
  have load : ToroidalPrimeFibers.dot 3 a (ToroidalPrimeFibers.counts 3 19 old)=dot t (counts 3 old) := by
    rw [←ofFn_dot,list,ofFn_counts]
  have orient (i : I) : ∃o:K, i∈s → counts 3 (shift (R i) o)=t := by
    by_cases hi:i∈s
    · obtain ⟨v,hv⟩ := orient_to 3 rfl (R i) t len (same i hi)
      exact ⟨v,fun _=> hv⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose o he using orient
  have counts_eq (i) (hi:i∈s) : ToroidalPrimeFibers.counts 3 19 (shift (R i) (o i))=a := by
    apply List.ofFn_injective
    rw [ofFn_counts,list,he i hi]
  have weight : ∃ u : ℕ,(s.card ≤ 1 ∨ ToroidalPrimeFibers.dot 3 a a ≤ 2*u) ∧ s.card*u<19 ∧
      ToroidalPrimeFibers.dot 3 a (ToroidalPrimeFibers.counts 3 19 old)+(s.card-1)*u<19 := by
    rcases room with one|many
    · refine ⟨0,Or.inl one.le,by simp,?_⟩
      simpa [one,load] using avail
    · refine ⟨w,Or.inr ?_,many,by simpa only [load,w] using avail⟩
      rw [sq]
      dsimp only [w]
      omega
  obtain ⟨u,pair,limit,free⟩ := weight
  obtain ⟨h,away,apart,final⟩ := ToroidalPrimeFibers.oriented_batch 3 19 R s o old a u counts_eq pair limit free
  refine ⟨h,away,apart,fun i hi=>?_⟩
  rw [←ofFn_counts,final i hi,list]
theorem batches (R : K→Finset K) : Batches 3 R := fun s old t same ok=> batch R s old t same ok
theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=> canon (counts 3 (R i)))))
    (ok : run 3 (List.replicate 3 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset :=
  execute_with 3 R (batches R) ids nd moves shapes ok
end ToroidalSide57Layers
end
section
namespace ToroidalSide57Packing
open Finset ToroidalSide57Layers
abbrev Shape := List ℕ
def pairTypes : List Shape := [[0,0,2],[0,1,1]]
def tripleTypes : List Shape := [[0,0,3],[0,2,1],[0,1,2],[1,1,1]]
def tag (R : K→Finset K) (i : K) := canon (counts 3 (R i))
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
    (ok : (parts 3 r).all (fun v=> decide (canon v∈keys))=true) : canon (counts 3 A)∈keys := by
  have mem:=parts_mem (counts 3 A)
  rw [counts_length,counts_sum 3 (by decide),size] at mem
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
  copies pairTypes (v.take 2) ++ copies tripleTypes (v.drop 2)
def missing : List ℕ → Bool
  | [a,_,c,d,e,_] => a==0 && c==0 && d==0 && e==0
  | _ => false
def Evidence (v : List ℕ) : Prop := missing v=true ∨
  ∃ms, (inventory ms).Perm (expected v) ∧ run 3 [0,0,0] ms=true
def Coverage (p t : ℕ) : Prop :=
  ∀a ≤ p,∀v∈parts 4 t,Evidence ([a,p-a]++v)
def alphabet : List Shape :=
  [[2,0,0],[0,0,2],[0,2,0],[1,1,0],[1,0,1],[0,1,1],
   [3,0,0],[0,0,3],[0,3,0],[2,1,0],[1,0,2],[0,2,1],
   [2,0,1],[0,1,2],[1,2,0],[1,1,1],[1,1,1],[1,1,1]]
def readMoves : ℕ → ℕ → List Move
  | 0,_ => []
  | n+1,w => (alphabet.getD ((w/32)%32) [],(w%32)+1)::readMoves n (w/1024)
def decode (w : ℕ) := readMoves (w%32) (w/32)
def wordOK (v : List ℕ) (w : ℕ) : Bool :=
  if w=0 then missing v else
  decide ((inventory (decode w)).Perm (expected v)) && run 3 [0,0,0] (decode w)
def readBlock (a b : ℕ) : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => wordOK ([a,b]++v) w && readBlock a b vs ws
  | _,_ => false
theorem block_sound (a b : ℕ) (vs : List (List ℕ)) (ws : List ℕ)
    (ok : readBlock a b vs ws=true) : ∀v∈vs,Evidence ([a,b]++v) := by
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
        · have both := Bool.and_eq_true_iff.mp (show (decide ((inventory (decode w)).Perm (expected ([a,b]++v))) &&
              run 3 [0,0,0] (decode w))=true from by simpa [wordOK,zero] using first)
          exact Or.inr ⟨decode w,of_decide_eq_true both.1,both.2⟩
      · exact ih ws rest v more
end ToroidalSide57Packing
end
section
namespace ToroidalTripleFiber
open Finset
abbrev Id (p : ℕ) := Fin (3*p)
abbrev L := Fin 3
abbrev G (p : ℕ) := Fin 3 × ZMod p
def shape {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (a : Id p→L→ZMod p)
    (i : Id p) : Finset (G p) :=
  if i∈P then {(0,0),(1,d i)} else univ.image (fun k : L=>(k,a i k))
def normalized {p : ℕ} (P T : Finset (Id p)) (d : Id p→ZMod p)
    (a : Id p→L→ZMod p) : Prop :=
  ∃h:Id p→G p,∀i∈P∪T,∀j∈P∪T,i≠j →
    Disjoint ((shape P d a i).map (Equiv.addRight (h i)).toEmbedding)
      ((shape P d a j).map (Equiv.addRight (h j)).toEmbedding)
def atLayer {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (a : Id p→L→ZMod p)
    (o : Id p→L) (x : Id p→ZMod p) (i : Id p) (k : L) : ZMod p :=
  (if i∈P then (if k=0 then 0 else d i) else a i (o i+k))+x i
def before {p : ℕ} (P T : Finset (Id p)) (l : Id p) (k : L) :=
  if k=2 then T else (P.erase l)∪T
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset ToroidalThreeHorizontal
private theorem crt_fin_val (k : ℕ) [NeZero k] (i : Fin k) : (ZMod.finEquiv k i).val=i.val := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => rfl
noncomputable def coordinates (p : ℕ) [NeZero p] (co : Nat.Coprime 3 p) : Id p ≃+ G p :=
  ((ZMod.finEquiv (3*p)).toAddEquiv.trans (ZMod.chineseRemainder co).toAddEquiv).trans
    (((ZMod.finEquiv 3).symm.toAddEquiv).prodCongr (AddEquiv.refl (ZMod p)))
theorem coordinates_layer (p : ℕ) [NeZero p] (co : Nat.Coprime 3 p) (x : Id p) :
    ((coordinates p co x).1).val=x.val%3 := by
  have eq : ZMod.chineseRemainder co (ZMod.finEquiv (3*p) x)=
      ((x.val:ZMod 3),(x.val:ZMod p)) := by
    change (ZMod.cast (ZMod.finEquiv (3*p) x) : ZMod 3 × ZMod p)=_
    rw [ZMod.cast_eq_val,crt_fin_val] <;> rfl
  change ((ZMod.finEquiv 3).symm (ZMod.chineseRemainder co (ZMod.finEquiv (3*p) x)).1).val=_
  rw [eq] <;> rfl
theorem coordinates_high (p : ℕ) [NeZero p] (co : Nat.Coprime 3 p) (x : Id p) :
    ((coordinates p co x).2).val=x.val%p := by
  have eq : ZMod.chineseRemainder co (ZMod.finEquiv (3*p) x)=
      ((x.val:ZMod 3),(x.val:ZMod p)) := by
    change (ZMod.cast (ZMod.finEquiv (3*p) x) : ZMod 3 × ZMod p)=_
    rw [ZMod.cast_eq_val,crt_fin_val] <;> rfl
  change (ZMod.chineseRemainder co (ZMod.finEquiv (3*p) x)).2.val=_
  rw [eq]
  exact ZMod.val_natCast _ _
theorem two_points {p : ℕ} (e : Id p→G p) (A : Finset (Id p)) (sz : A.card=2)
    (sep : Set.InjOn (fun x=>(e x).1) (A : Set (Id p))) :
    ∃u:G p,∃d:ZMod p,∀x∈A,e x+u∈({(0,0),(1,d)} : Finset (G p)) := by
  have directed (a b : Id p) (direction : (e b).1-(e a).1=1) :
      ∃u:G p,∃d:ZMod p,∀x∈({a,b} : Finset (Id p)),e x+u∈({(0,0),(1,d)} : Finset (G p)) := by
    refine ⟨-e a,(e b).2-(e a).2,?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · apply mem_insert.mpr
      left
      change e x + -(e x)=0
      exact add_neg_cancel _
    · have xb:=mem_singleton.mp hx
      subst x
      apply mem_insert_of_mem
      apply mem_singleton.mpr
      apply Prod.ext
      · change (e b).1 + -(e a).1=1
        simpa only [sub_eq_add_neg] using direction
      · change (e b).2 + -(e a).2=(e b).2-(e a).2
        rw [sub_eq_add_neg]
  obtain ⟨a,b,ab,same⟩:=card_eq_two.mp sz
  have ah : a∈A := by simp [same]
  have bh : b∈A := by simp [same]
  have ne : (e a).1≠(e b).1 := fun eq=> ab (sep ah bh eq)
  have cases3 : ∀i j:Fin 3,i≠j → j-i=1 ∨ i-j=1 := by decide
  rcases cases3 _ _ ne with f|r
  · rw [same]
    exact directed a b f
  · rw [same,Finset.pair_comm a b]
    exact directed b a r
private theorem graph_points {p : ℕ} (e : Id p→G p) (A : Finset (Id p))
    (sep : Set.InjOn (fun x=>(e x).1) (A : Set (Id p))) :
    ∃a:Fin 3→ZMod p,∀x∈A,e x∈univ.image (fun k:Fin 3=>(k,a k)) := by
  classical
  let f (k : Fin 3) := if h : ∃y∈A,(e y).1=k then (e (Classical.choose h)).2 else 0
  refine ⟨f,?_⟩
  intro x hx
  let k:Fin 3:=(e x).1
  have h : ∃y∈A,(e y).1=k := ⟨x,hx,rfl⟩
  refine mem_image.mpr ⟨k,mem_univ _,Prod.ext rfl ?_⟩
  have pick := Classical.choose_spec h
  have eq : Classical.choose h=x := sep pick.1 hx pick.2
  simp only [f,dif_pos h,eq]
theorem of_normalized (p : ℕ) [NeZero p] (co : Nat.Coprime 3 p)
    (R : Id p→Finset (Id p)) (P T : Finset (Id p))
    (pairs : ∀i∈P,(R i).card=2 ∧ Set.InjOn (fun x : Id p=> x.val%3) (R i : Set (Id p)))
    (triples : ∀i∈T,Set.InjOn (fun x : Id p=> x.val%3) (R i : Set (Id p)))
    (pack : ∀(d : Id p→ZMod p) (a : Id p→Fin 3→ZMod p),normalized P T d a) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  classical
  let e:=coordinates p co
  have conv (A : Finset (Id p)) (ok : Set.InjOn (fun x : Id p=> x.val%3) (A:Set (Id p))) :
      Set.InjOn (fun x=>(e x).1) (A:Set (Id p)) := by
    intro x hx y hy eq
    apply ok hx hy
    change x.val%3=y.val%3
    rw [←coordinates_layer p co x,←coordinates_layer p co y]
    exact congrArg Fin.val eq
  have family (i : Id p) : ∃d:ZMod p,∃a:Fin 3→ZMod p,∃u:G p, i∈P∪T → ∀x∈R i,
      e x+u ∈ (if i∈P then ({(0,0),(1,d)} : Finset (G p)) else univ.image (fun k : Fin 3=>(k,a k))) := by
    by_cases hi : i∈P
    · obtain ⟨u,d,inside⟩:=two_points e (R i) (pairs i hi).1 (conv _ (pairs i hi).2)
      exact ⟨d,fun _=>0,u,fun _ x hx=> by simpa only [if_pos hi] using inside x hx⟩
    by_cases ht : i∈T
    · obtain ⟨a,inside⟩:=graph_points e (R i) (conv _ (triples i ht))
      exact ⟨0,a,0,fun _ x hx=> by simpa only [if_neg hi,add_zero] using inside x hx⟩
    · exact ⟨0,fun _=>0,0,fun h=> False.elim ((mem_union.mp h).elim hi ht)⟩
  choose d a u localMem using family
  obtain ⟨h,hs⟩:=pack d a
  let v (i : Id p) := e.symm (u i+h i)
  have send (i : Id p) (hi : i∈P∪T) (w : Id p) (hw : w∈shift (R i) (v i)) :
      e w∈(shape P d a i).map (Equiv.addRight (h i)).toEmbedding := by
    obtain ⟨x,hx,eq⟩:=mem_map.mp hw
    change x+v i=w at eq
    have mem : e x+u i∈shape P d a i := localMem i hi x hx
    refine mem_map.mpr ⟨e x+u i,mem,?_⟩
    change e x+u i+h i=e w
    rw [←eq,map_add,show e (v i)=u i+h i from e.apply_symm_apply _,add_assoc]
  refine ⟨v,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro w hwI hwJ
  exact disjoint_left.mp (hs i hi j hj ne) (send i hi w hwI) (send j hj w hwJ)
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem graph_batch (p : ℕ) [Fact p.Prime] (m : ℕ) (S : Finset (Id p)) (f : Id p→Fin m→ZMod p) (old : Fin m→Finset (ZMod p))
    (w : ℕ) (two : m ≤ w+w) (room : S.card*w < p)
    (space : (∑k,(old k).card)+(S.card*w-w) < p) :
    ∃ x : Id p→ZMod p, (∀i∈S,∀k,f i k+x i∉old k) ∧
      ∀k,Set.InjOn (fun i=> f i k+x i) (S : Set (Id p)) := by
  classical
  let U (i : S) := univ.biUnion (fun k:Fin m=>(old k).image (fun a=> a-f i k))
  let D (i j : S) := univ.image (fun k:Fin m=> f i k-f j k)
  have size (i : S) : (U i).card≤∑k,(old k).card :=
    card_biUnion_le.trans (sum_le_sum (fun k _=> card_image_le))
  have total : (∑_i:S,w)=S.card*w := by simp
  obtain ⟨v,away,diff⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun _ : S=> w)
    (fun i=>(U i)ᶜ) D (by rwa [total]) (fun i=> by
      rw [total,card_compl,ZMod.card]; have := size i; omega)
    (fun i j _=>(card_image_le.trans (by simpa using two)))
  let x (i : Id p) := if h:i∈S then v ⟨i,h⟩ else 0
  have eq (i:Id p) (hi:i∈S) : x i=v ⟨i,hi⟩ := dif_pos hi
  refine ⟨x,?_,?_⟩
  · intro i hi k mem
    apply (mem_compl.mp (away ⟨i,hi⟩))
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_image.mpr ⟨_,mem,by rw [←eq i hi]; abel⟩⟩
  · intro k i hi j hj same
    by_contra ne
    let u:S:=⟨i,hi⟩
    let z:S:=⟨j,hj⟩
    have contradiction (y t:S) (lt:y < t) (hit : f y k+v y=f t k+v t) : False := by
      apply diff y t lt
      apply mem_image.mpr
      refine ⟨k,mem_univ _,?_⟩
      change f y k-f t k=v t-v y
      linear_combination hit
    have hit : f u k+v u=f z k+v z := by simpa only [←eq i hi,←eq j hj,u,z] using same
    rcases lt_or_gt_of_ne (show u≠z from fun h=> ne (congrArg Subtype.val h)) with lt|gt
    · exact contradiction u z lt hit
    · exact contradiction z u gt hit.symm
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem prepare (p : ℕ) [Fact p.Prime] (P T : Finset (Id p)) (sep:Disjoint P T) (d:Id p→ZMod p) (a:Id p→L→ZMod p) (o:Id p→L)
    (hp : 5 ≤ p) (pos : 1 ≤ T.card) (cap : 2*T.card ≤ p-1)
    (mass : P.card+2*T.card=p+1) (l:Id p) (hl:l∈P) :
    ∃x:Id p→ZMod p,∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set (Id p)) := by
  classical
  obtain ⟨z,_,tz⟩ := graph_batch p 3 T (fun i k=> a i (o i+k)) (fun _=>∅) 2 (by decide)
    (by omega) (by simp; omega)
  let P' := P.erase l
  let tval (k:L) (i:Id p) := a i (o i+k)+z i
  let old (k:Fin 2) := T.image (tval k.castSucc)
  have count (k:Fin 2) : (old k).card=T.card := card_image_of_injOn (tz _)
  have nP : P'.card=P.card-1 := card_erase_of_mem hl
  let f (i:Id p) (k:Fin 2) : (ZMod p) := if k=0 then 0 else d i
  obtain ⟨y,avoid,py⟩ := graph_batch p 2 P' f old 1 (by decide)
    (by rw [nP]; omega)
    (by simp only [count,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,nP,mul_one]
        omega)
  let x (i:Id p) := if i∈P then y i else z i
  have nt (i:Id p) (hi:i∈T) : i∉P := fun hp=> disjoint_left.mp sep hp hi
  have tr (k:L) (i:Id p) (hi:i∈T) : atLayer P d a o x i k=tval k i := by simp [atLayer,x,nt i hi,tval]
  have pa (k:Fin 2) (i:Id p) (hi:i∈P') : atLayer P d a o x i k.castSucc=f i k+y i := by
    have hp:=mem_of_mem_erase hi
    fin_cases k <;> simp [atLayer,x,hp,f]
  refine ⟨x,fun k=>?_⟩
  by_cases two:k=2
  · subst k
    intro i hi j hj e
    change atLayer P d a o x i 2=atLayer P d a o x j 2 at e
    change i∈T at hi
    change j∈T at hj
    rw [tr _ _ hi,tr _ _ hj] at e
    exact tz _ hi hj e
  have kl:k.val<2 := by
    have kn:k.val≠2 := fun h=> two (Fin.ext h)
    have h:k.val<3:=k.isLt
    omega
  let r:Fin 2:=⟨k.val,kl⟩
  have eq : r.castSucc=k := Fin.ext rfl
  intro i hi j hj e
  change atLayer P d a o x i k=atLayer P d a o x j k at e
  have mem (i:Id p) (hi:i∈before P T l k) : i∈P' ∨ i∈T := by simpa [before,two,P'] using hi
  rcases mem _ hi with ip|it <;> rcases mem _ hj with jp|jt
  · rw [←eq,pa r i ip,pa r j jp] at e
    exact py _ ip jp e
  · exfalso
    apply avoid i ip r
    exact mem_image.mpr ⟨j,jt,by rw [←eq,pa r i ip,tr _ j jt] at e; exact e.symm⟩
  · exfalso
    apply avoid j jp r
    exact mem_image.mpr ⟨i,it,by rw [←eq,pa r j jp,tr _ i it] at e; exact e⟩
  · rw [tr _ i it,tr _ j jt] at e
    exact tz _ it jt e
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
variable {p : ℕ}
def taken (P T : Finset (Id p)) (l : Id p) (d : Id p→ZMod p) (a : Id p→L→ZMod p) (o : Id p→L) (x : Id p→ZMod p) (k : L) : Finset (ZMod p) :=
  (before P T l k).image (fun i=> atLayer P d a o x i k)
private def oldShift (P : Finset (Id p)) (o : Id p→L) (x : Id p→ZMod p) (i : Id p) : G p :=
  (if i∈P then 0 else -o i,x i)
private theorem occupied (P T : Finset (Id p)) (l : Id p) (d : Id p→ZMod p) (a : Id p→L→ZMod p) (o : Id p→L) (x : Id p→ZMod p)
    (i : Id p) (hi : i∈P∪T) (ne : i≠l) (z : G p)
    (hz : z∈(shape P d a i).map (Equiv.addRight (oldShift P o x i)).toEmbedding) :
    i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1 := by
  obtain ⟨w,hw,e⟩:=mem_map.mp hz
  change w+oldShift P o x i=z at e
  subst z
  by_cases h : i∈P
  · have memb : w=(0,0) ∨ w=(1,d i) := by simpa only [shape,if_pos h,mem_insert,mem_singleton] using hw
    have zero : (0:L)≠2 := by decide
    have one : (1:L)≠2 := by decide
    have nonzero : (1:L)≠0 := by decide
    rcases memb with rfl|rfl <;> simp [oldShift,before,atLayer,h,ne,zero,one,nonzero]
  · have it : i∈T := (mem_union.mp hi).resolve_left h
    have memb : w∈univ.image (fun q : L=>(q,a i q)) := by simpa only [shape,if_neg h] using hw
    obtain ⟨q,_,rfl⟩:=mem_image.mp memb
    have ident : o i+(q + -o i)=q := by abel
    have old : oldShift P o x i=(-o i,x i) := by simp [oldShift,h]
    rw [old]
    change i∈before P T l (q + -o i) ∧ a i q+x i=atLayer P d a o x i (q + -o i)
    constructor
    · by_cases top : q + -o i=2 <;> simp [before,top,it]
    · simp [atLayer,h,ident]
theorem extend (P T : Finset (Id p)) (_sep : Disjoint P T) (d : Id p→ZMod p) (a : Id p→L→ZMod p)
    (o : Id p→L) (l : Id p) (hl : l∈P) (x : Id p→ZMod p)
    (inj : ∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set (Id p)))
    (k : L) (b : ZMod p) (hole : b∉taken P T l d a o x k)
    (next : b+d l∉taken P T l d a o x (k+1)) : normalized P T d a := by
  let v (i : Id p) : G p := if i=l then (k,b) else oldShift P o x i
  have last (z : G p) (hz : z∈(shape P d a l).map (Equiv.addRight (v l)).toEmbedding) :
      z.2∉taken P T l d a o x z.1 := by
    obtain ⟨w,hw,e⟩:=mem_map.mp hz
    change w+v l=z at e
    have memb : w=(0,0) ∨ w=(1,d l) := by simpa only [shape,if_pos hl,mem_insert,mem_singleton] using hw
    subst z
    rcases memb with rfl|rfl
    · simpa [v] using hole
    · simpa [v,add_comm] using next
  have earlier (i : Id p) (hi:i∈P∪T) (ne:i≠l) (z : G p)
      (hz : z∈(shape P d a i).map (Equiv.addRight (v i)).toEmbedding) :
      i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1 :=
    occupied P T l d a o x i hi ne z (by simpa only [v,if_neg ne] using hz)
  have included (i : Id p) (z : G p) (h : i∈before P T l z.1 ∧ z.2=atLayer P d a o x i z.1) :
      z.2∈taken P T l d a o x z.1 := mem_image.mpr ⟨i,h.1,h.2.symm⟩
  refine ⟨v,?_⟩
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro z zi zj
  by_cases il : i=l
  · subst i
    exact last z zi (included j z (earlier j hj ij.symm z zj))
  by_cases jl : j=l
  · subst j
    exact last z zj (included i z (earlier i hi il z zi))
  have bi:=earlier i hi il z zi
  have bj:=earlier j hj jl z zj
  exact ij (inj z.1 bi.1 bj.1 (bi.2.symm.trans bj.2))
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
variable {p : ℕ} [NeZero p]
theorem hole_sum (P T : Finset (Id p)) (sep : Disjoint P T) (d:(Id p)→(ZMod p)) (a:(Id p)→L→(ZMod p)) (o:(Id p)→L)
    (x:(Id p)→(ZMod p)) (l:(Id p)) (_hl:l∈P)
    (inj:∀k:L,Set.InjOn (fun i=> atLayer P d a o x i k) (before P T l k : Set (Id p))) :
    (∑z∈((before P T l 0).image (fun i=> atLayer P d a o x i 0))ᶜ,z)-
      (∑z∈((before P T l 1).image (fun i=> atLayer P d a o x i 1))ᶜ,z)=
      (∑i∈P.erase l,d i)+(∑j∈T,(a j (o j+1)-a j (o j))) := by
  classical
  let f (k:L) (i:(Id p)) := atLayer P d a o x i k
  let V (k:L) := (before P T l k).image (f k)
  have balance (k:L) :
      (∑z∈(V k)ᶜ,z)+(∑i∈before P T l k,f k i)=∑z:(ZMod p),z := by
    have sumEq : (∑z∈V k,z)=(∑i∈before P T l k,f k i) := by
      dsimp only [V]
      rw [sum_image (fun i hi j hj eq=> inj k hi hj eq)]
    rw [←sumEq]
    exact sum_compl_add_sum (V k) (fun z=> z)
  have b0 : before P T l 0=P.erase l∪T := if_neg (by decide : (0:L)≠2)
  have b1 : before P T l 1=P.erase l∪T := if_neg (by decide : (1:L)≠2)
  have dis : Disjoint (P.erase l) T := sep.mono_left (erase_subset ..)
  have pairSum : (∑i∈P.erase l,(f 1 i-f 0 i))=∑i∈P.erase l,d i := by
    apply sum_congr rfl
    intro i hi
    have hp := mem_of_mem_erase hi
    simp [f,atLayer,hp]
  have tripleSum : (∑j∈T,(f 1 j-f 0 j))=∑j∈T,(a j (o j+1)-a j (o j)) := by
    apply sum_congr rfl
    intro j hj
    have hp : j∉P := fun h=> disjoint_left.mp sep h hj
    simp [f,atLayer,hp]
  change (∑z∈(V 0)ᶜ,z)-(∑z∈(V 1)ᶜ,z)=_
  calc
    _=(∑i∈before P T l 1,f 1 i)-(∑i∈before P T l 0,f 0 i) := by
      linear_combination balance 0-balance 1
    _=_ := by
      rw [b1,b0,sum_union dis,sum_union dis,←pairSum,←tripleSum]
      simp only [sum_sub_distrib]
      abel
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
variable {p : ℕ}
theorem sum_translate (S : Finset (ZMod p)) (d : ZMod p) :
    (∑x∈S.map (Equiv.addRight d).toEmbedding,x)=(∑x∈S,x)+(S.card:ZMod p)*d := by
  simp only [sum_map,Equiv.coe_toEmbedding,Equiv.coe_addRight,sum_add_distrib,
    sum_const,nsmul_eq_mul]
theorem obstruction (A B C : Finset (ZMod p)) (T : ℕ) (d : ZMod p)
    (ha : A.card=T) (hb : B.card=T) (hc : C.card=T)
    (bc : ∀x∈B,x+d∈C) (ca : ∀x∈C,x+d∈A) :
    B.map (Equiv.addRight d).toEmbedding=C ∧ C.map (Equiv.addRight d).toEmbedding=A ∧
      (∑x∈A,x)-(∑x∈B,x)=(2*(T:ZMod p))*d := by
  classical
  have same (U V : Finset (ZMod p)) (size : U.card=V.card) (inside : ∀x∈U,x+d∈V) :
      U.map (Equiv.addRight d).toEmbedding=V := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
      exact inside y hy
    · simpa only [card_map] using size.ge
  have eb:=same B C (hb.trans hc.symm) bc
  have ec:=same C A (hc.trans ha.symm) ca
  refine ⟨eb,ec,?_⟩
  have bsum:=sum_translate B d
  have csum:=sum_translate C d
  rw [eb,hb] at bsum
  rw [ec,hc] at csum
  rw [csum,bsum]
  ring
theorem obstruction_of_blocked (A B C : Finset (ZMod p)) (T : ℕ) (d : ZMod p)
    (ha : A.card=T) (hb : B.card=T) (hc : C.card=T)
    (blocked₁ : ¬(∃x∈B,x+d∉C)) (blocked₂ : ¬(∃x:ZMod p,x∉C ∧ x+d∈A)) :
    B.map (Equiv.addRight d).toEmbedding=C ∧ C.map (Equiv.addRight d).toEmbedding=A ∧
      (∑x∈A,x)-(∑x∈B,x)=(2*(T:ZMod p))*d := by
  classical
  have ca : A⊆C.map (Equiv.addRight d).toEmbedding := by
    intro y hy
    have yes : y-d∈C := by
      by_contra no
      exact blocked₂ ⟨y-d,no,by simpa using hy⟩
    exact mem_map.mpr ⟨y-d,yes,sub_add_cancel y d⟩
  have eq : A=C.map (Equiv.addRight d).toEmbedding :=
    eq_of_subset_of_card_le ca (by simp only [card_map,ha,hc,le_refl])
  apply obstruction A B C T d ha hb hc
  · intro x hx
    exact Classical.byContradiction (fun no => blocked₁ ⟨x,hx,no⟩)
  · intro x hx
    rw [eq]
    exact mem_map.mpr ⟨x,hx,rfl⟩
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
variable {p : ℕ} [Fact p.Prime]
theorem rigid (five : 5 ≤ p) (P T : Finset (Fin (3*p))) (d : Fin (3*p)→ZMod p) (a : Fin (3*p)→Fin 3→ZMod p)
    (pop : P.card+2*T.card=p+1) (pos : 0 < T.card) (small : 2*T.card < p)
    (forced : ∀i∈P,∀o:Fin (3*p)→Fin 3,
      (∑j∈P,d j)+(∑j∈T,(a j (o j+1)-a j (o j)))=(2*(T.card:ZMod p)+1)*d i) :
    (∀j∈T,∀k,a j k=a j 0) ∧
      (if 2*(T.card:ZMod p)+1=0 then (∑i∈P,d i)=0 else ∀i∈P,d i=0) := by
  classical
  let w : ZMod p := 2*(T.card:ZMod p)+1
  let delta (j : Fin (3*p)) (k : Fin 3) := a j (k+1)-a j k
  have f (i) (hi:i∈P) (o:Fin (3*p)→Fin 3) :
      (∑j∈P,d j)+(∑j∈T,delta j (o j))=w*d i := forced i hi o
  obtain ⟨i₀,hi₀⟩:=card_pos.mp (show 0 < P.card by omega)
  have castNZ (k:ℕ) (lo:0 < k) (hi:k < p) : (k:ZMod p)≠0 := by
    intro eq
    exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff _ _).mp eq))
  have three : (3:ZMod p)≠0 := castNZ 3 (by decide) (by omega)
  have localEq (j) (hj:j∈T) (k:Fin 3) : delta j k=delta j 0 := by
    let o (s:Fin 3) := Function.update (fun _:Fin (3*p)=>(0:Fin 3)) j s
    have eval (s:Fin 3) : (∑u∈T,delta u (o s u))=(∑u∈T.erase j,delta u 0)+delta j s := by
      calc
        _=(∑u∈T.erase j,delta u (o s u))+delta j (o s j) := (T.sum_erase_add _ hj).symm
        _=(∑u∈T.erase j,delta u 0)+delta j s := by
          simp only [o,Function.update_self]
          apply congrArg (fun v : ZMod p=> v+delta j s)
          apply sum_congr rfl
          intro u hu
          rw [Function.update_of_ne (mem_erase.mp hu).1]
    have h₁:=f i₀ hi₀ (o k)
    have h₀:=f i₀ hi₀ (o 0)
    rw [eval] at h₁ h₀
    exact add_left_cancel (add_left_cancel (h₁.trans h₀.symm))
  have triple (j) (hj:j∈T) (k:Fin 3) : a j k=a j 0 := by
    have h₁: a j 1-a j 0=a j 2-a j 1 := (localEq j hj 1).symm
    have h₂: a j 1-a j 0=a j 0-a j 2 := (localEq j hj 2).symm
    have hz : (3:ZMod p)*(a j 1-a j 0)=0 := by linear_combination h₁+h₂
    have z₁:=sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left three)
    have z₂: a j 2=a j 0 := by linear_combination -h₁+2*z₁
    fin_cases k <;> first | rfl | exact z₁ | exact z₂
  have roots : (∑j∈T,delta j 0)=0 := by
    apply sum_eq_zero
    intro j hj
    exact sub_eq_zero.mpr (triple j hj (0+1))
  have weights (i) (hi:i∈P) : (∑j∈P,d j)=w*d i := by
    simpa only [roots,add_zero] using f i hi (fun _=>0)
  refine ⟨triple,?_⟩
  change if w=0 then (∑i∈P,d i)=0 else ∀i∈P,d i=0
  by_cases wn : w=0
  · rw [if_pos wn]
    simpa only [wn,zero_mul] using weights i₀ hi₀
  rw [if_neg wn]
  have massF : (P.card:ZMod p)+2*(T.card:ZMod p)=1 := by
    have h := congrArg (fun z:ℕ=>(z:ZMod p)) pop
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self,zero_add] using h
  have diff : (P.card:ZMod p)-w≠0 := by
    intro eq
    dsimp only [w] at eq
    have bad : (4:ZMod p)*(T.card:ZMod p)=0 := by linear_combination massF-eq
    exact (mul_ne_zero (castNZ 4 (by decide) (by omega)) (castNZ T.card pos (by omega))) bad
  intro i hi
  have same (j) (hj:j∈P) : d j=d i :=
    mul_left_cancel₀ wn ((weights j hj).symm.trans (weights i hi))
  have total : (∑j∈P,d j)=(P.card:ZMod p)*d i := by
    calc
      _=∑_j∈P,d i := sum_congr rfl same
      _=_ := by rw [sum_const,nsmul_eq_mul]
  have zero : ((P.card:ZMod p)-w)*d i=0 := by
    rw [sub_mul,←total,←weights i hi,sub_self]
  exact (mul_eq_zero.mp zero).resolve_left diff
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem rigid_pack {p : ℕ} [Fact p.Prime] (P T : Finset (Id p)) (d : Id p→ZMod p)
    (a : Id p→Fin 3→ZMod p) (room : (P∪T).card ≤ p)
    (pair : ∀i∈P,d i=0) (triple : ∀i∈T,∀k,a i k=a i 0) :
    normalized P T d a := by
  classical
  let U:=P∪T
  let base (i : Id p) : ZMod p := if i∈P then 0 else a i 0
  have constant (i : Id p) (hi:i∈U) (z:G p) (hz:z∈shape P d a i) : z.2=base i := by
    by_cases hp:i∈P
    · simp only [shape,if_pos hp,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · simp [base,hp]
      · simpa [base,hp] using pair i hp
    · have ht:= (mem_union.mp hi).resolve_left hp
      simp only [shape,if_neg hp] at hz
      obtain ⟨k,_,rfl⟩:=mem_image.mp hz
      simpa [base,hp] using triple i ht k
  let e:=Fintype.equivFinOfCardEq (α:=U) (n:=U.card) (by simp)
  let f:=Fintype.equivFinOfCardEq (α:=ZMod p) (n:=p) (ZMod.card p)
  let g (i:U) := f.symm ⟨(e i).val,(e i).isLt.trans_le room⟩
  have inj : Function.Injective g := by
    intro i j eq
    exact e.injective (Fin.ext (congrArg (fun u:Fin p=> u.val) (f.symm.injective eq)))
  let h (i:Id p) : G p := (0,if hi:i∈U then g ⟨i,hi⟩-base i else 0)
  have atTarget (i:Id p) (hi:i∈U) (x:G p)
      (hx:x∈(shape P d a i).map (Equiv.addRight (h i)).toEmbedding) : x.2=g ⟨i,hi⟩ := by
    obtain ⟨z,hz,eq⟩:=mem_map.mp hx
    change z+h i=x at eq
    rw [←eq]
    change z.2+(if hj:i∈U then g ⟨i,hj⟩-base i else 0)=g ⟨i,hi⟩
    rw [dif_pos hi,constant i hi z hz]
    abel
  refine ⟨h,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro x hx hy
  exact ne (congrArg Subtype.val (inj ((atTarget i hi x hx).symm.trans (atTarget j hj x hy))))
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem boundary_pack {p:ℕ} [Fact p.Prime] (P T:Finset (Id p)) (sep:Disjoint P T)
    (d:Id p→ZMod p) (a:Id p→L→ZMod p) (room:T.card+2 ≤ p) (two:P.card=2)
    (balance:(∑i∈P,d i)=0) (flat:∀j∈T,∀k,a j k=a j 0) : normalized P T d a := by
  classical
  obtain ⟨u,v,ne,eq⟩:=card_eq_two.mp two
  subst P
  have hu : u∈({u,v}:Finset (Id p)) := by simp
  have hv : v∈({u,v}:Finset (Id p)) := by simp
  have bal : d u+d v=0 := by simpa [sum_pair ne] using balance
  by_cases zero:d u=0
  · apply rigid_pack _ _ _ _ (by rw [card_union_of_disjoint sep,card_pair ne]; omega) _ flat
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact zero
    · obtain rfl:=mem_singleton.mp h
      simpa [zero] using bal
  let free := ({0,d u}:Finset (ZMod p))ᶜ
  have count : T.card ≤ free.card := by
    rw [show free.card=p-2 by unfold free; rw [card_compl,ZMod.card,card_pair (Ne.symm zero)]]
    omega
  let g : T ↪ free := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using count))
  let h (i:Id p) : G p := (0,if i=u then 0 else if i=v then d u else
    if hi:i∈T then (g ⟨i,hi⟩).val-a i 0 else 0)
  let S:=fun i=>(shape {u,v} d a i).map (Equiv.addRight (h i)).toEmbedding
  have left {z:G p} (hz:z∈S u) : z=(0,0) ∨ z=(1,d u) := by
    obtain ⟨y,hy,eq⟩:=mem_map.mp hz
    change y+h u=z at eq
    rw [shape,if_pos hu] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> simp [←eq,h,Prod.ext_iff]
  have right {z:G p} (hz:z∈S v) : z=(0,d u) ∨ z=(1,0) := by
    obtain ⟨y,hy,eq⟩:=mem_map.mp hz
    change y+h v=z at eq
    rw [shape,if_pos hv] at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> simp [←eq,h,ne.symm,Prod.ext_iff,add_comm (d v),bal]
  have atT (i:Id p) (hi:i∈T) (z:G p) (hz:z∈S i) : z.2=(g ⟨i,hi⟩).val := by
    have out : i∉({u,v}:Finset (Id p)) := fun h'=> disjoint_left.mp sep h' hi
    have iu:i≠u:=fun e=> out (e ▸ hu)
    have iv:i≠v:=fun e=> out (e ▸ hv)
    obtain ⟨y,hy,eq⟩:=mem_map.mp hz
    change y+h i=z at eq
    rw [shape,if_neg out] at hy
    obtain ⟨k,_,rfl⟩:=mem_image.mp hy
    rw [←eq]
    change a i k+(if i=u then 0 else if i=v then d u else if hi:i∈T then _ else 0)=_
    rw [if_neg iu,if_neg iv,dif_pos hi,flat i hi k]; abel
  have frame (i:Id p) (hi:i∈({u,v}:Finset (Id p))) (z:G p) (hz:z∈S i) :
      z.2∈({0,d u}:Finset (ZMod p)) := by
    rcases mem_insert.mp hi with rfl|v'
    · rcases left hz with rfl|rfl <;> simp
    · obtain rfl:=mem_singleton.mp v'
      rcases right hz with rfl|rfl <;> simp
  refine ⟨h,fun i hi j hj neq=> disjoint_left.mpr (fun z zi zj=>?_)⟩
  rcases mem_union.mp hi with ip|it <;> rcases mem_union.mp hj with jp|jt
  · rcases mem_insert.mp ip with rfl|iv <;> rcases mem_insert.mp jp with rfl|jv
    · exact neq rfl
    · obtain rfl:=mem_singleton.mp jv
      rcases left zi with rfl|rfl <;> rcases right zj with e|e <;> simp_all [Prod.ext_iff]
    · obtain rfl:=mem_singleton.mp iv
      rcases left zj with rfl|rfl <;> rcases right zi with e|e <;> simp_all [Prod.ext_iff]
    · exact neq ((mem_singleton.mp iv).trans (mem_singleton.mp jv).symm)
  · have e:=frame i ip z zi
    rw [atT j jt z zj] at e
    exact mem_compl.mp (g ⟨j,jt⟩).property e
  · have e:=frame j jp z zj
    rw [atT i it z zi] at e
    exact mem_compl.mp (g ⟨i,it⟩).property e
  · exact neq (congrArg Subtype.val (g.injective (Subtype.ext ((atT i it z zi).symm.trans (atT j jt z zj)))))
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem forced {p : ℕ} [Fact p.Prime] (P T : Finset (Id p)) (sep:Disjoint P T) (d:Id p→ZMod p) (a:Id p→L→ZMod p)
    (hp:5 ≤ p) (pos:0 < T.card) (small:2*T.card < p) (mass:P.card+2*T.card=p+1)
    (no:¬normalized P T d a) (l:Id p) (hl:l∈P) (o:Id p→L) :
    (∑j∈P,d j)+(∑j∈T,(a j (o j+1)-a j (o j)))=(2*(T.card:ZMod p)+1)*d l := by
  classical
  obtain ⟨x,inj⟩:=prepare p P T sep d a o hp pos (by omega) mass l hl
  let U := taken P T l d a o x
  have card (k:L) : (U k).card=(before P T l k).card := card_image_of_injOn (inj k)
  have sums : ((P.erase l)∪T).card=P.card-1+T.card := by
    rw [card_union_of_disjoint (sep.mono_left (erase_subset _ _)),card_erase_of_mem hl]
  have holes (k:L) (ne:k≠2) : (U k)ᶜ.card=T.card := by
    rw [card_compl,ZMod.card,card,before,if_neg ne,sums]
    omega
  have c2 : (U 2).card=T.card := by rw [card]; simp [before]
  have reject (k:L) (b:ZMod p) (hb:b∉U k) (hv:b+d l∉U (k+1)) := no (extend P T sep d a o l hl x inj k b hb hv)
  have bc : ¬∃b∈(U 1)ᶜ,b+d l∉U 2 := by
    rintro ⟨b,h,h'⟩
    exact reject 1 b (mem_compl.mp h) h'
  have ca : ¬∃b:ZMod p,b∉U 2 ∧ b+d l∈(U 0)ᶜ := by
    rintro ⟨b,h,h'⟩
    exact reject 2 b h (mem_compl.mp h')
  have sum := (obstruction_of_blocked (U 0)ᶜ (U 1)ᶜ (U 2) T.card (d l)
    (holes 0 (by decide)) (holes 1 (by decide)) c2 bc ca).2.2
  have calculated := hole_sum P T sep d a o x l hl inj
  have move := (calculated.symm.trans sum)
  have insert := add_sum_erase P d hl
  rw [←insert]
  calc
    d l + (∑j∈P.erase l,d j) + (∑j∈T,(a j (o j+1)-a j (o j))) =
        ((∑j∈P.erase l,d j)+(∑j∈T,(a j (o j+1)-a j (o j))))+d l := by abel
    _ = _ := by rw [move]; ring
theorem normalized_exact {p:ℕ} [Fact p.Prime] (P T:Finset (Id p)) (sep:Disjoint P T)
    (d:Id p→ZMod p) (a:Id p→L→ZMod p) (hp:5 ≤ p) (pos:0 < T.card)
    (small:2*T.card < p) (mass:P.card+2*T.card=p+1) : normalized P T d a := by
  classical
  by_contra no
  obtain ⟨flat,split⟩:=rigid hp P T d a mass pos small (forced P T sep d a hp pos small mass no)
  by_cases border:2*(T.card:ZMod p)+1=0
  · rw [if_pos border] at split
    have cast : ((2*T.card+1:ℕ):ZMod p)=0 := by push_cast; exact border
    have div:= (ZMod.natCast_eq_zero_iff _ _).mp cast
    have lb:=Nat.le_of_dvd (by omega : 0<2*T.card+1) div
    apply no (boundary_pack P T sep d a (by omega) (by omega) split flat)
  · rw [if_neg border] at split
    apply no (rigid_pack P T d a ?_ split flat)
    rw [card_union_of_disjoint sep]; omega
theorem normalized_le {p:ℕ} [Fact p.Prime] (P T:Finset (Id p)) (sep:Disjoint P T)
    (d:Id p→ZMod p) (a:Id p→L→ZMod p) (hp:5 ≤ p) (pos:0 < T.card)
    (small:2*T.card < p) (mass:P.card+2*T.card ≤ p+1) : normalized P T d a := by
  classical
  have subset:P⊆Tᶜ := fun i hi=> mem_compl.mpr (disjoint_left.mp sep hi)
  let m:=p+1-2*T.card
  have avail:m ≤ Tᶜ.card := by rw [card_compl]; simp only [Id,Fintype.card_fin]; dsimp [m]; omega
  have le:P.card ≤ m := by dsimp [m]; omega
  obtain ⟨U,sub,away,uc⟩:=exists_subsuperset_card_eq subset le avail
  have clear:Disjoint U T:=disjoint_left.mpr (fun _ hi=> mem_compl.mp (away hi))
  obtain ⟨h,hh⟩:=normalized_exact U T clear d a hp pos small (by dsimp [m] at uc; omega)
  have keep:P∪T⊆U∪T:=union_subset_union sub (Subset.rfl)
  have eq (i:Id p) (hi:i∈P∪T) : shape P d a i=shape U d a i := by
    by_cases pi:i∈P
    · simp [shape,pi,sub pi]
    · have ti:=(mem_union.mp hi).resolve_left pi
      simp [shape,pi,show i∉U from fun ui=> disjoint_left.mp clear ui ti]
  exact ⟨h,fun i hi j hj ne=> by rw [eq i hi,eq j hj]; exact hh i (keep hi) j (keep hj) ne⟩
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem pack_rows {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (R : Id p→Finset (Id p))
    (P T:Finset (Id p)) (sep:Disjoint P T) (pos:0 < T.card) (small:2*T.card < p)
    (mass:P.card+2*T.card ≤ p+1)
    (pairs:∀i∈P,(R i).card=2 ∧ Set.InjOn (fun x : Id p=> x.val%3) (R i : Set (Id p)))
    (triples:∀i∈T,Set.InjOn (fun x : Id p=> x.val%3) (R i : Set (Id p))) :
    ToroidalLinkedPairs.joint R (P∪T) := by
  have co : Nat.Coprime 3 p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (show ¬p∣3 from fun h=> by have:=Nat.le_of_dvd (by decide : 0<3) h; omega) |>.symm
  exact of_normalized p co R P T pairs triples (fun d a=> normalized_le P T sep d a hp pos small mass)
end ToroidalTripleFiber
end
section
namespace ToroidalSide57Packing
open Finset ToroidalSide57Layers
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private theorem injective_rows (A : Finset K) (size : A.card=2 ∨ A.card=3)
    (shape : canon (counts 3 A)=[0,1,1] ∨ canon (counts 3 A)=[1,1,1]) :
    Set.InjOn (fun x : K=> x.val%3) (A : Set K) := by
  let vectors:=parts 3 2 ++ parts 3 3
  have check : vectors.all (fun v=> !(decide (canon v=[0,1,1] ∨ canon v=[1,1,1])) ||
      v.all (fun u=> decide (u ≤ 1)))=true := by decide +kernel
  have mem:=parts_mem (counts 3 A)
  rw [counts_length,counts_sum 3 (by decide)] at mem
  have inside : counts 3 A∈vectors := by
    rcases size with h|h
    · rw [h] at mem; exact List.mem_append_left _ mem
    · rw [h] at mem; exact List.mem_append_right _ mem
  have good:=List.all_eq_true.mp check _ inside
  simp only [decide_eq_true shape,Bool.not_true,Bool.false_or] at good
  intro x hx y hy equal
  let z:=x.val%3
  have here:(layer 3 A z).card∈counts 3 A :=
    List.mem_map_of_mem (f:=fun r=>(layer 3 A r).card) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have cap:=of_decide_eq_true (List.all_eq_true.mp good _ here)
  exact card_le_one.mp cap x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,equal.symm⟩)
theorem crossed (R : K→Finset K) (P T : Finset K) (sep : Disjoint P T) (pos : 0 < T.card)
    (bound : T.card ≤ 8) (room : P.card+2*T.card ≤ 20)
    (two : ∀i∈P,(R i).card=2) (three : ∀i∈T,(R i).card=3)
    (pair : ∀i∈P,tag R i=[0,1,1]) (trip : ∀i∈T,tag R i=[1,1,1]) :
    ToroidalLinkedPairs.joint R (P∪T) :=
  ToroidalTripleFiber.pack_rows (p:=19) (by decide) R P T sep pos (by omega) room
    (fun i hi=>⟨two i hi,injective_rows _ (Or.inl (two i hi)) (Or.inl (pair i hi))⟩)
    (fun i hi=> injective_rows _ (Or.inr (three i hi)) (Or.inr (trip i hi)))
end ToroidalSide57Packing
end
section
namespace ToroidalSide57Packing
open Finset ToroidalSide57Layers
def Placed (R : K→Finset K) (s : Finset K) : Prop :=
  ∃h : K→K,∀i∈s,∀j∈s,i≠j→Disjoint
    ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)
def ExactRows (t p : ℕ) : Prop :=
  ∀(R : K→Finset K) (P T : Finset K), Disjoint P T → P.card=p → T.card=t →
    (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) → Placed R (P∪T)
theorem fewer_pairs {t p : ℕ} (solver : ExactRows t p) (space : t+p ≤ 57)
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
theorem place_of_coverage {p t : ℕ} (pos : 0 < t) (bound : t ≤ 8) (room : p+2*t ≤ 20) (cover : Coverage p t) : ExactRows t p := by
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
  let a:=pl.count [0,0,2]
  let b:=pl.count [0,1,1]
  let c:=tl.count [0,0,3]
  let d:=tl.count [0,2,1]
  let e:=tl.count [0,1,2]
  let f:=tl.count [1,1,1]
  have pcount : a+b=p := by
    have h:=freq_total pairTypes pl (by decide) ps
    simpa [a,b,pairTypes,freq,pl,pc] using h
  have tcount : c+(d+(e+f))=t := by
    have h:=freq_total tripleTypes tl (by decide) ts
    simpa [c,d,e,f,tripleTypes,freq,tl,tc] using h
  have porder : pl.Perm (copies pairTypes [a,b]) := grouped pl pairTypes (by decide) ps
  have torder : tl.Perm (copies tripleTypes [c,d,e,f]) := grouped tl tripleTypes (by decide) ts
  have inside := parts_mem [c,d,e,f]
  have sz : [c,d,e,f].sum=t := by simpa using tcount
  rw [sz] at inside
  have ev:=cover a (by omega) [c,d,e,f] inside
  rw [show p-a=b by omega] at ev
  rcases ev with miss|⟨ms,perm,run⟩
  · simp only [List.cons_append,List.nil_append,missing,Bool.and_eq_true_iff,beq_iff_eq] at miss
    have za : a=0 := by tauto
    have zc : c=0 := by tauto
    have zd : d=0 := by tauto
    have ze : e=0 := by tauto
    apply crossed R P T dis (by omega) (by omega) (by omega) pairs triples
    · intro i hi
      have eq : pl.Perm (List.replicate b [0,1,1]) := by simpa [pairTypes,copies,za] using porder
      exact (List.mem_replicate.mp (eq.mem_iff.mp (List.mem_map_of_mem (f:=tag R) (mem_toList.mpr hi)))).2
    · intro i hi
      have eq : tl.Perm (List.replicate f [1,1,1]) := by simpa [tripleTypes,copies,zc,zd,ze] using torder
      exact (List.mem_replicate.mp (eq.mem_iff.mp (List.mem_map_of_mem (f:=tag R) (mem_toList.mpr hi)))).2
  · let ids:=P.toList++T.toList
    have nd : ids.Nodup := List.nodup_append.mpr ⟨P.nodup_toList,T.nodup_toList,by
      intro i hi j hj eq
      subst j
      exact disjoint_left.mp dis (mem_toList.mp hi) (mem_toList.mp hj)⟩
    have ordered : (inventory ms).Perm (ids.map (fun i=> canon (counts 3 (R i)))) := by
      rw [List.map_append]
      exact perm.trans (porder.append torder).symm
    change ToroidalLinkedPairs.joint R (P∪T)
    simpa [ids] using execute R ids nd ms ordered run
end ToroidalSide57Packing
end
section
namespace ToroidalTripleFiber
open Finset ToroidalThreeHorizontal
theorem coprime_three {p:ℕ} [Fact p.Prime] (hp:5 ≤ p) : Nat.Coprime 3 p :=
  ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (show ¬p∣3 from fun h=> by have:=Nat.le_of_dvd (by decide : 0<3) h; omega)).symm
theorem pull_pair_covers {p:ℕ} [NeZero p] (e:Id p ≃+ G p) (R:Id p→Finset (Id p)) (P:Finset (Id p))
    (C:Id p→Finset (G p)) (u:Id p→G p)
    (inside:∀i∈P,∀x∈R i,e x+u i∈C i)
    (pack:∃h:Id p→G p,∀i∈P,∀j∈P,i≠j→Disjoint (shift (C i) (h i)) (shift (C j) (h j))) :
    ToroidalLinkedPairs.joint R P := by
  obtain ⟨g,apart⟩:=pack
  let h (i:Id p):=e.symm (u i+g i)
  have send (i) (hi:i∈P) (z) (hz:z∈shift (R i) (h i)) : e z∈shift (C i) (g i) := by
    obtain ⟨x,hx,eq⟩:=mem_map.mp hz
    change x+h i=z at eq
    refine mem_map.mpr ⟨e x+u i,inside i hi x hx,?_⟩
    change e x+u i+g i=e z
    rw [←eq,map_add,show e (h i)=u i+g i from e.apply_symm_apply _,add_assoc]
  exact ⟨h,fun i hi j hj ij=> disjoint_left.mpr (fun _ hx hy=>
    disjoint_left.mp (apart i hi j hj ij) (send i hi _ hx) (send j hj _ hy))⟩
theorem nonzero_field_gap {p:ℕ} [NeZero p] (co:Nat.Coprime 3 p)
    (R:Id p→Finset (Id p)) (P:Finset (Id p)) (tag:Id p→L) (d:Id p→ZMod p) (u:Id p→G p)
    (inside:∀i∈P,∀x∈R i,coordinates p co x+u i∈({(0,0),(tag i,d i)}:Finset (G p)))
    (different:∃i∈P,∃x∈R i,∃y∈R i,x.val%p≠y.val%p) : ∃i∈P,d i≠0 := by
  obtain ⟨i,hi,x,hx,y,hy,diff⟩:=different
  refine ⟨i,hi,fun zero=>?_⟩
  have key (v) (hv:v∈R i) : (coordinates p co v).2+(u i).2=0 := by
    have mem:=inside i hi v hv
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with e|e
    · exact congrArg Prod.snd e
    · exact (congrArg Prod.snd e).trans zero
  have eq:=add_right_cancel ((key x hx).trans (key y hy).symm)
  apply diff
  rw [←coordinates_high p co x,←coordinates_high p co y,eq]
theorem pairs_necessary {p:ℕ} [Fact p.Prime] (hp:5 ≤ p) (R:Id p→Finset (Id p))
    (P:Finset (Id p)) (pairs:∀i∈P,(R i).card=2) (large:p < P.card)
    (works:ToroidalLinkedPairs.joint R P) :
    ∃i∈P,∃x∈R i,∃y∈R i,x.val%p≠y.val%p := by
  classical
  by_contra! flat
  obtain ⟨h,apart⟩:=works
  let co:=coprime_three hp
  let e:=coordinates p co
  obtain ⟨r,hr⟩ : ∃r:P→Id p,∀i:P,r i∈R i := by
    choose r hr using (fun i:P=> card_pos.mp (show 0<(R i).card by rw [pairs i i.property];decide))
    exact ⟨r,hr⟩
  let C (i:P):=(shift (R i) (h i)).map e.toEmbedding
  let target (i:P):=(e (r i)).2+(e (h i)).2
  have member (i:P) (z:G p) (hz:z∈C i) : z.2=target i := by
    obtain ⟨y,hy,eq⟩:=mem_map.mp hz
    obtain ⟨x,hx,ey⟩:=mem_map.mp hy
    change x+h i=y at ey
    change e y=z at eq
    rw [←eq,←ey,map_add]
    have vals : ((e x).2).val=((e (r i)).2).val := by
      rw [coordinates_high p co x,coordinates_high p co (r i)]
      exact flat i i.property x hx (r i) (hr i)
    have same := congrArg (fun k:ℕ=>(k:ZMod p)) vals
    simp only [ZMod.natCast_zmod_val] at same
    exact congrArg (·+(e (h i)).2) same
  have inj:Function.Injective target := by
    intro i j eq
    by_contra ne
    have nn : i.val≠j.val := fun h=> ne (Subtype.ext h)
    have dis : Disjoint (C i) (C j) := (disjoint_map _).mpr (apart i i.property j j.property nn)
    have fiber (z) (hz:z∈C i∪C j) : z.2=target i :=
      (mem_union.mp hz).elim (member i z) (fun h=>(member j z h).trans eq.symm)
    have mono : Set.InjOn Prod.fst (↑(C i∪C j):Set (G p)) :=
      fun x hx y hy same=> Prod.ext same ((fiber x hx).trans (fiber y hy).symm)
    have bound : (C i∪C j).card ≤ 3 := by
      simpa using card_le_card_of_injOn (s:=C i∪C j) (t:=(univ:Finset L)) Prod.fst
        (fun _ _=> mem_univ _) mono
    rw [card_union_of_disjoint dis] at bound
    simp only [C,shift,card_map,pairs i i.property,pairs j j.property] at bound
    omega
  have le : P.card ≤ p := by simpa only [Fintype.card_coe,ZMod.card] using Fintype.card_le_of_injective target inj
  omega
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem pair_parameters_internal {p : ℕ} (e : Id p ≃+ G p) (R : Id p→Finset (Id p))
    (P : Finset (Id p)) (pairs : ∀i∈P,(R i).card=2) :
    ∃M⊆P,∃d:Id p→ZMod p,∃u:Id p→G p,
      (∀i∈M,d i≠0) ∧ ∀i∈P,∀x∈R i,
        e x+u i∈({(0,0),((if i∈M then 0 else 1),d i)} : Finset (G p)) := by
  classical
  let M:=P.filter (fun i=>∃s∈R i,∃t∈R i,s≠t ∧ (e s).1=(e t).1)
  have make (i : Id p) : ∃d:ZMod p,∃u:G p,(i∈M→d≠0) ∧
      (i∈P→∀x∈R i,e x+u∈({(0,0),((if i∈M then 0 else 1),d)} : Finset (G p))) := by
    by_cases m : i∈M
    · obtain ⟨pi,s,hs,t,ht,ne,eq⟩:=mem_filter.mp m
      have shape : R i={s,t} := by
        symm
        apply eq_of_subset_of_card_le (insert_subset hs (singleton_subset_iff.mpr ht))
        simp [pairs i pi,card_pair ne]
      have diff : (e t).2-(e s).2≠0 := fun h=> ne (e.injective (Prod.ext eq (sub_eq_zero.mp h).symm))
      refine ⟨(e t).2-(e s).2,-e s,fun _=> diff,?_⟩
      intro _ x hx
      rw [shape] at hx
      rw [if_pos m]
      rcases mem_insert.mp hx with rfl|last
      · apply mem_insert.mpr
        left
        change e x + -(e x)=0
        exact add_neg_cancel _
      · have xt:=mem_singleton.mp last
        subst x
        apply mem_insert_of_mem
        apply mem_singleton.mpr
        apply Prod.ext
        · change (e t).1 + -(e s).1=0
          rw [eq,add_neg_cancel]
        · change (e t).2 + -(e s).2=(e t).2-(e s).2
          rw [sub_eq_add_neg]
    by_cases pi : i∈P
    · have inj : Set.InjOn (fun x=>(e x).1) (R i:Set (Id p)) := by
        intro x hx y hy eq
        by_contra ne
        exact m (mem_filter.mpr ⟨pi,x,hx,y,hy,ne,eq⟩)
      obtain ⟨u,d,member⟩:=two_points e (R i) (pairs i pi) inj
      exact ⟨d,u,fun impossible=>(m impossible).elim,fun _ x hx=> by simpa only [if_neg m] using member x hx⟩
    · exact ⟨0,0,fun h=>(m h).elim,fun h=>(pi h).elim⟩
  choose d u works using make
  exact ⟨M,filter_subset _ _,d,u,fun i hi=>(works i).1 hi,fun i=>(works i).2⟩
theorem pair_parameters {p : ℕ} (e : Id p ≃+ G p) (R : Id p→Finset (Id p))
    (P : Finset (Id p)) (pairs : ∀i∈P,(R i).card=2) :
    ∃M⊆P,∃d:Id p→ZMod p,∃u:Id p→G p,∀i∈P,∀x∈R i,
      e x+u i∈({(0,0),((if i∈M then 0 else 1),d i)} : Finset (G p)) := by
  obtain ⟨M,sub,d,u,_,membership⟩:=pair_parameters_internal e R P pairs
  exact ⟨M,sub,d,u,membership⟩
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem choose_pair {p:ℕ} [Fact p.Prime] (P:Finset (Id p)) (d:Id p→ZMod p)
    (hp:5 ≤ p) (size:P.card=p+1) (nonzero:∃i∈P,d i≠0) :
    ∃i∈P,∃j∈P,i≠j ∧ (∑k∈P,d k)≠2*(d i+d j) := by
  classical
  by_contra no
  have eq (i) (hi:i∈P) (j) (hj:j∈P) (ij:i≠j) : (∑k∈P,d k)=2*(d i+d j) :=
    Classical.byContradiction (fun diff=> no ⟨i,hi,j,hj,ij,diff⟩)
  have castNZ (k:ℕ) (lo:0 < k) (hi:k < p) : (k:ZMod p)≠0 := fun zero=>
    (Nat.not_le_of_lt hi) (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  have two : (2:ZMod p)≠0 := castNZ 2 (by decide) (by omega)
  have same (i) (hi:i∈P) (j) (hj:j∈P) : d i=d j := by
    by_cases ij:i=j
    · rw [ij]
    have hj' : j∈P.erase i := mem_erase.mpr ⟨Ne.symm ij,hj⟩
    have pos : 0<((P.erase i).erase j).card := by
      rw [card_erase_of_mem hj',card_erase_of_mem hi];omega
    obtain ⟨k,hk⟩:=card_pos.mp pos
    obtain ⟨kj,hk'⟩:=mem_erase.mp hk
    obtain ⟨ki,kp⟩:=mem_erase.mp hk'
    exact add_left_cancel (mul_left_cancel₀ two ((eq k kp i hi ki).symm.trans (eq k kp j hj kj)))
  obtain ⟨i,hi,di⟩:=nonzero
  obtain ⟨j,hj⟩:=card_pos.mp (show 0<(P.erase i).card by rw [card_erase_of_mem hi];omega)
  obtain ⟨ji,jp⟩:=mem_erase.mp hj
  have sum : (∑k∈P,d k)=d i := by
    calc
      _=∑_k∈P,d i := sum_congr rfl (fun k hk=> same k hk i hi)
      _=_ := by simp only [sum_const,nsmul_eq_mul,size,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,
                            zero_add,one_mul]
  have fail:=eq i hi j jp ji.symm
  rw [sum,same j jp i hi] at fail
  have zero : (3:ZMod p)*d i=0 := by linear_combination -fail
  exact (mul_ne_zero (castNZ 3 (by decide) (by omega)) di) zero
theorem pure_necessary {p:ℕ} [Fact p.Prime] (P:Finset (Id p)) (d:Id p→ZMod p)
    (a:Id p→L→ZMod p) (size:p < P.card) (works:normalized P ∅ d a) : ∃i∈P,d i≠0 := by
  classical
  by_contra! flat
  obtain ⟨h,apart⟩:=works
  let target (i:P) := (h i).2
  have put (i:P) (u:L) (hu:u=0 ∨ u=1) :
      (u+(h i).1,(h i).2)∈(shape P d a i).map (Equiv.addRight (h i)).toEmbedding := by
    refine mem_map.mpr ⟨(u,0),?_,?_⟩
    · rcases hu with rfl|rfl <;> simp [shape,i.property,flat i i.property]
    · change (u,0)+h i=(u+(h i).1,(h i).2)
      exact Prod.ext rfl (zero_add _)
  have intersect : ∀r s:L,∃u v:L,(u=0 ∨ u=1) ∧ (v=0 ∨ v=1) ∧ u+r=v+s := by decide
  have inj : Function.Injective target := by
    intro i j e
    apply Subtype.ext
    by_contra ne
    obtain ⟨u,v,uu,vv,same⟩:=intersect (h i).1 (h j).1
    have both : (u+(h i).1,(h i).2)=(v+(h j).1,(h j).2) := Prod.ext same e
    exact disjoint_left.mp (apart i (mem_union_left _ i.property) j (mem_union_left _ j.property) ne)
      (put i u uu) (both ▸ put j v vv)
  have le : P.card ≤ p := by simpa only [Fintype.card_coe,ZMod.card] using Fintype.card_le_of_injective target inj
  omega
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
private theorem separate_pairs {X:Type*} [DecidableEq X] {a b c d:X}
    (ac:a≠c) (ad:a≠d) (bc:b≠c) (bd:b≠d) : Disjoint ({a,b}:Finset X) {c,d} := by
  apply disjoint_left.mpr
  intro z zi zj
  simp only [mem_insert,mem_singleton] at zi zj
  rcases zi with rfl|rfl <;> rcases zj with e|e
  · exact ac e
  · exact ad e
  · exact bc e
  · exact bd e
theorem pure_two_holes {p:ℕ} (P:Finset (Id p)) (d:Id p→ZMod p) (a:Id p→L→ZMod p)
    (r s:Id p) (hr:r∈P) (hs:s∈P) (rs:r≠s) (x:Id p→ZMod p) (A B:ZMod p)
    (inj0:Set.InjOn x (((P.erase r).erase s):Set (Id p)))
    (inj1:Set.InjOn (fun i=> d i+x i) (((P.erase r).erase s):Set (Id p)))
    (freeA:∀i∈(P.erase r).erase s,x i≠A)
    (freeB:∀i∈(P.erase r).erase s,d i+x i≠B)
    (cross:d r+B≠A-d s) : normalized P ∅ d a := by
  classical
  let S:=(P.erase r).erase s
  let h (i:Id p) : G p:=if i=r then (1,B) else if i=s then (2,A-d s) else (0,x i)
  let Q (i:Id p):=(shape P d a i).map (Equiv.addRight (h i)).toEmbedding
  have points (i) (hi:i∈P) : Q i={h i,(1,d i)+h i} := by
    simp only [Q,shape,if_pos hi,map_insert,map_singleton,Equiv.coe_toEmbedding,Equiv.coe_addRight]
    rw [show ((0,0):G p)=0 from rfl,zero_add]
  have old (i) (hi:i∈S) : Q i={(0,x i),(1,d i+x i)} := by
    obtain ⟨is',hi'⟩:=mem_erase.mp hi
    obtain ⟨ir,ip⟩:=mem_erase.mp hi'
    rw [points i ip]
    simp [h,ir,is',Prod.mk_add_mk]
  have first : Q r={(1,B),(2,d r+B)} := by
    rw [points r hr]
    simp [h,Prod.mk_add_mk]
  have second : Q s={(2,A-d s),(0,A)} := by
    rw [points s hs]
    simp [h,rs.symm,Prod.mk_add_mk,show (1:L)+2=0 by decide,show d s+(A-d s)=A by abel]
  have z1 : (0:L)≠1 := by decide
  have z2 : (0:L)≠2 := by decide
  have o2 : (1:L)≠2 := by decide
  have oldOld (i) (hi:i∈S) (j) (hj:j∈S) (ij:i≠j) : Disjoint (Q i) (Q j) := by
    rw [old i hi,old j hj]
    apply separate_pairs
    · exact fun e=> ij (inj0 hi hj (congrArg Prod.snd e))
    · exact fun e=> z1 (congrArg Prod.fst e)
    · exact fun e=> z1.symm (congrArg Prod.fst e)
    · exact fun e=> ij (inj1 hi hj (congrArg Prod.snd e))
  have oldFirst (i) (hi:i∈S) : Disjoint (Q i) (Q r) := by
    rw [old i hi,first]
    apply separate_pairs
    · exact fun e=> z1 (congrArg Prod.fst e)
    · exact fun e=> z2 (congrArg Prod.fst e)
    · exact fun e=> freeB i hi (congrArg Prod.snd e)
    · exact fun e=> o2 (congrArg Prod.fst e)
  have oldSecond (i) (hi:i∈S) : Disjoint (Q i) (Q s) := by
    rw [old i hi,second]
    apply separate_pairs
    · exact fun e=> z2 (congrArg Prod.fst e)
    · exact fun e=> freeA i hi (congrArg Prod.snd e)
    · exact fun e=> o2 (congrArg Prod.fst e)
    · exact fun e=> z1.symm (congrArg Prod.fst e)
  have two : Disjoint (Q r) (Q s) := by
    rw [first,second]
    apply separate_pairs
    · exact fun e=> o2 (congrArg Prod.fst e)
    · exact fun e=> z1.symm (congrArg Prod.fst e)
    · exact fun e=> cross (congrArg Prod.snd e)
    · exact fun e=> z2.symm (congrArg Prod.fst e)
  have cases' (i) (hi:i∈P∪∅) : i=r ∨ i=s ∨ i∈S := by
    by_cases ir:i=r
    · exact Or.inl ir
    by_cases is':i=s
    · exact Or.inr (Or.inl is')
    exact Or.inr (Or.inr (mem_erase.mpr ⟨is',mem_erase.mpr ⟨ir,by simpa using hi⟩⟩))
  refine ⟨h,fun i hi j hj ij=>?_⟩
  rcases cases' i hi with rfl|rfl|ip <;> rcases cases' j hj with rfl|rfl|jp
  · exact (ij rfl).elim
  · exact two
  · exact (oldFirst _ jp).symm
  · exact two.symm
  · exact (ij rfl).elim
  · exact (oldSecond _ jp).symm
  · exact oldFirst _ ip
  · exact oldSecond _ ip
  · exact oldOld _ ip _ jp ij
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem pure_pack {p:ℕ} [Fact p.Prime] (P:Finset (Id p)) (d:Id p→ZMod p)
    (a:Id p→L→ZMod p) (hp:5 ≤ p) (size:P.card=p+1) (nonzero:∃i∈P,d i≠0) :
    normalized P ∅ d a := by
  classical
  obtain ⟨r,hr,s,hs,rs,chosen⟩:=choose_pair P d hp size nonzero
  let S:=(P.erase r).erase s
  have hs' : s∈P.erase r := mem_erase.mpr ⟨rs.symm,hs⟩
  have count : S.card=p-1 := by
    dsimp only [S]
    rw [card_erase_of_mem hs',card_erase_of_mem hr,size]
    omega
  let f (i:Id p) (k:Fin 2) : ZMod p := if k=0 then 0 else d i
  obtain ⟨x,_,hx⟩:=graph_batch p 2 S f (fun _=>∅) 1 (by decide)
    (by rw [count];omega) (by simp [count];omega)
  have ix : Set.InjOn x (S:Set (Id p)) := by simpa [f] using hx 0
  have iy : Set.InjOn (fun i=> d i+x i) (S:Set (Id p)) := by simpa [f] using hx 1
  have hole (g:Id p→ZMod p) (inj:Set.InjOn g (S:Set (Id p))) :
      ∃z:ZMod p,(∀i∈S,g i≠z) ∧ z+(∑i∈S,g i)=∑k:ZMod p,k := by
    let U:=S.image g
    have uc : U.card=p-1 := (card_image_of_injOn inj).trans count
    have one : Uᶜ.card=1 := by rw [card_compl,ZMod.card,uc];omega
    obtain ⟨z,eq⟩:=card_eq_one.mp one
    have hz : z∉U := mem_compl.mp (show z∈Uᶜ by rw [eq];exact mem_singleton_self z)
    refine ⟨z,fun i hi h=> hz (mem_image.mpr ⟨i,hi,h⟩),?_⟩
    have total:=sum_compl_add_sum U (fun k=> k)
    rw [eq,sum_singleton] at total
    dsimp only [U] at total
    rw [sum_image (fun i hi j hj e=> inj hi hj e)] at total
    exact total
  obtain ⟨A,fa,sa⟩:=hole x ix
  obtain ⟨B,fb,sb⟩:=hole (fun i=> d i+x i) iy
  rw [sum_add_distrib] at sb
  have holes : A-B=∑i∈S,d i := by linear_combination sa-sb
  apply pure_two_holes P d a r s hr hs rs x A B ix iy fa fb
  intro eq
  apply chosen
  have rr:=P.sum_erase_add d hr
  have ss: (∑i∈S,d i)+d s=∑i∈P.erase r,d i := (P.erase r).sum_erase_add d hs'
  rw [←rr,←ss]
  linear_combination -holes-eq
theorem pure_iff {p:ℕ} [Fact p.Prime] (P:Finset (Id p)) (d:Id p→ZMod p)
    (a:Id p→L→ZMod p) (hp:5 ≤ p) (size:P.card=p+1) :
    normalized P ∅ d a ↔ ∃i∈P,d i≠0 :=
  ⟨pure_necessary P d a (by omega),pure_pack P d a hp size⟩
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem pair_lanes (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (P X : Finset (Id p)) (_pure : P.Nonempty)
    (count : P.card+X.card=p+1) :
    ∃t:Id p→L,∀k:L, let M:=P.filter (fun i=> t i=k)
                     let e:=if k=0 then X.card-1 else if k=1 then X.card else min X.card 1
                     2*M.card < p ∧ (M.Nonempty → 2*e+(2*M.card-2) < p) := by
  classical
  obtain ⟨h,prime⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  let m₂:=min P.card h
  obtain ⟨H,hs,hc⟩:=exists_subset_card_eq (show m₂ ≤ P.card from Nat.min_le_left _ _)
  let A:=P\H
  have ac : A.card=P.card-m₂ := by simpa only [A,card_sdiff_of_subset hs,hc]
  let m₀:=min A.card h
  obtain ⟨Z,zs,zc⟩:=exists_subset_card_eq (show m₀ ≤ A.card from Nat.min_le_left _ _)
  let t (i : Id p) : L := if i∈H then 2 else if i∈Z then 0 else 1
  have dis (i : Id p) (hi : i∈Z) : i∉H := (mem_sdiff.mp (zs hi)).2
  have zsub : Z⊆P := fun i hi=>(mem_sdiff.mp (zs hi)).1
  have c2 : (P.filter (fun i=> t i=2)).card=m₂ := by
    have eq : P.filter (fun i=> t i=2)=H := by
      ext i
      by_cases hH : i∈H
      · simp [t,hH,hs hH]
      · by_cases hZ : i∈Z <;> simp [t,hH,hZ]
    rw [eq,hc]
  have c0 : (P.filter (fun i=> t i=0)).card=m₀ := by
    have eq : P.filter (fun i=> t i=0)=Z := by
      ext i
      by_cases hZ : i∈Z
      · simp [t,hZ,dis i hZ,zsub hZ]
      · by_cases hH : i∈H <;> simp [t,hH,hZ]
    rw [eq,zc]
  have c1 : (P.filter (fun i=> t i=1)).card=A.card-m₀ := by
    have eq : P.filter (fun i=> t i=1)=A\Z := by
      ext i
      by_cases hH : i∈H <;> by_cases hZ : i∈Z <;> simp [t,A,hH,hZ]
    rw [eq,card_sdiff_of_subset zs,zc]
  have pos (s : Finset (Id p)) : s.Nonempty ↔ 0 < s.card := card_pos.symm
  refine ⟨t,?_⟩
  intro k
  have cases3 : ∀k:L,k=0 ∨ k=1 ∨ k=2 := by decide
  rcases cases3 k with rfl|rfl|rfl
  · simp only [if_true,pos,c0]
    dsimp [m₀,m₂] at *;omega
  · simp only [show ¬(1:L)=0 by decide,if_false,if_true,pos,c1]
    dsimp [m₀,m₂] at *;omega
  · simp only [show ¬(2:L)=0 by decide,show ¬(2:L)=1 by decide,if_false,pos,c2]
    dsimp [m₀,m₂] at *;omega
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
def pairShape {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (i : Id p) : Finset (G p) :=
  {(0,0),((if i∈P then 0 else 1),d i)}
def pairMove {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (i : Id p) (h : G p) :=
  (pairShape P d i).map (Equiv.addRight h).toEmbedding
theorem pure_move {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (i : Id p)
    (hi:i∈P) (h : G p) (z : G p) :
    z∈pairMove P d i h ↔ z.1=h.1 ∧ ∃a∈({0,d i}:Finset (ZMod p)),z.2=a+h.2 := by
  classical
  simp only [pairMove, pairShape, if_pos hi, mem_map, mem_insert, mem_singleton,
    Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · rintro ⟨w,h0|h1,hit⟩
    · subst w; subst z; exact ⟨zero_add _,0,Or.inl rfl,rfl⟩
    · subst w; subst z; exact ⟨zero_add _,d i,Or.inr rfl,rfl⟩
  · rintro ⟨hfst,a,ha|ha,hsnd⟩
    · subst a; exact ⟨(0,0),Or.inl rfl,Prod.ext (by simpa using hfst.symm) hsnd.symm⟩
    · subst a; exact ⟨(0,d i),Or.inr rfl,Prod.ext (by simpa using hfst.symm) hsnd.symm⟩
theorem cross_move {p : ℕ} (P : Finset (Id p)) (d : Id p→ZMod p) (i : Id p)
    (hi:i∉P) (h : G p) (z : G p) :
    z∈pairMove P d i h ↔ z=(h.1,h.2) ∨ z=(1+h.1,d i+h.2) := by
  classical
  simp only [pairMove, pairShape, if_neg hi, mem_map, mem_insert, mem_singleton,
    Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · rintro ⟨w,rfl|rfl,rfl⟩
    · left; exact Prod.ext (zero_add _) (zero_add _)
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨(0,0),Or.inl rfl,Prod.ext (zero_add _) (zero_add _)⟩
    · exact ⟨(1,d i),Or.inr rfl,rfl⟩
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem mixed_cross (p : ℕ) [Fact p.Prime] (P X : Finset (Id p)) (dis : Disjoint P X)
    (d : Id p→ZMod p) (cap : X.card ≤ p) :
    ∃ h:Id p→G p,∃ U:L→Finset (ZMod p),
      (∀i∈X,∀z∈pairMove P d i (h i),z.2∈U z.1) ∧
      (∀i∈X,∀j∈X,i≠j→Disjoint (pairMove P d i (h i)) (pairMove P d j (h j))) ∧
      ∀k:L,(U k).card ≤ if k=0 then X.card-1 else if k=1 then X.card else min X.card 1 := by
  classical
  rcases X.eq_empty_or_nonempty with empty|⟨l,hl⟩
  · subst X
    exact ⟨fun _=>0,fun _=>∅,by simp,by simp,by simp⟩
  let S := X.erase l
  have cs : S.card=X.card-1 := card_erase_of_mem hl
  have xpos : 0 < X.card := card_pos.mpr ⟨l,hl⟩
  let f (i : Id p) (k : Fin 2) : ZMod p := if k=0 then 0 else d i
  obtain ⟨y,_,inj⟩ := graph_batch p 2 S f (fun _=>∅) 1 (by decide)
    (by rw [Nat.mul_one,cs]; omega) (by simp [cs]; omega)
  let B0 := S.image y
  let B1 := S.image (fun i=> d i+y i)
  have inj0 : Set.InjOn y (S:Set (Id p)) := by simpa [f] using inj 0
  have inj1 : Set.InjOn (fun i=> d i+y i) (S:Set (Id p)) := by simpa [f] using inj 1
  have b0 : B0.card=S.card := card_image_of_injOn inj0
  have b1 : B1.card=S.card := card_image_of_injOn inj1
  obtain ⟨z,hz⟩ : ∃z:ZMod p,z∉B1 := by
    by_contra! all
    have full : B1=univ := eq_univ_of_forall all
    rw [full,card_univ,ZMod.card] at b1
    omega
  let h (i : Id p) : G p := if i=l then (1,z) else (0,y i)
  let U (k : L) : Finset (ZMod p) := if k=0 then B0 else if k=1 then insert z B1 else {d l+z}
  have regular (i:Id p) (hi:i∈S) (v:G p) :
      v∈pairMove P d i (h i) ↔ v=(0,y i) ∨ v=(1,d i+y i) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have notP := fun hP=> disjoint_left.mp dis hP mem
    simpa [h,ne] using cross_move P d i notP (h i) v
  have last (v:G p) : v∈pairMove P d l (h l) ↔ v=(1,z) ∨ v=(2,d l+z) := by
    have notP := fun hP=> disjoint_left.mp dis hP hl
    simpa [h,show (1+1:L)=2 from rfl] using cross_move P d l notP (h l) v
  have sep (i:Id p) (hi:i∈S) : Disjoint (pairMove P d i (h i)) (pairMove P d l (h l)) := by
    rw [disjoint_left]
    intro v hv hv'
    rcases (regular i hi v).mp hv with rfl|rfl
    · simpa using (last _).mp hv'
    · rcases (last _).mp hv' with hit|hit
      · have same : d i+y i=z := congrArg Prod.snd hit
        apply hz
        rw [←same]
        exact mem_image_of_mem (fun i=> d i+y i) hi
      · simpa using congrArg Prod.fst hit
  refine ⟨h,U,?_,?_,?_⟩
  · intro i hi v hv
    by_cases eq:i=l
    · subst i
      rcases (last _).mp hv with rfl|rfl <;> simp [U]
    · have mem : i∈S := mem_erase.mpr ⟨eq,hi⟩
      rcases (regular i mem _).mp hv with rfl|rfl
      · simpa [U,B0] using mem_image_of_mem y mem
      · exact (show d i+y i∈insert z B1 from mem_insert_of_mem (mem_image_of_mem _ mem))
  · intro i hi j hj ne
    by_cases il:i=l
    · subst i
      exact (sep j (mem_erase.mpr ⟨Ne.symm ne,hj⟩)).symm
    by_cases jl:j=l
    · subst j
      exact sep i (mem_erase.mpr ⟨il,hi⟩)
    have si : i∈S := mem_erase.mpr ⟨il,hi⟩
    have sj : j∈S := mem_erase.mpr ⟨jl,hj⟩
    rw [disjoint_left]
    intro v hv hv'
    rcases (regular i si _).mp hv with rfl|rfl <;>
      rcases (regular j sj _).mp hv' with hit|hit
    · exact ne (inj0 si sj (congrArg Prod.snd hit))
    · simpa using congrArg Prod.fst hit
    · simpa using congrArg Prod.fst hit
    · exact ne (inj1 si sj (congrArg Prod.snd hit))
  · intro k
    fin_cases k
    · simpa [U] using b0.le.trans cs.le
    · change (insert z B1).card ≤ X.card
      rw [card_insert_of_notMem hz,b1,cs]; omega
    · change ({d l+z}:Finset (ZMod p)).card ≤ min X.card 1
      rw [card_singleton]; omega
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
private theorem pair_card {F : Type*} [DecidableEq F] [Zero F] (z : F) :
    ({0,z}:Finset F).card ≤ 2 := by
  exact (card_insert_le ..).trans (by simp)
private theorem diff_card {p : ℕ} (A B : Finset (ZMod p)) :
    ((A ×ˢ B).image (fun q=> q.1-q.2)).card ≤ A.card*B.card :=
  card_image_le.trans (card_product A B).le
theorem pure_lane (p : ℕ) [Fact p.Prime] (S : Finset (Id p)) (d : Id p→ZMod p)
    (U : Finset (ZMod p)) (room : 2*S.card < p)
    (space : S.Nonempty → 2*U.card+(2*S.card-2) < p) :
    ∃h:Id p→ZMod p,
      (∀i∈S,∀a∈({0,d i}:Finset (ZMod p)), a+h i∉U) ∧
      ∀i∈S,∀j∈S,i≠j→∀a∈({0,d i}:Finset (ZMod p)),
        ∀b∈({0,d j}:Finset (ZMod p)),a+h i≠b+h j := by
  classical
  let B (i : S) : Finset (ZMod p) := {0,d i}
  let banned (i : S) := (U ×ˢ B i).image (fun q=> q.1-q.2)
  let diffs (i j : S) := (B i ×ˢ B j).image (fun q=> q.1-q.2)
  have total : (∑_i:S,(2:ℕ))=2*S.card := by simp [Nat.mul_comm]
  obtain ⟨v,free,avoid⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun _ : S=>2)
    (fun i=>(banned i)ᶜ) diffs (by rwa [total]) (fun i=> by
      have bound := (diff_card U (B i)).trans
        (Nat.mul_le_mul_left U.card (pair_card (d i)))
      have limit := space ⟨i,i.property⟩
      rw [total,card_compl,ZMod.card]
      change (2*S.card-2) < p-(banned i).card
      change (banned i).card ≤ U.card*2 at bound
      omega) (fun i j _=> (diff_card (B i) (B j)).trans
        (Nat.mul_le_mul (pair_card (d i)) (pair_card (d j))))
  let h (i : Id p) := if hi:i∈S then v ⟨i,hi⟩ else 0
  have eq (i:Id p) (hi:i∈S) : h i=v ⟨i,hi⟩ := dif_pos hi
  refine ⟨h,?_,?_⟩
  · intro i hi a ha hu
    apply mem_compl.mp (free ⟨i,hi⟩)
    apply mem_image.mpr
    refine ⟨(a+h i,a),mem_product.mpr ⟨hu,ha⟩,?_⟩
    change a+h i-a=v ⟨i,hi⟩
    rw [←eq i hi]; abel
  · intro i hi j hj ne a ha b hb hit
    let u:S:=⟨i,hi⟩
    let z:S:=⟨j,hj⟩
    have same : a+v u=b+v z := by simpa only [u,z,←eq i hi,←eq j hj] using hit
    have impossible (u z:S) (lt:u < z) (a b:ZMod p) (ha:a∈B u) (hb:b∈B z)
        (same:a+v u=b+v z) : False := by
      apply avoid u z lt
      apply mem_image.mpr
      refine ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
      change a-b=v z-v u
      linear_combination same
    rcases lt_or_gt_of_ne (show u≠z from fun h=> ne (congrArg Subtype.val h)) with lt|lt
    · exact impossible u z lt a b ha hb same
    · exact impossible z u lt b a hb ha same.symm
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset
theorem mixed_pair_pack (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (P X : Finset (Id p))
    (dis : Disjoint P X) (pure : P.Nonempty) (count : P.card+X.card=p+1)
    (d : Id p→ZMod p) :
    ∃h:Id p→G p,∀i∈P∪X,∀j∈P∪X,i≠j→
      Disjoint ((pairShape P d i).map (Equiv.addRight (h i)).toEmbedding)
        ((pairShape P d j).map (Equiv.addRight (h j)).toEmbedding) := by
  classical
  have pp := card_pos.mpr pure
  obtain ⟨g,U,cover,cross,uc⟩ := mixed_cross p P X dis d (by omega)
  obtain ⟨t,allocated⟩ := pair_lanes p hp P X pure count
  let S (k : L) := P.filter (fun i=> t i=k)
  have place (k : L) := pure_lane p (S k) d (U k) (allocated k).1 (fun ne=> by
    have space := (allocated k).2 ne
    have size := uc k
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) _) space)
  choose y free within using place
  let h (i : Id p) : G p := if i∈P then (t i,y (t i) i) else g i
  have pin (i : Id p) (pi : i∈P) : i∈S (t i) := mem_filter.mpr ⟨pi,rfl⟩
  have pureAt (i:Id p) (pi:i∈P) (z:G p) (mem:z∈pairMove P d i (h i)) :
      z.1=t i ∧ ∃a∈({0,d i}:Finset (ZMod p)),z.2=a+y (t i) i := by
    simpa only [h,if_pos pi] using (pure_move P d i pi (h i) z).mp mem
  have freeAt (i:Id p) (pi:i∈P) (z:G p) (mem:z∈pairMove P d i (h i)) : z.2∉U z.1 := by
    obtain ⟨k,a,ha,eq⟩ := pureAt i pi z mem
    rw [k,eq]
    exact free (t i) i (pin i pi) a ha
  have crossAt (i:Id p) (xi:i∈X) : h i=g i :=
    if_neg (fun pi=> disjoint_left.mp dis pi xi)
  refine ⟨h,?_⟩
  intro i hi j hj ne
  change Disjoint (pairMove P d i (h i)) (pairMove P d j (h j))
  rcases mem_union.mp hi with pi|xi <;> rcases mem_union.mp hj with pj|xj
  · rw [disjoint_left]
    intro z iz jz
    obtain ⟨ki,a,ha,ea⟩ := pureAt i pi z iz
    obtain ⟨kj,b,hb,eb⟩ := pureAt j pj z jz
    have same : t j=t i := kj.symm.trans ki
    have jm : j∈S (t i) := mem_filter.mpr ⟨pj,same⟩
    rw [same] at eb
    exact within (t i) i (pin i pi) j jm ne a ha b hb (ea.symm.trans eb)
  · rw [disjoint_left,crossAt j xj]
    exact fun z zi zj=> freeAt i pi z zi (cover j xj z zj)
  · rw [disjoint_left,crossAt i xi]
    exact fun z zi zj=> freeAt j pj z zj (cover i xi z zi)
  · rw [crossAt i xi,crossAt j xj]
    exact cross i xi j xj ne
end ToroidalTripleFiber
end
section
namespace ToroidalTripleFiber
open Finset ToroidalThreeHorizontal
theorem pairs_physical_iff {p:ℕ} [Fact p.Prime] (hp:5 ≤ p) (R:Id p→Finset (Id p))
    (P:Finset (Id p)) (size:P.card=p+1) (pairs:∀i∈P,(R i).card=2) :
    ToroidalLinkedPairs.joint R P ↔ ∃i∈P,∃x∈R i,∃y∈R i,x.val%p≠y.val%p := by
  classical
  refine ⟨pairs_necessary hp R P pairs (by omega),?_⟩
  intro different
  let co:=coprime_three hp
  let e:=coordinates p co
  obtain ⟨M,sub,d,u,inside⟩:=pair_parameters e R P pairs
  change ∀i∈P,∀x∈R i,e x+u i∈pairShape M d i at inside
  apply pull_pair_covers e R P (pairShape M d) u inside
  by_cases pure:M.Nonempty
  · let X:=P\M
    have split : M∪X=P := by
      ext i
      constructor
      · intro hi
        exact (mem_union.mp hi).elim (fun im=> sub im) (fun h=>(mem_sdiff.mp h).1)
      · intro hi
        by_cases hm:i∈M
        · exact mem_union_left _ hm
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hm⟩)
    have sep : Disjoint M X := disjoint_left.mpr (fun _ hi hx=>(mem_sdiff.mp hx).2 hi)
    have pop : M.card+X.card=p+1 := by rw [←card_union_of_disjoint sep,split,size]
    obtain ⟨h,apart⟩:=mixed_pair_pack p hp M X sep pure pop d
    rw [split] at apart
    exact ⟨h,apart⟩
  · have empty:M=∅ := not_nonempty_iff_eq_empty.mp pure
    subst M
    have nz:=nonzero_field_gap co R P (fun i=> if i∈(∅:Finset (Id p)) then 0 else 1)
      d u inside different
    let a (_:Id p) (_:L) : ZMod p:=0
    obtain ⟨h,apart⟩:=pure_pack P d a hp size nz
    refine ⟨h,fun i hi j hj ij=>?_⟩
    simpa [pairShape,shape,hi,hj,shift] using apart i (mem_union_left _ hi) j (mem_union_left _ hj) ij
end ToroidalTripleFiber
end
section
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
end
section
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
end
section
namespace ToroidalFourPrime
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal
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
end
section
namespace ToroidalFourPrime
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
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
end
section
namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m : ℕ) := Fin (m*3)
def repr (x : Fin m) : K m := ⟨x.val,by have := x.isLt;omega⟩
theorem res_repr (x : Fin m) : residue m 3 (repr x)=x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt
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
end
section
namespace ToroidalCrossLayer
open Finset
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]
omit [DecidableEq I] [AddCommGroup G] in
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
theorem prescribed [Fintype G] [DecidableEq G] (s : Finset I) (d : I→G)
    (room : s.card < Fintype.card G) :
    ∃x : I→G, Set.InjOn x (s : Set I) ∧ Set.InjOn (fun i=> x i+d i) (s : Set I) := by
  obtain ⟨x,l,r,_⟩ := prescribed_in s d univ (by simpa using room)
  exact ⟨x,l,r⟩
end ToroidalCrossLayer
end
section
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
end
section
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
end
section
namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]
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
end
section
namespace ToroidalSide57Packing.P18T1
private def words0 : List ℕ := [0,0xc01622,0x901622,0x601622]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 18 (parts 4 1) words0=true := by decide +kernel
private def words1 : List ℕ := [0x1010ef00d04,0xc01603,0x901603,0x601603]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 17 (parts 4 1) words1=true := by decide +kernel
private def words2 : List ℕ := [0x1090cf00d04,0x2c015e3,0x29015e3,0x1800095e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 16 (parts 4 1) words2=true := by decide +kernel
private def words3 : List ℕ := [0x10caf01504,0x44d00dc3,0x44a00dc3,0x1c0110dc3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 15 (parts 4 1) words3=true := by decide +kernel
private def words4 : List ℕ := [0x18c8f01504,0x86e011a3,0x86b011a3,0x202002111a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 14 (parts 4 1) words4=true := by decide +kernel
private def words5 : List ℕ := [0x20c6f01504,0x8c01583,0x8901583,0x1180009584]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 13 (parts 4 1) words5=true := by decide +kernel
private def words6 : List ℕ := [0x28c4f01504,0x4ad00d63,0x4aa00d63,0x4a700d63]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 12 (parts 4 1) words6=true := by decide +kernel
private def words7 : List ℕ := [0x230c2f01104,0x8ce01143,0x8cb01143,0x8c801143]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 11 (parts 4 1) words7=true := by decide +kernel
private def words8 : List ℕ := [0x38c0f01504,0x4ed00d23,0x4ea00d23,0x28c020040601506]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 10 (parts 4 1) words8=true := by decide +kernel
private def words9 : List ℕ := [0xd0f00503,0x31380328504,0x31240328504,0x31180328504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 9 (parts 4 1) words9=true := by decide +kernel
private def words10 : List ℕ := [0xcef00504,0x30b80328505,0x8030a40328505,0x8030980328505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 8 (parts 4 1) words10=true := by decide +kernel
private def words11 : List ℕ := [0x90cf00904,0x10010300428906,0x1010000280428906,0x1010010180428906]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 7 (parts 4 1) words11=true := by decide +kernel
private def words12 : List ℕ := [0x1114af00104,0x21340528104,0x112c0528104,0x80044528104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 6 (parts 4 1) words12=true := by decide +kernel
private def words13 : List ℕ := [0x11948f00104,0x21b40520104,0x11ac0520104,0x80046520104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 5 (parts 4 1) words13=true := by decide +kernel
private def words14 : List ℕ := [0x31808f00504,0xc2e00c2020505,0x31ac0020504,0x800c6020504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 4 (parts 4 1) words14=true := by decide +kernel
private def words15 : List ℕ := [0x3100af00504,0x31380028504,0x312c0028504,0x800c4028504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 3 (parts 4 1) words15=true := by decide +kernel
private def words16 : List ℕ := [0x5084cf00104,0x50b80130104,0x50ac0130104,0x80142130104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 2 (parts 4 1) words16=true := by decide +kernel
private def words17 : List ℕ := [0x3000ef00504,0xe0140038504,0x302c0038504,0x800c0038504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked17 : readBlock 17 1 (parts 4 1) words17=true := by decide +kernel
private def words18 : List ℕ := [0x10f00903,0x340040903,0x280040903,0x1c0040903]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked18 : readBlock 18 0 (parts 4 1) words18=true := by decide +kernel
theorem coverage : Coverage 18 1 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 18 (parts 4 1) words0 checked0
  · exact block_sound 1 17 (parts 4 1) words1 checked1
  · exact block_sound 2 16 (parts 4 1) words2 checked2
  · exact block_sound 3 15 (parts 4 1) words3 checked3
  · exact block_sound 4 14 (parts 4 1) words4 checked4
  · exact block_sound 5 13 (parts 4 1) words5 checked5
  · exact block_sound 6 12 (parts 4 1) words6 checked6
  · exact block_sound 7 11 (parts 4 1) words7 checked7
  · exact block_sound 8 10 (parts 4 1) words8 checked8
  · exact block_sound 9 9 (parts 4 1) words9 checked9
  · exact block_sound 10 8 (parts 4 1) words10 checked10
  · exact block_sound 11 7 (parts 4 1) words11 checked11
  · exact block_sound 12 6 (parts 4 1) words12 checked12
  · exact block_sound 13 5 (parts 4 1) words13 checked13
  · exact block_sound 14 4 (parts 4 1) words14 checked14
  · exact block_sound 15 3 (parts 4 1) words15 checked15
  · exact block_sound 16 2 (parts 4 1) words16 checked16
  · exact block_sound 17 1 (parts 4 1) words17 checked17
  · exact block_sound 18 0 (parts 4 1) words18 checked18
end ToroidalSide57Packing.P18T1
end
section
namespace ToroidalSide57Packing.P16T2
private def words0 : List ℕ := [0,0x443c0e014c4,0x110e094c3,0x343c0a014c4,0x43340b00d04,0xd0a094c3,0x54c406010a4,0x180c015e3,0x1809015e3,0x6095e2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 16 (parts 4 2) words0=true := by decide +kernel
private def words1 : List ℕ := [0xcd1094e4,0xc6c0102f01506,0x40d08dc3,0x106900c2f01506,0x4042b40b00d05,0x40a08dc3,0x18032144f014c6,0x101c0d00dc4,0x101c0a00dc4,0x40708dc3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 15 (parts 4 2) words1=true := by decide +kernel
private def words2 : List ℕ := [0x1090b108ce4,0x10942d0104f00d06,0x2c095a3,0x10902a0144f00d06,0x10b40a00da4,0x29095a3,0x40980323c02094c6,0x70042d00da4,0x70042a00da4,0x26095a3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 14 (parts 4 2) words2=true := by decide +kernel
private def words3 : List ℕ := [0x210c91090e4,0x210c0e0144f01106,0x84e09183,0x21140b00c4f01106,0x21380b01184,0x84b09183,0x801020032000f010e7,0x8080082e01185,0x8080082b01185,0x84809183]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 13 (parts 4 2) words3=true := by decide +kernel
private def words4 : List ℕ := [0x18c6f094e4,0x6c00c4f01505,0x86e09163,0x690104f01505,0x21b80b01164,0x86b09163,0x800090610180f014e7,0x21b80801164,0x21ac0801164,0x86809163]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 12 (parts 4 2) words4=true := by decide +kernel
private def words5 : List ℕ := [0x12105108ce4,0x8c00c2f01505,0x8c09543,0x8900c2f01505,0x2300901544,0x8909543,0x8011104001c0f00ce7,0x2300601544,0x2240601544,0x1008270904008ce6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 11 (parts 4 2) words5=true := by decide +kernel
private def words6 : List ℕ := [0x228c2f090e4,0x8a50380f01105,0x8ae09123,0x8a302c0f01105,0x12b40a00d24,0x8ab09123,0x40218c200200f010e7,0x8650040e0000801107,0x86302c010000801107,0x20a02308420090e6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 10 (parts 4 2) words6=true := by decide +kernel
private def words7 : List ℕ := [0x230c0f090e4,0x23380f01104,0x1008ae09104,0x232c0f01104,0x8ae0000b01105,0x8ab09104,0x883004000200f010e7,0x10088e0000801106,0x222c010000801106,0x210c0108028090e6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 9 (parts 4 2) words7=true := by decide +kernel
private def words8 : List ℕ := [0xcef084e3,0xc4e00c8f004e5,0x313823204e4,0xc4900c8f004e5,0xc6e02403184e5,0x312423204e4,0xc4600c8f004e5,0xc4e01803204e5,0xc4902003204e5,0xc4801803204e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 8 (parts 4 2) words8=true := by decide +kernel
private def words9 : List ℕ := [0x1014cf080e4,0xc2e00c8f00505,0x30b82320504,0xc2900c8f00505,0xc4e0240318505,0x30a42320504,0xc2600c8f00505,0xc2e0180320505,0xc290200320505,0xc080180328505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 7 (parts 4 2) words9=true := by decide +kernel
private def words10 : List ℕ := [0x1094af080e4,0x40040c0108f00906,0xc000382320505,0x40000a0108f00906,0x102c0280418906,0xc020242320505,0x4004060108f00906,0x40000c01c0420906,0x40040a0180420906,0x80180328505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 6 (parts 4 2) words10=true := by decide +kernel
private def words11 : List ℕ := [0x11148f080e4,0x2e00c8f00505,0xb82320504,0x82900c8f00505,0x30002e0240318506,0x20a42320504,0x200008c8f00505,0x82e0180320505,0x290200320505,0x20000980320505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 5 (parts 4 2) words11=true := by decide +kernel
private def words12 : List ℕ := [0x518471080e4,0x84d0146f00105,0x21342518104,0x44b0146f00105,0x44d02c0518105,0x112c2518104,0x20011146f00105,0x1c0d0084518105,0x200b0044518105,0x80844518104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 4 (parts 4 2) words12=true := by decide +kernel
private def words13 : List ℕ := [0x51048f080e4,0x3038030806f00506,0x31382018504,0x3024030886f00506,0x3038030a40018506,0xc4902c0018505,0x20031006f00505,0x200e00c4018505,0x20031240018505,0x808c4018504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 3 (parts 4 2) words13=true := by decide +kernel
private def words14 : List ℕ := [0x4080b1088e4,0xc2e0008f00505,0x30b82020504,0xc290088f00505,0xc2e02c0020505,0x30a42220504,0x20030808f00505,0x200e00c2020505,0x20030ac0020505,0x30a02020504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 2 (parts 4 2) words14=true := by decide +kernel
private def words15 : List ℕ := [0x5004cf080e4,0x140d008af00105,0x50342228104,0x140b004af00105,0x140b0380128105,0x502c2128104,0x1408004af00105,0x14080380128105,0x140b0200128105,0x50202128104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked15 : readBlock 15 1 (parts 4 2) words15=true := by decide +kernel
private def words16 : List ℕ := [0x4ef080e3,0xe000cf00504,0x342230103,0x9008cf00504,0xe02c0030504,0x2c2130103,0x8000cf00504,0x80380030504,0x802c0030504,0x202130103]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked16 : readBlock 16 0 (parts 4 2) words16=true := by decide +kernel
theorem coverage : Coverage 16 2 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 16 (parts 4 2) words0 checked0
  · exact block_sound 1 15 (parts 4 2) words1 checked1
  · exact block_sound 2 14 (parts 4 2) words2 checked2
  · exact block_sound 3 13 (parts 4 2) words3 checked3
  · exact block_sound 4 12 (parts 4 2) words4 checked4
  · exact block_sound 5 11 (parts 4 2) words5 checked5
  · exact block_sound 6 10 (parts 4 2) words6 checked6
  · exact block_sound 7 9 (parts 4 2) words7 checked7
  · exact block_sound 8 8 (parts 4 2) words8 checked8
  · exact block_sound 9 7 (parts 4 2) words9 checked9
  · exact block_sound 10 6 (parts 4 2) words10 checked10
  · exact block_sound 11 5 (parts 4 2) words11 checked11
  · exact block_sound 12 4 (parts 4 2) words12 checked12
  · exact block_sound 13 3 (parts 4 2) words13 checked13
  · exact block_sound 14 2 (parts 4 2) words14 checked14
  · exact block_sound 15 1 (parts 4 2) words15 checked15
  · exact block_sound 16 0 (parts 4 2) words16 checked16
end ToroidalSide57Packing.P16T2
end
section
namespace ToroidalSide57Packing.P14T3
private def words0 : List ℕ := [0,0x43b80f094a4,0x43bc0e094a4,0x106c00c4e094c5,0x33a80f094a4,0x14ce03c09010c5,0x52382901104,0x33bc0a094a4,0x322c2d01104,0xc690104a094c5,0x33bc27014a4,0xcef03807014a5,0x200e091a3,0xcef02407014a5,0x80380b011a4,0x200b091a3,0xcef01c06014a5,0x202e011a3,0x202b011a3,0x710da2]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 14 (parts 4 3) words0=true := by decide +kernel
private def words1 : List ℕ := [0xcb1114c4,0x4042341108ce5,0x4041b42f00d05,0xc0c11564,0x4052281108ce5,0xcaa03c0e014c6,0x4041b42b00d05,0x4051a82f00d05,0x10106d0280b00d06,0x100911564,0x101c0418c4f08ca6,0x1804030030944f014c8,0x101c0d08d84,0x1803024040944f014c8,0x4070340a00d85,0x101c0a08d84,0x40948f0200700ca7,0x20202e01184,0x20202b01184,0x40710d83]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 13 (parts 4 3) words1=true := by decide +kernel
private def words2 : List ℕ := [0x8c91114c4,0x10942d0103108ce6,0x231302f01505,0x82e11163,0x10902a0143108ce6,0x10904d0280f00d06,0x230302901545,0x241242f01505,0x240242c01545,0x82b11163,0x109c0410c5108ca6,0xc260104c03c01094c7,0x980c09564,0x102600c4903c02094c7,0x4270340a00d65,0x980909564,0x201401010910180700ca8,0x260300601565,0x260240601565,0x8230906710ca5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 12 (parts 4 3) words2=true := by decide +kernel
private def words3 : List ℕ := [0x210c6f110c4,0x210c0e01431090e6,0x8450b82f01105,0x44d10d43,0x21140b00c31090e6,0x210c2e02c0f01106,0x11342a00d44,0x8430ac2f01105,0x11282d00d44,0x44a10d43,0x800018041840f094c7,0x20040800c4e0000f010e8,0x111c0d08d44,0x8080140b004030800f010e9,0x4470340a00d45,0x111c0a08d44,0x8030182413c01094c7,0x4050202e00c20090e7,0x30202b01421090e7,0x44400c68110a5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 11 (parts 4 3) words3=true := by decide +kernel
private def words4 : List ℕ := [0x18c51114c4,0x6c00c2f094e5,0x630302f01505,0x86e11123,0x690102f094e5,0x18c0c0240f01506,0x21ac0e09124,0x640242f01505,0x21b80b09124,0x86b11123,0x800090410180f094c7,0x2000260102c0040f014e8,0x430180c0040e01507,0x9809008040840f014e8,0x43008060300a01507,0x44018090080a01507,0x20982413c01094c6,0x60b00308821094e6,0x60a40308821094e6,0x184308821094e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 10 (parts 4 3) words4=true := by decide +kernel
private def words5 : List ℕ := [0x20c2f114c4,0x830300f094e5,0x12342f00d04,0x46d10d04,0x840240f094e5,0x48d0280f00d05,0x46d0880a00d05,0x12282f00d04,0x11a80d0080a00d06,0x20046a10d04,0x8001102101811094c7,0x10c020180c0040f014e8,0x119c0d0080c00d06,0x11006024020040f014e8,0x4670340b00d06,0x119c0a0000b00d06,0x608c220bc01094c7,0x18030300600821094e8,0x18040240600821094e8,0x184308821114c5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 9 (parts 4 3) words5=true := by decide +kernel
private def words6 : List ℕ := [0x28c11114c4,0x2b00f094e4,0x4022382f010e5,0x846d10ce4,0x2a40f094e4,0x1234020280f00ce6,0x6903021094e5,0x222c2f010e5,0x1a40c02401094e6,0x20846a10ce4,0x63008010180f094c7,0x467034020000f00ce7,0x98020b021094e6,0x80119c0a0000f00ce7,0x260300900821094e7,0x980908821094e6,0x20a003020010bc00090c8,0x8280380800420090e7,0x82802c0800420090e7,0x208c0000446114c6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 8 (parts 4 3) words6=true := by decide +kernel
private def words7 : List ℕ := [0x10cf108c3,0xc4e00c6f084c5,0xc8e0bc03084c5,0x40b043208c4,0xc4900c6f084c5,0x32380903c03084c6,0xc2903824204c5,0xc890bc03084c5,0xc2e02424204c5,0x40a843208c4,0xc4600c6f084c5,0xc4e018030bc03084c7,0x20030b824204c5,0xc49020030bc03084c7,0x80380900c24204c6,0x20030a424204c5,0xc860bc03084c5,0xc2e02024204c5,0xc2902024204c5,0x409c43208c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 7 (parts 4 3) words7=true := by decide +kernel
private def words8 : List ℕ := [0x1014b1100c4,0x102c0106f088e5,0x102c0906f008e5,0x40b044188e4,0x102a0106f088e5,0x41300a0104f008e6,0x104a03024108e5,0x102a0906f008e5,0x104c02824108e5,0x40a844188e4,0x10260106f088e5,0x40b0070106f008e6,0x102703024188e5,0x40a8060106f008e6,0x41280c01804108e6,0x102602824188e5,0x401c060108f008e6,0x102c01c24188e5,0x102a01824188e5,0x1c0409824188e5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 6 (parts 4 3) words8=true := by decide +kernel
private def words9 : List ℕ := [0x109491100c4,0x50080d0146f080e6,0x140d0946f00105,0x40304418904,0x50040b0146f080e6,0x30b80900c4f00506,0x142b0342510105,0x140b0946f00105,0x142d02c2510105,0x40284418904,0x5008070146f080e6,0x30380600c6f00506,0x14080342518105,0x30240800c6f00506,0x30b8090180310506,0x140702c2518105,0x20070148f00105,0x140d0202518105,0x140b01c2518105,0x10070182418905]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 5 (parts 4 3) words9=true := by decide +kernel
private def words10 : List ℕ := [0x111470100c4,0x82d0146f080e5,0xe08c6f00505,0x384318504,0x42b0146f080e5,0xc000380900c4f00507,0x3000090382310506,0x80908c6f00505,0x30080e0242310506,0x20244318504,0x20010946f080e5,0x20380600c6f00506,0x8060382318505,0x240800c6f00506,0xc02038090180310507,0x80242318505,0x200600c6f00506,0x80e0182318505,0x90202318505,0x8080182318505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 4 (parts 4 3) words10=true := by decide +kernel
private def words11 : List ℕ := [0x510470100c4,0x144d0044f080e5,0x82d0944f00105,0x20944d10104,0x502c050844f080e6,0x10b40b0144f00106,0x82b0342510105,0x42b0944f00105,0x42d02c2510105,0x10944b10104,0x20051044f080e5,0x7034020944f00106,0x20010b42510105,0x802c010944f00106,0x802c0d0042510106,0x1c020ac2510105,0x8270944f00105,0x42d0202510105,0x82b01c2510105,0x20944710104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 3 (parts 4 3) words11=true := by decide +kernel
private def words12 : List ℕ := [0x50848f100c4,0x142d0086f080e5,0xc2e0804f00505,0x30804e10504,0x142b0046f080e5,0x30b8090004f00506,0x30b8090380010506,0xc290804f00505,0xc2e0242010505,0x30884910504,0x20050846f080e5,0x8038030804f00506,0x20030b82010505,0x30a4080004f00506,0x80380900c2010506,0x20030a42010505,0xc280804f00505,0xc2e0202010505,0xc290202010505,0x30884610504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 2 (parts 4 3) words12=true := by decide +kernel
private def words13 : List ℕ := [0x4000b0108c4,0x100c0048f088e5,0xc0e0806f00505,0x30384018504,0x100a0008f088e5,0xc02038090004f00507,0xc0e0a40018505,0xc090886f00505,0x30380902c0018506,0x30244218504,0x10070008f088e5,0x3038080006f00506,0xc080382018505,0x3024060086f00506,0x3038080240018506,0x30200902c0018506,0xc080806f00505,0x30200e0200018506,0xc080a40018505,0x30204018504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked13 : readBlock 13 1 (parts 4 3) words13=true := by decide +kernel
private def words14 : List ℕ := [0x4cf100c3,0xd008af080e4,0xd0888f00104,0x344220103,0xb004af080e4,0x20ac0d0044f00106,0xd0a80220104,0xb0848f00104,0xb0b80120104,0x2c4120103,0x8004af080e4,0x1c0d0088f00105,0x70342220104,0x200b0048f00105,0x200b0380120105,0x802c2120104,0x80848f00104,0x80b80120104,0x200b0200120105,0x204120103]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked14 : readBlock 14 0 (parts 4 3) words14=true := by decide +kernel
theorem coverage : Coverage 14 3 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 14 (parts 4 3) words0 checked0
  · exact block_sound 1 13 (parts 4 3) words1 checked1
  · exact block_sound 2 12 (parts 4 3) words2 checked2
  · exact block_sound 3 11 (parts 4 3) words3 checked3
  · exact block_sound 4 10 (parts 4 3) words4 checked4
  · exact block_sound 5 9 (parts 4 3) words5 checked5
  · exact block_sound 6 8 (parts 4 3) words6 checked6
  · exact block_sound 7 7 (parts 4 3) words7 checked7
  · exact block_sound 8 6 (parts 4 3) words8 checked8
  · exact block_sound 9 5 (parts 4 3) words9 checked9
  · exact block_sound 10 4 (parts 4 3) words10 checked10
  · exact block_sound 11 3 (parts 4 3) words11 checked11
  · exact block_sound 12 2 (parts 4 3) words12 checked12
  · exact block_sound 13 1 (parts 4 3) words13 checked13
  · exact block_sound 14 0 (parts 4 3) words14 checked14
end ToroidalSide57Packing.P14T3
end
section
namespace ToroidalSide57Packing.P12T4
private def words0 : List ℕ := [0,0x53444c00c84,0x10ad03c2e00ca5,0x51b4040bc0c08ca6,0x144d0104c10ca5,0x43404b00c84,0x10ad02c0f08ca5,0x108d0bc0b00cc5,0x41b44b00ce4,0x14aa03c2900ca5,0x148a0bc0c00cc5,0x32302a094c4,0x41a8050bc0b08ca6,0x51a84c00ce4,0x104a0144b10ca5,0x53404600c84,0x51340413c2600ca6,0x511c0413c0c08ca6,0x1c0d10d63,0x14ab03c2600ca5,0x52a80f0340600ca6,0x511c040a80c08cc6,0x411c0513c0b08ca6,0x411c050b40b08cc6,0x1c0a10d63,0x509c041bc2600ca6,0x42b40f0200700ca6,0x1c2d08d63,0x52a80f0180700ca6,0x70b40a00d64,0x1c2a08d63,0x1c4400c8f00ca5,0x1c4d00d63,0x1c4a00d63,0x184309467014a5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 12 (parts 4 4) words0=true := by decide +kernel
private def words1 : List ℕ := [0x10109018ca4,0x4041b41110cc5,0x31302f094e5,0x4040b44f00d05,0x10144d08c0c08cc6,0x4051a81110cc5,0x4041b40302c1108ca7,0x4041b40c03c0b00cc7,0x10104d0b00b00ce6,0x41242f094e5,0x4051a80b03c0c00cc7,0x10610342b08cc5,0x4050a84f00d05,0x10144a0b00b00ce6,0x10104a08c0b08cc6,0x101c0410c4f10c86,0x4070102d00c5108ca7,0x4070100d08c4f00cc7,0x101c0d10d44,0x4070142a00c5108ca7,0x101c040340a00c4f00cc8,0x60302901545,0x4070140a08c4f00cc7,0x60242c01545,0x101c0a10d44,0x405020031c426010a7,0x104c0142f02006014a8,0x10102608c2e094c6,0xc490142f01c06014a8,0x108c0240202006014a7,0x200c260902a094c6,0x4070108f0200600ca7,0x108d008060200700ca7,0x101c04028031a00700ca8,0x201c4408c4600ca6]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 11 (parts 4 4) words1=true := by decide +kernel
private def words2 : List ℕ := [0x8c71194a4,0x231300f114c5,0x8250b82f090e5,0x230304f01505,0x230304e01505,0x241240f114c5,0x8c2c0240f094e6,0x31240c0bc01094c6,0x900c0a40e01506,0x8230ac2f090e5,0x4130090bc02094c6,0x8230b80b03409010e7,0x240244f01505,0x8c090b00a01506,0x240244a01505,0x98030945111486,0x230180c0144f094a7,0x31180c0bc01094c6,0x600c0c0840e01507,0x24018090144f094a7,0x40001c050b40303c0b00cc9,0x600c020302a01507,0x4118090bc02094c6,0x1803024020300a01508,0x6010090880a01507,0x6008241c427014a6,0x2000041b80f01c06014a8,0x10900608c2e094c6,0x8c290142f01c06014a8,0x200c260900c0040a014c8,0x208c060902a094c6,0x800018040942f01c06014a9,0x610c0e01441094a6,0x61100a01442094a6,0x803018240142101c06014a9]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 10 (parts 4 4) words2=true := by decide +kernel
private def words3 : List ℕ := [0x11105118ca4,0x430b00f114c5,0x430302f094e5,0x21384f01104,0x42d18d04,0x440a40f114c5,0x10c0c0240f094e6,0x24030290080f014e7,0x84e0ac0d01105,0x440242f094e5,0x230242c0040f014e7,0x23008090302a014e7,0x212c4f01104,0x84b0b80901105,0x20042a18d04,0x8010200310011110a7,0x2000060102c00411094c8,0x18030080c0840f014e8,0x20a00e0800d01106,0x18040a40200411094c8,0x600c090080c0040f014e9,0x2000260302a01506,0x1804024220040f014e8,0x26024020300a01507,0x20a00b0840901106,0x4050202308031090a7,0x200c060900c03c01094c8,0x200c060b021094e6,0x10100608c0903c02094c8,0x208c060900c0040a014c8,0x1010060a422094e6,0x4250080800c2f01808010a9,0x424018430080e014c7,0x823018440040a014c7,0x801020031000701808010a9]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 9 (parts 4 4) words3=true := by decide +kernel
private def words4 : List ℕ := [0x18c30194a4,0x6303011114c5,0x1b02f094e4,0x8001304f014e5,0x20842e190e4,0x6402411114c5,0x6c0240f094e5,0x130290080f014e6,0x2c12802094e5,0x1a42f094e4,0x1242c0040f014e6,0x2000490302a014e6,0x4001244f014e5,0x2913801094e5,0x20802b190e4,0x8000902101811114a7,0x8c020180c0040f094c8,0x8000980c0840f014e7,0x18020b041094e5,0x9006024020040f094c8,0x98090080c0040f014e8,0x8000180903021094e7,0x26024220040f014e7,0x98090b801094e6,0x180910821094e5,0x608c2208431094a6,0x1823030020bc01094c7,0x8260b021094e5,0x1824024020bc01094c7,0x60b00900821094e6,0x182908821094e5,0x610c020bc01094c6,0x184c00821094e5,0x184900821094e5,0x200611021194a5]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 8 (parts 4 4) words4=true := by decide +kernel
private def words5 : List ℕ := [0x20c10194a4,0x2300f114c4,0x8001b02f094c5,0x4c13c02094c5,0x884c194c4,0x2240f114c4,0x1a40c0040f094c6,0x1240c0bc01094c6,0x2c12802114c5,0x4001a42f094c5,0x1242e03c01094c6,0x290b821114c5,0x4913c01094c5,0x2913801114c5,0x8449194c4,0x430080101811114a7,0x8001180c0040f094c7,0x60082c0bc01094c7,0x980c03821114c6,0x46024020040f094c7,0x180c024020bc01094c8,0x980903821114c6,0x6024220bc01094c7,0x60242c00821114c6,0x180910821114c5,0x18030180208431094a8,0x60b0020bc01094c7,0x260b821114c5,0x60a4020bc01094c7,0x60b00900821114c6,0x182908821114c5,0x208c0613c01114a6,0x184c00821114c5,0x184900821114c5,0x18230080801801194a7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 7 (parts 4 4) words5=true := by decide +kernel
private def words6 : List ℕ := [0xcaf184a3,0xc4e00c4f104a5,0xc4e08c4f084a5,0xc4e13c04104a5,0x3864284a3,0xc4900c4f104a5,0x31240e0104f084a6,0x31240e0bc04104a6,0x382903804284a5,0xc4908c4f084a5,0x3138090bc04104a6,0xe0a424284a4,0xc4913c04104a5,0xe02444284a4,0x2465284a3,0xc4600c4f104a5,0x31380600c4f084a6,0x31200e0bc04104a6,0x803844284a4,0x31240800c4f084a6,0x30200e024030bc04104a8,0x382901804284a5,0x800c490bc04104a6,0x200e02424284a5,0x802444284a4,0x31200600c4f084a6,0x3138080bc04104a6,0x80b824284a4,0x3124080bc04104a6,0x80380902004284a6,0x80a424284a4,0xc4813c04104a5,0x80380602004284a6,0x202902004284a5,0x801845284a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 6 (parts 4 4) words6=true := by decide +kernel
private def words7 : List ℕ := [0x101490180a4,0x142d0144f100c5,0x142d0944f080c5,0x144d13c05080c5,0x3864204c3,0x142b0144f100c5,0x51340b0142f080c6,0x512c0d0bc05080c6,0x342b03403200c5,0x142b0944f080c5,0x51340b0bc05080c6,0xd0ac23200c4,0x144b13c05080c5,0xd02c43200c4,0x2465204c3,0x14270144f100c5,0x50b4080144f080c6,0x51200d0bc05080c6,0x703443200c4,0x50ac070144f080c6,0x144b0340703c05080c7,0x1c0b03423200c5,0x511c0b0bc05080c6,0x1c0d02c23200c5,0x702c43200c4,0x5020070146f080c6,0x5134080bc05080c6,0x70b423200c4,0x512c070bc05080c6,0x702c0d01c03200c6,0x70ac23200c4,0x8014470bc05080c6,0x200d01c23200c5,0x1c2b01c03200c5,0x801c43200c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 5 (parts 4 4) words7=true := by decide +kernel
private def words8 : List ℕ := [0x9071188a4,0x50080d01451100c6,0x100c0904f088e5,0x41b04f008e4,0xc6e184e3,0x50040b01451100c6,0x40b00a0102f088e6,0x40a8040b02f008e6,0x102a0102c108e5,0x100a0904f088e5,0x40b0040a82f008e6,0x100c0a823108e5,0x41a84f008e4,0x102c0102a108e5,0xc69184e3,0x50080701451100c6,0x4030070104f088e6,0x401c0c0904f008e6,0x10070104c108e5,0x4028060104f088e6,0x102a030060102f008e7,0x40280703023108e6,0x40180a0904f008e6,0x40300702823108e6,0x10060104a108e5,0x1c060106f088e5,0x4030070904f008e6,0x100c09c24108e5,0x4028060904f008e6,0x10070280c01804108e7,0x100a09824108e5,0x41984f008e4,0x180c01c24188e5,0x1c0a01824188e5,0x809c25180e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 4 (parts 4 4) words8=true := by decide +kernel
private def words9 : List ℕ := [0x310051184a4,0x82d01450100c5,0x80d0944f080e5,0x31384f00504,0xc4e18503,0x42b01450100c5,0x14010340b0142f080e7,0x4028040b02f00906,0xc0900c2e10505,0x40b0944f080e5,0x4030040a82f00906,0x41302a08904,0x31244f00504,0xc0e00c2910505,0xc4918503,0x200109450100c5,0x1034080144f080e6,0x1c0c0904f00905,0x600c4e10504,0x202c070144f080e6,0x100a030060102f00907,0x4028060102c08906,0x180a0904f00905,0x4030070102a08906,0x800c4910504,0x1020070144f080e6,0x30070904f00905,0xc09c2410904,0x28060904f00905,0x70280c0180410906,0xa0982410904,0x31184f00504,0xe00c4610504,0x31240610504,0x80144710104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 3 (parts 4 4) words9=true := by decide +kernel
private def words10 : List ℕ := [0x30806f184a4,0x142d0084f100c5,0x14220b42f080e5,0x8050b44f00105,0x20142d18104,0x142b0044f100c5,0x50b40b0042f080e6,0x202c050b42f00106,0x80b0142d10105,0x14210ac2f080e5,0x1034050ac2f00106,0x4050b42b08105,0x4050ac4f00105,0x40d0142b10105,0x10142b18104,0x20050844f100c5,0x50b4080042f080e6,0x1020050b42f00106,0x4080142d10105,0x802c050842f080e6,0x80b034070142f00107,0x202c070142d08106,0x201c050ac2f00106,0x1034080142b08106,0x4070142b10105,0x142209c2f080e5,0x20142d01c2f00106,0x8050b42708105,0x202c0509c2f00106,0x202c0d0142708106,0x8050ac2708105,0x80509c4f00105,0x8050b40710105,0x80b0142710105,0x80800c2610505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 2 (parts 4 4) words10=true := by decide +kernel
private def words11 : List ℕ := [0x40008f188a4,0x140d0086f100c5,0x140d0884f080e5,0xc000b84f00505,0x30002e18504,0x140b0046f100c5,0x502c0d0044f080e6,0x3024020b82f00506,0xc090082e10505,0x140b0844f080e5,0x3038000a42f00506,0xc000b82908505,0xc020a44f00505,0xc0e0002910505,0x30082918504,0x14080046f100c5,0x50200d0044f080e6,0x3020000b82f00506,0xc080002e10505,0x502c080044f080e6,0xc09038080002f00507,0x3020090002e08506,0x3018020a42f00506,0x30180e0082908506,0xc060082910505,0x14080844f080e5,0x3038020982f00506,0xc020b82608505,0x3008290182f00506,0x3038090082608506,0xc020a42608505,0xc020984f00505,0xc0e0082610505,0xc020a40610505,0xc080082610505]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked11 : readBlock 11 1 (parts 4 4) words11=true := by decide +kernel
private def words12 : List ℕ := [0xaf184a3,0xc0046f108c5,0xc0846f088e4,0x1384f00504,0x4e18503,0x40a0006f108c5,0x10280c0004f088e6,0x38290004f00505,0x90084e10504,0xa0806f088e4,0x38090804f00505,0xe0a42010504,0x21244f00504,0xe0004910504,0x84918503,0x70008f108c4,0x180c0046f088e5,0x200e0804f00505,0x80004e10504,0x1c0a0006f088e5,0x8038090004f00506,0x38290180010505,0x20090804f00505,0x200e0242010505,0x60084910504,0x70806f088e4,0x8038080004f00506,0x80b82010504,0x8024080004f00506,0x8038090200010506,0x80a42010504,0x21184f00504,0x80e0082610505,0x21240610504,0x80084710104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked12 : readBlock 12 0 (parts 4 4) words12=true := by decide +kernel
theorem coverage : Coverage 12 4 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 12 (parts 4 4) words0 checked0
  · exact block_sound 1 11 (parts 4 4) words1 checked1
  · exact block_sound 2 10 (parts 4 4) words2 checked2
  · exact block_sound 3 9 (parts 4 4) words3 checked3
  · exact block_sound 4 8 (parts 4 4) words4 checked4
  · exact block_sound 5 7 (parts 4 4) words5 checked5
  · exact block_sound 6 6 (parts 4 4) words6 checked6
  · exact block_sound 7 5 (parts 4 4) words7 checked7
  · exact block_sound 8 4 (parts 4 4) words8 checked8
  · exact block_sound 9 3 (parts 4 4) words9 checked9
  · exact block_sound 10 2 (parts 4 4) words10 checked10
  · exact block_sound 11 1 (parts 4 4) words11 checked11
  · exact block_sound 12 0 (parts 4 4) words12 checked12
end ToroidalSide57Packing.P12T4
end
section
namespace ToroidalSide57Packing.P10T5
private def words0 : List ℕ := [0,0x33340413c64,0x108d03c4e00c85,0xc6c0bc2d014a5,0x146e13c0c010a5,0x31b82d110a4,0x53240413c64,0x108d03c4b00c85,0x108a03c2e09485,0x41b00903c0e094a6,0xc6e0240d110a5,0x148a03c4900c85,0xc8e03c2a09485,0x51b82f0240a010a6,0x41a82e114a4,0x10690bc2b014a5,0x31a40c03c0a094a6,0x31b82a114a4,0xc6b13c0a010a5,0x146b03409110a5,0x51ac29110a4,0x18054bc63,0x5134040bc4600c86,0x146e0bc26010a5,0x41b02f03808014a6,0xc6e0200d110a5,0x148a03c4600c85,0x31b80b03c27010a6,0x31a00b03c0d090a6,0x40980a00c2e114a6,0xc6b0bc27010a5,0x51a00e03c09090a6,0x10470342b08cc5,0x41a42f02808014a6,0x30980e0102a114a6,0x146b02009110a5,0x509c0413c4600c86,0x142800c2e03c26010a7,0x51b82f01c06010a6,0x401c0600c4e114a6,0xc280142b03c27010a7,0x50a00d00c2f02406010a8,0x802c0e09066010a6,0x31ac2f01c06010a6,0x802c2e01066010a6,0x3020060104a114a6,0x710c9108c84,0x41982f03808014a6,0x182c09467014a5,0x31982f02807014a6,0x60b00901467014a6,0x182909467014a5,0x8114041bc0601086,0x1c4d00c6600ca5,0x1c4a00c6600ca5,0x7110231200600c86]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 10 (parts 4 5) words0=true := by decide +kernel
private def words1 : List ℕ := [0x80444083,0x4041341018ca5,0x405134030404c00c87,0x10104d0bc2e00ca6,0x4050b42303c0c08ca7,0x104d20ca4,0x4051281018ca5,0x10106d0404900c86,0x4041340a03c2e00ca7,0x4051340b03c0c08ca7,0x200c4e0240d110a6,0x404128030444b00c87,0x10144a0bc2e00ca6,0x4051282f0300e00ca7,0x40512c2c10ca5,0x10144a0bc2900ca6,0x4041280c03c0b08ca7,0x4041302b10ca5,0x4040a82303c0b08ca7,0x20144b03409110a6,0x20144a20ca4,0x20200443c64,0x4070100d00c5110c87,0x101c0d08c5108ca6,0x4051342f0300600ca7,0x10144d0200c10ca6,0x4070140a00c5110c87,0x80312c0d03c26010a7,0x2014270100a03c0c08ca8,0x101c050340b00c0c08cc8,0x101c0a08c5108ca6,0x10270140d03c0b08ca8,0x10270342b08cc6,0x4051282f02c0600ca7,0x101c040280c00c0b08cc8,0x10104a0180b10ca6,0x80501c041404600c87,0x4070104c03c2800ca7,0x80509c2403c0c08ca7,0x1020070104c10ca6,0x4070144b03c2600ca7,0x200c4e02c0f01c06010a8,0x2014270a80c08cc6,0x409c2503c0b08ca7,0x10270b40b08cc6,0x1c060144b10ca6,0x80501c240bc2600ca7,0x101c0d0104f0200600ca8,0x80311c4c08ca5,0x101c0a0144f0200600ca8,0x4070b40b00c4600ca7,0x311c4b08ca5,0x1c45008030bc0600ca7,0x71340200c4600ca6,0x201c4a00c4600ca6,0x80708c8611465]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 9 (parts 4 5) words1=true := by decide +kernel
private def words2 : List ℕ := [0x4233bc83,0x230b011194a5,0x40000c4c03c4e01487,0x23030250380f094a7,0x240302503c0e094a7,0x2c1140e094c5,0x240a411194a5,0x51340a0003110c86,0x8c2c0bc2b014a6,0x240b00a03c0e094a7,0x10900d0ac0c08cc6,0x8000104903c4a01487,0x240a40c03c2b014a7,0x8c0c0940f0240b014a8,0x240a82e114a5,0x23024250280f094a7,0x230a40e03c0a094a7,0x230b82a114a5,0x230242503c0a094a7,0x10900a0b00b08cc6,0x291140a094c5,0x109c033bc64,0x109c0d00c5110c86,0x600c0c0040503811094a9,0x20200e0800403c0d010c8,0x4070342200c0c08cc7,0x109c0a00c5110c86,0x407010000340302c1108ca9,0x1000070342303c0b00cc8,0x202005038000240d090c8,0x6010090080502811094a9,0x2004070282303c0c00cc8,0x4050080803829090c7,0x20200b0840403c09010c8,0x20200302c0103409090c8,0x4070282000c0b08cc7,0x60082413c4701486,0x18030b0020bc27014a7,0x4240182303c0e094a7,0x60b0010940e094c6,0x18040a4020bc27014a7,0x10902d0280f0200600ca8,0x8c080ac0d090c6,0x8230182403c0a094a7,0x1094080b809090c6,0x60a4020940a094c6,0x6090220bc27014a6,0x980c00c2f02007014a8,0x230204d090c5,0x980900c2f02007014a8,0x18290300209427014a7,0x42402049090c5,0x8230184403c07014a7,0x61300209427014a6,0x61240209427014a6,0x8061102102007014a7]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 8 (parts 4 5) words2=true := by decide +kernel
private def words3 : List ℕ := [0x4533c83,0x4303011194a5,0x8c0203031114a6,0x130250380f094a6,0x230040c0bc0e094a7,0x210c0c214a4,0x4402411194a5,0x30a40c0043111487,0x8c010300903811094a8,0x440300a03c0e094a7,0x44d0ac0c08cc5,0x8c0102431114a6,0x8c020240c02811094a8,0x4c0940f0240b014a7,0x90000282e114a6,0x124250280f094a6,0x430240e03c0a094a7,0x8c000382a114a6,0x23008090bc0a094a7,0x44a0b00b08cc5,0x111009214a4,0x800018040840f19487,0x18030080c00411114a8,0x8000180c0840f094c7,0x1803030010bc0e094a8,0x101c0d0882c08cc6,0x18040240200411114a8,0x18030240e00431094a8,0x18090300e03c01094c8,0x26030010280e094c7,0x6024220040f094c7,0x60242e03c01094c7,0x18090b821114c5,0x1804024020bc0a094a8,0x26024020380a094c7,0x101c0a0802b08cc6,0x803018240043111487,0x8030182c0042f094a7,0x70900c0bc0210ca6,0x182c03821114c5,0x404018290082f094a7,0x230000c0240f02007014a9,0x182903821114c5,0x70940b0bc0010ca6,0x182c02822114c5,0x182902822114c5,0x1804018020bc27014a8,0x823000060300f01c06014a9,0x613821114c4,0x424000060240f02006014a9,0x18230240e02001114a7,0x612822114c4,0x61100213c07014a6,0x610c0e02001114a6,0x61100a01c02114a6,0x40701402020030000611489]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 7 (parts 4 5) words3=true := by decide +kernel
private def words4 : List ℕ := [0x652bc83,0x1b011194a4,0x8001302f114a5,0x8210b851090a5,0xc1bc02114a5,0x46e210a3,0x1a410194a4,0xc020240c0043111488,0x8011340a0301108ca7,0x11b40b03c0c08ca6,0x6c0280e114a5,0x4001242f114a5,0x11280d02c0f08ca7,0x11b42f02c0900ca6,0x1a82e114a4,0x8200ac4f090a5,0x11a80c03c0b08ca6,0x21b429110a4,0x91bc01114a5,0x690380a114a5,0x6b210a3,0x23008010180f19487,0x427034020000f10ca7,0x407034220003108ca7,0x427034020bc0c08ca7,0xc19c02194a4,0x80109c0a0000f10ca7,0x260240e00431094a7,0x60240e0bc01114a7,0x1c0a0304218ca5,0x4270280b0003108ca7,0x60242e03c01114a7,0x1c0a0b02218ca5,0x427028000bc0b08ca7,0x1c0d02c4018ca5,0x91a001194a4,0x608c020843111486,0x70b4020803108ca6,0x101c2c0bc0210ca6,0x60b841194a4,0x70a8020803108ca6,0x182c0040a03c02114a7,0x1c2a0302218ca5,0x101c2b0bc0010ca6,0x1c0a0340a0180218ca7,0x180912001194a5,0x4200a04f090a5,0x1c4c03c0210ca6,0x813420190a4,0x201c4b03c0010ca6,0x70a80d0200018ca6,0x202b09c00190a5,0x11204f00006010a6,0x204d01c00190a5,0x204b01c00190a5,0x2020030000109c0611488]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 6 (parts 4 5) words4=true := by decide +kernel
private def words5 : List ℕ := [0xc8123c83,0xc4e00c2f18485,0xc2e0905010485,0xc2e13c2410485,0xc0e1bc0418485,0xc8123083,0xc4900c2f18485,0x30b8090105010486,0xc2e0240e03c2410487,0x30384903c0418486,0xe1a40420484,0xc290905010485,0x30b8090bc2410486,0x3038290bc0418486,0xc0e12c2418485,0xc2913c2410485,0x30244e03c0518486,0xc091302518485,0xc091bc0518485,0x91b80520484,0x108222483,0xc4600c2f18485,0x30b8080105010486,0x30a00e0bc2410486,0x30384603c0418486,0x180e0b02520485,0x30a4080105010486,0xc2e0240603c2410487,0xc0e0a40603c0418487,0x18090384520485,0x800c290bc2410486,0xc08038090bc0418487,0x18090b82520485,0x30200913c0418486,0x244e0200520485,0x91a00520484,0xc280905010485,0x200e018050bc2410487,0xc080382603c0418487,0x60b84520484,0x30a4080bc2410486,0x30200e0240603c0418488,0x18290382520485,0x3020290bc0418486,0x60242e0200520486,0x18091200520485,0xc2813c2410485,0x30200e0180803c0418488,0x61382520484,0xc080a40603c0418487,0x18090180e0200520487,0x18290a00520485,0x40180713c0318886,0x1c4c0180320885,0x1c4a0180320885,0x808c080182418486]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 5 (parts 4 5) words5=true := by decide +kernel
private def words6 : List ℕ := [0xc6124484,0x102c01031188a5,0x41b031108a4,0x41b04f088a4,0x100c1bc03108a5,0x146d200a3,0x102a01030188a5,0x106c02811108a5,0x40280c08c51088a6,0x40280c13c03108a6,0x41a80c188a4,0x41a831108a4,0x100a0300a00c4f088a7,0x40282c0bc03108a6,0xc12825188a4,0x41a84f088a4,0x100a0b00a03c03108a7,0xa13023188a4,0x100a1bc03108a5,0x41b00a188a4,0x146b200a3,0x102601030188a5,0x40b0070102f108a6,0x401c0c08c51088a6,0x401c0c13c03108a6,0x10270142c188a5,0x40a8060102f108a6,0x100a0300600c51088a7,0x10070280c0bc03108a7,0x1c0a03043188a5,0x401c0a08c51088a6,0x10070300a0bc03108a7,0x1c0a0b023188a5,0x40284703c03108a6,0x284c01803188a5,0x102600c2a188a5,0x401c0601051108a6,0x40300708c4f088a6,0x4030270bc03108a6,0x70b043188a4,0x100a0180700c4f088a7,0x100a034060bc03108a7,0x1c2a03023188a5,0x4028260bc03108a6,0x282d01823188a5,0xa11823188a4,0x41984f088a4,0x40300713c03108a6,0x713023188a4,0x1006028070bc03108a7,0x70280d01823188a6,0x1c0a09823188a5,0x40180713c03108a6,0x180c01c43188a5,0x70280701823188a6,0x60a044184a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 4 (parts 4 5) words6=true := by decide +kernel
private def words7 : List ℕ := [0x10944023c84,0x50080d01430180a6,0x31382f104c4,0x41304f088c4,0x140d1bc05080c5,0xc4e204c3,0x50040b01430180a6,0x104c0280f108c5,0x144b0342f080c5,0x40280c13c03088c6,0x512c0d180c4,0x31242f104c4,0x144d02c2f080c5,0x502c2d0bc03080c6,0x31242e104c4,0x41284f088c4,0x100a0b00a03c03088c7,0x41302a108c4,0x140b1bc05080c5,0x51340b180c4,0xc49204c3,0x50080701430180a6,0x4030070102f108c6,0x5020050b42f080c6,0x401c0c13c04088c6,0x51200d180c4,0x4028060102f108c6,0x51340b01c0f080c6,0x140b01c0d0bc03080c7,0x104a01c0c108c5,0x501c050ac2f080c6,0x14070340b0bc03080c7,0x1c0b0b423100c5,0x40180a13c04088c6,0x104c0180a108c5,0x511c0b180c4,0x200600c4f104c5,0x144d01c2f080c5,0x5034280bc05080c6,0x31182e104c4,0x502c0509c2f080c6,0x50200b0340703c05080c8,0x342b02023100c5,0x502c270bc05080c6,0x1c2d02c23100c5,0x312029104c4,0x41184f088c4,0x1006030070bc04088c7,0x413426108c4,0x1007028060bc04088c7,0x104d02806108c5,0xa09446108c4,0x3020260bc03084c6,0x200e00c46104c5,0x30200b00c26104c6,0x808c46104c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 3 (parts 4 5) words7=true := by decide +kernel
private def words8 : List ℕ := [0x50844023c84,0x102c0042f188a5,0x8050b42f100c5,0x50b44f080e4,0x50b46f000e4,0x142d200e3,0x102a0002f188a5,0x10142d02c0f100c6,0x142b0342f080e5,0x102a0304f008e5,0x50ac0d180e4,0x4050ac2f100c5,0x142d02c2f080e5,0x142d0ac2f000e5,0x30a42e104e4,0x50ac4f080e4,0x102c0284f008e5,0x50b42b100e4,0x50ac6f000e4,0x50b40b180e4,0x142b200e3,0x1c040802f188a5,0x1034080142f100c6,0x20050b42f080e5,0x1c040b04f008e5,0x80142d180e4,0x202c070142f100c6,0x30a40e0180f084e6,0x30a4060382f004e6,0x102a01c0c108e5,0x1c050ac2f080e5,0x30b8080242f004e6,0x14270342b080e5,0x18040a84f008e5,0x102c0180a108e5,0x70142b180e4,0x80509c2f100c5,0x142d01c2f080e5,0x142d09c2f000e5,0x30982e104e4,0x2c0509c2f080e5,0x30b8090182f004e6,0x142b03427080e5,0x142b09c2f000e5,0x2c2d00c27080e5,0x30a029104e4,0x509c4f080e4,0x300409c4f008e5,0x142e03407100e5,0x28040984f008e5,0x28050b006108e5,0x50ac27100e4,0x20030984f004e5,0x200e00c26104e5,0x20030a406104e5,0x50a027100e4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 2 (parts 4 5) words8=true := by decide +kernel
private def words9 : List ℕ := [0x50046024484,0xc0e0004f184a5,0x14020b42f100c5,0x14020344f080e5,0x50346f00104,0x100c20903,0xc090084f184a5,0x502c0d0042f100c6,0x50080b0342f080e6,0x140b0344f00105,0x502c0d18104,0x14010ac2f100c5,0x50040d02c2f080e6,0x140d0ac2f00105,0x502c2d10104,0x140102c4f080e5,0x140d02c4f00105,0x50342b10104,0x502c6f00104,0x50340b18104,0x100a20903,0xc080004f184a5,0x50200d0042f100c6,0x5004080342f080e6,0x14080344f00105,0x50200d18104,0x50200b0042f100c6,0x14020340b01c0f080e7,0x502c080342f00106,0x140b0200d10105,0x50080702c2f080e6,0x50340702c2f00106,0x14070342b08105,0x140702c4f00105,0x140d01c0b10105,0x501c0b18104,0x140209c2f100c5,0x50080d01c2f080e6,0x140d09c2f00105,0x50202d10104,0x50080b01c2f080e6,0x502c0d01c2f00106,0x140b0342708105,0x140b09c2f00105,0x502c0d02c0708106,0x501c2b10104,0x140201c4f080e5,0x140d0204f00105,0x50342810104,0x140b01c4f00105,0x140b0340710105,0x502c2710104,0xc080184f00505,0xc0e0200610505,0xc080240610505,0x30202610504]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked9 : readBlock 9 1 (parts 4 5) words9=true := by decide +kernel
private def words10 : List ℕ := [0x48024483,0xc0044f188a5,0xd0884f100c4,0x20b44f080e4,0x386f00504,0xe20503,0x40a0004f188a5,0x202c0d0042f100c6,0x2c010b42f080e5,0x90384f00505,0x240e18504,0xb0844f100c4,0x34020ac2f080e5,0xe0a42f00505,0x242e10504,0x10ac4f080e4,0x80e0244f00505,0x20382910504,0x20246f00504,0x20380918504,0x80920503,0x70006f188a4,0x1c0d0084f100c5,0x1c020b42f080e5,0x60384f00505,0x180e18504,0x200b0044f100c5,0x80340b0042f080e6,0x2024060382f00506,0x8090180e10505,0x20010ac2f080e5,0x38080242f00506,0x8060382908505,0x80244f00505,0xe0200910505,0x20200918504,0x80844f100c4,0x82d01c2f080e5,0x80e0982f00505,0x20182e10504,0x2c0109c2f080e5,0x2038090182f00506,0x2038090380608506,0x8090982f00505,0x80e0242608505,0x202910504,0x209c4f080e4,0x80e0184f00505,0x20382610504,0x90204f00505,0x80e0240610505,0x242810504,0x8080184f00505,0x80e0200610505,0x8080240610505,0x20202710104]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked10 : readBlock 10 0 (parts 4 5) words10=true := by decide +kernel
theorem coverage : Coverage 10 5 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 10 (parts 4 5) words0 checked0
  · exact block_sound 1 9 (parts 4 5) words1 checked1
  · exact block_sound 2 8 (parts 4 5) words2 checked2
  · exact block_sound 3 7 (parts 4 5) words3 checked3
  · exact block_sound 4 6 (parts 4 5) words4 checked4
  · exact block_sound 5 5 (parts 4 5) words5 checked5
  · exact block_sound 6 4 (parts 4 5) words6 checked6
  · exact block_sound 7 3 (parts 4 5) words7 checked7
  · exact block_sound 8 2 (parts 4 5) words8 checked8
  · exact block_sound 9 1 (parts 4 5) words9 checked9
  · exact block_sound 10 0 (parts 4 5) words10 checked10
end ToroidalSide57Packing.P10T5
end
section
namespace ToroidalSide57Packing.P8T6
private def words0 : List ℕ := [0,0x14ec04083,0x14ec0c463,0x146d0404c08c65,0x104d0bc2e08c85,0xcef03483,0x53b0a2,0x14e904083,0x10ad02c030c465,0x106a03c4e08c65,0x41280d03c2e08c86,0x41280d0bc0e08c86,0x30a4042b484,0x14e90c463,0x146d03c4908c65,0x144d0280f0b00900c87,0x51282c03c0e08c86,0x144a0b02e08c85,0x106a0444b08c65,0x51340a03c2908c86,0x41342b03c0908c86,0x144b0a80c10c85,0x144a0bc2908c85,0x51340a0bc0908c86,0x104d0ac2908c85,0xcef02883,0x30b8052a884,0x53a4a2,0x18053c083,0x50b403198030c466,0x146703c4c08c65,0x10070142d03c2e08c87,0x411c0d0bc0e08c86,0x20043b483,0x51ac04098030c466,0x51340a03c4600c86,0x144d0280f0b80600c87,0x102c0a40f03808014a7,0x51340a0200c10c86,0x106703c4b08c65,0x51282f0b80600c86,0x144d0282f0380600c87,0x40980a0240e114a6,0x14070102a03c2908c87,0xc290b00f02807014a7,0x30980e0300a114a6,0x511c0a0bc0908c86,0x41280d0180b10c86,0x18053a883,0x20243c463,0x411c0d03c4800c86,0x409c0d0bc2800ca6,0x30b04f02007014a6,0x102d1a00600ca5,0x511c0a03c4600c86,0x401c050b40f0a40800c88,0x509c0d0280f0300600ca8,0x40980901c0e114a6,0x509c0a0bc2600ca6,0x509c0a02c0f0300600ca8,0x70340a02c030b00600ca8,0x40a44f02007014a6,0x30980c0200a114a6,0x14280286600ca5,0x501c0413c4608c66,0x511c2f0b00600c86,0x142d0a00f0102608c67,0x1c4d00c4e08c85,0x411c2f0ac0800c86,0xc260b00f02807014a7,0xc260302a02007014a7,0x142702c2f0102608c67,0x10260242e02007014a7,0x1c4a00c4908c85,0x801c031bc2609066,0x14280b40f00c2609067,0x60b0251200701486,0x509c0b0200f00c2609068,0x712c030b00600ca6,0x60a4251200701486,0x14270202f00c2609067,0x81380411c0601086,0x812c0411c0601086,0x20260906709465]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 8 (parts 4 6) words0=true := by decide +kernel
private def words1 : List ℕ := [0x403340a3,0x4031b00514085,0x4031b02514065,0x4050b4030404c08c67,0x10102d0bc2e08c86,0x433c0103884,0x3334a3,0x8041a40514085,0x148c024050bc66,0x20142e0bc4a01086,0x8050ac0e03c2c09087,0x4040a80d0bc0e08c87,0xc02024042b485,0x8041a42514065,0x200c2b0bc4c01086,0x10102a0bc2e08c86,0x4050a82c03c0e08c87,0x10142a0b02e08c86,0x4040a8030444b08c67,0x8030b80b03c2a09087,0x50a84f0000e08c86,0x10142b0a80c10c86,0x10142a0bc2908c86,0x4050b40a0bc0908c87,0x40a18c2e08c85,0x433c0002c84,0x1402034042a485,0x803328a3,0x101c0334084,0x18051b00513c66,0x200c2e0bc4701086,0x4070102d03c2e08c87,0x4050344f0300600ca7,0x100c09c0e114a6,0x18051a40513c66,0x8050ac0e03c4601087,0x407028050bc2e08c87,0x10140d0ac0f0300600ca8,0x4070340b00c0c10ca7,0x20142b0bc4601086,0x407034040bc2908c87,0x4070100d02c0f0300900ca9,0x10060282e114a6,0x4070142a03c2908c87,0x10100a0b00f02c0800ca8,0xc060382a114a6,0x4040284f02c0800ca7,0x4070280c00c0b10ca7,0xc090a00a114a6,0x1014230982514066,0x10140800c0e03c4601088,0x401c0d0bc2800ca7,0x30304f02007014a7,0x40501c0d0200c10ca7,0xc080140b03c4701088,0x101c040340b03c2600ca8,0x30180c0380f02807014a9,0x40180901c0e114a7,0x80501c0a0bc2600ca7,0x40501c0a02c0f0300600ca9,0x101c040340b0b00600ca8,0x40244f02007014a7,0x30180c0200a114a7,0x40401c0a0180b10ca7,0x80501c2403c4600c87,0x401c2d03c2800ca7,0x1010070342f0200600ca8,0x7094020200c10ca6,0x80501c2a03c2600ca7,0x4070100d0280f0200600ca9,0x1010070342b0200600ca8,0x1014070282f0200600ca8,0x40401c0d0280b0200600ca9,0x7090000180b10ca6,0x10102813c2601086,0x80501c4f0300600ca7,0x70900d0080c0200600ca8,0x401c4f02c0800ca7,0x7090000340b0200600ca8,0x70940a0000b0200600ca8,0x200c080182f0102709468,0x1c440080c0200600ca7,0x1c440000b0200600ca7,0x202411c2609466]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 7 (parts 4 6) words1=true := by decide +kernel
private def words2 : List ℕ := [0x8242bca3,0x104c0082513c85,0x8241382414465,0x40840c0444e09467,0x30000c0bc2d09487,0x8052bc0203085,0x8252b0a3,0xc490042513c85,0x51b40a00c200c466,0x10900d0bc4900c86,0x1010010280d03c2e08c88,0x10b44f0300900ca6,0x10ac032b084,0x82412c2414465,0x10940a0bc4e00c86,0x10900a0bc2e08c86,0x4040344f0080908c87,0x4050040a0b02e08c87,0x3088090444a09467,0x1014010340a03c2908c88,0x4050284f0000e08c87,0x40040a0a40e11487,0x4000090bc2b09487,0x10a84f02c0e00ca6,0x8c091280d09486,0x4052bc0102485,0x20b4042a484,0x4252a4a3,0x20a0042bc84,0x3118010b00514466,0x10940d0bc4600c86,0x42d13c2600ca5,0x10b44f0300600ca6,0x42d0a00c10ca5,0x4118020a40514466,0x1014020340a03c4600c88,0x60302103c2b014a7,0x2c0a80f03808014a7,0x80101c0d02c0c10ca7,0x10900a0bc4800c86,0x18090300103c2b014a8,0x2000060302f0280b014a8,0x42702c2c10ca5,0x42a13c2800ca5,0x290b80f02807014a7,0x4270302b10ca5,0x10a84f02c0800ca6,0x40001c0a0300b10ca7,0x42a0980b10ca5,0x404000030a02414467,0x1c04034000bc4800c87,0x4070342203c2600ca7,0x10b44f0200600ca6,0x980c01c0e114a6,0x1c05028000bc4800c87,0x260240e03c27014a7,0x6030090080f03807014a9,0x109c0a0200c10ca6,0x70082a0bc2600ca6,0x18090880f03807014a8,0x40001c060342b08ca7,0x10a84f0200600ca6,0x109c0d0180b10ca6,0x98090200a114a6,0x6090020bc4701486,0x70b4020bc2600ca6,0x4270342f0200600ca7,0x2000060202d110a6,0x70a8020bc2600ca6,0x980c0240f02007014a8,0x101c0d0880a0200600ca8,0x4270282f0200600ca7,0x4070280d0080a0200600ca9,0x20040702029110a6,0x82713c2600ca5,0x8061380f00407014a7,0x101c2d0080c0200600ca8,0x20984f02807014a6,0x2000060b00a02007014a8,0x101c2a0000b0200600ca8,0x1c450200f0002600c87,0x8061300102007014a7,0x18490080102007014a7,0x801020030982710c67]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 6 (parts 4 6) words2=true := by decide +kernel
private def words3 : List ℕ := [0x45244a3,0xc2e0104114485,0x142d08c4014465,0x8050002e03c4d09067,0x20042d0bc2c08c86,0x42423c0103885,0x444238a3,0xc290144114485,0x51340b00c2014466,0x84e0bc4a01085,0x212c0e03c2c09086,0x11280d0bc0e08c86,0x1280523884,0x142b0904014465,0x84b0bc4c01085,0x44d0bc2908c85,0x20b84f0000a09086,0x42a0b42e08c86,0x8030042b03c4909067,0x21380b03c2a09086,0x21382903c0a09086,0x44b0a80c10c85,0x42a0bc2b08c86,0x11340a0bc0908c86,0x20042d0a82908c86,0x2423c0002c85,0x11300322c84,0x4422ca3,0x600c02004051c487,0x1c0d00c8014465,0x84e0bc4701085,0x8080002e03c2d09087,0x11342803c0c08c86,0x70004523884,0x200b0108014465,0x212c0e03c4601086,0x80109c0b03c2c08c87,0x8000200e0240f0040d09089,0x11340a0200c10c86,0x84b0bc4601085,0x109c0c03c2b08c87,0x101c0d0002c03c0b08c88,0x8280242d11086,0x8080042b03c2909087,0x8010200b0340f0000909089,0x1008280342911086,0x11282603c0b08c86,0x11280d0180b10c86,0x70004322c84,0x200c01098251c466,0x808038000bc4701087,0x1c2213c2c08c85,0x20a00e0000603c0d09088,0x8080042d01c0c10c87,0x80802c000bc4701087,0x1c0d0280013c2800c87,0x2004270280803c0c08c88,0x80802c000980d11087,0x1c2013c2b08c85,0x4270340603c0b08c88,0x407008280282c08c87,0x20a00b0040703c0909088,0x8080380109c0911087,0x60042a01c0b10c87,0x1008270bc4600c86,0x80b80113c2601086,0x2000060202f0040d09088,0x10082801c2c10c86,0x80ac0113c2601086,0x10202e01c0f0240009088,0x202b004000980d09087,0x2004070202f0000909088,0x202e0000109c0909087,0x10002601c2b10c86,0x84713c2600c85,0x80801c4f0300008c87,0x82801c4c08c86,0x601c4f02c0208c87,0x201c2a034080002600c88,0x20002601c4b08c86,0x8080184f0042701487,0x806130080042701487,0x806124080042701487,0x8250000801c2611467]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 5 (parts 4 6) words3=true := by decide +kernel
private def words4 : List ℕ := [0xc611c4a3,0x31b8011c484,0xc0e090411c465,0x31b85110464,0x40400403144210b867,0x4441bc0103885,0x10611b8a3,0x31a4011c484,0x30b809010211c466,0xc690383110465,0x31a40c03c2e08466,0x4050a8050bc0013867,0x142a014201b885,0xc09094411c465,0xc6e0243110465,0x146b0bc2e08065,0xc690bc0c10465,0x51a8201b864,0x31a44f10464,0x31b80b03c2908466,0xc6e0bc0b10465,0x51a44c10464,0x40400403144200ac67,0x30b0030bc0112c67,0x31b0211ac64,0x441bc0002c85,0xc2c00c211ac85,0x10601aca3,0x3198011c484,0x30200e010411c466,0x3038260105110466,0x600c0e13c2510466,0x40180513c0113867,0x7014601b884,0x302009010411c466,0x8038090106f10466,0x802c0d0bc2418066,0xc080240513c0c10467,0x70140a014401b866,0x3020090905110466,0x70340b0bc2318066,0x70140d02c2f0380310068,0x10690a00e10465,0x800c0913c2410466,0xc060380413c0b10467,0x146e0980910465,0x40401c0313c0012c67,0x600c0c00c411ac66,0x600c611ac84,0xc08090411c465,0x182e0147110465,0x202d0bc2418065,0x182e13c0518465,0x7094601b864,0x20290107110465,0x1c0d0280803c2318067,0x1c0d0ac0803c0318067,0x3020290144c10466,0x802c2703c2418066,0x70340a02c0803c0318068,0x802c2d09c0418066,0x202913c0418465,0x30182e0104b10466,0x608c611ac64,0x3018080905110466,0x60b00803c2518466,0x182c0380803c0518467,0x200e1182418465,0x60a40803c2518466,0x18290380803c0518467,0x60240c0a02518466,0x202b0240603c0418467,0x60242c0202518466,0x20060ac4418465,0x180813c2418465,0x71300603c0318866,0x202e0982418465,0x61280703c0518866,0x80ac0e0182418466,0x202b0982418465,0x810c060bc0410466,0x204e0182418465,0x204b0182418465,0x20450902610465]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 4 (parts 4 6) words4=true := by decide +kernel
private def words5 : List ℕ := [0x1014401c4a4,0x31380124484,0x51343118084,0x51345110084,0xd1bc2310084,0x14401bc0103885,0x1041238a3,0x31240124484,0x144d02c1018085,0xc490383110485,0x31240e03c2e08486,0x140d0ac040bc0e08087,0x51280023884,0x512c3018084,0xc4e0243110485,0x104c0bc2a08885,0x31242c03c0e08486,0x5034040ac2e10086,0x512c5110084,0x31380903c2908486,0x31382b03c0908486,0x51344a10084,0xb1bc2410084,0x140b0b4030bc0a08087,0x502c030b42a10086,0xc411bc0002c85,0x31300122c84,0x104022ca3,0x31180124484,0x144d01c1118085,0x38260105010485,0x384603c2410485,0x346803c0310085,0x70144023884,0x144b01c1018085,0x8038090105110486,0x70280c0bc2310886,0x60240e13c0510486,0x70340b0104e10086,0x20090905110485,0x60300a0bc2510886,0x70302513c0908886,0x20090944c10485,0x200913c2410485,0x80380913c0410486,0x180e0904b10485,0x1c0b1bc0310085,0x802c0d00c4a10086,0x600c4122c84,0x511c3018084,0x8038060104f10486,0x1c2c0bc2310885,0x38460bc0410485,0x7034080104e10086,0x20290104f10485,0x1c0a0300603c2310887,0x1c0a0302603c0310887,0x20290144c10485,0x70282603c2310886,0x1c0a0b00603c0310887,0x70282c0980310886,0x202913c0410485,0x182e0104b10485,0x802c0700c4a10086,0x200708c5110085,0x80b80603c2410486,0x8038260bc0410486,0x51384710084,0x80a40603c2410486,0x200e02c060bc0410487,0x144e0a40610485,0x80a42603c0410486,0xc4e02c2610485,0x312c4710084,0x180713c2310885,0x200e020060bc0410487,0x401c050b42610886,0x60240813c0410486,0x2003038050a40610487,0x4018030a42710886,0x182813c0410485,0x18241380810485,0x20251240610485,0x808c080184408486]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 3 (parts 4 6) words5=true := by decide +kernel
private def words6 : List ℕ := [0x5084201c0a4,0x8050b40023c85,0x50b42f180a4,0x40b04f108a4,0x40b06f088a4,0xc2e13c0c084a5,0x200c20234a4,0x4050ac0023c85,0x142d02c0f180a5,0x142b0342f100a5,0x142b0344f080a5,0xe0a4050bc0c084a6,0x38290142c104a5,0x50ac2f180a4,0x142d02c2f100a5,0x142d0ac2f080a5,0x142d13c0b080a5,0x30030a82d108a5,0x40a84f108a4,0x102c0284f088a5,0x50b42b03c0b080a6,0x30b84b104a4,0x40a86f088a4,0xa0b0050bc09088a6,0x24040b82b104a5,0xc2913c0b084a5,0x282c01429108a5,0xc22228a4,0x80509c0023c85,0x142d01c0f180a5,0x14280342f100a5,0x14280344f080a5,0x30980e0bc0e084a6,0x409c0c0340c108a6,0x142b01c0f180a5,0x30b8090180f104a6,0x50ac070342f080a6,0x14280340b03c0d080a7,0x60300a0102d108a6,0x142702c2f100a5,0x40b0070282f088a6,0x30b82603c09084a6,0x1c050ac2e100a5,0x142702c4f080a5,0x142702c0d03c0b080a7,0x1c040b029108a5,0x30a0090bc09084a6,0x60240e00c2b104a6,0x40980a0240a108a6,0x509c2f180a4,0x142d0202f100a5,0x142d0a02f080a5,0x142d13c08080a5,0x50a00e01c0d100a6,0x142b01c2f100a5,0x40a80c0182f088a6,0x30b82903c06084a6,0x102a0182d108a5,0x142b09c2f080a5,0x50ac2d03c07080a6,0xc2e0ac26084a5,0x142b13c07080a5,0x102c01c29108a5,0x509c0a0200b100a6,0x1c040982f108a5,0x102d0184f088a5,0x80142d0bc07080a6,0x40b446108a4,0x102a0184f088a5,0x1c0a030050bc06088a7,0x102a03426108a5,0x50a00b0bc07080a6,0x40a80d02806108a6,0x40a447108a4,0x1c040984f088a5,0x70b0050bc06088a6,0x1c040b426108a5,0x10270280703c06088a7,0x70280d01426108a6,0x1c040a826108a5,0xc2813c06084a5,0x202e00c26104a5,0x202b00c26104a5,0x810c26104a4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 2 (parts 4 6) words6=true := by decide +kernel
private def words7 : List ℕ := [0x5004401c0a4,0x14020b40023c85,0x14020342f180a5,0x30384f104c4,0x50346f080c4,0xc0e1bc0e004c5,0xc0e284c3,0x14010ac0023c85,0x50040d02c0f180a6,0x100a0302f108c5,0x100a0304f088c5,0xc0e1bc09004c5,0x3038090382c084c6,0x140102c2f180a5,0x100c0282f108c5,0x140d0ac2f080c5,0x40304a03c0a008c6,0x50346b080c4,0x30244f104c4,0xc0e0244f084c5,0x3038290bc09004c6,0x40304a108c4,0x502c6f080c4,0x502c4d03c0b000c6,0x30246e084c4,0xc091bc09004c5,0x30240e0242b084c6,0xc09284c3,0x14080042023c85,0x50080d01c0f180a6,0x10070302f108c5,0x10070304f088c5,0xc0e1bc06004c5,0x401c0c208c4,0x50080b01c0f180a6,0x40280c0180f108c6,0x502c070342f080c6,0x40280c13c06008c6,0x140802c0d180c5,0x10060282f108c5,0x3038060242f084c6,0x502c2d0bc07000c6,0xc090a00e104c5,0x10060284f088c5,0x100a0b00a03c06008c7,0x100c09c0a108c5,0xc091bc06004c5,0x14070340b180c5,0x40180a208c4,0x140201c2f180a5,0x100c01c2f108c5,0xc0e0982f084c5,0x401c0c13c06008c6,0x50202d180c4,0x100a0182f108c5,0x3038090182f084c6,0xc080240e0bc06004c7,0x401c0a0180c108c6,0xc090a02f084c5,0xc08038090bc06004c7,0xc0e0a426084c5,0x40284703c06008c6,0x40180c01c0a108c6,0x501c2b180c4,0xc080182f104c5,0xc0e0184f084c5,0x5034280bc07000c6,0x303846104c4,0xc090204f084c5,0x140b038070bc07000c7,0x100a03426108c5,0x502c270bc07000c6,0x40280d02806108c6,0x302448104c4,0xc080184f084c5,0xc06038080bc06004c7,0xc0803826104c5,0x30240813c06004c6,0x30200b03806104c6,0xc0802c26104c5,0x30180813c06004c6,0x30200e02006104c6,0xc080a406104c5,0x302046104c4]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked7 : readBlock 7 1 (parts 4 6) words7=true := by decide +kernel
private def words8 : List ℕ := [0x4601bca3,0x21340024084,0x20b42f180a4,0x20344f100c4,0x346f080e3,0x348f000e3,0xe284e2,0x112c0024084,0x42d02c0f180a5,0x80b0342f100c5,0x90384f084e4,0xd1ac0f000e4,0x348b000e3,0x10ac2f180a4,0x40d02c2f100c5,0xc0a82f088e4,0x90b84f004e4,0x346b080e3,0x102c4f100c4,0xe0244f084e4,0xe0a44f004e4,0x344b100e3,0x2c6f080e3,0x2c4d02c0f000e5,0x2c6d080e3,0x2c8f000e3,0xb1b40b000e4,0x9284e2,0x80044024084,0x1c0d0082f180a5,0x4080342f100c5,0x60384f084e4,0x80346f000e4,0x200d200e3,0x200b0042f180a5,0x202c0d01c0f100c6,0x28060302f088e5,0x18090384f004e5,0x802c0d180e4,0x80702c2f100c5,0x30070282f088e5,0x30270282f008e5,0x90a00e104e4,0x80244f084e4,0x200e0244f004e5,0xe09809104e4,0x702c6f000e4,0x70340b180e4,0x1c0b200e3,0x209c2f180a4,0x40d0202f100c5,0xc09c2f088e4,0x60b84f004e4,0x202d180e3,0x80b01c2f100c5,0x280c0182f088e5,0x280c0982f008e5,0x18090200e104e5,0xa0982f088e4,0x282c0182f008e5,0xa0b026088e4,0x80a44f004e4,0x200e01809104e5,0x1c2b180e3,0x80801c2f100c5,0xe0184f084e4,0xe0984f004e4,0x3448100e3,0x90204f084e4,0x8038090182f004e6,0xe0a406104e4,0x90a04f004e4,0x380b02406104e5,0x2c47100e3,0x801c4f080e4,0x34070204f000e5,0x200e03407100e5,0x2c0801c4f000e5,0x200b03407100e5,0x802c27100e4,0x80984f004e4,0x200e02006104e5,0x80a406104e4,0x2047100e3]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked8 : readBlock 8 0 (parts 4 6) words8=true := by decide +kernel
theorem coverage : Coverage 8 6 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 8 (parts 4 6) words0 checked0
  · exact block_sound 1 7 (parts 4 6) words1 checked1
  · exact block_sound 2 6 (parts 4 6) words2 checked2
  · exact block_sound 3 5 (parts 4 6) words3 checked3
  · exact block_sound 4 4 (parts 4 6) words4 checked4
  · exact block_sound 5 3 (parts 4 6) words5 checked5
  · exact block_sound 6 2 (parts 4 6) words6 checked6
  · exact block_sound 7 1 (parts 4 6) words7 checked7
  · exact block_sound 8 0 (parts 4 6) words8 checked8
end ToroidalSide57Packing.P8T6
end
section
namespace ToroidalSide57Packing.P6T7
private def words0 : List ℕ := [0,0x14ac040a3,0x14ac0bc83,0x14ac14463,0x10af13863,0x10af0b883,0x10af038a3,0x34032b0a3,0x14a9040a3,0x10af0380904465,0x142b0106c0bc65,0x102a00c7113845,0xc290106f0b465,0x52bc0b03084,0x24042b4a3,0x14a90bc83,0x142d00c690bc65,0x40b4031b8090bc46,0xc490bc2413445,0xc490bc0413465,0x502c2323084,0x14a914463,0x142d00c7112445,0x104c0bc2312c45,0x102a0b40f02c0e08c67,0x28432b863,0x10af12c63,0x102c00c6f0ac65,0x104c0bc0312c65,0x30452ac63,0x10af0ac83,0x42bc0c02c84,0x40302322c84,0x10af02ca3,0x30032aca3,0x2c042a4a3,0x1c032c0a3,0x144d00c4603c85,0x700cac0bc64,0x409c0d03c4e08c66,0x401c0d0bc2e08c86,0x52bc0803084,0x18032b4a3,0x144b0104603c85,0x51b40a018030bc66,0x50b42f1240600c66,0x512c0703c2313046,0x140702c030bc0313067,0x702c032b084,0x8010a90bc64,0x40a82f1380800c66,0x102a0b40f0b80800c67,0x409c0a0340f02c0e08c68,0x501c0a0b02e08c86,0x509c0a03c4908c66,0x31380603c2512846,0x50a84f0180e08c66,0x1c0d0ac030300908c87,0x501c0a0bc2908c86,0xc06038050bc0512867,0x401c0d0ac2908c86,0x52bc0702484,0x8034042a484,0x20032a8a3,0x700ca603c84,0x140d00c860bc65,0x142d0bc4608c65,0x142d13c2608c65,0xc460bc0413465,0x801c032b084,0x140b010860bc65,0x50b40b03c4608c66,0x10070342f0a40800c87,0x50b44f0280608c66,0x70900c0ac0e08c86,0x102a0bc4808c65,0x14070282f0b80600c87,0x142d0a80f02c0608c67,0x1c2a0300302c0e08c87,0x102a13c2808c65,0x142a02c2f0380608c67,0x1c2d02c030300908c87,0xc480bc0512865,0x70900b0b00908c86,0x7020042a484,0x140700c860c465,0x509c0d03c4608c66,0x509c0d0bc2608c66,0x14270342f0380608c67,0x7018252b864,0x70142b03c4608c66,0x102a0340603c2808c67,0x401c060342f02c0800c88,0x71300302c0e08c86,0x70142b0bc2608c66,0x5020070282f0300600c88,0x1c2402c2c0380600c87,0x142a0ac0f0200608c67,0x712c030300908c86,0x601c232ac64,0x14270bc4608c65,0x1c0d020040bc2608c67,0x509c0d01c0f0380608c68,0x102d1202608c65,0x142702c0703c2608c67,0x1c2d02c0f00c2608c67,0x1c4b00c0c0380600c87,0x70ac2f00c2608c66,0x1c4c00c0b0240800c87,0x14280a84608c65,0x142713c2608c65,0x509c4f0380608c66,0x70102d0a02608c66,0x712c0f00c2608c66,0x1c0d028040a02608c67,0x70142a0a02608c66,0x200501c4403c0608c67,0x70b4040a02608c66,0x70a8040a02608c66,0x204309c2609065]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 6 (parts 4 7) words0=true := by decide +kernel
private def words1 : List ℕ := [0x403240c3,0x148c040a4,0x148c0bc84,0x20148c14064,0x10109113864,0x10108f0b884,0x20148f030a4,0x3804234a4,0x1489040a4,0x20104d00c2903c86,0x10100a00c6e0bc66,0x40040a00c7113846,0x300809010710b466,0x80523c0b03085,0x2404234a4,0x14890bc84,0x100c0146b0bc66,0x200c0e0bc4a09066,0x20140e13c2a09066,0x102a0bc0513866,0x282523884,0x10148914064,0x40000c0146f12c46,0x10140a13c2e08c66,0x10100a13c0e10c66,0x202c4423064,0x108f12c64,0x30000e014710a866,0x10102c0bc0312c66,0x304522c64,0x108f0ac84,0x423c0c02c85,0x10302322c84,0x10148f024a4,0x3805228a4,0x202405228a4,0x101c03240a4,0x10142d00c4603c86,0x60148e0bc65,0x40401c0d03c4e08c67,0x1c0d0bc2e08c86,0x80523c0803085,0x1803234a4,0x20142b0104603c86,0x8041340b018030bc67,0x8050200b03c4c09067,0x4070280d03c2e08c87,0x101c0d0280c03c0e08c88,0x40a0180523885,0x700c8b0bc65,0x8030200e03c4a09067,0x101c0d0bc2908c86,0x4070282c03c0e08c87,0x101c0a0b02e08c86,0x40501c0a03c4908c67,0x4070340a03c2908c87,0x60302a03c0b09487,0x808038290340a09087,0x101c0a0bc2908c86,0x101c0d0280b03c0908c88,0x1c0d0ac2908c86,0x40523c0702485,0xc01c0322c85,0x202003228a4,0x40700c8603c85,0x40d00c860bc65,0x30080e0bc4709066,0x1c2d03c2e08c86,0x1c2d0300f0080e08c87,0x40801c0323085,0x80b010860bc65,0x140202c0d03c4609067,0x60a40203c2d09486,0x1c2a0300f0080e08c87,0x201c2a0302e08c86,0x50080b0bc4609066,0x60b00103c2b09486,0x6030090380f02c0701489,0x1c2a0000c02c0e08c87,0x201c2a03c2908c86,0x1c2d02c0f0000908c87,0x202e000090340a09087,0x1c2a02c0f0000908c87,0x1c2d02c2908c86,0x40801c0422485,0x40700c860c065,0x140101c0d03c4608c67,0x713c2e08c85,0x61380f0040d09486,0x8071302e08c85,0x140101c0b03c4608c67,0x101c0d0280f0a00600c88,0x70b40b03c000380600c88,0x1c4c02c0e08c86,0x80713c2908c85,0x70a80b03c000380600c88,0x4070340a0300b0200600c89,0x61280f0080b09486,0x201c4b0300908c86,0x712c2908c85,0x5004080bc4609066,0x201c4f0b80600c86,0x70b4020200f0300600c88,0x5008070b84609066,0x1c4f0a40800c86,0x1c4b03c000380600c87,0x80712c0c0380600c87,0x70a8000180f02c0800c88,0x1c4b0b80600c86,0x30080b11c2609066,0x20140713c2608c66,0x80801c4f0300600c87,0x40401c0d0a02608c67,0x601c4f02c0800c87,0x1010070340a0202608c68,0x40501c0a0a02608c67,0x20140801c2f01c0608c68,0x101007034070202608c68,0x101407028070202608c68,0x80801c4321845]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 5 (parts 4 7) words1=true := by decide +kernel
private def words2 : List ℕ := [0x4231c4c3,0x51b4000c0a4,0x8010106e0bc85,0x20946c14464,0x8c7013464,0x10906f0b884,0x10906f038a4,0x10b0051b8a4,0x51ac000c0a4,0x50b4030802904486,0x42a00c6e0bc65,0x290147113445,0xc6903c200b465,0x8251bc0b03085,0xa4031b4a4,0x8000106b0bc85,0x2c0146b0c065,0x2c0bc4b09465,0x82e13c2a09065,0x3008090bc0413467,0x10ac231b084,0x10946914464,0x42d00c7112445,0x42a13c2e08c65,0x42a13c0e10c65,0xa8451b864,0x208c7012864,0x146d03c210a465,0x4050080d0bc0412467,0xb8451a864,0x906f0ac84,0x4251bc0d02485,0x10b0231ac84,0x906f02ca4,0xb0041aca4,0xa8031aca4,0x140700c400c0a5,0x4040080d00c4604487,0x18010946e0bc65,0x109c0d03c4e08c66,0x30200413c200b466,0x8251bc0803085,0x98031b4a4,0x8030040b0104604487,0x31b00802c010bc66,0x109c0a03c4e08c66,0x1c0d028000bc2e08c67,0x20140202c0703c0313068,0x1c0a000251b885,0x1c0008c6b0bc65,0x109c0d03c4908c66,0x4070282003c2e08c67,0x80101c0b0bc0c10c67,0x1c020ac231b065,0x109c0a03c4908c66,0x1c0a034020bc2908c67,0x40001c0c0bc0b10c67,0x1c0a1002e10c65,0x30200413c220a866,0x1014010340803c0412468,0x18020b8251a865,0x4251bc0702485,0x1c0d008241a485,0x20a0031a8a4,0x42700c6603c85,0x42d00c660c065,0x2c0bc4809465,0x42d13c2608c65,0x803004060bc0313467,0x10a0231b084,0x82b010660c065,0x10b40b03c4608c66,0x10b42b03c2608c66,0x70a8000bc0e10c66,0x29020241b465,0x290bc4709465,0x10b40b0bc2608c66,0x42d0ac0f02c0608c67,0x1000060240a01c0e11468,0x42a13c2808c65,0x70b4020bc0910c66,0x1000070340c0180b10c68,0x3004080bc0312867,0x82e018251a865,0x209c241a484,0x1c0008c680c465,0x7034020bc4608c66,0x70082d0bc2608c66,0x20a0070bc0c10c66,0x427018251b865,0x109c0b03c4608c66,0x1c0a034000bc2808c67,0x42a0342f0180808c67,0x109c0a0202c10c66,0x109c0b0bc2608c66,0x42a0b00f0180808c67,0x4070342202c2608c67,0x98070bc0b10c66,0x109c0d0182b10c66,0x427018231ac65,0x8270bc4608c65,0x70b4020bc2608c66,0x4270342f0200608c67,0x42d1202608c65,0x70a8020bc2608c66,0x60240c0082f0200709468,0x10a80d0a02608c66,0x20040702c2f01c0608c68,0x10b40a0a02608c66,0x4280a84608c65,0x82713c2608c65,0x80101c0d0200f01c0608c69,0x109c0d0a02608c66,0x1c2a0082f0200608c67,0x2000060300802c0710c68,0x109c0a0a02608c66,0x8280182f0180709467,0x40001c0d0202611467,0x8000200b01c2611467,0x82801c4319845]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 4 (parts 4 7) words2=true := by decide +kernel
private def words3 : List ℕ := [0x144013cc3,0x513400140a4,0x31382113c84,0x51004e14464,0x51085013064,0x51084f0b084,0x51084f030a4,0x513402130a4,0x512c00140a4,0x144d0004904485,0x3138090300113c66,0xc4b0045113045,0x30142903c200b467,0x144213c0b03085,0x312400134a4,0x31242113c84,0x31240e02c0114466,0x144d080490bc45,0x10490bc2213445,0x144a0bc0013865,0x312c2113084,0x31044b14464,0xc4c0045112c45,0xc4c0bc2112c45,0x144013c0a13845,0x31044a13864,0x51045012464,0x40500c2d03c210a467,0x104d0bc0212465,0x31044d12464,0x51044f0a484,0x144113c0d02485,0x41342212484,0x51044f024a4,0x513401124a4,0x512c01124a4,0x511c00140a4,0xc4e0180114485,0xc08038040b00113c67,0x20031045113045,0x200413c200b466,0x144213c0803085,0x311800134a4,0xc490200114485,0x31180e02c0113c66,0xc08014290302114447,0x800c4903c2113046,0x200302c030bc0113067,0x1c0a0144013885,0xc06024050ac0113c67,0xc060102e02c2114447,0x31242f09c0e08446,0x51282f0200013846,0x3020050ac2113066,0x1c041085112445,0x70104c03c2212446,0x41342f0180212446,0x14470004913445,0x200413c220a866,0x1c04034040bc0212467,0x5020030b82012866,0x144113c0702485,0x1c0d0104212485,0x311802128a4,0x144801c0013c85,0x144e0182114465,0x144e0982114445,0x10460bc2213445,0x1c2513c0013865,0x808c4113084,0xc4b0182114465,0xc460300802c0114447,0xc4e02c0d03c2608447,0x10460240f0200113847,0x70940b0102013866,0xc4b0982114445,0xc490300a03c2808447,0x182c0380f02c2510447,0x41242801c0113846,0x14480bc2012845,0x10470340f0200012c47,0x31200c09c0212846,0x182313c0112c65,0x608c0e0102112c66,0x70904212484,0x1c0210c460c465,0x104d0005112045,0x104c0bc2112045,0x144013c0c12045,0x10c4713864,0x104a0005112045,0x31300a03c2112046,0x104c0240f0300112047,0x144a0004c12045,0x10490bc2112045,0x10490300f0280112047,0xc4c0a82112045,0xc4113c0a12045,0xc4c0044a12045,0x11144612c64,0x20051045011845,0x80144d03c2111846,0x51382f01c0111846,0x20031044d11845,0x140802c030bc2111847,0xc4e02c0f01c0111847,0x802c0e0904111846,0x312c2f01c0111846,0x200b0380b0104111847,0x1c041084b11845,0x14480bc2111845,0x180c00c4f01c0112047,0x202e0904111845,0x10460240f0180112047,0x60a40c0144112046,0x202b0904111845,0x4313c0712045,0x4c00c4712045,0x4900c4712045,0x4470104612045]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 3 (parts 4 7) words3=true := by decide +kernel
private def words4 : List ℕ := [0x10142013cc4,0x50b4001c0a4,0x50b4201bc84,0x30b8411c464,0x40844f13865,0x50886f0b084,0x50886f030a4,0xe00c211b0a4,0x50ac001c0a4,0x10142d0004903c86,0x4050b40b0380013c67,0x30b82c02c1110466,0x50802903c200b466,0x10142213c0b03086,0x9010221b4a4,0x50ac201bc84,0x8050ac0d0280014067,0x50ac2f1300d00066,0x50b40b0bc2e08066,0x10290bc0213466,0x30ac211b084,0x30a4411c464,0x30a42e02c1110466,0x30a40e0bc2b08466,0x30b00e0bc0b10466,0x50a8401b864,0x4040804f12c65,0x50802c03c200ac66,0xc2c0bc0112c66,0x30b0411ac64,0x50846f0a484,0x20142113c0d02486,0x40b4221a484,0x50846f024a4,0xd010221a4a4,0xa010221a4a4,0x509c001c0a4,0x142d020001bc85,0xc26038211bc65,0x30b8260301110466,0x8000240bc200b466,0x10221bc0803085,0x30a0001b4a4,0x142b01c001bc85,0x10140800c0d0280013c68,0x30980e0ac1110466,0xc2e02c0603c2c08467,0x80802c030bc0113067,0x200b00c211b085,0xc28024211bc65,0x1809038050ac1110467,0x600c2e0bc2b08466,0x800c290bc0c10466,0x20030ac211b065,0x30a42802c1110466,0xc290300803c2b08467,0x600c2e0bc0b10466,0x18040b84b10465,0x8000240bc220a866,0x407034040bc0212467,0x20050b8201a865,0xc211bc0702485,0x1c0d010221a485,0x3098021a8a4,0x142801c001bc85,0xc2e018211c065,0xc260380c0201010467,0x200e018050bc2c08467,0x10260bc0213466,0x30a0211b084,0xc29020211c065,0x60b8050ac1110466,0xc280240803c2c08467,0x80a4050bc0c10466,0x1829010221b465,0xc280240b0181010467,0xc260380603c2b08467,0x60b82f0142b08466,0x20230a42c10465,0x1809020040bc2b08467,0x60b8040bc0b10466,0x18230b82b10465,0x2014280bc0012866,0x202e014201a865,0x409c221a484,0x200509c201c465,0x30980c0203110466,0x30980c0bc2808466,0x142e13c0610465,0x509c401b864,0x30a00b0182f10466,0x50ac0e0185108466,0x30a00e02c0f0340608468,0x50b82d0240610466,0x30a00b0bc2608466,0xc2802c2f0340608467,0x50ac0e0a40610466,0xc2b13c0610465,0xc2b1340610465,0x3098411ac64,0x808c060900f10466,0x80142e0184f08466,0x50a00e0bc0610466,0x14280384610465,0x802c030984f08466,0xc280ac0f0340608467,0x802c0e0902610466,0x4098090bc0810466,0x802c2e0102610466,0x200b1102610465,0x20250984f08465,0x20270bc040b00800067,0x202e0902610465,0x20270bc030a40700067,0x80ac0e0102710066,0x202b0902610465,0x8114061100f00466,0x204e0102610465,0x204b0102610465,0x801020030882711847]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 2 (parts 4 7) words4=true := by decide +kernel
private def words5 : List ℕ := [0x50042013cc4,0x1402034001c0a5,0x50342023c84,0x30384f18484,0x40306f10884,0x40046f0b885,0x50088f030a4,0xc02038011b0a5,0x140102c001c0a5,0x50042d0004904086,0xc010300a0340213c68,0x50342b03c4e00086,0x30382903c2c08486,0xc0123c0a03885,0x1000024021b4a5,0x502c2023c84,0x1010000280c0240214068,0x14010342f1240b00067,0x40300a0bc2d08886,0x40302d0bc0908886,0x302c2123084,0x30244f18484,0x30242e03c4b00486,0x30240e0bc2b08486,0x14020380d0bc0a10067,0xc0e0244c10485,0x40286f10884,0x40282c03c2908886,0x40282c0bc0908886,0x100a0304910885,0x4040006f0ac85,0x140023c0c02c85,0x30302122c84,0x50048f024a4,0x1001034021a4a5,0x1001028021a4a5,0x140201c001c0a5,0x140d0200024085,0xc060382f18485,0x14080344f10085,0x30200e0bc2c08486,0xc0123c0703885,0x3020001b4a5,0x140b01c0024085,0x20030042d0280013c67,0x30180e0bc4b00486,0xc0e02c0603c2c08487,0xc0e0a40603c0c08487,0x10060240223485,0xc080242f18485,0xc060380903c4b00487,0x30180e0bc2b08486,0x30180e13c0b08486,0x30200e0242c10486,0x140702c4f10085,0xc090300803c2b08487,0xc060240e0bc0b08487,0x14080344a10085,0x3018090bc2b08486,0xc090b80803c0b08487,0x3018090382b10486,0x140023c0602c85,0xc060300122c85,0x803018021a8a5,0x140801c0023c85,0x100c01c2f18885,0xc0e0982f10485,0x10060300703c2d08887,0x10060302703c0d08887,0x30202123084,0x100a0182f18885,0xc08038090180f10487,0xc080240803c2c08487,0x30200e0240603c0c08488,0x10060300a0180d10887,0xc090a02f10485,0xc060380603c2b08487,0x30182e0bc0b08486,0xc080a42c10485,0x10070280603c2908887,0x3018090380803c0b08488,0x10070b02910885,0x10070282603c0908887,0x10070280c01c0910887,0x401c2222484,0xc080182f18485,0x30200e0182f10486,0xc060300e03c2808487,0x18030300e0bc0808487,0x50386610484,0x3018090202f10486,0x20030380903c2608487,0x200e0a40403c0608487,0x3020290200c10486,0xc0802c0903c2608487,0x2005038090bc0608487,0x8038290900608486,0x200302c090bc0608487,0x30182e0180b10486,0xc0b1240610485,0x140809c2f10085,0x80940d03c2708086,0x808c0d0bc0708086,0x14080384710085,0x70940b03c2808086,0x202b0340403c0708087,0x200302c0e0340710087,0x70900b0bc0808086,0x30200b0b40710086,0x14070284810085,0x7010070184f08886,0x71300303c0608886,0x70900d0300610886,0x61280503c0708886,0x80940e0240610486,0x608c090280710886,0x810c060bc0600486,0x18440380810485,0x20450240610485,0x4008480082711846]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked5 : readBlock 5 1 (parts 4 7) words5=true := by decide +kernel
private def words6 : List ℕ := [0x44013cc3,0x20b4001c0a4,0x20342023c84,0x384f184a3,0x306f108a3,0x308f088a3,0x4af038a3,0x20b8011b0a4,0x10ac001c0a4,0x44d0004903c85,0x11340b0380013c66,0x10342b03c4e00086,0x304a0340f088a5,0x384903c0c084a5,0xa4021b4a4,0x102c2023c84,0x212c0d0280013c66,0x10ac2f1300d00066,0x10340b0bc2e08086,0x38290bc0c084a5,0xc0a82d108a4,0x244f184a3,0x202c2d03c4a00086,0x202c0d0bc2a08086,0x20b80d0bc0a10066,0xe0244c104a4,0x286f108a3,0x284c0240f088a5,0x282c0bc09088a5,0xa03049108a4,0x288f088a3,0x284c03c09088a5,0xa0b029108a4,0xaf02ca3,0xb0011aca4,0x10a8021a4a4,0x8004201c0a4,0x40d0200023c85,0x60382f184a4,0x70304f108a4,0x70306f088a4,0x384603c0c084a5,0x20002b4a3,0x80b01c0023c85,0x8080042d0280013c67,0x20200d0bc4a00086,0x1c0c1240f088a5,0xe0a40603c0c084a6,0x38290180c104a5,0x80242f184a4,0x4080340b03c4a00087,0x70280c0a40f088a6,0x200d13c0a080a5,0x200e0242c104a5,0x60284f108a4,0xa0b0060240f088a6,0x70280c0bc09088a6,0x703049108a4,0x60286f088a4,0x90b80803c0b084a6,0x1c0a03029108a5,0x244803c0b084a5,0x242e0200b104a5,0x18022a8a3,0x40801c0023c85,0xe0182f184a4,0xe0982f104a4,0xc11c2f088a4,0xe1bc06084a4,0x60b02d108a4,0x90202f184a4,0x70280c0180f108a6,0x6024080382f084a6,0x180c0280703c0d088a7,0x8038090200c104a6,0x90a02f104a4,0x8038060242f084a6,0x182e0bc0b084a5,0x80a42c104a4,0xa1182f088a4,0x1c0a0300603c09088a7,0x70b029108a4,0x91bc08084a4,0x60240e0180b104a6,0x70a829108a4,0x80182f184a4,0x200e0182f104a5,0xe0984f084a4,0x200e0180803c0c084a7,0x3866104a3,0x18090202f104a5,0x8038090182f084a6,0x80382903c06084a6,0x20290200c104a5,0x90a04f084a4,0x8038090bc06084a6,0x200e0a426084a5,0x18090200603c0b084a7,0x182e0180b104a5,0x2468104a3,0x70982f108a4,0x1c0d0184f088a5,0x1c2c0bc06088a5,0x703446108a4,0x1c0a0184f088a5,0x70a80c03c06088a6,0x1c0a03426108a5,0x182a0bc07088a5,0x70280d02806108a6,0x702846108a4,0x80984f084a4,0x184e03c08084a5,0x80b826104a4,0x204903c06084a5,0x202b03806104a5,0x80ac26104a4,0x70982f01c06008a6,0x713006108a4,0x712806108a4,0x801000080084711847]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked6 : readBlock 6 0 (parts 4 7) words6=true := by decide +kernel
theorem coverage : Coverage 6 7 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 6 (parts 4 7) words0 checked0
  · exact block_sound 1 5 (parts 4 7) words1 checked1
  · exact block_sound 2 4 (parts 4 7) words2 checked2
  · exact block_sound 3 3 (parts 4 7) words3 checked3
  · exact block_sound 4 2 (parts 4 7) words4 checked4
  · exact block_sound 5 1 (parts 4 7) words5 checked5
  · exact block_sound 6 0 (parts 4 7) words6 checked6
end ToroidalSide57Packing.P6T7
end
section
namespace ToroidalSide57Packing.P4T8
private def words0 : List ℕ := [0,0x31bc6d03c44,0x146f2b023,0x107123843,0x14711b063,0x41b00f13864,0x102c0142f0b885,0xc0e0104f034a5,0x503423130a4,0x31bc6a03c44,0xc6f1a80c04425,0x51ac0c0bc84,0x142b0102c14465,0xc290102f13465,0x140b00c4f0b085,0xb00c6f030a4,0xb034031b0a4,0x146f2a423,0x51b4090bc84,0xc2c0142f0340b0c447,0x140b0905013045,0x140b0904f0b065,0x50ac030bc0b03086,0x2c231b0a3,0x106f22c43,0x142d00c2914465,0x100c0944f12c45,0x40b0030bc2d0ac46,0x100a13c0313865,0x28431b883,0x14711a463,0xc2e0143112865,0x140d08c4f0a465,0xc0e13c0412865,0x28631b863,0x41a80f12c64,0x140d0104f0a485,0x50b4040bc0d02486,0x34431a483,0x102a00c2f0ac85,0xd0106f024a4,0x34241a4a3,0xc090144f028a5,0xe024051a8a4,0x502c24124a4,0x31bc6703c44,0x51b40603ca4,0x14080104c0c085,0x142800c2c14465,0x10070144f13865,0x80146f0b084,0x80146f030a4,0x8034031b0a4,0x51ac0603ca4,0x142d00c2f0240603c67,0x1c0a00c6e0c465,0x200b0106f13045,0x50200b0104f0b066,0x50ac030bc0803086,0x802c051b0a4,0x140700c490c085,0x180c0146b0c065,0x106d0a0090bc45,0x20041bc2b0b045,0x3018090bc0513466,0x6024251b484,0x14270102914465,0x200e0106f12845,0x20041bc2e0a845,0x20031bc0c12845,0x7028431b864,0x100600c4f12c65,0x30200e0104f0a866,0x30200e0bc0412866,0x7034431a464,0x70146f0a484,0x50b4040bc0702486,0x7034231a484,0x70146f024a4,0x7034051a4a4,0x702c041a4a4,0x700c6603ca4,0x146e01c0604085,0x140d08c460c465,0x80907113044,0x200700c6f0b065,0x1c031bc0803085,0x20251b0a3,0xc6b01c0604085,0x50b40b00c260c066,0x106a030280bc45,0x146a03c280b045,0xc060240803c0413467,0x1809020041b485,0x140b090460c465,0x106c028280c445,0xc060302f09c0b09447,0x802c0d0bc090300601068,0x70a8231b864,0x708c7112444,0x146e03c270a445,0x8038090bc0d0280701068,0x200e0b4090180a09067,0x20070106f0a465,0x14070340803c0412467,0x70b4231a464,0x20041bc0702485,0x1c0d020041a485,0x1c251a4a3,0x800c0411c0604486,0x1c0d00c660c465,0xc0946f12044,0x100c13c2512045,0x4018070bc0513866,0x601c251b884,0x200b010660c465,0x802c0d03c4609066,0x802c0d0bc2609066,0x200e0342f0280609067,0x1c0a018251b865,0xa08c7112044,0x8038090bc2709066,0x200b0342f0280609067,0x802c0d1280609066,0x100a13c2512045,0x200b0b40f0280609067,0x802c2d0a80609066,0x401c060bc0312c66,0x180c01c231ac65,0x7018231ac84,0x708c660c464,0x202d03c4609065,0x70342803c2608c66,0x200e0b40f01c0609067,0x7098251b864,0x202903c4709065,0x1c0d0280803c2608c67,0x1c0d0ac0f0200608c67,0x200e02c0d09c0609067,0x1c2b0bc2608c65,0x70340a02c0f0200608c68,0x70342b0a00608c66,0x200b0a40f0180709067,0x802c0e02c070280609068,0x7098231ac64,0x80907111c44,0x80b80703c2609066,0x202e0340f01c0609067,0x20070b84609065,0x80ac0703c2609066,0x202b0340f01c0609067,0x802c0e09c2609066,0x202b0240f0180709067,0x80380b09c2609066,0x200b11c2609065,0x1c0813c2609065,0x81340f01c0609066,0x202e09c2609065,0x81240f0180709066,0x80b80b01c2609066,0x202b09c2609065,0x200713c0319845,0x204e01c2609065,0x204b01c2609065,0x809c4319844]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked0 : readBlock 0 4 (parts 4 8) words0=true := by decide +kernel
private def words1 : List ℕ := [0x40313ce3,0x51446c04445,0x2014512b024,0x20144f23044,0x2014511b064,0x4041300f13865,0x40040c0142f0b886,0x40c0144f038a5,0x103025138a4,0x51446904445,0x100c501b40903c26,0x512c0c0c485,0x50080b0102c13c66,0x50080b00c3013066,0x40a0144f0b885,0x900c4f034a5,0x903804134a5,0x1014512a424,0x5134090c485,0x403134290bc65,0x90944f13445,0x40a08c4f0b865,0x1001028050bc0a03887,0x102824138a4,0x10144f22444,0x50040d00c2913c66,0xc0944f12c45,0x913c2513445,0x913c0513465,0x10104a13884,0x1014511a464,0x50040d0103012466,0xc0944f0ac65,0x40d13c0312465,0x100c4b1b064,0x41280f12c65,0xc00c4f0ac85,0x1401034040bc0d02487,0x10144d12484,0x40000a00c2f0ac86,0x40d0144f024a5,0x302412ca4,0xa00c4f02ca5,0xc0280312ca5,0x282312ca4,0x5004030c46604446,0x513406044a5,0x8080104c0c485,0x50040800c2c13c66,0x8080144f13065,0x4070104f0b885,0x600c4f034a5,0x40703404138a5,0x512c06044a5,0x50040d00c2f0240604068,0x101c0a00c4e0c066,0x20200b0105013046,0x101c0a00c4f0b866,0x140102c030bc0803087,0x40702804138a5,0x40700c490c485,0x180c0144b0c066,0x100100c2d0a0090c447,0x18090bc2513446,0x18090bc0513466,0x80b09c0313085,0x5008070102913c66,0x20200e0105112846,0x20200e0bc2412846,0x20200313c0c12846,0x40700c4a13865,0x4070144f12465,0x101c0d00c4f0a466,0x20200e0bc0412866,0x60144c12c65,0x60104f0ac85,0x1001030030bc0602c87,0xc09c0312c85,0x80800c4f028a5,0x60300412ca5,0x60240412ca5,0x40700c46044a5,0x144e01c0604486,0xc094480bc65,0x20060104f13446,0x1018070144f0b866,0x10180513c0703886,0x1c24138a4,0x100c4b01c0604486,0x14010340b00c260bc67,0x20104a030280c446,0x10202b03c2413046,0x60240803c0413467,0x201c0b0200313086,0x40a08c480bc65,0x20104c028280c446,0x70342f0a00908c47,0x101c0a0180f0240513848,0x70a82313865,0x20060145112846,0x202e03c2412846,0x101c0d0200f0380412448,0x101c031180e12846,0x1c0600c4f0ac66,0x60300703c0312c67,0x80b82412865,0x1c0313c0602c86,0x1c0c0180312c86,0x182412ca4,0x20200411c0604486,0x201c0d00c460bc66,0x40c08c4f12045,0x40c13c2312045,0x2020060bc0413466,0x104713884,0x101c0b00c460bc66,0x10280c00c4f12046,0x10280c0bc2312046,0x1001028030bc0c12047,0xc090142713866,0x40a08c4f12045,0x10340b0bc2311846,0x40a0b00f0300312047,0x80b0904d11845,0xa13c2312045,0x1000030050bc0a12047,0x40d08c4b11845,0x18080bc0512866,0x10100d00c2612c66,0x10104612c84,0x80708c460c465,0x20340700c5011846,0x101c0c0bc2312046,0x1401020030bc0d11847,0x200c060102713866,0x102c0700c5011846,0x40a0300603c2312047,0x40a0302f0180312047,0x20200b0104d11846,0x1c0a0bc2312046,0x40a0b00f0180312047,0x101c0b0b42311846,0x140201c040bc0b11847,0x101c0d00c4b11846,0x2014070102612c66,0x1020070145011846,0x40d0200703c2311847,0x101c0d0200f0380511848,0x10200700c4d11846,0x202c070bc2311846,0x101c0d02c0f0200311848,0x10182a0342412046,0x20200b01c0f0280511848,0x1c2c0242412046,0x1020070104b11846,0x713c2312045,0x300313c0712046,0x40d0904612045,0x240413c0712046,0x140202c0e00c2611c47,0x40a0944612045,0x20200313c0611c46,0x20200e00c4611c46,0x20200b00c4611c46,0x40808c4711845]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked1 : readBlock 1 3 (parts 4 8) words1=true := by decide +kernel
private def words2 : List ℕ := [0x14200c4e3,0x14200bc6d04445,0x3084302b024,0x40842f23844,0x50882f1b064,0xc2c0082f13465,0x102d0002f0b885,0x102d0002f038a5,0x40842c0b8a4,0x10220bc6a04445,0x50802f1ac0c04426,0x10220ac0c0bc85,0x42a00c2e14465,0x142a0003113865,0xc2b0042f0b085,0x142b0082f030a5,0x142b034020b0a5,0x4088302a424,0xc210b4090bc85,0x14200b4290c465,0xc210a83113845,0x142a0bc200b865,0x50a8000bc0a03886,0x50882b0b0a4,0x40802f22c44,0x42d00c2914465,0x10220b83112845,0x20b8050bc2c0a846,0x30842a03c0a0b866,0x50802a13884,0x50842f1a464,0x142e0003112865,0x142e0bc200a865,0x40882e03c0e0a866,0x50802a1b864,0xc2b0002f12865,0xc2c0042f0ac85,0x30b0010bc0c02c86,0x30842c12c84,0x10290042f0ac85,0x102c0002f02ca5,0x30882e0a8a4,0x10290042f02ca5,0x102c028000aca5,0x40802a0aca4,0x14200bc6704445,0x10220b40603ca5,0xc280042c0bc85,0x1c050802e14465,0x1c040802f13865,0x14280082f0b085,0x14280082f030a5,0x1428034020b0a5,0xc210ac0603ca5,0x42d00c2f0240604467,0x509c0a0002e0c466,0x30a00b0043113046,0x802c030bc210b066,0x30ac010bc0803086,0x142b01c020b0a5,0x1027008290bc85,0x30980c0042b0bc66,0x40a8260082e0c446,0x30a0010bc2b0b046,0x30a0010bc0b0b066,0x20030842b0b085,0x18030842b14465,0x409c0d0083112446,0x409c020bc2d0a446,0x109c040bc0e12446,0x14270002a13865,0x18030842f12c65,0x6030030bc210ac66,0x3098010bc0c0ac66,0xc260042c12c65,0x14270042f0a485,0x40b4020bc0702486,0x1c040882d0a485,0x14270042f024a5,0x142d020010a4a5,0x142702c010a4a5,0x1c0208c2603ca5,0x50b4080002603c86,0xc210b4260c465,0x2309c3113845,0x1c240bc200b865,0x4098010bc0703886,0x5084280b0a4,0x50ac070002603c86,0x10b40b00c260bc66,0x40882b034260c446,0x40a8020bc280b046,0x20ac030bc070b066,0x10220ac080b085,0x10220ac260c465,0x30842d02c260c446,0x50802b0c42d09826,0x14200a40f028070b847,0x30a4010a8070b866,0x4240983112c45,0x50b4000bc260ac46,0xc210b40f030060ac47,0x7008230980a13846,0x18230bc210ac65,0xb0030bc070ac66,0x50b4000b0060ac66,0x409c000bc0602c86,0x14200b0060ac85,0x5084270a4a4,0x50a0070002604486,0x50a00e004260c466,0xc200b83111c45,0xb8040bc2e09c46,0x3098010bc070b866,0x902713884,0x509c0a008260c466,0x50ac0d0043011846,0x30ac010bc2d09846,0x20ac040bc0d11846,0x290142713865,0xc220a43111c45,0x40b4020bc2b09846,0x82b0102f02c0d09847,0x14200a42e11c45,0x20a4050bc2909c46,0x10b4030bc0b11846,0x10220b82911c45,0x509c000bc060ac66,0x42d00c2612c65,0x10902612c84,0x82309c260c465,0x80142d0043011846,0x509c020bc2d09846,0x800c210bc0d11846,0x18040882713865,0x50a00b0043011846,0x200b034040bc2109847,0x10220ac0f0200d09847,0x30a00b0042d11846,0x50a0010bc2b09846,0xc210b40f01c0b09847,0x7008230b42b09846,0x7010220bc0b11846,0x409c0d0082b11846,0x1c040882612c65,0x142209c3011845,0x30b8010bc2709846,0x82e0142f0340709847,0x4240a02d11845,0x30ac010bc2709846,0xc2e0042f02c0709847,0x20ac030b42709846,0xc2b0042f02c0709847,0x30b8010ac2709846,0x82309c2b11845,0x50a0020bc2709846,0x20b8030bc0711846,0x14220b82711845,0x20ac030bc0711846,0x20ac0e00c2711846,0xc220ac2711845,0x20a0030bc0711846,0x20a00e00c2711846,0x20a00b00c2711846,0x8230a02711845]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked2 : readBlock 2 2 (parts 4 8) words2=true := by decide +kernel
private def words3 : List ℕ := [0x5004000c4e4,0x140013c6d04445,0x50004f2b424,0x4050082f23045,0x30004f1b464,0x140d0004f13865,0x100d0004f0b885,0x100d0004f038a5,0x503821130a4,0x100213c6a04445,0x14010002f1ac0c03c27,0x100212c0c0bc85,0xc011280e14465,0x50040a0002f13866,0xc0b0044f0b085,0xc0b0044f030a5,0xc0e02c01130a5,0x4008512a824,0xc01134090bc85,0x5004000b4290c466,0x100212c3113045,0x30080b0bc210b066,0xc0202c010bc0b03087,0x302c21130a4,0x8050042f22445,0xc011340914465,0xc011343112445,0x140d13c2012445,0x30044a03c0a0b866,0x30044a13884,0x30084f1a864,0x40040d0082f12466,0x40040d0bc220a466,0x30044d03c0d0a466,0x14010002e1a865,0xc090044f12c65,0x100d0084f0a485,0x1001034020bc0d02487,0x30044d12484,0xc090044f0ac85,0x100d0084f024a5,0x403422124a4,0x10090044f02ca5,0xc0c0240112ca5,0x502822124a4,0x140013c6704445,0x10021340603ca5,0xc080044c0bc85,0x14070004e14465,0x14070004f13865,0xc080044f0b085,0xc080044f030a5,0x140e02001130a5,0xc0112c0603ca5,0xc011340f0240604467,0x80501c0a0002e0c467,0x30200b0045113046,0x8030200b03c210b067,0x80302c010bc0803087,0xc0b02001130a5,0x1007008490bc85,0x8030180c0042b0bc67,0x4028260084e0c446,0x30200b0bc2113046,0x30200b0bc0113066,0xc0802c2113085,0xc060044b14465,0x401c0d0085112446,0x401c0d0bc2212446,0x40401c010bc0e12447,0x14070004a13865,0xc060044f12c65,0x30180c03c210ac67,0x30180c0bc0112c66,0xc060044c12c65,0x10070084f0a485,0x404034020bc0702487,0x10070342212485,0x10070084f024a5,0x100d01c02124a5,0x140a01c02124a5,0x140801c0013ca5,0x1401034080002603c87,0x1002134260c465,0xc080845113045,0x200c080bc210b066,0x30200113c0803086,0x140801c02130a5,0x140202c070002603c87,0x30044d02c060bc66,0x40084b034260c446,0x808c0903c2113046,0x30202b03c0113066,0x30200b0200113086,0xc0112c260c465,0x30044d02c260c446,0x10070180d0bc2908847,0x14070282f0200013847,0x14070a82013865,0x10070885112445,0x70900c03c2212446,0x10070342f0180212447,0x5020070004d12446,0x1010070bc220a466,0x401c2d03c0212466,0x10070b42212465,0x401c0213c0702486,0x401c0d01c0212486,0x140801c01124a5,0x1401020070002604487,0x4050200e004260c467,0x140d0885011845,0x4050082d03c2d09847,0x1c4503c0013865,0xc010000713886,0x80802c04004260c467,0x140202c0d0043011847,0x80302c010bc2d09847,0x40084b03c0d11846,0x14001240713865,0x140b0845011845,0x404034020bc2b09847,0xc011340f0340b09847,0x100212c2d11845,0x8050042b03c2b09847,0x30044d03c0b11846,0xc011342b11845,0x184303c0112c65,0xc011340612c65,0x1014000040612c86,0x200c0209c260c466,0x50200e0045011846,0x401c0d0bc2012046,0x30200113c0d11846,0x4000060082713866,0x50200b0045011846,0x18030300a03c2112047,0x401c0d0300f02c0012048,0x30200b0044d11846,0x4018090bc2112046,0x401c0a0300f02c0012048,0x501c0a0b02012046,0x401c0213c0b11846,0x401c0d0084b11846,0x4004070082612c66,0x14080844f11845,0x80940d03c2111846,0x14080382f01c0111847,0xc080844d11845,0x70940b03c2211846,0x800c0e02c0f01c0111848,0x14080382901c0111847,0xc0802c2f01c0111847,0x50200e02c0901c0111848,0x10070884b11845,0x401c010bc260a047,0x4040042d03c0612047,0x1010010b42612046,0x4050042a03c0612047,0x4040042d0280612047,0x1014010a82612046,0x803020020bc0711847,0x808038040082711847,0x80802c040082711847,0x10021202711845]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked3 : readBlock 3 1 (parts 4 8) words3=true := by decide +kernel
private def words4 : List ℕ := [0x4200c0e3,0x80013c6d03c45,0x8712b023,0x46f23843,0x86f1b063,0x40d0004f13865,0x40d0004f0b885,0xc0084f034a5,0x38211b0a3,0x21446a03c45,0x10802f1ac0c04426,0x40212c0c0bc85,0x21ac0c14464,0x290082f13465,0x80b0044f0b085,0x80b0044f030a5,0xb038011b0a4,0x4712a423,0x801134090bc85,0x4200b4290c465,0x40212c3013045,0x82b0bc210b065,0x20ac010bc0b03086,0x2c211b0a3,0x6f22c43,0x11b40914464,0x4001302f12c45,0xc13c2212c45,0x44a03c0a0b866,0x46a13883,0x46f1a463,0x82e0002f12865,0x42d0bc220a465,0x84e03c0e0a866,0x10802a1b864,0x90044f12c65,0x40d0084f0a485,0x10b4020bc0d02486,0x46d12483,0x90044f0ac85,0x40d0084f024a5,0x34221a4a3,0x80b0004f028a5,0xe02c001a8a4,0x28221a4a3,0x80013c6703c45,0x4021340603ca5,0x8080044c0c085,0x8080044c14465,0x4070004f13865,0x8080044f0b085,0x8080044f030a5,0xe020011b0a4,0x80112c0603ca5,0x8011340f0240603c67,0x7028020802e0c466,0x80380903c4c08466,0x20a00b03c210b066,0x20ac010bc0803086,0x802c011b0a4,0x407008490c085,0x6030020842b0c066,0x80342f1240a00066,0x8038090bc2c08466,0x18090bc0213466,0x6024221b484,0x4070084914465,0x60240e03c4b08466,0x60240e0bc2b08466,0x60300e0bc0b10466,0x7028401b864,0x60044f12c65,0x20a00e03c200a866,0x20200e0bc0012866,0x7034421a464,0x4070084f0a485,0x10b4020bc0702486,0x7034221a484,0x4070084f024a5,0x7034021a4a4,0xa01c021a4a4,0x801c001bca4,0x10b4080002604086,0x407034080380014467,0x200e0180f1340c00467,0x8010200703c220b067,0x1c021bc0803085,0x20211b0a3,0x20ac070002604086,0x20044d02c060c066,0x202903c4c08465,0x200e02c0603c2c08467,0x182903c0213466,0x60a4021b484,0x80802c070280014467,0x182e03c4b08465,0x202d0bc2a08065,0x20290bc0c10465,0x70a8201b864,0x18090200f1280b00467,0x18090300803c2b08467,0x182e0bc0b10465,0x60b84b10464,0x8010200703c210a467,0x1c2d03c0212466,0x70b4221a464,0x20011bc0702485,0x70b4021a484,0x1c221a4a3,0x8004270002604486,0x1c0d020201c465,0x200e0180f1340600467,0x80b80603c2c08466,0x80713c0013865,0x1c401b883,0x200b01c201c465,0x8038060bc4a00466,0x80ac0603c2c08466,0x204903c0c10465,0x712c001b864,0x18090200f1280800467,0x60b00803c2b08466,0x182c0380f0200b08467,0x81242c10464,0x60a40803c2b08466,0x184e03c0b10465,0x61382b10464,0x80613c0112c65,0x6138011ac64,0x18411ac83,0x809c201c464,0x60202f1340600466,0x200713c2e08065,0x80b80603c0d0300600468,0x260082713865,0x80182f1280800466,0x80380b01c4f08066,0x712c0f0200e08066,0x80382d0240610466,0x1c0813c2a08065,0x81340f01c0a08066,0x200e02c090340710067,0x60a40803c0a02c0800468,0x802c2d0240610466,0x4270082612c65,0x80806f11c44,0x202e0184f08465,0x180813c0d0300600467,0x204e0182c08465,0x202b0184f08465,0x20260bc0b0340600467,0x80b80d0240610466,0x200613c0a02c0800467,0x80ac0d0240610466,0x18490202b08465,0x81184f08464,0x60a04f0340600466,0x204d0184c00465,0x80984f0280800466,0x204d0240610465,0x184a0204b00465,0x20a0020bc0711846,0x8010200e0082711847,0x8000200b0082711847,0x21a02711844]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked4 : readBlock 4 0 (parts 4 8) words4=true := by decide +kernel
theorem coverage : Coverage 4 8 := by
  intro a ha
  interval_cases a
  · exact block_sound 0 4 (parts 4 8) words0 checked0
  · exact block_sound 1 3 (parts 4 8) words1 checked1
  · exact block_sound 2 2 (parts 4 8) words2 checked2
  · exact block_sound 3 1 (parts 4 8) words3 checked3
  · exact block_sound 4 0 (parts 4 8) words4 checked4
end ToroidalSide57Packing.P4T8
end
section
namespace ToroidalSide57Packing
open Finset ToroidalSide57Layers
private instance : Fact (Nat.Prime 19) := ⟨by decide⟩
private theorem regular (t : ℕ) (pos : 0 < t) (bound : t ≤ 8) : Coverage (20-2*t) t := by
  interval_cases t
  · exact P18T1.coverage
  · exact P16T2.coverage
  · exact P14T3.coverage
  · exact P12T4.coverage
  · exact P10T5.coverage
  · exact P8T6.coverage
  · exact P6T7.coverage
  · exact P4T8.coverage
theorem pack_rows (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (perm : r.Perm (s.toList.map (fun i=>(R i).card))) (entries : ∀k∈r,k=2 ∨ k=3)
    (allowed : r.count 3 ≤ 8 ∧ r.count 2+2*r.count 3 ≤ 20)
    (different : r.count 3=0 → r.count 2=20 → ∃i∈s,∃x∈R i,∃y∈R i,x.val%19≠y.val%19) :
    ToroidalLinkedPairs.joint R s := by
  classical
  let f := fun i => (R i).card
  let xs := s.toList.filter (fun i=> f i==3)
  let ys := s.toList.filter (fun i=>!(f i==3))
  have split : (xs++ys).Perm s.toList := List.filter_append_perm _ _
  have nd := split.nodup_iff.mpr s.nodup_toList
  have tx (i) (hi:i∈xs) : f i=3 := beq_iff_eq.mp (List.mem_filter.mp hi).2
  have py (i) (hi:i∈ys) : f i=2 := by
    have h:=List.mem_filter.mp hi
    have occ : f i∈r := perm.mem_iff.mpr (List.mem_map_of_mem (f:=f) h.1)
    rcases entries _ occ with e|e
    · exact e
    · simp [e] at h
  have mx : xs.map f=List.replicate xs.length 3 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact tx i hi⟩
  have my : ys.map f=List.replicate ys.length 2 := List.eq_replicate_iff.mpr
    ⟨by simp,fun x hx=> by obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx; exact py i hi⟩
  have both : r.Perm ((xs++ys).map f) := perm.trans (split.map f).symm
  rw [List.map_append,mx,my] at both
  have cx : r.count 3=xs.length := by simpa [List.count_replicate] using both.count_eq 3
  have cy : r.count 2=ys.length := by simpa [List.count_replicate] using both.count_eq 2
  have sets := (List.toFinset_eq_of_perm _ _ split).trans s.toList_toFinset
  rw [←sets]
  obtain ⟨nx,ny,cross⟩:=List.nodup_append.mp nd
  have pc:=List.toFinset_card_of_nodup ny
  have tc:=List.toFinset_card_of_nodup nx
  have dis : Disjoint ys.toFinset xs.toFinset := disjoint_left.mpr (fun i iy ix=>
    cross i (List.mem_toFinset.mp ix) i (List.mem_toFinset.mp iy) rfl)
  rw [List.toFinset_append,union_comm]
  have py' (i) (hi:i∈ys.toFinset) := py i (List.mem_toFinset.mp hi)
  have tx' (i) (hi:i∈xs.toFinset) := tx i (List.mem_toFinset.mp hi)
  rw [cy,cx] at allowed
  obtain ⟨bound,room⟩:=allowed
  by_cases zero : xs.length=0
  · have empty : xs.toFinset=∅ := card_eq_zero.mp (tc.trans zero)
    have original : s=ys.toFinset := by rw [←sets,List.toFinset_append,empty,empty_union]
    rw [empty,union_empty]
    by_cases full : ys.length=20
    · apply (ToroidalTripleFiber.pairs_physical_iff (p:=19) (by decide) R ys.toFinset (by omega) py').mpr
      simpa only [original] using different (cx.trans zero) (cy.trans full)
    · exact ToroidalTripleCycle.pairs (m:=19) R ys.toFinset (by omega) py'
  · have exactSize := place_of_coverage (Nat.pos_of_ne_zero zero) bound (by omega : (20-2*xs.length)+2*xs.length ≤ 20)
        (regular xs.length (Nat.pos_of_ne_zero zero) bound)
    exact fewer_pairs exactSize (by omega) R _ _ dis (by omega) tc py' tx'
end ToroidalSide57Packing
end
section
namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim
end ToroidalPartial
end
section
namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
def doubles (l : K → ℕ) := univ.filter (fun y => l y=2)
private def emptyRows (l : K → ℕ) := univ.filter (fun y => l y=0)
private theorem counts (l : K → ℕ) (cap : ∀ y, l y ≤ 2) :
    (∑ y, l y) + (emptyRows l).card = Fintype.card K + (doubles l).card := by
  classical
  simp only [emptyRows,doubles,card_filter]
  rw [←sum_add_distrib,←card_univ,card_eq_sum_ones,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := cap y
  split <;> split <;> omega
private theorem source (E B : Finset K) (lt : B.card < E.card) (d : K) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩
private theorem choose_add (l : K → ℕ) (A : Finset K) (sm : A.card ≤ 2)
    (cap : ∀ y, l y ≤ 2) (room : (∑ y, l y)+A.card ≤ Fintype.card K)
    :
    ∃ v : K, let next (y : K) := l y + if y-v∈A then 1 else 0
      (∀ y, next y ≤ 2) ∧ ((doubles next).card≤(doubles l).card ∨
        (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧
         Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
  classical
  have eq := counts l cap
  by_cases zero : A.card=0
  · rw [card_eq_zero.mp zero]
    exact ⟨0,by simpa using cap⟩
  obtain ⟨a,b,sh⟩ : ∃ a b, A={a,b} := by
    by_cases one : A.card=1
    · obtain ⟨a,ha⟩ := card_eq_one.mp one
      exact ⟨a,a,by simpa using ha⟩
    · obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (by omega : A.card=2)
      exact ⟨a,b,hab⟩
  let d := b-a
  have more : (doubles l).card < (emptyRows l).card := by omega
  obtain ⟨x,hx,hz,limit⟩ : ∃ x, l x=0 ∧ l (x+d) ≤ 1 ∧
      (l (x+d)=0 ∨ (A.card=2 ∧ Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
    by_cases same : a=b
    · obtain ⟨x,he,_⟩ := source _ _ more d
      have h0 := (mem_filter.mp he).2
      exact ⟨x,h0,by simp [d,same,h0],Or.inl (by simp [d,same,h0])⟩
    by_cases early : Fintype.card K < 2*(emptyRows l).card
    · have lt : (emptyRows l)ᶜ.card < (emptyRows l).card := by rw [card_compl]; omega
      obtain ⟨x,he,h⟩ := source _ _ lt d
      have h0 := (mem_filter.mp (not_not.mp (fun hn => h (mem_compl.mpr hn)))).2
      exact ⟨x,(mem_filter.mp he).2,by omega,Or.inl h0⟩
    · obtain ⟨x,he,h⟩ := source _ _ more d
      have hz' : l (x+d) ≠ 2 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have := cap (x+d)
      exact ⟨x,(mem_filter.mp he).2,by omega, Or.inr ⟨by simp [sh,same],by omega⟩⟩
  let v := x-a
  let next (y : K) := l y + if y-v∈A then 1 else 0
  have hit (y : K) (hy : y-v∈A) : y=x ∨ y=x+d := by
    rw [sh,mem_insert,mem_singleton] at hy
    rcases hy with h|h
    · left; calc y = a+v := sub_eq_iff_eq_add.mp h
                 _ = x := by dsimp [v]; abel
    · right; calc y = b+v := sub_eq_iff_eq_add.mp h
                  _ = x+d := by dsimp [v,d]; abel
  have bound (y) : next y ≤ 2 := by
    dsimp [next]
    split
    · rename_i hy
      rcases hit y hy with h|h <;> subst y <;> omega
    · simpa using cap y
  have old {y} (hy : y∈doubles next) : y∈doubles l ∨ (y=x+d ∧ l (x+d)=1) := by
    have val := (mem_filter.mp hy).2
    change l y + (if y-v∈A then 1 else 0)=2 at val
    split at val
    · rename_i moved
      rcases hit y moved with rfl|rfl
      · omega
      · exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  refine ⟨v,bound,?_⟩
  change (doubles next).card≤(doubles l).card ∨
    (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧ _)
  rcases limit with no|⟨two,late⟩
  · have sub : doubles next ⊆ doubles l := fun _ hy => (old hy).resolve_right (by omega)
    exact Or.inl (card_le_card sub)
  · have sub : doubles next ⊆ insert (x+d) (doubles l) := by
      intro y hy; rcases old hy with h|⟨rfl,_⟩
      · exact mem_insert_of_mem h
      · exact mem_insert_self _ _
    exact Or.inr ⟨two,(card_le_card sub).trans (card_insert_le _ _),late⟩
variable {I : Type*} [DecidableEq I]
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (row R s v y).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [row,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp
theorem vertical_extension (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 2) :
    let B := (doubles (fun y => (row R s v₀ y).card)).card
    let M := ∑ i∈s, (R i).card
    ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪t) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪t, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪t, (R i).card) := by
  classical
  let B := (doubles (fun y => (row R s v₀ y).card)).card
  let M := ∑ i∈s, (R i).card
  have run : ∀ u ⊆ t, ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪u) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪u) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪u, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪u, (R i).card) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨v₀,by simp,by simpa using start,?_⟩
      simp [B,M]
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]; exact ⟨fun h => disjoint_left.mp disj h inc.1,fresh⟩
      obtain ⟨v,agree,cap,inv,delta⟩ := ih inc.2
      let l := fun y => (row R (s∪u) v y).card
      have suml : (∑ y, l y)=∑ j∈s∪u, (R j).card := row_sum _ _ _
      have key : s∪insert i u = insert i (s∪u) := by ext; simp [or_left_comm]
      have cardSum : (∑ j∈s∪insert i u, (R j).card)=(∑ j∈s∪u, (R j).card)+(R i).card := by
        rw [key,sum_insert hout,Nat.add_comm]
      have room' := (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans room
      rw [cardSum] at room'
      obtain ⟨z,good,next⟩ := choose_add l (R i) (small i inc.1) cap
        (by rwa [suml])
      let w := Function.update v i z
      have hrow (y : K) : (row R (s∪insert i u) w y).card =
          l y + (if y-z∈R i then 1 else 0) := by
        have old : (s∪u).filter (fun j => y-w j∈R j) = row R (s∪u) v y := by
          apply filter_congr
          intro j hj
          have ne : j≠i := fun e => hout (e ▸ hj)
          simp [w,Function.update_of_ne ne]
        change ((s∪insert i u).filter (fun j => y-w j∈R j)).card = _
        rw [key,filter_insert,old]
        by_cases hy : y-z∈R i
        · have ni : i∉row R (s∪u) v y := fun h => hout (mem_filter.mp h).1
          change (if y-w i∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y).card=_
          simp [w,hy,ni,l]
        · change (if y-w i∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y).card=_
          simp [w,hy,l]
      refine ⟨w,fun j hj => by
        have ne : j≠i := fun e => hout (mem_union_left _ (e ▸ hj))
        simpa [w,Function.update_of_ne ne] using agree j hj,
        fun y => by rw [hrow]; exact good y,?_⟩
      simp only [hrow,cardSum]
      simp only [suml] at next
      change ((doubles l).card ≤ B ∨ 4*(doubles l).card+_ ≤ _) at inv
      change 2*(doubles l).card+M ≤ _ at delta
      omega
  exact run t (by rfl)
private theorem extend (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 1) :
    ∃ v : I → K, (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
      4*(doubles (fun y => (row R (s∪t) v y).card)).card ≤ Fintype.card K := by
  have no : doubles (fun y => (row R s v₀ y).card) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have one := start y
    have err : (row R s v₀ y).card=2 := (mem_filter.mp hy).2
    omega
  obtain ⟨v,_,cap,h,_⟩ := vertical_extension R s t disj small room v₀
    (fun y => (start y).trans (by decide))
  rw [no,card_empty] at h
  exact ⟨v,cap,by omega⟩
private theorem pack_rows (R : K → Finset K) (cap : ∀ y, (R y).card ≤ 2)
    (small : 4*(doubles (fun y => (R y).card)).card ≤ Fintype.card K)
    (mass : (∑ y, (R y).card) ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i ∈ univ, ∀ j ∈ univ, i≠j →
      ∀ a∈R i, ∀ b∈R j, a+h i ≠ b+h j := by
  classical
  apply ToroidalPartial.ordered_pack
  intro s hs i hi low
  have m := (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)).trans mass
  have eq := s.sum_erase_add (fun j => (R j).card) hi
  have ci := cap i
  rcases (show (R i).card=0 ∨ (R i).card=1 ∨ (R i).card=2 by omega) with zero|one|two
  · simp [zero,Fintype.card_pos]
  · simp only [one,one_mul]; omega
  · have exactTwo (j) (hj : j∈s) : (R j).card=2 := by
      have := low j hj
      have := cap j
      omega
    have sub : s ⊆ doubles (fun y => (R y).card) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,exactTwo j hj⟩
    have count := card_le_card sub
    have eq4 : (∑ j∈s.erase i, (R i).card*(R j).card) = (s.erase i).card*4 := by
      calc
        _ = ∑ _j∈s.erase i, 4 := sum_congr rfl (fun j hj => by rw [two,exactTwo j (mem_of_mem_erase hj)])
        _ = _ := by simp
    have smaller := card_erase_lt_of_mem hi
    rw [eq4]; omega
theorem families (R : K → Finset K) (large : Finset K)
    (light : ∀ i∉large, (R i).card ≤ 2) (mass : (∑ i, (R i).card) ≤ Fintype.card K)
    (v₀ : K → K) (start : ∀ y, (row R large v₀ y).card ≤ 1) :
    ∃ v h : K → K, ∀ a i b j : K, a∈R i → b∈R j →
      i+h (a+v i) = j+h (b+v j) → (a,i)=(b,j) := by
  classical
  have union : large∪largeᶜ = univ := sup_compl_eq_top
  obtain ⟨v,cap,small⟩ := extend R large largeᶜ disjoint_compl_right
    (fun i hi => light i (mem_compl.mp hi)) (by simpa only [union]) v₀ start
  rw [union] at cap small
  obtain ⟨h,separate⟩ := pack_rows (row R univ v) cap small (by rwa [row_sum])
  refine ⟨v,h,?_⟩
  intro a i b j ha hb eq
  have mem (r c : K) (hr : r∈R c) : c∈row R univ v (r+v c) := by simpa [row] using hr
  have same : a+v i=b+v j := by
    by_contra diff
    exact separate _ (mem_univ _) _ (mem_univ _) diff i (mem a i ha) j (mem b j hb) eq
  rw [same] at eq
  have ij := add_right_cancel eq
  subst j
  exact Prod.ext (add_right_cancel same) rfl
end ToroidalSmallColumns
namespace ToroidalSmallColumns
open Finset
variable {n : ℕ} [NeZero n]
def column (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter (fun a => (a,i)∈S)
theorem column_sum (S : Finset (Fin n × Fin n)) :
    (∑ i, (column S i).card) = S.card := by
  classical
  simp only [column,card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp
theorem board (S : Finset (Fin n × Fin n)) (size : S.card=n) (large : Finset (Fin n))
    (light : ∀ i∉large, (column S i).card ≤ 2)
    (v₀ : Fin n → Fin n) (start : ∀ y, (row (column S) large v₀ y).card ≤ 1) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  classical
  obtain ⟨v,h,place⟩ := families (column S) large light
    (by simp [column_sum,size]) v₀ start
  let target (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective target := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ eq
    exact Subtype.ext (place a i b j (by simpa [column] using ha) (by simpa [column] using hb) eq)
  have surj := (Fintype.bijective_iff_injective_and_card target).mpr
    ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := surj.surjective j
  exact ⟨p,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩
theorem one_large (S : Finset (Fin n × Fin n)) (size : S.card=n) (c : Fin n)
    (light : ∀ i, i≠c → (column S i).card ≤ 2) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  apply board S size {c} (by simpa using light) 0
  intro y
  exact (card_le_card (filter_subset _ _)).trans (by simp)
end ToroidalSmallColumns
end
section
namespace ToroidalSide35Empty
open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e
theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))
noncomputable def emptyIn (R : I → Finset K) (E : Finset K) (s : Finset I) (v : I → K) : Finset K := by
  classical exact E.filter (fun y => ∀ i ∈ s, y-v i ∉ R i)
theorem one_step (E A : Finset K) :
    ∃ z : K, (E.filter (fun y => y-z∉A)).card ≤ E.card*(Fintype.card K-A.card)/(Fintype.card K) := by
  classical
  let f (z : K) := (E.filter (fun y => y-z∉A)).card
  have visit (y : K) : (∑ z : K, if y-z∉A then 1 else 0) = Fintype.card K-A.card := by
    change (∑ z : K, (fun x : K => if x∉A then (1:ℕ) else 0) ((Equiv.subLeft y) z)) = _
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∉A then (1:ℕ) else 0)]
    rw [← Finset.card_filter]
    have off : univ.filter (fun x : K => x∉A) = Aᶜ := by ext; simp
    rw [off,Finset.card_compl]
  have total : (∑ z : K, f z) = E.card*(Fintype.card K-A.card) := by
    simp only [f,card_filter]
    rw [Finset.sum_comm]
    simp_rw [visit]
    simp
  obtain ⟨z,_,hz⟩ := univ.exists_min_image f (univ_nonempty (α:=K))
  refine ⟨z,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  calc
    _ = ∑ _w : K, f z := by simp [f,Nat.mul_comm]
    _ ≤ ∑ w : K, f w := sum_le_sum (fun w hw => hz _ hw)
    _ = _ := total
theorem ordered (R : I → Finset K) (cols : List I) (nd : cols.Nodup) (E : Finset K) :
    ∃ v : I → K, (emptyIn R E cols.toFinset v).card ≤
      curve (Fintype.card K) E.card (cols.map (fun i => (R i).card)) := by
  classical
  induction cols generalizing E with
  | nil => exact ⟨fun _ => 0, by simp [emptyIn,curve]⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz⟩ := one_step E (R i)
    let E' := E.filter (fun y => y-z∉R i)
    obtain ⟨v,old⟩ := ih rest E'
    let w := Function.update v i z
    have keep (y : K) : (∀ j∈tail.toFinset, y-w j∉R j) ↔ (∀ j∈tail.toFinset, y-v j∉R j) := by
      constructor <;> intro F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
    have eq : emptyIn R E (i::tail).toFinset w = emptyIn R E' tail.toFinset v := by
      ext y
      simp only [emptyIn,E',mem_filter,List.toFinset_cons,Finset.forall_mem_insert,keep,
        show w i=z by simp [w],and_assoc]
    refine ⟨w,?_⟩
    rw [eq]
    exact old.trans (curve_mono (Fintype.card K) _ hz)
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R s v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun sizes xs => sizes = List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  obtain ⟨v,bound⟩ := ordered R cols (perm.nodup_iff.mpr s.nodup_toList) univ
  have same : cols.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  rw [same,card_univ] at bound
  have rows : emptyIn R univ s v = univ.filter (fun y => (row R s v y).card = 0) := by
    ext y
    simp [emptyIn,row,Finset.filter_eq_empty_iff]
  rw [rows] at bound
  exact ⟨v,ord ▸ bound⟩
theorem of_support_order [Fintype I] (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (support : ∀ i, (R i).Nonempty → i∈s)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R univ v y).card = 0)).card ≤
      curve (Fintype.card K) (Fintype.card K) sizes := by
  obtain ⟨v,bound⟩ := of_size_order R s sizes order
  have same (y : K) : row R univ v y = row R s v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hy => ⟨support i ⟨y-v i,hy⟩,hy⟩, And.right⟩
  exact ⟨v,by simpa only [same] using bound⟩
end ToroidalSide35Empty
end
section
namespace ToroidalSide57Strong
open Finset ToroidalSide35Empty
abbrev State := List ℕ
def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f
def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)
def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (57*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))
def permitted (p t : ℕ) : Prop := t ≤ 8 ∧ p+2*t ≤ 20 ∧ (t=0 → p ≤ 19)
instance (p t : ℕ) : Decidable (permitted p t) := by unfold permitted; infer_instance
def terminal (u : State) : Bool :=
  decide (permitted (u.getD 2 0) (u.getD 3 0))
def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=4 → h.sum=a →
      (∀j<4,h.getD j 0 ≤ u.getD j 0) → score 3 a u h w ≤ 0 →
        h.getD 3 0=0 ∧ Wins rest (next 3 u h)
theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]
theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm
end ToroidalSide57Strong
end
section
namespace ToroidalSide40Reshift
open Finset ToroidalSmallColumns
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
def hits (E A : Finset K) (t : K) : ℕ := (E.filter (fun y => y-t∈A)).card
theorem sum_hits (E A : Finset K) : (∑ t : K, hits E A t)=E.card*A.card := by
  classical
  have visits (y : K) : (∑ t : K, if y-t∈A then (1:ℕ) else 0)=A.card := by
    change (∑ t : K, (fun x : K => if x∈A then (1:ℕ) else 0) ((Equiv.subLeft y) t))=_
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∈A then (1:ℕ) else 0),←Finset.card_filter]
    simp
  simp only [hits,card_filter]
  rw [sum_comm]
  simp_rw [visits]
  simp
theorem choose_score (A E M : Finset K) (b : ℕ) :
    ∃ t : K, A.card*E.card + (Fintype.card K)*b*hits M A t ≤
      (Fintype.card K)*hits E A t + A.card*b*M.card := by
  classical
  by_contra! all
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset K)) univ_nonempty (fun t _ => all t)
  simp only [sum_add_distrib,←mul_sum,sum_hits,sum_const,card_univ,nsmul_eq_mul] at strict
  simp only [Nat.cast_id] at strict
  exact (Nat.lt_irrefl _) (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm] using strict)
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card
theorem row_update (A : K → Finset K) (v : K → K) (c t y : K) :
    (row A univ (Function.update v c t) y).card =
      base A v c y + if y-t∈A c then 1 else 0 := by
  classical
  let R := (row A univ v y).erase c
  have other (d : K) (ne : d≠c) :
      d∈row A univ (Function.update v c t) y ↔ d∈R := by
    simp [R,row,ne]
  have self : c∈row A univ (Function.update v c t) y ↔ y-t∈A c := by simp [row]
  change _=R.card+_
  by_cases hit : y-t∈A c
  · have eq : row A univ (Function.update v c t) y = insert c R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [self,hit]
      · simp [dc,other d dc]
    rw [eq,card_insert_of_notMem (show c∉R by simp [R]),if_pos hit]
  · have eq : row A univ (Function.update v c t) y = R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [R,self,hit]
      · exact other d dc
    rw [eq,if_neg hit,Nat.add_zero]
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)
def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]
theorem succ_transition (load : K → ℕ) (A : Finset K) (t : K) (k : ℕ) :
    (level (added load A t) (k+1)).card + hits (level load (k+1)) A t =
      (level load (k+1)).card + hits (level load k) A t := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A
  · simp [added,hy,Nat.add_comm]
  · simp [added,hy]
theorem optimal_hits (A : K → Finset K) (v : K → K) (c t : K)
    (optimal : ∀ w : K → K,
      (level (fun y => (row A univ v y).card) 0).card ≤
      (level (fun y => (row A univ w y).card) 0).card) :
    hits (level (base A v c) 0) (A c) t ≤ hits (level (base A v c) 0) (A c) (v c) := by
  classical
  have newer (u : K) : (fun y => (row A univ (Function.update v c u) y).card) =
      added (base A v c) (A c) u := funext (row_update A v c u)
  have orig : (fun y => (row A univ v y).card)=added (base A v c) (A c) (v c) := by
    simpa using newer (v c)
  have opt := optimal (Function.update v c t)
  rw [orig,newer] at opt
  have e := zero_transition (base A v c) (A c) t
  have f := zero_transition (base A v c) (A c) (v c)
  omega
end ToroidalSide40Reshift
end
section
namespace ToroidalProfilePacking
open Finset ToroidalSmallColumns
private theorem sum_list {I : Type*} (s : Finset I) (f : I → ℕ) :
    (s.toList.map f).sum = ∑ i∈s, f i :=
  (Multiset.sum_map_toList s.val f).trans (Finset.sum_map_val s f)
private theorem excess {n : ℕ} (t : Fin n → ℕ) (mass : (∑ i,t i) = n) :
    (∑ y ∈ univ.filter (fun i => 2 ≤ t i), (t y-1)) = (univ.filter (fun i => t i=0)).card := by
  have each (i : Fin n) :
      (if 2 ≤ t i then t i-1 else 0) + 1 = t i+(if t i=0 then 1 else 0) := by
    split <;> split <;> omega
  have counts := sum_congr (s₁:=(univ : Finset (Fin n))) rfl (fun i _ => each i)
  rw [sum_filter,card_filter]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mass] at counts
  norm_cast at counts
  omega
theorem columns {n : ℕ} (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card) :
    let s := univ.filter (fun i => (A i).Nonempty)
    let cols := s.toList.map (fun i => (A i).card)
    cols.sum = n ∧ ∀ k∈cols, 2 ≤ k := by
  classical
  let s := univ.filter (fun i => (A i).Nonempty)
  let cols := s.toList.map (fun i => (A i).card)
  have sum : cols.sum=n := by
    rw [show cols.sum = ∑ i ∈ s, (A i).card from sum_list _ _]
    simp only [s,sum_filter]
    convert total using 1
    apply sum_congr rfl
    intro i _
    by_cases nonempty : (A i).Nonempty
    · simp [nonempty]
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  have two : ∀ k∈cols, 2 ≤ k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact paired i (mem_filter.mp (Finset.mem_toList.mp hi)).2
  exact ⟨sum,two⟩
theorem summarize {n : ℕ} (t : Fin n → ℕ) (mt : (∑ y,t y) = n) :
    let active := univ.filter (fun y => 2 ≤ t y)
    ∃ sizes : List ℕ, sizes.Perm (active.toList.map t) ∧ (∀ k∈sizes, 2 ≤ k) ∧
      sizes.Pairwise (·≥·) ∧ (sizes.map (·-1)).sum = (univ.filter (fun i => t i=0)).card := by
  classical
  let E := (univ.filter (fun i => t i=0)).card
  let active := univ.filter (fun y => 2 ≤ t y)
  let original := active.toList.map t
  let sizes := original.mergeSort (fun a b => decide (a ≥ b))
  have sorted : sizes.Pairwise (·≥·) := List.pairwise_mergeSort' (·≥·) original
  have reord : sizes.Perm original := List.mergeSort_perm _ _
  have sp (k : ℕ) (hk : k ∈ sizes) : 2 ≤ k := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (reord.mem_iff.mp hk)
    exact (mem_filter.mp (Finset.mem_toList.mp hi)).2
  have ce : (sizes.map (·-1)).sum=E := by
    calc
      _ = (original.map (·-1)).sum := (reord.map (·-1)).sum_eq
      _ = (active.toList.map (fun i => t i-1)).sum := by simp [original,List.map_map,Function.comp_def]
      _ = ∑ i∈active, (t i-1) := sum_list _ _
      _ = E := excess t mt
  exact ⟨sizes,reord,sp,sorted,ce⟩
theorem arrange {n emptyLimit supportLimit : ℕ} [NeZero n]
    (safe : List ℕ → Prop) (exceptional : List (List ℕ))
    (chooseOrder : ∀ cols : List ℕ, cols.sum = n → (∀ k∈cols, 2 ≤ k) →
      ∃ o : List ℕ, o.Perm cols ∧ ToroidalSide35Empty.curve n n o ≤ emptyLimit ∧
      (ToroidalSide35Empty.curve n n o = emptyLimit → o.length ≤ supportLimit))
    (classify : ∀ sizes : List ℕ, (∀ k∈sizes, 2 ≤ k) → sizes.Pairwise (·≥·) →
      (sizes.map (·-1)).sum ≤ emptyLimit →
      safe sizes ∨ ((sizes.map (·-1)).sum=emptyLimit ∧ sizes ∈ exceptional))
    (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card) :
    ∃ v : Fin n → Fin n, ∃ sizes : List ℕ,
      let R := row A univ v
      let active := univ.filter (fun y => 2 ≤ (R y).card)
      sizes.Perm (active.toList.map (fun y => (R y).card)) ∧
      (safe sizes ∨ (sizes ∈ exceptional ∧
        ∃ C : Finset (Fin n), C.card ≤ supportLimit ∧ ∀ y, R y ⊆ C)) := by
  classical
  let s := univ.filter (fun i => (A i).Nonempty)
  let cols := s.toList.map (fun i => (A i).card)
  obtain ⟨sum,two⟩ := columns A total paired
  obtain ⟨ordered,perm,low,few⟩ := chooseOrder cols sum two
  obtain ⟨v,h⟩ := ToroidalSide35Empty.of_support_order A s ordered
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) perm
  let R := row A univ v
  let t (y) := (R y).card
  let E := (univ.filter (fun y => t y=0)).card
  have small : E ≤ ToroidalSide35Empty.curve n n ordered := by simpa [E,t,R] using h
  have mt : (∑ y,t y) = n := (row_sum A univ v).trans total
  obtain ⟨sizes,reord,sp,sorted,ce⟩ := summarize t mt
  refine ⟨v,sizes,reord,?_⟩
  rcases classify sizes sp sorted (by omega : (sizes.map (·-1)).sum ≤ emptyLimit) with ok | ⟨critical,ex⟩
  · exact Or.inl ok
  · have short := few (by omega)
    have equal := perm.length_eq
    have sc : s.card ≤ supportLimit := by simpa [cols] using (equal ▸ short : cols.length ≤ supportLimit)
    refine Or.inr ⟨ex,s,sc,?_⟩
    intro y i hi
    exact mem_filter.mpr ⟨mem_univ i,⟨_,(mem_filter.mp hi).2⟩⟩
end ToroidalProfilePacking
end
section
namespace ToroidalSide40Incidence
open Finset ToroidalSmallColumns ToroidalSide40Reshift
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
def load (A : K → Finset K) (v : K → K) (y : K) := (row A univ v y).card
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card
theorem original_hits (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    hits (level (base A v c) k) (A c) (v c) = inc A v c (k+1) := by
  classical
  apply congrArg Finset.card
  ext y
  simp only [level,mem_filter,mem_univ,true_and]
  have mark : c∈row A univ v y ↔ y-v c∈A c := by simp [row]
  by_cases yes : c∈row A univ v y
  · have drop := card_erase_of_mem yes
    have pos := card_pos.mpr ⟨c,yes⟩
    simp only [yes,mark.mp yes,and_true,base,load,drop]
    omega
  · have absent : y-v c∉A c := fun h => yes (mark.mpr h)
    simp [yes,absent]
theorem inc_zero (A : K → Finset K) (v : K → K) (c : K) : inc A v c 0=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have z := (mem_filter.mp (mem_filter.mp hy).1).2
  have pos := card_pos.mpr ⟨c,(mem_filter.mp hy).2⟩
  change (row A univ v y).card=0 at z
  omega
theorem inc_le (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    inc A v c k ≤ (level (load A v) k).card := card_filter_le _ _
theorem base_count (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    (level (base A v c) k).card=(level (load A v) k).card-inc A v c k+inc A v c (k+1) := by
  have orig : load A v=added (base A v c) (A c) (v c) := by
    funext y
    simpa [load,added] using row_update A v c (v c) y
  cases k with
  | zero =>
    have h := zero_transition (base A v c) (A c) (v c)
    rw [←orig,original_hits] at h
    rw [inc_zero]
    omega
  | succ k =>
    have h := succ_transition (base A v c) (A c) (v c) k
    rw [←orig,original_hits,original_hits] at h
    have le := inc_le A v c (k+1)
    omega
theorem hits_levels (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K) :
    (∑ k∈I, hits (level r k) A t)=hits (univ.filter (fun y => r y∈I)) A t := by
  classical
  let Q := univ.filter (fun y : K => y-t∈A)
  have by_level (k : ℕ) : hits (level r k) A t=(Q.filter (fun y => r y=k)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,level,and_comm]
  have by_set : hits (univ.filter (fun y => r y∈I)) A t=(Q.filter (fun y => r y∈I)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,and_comm]
  simp_rw [by_level]
  rw [by_set,sum_card_fiberwise_eq_card_filter]
omit [AddCommGroup K] [DecidableEq K] in
theorem card_levels (r : K → ℕ) (I : Finset ℕ) :
    (∑ k∈I,(level r k).card)=(univ.filter (fun y => r y∈I)).card := by
  apply sum_card_fiberwise_eq_card_filter
theorem hits_total (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K)
    (cover : ∀ y, r y∈I) : (∑ k∈I, hits (level r k) A t)=A.card := by
  rw [hits_levels,filter_true_of_mem (fun y _ => cover y)]
  change (univ.filter (fun y => y-t∈A)).card=A.card
  have eq : univ.filter (fun y => y-t∈A)=A.map (Equiv.addRight t).toEmbedding := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_map,Equiv.toEmbedding_apply]
      change y-t∈A ↔ ∃x∈A,x+t=y
      constructor
      · intro h; exact ⟨y-t,h,sub_add_cancel y t⟩
      · rintro ⟨x,h,rfl⟩; simpa using h
  simp [eq]
theorem column_sum (A : K → Finset K) (v : K → K) (C : Finset K)
    (inside : ∀ y, row A univ v y ⊆ C) (k : ℕ) :
    (∑ c∈C, inc A v c k)=k*(level (load A v) k).card := by
  classical
  unfold inc
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ y∈level (load A v) k, k := by
      apply sum_congr rfl
      intro y hy
      rw [←card_filter]
      have eq : C.filter (fun c => c∈row A univ v y) = row A univ v y := by
        ext c
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside y h,h⟩⟩
      rw [eq]
      exact (mem_filter.mp hy).2
    _ = _ := by simp [Nat.mul_comm]
theorem singleton_capacity (A : K → Finset K) (v : K → K) (c : K)
    (opt : ∀ w : K → K, (level (load A v) 0).card ≤ (level (load A w) 0).card) :
    (A c).card*(level (load A v) 0).card ≤
      (Fintype.card K - (A c).card)*inc A v c 1 := by
  classical
  let E := level (base A v c) 0
  let s := (A c).card
  let f := (level (load A v) 0).card
  let u := inc A v c 1
  have cap : s ≤ Fintype.card K := card_le_univ _
  have es : E.card=f+u := by simpa [E,f,u,inc_zero] using base_count A v c 0
  have at_old : hits E (A c) (v c)=u := original_hits A v c 0
  have each (t : K) : hits E (A c) t ≤ u := (optimal_hits A v c t opt).trans at_old.le
  have b : (∑ t : K,hits E (A c) t)≤∑ _t : K,u := sum_le_sum (fun t _ => each t)
  rw [sum_hits,es] at b
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b
  change (f+u)*s ≤ Fintype.card K*u at b
  change s*f≤(Fintype.card K-s)*u
  have eq := Nat.sub_add_cancel cap
  have prod := congrArg (fun x => x*u) eq
  simp only [Nat.add_mul] at prod
  nlinarith only [b,prod]
end ToroidalSide40Incidence
end
section
namespace ToroidalSide57Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 57
def hist (d : ℕ) (r : K → ℕ) := tab d (fun j => (level r j).card)
def hitvec (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) := tab d (fun j => hits (level r j) A z)
theorem hist_at (d : ℕ) (r : K → ℕ) {k : ℕ} (klt : k < d+1) :
    (hist d r).getD k 0=(level r k).card := tab_at d _ klt
theorem hit_at (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) {k : ℕ} (klt : k < d+1) :
    (hitvec d r A z).getD k 0=hits (level r k) A z := tab_at d _ klt
theorem choose_offset (d : ℕ) (r : K → ℕ) (A : Finset K) (w : List ℤ) :
    ∃ z : K, score d A.card (hist d r) (hitvec d r A z) w ≤ 0 := by
  classical
  have centered : (∑ z : K, score d A.card (hist d r) (hitvec d r A z) w)=0 := by
    unfold score
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    have klt := mem_range.mp hk
    simp_rw [hist_at d r klt,hit_at d r A _ klt]
    have m : (∑ z : K, (hits (level r k) A z : ℤ)) =
        ((level r k).card : ℤ)*A.card := by exact_mod_cast sum_hits (level r k) A
    rw [←mul_sum,sum_sub_distrib,←mul_sum,m]
    simp [K,mul_comm]
  by_contra! pos
  have strict := sum_pos (s:=(univ : Finset K)) (fun z _ => pos z) univ_nonempty
  rw [centered] at strict
  exact lt_irrefl _ strict
theorem physical_hits (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K)
    (cap : ∀ y, r y ≤ d) : (hitvec d r A z).length=d+1 ∧ (hitvec d r A z).sum=A.card ∧
        ∀ j < d+1, (hitvec d r A z).getD j 0≤(hist d r).getD j 0 := by
  refine ⟨by simp [hitvec,tab],?_,?_⟩
  · rw [hitvec,tab_total]
    exact hits_total r (range (d+1)) A z (fun y => mem_range.mpr (Nat.lt_succ_of_le (cap y)))
  · intro j hj
    rw [hit_at d r A z hj,hist_at d r hj]
    exact card_filter_le _ _
theorem zero_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    (level (added r A z) 0).card = (hist d r).getD 0 0-(hitvec d r A z).getD 0 0 := by
  rw [hist_at d r (Nat.zero_lt_succ _),hit_at d r A z (Nat.zero_lt_succ _)]
  have t := zero_transition r A z
  omega
theorem hist_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    hist d (added r A z)=next d (hist d r) (hitvec d r A z) := by
  unfold hist next tab
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  change (level (added r A z) k).card=(hist d r).getD k 0-(hitvec d r A z).getD k 0+
    (if k=0 then 0 else (hitvec d r A z).getD (k-1) 0)
  cases k with
  | zero => simpa using zero_after d r A z
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [hist_at d r lt,hit_at d r A z lt,hit_at d r A z (show j < d+1 by omega)]
    have ht := succ_transition r A z j
    have hb : hits (level r (j+1)) A z ≤ (level r (j+1)).card := card_filter_le _ _
    omega
theorem cap_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) (cap : ∀y,r y ≤ d)
    (noTop : (hitvec d r A z).getD d 0=0) : ∀y, added r A z y ≤ d := by
  rw [hit_at d r A z (Nat.lt_succ_self d)] at noTop
  have vac : (level r d).filter (fun y => y-z∈A)=∅ := card_eq_zero.mp noTop
  intro y
  have hy := cap y
  by_cases hit : y-z∈A
  · have ne : r y≠d := by
      intro eq
      have mem : y∈(level r d).filter (fun x => x-z∈A) := mem_filter.mpr ⟨by simp [level,eq],hit⟩
      simp [vac] at mem
    simp [added,hit]
    omega
  · simpa [added,hit] using hy
end ToroidalSide57Strong
end
section
namespace ToroidalSide57Strong
open Finset ToroidalSmallColumns ToroidalSide35Empty ToroidalSide40Reshift ToroidalSide40Incidence
def finish (R : K → Finset K) (r : K → ℕ) (cols : List K) (v : K → K) (y : K) : ℕ :=
  r y + (row R cols.toFinset v y).card
theorem finish_cons (R : K → Finset K) (r : K → ℕ) (i : K) (z : K) (tail : List K)
    (fresh : i∉tail) (v : K → K) :
    finish R r (i::tail) (Function.update v i z) = finish R (added r (R i) z) tail v := by
  funext y
  have ne : i∉tail.toFinset := by simpa using fresh
  have unchanged : row R tail.toFinset (Function.update v i z) y = row R tail.toFinset v y := by
    apply filter_congr
    intro j hj
    have ji : j≠i := fun e => ne (e ▸ hj)
    simp [Function.update_of_ne ji]
  unfold finish
  rw [List.toFinset_cons]
  change r y + ((insert i tail.toFinset).filter (fun j => y-(Function.update v i z) j∈R j)).card = _
  rw [filter_insert]
  by_cases hit : y-z∈R i
  · simp only [Function.update_self,hit,if_true]
    change r y + (insert i (row R tail.toFinset (Function.update v i z) y)).card = _
    have off : i∉row R tail.toFinset v y := fun hi => ne (mem_filter.mp hi).1
    rw [unchanged,card_insert_of_notMem off]
    simp [added,hit,Nat.add_assoc,Nat.add_comm]
  · simp only [Function.update_self,hit,if_false]
    change r y + (row R tail.toFinset (Function.update v i z) y).card = _
    rw [unchanged]
    simp [added,hit]
def Reached (r : K→ℕ) : Prop := (∀y,r y ≤ 3) ∧ terminal (hist 3 r)=true
theorem follow (R : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (r : K→ℕ) (cap : ∀y,r y ≤ 3)
    (win : Wins (cols.map (fun i=>(R i).card)) (hist 3 r)) :
    ∃v : K→K, Reached (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    have final : finish R r [] (fun _=>0)=r := by funext y; simp [finish,row]
    refine ⟨fun _=>0,?_⟩
    rw [final]
    exact ⟨cap,win⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨w,step⟩ := win
    obtain ⟨z,hz⟩ := choose_offset 3 r (R i) w
    obtain ⟨len,total,box⟩ := physical_hits 3 r (R i) z cap
    obtain ⟨noTop,cont⟩ := step _ len total box hz
    rw [←hist_after 3 r (R i) z] at cont
    obtain ⟨v,h⟩ := ih rest _ (cap_after 3 r (R i) z cap noTop) cont
    exact ⟨Function.update v i z,by rw [finish_cons R r i z tail fresh v]; exact h⟩
theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 57 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]
theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [57,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[57,0,0,0] := hist_initial 3
  rw [←initial] at win
  obtain ⟨v,good⟩ := follow A cols nd _ (fun _=> Nat.zero_le _) win
  have same : finish A (fun _ => 0) cols v = load A v := by
    funext y
    have eq : row A cols.toFinset v y=row A univ v y := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h=>⟨cover i ⟨y-v i,h⟩,h⟩⟩
    simp [finish,eq,load]
  exact ⟨v,same ▸ good⟩
theorem play_order (A : K→Finset K) (support : Finset K)
    (cover : ∀i,(A i).Nonempty → i∈support) (sizes : List ℕ)
    (order : sizes.Perm (support.toList.map (fun i=>(A i).card)))
    (win : Wins sizes [57,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)
end ToroidalSide57Strong
end
section
namespace ToroidalSide57Merge
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
private theorem sum_pair {T : Type*} [AddCommMonoid T] (f g:K→T) (i j:K) (ij:i≠j)
    (other:∀k,k≠i→k≠j→f k=g k) (pair:f i+f j=g i+g j) :
    ∑k,f k=∑k,g k := by
  let S:Finset K:=(univ.erase i).erase j
  have jm:j∈univ.erase i:=mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have agree:(∑k∈S,f k)=∑k∈S,g k:=by
    apply sum_congr rfl
    intro k hk
    exact other k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  have hf:=sum_erase_add univ f (mem_univ i)
  have hg:=sum_erase_add univ g (mem_univ i)
  have hfj:=sum_erase_add (univ.erase i) f jm
  have hgj:=sum_erase_add (univ.erase i) g jm
  change (∑k∈S,f k)+f j=_ at hfj
  change (∑k∈S,g k)+g j=_ at hgj
  rw [←hf,←hg,←hfj,←hgj,agree,add_assoc,add_assoc,add_comm (f j),add_comm (g j),pair]
private theorem shift_mem (A:Finset K) (z y:K) :
    y∈A.map (Equiv.addRight z).toEmbedding ↔ y-z∈A := by
  constructor
  · rintro h
    obtain ⟨x,hx,eq⟩:=mem_map.mp h
    change x+z=y at eq
    simpa [←eq] using hx
  · intro h
    exact mem_map.mpr ⟨y-z,h,by simp⟩
def support (A:K→Finset K) : Finset K := univ.filter (fun k=>(A k).Nonempty)
noncomputable def pops (A:K→Finset K) := (support A).toList.map (fun k=>(A k).card)
theorem take_one (C:Finset K) (i:K) (hi:i∈C) (f:K→ℕ) :
    (f i::(C.erase i).toList.map f).Perm (C.toList.map f) := by
  have nd : (i::(C.erase i).toList).Nodup := List.nodup_cons.mpr ⟨by simp,(C.erase i).nodup_toList⟩
  have perm : (i::(C.erase i).toList).Perm C.toList := by
    apply List.perm_of_nodup_nodup_toFinset_eq nd C.nodup_toList
    simpa only [List.toFinset_cons,Finset.toList_toFinset] using insert_erase hi
  exact perm.map f
theorem merge_pair (A:K→Finset K) (i j:K) (ij:i≠j) (hi:(A i).Nonempty) (hj:(A j).Nonempty)
    (space:(A i).card*(A j).card < Fintype.card K) :
    ∃B:K→Finset K, (∑k,(B k).card)=(∑k,(A k).card) ∧
      (univ.filter (fun k=>(B k).Nonempty)).card<(univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2≤(A i).card→(∀u,(A u).Nonempty→2≤(A u).card)→2≤(B k).card) ∧
      (∀v:K→K,∃w:K→K,load A w=load B v) ∧
      ∃s:List ℕ,(pops A).Perm ((A i).card::(A j).card::s) ∧ (pops B).Perm (((A i).card+(A j).card)::s) := by
  classical
  have free : ∃z:K,hits (A i) (A j) z=0 := by
    by_contra! bad
    have h:(∑z:K,1)≤∑z:K,hits (A i) (A j) z:=
      sum_le_sum (fun z _=> Nat.succ_le_of_lt (Nat.pos_of_ne_zero (bad z)))
    rw [sum_hits] at h
    exact (not_le_of_gt space) (by simpa using h)
  obtain ⟨z,hz⟩:=free
  let T:=(A j).map (Equiv.addRight z).toEmbedding
  have apart:Disjoint (A i) T:=by
    apply disjoint_left.mpr
    intro y hy hT
    have hit:y∈(A i).filter (fun y=> y-z∈A j):=mem_filter.mpr ⟨hy,(shift_mem (A j) z y).mp hT⟩
    have :=card_pos.mpr (show ((A i).filter (fun y=> y-z∈A j)).Nonempty from ⟨y,hit⟩)
    change ((A i).filter (fun y=> y-z∈A j)).card=0 at hz
    omega
  let U:=A i ∪ T
  have us:U.card=(A i).card+(A j).card:=by rw [show U.card=(A i).card+T.card from card_union_of_disjoint apart];simp [T]
  let B (k:K):=if k=i then U else if k=j then ∅ else A k
  have bi:B i=U:=by simp [B]
  have bj:B j=∅:=by simp [B,ij.symm]
  have eq (k:K) (ki:k≠i) (kj:k≠j) : B k=A k:=by simp [B,ki,kj]
  have un:U.Nonempty:=hi.mono (by exact subset_union_left)
  have sets:(univ.filter (fun k=>(B k).Nonempty))=(univ.filter (fun k=>(A k).Nonempty)).erase j:=by
    ext k
    by_cases ki:k=i
    · subst k;simp [bi,un,ij,hi]
    · by_cases kj:k=j
      · subst k;simp [bj]
      · simp [eq k ki kj,kj]
  refine ⟨B,sum_pair (fun k=>(B k).card) (fun k=>(A k).card) i j ij
    (fun k ki kj=> congrArg Finset.card (eq k ki kj)) (by simp [bi,bj,us]),?_,?_,?_,?_⟩
  · rw [sets]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ j,hj⟩)
  · intro k non size lower
    by_cases ki:k=i
    · subst k;rw [bi,us];omega
    · by_cases kj:k=j
      · subst k;simp [bj] at non
      · rw [eq k ki kj] at non ⊢;exact lower k non
  · intro v
    let w:=Function.update v j (z+v i)
    refine ⟨w,?_⟩
    funext y
    change (univ.filter (fun k=> y-w k∈A k)).card=(univ.filter (fun k=> y-v k∈B k)).card
    rw [card_filter,card_filter]
    apply sum_pair _ _ i j ij
    · intro k ki kj
      simp [w,Function.update_of_ne kj,eq k ki kj]
    · have hitT : y-v i∈T ↔ y-(z+v i)∈A j := by
        rw [show y-v i∈T ↔ y-v i-z∈A j from shift_mem (A j) z _]
        rw [sub_sub,add_comm (v i) z]
      by_cases xi:y-v i∈A i <;> by_cases xj:y-(z+v i)∈A j
      · exact (disjoint_left.mp apart xi (hitT.mpr xj)).elim
      all_goals simp [w,Function.update_of_ne ij,bi,bj,U,hitT,xi,xj]
  · let C:=support A
    let D:=(C.erase j).erase i
    have ic:i∈C:=mem_filter.mpr ⟨mem_univ _,hi⟩
    have jc:j∈C:=mem_filter.mpr ⟨mem_univ _,hj⟩
    have id':i∈C.erase j:=mem_erase.mpr ⟨ij,ic⟩
    let f:=fun k=>(A k).card
    let g:=fun k=>(B k).card
    refine ⟨D.toList.map f,?_,?_⟩
    · have h:=(take_one C j jc f).symm.trans ((take_one (C.erase j) i id' f).symm.cons (f j))
      exact h.trans (List.Perm.swap _ _ _)
    · have e:support B=C.erase j:=sets
      change ((support B).toList.map g).Perm ((f i+f j)::D.toList.map f)
      rw [e]
      have agree:D.toList.map g=D.toList.map f:=by
        apply List.map_congr_left
        intro k hk
        have ki:=mem_erase.mp (show k∈(C.erase j).erase i from mem_toList.mp hk)
        exact congrArg Finset.card (eq k ki.1 (mem_erase.mp ki.2).1)
      have known:g i=f i+f j:=by simp [g,f,bi,us]
      simpa only [D,←agree,←known] using (take_one (C.erase j) i id' g).symm
end ToroidalSide57Merge
end
section
namespace ToroidalSide57Pin
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide57Strong
open ToroidalSide57Merge
def Different (A:K→Finset K) (v:K→K) := ∃y:K,∃i∈row A univ v y,∃j∈row A univ v y,i.val%19≠j.val%19
theorem anchors (A:K→Finset K) (a:ℕ) (large:4≤(pops A).count a) :
    ∃i∈support A,∃j∈support A,(A i).card=a ∧ (A j).card=a ∧ i.val%19≠j.val%19 := by
  classical
  let C:=support A
  let S:=C.filter (fun k=>(A k).card=a)
  have count:S.card=(pops A).count a:=by
    rw [←show ((C.toList.toFinset.filter (fun k=>(A k).card=a)).card)=S.card by simp [S],
      C.nodup_toList.card_eq_countP]
    simp [pops,C,List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]
  obtain ⟨i,hi⟩:=card_pos.mp (show 0 < S.card by omega)
  have bound : ∀i:K,(univ.filter (fun j:K=> j.val%19=i.val%19)).card=3 := by decide +kernel
  by_contra! bad
  have sub:S⊆univ.filter (fun j:K=> j.val%19=i.val%19):=by
    intro j hj
    apply mem_filter.mpr
    obtain ⟨im,isize⟩:=mem_filter.mp hi
    obtain ⟨jm,jsize⟩:=mem_filter.mp hj
    exact ⟨mem_univ _,(bad i im j jm isize jsize).symm⟩
  have lim:=card_le_card sub
  rw [bound] at lim
  omega
theorem choose_overlap (B D:Finset K) (a:ℕ) (bs:B.card=a) (ds:D.card=a) :
    ∃z:K,hits B D z ≤ a*a/57 := by
  by_contra! all
  have e:(∑_z:K,(a*a/57+1))≤∑z:K,hits B D z:=sum_le_sum (fun z _=> all z)
  rw [sum_hits,bs,ds] at e
  have e':57*(a*a/57+1) ≤ a*a:=by simpa [Nat.mul_comm] using e
  omega
theorem initial (B D:Finset K) (z:K) (a:ℕ) (bs:B.card=a) (ds:D.card=a) :
    let c:=hits B D z
    let r:=added (added (fun _=>0) B 0) D z
    (∀y,r y ≤ 3) ∧ hist 3 r=[57-(2*a-c),2*a-2*c,c,0] := by
  classical
  let E := D.map (Equiv.addRight z).toEmbedding
  let U := B∪E
  let I := B∩E
  have es : E.card=a := by simp [E,ds]
  have total : U.card+I.card=2*a := by
    change (B∪E).card+(B∩E).card=2*a
    rw [card_union_add_card_inter,bs,es];omega
  have sub : I⊆U := fun _ h=> mem_union_left _ (mem_inter.mp h).1
  have eqE (y : K) : y-z∈D ↔ y∈E := by
    constructor
    · intro h;exact mem_map.mpr ⟨y-z,h,by simp⟩
    · intro h;obtain ⟨x,hx,eq⟩:=mem_map.mp h
      change x+z=y at eq
      simpa [←eq] using hx
  let q (y : K) := (if y∈B then 1 else 0)+(if y∈E then 1 else 0)
  have same : added (added (fun _=>0) B 0) D z=q := by
    funext y
    by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [added,q,eqE,hb,he]
  have z0 : level q 0=Uᶜ := by
    ext y;by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [level,q,U,hb,he]
  have z1 : level q 1=U\I := by
    ext y;by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [level,q,U,I,hb,he]
  have z2 : level q 2=I := by
    ext y;by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [level,q,I,hb,he]
  have z3 : level q 3=∅ := by
    ext y;by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [level,q,hb,he]
  dsimp only
  rw [same]
  constructor
  · intro y;by_cases hb : y∈B <;> by_cases he : y∈E <;> simp [q,hb,he]
  · have ih:I.card=hits B D z:=by
      unfold hits
      apply congrArg Finset.card
      ext y
      simp only [I,mem_inter,mem_filter,eqE]
    change [(level q 0).card,(level q 1).card,(level q 2).card,(level q 3).card]=_
    rw [z0,z1,z2,z3,card_compl,card_sdiff_of_subset sub,card_empty]
    change [57-U.card,U.card-I.card,I.card,0]=_
    have si:=card_le_card sub
    have x0:57-U.card=57-(2*a-hits B D z):=by omega
    have x1:U.card-I.card=2*a-2*hits B D z:=by omega
    rw [x0,x1,ih]
end ToroidalSide57Pin
end
section
namespace ToroidalSide57WideStrong
open Finset ToroidalSide35Empty
abbrev State := List ℕ
def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f
def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)
def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (57*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))
def permitted (p t : ℕ) : Prop := t ≤ 8 ∧ p+2*t ≤ 20
instance (p t : ℕ) : Decidable (permitted p t) := by unfold permitted; infer_instance
def terminal (u : State) : Bool :=
  decide (permitted (u.getD 2 0) (u.getD 3 0))
def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=4 → h.sum=a →
      (∀j<4,h.getD j 0 ≤ u.getD j 0) → score 3 a u h w ≤ 0 →
        h.getD 3 0=0 ∧ Wins rest (next 3 u h)
theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]
theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm
end ToroidalSide57WideStrong
end
section
namespace ToroidalSide57WideStrong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 57
def hist (d : ℕ) (r : K → ℕ) := tab d (fun j => (level r j).card)
def hitvec (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) := tab d (fun j => hits (level r j) A z)
theorem hist_at (d : ℕ) (r : K → ℕ) {k : ℕ} (klt : k < d+1) :
    (hist d r).getD k 0=(level r k).card := tab_at d _ klt
theorem hit_at (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) {k : ℕ} (klt : k < d+1) :
    (hitvec d r A z).getD k 0=hits (level r k) A z := tab_at d _ klt
theorem choose_offset (d : ℕ) (r : K → ℕ) (A : Finset K) (w : List ℤ) :
    ∃ z : K, score d A.card (hist d r) (hitvec d r A z) w ≤ 0 := by
  classical
  have centered : (∑ z : K, score d A.card (hist d r) (hitvec d r A z) w)=0 := by
    unfold score
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    have klt := mem_range.mp hk
    simp_rw [hist_at d r klt,hit_at d r A _ klt]
    have m : (∑ z : K, (hits (level r k) A z : ℤ)) =
        ((level r k).card : ℤ)*A.card := by exact_mod_cast sum_hits (level r k) A
    rw [←mul_sum,sum_sub_distrib,←mul_sum,m]
    simp [K,mul_comm]
  by_contra! pos
  have strict := sum_pos (s:=(univ : Finset K)) (fun z _ => pos z) univ_nonempty
  rw [centered] at strict
  exact lt_irrefl _ strict
theorem physical_hits (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K)
    (cap : ∀ y, r y ≤ d) : (hitvec d r A z).length=d+1 ∧ (hitvec d r A z).sum=A.card ∧
        ∀ j < d+1, (hitvec d r A z).getD j 0≤(hist d r).getD j 0 := by
  refine ⟨by simp [hitvec,tab],?_,?_⟩
  · rw [hitvec,tab_total]
    exact hits_total r (range (d+1)) A z (fun y => mem_range.mpr (Nat.lt_succ_of_le (cap y)))
  · intro j hj
    rw [hit_at d r A z hj,hist_at d r hj]
    exact card_filter_le _ _
theorem zero_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    (level (added r A z) 0).card = (hist d r).getD 0 0-(hitvec d r A z).getD 0 0 := by
  rw [hist_at d r (Nat.zero_lt_succ _),hit_at d r A z (Nat.zero_lt_succ _)]
  have t := zero_transition r A z
  omega
theorem hist_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) :
    hist d (added r A z)=next d (hist d r) (hitvec d r A z) := by
  unfold hist next tab
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  change (level (added r A z) k).card=(hist d r).getD k 0-(hitvec d r A z).getD k 0+
    (if k=0 then 0 else (hitvec d r A z).getD (k-1) 0)
  cases k with
  | zero => simpa using zero_after d r A z
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    rw [hist_at d r lt,hit_at d r A z lt,hit_at d r A z (show j < d+1 by omega)]
    have ht := succ_transition r A z j
    have hb : hits (level r (j+1)) A z ≤ (level r (j+1)).card := card_filter_le _ _
    omega
theorem cap_after (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) (cap : ∀y,r y ≤ d)
    (noTop : (hitvec d r A z).getD d 0=0) : ∀y, added r A z y ≤ d := by
  rw [hit_at d r A z (Nat.lt_succ_self d)] at noTop
  have vac : (level r d).filter (fun y => y-z∈A)=∅ := card_eq_zero.mp noTop
  intro y
  have hy := cap y
  by_cases hit : y-z∈A
  · have ne : r y≠d := by
      intro eq
      have mem : y∈(level r d).filter (fun x => x-z∈A) := mem_filter.mpr ⟨by simp [level,eq],hit⟩
      simp [vac] at mem
    simp [added,hit]
    omega
  · simpa [added,hit] using hy
end ToroidalSide57WideStrong
end
section
namespace ToroidalSide57WideStrong
open Finset ToroidalSmallColumns ToroidalSide35Empty ToroidalSide40Reshift ToroidalSide40Incidence
def finish (R : K → Finset K) (r : K → ℕ) (cols : List K) (v : K → K) (y : K) : ℕ :=
  r y + (row R cols.toFinset v y).card
theorem finish_cons (R : K → Finset K) (r : K → ℕ) (i : K) (z : K) (tail : List K)
    (fresh : i∉tail) (v : K → K) :
    finish R r (i::tail) (Function.update v i z) = finish R (added r (R i) z) tail v := by
  funext y
  have ne : i∉tail.toFinset := by simpa using fresh
  have unchanged : row R tail.toFinset (Function.update v i z) y = row R tail.toFinset v y := by
    apply filter_congr
    intro j hj
    have ji : j≠i := fun e => ne (e ▸ hj)
    simp [Function.update_of_ne ji]
  unfold finish
  rw [List.toFinset_cons]
  change r y + ((insert i tail.toFinset).filter (fun j => y-(Function.update v i z) j∈R j)).card = _
  rw [filter_insert]
  by_cases hit : y-z∈R i
  · simp only [Function.update_self,hit,if_true]
    change r y + (insert i (row R tail.toFinset (Function.update v i z) y)).card = _
    have off : i∉row R tail.toFinset v y := fun hi => ne (mem_filter.mp hi).1
    rw [unchanged,card_insert_of_notMem off]
    simp [added,hit,Nat.add_assoc,Nat.add_comm]
  · simp only [Function.update_self,hit,if_false]
    change r y + (row R tail.toFinset (Function.update v i z) y).card = _
    rw [unchanged]
    simp [added,hit]
def Reached (r : K→ℕ) : Prop := (∀y,r y ≤ 3) ∧ terminal (hist 3 r)=true
theorem follow (R : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (r : K→ℕ) (cap : ∀y,r y ≤ 3)
    (win : Wins (cols.map (fun i=>(R i).card)) (hist 3 r)) :
    ∃v : K→K, Reached (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    have final : finish R r [] (fun _=>0)=r := by funext y; simp [finish,row]
    refine ⟨fun _=>0,?_⟩
    rw [final]
    exact ⟨cap,win⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨w,step⟩ := win
    obtain ⟨z,hz⟩ := choose_offset 3 r (R i) w
    obtain ⟨len,total,box⟩ := physical_hits 3 r (R i) z cap
    obtain ⟨noTop,cont⟩ := step _ len total box hz
    rw [←hist_after 3 r (R i) z] at cont
    obtain ⟨v,h⟩ := ih rest _ (cap_after 3 r (R i) z cap noTop) cont
    exact ⟨Function.update v i z,by rw [finish_cons R r i z tail fresh v]; exact h⟩
theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 57 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]
theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [57,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[57,0,0,0] := hist_initial 3
  rw [←initial] at win
  obtain ⟨v,good⟩ := follow A cols nd _ (fun _=> Nat.zero_le _) win
  have same : finish A (fun _ => 0) cols v = load A v := by
    funext y
    have eq : row A cols.toFinset v y=row A univ v y := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h=>⟨cover i ⟨y-v i,h⟩,h⟩⟩
    simp [finish,eq,load]
  exact ⟨v,same ▸ good⟩
theorem play_order (A : K→Finset K) (support : Finset K)
    (cover : ∀i,(A i).Nonempty → i∈support) (sizes : List ℕ)
    (order : sizes.Perm (support.toList.map (fun i=>(A i).card)))
    (win : Wins sizes [57,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)
end ToroidalSide57WideStrong
end
section
namespace ToroidalSide57Pin
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide57Merge
abbrev V:=Fin 57
private theorem restore (A:V→Finset V) (i j z:V) (ij:i≠j) (C:Finset V)
    (hi:i∈C) (hj:j∈C) (cover:∀k,(A k).Nonempty→k∈C)
    (tail:List V) (perm:tail.Perm ((C.erase i).erase j).toList) (v:V→V) :
    let full:=Function.update (Function.update v j z) i 0
    ToroidalSide57Strong.finish A (added (added (fun _=>0) (A i) 0) (A j) z) tail v=load A full := by
  classical
  let F:=(C.erase i).erase j
  have nJ:j∉tail:=fun h=> by simpa using perm.mem_iff.mp h
  have nI:i∉tail:=fun h=> by simpa using perm.mem_iff.mp h
  have fresh:i∉j::tail:=by simp [ij,nI]
  let full:=Function.update (Function.update v j z) i 0
  have eq:=ToroidalSide57Strong.finish_cons A (fun _=>0) i 0 (j::tail) fresh (Function.update v j z)
  rw [ToroidalSide57Strong.finish_cons A _ j z tail nJ] at eq
  dsimp only
  rw [←eq]
  have all (k:V) (hk:(A k).Nonempty) : k∈i::j::tail:=by
    by_cases ki:k=i
    · simp [ki]
    by_cases kj:k=j
    · simp [kj]
    have m:k∈F:=mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,cover k hk⟩⟩
    simp [perm.mem_iff.mpr (mem_toList.mpr m)]
  funext y
  have same:row A (i::j::tail).toFinset full y=row A univ full y:=by
    ext k
    simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
    exact ⟨And.right,fun h=>⟨all k ⟨_,h⟩,h⟩⟩
  change 0+(row A (i::j::tail).toFinset full y).card=(row A univ full y).card
  rw [same,Nat.zero_add]
theorem play (A:V→Finset V) (i j z:V) (a:ℕ) (hi:i∈support A) (hj:j∈support A)
    (diff:i.val%19≠j.val%19) (sizeI:(A i).card=a) (sizeJ:(A j).card=a)
    (w:List ℕ) (ord:w.Perm ((((support A).erase i).erase j).toList.map (fun k=>(A k).card)))
    (win:ToroidalSide57Strong.Wins w [57-(2*a-hits (A i) (A j) z),2*a-2*hits (A i) (A j) z,hits (A i) (A j) z,0]) :
    ∃v,ToroidalSide57Strong.Reached (load A v) ∧ (0 < hits (A i) (A j) z → Different A v) := by
  classical
  have ij:i≠j:=fun e=> diff (e ▸ rfl)
  let F:=((support A).erase i).erase j
  let f:=fun k=>(A k).card
  have e : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm w F.toList:=by
    rw [List.eq_map_comp_perm]
    exact ord
  obtain ⟨tail,eq,perm⟩:=e
  obtain ⟨cap,bins⟩:=initial (A i) (A j) z a sizeI sizeJ
  let r:=added (added (fun _=>0) (A i) 0) (A j) z
  have ready:ToroidalSide57Strong.Wins (tail.map f) (ToroidalSide57Strong.hist 3 r):=by
    rw [←eq]
    exact bins.symm ▸ win
  obtain ⟨v,good⟩:=ToroidalSide57Strong.follow A tail (perm.nodup_iff.mpr F.nodup_toList) r cap ready
  let full:=Function.update (Function.update v j z) i 0
  have restored:ToroidalSide57Strong.finish A r tail v=load A full:=
    restore A i j z ij (support A) hi hj (fun k hk=> mem_filter.mpr ⟨mem_univ _,hk⟩) tail perm v
  refine ⟨full,restored ▸ good,?_⟩
  intro non
  obtain ⟨y,hy⟩:=card_pos.mp non
  obtain ⟨yi,yj⟩:=mem_filter.mp hy
  refine ⟨y,i,mem_filter.mpr ⟨mem_univ _,?_⟩,j,mem_filter.mpr ⟨mem_univ _,?_⟩,diff⟩
  · simpa [full] using yi
  · simpa [full,Function.update_of_ne ij.symm] using yj
theorem playWide (A:V→Finset V) (i j z:V) (a:ℕ) (hi:i∈support A) (hj:j∈support A)
    (diff:i.val%19≠j.val%19) (sizeI:(A i).card=a) (sizeJ:(A j).card=a)
    (w:List ℕ) (ord:w.Perm ((((support A).erase i).erase j).toList.map (fun k=>(A k).card)))
    (win:ToroidalSide57WideStrong.Wins w [57-(2*a-hits (A i) (A j) z),2*a-2*hits (A i) (A j) z,hits (A i) (A j) z,0]) :
    ∃v,ToroidalSide57WideStrong.Reached (load A v) ∧ (0 < hits (A i) (A j) z → Different A v) := by
  classical
  have ij:i≠j:=fun e=> diff (e ▸ rfl)
  let F:=((support A).erase i).erase j
  let f:=fun k=>(A k).card
  have e : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm w F.toList:=by
    rw [List.eq_map_comp_perm]
    exact ord
  obtain ⟨tail,eq,perm⟩:=e
  obtain ⟨cap,bins⟩:=initial (A i) (A j) z a sizeI sizeJ
  let r:=added (added (fun _=>0) (A i) 0) (A j) z
  have ready:ToroidalSide57WideStrong.Wins (tail.map f) (ToroidalSide57WideStrong.hist 3 r):=by
    rw [←eq]
    change ToroidalSide57WideStrong.Wins w (ToroidalSide57Strong.hist 3 r)
    rw [show ToroidalSide57Strong.hist 3 r=_ from bins]
    exact win
  obtain ⟨v,good⟩:=ToroidalSide57WideStrong.follow A tail (perm.nodup_iff.mpr F.nodup_toList) r cap ready
  let full:=Function.update (Function.update v j z) i 0
  have restored:ToroidalSide57WideStrong.finish A r tail v=load A full:=
    restore A i j z ij (support A) hi hj (fun k hk=> mem_filter.mpr ⟨mem_univ _,hk⟩) tail perm v
  refine ⟨full,restored ▸ good,?_⟩
  intro non
  obtain ⟨y,hy⟩:=card_pos.mp non
  obtain ⟨yi,yj⟩:=mem_filter.mp hy
  refine ⟨y,i,mem_filter.mpr ⟨mem_univ _,?_⟩,j,mem_filter.mpr ⟨mem_univ _,?_⟩,diff⟩
  · simpa [full] using yi
  · simpa [full,Function.update_of_ne ij.symm] using yj
end ToroidalSide57Pin
end
section
namespace ToroidalSide57Irreducible
open ToroidalSide57Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=57-r-2*p-3*t
  [57-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=57-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 57 ∧ (t=0 ∨ bound<57*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<57*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((57*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(57*(e:ℤ)-a*x)+(b:ℤ)*(57*f-a*y)+(c:ℤ)*(57*g-a*p)+(d:ℤ)*(57*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=57-(a+rest.sum)-2*p-3*t
  let x:=57-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 57 ∧ (t=0 ∨ bound<57*d) := of_decide_eq_true ok
  refine ⟨[0,b,c,d],?_⟩
  intro h len mass cap scoreOK
  rcases h with _|⟨e,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨f,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨g,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨k,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨l,h⟩
  case cons => simp only [List.length_cons] at len;omega
  have hx : e ≤ x := cap 0 (by decide)
  have hy : f ≤ y := cap 1 (by decide)
  have hp : g ≤ p := cap 2 (by decide)
  have ht : k ≤ t := cap 3 (by decide)
  change score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] ≤ 0 at scoreOK
  rw [expand_score] at scoreOK
  have sc : 57*(b*f+c*g+d*k) ≤ bound := by
    have z : ((57*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
    exact_mod_cast z
  have k0 : k=0 := by
    rcases input.2 with h|h
    · omega
    · by_contra! pos
      have dk : d ≤ d*k := by simpa using (Nat.mul_le_mul_left d (show 1 ≤ k by omega))
      omega
  subst k
  change e+(f+(g+(0+0)))=a at mass
  simp only [Nat.mul_zero,Nat.add_zero] at sc mass
  have inside : g∈List.range (min p a+1) := List.mem_range.mpr (by omega)
  have rule:=of_decide_eq_true (List.all_eq_true.mp all g inside)
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<57*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
  have admits : p-g+f < width nextCap (t+g) := by
    by_contra! h
    have hf : width nextCap (t+g)-(p-g) ≤ f := by omega
    have bf:=Nat.mul_le_mul_left b hf
    omega
  refine ⟨rfl,?_⟩
  have nextShape : next 3 [x,y,p,t] [e,f,g,0]=shape rest.sum (p-g+f) (t+g) := by
    change [x-e,y-f+e,p-g+f,t+g]=_
    unfold shape
    have total:=input.1
    dsimp [x,y] at hx hy ⊢
    simp only [List.cons.injEq, and_true]
    omega
  change Wins rest (next 3 [x,y,p,t] [e,f,g,0])
  rw [nextShape]
  exact after _ _ admits
def gateOK (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (i : ℕ) : Bool :=
  let row:=get i
  match row.order with
  | [] => (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=> terminal (shape 0 p t)))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=>
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (10*(p+32*t)))%1024)) child.cap))
theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t<9 := by by_contra! h;simp [width,show ¬t<9 by omega] at fits
    have tmem:=List.mem_range.mpr ht
    have pmem:=List.mem_range.mpr fits
    cases eq : (get i).order with
    | nil =>
      simp only [gateOK,eq] at check
      exact List.all_eq_true.mp (List.all_eq_true.mp check t tmem) p pmem
    | cons a tail =>
      simp only [gateOK,eq] at check
      obtain ⟨less,steps⟩:=Bool.and_eq_true_iff.mp check
      have lc : (get i).tailId < i ∧ (get (get i).tailId).order=tail := of_decide_eq_true less
      obtain ⟨smaller,correct⟩:=lc
      have step:=List.all_eq_true.mp (List.all_eq_true.mp steps t tmem) p pmem
      apply move_wins a tail p t ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).1)
        ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).2.1)
        ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,2,0),(1,3,0),(9,215,0),(2,5,0),(1,1,4),(9,166,0),(9,223,0),(6,107,0),(2,7,0),(6,61,0),(12,179,0),(3,7,0),(1,1,5),(2,5,11),(3,7,16),(3,8,0),(9,127,61),(2,5,10),(9,176,69),(13,258,0),(2,35,0),(7,129,0),(1,4,0),(11,280,0),(1,1,6),(6,131,0),(13,246,0),(7,116,0),(4,91,0),(13,213,0),(14,201,0),(1,3,6),(12,319,0),(13,303,0),(14,289,0),(11,290,0),(1,4,7),(12,227,0),(13,225,0),(5,126,0),(11,233,0),(1,18,0),(13,201,0),(7,94,0),(11,243,0),(12,181,0),(13,168,0),(13,180,0),(10,261,0),(11,196,0),(1,16,0),(1,3,5),(1,1,8),(1,3,9),(1,4,8),(1,4,9),(5,9,0),(3,44,33),(1,2,8),(3,38,30),(1,3,8),(2,5,16),(3,7,24),(4,9,0),(2,5,15),(4,7,0),(23,152,227),(5,8,0),(5,7,0),(2,3,0),(1,1,7),(4,7,24),(3,5,20),(1,2,7),(3,4,0),(5,8,29),(5,7,28),(2,3,13),(2,3,11),(5,6,0),(3,4,17),(4,5,25),(5,7,32),(5,8,28),(4,7,26),(46,375,0),(61,348,0),(76,321,0),(11,128,0),(49,359,0),(65,334,0),(27,103,0),(18,391,0),(35,368,0),(52,345,0),(3,14,0),(86,299,0),(7,9,0),(4,5,0),(1,1,10),(2,3,19),(5,7,46),(1,1,13),(1,1,11),(20,91,258),(19,126,0),(23,195,0),(61,363,0),(33,400,0),(49,375,0),(13,70,0),(3,68,0),(1,11,0),(26,181,0),(23,113,0),(1,1,9),(2,3,16),(2,3,15),(1,2,10),(5,8,42),(4,7,38),(1,1,12),(53,351,0),(43,364,0),(31,375,0),(23,174,0),(17,384,0),(33,359,0),(49,334,0),(9,184,0),(7,69,0),(26,161,0),(3,5,0),(1,2,9),(7,10,0),(5,8,38),(4,7,34),(1,2,11),(43,378,0),(31,390,0),(46,363,0),(17,400,0),(11,125,0),(7,50,0),(2,5,14),(4,7,30),(2,5,17),(1,3,10),(2,5,18),(2,5,19),(2,5,20),(40,351,0),(29,364,0),(16,375,0),(31,348,0),(17,359,0),(33,334,0),(13,168,153),(29,378,0),(8,195,0),(31,363,0),(17,375,0),(33,350,0),(1,5,10),(1,13,0),(15,364,0),(4,87,0),(1,4,10),(27,364,0),(29,349,0),(16,363,0),(1,5,9),(14,351,0),(3,67,0),(16,321,0),(1,26,0),(15,349,0),(5,121,0),(2,9,0),(1,5,0),(13,348,0),(14,377,0),(2,5,13),(8,9,53),(7,9,57),(7,8,54),(1,1,15),(9,11,0),(9,10,0),(4,5,34),(8,9,64),(1,1,17),(1,1,16),(7,8,40),(6,7,34),(6,7,41),(7,8,46),(4,5,30),(8,9,57),(7,8,49),(6,7,30),(5,6,24),(5,7,29),(8,9,0),(7,8,0),(7,9,47),(3,4,20),(6,7,37),(5,7,40),(2,3,9),(4,5,17),(3,5,15),(1,2,6),(3,4,18),(2,3,12),(3,5,22),(3,5,21),(1,3,7),(5,6,30),(6,7,39),(4,5,14),(2,3,8),(4,5,15),(5,6,21),(5,6,23),(4,3,0),(3,2,0),(1,1,3),(3,4,9),(3,4,10),(2,3,7),(3,4,11),(4,5,16),(3,4,14),(2,3,10),(37,76,0),(2,1,0),(1,1,2),(1,2,2),(52,111,0),(1,2,3),(2,3,6),(1,3,3),(65,144,0),(1,2,5),(3,4,12),(76,175,0),(5,4,0),(5,12,0),(6,5,0),(92,231,0),(7,6,0),(97,256,0),(8,7,0),(1,1,28),(9,8,0),(8,9,55),(7,9,59),(7,8,56),(1,1,25),(4,5,32),(8,9,61),(1,1,14),(1,1,21),(8,11,73),(4,5,35),(8,9,66),(1,1,29),(97,336,0),(8,11,79),(4,5,38),(92,351,0),(8,11,86),(85,364,0),(1,1,18),(76,375,0),(91,348,0),(65,384,0),(81,359,0),(97,334,0),(49,144,781),(52,391,0),(3,16,0),(86,345,0),(103,322,0),(37,396,0),(11,75,0),(73,354,0),(91,333,0),(109,312,0),(20,399,0),(39,380,0),(58,361,0),(77,342,0),(96,323,0),(115,304,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)
def gateData0 : Array RowGate := #[
  ⟨[],0x51c92cd3d14d4,0x0,0⟩,
  ⟨[2],0x418828c390494,0x3bcef3bcee000000000000000000000000000000000000000000000000000000000000000003b8ee3b8ee3b8ee0000000000000000000000000000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee00000000000000000000000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee3b8ee000000000000000000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee3b8ee3b8ee0000000000000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee00000000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee000000000000000000000000000000000003b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee3b8ee0000000000000000000000000000003b4ec000000000000000000000000000000000000000000000,0⟩,
  ⟨[3],0x314724b350493,0xf33cce400000000000000000000000000000000000000000000000000000000000000000000f23c4f1390e4000000000000000000000000000000000000000000000000000000000000000e4390e4390e4390e40000000000000000000000000000000000000000000000000000000000e4390e4390e4390e4390e400000000000000000000000000000000000000000000000000000e4390e4390e4390e4390e4390e4000000000000000000000000000000000000000000000000e4390e4390e4390e4390e4390e4390e400000000000000000000000000000000000000003b8e4390e4390e4390e4390e4390e4390e4390e4000000000000000000000000000000000003b8ee390e4390e4390e4390e4390e4390e4390e4390e4000000000000000000000000000000000e33c0000000000000000000000000000000000000000000,0⟩,
  ⟨[4],0x10c620a34f452,0xd0000000000000000000000000000000000000000000000000000000000000000000000000340340d000000000000000000000000000000000000000000000000000000000000000003d8f53d40d0340d0000000000000000000000000000000000000000000000000000000000000140501405014050340d0000000000000000000000000000000000000000000000000000000014050140501405014050140d000000000000000000000000000000000000000000000000e43900501405014050140501405014050000000000000000000000000000000000000000000e4390e439005014050140501405014050140500000000000000000000000000000000000000e4390e4390e439005014050140501405014050140500000000000000000000000000000000000388f40000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x8418930e412,0x11c3500000000000000000000000000000000000000000000000000000000000000000000003681911c4700000000000000000000000000000000000000000000000000000000000000000354d5064190641900000000000000000000000000000000000000000000000000000000000d0340d0340d064190641900000000000000000000000000000000000000000000000000014050340d0340d0340d0340d0641900000000000000000000000000000000000000000000001405014050140d0340d0340d0340d0340d0000000000000000000000000000000000000000014050140501405014050340d0340d0340d0340d00000000000000000000000000000000000388f83dc0000000000000000000000000000000000000,0⟩,
  ⟨[6],0x431472cd411,0x670000000000000000000000000000000000000000000000000000000000000000000000000741906400000000000000000000000000000000000000000000000000000000000000000000360d4350d4740000000000000000000000000000000000000000000000000000000000000003b0ec4711c4711c35000000000000000000000000000000000000000000000000000000d06419064190641911c4711c470000000000000000000000000000000000000000000000000d0340d0340d0641906419064190644700000000000000000000000000000000000000000140d0340d0340d0340d0340d06419064190641900000000000000000000000000000000000000f83e8f900000000000000000000000000000000000,0⟩,
  ⟨[7],0x210624c3d1,0x2ecbb00000000000000000000000000000000000000000000000000000000000000000000001a0681a07a000000000000000000000000000000000000000000000000000000000000000001dc741d0741d0640000000000000000000000000000000000000000000000000000000000c40ec3b0d4350d4350d43500000000000000000000000000000000000000000000000000064190641911c4711c4711c470d43500000000000000000000000000000000000000000000d0340d0641906419064190644711c4711c4700000000000000000000000000000000000000f83e8fc3ec00000000000000000000000000000000,0⟩,
  ⟨[8],0x10c51cb390,0xff0000000000000000000000000000000000000000000000000000000000000000000000000c1304c000000000000000000000000000000000000000000000000000000000000000000000681a07a1e87a000000000000000000000000000000000000000000000000000000000000000771d0741d06419064000000000000000000000000000000000000000000000000000004732047218350d4350d4741d074000000000000000000000000000000000000000000000064190641911c4711c4711c470d4350d43500000000000000000000000000000000000000003e8fc3f8fd000000000000000000000000000000,0⟩,
  ⟨[9],0x8418a350,0x4110400000000000000000000000000000000000000000000000000000000000000000000002ecbb304c1000000000000000000000000000000000000000000000000000000000000000001a0681a07a1e87a000000000000000000000000000000000000000000000000000000040d021dc741d07419064190640000000000000000000000000000000000000000000000004711d0111c470d4350d4350d4741d07400000000000000000000000000000000000000003e8fc3f900000000000000000000000000000000,0⟩,
  ⟨[10],0x214734f,0x42108000000000000000000000000000000000000000000000000000000000000000000006719d0741cbb00000000000000000000000000000000000000000000000000000000000000064190681a0681a07a000000000000000000000000000000000000000000000000470d506414350d4741d0741d074190640000000000000000000000000000000000000000000fc3f900000bd0000000000000000000000000,0⟩,
  ⟨[11],0x210730f,0x3fd0c0000000000000000000000000000000000000000000000000000000000000000000000304c0300c0000000000000000000000000000000000000000000000000000000000000000681e87a1e87a19c67000000000000000000000000000000000000000000000000000d50b429091d07419064190641a0680000000000000000000000000000000000000000000fc3f900000bd2f00000000000000000000000,0⟩,
  ⟨[12],0x528e,0x6741d0741cbb000000000000000000000000000000000000000000000000000000043d0e19064190681a0681a07a0000000000000000000000000000000000000000000003f900000bd2f10d00000000000000000000,0⟩,
  ⟨[13],0x424e,0x2ecc1304c10000000000000000000000000000000000000000000000000000000001111a0681a0681e87a1e8670000000000000000000000000000000000000000000003f900000bd2f0fe44000000000000000000,0⟩,
  ⟨[14],0x320e,0xc044d130000000000000000000000000000000000000000000000000000000000001a07a1e87a19c6719d070000000000000000000000000000000000000000000003f900000bd2f0fe3f112000000000000000,0⟩,
  ⟨[15],0x20d,0x1e87a19c6719d0741d0700000000000000000000000000000000000000000000000100000bd2f0fe3f115450000000000000,0⟩,
  ⟨[16],0x1cc,0x6719d07464bb2ecbb00000000000000000000000000000000000000000000000000000bd2f0fe3f11845d160000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[17],0x8,0x3f11d4711b4680000000,0⟩,
  ⟨[18],0x7,0x1224852047d1e00000,0⟩,
  ⟨[19],0x7,0x12849d264952448c00,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[28],0x1,0x0,0⟩,
  ⟨[57],0x1,0x0,0⟩,
  ⟨[4,4],0x214728c3d1,0x140500000000000000000000000000000000000000000000000000000000000000000000e70140501405000000000000000000000000000000000000000000000000000000000000000e60140501405014050000000000000000000000000000000000000000000000000000000398e43900501405014050140500000000000000000000000000000000000000000000000000394e4390e4390050140501405014050000000000000000000000000000000000000000000e4394e4390e4390e43900501405014050140500000000000000000000000000000000000000e33880000000000000000000000000000000000000,3⟩,
  ⟨[5,3],0x210728c3d1,0x6419000000000000000000000000000000000000000000000000000000000000000000000003419064190000000000000000000000000000000000000000000000000000000000000000d0340d0340d034190000000000000000000000000000000000000000000000000000000014050140d0340d0340d0340d0000000000000000000000000000000000000000000000000037c0501405014050340d0340d0340d0000000000000000000000000000000000000000000de374050140501405014050140d0340d0340d00000000000000000000000000000000000000000000000000000000000000000000000000000000,2⟩,
  ⟨[5,4],0x110624c3d0,0x1900000000000000000000000000000000000000000000000000000000000000000000003ac0d06419000000000000000000000000000000000000000000000000000000000000000003a80d0340d0340d0000000000000000000000000000000000000000000000000000000000e9014050340d0340d0340d00000000000000000000000000000000000000000000000000378df01405014050140d0340d0340d0000000000000000000000000000000000000000000e43a0dd014050140501405014050340d0340d00000000000000000000000000000000000000003880000000000000000000000000000000000000,3⟩]
def gateData2 : Array RowGate := #[
  ⟨[6,2],0x210728c3d1,0x1d074000000000000000000000000000000000000000000000000000000000000000000000011c350d435000000000000000000000000000000000000000000000000000000000000000db1284711c4711c4700000000000000000000000000000000000000000000000000000000340d06419064190641911c47000000000000000000000000000000000000000000000000000340d0340d0340d0641906419064190000000000000000000000000000000000000000000050140d0340d0340d0340d0340d064190641900000000000000000000000000000000000000000000000000000000000000000000000000000000,1⟩,
  ⟨[6,3],0x10c624b390,0x740000000000000000000000000000000000000000000000000000000000000000000000000470d4350000000000000000000000000000000000000000000000000000000000000000036c1911c4711c4700000000000000000000000000000000000000000000000000000000000d0341906419064190644700000000000000000000000000000000000000000000000000000e10340d0340d03419064190641900000000000000000000000000000000000000000000034ce00340d0340d0340d0340d034190641900000000000000000000000000000000000000000000000000000000000000000000000000000000,2⟩,
  ⟨[6,5],0x21c930f,0x11c47000000000000000000000000000000000000000000000000000000000000000d50341906419064190000000000000000000000000000000000000000000000000000000000d40340d0340d03419064190000000000000000000000000000000000000000000000000034cd20340d0340d0340d0340d0341900000000000000000000000000000000000000000000018c50000000000000000000000000000000,4⟩,
  ⟨[7,2],0x10c520b390,0xbb0000000000000000000000000000000000000000000000000000000000000000000000000641a06800000000000000000000000000000000000000000000000000000000000000000000350d4741d0740000000000000000000000000000000000000000000000000000000000003703b11c470d4350d4350000000000000000000000000000000000000000000000000000019064190641911c4711c4711c470000000000000000000000000000000000000000000000340d0340d0641906419064190644711c4700000000000000000000000000000000000000000000000000000000000000000000000000000000,1⟩,
  ⟨[7,4],0x118930f,0x74000000000000000000000000000000000000000000000000000000000000000000ec4711c470d4350000000000000000000000000000000000000000000000000000000000cb064190641911c4711c4700000000000000000000000000000000000000000000000000328c90340d0641906419064190644700000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[7,6],0xc72cd,0x4711c470000000000000000000000000000000000000000000000000000000000000004a064190641911c4700000000000000000000000000000000000000000000000000000d53544f0340d06419064190641900000000000000000000000000000000000000000000000063118450000000000000000000000000,5⟩,
  ⟨[8,3],0x18930f,0xd4741d0741d0740000000000000000000000000000000000000000000000000000000000c53104711c350d4350d4350000000000000000000000000000000000000000000000000030cc2064190644711c4711c4711c3500000000000000000000000000000000000000000000000000000000000000000000000000000000,2⟩,
  ⟨[8,5],0xc82ce,0x861d074000000000000000000000000000000000000000000000000000000000000364d811c4711c350d43500000000000000000000000000000000000000000000000000000d735cd6064190644711c4711c4700000000000000000000000000000000000000000000018c501144b0000000000000000000000000,4⟩,
  ⟨[8,8],0x420b,0xf44711c4700000000000000000000000000000000000000000000000000000000000024491064190641911c4700000000000000000000000000000000000000000000000000000010044400000000000000000000,7⟩,
  ⟨[8,9],0x31cb,0x3d11c47000000000000000000000000000000000000000000000000000000000000000912dc19064190644700000000000000000000000000000000000000000000000000000010300c00000000000000000000,8⟩,
  ⟨[8,11],0x149,0xda354190641900000000000000000000000000000000000000000000000000000000000204001000000000000000,10⟩,
  ⟨[9,2],0x2109350,0x2ecbb00000000000000000000000000000000000000000000000000000000000000000000001a0681a07a0000000000000000000000000000000000000000000000000000000000ba2e4351d0741d074190640000000000000000000000000000000000000000000000001911c472e04711c470d4350d4350d47400000000000000000000000000000000000000000000000000000000000000000000000000000000,1⟩,
  ⟨[9,4],0xc82ce,0x641a0680000000000000000000000000000000000000000000000000000000000001d4d10d4351d0741d07400000000000000000000000000000000000000000000000000000d033cce11c4711c470d4350d43500000000000000000000000000000000000000000000000000000cd3300000000000000000000000,3⟩,
  ⟨[9,7],0x420c,0x218350d4740000000000000000000000000000000000000000000000000000000000000ec3b11c4711c4711c3500000000000000000000000000000000000000000000000000214421084600000000000000000000,6⟩,
  ⟨[9,8],0x31ca,0x360d4350000000000000000000000000000000000000000000000000000000000000003e1044711c4711c4700000000000000000000000000000000000000000000000000000000040111800000000000000000,7⟩,
  ⟨[9,9],0x218a,0xf435000000000000000000000000000000000000000000000000000000000000000001044111c4711c4700000000000000000000000000000000000000000000000000000000300c03000000000000000000,8⟩]
def gateData3 : Array RowGate := #[
  ⟨[10,3],0x862ce,0x19c67000000000000000000000000000000000000000000000000000000000000000001d064190641a06800000000000000000000000000000000000000000000000000000c831cc60d4350d4351d0741d07400000000000000000000000000000000000000000000000000000002f40000000000000000000000,2⟩,
  ⟨[10,6],0x41cb,0x1dc7419064000000000000000000000000000000000000000000000000000000000000000761d4350d4350d474000000000000000000000000000000000000000000000000000004612c6218800000000000000000,5⟩,
  ⟨[10,7],0x320b,0x771d0640000000000000000000000000000000000000000000000000000000000000ec3b220350d4350d43500000000000000000000000000000000000000000000000000000421084621c00000000000000000,6⟩,
  ⟨[10,8],0x218a,0x250740000000000000000000000000000000000000000000000000000000000000000024c920d4350d43500000000000000000000000000000000000000000000000000000000040111846000000000000000,7⟩,
  ⟨[10,9],0x2189,0xd874000000000000000000000000000000000000000000000000000000000000000000f83e0ec350d43500000000000000000000000000000000000000000000000000000000000c03085000000000000000,8⟩,
  ⟨[10,10],0x108,0x290470d435000000000000000000000000000000000000000000000000000000000000008020e4000000000000,9⟩,
  ⟨[11,2],0xc62cf,0xc1304c0000000000000000000000000000000000000000000000000000000000000000001a0681e87a1e87a00000000000000000000000000000000000000000000000000000352fcbe1d0741d074190641906400000000000000000000000000000000000000000000000000000bd2f00000000000000000000000,1⟩,
  ⟨[11,6],0x218b,0x1a068000000000000000000000000000000000000000000000000000000000000000001e0351d0741d074000000000000000000000000000000000000000000000000000004612c621884b000000000000000,5⟩,
  ⟨[11,7],0x218a,0x2286800000000000000000000000000000000000000000000000000000000000000000218890d4741d07400000000000000000000000000000000000000000000000000000001084621c46000000000000000,6⟩,
  ⟨[11,8],0x149,0x95218351d07400000000000000000000000000000000000000000000000000000000000111846110000000000000,7⟩,
  ⟨[11,9],0x149,0x9524c930d47400000000000000000000000000000000000000000000000000000000000c030850e4000000000000,8⟩,
  ⟨[11,10],0x6,0xe4010000000000,9⟩,
  ⟨[11,11],0xc7,0x360e03500000000000000000000000000000000000000000000000000000000000000010040400000000000,10⟩,
  ⟨[11,13],0x86,0xdc350000000000000000000000000000000000000000000000000000000000000000005c1705c0000000,12⟩,
  ⟨[11,16],0x45,0x4700000000000000000000000000000000000000000000000000000000000000000000b32d0b400000,15⟩,
  ⟨[12,5],0x218b,0x19c67000000000000000000000000000000000000000000000000000000000000000001986519064190640000000000000000000000000000000000000000000000000000045188631884b000000000000000,4⟩]
def gateData4 : Array RowGate := #[
  ⟨[12,6],0x218a,0x1e867000000000000000000000000000000000000000000000000000000000000000001dc791d064190640000000000000000000000000000000000000000000000000000000118621884b114000000000000,5⟩,
  ⟨[12,7],0x10a,0x1dc741906400000000000000000000000000000000000000000000000000000001084221c46110000000000000,6⟩,
  ⟨[12,8],0x149,0x97258961d06400000000000000000000000000000000000000000000000000000000000100446110420000000000,7⟩,
  ⟨[12,9],0x108,0x25896278740000000000000000000000000000000000000000000000000000000000000300c0e4010000000000,8⟩,
  ⟨[12,10],0x6,0x8010300000000,9⟩,
  ⟨[12,11],0xc7,0xa80e07400000000000000000000000000000000000000000000000000000000000000002040100400000000,10⟩,
  ⟨[12,12],0x86,0x2b07400000000000000000000000000000000000000000000000000000000000000000024090240900000,11⟩,
  ⟨[12,13],0x46,0x350000000000000000000000000000000000000000000000000000000000000000005c1705c1700000,12⟩,
  ⟨[12,15],0x45,0x3500000000000000000000000000000000000000000000000000000000000000000000b32ccb32d400,14⟩,
  ⟨[13,5],0x10b,0x1a4681a0680000000000000000000000000000000000000000000000000000045188631884b114000000000000,4⟩,
  ⟨[13,6],0x7,0x4b1147b0000000000,5⟩,
  ⟨[13,7],0x7,0x46110420000000000,6⟩,
  ⟨[13,8],0x6,0x110422600000000,7⟩,
  ⟨[13,9],0x6,0xe4010300000000,8⟩,
  ⟨[13,10],0x6,0x801030a500000,9⟩,
  ⟨[13,11],0x5,0x10040a900000,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[13,12],0x5,0x9024092b400,11⟩,
  ⟨[13,13],0x5,0x1705c172c000,12⟩,
  ⟨[13,14],0x45,0x3500000000000000000000000000000000000000000000000000000000000000000000b32ccb32d800,13⟩,
  ⟨[14,5],0x7,0x4b1146a0000000000,4⟩,
  ⟨[14,6],0x7,0x4b114461f00000000,5⟩,
  ⟨[14,7],0x6,0x1104222c0000000,6⟩,
  ⟨[14,8],0x6,0x110420049900000,7⟩,
  ⟨[14,9],0x6,0x30010309f00000,8⟩,
  ⟨[14,10],0x5,0x20300229800,9⟩,
  ⟨[14,11],0x5,0x10040aa0a000,10⟩,
  ⟨[14,12],0x5,0x9024092b800,11⟩,
  ⟨[14,13],0x4,0x5c172c400,12⟩,
  ⟨[14,14],0x4,0x2ccb32c800,13⟩,
  ⟨[15,4],0x7,0x160571580000000,3⟩,
  ⟨[15,5],0x7,0x4b1146c1ac0000000,4⟩,
  ⟨[15,6],0x6,0x114461f87d00000,5⟩]
def gateData6 : Array RowGate := #[
  ⟨[15,7],0x6,0x110422348c00000,6⟩,
  ⟨[15,8],0x6,0x110420049b26800,7⟩,
  ⟨[15,9],0x5,0x1030a128000,8⟩,
  ⟨[15,10],0x5,0x20300229c00,9⟩,
  ⟨[15,11],0x5,0x10040022ac00,10⟩,
  ⟨[15,12],0x4,0x24092bc00,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x7,0x1705b1685900000,3⟩,
  ⟨[16,5],0x6,0x1146f1b86d00000,4⟩,
  ⟨[16,6],0x6,0x11446204801fc00,5⟩,
  ⟨[16,7],0x6,0x110422408f23800,6⟩,
  ⟨[16,8],0x5,0x420049d27000,7⟩,
  ⟨[16,9],0x5,0x1030a328800,8⟩,
  ⟨[16,10],0x1,0x0,9⟩]
def gateData7 : Array RowGate := #[
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x6,0x1846017c5e17400,3⟩,
  ⟨[17,5],0x6,0x114731c8711c000,4⟩,
  ⟨[17,6],0x6,0x114462108320800,5⟩,
  ⟨[17,7],0x1,0x0,6⟩,
  ⟨[17,8],0x1,0x0,7⟩,
  ⟨[17,9],0x1,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩]
def gateData8 : Array RowGate := #[
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,4],0x1,0x0,3⟩,
  ⟨[18,5],0x1,0x0,4⟩,
  ⟨[18,6],0x1,0x0,5⟩,
  ⟨[18,7],0x1,0x0,6⟩,
  ⟨[18,8],0x1,0x0,7⟩,
  ⟨[18,9],0x1,0x0,8⟩,
  ⟨[18,10],0x1,0x0,9⟩,
  ⟨[18,11],0x1,0x0,10⟩,
  ⟨[18,12],0x1,0x0,11⟩,
  ⟨[18,13],0x1,0x0,12⟩,
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩]
def gateData9 : Array RowGate := #[
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,17],0x1,0x0,16⟩,
  ⟨[18,18],0x1,0x0,17⟩,
  ⟨[19,3],0x1,0x0,2⟩,
  ⟨[19,4],0x1,0x0,3⟩,
  ⟨[19,5],0x1,0x0,4⟩,
  ⟨[19,6],0x1,0x0,5⟩,
  ⟨[19,7],0x1,0x0,6⟩,
  ⟨[19,8],0x1,0x0,7⟩,
  ⟨[19,9],0x1,0x0,8⟩,
  ⟨[19,10],0x1,0x0,9⟩,
  ⟨[19,11],0x1,0x0,10⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩]
def gateData10 : Array RowGate := #[
  ⟨[19,16],0x1,0x0,15⟩,
  ⟨[19,17],0x1,0x0,16⟩,
  ⟨[19,18],0x1,0x0,17⟩,
  ⟨[19,19],0x1,0x0,18⟩,
  ⟨[20,3],0x1,0x0,2⟩,
  ⟨[20,4],0x1,0x0,3⟩,
  ⟨[20,5],0x1,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩,
  ⟨[20,7],0x1,0x0,6⟩,
  ⟨[20,8],0x1,0x0,7⟩,
  ⟨[20,9],0x1,0x0,8⟩,
  ⟨[20,10],0x1,0x0,9⟩,
  ⟨[20,11],0x1,0x0,10⟩,
  ⟨[20,12],0x1,0x0,11⟩,
  ⟨[20,13],0x1,0x0,12⟩,
  ⟨[20,14],0x1,0x0,13⟩]
def gateData11 : Array RowGate := #[
  ⟨[20,15],0x1,0x0,14⟩,
  ⟨[20,16],0x1,0x0,15⟩,
  ⟨[20,17],0x1,0x0,16⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩,
  ⟨[21,14],0x1,0x0,13⟩,
  ⟨[21,15],0x1,0x0,14⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[22,12],0x1,0x0,11⟩,
  ⟨[22,13],0x1,0x0,12⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩]
def gateData13 : Array RowGate := #[
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩,
  ⟨[23,11],0x1,0x0,10⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[27,3],0x1,0x0,2⟩,
  ⟨[29,28],0x1,0x0,27⟩,
  ⟨[30,27],0x1,0x0,26⟩,
  ⟨[31,26],0x1,0x0,25⟩,
  ⟨[32,25],0x1,0x0,24⟩,
  ⟨[33,24],0x1,0x0,23⟩,
  ⟨[34,23],0x1,0x0,22⟩,
  ⟨[35,22],0x1,0x0,21⟩,
  ⟨[36,21],0x1,0x0,20⟩,
  ⟨[37,20],0x1,0x0,19⟩,
  ⟨[38,19],0x1,0x0,18⟩,
  ⟨[39,18],0x1,0x0,17⟩,
  ⟨[40,17],0x1,0x0,16⟩]
def gateData15 : Array RowGate := #[
  ⟨[41,16],0x1,0x0,15⟩,
  ⟨[42,15],0x1,0x0,14⟩,
  ⟨[43,14],0x1,0x0,13⟩,
  ⟨[44,13],0x1,0x0,12⟩,
  ⟨[45,12],0x1,0x0,11⟩,
  ⟨[46,11],0x1,0x0,10⟩,
  ⟨[47,10],0x1,0x0,9⟩,
  ⟨[48,9],0x1,0x0,8⟩,
  ⟨[49,8],0x1,0x0,7⟩,
  ⟨[50,7],0x1,0x0,6⟩,
  ⟨[51,6],0x1,0x0,5⟩,
  ⟨[52,5],0x1,0x0,4⟩,
  ⟨[53,4],0x1,0x0,3⟩,
  ⟨[54,3],0x1,0x0,2⟩,
  ⟨[55,2],0x1,0x0,1⟩,
  ⟨[8,4,4],0x8624d,0xd4350000000000000000000000000000000000000000000000000000000000000000014c5211c4711c4700000000000000000000000000000000000000000000000000000000004d14419064190641911c47000000000000000000000000000000000000000000000000461404512c0000000000000000000000,29⟩]
def gateData16 : Array RowGate := #[
  ⟨[8,5,3],0x8624d,0xd435000000000000000000000000000000000000000000000000000000000000000001384e11c4711c4700000000000000000000000000000000000000000000000000000000004d13019064190641911c47000000000000000000000000000000000000000000000000461184512c0000000000000000000000,30⟩,
  ⟨[8,5,4],0x8624c,0xec35000000000000000000000000000000000000000000000000000000000000000001285511c4711c4700000000000000000000000000000000000000000000000000000000004a1504a0641906419064470000000000000000000000000000000000000000000000000012c461144b00000000000000000000,31⟩,
  ⟨[8,6,2],0x8624d,0xd435000000000000000000000000000000000000000000000000000000000000000001244911c4711c4700000000000000000000000000000000000000000000000000000000004812019064190641911c4700000000000000000000000000000000000000000000000046118451100000000000000000000000,32⟩,
  ⟨[8,6,3],0x8524c,0xec3500000000000000000000000000000000000000000000000000000000000000000000491244711c4700000000000000000000000000000000000000000000000000000000004f1204806419064190644700000000000000000000000000000000000000000000000000118461144400000000000000000000,33⟩,
  ⟨[8,7,2],0x520b,0x4a1284711c470000000000000000000000000000000000000000000000000000000000001284a06419064190644700000000000000000000000000000000000000000000000000000010044200000000000000000000,35⟩,
  ⟨[8,8,8],0xc6,0x200800d000000000000000000000000000000000000000000000000000000000000000000100c0400000000,40⟩,
  ⟨[8,8,9],0x86,0xd00d00000000000000000000000000000000000000000000000000000000000000000008020400000000,41⟩,
  ⟨[9,8,8],0xc6,0x2008019000000000000000000000000000000000000000000000000000000000000000000100c0400400000,40⟩,
  ⟨[9,9,7],0xc6,0x200801900000000000000000000000000000000000000000000000000000000000000000008100080000000,45⟩,
  ⟨[9,9,8],0x85,0x80190000000000000000000000000000000000000000000000000000000000000000000004030040a000,46⟩,
  ⟨[9,9,9],0x45,0x190000000000000000000000000000000000000000000000000000000000000000000002008020c400,47⟩,
  ⟨[10,8,8],0x45,0x19000000000000000000000000000000000000000000000000000000000000000000000c0400406000,40⟩,
  ⟨[10,9,7],0x45,0x1900000000000000000000000000000000000000000000000000000000000000000000100080200000,45⟩,
  ⟨[10,9,8],0x85,0x80190000000000000000000000000000000000000000000000000000000000000000000004030040a400,46⟩,
  ⟨[10,9,9],0x4,0x8020b400,47⟩,
  ⟨[10,10,6],0x45,0x19000000000000000000000000000000000000000000000000000000000000000000000c0300406000,49⟩]
def gateData17 : Array RowGate := #[
  ⟨[10,10,7],0x85,0x941900000000000000000000000000000000000000000000000000000000000000000000020400209000,50⟩,
  ⟨[10,10,8],0x4,0x8020b400,51⟩,
  ⟨[10,10,9],0x4,0x10040c800,52⟩,
  ⟨[10,10,10],0x3,0x200800,53⟩,
  ⟨[10,11,16],0x2,0x800,62⟩,
  ⟨[10,12,15],0x2,0x800,72⟩,
  ⟨[10,13,14],0x2,0x800,82⟩,
  ⟨[11,6,5],0x109,0xec430e83500000000000000000000000000000000000000000000000000000000004200401004010000000000,34⟩,
  ⟨[11,7,4],0x109,0xfc3e0d435000000000000000000000000000000000000000000000000000000000001004010e4010000000000,36⟩,
  ⟨[11,7,6],0xc7,0x410f0350000000000000000000000000000000000000000000000000000000000000000c100040300000000,37⟩,
  ⟨[11,8,3],0xc9,0x3b0e835000000000000000000000000000000000000000000000000000000000001004010e4010000000000,38⟩,
  ⟨[11,8,5],0xc8,0x410f0350000000000000000000000000000000000000000000000000000000000000300c100400300000000,39⟩,
  ⟨[11,8,8],0x4,0x400406800,40⟩,
  ⟨[11,8,11],0x4,0x8020b800,42⟩,
  ⟨[11,9,2],0xc9,0x360d43500000000000000000000000000000000000000000000000000000000001004010004000000000000,43⟩,
  ⟨[11,9,4],0xc8,0x410f0350000000000000000000000000000000000000000000000000000000000000300c100400300000000,44⟩]
def gateData18 : Array RowGate := #[
  ⟨[11,9,7],0x4,0x80208400,45⟩,
  ⟨[11,9,8],0x4,0x30040a800,46⟩,
  ⟨[11,9,9],0x4,0x80209800,47⟩,
  ⟨[11,10,3],0xc7,0x3d0f03500000000000000000000000000000000000000000000000000000000000000010040100400000000,48⟩,
  ⟨[11,10,6],0x4,0x300406800,49⟩,
  ⟨[11,10,7],0x4,0x400207400,50⟩,
  ⟨[11,10,8],0x4,0x80209800,51⟩,
  ⟨[11,10,9],0x4,0x10040b800,52⟩,
  ⟨[11,10,10],0x3,0x200800,53⟩,
  ⟨[11,11,2],0xc7,0x380dc3500000000000000000000000000000000000000000000000000000000000000009008020000000000,54⟩,
  ⟨[11,11,6],0x4,0x400207400,55⟩,
  ⟨[11,11,7],0x4,0x80209800,56⟩,
  ⟨[11,11,8],0x4,0x8020b800,57⟩,
  ⟨[11,11,9],0x4,0x8020cc00,58⟩,
  ⟨[11,11,10],0x1,0x0,59⟩,
  ⟨[11,11,11],0x1,0x0,60⟩]
def gateData19 : Array RowGate := #[
  ⟨[11,11,13],0x2,0x800,61⟩,
  ⟨[11,12,8],0x4,0x8090cc00,66⟩,
  ⟨[11,12,11],0x3,0x200800,69⟩,
  ⟨[11,12,13],0x2,0x5c00,71⟩,
  ⟨[12,8,8],0x4,0x400406c00,40⟩,
  ⟨[12,9,7],0x4,0x80208800,45⟩,
  ⟨[12,9,8],0x4,0x30040ac00,46⟩,
  ⟨[12,9,9],0x4,0x80207800,47⟩,
  ⟨[12,10,6],0x4,0x300406c00,49⟩,
  ⟨[12,10,7],0x4,0x400205000,50⟩,
  ⟨[12,10,8],0x4,0x80207800,51⟩,
  ⟨[12,10,9],0x4,0x10040bc00,52⟩,
  ⟨[12,10,10],0x3,0x200800,53⟩,
  ⟨[12,11,6],0x4,0x400205000,55⟩,
  ⟨[12,11,7],0x4,0x80207800,56⟩,
  ⟨[12,11,8],0x3,0x20bc00,57⟩]
def gateData20 : Array RowGate := #[
  ⟨[12,11,9],0x3,0x20c000,58⟩,
  ⟨[12,11,10],0x1,0x0,59⟩,
  ⟨[12,11,11],0x1,0x0,60⟩,
  ⟨[12,12,5],0x4,0x240905000,63⟩,
  ⟨[12,12,6],0x4,0x80207800,64⟩,
  ⟨[12,12,7],0x3,0x909c00,65⟩,
  ⟨[12,12,8],0x3,0x90c000,66⟩,
  ⟨[12,12,9],0x3,0x200800,67⟩,
  ⟨[12,12,10],0x1,0x0,68⟩,
  ⟨[12,12,11],0x1,0x0,69⟩,
  ⟨[12,12,12],0x2,0x800,70⟩,
  ⟨[13,8,8],0x4,0x400407000,40⟩,
  ⟨[13,9,7],0x4,0x80208c00,45⟩,
  ⟨[13,9,8],0x4,0x10040b000,46⟩,
  ⟨[13,9,9],0x4,0x80207c00,47⟩,
  ⟨[13,10,6],0x4,0x300407000,49⟩]
def gateData21 : Array RowGate := #[
  ⟨[13,10,7],0x4,0x80205400,50⟩,
  ⟨[13,10,8],0x4,0x80207c00,51⟩,
  ⟨[13,10,9],0x1,0x0,52⟩,
  ⟨[13,10,10],0x1,0x0,53⟩,
  ⟨[13,11,6],0x4,0x80205400,55⟩,
  ⟨[13,11,7],0x3,0x207c00,56⟩,
  ⟨[13,11,8],0x1,0x0,57⟩,
  ⟨[13,11,9],0x1,0x0,58⟩,
  ⟨[13,11,10],0x1,0x0,59⟩,
  ⟨[13,11,11],0x1,0x0,60⟩,
  ⟨[13,12,5],0x4,0x240905400,63⟩,
  ⟨[13,12,6],0x3,0x207c00,64⟩,
  ⟨[13,12,7],0x1,0x0,65⟩,
  ⟨[13,12,8],0x1,0x0,66⟩,
  ⟨[13,12,9],0x1,0x0,67⟩,
  ⟨[13,12,10],0x1,0x0,68⟩]
def gateData22 : Array RowGate := #[
  ⟨[13,12,11],0x1,0x0,69⟩,
  ⟨[13,12,12],0x1,0x0,70⟩,
  ⟨[13,13,5],0x3,0x1705800,73⟩,
  ⟨[13,13,6],0x1,0x0,74⟩,
  ⟨[13,13,7],0x1,0x0,75⟩,
  ⟨[13,13,8],0x1,0x0,76⟩,
  ⟨[13,13,9],0x1,0x0,77⟩,
  ⟨[13,13,10],0x1,0x0,78⟩,
  ⟨[13,13,11],0x1,0x0,79⟩,
  ⟨[13,13,12],0x1,0x0,80⟩,
  ⟨[13,13,13],0x1,0x0,81⟩,
  ⟨[14,8,8],0x1,0x0,40⟩,
  ⟨[14,9,7],0x1,0x0,45⟩,
  ⟨[14,9,8],0x1,0x0,46⟩,
  ⟨[14,9,9],0x1,0x0,47⟩,
  ⟨[14,10,6],0x1,0x0,49⟩]
def gateData23 : Array RowGate := #[
  ⟨[14,10,7],0x1,0x0,50⟩,
  ⟨[14,10,8],0x1,0x0,51⟩,
  ⟨[14,10,9],0x1,0x0,52⟩,
  ⟨[14,10,10],0x1,0x0,53⟩,
  ⟨[14,11,6],0x1,0x0,55⟩,
  ⟨[14,11,7],0x1,0x0,56⟩,
  ⟨[14,11,8],0x1,0x0,57⟩,
  ⟨[14,11,9],0x1,0x0,58⟩,
  ⟨[14,11,10],0x1,0x0,59⟩,
  ⟨[14,11,11],0x2,0x800,60⟩,
  ⟨[14,12,5],0x1,0x0,63⟩,
  ⟨[14,12,6],0x1,0x0,64⟩,
  ⟨[14,12,7],0x1,0x0,65⟩,
  ⟨[14,12,8],0x1,0x0,66⟩,
  ⟨[14,12,9],0x1,0x0,67⟩,
  ⟨[14,12,10],0x1,0x0,68⟩]
def gateData24 : Array RowGate := #[
  ⟨[14,12,11],0x1,0x0,69⟩,
  ⟨[14,12,12],0x1,0x0,70⟩,
  ⟨[14,13,5],0x1,0x0,73⟩,
  ⟨[14,13,6],0x1,0x0,74⟩,
  ⟨[14,13,7],0x1,0x0,75⟩,
  ⟨[14,13,8],0x1,0x0,76⟩,
  ⟨[14,13,9],0x1,0x0,77⟩,
  ⟨[14,13,10],0x1,0x0,78⟩,
  ⟨[14,13,11],0x1,0x0,79⟩,
  ⟨[14,13,12],0x1,0x0,80⟩,
  ⟨[14,13,13],0x1,0x0,81⟩,
  ⟨[14,14,5],0x1,0x0,83⟩,
  ⟨[14,14,6],0x1,0x0,84⟩,
  ⟨[14,14,7],0x1,0x0,85⟩,
  ⟨[14,14,8],0x1,0x0,86⟩,
  ⟨[14,14,9],0x1,0x0,87⟩]
def gateData25 : Array RowGate := #[
  ⟨[14,14,10],0x1,0x0,88⟩,
  ⟨[14,14,11],0x1,0x0,89⟩,
  ⟨[14,14,12],0x1,0x0,90⟩,
  ⟨[14,14,13],0x1,0x0,91⟩,
  ⟨[14,14,14],0x1,0x0,92⟩,
  ⟨[15,8,8],0x1,0x0,40⟩,
  ⟨[15,9,7],0x1,0x0,45⟩,
  ⟨[15,9,8],0x1,0x0,46⟩,
  ⟨[15,9,9],0x1,0x0,47⟩,
  ⟨[15,10,6],0x1,0x0,49⟩,
  ⟨[15,10,7],0x1,0x0,50⟩,
  ⟨[15,10,8],0x1,0x0,51⟩,
  ⟨[15,10,9],0x1,0x0,52⟩,
  ⟨[15,10,10],0x1,0x0,53⟩,
  ⟨[15,11,6],0x1,0x0,55⟩,
  ⟨[15,11,7],0x1,0x0,56⟩]
def gateData26 : Array RowGate := #[
  ⟨[15,11,8],0x1,0x0,57⟩,
  ⟨[15,11,9],0x1,0x0,58⟩,
  ⟨[15,11,10],0x1,0x0,59⟩,
  ⟨[15,11,11],0x1,0x0,60⟩,
  ⟨[15,12,5],0x1,0x0,63⟩,
  ⟨[15,12,6],0x1,0x0,64⟩,
  ⟨[15,12,7],0x1,0x0,65⟩,
  ⟨[15,12,8],0x1,0x0,66⟩,
  ⟨[15,12,9],0x1,0x0,67⟩,
  ⟨[15,12,10],0x1,0x0,68⟩,
  ⟨[15,12,11],0x1,0x0,69⟩,
  ⟨[15,12,12],0x1,0x0,70⟩,
  ⟨[15,13,5],0x1,0x0,73⟩,
  ⟨[15,13,6],0x1,0x0,74⟩,
  ⟨[15,13,7],0x1,0x0,75⟩,
  ⟨[15,13,8],0x1,0x0,76⟩]
def gateData27 : Array RowGate := #[
  ⟨[15,13,9],0x1,0x0,77⟩,
  ⟨[15,13,10],0x1,0x0,78⟩,
  ⟨[15,13,11],0x1,0x0,79⟩,
  ⟨[15,13,12],0x1,0x0,80⟩,
  ⟨[15,13,13],0x1,0x0,81⟩,
  ⟨[15,14,5],0x1,0x0,83⟩,
  ⟨[15,14,6],0x1,0x0,84⟩,
  ⟨[15,14,7],0x1,0x0,85⟩,
  ⟨[15,14,8],0x1,0x0,86⟩,
  ⟨[15,14,9],0x1,0x0,87⟩,
  ⟨[15,14,10],0x1,0x0,88⟩,
  ⟨[15,14,11],0x1,0x0,89⟩,
  ⟨[15,14,12],0x1,0x0,90⟩,
  ⟨[15,14,13],0x1,0x0,91⟩,
  ⟨[15,15,4],0x1,0x0,93⟩,
  ⟨[15,15,5],0x1,0x0,94⟩]
def gateData28 : Array RowGate := #[
  ⟨[15,15,6],0x1,0x0,95⟩,
  ⟨[15,15,7],0x1,0x0,96⟩,
  ⟨[15,15,8],0x1,0x0,97⟩,
  ⟨[15,15,9],0x1,0x0,98⟩,
  ⟨[15,15,10],0x1,0x0,99⟩,
  ⟨[15,15,11],0x1,0x0,100⟩,
  ⟨[15,15,12],0x1,0x0,101⟩,
  ⟨[16,8,8],0x1,0x0,40⟩,
  ⟨[16,9,7],0x1,0x0,45⟩,
  ⟨[16,9,8],0x1,0x0,46⟩,
  ⟨[16,9,9],0x1,0x0,47⟩,
  ⟨[16,10,6],0x1,0x0,49⟩,
  ⟨[16,10,7],0x1,0x0,50⟩,
  ⟨[16,10,8],0x1,0x0,51⟩,
  ⟨[16,10,9],0x1,0x0,52⟩,
  ⟨[16,10,10],0x1,0x0,53⟩]
def gateData29 : Array RowGate := #[
  ⟨[16,11,6],0x1,0x0,55⟩,
  ⟨[16,11,7],0x1,0x0,56⟩,
  ⟨[16,11,8],0x1,0x0,57⟩,
  ⟨[16,11,9],0x1,0x0,58⟩,
  ⟨[16,11,10],0x1,0x0,59⟩,
  ⟨[16,11,11],0x1,0x0,60⟩,
  ⟨[16,12,5],0x1,0x0,63⟩,
  ⟨[16,12,6],0x1,0x0,64⟩,
  ⟨[16,12,7],0x1,0x0,65⟩,
  ⟨[16,12,8],0x1,0x0,66⟩,
  ⟨[16,12,9],0x1,0x0,67⟩,
  ⟨[16,12,10],0x1,0x0,68⟩,
  ⟨[16,12,11],0x1,0x0,69⟩,
  ⟨[16,12,12],0x1,0x0,70⟩,
  ⟨[16,13,5],0x1,0x0,73⟩,
  ⟨[16,13,6],0x1,0x0,74⟩]
def gateData30 : Array RowGate := #[
  ⟨[16,13,7],0x1,0x0,75⟩,
  ⟨[16,13,8],0x1,0x0,76⟩,
  ⟨[16,13,9],0x1,0x0,77⟩,
  ⟨[16,13,10],0x1,0x0,78⟩,
  ⟨[16,13,11],0x1,0x0,79⟩,
  ⟨[16,13,12],0x1,0x0,80⟩,
  ⟨[16,14,5],0x1,0x0,83⟩,
  ⟨[16,14,6],0x1,0x0,84⟩,
  ⟨[16,14,7],0x1,0x0,85⟩,
  ⟨[16,14,8],0x1,0x0,86⟩,
  ⟨[16,14,9],0x1,0x0,87⟩,
  ⟨[16,14,10],0x1,0x0,88⟩,
  ⟨[16,14,11],0x1,0x0,89⟩,
  ⟨[16,15,4],0x1,0x0,93⟩,
  ⟨[16,15,5],0x1,0x0,94⟩,
  ⟨[16,15,6],0x1,0x0,95⟩]
def gateData31 : Array RowGate := #[
  ⟨[16,15,7],0x1,0x0,96⟩,
  ⟨[16,15,8],0x1,0x0,97⟩,
  ⟨[16,15,9],0x1,0x0,98⟩,
  ⟨[16,15,10],0x1,0x0,99⟩,
  ⟨[16,16,4],0x1,0x0,105⟩,
  ⟨[16,16,5],0x1,0x0,106⟩,
  ⟨[16,16,6],0x1,0x0,107⟩,
  ⟨[16,16,7],0x1,0x0,108⟩,
  ⟨[16,16,8],0x1,0x0,109⟩,
  ⟨[16,16,9],0x1,0x0,110⟩,
  ⟨[17,8,8],0x1,0x0,40⟩,
  ⟨[17,9,7],0x1,0x0,45⟩,
  ⟨[17,9,8],0x1,0x0,46⟩,
  ⟨[17,9,9],0x1,0x0,47⟩,
  ⟨[17,10,6],0x1,0x0,49⟩,
  ⟨[17,10,7],0x1,0x0,50⟩]
def gateData32 : Array RowGate := #[
  ⟨[17,10,8],0x1,0x0,51⟩,
  ⟨[17,10,9],0x1,0x0,52⟩,
  ⟨[17,10,10],0x1,0x0,53⟩,
  ⟨[17,11,6],0x1,0x0,55⟩,
  ⟨[17,11,7],0x1,0x0,56⟩,
  ⟨[17,11,8],0x1,0x0,57⟩,
  ⟨[17,11,9],0x1,0x0,58⟩,
  ⟨[17,11,10],0x1,0x0,59⟩,
  ⟨[17,11,11],0x1,0x0,60⟩,
  ⟨[17,12,5],0x1,0x0,63⟩,
  ⟨[17,12,6],0x1,0x0,64⟩,
  ⟨[17,12,7],0x1,0x0,65⟩,
  ⟨[17,12,8],0x1,0x0,66⟩,
  ⟨[17,12,9],0x1,0x0,67⟩,
  ⟨[17,12,10],0x1,0x0,68⟩,
  ⟨[17,12,11],0x1,0x0,69⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,13,5],0x1,0x0,73⟩,
  ⟨[17,13,6],0x1,0x0,74⟩,
  ⟨[17,13,7],0x1,0x0,75⟩,
  ⟨[17,13,8],0x1,0x0,76⟩,
  ⟨[17,13,9],0x1,0x0,77⟩,
  ⟨[17,13,10],0x1,0x0,78⟩,
  ⟨[17,14,5],0x1,0x0,83⟩,
  ⟨[17,14,6],0x1,0x0,84⟩,
  ⟨[17,14,7],0x1,0x0,85⟩,
  ⟨[17,14,8],0x1,0x0,86⟩,
  ⟨[17,14,9],0x1,0x0,87⟩,
  ⟨[17,15,4],0x1,0x0,93⟩,
  ⟨[17,15,5],0x1,0x0,94⟩,
  ⟨[17,15,6],0x1,0x0,95⟩,
  ⟨[17,15,7],0x1,0x0,96⟩,
  ⟨[17,15,8],0x1,0x0,97⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,16,4],0x1,0x0,105⟩,
  ⟨[17,16,5],0x1,0x0,106⟩,
  ⟨[17,16,6],0x1,0x0,107⟩,
  ⟨[17,16,7],0x1,0x0,108⟩,
  ⟨[17,17,4],0x1,0x0,118⟩,
  ⟨[17,17,5],0x1,0x0,119⟩,
  ⟨[17,17,6],0x1,0x0,120⟩,
  ⟨[18,8,8],0x1,0x0,40⟩,
  ⟨[18,9,7],0x1,0x0,45⟩,
  ⟨[18,9,8],0x1,0x0,46⟩,
  ⟨[18,9,9],0x1,0x0,47⟩,
  ⟨[18,10,6],0x1,0x0,49⟩,
  ⟨[18,10,7],0x1,0x0,50⟩,
  ⟨[18,10,8],0x1,0x0,51⟩,
  ⟨[18,10,9],0x1,0x0,52⟩,
  ⟨[18,10,10],0x1,0x0,53⟩]
def gateData35 : Array RowGate := #[
  ⟨[18,11,6],0x1,0x0,55⟩,
  ⟨[18,11,7],0x1,0x0,56⟩,
  ⟨[18,11,8],0x1,0x0,57⟩,
  ⟨[18,11,9],0x1,0x0,58⟩,
  ⟨[18,11,10],0x1,0x0,59⟩,
  ⟨[18,12,5],0x1,0x0,63⟩,
  ⟨[18,12,6],0x1,0x0,64⟩,
  ⟨[18,12,7],0x1,0x0,65⟩,
  ⟨[18,12,8],0x1,0x0,66⟩,
  ⟨[18,12,9],0x1,0x0,67⟩,
  ⟨[18,13,5],0x1,0x0,73⟩,
  ⟨[18,13,6],0x1,0x0,74⟩,
  ⟨[18,13,7],0x1,0x0,75⟩,
  ⟨[18,13,8],0x1,0x0,76⟩,
  ⟨[18,14,5],0x1,0x0,83⟩,
  ⟨[18,14,6],0x1,0x0,84⟩]
def gateData36 : Array RowGate := #[
  ⟨[18,14,7],0x1,0x0,85⟩,
  ⟨[18,15,4],0x1,0x0,93⟩,
  ⟨[18,15,5],0x1,0x0,94⟩,
  ⟨[18,15,6],0x1,0x0,95⟩,
  ⟨[18,16,4],0x1,0x0,105⟩,
  ⟨[18,16,5],0x1,0x0,106⟩,
  ⟨[18,17,4],0x1,0x0,118⟩,
  ⟨[19,8,8],0x1,0x0,40⟩,
  ⟨[19,9,7],0x1,0x0,45⟩,
  ⟨[19,9,8],0x1,0x0,46⟩,
  ⟨[19,9,9],0x1,0x0,47⟩,
  ⟨[19,10,6],0x1,0x0,49⟩,
  ⟨[19,10,7],0x1,0x0,50⟩,
  ⟨[19,10,8],0x1,0x0,51⟩,
  ⟨[19,10,9],0x1,0x0,52⟩,
  ⟨[19,11,6],0x1,0x0,55⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,11,7],0x1,0x0,56⟩,
  ⟨[19,11,8],0x1,0x0,57⟩,
  ⟨[19,12,5],0x1,0x0,63⟩,
  ⟨[19,12,6],0x1,0x0,64⟩,
  ⟨[19,12,7],0x1,0x0,65⟩,
  ⟨[19,13,5],0x1,0x0,73⟩,
  ⟨[19,13,6],0x1,0x0,74⟩,
  ⟨[19,14,5],0x1,0x0,83⟩,
  ⟨[19,15,4],0x1,0x0,93⟩,
  ⟨[19,19,19],0x1,0x0,163⟩,
  ⟨[20,8,8],0x1,0x0,40⟩,
  ⟨[20,9,7],0x1,0x0,45⟩,
  ⟨[20,9,8],0x1,0x0,46⟩,
  ⟨[20,10,6],0x1,0x0,49⟩,
  ⟨[20,10,7],0x1,0x0,50⟩,
  ⟨[20,11,6],0x1,0x0,55⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,12,5],0x1,0x0,63⟩,
  ⟨[20,19,18],0x1,0x0,162⟩,
  ⟨[20,20,17],0x1,0x0,178⟩,
  ⟨[21,18,18],0x1,0x0,146⟩,
  ⟨[21,19,17],0x1,0x0,161⟩,
  ⟨[21,20,16],0x1,0x0,177⟩,
  ⟨[21,21,15],0x1,0x0,191⟩,
  ⟨[22,18,17],0x1,0x0,145⟩,
  ⟨[22,19,16],0x1,0x0,160⟩,
  ⟨[22,20,15],0x1,0x0,176⟩,
  ⟨[22,21,14],0x1,0x0,190⟩,
  ⟨[22,22,13],0x1,0x0,202⟩,
  ⟨[23,17,17],0x1,0x0,131⟩,
  ⟨[23,18,16],0x1,0x0,144⟩,
  ⟨[23,19,15],0x1,0x0,159⟩,
  ⟨[23,20,14],0x1,0x0,175⟩]
def gateData39 : Array RowGate := #[
  ⟨[23,21,13],0x1,0x0,189⟩,
  ⟨[23,22,12],0x1,0x0,201⟩,
  ⟨[23,23,11],0x1,0x0,211⟩,
  ⟨[24,17,16],0x1,0x0,130⟩,
  ⟨[24,18,15],0x1,0x0,143⟩,
  ⟨[24,19,14],0x1,0x0,158⟩,
  ⟨[24,20,13],0x1,0x0,174⟩,
  ⟨[24,21,12],0x1,0x0,188⟩,
  ⟨[24,22,11],0x1,0x0,200⟩,
  ⟨[24,23,10],0x1,0x0,210⟩,
  ⟨[24,24,9],0x1,0x0,218⟩,
  ⟨[25,16,16],0x1,0x0,117⟩,
  ⟨[25,17,15],0x1,0x0,129⟩,
  ⟨[25,18,14],0x1,0x0,142⟩,
  ⟨[25,19,13],0x1,0x0,157⟩,
  ⟨[25,20,12],0x1,0x0,173⟩]
def gateData40 : Array RowGate := #[
  ⟨[25,21,11],0x1,0x0,187⟩,
  ⟨[25,22,10],0x1,0x0,199⟩,
  ⟨[25,23,9],0x1,0x0,209⟩,
  ⟨[25,24,8],0x1,0x0,217⟩,
  ⟨[25,25,7],0x1,0x0,223⟩,
  ⟨[26,16,15],0x1,0x0,116⟩,
  ⟨[26,17,14],0x1,0x0,128⟩,
  ⟨[26,18,13],0x1,0x0,141⟩,
  ⟨[26,19,12],0x1,0x0,156⟩,
  ⟨[26,20,11],0x1,0x0,172⟩,
  ⟨[26,21,10],0x1,0x0,186⟩,
  ⟨[26,22,9],0x1,0x0,198⟩,
  ⟨[26,23,8],0x1,0x0,208⟩,
  ⟨[26,24,7],0x1,0x0,216⟩,
  ⟨[26,25,6],0x1,0x0,222⟩,
  ⟨[26,26,5],0x1,0x0,226⟩]
def gateData41 : Array RowGate := #[
  ⟨[27,15,15],0x1,0x0,104⟩,
  ⟨[27,16,14],0x1,0x0,115⟩,
  ⟨[27,17,13],0x1,0x0,127⟩,
  ⟨[27,18,12],0x1,0x0,140⟩,
  ⟨[27,19,11],0x1,0x0,155⟩,
  ⟨[27,20,10],0x1,0x0,171⟩,
  ⟨[27,21,9],0x1,0x0,185⟩,
  ⟨[27,22,8],0x1,0x0,197⟩,
  ⟨[27,23,7],0x1,0x0,207⟩,
  ⟨[27,24,6],0x1,0x0,215⟩,
  ⟨[27,25,5],0x1,0x0,221⟩,
  ⟨[27,26,4],0x1,0x0,225⟩,
  ⟨[27,27,3],0x1,0x0,227⟩,
  ⟨[28,15,14],0x1,0x0,103⟩,
  ⟨[28,16,13],0x1,0x0,114⟩,
  ⟨[28,17,12],0x1,0x0,126⟩]
def gateData42 : Array RowGate := #[
  ⟨[28,18,11],0x1,0x0,139⟩,
  ⟨[28,19,10],0x1,0x0,154⟩,
  ⟨[28,20,9],0x1,0x0,170⟩,
  ⟨[28,21,8],0x1,0x0,184⟩,
  ⟨[28,22,7],0x1,0x0,196⟩,
  ⟨[28,23,6],0x1,0x0,206⟩,
  ⟨[28,24,5],0x1,0x0,214⟩,
  ⟨[28,25,4],0x1,0x0,220⟩,
  ⟨[28,26,3],0x1,0x0,224⟩,
  ⟨[29,14,14],0x1,0x0,92⟩,
  ⟨[29,15,13],0x1,0x0,102⟩,
  ⟨[29,16,12],0x1,0x0,113⟩,
  ⟨[29,17,11],0x1,0x0,125⟩,
  ⟨[29,18,10],0x1,0x0,138⟩,
  ⟨[29,19,9],0x1,0x0,153⟩,
  ⟨[29,20,8],0x1,0x0,169⟩]
def gateData43 : Array RowGate := #[
  ⟨[29,21,7],0x1,0x0,183⟩,
  ⟨[29,22,6],0x1,0x0,195⟩,
  ⟨[29,23,5],0x1,0x0,205⟩,
  ⟨[29,24,4],0x1,0x0,213⟩,
  ⟨[29,25,3],0x1,0x0,219⟩,
  ⟨[30,14,13],0x1,0x0,91⟩,
  ⟨[30,15,12],0x1,0x0,101⟩,
  ⟨[30,16,11],0x1,0x0,112⟩,
  ⟨[30,17,10],0x1,0x0,124⟩,
  ⟨[30,18,9],0x1,0x0,137⟩,
  ⟨[30,19,8],0x1,0x0,152⟩,
  ⟨[30,20,7],0x1,0x0,168⟩,
  ⟨[30,21,6],0x1,0x0,182⟩,
  ⟨[30,22,5],0x1,0x0,194⟩,
  ⟨[30,23,4],0x1,0x0,204⟩,
  ⟨[30,24,3],0x1,0x0,212⟩]
def gateData44 : Array RowGate := #[
  ⟨[31,13,13],0x1,0x0,81⟩,
  ⟨[31,14,12],0x1,0x0,90⟩,
  ⟨[31,15,11],0x1,0x0,100⟩,
  ⟨[31,16,10],0x1,0x0,111⟩,
  ⟨[31,17,9],0x1,0x0,123⟩,
  ⟨[31,18,8],0x1,0x0,136⟩,
  ⟨[31,19,7],0x1,0x0,151⟩,
  ⟨[31,20,6],0x1,0x0,167⟩,
  ⟨[31,21,5],0x1,0x0,181⟩,
  ⟨[31,22,4],0x1,0x0,193⟩,
  ⟨[31,23,3],0x1,0x0,203⟩,
  ⟨[32,13,12],0x1,0x0,80⟩,
  ⟨[32,14,11],0x1,0x0,89⟩,
  ⟨[32,15,10],0x1,0x0,99⟩,
  ⟨[32,16,9],0x1,0x0,110⟩,
  ⟨[32,17,8],0x1,0x0,122⟩]
def gateData45 : Array RowGate := #[
  ⟨[32,18,7],0x1,0x0,135⟩,
  ⟨[32,19,6],0x1,0x0,150⟩,
  ⟨[32,20,5],0x1,0x0,166⟩,
  ⟨[32,21,4],0x1,0x0,180⟩,
  ⟨[32,22,3],0x1,0x0,192⟩,
  ⟨[33,12,12],0x1,0x0,70⟩,
  ⟨[33,13,11],0x1,0x0,79⟩,
  ⟨[33,14,10],0x1,0x0,88⟩,
  ⟨[33,15,9],0x1,0x0,98⟩,
  ⟨[33,16,8],0x1,0x0,109⟩,
  ⟨[33,17,7],0x1,0x0,121⟩,
  ⟨[33,18,6],0x1,0x0,134⟩,
  ⟨[33,19,5],0x1,0x0,149⟩,
  ⟨[33,20,4],0x1,0x0,165⟩,
  ⟨[33,21,3],0x1,0x0,179⟩,
  ⟨[34,12,11],0x1,0x0,69⟩]
def gateData46 : Array RowGate := #[
  ⟨[34,13,10],0x1,0x0,78⟩,
  ⟨[34,14,9],0x1,0x0,87⟩,
  ⟨[34,15,8],0x1,0x0,97⟩,
  ⟨[34,16,7],0x1,0x0,108⟩,
  ⟨[34,17,6],0x1,0x0,120⟩,
  ⟨[34,18,5],0x1,0x0,133⟩,
  ⟨[34,19,4],0x1,0x0,148⟩,
  ⟨[34,20,3],0x1,0x0,164⟩,
  ⟨[35,11,11],0x1,0x0,60⟩,
  ⟨[35,12,10],0x1,0x0,68⟩,
  ⟨[35,13,9],0x1,0x0,77⟩,
  ⟨[35,14,8],0x1,0x0,86⟩,
  ⟨[35,15,7],0x1,0x0,96⟩,
  ⟨[35,16,6],0x1,0x0,107⟩,
  ⟨[35,17,5],0x1,0x0,119⟩,
  ⟨[35,18,4],0x1,0x0,132⟩]
def gateData47 : Array RowGate := #[
  ⟨[35,19,3],0x1,0x0,147⟩,
  ⟨[36,11,10],0x1,0x0,59⟩,
  ⟨[36,12,9],0x1,0x0,67⟩,
  ⟨[36,13,8],0x1,0x0,76⟩,
  ⟨[36,14,7],0x1,0x0,85⟩,
  ⟨[36,15,6],0x1,0x0,95⟩,
  ⟨[36,16,5],0x1,0x0,106⟩,
  ⟨[36,17,4],0x1,0x0,118⟩,
  ⟨[37,10,10],0x1,0x0,53⟩,
  ⟨[37,11,9],0x1,0x0,58⟩,
  ⟨[37,12,8],0x1,0x0,66⟩,
  ⟨[37,13,7],0x1,0x0,75⟩,
  ⟨[37,14,6],0x1,0x0,84⟩,
  ⟨[37,15,5],0x1,0x0,94⟩,
  ⟨[37,16,4],0x1,0x0,105⟩,
  ⟨[38,10,9],0x1,0x0,52⟩]
def gateData48 : Array RowGate := #[
  ⟨[38,11,8],0x1,0x0,57⟩,
  ⟨[38,12,7],0x1,0x0,65⟩,
  ⟨[38,13,6],0x1,0x0,74⟩,
  ⟨[38,14,5],0x1,0x0,83⟩,
  ⟨[38,15,4],0x1,0x0,93⟩,
  ⟨[39,9,9],0x1,0x0,47⟩,
  ⟨[39,10,8],0x1,0x0,51⟩,
  ⟨[39,11,7],0x1,0x0,56⟩,
  ⟨[39,12,6],0x1,0x0,64⟩,
  ⟨[39,13,5],0x1,0x0,73⟩,
  ⟨[40,9,8],0x1,0x0,46⟩,
  ⟨[40,10,7],0x1,0x0,50⟩,
  ⟨[40,11,6],0x1,0x0,55⟩,
  ⟨[40,12,5],0x1,0x0,63⟩,
  ⟨[41,8,8],0x1,0x0,40⟩,
  ⟨[41,9,7],0x1,0x0,45⟩]
def gateData49 : Array RowGate := #[
  ⟨[41,10,6],0x1,0x0,49⟩,
  ⟨[8,8,4,4],0x108,0x3c0e0340d0000000000000000000000000000000000000000000000000000000000000100c004010000000000,255⟩,
  ⟨[8,8,5,3],0x108,0x3c0e0340d0000000000000000000000000000000000000000000000000000000000000100c004010000000000,256⟩,
  ⟨[8,8,5,4],0x108,0x481204c0d00000000000000000000000000000000000000000000000000000000000000401030010000000000,257⟩,
  ⟨[8,8,6,2],0x108,0x3c0e0340d0000000000000000000000000000000000000000000000000000000000000100c004010000000000,258⟩,
  ⟨[8,8,6,3],0x108,0x481204c0d00000000000000000000000000000000000000000000000000000000000001004030010000000000,259⟩,
  ⟨[8,8,7,2],0x107,0x48120440d00000000000000000000000000000000000000000000000000000000000000004030100040000000,260⟩,
  ⟨[8,8,8,8],0x3,0x100400,261⟩,
  ⟨[8,8,8,9],0x3,0x200800,262⟩,
  ⟨[8,11,8,11],0x2,0x800,285⟩,
  ⟨[9,8,8,8],0x3,0x100400,261⟩,
  ⟨[9,9,8,8],0x3,0x100400,263⟩,
  ⟨[9,9,9,7],0x3,0x100400,264⟩,
  ⟨[9,9,9,8],0x1,0x0,265⟩,
  ⟨[9,9,9,9],0x2,0x800,266⟩,
  ⟨[9,11,11,9],0x2,0x800,301⟩]
def gateData50 : Array RowGate := #[
  ⟨[9,12,10,9],0x2,0x800,315⟩,
  ⟨[9,13,9,9],0x2,0x800,334⟩,
  ⟨[10,8,8,8],0x1,0x0,261⟩,
  ⟨[10,9,8,8],0x3,0x100400,263⟩,
  ⟨[10,9,9,7],0x3,0x100400,264⟩,
  ⟨[10,9,9,8],0x2,0x400,265⟩,
  ⟨[10,9,9,9],0x2,0x800,266⟩,
  ⟨[10,10,8,8],0x2,0x800,267⟩,
  ⟨[10,10,9,7],0x2,0x800,268⟩,
  ⟨[10,10,9,8],0x2,0x400,269⟩,
  ⟨[10,10,9,9],0x1,0x0,270⟩,
  ⟨[10,10,10,6],0x2,0x800,271⟩,
  ⟨[10,10,10,7],0x2,0x400,272⟩,
  ⟨[10,10,10,8],0x1,0x0,273⟩,
  ⟨[10,10,10,9],0x1,0x0,274⟩,
  ⟨[10,10,10,10],0x1,0x0,275⟩]
def gateData51 : Array RowGate := #[
  ⟨[10,10,11,16],0x1,0x0,276⟩,
  ⟨[10,10,12,15],0x1,0x0,277⟩,
  ⟨[10,10,13,14],0x1,0x0,278⟩,
  ⟨[10,11,12,8],0x2,0x800,305⟩,
  ⟨[10,13,10,8],0x2,0x800,337⟩,
  ⟨[11,8,8,8],0x1,0x0,261⟩,
  ⟨[11,9,8,8],0x1,0x0,263⟩,
  ⟨[11,9,9,7],0x1,0x0,264⟩,
  ⟨[11,9,9,8],0x1,0x0,265⟩,
  ⟨[11,9,9,9],0x1,0x0,266⟩,
  ⟨[11,10,8,8],0x1,0x0,267⟩,
  ⟨[11,10,9,7],0x1,0x0,268⟩,
  ⟨[11,10,9,8],0x1,0x0,269⟩,
  ⟨[11,10,9,9],0x1,0x0,270⟩,
  ⟨[11,10,10,6],0x1,0x0,271⟩,
  ⟨[11,10,10,7],0x1,0x0,272⟩]
def gateData52 : Array RowGate := #[
  ⟨[11,10,10,8],0x1,0x0,273⟩,
  ⟨[11,10,10,9],0x1,0x0,274⟩,
  ⟨[11,11,6,5],0x3,0x202000,279⟩,
  ⟨[11,11,7,4],0x3,0x202000,280⟩,
  ⟨[11,11,7,6],0x3,0x402800,281⟩,
  ⟨[11,11,8,3],0x3,0x902000,282⟩,
  ⟨[11,11,8,5],0x3,0x202c00,283⟩,
  ⟨[11,11,8,8],0x1,0x0,284⟩,
  ⟨[11,11,9,2],0x3,0x902000,286⟩,
  ⟨[11,11,9,4],0x3,0x202c00,287⟩,
  ⟨[11,11,9,7],0x1,0x0,288⟩,
  ⟨[11,11,9,8],0x1,0x0,289⟩,
  ⟨[11,11,9,9],0x1,0x0,290⟩,
  ⟨[11,11,10,3],0x3,0x402800,291⟩,
  ⟨[11,11,10,6],0x1,0x0,292⟩,
  ⟨[11,11,10,7],0x1,0x0,293⟩]
def gateData53 : Array RowGate := #[
  ⟨[11,11,10,8],0x1,0x0,294⟩,
  ⟨[11,11,10,9],0x1,0x0,295⟩,
  ⟨[11,11,10,10],0x1,0x0,296⟩,
  ⟨[11,11,11,2],0x3,0x200800,297⟩,
  ⟨[11,11,11,6],0x1,0x0,298⟩,
  ⟨[11,11,11,7],0x1,0x0,299⟩,
  ⟨[11,11,11,8],0x1,0x0,300⟩,
  ⟨[11,11,11,9],0x1,0x0,301⟩,
  ⟨[11,11,12,13],0x1,0x0,307⟩,
  ⟨[11,12,12,12],0x1,0x0,330⟩,
  ⟨[11,14,11,11],0x1,0x0,377⟩,
  ⟨[12,8,8,8],0x1,0x0,261⟩,
  ⟨[12,9,8,8],0x1,0x0,263⟩,
  ⟨[12,9,9,7],0x1,0x0,264⟩,
  ⟨[12,9,9,8],0x1,0x0,265⟩,
  ⟨[12,9,9,9],0x1,0x0,266⟩]
def gateData54 : Array RowGate := #[
  ⟨[12,10,8,8],0x1,0x0,267⟩,
  ⟨[12,10,9,7],0x1,0x0,268⟩,
  ⟨[12,10,9,8],0x1,0x0,269⟩,
  ⟨[12,10,9,9],0x1,0x0,270⟩,
  ⟨[12,10,10,6],0x1,0x0,271⟩,
  ⟨[12,10,10,7],0x1,0x0,272⟩,
  ⟨[12,10,10,8],0x1,0x0,273⟩,
  ⟨[12,10,10,9],0x1,0x0,274⟩,
  ⟨[12,11,8,8],0x1,0x0,284⟩,
  ⟨[12,11,9,7],0x1,0x0,288⟩,
  ⟨[12,11,9,8],0x1,0x0,289⟩,
  ⟨[12,11,9,9],0x1,0x0,290⟩,
  ⟨[12,11,10,6],0x1,0x0,292⟩,
  ⟨[12,11,10,7],0x1,0x0,293⟩,
  ⟨[12,11,10,8],0x1,0x0,294⟩,
  ⟨[12,11,10,9],0x1,0x0,295⟩]
def gateData55 : Array RowGate := #[
  ⟨[12,11,10,10],0x1,0x0,296⟩,
  ⟨[12,11,11,6],0x1,0x0,298⟩,
  ⟨[12,11,11,7],0x1,0x0,299⟩,
  ⟨[12,11,11,8],0x1,0x0,300⟩,
  ⟨[12,11,11,9],0x1,0x0,301⟩,
  ⟨[12,11,12,11],0x1,0x0,306⟩,
  ⟨[12,12,8,8],0x1,0x0,308⟩,
  ⟨[12,12,9,7],0x1,0x0,309⟩,
  ⟨[12,12,9,8],0x1,0x0,310⟩,
  ⟨[12,12,9,9],0x1,0x0,311⟩,
  ⟨[12,12,10,6],0x1,0x0,312⟩,
  ⟨[12,12,10,7],0x1,0x0,313⟩,
  ⟨[12,12,10,8],0x1,0x0,314⟩,
  ⟨[12,12,10,9],0x1,0x0,315⟩,
  ⟨[12,12,10,10],0x1,0x0,316⟩,
  ⟨[12,12,11,6],0x1,0x0,317⟩]
def gateData56 : Array RowGate := #[
  ⟨[12,12,11,7],0x1,0x0,318⟩,
  ⟨[12,12,11,8],0x1,0x0,319⟩,
  ⟨[12,12,11,9],0x1,0x0,320⟩,
  ⟨[12,12,12,5],0x1,0x0,323⟩,
  ⟨[12,12,12,6],0x1,0x0,324⟩,
  ⟨[12,12,12,7],0x1,0x0,325⟩,
  ⟨[12,12,12,8],0x1,0x0,326⟩,
  ⟨[12,12,12,9],0x1,0x0,327⟩,
  ⟨[13,8,8,8],0x1,0x0,261⟩,
  ⟨[13,9,8,8],0x1,0x0,263⟩,
  ⟨[13,9,9,7],0x1,0x0,264⟩,
  ⟨[13,9,9,8],0x1,0x0,265⟩,
  ⟨[13,9,9,9],0x1,0x0,266⟩,
  ⟨[13,10,8,8],0x1,0x0,267⟩,
  ⟨[13,10,9,7],0x1,0x0,268⟩,
  ⟨[13,10,9,8],0x1,0x0,269⟩]
def gateData57 : Array RowGate := #[
  ⟨[13,10,9,9],0x1,0x0,270⟩,
  ⟨[13,10,10,6],0x1,0x0,271⟩,
  ⟨[13,10,10,7],0x1,0x0,272⟩,
  ⟨[13,10,10,8],0x1,0x0,273⟩,
  ⟨[13,10,10,9],0x1,0x0,274⟩,
  ⟨[13,11,8,8],0x1,0x0,284⟩,
  ⟨[13,11,9,7],0x1,0x0,288⟩,
  ⟨[13,11,9,8],0x1,0x0,289⟩,
  ⟨[13,11,9,9],0x1,0x0,290⟩,
  ⟨[13,11,10,6],0x1,0x0,292⟩,
  ⟨[13,11,10,7],0x1,0x0,293⟩,
  ⟨[13,11,10,8],0x1,0x0,294⟩,
  ⟨[13,11,10,9],0x1,0x0,295⟩,
  ⟨[13,11,10,10],0x1,0x0,296⟩,
  ⟨[13,11,11,6],0x1,0x0,298⟩,
  ⟨[13,11,11,7],0x1,0x0,299⟩]
def gateData58 : Array RowGate := #[
  ⟨[13,11,11,8],0x1,0x0,300⟩,
  ⟨[13,11,11,9],0x1,0x0,301⟩,
  ⟨[13,12,8,8],0x1,0x0,308⟩,
  ⟨[13,12,9,7],0x1,0x0,309⟩,
  ⟨[13,12,9,8],0x1,0x0,310⟩,
  ⟨[13,12,9,9],0x1,0x0,311⟩,
  ⟨[13,12,10,6],0x1,0x0,312⟩,
  ⟨[13,12,10,7],0x1,0x0,313⟩,
  ⟨[13,12,10,8],0x1,0x0,314⟩,
  ⟨[13,12,10,9],0x1,0x0,315⟩,
  ⟨[13,12,11,6],0x1,0x0,317⟩,
  ⟨[13,12,11,7],0x1,0x0,318⟩,
  ⟨[13,12,11,8],0x1,0x0,319⟩,
  ⟨[13,12,12,5],0x1,0x0,323⟩,
  ⟨[13,12,12,6],0x1,0x0,324⟩,
  ⟨[13,12,12,7],0x1,0x0,325⟩]
def gateData59 : Array RowGate := #[
  ⟨[13,13,8,8],0x1,0x0,331⟩,
  ⟨[13,13,9,7],0x1,0x0,332⟩,
  ⟨[13,13,9,8],0x1,0x0,333⟩,
  ⟨[13,13,9,9],0x1,0x0,334⟩,
  ⟨[13,13,10,6],0x1,0x0,335⟩,
  ⟨[13,13,10,7],0x1,0x0,336⟩,
  ⟨[13,13,10,8],0x1,0x0,337⟩,
  ⟨[13,13,11,6],0x1,0x0,340⟩,
  ⟨[13,13,11,7],0x1,0x0,341⟩,
  ⟨[13,13,12,5],0x1,0x0,346⟩,
  ⟨[13,13,12,6],0x1,0x0,347⟩,
  ⟨[13,13,13,5],0x1,0x0,354⟩,
  ⟨[14,8,8,8],0x1,0x0,261⟩,
  ⟨[14,9,8,8],0x1,0x0,263⟩,
  ⟨[14,9,9,7],0x1,0x0,264⟩,
  ⟨[14,9,9,8],0x1,0x0,265⟩]
def gateData60 : Array RowGate := #[
  ⟨[14,9,9,9],0x1,0x0,266⟩,
  ⟨[14,10,8,8],0x1,0x0,267⟩,
  ⟨[14,10,9,7],0x1,0x0,268⟩,
  ⟨[14,10,9,8],0x1,0x0,269⟩,
  ⟨[14,10,9,9],0x1,0x0,270⟩,
  ⟨[14,10,10,6],0x1,0x0,271⟩,
  ⟨[14,10,10,7],0x1,0x0,272⟩,
  ⟨[14,10,10,8],0x1,0x0,273⟩,
  ⟨[14,10,10,9],0x1,0x0,274⟩,
  ⟨[14,11,8,8],0x1,0x0,284⟩,
  ⟨[14,11,9,7],0x1,0x0,288⟩,
  ⟨[14,11,9,8],0x1,0x0,289⟩,
  ⟨[14,11,9,9],0x1,0x0,290⟩,
  ⟨[14,11,10,6],0x1,0x0,292⟩,
  ⟨[14,11,10,7],0x1,0x0,293⟩,
  ⟨[14,11,10,8],0x1,0x0,294⟩]
def gateData61 : Array RowGate := #[
  ⟨[14,11,11,6],0x1,0x0,298⟩,
  ⟨[14,11,11,7],0x1,0x0,299⟩,
  ⟨[14,12,8,8],0x1,0x0,308⟩,
  ⟨[14,12,9,7],0x1,0x0,309⟩,
  ⟨[14,12,9,8],0x1,0x0,310⟩,
  ⟨[14,12,10,6],0x1,0x0,312⟩,
  ⟨[14,12,10,7],0x1,0x0,313⟩,
  ⟨[14,12,11,6],0x1,0x0,317⟩,
  ⟨[14,12,12,5],0x1,0x0,323⟩,
  ⟨[14,13,8,8],0x1,0x0,331⟩,
  ⟨[14,13,9,7],0x1,0x0,332⟩,
  ⟨[14,13,10,6],0x1,0x0,335⟩,
  ⟨[15,8,8,8],0x1,0x0,261⟩,
  ⟨[15,9,8,8],0x1,0x0,263⟩,
  ⟨[15,9,9,7],0x1,0x0,264⟩,
  ⟨[15,9,9,8],0x1,0x0,265⟩]
def gateData62 : Array RowGate := #[
  ⟨[15,9,9,9],0x1,0x0,266⟩,
  ⟨[15,10,8,8],0x1,0x0,267⟩,
  ⟨[15,10,9,7],0x1,0x0,268⟩,
  ⟨[15,10,9,8],0x1,0x0,269⟩,
  ⟨[15,10,10,6],0x1,0x0,271⟩,
  ⟨[15,10,10,7],0x1,0x0,272⟩,
  ⟨[15,11,8,8],0x1,0x0,284⟩,
  ⟨[15,11,9,7],0x1,0x0,288⟩,
  ⟨[15,11,10,6],0x1,0x0,292⟩,
  ⟨[15,14,14,14],0x1,0x0,404⟩,
  ⟨[15,15,14,13],0x1,0x0,445⟩,
  ⟨[15,15,15,12],0x1,0x0,454⟩,
  ⟨[16,8,8,8],0x1,0x0,261⟩,
  ⟨[16,9,8,8],0x1,0x0,263⟩,
  ⟨[16,9,9,7],0x1,0x0,264⟩,
  ⟨[16,14,14,13],0x1,0x0,403⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,15,13,13],0x1,0x0,436⟩,
  ⟨[16,15,14,12],0x1,0x0,444⟩,
  ⟨[16,15,15,11],0x1,0x0,453⟩,
  ⟨[16,16,13,12],0x1,0x0,485⟩,
  ⟨[16,16,14,11],0x1,0x0,492⟩,
  ⟨[16,16,15,10],0x1,0x0,499⟩,
  ⟨[16,16,16,9],0x1,0x0,505⟩,
  ⟨[17,14,13,13],0x1,0x0,394⟩,
  ⟨[17,14,14,12],0x1,0x0,402⟩,
  ⟨[17,15,13,12],0x1,0x0,435⟩,
  ⟨[17,15,14,11],0x1,0x0,443⟩,
  ⟨[17,15,15,10],0x1,0x0,452⟩,
  ⟨[17,16,12,12],0x1,0x0,477⟩,
  ⟨[17,16,13,11],0x1,0x0,484⟩,
  ⟨[17,16,14,10],0x1,0x0,491⟩,
  ⟨[17,16,15,9],0x1,0x0,498⟩]
def gateData64 : Array RowGate := #[
  ⟨[17,16,16,8],0x1,0x0,504⟩,
  ⟨[17,17,12,11],0x1,0x0,527⟩,
  ⟨[17,17,13,10],0x1,0x0,533⟩,
  ⟨[17,17,14,9],0x1,0x0,538⟩,
  ⟨[17,17,15,8],0x1,0x0,543⟩,
  ⟨[17,17,16,7],0x1,0x0,547⟩,
  ⟨[17,17,17,6],0x1,0x0,550⟩,
  ⟨[18,13,13,13],0x1,0x0,362⟩,
  ⟨[18,14,13,12],0x1,0x0,393⟩,
  ⟨[18,14,14,11],0x1,0x0,401⟩,
  ⟨[18,15,12,12],0x1,0x0,427⟩,
  ⟨[18,15,13,11],0x1,0x0,434⟩,
  ⟨[18,15,14,10],0x1,0x0,442⟩,
  ⟨[18,15,15,9],0x1,0x0,451⟩,
  ⟨[18,16,12,11],0x1,0x0,476⟩,
  ⟨[18,16,13,10],0x1,0x0,483⟩]
def gateData65 : Array RowGate := #[
  ⟨[18,16,14,9],0x1,0x0,490⟩,
  ⟨[18,16,15,8],0x1,0x0,497⟩,
  ⟨[18,16,16,7],0x1,0x0,503⟩,
  ⟨[18,17,11,11],0x1,0x0,520⟩,
  ⟨[18,17,12,10],0x1,0x0,526⟩,
  ⟨[18,17,13,9],0x1,0x0,532⟩,
  ⟨[18,17,14,8],0x1,0x0,537⟩,
  ⟨[18,17,15,7],0x1,0x0,542⟩,
  ⟨[18,17,16,6],0x1,0x0,546⟩,
  ⟨[18,17,17,5],0x1,0x0,549⟩,
  ⟨[18,18,11,10],0x1,0x0,564⟩,
  ⟨[18,18,12,9],0x1,0x0,569⟩,
  ⟨[18,18,13,8],0x1,0x0,573⟩,
  ⟨[18,18,14,7],0x1,0x0,576⟩,
  ⟨[18,18,15,6],0x1,0x0,579⟩,
  ⟨[18,18,16,5],0x1,0x0,581⟩]
def gateData66 : Array RowGate := #[
  ⟨[18,18,17,4],0x1,0x0,582⟩,
  ⟨[19,13,13,12],0x1,0x0,361⟩,
  ⟨[19,14,12,12],0x1,0x0,385⟩,
  ⟨[19,14,13,11],0x1,0x0,392⟩,
  ⟨[19,14,14,10],0x1,0x0,400⟩,
  ⟨[19,15,12,11],0x1,0x0,426⟩,
  ⟨[19,15,13,10],0x1,0x0,433⟩,
  ⟨[19,15,14,9],0x1,0x0,441⟩,
  ⟨[19,15,15,8],0x1,0x0,450⟩,
  ⟨[19,16,11,11],0x1,0x0,469⟩,
  ⟨[19,16,12,10],0x1,0x0,475⟩,
  ⟨[19,16,13,9],0x1,0x0,482⟩,
  ⟨[19,16,14,8],0x1,0x0,489⟩,
  ⟨[19,16,15,7],0x1,0x0,496⟩,
  ⟨[19,16,16,6],0x1,0x0,502⟩,
  ⟨[19,17,11,10],0x1,0x0,519⟩]
def gateData67 : Array RowGate := #[
  ⟨[19,17,12,9],0x1,0x0,525⟩,
  ⟨[19,17,13,8],0x1,0x0,531⟩,
  ⟨[19,17,14,7],0x1,0x0,536⟩,
  ⟨[19,17,15,6],0x1,0x0,541⟩,
  ⟨[19,17,16,5],0x1,0x0,545⟩,
  ⟨[19,17,17,4],0x1,0x0,548⟩,
  ⟨[19,18,10,10],0x1,0x0,559⟩,
  ⟨[19,18,11,9],0x1,0x0,563⟩,
  ⟨[19,18,12,8],0x1,0x0,568⟩,
  ⟨[19,18,13,7],0x1,0x0,572⟩,
  ⟨[19,18,14,6],0x1,0x0,575⟩,
  ⟨[19,18,15,5],0x1,0x0,578⟩,
  ⟨[19,18,16,4],0x1,0x0,580⟩,
  ⟨[19,19,10,9],0x1,0x0,590⟩,
  ⟨[19,19,11,8],0x1,0x0,593⟩,
  ⟨[19,19,12,7],0x1,0x0,596⟩]
def gateData68 : Array RowGate := #[
  ⟨[19,19,13,6],0x1,0x0,598⟩,
  ⟨[19,19,14,5],0x1,0x0,599⟩,
  ⟨[19,19,15,4],0x1,0x0,600⟩,
  ⟨[20,13,12,12],0x1,0x0,353⟩,
  ⟨[20,13,13,11],0x1,0x0,360⟩,
  ⟨[20,14,12,11],0x1,0x0,384⟩,
  ⟨[20,14,13,10],0x1,0x0,391⟩,
  ⟨[20,14,14,9],0x1,0x0,399⟩,
  ⟨[20,15,11,11],0x1,0x0,419⟩,
  ⟨[20,15,12,10],0x1,0x0,425⟩,
  ⟨[20,15,13,9],0x1,0x0,432⟩,
  ⟨[20,15,14,8],0x1,0x0,440⟩,
  ⟨[20,15,15,7],0x1,0x0,449⟩,
  ⟨[20,16,11,10],0x1,0x0,468⟩,
  ⟨[20,16,12,9],0x1,0x0,474⟩,
  ⟨[20,16,13,8],0x1,0x0,481⟩]
def gateData69 : Array RowGate := #[
  ⟨[20,16,14,7],0x1,0x0,488⟩,
  ⟨[20,16,15,6],0x1,0x0,495⟩,
  ⟨[20,16,16,5],0x1,0x0,501⟩,
  ⟨[20,17,10,10],0x1,0x0,514⟩,
  ⟨[20,17,11,9],0x1,0x0,518⟩,
  ⟨[20,17,12,8],0x1,0x0,524⟩,
  ⟨[20,17,13,7],0x1,0x0,530⟩,
  ⟨[20,17,14,6],0x1,0x0,535⟩,
  ⟨[20,17,15,5],0x1,0x0,540⟩,
  ⟨[20,17,16,4],0x1,0x0,544⟩,
  ⟨[20,18,10,9],0x1,0x0,558⟩,
  ⟨[20,18,11,8],0x1,0x0,562⟩,
  ⟨[20,18,12,7],0x1,0x0,567⟩,
  ⟨[20,18,13,6],0x1,0x0,571⟩,
  ⟨[20,18,14,5],0x1,0x0,574⟩,
  ⟨[20,18,15,4],0x1,0x0,577⟩]
def gateData70 : Array RowGate := #[
  ⟨[20,19,9,9],0x1,0x0,586⟩,
  ⟨[20,19,10,8],0x1,0x0,589⟩,
  ⟨[20,19,11,7],0x1,0x0,592⟩,
  ⟨[20,19,12,6],0x1,0x0,595⟩,
  ⟨[20,19,13,5],0x1,0x0,597⟩,
  ⟨[20,20,9,8],0x1,0x0,604⟩,
  ⟨[20,20,10,7],0x1,0x0,606⟩,
  ⟨[20,20,11,6],0x1,0x0,607⟩,
  ⟨[20,20,12,5],0x1,0x0,608⟩,
  ⟨[21,12,12,12],0x1,0x0,330⟩,
  ⟨[21,13,12,11],0x1,0x0,352⟩,
  ⟨[21,13,13,10],0x1,0x0,359⟩,
  ⟨[21,14,11,11],0x1,0x0,377⟩,
  ⟨[21,14,12,10],0x1,0x0,383⟩,
  ⟨[21,14,13,9],0x1,0x0,390⟩,
  ⟨[21,14,14,8],0x1,0x0,398⟩]
def gateData71 : Array RowGate := #[
  ⟨[21,15,11,10],0x1,0x0,418⟩,
  ⟨[21,15,12,9],0x1,0x0,424⟩,
  ⟨[21,15,13,8],0x1,0x0,431⟩,
  ⟨[21,15,14,7],0x1,0x0,439⟩,
  ⟨[21,15,15,6],0x1,0x0,448⟩,
  ⟨[21,16,10,10],0x1,0x0,463⟩,
  ⟨[21,16,11,9],0x1,0x0,467⟩,
  ⟨[21,16,12,8],0x1,0x0,473⟩,
  ⟨[21,16,13,7],0x1,0x0,480⟩,
  ⟨[21,16,14,6],0x1,0x0,487⟩,
  ⟨[21,16,15,5],0x1,0x0,494⟩,
  ⟨[21,16,16,4],0x1,0x0,500⟩,
  ⟨[21,17,10,9],0x1,0x0,513⟩,
  ⟨[21,17,11,8],0x1,0x0,517⟩,
  ⟨[21,17,12,7],0x1,0x0,523⟩,
  ⟨[21,17,13,6],0x1,0x0,529⟩]
def gateData72 : Array RowGate := #[
  ⟨[21,17,14,5],0x1,0x0,534⟩,
  ⟨[21,17,15,4],0x1,0x0,539⟩,
  ⟨[21,18,9,9],0x1,0x0,554⟩,
  ⟨[21,18,10,8],0x1,0x0,557⟩,
  ⟨[21,18,11,7],0x1,0x0,561⟩,
  ⟨[21,18,12,6],0x1,0x0,566⟩,
  ⟨[21,18,13,5],0x1,0x0,570⟩,
  ⟨[21,19,9,8],0x1,0x0,585⟩,
  ⟨[21,19,10,7],0x1,0x0,588⟩,
  ⟨[21,19,11,6],0x1,0x0,591⟩,
  ⟨[21,19,12,5],0x1,0x0,594⟩,
  ⟨[21,20,8,8],0x1,0x0,602⟩,
  ⟨[21,20,9,7],0x1,0x0,603⟩,
  ⟨[21,20,10,6],0x1,0x0,605⟩,
  ⟨[22,12,12,11],0x1,0x0,329⟩,
  ⟨[22,13,11,11],0x1,0x0,345⟩]
def gateData73 : Array RowGate := #[
  ⟨[22,13,12,10],0x1,0x0,351⟩,
  ⟨[22,13,13,9],0x1,0x0,358⟩,
  ⟨[22,14,11,10],0x1,0x0,376⟩,
  ⟨[22,14,12,9],0x1,0x0,382⟩,
  ⟨[22,14,13,8],0x1,0x0,389⟩,
  ⟨[22,14,14,7],0x1,0x0,397⟩,
  ⟨[22,15,10,10],0x1,0x0,413⟩,
  ⟨[22,15,11,9],0x1,0x0,417⟩,
  ⟨[22,15,12,8],0x1,0x0,423⟩,
  ⟨[22,15,13,7],0x1,0x0,430⟩,
  ⟨[22,15,14,6],0x1,0x0,438⟩,
  ⟨[22,15,15,5],0x1,0x0,447⟩,
  ⟨[22,16,10,9],0x1,0x0,462⟩,
  ⟨[22,16,11,8],0x1,0x0,466⟩,
  ⟨[22,16,12,7],0x1,0x0,472⟩,
  ⟨[22,16,13,6],0x1,0x0,479⟩]
def gateData74 : Array RowGate := #[
  ⟨[22,16,14,5],0x1,0x0,486⟩,
  ⟨[22,16,15,4],0x1,0x0,493⟩,
  ⟨[22,17,9,9],0x1,0x0,509⟩,
  ⟨[22,17,10,8],0x1,0x0,512⟩,
  ⟨[22,17,11,7],0x1,0x0,516⟩,
  ⟨[22,17,12,6],0x1,0x0,522⟩,
  ⟨[22,17,13,5],0x1,0x0,528⟩,
  ⟨[22,18,9,8],0x1,0x0,553⟩,
  ⟨[22,18,10,7],0x1,0x0,556⟩,
  ⟨[22,18,11,6],0x1,0x0,560⟩,
  ⟨[22,18,12,5],0x1,0x0,565⟩,
  ⟨[22,19,8,8],0x1,0x0,583⟩,
  ⟨[22,19,9,7],0x1,0x0,584⟩,
  ⟨[22,19,10,6],0x1,0x0,587⟩,
  ⟨[23,12,11,11],0x1,0x0,322⟩,
  ⟨[23,12,12,10],0x1,0x0,328⟩]
def gateData75 : Array RowGate := #[
  ⟨[23,13,11,10],0x1,0x0,344⟩,
  ⟨[23,13,12,9],0x1,0x0,350⟩,
  ⟨[23,13,13,8],0x1,0x0,357⟩,
  ⟨[23,14,10,10],0x1,0x0,371⟩,
  ⟨[23,14,11,9],0x1,0x0,375⟩,
  ⟨[23,14,12,8],0x1,0x0,381⟩,
  ⟨[23,14,13,7],0x1,0x0,388⟩,
  ⟨[23,14,14,6],0x1,0x0,396⟩,
  ⟨[23,15,10,9],0x1,0x0,412⟩,
  ⟨[23,15,11,8],0x1,0x0,416⟩,
  ⟨[23,15,12,7],0x1,0x0,422⟩,
  ⟨[23,15,13,6],0x1,0x0,429⟩,
  ⟨[23,15,14,5],0x1,0x0,437⟩,
  ⟨[23,15,15,4],0x1,0x0,446⟩,
  ⟨[23,16,9,9],0x1,0x0,458⟩,
  ⟨[23,16,10,8],0x1,0x0,461⟩]
def gateData76 : Array RowGate := #[
  ⟨[23,16,11,7],0x1,0x0,465⟩,
  ⟨[23,16,12,6],0x1,0x0,471⟩,
  ⟨[23,16,13,5],0x1,0x0,478⟩,
  ⟨[23,17,9,8],0x1,0x0,508⟩,
  ⟨[23,17,10,7],0x1,0x0,511⟩,
  ⟨[23,17,11,6],0x1,0x0,515⟩,
  ⟨[23,17,12,5],0x1,0x0,521⟩,
  ⟨[23,18,8,8],0x1,0x0,551⟩,
  ⟨[23,18,9,7],0x1,0x0,552⟩,
  ⟨[23,18,10,6],0x1,0x0,555⟩,
  ⟨[24,11,11,11],0x1,0x0,303⟩,
  ⟨[24,12,11,10],0x1,0x0,321⟩,
  ⟨[24,12,12,9],0x1,0x0,327⟩,
  ⟨[24,13,10,10],0x1,0x0,339⟩,
  ⟨[24,13,11,9],0x1,0x0,343⟩,
  ⟨[24,13,12,8],0x1,0x0,349⟩]
def gateData77 : Array RowGate := #[
  ⟨[24,13,13,7],0x1,0x0,356⟩,
  ⟨[24,14,10,9],0x1,0x0,370⟩,
  ⟨[24,14,11,8],0x1,0x0,374⟩,
  ⟨[24,14,12,7],0x1,0x0,380⟩,
  ⟨[24,14,13,6],0x1,0x0,387⟩,
  ⟨[24,14,14,5],0x1,0x0,395⟩,
  ⟨[24,15,9,9],0x1,0x0,408⟩,
  ⟨[24,15,10,8],0x1,0x0,411⟩,
  ⟨[24,15,11,7],0x1,0x0,415⟩,
  ⟨[24,15,12,6],0x1,0x0,421⟩,
  ⟨[24,15,13,5],0x1,0x0,428⟩,
  ⟨[24,16,9,8],0x1,0x0,457⟩,
  ⟨[24,16,10,7],0x1,0x0,460⟩,
  ⟨[24,16,11,6],0x1,0x0,464⟩,
  ⟨[24,16,12,5],0x1,0x0,470⟩,
  ⟨[24,17,8,8],0x1,0x0,506⟩]
def gateData78 : Array RowGate := #[
  ⟨[24,17,9,7],0x1,0x0,507⟩,
  ⟨[24,17,10,6],0x1,0x0,510⟩,
  ⟨[25,11,11,10],0x1,0x0,302⟩,
  ⟨[25,12,10,10],0x1,0x0,316⟩,
  ⟨[25,12,11,9],0x1,0x0,320⟩,
  ⟨[25,12,12,8],0x1,0x0,326⟩,
  ⟨[25,13,10,9],0x1,0x0,338⟩,
  ⟨[25,13,11,8],0x1,0x0,342⟩,
  ⟨[25,13,12,7],0x1,0x0,348⟩,
  ⟨[25,13,13,6],0x1,0x0,355⟩,
  ⟨[25,14,9,9],0x1,0x0,366⟩,
  ⟨[25,14,10,8],0x1,0x0,369⟩,
  ⟨[25,14,11,7],0x1,0x0,373⟩,
  ⟨[25,14,12,6],0x1,0x0,379⟩,
  ⟨[25,14,13,5],0x1,0x0,386⟩,
  ⟨[25,15,9,8],0x1,0x0,407⟩]
def gateData79 : Array RowGate := #[
  ⟨[25,15,10,7],0x1,0x0,410⟩,
  ⟨[25,15,11,6],0x1,0x0,414⟩,
  ⟨[25,15,12,5],0x1,0x0,420⟩,
  ⟨[25,16,8,8],0x1,0x0,455⟩,
  ⟨[25,16,9,7],0x1,0x0,456⟩,
  ⟨[25,16,10,6],0x1,0x0,459⟩,
  ⟨[26,11,10,10],0x1,0x0,296⟩,
  ⟨[26,11,11,9],0x1,0x0,301⟩,
  ⟨[26,12,10,9],0x1,0x0,315⟩,
  ⟨[26,12,11,8],0x1,0x0,319⟩,
  ⟨[26,12,12,7],0x1,0x0,325⟩,
  ⟨[26,13,9,9],0x1,0x0,334⟩,
  ⟨[26,13,10,8],0x1,0x0,337⟩,
  ⟨[26,13,11,7],0x1,0x0,341⟩,
  ⟨[26,13,12,6],0x1,0x0,347⟩,
  ⟨[26,13,13,5],0x1,0x0,354⟩]
def gateData80 : Array RowGate := #[
  ⟨[26,14,9,8],0x1,0x0,365⟩,
  ⟨[26,14,10,7],0x1,0x0,368⟩,
  ⟨[26,14,11,6],0x1,0x0,372⟩,
  ⟨[26,14,12,5],0x1,0x0,378⟩,
  ⟨[26,15,8,8],0x1,0x0,405⟩,
  ⟨[26,15,9,7],0x1,0x0,406⟩,
  ⟨[26,15,10,6],0x1,0x0,409⟩,
  ⟨[27,10,10,10],0x1,0x0,275⟩,
  ⟨[27,11,10,9],0x1,0x0,295⟩,
  ⟨[27,11,11,8],0x1,0x0,300⟩,
  ⟨[27,12,9,9],0x1,0x0,311⟩,
  ⟨[27,12,10,8],0x1,0x0,314⟩,
  ⟨[27,12,11,7],0x1,0x0,318⟩,
  ⟨[27,12,12,6],0x1,0x0,324⟩,
  ⟨[27,13,9,8],0x1,0x0,333⟩,
  ⟨[27,13,10,7],0x1,0x0,336⟩]
def gateData81 : Array RowGate := #[
  ⟨[27,13,11,6],0x1,0x0,340⟩,
  ⟨[27,13,12,5],0x1,0x0,346⟩,
  ⟨[27,14,8,8],0x1,0x0,363⟩,
  ⟨[27,14,9,7],0x1,0x0,364⟩,
  ⟨[27,14,10,6],0x1,0x0,367⟩,
  ⟨[28,10,10,9],0x1,0x0,274⟩,
  ⟨[28,11,9,9],0x1,0x0,290⟩,
  ⟨[28,11,10,8],0x1,0x0,294⟩,
  ⟨[28,11,11,7],0x1,0x0,299⟩,
  ⟨[28,12,9,8],0x1,0x0,310⟩,
  ⟨[28,12,10,7],0x1,0x0,313⟩,
  ⟨[28,12,11,6],0x1,0x0,317⟩,
  ⟨[28,12,12,5],0x1,0x0,323⟩,
  ⟨[28,13,8,8],0x1,0x0,331⟩,
  ⟨[28,13,9,7],0x1,0x0,332⟩,
  ⟨[28,13,10,6],0x1,0x0,335⟩]
def gateData82 : Array RowGate := #[
  ⟨[29,10,9,9],0x1,0x0,270⟩,
  ⟨[29,10,10,8],0x1,0x0,273⟩,
  ⟨[29,11,9,8],0x1,0x0,289⟩,
  ⟨[29,11,10,7],0x1,0x0,293⟩,
  ⟨[29,11,11,6],0x1,0x0,298⟩,
  ⟨[29,12,8,8],0x1,0x0,308⟩,
  ⟨[29,12,9,7],0x1,0x0,309⟩,
  ⟨[29,12,10,6],0x1,0x0,312⟩,
  ⟨[30,9,9,9],0x1,0x0,266⟩,
  ⟨[30,10,9,8],0x1,0x0,269⟩,
  ⟨[30,10,10,7],0x1,0x0,272⟩,
  ⟨[30,11,8,8],0x1,0x0,284⟩,
  ⟨[30,11,9,7],0x1,0x0,288⟩,
  ⟨[30,11,10,6],0x1,0x0,292⟩,
  ⟨[31,9,9,8],0x1,0x0,265⟩,
  ⟨[31,10,8,8],0x1,0x0,267⟩]
def gateData83 : Array RowGate := #[
  ⟨[31,10,9,7],0x1,0x0,268⟩,
  ⟨[31,10,10,6],0x1,0x0,271⟩,
  ⟨[32,9,8,8],0x1,0x0,263⟩,
  ⟨[32,9,9,7],0x1,0x0,264⟩,
  ⟨[33,8,8,8],0x1,0x0,261⟩,
  ⟨[8,8,8,4,4],0x44,0x500000000000000000000000000000000000000000000000000000000000000000000000100400c00,785⟩,
  ⟨[8,8,8,5,3],0x44,0x500000000000000000000000000000000000000000000000000000000000000000000000100400c00,786⟩,
  ⟨[8,8,8,5,4],0x4,0x100401c00,787⟩,
  ⟨[8,8,8,6,2],0x44,0x500000000000000000000000000000000000000000000000000000000000000000000000100400c00,788⟩,
  ⟨[8,8,8,6,3],0x4,0x100201c00,789⟩,
  ⟨[8,8,8,7,2],0x44,0x500000000000000000000000000000000000000000000000000000000000000000000000040401800,790⟩,
  ⟨[8,8,8,8,8],0x1,0x0,791⟩,
  ⟨[8,8,8,8,9],0x1,0x0,792⟩,
  ⟨[8,10,11,12,8],0x1,0x0,819⟩,
  ⟨[8,10,13,10,8],0x1,0x0,820⟩,
  ⟨[9,8,8,8,8],0x1,0x0,791⟩]
def gateData84 : Array RowGate := #[
  ⟨[9,9,8,8,8],0x1,0x0,794⟩,
  ⟨[9,9,9,8,8],0x1,0x0,795⟩,
  ⟨[9,9,9,9,7],0x1,0x0,796⟩,
  ⟨[9,9,9,9,9],0x1,0x0,798⟩,
  ⟨[9,9,11,11,9],0x1,0x0,799⟩,
  ⟨[9,9,12,10,9],0x1,0x0,800⟩,
  ⟨[9,9,13,9,9],0x1,0x0,801⟩,
  ⟨[10,8,8,8,8],0x1,0x0,791⟩,
  ⟨[10,9,8,8,8],0x1,0x0,794⟩,
  ⟨[10,9,9,8,8],0x1,0x0,795⟩,
  ⟨[10,9,9,9,7],0x1,0x0,796⟩,
  ⟨[10,9,9,9,9],0x1,0x0,798⟩,
  ⟨[10,10,9,8,8],0x1,0x0,803⟩,
  ⟨[10,10,9,9,7],0x1,0x0,804⟩,
  ⟨[10,10,9,9,8],0x1,0x0,805⟩,
  ⟨[10,10,9,9,9],0x1,0x0,806⟩]
def gateData85 : Array RowGate := #[
  ⟨[10,10,10,8,8],0x1,0x0,807⟩,
  ⟨[10,10,10,9,7],0x1,0x0,808⟩,
  ⟨[10,10,10,9,8],0x1,0x0,809⟩,
  ⟨[10,10,10,10,6],0x1,0x0,811⟩,
  ⟨[10,10,10,10,7],0x1,0x0,812⟩,
  ⟨[10,10,10,11,16],0x1,0x0,816⟩,
  ⟨[10,10,10,12,15],0x1,0x0,817⟩,
  ⟨[10,10,10,13,14],0x1,0x0,818⟩,
  ⟨[10,11,11,12,13],0x1,0x0,856⟩,
  ⟨[10,11,12,12,12],0x1,0x0,857⟩,
  ⟨[10,11,14,11,11],0x1,0x0,858⟩,
  ⟨[11,8,8,8,8],0x1,0x0,791⟩,
  ⟨[11,8,11,8,11],0x1,0x0,793⟩,
  ⟨[11,9,8,8,8],0x1,0x0,794⟩,
  ⟨[11,9,9,8,8],0x1,0x0,795⟩,
  ⟨[11,9,9,9,7],0x1,0x0,796⟩]
def gateData86 : Array RowGate := #[
  ⟨[11,10,9,8,8],0x1,0x0,803⟩,
  ⟨[11,10,9,9,7],0x1,0x0,804⟩,
  ⟨[11,11,11,6,5],0x1,0x0,834⟩,
  ⟨[11,11,11,7,4],0x1,0x0,835⟩,
  ⟨[11,11,11,7,6],0x1,0x0,836⟩,
  ⟨[11,11,11,8,3],0x1,0x0,837⟩,
  ⟨[11,11,11,8,5],0x1,0x0,838⟩,
  ⟨[11,11,11,9,2],0x1,0x0,840⟩,
  ⟨[11,11,11,9,4],0x1,0x0,841⟩,
  ⟨[11,11,11,10,3],0x1,0x0,845⟩,
  ⟨[11,11,11,11,2],0x1,0x0,851⟩,
  ⟨[11,12,11,12,11],0x1,0x0,885⟩,
  ⟨[12,8,8,8,8],0x1,0x0,791⟩,
  ⟨[12,9,8,8,8],0x1,0x0,794⟩,
  ⟨[12,12,12,12,9],0x1,0x0,903⟩,
  ⟨[13,12,12,10,10],0x1,0x0,894⟩]
def gateData87 : Array RowGate := #[
  ⟨[13,12,12,11,9],0x1,0x0,898⟩,
  ⟨[13,12,12,12,8],0x1,0x0,902⟩,
  ⟨[13,13,11,10,10],0x1,0x0,925⟩,
  ⟨[13,13,11,11,9],0x1,0x0,929⟩,
  ⟨[13,13,12,10,9],0x1,0x0,937⟩,
  ⟨[13,13,12,11,8],0x1,0x0,940⟩,
  ⟨[13,13,12,12,7],0x1,0x0,943⟩,
  ⟨[13,13,13,9,9],0x1,0x0,947⟩,
  ⟨[13,13,13,10,8],0x1,0x0,950⟩,
  ⟨[13,13,13,11,7],0x1,0x0,952⟩,
  ⟨[13,13,13,12,6],0x1,0x0,954⟩,
  ⟨[13,13,13,13,5],0x1,0x0,955⟩,
  ⟨[14,12,11,10,10],0x1,0x0,880⟩,
  ⟨[14,12,11,11,9],0x1,0x0,884⟩,
  ⟨[14,12,12,10,9],0x1,0x0,893⟩,
  ⟨[14,12,12,11,8],0x1,0x0,897⟩]
def gateData88 : Array RowGate := #[
  ⟨[14,12,12,12,7],0x1,0x0,901⟩,
  ⟨[14,13,11,10,9],0x1,0x0,924⟩,
  ⟨[14,13,11,11,8],0x1,0x0,928⟩,
  ⟨[14,13,12,9,9],0x1,0x0,933⟩,
  ⟨[14,13,12,10,8],0x1,0x0,936⟩,
  ⟨[14,13,12,11,7],0x1,0x0,939⟩,
  ⟨[14,13,12,12,6],0x1,0x0,942⟩,
  ⟨[14,13,13,9,8],0x1,0x0,946⟩,
  ⟨[14,13,13,10,7],0x1,0x0,949⟩,
  ⟨[14,13,13,11,6],0x1,0x0,951⟩,
  ⟨[14,13,13,12,5],0x1,0x0,953⟩,
  ⟨[14,14,10,10,9],0x1,0x0,968⟩,
  ⟨[14,14,11,9,9],0x1,0x0,972⟩,
  ⟨[14,14,11,10,8],0x1,0x0,975⟩,
  ⟨[14,14,11,11,7],0x1,0x0,977⟩,
  ⟨[14,14,12,9,8],0x1,0x0,980⟩]
def gateData89 : Array RowGate := #[
  ⟨[14,14,12,10,7],0x1,0x0,982⟩,
  ⟨[14,14,12,11,6],0x1,0x0,983⟩,
  ⟨[14,14,12,12,5],0x1,0x0,984⟩,
  ⟨[14,14,13,8,8],0x1,0x0,985⟩,
  ⟨[14,14,13,9,7],0x1,0x0,986⟩,
  ⟨[14,14,13,10,6],0x1,0x0,987⟩,
  ⟨[15,11,11,10,10],0x1,0x0,850⟩,
  ⟨[15,11,11,11,9],0x1,0x0,855⟩,
  ⟨[15,12,11,10,9],0x1,0x0,879⟩,
  ⟨[15,12,11,11,8],0x1,0x0,883⟩,
  ⟨[15,12,12,9,9],0x1,0x0,889⟩,
  ⟨[15,12,12,10,8],0x1,0x0,892⟩,
  ⟨[15,12,12,11,7],0x1,0x0,896⟩,
  ⟨[15,12,12,12,6],0x1,0x0,900⟩,
  ⟨[15,13,10,10,9],0x1,0x0,916⟩,
  ⟨[15,13,11,9,9],0x1,0x0,920⟩]
def gateData90 : Array RowGate := #[
  ⟨[15,13,11,10,8],0x1,0x0,923⟩,
  ⟨[15,13,11,11,7],0x1,0x0,927⟩,
  ⟨[15,13,12,9,8],0x1,0x0,932⟩,
  ⟨[15,13,12,10,7],0x1,0x0,935⟩,
  ⟨[15,13,12,11,6],0x1,0x0,938⟩,
  ⟨[15,13,12,12,5],0x1,0x0,941⟩,
  ⟨[15,13,13,8,8],0x1,0x0,944⟩,
  ⟨[15,13,13,9,7],0x1,0x0,945⟩,
  ⟨[15,13,13,10,6],0x1,0x0,948⟩,
  ⟨[15,14,10,9,9],0x1,0x0,964⟩,
  ⟨[15,14,10,10,8],0x1,0x0,967⟩,
  ⟨[15,14,11,9,8],0x1,0x0,971⟩,
  ⟨[15,14,11,10,7],0x1,0x0,974⟩,
  ⟨[15,14,11,11,6],0x1,0x0,976⟩,
  ⟨[15,14,12,8,8],0x1,0x0,978⟩,
  ⟨[15,14,12,9,7],0x1,0x0,979⟩]
def gateData91 : Array RowGate := #[
  ⟨[15,14,12,10,6],0x1,0x0,981⟩,
  ⟨[15,15,9,9,9],0x1,0x0,992⟩,
  ⟨[15,15,10,9,8],0x1,0x0,995⟩,
  ⟨[15,15,10,10,7],0x1,0x0,997⟩,
  ⟨[15,15,11,8,8],0x1,0x0,998⟩,
  ⟨[15,15,11,9,7],0x1,0x0,999⟩,
  ⟨[15,15,11,10,6],0x1,0x0,1000⟩,
  ⟨[16,11,11,10,9],0x1,0x0,849⟩,
  ⟨[16,11,11,11,8],0x1,0x0,854⟩,
  ⟨[16,12,10,10,9],0x1,0x0,871⟩,
  ⟨[16,12,11,9,9],0x1,0x0,875⟩,
  ⟨[16,12,11,10,8],0x1,0x0,878⟩,
  ⟨[16,12,11,11,7],0x1,0x0,882⟩,
  ⟨[16,12,12,9,8],0x1,0x0,888⟩,
  ⟨[16,12,12,10,7],0x1,0x0,891⟩,
  ⟨[16,12,12,11,6],0x1,0x0,895⟩]
def gateData92 : Array RowGate := #[
  ⟨[16,12,12,12,5],0x1,0x0,899⟩,
  ⟨[16,13,10,9,9],0x1,0x0,912⟩,
  ⟨[16,13,10,10,8],0x1,0x0,915⟩,
  ⟨[16,13,11,9,8],0x1,0x0,919⟩,
  ⟨[16,13,11,10,7],0x1,0x0,922⟩,
  ⟨[16,13,11,11,6],0x1,0x0,926⟩,
  ⟨[16,13,12,8,8],0x1,0x0,930⟩,
  ⟨[16,13,12,9,7],0x1,0x0,931⟩,
  ⟨[16,13,12,10,6],0x1,0x0,934⟩,
  ⟨[16,14,9,9,9],0x1,0x0,960⟩,
  ⟨[16,14,10,9,8],0x1,0x0,963⟩,
  ⟨[16,14,10,10,7],0x1,0x0,966⟩,
  ⟨[16,14,11,8,8],0x1,0x0,969⟩,
  ⟨[16,14,11,9,7],0x1,0x0,970⟩,
  ⟨[16,14,11,10,6],0x1,0x0,973⟩,
  ⟨[16,15,9,9,8],0x1,0x0,991⟩]
def gateData93 : Array RowGate := #[
  ⟨[16,15,10,8,8],0x1,0x0,993⟩,
  ⟨[16,15,10,9,7],0x1,0x0,994⟩,
  ⟨[16,15,10,10,6],0x1,0x0,996⟩,
  ⟨[16,16,9,8,8],0x1,0x0,1005⟩,
  ⟨[16,16,9,9,7],0x1,0x0,1006⟩,
  ⟨[17,10,10,10,10],0x1,0x0,815⟩,
  ⟨[17,11,10,10,9],0x1,0x0,833⟩,
  ⟨[17,11,11,9,9],0x1,0x0,844⟩,
  ⟨[17,11,11,10,8],0x1,0x0,848⟩,
  ⟨[17,11,11,11,7],0x1,0x0,853⟩,
  ⟨[17,12,10,9,9],0x1,0x0,867⟩,
  ⟨[17,12,10,10,8],0x1,0x0,870⟩,
  ⟨[17,12,11,9,8],0x1,0x0,874⟩,
  ⟨[17,12,11,10,7],0x1,0x0,877⟩,
  ⟨[17,12,11,11,6],0x1,0x0,881⟩,
  ⟨[17,12,12,8,8],0x1,0x0,886⟩]
def gateData94 : Array RowGate := #[
  ⟨[17,12,12,9,7],0x1,0x0,887⟩,
  ⟨[17,12,12,10,6],0x1,0x0,890⟩,
  ⟨[17,13,9,9,9],0x1,0x0,908⟩,
  ⟨[17,13,10,9,8],0x1,0x0,911⟩,
  ⟨[17,13,10,10,7],0x1,0x0,914⟩,
  ⟨[17,13,11,8,8],0x1,0x0,917⟩,
  ⟨[17,13,11,9,7],0x1,0x0,918⟩,
  ⟨[17,13,11,10,6],0x1,0x0,921⟩,
  ⟨[17,14,9,9,8],0x1,0x0,959⟩,
  ⟨[17,14,10,8,8],0x1,0x0,961⟩,
  ⟨[17,14,10,9,7],0x1,0x0,962⟩,
  ⟨[17,14,10,10,6],0x1,0x0,965⟩,
  ⟨[17,15,9,8,8],0x1,0x0,989⟩,
  ⟨[17,15,9,9,7],0x1,0x0,990⟩,
  ⟨[17,16,8,8,8],0x1,0x0,1004⟩,
  ⟨[18,10,10,10,9],0x1,0x0,814⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,11,10,9,9],0x1,0x0,829⟩,
  ⟨[18,11,10,10,8],0x1,0x0,832⟩,
  ⟨[18,11,11,9,8],0x1,0x0,843⟩,
  ⟨[18,11,11,10,7],0x1,0x0,847⟩,
  ⟨[18,11,11,11,6],0x1,0x0,852⟩,
  ⟨[18,12,9,9,9],0x1,0x0,863⟩,
  ⟨[18,12,10,9,8],0x1,0x0,866⟩,
  ⟨[18,12,10,10,7],0x1,0x0,869⟩,
  ⟨[18,12,11,8,8],0x1,0x0,872⟩,
  ⟨[18,12,11,9,7],0x1,0x0,873⟩,
  ⟨[18,12,11,10,6],0x1,0x0,876⟩,
  ⟨[18,13,9,9,8],0x1,0x0,907⟩,
  ⟨[18,13,10,8,8],0x1,0x0,909⟩,
  ⟨[18,13,10,9,7],0x1,0x0,910⟩,
  ⟨[18,13,10,10,6],0x1,0x0,913⟩,
  ⟨[18,14,9,8,8],0x1,0x0,957⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,14,9,9,7],0x1,0x0,958⟩,
  ⟨[18,15,8,8,8],0x1,0x0,988⟩,
  ⟨[19,10,10,9,9],0x1,0x0,810⟩,
  ⟨[19,10,10,10,8],0x1,0x0,813⟩,
  ⟨[19,11,9,9,9],0x1,0x0,825⟩,
  ⟨[19,11,10,9,8],0x1,0x0,828⟩,
  ⟨[19,11,10,10,7],0x1,0x0,831⟩,
  ⟨[19,11,11,8,8],0x1,0x0,839⟩,
  ⟨[19,11,11,9,7],0x1,0x0,842⟩,
  ⟨[19,11,11,10,6],0x1,0x0,846⟩,
  ⟨[19,12,9,9,8],0x1,0x0,862⟩,
  ⟨[19,12,10,8,8],0x1,0x0,864⟩,
  ⟨[19,12,10,9,7],0x1,0x0,865⟩,
  ⟨[19,12,10,10,6],0x1,0x0,868⟩,
  ⟨[19,13,9,8,8],0x1,0x0,905⟩,
  ⟨[19,13,9,9,7],0x1,0x0,906⟩]
def gateData97 : Array RowGate := #[
  ⟨[19,14,8,8,8],0x1,0x0,956⟩,
  ⟨[20,10,9,9,9],0x1,0x0,806⟩,
  ⟨[20,10,10,9,8],0x1,0x0,809⟩,
  ⟨[20,10,10,10,7],0x1,0x0,812⟩,
  ⟨[20,11,9,9,8],0x1,0x0,824⟩,
  ⟨[20,11,10,8,8],0x1,0x0,826⟩,
  ⟨[20,11,10,9,7],0x1,0x0,827⟩,
  ⟨[20,11,10,10,6],0x1,0x0,830⟩,
  ⟨[20,12,9,8,8],0x1,0x0,860⟩,
  ⟨[20,12,9,9,7],0x1,0x0,861⟩,
  ⟨[20,13,8,8,8],0x1,0x0,904⟩,
  ⟨[21,9,9,9,9],0x1,0x0,798⟩,
  ⟨[21,10,9,9,8],0x1,0x0,805⟩,
  ⟨[21,10,10,8,8],0x1,0x0,807⟩,
  ⟨[21,10,10,9,7],0x1,0x0,808⟩,
  ⟨[21,10,10,10,6],0x1,0x0,811⟩]
def gateData98 : Array RowGate := #[
  ⟨[21,11,9,8,8],0x1,0x0,822⟩,
  ⟨[21,11,9,9,7],0x1,0x0,823⟩,
  ⟨[21,12,8,8,8],0x1,0x0,859⟩,
  ⟨[22,9,9,9,8],0x1,0x0,797⟩,
  ⟨[22,10,9,8,8],0x1,0x0,803⟩,
  ⟨[22,10,9,9,7],0x1,0x0,804⟩,
  ⟨[22,11,8,8,8],0x1,0x0,821⟩,
  ⟨[23,9,9,8,8],0x1,0x0,795⟩,
  ⟨[23,9,9,9,7],0x1,0x0,796⟩,
  ⟨[23,10,8,8,8],0x1,0x0,802⟩,
  ⟨[24,9,8,8,8],0x1,0x0,794⟩,
  ⟨[25,8,8,8,8],0x1,0x0,791⟩,
  ⟨[8,8,8,8,4,4],0x2,0x400,1333⟩,
  ⟨[8,8,8,8,5,3],0x2,0x400,1334⟩,
  ⟨[8,8,8,8,5,4],0x2,0x800,1335⟩,
  ⟨[8,8,8,8,6,2],0x2,0x400,1336⟩]
def gateData99 : Array RowGate := #[
  ⟨[8,8,8,8,6,3],0x2,0x800,1337⟩,
  ⟨[8,8,8,8,7,2],0x2,0x400,1338⟩,
  ⟨[8,8,10,11,12,8],0x1,0x0,1341⟩,
  ⟨[8,8,10,13,10,8],0x1,0x0,1342⟩,
  ⟨[8,9,9,11,11,9],0x1,0x0,1348⟩,
  ⟨[8,9,9,12,10,9],0x1,0x0,1349⟩,
  ⟨[8,9,9,13,9,9],0x1,0x0,1350⟩,
  ⟨[8,11,8,11,8,11],0x1,0x0,1372⟩,
  ⟨[10,10,10,9,9,9],0x1,0x0,1359⟩,
  ⟨[10,10,10,10,9,8],0x1,0x0,1362⟩,
  ⟨[10,10,10,10,10,7],0x1,0x0,1364⟩,
  ⟨[11,10,9,9,9,9],0x1,0x0,1355⟩,
  ⟨[11,10,10,9,9,8],0x1,0x0,1358⟩,
  ⟨[11,10,10,10,8,8],0x1,0x0,1360⟩,
  ⟨[11,10,10,10,9,7],0x1,0x0,1361⟩,
  ⟨[11,10,10,10,10,6],0x1,0x0,1363⟩]
def gateData100 : Array RowGate := #[
  ⟨[11,11,10,9,8,8],0x1,0x0,1376⟩,
  ⟨[11,11,10,9,9,7],0x1,0x0,1377⟩,
  ⟨[11,11,11,11,7,6],0x1,0x0,1380⟩,
  ⟨[11,11,11,11,8,5],0x1,0x0,1382⟩,
  ⟨[11,11,11,11,9,4],0x1,0x0,1384⟩,
  ⟨[11,11,11,11,10,3],0x1,0x0,1385⟩,
  ⟨[11,11,11,11,11,2],0x1,0x0,1386⟩,
  ⟨[12,9,9,9,9,9],0x1,0x0,1347⟩,
  ⟨[12,10,10,9,8,8],0x1,0x0,1356⟩,
  ⟨[12,10,10,9,9,7],0x1,0x0,1357⟩,
  ⟨[12,11,9,9,8,8],0x1,0x0,1374⟩,
  ⟨[12,11,9,9,9,7],0x1,0x0,1375⟩,
  ⟨[12,12,9,8,8,8],0x1,0x0,1389⟩,
  ⟨[13,10,9,9,8,8],0x1,0x0,1353⟩,
  ⟨[13,10,9,9,9,7],0x1,0x0,1354⟩,
  ⟨[13,11,9,8,8,8],0x1,0x0,1373⟩]
def gateData101 : Array RowGate := #[
  ⟨[13,11,11,11,6,5],0x1,0x0,1378⟩,
  ⟨[13,11,11,11,7,4],0x1,0x0,1379⟩,
  ⟨[13,11,11,11,8,3],0x1,0x0,1381⟩,
  ⟨[13,11,11,11,9,2],0x1,0x0,1383⟩,
  ⟨[13,12,8,8,8,8],0x1,0x0,1388⟩,
  ⟨[14,9,9,9,8,8],0x1,0x0,1345⟩,
  ⟨[14,9,9,9,9,7],0x1,0x0,1346⟩,
  ⟨[14,10,9,8,8,8],0x1,0x0,1352⟩,
  ⟨[14,11,8,8,8,8],0x1,0x0,1371⟩,
  ⟨[15,9,9,8,8,8],0x1,0x0,1344⟩,
  ⟨[15,10,8,8,8,8],0x1,0x0,1351⟩,
  ⟨[16,9,8,8,8,8],0x1,0x0,1343⟩,
  ⟨[17,8,8,8,8,8],0x1,0x0,1339⟩,
  ⟨[8,8,8,8,8,4,4],0x1,0x0,1580⟩,
  ⟨[8,8,8,8,8,5,3],0x1,0x0,1581⟩,
  ⟨[8,8,8,8,8,5,4],0x1,0x0,1582⟩]
def gateData102 : Array RowGate := #[
  ⟨[8,8,8,8,8,6,2],0x1,0x0,1583⟩,
  ⟨[8,8,8,8,8,6,3],0x1,0x0,1584⟩,
  ⟨[8,8,8,8,8,7,2],0x1,0x0,1585⟩,
  ⟨[8,8,8,8,8,8,5,4],0x1,0x0,1631⟩,
  ⟨[8,8,8,8,8,8,6,3],0x1,0x0,1633⟩,
  ⟨[8,8,8,8,8,8,7,2],0x1,0x0,1634⟩,
  ⟨[9,8,8,8,8,8,4,4],0x1,0x0,1629⟩,
  ⟨[9,8,8,8,8,8,5,3],0x1,0x0,1630⟩,
  ⟨[9,8,8,8,8,8,6,2],0x1,0x0,1632⟩]
def gateData (i : ℕ) : RowGate :=
  match i/16 with
  | 0 => gateData0[i%16]?.getD default
  | 1 => gateData1[i%16]?.getD default
  | 2 => gateData2[i%16]?.getD default
  | 3 => gateData3[i%16]?.getD default
  | 4 => gateData4[i%16]?.getD default
  | 5 => gateData5[i%16]?.getD default
  | 6 => gateData6[i%16]?.getD default
  | 7 => gateData7[i%16]?.getD default
  | 8 => gateData8[i%16]?.getD default
  | 9 => gateData9[i%16]?.getD default
  | 10 => gateData10[i%16]?.getD default
  | 11 => gateData11[i%16]?.getD default
  | 12 => gateData12[i%16]?.getD default
  | 13 => gateData13[i%16]?.getD default
  | 14 => gateData14[i%16]?.getD default
  | 15 => gateData15[i%16]?.getD default
  | 16 => gateData16[i%16]?.getD default
  | 17 => gateData17[i%16]?.getD default
  | 18 => gateData18[i%16]?.getD default
  | 19 => gateData19[i%16]?.getD default
  | 20 => gateData20[i%16]?.getD default
  | 21 => gateData21[i%16]?.getD default
  | 22 => gateData22[i%16]?.getD default
  | 23 => gateData23[i%16]?.getD default
  | 24 => gateData24[i%16]?.getD default
  | 25 => gateData25[i%16]?.getD default
  | 26 => gateData26[i%16]?.getD default
  | 27 => gateData27[i%16]?.getD default
  | 28 => gateData28[i%16]?.getD default
  | 29 => gateData29[i%16]?.getD default
  | 30 => gateData30[i%16]?.getD default
  | 31 => gateData31[i%16]?.getD default
  | 32 => gateData32[i%16]?.getD default
  | 33 => gateData33[i%16]?.getD default
  | 34 => gateData34[i%16]?.getD default
  | 35 => gateData35[i%16]?.getD default
  | 36 => gateData36[i%16]?.getD default
  | 37 => gateData37[i%16]?.getD default
  | 38 => gateData38[i%16]?.getD default
  | 39 => gateData39[i%16]?.getD default
  | 40 => gateData40[i%16]?.getD default
  | 41 => gateData41[i%16]?.getD default
  | 42 => gateData42[i%16]?.getD default
  | 43 => gateData43[i%16]?.getD default
  | 44 => gateData44[i%16]?.getD default
  | 45 => gateData45[i%16]?.getD default
  | 46 => gateData46[i%16]?.getD default
  | 47 => gateData47[i%16]?.getD default
  | 48 => gateData48[i%16]?.getD default
  | 49 => gateData49[i%16]?.getD default
  | 50 => gateData50[i%16]?.getD default
  | 51 => gateData51[i%16]?.getD default
  | 52 => gateData52[i%16]?.getD default
  | 53 => gateData53[i%16]?.getD default
  | 54 => gateData54[i%16]?.getD default
  | 55 => gateData55[i%16]?.getD default
  | 56 => gateData56[i%16]?.getD default
  | 57 => gateData57[i%16]?.getD default
  | 58 => gateData58[i%16]?.getD default
  | 59 => gateData59[i%16]?.getD default
  | 60 => gateData60[i%16]?.getD default
  | 61 => gateData61[i%16]?.getD default
  | 62 => gateData62[i%16]?.getD default
  | 63 => gateData63[i%16]?.getD default
  | 64 => gateData64[i%16]?.getD default
  | 65 => gateData65[i%16]?.getD default
  | 66 => gateData66[i%16]?.getD default
  | 67 => gateData67[i%16]?.getD default
  | 68 => gateData68[i%16]?.getD default
  | 69 => gateData69[i%16]?.getD default
  | 70 => gateData70[i%16]?.getD default
  | 71 => gateData71[i%16]?.getD default
  | 72 => gateData72[i%16]?.getD default
  | 73 => gateData73[i%16]?.getD default
  | 74 => gateData74[i%16]?.getD default
  | 75 => gateData75[i%16]?.getD default
  | 76 => gateData76[i%16]?.getD default
  | 77 => gateData77[i%16]?.getD default
  | 78 => gateData78[i%16]?.getD default
  | 79 => gateData79[i%16]?.getD default
  | 80 => gateData80[i%16]?.getD default
  | 81 => gateData81[i%16]?.getD default
  | 82 => gateData82[i%16]?.getD default
  | 83 => gateData83[i%16]?.getD default
  | 84 => gateData84[i%16]?.getD default
  | 85 => gateData85[i%16]?.getD default
  | 86 => gateData86[i%16]?.getD default
  | 87 => gateData87[i%16]?.getD default
  | 88 => gateData88[i%16]?.getD default
  | 89 => gateData89[i%16]?.getD default
  | 90 => gateData90[i%16]?.getD default
  | 91 => gateData91[i%16]?.getD default
  | 92 => gateData92[i%16]?.getD default
  | 93 => gateData93[i%16]?.getD default
  | 94 => gateData94[i%16]?.getD default
  | 95 => gateData95[i%16]?.getD default
  | 96 => gateData96[i%16]?.getD default
  | 97 => gateData97[i%16]?.getD default
  | 98 => gateData98[i%16]?.getD default
  | 99 => gateData99[i%16]?.getD default
  | 100 => gateData100[i%16]?.getD default
  | 101 => gateData101[i%16]?.getD default
  | 102 => gateData102[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 1641
def rootIDs : List ℕ := [254,752,743,734,724,714,703,692,680,668,253,1213,1185,1153,1119,1090,772,1147,1113,1084,766,1077,1056,759,751,742,733,723,713,702,691,679,667,252,1472,1445,1426,1308,1418,1297,1283,1266,1246,1222,1194,1162,1128,781,1403,1279,1262,1242,1218,1190,1158,1124,777,1237,1212,1184,1152,1118,1089,771,1179,1146,1112,1083,765,1106,1076,1055,758,1049,750,741,732,722,712,701,690,678,666,655,251,1599,1567,1559,1549,1534,1515,1490,1329,1545,1530,1511,1486,1462,1325,1505,1480,1456,1319,1448,1429,1311,1300,1286,1269,1249,1225,1197,1165,784,1524,1502,1477,1453,1316,1471,1444,1425,1307,1417,1296,1282,1265,1245,1221,1193,1161,1127,780,1437,1414,1293,1402,1278,1261,1241,1217,1189,1157,1123,776,1257,1236,1211,1183,1151,1117,1088,770,1207,1178,1145,1111,1082,764,1140,1105,1075,1054,757,1070,1048,749,1030,740,731,721,711,700,689,677,665,654,250,1622,1614,1611,1576,1609,1601,1573,1569,1561,1551,1536,1517,1492,1331,1598,1566,1558,1548,1533,1514,1489,1328,1544,1529,1510,1485,1461,1324,1504,1479,1455,1318,1447,1428,1310,1299,1285,1268,1248,1224,1196,1164,783,1594,1555,1542,1527,1508,1483,1459,1322,1523,1501,1476,1452,1315,1470,1443,1424,1306,1416,1295,1281,1264,1244,1220,1192,1160,1126,779,1497,1468,1441,1422,1304,1436,1413,1292,1401,1277,1260,1240,1216,1188,1156,1122,775,1408,1398,1274,1256,1235,1210,1182,1150,1116,1087,769,1232,1206,1177,1144,1110,1081,763,1173,1139,1104,1074,1053,756,1100,1069,1047,748,1042,1029,739,730,720,710,699,688,676,664,653,644,249,1628,1627,1626,1624,1620,1579,1625,1623,1615,1612,1578,1587,1586,1577,1591,1574,1570,1562,1552,1537,1518,1332,1621,1613,1610,1575,1608,1600,1572,1568,1560,1550,1535,1516,1491,1330,1597,1565,1557,1547,1532,1513,1488,1327,1543,1528,1509,1484,1460,1323,1503,1478,1454,1317,1446,1427,1309,1298,1284,1267,1247,1223,1195,1163,782,1590,1589,1588,1571,1596,1564,1556,1546,1531,1512,1487,1326,1593,1554,1541,1526,1507,1482,1458,1321,1522,1500,1475,1451,1314,1469,1442,1423,1305,1415,1294,1280,1263,1243,1219,1191,1159,1125,778,1539,1521,1499,1474,1450,1313,1496,1467,1440,1421,1303,1435,1412,1291,1400,1276,1259,1239,1215,1187,1155,1121,774,1464,1433,1410,1289,1407,1397,1273,1255,1234,1209,1181,1149,1115,1086,768,1393,1253,1231,1205,1176,1143,1109,1080,762,1202,1172,1138,1103,1073,1052,755,1135,1099,1068,1046,747,1064,1041,1028,738,1024,729,719,709,698,687,675,663,652,643,248,1607,1595,1563,1592,1553,1540,1525,1506,1481,1457,1320,1538,1520,1498,1473,1449,1312,1495,1466,1439,1420,1302,1434,1411,1290,1399,1275,1258,1238,1214,1186,1154,1120,773,1519,1494,1465,1438,1419,1301,1463,1432,1409,1288,1406,1396,1272,1254,1233,1208,1180,1148,1114,1085,767,1431,1405,1395,1271,1392,1252,1230,1204,1175,1142,1108,1079,761,1390,1228,1201,1171,1137,1102,1072,1051,754,1169,1134,1098,1067,1045,746,1095,1063,1040,1027,737,1037,1023,728,1014,718,708,697,686,674,662,651,642,634,247,1493,1365,1366,1367,1287,1430,1404,1394,1270,1391,1251,1229,1203,1174,1141,1107,1078,760,1370,1368,1250,1369,1227,1200,1170,1136,1101,1071,1050,753,1199,1168,1133,1097,1066,1044,745,1131,1094,1062,1039,1026,736,1060,1036,1022,727,1019,1013,717,707,696,685,673,661,650,641,633,246,1387,1226,1198,1167,1132,1096,1065,1043,744,1166,1130,1093,1061,1038,1025,735,1092,1059,1035,1021,726,1033,1018,1012,716,1010,706,695,684,672,660,649,640,632,626,245,1129,1091,1058,1034,1020,725,1057,1032,1017,1011,715,1016,1009,705,1003,694,683,671,659,648,639,631,625,244,1031,1015,1008,704,1007,1002,693,682,670,658,647,638,630,624,619,243,1001,681,669,657,646,637,629,623,618,242,656,645,636,628,622,617,614,241,635,627,621,616,613,240,620,615,612,610,239,611,609,238,601,237,236,235,234,233,232,231,230,229,228,28,1640,1639,1638,1639,1640,1640,1639,1638,1639,1640,1640,1639,1638,1639,1640,1640,1639,1638,1639,1640,1640,1639,1638,1639,1640,1640,1639,1638,1639,1640,1637,1636,1635,1635,1636,1637,1619,1618,1617,1616,1616,1617,1618,1619,1619,1618,1617,1616,1616,1617,1618,1619,1619,1618,1617,1616,1616,1617,1618,1619,1619,1618,1617,1616,1616,1617,1618,1619,1606,1605,1604,1603,1602,1602,1603,1604,1605,1606]
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock14 : gateBlock 14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock15 : gateBlock 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock16 : gateBlock 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock17 : gateBlock 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock18 : gateBlock 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock19 : gateBlock 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock20 : gateBlock 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock21 : gateBlock 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock22 : gateBlock 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock23 : gateBlock 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock24 : gateBlock 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock25 : gateBlock 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock26 : gateBlock 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock27 : gateBlock 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock28 : gateBlock 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock29 : gateBlock 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock30 : gateBlock 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock31 : gateBlock 31=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock32 : gateBlock 32=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock33 : gateBlock 33=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock34 : gateBlock 34=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock35 : gateBlock 35=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock36 : gateBlock 36=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock37 : gateBlock 37=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock38 : gateBlock 38=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock39 : gateBlock 39=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock40 : gateBlock 40=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock41 : gateBlock 41=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock42 : gateBlock 42=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock43 : gateBlock 43=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock44 : gateBlock 44=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock45 : gateBlock 45=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock46 : gateBlock 46=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock47 : gateBlock 47=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock48 : gateBlock 48=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock49 : gateBlock 49=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock50 : gateBlock 50=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock51 : gateBlock 51=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock52 : gateBlock 52=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock53 : gateBlock 53=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock54 : gateBlock 54=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock55 : gateBlock 55=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock56 : gateBlock 56=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock57 : gateBlock 57=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock58 : gateBlock 58=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock59 : gateBlock 59=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock60 : gateBlock 60=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock61 : gateBlock 61=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock62 : gateBlock 62=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock63 : gateBlock 63=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock68 : gateBlock 68=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock69 : gateBlock 69=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock70 : gateBlock 70=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock71 : gateBlock 71=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock72 : gateBlock 72=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock73 : gateBlock 73=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock74 : gateBlock 74=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock75 : gateBlock 75=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock76 : gateBlock 76=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock77 : gateBlock 77=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock78 : gateBlock 78=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock79 : gateBlock 79=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock80 : gateBlock 80=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock81 : gateBlock 81=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock82 : gateBlock 82=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock83 : gateBlock 83=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock84 : gateBlock 84=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock85 : gateBlock 85=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock86 : gateBlock 86=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock87 : gateBlock 87=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock88 : gateBlock 88=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock89 : gateBlock 89=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock90 : gateBlock 90=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock91 : gateBlock 91=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock92 : gateBlock 92=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock93 : gateBlock 93=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock94 : gateBlock 94=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock95 : gateBlock 95=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock96 : gateBlock 96=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock97 : gateBlock 97=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock98 : gateBlock 98=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock99 : gateBlock 99=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock100 : gateBlock 100=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock101 : gateBlock 101=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock102 : gateBlock 102=true := by decide +kernel
theorem gateBlocks (b:ℕ) (h:b<103) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock0
  · exact gateBlock1
  · exact gateBlock2
  · exact gateBlock3
  · exact gateBlock4
  · exact gateBlock5
  · exact gateBlock6
  · exact gateBlock7
  · exact gateBlock8
  · exact gateBlock9
  · exact gateBlock10
  · exact gateBlock11
  · exact gateBlock12
  · exact gateBlock13
  · exact gateBlock14
  · exact gateBlock15
  · exact gateBlock16
  · exact gateBlock17
  · exact gateBlock18
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26
  · exact gateBlock27
  · exact gateBlock28
  · exact gateBlock29
  · exact gateBlock30
  · exact gateBlock31
  · exact gateBlock32
  · exact gateBlock33
  · exact gateBlock34
  · exact gateBlock35
  · exact gateBlock36
  · exact gateBlock37
  · exact gateBlock38
  · exact gateBlock39
  · exact gateBlock40
  · exact gateBlock41
  · exact gateBlock42
  · exact gateBlock43
  · exact gateBlock44
  · exact gateBlock45
  · exact gateBlock46
  · exact gateBlock47
  · exact gateBlock48
  · exact gateBlock49
  · exact gateBlock50
  · exact gateBlock51
  · exact gateBlock52
  · exact gateBlock53
  · exact gateBlock54
  · exact gateBlock55
  · exact gateBlock56
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64
  · exact gateBlock65
  · exact gateBlock66
  · exact gateBlock67
  · exact gateBlock68
  · exact gateBlock69
  · exact gateBlock70
  · exact gateBlock71
  · exact gateBlock72
  · exact gateBlock73
  · exact gateBlock74
  · exact gateBlock75
  · exact gateBlock76
  · exact gateBlock77
  · exact gateBlock78
  · exact gateBlock79
  · exact gateBlock80
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89
  · exact gateBlock90
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<1641:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Irreducible
open ToroidalSide57Strong
theorem opening8_0 : Wins [8,8,8,8,9] [41,16,0,0] :=
  gates_win gateData coeffId gateCount checkedGate 1340 (by decide) 0 0 (by decide)
theorem opening11_0 : Wins [11,11,13] [35,22,0,0] :=
  gates_win gateData coeffId gateCount checkedGate 304 (by decide) 0 0 (by decide)
theorem opening11_1 : Wins [11,11,13] [36,20,1,0] :=
  gates_win gateData coeffId gateCount checkedGate 304 (by decide) 1 0 (by decide)
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57WideIrreducible
open ToroidalSide57WideStrong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=57-r-2*p-3*t
  [57-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=57-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 57 ∧ (t=0 ∨ bound<57*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<57*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((57*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(57*(e:ℤ)-a*x)+(b:ℤ)*(57*f-a*y)+(c:ℤ)*(57*g-a*p)+(d:ℤ)*(57*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=57-(a+rest.sum)-2*p-3*t
  let x:=57-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 57 ∧ (t=0 ∨ bound<57*d) := of_decide_eq_true ok
  refine ⟨[0,b,c,d],?_⟩
  intro h len mass cap scoreOK
  rcases h with _|⟨e,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨f,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨g,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨k,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨l,h⟩
  case cons => simp only [List.length_cons] at len;omega
  have hx : e ≤ x := cap 0 (by decide)
  have hy : f ≤ y := cap 1 (by decide)
  have hp : g ≤ p := cap 2 (by decide)
  have ht : k ≤ t := cap 3 (by decide)
  change score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] ≤ 0 at scoreOK
  rw [expand_score] at scoreOK
  have sc : 57*(b*f+c*g+d*k) ≤ bound := by
    have z : ((57*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
    exact_mod_cast z
  have k0 : k=0 := by
    rcases input.2 with h|h
    · omega
    · by_contra! pos
      have dk : d ≤ d*k := by simpa using (Nat.mul_le_mul_left d (show 1 ≤ k by omega))
      omega
  subst k
  change e+(f+(g+(0+0)))=a at mass
  simp only [Nat.mul_zero,Nat.add_zero] at sc mass
  have inside : g∈List.range (min p a+1) := List.mem_range.mpr (by omega)
  have rule:=of_decide_eq_true (List.all_eq_true.mp all g inside)
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<57*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
  have admits : p-g+f < width nextCap (t+g) := by
    by_contra! h
    have hf : width nextCap (t+g)-(p-g) ≤ f := by omega
    have bf:=Nat.mul_le_mul_left b hf
    omega
  refine ⟨rfl,?_⟩
  have nextShape : next 3 [x,y,p,t] [e,f,g,0]=shape rest.sum (p-g+f) (t+g) := by
    change [x-e,y-f+e,p-g+f,t+g]=_
    unfold shape
    have total:=input.1
    dsimp [x,y] at hx hy ⊢
    simp only [List.cons.injEq, and_true]
    omega
  change Wins rest (next 3 [x,y,p,t] [e,f,g,0])
  rw [nextShape]
  exact after _ _ admits
def gateOK (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (i : ℕ) : Bool :=
  let row:=get i
  match row.order with
  | [] => (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=> terminal (shape 0 p t)))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      (List.range 9).all (fun t=>(List.range (width row.cap t)).all (fun p=>
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (10*(p+32*t)))%1024)) child.cap))
theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t<9 := by by_contra! h;simp [width,show ¬t<9 by omega] at fits
    have tmem:=List.mem_range.mpr ht
    have pmem:=List.mem_range.mpr fits
    cases eq : (get i).order with
    | nil =>
      simp only [gateOK,eq] at check
      exact List.all_eq_true.mp (List.all_eq_true.mp check t tmem) p pmem
    | cons a tail =>
      simp only [gateOK,eq] at check
      obtain ⟨less,steps⟩:=Bool.and_eq_true_iff.mp check
      have lc : (get i).tailId < i ∧ (get (get i).tailId).order=tail := of_decide_eq_true less
      obtain ⟨smaller,correct⟩:=lc
      have step:=List.all_eq_true.mp (List.all_eq_true.mp steps t tmem) p pmem
      apply move_wins a tail p t ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).1)
        ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).2.1)
        ((prices (((get i).coeff >>> (10*(p+32*t)))%1024)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide57WideIrreducible
end
section
namespace ToroidalSide57WideIrreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,3,0),(2,5,0),(1,4,0),(1,2,0),(3,8,0),(1,1,5),(1,3,6),(2,7,0),(1,1,8),(1,4,9),(1,3,9),(4,7,0),(3,7,0),(1,1,7),(1,1,6),(2,5,14),(1,3,8),(9,11,0),(9,10,0),(1,1,11),(1,1,10),(1,1,9),(8,11,73),(4,5,35),(8,9,66),(1,1,13),(1,1,12),(1,1,17),(1,1,16),(1,1,29),(1,1,28),(1,2,9),(7,8,49),(1,2,10)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)
def gateData0 : Array RowGate := #[
  ⟨[],0x51c92cd3d14d5,0x0,0⟩,
  ⟨[8],0x10c51cb391,0x1f00000000000000000000000000000000000000000000000000000000000000000000000001d0741c00000000000000000000000000000000000000000000000000000000000000000000140501b06c1b00000000000000000000000000000000000000000000000000000000000000022058160581505415000000000000000000000000000000000000000000000000000000e0840e0800902409024160581600000000000000000000000000000000000000000000003c0f03c0f0380e0380e0380e024090240900000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x2107310,0x7c1e00000000000000000000000000000000000000000000000000000000000000000000000741c0701c0000000000000000000000000000000000000000000000000000000000000001406c1b06c1b0681a000000000000000000000000000000000000000000000000000241906017058160541505415050140000000000000000000000000000000000000000000000000004c120000000000000000000000000,0⟩,
  ⟨[8,8],0x420c,0x440e0380e0000000000000000000000000000000000000000000000000000000000000401003c0f03c0f0380e000000000000000000000000000000000000000000000000000100d0340c00000000000000000000,1⟩,
  ⟨[11,11],0xc8,0xb0280900000000000000000000000000000000000000000000000000000000000002001004000000000000,2⟩,
  ⟨[8,8,8],0xc7,0x701c0600000000000000000000000000000000000000000000000000000000000000001004050100000000,3⟩,
  ⟨[13,11,11],0x3,0x300c00,4⟩,
  ⟨[8,8,8,8],0x4,0x40200400,5⟩,
  ⟨[9,8,8,8,8],0x2,0x400,7⟩]
def gateData (i : ℕ) : RowGate :=
  match i/16 with
  | 0 => gateData0[i%16]?.getD default
  | _ => default
def gateCount : ℕ := 9
end ToroidalSide57WideIrreducible
end
section
namespace ToroidalSide57WideIrreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)
set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
theorem gateBlocks (b:ℕ) (h:b<1) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock0
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<9:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit
end ToroidalSide57WideIrreducible
end
section
namespace ToroidalSide57WideIrreducible
open ToroidalSide57WideStrong
theorem opening8_1 : Wins [9,8,8,8,8] [42,14,1,0] :=
  gates_win gateData coeffId gateCount checkedGate 8 (by decide) 1 0 (by decide)
theorem opening11_2 : Wins [13,11,11] [37,18,2,0] :=
  gates_win gateData coeffId gateCount checkedGate 6 (by decide) 2 0 (by decide)
end ToroidalSide57WideIrreducible
end
section
namespace ToroidalSide57Irreducible
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 57 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))
def profiles := enum 28 2 0 57
def exceptional : List (List ℕ) := [[8,8,8,8,8,8,9],[11,11,11,11,13]]
def predecessors (e:List ℕ) := e.flatMap (fun k=>((List.range (k+1)).filter (fun a=> decide (2 ≤ a ∧ 2 ≤ k-a ∧ a*(k-a)<57))).map (fun a=> a::(k-a)::e.erase k))
def ordinary := profiles.filter (fun s=> s∉exceptional) ++ exceptional.flatMap predecessors
theorem split_mem (e:List ℕ) (he:e∈exceptional) (a b:ℕ) (a2:2 ≤ a) (b2:2 ≤ b)
    (small:a*b<57) (member:a+b∈e) : a::b::e.erase (a+b)∈ordinary := by
  apply List.mem_append.mpr (Or.inr ?_)
  apply List.mem_flatMap.mpr
  refine ⟨e,he,List.mem_flatMap.mpr ⟨a+b,member,List.mem_map.mpr ⟨a,?_,?_⟩⟩⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true (by simpa using And.intro a2 (And.intro b2 small))⟩
  · simp
private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 57 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>57 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
  induction fuel generalizing s lo prev with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,enum]
  | succ fuel ih =>
    cases s with
    | nil => simp [enum]
    | cons x xs =>
      have base := bounds x (by simp)
      have more : x+xs.sum≠0 := by omega
      have next : xs.length ≤ fuel := by simpa using len
      obtain ⟨xsLo,xsSort⟩ := List.pairwise_cons.mp sort
      obtain ⟨xsProd,xsLarge⟩ := List.pairwise_cons.mp large
      rw [List.sum_cons,enum,if_neg more]
      apply List.mem_flatMap.mpr
      refine ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true base⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨xs,?_,rfl⟩
      rw [show x+xs.sum-x=xs.sum by omega]
      exact ih xs x x next (fun y hy=>⟨xsLo y hy,Or.inr (xsProd y hy)⟩) (by omega) xsSort xsLarge
private theorem mass_length (s : List ℕ) (bounds : ∀x∈s,2 ≤ x) : 2*s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have h := bounds x (by simp)
    have q := ih (fun y hy=> bounds y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons]
    omega
theorem listed (s : List ℕ) (sum : s.sum=57) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>57 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 28 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Irreducible
open ToroidalSide57Strong
def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=57 ∧ 0 < width (gateData id).cap 0)
def cover : List (List ℕ)→List ℕ→Bool
  | [],ids => ids.isEmpty
  | _::_,[] => false
  | s::ss,id::ids => rootOK s id && cover ss ids
private theorem cover_mem (ss : List (List ℕ)) (ids : List ℕ) (ok : cover ss ids=true)
    (s : List ℕ) (mem : s∈ss) : ∃id,rootOK s id=true := by
  induction ss generalizing ids with
  | nil => simp at mem
  | cons x xs ih =>
    cases ids with
    | nil => simp [cover] at ok
    | cons id ids =>
      obtain ⟨first,more⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with h|h
      · subst s;exact ⟨id,first⟩
      · exact ih ids more h
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem covered : cover ordinary rootIDs=true := by decide +kernel
theorem winner (s : List ℕ) (mem : s∈ordinary) :
    ∃w,w.Perm s ∧ Wins w [57,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem ordinary rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=57 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide57Strong
private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→57 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>57 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))
open ToroidalSide57Merge
def special (A:K→Finset K) := ∃e∈exceptional,(pops A).Perm e
private theorem irred (B:K→Finset K) (mass:(∑i,(B i).card)=57)
    (lower:∀i,(B i).Nonempty→2≤(B i).card)
    (separated:∀i j,i≠j→(B i).Nonempty→(B j).Nonempty→57≤(B i).card*(B j).card)
    (regular:¬special B) : ∃v:K→K,Reached (load B v) := by
  classical
  let C := univ.filter (fun i=>(B i).Nonempty)
  let f := fun i=>(B i).card
  let c := C.toList.map f
  let s := c.mergeSort (fun a b=> decide (a ≤ b))
  have order : s.Perm c := List.mergeSort_perm _ _
  have sorted : s.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have cover (i : K) (hi:(B i).Nonempty) : i∈C := mem_filter.mpr ⟨mem_univ _,hi⟩
  have data := ToroidalProfilePacking.columns B (by simpa using mass) lower
  change c.sum=57 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>57 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    simpa [f] using separated i j ne (on i hi) (on j hj)
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  have ordinaryMem:s∈ordinary:=by
    apply List.mem_append.mpr (Or.inl ?_)
    apply List.mem_filter.mpr
    refine ⟨mem,decide_eq_true ?_⟩
    intro ex
    exact regular ⟨s,ex,order.symm⟩
  obtain ⟨w,ord,win⟩:=winner s ordinaryMem
  exact play_order B C cover w (ord.trans order) win
theorem strict_layout (A:K→Finset K) (mass:(∑i,(A i).card)=57)
    (two:∀i,(A i).Nonempty→2≤(A i).card) (regular:¬special A) :
    ∃v:K→K,Reached (load A v) := by
  classical
  generalize en:(support A).card=n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→57≤(A i).card*(A j).card
    · exact irred A mass two stop regular
    push Not at stop
    obtain ⟨i,j,ij,hi,hj,small⟩:=stop
    obtain ⟨B,sz,less,lower,lift,s,pa,pb⟩:=merge_pair A i j ij hi hj (by simpa using small)
    by_cases bad:special B
    · obtain ⟨e,he,perm⟩:=bad
      have all:=pb.symm.trans perm
      have mem:((A i).card+(A j).card)∈e:=all.mem_iff.mp (by simp)
      have tail:s.Perm (e.erase ((A i).card+(A j).card)):=by
        simpa using all.erase ((A i).card+(A j).card)
      obtain ⟨w,ord,win⟩:=winner _ (split_mem e he _ _ (two i hi) (two j hj) small mem)
      have back:=ord.trans ((tail.symm.cons (A j).card).cons (A i).card)
      exact play_order A (support A) (fun k h=> mem_filter.mpr ⟨mem_univ _,h⟩) w
        (back.trans pa.symm) win
    · have small':(support B).card < n:=en ▸ less
      obtain ⟨v,hv⟩:=ih (support B).card small' B (sz.trans mass)
        (fun k hk=> lower k hk (two i hi) two) bad rfl
      obtain ⟨w,eq⟩:=lift v
      exact ⟨w,by rwa [eq]⟩
end ToroidalSide57Irreducible
end
section
namespace ToroidalSide57Pin
open Finset ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide57Merge
open ToroidalSide57Irreducible
theorem row_layout (A:V→Finset V) (mass:(∑k,(A k).card)=57)
    (two:∀k,(A k).Nonempty→2≤(A k).card) :
    ∃v:V→V,ToroidalSide57Strong.Reached (load A v) ∨
        (ToroidalSide57WideStrong.Reached (load A v) ∧ Different A v) := by
  classical
  by_cases bad:special A
  · obtain ⟨e,he,ep⟩:=bad
    let a:=e.headD 0
    have size:4≤(pops A).count a:=by
      rw [ep.count_eq]
      simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with h|h <;> subst e <;> decide
    obtain ⟨i,hi,j,hj,si,sj,diff⟩:=anchors A a size
    have ij:i≠j:=fun q=> diff (q ▸ rfl)
    let C:=support A
    let F:=(C.erase i).erase j
    let f:=fun k=>(A k).card
    let rest:=F.toList.map f
    have both:(a::a::rest).Perm e:=by
      have jk:j∈C.erase i:=mem_erase.mpr ⟨ij.symm,hj⟩
      have p:=((take_one (C.erase i) j jk f).cons (f i)).trans (take_one C i hi f)
      change ((A i).card::(A j).card::rest).Perm (pops A) at p
      simpa only [si,sj] using p.trans ep
    have ord:rest.Perm ((e.erase a).erase a):=by simpa using (both.erase a).erase a
    obtain ⟨z,cap⟩:=choose_overlap (A i) (A j) a si sj
    let c:=hits (A i) (A j) z
    change c ≤ a*a/57 at cap
    have strict (w:List ℕ) (ew:w.Perm rest)
        (win:ToroidalSide57Strong.Wins w [57-(2*a-c),2*a-2*c,c,0]) :
        ∃v:V→V,ToroidalSide57Strong.Reached (load A v) ∨
          (ToroidalSide57WideStrong.Reached (load A v) ∧ Different A v) := by
      obtain ⟨v,h,_⟩:=play A i j z a hi hj diff si sj w ew win
      exact ⟨v,Or.inl h⟩
    have loose (w:List ℕ) (ew:w.Perm rest) (pos:0 < c)
        (win:ToroidalSide57WideStrong.Wins w [57-(2*a-c),2*a-2*c,c,0]) :
        ∃v:V→V,ToroidalSide57Strong.Reached (load A v) ∨
          (ToroidalSide57WideStrong.Reached (load A v) ∧ Different A v) := by
      obtain ⟨v,h,good⟩:=playWide A i j z a hi hj diff si sj w ew win
      exact ⟨v,Or.inr ⟨h,good pos⟩⟩
    simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h
    · have aa:a=8:=congrArg (fun l:List ℕ=> l.headD 0) h
      rw [aa] at cap
      change c ≤ 1 at cap
      have trimmed:((([8,8,8,8,8,8,9]:List ℕ).erase 8).erase 8)=[8,8,8,8,9]:=by decide
      have short : rest.Perm [8,8,8,8,9]:=by simpa only [aa,h,trimmed] using ord
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp cap with h0|h1
      · apply strict [8,8,8,8,9] short.symm
        rw [aa,h0]
        exact opening8_0
      · have sh:([9,8,8,8,8]:List ℕ).Perm [8,8,8,8,9]:=by decide
        apply loose [9,8,8,8,8] (sh.trans short.symm) (by omega)
        rw [aa,h1]
        exact ToroidalSide57WideIrreducible.opening8_1
    · have aa:a=11:=congrArg (fun l:List ℕ=> l.headD 0) h
      rw [aa] at cap
      change c ≤ 2 at cap
      have trimmed:((([11,11,11,11,13]:List ℕ).erase 11).erase 11)=[11,11,13]:=by decide
      have short : rest.Perm [11,11,13]:=by simpa only [aa,h,trimmed] using ord
      rcases show c=0 ∨ c=1 ∨ c=2 by omega with h0|h1|h2
      · apply strict [11,11,13] short.symm
        rw [aa,h0]
        exact opening11_0
      · apply strict [11,11,13] short.symm
        rw [aa,h1]
        exact opening11_1
      · have sh:([13,11,11]:List ℕ).Perm [11,11,13]:=by decide
        apply loose [13,11,11] (sh.trans short.symm) (by omega)
        rw [aa,h2]
        exact ToroidalSide57WideIrreducible.opening11_2
  · obtain ⟨v,ok⟩:=strict_layout A mass two bad
    exact ⟨v,Or.inl ok⟩
end ToroidalSide57Pin
end
section
namespace ToroidalSide50Restore
open Finset OMA.S_mo_271115
theorem restoreSingletonCols (n : ℕ) [NeZero n]
    (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) (core : Finset (Cell n))
    (base : ∃ v h : Shifts n, ∀ p ∈ core, ∀ q ∈ core,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q)
    (sub : core ⊆ S) (small : ∀ p ∈ S, p ∉ core → ¬ ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p) :
    ∃ v h : Shifts n, ∀ p ∈ S, ∀ q ∈ S,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  have unused {I : Type} (S : Finset I) (f : I → Fin n) (small : S.card < Fintype.card (Fin n)) :
      ∃ x : Fin n, ∀ p ∈ S, f p ≠ x := by
    classical
    have lt : (S.image f).card < (univ : Finset (Fin n)).card := by
      rw [card_univ]; exact lt_of_le_of_lt card_image_le small
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨x, fun p hp eq => hx (mem_image.mpr ⟨p,hp,eq⟩)⟩
  have insert_single (S : Finset (Cell n)) (p : Cell n)
      (fresh : ∀ q ∈ S, q.2 ≠ p.2) (small : S.card < Fintype.card (Fin n)) (old : Packs S) :
      Packs (insert p S) := by
    classical
    obtain ⟨v,h,packed⟩ := old
    obtain ⟨r,hr⟩ := unused S (row v) small
    obtain ⟨c,hc⟩ := unused S (finalCol v h) small
    let v' := Function.update v p.2 (r-p.1)
    let h' := Function.update h r (c-p.2)
    have place : finalCol v' h' p = c := by
      have hp : row v' p = r := by simp [row,v',add_sub_cancel]
      simp [finalCol,hp,h',add_sub_cancel]
    have stays (q) (hq : q ∈ S) : finalCol v' h' q = finalCol v h q := by
      have same : row v' q = row v q := by simp [row,v',Function.update_of_ne (fresh q hq)]
      simp [finalCol,same,h',Function.update_of_ne (hr q hq)]
    refine ⟨v',h',?_⟩
    intro a ha b hb eq
    by_cases ap : a = p
    · by_cases bp : b = p
      · exact ap.trans bp.symm
      · have bs := (mem_insert.mp hb).resolve_left bp
        rw [ap, place, stays b bs] at eq
        exact False.elim (hc b bs eq.symm)
    · have areIn := (mem_insert.mp ha).resolve_left ap
      by_cases bp : b = p
      · rw [bp, place, stays a areIn] at eq
        exact False.elim (hc a areIn eq)
      · have bs := (mem_insert.mp hb).resolve_left bp
        exact packed a areIn b bs ((stays a areIn).symm.trans (eq.trans (stays b bs)))
  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S := by
    classical
    have run (D : Finset (Cell n)) (allowed : D ⊆ S \ core) : Packs (D ∪ core) := by
      induction D using Finset.induction_on with
      | empty => simpa using base
      | @insert p D fresh ih =>
        have hp := mem_sdiff.mp (allowed (mem_insert_self p D))
        have subset : D ∪ core ⊆ S := union_subset (fun q hq => (mem_sdiff.mp (allowed (mem_insert_of_mem hq))).1) sub
        have distinct : p ∉ D ∪ core := by simp [fresh,hp.2]
        have cap : (D ∪ core).card < Fintype.card (Fin n) := by
          have := (card_le_card (insert_subset hp.1 subset)).trans size
          rw [card_insert_of_notMem distinct] at this
          omega
        rw [insert_union]
        apply insert_single _ _ _ cap (ih (fun q hq => allowed (mem_insert_of_mem hq)))
        intro q hq e
        exact small p hp.1 hp.2 ⟨q,subset hq,e,fun eq => distinct (eq ▸ hq)⟩
    simpa [sdiff_union_of_subset sub] using run (S \ core) (Subset.rfl)
  exact restore S size core base sub small
theorem restore_from_core (n : ℕ) [NeZero n]
    (core_solution : ∀ T : Finset (Cell n), T.card = n →
      (∀ p ∈ T, ∃ q ∈ T, q.2 = p.2 ∧ q ≠ p) →
      ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
        p ∈ T ∧ (shiftRows h (shiftColumns v p)).2 = j) : hasColumnTransversal n := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  let NoSingletons := fun (S : Finset (Cell n)) => ∀ p ∈ S, HasMate S p
  let Transversal := fun (S : Finset (Cell n)) => ∃ v h : Shifts n, ∀ j : Fin n,
    ∃! p : Cell n, p ∈ S ∧ finalCol v h p = j
  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S :=
    restoreSingletonCols n S size core base sub small
  have reduce_to_no_singletons
      (solve : ∀ T : Finset (Cell n), T.card = Fintype.card (Fin n) → NoSingletons T → Packs T)
      (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) : Packs S := by
    classical
    let core := S.filter (HasMate S)
    have sub : core ⊆ S := filter_subset _ _
    apply restore S size core _ sub (fun p hp h => fun mate => h (mem_filter.mpr ⟨hp,mate⟩))
    by_cases empty : core = ∅
    · rw [empty]; exact ⟨0,0,by simp⟩
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have partners (x) (hx : x ∈ core) : HasMate core x := by
      obtain ⟨q,hq,col,ne⟩ := (mem_filter.mp hx).2
      exact ⟨q,mem_filter.mpr ⟨hq,⟨x,sub hx,col.symm,ne.symm⟩⟩,col,ne⟩
    let strip := (univ : Finset (Fin n)).image (fun y => (y,p.2))
    have full : strip.card = Fintype.card (Fin n) := by
      rw [show strip.card = (univ : Finset (Fin n)).card from card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),card_univ]
    obtain ⟨T,ct,tu,card⟩ := exists_subsuperset_card_eq (show core ⊆ core ∪ strip from subset_union_left)
      ((card_le_card sub).trans size) (show Fintype.card (Fin n) ≤ (core ∪ strip).card by rw [← full]; exact card_le_card subset_union_right)
    have ok : NoSingletons T := by
      intro x hx
      rcases mem_union.mp (tu hx) with hcore | hstrip
      · obtain ⟨y,hy,col,ne⟩ := partners x hcore
        exact ⟨y,ct hy,col,ne⟩
      · obtain ⟨y,_,hy⟩ := mem_image.mp hstrip
        have col := congrArg (fun pair : Cell n => pair.2) hy
        change p.2 = x.2 at col
        by_cases xp : x=p
        · rw [xp]; obtain ⟨z,hz,eq,ne⟩ := partners p hp; exact ⟨z,ct hz,eq,ne⟩
        · exact ⟨p,ct hp,col,Ne.symm xp⟩
    obtain ⟨v,h,pack⟩ := solve T card ok
    exact ⟨v,h,fun a ha b hb => pack a (ct ha) b (ct hb)⟩
  have transversal_iff_packs (S : Finset (Cell n)) (size : S.card = Fintype.card (Fin n)) :
      Transversal S ↔ Packs S := by
    classical
    constructor
    · rintro ⟨v,h,all⟩
      exact ⟨v,h,fun p hp q hq eq => (all (finalCol v h p)).unique ⟨hp,rfl⟩ ⟨hq,eq.symm⟩⟩
    · rintro ⟨v,h,pack⟩
      let f : S → (Fin n) := fun p => finalCol v h p.val
      have inj : Function.Injective f := fun p q e => Subtype.ext (pack _ p.property _ q.property e)
      have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simpa using size⟩
      refine ⟨v,h,fun j => ?_⟩
      obtain ⟨p,hp⟩ := bij.surjective j
      refine ⟨p.val,⟨p.property,hp⟩,fun q hq => ?_⟩
      exact pack q hq.1 p.val p.property (hq.2.trans hp.symm)
  intro S size
  have exactSize : S.card = Fintype.card (Fin n) := by simpa using size
  apply (transversal_iff_packs S exactSize).2
  apply reduce_to_no_singletons _ S exactSize.le
  intro T count noSingles
  exact (transversal_iff_packs T count).1 (core_solution T (by simpa using count) noSingles)
namespace Bridge
open Finset
section
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
omit [DecidableEq I] in
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (s.filter (fun i => y-v i∈R i)).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp
theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h₀ i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h j)) := by
  classical
  let shift := (fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding)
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
end
theorem column_sum {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (∑ i, (univ.filter (fun a => (a,i)∈S)).card) = S.card := by
  classical
  simp only [card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp
theorem core {n : ℕ} [NeZero n]
    (prepare : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card)=n →
      (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
      ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card),
        ∀ j∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card), i≠j →
        Disjoint ((univ.filter (fun c => i-v c∈A c)).map (Equiv.addRight (h i)).toEmbedding) ((univ.filter (fun c => j-v c∈A c)).map (Equiv.addRight (h j)).toEmbedding))
    (S : Finset (Fin n × Fin n)) (size : S.card = n)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p ∈ S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  let column := fun (T : Finset (Fin n × Fin n)) (i : Fin n) =>
    univ.filter (fun a => (a,i)∈T)
  let row := fun (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (u : Fin n → Fin n) (y : Fin n) =>
    s.filter (fun i => y-u i∈B i)
  let shift := fun (B : Finset (Fin n)) (z : Fin n) => B.map (Equiv.addRight z).toEmbedding
  let A := column S
  have total : (∑ i, (A i).card)=n := (column_sum S).trans size
  have cols (i : Fin n) (hi : (A i).Nonempty) : 2 ≤ (A i).card := by
    obtain ⟨a,ha⟩ := hi
    have mark : (a,i)∈S := (mem_filter.mp ha).2
    obtain ⟨⟨b,j⟩,hb,c,nq⟩ := paired (a,i) mark
    change j=i at c
    subst j
    have bmem : b∈A i := mem_filter.mpr ⟨mem_univ _,hb⟩
    have diff : b≠a := fun h => nq (Prod.ext h rfl)
    exact Finset.one_lt_card.mpr ⟨b,bmem,a,ha,diff⟩
  obtain ⟨v,h₀,apart₀⟩ := prepare A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  have light (i : Fin n) (hi : i∉active) : (R i).card ≤ 1 := by
    by_contra! large
    exact hi (mem_filter.mpr ⟨mem_univ _,large⟩)
  have mass : (∑ i, (R i).card) ≤ Fintype.card (Fin n) := by
    change (∑ y, (univ.filter (fun i => y-v i∈A i)).card) ≤ Fintype.card (Fin n)
    rw [row_sum,Fintype.card_fin]
    exact total.le
  obtain ⟨h,apart⟩ := finish R active light mass h₀ apart₀
  let dest (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective dest := by
    rintro ⟨⟨r,i⟩,hi⟩ ⟨⟨w,j⟩,hj⟩ eq
    change i+h (r+v i) = j+h (w+v j) at eq
    have mem (r i : Fin n) (hi : (r,i)∈S) : i+h (r+v i) ∈ shift (R (r+v i)) (h (r+v i)) := by
      apply mem_map.mpr
      exact ⟨i,by simpa [R,row,A,column] using hi,rfl⟩
    have same : r+v i = w+v j := by
      by_contra diff
      exact disjoint_left.mp (apart _ _ diff) (mem r i hi) (eq ▸ mem w j hj)
    rw [same] at eq
    have ij := add_right_cancel eq
    subst j
    exact Subtype.ext (Prod.ext (add_right_cancel same) rfl)
  have both := (Fintype.bijective_iff_injective_and_card dest).mpr ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := both.surjective j
  exact ⟨p.val,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩
end Bridge
end ToroidalSide50Restore
end
section
namespace ToroidalSide57
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide57Strong
private theorem body_count (t : K  →  ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (k : ℕ) (hk : 2 ≤ k) :
    r.count k=(level t k).card := by
  classical
  let S := univ.filter (fun y => 2 ≤ t y)
  have eq : S.filter (fun y => t y=k) = level t k := by
    ext y
    simp only [S,level,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h ▸ hk,h⟩⟩
  rw [←eq,←show ((S.toList.toFinset.filter (fun y => t y=k)).card)=(S.filter (fun y => t y=k)).card by simp,
    S.nodup_toList.card_eq_countP,order.count_eq]
  change (S.toList.map t).count k=_
  simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]
theorem transversal : OMA.S_mo_271115.hasColumnTransversal 57 := by
  classical
  apply ToroidalSide50Restore.restore_from_core 57
  apply ToroidalSide50Restore.Bridge.core
  intro A mass two
  obtain ⟨v,result⟩:=ToroidalSide57Pin.row_layout A mass two
  let R:=row A univ v
  let f:=load A v
  let s:=univ.filter (fun y=>2 ≤ f y)
  let r:=s.toList.map f
  have cnt (k:ℕ) (lo:2 ≤ k) (hi:k<4) : r.count k=(hist 3 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 3 f hi).symm
  have hp:=cnt 2 (by decide) (by decide)
  have ht:=cnt 3 (by decide) (by decide)
  have common:(∀y,f y ≤ 3) ∧ (r.count 3 ≤ 8 ∧ r.count 2+2*r.count 3 ≤ 20) ∧
      (r.count 3=0 → r.count 2=20 → ToroidalSide57Pin.Different A v):=by
    rcases result with ⟨cap,last⟩|⟨⟨cap,last⟩,different⟩
    · have win:=of_decide_eq_true last
      change _ ≤ 8 ∧ _+2*_ ≤ 20 ∧ (_=0 → _ ≤ 19) at win
      refine ⟨cap,?_,?_⟩
      · rw [hp,ht]
        exact ⟨win.1,win.2.1⟩
      · intro h0 h20
        have p19:(hist 3 f).getD 2 0 ≤ 19:=win.2.2 (ht.symm.trans h0)
        have p20:(hist 3 f).getD 2 0=20:=hp.symm.trans h20
        exact False.elim ((by decide : ¬(20:ℕ) ≤ 19) (p20 ▸ p19))
    · have win:=of_decide_eq_true last
      exact ⟨cap,by rw [hp,ht]; exact win,fun _ _=> different⟩
  obtain ⟨cap,ok,different⟩:=common
  have isSmall(k:ℕ)(hk:k∈r):k=2 ∨ k=3:=by
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hk
    have ll:= (mem_filter.mp (show y∈s from mem_toList.mp hy)).2
    have hh:=cap y
    omega
  have diff (h0:r.count 3=0) (h20:r.count 2=20) :
      ∃y∈s,∃i∈R y,∃j∈R y,i.val%19≠j.val%19:=by
    obtain ⟨y,i,hi,j,hj,ne⟩:=different h0 h20
    have ij:i≠j:=fun eq=> ne (eq ▸ rfl)
    have num:1<(R y).card:=Finset.one_lt_card.mpr ⟨i,hi,j,hj,ij⟩
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,num⟩,i,hi,j,hj,ne⟩
  obtain ⟨h,apart⟩:=ToroidalSide57Packing.pack_rows R s r (List.Perm.refl _) isSmall ok diff
  exact ⟨v,h,fun i hi j hj ne=> apart i hi j hj ne⟩
end ToroidalSide57
end
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1.H4 := ToroidalR8FiniteBand.ToroidalSide57.transversal
