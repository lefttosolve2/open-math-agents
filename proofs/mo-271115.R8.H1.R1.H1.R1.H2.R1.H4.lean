import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H2_R1

/-! Six short rows on five common columns of side 40.
Credit: @Katsurado
-/

namespace ToroidalR8FiniteBand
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
end ToroidalReservedPairs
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
private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)
private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)
end ToroidalThreeHorizontal
namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)
private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)
end ToroidalSide35Difference
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 40
def res (a : K) : Fin 4 := ⟨a.val%4,Nat.mod_lt _ (by decide)⟩
def high (d : K) := ∃ k : K, k*d=4
def five (d : K) := Function.Injective (fun k : Fin 5 => (k.val : K)*d)
def hits (F : Finset K) (a : Fin 4) := ∃x∈F, res x=a
private theorem res_sub : ∀ a b : K, res (a-b)=res a-res b := by decide +kernel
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
def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}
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
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}
def first (R : I → Finset K) (i : I) (a : K) : Pack R :=
  (Pack.empty R).put i (by simp [Pack.empty]) (-a) (by simp [Pack.empty])
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal Fin.NatCast
variable {I : Type*} [DecidableEq I]
def lowd : Fin 6 → K := ![5,8,10,15,16,20]
instance (d : K) : Decidable (high d) := inferInstanceAs (Decidable (∃ k : K, k*d=4))
instance (d : K) : Decidable (five d) := inferInstanceAs (Decidable (Function.Injective (fun k : Fin 5 => (k.val : K)*d)))
def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]
private def starts3 : Fin 6 → Fin 3 → K := ![![9,34,28],![0,13,18],![2,27,19],![10,30,17],![15,22,35],![16,4,23]]
private def starts2 : Fin 6 → Fin 2 → K := ![![17,16],![25,20],![37,3],![12,31],![26,14],![9,15]]
private def cells {m : ℕ} (start : Fin 6 → Fin m → K) (j : Fin 6) (k : Fin m) : Finset K := {start j k,start j k+lowd j}
private def hole (x : K) : Bool := Nat.testBit 914853989683 x.val
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
def threeFit (F A B C : Finset K) := ∃ u v w : K,
    Disjoint F (shift A u) ∧ Disjoint F (shift B v) ∧ Disjoint F (shift C w) ∧
    Disjoint (shift A u) (shift B v) ∧ Disjoint (shift A u) (shift C w) ∧ Disjoint (shift B v) (shift C w)
end ToroidalSide40Packing
namespace ToroidalSide40Six
def tri : ℕ → List ℕ
  | 0 => [0,1,2]
  | 1 => [0,1,3]
  | 2 => [0,1,4]
  | 3 => [0,2,3]
  | 4 => [0,2,4]
  | 5 => [0,3,4]
  | 6 => [1,2,3]
  | 7 => [1,2,4]
  | 8 => [1,3,4]
  | 9 => [2,3,4]
  | _ => []
def labels (q : ℕ) (X : Fin 5 → Fin 40) := List.ofFn (fun i : Fin 5 => (X i-X 0).val%q)
def residue (q a b : ℕ) := (a+q-b)%q
def pairCount (q : ℕ) (L : List ℕ) (a b d : ℕ) :=
  ((tri a).map fun i => ((tri b).filter fun j =>
      decide (residue q (L.getD i 0) (L.getD j 0)=d)).length).sum
def common (a b : ℕ) := ((tri a).filter (fun i => decide (i∈tri b))).length
def fee (q : ℕ) (L : List ℕ) (a b d : ℕ) :=
  pairCount q L a b d - (if d=0 then common a b-1 else 0)
def charge (q : ℕ) (L : List ℕ) (earlier later : ℕ×ℕ) :=
  fee q L earlier.1 later.1 (residue q later.2 earlier.2)
def advance (q : ℕ) (L : List ℕ) (prior : List (ℕ×ℕ)) : List (ℕ×ℕ) → Bool
  | [] => true
  | p::ps => decide ((prior.map (fun a => charge q L a p)).sum < 40/q) &&
      advance q L (p::prior) ps
end ToroidalSide40Six
namespace ToroidalSide40Six
open Finset
def parity (x : Fin 40) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
private theorem parity_sub : ∀x y : Fin 40, (x-y).val%2=(parity x-parity y).val := by decide +kernel
private def norm (m : ℕ) : List ℕ := if m=0 then [0,0,0,0,0]
  else List.replicate m 0 ++ List.replicate (5-m) 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem minority : ∀p : Fin 5→Fin 2, ∃o : Fin 5→Fin 5, Function.Bijective o ∧
    ∃m : Fin 3, List.ofFn (fun i : Fin 5 => (p (o i)-p (o 0)).val)=norm m.val := by decide +kernel
private theorem padded : ∀J : Finset (Fin 5), J.card ≤ 3 →
    ∃a : Fin 10, ∀j∈J,j.val∈tri a.val := by decide +kernel
theorem label_rows (S : Finset (Fin 40)) (R : Fin 6 → Finset (Fin 40)) (width : S.card ≤ 5)
    (inside : ∀i,R i⊆S) (small : ∀i,(R i).card ≤ 3) :
    ∃X : Fin 5→Fin 40, Function.Injective X ∧ ∃m : Fin 3,
      labels 2 X=(if m.val=0 then [0,0,0,0,0] else List.replicate m.val 0 ++ List.replicate (5-m.val) 1) ∧
      ∃tag : Fin 6→ℕ, (∀i,tag i<10) ∧ ∀i, ∀x∈R i, ∃j : Fin 5,j.val∈tri (tag i) ∧ X j=x := by
  classical
  obtain ⟨D,SD,five⟩ := exists_superset_card_eq width (by decide : 5 ≤ Fintype.card (Fin 40))
  let e := D.equivFinOfCardEq five
  let V : Fin 5→Fin 40 := fun i => (e.symm i).val
  obtain ⟨o,bij,m,ordered⟩ := minority (fun i => parity (V i))
  let X := V ∘ o
  have xi : Function.Injective X := (Subtype.val_injective.comp e.symm.injective).comp bij.1
  have sur (x : Fin 40) (hx : x∈D) : ∃j, X j=x := by
    obtain ⟨j,hj⟩ := bij.2 (e ⟨x,hx⟩)
    refine ⟨j,?_⟩
    simp [X,V,hj]
  have ol : labels 2 X=norm m.val := by
    calc
      labels 2 X = List.ofFn (fun i : Fin 5 => (parity (V (o i))-parity (V (o 0))).val) := by
        unfold labels
        apply congrArg List.ofFn
        funext i
        exact parity_sub _ _
      _ = _ := ordered
  have each (i : Fin 6) : ∃a : Fin 10, ∀x∈R i,∃j : Fin 5,j.val∈tri a.val ∧ X j=x := by
    let J := (univ : Finset (Fin 5)).filter (fun j => X j∈R i)
    have sub : J.image X ⊆ R i := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    have hs := card_le_card sub
    rw [card_image_of_injective _ xi] at hs
    obtain ⟨a,cover⟩ := padded J (hs.trans (small i))
    refine ⟨a,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := sur x (SD (inside i hx))
    exact ⟨j,cover j (mem_filter.mpr ⟨mem_univ _,hx⟩),rfl⟩
  choose a ha using each
  exact ⟨X,xi,m,ol,fun i => (a i).val,fun i => (a i).isLt,ha⟩
end ToroidalSide40Six
namespace ToroidalSide40Six
def templates : ℕ → ℕ → List (List (ℕ×ℕ))
  | 2,0 => [[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)]]
  | 2,1 => [[(0,0),(1,0),(2,0),(4,0),(3,1),(5,1)],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)],[(0,0),(1,0),(2,1),(4,0),(5,0),(3,1)],[(0,0),(2,0),(3,0),(4,0),(5,1),(1,0)],[(0,0),(1,0),(2,0),(3,1),(5,0),(4,1)],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,1)],[(0,0),(2,0),(3,0),(4,1),(5,0),(1,0)],[(0,0),(1,0),(3,1),(4,0),(5,0),(2,0)]]
  | 2,2 => [[(0,0),(1,0),(3,0),(4,0),(5,1),(2,0)],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,0)],[(0,0),(1,0),(2,1),(3,1),(5,0),(4,0)],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,1)],[(0,0),(1,0),(3,0),(4,0),(5,0),(2,0)],[(0,0),(2,0),(3,0),(4,1),(5,1),(1,0)],[(0,0),(1,0),(2,0),(3,1),(5,0),(4,1)],[(0,0),(1,0),(2,1),(4,0),(5,0),(3,0)],[(0,0),(1,0),(2,1),(4,0),(5,0),(3,1)],[(0,0),(1,0),(3,1),(4,1),(5,0),(2,0)],[(0,0),(1,1),(2,0),(3,0),(5,0),(4,0)],[(0,0),(2,0),(3,1),(4,0),(5,1),(1,0)],[(0,0),(1,0),(3,0),(4,1),(5,1),(2,0)],[(0,0),(1,0),(2,1),(3,0),(4,0),(5,0)]]
  | 5,1 => [[(0,0),(1,0),(2,1),(3,2),(4,3),(5,4)],[(0,0),(1,0),(2,1),(3,1),(4,2),(5,2)],[(0,0),(1,0),(2,1),(3,1),(4,2),(5,1)],[(0,0),(1,0),(2,0),(3,0),(4,3),(5,3)],[(0,0),(1,0),(2,1),(3,1),(4,2),(5,4)],[(0,0),(1,0),(2,1),(3,2),(4,2),(5,3)],[(0,0),(1,0),(2,1),(3,1),(4,1),(5,1)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,4)],[(0,0),(1,0),(2,0),(3,1),(4,2),(5,3)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,2)],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,3)],[(0,0),(1,1),(2,1),(3,2),(4,2),(5,3)],[(0,0),(1,0),(2,0),(3,0),(4,1),(5,0)],[(0,0),(1,0),(2,0),(3,1),(4,3),(5,3)],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,1)],[(0,0),(1,1),(2,0),(3,2),(4,1),(5,3)],[(0,0),(1,1),(2,0),(3,2),(4,3),(5,3)]]
  | 5,2 => [[(0,0),(1,0),(2,1),(3,2),(4,3),(5,4)],[(0,0),(1,0),(2,1),(3,1),(4,2),(5,2)],[(0,0),(1,0),(2,0),(3,2),(4,3),(5,3)],[(0,0),(1,0),(2,0),(3,1),(4,1),(5,4)],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,1)],[(0,0),(1,0),(2,1),(3,1),(4,2),(5,4)],[(0,0),(1,1),(2,2),(3,0),(4,3),(5,3)],[(0,0),(1,1),(2,2),(3,1),(4,2),(5,3)],[(0,0),(1,0),(2,1),(3,1),(4,0),(5,3)],[(0,0),(1,0),(2,1),(3,0),(4,3),(5,1)],[(0,0),(1,0),(2,1),(3,0),(4,1),(5,4)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,4)],[(0,0),(1,0),(2,0),(3,0),(4,3),(5,4)],[(0,0),(1,0),(2,0),(3,1),(4,2),(5,2)],[(0,0),(1,0),(2,0),(3,2),(4,2),(5,3)],[(0,0),(1,0),(2,1),(3,2),(4,0),(5,2)],[(0,0),(1,1),(2,2),(3,2),(4,3),(5,3)],[(0,0),(1,0),(2,1),(3,1),(4,3),(5,4)],[(0,0),(1,1),(2,2),(3,0),(4,1),(5,3)]]
  | 8,1 => [[(0,0),(1,0),(2,0),(3,0),(4,0),(5,4)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,2)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,6)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,3)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,5)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,7)]]
  | 8,2 => [[(0,0),(1,0),(2,0),(3,0),(4,0),(5,4)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,2)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,1)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,3)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,5)],[(0,0),(1,0),(2,0),(3,0),(4,0),(5,6)]]
  | _,_ => []
end ToroidalSide40Six
namespace ToroidalSide40Six
def colors (m : ℕ) : List ℕ :=
  if m=0 then [0,0,0,0,0] else List.replicate m 0 ++ List.replicate (5-m) 1
def exception : ℕ → List ℕ
  | 1 => [0,1,2,3,4,5]
  | 2 => [3,4,5,6,7,8]
  | _ => []
def actual (r : List ℕ) (t : List (ℕ×ℕ)) :=
  t.map fun p => (r.getD p.1 10,p.2)
def passes (q m : ℕ) (L rows : List ℕ) := (templates q m).any fun t =>
  let mv := actual rows t
  advance q L [] mv && decide ((mv.map Prod.fst).Perm rows ∧ ∀p∈mv, p.2 < q)
theorem unpack {q m : ℕ} {L rows : List ℕ} (h : passes q m L rows=true) :
    ∃ mv : List (ℕ×ℕ), (mv.map Prod.fst).Perm rows ∧ (∀p∈mv,p.2 < q) ∧
      advance q L [] mv=true := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,res⟩ := of_decide_eq_true b
  exact ⟨_,v,res,a⟩
def multis : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | n+1,low => (List.range (10-low)).flatMap fun j =>
      (multis n (low+j)).map ((low+j)::·)
theorem mem_multis (l : List ℕ) (low : ℕ) (sorted : l.Pairwise (·≤·))
    (range : ∀k∈l, low ≤ k ∧ k<10) : l∈multis l.length low := by
  induction l generalizing low with
  | nil => simp [multis]
  | cons a l ih =>
    have ha := range a (by simp)
    obtain ⟨hl,hs⟩ := List.pairwise_cons.mp sorted
    simp only [List.length_cons,multis,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨a-low,by omega,l,?_,by rw [show low+(a-low)=a by omega]⟩
    rw [show low+(a-low)=a by omega]
    exact ih a hs (fun k hk => ⟨hl k hk,(range k (by simp [hk])).2⟩)
def parityMatrix : ℕ → ℕ
  | 0 => 0x7080808080808090909080708080809090808090808070809080908090808080807090908090808080809090708080808090809080908070808090808090908080807090808090808090808090708080908090808090808070809090808090808080807
  | 1 => 0x7080808353535363636080708083536363535360808070836353635363508080807363635363535353536364344444444453536353644434444454435363635444443454444363535364444454344443635363544454444434436363535454444444443
  | 2 => 0x7353535353535636363354344444445455353543544434445444553545335444443454544545353354445454344445353543545444544434453545335454544444443545353635353545353544344446353545353545344434463545353545353444443
  | _ => 0
def quickFee (m a b d : ℕ) := ((parityMatrix m >>> (4*(d+2*b+20*a))) % 16)
theorem quick_fee : ∀ m : Fin 3, ∀a b : Fin 10, ∀d : Fin 2,
    quickFee m.val a.val b.val d.val=fee 2 (colors m.val) a.val b.val d.val := by decide +kernel
def quickAdvance (m : ℕ) (prior : List (ℕ×ℕ)) : List (ℕ×ℕ) → Bool
  | [] => true
  | p::ps => decide ((prior.map fun a => quickFee m a.1 p.1 (residue 2 p.2 a.2)).sum < 20) &&
      quickAdvance m (p::prior) ps
theorem quick_correct (m : ℕ) (hm : m ≤ 2) (prior left : List (ℕ×ℕ))
    (priorTags : ∀p∈prior,p.1<10) (leftTags : ∀p∈left,p.1<10) :
    quickAdvance m prior left = advance 2 (colors m) prior left := by
  induction left generalizing prior with
  | nil => rfl
  | cons p ps ih =>
    have hp : p.1<10 := leftTags p (by simp)
    have rest := ih (p::prior) (fun a ha => by
      rcases List.mem_cons.mp ha with rfl|y
      · exact hp
      · exact priorTags a y) (fun a ha => leftTags a (by simp [ha]))
    have fees : (prior.map fun a => quickFee m a.1 p.1 (residue 2 p.2 a.2)) =
        prior.map fun a => charge 2 (colors m) a p := by
      apply List.map_congr_left
      intro a ha
      exact quick_fee ⟨m,by omega⟩ ⟨a.1,priorTags a ha⟩ ⟨p.1,hp⟩
        ⟨residue 2 p.2 a.2,Nat.mod_lt _ (by decide)⟩
    simp [quickAdvance,advance,fees,rest]
def quickPass (m : ℕ) (row : List ℕ) := (templates 2 m).any fun t =>
  let mv := actual row t
  quickAdvance m [] mv && decide ((mv.map Prod.fst).Perm row ∧ ∀p∈mv,p.2<2)
theorem from_quick (m : ℕ) (hm : m ≤ 2) (r : List ℕ) (tags : ∀a∈r,a<10)
    (h : quickPass m r=true) : passes 2 m (colors m) r=true := by
  obtain ⟨t,ht,ok⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have orig : ((actual r t).map Prod.fst).Perm r ∧ ∀p∈actual r t,p.2<2 := of_decide_eq_true b
  have members (p) (hp : p∈actual r t) : p.1<10 := tags _ (orig.1.mem_iff.mp (List.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [quick_correct m hm [] (actual r t) (by simp) members] at a
  exact List.any_eq_true.mpr ⟨t,ht,Bool.and_eq_true_iff.mpr ⟨a,b⟩⟩
def parCase (m : ℕ) (r : List ℕ) := decide (r=exception m) || quickPass m r
def words : ℕ → ℕ → List (List ℕ)
  | _,0 => [[]]
  | q,n+1 => (List.range q).flatMap fun i => (words q n).map (i::·)
theorem mem_words (q : ℕ) (l : List ℕ) (bound : ∀k∈l,k < q) : l∈words q l.length := by
  induction l with
  | nil => simp [words]
  | cons x l ih =>
    simp only [List.length_cons,words,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨x,bound x (by simp),l,ih (fun k hk => bound k (by simp [hk])),rfl⟩
def alt (q m : ℕ) (L : List ℕ) :=
  if (q=5 ∧ L=[0,0,0,0,0]) ∨ (q=8 ∧ ¬L.Nodup) then true
  else passes q m L (exception m)
end ToroidalSide40Six
namespace ToroidalSide40Six
private theorem alternative (other_branch : ∀ q m a : ℕ, (q=5 ∨ q=8) → (m=1 ∨ m=2) → a < q → ((words q 3).all fun tail => alt q m (0::a::tail))=true) (q m : ℕ) (hq : q=5 ∨ q=8) (hm : m=1 ∨ m=2)
    (tail : List ℕ) (ln : tail.length=4) (limits : ∀x∈tail,x < q) :
    alt q m (0::tail)=true := by
  cases tail with
  | nil => simp at ln
  | cons a rem =>
    have len : rem.length=3 := by simpa using ln
    have mem := mem_words q rem (fun x hx => limits x (by simp [hx]))
    rw [len] at mem
    exact List.all_eq_true.mp (other_branch q m a hq hm (limits _ (by simp))) rem mem
private theorem zero_first (q : ℕ) (X : Fin 5 → Fin 40) : ∃ l : List ℕ,
    labels q X=0::l ∧ l.length=4 ∧ ∀k∈l,k < q ∨ q=0 := by
  let l := List.ofFn (fun i : Fin 4 => (X i.succ-X 0).val%q)
  refine ⟨l,?_,by simp [l],?_⟩
  · simp [labels,List.ofFn_succ,l]
  · intro k hk
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    by_cases h : q=0
    · exact Or.inr h
    exact Or.inl (Nat.mod_lt _ (by omega))
private theorem split_residues : ∀ a b : Fin 40, a.val%5=0 → b.val%5=0 →
    a.val%8=b.val%8 → a=b := by decide +kernel
theorem choose_order_of_checks (par_checked : ∀m : ℕ, m ≤ 2 → (multis 6 0).all (parCase m)=true)
    (other_branch : ∀ q m a : ℕ, (q=5 ∨ q=8) → (m=1 ∨ m=2) → a < q → ((words q 3).all fun tail => alt q m (0::a::tail))=true)
    (X : Fin 5 → Fin 40) (inj : Function.Injective X)
    (m : ℕ) (hm : m ≤ 2) (par : labels 2 X=colors m)
    (row : List ℕ) (ln : row.length=6) (tags : ∀t∈row,t<10) :
    ∃ q : ℕ, (q=2 ∨ q=5 ∨ q=8) ∧ ∃mv : List (ℕ×ℕ),
      (mv.map Prod.fst).Perm row ∧ (∀p∈mv,p.2 < q) ∧ advance q (labels q X) [] mv=true := by
  let r := row.mergeSort (fun a b => decide (a ≤ b))
  have perm : r.Perm row := List.mergeSort_perm _ _
  have len : r.length=6 := perm.length_eq.trans ln
  have ordered : r.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) row
  have rc := mem_multis r 0 ordered (fun k hk => ⟨Nat.zero_le _,tags k (perm.mem_iff.mp hk)⟩)
  rw [len] at rc
  have computed := List.all_eq_true.mp (par_checked m hm) r rc
  rcases Bool.or_eq_true_iff.mp computed with ex | ready
  · have eq := of_decide_eq_true ex
    have m12 : m=1 ∨ m=2 := by
      have z : m≠0 := by rintro rfl; simp [exception] at eq; simp [eq] at len
      omega
    obtain ⟨l,ls,ll,lb⟩ := zero_first 5 X
    have five := alternative other_branch 5 m (Or.inl rfl) m12 l ll (fun k hk => (lb k hk).resolve_right (by decide))
    by_cases all5 : labels 5 X=[0,0,0,0,0]
    · have zeros (i : Fin 5) : (X i-X 0).val%5=0 := by
        have ev := congrArg (fun z : List ℕ => z.getD i.val 0) all5
        fin_cases i <;> simpa [labels] using ev
      have nd : (labels 8 X).Nodup := List.nodup_ofFn.mpr (fun i j h =>
        inj (sub_left_inj.mp (split_residues _ _ (zeros i) (zeros j) h)))
      obtain ⟨l8,ls8,ll8,lb8⟩ := zero_first 8 X
      have eight := alternative other_branch 8 m (Or.inr rfl) m12 l8 ll8 (fun k hk => (lb8 k hk).resolve_right (by decide))
      rw [←ls8] at eight
      have ok : passes 8 m (labels 8 X) (exception m)=true := by simpa [alt,nd] using eight
      obtain ⟨mv,pr,hr,cert⟩ := unpack ok
      exact ⟨8,by decide,mv,pr.trans (eq ▸ perm),hr,cert⟩
    · rw [←ls] at five
      have ok : passes 5 m (labels 5 X) (exception m)=true := by simpa [alt,all5] using five
      obtain ⟨mv,pr,hr,cert⟩ := unpack ok
      exact ⟨5,by decide,mv,pr.trans (eq ▸ perm),hr,cert⟩
  · obtain ⟨mv,pr,hr,cert⟩ := unpack (from_quick m hm r (fun x hx => tags x (perm.mem_iff.mp hx)) ready)
    exact ⟨2,by decide,mv,pr.trans perm,hr,par.symm ▸ cert⟩
end ToroidalSide40Six
namespace ToroidalSide40Six
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_0 : ((multis 4 0).all fun l => parCase 0 (0::0::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_1 : ((multis 4 1).all fun l => parCase 0 (0::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_2 : ((multis 4 2).all fun l => parCase 0 (0::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_3 : ((multis 4 3).all fun l => parCase 0 (0::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_4 : ((multis 4 4).all fun l => parCase 0 (0::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_5 : ((multis 4 5).all fun l => parCase 0 (0::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_6 : ((multis 4 6).all fun l => parCase 0 (0::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_7 : ((multis 4 7).all fun l => parCase 0 (0::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_8 : ((multis 4 8).all fun l => parCase 0 (0::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p0_9 : ((multis 4 9).all fun l => parCase 0 (0::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r0 (j : ℕ) (lo : 0 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (0::j::l))=true := by
  interval_cases j
  · exact parity0_p0_0
  · exact parity0_p0_1
  · exact parity0_p0_2
  · exact parity0_p0_3
  · exact parity0_p0_4
  · exact parity0_p0_5
  · exact parity0_p0_6
  · exact parity0_p0_7
  · exact parity0_p0_8
  · exact parity0_p0_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_1 : ((multis 4 1).all fun l => parCase 0 (1::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_2 : ((multis 4 2).all fun l => parCase 0 (1::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_3 : ((multis 4 3).all fun l => parCase 0 (1::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_4 : ((multis 4 4).all fun l => parCase 0 (1::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_5 : ((multis 4 5).all fun l => parCase 0 (1::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_6 : ((multis 4 6).all fun l => parCase 0 (1::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_7 : ((multis 4 7).all fun l => parCase 0 (1::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_8 : ((multis 4 8).all fun l => parCase 0 (1::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p1_9 : ((multis 4 9).all fun l => parCase 0 (1::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r1 (j : ℕ) (lo : 1 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (1::j::l))=true := by
  interval_cases j
  · exact parity0_p1_1
  · exact parity0_p1_2
  · exact parity0_p1_3
  · exact parity0_p1_4
  · exact parity0_p1_5
  · exact parity0_p1_6
  · exact parity0_p1_7
  · exact parity0_p1_8
  · exact parity0_p1_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_2 : ((multis 4 2).all fun l => parCase 0 (2::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_3 : ((multis 4 3).all fun l => parCase 0 (2::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_4 : ((multis 4 4).all fun l => parCase 0 (2::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_5 : ((multis 4 5).all fun l => parCase 0 (2::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_6 : ((multis 4 6).all fun l => parCase 0 (2::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_7 : ((multis 4 7).all fun l => parCase 0 (2::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_8 : ((multis 4 8).all fun l => parCase 0 (2::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p2_9 : ((multis 4 9).all fun l => parCase 0 (2::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r2 (j : ℕ) (lo : 2 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (2::j::l))=true := by
  interval_cases j
  · exact parity0_p2_2
  · exact parity0_p2_3
  · exact parity0_p2_4
  · exact parity0_p2_5
  · exact parity0_p2_6
  · exact parity0_p2_7
  · exact parity0_p2_8
  · exact parity0_p2_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_3 : ((multis 4 3).all fun l => parCase 0 (3::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_4 : ((multis 4 4).all fun l => parCase 0 (3::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_5 : ((multis 4 5).all fun l => parCase 0 (3::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_6 : ((multis 4 6).all fun l => parCase 0 (3::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_7 : ((multis 4 7).all fun l => parCase 0 (3::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_8 : ((multis 4 8).all fun l => parCase 0 (3::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p3_9 : ((multis 4 9).all fun l => parCase 0 (3::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r3 (j : ℕ) (lo : 3 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (3::j::l))=true := by
  interval_cases j
  · exact parity0_p3_3
  · exact parity0_p3_4
  · exact parity0_p3_5
  · exact parity0_p3_6
  · exact parity0_p3_7
  · exact parity0_p3_8
  · exact parity0_p3_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_4 : ((multis 4 4).all fun l => parCase 0 (4::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_5 : ((multis 4 5).all fun l => parCase 0 (4::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_6 : ((multis 4 6).all fun l => parCase 0 (4::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_7 : ((multis 4 7).all fun l => parCase 0 (4::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_8 : ((multis 4 8).all fun l => parCase 0 (4::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p4_9 : ((multis 4 9).all fun l => parCase 0 (4::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r4 (j : ℕ) (lo : 4 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (4::j::l))=true := by
  interval_cases j
  · exact parity0_p4_4
  · exact parity0_p4_5
  · exact parity0_p4_6
  · exact parity0_p4_7
  · exact parity0_p4_8
  · exact parity0_p4_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p5_5 : ((multis 4 5).all fun l => parCase 0 (5::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p5_6 : ((multis 4 6).all fun l => parCase 0 (5::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p5_7 : ((multis 4 7).all fun l => parCase 0 (5::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p5_8 : ((multis 4 8).all fun l => parCase 0 (5::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p5_9 : ((multis 4 9).all fun l => parCase 0 (5::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r5 (j : ℕ) (lo : 5 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (5::j::l))=true := by
  interval_cases j
  · exact parity0_p5_5
  · exact parity0_p5_6
  · exact parity0_p5_7
  · exact parity0_p5_8
  · exact parity0_p5_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p6_6 : ((multis 4 6).all fun l => parCase 0 (6::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p6_7 : ((multis 4 7).all fun l => parCase 0 (6::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p6_8 : ((multis 4 8).all fun l => parCase 0 (6::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p6_9 : ((multis 4 9).all fun l => parCase 0 (6::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r6 (j : ℕ) (lo : 6 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (6::j::l))=true := by
  interval_cases j
  · exact parity0_p6_6
  · exact parity0_p6_7
  · exact parity0_p6_8
  · exact parity0_p6_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p7_7 : ((multis 4 7).all fun l => parCase 0 (7::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p7_8 : ((multis 4 8).all fun l => parCase 0 (7::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p7_9 : ((multis 4 9).all fun l => parCase 0 (7::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r7 (j : ℕ) (lo : 7 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (7::j::l))=true := by
  interval_cases j
  · exact parity0_p7_7
  · exact parity0_p7_8
  · exact parity0_p7_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p8_8 : ((multis 4 8).all fun l => parCase 0 (8::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p8_9 : ((multis 4 9).all fun l => parCase 0 (8::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r8 (j : ℕ) (lo : 8 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (8::j::l))=true := by
  interval_cases j
  · exact parity0_p8_8
  · exact parity0_p8_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity0_p9_9 : ((multis 4 9).all fun l => parCase 0 (9::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity0_r9 (j : ℕ) (lo : 9 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (9::j::l))=true := by
  interval_cases j
  · exact parity0_p9_9
set_option maxHeartbeats 0 in
private theorem parity0_sorted_prefix_checked (a j : ℕ) (ha : a<10) (lo : a ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 0 (a::j::l))=true := by
  interval_cases a
  · exact parity0_r0 j lo hi
  · exact parity0_r1 j lo hi
  · exact parity0_r2 j lo hi
  · exact parity0_r3 j lo hi
  · exact parity0_r4 j lo hi
  · exact parity0_r5 j lo hi
  · exact parity0_r6 j lo hi
  · exact parity0_r7 j lo hi
  · exact parity0_r8 j lo hi
  · exact parity0_r9 j lo hi
set_option maxHeartbeats 0 in
private theorem parity0_branch (a : ℕ) (ha : a<10) :
    ((multis 5 a).all fun l => parCase 0 (a::l))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range (10-a)).flatMap (fun j => (multis 4 (a+j)).map ((a+j)::·)) at hr
  obtain ⟨j,hj,ok⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,tm,rfl⟩ := List.mem_map.mp ok
  exact List.all_eq_true.mp (parity0_sorted_prefix_checked a (a+j) ha (by omega) (by have := List.mem_range.mp hj; omega)) tail tm
set_option maxHeartbeats 0 in
theorem checkedParity0 : (multis 6 0).all (parCase 0)=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range 10).flatMap (fun j => (multis 5 (0+j)).map ((0+j)::·)) at hr
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Nat.zero_add] at hr
  obtain ⟨a,ha,l,hl,rfl⟩ := hr
  exact List.all_eq_true.mp (parity0_branch a ha) l hl
end ToroidalSide40Six
namespace ToroidalSide40Six
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_0 : ((multis 4 0).all fun l => parCase 1 (0::0::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_1 : ((multis 4 1).all fun l => parCase 1 (0::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_2 : ((multis 4 2).all fun l => parCase 1 (0::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_3 : ((multis 4 3).all fun l => parCase 1 (0::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_4 : ((multis 4 4).all fun l => parCase 1 (0::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_5 : ((multis 4 5).all fun l => parCase 1 (0::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_6 : ((multis 4 6).all fun l => parCase 1 (0::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_7 : ((multis 4 7).all fun l => parCase 1 (0::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_8 : ((multis 4 8).all fun l => parCase 1 (0::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p0_9 : ((multis 4 9).all fun l => parCase 1 (0::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r0 (j : ℕ) (lo : 0 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (0::j::l))=true := by
  interval_cases j
  · exact parity1_p0_0
  · exact parity1_p0_1
  · exact parity1_p0_2
  · exact parity1_p0_3
  · exact parity1_p0_4
  · exact parity1_p0_5
  · exact parity1_p0_6
  · exact parity1_p0_7
  · exact parity1_p0_8
  · exact parity1_p0_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_1 : ((multis 4 1).all fun l => parCase 1 (1::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_2 : ((multis 4 2).all fun l => parCase 1 (1::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_3 : ((multis 4 3).all fun l => parCase 1 (1::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_4 : ((multis 4 4).all fun l => parCase 1 (1::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_5 : ((multis 4 5).all fun l => parCase 1 (1::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_6 : ((multis 4 6).all fun l => parCase 1 (1::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_7 : ((multis 4 7).all fun l => parCase 1 (1::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_8 : ((multis 4 8).all fun l => parCase 1 (1::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p1_9 : ((multis 4 9).all fun l => parCase 1 (1::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r1 (j : ℕ) (lo : 1 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (1::j::l))=true := by
  interval_cases j
  · exact parity1_p1_1
  · exact parity1_p1_2
  · exact parity1_p1_3
  · exact parity1_p1_4
  · exact parity1_p1_5
  · exact parity1_p1_6
  · exact parity1_p1_7
  · exact parity1_p1_8
  · exact parity1_p1_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_2 : ((multis 4 2).all fun l => parCase 1 (2::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_3 : ((multis 4 3).all fun l => parCase 1 (2::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_4 : ((multis 4 4).all fun l => parCase 1 (2::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_5 : ((multis 4 5).all fun l => parCase 1 (2::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_6 : ((multis 4 6).all fun l => parCase 1 (2::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_7 : ((multis 4 7).all fun l => parCase 1 (2::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_8 : ((multis 4 8).all fun l => parCase 1 (2::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p2_9 : ((multis 4 9).all fun l => parCase 1 (2::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r2 (j : ℕ) (lo : 2 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (2::j::l))=true := by
  interval_cases j
  · exact parity1_p2_2
  · exact parity1_p2_3
  · exact parity1_p2_4
  · exact parity1_p2_5
  · exact parity1_p2_6
  · exact parity1_p2_7
  · exact parity1_p2_8
  · exact parity1_p2_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_3 : ((multis 4 3).all fun l => parCase 1 (3::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_4 : ((multis 4 4).all fun l => parCase 1 (3::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_5 : ((multis 4 5).all fun l => parCase 1 (3::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_6 : ((multis 4 6).all fun l => parCase 1 (3::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_7 : ((multis 4 7).all fun l => parCase 1 (3::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_8 : ((multis 4 8).all fun l => parCase 1 (3::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p3_9 : ((multis 4 9).all fun l => parCase 1 (3::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r3 (j : ℕ) (lo : 3 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (3::j::l))=true := by
  interval_cases j
  · exact parity1_p3_3
  · exact parity1_p3_4
  · exact parity1_p3_5
  · exact parity1_p3_6
  · exact parity1_p3_7
  · exact parity1_p3_8
  · exact parity1_p3_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_4 : ((multis 4 4).all fun l => parCase 1 (4::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_5 : ((multis 4 5).all fun l => parCase 1 (4::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_6 : ((multis 4 6).all fun l => parCase 1 (4::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_7 : ((multis 4 7).all fun l => parCase 1 (4::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_8 : ((multis 4 8).all fun l => parCase 1 (4::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p4_9 : ((multis 4 9).all fun l => parCase 1 (4::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r4 (j : ℕ) (lo : 4 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (4::j::l))=true := by
  interval_cases j
  · exact parity1_p4_4
  · exact parity1_p4_5
  · exact parity1_p4_6
  · exact parity1_p4_7
  · exact parity1_p4_8
  · exact parity1_p4_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p5_5 : ((multis 4 5).all fun l => parCase 1 (5::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p5_6 : ((multis 4 6).all fun l => parCase 1 (5::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p5_7 : ((multis 4 7).all fun l => parCase 1 (5::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p5_8 : ((multis 4 8).all fun l => parCase 1 (5::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p5_9 : ((multis 4 9).all fun l => parCase 1 (5::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r5 (j : ℕ) (lo : 5 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (5::j::l))=true := by
  interval_cases j
  · exact parity1_p5_5
  · exact parity1_p5_6
  · exact parity1_p5_7
  · exact parity1_p5_8
  · exact parity1_p5_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p6_6 : ((multis 4 6).all fun l => parCase 1 (6::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p6_7 : ((multis 4 7).all fun l => parCase 1 (6::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p6_8 : ((multis 4 8).all fun l => parCase 1 (6::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p6_9 : ((multis 4 9).all fun l => parCase 1 (6::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r6 (j : ℕ) (lo : 6 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (6::j::l))=true := by
  interval_cases j
  · exact parity1_p6_6
  · exact parity1_p6_7
  · exact parity1_p6_8
  · exact parity1_p6_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p7_7 : ((multis 4 7).all fun l => parCase 1 (7::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p7_8 : ((multis 4 8).all fun l => parCase 1 (7::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p7_9 : ((multis 4 9).all fun l => parCase 1 (7::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r7 (j : ℕ) (lo : 7 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (7::j::l))=true := by
  interval_cases j
  · exact parity1_p7_7
  · exact parity1_p7_8
  · exact parity1_p7_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p8_8 : ((multis 4 8).all fun l => parCase 1 (8::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p8_9 : ((multis 4 9).all fun l => parCase 1 (8::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r8 (j : ℕ) (lo : 8 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (8::j::l))=true := by
  interval_cases j
  · exact parity1_p8_8
  · exact parity1_p8_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity1_p9_9 : ((multis 4 9).all fun l => parCase 1 (9::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity1_r9 (j : ℕ) (lo : 9 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (9::j::l))=true := by
  interval_cases j
  · exact parity1_p9_9
set_option maxHeartbeats 0 in
private theorem parity1_sorted_prefix_checked (a j : ℕ) (ha : a<10) (lo : a ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 1 (a::j::l))=true := by
  interval_cases a
  · exact parity1_r0 j lo hi
  · exact parity1_r1 j lo hi
  · exact parity1_r2 j lo hi
  · exact parity1_r3 j lo hi
  · exact parity1_r4 j lo hi
  · exact parity1_r5 j lo hi
  · exact parity1_r6 j lo hi
  · exact parity1_r7 j lo hi
  · exact parity1_r8 j lo hi
  · exact parity1_r9 j lo hi
set_option maxHeartbeats 0 in
private theorem parity1_branch (a : ℕ) (ha : a<10) :
    ((multis 5 a).all fun l => parCase 1 (a::l))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range (10-a)).flatMap (fun j => (multis 4 (a+j)).map ((a+j)::·)) at hr
  obtain ⟨j,hj,ok⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,tm,rfl⟩ := List.mem_map.mp ok
  exact List.all_eq_true.mp (parity1_sorted_prefix_checked a (a+j) ha (by omega) (by have := List.mem_range.mp hj; omega)) tail tm
set_option maxHeartbeats 0 in
theorem checkedParity1 : (multis 6 0).all (parCase 1)=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range 10).flatMap (fun j => (multis 5 (0+j)).map ((0+j)::·)) at hr
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Nat.zero_add] at hr
  obtain ⟨a,ha,l,hl,rfl⟩ := hr
  exact List.all_eq_true.mp (parity1_branch a ha) l hl
end ToroidalSide40Six
namespace ToroidalSide40Six
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_0 : ((multis 4 0).all fun l => parCase 2 (0::0::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_1 : ((multis 4 1).all fun l => parCase 2 (0::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_2 : ((multis 4 2).all fun l => parCase 2 (0::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_3 : ((multis 4 3).all fun l => parCase 2 (0::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_4 : ((multis 4 4).all fun l => parCase 2 (0::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_5 : ((multis 4 5).all fun l => parCase 2 (0::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_6 : ((multis 4 6).all fun l => parCase 2 (0::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_7 : ((multis 4 7).all fun l => parCase 2 (0::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_8 : ((multis 4 8).all fun l => parCase 2 (0::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p0_9 : ((multis 4 9).all fun l => parCase 2 (0::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r0 (j : ℕ) (lo : 0 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (0::j::l))=true := by
  interval_cases j
  · exact parity2_p0_0
  · exact parity2_p0_1
  · exact parity2_p0_2
  · exact parity2_p0_3
  · exact parity2_p0_4
  · exact parity2_p0_5
  · exact parity2_p0_6
  · exact parity2_p0_7
  · exact parity2_p0_8
  · exact parity2_p0_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_1 : ((multis 4 1).all fun l => parCase 2 (1::1::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_2 : ((multis 4 2).all fun l => parCase 2 (1::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_3 : ((multis 4 3).all fun l => parCase 2 (1::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_4 : ((multis 4 4).all fun l => parCase 2 (1::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_5 : ((multis 4 5).all fun l => parCase 2 (1::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_6 : ((multis 4 6).all fun l => parCase 2 (1::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_7 : ((multis 4 7).all fun l => parCase 2 (1::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_8 : ((multis 4 8).all fun l => parCase 2 (1::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p1_9 : ((multis 4 9).all fun l => parCase 2 (1::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r1 (j : ℕ) (lo : 1 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (1::j::l))=true := by
  interval_cases j
  · exact parity2_p1_1
  · exact parity2_p1_2
  · exact parity2_p1_3
  · exact parity2_p1_4
  · exact parity2_p1_5
  · exact parity2_p1_6
  · exact parity2_p1_7
  · exact parity2_p1_8
  · exact parity2_p1_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_2 : ((multis 4 2).all fun l => parCase 2 (2::2::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_3 : ((multis 4 3).all fun l => parCase 2 (2::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_4 : ((multis 4 4).all fun l => parCase 2 (2::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_5 : ((multis 4 5).all fun l => parCase 2 (2::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_6 : ((multis 4 6).all fun l => parCase 2 (2::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_7 : ((multis 4 7).all fun l => parCase 2 (2::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_8 : ((multis 4 8).all fun l => parCase 2 (2::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p2_9 : ((multis 4 9).all fun l => parCase 2 (2::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r2 (j : ℕ) (lo : 2 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (2::j::l))=true := by
  interval_cases j
  · exact parity2_p2_2
  · exact parity2_p2_3
  · exact parity2_p2_4
  · exact parity2_p2_5
  · exact parity2_p2_6
  · exact parity2_p2_7
  · exact parity2_p2_8
  · exact parity2_p2_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_3 : ((multis 4 3).all fun l => parCase 2 (3::3::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_4 : ((multis 4 4).all fun l => parCase 2 (3::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_5 : ((multis 4 5).all fun l => parCase 2 (3::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_6 : ((multis 4 6).all fun l => parCase 2 (3::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_7 : ((multis 4 7).all fun l => parCase 2 (3::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_8 : ((multis 4 8).all fun l => parCase 2 (3::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p3_9 : ((multis 4 9).all fun l => parCase 2 (3::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r3 (j : ℕ) (lo : 3 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (3::j::l))=true := by
  interval_cases j
  · exact parity2_p3_3
  · exact parity2_p3_4
  · exact parity2_p3_5
  · exact parity2_p3_6
  · exact parity2_p3_7
  · exact parity2_p3_8
  · exact parity2_p3_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_4 : ((multis 4 4).all fun l => parCase 2 (4::4::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_5 : ((multis 4 5).all fun l => parCase 2 (4::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_6 : ((multis 4 6).all fun l => parCase 2 (4::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_7 : ((multis 4 7).all fun l => parCase 2 (4::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_8 : ((multis 4 8).all fun l => parCase 2 (4::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p4_9 : ((multis 4 9).all fun l => parCase 2 (4::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r4 (j : ℕ) (lo : 4 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (4::j::l))=true := by
  interval_cases j
  · exact parity2_p4_4
  · exact parity2_p4_5
  · exact parity2_p4_6
  · exact parity2_p4_7
  · exact parity2_p4_8
  · exact parity2_p4_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p5_5 : ((multis 4 5).all fun l => parCase 2 (5::5::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p5_6 : ((multis 4 6).all fun l => parCase 2 (5::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p5_7 : ((multis 4 7).all fun l => parCase 2 (5::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p5_8 : ((multis 4 8).all fun l => parCase 2 (5::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p5_9 : ((multis 4 9).all fun l => parCase 2 (5::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r5 (j : ℕ) (lo : 5 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (5::j::l))=true := by
  interval_cases j
  · exact parity2_p5_5
  · exact parity2_p5_6
  · exact parity2_p5_7
  · exact parity2_p5_8
  · exact parity2_p5_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p6_6 : ((multis 4 6).all fun l => parCase 2 (6::6::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p6_7 : ((multis 4 7).all fun l => parCase 2 (6::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p6_8 : ((multis 4 8).all fun l => parCase 2 (6::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p6_9 : ((multis 4 9).all fun l => parCase 2 (6::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r6 (j : ℕ) (lo : 6 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (6::j::l))=true := by
  interval_cases j
  · exact parity2_p6_6
  · exact parity2_p6_7
  · exact parity2_p6_8
  · exact parity2_p6_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p7_7 : ((multis 4 7).all fun l => parCase 2 (7::7::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p7_8 : ((multis 4 8).all fun l => parCase 2 (7::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p7_9 : ((multis 4 9).all fun l => parCase 2 (7::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r7 (j : ℕ) (lo : 7 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (7::j::l))=true := by
  interval_cases j
  · exact parity2_p7_7
  · exact parity2_p7_8
  · exact parity2_p7_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p8_8 : ((multis 4 8).all fun l => parCase 2 (8::8::l))=true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p8_9 : ((multis 4 9).all fun l => parCase 2 (8::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r8 (j : ℕ) (lo : 8 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (8::j::l))=true := by
  interval_cases j
  · exact parity2_p8_8
  · exact parity2_p8_9
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem parity2_p9_9 : ((multis 4 9).all fun l => parCase 2 (9::9::l))=true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem parity2_r9 (j : ℕ) (lo : 9 ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (9::j::l))=true := by
  interval_cases j
  · exact parity2_p9_9
set_option maxHeartbeats 0 in
private theorem parity2_sorted_prefix_checked (a j : ℕ) (ha : a<10) (lo : a ≤ j) (hi : j<10) :
    ((multis 4 j).all fun l => parCase 2 (a::j::l))=true := by
  interval_cases a
  · exact parity2_r0 j lo hi
  · exact parity2_r1 j lo hi
  · exact parity2_r2 j lo hi
  · exact parity2_r3 j lo hi
  · exact parity2_r4 j lo hi
  · exact parity2_r5 j lo hi
  · exact parity2_r6 j lo hi
  · exact parity2_r7 j lo hi
  · exact parity2_r8 j lo hi
  · exact parity2_r9 j lo hi
set_option maxHeartbeats 0 in
private theorem parity2_branch (a : ℕ) (ha : a<10) :
    ((multis 5 a).all fun l => parCase 2 (a::l))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range (10-a)).flatMap (fun j => (multis 4 (a+j)).map ((a+j)::·)) at hr
  obtain ⟨j,hj,ok⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,tm,rfl⟩ := List.mem_map.mp ok
  exact List.all_eq_true.mp (parity2_sorted_prefix_checked a (a+j) ha (by omega) (by have := List.mem_range.mp hj; omega)) tail tm
set_option maxHeartbeats 0 in
theorem checkedParity2 : (multis 6 0).all (parCase 2)=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range 10).flatMap (fun j => (multis 5 (0+j)).map ((0+j)::·)) at hr
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Nat.zero_add] at hr
  obtain ⟨a,ha,l,hl,rfl⟩ := hr
  exact List.all_eq_true.mp (parity2_branch a ha) l hl
end ToroidalSide40Six
namespace ToroidalSide40Six
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f1_0 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::0::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f1_1 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::1::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f1_2 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::2::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f1_3 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::3::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f1_4 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::4::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem other5_split1 (a b : ℕ) (ha : a<5) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 1 (0::a::b::tail))=true := by
  interval_cases a
  · exact other5_f1_0 b hb
  · exact other5_f1_1 b hb
  · exact other5_f1_2 b hb
  · exact other5_f1_3 b hb
  · exact other5_f1_4 b hb
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f2_0 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::0::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f2_1 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::1::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f2_2 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::2::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f2_3 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::3::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other5_f2_4 (b : ℕ) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::4::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem other5_split2 (a b : ℕ) (ha : a<5) (hb : b<5) :
    ((words 5 2).all fun tail => alt 5 2 (0::a::b::tail))=true := by
  interval_cases a
  · exact other5_f2_0 b hb
  · exact other5_f2_1 b hb
  · exact other5_f2_2 b hb
  · exact other5_f2_3 b hb
  · exact other5_f2_4 b hb
set_option maxHeartbeats 0 in
theorem checkedOther5 (m a : ℕ) (hm : m=1 ∨ m=2) (ha : a<5) :
    ((words 5 3).all fun tail => alt 5 m (0::a::tail))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range 5).flatMap (fun b => (words 5 2).map (b::·)) at hr
  obtain ⟨b,hb,ok⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,tm,rfl⟩ := List.mem_map.mp ok
  rcases hm with rfl|rfl
  · exact List.all_eq_true.mp (other5_split1 a b ha (List.mem_range.mp hb)) tail tm
  · exact List.all_eq_true.mp (other5_split2 a b ha (List.mem_range.mp hb)) tail tm
end ToroidalSide40Six
namespace ToroidalSide40Six
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_0 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::0::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_1 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::1::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_2 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::2::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_3 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::3::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_4 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::4::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_5 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::5::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_6 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::6::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f1_7 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::7::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem other8_split1 (a b : ℕ) (ha : a<8) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 1 (0::a::b::tail))=true := by
  interval_cases a
  · exact other8_f1_0 b hb
  · exact other8_f1_1 b hb
  · exact other8_f1_2 b hb
  · exact other8_f1_3 b hb
  · exact other8_f1_4 b hb
  · exact other8_f1_5 b hb
  · exact other8_f1_6 b hb
  · exact other8_f1_7 b hb
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_0 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::0::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_1 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::1::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_2 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::2::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_3 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::3::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_4 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::4::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_5 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::5::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_6 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::6::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem other8_f2_7 (b : ℕ) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::7::b::tail))=true := by
  interval_cases b <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem other8_split2 (a b : ℕ) (ha : a<8) (hb : b<8) :
    ((words 8 2).all fun tail => alt 8 2 (0::a::b::tail))=true := by
  interval_cases a
  · exact other8_f2_0 b hb
  · exact other8_f2_1 b hb
  · exact other8_f2_2 b hb
  · exact other8_f2_3 b hb
  · exact other8_f2_4 b hb
  · exact other8_f2_5 b hb
  · exact other8_f2_6 b hb
  · exact other8_f2_7 b hb
set_option maxHeartbeats 0 in
theorem checkedOther8 (m a : ℕ) (hm : m=1 ∨ m=2) (ha : a<8) :
    ((words 8 3).all fun tail => alt 8 m (0::a::tail))=true := by
  apply List.all_eq_true.mpr
  intro r hr
  change r∈(List.range 8).flatMap (fun b => (words 8 2).map (b::·)) at hr
  obtain ⟨b,hb,ok⟩ := List.mem_flatMap.mp hr
  obtain ⟨tail,tm,rfl⟩ := List.mem_map.mp ok
  rcases hm with rfl|rfl
  · exact List.all_eq_true.mp (other8_split1 a b ha (List.mem_range.mp hb)) tail tm
  · exact List.all_eq_true.mp (other8_split2 a b ha (List.mem_range.mp hb)) tail tm
end ToroidalSide40Six
namespace ToroidalSide40Six
theorem choose_order (X : Fin 5 → Fin 40) (inj : Function.Injective X)
    (m : ℕ) (hm : m ≤ 2) (par : labels 2 X=colors m)
    (row : List ℕ) (ln : row.length=6) (tags : ∀t∈row,t<10) :
    ∃ q : ℕ, (q=2 ∨ q=5 ∨ q=8) ∧ ∃mv : List (ℕ×ℕ),
      (mv.map Prod.fst).Perm row ∧ (∀p∈mv,p.2 < q) ∧ advance q (labels q X) [] mv=true := by
  apply choose_order_of_checks _ _ X inj m hm par row ln tags
  · intro m hm
    interval_cases m
    · exact checkedParity0
    · exact checkedParity1
    · exact checkedParity2
  · intro q m a hq hm ha
    rcases hq with rfl|rfl
    · exact checkedOther5 m a hm ha
    · exact checkedOther8 m a hm ha
end ToroidalSide40Six
namespace ToroidalSide40Six
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 40
def bucket (q r : ℕ) : Finset K := univ.filter (fun x : K => x.val%q=r)
theorem bucket_card (q r : ℕ) (hq : q=2 ∨ q=5 ∨ q=8) (hr : r < q) : (bucket q r).card=40/q := by
  rcases hq with rfl|rfl|rfl
  · exact (by decide +kernel : ∀i : Fin 2, (bucket 2 i.val).card=40/2) ⟨r,hr⟩
  · exact (by decide +kernel : ∀i : Fin 5, (bucket 5 i.val).card=40/5) ⟨r,hr⟩
  · exact (by decide +kernel : ∀i : Fin 8, (bucket 8 i.val).card=40/8) ⟨r,hr⟩
private theorem res_sub (q : ℕ) (hq : q=2 ∨ q=5 ∨ q=8) : ∀x y : K,
    (x-y).val%q=residue q (x.val%q) (y.val%q) := by rcases hq with rfl|rfl|rfl <;> decide +kernel
def denied (q r : ℕ) (A B : Finset K) (u : K) := bucket q r ∩ shift (diff A B) u
theorem free_shift {q r : ℕ} {A B : Finset K} (w u : K) (mw : w∈bucket q r)
    (free : w∉denied q r A B u) : Disjoint (shift A u) (shift B w) := by
  apply disjoint_left.mpr
  intro z left right
  obtain ⟨a,ha,ea⟩ := mem_map.mp left
  obtain ⟨b,hb,eb⟩ := mem_map.mp right
  change a+u=z at ea; change b+w=z at eb
  apply free
  refine mem_inter.mpr ⟨mw,mem_map.mpr ⟨a-b,ToroidalSide40Packing.member.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩⟩
  change a-b+u=w
  calc a-b+u = a+u-b := by abel
       _ = w := by rw [ea,←eb]; abel
private def pairs (q : ℕ) (L : List ℕ) (a b d : ℕ) : List (ℕ×ℕ) :=
  (tri a).flatMap (fun i => (((tri b).filter (fun j => decide (residue q (L.getD i 0) (L.getD j 0)=d))).map (fun j => (i,j))))
private theorem pairs_length (q : ℕ) (L : List ℕ) (a b d : ℕ) :
    (pairs q L a b d).length=pairCount q L a b d := by
  simp [pairs,pairCount,List.length_flatMap]
private theorem in_pairs {q a b d i j : ℕ} {L : List ℕ} (hi : i∈tri a) (hj : j∈tri b)
    (valid : residue q (L.getD i 0) (L.getD j 0)=d) : (i,j)∈(pairs q L a b d).toFinset := by
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true valid⟩,rfl⟩⟩
private theorem tri_nd (a : ℕ) : (tri a).Nodup := by unfold tri; split <;> decide
private theorem actual_label (q : ℕ) (X : Fin 5→K) (i : Fin 5) :
    (labels q X).getD i.val 0=(X i-X 0).val%q := by
  fin_cases i <;> simp [labels,List.getD]
theorem fee_bound (q : ℕ) (hq : q=2 ∨ q=5 ∨ q=8) (X : Fin 5→K)
    (before after : ℕ×ℕ) (A B : Finset K) (u : K) (ub : u.val%q=before.2)
    (_br : before.2 < q) (_ar : after.2 < q)
    (ca : ∀x∈A,∃j : Fin 5, j.val∈tri before.1 ∧ X j=x)
    (cb : ∀x∈B,∃j : Fin 5, j.val∈tri after.1 ∧ X j=x) :
    (denied q after.2 A B u).card ≤ charge q (labels q X) before after := by
  classical
  let L := labels q X
  let d := residue q after.2 before.2
  let src := (pairs q L before.1 after.1 d).toFinset
  let point (i : ℕ) : K := if h : i<5 then X ⟨i,h⟩ else 0
  let pos (p : ℕ×ℕ) := point p.1-point p.2+u
  have atPoint (i : Fin 5) : point i.val=X i := by simp [point,i.isLt]
  have cover : denied q after.2 A B u⊆src.image pos := by
    intro z hz
    obtain ⟨inClass,collision⟩ := mem_inter.mp hz
    have rz := (mem_filter.mp inClass).2
    obtain ⟨l,hl,move⟩ := mem_map.mp collision
    change l+u=z at move
    obtain ⟨x,hx,y,hy,offset⟩ := ToroidalSide40Packing.member.mp hl
    obtain ⟨i,hi,rfl⟩ := ca x hx
    obtain ⟨j,hj,rfl⟩ := cb y hy
    have eq : (X i-X 0)-(X j-X 0)=z-u := by rw [←move,←offset]; abel
    have comp := congrArg (fun v : K => v.val%q) eq
    simp only [res_sub q hq] at comp
    have allowed : residue q (L.getD i.val 0) (L.getD j.val 0)=d := by
      change residue q ((labels q X).getD _ 0) ((labels q X).getD _ 0)=residue q after.2 before.2
      rw [actual_label,actual_label,←rz,←ub]
      simpa only [res_sub q hq] using comp
    refine mem_image.mpr ⟨(i.val,j.val),in_pairs hi hj allowed,?_⟩
    change point i.val-point j.val+u=z
    rw [atPoint,atPoint,offset,move]
  have cap : src.card ≤ pairCount q L before.1 after.1 d := (List.toFinset_card_le _).trans_eq (pairs_length ..)
  have simple := ((card_le_card cover).trans (card_image_le : (src.image pos).card ≤ src.card)).trans cap
  change (denied q after.2 A B u).card ≤ pairCount q L before.1 after.1 d-(if d=0 then common before.1 after.1-1 else 0)
  by_cases dz : d=0
  · simp only [dz,if_true] at cap simple ⊢
    by_cases has : common before.1 after.1=0
    · simpa [has] using simple
    let keys := ((tri before.1).filter (fun i => decide (i∈tri after.1))).toFinset
    let diag := keys.image (fun i : ℕ => (i,i))
    have size : diag.card=common before.1 after.1 := by
      rw [show diag.card=keys.card from card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
      exact List.toFinset_card_of_nodup ((tri_nd _).filter _)
    have ds : diag⊆src := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      apply in_pairs ha (of_decide_eq_true hb)
      simp [dz,residue,Nat.add_comm]
    have limit : src.image pos ⊆ (src\diag).image pos ∪ {u} := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      by_cases shared : p∈diag
      · obtain ⟨i,_,rfl⟩ := mem_image.mp shared
        exact mem_union_right _ (by simp [pos])
      · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,shared⟩))
    have bound := (card_le_card (cover.trans limit)).trans (card_union_le _ _)
    have sc := card_sdiff_of_subset ds
    have uc : ((src\diag).image pos).card≤(src\diag).card := card_image_le
    simp only [card_singleton] at bound
    have diag_le := card_le_card ds
    omega
  · simpa [dz] using simple
end ToroidalSide40Six
namespace ToroidalSide40Six
open Finset ToroidalThreeHorizontal
abbrev I := Fin 6
private abbrev Step := I×ℕ
private def desc (tag : I→ℕ) (p : Step) : ℕ×ℕ := (tag p.1,p.2)
private def ids (l : List Step) := (l.map Prod.fst).toFinset
private theorem attach_rows (tag : I→ℕ) (l : List I) (moves : List (ℕ×ℕ))
    (eq : l.map tag=moves.map Prod.fst) :
    ∃ steps : List Step, steps.map (desc tag)=moves ∧ steps.map Prod.fst=l := by
  induction l generalizing moves with
  | nil =>
    simp only [List.map_nil,List.nil_eq,List.map_eq_nil_iff] at eq
    exact ⟨[],by simp [eq],rfl⟩
  | cons i l ih =>
    cases moves with
    | nil => simp at eq
    | cons m ms =>
      obtain ⟨h,rest⟩ := List.cons.inj eq
      obtain ⟨steps,sm,sl⟩ := ih ms rest
      exact ⟨(i,m.2)::steps,by simp [desc,h,sm],by simp [sl]⟩
private def combined (f : Step→Finset K) : List Step→Finset K
  | [] => ∅
  | p::l => f p∪combined f l
private theorem combined_bound (f : Step→Finset K) (fee : Step→ℕ) (l : List Step)
    (each : ∀p∈l,(f p).card ≤ fee p) : (combined f l).card≤(l.map fee).sum := by
  induction l with
  | nil => simp [combined]
  | cons p l ih =>
    exact (card_union_le _ _).trans (Nat.add_le_add (each _ (by simp)) (ih (fun a ha=> each a (by simp [ha]))))
private theorem sub_combined (f : Step→Finset K) (l : List Step) (p : Step) (mem : p∈l) :
    f p⊆combined f l := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact subset_union_left
    · exact (ih tail).trans subset_union_right
private def apart (R : I→Finset K) (s : Finset I) (h : I→K) :=
  ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))
private theorem follow (q : ℕ) (hq : q=2 ∨ q=5 ∨ q=8) (X : Fin 5→K)
    (R : I→Finset K) (tag : I→ℕ)
    (inside : ∀i,∀x∈R i,∃j:Fin 5,j.val∈tri (tag i) ∧ X j=x)
    (todo prev : List Step) (h : I→K)
    (nd : (todo.map Prod.fst).Nodup) (fresh : Disjoint (ids todo) (ids prev))
    (bounds : ∀p∈todo++prev, p.2 < q) (stay : ∀p∈prev,(h p.1).val%q=p.2)
    (sep : apart R (ids prev) h) (ok : advance q (labels q X) (prev.map (desc tag)) (todo.map (desc tag))=true) :
    ∃ w, apart R (ids todo∪ids prev) w := by
  classical
  induction todo generalizing prev h with
  | nil => simpa [ids] using (show ∃w,apart R (ids prev) w from ⟨h,sep⟩)
  | cons p tail ih =>
    have ids_cons (a : Step) (t : List Step) : ids (a::t)=insert a.1 (ids t) := by simp [ids]
    obtain ⟨budget,remains⟩ := Bool.and_eq_true_iff.mp ok
    have cur := bounds p (by simp)
    let F (a : Step) := denied q p.2 (R a.1) (R p.1) (h a.1)
    let fee (a : Step) := charge q (labels q X) (desc tag a) (desc tag p)
    have billed (a : Step) (ha : a∈prev) : (F a).card ≤ fee a :=
      fee_bound q hq X (desc tag a) (desc tag p) _ _ _ (stay a ha)
        (bounds a (by simp [ha])) cur (inside a.1) (inside p.1)
    have strict : (prev.map fee).sum<40/q := by simpa only [List.map_map,Function.comp_def,fee] using of_decide_eq_true budget
    obtain ⟨w,allow,out⟩ := exists_mem_notMem_of_card_lt_card ((combined_bound F fee prev billed).trans_lt
      (strict.trans_eq (bucket_card q p.2 hq cur).symm))
    have against (i : I) (hi : i∈ids prev) :
        Disjoint (shift (R i) (h i)) (shift (R p.1) w) := by
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      subst i
      exact free_shift w _ allow (fun h' => out (sub_combined F prev a ha h'))
    have new : p.1∉ids prev := by
      apply disjoint_left.mp fresh
      rw [ids_cons]; exact mem_insert_self _ _
    let g := Function.update h p.1 w
    have after : apart R (ids (p::prev)) g := by
      rw [ids_cons]
      intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|oldI <;> rcases mem_insert.mp hj with rfl|oldJ
      · exact (ne rfl).elim
      · simpa [g,Function.update_of_ne ne.symm] using (against j oldJ).symm
      · simpa [g,Function.update_of_ne ne] using against i oldI
      · have ni : i≠p.1 := fun e=> new (e ▸ oldI)
        have nj : j≠p.1 := fun e=> new (e ▸ oldJ)
        simpa [g,Function.update_of_ne ni,Function.update_of_ne nj] using sep i oldI j oldJ ne
    have survivor : Disjoint (ids tail) (ids (p::prev)) := by
      rw [ids_cons]
      apply disjoint_left.mpr
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl|orig
      · exact (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp hi)
      · apply disjoint_left.mp fresh _ orig
        rw [ids_cons]; exact mem_insert_of_mem hi
    obtain ⟨u,sol⟩ := ih (p::prev) g (List.nodup_cons.mp nd).2 survivor (by
      intro a ha
      apply bounds a
      simpa [or_left_comm,or_comm,or_assoc] using ha) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · simpa [g] using (mem_filter.mp allow).2
      · have ni : a.1≠p.1 := fun e=> new (e ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,old,rfl⟩)))
        simpa [g,Function.update_of_ne ni] using stay a old) after remains
    refine ⟨u,?_⟩
    simpa [ids_cons,union_insert,insert_union] using sol
theorem place_order (q : ℕ) (hq : q=2 ∨ q=5 ∨ q=8) (X : Fin 5→K) (_inj : Function.Injective X)
    (R : Fin 6→Finset K) (tag : Fin 6→ℕ) (_ht : ∀i,tag i<10)
    (inside : ∀i,∀x∈R i,∃j:Fin 5,j.val∈tri (tag i) ∧ X j=x)
    (moves : List (ℕ×ℕ)) (perm : (moves.map Prod.fst).Perm (List.ofFn tag))
    (range : ∀p∈moves,p.2 < q) (ok : advance q (labels q X) [] moves=true) :
    ∃h : Fin 6→K, ∀i j,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  have lift : Relation.Comp (fun codes rows=> codes=List.map tag rows) List.Perm (moves.map Prod.fst) (List.finRange 6) := by
    rw [List.eq_map_comp_perm]
    simpa [List.finRange,List.map_ofFn] using perm
  obtain ⟨rows,eq,per⟩ := lift
  obtain ⟨steps,matchMoves,matchIds⟩ := attach_rows tag rows moves eq.symm
  have nodup := per.nodup_iff.mpr (List.nodup_finRange 6)
  have full (i : I) : i∈ids steps := List.mem_toFinset.mpr (matchIds ▸ per.mem_iff.mpr (List.mem_finRange i))
  obtain ⟨h,valid⟩ := follow q hq X R tag inside steps [] (fun _=>0) (matchIds ▸ nodup) (by simp [ids])
    (by intro a ha; apply range (desc tag a); rw [←matchMoves]; exact List.mem_map.mpr ⟨a,by simpa using ha,rfl⟩)
    (by simp) (by simp [apart,ids]) (by simpa [matchMoves] using ok)
  exact ⟨h,fun i j ne=> valid i (mem_union_left _ (full i)) j (mem_union_left _ (full j)) ne⟩
end ToroidalSide40Six
namespace ToroidalSide40Six
open Finset ToroidalThreeHorizontal
theorem place (S : Finset (Fin 40)) (R : Fin 6 → Finset (Fin 40)) (width : S.card ≤ 5)
    (inside : ∀i,R i⊆S) (small : ∀i,(R i).card ≤ 3) :
    ∃h : Fin 6→Fin 40, ∀i j,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨X,xi,m,colorsOK,tag,ht,contains⟩ := label_rows S R width inside small
  obtain ⟨q,hq,mv,perm,range,ok⟩ := choose_order X xi m.val (by have := m.isLt; omega)
      colorsOK (List.ofFn tag) (by simp) (by
        intro t h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact ht i)
  exact place_order q hq X xi R tag ht contains mv perm range ok
end ToroidalSide40Six
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1.H4 := ToroidalR8FiniteBand.ToroidalSide40Six.place
