import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Side 48. Separate choices leaving at most thirteen empty rows from the remaining partitions and prove a bound on the vacancies.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_mo_271115

def H1 : Prop := let scale (h:ℕ) : ℕ×ℕ :=
    let d:=h-1
    let radius:=2^26*(d+1)^2
    let types:=2^(d+1)+1
    let K:=(2^25*types)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(radius+2)+1)^d
    let Z:=(2*(2*(radius+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*types*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
  let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((scale h).1+1))
  let bands:ℕ:=10^22+1
  let N:=max (max (cut bands) ((Finset.range bands).sup (fun j=>
    max (scale (cut j)).2 (scale (cut j)).1))) 1
  ∀ (n : ℕ) [NeZero n], n < N → 48 < n → ¬n.Prime → n ≠ 55 → n ≠ 57 → n ≠ 58 →
  ∀ S : Finset (Cell n), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let score (v : Shifts n) (d : Fin n) : ℕ := ∑p∈S, 2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀ c z : Fin n, score 0 0 ≤ score (Function.update 0 c z) 0) →
    (∀ d : Fin n, score 0 0 ≤ score 0 d) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

/-- Paired boards for which every column rotation leaves at least fourteen empty
rows, and the column sizes satisfy the stated arithmetic bounds. -/
def H2 : Prop :=
  ∀ A : Fin 48 → Finset (Fin 48), (∑ i, (A i).card) = 48 →
    (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
    let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i => y-v i ∈ A i)
    let holes := fun v => (univ.filter (fun y => (row v y).card = 0)).card
    let sizes := (univ.filter (fun i => (A i).Nonempty)).toList.map (fun i => (A i).card)
    ¬(∃ v, holes v ≤ 13) → (3 ≤ sizes.length ∧ sizes.length ≤ 12 ∧
     ∀ o : List ℕ, o.Perm sizes → 14 ≤ o.foldl (fun e s => e*(48-s)/48) 48) →
    ∃ v h : Fin 48 → Fin 48, ∀ i ∈ univ.filter (fun y => 2 ≤ (row v y).card),
      ∀ j ∈ univ.filter (fun y => 2 ≤ (row v y).card), i ≠ j →
        Disjoint ((row v i).map (Equiv.addRight (h i)).toEmbedding)
          ((row v j).map (Equiv.addRight (h j)).toEmbedding)

/-- Paired boards with column rotations leaving at most thirteen empty rows. -/
def H3 : Prop :=
  ∀ A : Fin 48 → Finset (Fin 48), (∑ i, (A i).card) = 48 →
    (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
    let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i => y-v i ∈ A i)
    let holes := fun v => (univ.filter (fun y => (row v y).card = 0)).card
    (∃ v, holes v ≤ 13) →
    ∃ v h : Fin 48 → Fin 48, ∀ i ∈ univ.filter (fun y => 2 ≤ (row v y).card),
      ∀ j ∈ univ.filter (fun y => 2 ≤ (row v y).card), i ≠ j →
        Disjoint ((row v i).map (Equiv.addRight (h i)).toEmbedding)
          ((row v j).map (Equiv.addRight (h j)).toEmbedding)

/-- Ordered averaging separates the column sizes at fourteen empty rows.
Fifteen always suffices, and only four partitions can require fifteen. -/
def H4 : Prop :=
  ∀ A : Fin 48 → Finset (Fin 48), (∑ i, (A i).card) = 48 →
    (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
    let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i => y-v i ∈ A i)
    let holes := fun v => (univ.filter (fun y => (row v y).card = 0)).card
    let sizes := (univ.filter (fun i => (A i).Nonempty)).toList.map (fun i => (A i).card)
    ((∃ v, holes v ≤ 13) ∨ (3 ≤ sizes.length ∧ sizes.length ≤ 12 ∧
     ∀ o : List ℕ, o.Perm sizes → 14 ≤ o.foldl (fun e s => e*(48-s)/48) 48)) ∧
    (∃ v, holes v ≤ 15) ∧
    ((∀ v, 15 ≤ holes v) → ∃ c ∈ [[8,8,8,8,8,8],[8,8,8,12,12],[8,10,10,10,10],[12,12,12,12]], c.Perm sizes)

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

/-- Convert a placement of all nonsingleton rows into the board's exact transversal. -/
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.H1 := by
  intro later hard easy cover n inst upper lower composite e55 e57 e58 S size paired
  by_cases after : 48 < n
  · exact later n upper after composite e55 e57 e58 S size paired
  have side : n = 48 := by omega
  subst n
  intro _ _ _
  apply Bridge.core _ S size paired
  intro A total two
  let row := fun (v : Fin 48 → Fin 48) (y : Fin 48) => univ.filter (fun i => y-v i∈A i)
  by_cases few : ∃ v, (univ.filter (fun y => (row v y).card=0)).card ≤ 13
  · exact easy A total two few
  · exact hard A total two few (((cover A total two).1).resolve_left few)
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1
