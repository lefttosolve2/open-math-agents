import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Vertically balance an arbitrary 54-mark board. The integer certificate
handles 654 ordinary populations. Three relative shifts handle the remaining
population of six nine-mark columns.
Credit: @Katsurado
-/

namespace ToroidalPartial
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

-- A cell is written (column, row).
def height (v : K → K) (P : K × K) := P.2 + v P.1
def fiber (S : Finset (K × K)) (v : K → K) (y : K) :=
  S.filter (fun P => height v P = y)
def weight (S : Finset (K × K)) (v : K → K) :=
  ∑ y : K, (fiber S v y).card * ((fiber S v y).card - 1)

private theorem pair_bound (P Q : K × K) (hne : P ≠ Q) :
    Fintype.card K * ((univ : Finset (K → K)).filter (fun v => height v P = height v Q)).card
      ≤ Fintype.card (K → K) := by
  classical
  let T := (univ : Finset (K → K)).filter (fun v => height v P = height v Q)
  let encode : K × T → (K → K) := fun z => Function.update z.2.val P.1 z.1
  have inj : Function.Injective encode := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    change Function.update v.val P.1 x = Function.update w.val P.1 y at h
    have hxy : x = y := by simpa using congrFun h P.1
    have hv := (mem_filter.mp v.property).2
    have hw := (mem_filter.mp w.property).2
    change P.2 + v.val P.1 = Q.2 + v.val Q.1 at hv
    change P.2 + w.val P.1 = Q.2 + w.val Q.1 at hw
    have different : Q.1 ≠ P.1 := by
      intro eq
      rw [eq] at hv
      exact hne (Prod.ext eq.symm (add_right_cancel hv))
    have agree (k : K) (hk : k ≠ P.1) : v.val k = w.val k := by
      simpa [Function.update_of_ne hk] using congrFun h k
    apply Prod.ext hxy
    apply Subtype.ext
    funext k
    by_cases hk : k = P.1
    · subst k
      exact add_left_cancel (hv.trans ((congrArg (fun z => Q.2 + z) (agree Q.1 different)).trans hw.symm))
    · exact agree k hk
  simpa only [Fintype.card_prod, Fintype.card_coe, T] using Fintype.card_le_of_injective encode inj

def across (S : Finset (K × K)) := S.offDiag.filter (fun e => e.1.1 ≠ e.2.1)

private theorem weight_le_clashes (S : Finset (K × K)) (v : K → K) :
    weight S v ≤ ((across S).filter (fun e => height v e.1 = height v e.2)).card := by
  classical
  let part := fun y => (fiber S v y).offDiag
  have dis : (↑(univ : Finset K) : Set K).PairwiseDisjoint part := by
    intro u _ z _ huz
    apply disjoint_left.mpr
    intro e he hf
    exact huz (((mem_filter.mp (mem_offDiag.mp he).1).2).symm.trans
      (mem_filter.mp (mem_offDiag.mp hf).1).2)
  have incl : univ.biUnion part ⊆ (across S).filter (fun e => height v e.1 = height v e.2) := by
    intro e he
    obtain ⟨y, _, hy⟩ := mem_biUnion.mp he
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hy
    obtain ⟨p,ep⟩ := mem_filter.mp hp
    obtain ⟨q,eq⟩ := mem_filter.mp hq
    have equalRows := ep.trans eq.symm
    have different : e.1.1 ≠ e.2.1 := by
      intro ex
      unfold height at equalRows
      rw [ex] at equalRows
      exact ne (Prod.ext ex (add_right_cancel equalRows))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨p,q,ne⟩,different⟩, equalRows⟩
  have hc := card_le_card incl
  rw [card_biUnion dis] at hc
  simpa only [weight, part, offDiag_card, Nat.mul_sub, Nat.mul_one] using hc

/-- A vertical move with at most the average number of ordered row collisions. -/
theorem light_vertical (S : Finset (K × K)) :
    ∃ v : K → K, Fintype.card K * weight S v ≤ (across S).card := by
  classical
  let clash (v : K → K) (e : (K×K) × (K×K)) : Nat := if height v e.1 = height v e.2 then 1 else 0
  have pair (e) (he : e ∈ across S) :
      Fintype.card K * (∑ v : K → K, clash v e) ≤ Fintype.card (K→K) := by
    simpa only [clash, Finset.card_filter] using pair_bound e.1 e.2 (mem_offDiag.mp (mem_filter.mp he).1).2.2
  have point (v : K → K) : weight S v ≤ ∑ e ∈ across S, clash v e := by
    simpa only [clash, Finset.card_filter] using weight_le_clashes S v
  have all : (∑ v : K → K, Fintype.card K * weight S v) ≤ (across S).card * Fintype.card (K→K) := calc
    _ ≤ ∑ v : K → K, Fintype.card K * (∑ e ∈ across S, clash v e) :=
      sum_le_sum (fun v _ => Nat.mul_le_mul_left _ (point v))
    _ = ∑ e ∈ across S, Fintype.card K * (∑ v : K → K, clash v e) := by
      simp only [Finset.mul_sum]; rw [sum_comm]
    _ ≤ ∑ _e ∈ across S, Fintype.card (K→K) := sum_le_sum pair
    _ = _ := by simp
  by_contra! bad
  have gt : (∑ _v : K → K, (across S).card) < ∑ v : K→K, Fintype.card K * weight S v :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun v _ => bad v)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at gt
  rw [Nat.mul_comm (across S).card] at all
  exact (Nat.not_lt_of_ge all) (by simpa using gt)

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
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

/-- Disjoint translates for a family with small sum of ordered within-row pairs. -/
theorem sparse_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (size : ∑ i ∈ s, (R i).card ≤ Fintype.card K)
    (light : 2 * (∑ i ∈ s, (R i).card*((R i).card-1)) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R s
  intro u incl i hi small
  let t := u.erase i
  have size' : (∑ j ∈ u, (R j).card) ≤ Fintype.card K :=
    (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega)).trans size
  have light' : 2*(∑ j ∈ u, (R j).card*((R j).card-1)) < Fintype.card K :=
    (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset_of_nonneg incl (by intros; omega))).trans_lt light
  have sz := u.sum_erase_add (fun j => (R j).card) hi
  have wt := u.sum_erase_add (fun j => (R j).card*((R j).card-1)) hi
  change (∑ j ∈ t, (R j).card) + _ = _ at sz
  change (∑ j ∈ t, (R j).card*((R j).card-1)) + _ = _ at wt
  change (∑ j ∈ t, (R i).card*(R j).card) < Fintype.card K
  by_cases smallrow : (R i).card ≤ 1
  · by_cases zero : (R i).card = 0
    · simp only [zero, zero_mul, Finset.sum_const_zero]
      omega
    · have one : (R i).card = 1 := by omega
      simp only [one, one_mul]
      omega
  · have individual (j) (hj : j ∈ t) :
        (R i).card*(R j).card ≤ 2*((R j).card*((R j).card-1)) := by
      have m := small j (Finset.mem_of_mem_erase hj)
      have v : (R i).card ≤ 2*((R j).card-1) := by omega
      simpa only [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card] using
        Nat.mul_le_mul_right (R j).card v
    have total : (∑ j ∈ t, (R i).card*(R j).card) ≤ 2*(∑ j ∈ t, (R j).card*((R j).card-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum individual
    omega

/-- One vertical and one horizontal move put a sparse set in distinct columns. -/
theorem transversal_of_across (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(across S).card < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  obtain ⟨v,hv⟩ := light_vertical S
  have bound : 2*weight S v < Fintype.card K := by
    by_contra! nh
    have lower := Nat.mul_le_mul_left (Fintype.card K) nh
    have upper := Nat.mul_le_mul_left 2 hv
    rw [← Nat.mul_assoc, Nat.mul_comm (Fintype.card K) 2, Nat.mul_assoc] at lower
    omega
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have card (y : K) : (R y).card=(fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have total : ∑ y : K, (R y).card = S.card := by
    simp_rw [card]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  obtain ⟨h,hh⟩ := sparse_pack R univ (total.trans_le size) (by simpa only [card,weight] using bound)
  refine ⟨v,h,?_⟩
  intro P Q eq
  change P.val.1 + h (height v P.val) = Q.val.1 + h (height v Q.val) at eq
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq
    exact Subtype.ext (unique (add_right_cancel eq) same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (hh _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq).elim

theorem partial_transversal (S : Finset (K × K)) (size : S.card ≤ Fintype.card K)
    (density : 2*(S.card*(S.card-1)) < Fintype.card K * Fintype.card K) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  apply transversal_of_across S size
  have sub : (across S).card ≤ S.offDiag.card := card_le_card (filter_subset _ _)
  have exactCount : S.offDiag.card = S.card*(S.card-1) := by rw [offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [exactCount] at sub
  exact (Nat.mul_le_mul_left 2 sub).trans_lt density

/-- The row-first Fin n coordinates of mo-271115, including every composite side. -/
theorem board {n : Nat} [NeZero n] (S : Finset (Fin n × Fin n)) (size : S.card ≤ n)
    (density : 2*(S.card*(S.card-1)) < n*n) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  let T := S.image Prod.swap
  have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
  obtain ⟨v,h,hh⟩ := partial_transversal T (by simpa only [card,Fintype.card_fin] using size)
    (by simpa only [card,Fintype.card_fin] using density)
  refine ⟨v,h,?_⟩
  intro P Q eq
  let swapCell (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
  have e : swapCell P = swapCell Q := hh (a₁:=swapCell P) (a₂:=swapCell Q) eq
  exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val e))


end ToroidalPartial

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

/-- Starting row coordinates of a column, translated by its chosen offset. -/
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

/-- A vertical and a horizontal rotation suffice when all columns outside a
vertically disjoint family contain at most two marks. Coordinates are (row,column). -/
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

/-- Original row indices of the marks in column i. -/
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

/-- The exceptional column may contain arbitrarily many marks. -/
theorem one_large (S : Finset (Fin n × Fin n)) (size : S.card=n) (c : Fin n)
    (light : ∀ i, i≠c → (column S i).card ≤ 2) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  apply board S size {c} (by simpa using light) 0
  intro y
  exact (card_le_card (filter_subset _ _)).trans (by simp)

end ToroidalSmallColumns

namespace ToroidalSide35Empty

open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]

/-- Bound on empty rows after processing an ordered list of column sizes. -/
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e

theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))

/-- The empty rows in an initial set E after applying shifts to columns s. -/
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

/-- Process the actual column indices in the displayed order. No finiteness
assumption on the index type is needed. -/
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

/-- A permutation of the size list lifts to a permutation of the corresponding
physical columns, even if different columns have the same size. -/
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

/-- A list may omit empty columns. -/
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

namespace ToroidalSide54TightStrong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (54*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t : ℕ) : Prop := (t=0 ∧ p ≤ 18) ∨ (1 ≤ t ∧ t ≤ 6 ∧ p+2*t ≤ 19) ∨ (t=7 ∧ p ≤ 4)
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

end ToroidalSide54TightStrong

namespace ToroidalSide54TightIrreducible
open ToroidalSide54TightStrong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=54-r-2*p-3*t
  [54-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=54-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 54 ∧ (t=0 ∨ bound<54*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<54*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((54*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(54*(e:ℤ)-a*x)+(b:ℤ)*(54*f-a*y)+(c:ℤ)*(54*g-a*p)+(d:ℤ)*(54*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=54-(a+rest.sum)-2*p-3*t
  let x:=54-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 54 ∧ (t=0 ∨ bound<54*d) := of_decide_eq_true ok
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
  have sc : 54*(b*f+c*g+d*k) ≤ bound := by
    have z : ((54*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<54*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (8*(p+32*t)))%256)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,2,0),(1,3,0),(10,207,0),(1,1,5),(12,265,0),(3,8,0),(13,252,0),(13,264,0),(1,4,0),(2,5,0),(3,7,0),(1,1,6),(1,3,6),(11,270,0),(6,127,0),(13,240,0),(7,114,0),(11,226,0),(12,211,0),(13,198,0),(2,37,0),(13,210,0),(13,168,0),(2,7,0),(10,243,0),(11,236,0),(12,179,0),(1,3,5),(5,99,0),(11,182,0),(1,14,0),(1,12,0),(11,192,0),(3,34,0),(9,224,0),(43,336,0),(57,310,0),(6,7,0),(31,345,0),(46,321,0),(61,297,0),(76,273,0),(17,352,0),(1,10,0),(7,44,0),(5,22,0),(3,4,0),(7,10,0),(7,9,0),(5,7,0),(1,1,9),(2,3,17),(5,7,41),(1,1,12),(1,1,11),(1,1,10),(37,168,441),(53,338,0),(43,350,0),(19,108,0),(31,360,0),(23,168,0),(61,312,0),(17,368,0),(33,346,0),(49,324,0),(65,302,0),(2,3,0),(1,1,8),(1,1,7),(1,2,8),(1,2,9),(5,8,38),(1,2,10),(4,7,34),(8,65,0),(29,336,0),(43,310,0),(16,345,0),(31,321,0),(46,297,0),(17,330,0),(3,28,0),(49,286,0),(5,8,0),(2,5,14),(1,3,8),(2,5,16),(1,3,9),(4,7,31),(4,7,0),(20,169,0),(29,350,0),(43,324,0),(2,45,0),(31,336,0),(2,5,15),(2,5,17),(2,5,18),(27,325,0),(5,112,0),(29,310,0),(16,321,0),(31,297,0),(5,9,0),(6,77,65),(27,338,0),(3,70,0),(29,324,0),(1,21,0),(31,312,0),(1,4,8),(1,4,9),(14,325,0),(3,62,0),(7,169,0),(5,108,0),(1,24,0),(14,297,0),(15,284,0),(7,155,0),(61,136,0),(4,3,0),(1,1,4),(1,1,3),(1,2,5),(71,165,0),(5,4,0),(4,5,18),(1,2,6),(3,4,15),(79,192,0),(6,5,0),(5,6,25),(1,2,7),(4,5,23),(1,4,10),(1,7,12),(7,6,0),(6,7,32),(6,7,36),(5,6,29),(1,3,11),(1,5,15),(1,1,17),(7,8,42),(3,4,22),(5,6,35),(1,1,13),(1,3,14),(1,1,18),(8,9,0),(7,9,50),(7,8,47),(6,7,40),(2,3,18),(1,2,13),(1,1,16),(1,1,31),(4,5,0),(7,10,58),(7,9,56),(6,7,45),(1,1,15),(1,1,14),(8,11,0),(7,11,67),(7,10,64),(6,7,59),(7,11,73),(7,10,69),(79,325,0),(6,7,63),(71,336,0),(17,62,0),(61,345,0),(76,321,0),(91,297,0),(49,352,0),(13,66,0),(81,308,0),(97,286,0),(5,51,0),(52,337,0),(69,317,0),(86,297,0),(103,277,0),(19,360,0),(37,342,0),(55,324,0),(73,306,0),(91,288,0),(109,270,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x14828c390493,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xd,0x0,0⟩,
  ⟨[4],0x210620a351,0x404000000000000000000000000000000000000000000000000000000007e7c040400000000000000000000000000000000000000000000000000007c7c7c7c7c040000000000000000000000000000000000000000000000007c7c7c7c7c7c7c7c000000000000000000000000000000000000000000007c7c7c7c7c7c7c7c7c7c000000000000000000000000000000000000007d7d7d7c7c7c7c7c7c7c7c7c7c0000000000000000000000000000007b7a000000000000000000000000000000,0⟩,
  ⟨[5],0x214828d3d1,0x464600000000000000000000000000000000000000000000000000000082820c0c0c000000000000000000000000000000000000000000000000838282820c0c0c0c0000000000000000000000000000000000000000000081040404040404040c0c000000000000000000000000000000000000007c7c7c7c7c040404040404040400000000000000000000000000000000007c7c7c7c7c7c7c7c040404040404040000000000000000000000000000007b807f0000000000000000000000000000,0⟩,
  ⟨[6],0x210624c3d0,0x8a37000000000000000000000000000000000000000000000000000000008945333300000000000000000000000000000000000000000000000000004747464645450000000000000000000000000000000000000000000000888787870c464646460000000000000000000000000000000000000000048604040c0c0c0c0c0c0c4600000000000000000000000000000000007c04040404040404040c0c0c0c0c0c0000000000000000000000000000000080858400000000000000000000000000,0⟩,
  ⟨[7],0x10c51cb390,0x9100000000000000000000000000000000000000000000000000000000009036360000000000000000000000000000000000000000000000000000008f3333383800000000000000000000000000000000000000000000000000484845454545330000000000000000000000000000000000000000008e8d0c0c4746464646454500000000000000000000000000000000000004048c0c0c0c0c0c0c0c464646460000000000000000000000000000000080858b00000000000000000000000000,0⟩,
  ⟨[8],0x8418a34f,0x9797000000000000000000000000000000000000000000000000000000009636959500000000000000000000000000000000000000000000000000004a33383838380000000000000000000000000000000000000000000094934848454545333333000000000000000000000000000000000000000c8d920c4646464646464545450000000000000000000000000000000000858b00000000000000000000000000,0⟩,
  ⟨[9],0x4314830f,0x9f00000000000000000000000000000000000000000000000000000000009e91910000000000000000000000000000000000000000000000000000009d363636950000000000000000000000000000000000000000000000009c4a33333838383800000000000000000000000000000000000000009b9a994648454545453333330000000000000000000000000000000000858b00009800000000000000000000,0⟩,
  ⟨[10],0xc62ce,0xa5a4a40000000000000000000000000000000000000000000000000000383737373736000000000000000000000000000000000000000000a3a2a14a453333333338380000000000000000000000000000000000008b000098a0000000000000000000,0⟩,
  ⟨[11],0x524e,0x36369595950000000000000000000000000000000000000000000000a8a7333338383838370000000000000000000000000000000000008b000098a0a60000000000000000,0⟩,
  ⟨[12],0x424d,0xa5a5a4a40000000000000000000000000000000000000000000000abaaa938373737373600000000000000000000000000000000000000000098a0a60000000000000000,0⟩,
  ⟨[13],0x21cd,0x9e9100000000000000000000000000000000000000000000000000ad37373636369500000000000000000000000000000000000000000098a0a600ac000000000000,0⟩,
  ⟨[14],0x8,0xafae0000000000,0⟩,
  ⟨[15],0x8,0xb2b1b000000000,0⟩,
  ⟨[16],0x7,0xb6b5b4b3000000,0⟩]

def gateData1 : Array RowGate := #[
  ⟨[17],0x7,0xbbbab9b8b70000,0⟩,
  ⟨[18],0x7,0xc1c0bfbebdbc00,0⟩,
  ⟨[19],0x1,0x0,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[54],0x1,0x0,0⟩,
  ⟨[8,7],0x420b,0x5746464600000000000000000000000000000000000000000000000056560c0c0c0c46460000000000000000000000000000000000000000000101550000000000000000,6⟩,
  ⟨[8,8],0x31ca,0x5746460000000000000000000000000000000000000000000000000056560c0c0c0c460000000000000000000000000000000000000000000001015500000000000000,7⟩,
  ⟨[9,6],0x420b,0x48453333000000000000000000000000000000000000000000000000474746464646454500000000000000000000000000000000000000000044442f3100000000000000,5⟩,
  ⟨[9,7],0x31ca,0x59453300000000000000000000000000000000000000000000000000585846464646450000000000000000000000000000000000000000000001014400000000000000,6⟩]

def gateData2 : Array RowGate := #[
  ⟨[9,8],0x2189,0x594500000000000000000000000000000000000000000000000000006161464646460000000000000000000000000000000000000000000000010144000000000000,7⟩,
  ⟨[9,9],0x149,0x615646464600000000000000000000000000000000000000000000000a0b0b000000000000,8⟩,
  ⟨[10,6],0x318a,0x4a3838000000000000000000000000000000000000000000000000000049454545454500000000000000000000000000000000000000000000442f312f000000000000,5⟩,
  ⟨[10,7],0x114a,0x380000000000000000000000000000000000000000000000000000005a454545450000000000000000000000000000000000000000000001014444000000000000,6⟩,
  ⟨[10,8],0x149,0x58474545450000000000000000000000000000000000000000000000010144550000000000,7⟩,
  ⟨[10,9],0x108,0x585845450000000000000000000000000000000000000000000000000b0b690000000000,8⟩,
  ⟨[10,10],0xc7,0x7070450000000000000000000000000000000000000000000000000002020100000000,9⟩,
  ⟨[11,5],0x218b,0x37360000000000000000000000000000000000000000000000000000353433333333000000000000000000000000000000000000000000322f31302f000000000000,4⟩,
  ⟨[11,6],0x114a,0x370000000000000000000000000000000000000000000000000000004b4533333300000000000000000000000000000000000000000000442f312f320000000000,5⟩,
  ⟨[11,7],0x109,0x484533330000000000000000000000000000000000000000000000014444550000000000,6⟩,
  ⟨[11,8],0x1108,0x3800000000000000000000000000000000000000000000000000000000636245330000000000000000000000000000000000000000000000000144555b00000000,7⟩,
  ⟨[11,9],0x108,0x62626a450000000000000000000000000000000000000000000000000b0b690100000000,8⟩,
  ⟨[11,10],0xc7,0x717145000000000000000000000000000000000000000000000000000202010b000000,9⟩,
  ⟨[11,11],0x5,0x1806000000,10⟩,
  ⟨[11,12],0x86,0x70450000000000000000000000000000000000000000000000000000181818180000,11⟩,
  ⟨[12,5],0x10b,0x39383838000000000000000000000000000000000000000000323231302f320000000000,4⟩]

def gateData3 : Array RowGate := #[
  ⟨[12,6],0x109,0x4a333838000000000000000000000000000000000000000000000044312f324400000000,5⟩,
  ⟨[12,7],0x6,0x555b00000000,6⟩,
  ⟨[12,8],0x6,0x555b01000000,7⟩,
  ⟨[12,9],0x6,0xb010b000000,8⟩,
  ⟨[12,10],0x5,0x20b020000,9⟩,
  ⟨[12,11],0x5,0x1818180000,10⟩,
  ⟨[12,12],0x5,0x1818187600,11⟩,
  ⟨[13,5],0x7,0x2f323a00000000,4⟩,
  ⟨[13,6],0x6,0x32444c000000,5⟩,
  ⟨[13,7],0x6,0x555b5c000000,6⟩,
  ⟨[13,8],0x6,0x555b01640000,7⟩,
  ⟨[13,9],0x5,0x10b6b0000,8⟩,
  ⟨[13,10],0x5,0x20b027200,9⟩,
  ⟨[13,11],0x5,0x1818187400,10⟩,
  ⟨[13,12],0x4,0x18187700,11⟩,
  ⟨[13,13],0x4,0x9097900,12⟩]

def gateData4 : Array RowGate := #[
  ⟨[14,4],0x7,0x26092524000000,3⟩,
  ⟨[14,5],0x6,0x323c3b000000,4⟩,
  ⟨[14,6],0x6,0x32444e4d0000,5⟩,
  ⟨[14,7],0x6,0x555b5e5d0000,6⟩,
  ⟨[14,8],0x5,0x5b01666500,7⟩,
  ⟨[14,9],0x5,0xb0b6d6c00,8⟩,
  ⟨[14,10],0x5,0x202027300,9⟩,
  ⟨[14,11],0x4,0x18187500,10⟩,
  ⟨[14,12],0x4,0x18187800,11⟩,
  ⟨[14,13],0x1,0x0,12⟩,
  ⟨[14,14],0x1,0x0,13⟩,
  ⟨[15,4],0x6,0x2a2928270000,3⟩,
  ⟨[15,5],0x6,0x323f3e3d0000,4⟩,
  ⟨[15,6],0x6,0x324451504f00,5⟩,
  ⟨[15,7],0x5,0x5b01605f00,6⟩,
  ⟨[15,8],0x5,0x5b01686700,7⟩]

def gateData5 : Array RowGate := #[
  ⟨[15,9],0x5,0xb0b6f6e00,8⟩,
  ⟨[15,10],0x1,0x0,9⟩,
  ⟨[15,11],0x1,0x0,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x6,0x2e2d2c2b00,3⟩,
  ⟨[16,5],0x6,0x324342414000,4⟩,
  ⟨[16,6],0x5,0x4454535200,5⟩,
  ⟨[16,7],0x1,0x0,6⟩,
  ⟨[16,8],0x1,0x0,7⟩,
  ⟨[16,9],0x1,0x0,8⟩,
  ⟨[16,10],0x1,0x0,9⟩,
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩]

def gateData6 : Array RowGate := #[
  ⟨[16,13],0x1,0x0,12⟩,
  ⟨[16,14],0x1,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,4],0x1,0x0,3⟩,
  ⟨[17,5],0x1,0x0,4⟩,
  ⟨[17,6],0x1,0x0,5⟩,
  ⟨[17,7],0x1,0x0,6⟩,
  ⟨[17,8],0x1,0x0,7⟩,
  ⟨[17,9],0x1,0x0,8⟩,
  ⟨[17,10],0x1,0x0,9⟩,
  ⟨[17,11],0x1,0x0,10⟩,
  ⟨[17,12],0x1,0x0,11⟩,
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩]

def gateData7 : Array RowGate := #[
  ⟨[17,16],0x1,0x0,15⟩,
  ⟨[17,17],0x1,0x0,16⟩,
  ⟨[18,3],0x1,0x0,2⟩,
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
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩]

def gateData8 : Array RowGate := #[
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
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,16],0x1,0x0,15⟩]

def gateData9 : Array RowGate := #[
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
  ⟨[20,14],0x1,0x0,13⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩]

def gateData10 : Array RowGate := #[
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩]

def gateData11 : Array RowGate := #[
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[27,27],0x1,0x0,26⟩,
  ⟨[28,26],0x1,0x0,25⟩,
  ⟨[29,25],0x1,0x0,24⟩,
  ⟨[30,24],0x1,0x0,23⟩,
  ⟨[31,23],0x1,0x0,22⟩,
  ⟨[32,22],0x1,0x0,21⟩]

def gateData12 : Array RowGate := #[
  ⟨[33,21],0x1,0x0,20⟩,
  ⟨[34,20],0x1,0x0,19⟩,
  ⟨[35,19],0x1,0x0,18⟩,
  ⟨[36,18],0x1,0x0,17⟩,
  ⟨[37,17],0x1,0x0,16⟩,
  ⟨[38,16],0x1,0x0,15⟩,
  ⟨[39,15],0x1,0x0,14⟩,
  ⟨[40,14],0x1,0x0,13⟩,
  ⟨[41,13],0x1,0x0,12⟩,
  ⟨[42,12],0x1,0x0,11⟩,
  ⟨[43,11],0x1,0x0,10⟩,
  ⟨[44,10],0x1,0x0,9⟩,
  ⟨[45,9],0x1,0x0,8⟩,
  ⟨[46,8],0x1,0x0,7⟩,
  ⟨[47,7],0x1,0x0,6⟩,
  ⟨[48,6],0x1,0x0,5⟩]

def gateData13 : Array RowGate := #[
  ⟨[49,5],0x1,0x0,4⟩,
  ⟨[50,4],0x1,0x0,3⟩,
  ⟨[51,3],0x1,0x0,2⟩,
  ⟨[52,2],0x1,0x0,1⟩,
  ⟨[8,8,7],0xc6,0xd0d0400000000000000000000000000000000000000000000000000000a0b06000000,28⟩,
  ⟨[8,8,8],0x86,0x1c0400000000000000000000000000000000000000000000000000000a0a0b0a0000,29⟩,
  ⟨[8,9,9],0x45,0x40000000000000000000000000000000000000000000000000000000202022300,33⟩,
  ⟨[9,8,7],0xc6,0xd0d0c00000000000000000000000000000000000000000000000000000a0b060a0000,28⟩,
  ⟨[9,8,8],0x85,0xd0c0000000000000000000000000000000000000000000000000000000a0b0a1900,29⟩,
  ⟨[9,9,6],0xc6,0xd0d0c00000000000000000000000000000000000000000000000000000a0b060a0000,30⟩,
  ⟨[9,9,7],0x85,0xd0c0000000000000000000000000000000000000000000000000000000a0b0a1900,31⟩,
  ⟨[9,9,8],0x4,0xa0a1d00,32⟩,
  ⟨[9,9,9],0x44,0x40000000000000000000000000000000000000000000000000000000002020300,33⟩,
  ⟨[10,8,7],0x4,0x60a0e00,28⟩,
  ⟨[10,8,8],0x4,0xb0a1200,29⟩,
  ⟨[10,9,6],0x4,0x60a0e00,30⟩]

def gateData14 : Array RowGate := #[
  ⟨[10,9,7],0x4,0xb0a1200,31⟩,
  ⟨[10,9,8],0x4,0xa0a1e00,32⟩,
  ⟨[10,9,9],0x4,0x2022100,33⟩,
  ⟨[10,10,6],0x4,0xb0a1200,34⟩,
  ⟨[10,10,7],0x4,0x2021a00,35⟩,
  ⟨[10,10,8],0x4,0x2022100,36⟩,
  ⟨[10,10,9],0x3,0x20200,37⟩,
  ⟨[10,10,10],0x3,0x20200,38⟩,
  ⟨[11,8,7],0x4,0x60a0f00,28⟩,
  ⟨[11,8,8],0x4,0xb0a1300,29⟩,
  ⟨[11,9,6],0x4,0x60a0f00,30⟩,
  ⟨[11,9,7],0x4,0xb0a1300,31⟩,
  ⟨[11,9,8],0x4,0xa0a1f00,32⟩,
  ⟨[11,9,9],0x3,0x21b00,33⟩,
  ⟨[11,10,6],0x4,0xb0a1300,34⟩,
  ⟨[11,10,7],0x4,0x2021500,35⟩]

def gateData15 : Array RowGate := #[
  ⟨[11,10,8],0x3,0x21b00,36⟩,
  ⟨[11,10,9],0x3,0x20200,37⟩,
  ⟨[11,10,10],0x1,0x0,38⟩,
  ⟨[11,11,5],0x4,0x6020500,39⟩,
  ⟨[11,11,6],0x4,0x2021500,40⟩,
  ⟨[11,11,7],0x3,0x21b00,41⟩,
  ⟨[11,11,8],0x3,0xa2200,42⟩,
  ⟨[11,11,9],0x3,0x20200,43⟩,
  ⟨[11,11,10],0x3,0x20200,44⟩,
  ⟨[11,11,11],0x1,0x0,45⟩,
  ⟨[11,11,12],0x2,0x200,46⟩,
  ⟨[12,8,7],0x4,0x60a1000,28⟩,
  ⟨[12,8,8],0x4,0xb0a1400,29⟩,
  ⟨[12,9,6],0x4,0x60a1000,30⟩,
  ⟨[12,9,7],0x4,0xb0a1400,31⟩,
  ⟨[12,9,8],0x3,0xa2000,32⟩]

def gateData16 : Array RowGate := #[
  ⟨[12,9,9],0x3,0x21700,33⟩,
  ⟨[12,10,6],0x4,0xb0a1400,34⟩,
  ⟨[12,10,7],0x3,0x21600,35⟩,
  ⟨[12,10,8],0x3,0x21700,36⟩,
  ⟨[12,10,9],0x1,0x0,37⟩,
  ⟨[12,10,10],0x1,0x0,38⟩,
  ⟨[12,11,5],0x4,0x6020700,39⟩,
  ⟨[12,11,6],0x3,0x21600,40⟩,
  ⟨[12,11,7],0x3,0x21700,41⟩,
  ⟨[12,11,8],0x1,0x0,42⟩,
  ⟨[12,11,9],0x1,0x0,43⟩,
  ⟨[12,11,10],0x1,0x0,44⟩,
  ⟨[12,11,11],0x1,0x0,45⟩,
  ⟨[12,12,5],0x3,0x90800,47⟩,
  ⟨[12,12,6],0x3,0x181700,48⟩,
  ⟨[12,12,7],0x1,0x0,49⟩]

def gateData17 : Array RowGate := #[
  ⟨[12,12,8],0x1,0x0,50⟩,
  ⟨[12,12,9],0x1,0x0,51⟩,
  ⟨[12,12,10],0x1,0x0,52⟩,
  ⟨[12,12,11],0x1,0x0,53⟩,
  ⟨[12,12,12],0x1,0x0,54⟩,
  ⟨[13,8,7],0x4,0x60a1100,28⟩,
  ⟨[13,8,8],0x1,0x0,29⟩,
  ⟨[13,9,6],0x4,0x60a1100,30⟩,
  ⟨[13,9,7],0x1,0x0,31⟩,
  ⟨[13,9,8],0x1,0x0,32⟩,
  ⟨[13,9,9],0x1,0x0,33⟩,
  ⟨[13,10,6],0x1,0x0,34⟩,
  ⟨[13,10,7],0x1,0x0,35⟩,
  ⟨[13,10,8],0x1,0x0,36⟩,
  ⟨[13,10,9],0x1,0x0,37⟩,
  ⟨[13,10,10],0x1,0x0,38⟩]

def gateData18 : Array RowGate := #[
  ⟨[13,11,5],0x1,0x0,39⟩,
  ⟨[13,11,6],0x1,0x0,40⟩,
  ⟨[13,11,7],0x1,0x0,41⟩,
  ⟨[13,11,8],0x1,0x0,42⟩,
  ⟨[13,11,9],0x1,0x0,43⟩,
  ⟨[13,11,10],0x1,0x0,44⟩,
  ⟨[13,11,11],0x1,0x0,45⟩,
  ⟨[13,12,5],0x1,0x0,47⟩,
  ⟨[13,12,6],0x1,0x0,48⟩,
  ⟨[13,12,7],0x1,0x0,49⟩,
  ⟨[13,12,8],0x1,0x0,50⟩,
  ⟨[13,12,9],0x1,0x0,51⟩,
  ⟨[13,12,10],0x1,0x0,52⟩,
  ⟨[13,12,11],0x1,0x0,53⟩,
  ⟨[13,12,12],0x1,0x0,54⟩,
  ⟨[13,13,5],0x1,0x0,55⟩]

def gateData19 : Array RowGate := #[
  ⟨[13,13,6],0x1,0x0,56⟩,
  ⟨[13,13,7],0x1,0x0,57⟩,
  ⟨[13,13,8],0x1,0x0,58⟩,
  ⟨[13,13,9],0x1,0x0,59⟩,
  ⟨[13,13,10],0x1,0x0,60⟩,
  ⟨[13,13,11],0x1,0x0,61⟩,
  ⟨[13,13,12],0x1,0x0,62⟩,
  ⟨[13,13,13],0x1,0x0,63⟩,
  ⟨[14,8,7],0x1,0x0,28⟩,
  ⟨[14,8,8],0x1,0x0,29⟩,
  ⟨[14,9,6],0x1,0x0,30⟩,
  ⟨[14,9,7],0x1,0x0,31⟩,
  ⟨[14,9,8],0x1,0x0,32⟩,
  ⟨[14,9,9],0x1,0x0,33⟩,
  ⟨[14,10,6],0x1,0x0,34⟩,
  ⟨[14,10,7],0x1,0x0,35⟩]

def gateData20 : Array RowGate := #[
  ⟨[14,10,8],0x1,0x0,36⟩,
  ⟨[14,10,9],0x1,0x0,37⟩,
  ⟨[14,10,10],0x1,0x0,38⟩,
  ⟨[14,11,5],0x1,0x0,39⟩,
  ⟨[14,11,6],0x1,0x0,40⟩,
  ⟨[14,11,7],0x1,0x0,41⟩,
  ⟨[14,11,8],0x1,0x0,42⟩,
  ⟨[14,11,9],0x1,0x0,43⟩,
  ⟨[14,11,10],0x1,0x0,44⟩,
  ⟨[14,11,11],0x1,0x0,45⟩,
  ⟨[14,12,5],0x1,0x0,47⟩,
  ⟨[14,12,6],0x1,0x0,48⟩,
  ⟨[14,12,7],0x1,0x0,49⟩,
  ⟨[14,12,8],0x1,0x0,50⟩,
  ⟨[14,12,9],0x1,0x0,51⟩,
  ⟨[14,12,10],0x1,0x0,52⟩]

def gateData21 : Array RowGate := #[
  ⟨[14,12,11],0x1,0x0,53⟩,
  ⟨[14,12,12],0x1,0x0,54⟩,
  ⟨[14,13,5],0x1,0x0,55⟩,
  ⟨[14,13,6],0x1,0x0,56⟩,
  ⟨[14,13,7],0x1,0x0,57⟩,
  ⟨[14,13,8],0x1,0x0,58⟩,
  ⟨[14,13,9],0x1,0x0,59⟩,
  ⟨[14,13,10],0x1,0x0,60⟩,
  ⟨[14,13,11],0x1,0x0,61⟩,
  ⟨[14,13,12],0x1,0x0,62⟩,
  ⟨[14,13,13],0x1,0x0,63⟩,
  ⟨[14,14,4],0x1,0x0,64⟩,
  ⟨[14,14,5],0x1,0x0,65⟩,
  ⟨[14,14,6],0x1,0x0,66⟩,
  ⟨[14,14,7],0x1,0x0,67⟩,
  ⟨[14,14,8],0x1,0x0,68⟩]

def gateData22 : Array RowGate := #[
  ⟨[14,14,9],0x1,0x0,69⟩,
  ⟨[14,14,10],0x1,0x0,70⟩,
  ⟨[14,14,11],0x1,0x0,71⟩,
  ⟨[14,14,12],0x1,0x0,72⟩,
  ⟨[15,8,7],0x1,0x0,28⟩,
  ⟨[15,8,8],0x1,0x0,29⟩,
  ⟨[15,9,6],0x1,0x0,30⟩,
  ⟨[15,9,7],0x1,0x0,31⟩,
  ⟨[15,9,8],0x1,0x0,32⟩,
  ⟨[15,9,9],0x1,0x0,33⟩,
  ⟨[15,10,6],0x1,0x0,34⟩,
  ⟨[15,10,7],0x1,0x0,35⟩,
  ⟨[15,10,8],0x1,0x0,36⟩,
  ⟨[15,10,9],0x1,0x0,37⟩,
  ⟨[15,10,10],0x1,0x0,38⟩,
  ⟨[15,11,5],0x1,0x0,39⟩]

def gateData23 : Array RowGate := #[
  ⟨[15,11,6],0x1,0x0,40⟩,
  ⟨[15,11,7],0x1,0x0,41⟩,
  ⟨[15,11,8],0x1,0x0,42⟩,
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩,
  ⟨[15,12,5],0x1,0x0,47⟩,
  ⟨[15,12,6],0x1,0x0,48⟩,
  ⟨[15,12,7],0x1,0x0,49⟩,
  ⟨[15,12,8],0x1,0x0,50⟩,
  ⟨[15,12,9],0x1,0x0,51⟩,
  ⟨[15,12,10],0x1,0x0,52⟩,
  ⟨[15,12,11],0x1,0x0,53⟩,
  ⟨[15,12,12],0x1,0x0,54⟩,
  ⟨[15,13,5],0x1,0x0,55⟩,
  ⟨[15,13,6],0x1,0x0,56⟩]

def gateData24 : Array RowGate := #[
  ⟨[15,13,7],0x1,0x0,57⟩,
  ⟨[15,13,8],0x1,0x0,58⟩,
  ⟨[15,13,9],0x1,0x0,59⟩,
  ⟨[15,13,10],0x1,0x0,60⟩,
  ⟨[15,13,11],0x1,0x0,61⟩,
  ⟨[15,14,4],0x1,0x0,64⟩,
  ⟨[15,14,5],0x1,0x0,65⟩,
  ⟨[15,14,6],0x1,0x0,66⟩,
  ⟨[15,14,7],0x1,0x0,67⟩,
  ⟨[15,14,8],0x1,0x0,68⟩,
  ⟨[15,14,9],0x1,0x0,69⟩,
  ⟨[15,14,10],0x1,0x0,70⟩,
  ⟨[15,15,4],0x1,0x0,75⟩,
  ⟨[15,15,5],0x1,0x0,76⟩,
  ⟨[15,15,6],0x1,0x0,77⟩,
  ⟨[15,15,7],0x1,0x0,78⟩]

def gateData25 : Array RowGate := #[
  ⟨[15,15,8],0x1,0x0,79⟩,
  ⟨[15,15,9],0x1,0x0,80⟩,
  ⟨[16,8,7],0x1,0x0,28⟩,
  ⟨[16,8,8],0x1,0x0,29⟩,
  ⟨[16,9,6],0x1,0x0,30⟩,
  ⟨[16,9,7],0x1,0x0,31⟩,
  ⟨[16,9,8],0x1,0x0,32⟩,
  ⟨[16,9,9],0x1,0x0,33⟩,
  ⟨[16,10,6],0x1,0x0,34⟩,
  ⟨[16,10,7],0x1,0x0,35⟩,
  ⟨[16,10,8],0x1,0x0,36⟩,
  ⟨[16,10,9],0x1,0x0,37⟩,
  ⟨[16,10,10],0x1,0x0,38⟩,
  ⟨[16,11,5],0x1,0x0,39⟩,
  ⟨[16,11,6],0x1,0x0,40⟩,
  ⟨[16,11,7],0x1,0x0,41⟩]

def gateData26 : Array RowGate := #[
  ⟨[16,11,8],0x1,0x0,42⟩,
  ⟨[16,11,9],0x1,0x0,43⟩,
  ⟨[16,11,10],0x1,0x0,44⟩,
  ⟨[16,11,11],0x1,0x0,45⟩,
  ⟨[16,12,5],0x1,0x0,47⟩,
  ⟨[16,12,6],0x1,0x0,48⟩,
  ⟨[16,12,7],0x1,0x0,49⟩,
  ⟨[16,12,8],0x1,0x0,50⟩,
  ⟨[16,12,9],0x1,0x0,51⟩,
  ⟨[16,12,10],0x1,0x0,52⟩,
  ⟨[16,13,5],0x1,0x0,55⟩,
  ⟨[16,13,6],0x1,0x0,56⟩,
  ⟨[16,13,7],0x1,0x0,57⟩,
  ⟨[16,13,8],0x1,0x0,58⟩,
  ⟨[16,13,9],0x1,0x0,59⟩,
  ⟨[16,14,4],0x1,0x0,64⟩]

def gateData27 : Array RowGate := #[
  ⟨[16,14,5],0x1,0x0,65⟩,
  ⟨[16,14,6],0x1,0x0,66⟩,
  ⟨[16,14,7],0x1,0x0,67⟩,
  ⟨[16,14,8],0x1,0x0,68⟩,
  ⟨[16,15,4],0x1,0x0,75⟩,
  ⟨[16,15,5],0x1,0x0,76⟩,
  ⟨[16,15,6],0x1,0x0,77⟩,
  ⟨[16,15,7],0x1,0x0,78⟩,
  ⟨[16,16,4],0x1,0x0,87⟩,
  ⟨[16,16,5],0x1,0x0,88⟩,
  ⟨[16,16,6],0x1,0x0,89⟩,
  ⟨[17,8,7],0x1,0x0,28⟩,
  ⟨[17,8,8],0x1,0x0,29⟩,
  ⟨[17,9,6],0x1,0x0,30⟩,
  ⟨[17,9,7],0x1,0x0,31⟩,
  ⟨[17,9,8],0x1,0x0,32⟩]

def gateData28 : Array RowGate := #[
  ⟨[17,9,9],0x1,0x0,33⟩,
  ⟨[17,10,6],0x1,0x0,34⟩,
  ⟨[17,10,7],0x1,0x0,35⟩,
  ⟨[17,10,8],0x1,0x0,36⟩,
  ⟨[17,10,9],0x1,0x0,37⟩,
  ⟨[17,10,10],0x1,0x0,38⟩,
  ⟨[17,11,5],0x1,0x0,39⟩,
  ⟨[17,11,6],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,41⟩,
  ⟨[17,11,8],0x1,0x0,42⟩,
  ⟨[17,11,9],0x1,0x0,43⟩,
  ⟨[17,12,5],0x1,0x0,47⟩,
  ⟨[17,12,6],0x1,0x0,48⟩,
  ⟨[17,12,7],0x1,0x0,49⟩,
  ⟨[17,12,8],0x1,0x0,50⟩,
  ⟨[17,13,5],0x1,0x0,55⟩]

def gateData29 : Array RowGate := #[
  ⟨[17,13,6],0x1,0x0,56⟩,
  ⟨[17,13,7],0x1,0x0,57⟩,
  ⟨[17,14,4],0x1,0x0,64⟩,
  ⟨[17,14,5],0x1,0x0,65⟩,
  ⟨[17,14,6],0x1,0x0,66⟩,
  ⟨[17,15,4],0x1,0x0,75⟩,
  ⟨[17,15,5],0x1,0x0,76⟩,
  ⟨[17,16,4],0x1,0x0,87⟩,
  ⟨[18,8,7],0x1,0x0,28⟩,
  ⟨[18,8,8],0x1,0x0,29⟩,
  ⟨[18,9,6],0x1,0x0,30⟩,
  ⟨[18,9,7],0x1,0x0,31⟩,
  ⟨[18,9,8],0x1,0x0,32⟩,
  ⟨[18,9,9],0x1,0x0,33⟩,
  ⟨[18,10,6],0x1,0x0,34⟩,
  ⟨[18,10,7],0x1,0x0,35⟩]

def gateData30 : Array RowGate := #[
  ⟨[18,10,8],0x1,0x0,36⟩,
  ⟨[18,11,5],0x1,0x0,39⟩,
  ⟨[18,11,6],0x1,0x0,40⟩,
  ⟨[18,11,7],0x1,0x0,41⟩,
  ⟨[18,12,5],0x1,0x0,47⟩,
  ⟨[18,12,6],0x1,0x0,48⟩,
  ⟨[18,13,5],0x1,0x0,55⟩,
  ⟨[18,14,4],0x1,0x0,64⟩,
  ⟨[18,18,18],0x1,0x0,129⟩,
  ⟨[19,8,7],0x1,0x0,28⟩,
  ⟨[19,8,8],0x1,0x0,29⟩,
  ⟨[19,9,6],0x1,0x0,30⟩,
  ⟨[19,9,7],0x1,0x0,31⟩,
  ⟨[19,10,6],0x1,0x0,34⟩,
  ⟨[19,11,5],0x1,0x0,39⟩,
  ⟨[19,18,17],0x1,0x0,128⟩]

def gateData31 : Array RowGate := #[
  ⟨[19,19,16],0x1,0x0,143⟩,
  ⟨[20,17,17],0x1,0x0,113⟩,
  ⟨[20,18,16],0x1,0x0,127⟩,
  ⟨[20,19,15],0x1,0x0,142⟩,
  ⟨[20,20,14],0x1,0x0,155⟩,
  ⟨[21,17,16],0x1,0x0,112⟩,
  ⟨[21,18,15],0x1,0x0,126⟩,
  ⟨[21,19,14],0x1,0x0,141⟩,
  ⟨[21,20,13],0x1,0x0,154⟩,
  ⟨[21,21,12],0x1,0x0,165⟩,
  ⟨[22,16,16],0x1,0x0,99⟩,
  ⟨[22,17,15],0x1,0x0,111⟩,
  ⟨[22,18,14],0x1,0x0,125⟩,
  ⟨[22,19,13],0x1,0x0,140⟩,
  ⟨[22,20,12],0x1,0x0,153⟩,
  ⟨[22,21,11],0x1,0x0,164⟩]

def gateData32 : Array RowGate := #[
  ⟨[22,22,10],0x1,0x0,173⟩,
  ⟨[23,16,15],0x1,0x0,98⟩,
  ⟨[23,17,14],0x1,0x0,110⟩,
  ⟨[23,18,13],0x1,0x0,124⟩,
  ⟨[23,19,12],0x1,0x0,139⟩,
  ⟨[23,20,11],0x1,0x0,152⟩,
  ⟨[23,21,10],0x1,0x0,163⟩,
  ⟨[23,22,9],0x1,0x0,172⟩,
  ⟨[23,23,8],0x1,0x0,179⟩,
  ⟨[24,15,15],0x1,0x0,86⟩,
  ⟨[24,16,14],0x1,0x0,97⟩,
  ⟨[24,17,13],0x1,0x0,109⟩,
  ⟨[24,18,12],0x1,0x0,123⟩,
  ⟨[24,19,11],0x1,0x0,138⟩,
  ⟨[24,20,10],0x1,0x0,151⟩,
  ⟨[24,21,9],0x1,0x0,162⟩]

def gateData33 : Array RowGate := #[
  ⟨[24,22,8],0x1,0x0,171⟩,
  ⟨[24,23,7],0x1,0x0,178⟩,
  ⟨[24,24,6],0x1,0x0,183⟩,
  ⟨[25,15,14],0x1,0x0,85⟩,
  ⟨[25,16,13],0x1,0x0,96⟩,
  ⟨[25,17,12],0x1,0x0,108⟩,
  ⟨[25,18,11],0x1,0x0,122⟩,
  ⟨[25,19,10],0x1,0x0,137⟩,
  ⟨[25,20,9],0x1,0x0,150⟩,
  ⟨[25,21,8],0x1,0x0,161⟩,
  ⟨[25,22,7],0x1,0x0,170⟩,
  ⟨[25,23,6],0x1,0x0,177⟩,
  ⟨[25,24,5],0x1,0x0,182⟩,
  ⟨[25,25,4],0x1,0x0,185⟩,
  ⟨[26,14,14],0x1,0x0,74⟩,
  ⟨[26,15,13],0x1,0x0,84⟩]

def gateData34 : Array RowGate := #[
  ⟨[26,16,12],0x1,0x0,95⟩,
  ⟨[26,17,11],0x1,0x0,107⟩,
  ⟨[26,18,10],0x1,0x0,121⟩,
  ⟨[26,19,9],0x1,0x0,136⟩,
  ⟨[26,20,8],0x1,0x0,149⟩,
  ⟨[26,21,7],0x1,0x0,160⟩,
  ⟨[26,22,6],0x1,0x0,169⟩,
  ⟨[26,23,5],0x1,0x0,176⟩,
  ⟨[26,24,4],0x1,0x0,181⟩,
  ⟨[26,25,3],0x1,0x0,184⟩,
  ⟨[27,14,13],0x1,0x0,73⟩,
  ⟨[27,15,12],0x1,0x0,83⟩,
  ⟨[27,16,11],0x1,0x0,94⟩,
  ⟨[27,17,10],0x1,0x0,106⟩,
  ⟨[27,18,9],0x1,0x0,120⟩,
  ⟨[27,19,8],0x1,0x0,135⟩]

def gateData35 : Array RowGate := #[
  ⟨[27,20,7],0x1,0x0,148⟩,
  ⟨[27,21,6],0x1,0x0,159⟩,
  ⟨[27,22,5],0x1,0x0,168⟩,
  ⟨[27,23,4],0x1,0x0,175⟩,
  ⟨[27,24,3],0x1,0x0,180⟩,
  ⟨[28,13,13],0x1,0x0,63⟩,
  ⟨[28,14,12],0x1,0x0,72⟩,
  ⟨[28,15,11],0x1,0x0,82⟩,
  ⟨[28,16,10],0x1,0x0,93⟩,
  ⟨[28,17,9],0x1,0x0,105⟩,
  ⟨[28,18,8],0x1,0x0,119⟩,
  ⟨[28,19,7],0x1,0x0,134⟩,
  ⟨[28,20,6],0x1,0x0,147⟩,
  ⟨[28,21,5],0x1,0x0,158⟩,
  ⟨[28,22,4],0x1,0x0,167⟩,
  ⟨[28,23,3],0x1,0x0,174⟩]

def gateData36 : Array RowGate := #[
  ⟨[29,13,12],0x1,0x0,62⟩,
  ⟨[29,14,11],0x1,0x0,71⟩,
  ⟨[29,15,10],0x1,0x0,81⟩,
  ⟨[29,16,9],0x1,0x0,92⟩,
  ⟨[29,17,8],0x1,0x0,104⟩,
  ⟨[29,18,7],0x1,0x0,118⟩,
  ⟨[29,19,6],0x1,0x0,133⟩,
  ⟨[29,20,5],0x1,0x0,146⟩,
  ⟨[29,21,4],0x1,0x0,157⟩,
  ⟨[29,22,3],0x1,0x0,166⟩,
  ⟨[30,12,12],0x1,0x0,54⟩,
  ⟨[30,13,11],0x1,0x0,61⟩,
  ⟨[30,14,10],0x1,0x0,70⟩,
  ⟨[30,15,9],0x1,0x0,80⟩,
  ⟨[30,16,8],0x1,0x0,91⟩,
  ⟨[30,17,7],0x1,0x0,103⟩]

def gateData37 : Array RowGate := #[
  ⟨[30,18,6],0x1,0x0,117⟩,
  ⟨[30,19,5],0x1,0x0,132⟩,
  ⟨[30,20,4],0x1,0x0,145⟩,
  ⟨[30,21,3],0x1,0x0,156⟩,
  ⟨[31,12,11],0x1,0x0,53⟩,
  ⟨[31,13,10],0x1,0x0,60⟩,
  ⟨[31,14,9],0x1,0x0,69⟩,
  ⟨[31,15,8],0x1,0x0,79⟩,
  ⟨[31,16,7],0x1,0x0,90⟩,
  ⟨[31,17,6],0x1,0x0,102⟩,
  ⟨[31,18,5],0x1,0x0,116⟩,
  ⟨[31,19,4],0x1,0x0,131⟩,
  ⟨[31,20,3],0x1,0x0,144⟩,
  ⟨[32,11,11],0x1,0x0,45⟩,
  ⟨[32,12,10],0x1,0x0,52⟩,
  ⟨[32,13,9],0x1,0x0,59⟩]

def gateData38 : Array RowGate := #[
  ⟨[32,14,8],0x1,0x0,68⟩,
  ⟨[32,15,7],0x1,0x0,78⟩,
  ⟨[32,16,6],0x1,0x0,89⟩,
  ⟨[32,17,5],0x1,0x0,101⟩,
  ⟨[32,18,4],0x1,0x0,115⟩,
  ⟨[32,19,3],0x1,0x0,130⟩,
  ⟨[33,11,10],0x1,0x0,44⟩,
  ⟨[33,12,9],0x1,0x0,51⟩,
  ⟨[33,13,8],0x1,0x0,58⟩,
  ⟨[33,14,7],0x1,0x0,67⟩,
  ⟨[33,15,6],0x1,0x0,77⟩,
  ⟨[33,16,5],0x1,0x0,88⟩,
  ⟨[33,17,4],0x1,0x0,100⟩,
  ⟨[33,18,3],0x1,0x0,114⟩,
  ⟨[34,10,10],0x1,0x0,38⟩,
  ⟨[34,11,9],0x1,0x0,43⟩]

def gateData39 : Array RowGate := #[
  ⟨[34,12,8],0x1,0x0,50⟩,
  ⟨[34,13,7],0x1,0x0,57⟩,
  ⟨[34,14,6],0x1,0x0,66⟩,
  ⟨[34,15,5],0x1,0x0,76⟩,
  ⟨[34,16,4],0x1,0x0,87⟩,
  ⟨[35,10,9],0x1,0x0,37⟩,
  ⟨[35,11,8],0x1,0x0,42⟩,
  ⟨[35,12,7],0x1,0x0,49⟩,
  ⟨[35,13,6],0x1,0x0,56⟩,
  ⟨[35,14,5],0x1,0x0,65⟩,
  ⟨[35,15,4],0x1,0x0,75⟩,
  ⟨[36,9,9],0x1,0x0,33⟩,
  ⟨[36,10,8],0x1,0x0,36⟩,
  ⟨[36,11,7],0x1,0x0,41⟩,
  ⟨[36,12,6],0x1,0x0,48⟩,
  ⟨[36,13,5],0x1,0x0,55⟩]

def gateData40 : Array RowGate := #[
  ⟨[36,14,4],0x1,0x0,64⟩,
  ⟨[37,9,8],0x1,0x0,32⟩,
  ⟨[37,10,7],0x1,0x0,35⟩,
  ⟨[37,11,6],0x1,0x0,40⟩,
  ⟨[37,12,5],0x1,0x0,47⟩,
  ⟨[38,8,8],0x1,0x0,29⟩,
  ⟨[38,9,7],0x1,0x0,31⟩,
  ⟨[38,10,6],0x1,0x0,34⟩,
  ⟨[38,11,5],0x1,0x0,39⟩,
  ⟨[39,8,7],0x1,0x0,28⟩,
  ⟨[39,9,6],0x1,0x0,30⟩,
  ⟨[8,8,8,7],0x3,0x10100,212⟩,
  ⟨[8,8,8,8],0x3,0x20200,213⟩,
  ⟨[9,8,8,7],0x3,0x10100,212⟩,
  ⟨[9,8,8,8],0x3,0x20200,213⟩,
  ⟨[9,8,9,9],0x2,0x200,214⟩]

def gateData41 : Array RowGate := #[
  ⟨[9,9,8,7],0x3,0x10100,215⟩,
  ⟨[9,9,8,8],0x2,0x100,216⟩,
  ⟨[9,9,9,6],0x3,0x10100,217⟩,
  ⟨[9,9,9,7],0x2,0x100,218⟩,
  ⟨[9,9,9,8],0x1,0x0,219⟩,
  ⟨[9,9,9,9],0x1,0x0,220⟩,
  ⟨[10,8,8,7],0x3,0x10100,212⟩,
  ⟨[10,8,8,8],0x2,0x200,213⟩,
  ⟨[10,9,8,7],0x2,0x100,215⟩,
  ⟨[10,9,8,8],0x1,0x0,216⟩,
  ⟨[10,9,9,6],0x2,0x100,217⟩,
  ⟨[10,9,9,7],0x1,0x0,218⟩,
  ⟨[10,9,9,8],0x1,0x0,219⟩,
  ⟨[10,9,9,9],0x1,0x0,220⟩,
  ⟨[10,10,8,7],0x1,0x0,221⟩,
  ⟨[10,10,8,8],0x1,0x0,222⟩]

def gateData42 : Array RowGate := #[
  ⟨[10,10,9,6],0x1,0x0,223⟩,
  ⟨[10,10,9,7],0x1,0x0,224⟩,
  ⟨[10,10,9,8],0x1,0x0,225⟩,
  ⟨[10,10,9,9],0x1,0x0,226⟩,
  ⟨[10,10,10,6],0x1,0x0,227⟩,
  ⟨[10,10,10,7],0x1,0x0,228⟩,
  ⟨[10,10,10,8],0x1,0x0,229⟩,
  ⟨[10,10,10,9],0x1,0x0,230⟩,
  ⟨[10,10,10,10],0x1,0x0,231⟩,
  ⟨[10,11,11,12],0x1,0x0,250⟩,
  ⟨[11,8,8,7],0x1,0x0,212⟩,
  ⟨[11,8,8,8],0x1,0x0,213⟩,
  ⟨[11,9,8,7],0x1,0x0,215⟩,
  ⟨[11,9,8,8],0x1,0x0,216⟩,
  ⟨[11,9,9,6],0x1,0x0,217⟩,
  ⟨[11,9,9,7],0x1,0x0,218⟩]

def gateData43 : Array RowGate := #[
  ⟨[11,9,9,8],0x1,0x0,219⟩,
  ⟨[11,9,9,9],0x1,0x0,220⟩,
  ⟨[11,10,8,7],0x1,0x0,221⟩,
  ⟨[11,10,8,8],0x1,0x0,222⟩,
  ⟨[11,10,9,6],0x1,0x0,223⟩,
  ⟨[11,10,9,7],0x1,0x0,224⟩,
  ⟨[11,10,9,8],0x1,0x0,225⟩,
  ⟨[11,10,9,9],0x1,0x0,226⟩,
  ⟨[11,10,10,6],0x1,0x0,227⟩,
  ⟨[11,10,10,7],0x1,0x0,228⟩,
  ⟨[11,10,10,8],0x1,0x0,229⟩,
  ⟨[11,10,10,9],0x1,0x0,230⟩,
  ⟨[11,10,10,10],0x1,0x0,231⟩,
  ⟨[11,11,8,7],0x1,0x0,232⟩,
  ⟨[11,11,8,8],0x1,0x0,233⟩,
  ⟨[11,11,9,6],0x1,0x0,234⟩]

def gateData44 : Array RowGate := #[
  ⟨[11,11,9,7],0x1,0x0,235⟩,
  ⟨[11,11,9,8],0x1,0x0,236⟩,
  ⟨[11,11,9,9],0x1,0x0,237⟩,
  ⟨[11,11,10,6],0x1,0x0,238⟩,
  ⟨[11,11,10,7],0x1,0x0,239⟩,
  ⟨[11,11,10,8],0x1,0x0,240⟩,
  ⟨[11,11,10,9],0x1,0x0,241⟩,
  ⟨[11,11,11,5],0x1,0x0,243⟩,
  ⟨[11,11,11,6],0x1,0x0,244⟩,
  ⟨[11,11,11,7],0x1,0x0,245⟩,
  ⟨[11,11,11,8],0x1,0x0,246⟩,
  ⟨[11,11,11,9],0x1,0x0,247⟩,
  ⟨[11,11,11,10],0x1,0x0,248⟩,
  ⟨[12,8,8,7],0x1,0x0,212⟩,
  ⟨[12,8,8,8],0x1,0x0,213⟩,
  ⟨[12,9,8,7],0x1,0x0,215⟩]

def gateData45 : Array RowGate := #[
  ⟨[12,9,8,8],0x1,0x0,216⟩,
  ⟨[12,9,9,6],0x1,0x0,217⟩,
  ⟨[12,9,9,7],0x1,0x0,218⟩,
  ⟨[12,9,9,8],0x1,0x0,219⟩,
  ⟨[12,9,9,9],0x1,0x0,220⟩,
  ⟨[12,10,8,7],0x1,0x0,221⟩,
  ⟨[12,10,8,8],0x1,0x0,222⟩,
  ⟨[12,10,9,6],0x1,0x0,223⟩,
  ⟨[12,10,9,7],0x1,0x0,224⟩,
  ⟨[12,10,9,8],0x1,0x0,225⟩,
  ⟨[12,10,9,9],0x1,0x0,226⟩,
  ⟨[12,10,10,6],0x1,0x0,227⟩,
  ⟨[12,10,10,7],0x1,0x0,228⟩,
  ⟨[12,10,10,8],0x1,0x0,229⟩,
  ⟨[12,10,10,9],0x1,0x0,230⟩,
  ⟨[12,10,10,10],0x1,0x0,231⟩]

def gateData46 : Array RowGate := #[
  ⟨[12,11,8,7],0x1,0x0,232⟩,
  ⟨[12,11,8,8],0x1,0x0,233⟩,
  ⟨[12,11,9,6],0x1,0x0,234⟩,
  ⟨[12,11,9,7],0x1,0x0,235⟩,
  ⟨[12,11,9,8],0x1,0x0,236⟩,
  ⟨[12,11,9,9],0x1,0x0,237⟩,
  ⟨[12,11,10,6],0x1,0x0,238⟩,
  ⟨[12,11,10,7],0x1,0x0,239⟩,
  ⟨[12,11,10,8],0x1,0x0,240⟩,
  ⟨[12,11,10,9],0x1,0x0,241⟩,
  ⟨[12,11,11,5],0x1,0x0,243⟩,
  ⟨[12,11,11,6],0x1,0x0,244⟩,
  ⟨[12,11,11,7],0x1,0x0,245⟩,
  ⟨[12,11,11,8],0x1,0x0,246⟩,
  ⟨[12,12,8,7],0x1,0x0,251⟩,
  ⟨[12,12,8,8],0x1,0x0,252⟩]

def gateData47 : Array RowGate := #[
  ⟨[12,12,9,6],0x1,0x0,253⟩,
  ⟨[12,12,9,7],0x1,0x0,254⟩,
  ⟨[12,12,9,8],0x1,0x0,255⟩,
  ⟨[12,12,9,9],0x1,0x0,256⟩,
  ⟨[12,12,10,6],0x1,0x0,257⟩,
  ⟨[12,12,10,7],0x1,0x0,258⟩,
  ⟨[12,12,10,8],0x1,0x0,259⟩,
  ⟨[12,12,11,5],0x1,0x0,262⟩,
  ⟨[12,12,11,6],0x1,0x0,263⟩,
  ⟨[12,12,11,7],0x1,0x0,264⟩,
  ⟨[12,12,12,5],0x1,0x0,269⟩,
  ⟨[12,12,12,6],0x1,0x0,270⟩,
  ⟨[13,8,8,7],0x1,0x0,212⟩,
  ⟨[13,8,8,8],0x1,0x0,213⟩,
  ⟨[13,9,8,7],0x1,0x0,215⟩,
  ⟨[13,9,8,8],0x1,0x0,216⟩]

def gateData48 : Array RowGate := #[
  ⟨[13,9,9,6],0x1,0x0,217⟩,
  ⟨[13,9,9,7],0x1,0x0,218⟩,
  ⟨[13,9,9,8],0x1,0x0,219⟩,
  ⟨[13,9,9,9],0x1,0x0,220⟩,
  ⟨[13,10,8,7],0x1,0x0,221⟩,
  ⟨[13,10,8,8],0x1,0x0,222⟩,
  ⟨[13,10,9,6],0x1,0x0,223⟩,
  ⟨[13,10,9,7],0x1,0x0,224⟩,
  ⟨[13,10,9,8],0x1,0x0,225⟩,
  ⟨[13,10,9,9],0x1,0x0,226⟩,
  ⟨[13,10,10,6],0x1,0x0,227⟩,
  ⟨[13,10,10,7],0x1,0x0,228⟩,
  ⟨[13,10,10,8],0x1,0x0,229⟩,
  ⟨[13,11,8,7],0x1,0x0,232⟩,
  ⟨[13,11,8,8],0x1,0x0,233⟩,
  ⟨[13,11,9,6],0x1,0x0,234⟩]

def gateData49 : Array RowGate := #[
  ⟨[13,11,9,7],0x1,0x0,235⟩,
  ⟨[13,11,9,8],0x1,0x0,236⟩,
  ⟨[13,11,10,6],0x1,0x0,238⟩,
  ⟨[13,11,10,7],0x1,0x0,239⟩,
  ⟨[13,11,11,5],0x1,0x0,243⟩,
  ⟨[13,11,11,6],0x1,0x0,244⟩,
  ⟨[13,12,8,7],0x1,0x0,251⟩,
  ⟨[13,12,8,8],0x1,0x0,252⟩,
  ⟨[13,12,9,6],0x1,0x0,253⟩,
  ⟨[13,12,9,7],0x1,0x0,254⟩,
  ⟨[13,12,10,6],0x1,0x0,257⟩,
  ⟨[13,12,11,5],0x1,0x0,262⟩,
  ⟨[13,13,8,7],0x1,0x0,277⟩,
  ⟨[13,13,9,6],0x1,0x0,279⟩,
  ⟨[14,8,8,7],0x1,0x0,212⟩,
  ⟨[14,8,8,8],0x1,0x0,213⟩]

def gateData50 : Array RowGate := #[
  ⟨[14,9,8,7],0x1,0x0,215⟩,
  ⟨[14,9,8,8],0x1,0x0,216⟩,
  ⟨[14,9,9,6],0x1,0x0,217⟩,
  ⟨[14,9,9,7],0x1,0x0,218⟩,
  ⟨[14,9,9,8],0x1,0x0,219⟩,
  ⟨[14,10,8,7],0x1,0x0,221⟩,
  ⟨[14,10,8,8],0x1,0x0,222⟩,
  ⟨[14,10,9,6],0x1,0x0,223⟩,
  ⟨[14,10,9,7],0x1,0x0,224⟩,
  ⟨[14,10,10,6],0x1,0x0,227⟩,
  ⟨[14,11,8,7],0x1,0x0,232⟩,
  ⟨[14,11,9,6],0x1,0x0,234⟩,
  ⟨[14,14,13,13],0x1,0x0,346⟩,
  ⟨[14,14,14,12],0x1,0x0,355⟩,
  ⟨[15,8,8,7],0x1,0x0,212⟩,
  ⟨[15,8,8,8],0x1,0x0,213⟩]

def gateData51 : Array RowGate := #[
  ⟨[15,9,8,7],0x1,0x0,215⟩,
  ⟨[15,9,9,6],0x1,0x0,217⟩,
  ⟨[15,13,13,13],0x1,0x0,311⟩,
  ⟨[15,14,13,12],0x1,0x0,345⟩,
  ⟨[15,14,14,11],0x1,0x0,354⟩,
  ⟨[15,15,12,12],0x1,0x0,381⟩,
  ⟨[15,15,13,11],0x1,0x0,388⟩,
  ⟨[15,15,14,10],0x1,0x0,395⟩,
  ⟨[15,15,15,9],0x1,0x0,401⟩,
  ⟨[16,13,13,12],0x1,0x0,310⟩,
  ⟨[16,14,12,12],0x1,0x0,337⟩,
  ⟨[16,14,13,11],0x1,0x0,344⟩,
  ⟨[16,14,14,10],0x1,0x0,353⟩,
  ⟨[16,15,12,11],0x1,0x0,380⟩,
  ⟨[16,15,13,10],0x1,0x0,387⟩,
  ⟨[16,15,14,9],0x1,0x0,394⟩]

def gateData52 : Array RowGate := #[
  ⟨[16,15,15,8],0x1,0x0,400⟩,
  ⟨[16,16,11,11],0x1,0x0,419⟩,
  ⟨[16,16,12,10],0x1,0x0,425⟩,
  ⟨[16,16,13,9],0x1,0x0,430⟩,
  ⟨[16,16,14,8],0x1,0x0,435⟩,
  ⟨[16,16,15,7],0x1,0x0,439⟩,
  ⟨[16,16,16,6],0x1,0x0,442⟩,
  ⟨[17,13,12,12],0x1,0x0,302⟩,
  ⟨[17,13,13,11],0x1,0x0,309⟩,
  ⟨[17,14,12,11],0x1,0x0,336⟩,
  ⟨[17,14,13,10],0x1,0x0,343⟩,
  ⟨[17,14,14,9],0x1,0x0,352⟩,
  ⟨[17,15,11,11],0x1,0x0,373⟩,
  ⟨[17,15,12,10],0x1,0x0,379⟩,
  ⟨[17,15,13,9],0x1,0x0,386⟩,
  ⟨[17,15,14,8],0x1,0x0,393⟩]

def gateData53 : Array RowGate := #[
  ⟨[17,15,15,7],0x1,0x0,399⟩,
  ⟨[17,16,11,10],0x1,0x0,418⟩,
  ⟨[17,16,12,9],0x1,0x0,424⟩,
  ⟨[17,16,13,8],0x1,0x0,429⟩,
  ⟨[17,16,14,7],0x1,0x0,434⟩,
  ⟨[17,16,15,6],0x1,0x0,438⟩,
  ⟨[17,16,16,5],0x1,0x0,441⟩,
  ⟨[17,17,10,10],0x1,0x0,453⟩,
  ⟨[17,17,11,9],0x1,0x0,458⟩,
  ⟨[17,17,12,8],0x1,0x0,462⟩,
  ⟨[17,17,13,7],0x1,0x0,465⟩,
  ⟨[17,17,14,6],0x1,0x0,468⟩,
  ⟨[17,17,15,5],0x1,0x0,470⟩,
  ⟨[17,17,16,4],0x1,0x0,471⟩,
  ⟨[18,12,12,12],0x1,0x0,276⟩,
  ⟨[18,13,12,11],0x1,0x0,301⟩]

def gateData54 : Array RowGate := #[
  ⟨[18,13,13,10],0x1,0x0,308⟩,
  ⟨[18,14,11,11],0x1,0x0,329⟩,
  ⟨[18,14,12,10],0x1,0x0,335⟩,
  ⟨[18,14,13,9],0x1,0x0,342⟩,
  ⟨[18,14,14,8],0x1,0x0,351⟩,
  ⟨[18,15,11,10],0x1,0x0,372⟩,
  ⟨[18,15,12,9],0x1,0x0,378⟩,
  ⟨[18,15,13,8],0x1,0x0,385⟩,
  ⟨[18,15,14,7],0x1,0x0,392⟩,
  ⟨[18,15,15,6],0x1,0x0,398⟩,
  ⟨[18,16,10,10],0x1,0x0,412⟩,
  ⟨[18,16,11,9],0x1,0x0,417⟩,
  ⟨[18,16,12,8],0x1,0x0,423⟩,
  ⟨[18,16,13,7],0x1,0x0,428⟩,
  ⟨[18,16,14,6],0x1,0x0,433⟩,
  ⟨[18,16,15,5],0x1,0x0,437⟩]

def gateData55 : Array RowGate := #[
  ⟨[18,16,16,4],0x1,0x0,440⟩,
  ⟨[18,17,10,9],0x1,0x0,452⟩,
  ⟨[18,17,11,8],0x1,0x0,457⟩,
  ⟨[18,17,12,7],0x1,0x0,461⟩,
  ⟨[18,17,13,6],0x1,0x0,464⟩,
  ⟨[18,17,14,5],0x1,0x0,467⟩,
  ⟨[18,17,15,4],0x1,0x0,469⟩,
  ⟨[18,18,9,9],0x1,0x0,477⟩,
  ⟨[18,18,10,8],0x1,0x0,480⟩,
  ⟨[18,18,11,7],0x1,0x0,483⟩,
  ⟨[18,18,12,6],0x1,0x0,485⟩,
  ⟨[18,18,13,5],0x1,0x0,486⟩,
  ⟨[18,18,14,4],0x1,0x0,487⟩,
  ⟨[19,12,12,11],0x1,0x0,275⟩,
  ⟨[19,13,11,11],0x1,0x0,294⟩,
  ⟨[19,13,12,10],0x1,0x0,300⟩]

def gateData56 : Array RowGate := #[
  ⟨[19,13,13,9],0x1,0x0,307⟩,
  ⟨[19,14,11,10],0x1,0x0,328⟩,
  ⟨[19,14,12,9],0x1,0x0,334⟩,
  ⟨[19,14,13,8],0x1,0x0,341⟩,
  ⟨[19,14,14,7],0x1,0x0,350⟩,
  ⟨[19,15,10,10],0x1,0x0,366⟩,
  ⟨[19,15,11,9],0x1,0x0,371⟩,
  ⟨[19,15,12,8],0x1,0x0,377⟩,
  ⟨[19,15,13,7],0x1,0x0,384⟩,
  ⟨[19,15,14,6],0x1,0x0,391⟩,
  ⟨[19,15,15,5],0x1,0x0,397⟩,
  ⟨[19,16,10,9],0x1,0x0,411⟩,
  ⟨[19,16,11,8],0x1,0x0,416⟩,
  ⟨[19,16,12,7],0x1,0x0,422⟩,
  ⟨[19,16,13,6],0x1,0x0,427⟩,
  ⟨[19,16,14,5],0x1,0x0,432⟩]

def gateData57 : Array RowGate := #[
  ⟨[19,16,15,4],0x1,0x0,436⟩,
  ⟨[19,17,9,9],0x1,0x0,448⟩,
  ⟨[19,17,10,8],0x1,0x0,451⟩,
  ⟨[19,17,11,7],0x1,0x0,456⟩,
  ⟨[19,17,12,6],0x1,0x0,460⟩,
  ⟨[19,17,13,5],0x1,0x0,463⟩,
  ⟨[19,17,14,4],0x1,0x0,466⟩,
  ⟨[19,18,9,8],0x1,0x0,476⟩,
  ⟨[19,18,10,7],0x1,0x0,479⟩,
  ⟨[19,18,11,6],0x1,0x0,482⟩,
  ⟨[19,18,12,5],0x1,0x0,484⟩,
  ⟨[19,19,8,8],0x1,0x0,490⟩,
  ⟨[19,19,9,7],0x1,0x0,492⟩,
  ⟨[19,19,10,6],0x1,0x0,493⟩,
  ⟨[19,19,11,5],0x1,0x0,494⟩,
  ⟨[20,12,11,11],0x1,0x0,268⟩]

def gateData58 : Array RowGate := #[
  ⟨[20,12,12,10],0x1,0x0,274⟩,
  ⟨[20,13,11,10],0x1,0x0,293⟩,
  ⟨[20,13,12,9],0x1,0x0,299⟩,
  ⟨[20,13,13,8],0x1,0x0,306⟩,
  ⟨[20,14,10,10],0x1,0x0,322⟩,
  ⟨[20,14,11,9],0x1,0x0,327⟩,
  ⟨[20,14,12,8],0x1,0x0,333⟩,
  ⟨[20,14,13,7],0x1,0x0,340⟩,
  ⟨[20,14,14,6],0x1,0x0,349⟩,
  ⟨[20,15,10,9],0x1,0x0,365⟩,
  ⟨[20,15,11,8],0x1,0x0,370⟩,
  ⟨[20,15,12,7],0x1,0x0,376⟩,
  ⟨[20,15,13,6],0x1,0x0,383⟩,
  ⟨[20,15,14,5],0x1,0x0,390⟩,
  ⟨[20,15,15,4],0x1,0x0,396⟩,
  ⟨[20,16,9,9],0x1,0x0,407⟩]

def gateData59 : Array RowGate := #[
  ⟨[20,16,10,8],0x1,0x0,410⟩,
  ⟨[20,16,11,7],0x1,0x0,415⟩,
  ⟨[20,16,12,6],0x1,0x0,421⟩,
  ⟨[20,16,13,5],0x1,0x0,426⟩,
  ⟨[20,16,14,4],0x1,0x0,431⟩,
  ⟨[20,17,9,8],0x1,0x0,447⟩,
  ⟨[20,17,10,7],0x1,0x0,450⟩,
  ⟨[20,17,11,6],0x1,0x0,455⟩,
  ⟨[20,17,12,5],0x1,0x0,459⟩,
  ⟨[20,18,8,8],0x1,0x0,473⟩,
  ⟨[20,18,9,7],0x1,0x0,475⟩,
  ⟨[20,18,10,6],0x1,0x0,478⟩,
  ⟨[20,18,11,5],0x1,0x0,481⟩,
  ⟨[20,19,8,7],0x1,0x0,489⟩,
  ⟨[20,19,9,6],0x1,0x0,491⟩,
  ⟨[21,11,11,11],0x1,0x0,249⟩]

def gateData60 : Array RowGate := #[
  ⟨[21,12,11,10],0x1,0x0,267⟩,
  ⟨[21,12,12,9],0x1,0x0,273⟩,
  ⟨[21,13,10,10],0x1,0x0,287⟩,
  ⟨[21,13,11,9],0x1,0x0,292⟩,
  ⟨[21,13,12,8],0x1,0x0,298⟩,
  ⟨[21,13,13,7],0x1,0x0,305⟩,
  ⟨[21,14,10,9],0x1,0x0,321⟩,
  ⟨[21,14,11,8],0x1,0x0,326⟩,
  ⟨[21,14,12,7],0x1,0x0,332⟩,
  ⟨[21,14,13,6],0x1,0x0,339⟩,
  ⟨[21,14,14,5],0x1,0x0,348⟩,
  ⟨[21,15,9,9],0x1,0x0,361⟩,
  ⟨[21,15,10,8],0x1,0x0,364⟩,
  ⟨[21,15,11,7],0x1,0x0,369⟩,
  ⟨[21,15,12,6],0x1,0x0,375⟩,
  ⟨[21,15,13,5],0x1,0x0,382⟩]

def gateData61 : Array RowGate := #[
  ⟨[21,15,14,4],0x1,0x0,389⟩,
  ⟨[21,16,9,8],0x1,0x0,406⟩,
  ⟨[21,16,10,7],0x1,0x0,409⟩,
  ⟨[21,16,11,6],0x1,0x0,414⟩,
  ⟨[21,16,12,5],0x1,0x0,420⟩,
  ⟨[21,17,8,8],0x1,0x0,444⟩,
  ⟨[21,17,9,7],0x1,0x0,446⟩,
  ⟨[21,17,10,6],0x1,0x0,449⟩,
  ⟨[21,17,11,5],0x1,0x0,454⟩,
  ⟨[21,18,8,7],0x1,0x0,472⟩,
  ⟨[21,18,9,6],0x1,0x0,474⟩,
  ⟨[22,11,11,10],0x1,0x0,248⟩,
  ⟨[22,12,10,10],0x1,0x0,261⟩,
  ⟨[22,12,11,9],0x1,0x0,266⟩,
  ⟨[22,12,12,8],0x1,0x0,272⟩,
  ⟨[22,13,10,9],0x1,0x0,286⟩]

def gateData62 : Array RowGate := #[
  ⟨[22,13,11,8],0x1,0x0,291⟩,
  ⟨[22,13,12,7],0x1,0x0,297⟩,
  ⟨[22,13,13,6],0x1,0x0,304⟩,
  ⟨[22,14,9,9],0x1,0x0,317⟩,
  ⟨[22,14,10,8],0x1,0x0,320⟩,
  ⟨[22,14,11,7],0x1,0x0,325⟩,
  ⟨[22,14,12,6],0x1,0x0,331⟩,
  ⟨[22,14,13,5],0x1,0x0,338⟩,
  ⟨[22,14,14,4],0x1,0x0,347⟩,
  ⟨[22,15,9,8],0x1,0x0,360⟩,
  ⟨[22,15,10,7],0x1,0x0,363⟩,
  ⟨[22,15,11,6],0x1,0x0,368⟩,
  ⟨[22,15,12,5],0x1,0x0,374⟩,
  ⟨[22,16,8,8],0x1,0x0,403⟩,
  ⟨[22,16,9,7],0x1,0x0,405⟩,
  ⟨[22,16,10,6],0x1,0x0,408⟩]

def gateData63 : Array RowGate := #[
  ⟨[22,16,11,5],0x1,0x0,413⟩,
  ⟨[22,17,8,7],0x1,0x0,443⟩,
  ⟨[22,17,9,6],0x1,0x0,445⟩,
  ⟨[23,11,10,10],0x1,0x0,242⟩,
  ⟨[23,11,11,9],0x1,0x0,247⟩,
  ⟨[23,12,10,9],0x1,0x0,260⟩,
  ⟨[23,12,11,8],0x1,0x0,265⟩,
  ⟨[23,12,12,7],0x1,0x0,271⟩,
  ⟨[23,13,9,9],0x1,0x0,282⟩,
  ⟨[23,13,10,8],0x1,0x0,285⟩,
  ⟨[23,13,11,7],0x1,0x0,290⟩,
  ⟨[23,13,12,6],0x1,0x0,296⟩,
  ⟨[23,13,13,5],0x1,0x0,303⟩,
  ⟨[23,14,9,8],0x1,0x0,316⟩,
  ⟨[23,14,10,7],0x1,0x0,319⟩,
  ⟨[23,14,11,6],0x1,0x0,324⟩]

def gateData64 : Array RowGate := #[
  ⟨[23,14,12,5],0x1,0x0,330⟩,
  ⟨[23,15,8,8],0x1,0x0,357⟩,
  ⟨[23,15,9,7],0x1,0x0,359⟩,
  ⟨[23,15,10,6],0x1,0x0,362⟩,
  ⟨[23,15,11,5],0x1,0x0,367⟩,
  ⟨[23,16,8,7],0x1,0x0,402⟩,
  ⟨[23,16,9,6],0x1,0x0,404⟩,
  ⟨[24,10,10,10],0x1,0x0,231⟩,
  ⟨[24,11,10,9],0x1,0x0,241⟩,
  ⟨[24,11,11,8],0x1,0x0,246⟩,
  ⟨[24,12,9,9],0x1,0x0,256⟩,
  ⟨[24,12,10,8],0x1,0x0,259⟩,
  ⟨[24,12,11,7],0x1,0x0,264⟩,
  ⟨[24,12,12,6],0x1,0x0,270⟩,
  ⟨[24,13,9,8],0x1,0x0,281⟩,
  ⟨[24,13,10,7],0x1,0x0,284⟩]

def gateData65 : Array RowGate := #[
  ⟨[24,13,11,6],0x1,0x0,289⟩,
  ⟨[24,13,12,5],0x1,0x0,295⟩,
  ⟨[24,14,8,8],0x1,0x0,313⟩,
  ⟨[24,14,9,7],0x1,0x0,315⟩,
  ⟨[24,14,10,6],0x1,0x0,318⟩,
  ⟨[24,14,11,5],0x1,0x0,323⟩,
  ⟨[24,15,8,7],0x1,0x0,356⟩,
  ⟨[24,15,9,6],0x1,0x0,358⟩,
  ⟨[25,10,10,9],0x1,0x0,230⟩,
  ⟨[25,11,9,9],0x1,0x0,237⟩,
  ⟨[25,11,10,8],0x1,0x0,240⟩,
  ⟨[25,11,11,7],0x1,0x0,245⟩,
  ⟨[25,12,9,8],0x1,0x0,255⟩,
  ⟨[25,12,10,7],0x1,0x0,258⟩,
  ⟨[25,12,11,6],0x1,0x0,263⟩,
  ⟨[25,12,12,5],0x1,0x0,269⟩]

def gateData66 : Array RowGate := #[
  ⟨[25,13,8,8],0x1,0x0,278⟩,
  ⟨[25,13,9,7],0x1,0x0,280⟩,
  ⟨[25,13,10,6],0x1,0x0,283⟩,
  ⟨[25,13,11,5],0x1,0x0,288⟩,
  ⟨[25,14,8,7],0x1,0x0,312⟩,
  ⟨[25,14,9,6],0x1,0x0,314⟩,
  ⟨[26,10,9,9],0x1,0x0,226⟩,
  ⟨[26,10,10,8],0x1,0x0,229⟩,
  ⟨[26,11,9,8],0x1,0x0,236⟩,
  ⟨[26,11,10,7],0x1,0x0,239⟩,
  ⟨[26,11,11,6],0x1,0x0,244⟩,
  ⟨[26,12,8,8],0x1,0x0,252⟩,
  ⟨[26,12,9,7],0x1,0x0,254⟩,
  ⟨[26,12,10,6],0x1,0x0,257⟩,
  ⟨[26,12,11,5],0x1,0x0,262⟩,
  ⟨[26,13,8,7],0x1,0x0,277⟩]

def gateData67 : Array RowGate := #[
  ⟨[26,13,9,6],0x1,0x0,279⟩,
  ⟨[27,9,9,9],0x1,0x0,220⟩,
  ⟨[27,10,9,8],0x1,0x0,225⟩,
  ⟨[27,10,10,7],0x1,0x0,228⟩,
  ⟨[27,11,8,8],0x1,0x0,233⟩,
  ⟨[27,11,9,7],0x1,0x0,235⟩,
  ⟨[27,11,10,6],0x1,0x0,238⟩,
  ⟨[27,11,11,5],0x1,0x0,243⟩,
  ⟨[27,12,8,7],0x1,0x0,251⟩,
  ⟨[27,12,9,6],0x1,0x0,253⟩,
  ⟨[28,9,9,8],0x1,0x0,219⟩,
  ⟨[28,10,8,8],0x1,0x0,222⟩,
  ⟨[28,10,9,7],0x1,0x0,224⟩,
  ⟨[28,10,10,6],0x1,0x0,227⟩,
  ⟨[28,11,8,7],0x1,0x0,232⟩,
  ⟨[28,11,9,6],0x1,0x0,234⟩]

def gateData68 : Array RowGate := #[
  ⟨[29,9,8,8],0x1,0x0,216⟩,
  ⟨[29,9,9,7],0x1,0x0,218⟩,
  ⟨[29,10,8,7],0x1,0x0,221⟩,
  ⟨[29,10,9,6],0x1,0x0,223⟩,
  ⟨[30,8,8,8],0x1,0x0,213⟩,
  ⟨[30,9,8,7],0x1,0x0,215⟩,
  ⟨[30,9,9,6],0x1,0x0,217⟩,
  ⟨[31,8,8,7],0x1,0x0,212⟩,
  ⟨[8,8,8,8,7],0x1,0x0,651⟩,
  ⟨[8,8,8,8,8],0x1,0x0,652⟩,
  ⟨[9,8,8,8,7],0x1,0x0,651⟩,
  ⟨[9,8,8,8,8],0x1,0x0,652⟩,
  ⟨[9,9,8,8,7],0x1,0x0,653⟩,
  ⟨[9,9,8,8,8],0x1,0x0,654⟩,
  ⟨[9,9,8,9,9],0x1,0x0,655⟩,
  ⟨[9,9,9,8,7],0x1,0x0,656⟩]

def gateData69 : Array RowGate := #[
  ⟨[9,9,9,8,8],0x1,0x0,657⟩,
  ⟨[9,9,9,9,6],0x1,0x0,658⟩,
  ⟨[9,9,9,9,7],0x1,0x0,659⟩,
  ⟨[10,8,8,8,7],0x1,0x0,651⟩,
  ⟨[10,8,8,8,8],0x1,0x0,652⟩,
  ⟨[10,9,8,8,7],0x1,0x0,653⟩,
  ⟨[10,9,8,8,8],0x1,0x0,654⟩,
  ⟨[10,9,9,8,7],0x1,0x0,656⟩,
  ⟨[10,9,9,8,8],0x1,0x0,657⟩,
  ⟨[10,9,9,9,6],0x1,0x0,658⟩,
  ⟨[10,9,9,9,7],0x1,0x0,659⟩,
  ⟨[10,10,8,8,7],0x1,0x0,662⟩,
  ⟨[10,10,8,8,8],0x1,0x0,663⟩,
  ⟨[10,10,9,8,7],0x1,0x0,664⟩,
  ⟨[10,10,9,9,6],0x1,0x0,666⟩,
  ⟨[10,10,11,11,12],0x1,0x0,681⟩]

def gateData70 : Array RowGate := #[
  ⟨[11,8,8,8,7],0x1,0x0,651⟩,
  ⟨[11,8,8,8,8],0x1,0x0,652⟩,
  ⟨[11,9,8,8,7],0x1,0x0,653⟩,
  ⟨[11,11,11,11,10],0x1,0x0,716⟩,
  ⟨[12,11,11,11,9],0x1,0x0,715⟩,
  ⟨[12,12,10,10,10],0x1,0x0,735⟩,
  ⟨[12,12,11,10,9],0x1,0x0,745⟩,
  ⟨[12,12,11,11,8],0x1,0x0,749⟩,
  ⟨[12,12,12,9,9],0x1,0x0,755⟩,
  ⟨[12,12,12,10,8],0x1,0x0,758⟩,
  ⟨[12,12,12,11,7],0x1,0x0,761⟩,
  ⟨[12,12,12,12,6],0x1,0x0,763⟩,
  ⟨[13,11,10,10,10],0x1,0x0,700⟩,
  ⟨[13,11,11,10,9],0x1,0x0,710⟩,
  ⟨[13,11,11,11,8],0x1,0x0,714⟩,
  ⟨[13,12,10,10,9],0x1,0x0,734⟩]

def gateData71 : Array RowGate := #[
  ⟨[13,12,11,9,9],0x1,0x0,741⟩,
  ⟨[13,12,11,10,8],0x1,0x0,744⟩,
  ⟨[13,12,11,11,7],0x1,0x0,748⟩,
  ⟨[13,12,12,9,8],0x1,0x0,754⟩,
  ⟨[13,12,12,10,7],0x1,0x0,757⟩,
  ⟨[13,12,12,11,6],0x1,0x0,760⟩,
  ⟨[13,12,12,12,5],0x1,0x0,762⟩,
  ⟨[13,13,10,9,9],0x1,0x0,777⟩,
  ⟨[13,13,10,10,8],0x1,0x0,780⟩,
  ⟨[13,13,11,9,8],0x1,0x0,785⟩,
  ⟨[13,13,11,10,7],0x1,0x0,787⟩,
  ⟨[13,13,11,11,6],0x1,0x0,789⟩,
  ⟨[13,13,12,8,8],0x1,0x0,791⟩,
  ⟨[13,13,12,9,7],0x1,0x0,793⟩,
  ⟨[13,13,12,10,6],0x1,0x0,794⟩,
  ⟨[13,13,12,11,5],0x1,0x0,795⟩]

def gateData72 : Array RowGate := #[
  ⟨[13,13,13,8,7],0x1,0x0,796⟩,
  ⟨[13,13,13,9,6],0x1,0x0,797⟩,
  ⟨[14,10,10,10,10],0x1,0x0,680⟩,
  ⟨[14,11,10,10,9],0x1,0x0,699⟩,
  ⟨[14,11,11,9,9],0x1,0x0,706⟩,
  ⟨[14,11,11,10,8],0x1,0x0,709⟩,
  ⟨[14,11,11,11,7],0x1,0x0,713⟩,
  ⟨[14,12,10,9,9],0x1,0x0,730⟩,
  ⟨[14,12,10,10,8],0x1,0x0,733⟩,
  ⟨[14,12,11,9,8],0x1,0x0,740⟩,
  ⟨[14,12,11,10,7],0x1,0x0,743⟩,
  ⟨[14,12,11,11,6],0x1,0x0,747⟩,
  ⟨[14,12,12,8,8],0x1,0x0,751⟩,
  ⟨[14,12,12,9,7],0x1,0x0,753⟩,
  ⟨[14,12,12,10,6],0x1,0x0,756⟩,
  ⟨[14,12,12,11,5],0x1,0x0,759⟩]

def gateData73 : Array RowGate := #[
  ⟨[14,13,9,9,9],0x1,0x0,771⟩,
  ⟨[14,13,10,9,8],0x1,0x0,776⟩,
  ⟨[14,13,10,10,7],0x1,0x0,779⟩,
  ⟨[14,13,11,8,8],0x1,0x0,782⟩,
  ⟨[14,13,11,9,7],0x1,0x0,784⟩,
  ⟨[14,13,11,10,6],0x1,0x0,786⟩,
  ⟨[14,13,11,11,5],0x1,0x0,788⟩,
  ⟨[14,13,12,8,7],0x1,0x0,790⟩,
  ⟨[14,13,12,9,6],0x1,0x0,792⟩,
  ⟨[14,14,9,9,8],0x1,0x0,804⟩,
  ⟨[14,14,10,8,8],0x1,0x0,806⟩,
  ⟨[14,14,10,9,7],0x1,0x0,808⟩,
  ⟨[14,14,10,10,6],0x1,0x0,809⟩,
  ⟨[14,14,11,8,7],0x1,0x0,810⟩,
  ⟨[14,14,11,9,6],0x1,0x0,811⟩,
  ⟨[15,10,10,10,9],0x1,0x0,679⟩]

def gateData74 : Array RowGate := #[
  ⟨[15,11,10,9,9],0x1,0x0,695⟩,
  ⟨[15,11,10,10,8],0x1,0x0,698⟩,
  ⟨[15,11,11,9,8],0x1,0x0,705⟩,
  ⟨[15,11,11,10,7],0x1,0x0,708⟩,
  ⟨[15,11,11,11,6],0x1,0x0,712⟩,
  ⟨[15,12,9,9,9],0x1,0x0,724⟩,
  ⟨[15,12,10,9,8],0x1,0x0,729⟩,
  ⟨[15,12,10,10,7],0x1,0x0,732⟩,
  ⟨[15,12,11,8,8],0x1,0x0,737⟩,
  ⟨[15,12,11,9,7],0x1,0x0,739⟩,
  ⟨[15,12,11,10,6],0x1,0x0,742⟩,
  ⟨[15,12,11,11,5],0x1,0x0,746⟩,
  ⟨[15,12,12,8,7],0x1,0x0,750⟩,
  ⟨[15,12,12,9,6],0x1,0x0,752⟩,
  ⟨[15,13,9,9,8],0x1,0x0,770⟩,
  ⟨[15,13,10,8,8],0x1,0x0,773⟩]

def gateData75 : Array RowGate := #[
  ⟨[15,13,10,9,7],0x1,0x0,775⟩,
  ⟨[15,13,10,10,6],0x1,0x0,778⟩,
  ⟨[15,13,11,8,7],0x1,0x0,781⟩,
  ⟨[15,13,11,9,6],0x1,0x0,783⟩,
  ⟨[15,14,9,8,8],0x1,0x0,801⟩,
  ⟨[15,14,9,9,7],0x1,0x0,803⟩,
  ⟨[15,14,10,8,7],0x1,0x0,805⟩,
  ⟨[15,14,10,9,6],0x1,0x0,807⟩,
  ⟨[15,15,8,8,8],0x1,0x0,815⟩,
  ⟨[15,15,9,8,7],0x1,0x0,816⟩,
  ⟨[15,15,9,9,6],0x1,0x0,817⟩,
  ⟨[16,10,10,9,9],0x1,0x0,675⟩,
  ⟨[16,10,10,10,8],0x1,0x0,678⟩,
  ⟨[16,11,9,9,9],0x1,0x0,689⟩,
  ⟨[16,11,10,9,8],0x1,0x0,694⟩,
  ⟨[16,11,10,10,7],0x1,0x0,697⟩]

def gateData76 : Array RowGate := #[
  ⟨[16,11,11,8,8],0x1,0x0,702⟩,
  ⟨[16,11,11,9,7],0x1,0x0,704⟩,
  ⟨[16,11,11,10,6],0x1,0x0,707⟩,
  ⟨[16,11,11,11,5],0x1,0x0,711⟩,
  ⟨[16,12,9,9,8],0x1,0x0,723⟩,
  ⟨[16,12,10,8,8],0x1,0x0,726⟩,
  ⟨[16,12,10,9,7],0x1,0x0,728⟩,
  ⟨[16,12,10,10,6],0x1,0x0,731⟩,
  ⟨[16,12,11,8,7],0x1,0x0,736⟩,
  ⟨[16,12,11,9,6],0x1,0x0,738⟩,
  ⟨[16,13,9,8,8],0x1,0x0,767⟩,
  ⟨[16,13,9,9,7],0x1,0x0,769⟩,
  ⟨[16,13,10,8,7],0x1,0x0,772⟩,
  ⟨[16,13,10,9,6],0x1,0x0,774⟩,
  ⟨[16,14,8,8,8],0x1,0x0,799⟩,
  ⟨[16,14,9,8,7],0x1,0x0,800⟩]

def gateData77 : Array RowGate := #[
  ⟨[16,14,9,9,6],0x1,0x0,802⟩,
  ⟨[16,15,8,8,7],0x1,0x0,814⟩,
  ⟨[17,10,9,9,9],0x1,0x0,669⟩,
  ⟨[17,10,10,9,8],0x1,0x0,674⟩,
  ⟨[17,10,10,10,7],0x1,0x0,677⟩,
  ⟨[17,11,9,9,8],0x1,0x0,688⟩,
  ⟨[17,11,10,8,8],0x1,0x0,691⟩,
  ⟨[17,11,10,9,7],0x1,0x0,693⟩,
  ⟨[17,11,10,10,6],0x1,0x0,696⟩,
  ⟨[17,11,11,8,7],0x1,0x0,701⟩,
  ⟨[17,11,11,9,6],0x1,0x0,703⟩,
  ⟨[17,12,9,8,8],0x1,0x0,720⟩,
  ⟨[17,12,9,9,7],0x1,0x0,722⟩,
  ⟨[17,12,10,8,7],0x1,0x0,725⟩,
  ⟨[17,12,10,9,6],0x1,0x0,727⟩,
  ⟨[17,13,8,8,8],0x1,0x0,765⟩]

def gateData78 : Array RowGate := #[
  ⟨[17,13,9,8,7],0x1,0x0,766⟩,
  ⟨[17,13,9,9,6],0x1,0x0,768⟩,
  ⟨[17,14,8,8,7],0x1,0x0,798⟩,
  ⟨[18,9,9,9,9],0x1,0x0,661⟩,
  ⟨[18,10,9,9,8],0x1,0x0,668⟩,
  ⟨[18,10,10,8,8],0x1,0x0,671⟩,
  ⟨[18,10,10,9,7],0x1,0x0,673⟩,
  ⟨[18,10,10,10,6],0x1,0x0,676⟩,
  ⟨[18,11,9,8,8],0x1,0x0,685⟩,
  ⟨[18,11,9,9,7],0x1,0x0,687⟩,
  ⟨[18,11,10,8,7],0x1,0x0,690⟩,
  ⟨[18,11,10,9,6],0x1,0x0,692⟩,
  ⟨[18,12,8,8,8],0x1,0x0,718⟩,
  ⟨[18,12,9,8,7],0x1,0x0,719⟩,
  ⟨[18,12,9,9,6],0x1,0x0,721⟩,
  ⟨[18,13,8,8,7],0x1,0x0,764⟩]

def gateData79 : Array RowGate := #[
  ⟨[19,9,9,9,8],0x1,0x0,660⟩,
  ⟨[19,10,9,8,8],0x1,0x0,665⟩,
  ⟨[19,10,9,9,7],0x1,0x0,667⟩,
  ⟨[19,10,10,8,7],0x1,0x0,670⟩,
  ⟨[19,10,10,9,6],0x1,0x0,672⟩,
  ⟨[19,11,8,8,8],0x1,0x0,683⟩,
  ⟨[19,11,9,8,7],0x1,0x0,684⟩,
  ⟨[19,11,9,9,6],0x1,0x0,686⟩,
  ⟨[19,12,8,8,7],0x1,0x0,717⟩,
  ⟨[20,9,9,8,8],0x1,0x0,657⟩,
  ⟨[20,9,9,9,7],0x1,0x0,659⟩,
  ⟨[20,10,8,8,8],0x1,0x0,663⟩,
  ⟨[20,10,9,8,7],0x1,0x0,664⟩,
  ⟨[20,10,9,9,6],0x1,0x0,666⟩,
  ⟨[20,11,8,8,7],0x1,0x0,682⟩,
  ⟨[21,9,8,8,8],0x1,0x0,654⟩]

def gateData80 : Array RowGate := #[
  ⟨[21,9,9,8,7],0x1,0x0,656⟩,
  ⟨[21,9,9,9,6],0x1,0x0,658⟩,
  ⟨[21,10,8,8,7],0x1,0x0,662⟩,
  ⟨[22,8,8,8,8],0x1,0x0,652⟩,
  ⟨[22,9,8,8,7],0x1,0x0,653⟩,
  ⟨[23,8,8,8,7],0x1,0x0,651⟩,
  ⟨[10,9,9,8,9,9],0x1,0x0,1102⟩,
  ⟨[10,10,9,9,8,8],0x1,0x0,1112⟩,
  ⟨[10,10,9,9,9,7],0x1,0x0,1114⟩,
  ⟨[10,10,10,8,8,8],0x1,0x0,1116⟩,
  ⟨[10,10,10,9,8,7],0x1,0x0,1117⟩,
  ⟨[10,10,10,9,9,6],0x1,0x0,1118⟩,
  ⟨[11,9,9,9,8,8],0x1,0x0,1104⟩,
  ⟨[11,9,9,9,9,7],0x1,0x0,1106⟩,
  ⟨[11,10,9,8,8,8],0x1,0x0,1110⟩,
  ⟨[11,10,9,9,8,7],0x1,0x0,1111⟩]

def gateData81 : Array RowGate := #[
  ⟨[11,10,9,9,9,6],0x1,0x0,1113⟩,
  ⟨[11,10,10,8,8,7],0x1,0x0,1115⟩,
  ⟨[11,11,8,8,8,8],0x1,0x0,1121⟩,
  ⟨[11,11,9,8,8,7],0x1,0x0,1122⟩,
  ⟨[12,9,9,8,8,8],0x1,0x0,1101⟩,
  ⟨[12,9,9,9,8,7],0x1,0x0,1103⟩,
  ⟨[12,9,9,9,9,6],0x1,0x0,1105⟩,
  ⟨[12,10,8,8,8,8],0x1,0x0,1108⟩,
  ⟨[12,10,9,8,8,7],0x1,0x0,1109⟩,
  ⟨[12,11,8,8,8,7],0x1,0x0,1120⟩,
  ⟨[13,9,8,8,8,8],0x1,0x0,1099⟩,
  ⟨[13,9,9,8,8,7],0x1,0x0,1100⟩,
  ⟨[13,10,8,8,8,7],0x1,0x0,1107⟩,
  ⟨[14,8,8,8,8,8],0x1,0x0,1097⟩,
  ⟨[14,9,8,8,8,7],0x1,0x0,1098⟩,
  ⟨[15,8,8,8,8,7],0x1,0x0,1096⟩]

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
  | _ => default

def gateCount : ℕ := 1312
def rootIDs : List ℕ := [211,621,613,604,595,585,575,564,553,210,1000,976,948,918,892,640,942,912,886,634,880,861,628,620,612,603,594,584,574,563,552,541,209,1219,1195,1174,1079,1167,1151,1070,1059,1045,1028,1008,984,956,926,648,1142,1055,1041,1024,1004,980,952,922,644,1020,999,975,947,917,891,639,970,941,911,885,633,906,879,860,627,854,619,611,602,593,583,573,562,551,540,208,1302,1296,1281,1291,1277,1271,1262,1249,1232,1210,1094,1268,1259,1246,1229,1207,1091,1242,1225,1203,1182,1087,1197,1176,1081,1153,1072,1061,1047,1030,1010,986,958,650,1255,1240,1223,1201,1180,1085,1218,1194,1173,1078,1166,1150,1069,1058,1044,1027,1007,983,955,925,647,1188,1163,1147,1066,1141,1054,1040,1023,1003,979,951,921,643,1131,1037,1019,998,974,946,916,890,638,994,969,940,910,884,632,936,905,878,859,626,873,853,618,838,610,601,592,582,572,561,550,539,530,207,1311,1310,1308,1305,1285,1307,1304,1299,1284,1297,1282,1278,1272,1263,1250,1233,1095,1301,1295,1280,1290,1276,1270,1261,1248,1231,1209,1093,1267,1258,1245,1228,1206,1090,1241,1224,1202,1181,1086,1196,1175,1080,1152,1071,1060,1046,1029,1009,985,957,649,1293,1288,1274,1266,1257,1244,1227,1205,1089,1254,1239,1222,1200,1179,1084,1217,1193,1172,1077,1165,1149,1068,1057,1043,1026,1006,982,954,924,646,1236,1215,1191,1170,1075,1187,1162,1146,1065,1140,1053,1039,1022,1002,978,950,920,642,1158,1138,1051,1130,1036,1018,997,973,945,915,889,637,1015,993,968,939,909,883,631,965,935,904,877,858,625,900,872,852,617,848,837,609,600,591,581,571,560,549,538,529,206,1309,1306,1303,1298,1283,1300,1294,1279,1289,1275,1269,1260,1247,1230,1208,1092,1292,1287,1273,1265,1256,1243,1226,1204,1088,1253,1238,1221,1199,1178,1083,1216,1192,1171,1076,1164,1148,1067,1056,1042,1025,1005,981,953,923,645,1286,1264,1252,1237,1220,1198,1177,1082,1235,1214,1190,1169,1074,1186,1161,1145,1064,1139,1052,1038,1021,1001,977,949,919,641,1212,1185,1160,1144,1063,1157,1137,1050,1129,1035,1017,996,972,944,914,888,636,1134,1127,1033,1014,992,967,938,908,882,630,990,964,934,903,876,857,624,931,899,871,851,616,868,847,836,608,832,599,590,580,570,559,548,537,528,520,205,1251,1234,1213,1189,1168,1073,1211,1184,1159,1143,1062,1156,1136,1049,1128,1034,1016,995,971,943,913,887,635,1183,1155,1135,1048,1133,1126,1032,1013,991,966,937,907,881,629,1124,1012,989,963,933,902,875,856,623,961,930,898,870,850,615,896,867,846,835,607,843,831,598,824,589,579,569,558,547,536,527,519,204,1154,1132,1125,1031,1119,1011,988,962,932,901,874,855,622,1123,987,960,929,897,869,849,614,928,895,866,845,834,606,864,842,830,597,828,823,588,578,568,557,546,535,526,518,512,203,959,927,894,865,844,833,605,893,863,841,829,596,840,827,822,587,820,577,567,556,545,534,525,517,511,202,862,839,826,821,586,825,819,576,813,566,555,544,533,524,516,510,505,201,818,812,565,554,543,532,523,515,509,504,200,542,531,522,514,508,503,500,199,521,513,507,502,499,198,506,501,498,496,197,497,495,196,488,195,194,193,192,191,190,189,188,187,186,27]

end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible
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

theorem gateBlocks (b:ℕ) (h:b<82) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<1312:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 54 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 27 2 0 54

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 54 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>54 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=54) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>54 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 27 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible
open ToroidalSide54TightStrong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=54 ∧ 0 < width (gateData id).cap 0)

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
private theorem covered : cover (profiles.filter (fun l=> decide (l≠[9,9,9,9,9,9]))) rootIDs=true := by decide +kernel

theorem winner (s : List ℕ) (mem : s∈profiles) (ordinary:s≠[9,9,9,9,9,9]) :
    ∃w,w.Perm s ∧ Wins w [54,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem _ rootIDs covered s (List.mem_filter.mpr ⟨mem,by simpa using ordinary⟩)
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=54 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

theorem final_three (p t : ℕ) (small : p+3*t ≤ 3) :
    Wins [9,9,9] (shape 27 p t) := by
  have cases : (p=0 ∧ t=0) ∨ (p=1 ∧ t=0) ∨ (p=2 ∧ t=0) ∨ (p=3 ∧ t=0) ∨ (p=0 ∧ t=1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals exact gates_win gateData coeffId gateCount checkedGate 220 (by decide) _ _ (by decide)

end ToroidalSide54TightIrreducible

namespace ToroidalSide40Reshift
open Finset ToroidalSmallColumns
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

/-- Rows in a given set hit by a single rotated column. -/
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

/-- The empty-row reward minus the penalty on specified other rows attains its
mean for at least one actual column rotation. Both sides use natural numbers. -/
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

/-- Row loads when the specified column is temporarily absent. -/
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card

/-- Updating a column's offset adds one precisely at its new marked rows. -/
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

/-- The set of rows of a specified load. -/
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)

def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0

/-- Empty rows separate into those still empty and those hit. -/
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]

/-- Each row of old size k+1 either stays or rises, while each hit on a
size-k row contributes a new row of size k+1. -/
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

/-- At an empty-row optimum, every replacement offset hits at most as many
temporarily empty rows as the original offset. -/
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

namespace ToroidalProfilePacking
open Finset ToroidalSmallColumns

private theorem sum_list {I : Type*} (s : Finset I) (f : I → ℕ) :
    (s.toList.map f).sum = ∑ i∈s, f i :=
  (Multiset.sum_map_toList s.val f).trans (Finset.sum_map_val s f)

/-- The marks beyond the first one in occupied rows count the empty rows. -/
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

/-- The nonempty columns account for every mark exactly once. -/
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

/-- Order the multiple rows and count their marks beyond the first in each row. -/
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

/-- A certificate on column sizes and a classification of row sizes determine
the configurations that need a separate horizontal placement. -/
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

namespace ToroidalSide40Incidence
open Finset ToroidalSmallColumns ToroidalSide40Reshift
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def load (A : K → Finset K) (v : K → K) (y : K) := (row A univ v y).card

/-- Number of original rows of size k containing the marked column. -/
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card

/-- The marks at the old offset join base rows of size k to give precisely
the old rows of size k+1 incident with the column. -/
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

/-- Sum the number of hit rows over a selected set of old loads. -/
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
/-- The same grouping without a marked column. -/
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

/-- Counting physical incidences on one load level by columns or by rows. -/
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

/-- The mean and optimality imply the arithmetic lower bound on singleton
incidences needed by the finite column certificate. -/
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

namespace ToroidalSide54TightStrong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 54

def hist (d : ℕ) (r : K → ℕ) := tab d (fun j => (level r j).card)
def hitvec (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) := tab d (fun j => hits (level r j) A z)

theorem hist_at (d : ℕ) (r : K → ℕ) {k : ℕ} (klt : k < d+1) :
    (hist d r).getD k 0=(level r k).card := tab_at d _ klt

theorem hit_at (d : ℕ) (r : K → ℕ) (A : Finset K) (z : K) {k : ℕ} (klt : k < d+1) :
    (hitvec d r A z).getD k 0=hits (level r k) A z := tab_at d _ klt

/-- Some offset attains a nonpositive value of every centered linear score. -/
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

end ToroidalSide54TightStrong

namespace ToroidalSide54TightStrong
open Finset ToroidalSmallColumns ToroidalSide35Empty ToroidalSide40Reshift ToroidalSide40Incidence

/-- Add the rows contributed by the remaining physical columns to a starting load. -/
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 54 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [54,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[54,0,0,0] := hist_initial 3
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
    (win : Wins sizes [54,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide54TightStrong

namespace ToroidalSide50Merge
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

theorem merge_pair (A:K→Finset K) (i j:K) (ij:i≠j) (hi:(A i).Nonempty) (hj:(A j).Nonempty)
    (space:(A i).card*(A j).card < Fintype.card K) :
    ∃B:K→Finset K, (∑k,(B k).card)=(∑k,(A k).card) ∧
      (univ.filter (fun k=>(B k).Nonempty)).card<(univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2≤(A i).card→(∀u,(A u).Nonempty→2≤(A u).card)→2≤(B k).card) ∧
      ∀v:K→K,∃w:K→K,load A w=load B v := by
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
    (fun k ki kj=> congrArg Finset.card (eq k ki kj)) (by simp [bi,bj,us]),?_,?_,?_⟩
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

/-- It suffices to handle populations in which no two nonempty columns have
product smaller than the side. Merging only preserves the vertical row counts. -/
theorem reduce (G:(K→ℕ)→Prop)
    (irreducible:∀ A:K→Finset K,(∑i,(A i).card)=Fintype.card K→
      (∀i,(A i).Nonempty→2≤(A i).card)→
      (∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K≤(A i).card*(A j).card)→
      ∃v:K→K,G (load A v)) (A:K→Finset K) (mass:(∑i,(A i).card)=Fintype.card K)
    (two:∀i,(A i).Nonempty→2≤(A i).card) : ∃v:K→K,G (load A v) := by
  classical
  let size (X:K→Finset K):=(univ.filter (fun k=>(X k).Nonempty)).card
  generalize e:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K≤(A i).card*(A j).card
    · exact irreducible A mass two stop
    · push Not at stop
      obtain ⟨i,j,ij,hi,hj,space⟩:=stop
      obtain ⟨B,sz,less,lower,lift⟩:=merge_pair A i j ij hi hj space
      have smaller:size B < s:=e ▸ less
      obtain ⟨v,hv⟩:=ih (size B) smaller B (sz.trans mass) (fun k h=> lower k h (two i hi) two) rfl
      obtain ⟨w,eq⟩:=lift v
      exact ⟨w,by rwa [eq]⟩
end ToroidalSide50Merge

namespace ToroidalSide54Nines
open Finset ToroidalSide40Reshift
abbrev K := Fin 54
def half (A : Finset K) := (A.filter (fun x=> x.val%2=0)).card
def evens : Finset K := univ.filter (fun x=> x.val%2=0)
def profile (a b : ℕ) := a*b+(9-a)*(9-b)
def irregular (a b : ℕ) := profile a b≠27 ∧ profile a b≠54
instance (a b : ℕ) : Decidable (irregular a b) := by unfold irregular;infer_instance
private theorem finite_three : ∀a b c:Fin 10,
    irregular a.val b.val ∨ irregular b.val c.val ∨ irregular c.val a.val := by decide +kernel
theorem irregular_pair {A B C : Finset K} (a:A.card=9) (b:B.card=9) (c:C.card=9) :
    irregular (half A) (half B) ∨ irregular (half B) (half C) ∨ irregular (half C) (half A) := by
  have l (U:Finset K) : half U ≤ U.card := card_filter_le _ _
  exact finite_three ⟨half A,by have:=l A;omega⟩ ⟨half B,by have:=l B;omega⟩ ⟨half C,by have:=l C;omega⟩

private theorem sub_parity : ∀a b:K,(a-b).val%2=0 ↔ a.val%2=b.val%2 := by decide +kernel

private theorem color_count (B : Finset K) (x : K) :
    (evens.filter (fun z=> x-z∈B)).card=(B.filter (fun b=> b.val%2=x.val%2)).card := by
  classical
  have eq : (evens.filter (fun z=> x-z∈B)).map (Equiv.subLeft x).toEmbedding =
      B.filter (fun b=> b.val%2=x.val%2) := by
    ext b
    constructor
    · intro mb
      obtain ⟨z,hz,eq⟩:=mem_map.mp mb
      change x-z=b at eq
      obtain ⟨even,inside⟩:=mem_filter.mp hz
      have ez: z.val%2=0 := (mem_filter.mp even).2
      have sub : x-b=z := by rw [←eq];abel
      have eb:(x-b).val%2=0 := by rw [sub];exact ez
      exact mem_filter.mpr ⟨eq ▸ inside,((sub_parity x b).mp eb).symm⟩
    · intro mb
      obtain ⟨inside,color⟩:=mem_filter.mp mb
      have h:x-(x-b)=b:=by abel
      exact mem_map.mpr ⟨x-b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(sub_parity x b).mpr color.symm⟩,
        by rwa [h]⟩,h⟩
  rw [←eq,card_map]

theorem even_sum (A B : Finset K) (ca:A.card=9) (cb:B.card=9) :
    (∑z∈evens,hits A B z)=profile (half A) (half B) := by
  classical
  have odd_count (U : Finset K) : (U.filter (fun x=>¬x.val%2=0)).card=U.card-half U := by
    have h:=card_filter_add_card_filter_not (s:=U) (p:=fun x=> x.val%2=0)
    change half U+_=U.card at h
    omega
  have count (x : K) : (B.filter (fun b=> b.val%2=x.val%2)).card =
      if x.val%2=0 then half B else 9-half B := by
    by_cases even:x.val%2=0
    · simp [even,half]
    · rw [if_neg even,←cb,←odd_count]
      apply congrArg Finset.card
      apply filter_congr
      intro b _
      omega
  calc
    (∑z∈evens,hits A B z) = ∑x∈A,(evens.filter (fun z=> x-z∈B)).card := by
      simp only [hits,card_filter]
      rw [sum_comm]
    _ = ∑x∈A, if x.val%2=0 then half B else 9-half B := by simp_rw [color_count,count]
    _ = profile (half A) (half B) := by
      conv_lhs => rw [←Finset.filter_union_filter_not_eq (fun x:K=> x.val%2=0) A,
        sum_union (Finset.disjoint_filter_filter_not _ _ _)]
      have h₁ : (∑x∈A.filter (fun x=> x.val%2=0),if x.val%2=0 then half B else 9-half B)=half A*half B := by
        apply (sum_congr rfl (fun x hx=> if_pos (mem_filter.mp hx).2)).trans
        simp [half]
      have h₂ : (∑x∈A.filter (fun x=>¬x.val%2=0),if x.val%2=0 then half B else 9-half B)=(9-half A)*(9-half B) := by
        apply (sum_congr rfl (fun x hx=> if_neg (mem_filter.mp hx).2)).trans
        simp only [sum_const,nsmul_eq_mul,odd_count,ca,Nat.cast_id]
      exact congrArg₂ (·+·) h₁ h₂

end ToroidalSide54Nines

namespace ToroidalSide54Nines
open Finset ToroidalSide40Reshift

def good (A B : Finset K) := univ.filter (fun z=> hits A B z=1)

theorem many_good (A B : Finset K) (a:A.card=9) (b:B.card=9)
    (nz:∀z,0 < hits A B z) : 27≤(good A B).card := by
  classical
  have each (z:K) : 2 ≤ hits A B z+(if hits A B z=1 then 1 else 0) := by
    have:=nz z
    split_ifs <;> omega
  have h:=sum_le_sum (s:=(univ:Finset K)) (fun z _=> each z)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_hits,a,b] at h
  rw [←card_filter] at h
  change 54*2 ≤ 9*9+(good A B).card at h;omega

/-- Unless its parity split is exceptional, a pair of nine-sets with no
disjoint shifts has two consecutive shifts with precisely one intersection. -/
theorem adjacent (A B : Finset K) (a:A.card=9) (b:B.card=9)
    (nz:∀z,0 < hits A B z) (irr:irregular (half A) (half B)) :
    ∃z:K,z∈good A B ∧ z+1∈good A B := by
  classical
  let f:=hits A B
  have tot : (∑z:K,f z)=81 := by rw [show (∑z:K,f z)=_ from sum_hits A B,a,b]
  by_contra! bad
  have lower (z:K) : 3 ≤ f z+f (z+1) := by
    have ha:=nz z
    have hb:=nz (z+1)
    by_contra! h
    have fz : f z=1 := by change 0 < f z at ha;change 0 < f (z+1) at hb;omega
    have gz : z∈good A B := mem_filter.mpr ⟨mem_univ _,fz⟩
    apply bad z gz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change f (z+1)=1
    change 0 < f (z+1) at hb
    omega
  have stepSum : (∑z:K,(f z+f (z+1)))=162 := by
    rw [sum_add_distrib,show (∑z:K,f (z+1))=∑z:K,f z from Equiv.sum_comp (Equiv.addRight (1:K)) f,tot]
  have step (z:K) : f z+f (z+1)=3 := by
    by_contra ne
    have strict:=sum_lt_sum (s:=(univ:Finset K)) (fun y _=> lower y)
      (show ∃y∈(univ:Finset K),3 < f y+f (y+1) from ⟨z,mem_univ _,by have:=lower z;omega⟩)
    rw [stepSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at strict;omega
  have twice (z:K) : f (z+2)=f z := by
    have left:=step z
    have right:=step (z+1)
    rw [show z+1+1=z+2 by rw [add_assoc];rfl] at right
    omega
  have walk (j:ℕ) : f (j • (2:K))=f 0 := by
    induction j with
    | zero=> simp
    | succ j ih=> rw [succ_nsmul,twice,ih]
  have represent : ∀z:K,z∈evens→∃j:Fin 27,j.val • (2:K)=z := by decide +kernel
  have constant (z:K) (ez:z∈evens) : f z=f 0 := by
    obtain ⟨j,eq⟩:=represent z ez
    rw [←eq];exact walk _
  have totalEven : (∑z∈evens,f z)=27*f 0 :=
    (sum_congr rfl constant).trans (by simp only [sum_const,nsmul_eq_mul,show evens.card=27 by decide,Nat.cast_id])
  have spec := even_sum A B a b
  change (∑z∈evens,f z)=_ at spec
  rw [totalEven] at spec
  have pos:=nz 0
  have p1:=nz 1
  change 0 < f 0 at pos
  change 0 < f 1 at p1
  have edge:=step 0
  rw [zero_add] at edge
  obtain ⟨bad27,bad54⟩:=irr
  omega

end ToroidalSide54Nines

namespace ToroidalSide54Nines
open Finset ToroidalSide40Reshift

private theorem expand_one (E : Finset K) (big:27 ≤ E.card) :
    28≤(E∪E.map (Equiv.addRight 1).toEmbedding).card := by
  classical
  by_contra! small
  have ec: E.card≤(E∪E.map (Equiv.addRight 1).toEmbedding).card := card_le_card subset_union_left
  have fixed : E∪E.map (Equiv.addRight 1).toEmbedding=E :=
    (eq_of_subset_of_card_le subset_union_left (by omega)).symm
  have next (y:K) (hy:y∈E) : y+1∈E := by
    rw [←fixed]
    exact mem_union_right _ (mem_map.mpr ⟨y,hy,rfl⟩)
  obtain ⟨x,hx⟩:=card_pos.mp (show 0 < E.card by omega)
  have walk (j:ℕ) : x+j • (1:K)∈E := by
    induction j with
    | zero=> simpa using hx
    | succ j ih=> simpa [succ_nsmul,←add_assoc] using next _ ih
  have represent : ∀y:K,∃k:Fin 54,k.val • (1:K)=y := by decide +kernel
  have all : E=univ := eq_univ_of_forall (fun y=> by
    obtain ⟨k,eq⟩:=represent (y-x)
    simpa only [eq,add_sub_cancel] using walk k.val)
  have exactCard : E.card=54 := by rw [all,card_univ,Fintype.card_fin]
  omega

def ThreeHits (A B C : Finset K) := ∃u v w:K, u+v+w=0 ∧
  hits A B u+hits B C v+hits C A w ≤ 3

private theorem turn (A B C : Finset K) (h:ThreeHits B C A) : ThreeHits A B C := by
  obtain ⟨u,v,w,sum,h⟩:=h
  exact ⟨w,u,v,by simpa only [add_assoc,add_comm,add_left_comm] using sum,by omega⟩

private theorem zero_case (A B C : Finset K) (a:A.card=9) (b:B.card=9) (c:C.card=9)
    (u:K) (free:hits A B u=0) : ThreeHits A B C := by
  classical
  let f (v:K) := hits B C v+hits C A (-u-v)
  have total : (∑v:K,f v)=162 := by
    have flip : (∑v:K,hits C A (-u-v))=∑v:K,hits C A v := Equiv.sum_comp (Equiv.subLeft (-u)) (hits C A)
    dsimp [f];rw [sum_add_distrib,flip,sum_hits,sum_hits,a,b,c]
  obtain ⟨v,ok⟩ : ∃v,f v ≤ 3 := by
    by_contra! high
    have lower:=sum_le_sum (s:=(univ:Finset K)) (fun v _=> show 4 ≤ f v by have:=high v;omega)
    rw [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
    omega
  exact ⟨u,v,-u-v,by abel,by simpa only [free,zero_add] using ok⟩

private theorem positive (A B C : Finset K) (a:A.card=9) (b:B.card=9) (c:C.card=9)
    (ab:∀z,0 < hits A B z) (bc:∀z,0 < hits B C z) (ca:∀z,0 < hits C A z)
    (irr:irregular (half A) (half B)) : ThreeHits A B C := by
  classical
  obtain ⟨u,one,two⟩:=adjacent A B a b ab irr
  let E:=good B C
  let F:=(good C A).map (Equiv.subLeft (-u)).toEmbedding
  let U:=E∪E.map (Equiv.addRight 1).toEmbedding
  have fBig:27 ≤ F.card := by simpa [F] using many_good C A c a ca
  have uBig:28 ≤ U.card := expand_one E (many_good B C b c bc)
  have meet:(F∩U).Nonempty := by
    by_contra! h
    have zero:(F∩U).card=0:=by rw [h,card_empty]
    have sum:=card_union_add_card_inter F U
    have bound:=card_le_univ (F∪U)
    rw [Fintype.card_fin] at bound
    omega
  obtain ⟨z,hz⟩:=meet
  obtain ⟨hf,hu⟩:=mem_inter.mp hz
  obtain ⟨w,kw,eq⟩:=mem_map.mp hf
  change -u-w=z at eq
  rcases mem_union.mp hu with he|he
  · refine ⟨u,z,w,by rw [←eq];abel,?_⟩
    rw [(mem_filter.mp one).2,(mem_filter.mp he).2,(mem_filter.mp kw).2]
  · obtain ⟨v,hv,eq'⟩:=mem_map.mp he
    change v+1=z at eq'
    refine ⟨u+1,v,w,by
      have hv' : v=-u-w-1 := by rw [eq,←eq'];abel
      rw [hv'];abel,?_⟩
    rw [(mem_filter.mp two).2,(mem_filter.mp hv).2,(mem_filter.mp kw).2]

/-- Three arbitrary nine-sets on the 54-cycle admit translations with at most
three pairwise point coincidences, counting a triple point three times. -/
theorem three_hits (A B C : Finset K) (a:A.card=9) (b:B.card=9) (c:C.card=9) : ThreeHits A B C := by
  by_cases ab:∃z,hits A B z=0
  · obtain ⟨z,hz⟩:=ab;exact zero_case A B C a b c z hz
  by_cases bc:∃z,hits B C z=0
  · obtain ⟨z,hz⟩:=bc;exact turn A B C (zero_case B C A b c a z hz)
  by_cases ca:∃z,hits C A z=0
  · obtain ⟨z,hz⟩:=ca;exact turn A B C (turn B C A (zero_case C A B c a b z hz))
  push Not at ab bc ca
  have pab:∀z,0 < hits A B z := fun z=> Nat.pos_of_ne_zero (ab z)
  have pbc:∀z,0 < hits B C z := fun z=> Nat.pos_of_ne_zero (bc z)
  have pca:∀z,0 < hits C A z := fun z=> Nat.pos_of_ne_zero (ca z)
  rcases irregular_pair a b c with h|h|h
  · exact positive A B C a b c pab pbc pca h
  · exact turn A B C (positive B C A b c a pbc pca pab h)
  · exact turn A B C (turn B C A (positive C A B c a b pca pab pbc h))

end ToroidalSide54Nines

namespace ToroidalSide54TightNines
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide54TightStrong

def bit (A : Finset K) (v y : K) : ℕ := if y-v∈A then 1 else 0
def start (A B C : Finset K) (u v w y : K) := bit A u y+bit B v y+bit C w y

private theorem bit_total (A : Finset K) (v : K) : (∑y:K,bit A v y)=A.card := by
  change (∑y:K,(fun z=> if z∈A then 1 else 0) ((Equiv.subRight v) y))=_
  calc
    _ = ∑z:K,(if z∈A then 1 else 0) := (Equiv.subRight v).sum_comp (fun z=> if z∈A then (1:ℕ) else 0)
    _ = _ := by rw [←card_filter]; simp

private theorem pair_total (A B : Finset K) (u v : K) :
    (∑y:K,bit A u y*bit B v y)=hits A B (v-u) := by
  classical
  let f (x:K) : ℕ := if x∈A then (if x-(v-u)∈B then 1 else 0) else 0
  calc
    _ = ∑y:K,f ((Equiv.subRight u) y) := by
      apply sum_congr rfl
      intro y _
      have sub : y-u-(v-u)=y-v := by abel
      change bit A u y*bit B v y=f (y-u)
      by_cases h:y-u∈A <;> simp [bit,f,h,sub]
    _ = ∑x:K,f x := (Equiv.subRight u).sum_comp f
    _ = hits A B (v-u) := by
      simp only [hits,card_filter]
      change (∑x:K,if x∈A then (if x-(v-u)∈B then 1 else 0) else 0)=_
      rw [←sum_filter]
      simp

private theorem levels (r : K→ℕ) (cap:∀y,r y ≤ 3) (mass:(∑y,r y)=27) :
    hist 3 r=ToroidalSide54TightIrreducible.shape 27 (level r 2).card (level r 3).card := by
  let hit (i:ℕ) (y:K) : ℕ := if r y=i then 1 else 0
  have total (i:ℕ) : (∑y,hit i y)=(level r i).card := by simp only [level,hit,card_filter]
  have one (y:K) : hit 0 y+hit 1 y+hit 2 y+hit 3 y=1 := by
    have lim:=cap y
    unfold hit
    generalize r y=q at *
    interval_cases q <;> decide
  have deg (y:K) : hit 1 y+2*hit 2 y+3*hit 3 y=r y := by
    have lim:=cap y
    unfold hit
    generalize r y=q at *
    interval_cases q <;> decide
  have c:=sum_congr (s₁:=(univ:Finset K)) rfl (fun y _=> one y)
  have d:=sum_congr (s₁:=(univ:Finset K)) rfl (fun y _=> deg y)
  simp only [sum_add_distrib,←mul_sum,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at c d
  rw [mass] at d
  change [(level r 0).card,(level r 1).card,(level r 2).card,(level r 3).card]=
    [54-(27-2*(level r 2).card-3*(level r 3).card+(level r 2).card+(level r 3).card),
     27-2*(level r 2).card-3*(level r 3).card,(level r 2).card,(level r 3).card]
  simp only [List.cons.injEq,and_true];omega

theorem start_nines (A B C : Finset K) (a:A.card=9) (b:B.card=9) (c:C.card=9) :
    ∃u v w:K,(∀y,start A B C u v w y ≤ 3) ∧
      Wins [9,9,9] (hist 3 (start A B C u v w)) := by
  classical
  obtain ⟨s,t,z,zero,cheap⟩:=ToroidalSide54Nines.three_hits A B C a b c
  let r:=start A B C 0 s (s+t)
  have shape (y:K) : r y ≤ 3 ∧
      (if r y=2 then 1 else 0)+3*(if r y=3 then 1 else 0)=
        bit A 0 y*bit B s y+bit B s y*bit C (s+t) y+bit C (s+t) y*bit A 0 y := by
    simp only [r,start,bit]
    split_ifs <;> omega
  have cap:=fun y=>(shape y).1
  have mass:(∑y,r y)=27 := by
    simp [r,start,sum_add_distrib,bit_total,a,b,c]
  have sum:=sum_congr (s₁:=(univ:Finset K)) rfl (fun y _=>(shape y).2)
  simp only [sum_add_distrib,←mul_sum,←card_filter,pair_total,sub_zero,add_sub_cancel_left] at sum
  have dz:0-(s+t)=z := calc
    _ = z-((s+t)+z) := by abel
    _ = z := by rw [zero,sub_zero]
  change (level r 2).card+3*(level r 3).card=hits A B s+hits B C t+hits C A (0-(s+t)) at sum
  rw [dz] at sum
  refine ⟨0,s,s+t,cap,?_⟩
  change Wins _ (hist 3 r)
  rw [levels r cap mass]
  exact ToroidalSide54TightIrreducible.final_three _ _ (sum.le.trans cheap)

end ToroidalSide54TightNines

namespace ToroidalSide54TightNines
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide54TightStrong

theorem uniform (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty→i∈cols) (pops : cols.map (fun i=>(A i).card)=[9,9,9,9,9,9]) :
    ∃v:K→K,Reached (load A v) := by
  classical
  cases cols with
  | nil=> simp at pops
  | cons i s=>
    cases s with
    | nil=> simp at pops
    | cons j s=>
      cases s with
      | nil=> simp at pops
      | cons k tail=>
        simp only [List.map_cons,List.cons.injEq] at pops
        obtain ⟨pi,pj,pk,rest⟩:=pops
        obtain ⟨fi,nd'⟩:=List.nodup_cons.mp nd
        obtain ⟨fj,nd'⟩:=List.nodup_cons.mp nd'
        obtain ⟨fk,nd'⟩:=List.nodup_cons.mp nd'
        obtain ⟨u,v,w,cap,win⟩:=start_nines (A i) (A j) (A k) pi pj pk
        let r:=start (A i) (A j) (A k) u v w
        have wt : Wins (tail.map (fun i=>(A i).card)) (hist 3 r) := by rw [rest];exact win
        obtain ⟨h,ok⟩:=follow A tail nd' r cap wt
        let solution:=Function.update (Function.update (Function.update h k w) j v) i u
        have placed : finish A (fun _=>0) (i::j::k::tail) solution=finish A r tail h := by
          unfold solution
          rw [finish_cons _ _ _ _ _ fi,finish_cons _ _ _ _ _ fj,finish_cons _ _ _ _ _ fk]
          have eq : added (added (added (fun _=>0) (A i) u) (A j) v) (A k) w=r := by
            funext y;simp [added,r,start,bit]
          rw [eq]
        have same : finish A (fun _=>0) (i::j::k::tail) solution=load A solution := by
          funext y
          have eq : row A (i::j::k::tail).toFinset solution y=row A univ solution y := by
            ext l
            simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
            exact ⟨And.right,fun h=>⟨cover l ⟨y-solution l,h⟩,h⟩⟩
          simpa only [finish,load,zero_add] using congrArg Finset.card eq
        rw [←placed,same] at ok
        exact ⟨solution,ok⟩
end ToroidalSide54TightNines

namespace ToroidalSide54TightIrreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide54TightStrong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→54 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>54 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s≠[9,9,9,9,9,9]→∃w,w.Perm s ∧ Wins w [54,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=54)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) : ∃v:K→K,Reached (load A v) := by
  classical
  apply ToroidalSide50Merge.reduce Reached _ A (by simpa using mass) two
  intro B mass lower separated
  let C := univ.filter (fun i=>(B i).Nonempty)
  let f := fun i=>(B i).card
  let c := C.toList.map f
  let s := c.mergeSort (fun a b=> decide (a ≤ b))
  have order : s.Perm c := List.mergeSort_perm _ _
  have sorted : s.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have cover (i : K) (hi:(B i).Nonempty) : i∈C := mem_filter.mpr ⟨mem_univ _,hi⟩
  have data := ToroidalProfilePacking.columns B (by simpa using mass) lower
  change c.sum=54 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>54 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    simpa [f] using separated i j ne (on i hi) (on j hj)
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases special:s=[9,9,9,9,9,9]
  · exact ToroidalSide54TightNines.uniform B xs (p.nodup_iff.mpr C.nodup_toList)
      (fun i hi=> p.mem_iff.mpr (mem_toList.mpr (cover i hi))) (eq.symm.trans special)
  obtain ⟨w,ord,win⟩:=winner s mem special
  exact play_order B C cover w (ord.trans order) win

private theorem body_count (t : K → ℕ) (r : List ℕ)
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


theorem shape_of_wins (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=54)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) := by
  have result := attained winner A mass two
  obtain ⟨v,cap,ok⟩ := result
  let f := load A v
  let r := (univ.filter (fun y=>2 ≤ f y)).toList.map f
  have cnt (k : ℕ) (lo : 2 ≤ k) (hi : k<4) : r.count k=(hist 3 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 3 f hi).symm
  refine ⟨v,r,List.Perm.refl _,?_,?_⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have lo := (mem_filter.mp (mem_toList.mp hy)).2
    have hi := cap y
    change 2 ≤ f y at lo
    change f y ≤ 3 at hi
    omega
  · rw [cnt 3 (by decide) (by decide),cnt 2 (by decide) (by decide)]
    exact of_decide_eq_true ok

end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide54TightStrong
theorem shape54_tight (A : K→Finset K) (mass : (∑i,(A i).card)=54)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) :=
  shape_of_wins winner A mass two
end ToroidalSide54TightIrreducible

namespace ToroidalSide54TightIrreducible
open Finset ToroidalSide40Incidence ToroidalSide54TightStrong

/-- Vertically balance the full board, including singleton columns. Merging
a singleton with a second occupied column preserves the row occupations. -/
theorem shape54_tight_all (A : K→Finset K) (mass : (∑i,(A i).card)=54) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) := by
  classical
  let size (B : K→Finset K) := (univ.filter (fun k=>(B k).Nonempty)).card
  generalize eq:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases paired : ∀i,(A i).Nonempty→2≤(A i).card
    · exact shape54_tight A mass paired
    push Not at paired
    obtain ⟨i,mem,lt⟩:=paired
    have ci : (A i).card=1 := by have := card_pos.mpr mem; omega
    obtain ⟨j,ji,jmem⟩ : ∃j,j≠i ∧ (A j).Nonempty := by
      by_contra! none
      have alone : (∑j,(A j).card)=(A i).card := by
        apply sum_eq_single i
        · intro k _ ki
          exact card_eq_zero.mpr (none k ki)
        · simp
      omega
    have both : (A i).card+(A j).card ≤ 54 := calc
      _ = ∑k∈({i,j}:Finset K),(A k).card := by simp [Ne.symm ji]
      _ ≤ ∑k,(A k).card := sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
      _ = 54 := mass
    have room : (A i).card*(A j).card < Fintype.card K := by
      rw [ci,one_mul,Fintype.card_fin];omega
    obtain ⟨B,sd,less,_,lift⟩:=ToroidalSide50Merge.merge_pair A i j ji.symm mem jmem room
    obtain ⟨v,r,perm,entries,bound⟩:=ih (size B) (eq ▸ less) B (sd.trans mass) rfl
    obtain ⟨v',same⟩:=lift v
    exact ⟨v',r,by rwa [same],entries,bound⟩

end ToroidalSide54TightIrreducible

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := ToroidalSide54TightIrreducible.shape54_tight_all
