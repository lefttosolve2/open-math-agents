import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Vertically shift the irreducible column populations at side fifty.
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

namespace ToroidalSide50Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (50*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

/-- The eight maximal terminal profiles accept exactly these cap-three histograms. -/
def terminal (u : State) : Bool :=
  decide (u.getD 3 0 ≤ 7 ∧ u.getD 2 0+2*u.getD 3 0 ≤ 17)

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

end ToroidalSide50Strong

namespace ToroidalSide50Irreducible
open ToroidalSide50Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=50-r-2*p-3*t
  [50-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=50-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 50 ∧ (t=0 ∨ bound<50*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<50*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((50*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(50*(e:ℤ)-a*x)+(b:ℤ)*(50*f-a*y)+(c:ℤ)*(50*g-a*p)+(d:ℤ)*(50*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=50-(a+rest.sum)-2*p-3*t
  let x:=50-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 50 ∧ (t=0 ∨ bound<50*d) := of_decide_eq_true ok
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
  have sc : 50*(b*f+c*g+d*k) ≤ bound := by
    have z : ((50*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<50*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
  | [] => (List.range 8).all (fun t=>(List.range (width row.cap t)).all (fun p=> terminal (shape 0 p t)))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      (List.range 8).all (fun t=>(List.range (width row.cap t)).all (fun p=>
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (6*(p+32*t)))%64)) child.cap))

theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t : ℕ) (fits : p < width (get i).cap t) : Wins (get i).order (shape (get i).order.sum p t) := by
  induction i using Nat.strong_induction_on generalizing p t with
  | h i ih =>
    have check:=checks i inside
    have ht : t<8 := by by_contra! h;simp [width,show ¬t<8 by omega] at fits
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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (6*(p+32*t)))%64)).1)
        ((prices (((get i).coeff >>> (6*(p+32*t)))%64)).2.1)
        ((prices (((get i).coeff >>> (6*(p+32*t)))%64)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide50Irreducible

namespace ToroidalSide50Irreducible
def coeffId : ℕ→ℕ×ℕ×ℕ
  | 0 => (1,1,1)
  | 1 => (1,2,3)
  | 2 => (0,0,1)
  | 3 => (1,2,4)
  | 4 => (0,1,2)
  | 5 => (0,0,0)
  | 6 => (1,3,3)
  | 7 => (1,1,7)
  | 8 => (1,1,0)
  | 9 => (1,1,5)
  | 10 => (1,2,5)
  | 11 => (1,1,4)
  | 12 => (1,2,7)
  | 13 => (1,1,12)
  | 14 => (1,0,0)
  | 15 => (1,3,0)
  | 16 => (0,1,1)
  | 17 => (1,2,0)
  | 18 => (1,2,12)
  | 19 => (0,1,0)
  | 20 => (1,1,3)
  | 21 => (1,3,7)
  | 22 => (1,1,2)
  | 23 => (1,4,0)
  | 24 => (1,0,7)
  | 25 => (1,1,9)
  | 26 => (1,3,5)
  | 27 => (2,3,12)
  | 28 => (1,1,10)
  | 29 => (1,2,6)
  | 30 => (1,3,12)
  | 31 => (1,1,6)
  | 32 => (1,1,11)
  | 33 => (2,2,12)
  | 34 => (2,2,20)
  | 35 => (2,3,3)
  | 36 => (2,3,20)
  | 37 => (0,3049,0)
  | 38 => (1,1,8)
  | 39 => (3,4,27)
  | 40 => (0,2976,0)
  | 41 => (0,4202,29412)
  | 42 => (1,0,5)
  | 43 => (1,0,8)
  | 44 => (1,4,8)
  | 45 => (2,3,7)
  | 46 => (2,3,16)
  | 47 => (2,3,18)
  | 48 => (2,5,0)
  | 49 => (2,7,0)
  | 50 => (4,5,32)
  | 51 => (4274,4274,0)
  | 52 => (4630,4630,0)
  | _ => (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x10620a30e412,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xc,0x0,0⟩,
  ⟨[4],0xc51c92cd,0x2082000000000000000000000000000000000000000004082082000000000000000000000000000000000000002082082082000000000000000000000000000000000002082082082082000000000000000000000000000000002082082082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x10c520b34f,0x200000000000000000000000000000000000000000000208200000000000000000000000000000000000000000408208200000000000000000000000000000000000024410208208200000000000000000000000000000000b2c208208208208200000000000000000000000000000b2c2082082082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x8418a34f,0x8200000000000000000000000000000000000000000008208200000000000000000000000000000000000000010208208200000000000000000000000000000000024910408208208200000000000000000000000000000b249082082082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x4314930e,0x20000000000000000000000000000000000000000000020820000000000000000000000000000000000000000020820820000000000000000000000000000000000218440820820820000000000000000000000000000002491c4102082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x21072ce,0x8200000000000000000000000000000000000000000008208200000000000000000000000000000000000002e0820820820000000000000000000000000000000071c7102082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0xc628d,0x20820000000000000000000000000000000000000006420820820000000000000000000000000000000001c71c2082082082000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x4424d,0x200000000000000000000000000000000000000000008208200000000000000000000000000000000003290d082082082000000000000000000000000000008000000000000000000,0⟩,
  ⟨[11],0x320d,0x20820000000000000000000000000000000000009cd342082082000000000000000000000000000008200000000000000000,0⟩,
  ⟨[12],0x21cc,0x8200000000000000000000000000000000000001c34d082082000000000000000000000000000000208000000000000000,0⟩,
  ⟨[13],0x11cc,0x200000000000000000000000000000000000001c34d342082000000000000000000000000000000208000000000000000,0⟩,
  ⟨[14],0x7,0x0,0⟩,
  ⟨[15],0x7,0x0,0⟩,
  ⟨[16],0x6,0x0,0⟩]

def gateData1 : Array RowGate := #[
  ⟨[17],0x6,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[27],0x1,0x0,0⟩,
  ⟨[28],0x1,0x0,0⟩,
  ⟨[29],0x1,0x0,0⟩,
  ⟨[30],0x1,0x0,0⟩,
  ⟨[31],0x1,0x0,0⟩,
  ⟨[32],0x1,0x0,0⟩,
  ⟨[33],0x1,0x0,0⟩,
  ⟨[34],0x1,0x0,0⟩,
  ⟨[50],0x1,0x0,0⟩,
  ⟨[8,7],0x2149,0x30200000000000000000000000000000000000000000c104082000000000000000000000000000000000001040000000000,6⟩,
  ⟨[8,8],0x1148,0x1800000000000000000000000000000000000000001d544102000000000000000000000000000000000000181000000000,7⟩,
  ⟨[8,9],0x108,0x75d402000000000000000000000000000000000000c114534d3145,8⟩,
  ⟨[8,11],0x86,0x547000000000000000000000000000000000000000181040000,10⟩]

def gateData2 : Array RowGate := #[
  ⟨[9,6],0x1149,0x2000000000000000000000000000000000000000012104082000000000000000000000000000000000001040000000000,5⟩,
  ⟨[9,7],0x108,0x304082000000000000000000000000000000000000041000000000,6⟩,
  ⟨[9,8],0xc7,0xc102000000000000000000000000000000000000001040000000,7⟩,
  ⟨[9,9],0xc7,0x15302000000000000000000000000000000000000006041000000,8⟩,
  ⟨[9,13],0x45,0x7000000000000000000000000000000000000000006186000,12⟩,
  ⟨[10,5],0x1149,0x2000000000000000000000000000000000000000012484082000000000000000000000000000000000023000000000000,4⟩,
  ⟨[10,6],0x108,0x484082000000000000000000000000000000000000040000000000,5⟩,
  ⟨[10,7],0x6,0x0,6⟩,
  ⟨[10,8],0x6,0x40000000,7⟩,
  ⟨[10,9],0x5,0x1000000,8⟩,
  ⟨[10,10],0x86,0xb18000000000000000000000000000000000000000c46040000,9⟩,
  ⟨[10,11],0x46,0x180000000000000000000000000000000000000005cf453385,10⟩,
  ⟨[10,12],0x45,0x180000000000000000000000000000000000000000173d1385,11⟩,
  ⟨[10,13],0x45,0x180000000000000000000000000000000000000000175cf385,12⟩,
  ⟨[11,5],0x108,0x48d082000000000000000000000000000000000000000000000000,4⟩,
  ⟨[11,6],0x108,0x792102000000000000000000000000000000000000040000000000,5⟩]

def gateData3 : Array RowGate := #[
  ⟨[11,7],0xc7,0x1e342000000000000000000000000000000000000001000000000,6⟩,
  ⟨[11,8],0x5,0x0,7⟩,
  ⟨[11,9],0x5,0x1000000,8⟩,
  ⟨[11,10],0x45,0x22000000000000000000000000000000000000000006040000,9⟩,
  ⟨[11,11],0x45,0x2b000000000000000000000000000000000000000017181000,10⟩,
  ⟨[12,5],0x6,0x0,4⟩,
  ⟨[12,6],0x6,0x0,5⟩,
  ⟨[12,7],0x5,0x0,6⟩,
  ⟨[12,8],0x5,0x1000000,7⟩,
  ⟨[12,9],0x5,0x1040000,8⟩,
  ⟨[12,10],0x4,0x41000,9⟩,
  ⟨[12,11],0x1,0x0,10⟩,
  ⟨[12,12],0x1,0x0,11⟩,
  ⟨[13,4],0x6,0x0,3⟩,
  ⟨[13,5],0x6,0x0,4⟩,
  ⟨[13,6],0x5,0x0,5⟩]

def gateData4 : Array RowGate := #[
  ⟨[13,7],0x5,0x0,6⟩,
  ⟨[13,8],0x5,0x1000000,7⟩,
  ⟨[13,9],0x4,0x40000,8⟩,
  ⟨[13,10],0x1,0x0,9⟩,
  ⟨[13,11],0x1,0x0,10⟩,
  ⟨[13,12],0x1,0x0,11⟩,
  ⟨[13,13],0x3,0x6000,12⟩,
  ⟨[14,4],0x6,0x0,3⟩,
  ⟨[14,5],0x5,0x0,4⟩,
  ⟨[14,6],0x5,0x0,5⟩,
  ⟨[14,7],0x1,0x0,6⟩,
  ⟨[14,8],0x4,0x40000,7⟩,
  ⟨[14,9],0x1,0x0,8⟩,
  ⟨[14,10],0x4,0x181000,9⟩,
  ⟨[14,11],0x1,0x0,10⟩,
  ⟨[14,12],0x3,0x6000,11⟩]

def gateData5 : Array RowGate := #[
  ⟨[14,13],0x1,0x0,12⟩,
  ⟨[14,14],0x1,0x0,13⟩,
  ⟨[15,4],0x5,0x0,3⟩,
  ⟨[15,5],0x5,0x0,4⟩,
  ⟨[15,6],0x1,0x0,5⟩,
  ⟨[15,7],0x4,0x0,6⟩,
  ⟨[15,8],0x1,0x0,7⟩,
  ⟨[15,9],0x4,0x41000,8⟩,
  ⟨[15,10],0x1,0x0,9⟩,
  ⟨[15,11],0x3,0x6000,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,34],0x1,0x0,26⟩,
  ⟨[17,17],0x1,0x0,16⟩]

def gateData6 : Array RowGate := #[
  ⟨[17,33],0x1,0x0,25⟩,
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
  ⟨[18,32],0x1,0x0,24⟩,
  ⟨[19,12],0x1,0x0,11⟩,
  ⟨[19,13],0x1,0x0,12⟩,
  ⟨[19,14],0x1,0x0,13⟩,
  ⟨[19,15],0x1,0x0,14⟩,
  ⟨[19,31],0x1,0x0,23⟩,
  ⟨[20,10],0x1,0x0,9⟩,
  ⟨[20,11],0x1,0x0,10⟩,
  ⟨[20,12],0x1,0x0,11⟩,
  ⟨[20,13],0x1,0x0,12⟩,
  ⟨[20,14],0x1,0x0,13⟩,
  ⟨[20,30],0x1,0x0,22⟩]

def gateData7 : Array RowGate := #[
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[21,11],0x1,0x0,10⟩,
  ⟨[21,12],0x1,0x0,11⟩,
  ⟨[21,13],0x1,0x0,12⟩,
  ⟨[21,29],0x1,0x0,21⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[22,9],0x1,0x0,8⟩,
  ⟨[22,10],0x1,0x0,9⟩,
  ⟨[22,11],0x1,0x0,10⟩,
  ⟨[22,12],0x1,0x0,11⟩,
  ⟨[22,28],0x1,0x0,20⟩,
  ⟨[23,4],0x1,0x0,3⟩]

def gateData8 : Array RowGate := #[
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[23,7],0x1,0x0,6⟩,
  ⟨[23,8],0x1,0x0,7⟩,
  ⟨[23,9],0x1,0x0,8⟩,
  ⟨[23,10],0x1,0x0,9⟩,
  ⟨[23,11],0x1,0x0,10⟩,
  ⟨[23,27],0x1,0x0,19⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[24,5],0x1,0x0,4⟩,
  ⟨[24,6],0x1,0x0,5⟩,
  ⟨[24,7],0x1,0x0,6⟩,
  ⟨[24,8],0x1,0x0,7⟩,
  ⟨[24,9],0x1,0x0,8⟩,
  ⟨[24,10],0x1,0x0,9⟩]

def gateData9 : Array RowGate := #[
  ⟨[24,26],0x1,0x0,18⟩,
  ⟨[25,3],0x1,0x0,2⟩,
  ⟨[25,4],0x1,0x0,3⟩,
  ⟨[25,5],0x1,0x0,4⟩,
  ⟨[25,6],0x1,0x0,5⟩,
  ⟨[25,7],0x1,0x0,6⟩,
  ⟨[25,8],0x1,0x0,7⟩,
  ⟨[25,9],0x1,0x0,8⟩,
  ⟨[25,25],0x1,0x0,17⟩,
  ⟨[26,3],0x1,0x0,2⟩,
  ⟨[26,4],0x1,0x0,3⟩,
  ⟨[26,5],0x1,0x0,4⟩,
  ⟨[26,6],0x1,0x0,5⟩,
  ⟨[26,7],0x1,0x0,6⟩,
  ⟨[26,8],0x1,0x0,7⟩,
  ⟨[27,3],0x1,0x0,2⟩]

def gateData10 : Array RowGate := #[
  ⟨[27,4],0x1,0x0,3⟩,
  ⟨[27,5],0x1,0x0,4⟩,
  ⟨[27,6],0x1,0x0,5⟩,
  ⟨[27,7],0x1,0x0,6⟩,
  ⟨[28,3],0x1,0x0,2⟩,
  ⟨[28,4],0x1,0x0,3⟩,
  ⟨[28,5],0x1,0x0,4⟩,
  ⟨[28,6],0x1,0x0,5⟩,
  ⟨[29,3],0x1,0x0,2⟩,
  ⟨[29,4],0x1,0x0,3⟩,
  ⟨[29,5],0x1,0x0,4⟩,
  ⟨[30,3],0x1,0x0,2⟩,
  ⟨[30,4],0x1,0x0,3⟩,
  ⟨[35,15],0x1,0x0,14⟩,
  ⟨[36,14],0x1,0x0,13⟩,
  ⟨[37,13],0x1,0x0,12⟩]

def gateData11 : Array RowGate := #[
  ⟨[38,12],0x1,0x0,11⟩,
  ⟨[39,11],0x1,0x0,10⟩,
  ⟨[40,10],0x1,0x0,9⟩,
  ⟨[41,9],0x1,0x0,8⟩,
  ⟨[42,8],0x1,0x0,7⟩,
  ⟨[43,7],0x1,0x0,6⟩,
  ⟨[44,6],0x1,0x0,5⟩,
  ⟨[45,5],0x1,0x0,4⟩,
  ⟨[46,4],0x1,0x0,3⟩,
  ⟨[47,3],0x1,0x0,2⟩,
  ⟨[48,2],0x1,0x0,1⟩,
  ⟨[8,8,7],0x45,0x9000000000000000000000000000000000000000006041000,28⟩,
  ⟨[8,8,8],0x44,0x2a000000000000000000000000000000000000000000186000,29⟩,
  ⟨[9,8,7],0x4,0x181000,28⟩,
  ⟨[9,8,8],0x3,0x6000,29⟩,
  ⟨[9,8,9],0x4,0x3cf44e,30⟩]

def gateData12 : Array RowGate := #[
  ⟨[9,9,6],0x4,0x181000,32⟩,
  ⟨[9,9,7],0x3,0x6000,33⟩,
  ⟨[9,9,8],0x3,0x6040,34⟩,
  ⟨[9,9,9],0x3,0x6000,35⟩,
  ⟨[9,11,10],0x2,0x180,51⟩,
  ⟨[10,8,7],0x1,0x0,28⟩,
  ⟨[10,8,8],0x3,0x6000,29⟩,
  ⟨[10,9,6],0x1,0x0,32⟩,
  ⟨[10,9,7],0x3,0x6000,33⟩,
  ⟨[10,9,8],0x1,0x0,34⟩,
  ⟨[10,9,9],0x3,0x6040,35⟩,
  ⟨[10,9,13],0x2,0x180,36⟩,
  ⟨[10,10,5],0x1,0x0,37⟩,
  ⟨[10,10,6],0x3,0x6000,38⟩,
  ⟨[10,10,7],0x1,0x0,39⟩,
  ⟨[10,10,8],0x1,0x0,40⟩]

def gateData13 : Array RowGate := #[
  ⟨[10,10,9],0x1,0x0,41⟩,
  ⟨[10,10,10],0x2,0x3c0,42⟩,
  ⟨[10,10,11],0x2,0x5ce,43⟩,
  ⟨[10,10,12],0x2,0x3ce,44⟩,
  ⟨[10,10,13],0x2,0x3ce,45⟩,
  ⟨[10,11,7],0x3,0x6040,48⟩,
  ⟨[10,11,11],0x2,0x3ce,52⟩,
  ⟨[11,8,7],0x3,0x6000,28⟩,
  ⟨[11,8,8],0x1,0x0,29⟩,
  ⟨[11,8,11],0x2,0x180,31⟩,
  ⟨[11,9,6],0x3,0x6000,32⟩,
  ⟨[11,9,7],0x1,0x0,33⟩,
  ⟨[11,9,8],0x1,0x0,34⟩,
  ⟨[11,9,9],0x1,0x0,35⟩,
  ⟨[11,10,5],0x3,0x6000,37⟩,
  ⟨[11,10,6],0x1,0x0,38⟩]

def gateData14 : Array RowGate := #[
  ⟨[11,10,7],0x1,0x0,39⟩,
  ⟨[11,10,8],0x1,0x0,40⟩,
  ⟨[11,10,9],0x1,0x0,41⟩,
  ⟨[11,10,10],0x1,0x0,42⟩,
  ⟨[11,11,5],0x1,0x0,46⟩,
  ⟨[11,11,6],0x3,0x6000,47⟩,
  ⟨[11,11,7],0x1,0x0,48⟩,
  ⟨[11,11,8],0x1,0x0,49⟩,
  ⟨[11,11,9],0x1,0x0,50⟩,
  ⟨[11,11,10],0x1,0x0,51⟩,
  ⟨[11,11,11],0x1,0x0,52⟩,
  ⟨[12,8,7],0x1,0x0,28⟩,
  ⟨[12,8,8],0x3,0x6040,29⟩,
  ⟨[12,9,6],0x1,0x0,32⟩,
  ⟨[12,9,7],0x3,0x6040,33⟩,
  ⟨[12,9,8],0x1,0x0,34⟩]

def gateData15 : Array RowGate := #[
  ⟨[12,9,9],0x1,0x0,35⟩,
  ⟨[12,10,5],0x1,0x0,37⟩,
  ⟨[12,10,6],0x3,0x6040,38⟩,
  ⟨[12,10,7],0x1,0x0,39⟩,
  ⟨[12,10,8],0x1,0x0,40⟩,
  ⟨[12,10,9],0x1,0x0,41⟩,
  ⟨[12,10,10],0x1,0x0,42⟩,
  ⟨[12,11,5],0x3,0x6040,46⟩,
  ⟨[12,11,6],0x1,0x0,47⟩,
  ⟨[12,11,7],0x1,0x0,48⟩,
  ⟨[12,11,8],0x1,0x0,49⟩,
  ⟨[12,11,9],0x1,0x0,50⟩,
  ⟨[12,11,10],0x1,0x0,51⟩,
  ⟨[12,11,11],0x1,0x0,52⟩,
  ⟨[12,12,5],0x1,0x0,53⟩,
  ⟨[12,12,6],0x1,0x0,54⟩]

def gateData16 : Array RowGate := #[
  ⟨[12,12,7],0x1,0x0,55⟩,
  ⟨[12,12,8],0x1,0x0,56⟩,
  ⟨[12,12,9],0x1,0x0,57⟩,
  ⟨[12,12,10],0x1,0x0,58⟩,
  ⟨[12,13,13],0x1,0x0,70⟩,
  ⟨[12,14,12],0x1,0x0,79⟩,
  ⟨[12,15,11],0x1,0x0,89⟩,
  ⟨[13,8,7],0x3,0x6000,28⟩,
  ⟨[13,8,8],0x3,0x6040,29⟩,
  ⟨[13,9,6],0x1,0x0,32⟩,
  ⟨[13,9,7],0x3,0x6040,33⟩,
  ⟨[13,9,8],0x1,0x0,34⟩,
  ⟨[13,9,9],0x1,0x0,35⟩,
  ⟨[13,10,5],0x3,0x6000,37⟩,
  ⟨[13,10,6],0x3,0x6040,38⟩,
  ⟨[13,10,7],0x1,0x0,39⟩]

def gateData17 : Array RowGate := #[
  ⟨[13,10,8],0x1,0x0,40⟩,
  ⟨[13,10,9],0x1,0x0,41⟩,
  ⟨[13,10,10],0x1,0x0,42⟩,
  ⟨[13,11,5],0x1,0x0,46⟩,
  ⟨[13,11,6],0x1,0x0,47⟩,
  ⟨[13,11,7],0x1,0x0,48⟩,
  ⟨[13,11,8],0x1,0x0,49⟩,
  ⟨[13,11,9],0x1,0x0,50⟩,
  ⟨[13,11,10],0x1,0x0,51⟩,
  ⟨[13,12,5],0x1,0x0,53⟩,
  ⟨[13,12,6],0x1,0x0,54⟩,
  ⟨[13,12,7],0x1,0x0,55⟩,
  ⟨[13,12,8],0x1,0x0,56⟩,
  ⟨[13,12,9],0x1,0x0,57⟩,
  ⟨[13,13,4],0x1,0x0,61⟩,
  ⟨[13,13,5],0x1,0x0,62⟩]

def gateData18 : Array RowGate := #[
  ⟨[13,13,6],0x1,0x0,63⟩,
  ⟨[13,13,7],0x1,0x0,64⟩,
  ⟨[13,13,8],0x1,0x0,65⟩,
  ⟨[13,13,13],0x1,0x0,70⟩,
  ⟨[13,14,10],0x1,0x0,77⟩,
  ⟨[13,14,12],0x1,0x0,79⟩,
  ⟨[13,15,9],0x1,0x0,87⟩,
  ⟨[13,15,11],0x1,0x0,89⟩,
  ⟨[14,8,7],0x1,0x0,28⟩,
  ⟨[14,8,8],0x2,0x40,29⟩,
  ⟨[14,9,6],0x1,0x0,32⟩,
  ⟨[14,9,7],0x2,0x40,33⟩,
  ⟨[14,9,8],0x1,0x0,34⟩,
  ⟨[14,9,9],0x1,0x0,35⟩,
  ⟨[14,10,5],0x1,0x0,37⟩,
  ⟨[14,10,6],0x1,0x0,38⟩]

def gateData19 : Array RowGate := #[
  ⟨[14,10,7],0x1,0x0,39⟩,
  ⟨[14,10,8],0x1,0x0,40⟩,
  ⟨[14,10,9],0x1,0x0,41⟩,
  ⟨[14,10,10],0x1,0x0,42⟩,
  ⟨[14,11,5],0x1,0x0,46⟩,
  ⟨[14,11,6],0x1,0x0,47⟩,
  ⟨[14,11,7],0x1,0x0,48⟩,
  ⟨[14,11,8],0x1,0x0,49⟩,
  ⟨[14,11,9],0x1,0x0,50⟩,
  ⟨[14,11,11],0x1,0x0,52⟩,
  ⟨[14,12,5],0x1,0x0,53⟩,
  ⟨[14,12,6],0x1,0x0,54⟩,
  ⟨[14,12,7],0x1,0x0,55⟩,
  ⟨[14,12,8],0x1,0x0,56⟩,
  ⟨[14,12,10],0x1,0x0,58⟩,
  ⟨[14,13,4],0x1,0x0,61⟩]

def gateData20 : Array RowGate := #[
  ⟨[14,13,5],0x1,0x0,62⟩,
  ⟨[14,13,6],0x1,0x0,63⟩,
  ⟨[14,13,7],0x1,0x0,64⟩,
  ⟨[14,13,9],0x1,0x0,66⟩,
  ⟨[14,14,4],0x1,0x0,71⟩,
  ⟨[14,14,5],0x1,0x0,72⟩,
  ⟨[14,14,6],0x1,0x0,73⟩,
  ⟨[14,14,8],0x1,0x0,75⟩,
  ⟨[14,15,7],0x1,0x0,85⟩,
  ⟨[15,8,7],0x3,0x6000,28⟩,
  ⟨[15,8,8],0x1,0x0,29⟩,
  ⟨[15,9,6],0x1,0x0,32⟩,
  ⟨[15,9,7],0x1,0x0,33⟩,
  ⟨[15,9,8],0x1,0x0,34⟩,
  ⟨[15,9,9],0x1,0x0,35⟩,
  ⟨[15,10,5],0x3,0x6000,37⟩]

def gateData21 : Array RowGate := #[
  ⟨[15,10,6],0x1,0x0,38⟩,
  ⟨[15,10,7],0x1,0x0,39⟩,
  ⟨[15,10,8],0x1,0x0,40⟩,
  ⟨[15,10,9],0x1,0x0,41⟩,
  ⟨[15,10,10],0x1,0x0,42⟩,
  ⟨[15,11,5],0x1,0x0,46⟩,
  ⟨[15,11,6],0x1,0x0,47⟩,
  ⟨[15,11,7],0x1,0x0,48⟩,
  ⟨[15,11,8],0x1,0x0,49⟩,
  ⟨[15,12,5],0x1,0x0,53⟩,
  ⟨[15,12,6],0x1,0x0,54⟩,
  ⟨[15,12,7],0x1,0x0,55⟩,
  ⟨[15,12,8],0x1,0x0,56⟩,
  ⟨[15,12,9],0x1,0x0,57⟩,
  ⟨[15,12,10],0x1,0x0,58⟩,
  ⟨[15,13,4],0x1,0x0,61⟩]

def gateData22 : Array RowGate := #[
  ⟨[15,13,5],0x1,0x0,62⟩,
  ⟨[15,13,6],0x1,0x0,63⟩,
  ⟨[15,14,4],0x1,0x0,71⟩,
  ⟨[15,14,5],0x1,0x0,72⟩,
  ⟨[15,14,6],0x1,0x0,73⟩,
  ⟨[15,14,8],0x1,0x0,75⟩,
  ⟨[15,14,10],0x1,0x0,77⟩,
  ⟨[15,15,4],0x1,0x0,82⟩,
  ⟨[15,15,5],0x1,0x0,83⟩,
  ⟨[15,15,7],0x1,0x0,85⟩,
  ⟨[15,15,9],0x1,0x0,87⟩,
  ⟨[16,9,9],0x1,0x0,35⟩,
  ⟨[16,10,8],0x1,0x0,40⟩,
  ⟨[16,11,7],0x1,0x0,48⟩,
  ⟨[16,12,6],0x1,0x0,54⟩,
  ⟨[16,13,5],0x1,0x0,62⟩]

def gateData23 : Array RowGate := #[
  ⟨[16,14,4],0x1,0x0,71⟩,
  ⟨[16,17,17],0x1,0x0,95⟩,
  ⟨[16,18,16],0x1,0x0,99⟩,
  ⟨[16,19,15],0x1,0x0,104⟩,
  ⟨[16,20,14],0x1,0x0,110⟩,
  ⟨[16,21,13],0x1,0x0,117⟩,
  ⟨[16,22,12],0x1,0x0,125⟩,
  ⟨[16,23,11],0x1,0x0,134⟩,
  ⟨[16,24,10],0x1,0x0,143⟩,
  ⟨[16,25,9],0x1,0x0,151⟩,
  ⟨[16,26,8],0x1,0x0,158⟩,
  ⟨[16,27,7],0x1,0x0,163⟩,
  ⟨[16,28,6],0x1,0x0,167⟩,
  ⟨[16,29,5],0x1,0x0,170⟩,
  ⟨[16,30,4],0x1,0x0,172⟩,
  ⟨[17,8,8],0x1,0x0,29⟩]

def gateData24 : Array RowGate := #[
  ⟨[17,9,7],0x1,0x0,33⟩,
  ⟨[17,9,8],0x1,0x0,34⟩,
  ⟨[17,10,6],0x1,0x0,38⟩,
  ⟨[17,10,7],0x1,0x0,39⟩,
  ⟨[17,11,5],0x1,0x0,46⟩,
  ⟨[17,11,6],0x1,0x0,47⟩,
  ⟨[17,12,5],0x1,0x0,53⟩,
  ⟨[17,13,4],0x1,0x0,61⟩,
  ⟨[17,18,15],0x1,0x0,98⟩,
  ⟨[17,19,14],0x1,0x0,103⟩,
  ⟨[17,20,13],0x1,0x0,109⟩,
  ⟨[17,21,12],0x1,0x0,116⟩,
  ⟨[17,22,11],0x1,0x0,124⟩,
  ⟨[17,23,10],0x1,0x0,133⟩,
  ⟨[17,24,9],0x1,0x0,142⟩,
  ⟨[17,25,8],0x1,0x0,150⟩]

def gateData25 : Array RowGate := #[
  ⟨[17,26,7],0x1,0x0,157⟩,
  ⟨[17,27,6],0x1,0x0,162⟩,
  ⟨[17,28,5],0x1,0x0,166⟩,
  ⟨[17,29,4],0x1,0x0,169⟩,
  ⟨[17,30,3],0x1,0x0,171⟩,
  ⟨[18,8,7],0x1,0x0,28⟩,
  ⟨[18,8,8],0x1,0x0,29⟩,
  ⟨[18,9,6],0x1,0x0,32⟩,
  ⟨[18,9,7],0x1,0x0,33⟩,
  ⟨[18,10,5],0x1,0x0,37⟩,
  ⟨[18,10,6],0x1,0x0,38⟩,
  ⟨[18,11,5],0x1,0x0,46⟩,
  ⟨[18,18,14],0x1,0x0,97⟩,
  ⟨[18,19,13],0x1,0x0,102⟩,
  ⟨[18,20,12],0x1,0x0,108⟩,
  ⟨[18,21,11],0x1,0x0,115⟩]

def gateData26 : Array RowGate := #[
  ⟨[18,22,10],0x1,0x0,123⟩,
  ⟨[18,23,9],0x1,0x0,132⟩,
  ⟨[18,24,8],0x1,0x0,141⟩,
  ⟨[18,25,7],0x1,0x0,149⟩,
  ⟨[18,26,6],0x1,0x0,156⟩,
  ⟨[18,27,5],0x1,0x0,161⟩,
  ⟨[18,28,4],0x1,0x0,165⟩,
  ⟨[18,29,3],0x1,0x0,168⟩,
  ⟨[19,8,7],0x1,0x0,28⟩,
  ⟨[19,9,6],0x1,0x0,32⟩,
  ⟨[19,10,5],0x1,0x0,37⟩,
  ⟨[19,19,12],0x1,0x0,101⟩,
  ⟨[19,20,11],0x1,0x0,107⟩,
  ⟨[19,21,10],0x1,0x0,114⟩,
  ⟨[19,22,9],0x1,0x0,122⟩,
  ⟨[19,23,8],0x1,0x0,131⟩]

def gateData27 : Array RowGate := #[
  ⟨[19,24,7],0x1,0x0,140⟩,
  ⟨[19,25,6],0x1,0x0,148⟩,
  ⟨[19,26,5],0x1,0x0,155⟩,
  ⟨[19,27,4],0x1,0x0,160⟩,
  ⟨[19,28,3],0x1,0x0,164⟩,
  ⟨[20,15,15],0x1,0x0,93⟩,
  ⟨[20,20,10],0x1,0x0,106⟩,
  ⟨[20,21,9],0x1,0x0,113⟩,
  ⟨[20,22,8],0x1,0x0,121⟩,
  ⟨[20,23,7],0x1,0x0,130⟩,
  ⟨[20,24,6],0x1,0x0,139⟩,
  ⟨[20,25,5],0x1,0x0,147⟩,
  ⟨[20,26,4],0x1,0x0,154⟩,
  ⟨[20,27,3],0x1,0x0,159⟩,
  ⟨[21,15,14],0x1,0x0,92⟩,
  ⟨[21,21,8],0x1,0x0,112⟩]

def gateData28 : Array RowGate := #[
  ⟨[21,22,7],0x1,0x0,120⟩,
  ⟨[21,23,6],0x1,0x0,129⟩,
  ⟨[21,24,5],0x1,0x0,138⟩,
  ⟨[21,25,4],0x1,0x0,146⟩,
  ⟨[21,26,3],0x1,0x0,153⟩,
  ⟨[22,14,14],0x1,0x0,81⟩,
  ⟨[22,15,13],0x1,0x0,91⟩,
  ⟨[22,22,6],0x1,0x0,119⟩,
  ⟨[22,23,5],0x1,0x0,128⟩,
  ⟨[22,24,4],0x1,0x0,137⟩,
  ⟨[22,25,3],0x1,0x0,145⟩,
  ⟨[23,14,13],0x1,0x0,80⟩,
  ⟨[23,15,12],0x1,0x0,90⟩,
  ⟨[23,23,4],0x1,0x0,127⟩,
  ⟨[23,24,3],0x1,0x0,136⟩,
  ⟨[24,13,13],0x1,0x0,70⟩]

def gateData29 : Array RowGate := #[
  ⟨[24,14,12],0x1,0x0,79⟩,
  ⟨[24,15,11],0x1,0x0,89⟩,
  ⟨[25,13,12],0x1,0x0,69⟩,
  ⟨[25,14,11],0x1,0x0,78⟩,
  ⟨[25,15,10],0x1,0x0,88⟩,
  ⟨[26,12,12],0x1,0x0,60⟩,
  ⟨[26,13,11],0x1,0x0,68⟩,
  ⟨[26,14,10],0x1,0x0,77⟩,
  ⟨[26,15,9],0x1,0x0,87⟩,
  ⟨[27,12,11],0x1,0x0,59⟩,
  ⟨[27,13,10],0x1,0x0,67⟩,
  ⟨[27,14,9],0x1,0x0,76⟩,
  ⟨[27,15,8],0x1,0x0,86⟩,
  ⟨[28,11,11],0x1,0x0,52⟩,
  ⟨[28,12,10],0x1,0x0,58⟩,
  ⟨[28,13,9],0x1,0x0,66⟩]

def gateData30 : Array RowGate := #[
  ⟨[28,14,8],0x1,0x0,75⟩,
  ⟨[28,15,7],0x1,0x0,85⟩,
  ⟨[29,11,10],0x1,0x0,51⟩,
  ⟨[29,12,9],0x1,0x0,57⟩,
  ⟨[29,13,8],0x1,0x0,65⟩,
  ⟨[29,14,7],0x1,0x0,74⟩,
  ⟨[29,15,6],0x1,0x0,84⟩,
  ⟨[30,10,10],0x1,0x0,42⟩,
  ⟨[30,11,9],0x1,0x0,50⟩,
  ⟨[30,12,8],0x1,0x0,56⟩,
  ⟨[30,13,7],0x1,0x0,64⟩,
  ⟨[30,14,6],0x1,0x0,73⟩,
  ⟨[30,15,5],0x1,0x0,83⟩,
  ⟨[31,10,9],0x1,0x0,41⟩,
  ⟨[31,11,8],0x1,0x0,49⟩,
  ⟨[31,12,7],0x1,0x0,55⟩]

def gateData31 : Array RowGate := #[
  ⟨[31,13,6],0x1,0x0,63⟩,
  ⟨[31,14,5],0x1,0x0,72⟩,
  ⟨[31,15,4],0x1,0x0,82⟩,
  ⟨[32,9,9],0x1,0x0,35⟩,
  ⟨[32,10,8],0x1,0x0,40⟩,
  ⟨[32,11,7],0x1,0x0,48⟩,
  ⟨[32,12,6],0x1,0x0,54⟩,
  ⟨[32,13,5],0x1,0x0,62⟩,
  ⟨[32,14,4],0x1,0x0,71⟩,
  ⟨[33,9,8],0x1,0x0,34⟩,
  ⟨[33,10,7],0x1,0x0,39⟩,
  ⟨[33,11,6],0x1,0x0,47⟩,
  ⟨[33,12,5],0x1,0x0,53⟩,
  ⟨[33,13,4],0x1,0x0,61⟩,
  ⟨[34,8,8],0x1,0x0,29⟩,
  ⟨[34,9,7],0x1,0x0,33⟩]

def gateData32 : Array RowGate := #[
  ⟨[34,10,6],0x1,0x0,38⟩,
  ⟨[34,11,5],0x1,0x0,46⟩,
  ⟨[35,8,7],0x1,0x0,28⟩,
  ⟨[35,9,6],0x1,0x0,32⟩,
  ⟨[35,10,5],0x1,0x0,37⟩,
  ⟨[8,8,8,7],0x2,0x180,187⟩,
  ⟨[8,8,8,8],0x2,0x440,188⟩,
  ⟨[8,9,8,9],0x2,0x3ce,191⟩,
  ⟨[9,8,8,7],0x2,0x180,187⟩,
  ⟨[9,8,8,8],0x1,0x0,188⟩,
  ⟨[9,9,8,7],0x1,0x0,189⟩,
  ⟨[9,9,8,8],0x1,0x0,190⟩,
  ⟨[9,9,9,6],0x1,0x0,192⟩,
  ⟨[9,9,9,7],0x1,0x0,193⟩,
  ⟨[9,9,9,8],0x1,0x0,194⟩,
  ⟨[9,9,9,9],0x1,0x0,195⟩]

def gateData33 : Array RowGate := #[
  ⟨[10,8,8,7],0x1,0x0,187⟩,
  ⟨[10,8,8,8],0x1,0x0,188⟩,
  ⟨[10,9,8,7],0x1,0x0,189⟩,
  ⟨[10,9,9,6],0x1,0x0,192⟩,
  ⟨[10,9,9,8],0x1,0x0,194⟩,
  ⟨[10,10,8,8],0x1,0x0,198⟩,
  ⟨[10,10,9,7],0x1,0x0,200⟩,
  ⟨[10,10,9,13],0x1,0x0,203⟩,
  ⟨[10,10,10,6],0x1,0x0,205⟩,
  ⟨[10,10,10,11],0x1,0xe,210⟩,
  ⟨[10,10,10,12],0x1,0xe,211⟩,
  ⟨[10,10,10,13],0x1,0xe,212⟩,
  ⟨[10,10,11,11],0x1,0xe,214⟩,
  ⟨[10,15,8,7],0x1,0x0,329⟩,
  ⟨[10,15,10,5],0x1,0x0,335⟩,
  ⟨[11,8,8,7],0x1,0x0,187⟩]

def gateData34 : Array RowGate := #[
  ⟨[11,10,9,9],0x1,0x0,202⟩,
  ⟨[11,10,11,7],0x1,0x0,213⟩,
  ⟨[11,11,8,11],0x1,0x0,217⟩,
  ⟨[11,11,11,6],0x1,0x0,229⟩,
  ⟨[11,12,8,8],0x1,0x0,236⟩,
  ⟨[11,12,9,7],0x1,0x0,238⟩,
  ⟨[11,12,10,6],0x1,0x0,242⟩,
  ⟨[11,12,11,5],0x1,0x0,247⟩,
  ⟨[11,13,13,13],0x1,0x0,291⟩,
  ⟨[11,13,14,12],0x1,0x0,293⟩,
  ⟨[11,13,15,11],0x1,0x0,295⟩,
  ⟨[11,14,8,8],0x1,0x0,297⟩,
  ⟨[11,14,9,7],0x1,0x0,299⟩,
  ⟨[11,15,14,10],0x1,0x0,358⟩,
  ⟨[11,15,15,9],0x1,0x0,362⟩,
  ⟨[12,9,9,8],0x1,0x0,194⟩]

def gateData35 : Array RowGate := #[
  ⟨[12,9,9,9],0x1,0x0,195⟩,
  ⟨[12,9,11,10],0x1,0x0,196⟩,
  ⟨[12,10,8,8],0x1,0x0,198⟩,
  ⟨[12,10,9,7],0x1,0x0,200⟩,
  ⟨[12,10,9,9],0x1,0x0,202⟩,
  ⟨[12,10,10,6],0x1,0x0,205⟩,
  ⟨[12,10,11,7],0x1,0x0,213⟩,
  ⟨[12,11,8,7],0x1,0x0,215⟩,
  ⟨[12,11,9,6],0x1,0x0,218⟩,
  ⟨[12,11,10,5],0x1,0x0,222⟩,
  ⟨[12,12,13,13],0x1,0x0,260⟩,
  ⟨[12,12,14,12],0x1,0x0,261⟩,
  ⟨[12,12,15,11],0x1,0x0,262⟩,
  ⟨[12,13,8,7],0x1,0x0,263⟩,
  ⟨[12,13,8,8],0x1,0x0,264⟩,
  ⟨[12,13,9,7],0x1,0x0,266⟩]

def gateData36 : Array RowGate := #[
  ⟨[12,13,10,5],0x1,0x0,269⟩,
  ⟨[12,13,10,6],0x1,0x0,270⟩,
  ⟨[13,8,8,8],0x1,0x0,188⟩,
  ⟨[13,9,8,7],0x1,0x0,189⟩,
  ⟨[13,9,9,6],0x1,0x0,192⟩,
  ⟨[13,9,9,8],0x1,0x0,194⟩,
  ⟨[13,9,9,9],0x1,0x0,195⟩,
  ⟨[13,10,8,8],0x1,0x0,198⟩,
  ⟨[13,10,9,7],0x1,0x0,200⟩,
  ⟨[13,10,10,6],0x1,0x0,205⟩,
  ⟨[13,11,8,7],0x1,0x0,215⟩,
  ⟨[13,11,9,6],0x1,0x0,218⟩,
  ⟨[13,11,10,5],0x1,0x0,222⟩,
  ⟨[13,13,14,10],0x1,0x0,292⟩,
  ⟨[13,13,15,9],0x1,0x0,294⟩,
  ⟨[13,15,12,10],0x1,0x0,350⟩]

def gateData37 : Array RowGate := #[
  ⟨[13,15,14,8],0x1,0x0,357⟩,
  ⟨[13,15,15,7],0x1,0x0,361⟩,
  ⟨[14,8,8,7],0x1,0x0,187⟩,
  ⟨[14,8,8,8],0x1,0x0,188⟩,
  ⟨[14,9,8,7],0x1,0x0,189⟩,
  ⟨[14,9,9,6],0x1,0x0,192⟩,
  ⟨[14,11,8,7],0x1,0x0,215⟩,
  ⟨[14,11,9,6],0x1,0x0,218⟩,
  ⟨[14,11,10,5],0x1,0x0,222⟩,
  ⟨[14,14,11,11],0x1,0x0,313⟩,
  ⟨[14,14,12,10],0x1,0x0,318⟩,
  ⟨[14,14,13,9],0x1,0x0,323⟩,
  ⟨[14,14,14,8],0x1,0x0,327⟩,
  ⟨[14,14,15,7],0x1,0x0,328⟩,
  ⟨[14,15,12,9],0x1,0x0,349⟩,
  ⟨[15,8,8,7],0x1,0x0,187⟩]

def gateData38 : Array RowGate := #[
  ⟨[15,8,8,8],0x1,0x0,188⟩,
  ⟨[15,9,8,7],0x1,0x0,189⟩,
  ⟨[15,9,9,6],0x1,0x0,192⟩,
  ⟨[15,10,8,8],0x1,0x0,198⟩,
  ⟨[15,10,9,7],0x1,0x0,200⟩,
  ⟨[15,10,10,6],0x1,0x0,205⟩,
  ⟨[15,15,10,10],0x1,0x0,340⟩,
  ⟨[15,15,12,8],0x1,0x0,348⟩,
  ⟨[15,15,14,6],0x1,0x0,356⟩,
  ⟨[15,15,15,5],0x1,0x0,360⟩,
  ⟨[16,12,11,11],0x1,0x0,253⟩,
  ⟨[16,12,12,10],0x1,0x0,259⟩,
  ⟨[16,13,11,10],0x1,0x0,280⟩,
  ⟨[16,13,12,9],0x1,0x0,285⟩,
  ⟨[16,13,13,8],0x1,0x0,290⟩,
  ⟨[16,14,10,10],0x1,0x0,307⟩]

def gateData39 : Array RowGate := #[
  ⟨[16,14,11,9],0x1,0x0,312⟩,
  ⟨[16,14,12,8],0x1,0x0,317⟩,
  ⟨[16,14,13,7],0x1,0x0,322⟩,
  ⟨[16,14,14,6],0x1,0x0,326⟩,
  ⟨[16,15,10,9],0x1,0x0,339⟩,
  ⟨[16,15,11,8],0x1,0x0,344⟩,
  ⟨[16,15,12,7],0x1,0x0,347⟩,
  ⟨[16,15,13,6],0x1,0x0,353⟩,
  ⟨[16,15,14,5],0x1,0x0,355⟩,
  ⟨[16,15,15,4],0x1,0x0,359⟩,
  ⟨[16,16,9,9],0x1,0x0,363⟩,
  ⟨[16,16,10,8],0x1,0x0,364⟩,
  ⟨[16,16,11,7],0x1,0x0,365⟩,
  ⟨[16,16,12,6],0x1,0x0,366⟩,
  ⟨[16,16,13,5],0x1,0x0,367⟩,
  ⟨[16,16,14,4],0x1,0x0,368⟩]

def gateData40 : Array RowGate := #[
  ⟨[16,17,9,8],0x1,0x0,385⟩,
  ⟨[16,17,10,7],0x1,0x0,387⟩,
  ⟨[16,17,11,6],0x1,0x0,389⟩,
  ⟨[16,17,12,5],0x1,0x0,390⟩,
  ⟨[16,17,13,4],0x1,0x0,391⟩,
  ⟨[16,18,8,8],0x1,0x0,406⟩,
  ⟨[16,18,9,7],0x1,0x0,408⟩,
  ⟨[16,18,10,6],0x1,0x0,410⟩,
  ⟨[16,18,11,5],0x1,0x0,411⟩,
  ⟨[16,19,8,7],0x1,0x0,424⟩,
  ⟨[16,19,9,6],0x1,0x0,425⟩,
  ⟨[16,19,10,5],0x1,0x0,426⟩,
  ⟨[17,11,11,11],0x1,0x0,234⟩,
  ⟨[17,12,11,10],0x1,0x0,252⟩,
  ⟨[17,12,12,9],0x1,0x0,258⟩,
  ⟨[17,13,10,10],0x1,0x0,274⟩]

def gateData41 : Array RowGate := #[
  ⟨[17,13,11,9],0x1,0x0,279⟩,
  ⟨[17,13,12,8],0x1,0x0,284⟩,
  ⟨[17,13,13,7],0x1,0x0,289⟩,
  ⟨[17,14,10,9],0x1,0x0,306⟩,
  ⟨[17,14,11,8],0x1,0x0,311⟩,
  ⟨[17,14,12,7],0x1,0x0,316⟩,
  ⟨[17,14,13,6],0x1,0x0,321⟩,
  ⟨[17,14,14,5],0x1,0x0,325⟩,
  ⟨[17,15,9,9],0x1,0x0,334⟩,
  ⟨[17,15,10,8],0x1,0x0,338⟩,
  ⟨[17,15,11,7],0x1,0x0,343⟩,
  ⟨[17,15,12,6],0x1,0x0,346⟩,
  ⟨[17,15,13,5],0x1,0x0,352⟩,
  ⟨[17,15,14,4],0x1,0x0,354⟩,
  ⟨[17,17,8,8],0x1,0x0,383⟩,
  ⟨[17,17,9,7],0x1,0x0,384⟩]

def gateData42 : Array RowGate := #[
  ⟨[17,17,10,6],0x1,0x0,386⟩,
  ⟨[17,17,11,5],0x1,0x0,388⟩,
  ⟨[17,18,8,7],0x1,0x0,405⟩,
  ⟨[17,18,9,6],0x1,0x0,407⟩,
  ⟨[17,18,10,5],0x1,0x0,409⟩,
  ⟨[18,11,11,10],0x1,0x0,233⟩,
  ⟨[18,12,10,10],0x1,0x0,246⟩,
  ⟨[18,12,11,9],0x1,0x0,251⟩,
  ⟨[18,12,12,8],0x1,0x0,257⟩,
  ⟨[18,13,10,9],0x1,0x0,273⟩,
  ⟨[18,13,11,8],0x1,0x0,278⟩,
  ⟨[18,13,12,7],0x1,0x0,283⟩,
  ⟨[18,13,13,6],0x1,0x0,288⟩,
  ⟨[18,14,9,9],0x1,0x0,301⟩,
  ⟨[18,14,10,8],0x1,0x0,305⟩,
  ⟨[18,14,11,7],0x1,0x0,310⟩]

def gateData43 : Array RowGate := #[
  ⟨[18,14,12,6],0x1,0x0,315⟩,
  ⟨[18,14,13,5],0x1,0x0,320⟩,
  ⟨[18,14,14,4],0x1,0x0,324⟩,
  ⟨[18,15,9,8],0x1,0x0,333⟩,
  ⟨[18,15,10,7],0x1,0x0,337⟩,
  ⟨[18,15,11,6],0x1,0x0,342⟩,
  ⟨[18,15,12,5],0x1,0x0,345⟩,
  ⟨[18,15,13,4],0x1,0x0,351⟩,
  ⟨[19,11,10,10],0x1,0x0,227⟩,
  ⟨[19,11,11,9],0x1,0x0,232⟩,
  ⟨[19,12,10,9],0x1,0x0,245⟩,
  ⟨[19,12,11,8],0x1,0x0,250⟩,
  ⟨[19,12,12,7],0x1,0x0,256⟩,
  ⟨[19,13,9,9],0x1,0x0,268⟩,
  ⟨[19,13,10,8],0x1,0x0,272⟩,
  ⟨[19,13,11,7],0x1,0x0,277⟩]

def gateData44 : Array RowGate := #[
  ⟨[19,13,12,6],0x1,0x0,282⟩,
  ⟨[19,13,13,5],0x1,0x0,287⟩,
  ⟨[19,14,9,8],0x1,0x0,300⟩,
  ⟨[19,14,10,7],0x1,0x0,304⟩,
  ⟨[19,14,11,6],0x1,0x0,309⟩,
  ⟨[19,14,12,5],0x1,0x0,314⟩,
  ⟨[19,14,13,4],0x1,0x0,319⟩,
  ⟨[19,15,8,8],0x1,0x0,330⟩,
  ⟨[19,15,9,7],0x1,0x0,332⟩,
  ⟨[19,15,10,6],0x1,0x0,336⟩,
  ⟨[19,15,11,5],0x1,0x0,341⟩,
  ⟨[20,10,10,10],0x1,0x0,209⟩,
  ⟨[20,11,10,9],0x1,0x0,226⟩,
  ⟨[20,11,11,8],0x1,0x0,231⟩,
  ⟨[20,12,9,9],0x1,0x0,240⟩,
  ⟨[20,12,10,8],0x1,0x0,244⟩]

def gateData45 : Array RowGate := #[
  ⟨[20,12,11,7],0x1,0x0,249⟩,
  ⟨[20,12,12,6],0x1,0x0,255⟩,
  ⟨[20,13,9,8],0x1,0x0,267⟩,
  ⟨[20,13,10,7],0x1,0x0,271⟩,
  ⟨[20,13,11,6],0x1,0x0,276⟩,
  ⟨[20,13,12,5],0x1,0x0,281⟩,
  ⟨[20,13,13,4],0x1,0x0,286⟩,
  ⟨[20,14,8,8],0x1,0x0,297⟩,
  ⟨[20,14,9,7],0x1,0x0,299⟩,
  ⟨[20,14,10,6],0x1,0x0,303⟩,
  ⟨[20,14,11,5],0x1,0x0,308⟩,
  ⟨[20,15,8,7],0x1,0x0,329⟩,
  ⟨[20,15,9,6],0x1,0x0,331⟩,
  ⟨[20,15,10,5],0x1,0x0,335⟩,
  ⟨[21,10,10,9],0x1,0x0,208⟩,
  ⟨[21,11,9,9],0x1,0x0,221⟩]

def gateData46 : Array RowGate := #[
  ⟨[21,11,10,8],0x1,0x0,225⟩,
  ⟨[21,11,11,7],0x1,0x0,230⟩,
  ⟨[21,12,9,8],0x1,0x0,239⟩,
  ⟨[21,12,10,7],0x1,0x0,243⟩,
  ⟨[21,12,11,6],0x1,0x0,248⟩,
  ⟨[21,12,12,5],0x1,0x0,254⟩,
  ⟨[21,13,8,8],0x1,0x0,264⟩,
  ⟨[21,13,9,7],0x1,0x0,266⟩,
  ⟨[21,13,10,6],0x1,0x0,270⟩,
  ⟨[21,13,11,5],0x1,0x0,275⟩,
  ⟨[21,14,8,7],0x1,0x0,296⟩,
  ⟨[21,14,9,6],0x1,0x0,298⟩,
  ⟨[21,14,10,5],0x1,0x0,302⟩,
  ⟨[22,10,9,9],0x1,0x0,202⟩,
  ⟨[22,10,10,8],0x1,0x0,207⟩,
  ⟨[22,11,9,8],0x1,0x0,220⟩]

def gateData47 : Array RowGate := #[
  ⟨[22,11,10,7],0x1,0x0,224⟩,
  ⟨[22,11,11,6],0x1,0x0,229⟩,
  ⟨[22,12,8,8],0x1,0x0,236⟩,
  ⟨[22,12,9,7],0x1,0x0,238⟩,
  ⟨[22,12,10,6],0x1,0x0,242⟩,
  ⟨[22,12,11,5],0x1,0x0,247⟩,
  ⟨[22,13,8,7],0x1,0x0,263⟩,
  ⟨[22,13,9,6],0x1,0x0,265⟩,
  ⟨[22,13,10,5],0x1,0x0,269⟩,
  ⟨[23,9,9,9],0x1,0x0,195⟩,
  ⟨[23,10,9,8],0x1,0x0,201⟩,
  ⟨[23,10,10,7],0x1,0x0,206⟩,
  ⟨[23,11,8,8],0x1,0x0,216⟩,
  ⟨[23,11,9,7],0x1,0x0,219⟩,
  ⟨[23,11,10,6],0x1,0x0,223⟩,
  ⟨[23,11,11,5],0x1,0x0,228⟩]

def gateData48 : Array RowGate := #[
  ⟨[23,12,8,7],0x1,0x0,235⟩,
  ⟨[23,12,9,6],0x1,0x0,237⟩,
  ⟨[23,12,10,5],0x1,0x0,241⟩,
  ⟨[24,9,9,8],0x1,0x0,194⟩,
  ⟨[24,10,8,8],0x1,0x0,198⟩,
  ⟨[24,10,9,7],0x1,0x0,200⟩,
  ⟨[24,10,10,6],0x1,0x0,205⟩,
  ⟨[24,11,8,7],0x1,0x0,215⟩,
  ⟨[24,11,9,6],0x1,0x0,218⟩,
  ⟨[24,11,10,5],0x1,0x0,222⟩,
  ⟨[25,9,8,8],0x1,0x0,190⟩,
  ⟨[25,9,9,7],0x1,0x0,193⟩,
  ⟨[25,10,8,7],0x1,0x0,197⟩,
  ⟨[25,10,9,6],0x1,0x0,199⟩,
  ⟨[25,10,10,5],0x1,0x0,204⟩,
  ⟨[26,8,8,8],0x1,0x0,188⟩]

def gateData49 : Array RowGate := #[
  ⟨[26,9,8,7],0x1,0x0,189⟩,
  ⟨[26,9,9,6],0x1,0x0,192⟩,
  ⟨[27,8,8,7],0x1,0x0,187⟩,
  ⟨[7,10,10,10,13],0x1,0x5,539⟩,
  ⟨[8,8,8,8,7],0x1,0x0,517⟩,
  ⟨[8,8,9,8,9],0x1,0xe,519⟩,
  ⟨[8,10,10,9,13],0x1,0x0,535⟩,
  ⟨[8,10,10,10,12],0x1,0x5,538⟩,
  ⟨[8,10,10,11,11],0x1,0x5,540⟩,
  ⟨[8,12,9,11,10],0x1,0x0,561⟩,
  ⟨[9,9,8,8,7],0x1,0x0,520⟩,
  ⟨[9,10,10,10,11],0x1,0x5,537⟩,
  ⟨[9,11,11,8,11],0x1,0x0,546⟩,
  ⟨[9,11,14,8,8],0x1,0x0,555⟩,
  ⟨[9,11,14,9,7],0x1,0x0,556⟩,
  ⟨[9,12,13,8,8],0x1,0x0,574⟩]

def gateData50 : Array RowGate := #[
  ⟨[9,12,13,9,7],0x1,0x0,575⟩,
  ⟨[9,12,13,10,6],0x1,0x0,577⟩,
  ⟨[9,15,10,8,8],0x1,0x0,611⟩,
  ⟨[9,15,10,9,7],0x1,0x0,612⟩,
  ⟨[9,15,10,10,6],0x1,0x0,613⟩,
  ⟨[10,8,8,8,7],0x1,0x0,517⟩,
  ⟨[10,8,8,8,8],0x1,0xe,518⟩,
  ⟨[10,10,15,8,7],0x1,0x0,541⟩,
  ⟨[10,10,15,10,5],0x1,0x0,542⟩,
  ⟨[10,12,10,9,9],0x1,0x0,564⟩,
  ⟨[10,12,10,11,7],0x1,0x0,566⟩,
  ⟨[10,12,13,8,7],0x1,0x0,573⟩,
  ⟨[10,12,13,10,5],0x1,0x0,576⟩,
  ⟨[10,13,9,9,9],0x1,0x0,582⟩,
  ⟨[10,14,11,8,7],0x1,0x0,598⟩,
  ⟨[10,14,11,9,6],0x1,0x0,599⟩]

def gateData51 : Array RowGate := #[
  ⟨[10,14,11,10,5],0x1,0x0,600⟩,
  ⟨[11,11,10,9,9],0x1,0x0,544⟩,
  ⟨[11,11,10,11,7],0x1,0x0,545⟩,
  ⟨[11,11,11,11,6],0x1,0x0,547⟩,
  ⟨[11,11,12,8,8],0x1,0x0,548⟩,
  ⟨[11,11,12,9,7],0x1,0x0,549⟩,
  ⟨[11,11,12,10,6],0x1,0x0,550⟩,
  ⟨[11,11,12,11,5],0x1,0x0,551⟩,
  ⟨[11,12,9,9,9],0x1,0x0,560⟩,
  ⟨[11,13,9,9,8],0x1,0x0,581⟩,
  ⟨[11,13,10,8,8],0x1,0x0,583⟩,
  ⟨[11,13,10,9,7],0x1,0x0,584⟩,
  ⟨[11,13,10,10,6],0x1,0x0,585⟩,
  ⟨[11,13,11,8,7],0x1,0x0,586⟩,
  ⟨[11,13,11,9,6],0x1,0x0,587⟩,
  ⟨[11,13,11,10,5],0x1,0x0,588⟩]

def gateData52 : Array RowGate := #[
  ⟨[11,15,8,8,8],0x1,0x0,608⟩,
  ⟨[11,15,9,8,7],0x1,0x0,609⟩,
  ⟨[11,15,9,9,6],0x1,0x0,610⟩,
  ⟨[12,12,9,9,8],0x1,0x0,559⟩,
  ⟨[12,12,10,8,8],0x1,0x0,562⟩,
  ⟨[12,12,10,9,7],0x1,0x0,563⟩,
  ⟨[12,12,10,10,6],0x1,0x0,565⟩,
  ⟨[12,12,11,8,7],0x1,0x0,567⟩,
  ⟨[12,12,11,9,6],0x1,0x0,568⟩,
  ⟨[12,12,11,10,5],0x1,0x0,569⟩,
  ⟨[12,14,8,8,8],0x1,0x0,595⟩,
  ⟨[12,14,9,8,7],0x1,0x0,596⟩,
  ⟨[12,14,9,9,6],0x1,0x0,597⟩,
  ⟨[12,15,8,8,7],0x1,0x0,607⟩,
  ⟨[13,13,8,8,8],0x1,0x0,578⟩,
  ⟨[13,13,9,8,7],0x1,0x0,579⟩]

def gateData53 : Array RowGate := #[
  ⟨[13,13,9,9,6],0x1,0x0,580⟩,
  ⟨[13,14,8,8,7],0x1,0x0,594⟩,
  ⟨[14,9,9,9,9],0x1,0x0,527⟩,
  ⟨[14,10,9,9,8],0x1,0x0,532⟩,
  ⟨[14,10,10,8,8],0x1,0x0,533⟩,
  ⟨[14,10,10,9,7],0x1,0x0,534⟩,
  ⟨[14,10,10,10,6],0x1,0x0,536⟩,
  ⟨[15,9,9,9,8],0x1,0x0,526⟩,
  ⟨[16,9,9,8,8],0x1,0x0,523⟩,
  ⟨[16,9,9,9,7],0x1,0x0,525⟩,
  ⟨[16,10,8,8,8],0x1,0x0,529⟩,
  ⟨[16,10,9,8,7],0x1,0x0,530⟩,
  ⟨[16,10,9,9,6],0x1,0x0,531⟩,
  ⟨[16,11,8,8,7],0x1,0x0,543⟩,
  ⟨[17,9,8,8,8],0x1,0x0,521⟩,
  ⟨[17,9,9,8,7],0x1,0x0,522⟩]

def gateData54 : Array RowGate := #[
  ⟨[17,9,9,9,6],0x1,0x0,524⟩,
  ⟨[17,10,8,8,7],0x1,0x0,528⟩,
  ⟨[18,8,8,8,8],0x1,0x0,518⟩,
  ⟨[18,9,8,8,7],0x1,0x0,520⟩,
  ⟨[19,8,8,8,7],0x1,0x0,517⟩,
  ⟨[8,8,8,9,8,9],0x1,0x5,789⟩,
  ⟨[8,10,8,8,8,8],0x1,0x5,806⟩,
  ⟨[9,9,9,8,8,7],0x1,0x0,794⟩,
  ⟨[9,10,8,8,8,7],0x1,0x0,805⟩,
  ⟨[11,8,8,8,8,7],0x1,0x0,788⟩]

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
  | _ => default

def gateCount : ℕ := 874

def rootIDs : List ℕ := [186,404,423,436,445,452,458,462,185,726,710,695,644,509,690,669,639,504,633,498,382,403,422,435,444,451,457,461,184,808,816,812,782,831,841,777,770,760,748,733,651,676,516,823,767,757,745,730,714,648,673,513,741,725,709,694,643,508,705,689,668,638,503,663,632,497,617,492,381,402,421,434,443,450,456,183,864,860,834,844,848,785,804,815,801,781,830,840,776,769,759,747,732,650,675,515,854,828,838,774,822,766,756,744,729,713,647,672,512,819,753,740,724,708,693,642,507,721,704,688,667,637,502,684,662,631,496,627,616,491,486,380,401,420,433,442,449,455,182,873,872,868,871,867,865,861,845,849,786,863,859,833,843,847,784,807,814,811,780,829,839,775,768,758,746,731,649,674,514,857,803,798,800,779,853,827,837,773,821,765,755,743,728,712,646,671,511,787,810,763,818,752,739,723,707,692,641,506,737,720,703,687,666,636,501,700,683,661,630,495,658,626,593,490,605,485,481,379,400,419,432,441,448,181,870,869,866,862,858,832,842,846,783,856,802,797,799,778,852,826,836,772,820,764,754,742,727,711,645,670,510,855,851,825,835,771,790,793,762,796,751,738,722,706,691,640,505,791,792,750,736,719,702,686,665,635,500,717,699,682,660,629,494,680,657,625,615,489,622,592,484,604,480,476,378,399,418,431,440,447,180,850,813,824,761,809,817,749,735,718,701,685,664,634,499,795,734,716,698,681,659,628,493,697,679,656,624,558,488,654,621,606,483,590,603,479,475,472,377,398,417,430,439,179,0,715,696,678,655,623,614,487,677,653,620,557,482,619,591,602,478,589,474,471,468,376,397,416,429,438,178,652,618,554,601,477,572,553,473,552,470,467,465,375,396,415,428,177,571,570,469,466,464,460,374,395,414,427,176,463,459,454,373,394,413,175,453,446,372,393,412,174,437,371,392,173,370,369,94,96,100,105,111,118,126,135,144,152,27]
def anchoredID : ℕ := 209

end ToroidalSide50Irreducible

namespace ToroidalSide50Irreducible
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

theorem gateBlocks (b:ℕ) (h:b<55) : gateBlock b=true := by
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

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<874:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide50Irreducible

namespace ToroidalSide50Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 50 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 25 2 0 50

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 50 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>50 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=50) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>50 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 25 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide50Irreducible

namespace ToroidalSide50Irreducible
open ToroidalSide50Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (s=List.replicate 5 10) ||
    decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=50 ∧ 0 < width (gateData id).cap 0)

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
private theorem covered : cover profiles rootIDs=true := by decide +kernel

theorem winner (s : List ℕ) (mem : s∈profiles) (special : s≠List.replicate 5 10) :
    ∃w,w.Perm s ∧ Wins w [50,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  rcases Bool.or_eq_true_iff.mp h with same|good
  · exact (special (of_decide_eq_true same)).elim
  · have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=50 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true good
    obtain ⟨inside,perm,total,low⟩:=facts
    have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
    rw [total] at win
    exact ⟨_,perm,win⟩

private theorem anchor (p : ℕ) (hp : p ≤ 1) :
    Wins [10,10,10] (shape 30 p 0) := by
  have inside : anchoredID < gateCount := by decide
  have order : (gateData anchoredID).order=[10,10,10] := by decide +kernel
  have room : 1 < width (gateData anchoredID).cap 0 := by decide +kernel
  have win:=gates_win gateData coeffId gateCount checkedGate anchoredID inside p 0 (lt_of_le_of_lt hp room)
  rw [order] at win
  exact win

theorem ten0 : Wins [10,10,10] [30,20,0,0] := anchor 0 (by decide)
theorem ten1 : Wins [10,10,10] [31,18,1,0] := anchor 1 (by decide)
end ToroidalSide50Irreducible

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

namespace ToroidalSide50Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 50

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

end ToroidalSide50Strong

namespace ToroidalSide50Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 50 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [50,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[50,0,0,0] := hist_initial 3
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
    (win : Wins sizes [50,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide50Strong

namespace ToroidalSide50Spectrum
open Finset Polynomial
abbrev K := Fin 50

private noncomputable def mask (A:Finset K) : ℤ[X] := ∑x∈A,X^x.val
private def fiber (A B:Finset K) (z:K) := (A×ˢB).filter fun xy=> xy.1-xy.2=z
def small (A B:Finset K) := ∃z:K,(A∩(B.map (Equiv.addRight z).toEmbedding)).card ≤ 1

private theorem byDifference {M:Type*} [AddCommMonoid M] (A B:Finset K) (g:K→M) :
    (∑w∈A×ˢB,g (w.1-w.2))=∑z:K,(fiber A B z).card • g z := by
  classical
  calc
    _ = ∑w∈A×ˢB,∑z:K,if w.1-w.2=z then g z else 0 := by simp
    _ = ∑z:K,∑w∈A×ˢB,if w.1-w.2=z then g z else 0 := sum_comm
    _ = _ := by apply sum_congr rfl;intro z _;rw [←sum_filter];simp [fiber]

private theorem actual (A B:Finset K) (z:K) :
    (fiber A B z).card=(A∩B.map (Equiv.addRight z).toEmbedding).card := by
  classical
  have eq : (fiber A B z).image Prod.fst=A∩B.map (Equiv.addRight z).toEmbedding := by
    ext x
    constructor
    · rintro hx
      obtain ⟨⟨a,b⟩,mem,rfl⟩:=mem_image.mp hx
      obtain ⟨ab,off⟩:=mem_filter.mp mem
      obtain ⟨ha,hb⟩:=mem_product.mp ab
      exact mem_inter.mpr ⟨ha,mem_map.mpr ⟨b,hb,by change b+z=a;rw [←off];abel⟩⟩
    · rintro hx
      obtain ⟨ha,hm⟩:=mem_inter.mp hx
      obtain ⟨b,hb,h⟩:=mem_map.mp hm
      change b+z=x at h
      exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,by change x-b=z;rw [←h,add_sub_cancel_left]⟩,rfl⟩
  rw [←eq]
  symm
  apply card_image_of_injOn
  rintro ⟨a,b⟩ h ⟨a',b'⟩ h' same
  change a=a' at same
  subst a'
  exact Prod.ext rfl (sub_right_inj.mp ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

private theorem integralFactor {d:ℕ} (hd:0 < d) (ζ:ℂ) (hz:IsPrimitiveRoot ζ d) (f:ℤ[X]) :
    aeval ζ f=0 ↔ cyclotomic d ℤ ∣ f := by
  have integ : IsIntegral ℤ ζ := ⟨cyclotomic d ℤ,cyclotomic.monic _ _,by
    rw [cyclotomic_eq_minpoly hz hd];exact minpoly.aeval _ _⟩
  rw [cyclotomic_eq_minpoly hz hd]
  exact minpoly.isIntegrallyClosed_dvd_iff integ f

private theorem one_order (A:Finset K) (size:A.card=10) :
    ¬cyclotomic 5 ℤ ∣ mask A ∨ ¬cyclotomic 25 ℤ ∣ mask A := by
  by_cases first : cyclotomic 5 ℤ ∣ mask A
  · right
    intro both
    obtain ⟨ζ,hz⟩ : ∃ζ:ℂ,IsPrimitiveRoot ζ 25 := ⟨_,Complex.isPrimitiveRoot_exp _ (by decide)⟩
    have diff : aeval ζ (cyclotomic 5 ℤ) ≠ 0 := by
      intro h
      have bound := natDegree_le_of_dvd ((integralFactor (by decide) ζ hz _).mp h)
        (cyclotomic_ne_zero 5 ℤ)
      rw [natDegree_cyclotomic,natDegree_cyclotomic] at bound
      exact (by decide : ¬ Nat.totient 25 ≤ Nat.totient 5) bound
    obtain ⟨g,eq⟩:=first
    have van := (integralFactor (by decide) ζ hz _).mpr both
    rw [eq,map_mul] at van
    obtain ⟨k,hk⟩ := (integralFactor (by decide) ζ hz _).mp ((mul_eq_zero.mp van).resolve_left diff)
    have e : (mask A).eval 1=(10:ℤ) := by simp [mask,Polynomial.eval_finsetSum,size]
    rw [eq,hk,eval_mul,eval_mul] at e
    have five : (cyclotomic 5 ℤ).eval 1=5 := by
      letI : Fact (Nat.Prime 5):=⟨by decide⟩
      simpa using (eval_one_cyclotomic_prime_pow (R:=ℤ) (p:=5) 0)
    have twentyfive : (cyclotomic 25 ℤ).eval 1=5 := by
      letI : Fact (Nat.Prime 5):=⟨by decide⟩
      exact eval_one_cyclotomic_prime_pow (R:=ℤ) (p:=5) 1
    rw [five,twentyfive] at e
    omega
  · exact Or.inl first

private theorem compatible {d:ℕ} (hd:1 < d) (div:d∣50) (A B:Finset K)
    (a:A.card=10) (b:B.card=10)
    (na:¬cyclotomic d ℤ∣mask A) (nb:¬cyclotomic d ℤ∣mask B) : small A B := by
  classical
  by_contra no
  have lo (z:K) : 2≤(fiber A B z).card := by
    rw [actual]; by_contra! h;exact no ⟨z,by omega⟩
  have total : ∑z:K,(fiber A B z).card=100 := by
    simpa [card_product,a,b] using (byDifference A B (fun _=>(1:ℕ))).symm
  have flat (z:K) : (fiber A B z).card=2 := by
    by_contra ne
    have bad:=sum_lt_sum (s:=(univ:Finset K)) (f:=fun _=>(2:ℕ)) (g:=fun z=>(fiber A B z).card)
      (fun y _=> lo y) ⟨z,mem_univ _,lt_of_le_of_ne (lo z) (Ne.symm ne)⟩
    simpa [total] using bad
  obtain ⟨ζ,hz⟩ : ∃ ζ:ℂ, IsPrimitiveRoot ζ d := ⟨_,Complex.isPrimitiveRoot_exp _ (by omega)⟩
  have z50 : ζ^50=1 := by obtain ⟨k,hk⟩:=div;rw [hk,pow_mul,hz.pow_eq_one,one_pow]
  have plus (x y:K) : ζ^(x+y).val=ζ^x.val*ζ^y.val := by
    let k:=x.val+y.val
    have reduce : ζ^(k%50)=ζ^k := by
      calc
        _ = ζ^(k%50)*(ζ^50)^(k/50) := by simp [z50]
        _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    exact reduce.trans (pow_add ..)
  have minus (x y:K) : ζ^(x-y).val=ζ^x.val*(ζ⁻¹)^y.val := by
    rw [inv_pow,←div_eq_mul_inv]
    apply (eq_div_iff (pow_ne_zero _ (hz.ne_zero (by omega)))).mpr
    rw [←plus,sub_add_cancel]
  have zsum : ∑z:K,ζ^z.val=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k=>ζ^k) 50]
    have h:=geom_sum_mul ζ 50
    rw [z50,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (hz.ne_one hd))
  have ch : (∑x∈A,ζ^x.val)*(∑y∈B,(ζ⁻¹)^y.val)=0 := by
    calc
      _ = ∑w∈A×ˢB,ζ^(w.1-w.2).val := by
        rw [sum_mul_sum]
        simp_rw [minus]
        exact (sum_product' A B _).symm
      _ = _ := by
        rw [byDifference A B (fun z=>ζ^z.val)]
        simp only [flat,nsmul_eq_mul,←mul_sum,zsum,mul_zero]
  rcases mul_eq_zero.mp ch with h|h
  · exact na ((integralFactor (by omega) ζ hz _).mp (by simpa [mask] using h))
  · exact nb ((integralFactor (by omega) ζ⁻¹ hz.inv _).mp (by simpa [mask] using h))

/-- Among any three ten-point columns on the 50-cycle, two can overlap
in at most one position after a relative shift. -/
theorem three (A B C:Finset K) (ha:A.card=10) (hb:B.card=10) (hc:C.card=10) :
    small A B ∨ small A C ∨ small B C := by
  have h5 := compatible (d:=5) (by decide) (by decide)
  have h25 := compatible (d:=25) (by decide) (by decide)
  rcases one_order A ha with x|x <;> rcases one_order B hb with y|y <;> rcases one_order C hc with z|z
  all_goals first | exact Or.inl (h5 _ _ ha hb x y) | exact Or.inl (h25 _ _ ha hb x y) |
    exact Or.inr (Or.inl (h5 _ _ ha hc x z)) | exact Or.inr (Or.inl (h25 _ _ ha hc x z)) |
    exact Or.inr (Or.inr (h5 _ _ hb hc y z)) | exact Or.inr (Or.inr (h25 _ _ hb hc y z))
end ToroidalSide50Spectrum

namespace ToroidalSide50Strong
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence

private theorem three_start (A : K→Finset K) (C : Finset K) (width : C.card=5)
    (cards : ∀i∈C,(A i).card=10) :
    ∃i∈C,∃j∈C,i≠j ∧ ToroidalSide50Spectrum.small (A i) (A j) := by
  classical
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(C.erase i).card by rw [card_erase_of_mem hi,width];decide)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<((C.erase i).erase j).card by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,width];decide)
  have ji := mem_erase.mp hj
  have kj := mem_erase.mp hk
  have ki := mem_erase.mp kj.2
  rcases ToroidalSide50Spectrum.three (A i) (A j) (A k) (cards i hi) (cards j ji.2)
      (cards k ki.2) with h|h|h
  · exact ⟨i,hi,j,ji.2,ji.1.symm,h⟩
  · exact ⟨i,hi,k,ki.2,ki.1.symm,h⟩
  · exact ⟨j,ji.2,k,ki.2,kj.1.symm,h⟩

private theorem pair_start (B D : Finset K) (z : K) (bs : B.card=10) (ds : D.card=10)
    (apart : (B ∩ D.map (Equiv.addRight z).toEmbedding).card ≤ 1) :
    let r := added (added (fun _=>0) B 0) D z
    (∀y,r y ≤ 3) ∧ (hist 3 r=[30,20,0,0] ∨ hist 3 r=[31,18,1,0]) := by
  classical
  let E := D.map (Equiv.addRight z).toEmbedding
  let U := B∪E
  let I := B∩E
  have es : E.card=10 := by simp [E,ds]
  have small : I.card ≤ 1 := apart
  have total : U.card+I.card=20 := by
    change (B∪E).card+(B∩E).card=20
    rw [card_union_add_card_inter,bs,es]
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
  · change [(level q 0).card,(level q 1).card,(level q 2).card,(level q 3).card]=_ ∨
        [(level q 0).card,(level q 1).card,(level q 2).card,(level q 3).card]=_
    rw [z0,z1,z2,z3,card_compl,card_sdiff_of_subset sub,card_empty]
    have size : Fintype.card K=50 := by decide
    rw [size]
    rcases show I.card=0 ∨ I.card=1 by omega with h|h
    · left;rw [show U.card=20 by omega,h]
    · right;rw [show U.card=19 by omega,h]

theorem play_tens (A : K→Finset K) (C : Finset K) (width : C.card=5)
    (cover : ∀i,(A i).Nonempty→i∈C) (cards : ∀i∈C,(A i).card=10)
    (w0 : Wins [10,10,10] [30,20,0,0]) (w1 : Wins [10,10,10] [31,18,1,0]) : ∃v : K→K, Reached (load A v) := by
  classical
  obtain ⟨i,hi,j,hj,ij,z,apart⟩ := three_start A C width cards
  let F := (C.erase i).erase j
  let tail := F.toList
  have ji : j≠i := Ne.symm ij
  have jmem : j∈C.erase i := mem_erase.mpr ⟨ji,hj⟩
  have fc : F.card=3 := by
    dsimp [F]
    rw [card_erase_of_mem jmem,card_erase_of_mem hi,width]
  have nJ : j∉tail := by simp [tail,F]
  have nI : i∉tail := by simp [tail,F]
  have fresh : i∉j::tail := by simp [ij,nI]
  let r := added (added (fun _=>0) (A i) 0) (A j) z
  obtain ⟨cap,bins⟩ := pair_start (A i) (A j) z (cards i hi) (cards j hj) apart
  have sizes : tail.map (fun i=>(A i).card)=List.replicate 3 10 := by
    calc
      _ = tail.map (fun _=>10) := by
        apply List.map_congr_left
        intro k hk
        exact cards k (mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hk)))
      _ = _ := by simp [tail,fc]
  have ready : Wins (tail.map (fun i=>(A i).card)) (hist 3 r) := by
    rw [sizes]
    rcases bins with h|h
    · rw [show hist 3 r=[30,20,0,0] from h];exact w0
    · rw [show hist 3 r=[31,18,1,0] from h];exact w1
  obtain ⟨v,good⟩ := follow A tail F.nodup_toList r cap ready
  let full := Function.update (Function.update v j z) i 0
  have joined : Reached (finish A (fun _=>0) (i::j::tail) full) := by
    dsimp [full]
    rw [finish_cons A (fun _=>0) i 0 (j::tail) fresh,finish_cons A _ j z tail nJ]
    exact good
  have all (k : K) (h : (A k).Nonempty) : k∈i::j::tail := by
    by_cases ki : k=i
    · simp [ki]
    by_cases kj : k=j
    · simp [kj]
    have hk : k∈F := mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,cover k h⟩⟩
    simp [tail,hk]
  have finishEq : finish A (fun _=>0) (i::j::tail) full=load A full := by
    funext y
    have e : row A (i::j::tail).toFinset full y=row A univ full y := by
      ext k
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h=>⟨all k ⟨_,h⟩,h⟩⟩
    simp only [finish,Nat.zero_add,load,e]
  exact ⟨full,finishEq ▸ joined⟩

end ToroidalSide50Strong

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

namespace ToroidalSide50Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide50Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→50 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>50 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s≠List.replicate 5 10 → ∃w,w.Perm s ∧ Wins w [50,0,0,0]

theorem attained (winner : Winner)
    (ten0 : Wins [10,10,10] [30,20,0,0]) (ten1 : Wins [10,10,10] [31,18,1,0])
    (A : K→Finset K) (mass : (∑i,(A i).card)=50)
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
  change c.sum=50 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>50 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    simpa [f] using separated i j ne (on i hi) (on j hj)
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases tens : s=List.replicate 5 10
  · have five : c.Perm (List.replicate 5 10) := tens ▸ order.symm
    have num : C.card=5 := by simpa [c] using five.length_eq
    apply play_tens B C num cover _ ten0 ten1
    intro i hi
    have h : (B i).card∈c := List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩
    simpa using five.mem_iff.mp h
  · obtain ⟨w,ord,win⟩:=winner s mem tens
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
    (ten0 : Wins [10,10,10] [30,20,0,0]) (ten1 : Wins [10,10,10] [31,18,1,0])
    (A : K→Finset K) (mass : (∑i,(A i).card)=50)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ r.count 3 ≤ 7 ∧ r.count 2+2*r.count 3 ≤ 17 := by
  have result := attained winner ten0 ten1 A mass two
  obtain ⟨v,cap,ok⟩ := result
  let f := load A v
  let r := (univ.filter (fun y=>2 ≤ f y)).toList.map f
  have cnt (k : ℕ) (lo : 2 ≤ k) (hi : k<4) : r.count k=(hist 3 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 3 f hi).symm
  have bds := of_decide_eq_true ok
  refine ⟨v,r,List.Perm.refl _,?_,?_,?_⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have lo := (mem_filter.mp (mem_toList.mp hy)).2
    have hi := cap y
    change 2 ≤ f y at lo
    change f y ≤ 3 at hi
    omega
  · rw [cnt 3 (by decide) (by decide)]
    exact bds.1
  · rw [cnt 3 (by decide) (by decide),cnt 2 (by decide) (by decide)]
    exact bds.2

end ToroidalSide50Irreducible

namespace ToroidalSide50Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide50Strong
theorem shape50 (A : K→Finset K) (mass : (∑i,(A i).card)=50)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ r.count 3 ≤ 7 ∧ r.count 2+2*r.count 3 ≤ 17 :=
  shape_of_wins winner ten0 ten1 A mass two
end ToroidalSide50Irreducible

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := ToroidalSide50Irreducible.shape50
