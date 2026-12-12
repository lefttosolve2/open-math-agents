import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Prove the vertical placement for side 51.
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

namespace ToroidalSide51Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (51*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t : ℕ) : Prop := t ≤ 7 ∧ (p+2*t ≤ 17 ∨ (t=1 ∧ p=16) ∨ (t=2 ∧ p=14))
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

end ToroidalSide51Strong

namespace ToroidalSide51Irreducible
open ToroidalSide51Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<8 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=51-r-2*p-3*t
  [51-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=51-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 51 ∧ (t=0 ∨ bound<51*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<51*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((51*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(51*(e:ℤ)-a*x)+(b:ℤ)*(51*f-a*y)+(c:ℤ)*(51*g-a*p)+(d:ℤ)*(51*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=51-(a+rest.sum)-2*p-3*t
  let x:=51-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 51 ∧ (t=0 ∨ bound<51*d) := of_decide_eq_true ok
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
  have sc : 51*(b*f+c*g+d*k) ≤ bound := by
    have z : ((51*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<51*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
        smallMove (a+tail.sum) a p t (prices ((row.coeff >>> (8*(p+32*t)))%256)) child.cap))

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
      apply move_wins a tail p t ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.1)
        ((prices (((get i).coeff >>> (8*(p+32*t)))%256)).2.2) (get (get i).tailId).cap step
      intro pp tt h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt h
end ToroidalSide51Irreducible

namespace ToroidalSide51Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,3,0),(1,1,6),(1,1,4),(1,1,5),(1,1,7),(3,7,0),(1,1,8),(2,5,0),(2,7,0),(1,1,9),(1,2,0),(1,1,10),(4,7,0),(4,5,0),(1,1,11),(5,8,0),(5,7,0),(1,1,13),(1,2,8),(2,5,14),(1,3,8),(8,9,0),(6,83,0),(5,6,0),(1,2,9),(2,5,16),(2,5,13),(1,1,3),(1,1,12),(11,178,0),(2,3,0),(3,5,0),(2,5,15),(2,5,18),(1,1,15),(5,117,0),(11,219,0),(6,103,0),(1,15,0),(4,59,0),(9,200,0),(1,3,5),(10,183,0),(11,168,0),(12,155,0),(13,144,0),(10,141,0),(11,127,0),(12,115,0),(9,208,0),(5,96,0),(3,55,0),(40,299,0),(53,274,0),(29,308,0),(43,285,0),(57,262,0),(16,315,0),(31,294,0),(46,273,0),(15,88,0),(3,4,0),(3,5,26),(37,276,0),(27,286,0),(40,261,0),(5,98,0),(29,271,0),(43,248,0),(16,279,0),(31,258,0),(46,237,0),(37,288,0),(27,299,0),(20,137,0),(15,308,0),(29,285,0),(43,262,0),(8,147,0),(31,273,0),(1,11,11),(25,276,0),(7,143,0),(3,29,0),(15,271,0),(29,248,0),(11,130,107),(12,103,118),(2,5,17),(25,288,0),(1,6,10),(14,299,0),(27,274,0),(1,19,0),(29,262,0),(5,63,44),(23,264,0),(13,276,0),(1,3,9),(14,261,0),(15,248,0),(1,4,8),(13,288,0),(7,137,0),(1,22,0),(13,249,0),(7,118,0),(13,261,0),(14,249,0),(2,5,12),(4,5,15),(1,2,6),(5,6,23),(2,3,10),(5,6,25),(1,2,7),(5,6,29),(6,7,32),(5,6,26),(5,6,31),(7,8,43),(6,7,36),(5,7,39),(5,6,36),(1,1,14),(7,9,50),(7,8,47),(1,1,19),(7,10,59),(7,9,56),(6,7,53),(7,10,64),(5,6,50),(6,7,58),(66,299,0),(57,308,0),(71,285,0),(46,315,0),(61,294,0),(76,273,0),(33,320,0),(7,43,0),(65,282,0),(81,263,0),(18,323,0),(35,306,0),(52,289,0),(69,272,0),(86,255,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x10620a30f452,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xc,0x0,0⟩,
  ⟨[4],0xc51c9310,0x3040400000000000000000000000000000000000000000000000000000003030303040000000000000000000000000000000000000000000000000003030303030303000000000000000000000000000000000000000000000003030303030303030300000000000000000000000000000000000000001c1c1c0303030303030303030000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x8520a34f,0x202000000000000000000000000000000000000000000000000000000700202020200000000000000000000000000000000000000000000000004040404040402020000000000000000000000000000000000000000000003030404040404040404000000000000000000000000000000000000006f0303030303040404040404040000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x441ca34f,0xa00000000000000000000000000000000000000000000000000000000050507070000000000000000000000000000000000000000000000000075740205050505000000000000000000000000000000000000000000007304040202020202020500000000000000000000000000000000000000727104040404040402020202020000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x314930e,0xc0c0c000000000000000000000000000000000000000000000000000000070707070a000000000000000000000000000000000000000000000002781305050505070700000000000000000000000000000000000000007776020202020202050505050000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x21082ce,0x127d000000000000000000000000000000000000000000000000000000000c0c0c0f0000000000000000000000000000000000000000000000007c7b0707070a0a0a0000000000000000000000000000000000000000007a790205050505050707070000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x10c628d,0x8000000000000000000000000000000000000000000000000000000000001d121200000000000000000000000000000000000000000000000000000a0a0c0c0c0c000000000000000000000000000000000000000000007f7e0507070707070a0a0000000000000000000000000000000000000000000016000000000000000000,0⟩,
  ⟨[10],0x424d,0xf0f0f1d00000000000000000000000000000000000000000000008281070a0a0a0a0c0c00000000000000000000000000000000000000000000160e0000000000000000,0⟩,
  ⟨[11],0x320c,0x12121200000000000000000000000000000000000000000000000084830a0c0c0c0c0f00000000000000000000000000000000000000000000160e0000000000000000,0⟩,
  ⟨[12],0x21cc,0x23230000000000000000000000000000000000000000000000000086850c0f0f0f1d00000000000000000000000000000000000000000000160e0000000000000000,0⟩,
  ⟨[13],0x8,0x870000000000,0⟩,
  ⟨[14],0x7,0x898800000000,0⟩,
  ⟨[15],0x7,0x8c8b8a000000,0⟩,
  ⟨[16],0x7,0x908f8e8d0000,0⟩]

def gateData1 : Array RowGate := #[
  ⟨[17],0x6,0x959493929100,0⟩,
  ⟨[18],0x1,0x0,0⟩,
  ⟨[19],0x1,0x0,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[51],0x1,0x0,0⟩,
  ⟨[8,7],0x2189,0x1505000000000000000000000000000000000000000000000000000014140202020500000000000000000000000000000000000000000000000b0b10000000000000,6⟩,
  ⟨[8,8],0x1149,0x50000000000000000000000000000000000000000000000000000001b1b02020200000000000000000000000000000000000000000000000b0606000000000000,7⟩,
  ⟨[8,9],0x108,0x1b6e02020000000000000000000000000000000000000000000000000806060000000000,8⟩,
  ⟨[9,6],0x218a,0x190a000000000000000000000000000000000000000000000000000013130505050700000000000000000000000000000000000000000000200d0d1f000000000000,5⟩,
  ⟨[9,7],0x1148,0x700000000000000000000000000000000000000000000000000000021210505050000000000000000000000000000000000000000000000000b0b100000000000,6⟩,
  ⟨[9,8],0x1108,0x700000000000000000000000000000000000000000000000000000000141405050000000000000000000000000000000000000000000000000606060000000000,7⟩]

def gateData2 : Array RowGate := #[
  ⟨[9,9],0xc7,0x1460050000000000000000000000000000000000000000000000000006060600000000,8⟩,
  ⟨[10,6],0x149,0x131307070700000000000000000000000000000000000000000000000d0d1f100000000000,5⟩,
  ⟨[10,7],0x108,0x1a1a07070000000000000000000000000000000000000000000000000b0b100d00000000,6⟩,
  ⟨[10,8],0xc7,0x1a57070000000000000000000000000000000000000000000000000006060b00000000,7⟩,
  ⟨[10,9],0xc7,0x1515070000000000000000000000000000000000000000000000000008060606000000,8⟩,
  ⟨[10,10],0x86,0x66050000000000000000000000000000000000000000000000000000090909000000,9⟩,
  ⟨[11,5],0x109,0x3f0a0a0a000000000000000000000000000000000000000000000011113e113d00000000,4⟩,
  ⟨[11,6],0x109,0x19190a0a00000000000000000000000000000000000000000000000d0d0d100d00000000,5⟩,
  ⟨[11,7],0x107,0x2222510a000000000000000000000000000000000000000000000000000b0b0d0b000000,6⟩,
  ⟨[11,8],0xc7,0x5958070000000000000000000000000000000000000000000000000006060606000000,7⟩,
  ⟨[11,9],0x86,0x15070000000000000000000000000000000000000000000000000000060606610000,8⟩,
  ⟨[11,10],0x5,0x909090000,9⟩,
  ⟨[11,11],0x45,0x70000000000000000000000000000000000000000000000000000000909096900,10⟩,
  ⟨[12,5],0x6,0x110e40000000,4⟩,
  ⟨[12,6],0x6,0x100d49000000,5⟩,
  ⟨[12,7],0x6,0xb0d0b520000,6⟩]

def gateData3 : Array RowGate := #[
  ⟨[12,8],0x86,0x5b0a00000000000000000000000000000000000000000000000000000606065a0000,7⟩,
  ⟨[12,9],0x86,0x630a0000000000000000000000000000000000000000000000000000080606086200,8⟩,
  ⟨[12,10],0x5,0x909096700,9⟩,
  ⟨[12,11],0x4,0x9096a00,10⟩,
  ⟨[12,12],0x4,0x9096c00,11⟩,
  ⟨[13,4],0x6,0x183635000000,3⟩,
  ⟨[13,5],0x6,0x110e42410000,4⟩,
  ⟨[13,6],0x6,0x100d4b4a0000,5⟩,
  ⟨[13,7],0x5,0xd0b545300,6⟩,
  ⟨[13,8],0x5,0x6065d5c00,7⟩,
  ⟨[13,9],0x5,0x606086400,8⟩,
  ⟨[13,10],0x4,0x9096800,9⟩,
  ⟨[13,11],0x4,0x9096b00,10⟩,
  ⟨[13,12],0x4,0x9096d00,11⟩,
  ⟨[13,13],0x1,0x0,12⟩,
  ⟨[14,4],0x6,0x183938370000,3⟩]

def gateData4 : Array RowGate := #[
  ⟨[14,5],0x6,0x110e45444300,4⟩,
  ⟨[14,6],0x5,0xd4e4d4c00,5⟩,
  ⟨[14,7],0x5,0xb0b565500,6⟩,
  ⟨[14,8],0x5,0x6065f5e00,7⟩,
  ⟨[14,9],0x4,0x6086500,8⟩,
  ⟨[14,10],0x1,0x0,9⟩,
  ⟨[14,11],0x1,0x0,10⟩,
  ⟨[14,12],0x1,0x0,11⟩,
  ⟨[14,13],0x1,0x0,12⟩,
  ⟨[14,14],0x1,0x0,13⟩,
  ⟨[15,4],0x6,0x180e3c3b3a00,3⟩,
  ⟨[15,5],0x5,0xe48474600,4⟩,
  ⟨[15,6],0x5,0xd20504f00,5⟩,
  ⟨[15,7],0x1,0x0,6⟩,
  ⟨[15,8],0x1,0x0,7⟩,
  ⟨[15,9],0x1,0x0,8⟩]

def gateData5 : Array RowGate := #[
  ⟨[15,10],0x1,0x0,9⟩,
  ⟨[15,11],0x1,0x0,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x1,0x0,3⟩,
  ⟨[16,5],0x1,0x0,4⟩,
  ⟨[16,6],0x1,0x0,5⟩,
  ⟨[16,7],0x1,0x0,6⟩,
  ⟨[16,8],0x1,0x0,7⟩,
  ⟨[16,9],0x1,0x0,8⟩,
  ⟨[16,10],0x1,0x0,9⟩,
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
  ⟨[16,13],0x1,0x0,12⟩]

def gateData6 : Array RowGate := #[
  ⟨[16,14],0x1,0x0,13⟩,
  ⟨[16,15],0x1,0x0,14⟩,
  ⟨[16,16],0x1,0x0,15⟩,
  ⟨[17,3],0x1,0x0,2⟩,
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
  ⟨[19,3],0x1,0x0,2⟩]

def gateData8 : Array RowGate := #[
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
  ⟨[20,3],0x1,0x0,2⟩,
  ⟨[20,4],0x1,0x0,3⟩,
  ⟨[20,5],0x1,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩,
  ⟨[20,7],0x1,0x0,6⟩,
  ⟨[20,8],0x1,0x0,7⟩]

def gateData9 : Array RowGate := #[
  ⟨[20,9],0x1,0x0,8⟩,
  ⟨[20,10],0x1,0x0,9⟩,
  ⟨[20,11],0x1,0x0,10⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[23,3],0x1,0x0,2⟩]

def gateData10 : Array RowGate := #[
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[26,25],0x1,0x0,24⟩,
  ⟨[27,24],0x1,0x0,23⟩,
  ⟨[28,23],0x1,0x0,22⟩,
  ⟨[29,22],0x1,0x0,21⟩,
  ⟨[30,21],0x1,0x0,20⟩,
  ⟨[31,20],0x1,0x0,19⟩,
  ⟨[32,19],0x1,0x0,18⟩,
  ⟨[33,18],0x1,0x0,17⟩,
  ⟨[34,17],0x1,0x0,16⟩,
  ⟨[35,16],0x1,0x0,15⟩,
  ⟨[36,15],0x1,0x0,14⟩,
  ⟨[37,14],0x1,0x0,13⟩,
  ⟨[38,13],0x1,0x0,12⟩]

def gateData11 : Array RowGate := #[
  ⟨[39,12],0x1,0x0,11⟩,
  ⟨[40,11],0x1,0x0,10⟩,
  ⟨[41,10],0x1,0x0,9⟩,
  ⟨[42,9],0x1,0x0,8⟩,
  ⟨[43,8],0x1,0x0,7⟩,
  ⟨[44,7],0x1,0x0,6⟩,
  ⟨[45,6],0x1,0x0,5⟩,
  ⟨[46,5],0x1,0x0,4⟩,
  ⟨[47,4],0x1,0x0,3⟩,
  ⟨[48,3],0x1,0x0,2⟩,
  ⟨[49,2],0x1,0x0,1⟩,
  ⟨[7,9,9],0x4,0x1080100,32⟩,
  ⟨[8,8,7],0x85,0x2a040000000000000000000000000000000000000000000000000000000808082900,26⟩,
  ⟨[8,8,8],0x45,0x40000000000000000000000000000000000000000000000000000000108083200,27⟩,
  ⟨[8,8,9],0x4,0x1013400,28⟩,
  ⟨[9,8,7],0x4,0x8082b00,26⟩]

def gateData12 : Array RowGate := #[
  ⟨[9,8,8],0x4,0x8083300,27⟩,
  ⟨[9,9,6],0x45,0x20000000000000000000000000000000000000000000000000000000101012400,29⟩,
  ⟨[9,9,7],0x4,0x8082f00,30⟩,
  ⟨[9,9,8],0x4,0x1080100,31⟩,
  ⟨[9,9,9],0x3,0x10100,32⟩,
  ⟨[10,8,7],0x4,0x8082c00,26⟩,
  ⟨[10,8,8],0x3,0x81e00,27⟩,
  ⟨[10,9,6],0x4,0x1012500,29⟩,
  ⟨[10,9,7],0x3,0x83000,30⟩,
  ⟨[10,9,8],0x3,0x80100,31⟩,
  ⟨[10,9,9],0x3,0x10100,32⟩,
  ⟨[10,10,6],0x4,0x1011e00,33⟩,
  ⟨[10,10,7],0x3,0x10100,34⟩,
  ⟨[10,10,8],0x3,0x10100,35⟩,
  ⟨[10,10,9],0x3,0x10100,36⟩,
  ⟨[10,10,10],0x1,0x0,37⟩]

def gateData13 : Array RowGate := #[
  ⟨[10,11,11],0x2,0x100,44⟩,
  ⟨[11,8,7],0x4,0x8082d00,26⟩,
  ⟨[11,8,8],0x3,0x81700,27⟩,
  ⟨[11,9,6],0x4,0x1012600,29⟩,
  ⟨[11,9,7],0x3,0x83100,30⟩,
  ⟨[11,9,8],0x3,0x80100,31⟩,
  ⟨[11,9,9],0x1,0x0,32⟩,
  ⟨[11,10,6],0x3,0x11700,33⟩,
  ⟨[11,10,7],0x3,0x10100,34⟩,
  ⟨[11,10,8],0x1,0x0,35⟩,
  ⟨[11,10,9],0x1,0x0,36⟩,
  ⟨[11,10,10],0x2,0x100,37⟩,
  ⟨[11,11,5],0x3,0x91700,38⟩,
  ⟨[11,11,6],0x3,0x92800,39⟩,
  ⟨[11,11,7],0x3,0x80b00,40⟩,
  ⟨[11,11,8],0x1,0x0,41⟩]

def gateData14 : Array RowGate := #[
  ⟨[11,11,9],0x2,0x100,42⟩,
  ⟨[11,11,10],0x1,0x0,43⟩,
  ⟨[11,11,11],0x1,0x0,44⟩,
  ⟨[12,8,7],0x3,0x82e00,26⟩,
  ⟨[12,8,8],0x1,0x0,27⟩,
  ⟨[12,9,6],0x3,0x12700,29⟩,
  ⟨[12,9,7],0x1,0x0,30⟩,
  ⟨[12,9,8],0x1,0x0,31⟩,
  ⟨[12,9,9],0x1,0x0,32⟩,
  ⟨[12,10,6],0x1,0x0,33⟩,
  ⟨[12,10,7],0x1,0x0,34⟩,
  ⟨[12,10,8],0x1,0x0,35⟩,
  ⟨[12,10,9],0x1,0x0,36⟩,
  ⟨[12,10,10],0x1,0x0,37⟩,
  ⟨[12,11,5],0x1,0x0,38⟩,
  ⟨[12,11,6],0x1,0x0,39⟩]

def gateData15 : Array RowGate := #[
  ⟨[12,11,7],0x1,0x0,40⟩,
  ⟨[12,11,8],0x1,0x0,41⟩,
  ⟨[12,11,9],0x1,0x0,42⟩,
  ⟨[12,11,10],0x1,0x0,43⟩,
  ⟨[12,11,11],0x1,0x0,44⟩,
  ⟨[12,12,5],0x1,0x0,45⟩,
  ⟨[12,12,6],0x1,0x0,46⟩,
  ⟨[12,12,7],0x1,0x0,47⟩,
  ⟨[12,12,8],0x1,0x0,48⟩,
  ⟨[12,12,9],0x1,0x0,49⟩,
  ⟨[12,12,10],0x1,0x0,50⟩,
  ⟨[12,12,11],0x1,0x0,51⟩,
  ⟨[12,12,12],0x1,0x0,52⟩,
  ⟨[13,8,7],0x1,0x0,26⟩,
  ⟨[13,8,8],0x1,0x0,27⟩,
  ⟨[13,9,6],0x1,0x0,29⟩]

def gateData16 : Array RowGate := #[
  ⟨[13,9,7],0x1,0x0,30⟩,
  ⟨[13,9,8],0x1,0x0,31⟩,
  ⟨[13,9,9],0x1,0x0,32⟩,
  ⟨[13,10,6],0x1,0x0,33⟩,
  ⟨[13,10,7],0x1,0x0,34⟩,
  ⟨[13,10,8],0x1,0x0,35⟩,
  ⟨[13,10,9],0x1,0x0,36⟩,
  ⟨[13,10,10],0x1,0x0,37⟩,
  ⟨[13,11,5],0x1,0x0,38⟩,
  ⟨[13,11,6],0x1,0x0,39⟩,
  ⟨[13,11,7],0x1,0x0,40⟩,
  ⟨[13,11,8],0x1,0x0,41⟩,
  ⟨[13,11,9],0x1,0x0,42⟩,
  ⟨[13,11,10],0x1,0x0,43⟩,
  ⟨[13,11,11],0x1,0x0,44⟩,
  ⟨[13,12,5],0x1,0x0,45⟩]

def gateData17 : Array RowGate := #[
  ⟨[13,12,6],0x1,0x0,46⟩,
  ⟨[13,12,7],0x1,0x0,47⟩,
  ⟨[13,12,8],0x2,0x100,48⟩,
  ⟨[13,12,9],0x2,0x100,49⟩,
  ⟨[13,12,10],0x1,0x0,50⟩,
  ⟨[13,12,11],0x1,0x0,51⟩,
  ⟨[13,12,12],0x1,0x0,52⟩,
  ⟨[13,13,4],0x1,0x0,53⟩,
  ⟨[13,13,5],0x1,0x0,54⟩,
  ⟨[13,13,6],0x1,0x0,55⟩,
  ⟨[13,13,7],0x1,0x0,56⟩,
  ⟨[13,13,8],0x1,0x0,57⟩,
  ⟨[13,13,9],0x1,0x0,58⟩,
  ⟨[13,13,10],0x1,0x0,59⟩,
  ⟨[13,13,11],0x1,0x0,60⟩,
  ⟨[13,13,12],0x1,0x0,61⟩]

def gateData18 : Array RowGate := #[
  ⟨[14,8,7],0x1,0x0,26⟩,
  ⟨[14,8,8],0x1,0x0,27⟩,
  ⟨[14,9,6],0x1,0x0,29⟩,
  ⟨[14,9,7],0x1,0x0,30⟩,
  ⟨[14,9,8],0x1,0x0,31⟩,
  ⟨[14,9,9],0x1,0x0,32⟩,
  ⟨[14,10,6],0x1,0x0,33⟩,
  ⟨[14,10,7],0x1,0x0,34⟩,
  ⟨[14,10,8],0x1,0x0,35⟩,
  ⟨[14,10,9],0x1,0x0,36⟩,
  ⟨[14,10,10],0x1,0x0,37⟩,
  ⟨[14,11,5],0x1,0x0,38⟩,
  ⟨[14,11,6],0x1,0x0,39⟩,
  ⟨[14,11,7],0x1,0x0,40⟩,
  ⟨[14,11,8],0x2,0x100,41⟩,
  ⟨[14,11,9],0x2,0x100,42⟩]

def gateData19 : Array RowGate := #[
  ⟨[14,11,10],0x1,0x0,43⟩,
  ⟨[14,11,11],0x1,0x0,44⟩,
  ⟨[14,12,5],0x1,0x0,45⟩,
  ⟨[14,12,6],0x1,0x0,46⟩,
  ⟨[14,12,7],0x1,0x0,47⟩,
  ⟨[14,12,8],0x1,0x0,48⟩,
  ⟨[14,12,9],0x1,0x0,49⟩,
  ⟨[14,12,10],0x1,0x0,50⟩,
  ⟨[14,12,11],0x1,0x0,51⟩,
  ⟨[14,13,4],0x1,0x0,53⟩,
  ⟨[14,13,5],0x1,0x0,54⟩,
  ⟨[14,13,6],0x1,0x0,55⟩,
  ⟨[14,13,7],0x1,0x0,56⟩,
  ⟨[14,13,8],0x1,0x0,57⟩,
  ⟨[14,13,9],0x1,0x0,58⟩,
  ⟨[14,13,10],0x1,0x0,59⟩]

def gateData20 : Array RowGate := #[
  ⟨[14,14,4],0x1,0x0,63⟩,
  ⟨[14,14,5],0x1,0x0,64⟩,
  ⟨[14,14,6],0x1,0x0,65⟩,
  ⟨[14,14,7],0x1,0x0,66⟩,
  ⟨[14,14,8],0x1,0x0,67⟩,
  ⟨[14,14,9],0x1,0x0,68⟩,
  ⟨[15,8,7],0x1,0x0,26⟩,
  ⟨[15,8,8],0x1,0x0,27⟩,
  ⟨[15,9,6],0x1,0x0,29⟩,
  ⟨[15,9,7],0x1,0x0,30⟩,
  ⟨[15,9,8],0x1,0x0,31⟩,
  ⟨[15,9,9],0x1,0x0,32⟩,
  ⟨[15,10,6],0x1,0x0,33⟩,
  ⟨[15,10,7],0x1,0x0,34⟩,
  ⟨[15,10,8],0x1,0x0,35⟩,
  ⟨[15,10,9],0x1,0x0,36⟩]

def gateData21 : Array RowGate := #[
  ⟨[15,10,10],0x1,0x0,37⟩,
  ⟨[15,11,5],0x1,0x0,38⟩,
  ⟨[15,11,6],0x1,0x0,39⟩,
  ⟨[15,11,7],0x1,0x0,40⟩,
  ⟨[15,11,8],0x1,0x0,41⟩,
  ⟨[15,11,9],0x1,0x0,42⟩,
  ⟨[15,11,10],0x1,0x0,43⟩,
  ⟨[15,12,5],0x1,0x0,45⟩,
  ⟨[15,12,6],0x1,0x0,46⟩,
  ⟨[15,12,7],0x1,0x0,47⟩,
  ⟨[15,12,8],0x1,0x0,48⟩,
  ⟨[15,12,9],0x1,0x0,49⟩,
  ⟨[15,13,4],0x1,0x0,53⟩,
  ⟨[15,13,5],0x1,0x0,54⟩,
  ⟨[15,13,6],0x1,0x0,55⟩,
  ⟨[15,13,7],0x1,0x0,56⟩]

def gateData22 : Array RowGate := #[
  ⟨[15,13,8],0x1,0x0,57⟩,
  ⟨[15,14,4],0x1,0x0,63⟩,
  ⟨[15,14,5],0x1,0x0,64⟩,
  ⟨[15,14,6],0x1,0x0,65⟩,
  ⟨[15,14,7],0x1,0x0,66⟩,
  ⟨[15,15,4],0x1,0x0,74⟩,
  ⟨[15,15,5],0x1,0x0,75⟩,
  ⟨[15,15,6],0x1,0x0,76⟩,
  ⟨[16,8,7],0x1,0x0,26⟩,
  ⟨[16,8,8],0x1,0x0,27⟩,
  ⟨[16,9,6],0x1,0x0,29⟩,
  ⟨[16,9,7],0x1,0x0,30⟩,
  ⟨[16,9,8],0x1,0x0,31⟩,
  ⟨[16,9,9],0x1,0x0,32⟩,
  ⟨[16,10,6],0x1,0x0,33⟩,
  ⟨[16,10,7],0x1,0x0,34⟩]

def gateData23 : Array RowGate := #[
  ⟨[16,10,8],0x1,0x0,35⟩,
  ⟨[16,10,9],0x1,0x0,36⟩,
  ⟨[16,11,5],0x1,0x0,38⟩,
  ⟨[16,11,6],0x1,0x0,39⟩,
  ⟨[16,11,7],0x1,0x0,40⟩,
  ⟨[16,11,8],0x1,0x0,41⟩,
  ⟨[16,12,5],0x1,0x0,45⟩,
  ⟨[16,12,6],0x1,0x0,46⟩,
  ⟨[16,12,7],0x1,0x0,47⟩,
  ⟨[16,13,4],0x1,0x0,53⟩,
  ⟨[16,13,5],0x1,0x0,54⟩,
  ⟨[16,13,6],0x1,0x0,55⟩,
  ⟨[16,14,4],0x1,0x0,63⟩,
  ⟨[16,14,5],0x1,0x0,64⟩,
  ⟨[16,15,4],0x1,0x0,74⟩,
  ⟨[17,8,7],0x1,0x0,26⟩]

def gateData24 : Array RowGate := #[
  ⟨[17,8,8],0x1,0x0,27⟩,
  ⟨[17,9,6],0x1,0x0,29⟩,
  ⟨[17,9,7],0x1,0x0,30⟩,
  ⟨[17,9,8],0x1,0x0,31⟩,
  ⟨[17,10,6],0x1,0x0,33⟩,
  ⟨[17,10,7],0x1,0x0,34⟩,
  ⟨[17,11,5],0x1,0x0,38⟩,
  ⟨[17,11,6],0x1,0x0,39⟩,
  ⟨[17,12,5],0x1,0x0,45⟩,
  ⟨[17,13,4],0x1,0x0,53⟩,
  ⟨[17,17,17],0x1,0x0,113⟩,
  ⟨[18,8,7],0x1,0x0,26⟩,
  ⟨[18,9,6],0x1,0x0,29⟩,
  ⟨[18,17,16],0x1,0x0,112⟩,
  ⟨[18,18,15],0x1,0x0,126⟩,
  ⟨[19,16,16],0x1,0x0,98⟩]

def gateData25 : Array RowGate := #[
  ⟨[19,17,15],0x1,0x0,111⟩,
  ⟨[19,18,14],0x1,0x0,125⟩,
  ⟨[19,19,13],0x1,0x0,137⟩,
  ⟨[20,16,15],0x1,0x0,97⟩,
  ⟨[20,17,14],0x1,0x0,110⟩,
  ⟨[20,18,13],0x1,0x0,124⟩,
  ⟨[20,19,12],0x1,0x0,136⟩,
  ⟨[20,20,11],0x1,0x0,146⟩,
  ⟨[21,15,15],0x1,0x0,85⟩,
  ⟨[21,16,14],0x1,0x0,96⟩,
  ⟨[21,17,13],0x1,0x0,109⟩,
  ⟨[21,18,12],0x1,0x0,123⟩,
  ⟨[21,19,11],0x1,0x0,135⟩,
  ⟨[21,20,10],0x1,0x0,145⟩,
  ⟨[21,21,9],0x1,0x0,153⟩,
  ⟨[22,15,14],0x1,0x0,84⟩]

def gateData26 : Array RowGate := #[
  ⟨[22,16,13],0x1,0x0,95⟩,
  ⟨[22,17,12],0x1,0x0,108⟩,
  ⟨[22,18,11],0x1,0x0,122⟩,
  ⟨[22,19,10],0x1,0x0,134⟩,
  ⟨[22,20,9],0x1,0x0,144⟩,
  ⟨[22,21,8],0x1,0x0,152⟩,
  ⟨[22,22,7],0x1,0x0,158⟩,
  ⟨[23,14,14],0x1,0x0,73⟩,
  ⟨[23,15,13],0x1,0x0,83⟩,
  ⟨[23,16,12],0x1,0x0,94⟩,
  ⟨[23,17,11],0x1,0x0,107⟩,
  ⟨[23,18,10],0x1,0x0,121⟩,
  ⟨[23,19,9],0x1,0x0,133⟩,
  ⟨[23,20,8],0x1,0x0,143⟩,
  ⟨[23,21,7],0x1,0x0,151⟩,
  ⟨[23,22,6],0x1,0x0,157⟩]

def gateData27 : Array RowGate := #[
  ⟨[23,23,5],0x1,0x0,161⟩,
  ⟨[24,14,13],0x1,0x0,72⟩,
  ⟨[24,15,12],0x1,0x0,82⟩,
  ⟨[24,16,11],0x1,0x0,93⟩,
  ⟨[24,17,10],0x1,0x0,106⟩,
  ⟨[24,18,9],0x1,0x0,120⟩,
  ⟨[24,19,8],0x1,0x0,132⟩,
  ⟨[24,20,7],0x1,0x0,142⟩,
  ⟨[24,21,6],0x1,0x0,150⟩,
  ⟨[24,22,5],0x1,0x0,156⟩,
  ⟨[24,23,4],0x1,0x0,160⟩,
  ⟨[24,24,3],0x1,0x0,162⟩,
  ⟨[25,13,13],0x1,0x0,62⟩,
  ⟨[25,14,12],0x1,0x0,71⟩,
  ⟨[25,15,11],0x1,0x0,81⟩,
  ⟨[25,16,10],0x1,0x0,92⟩]

def gateData28 : Array RowGate := #[
  ⟨[25,17,9],0x1,0x0,105⟩,
  ⟨[25,18,8],0x1,0x0,119⟩,
  ⟨[25,19,7],0x1,0x0,131⟩,
  ⟨[25,20,6],0x1,0x0,141⟩,
  ⟨[25,21,5],0x1,0x0,149⟩,
  ⟨[25,22,4],0x1,0x0,155⟩,
  ⟨[25,23,3],0x1,0x0,159⟩,
  ⟨[26,13,12],0x1,0x0,61⟩,
  ⟨[26,14,11],0x1,0x0,70⟩,
  ⟨[26,15,10],0x1,0x0,80⟩,
  ⟨[26,16,9],0x1,0x0,91⟩,
  ⟨[26,17,8],0x1,0x0,104⟩,
  ⟨[26,18,7],0x1,0x0,118⟩,
  ⟨[26,19,6],0x1,0x0,130⟩,
  ⟨[26,20,5],0x1,0x0,140⟩,
  ⟨[26,21,4],0x1,0x0,148⟩]

def gateData29 : Array RowGate := #[
  ⟨[26,22,3],0x1,0x0,154⟩,
  ⟨[27,12,12],0x1,0x0,52⟩,
  ⟨[27,13,11],0x1,0x0,60⟩,
  ⟨[27,14,10],0x1,0x0,69⟩,
  ⟨[27,15,9],0x1,0x0,79⟩,
  ⟨[27,16,8],0x1,0x0,90⟩,
  ⟨[27,17,7],0x1,0x0,103⟩,
  ⟨[27,18,6],0x1,0x0,117⟩,
  ⟨[27,19,5],0x1,0x0,129⟩,
  ⟨[27,20,4],0x1,0x0,139⟩,
  ⟨[27,21,3],0x1,0x0,147⟩,
  ⟨[28,12,11],0x1,0x0,51⟩,
  ⟨[28,13,10],0x1,0x0,59⟩,
  ⟨[28,14,9],0x1,0x0,68⟩,
  ⟨[28,15,8],0x1,0x0,78⟩,
  ⟨[28,16,7],0x1,0x0,89⟩]

def gateData30 : Array RowGate := #[
  ⟨[28,17,6],0x1,0x0,102⟩,
  ⟨[28,18,5],0x1,0x0,116⟩,
  ⟨[28,19,4],0x1,0x0,128⟩,
  ⟨[28,20,3],0x1,0x0,138⟩,
  ⟨[29,11,11],0x1,0x0,44⟩,
  ⟨[29,12,10],0x1,0x0,50⟩,
  ⟨[29,13,9],0x1,0x0,58⟩,
  ⟨[29,14,8],0x1,0x0,67⟩,
  ⟨[29,15,7],0x1,0x0,77⟩,
  ⟨[29,16,6],0x1,0x0,88⟩,
  ⟨[29,17,5],0x1,0x0,101⟩,
  ⟨[29,18,4],0x1,0x0,115⟩,
  ⟨[29,19,3],0x1,0x0,127⟩,
  ⟨[30,11,10],0x1,0x0,43⟩,
  ⟨[30,12,9],0x1,0x0,49⟩,
  ⟨[30,13,8],0x1,0x0,57⟩]

def gateData31 : Array RowGate := #[
  ⟨[30,14,7],0x1,0x0,66⟩,
  ⟨[30,15,6],0x1,0x0,76⟩,
  ⟨[30,16,5],0x1,0x0,87⟩,
  ⟨[30,17,4],0x1,0x0,100⟩,
  ⟨[30,18,3],0x1,0x0,114⟩,
  ⟨[31,10,10],0x1,0x0,37⟩,
  ⟨[31,11,9],0x1,0x0,42⟩,
  ⟨[31,12,8],0x1,0x0,48⟩,
  ⟨[31,13,7],0x1,0x0,56⟩,
  ⟨[31,14,6],0x1,0x0,65⟩,
  ⟨[31,15,5],0x1,0x0,75⟩,
  ⟨[31,16,4],0x1,0x0,86⟩,
  ⟨[31,17,3],0x1,0x0,99⟩,
  ⟨[32,10,9],0x1,0x0,36⟩,
  ⟨[32,11,8],0x1,0x0,41⟩,
  ⟨[32,12,7],0x1,0x0,47⟩]

def gateData32 : Array RowGate := #[
  ⟨[32,13,6],0x1,0x0,55⟩,
  ⟨[32,14,5],0x1,0x0,64⟩,
  ⟨[32,15,4],0x1,0x0,74⟩,
  ⟨[33,9,9],0x1,0x0,32⟩,
  ⟨[33,10,8],0x1,0x0,35⟩,
  ⟨[33,11,7],0x1,0x0,40⟩,
  ⟨[33,12,6],0x1,0x0,46⟩,
  ⟨[33,13,5],0x1,0x0,54⟩,
  ⟨[33,14,4],0x1,0x0,63⟩,
  ⟨[34,9,8],0x1,0x0,31⟩,
  ⟨[34,10,7],0x1,0x0,34⟩,
  ⟨[34,11,6],0x1,0x0,39⟩,
  ⟨[34,12,5],0x1,0x0,45⟩,
  ⟨[34,13,4],0x1,0x0,53⟩,
  ⟨[35,8,8],0x1,0x0,27⟩,
  ⟨[35,9,7],0x1,0x0,30⟩]

def gateData33 : Array RowGate := #[
  ⟨[35,10,6],0x1,0x0,33⟩,
  ⟨[35,11,5],0x1,0x0,38⟩,
  ⟨[36,8,7],0x1,0x0,26⟩,
  ⟨[36,9,6],0x1,0x0,29⟩,
  ⟨[8,7,9,9],0x2,0x100,187⟩,
  ⟨[8,8,8,7],0x2,0xb00,188⟩,
  ⟨[8,8,8,8],0x2,0x100,189⟩,
  ⟨[8,8,8,9],0x2,0x100,190⟩,
  ⟨[9,8,8,7],0x2,0xb00,188⟩,
  ⟨[9,8,8,8],0x1,0x0,189⟩,
  ⟨[9,9,8,7],0x1,0x0,191⟩,
  ⟨[9,9,8,8],0x1,0x0,192⟩,
  ⟨[9,9,9,6],0x2,0x100,193⟩,
  ⟨[9,9,9,7],0x1,0x0,194⟩,
  ⟨[9,9,9,8],0x1,0x0,195⟩,
  ⟨[9,9,9,9],0x1,0x0,196⟩]

def gateData34 : Array RowGate := #[
  ⟨[10,8,8,7],0x1,0x0,188⟩,
  ⟨[10,8,8,8],0x1,0x0,189⟩,
  ⟨[10,9,8,7],0x1,0x0,191⟩,
  ⟨[10,9,8,8],0x1,0x0,192⟩,
  ⟨[10,9,9,6],0x1,0x0,193⟩,
  ⟨[10,9,9,7],0x1,0x0,194⟩,
  ⟨[10,9,9,8],0x1,0x0,195⟩,
  ⟨[10,9,9,9],0x1,0x0,196⟩,
  ⟨[10,10,8,7],0x1,0x0,197⟩,
  ⟨[10,10,8,8],0x1,0x0,198⟩,
  ⟨[10,10,9,6],0x1,0x0,199⟩,
  ⟨[10,10,9,7],0x1,0x0,200⟩,
  ⟨[10,10,9,8],0x1,0x0,201⟩,
  ⟨[10,10,9,9],0x1,0x0,202⟩,
  ⟨[10,10,10,6],0x1,0x0,203⟩,
  ⟨[10,10,10,7],0x1,0x0,204⟩]

def gateData35 : Array RowGate := #[
  ⟨[10,10,10,8],0x1,0x0,205⟩,
  ⟨[10,10,10,9],0x1,0x0,206⟩,
  ⟨[10,11,10,10],0x1,0x0,219⟩,
  ⟨[10,13,12,8],0x1,0x0,274⟩,
  ⟨[10,13,12,9],0x1,0x0,275⟩,
  ⟨[10,14,11,8],0x1,0x0,302⟩,
  ⟨[10,14,11,9],0x1,0x0,303⟩,
  ⟨[11,8,8,7],0x1,0x0,188⟩,
  ⟨[11,8,8,8],0x1,0x0,189⟩,
  ⟨[11,9,8,7],0x1,0x0,191⟩,
  ⟨[11,9,8,8],0x1,0x0,192⟩,
  ⟨[11,9,9,6],0x1,0x0,193⟩,
  ⟨[11,9,9,7],0x1,0x0,194⟩,
  ⟨[11,9,9,8],0x1,0x0,195⟩,
  ⟨[11,9,9,9],0x1,0x0,196⟩,
  ⟨[11,10,8,7],0x1,0x0,197⟩]

def gateData36 : Array RowGate := #[
  ⟨[11,10,9,6],0x1,0x0,199⟩,
  ⟨[11,10,9,8],0x1,0x0,201⟩,
  ⟨[11,10,9,9],0x1,0x0,202⟩,
  ⟨[11,10,10,6],0x1,0x0,203⟩,
  ⟨[11,10,10,7],0x1,0x0,204⟩,
  ⟨[11,10,10,8],0x1,0x0,205⟩,
  ⟨[11,10,10,9],0x1,0x0,206⟩,
  ⟨[11,10,11,11],0x1,0x0,208⟩,
  ⟨[11,11,8,7],0x1,0x0,209⟩,
  ⟨[11,11,8,8],0x1,0x0,210⟩,
  ⟨[11,11,9,6],0x1,0x0,211⟩,
  ⟨[11,11,9,7],0x1,0x0,212⟩,
  ⟨[11,11,9,8],0x1,0x0,213⟩,
  ⟨[11,11,10,6],0x1,0x0,215⟩,
  ⟨[11,11,10,7],0x1,0x0,216⟩,
  ⟨[11,11,11,5],0x1,0x0,220⟩]

def gateData37 : Array RowGate := #[
  ⟨[11,11,11,6],0x1,0x0,221⟩,
  ⟨[11,11,11,7],0x1,0x0,222⟩,
  ⟨[11,11,11,9],0x1,0x0,224⟩,
  ⟨[12,8,8,7],0x1,0x0,188⟩,
  ⟨[12,8,8,8],0x1,0x0,189⟩,
  ⟨[12,9,8,7],0x1,0x0,191⟩,
  ⟨[12,9,8,8],0x1,0x0,192⟩,
  ⟨[12,9,9,6],0x1,0x0,193⟩,
  ⟨[12,9,9,7],0x1,0x0,194⟩,
  ⟨[12,9,9,8],0x1,0x0,195⟩,
  ⟨[12,9,9,9],0x1,0x0,196⟩,
  ⟨[12,10,8,7],0x1,0x0,197⟩,
  ⟨[12,10,9,6],0x1,0x0,199⟩,
  ⟨[12,10,9,8],0x1,0x0,201⟩,
  ⟨[12,10,10,6],0x1,0x0,203⟩,
  ⟨[12,10,10,7],0x1,0x0,204⟩]

def gateData38 : Array RowGate := #[
  ⟨[12,11,8,7],0x1,0x0,209⟩,
  ⟨[12,11,8,8],0x1,0x0,210⟩,
  ⟨[12,11,9,6],0x1,0x0,211⟩,
  ⟨[12,11,9,7],0x1,0x0,212⟩,
  ⟨[12,11,10,6],0x1,0x0,215⟩,
  ⟨[12,11,11,5],0x1,0x0,220⟩,
  ⟨[12,12,8,7],0x1,0x0,227⟩,
  ⟨[12,12,9,6],0x1,0x0,229⟩,
  ⟨[13,8,8,7],0x1,0x0,188⟩,
  ⟨[13,8,8,8],0x1,0x0,189⟩,
  ⟨[13,9,8,7],0x1,0x0,191⟩,
  ⟨[13,9,8,8],0x1,0x0,192⟩,
  ⟨[13,9,9,6],0x1,0x0,193⟩,
  ⟨[13,9,9,7],0x1,0x0,194⟩,
  ⟨[13,10,8,7],0x1,0x0,197⟩,
  ⟨[13,10,9,6],0x1,0x0,199⟩]

def gateData39 : Array RowGate := #[
  ⟨[13,13,13,12],0x1,0x0,287⟩,
  ⟨[14,8,8,7],0x1,0x0,188⟩,
  ⟨[14,13,12,12],0x1,0x0,278⟩,
  ⟨[14,13,13,11],0x1,0x0,286⟩,
  ⟨[14,14,12,11],0x1,0x0,312⟩,
  ⟨[14,14,13,10],0x1,0x0,319⟩,
  ⟨[14,14,14,9],0x1,0x0,325⟩,
  ⟨[15,12,12,12],0x1,0x0,252⟩,
  ⟨[15,13,12,11],0x1,0x0,277⟩,
  ⟨[15,13,13,10],0x1,0x0,285⟩,
  ⟨[15,14,11,11],0x1,0x0,305⟩,
  ⟨[15,14,12,10],0x1,0x0,311⟩,
  ⟨[15,14,13,9],0x1,0x0,318⟩,
  ⟨[15,14,14,8],0x1,0x0,324⟩,
  ⟨[15,15,11,10],0x1,0x0,342⟩,
  ⟨[15,15,12,9],0x1,0x0,347⟩]

def gateData40 : Array RowGate := #[
  ⟨[15,15,13,8],0x1,0x0,352⟩,
  ⟨[15,15,14,7],0x1,0x0,356⟩,
  ⟨[15,15,15,6],0x1,0x0,359⟩,
  ⟨[16,12,12,11],0x1,0x0,251⟩,
  ⟨[16,13,11,11],0x1,0x0,270⟩,
  ⟨[16,13,12,10],0x1,0x0,276⟩,
  ⟨[16,13,13,9],0x1,0x0,284⟩,
  ⟨[16,14,11,10],0x1,0x0,304⟩,
  ⟨[16,14,12,9],0x1,0x0,310⟩,
  ⟨[16,14,13,8],0x1,0x0,317⟩,
  ⟨[16,14,14,7],0x1,0x0,323⟩,
  ⟨[16,15,10,10],0x1,0x0,336⟩,
  ⟨[16,15,11,9],0x1,0x0,341⟩,
  ⟨[16,15,12,8],0x1,0x0,346⟩,
  ⟨[16,15,13,7],0x1,0x0,351⟩,
  ⟨[16,15,14,6],0x1,0x0,355⟩]

def gateData41 : Array RowGate := #[
  ⟨[16,15,15,5],0x1,0x0,358⟩,
  ⟨[16,16,10,9],0x1,0x0,369⟩,
  ⟨[16,16,11,8],0x1,0x0,373⟩,
  ⟨[16,16,12,7],0x1,0x0,376⟩,
  ⟨[16,16,13,6],0x1,0x0,379⟩,
  ⟨[16,16,14,5],0x1,0x0,381⟩,
  ⟨[16,16,15,4],0x1,0x0,382⟩,
  ⟨[17,12,11,11],0x1,0x0,244⟩,
  ⟨[17,12,12,10],0x1,0x0,250⟩,
  ⟨[17,13,11,10],0x1,0x0,269⟩,
  ⟨[17,13,12,9],0x1,0x0,275⟩,
  ⟨[17,13,13,8],0x1,0x0,283⟩,
  ⟨[17,14,10,10],0x1,0x0,298⟩,
  ⟨[17,14,11,9],0x1,0x0,303⟩,
  ⟨[17,14,12,8],0x1,0x0,309⟩,
  ⟨[17,14,13,7],0x1,0x0,316⟩]

def gateData42 : Array RowGate := #[
  ⟨[17,14,14,6],0x1,0x0,322⟩,
  ⟨[17,15,10,9],0x1,0x0,335⟩,
  ⟨[17,15,11,8],0x1,0x0,340⟩,
  ⟨[17,15,12,7],0x1,0x0,345⟩,
  ⟨[17,15,13,6],0x1,0x0,350⟩,
  ⟨[17,15,14,5],0x1,0x0,354⟩,
  ⟨[17,15,15,4],0x1,0x0,357⟩,
  ⟨[17,16,9,9],0x1,0x0,365⟩,
  ⟨[17,16,10,8],0x1,0x0,368⟩,
  ⟨[17,16,11,7],0x1,0x0,372⟩,
  ⟨[17,16,12,6],0x1,0x0,375⟩,
  ⟨[17,16,13,5],0x1,0x0,378⟩,
  ⟨[17,16,14,4],0x1,0x0,380⟩,
  ⟨[17,17,9,8],0x1,0x0,387⟩,
  ⟨[17,17,10,7],0x1,0x0,389⟩,
  ⟨[17,17,11,6],0x1,0x0,391⟩]

def gateData43 : Array RowGate := #[
  ⟨[17,17,12,5],0x1,0x0,392⟩,
  ⟨[17,17,13,4],0x1,0x0,393⟩,
  ⟨[18,11,11,11],0x1,0x0,226⟩,
  ⟨[18,12,11,10],0x1,0x0,243⟩,
  ⟨[18,12,12,9],0x1,0x0,249⟩,
  ⟨[18,13,10,10],0x1,0x0,263⟩,
  ⟨[18,13,11,9],0x1,0x0,268⟩,
  ⟨[18,13,12,8],0x1,0x0,274⟩,
  ⟨[18,13,13,7],0x1,0x0,282⟩,
  ⟨[18,14,10,9],0x1,0x0,297⟩,
  ⟨[18,14,11,8],0x1,0x0,302⟩,
  ⟨[18,14,12,7],0x1,0x0,308⟩,
  ⟨[18,14,13,6],0x1,0x0,315⟩,
  ⟨[18,14,14,5],0x1,0x0,321⟩,
  ⟨[18,15,9,9],0x1,0x0,331⟩,
  ⟨[18,15,10,8],0x1,0x0,334⟩]

def gateData44 : Array RowGate := #[
  ⟨[18,15,11,7],0x1,0x0,339⟩,
  ⟨[18,15,12,6],0x1,0x0,344⟩,
  ⟨[18,15,13,5],0x1,0x0,349⟩,
  ⟨[18,15,14,4],0x1,0x0,353⟩,
  ⟨[18,16,9,8],0x1,0x0,364⟩,
  ⟨[18,16,10,7],0x1,0x0,367⟩,
  ⟨[18,16,11,6],0x1,0x0,371⟩,
  ⟨[18,16,12,5],0x1,0x0,374⟩,
  ⟨[18,16,13,4],0x1,0x0,377⟩,
  ⟨[18,17,8,8],0x1,0x0,384⟩,
  ⟨[18,17,9,7],0x1,0x0,386⟩,
  ⟨[18,17,10,6],0x1,0x0,388⟩,
  ⟨[18,17,11,5],0x1,0x0,390⟩,
  ⟨[18,18,8,7],0x1,0x0,395⟩,
  ⟨[18,18,9,6],0x1,0x0,396⟩,
  ⟨[19,11,11,10],0x1,0x0,225⟩]

def gateData45 : Array RowGate := #[
  ⟨[19,12,10,10],0x1,0x0,237⟩,
  ⟨[19,12,11,9],0x1,0x0,242⟩,
  ⟨[19,12,12,8],0x1,0x0,248⟩,
  ⟨[19,13,10,9],0x1,0x0,262⟩,
  ⟨[19,13,11,8],0x1,0x0,267⟩,
  ⟨[19,13,12,7],0x1,0x0,273⟩,
  ⟨[19,13,13,6],0x1,0x0,281⟩,
  ⟨[19,14,9,9],0x1,0x0,293⟩,
  ⟨[19,14,10,8],0x1,0x0,296⟩,
  ⟨[19,14,11,7],0x1,0x0,301⟩,
  ⟨[19,14,12,6],0x1,0x0,307⟩,
  ⟨[19,14,13,5],0x1,0x0,314⟩,
  ⟨[19,14,14,4],0x1,0x0,320⟩,
  ⟨[19,15,9,8],0x1,0x0,330⟩,
  ⟨[19,15,10,7],0x1,0x0,333⟩,
  ⟨[19,15,11,6],0x1,0x0,338⟩]

def gateData46 : Array RowGate := #[
  ⟨[19,15,12,5],0x1,0x0,343⟩,
  ⟨[19,15,13,4],0x1,0x0,348⟩,
  ⟨[19,16,8,8],0x1,0x0,361⟩,
  ⟨[19,16,9,7],0x1,0x0,363⟩,
  ⟨[19,16,10,6],0x1,0x0,366⟩,
  ⟨[19,16,11,5],0x1,0x0,370⟩,
  ⟨[19,17,8,7],0x1,0x0,383⟩,
  ⟨[19,17,9,6],0x1,0x0,385⟩,
  ⟨[20,11,10,10],0x1,0x0,219⟩,
  ⟨[20,11,11,9],0x1,0x0,224⟩,
  ⟨[20,12,10,9],0x1,0x0,236⟩,
  ⟨[20,12,11,8],0x1,0x0,241⟩,
  ⟨[20,12,12,7],0x1,0x0,247⟩,
  ⟨[20,13,9,9],0x1,0x0,258⟩,
  ⟨[20,13,10,8],0x1,0x0,261⟩,
  ⟨[20,13,11,7],0x1,0x0,266⟩]

def gateData47 : Array RowGate := #[
  ⟨[20,13,12,6],0x1,0x0,272⟩,
  ⟨[20,13,13,5],0x1,0x0,280⟩,
  ⟨[20,14,9,8],0x1,0x0,292⟩,
  ⟨[20,14,10,7],0x1,0x0,295⟩,
  ⟨[20,14,11,6],0x1,0x0,300⟩,
  ⟨[20,14,12,5],0x1,0x0,306⟩,
  ⟨[20,14,13,4],0x1,0x0,313⟩,
  ⟨[20,15,8,8],0x1,0x0,327⟩,
  ⟨[20,15,9,7],0x1,0x0,329⟩,
  ⟨[20,15,10,6],0x1,0x0,332⟩,
  ⟨[20,15,11,5],0x1,0x0,337⟩,
  ⟨[20,16,8,7],0x1,0x0,360⟩,
  ⟨[20,16,9,6],0x1,0x0,362⟩,
  ⟨[21,10,10,10],0x1,0x0,207⟩,
  ⟨[21,11,10,9],0x1,0x0,218⟩,
  ⟨[21,11,11,8],0x1,0x0,223⟩]

def gateData48 : Array RowGate := #[
  ⟨[21,12,9,9],0x1,0x0,232⟩,
  ⟨[21,12,10,8],0x1,0x0,235⟩,
  ⟨[21,12,11,7],0x1,0x0,240⟩,
  ⟨[21,12,12,6],0x1,0x0,246⟩,
  ⟨[21,13,9,8],0x1,0x0,257⟩,
  ⟨[21,13,10,7],0x1,0x0,260⟩,
  ⟨[21,13,11,6],0x1,0x0,265⟩,
  ⟨[21,13,12,5],0x1,0x0,271⟩,
  ⟨[21,13,13,4],0x1,0x0,279⟩,
  ⟨[21,14,8,8],0x1,0x0,289⟩,
  ⟨[21,14,9,7],0x1,0x0,291⟩,
  ⟨[21,14,10,6],0x1,0x0,294⟩,
  ⟨[21,14,11,5],0x1,0x0,299⟩,
  ⟨[21,15,8,7],0x1,0x0,326⟩,
  ⟨[21,15,9,6],0x1,0x0,328⟩,
  ⟨[22,10,10,9],0x1,0x0,206⟩]

def gateData49 : Array RowGate := #[
  ⟨[22,11,9,9],0x1,0x0,214⟩,
  ⟨[22,11,10,8],0x1,0x0,217⟩,
  ⟨[22,11,11,7],0x1,0x0,222⟩,
  ⟨[22,12,9,8],0x1,0x0,231⟩,
  ⟨[22,12,10,7],0x1,0x0,234⟩,
  ⟨[22,12,11,6],0x1,0x0,239⟩,
  ⟨[22,12,12,5],0x1,0x0,245⟩,
  ⟨[22,13,8,8],0x1,0x0,254⟩,
  ⟨[22,13,9,7],0x1,0x0,256⟩,
  ⟨[22,13,10,6],0x1,0x0,259⟩,
  ⟨[22,13,11,5],0x1,0x0,264⟩,
  ⟨[22,14,8,7],0x1,0x0,288⟩,
  ⟨[22,14,9,6],0x1,0x0,290⟩,
  ⟨[23,10,9,9],0x1,0x0,202⟩,
  ⟨[23,10,10,8],0x1,0x0,205⟩,
  ⟨[23,11,9,8],0x1,0x0,213⟩]

def gateData50 : Array RowGate := #[
  ⟨[23,11,10,7],0x1,0x0,216⟩,
  ⟨[23,11,11,6],0x1,0x0,221⟩,
  ⟨[23,12,8,8],0x1,0x0,228⟩,
  ⟨[23,12,9,7],0x1,0x0,230⟩,
  ⟨[23,12,10,6],0x1,0x0,233⟩,
  ⟨[23,12,11,5],0x1,0x0,238⟩,
  ⟨[23,13,8,7],0x1,0x0,253⟩,
  ⟨[23,13,9,6],0x1,0x0,255⟩,
  ⟨[24,9,9,9],0x1,0x0,196⟩,
  ⟨[24,10,9,8],0x1,0x0,201⟩,
  ⟨[24,10,10,7],0x1,0x0,204⟩,
  ⟨[24,11,8,8],0x1,0x0,210⟩,
  ⟨[24,11,9,7],0x1,0x0,212⟩,
  ⟨[24,11,10,6],0x1,0x0,215⟩,
  ⟨[24,11,11,5],0x1,0x0,220⟩,
  ⟨[24,12,8,7],0x1,0x0,227⟩]

def gateData51 : Array RowGate := #[
  ⟨[24,12,9,6],0x1,0x0,229⟩,
  ⟨[25,9,9,8],0x1,0x0,195⟩,
  ⟨[25,10,8,8],0x1,0x0,198⟩,
  ⟨[25,10,9,7],0x1,0x0,200⟩,
  ⟨[25,10,10,6],0x1,0x0,203⟩,
  ⟨[25,11,8,7],0x1,0x0,209⟩,
  ⟨[25,11,9,6],0x1,0x0,211⟩,
  ⟨[26,9,8,8],0x1,0x0,192⟩,
  ⟨[26,9,9,7],0x1,0x0,194⟩,
  ⟨[26,10,8,7],0x1,0x0,197⟩,
  ⟨[26,10,9,6],0x1,0x0,199⟩,
  ⟨[27,8,8,8],0x1,0x0,189⟩,
  ⟨[27,9,8,7],0x1,0x0,191⟩,
  ⟨[27,9,9,6],0x1,0x0,193⟩,
  ⟨[28,8,8,7],0x1,0x0,188⟩,
  ⟨[7,10,13,12,9],0x1,0x0,564⟩]

def gateData52 : Array RowGate := #[
  ⟨[7,10,14,11,9],0x1,0x0,566⟩,
  ⟨[8,8,8,8,7],0x1,0x0,533⟩,
  ⟨[8,8,8,8,8],0x1,0x0,534⟩,
  ⟨[8,10,13,12,8],0x1,0x0,563⟩,
  ⟨[8,10,14,11,8],0x1,0x0,565⟩,
  ⟨[8,11,10,11,11],0x1,0x0,583⟩,
  ⟨[9,8,7,9,9],0x1,0x0,532⟩,
  ⟨[9,8,8,8,7],0x1,0x0,533⟩,
  ⟨[9,8,8,8,8],0x1,0x0,534⟩,
  ⟨[9,8,8,8,9],0x1,0x0,535⟩,
  ⟨[9,9,8,8,7],0x1,0x0,536⟩,
  ⟨[9,9,9,9,6],0x1,0x0,540⟩,
  ⟨[9,11,11,11,9],0x1,0x0,594⟩,
  ⟨[10,8,8,8,7],0x1,0x0,533⟩,
  ⟨[10,10,11,10,10],0x1,0x0,562⟩,
  ⟨[11,11,10,10,9],0x1,0x0,582⟩]

def gateData53 : Array RowGate := #[
  ⟨[11,11,11,11,7],0x1,0x0,593⟩,
  ⟨[12,10,10,10,9],0x1,0x0,561⟩,
  ⟨[12,11,10,9,9],0x1,0x0,578⟩,
  ⟨[12,11,10,10,8],0x1,0x0,581⟩,
  ⟨[12,11,11,9,8],0x1,0x0,588⟩,
  ⟨[12,11,11,10,7],0x1,0x0,590⟩,
  ⟨[12,11,11,11,6],0x1,0x0,592⟩,
  ⟨[12,12,9,9,9],0x1,0x0,602⟩,
  ⟨[12,12,10,9,8],0x1,0x0,605⟩,
  ⟨[12,12,10,10,7],0x1,0x0,607⟩,
  ⟨[12,12,11,8,8],0x1,0x0,609⟩,
  ⟨[12,12,11,9,7],0x1,0x0,611⟩,
  ⟨[12,12,11,10,6],0x1,0x0,612⟩,
  ⟨[12,12,11,11,5],0x1,0x0,613⟩,
  ⟨[12,12,12,8,7],0x1,0x0,614⟩,
  ⟨[12,12,12,9,6],0x1,0x0,615⟩]

def gateData54 : Array RowGate := #[
  ⟨[13,10,10,9,9],0x1,0x0,557⟩,
  ⟨[13,10,10,10,8],0x1,0x0,560⟩,
  ⟨[13,11,9,9,9],0x1,0x0,574⟩,
  ⟨[13,11,10,9,8],0x1,0x0,577⟩,
  ⟨[13,11,10,10,7],0x1,0x0,580⟩,
  ⟨[13,11,11,8,8],0x1,0x0,585⟩,
  ⟨[13,11,11,9,7],0x1,0x0,587⟩,
  ⟨[13,11,11,10,6],0x1,0x0,589⟩,
  ⟨[13,11,11,11,5],0x1,0x0,591⟩,
  ⟨[13,12,9,9,8],0x1,0x0,601⟩,
  ⟨[13,12,10,10,6],0x1,0x0,606⟩,
  ⟨[13,12,11,8,7],0x1,0x0,608⟩,
  ⟨[13,12,11,9,6],0x1,0x0,610⟩,
  ⟨[13,13,9,8,8],0x1,0x0,619⟩,
  ⟨[13,13,9,9,7],0x1,0x0,621⟩,
  ⟨[13,13,10,8,7],0x1,0x0,622⟩]

def gateData55 : Array RowGate := #[
  ⟨[13,13,10,9,6],0x1,0x0,623⟩,
  ⟨[14,10,9,9,9],0x1,0x0,551⟩,
  ⟨[14,10,10,9,8],0x1,0x0,556⟩,
  ⟨[14,10,10,10,7],0x1,0x0,559⟩,
  ⟨[14,11,9,9,8],0x1,0x0,573⟩,
  ⟨[14,11,10,10,6],0x1,0x0,579⟩,
  ⟨[14,11,11,8,7],0x1,0x0,584⟩,
  ⟨[14,11,11,9,6],0x1,0x0,586⟩,
  ⟨[14,12,9,8,8],0x1,0x0,598⟩,
  ⟨[14,12,9,9,7],0x1,0x0,600⟩,
  ⟨[14,12,10,8,7],0x1,0x0,603⟩,
  ⟨[14,12,10,9,6],0x1,0x0,604⟩,
  ⟨[14,13,8,8,8],0x1,0x0,617⟩,
  ⟨[14,13,9,8,7],0x1,0x0,618⟩,
  ⟨[14,13,9,9,6],0x1,0x0,620⟩,
  ⟨[14,14,8,8,7],0x1,0x0,625⟩]

def gateData56 : Array RowGate := #[
  ⟨[15,9,9,9,9],0x1,0x0,543⟩,
  ⟨[15,10,9,9,8],0x1,0x0,550⟩,
  ⟨[15,10,10,8,8],0x1,0x0,553⟩,
  ⟨[15,10,10,9,7],0x1,0x0,555⟩,
  ⟨[15,10,10,10,6],0x1,0x0,558⟩,
  ⟨[15,11,9,8,8],0x1,0x0,570⟩,
  ⟨[15,11,9,9,7],0x1,0x0,572⟩,
  ⟨[15,11,10,8,7],0x1,0x0,575⟩,
  ⟨[15,11,10,9,6],0x1,0x0,576⟩,
  ⟨[15,12,8,8,8],0x1,0x0,596⟩,
  ⟨[15,12,9,8,7],0x1,0x0,597⟩,
  ⟨[15,12,9,9,6],0x1,0x0,599⟩,
  ⟨[15,13,8,8,7],0x1,0x0,616⟩,
  ⟨[16,9,9,9,8],0x1,0x0,542⟩,
  ⟨[16,10,9,8,8],0x1,0x0,547⟩,
  ⟨[16,10,9,9,7],0x1,0x0,549⟩]

def gateData57 : Array RowGate := #[
  ⟨[16,10,10,8,7],0x1,0x0,552⟩,
  ⟨[16,10,10,9,6],0x1,0x0,554⟩,
  ⟨[16,11,8,8,8],0x1,0x0,568⟩,
  ⟨[16,11,9,8,7],0x1,0x0,569⟩,
  ⟨[16,11,9,9,6],0x1,0x0,571⟩,
  ⟨[16,12,8,8,7],0x1,0x0,595⟩,
  ⟨[17,9,9,8,8],0x1,0x0,539⟩,
  ⟨[17,9,9,9,7],0x1,0x0,541⟩,
  ⟨[17,10,8,8,8],0x1,0x0,545⟩,
  ⟨[17,10,9,8,7],0x1,0x0,546⟩,
  ⟨[17,10,9,9,6],0x1,0x0,548⟩,
  ⟨[17,11,8,8,7],0x1,0x0,567⟩,
  ⟨[18,9,8,8,8],0x1,0x0,537⟩,
  ⟨[18,9,9,8,7],0x1,0x0,538⟩,
  ⟨[18,9,9,9,6],0x1,0x0,540⟩,
  ⟨[18,10,8,8,7],0x1,0x0,544⟩]

def gateData58 : Array RowGate := #[
  ⟨[19,8,8,8,8],0x1,0x0,534⟩,
  ⟨[19,9,8,8,7],0x1,0x0,536⟩,
  ⟨[20,8,8,8,7],0x1,0x0,533⟩,
  ⟨[9,9,8,7,9,9],0x1,0x0,838⟩,
  ⟨[9,9,8,8,8,9],0x1,0x0,841⟩,
  ⟨[9,9,9,9,9,6],0x1,0x0,843⟩,
  ⟨[10,9,8,8,8,8],0x1,0x0,840⟩,
  ⟨[10,9,9,8,8,7],0x1,0x0,842⟩,
  ⟨[10,10,8,8,8,7],0x1,0x0,845⟩,
  ⟨[11,8,8,8,8,8],0x1,0x0,834⟩,
  ⟨[11,9,8,8,8,7],0x1,0x0,839⟩,
  ⟨[12,8,8,8,8,7],0x1,0x0,833⟩]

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
  | _ => default

def gateCount : ℕ := 940
def rootIDs : List ℕ := [186,508,500,492,483,474,464,454,443,185,776,758,737,712,689,525,732,707,684,520,678,662,514,507,499,491,482,473,463,453,442,184,872,861,814,805,794,780,762,741,716,529,790,775,757,736,711,688,524,753,731,706,683,519,701,677,661,513,656,506,498,490,481,472,462,452,441,432,183,933,926,922,916,907,894,829,913,904,891,880,826,887,876,822,863,816,807,796,782,764,743,718,531,900,885,874,820,871,860,813,804,793,779,761,740,715,528,854,801,789,774,756,735,710,687,523,771,752,730,705,682,518,726,700,676,660,512,672,655,505,642,497,489,480,471,461,451,440,431,182,939,938,936,930,935,929,927,923,917,908,895,830,931,925,921,915,906,893,828,912,903,890,879,825,886,875,821,862,815,806,795,781,763,742,717,530,919,911,902,889,878,824,899,832,831,819,870,859,812,803,792,778,760,739,714,527,883,868,857,810,853,800,788,773,755,734,709,686,522,848,786,770,751,729,704,681,517,748,725,699,675,659,511,696,671,654,504,650,641,496,488,479,470,460,450,439,430,422,181,937,934,928,932,924,920,914,905,892,827,918,910,901,888,877,823,898,836,835,818,869,858,811,802,791,777,759,738,713,526,909,897,884,873,817,882,867,856,809,852,799,787,772,754,733,708,685,521,865,851,798,837,785,769,750,728,703,680,516,767,747,724,698,674,658,510,722,695,670,653,503,667,649,640,495,637,487,478,469,459,449,438,429,421,180,896,881,866,855,808,864,850,797,844,784,768,749,727,702,679,515,849,847,783,766,746,723,697,673,657,509,745,721,694,669,652,502,692,666,648,639,494,646,636,486,630,477,468,458,448,437,428,420,414,179,846,765,744,720,693,668,651,501,719,691,665,647,638,493,664,645,635,485,633,629,476,467,457,447,436,427,419,413,178,690,663,644,634,484,643,632,628,475,627,466,456,446,435,426,418,412,407,177,631,626,465,624,455,445,434,425,417,411,406,176,444,433,424,416,410,405,402,175,423,415,409,404,401,174,408,403,400,398,173,399,397,172,394,171,170,169,168,167,166,165,164,163,25]

end ToroidalSide51Irreducible

namespace ToroidalSide51Irreducible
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

theorem gateBlocks (b:ℕ) (h:b<59) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<940:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide51Irreducible

namespace ToroidalSide51Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 51 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 25 2 0 51

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 51 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>51 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=51) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>51 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 25 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide51Irreducible

namespace ToroidalSide51Irreducible
open ToroidalSide51Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=51 ∧ 0 < width (gateData id).cap 0)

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

theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [51,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=51 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide51Irreducible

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

namespace ToroidalSide51Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 51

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

end ToroidalSide51Strong

namespace ToroidalSide51Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 51 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [51,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[51,0,0,0] := hist_initial 3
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
    (win : Wins sizes [51,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide51Strong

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

namespace ToroidalSide51Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide51Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→51 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>51 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [51,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=51)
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
  change c.sum=51 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>51 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    simpa [f] using separated i j ne (on i hi) (on j hj)
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  obtain ⟨w,ord,win⟩:=winner s mem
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=51)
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

end ToroidalSide51Irreducible

namespace ToroidalSide51Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide51Strong
theorem shape51 (A : K→Finset K) (mass : (∑i,(A i).card)=51)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) :=
  shape_of_wins winner A mass two
end ToroidalSide51Irreducible

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := ToroidalSide51Irreducible.shape51
