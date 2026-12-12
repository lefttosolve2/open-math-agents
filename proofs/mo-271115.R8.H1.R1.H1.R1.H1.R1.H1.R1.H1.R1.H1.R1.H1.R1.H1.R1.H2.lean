import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Place the column populations at side 52.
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

namespace ToroidalSide52Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (52*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t : ℕ) : Prop := (t ≤ 7 ∧ p+2*t ≤ 17) ∨ (1 ≤ t ∧ t ≤ 4 ∧ p+2*t ≤ 18) ∨ (t=8 ∧ p=0)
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

end ToroidalSide52Strong

namespace ToroidalSide52Irreducible
open ToroidalSide52Strong
structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited
def width (word t : ℕ) : ℕ := if t<9 then (word >>> (6*t))%64 else 0
def shape (r p t : ℕ) : State :=
  let y:=52-r-2*p-3*t
  [52-(y+p+t),y,p,t]
def smallMove (r a p t : ℕ) (prices : ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=52-r-2*p-3*t
  let (b,c,d):=prices
  let bound:=a*(b*y+c*p+d*t)
  decide (r+2*p+3*t ≤ 52 ∧ (t=0 ∨ bound<52*d)) &&
    (List.range (min p a+1)).all (fun j=>
      let first:=width nextCap (t+j)-(p-j)
      decide (min (a-j) y < first ∨ bound<52*(b*first+c*j)))
private theorem expand_score (a x y p t e f g k b c d : ℕ) :
    score 3 a [x,y,p,t] [e,f,g,k] [0,b,c,d] =
      ((52*(b*f+c*g+d*k):ℕ):ℤ) - ((a*(b*y+c*p+d*t):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(52*(e:ℤ)-a*x)+(b:ℤ)*(52*f-a*y)+(c:ℤ)*(52*g-a*p)+(d:ℤ)*(52*k-a*t)=_
  push_cast
  ring
private theorem move_wins (a : ℕ) (rest : List ℕ) (p t b c d nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t (b,c,d) nextCap=true)
    (after : ∀p' t', p'< width nextCap t' → Wins rest (shape rest.sum p' t')) :
    Wins (a::rest) (shape (a+rest.sum) p t) := by
  let y:=52-(a+rest.sum)-2*p-3*t
  let x:=52-(y+p+t)
  let bound:=a*(b*y+c*p+d*t)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t ≤ 52 ∧ (t=0 ∨ bound<52*d) := of_decide_eq_true ok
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
  have sc : 52*(b*f+c*g+d*k) ≤ bound := by
    have z : ((52*(b*f+c*g+d*k):ℕ):ℤ)≤((a*(b*y+c*p+d*t):ℕ):ℤ) := by omega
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
  change min (a-g) y < width nextCap (t+g)-(p-g) ∨ bound<52*(b*(width nextCap (t+g)-(p-g))+c*g) at rule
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
end ToroidalSide52Irreducible

namespace ToroidalSide52Irreducible
def coeffs : Array (ℕ×ℕ×ℕ) := #[(1,1,0),(1,3,0),(1,2,0),(12,215,0),(1,4,0),(2,7,0),(13,204,0),(5,117,0),(2,5,0),(3,7,0),(1,1,6),(11,218,0),(1,17,0),(1,16,0),(12,163,0),(13,152,0),(2,29,0),(1,1,5),(1,2,5),(10,191,0),(11,186,0),(9,208,0),(1,3,5),(5,74,0),(11,134,0),(6,61,0),(10,157,0),(2,49,0),(1,1,4),(1,18,0),(40,299,0),(53,273,0),(5,6,0),(29,308,0),(43,284,0),(57,260,0),(16,315,0),(31,293,0),(46,271,0),(4,5,0),(17,300,0),(33,280,0),(49,260,0),(5,8,0),(2,3,0),(1,1,9),(3,5,26),(4,7,35),(5,39,0),(29,322,0),(43,298,0),(8,165,0),(31,308,0),(23,143,0),(1,1,8),(1,1,7),(1,2,8),(2,9,18),(2,3,16),(1,1,10),(1,2,9),(37,288,0),(27,299,0),(40,273,0),(15,308,0),(29,284,0),(43,260,0),(16,293,0),(31,271,0),(46,249,0),(4,7,25),(4,7,24),(1,2,7),(5,9,0),(3,5,21),(4,7,27),(3,5,23),(4,7,0),(1,11,11),(9,104,0),(15,322,0),(29,298,0),(4,77,0),(31,286,0),(1,3,7),(2,5,15),(2,5,16),(12,143,129),(2,5,17),(1,3,9),(25,288,0),(14,299,0),(9,91,0),(1,3,10),(15,284,0),(29,260,0),(1,3,11),(2,5,14),(11,140,107),(1,3,8),(23,264,0),(13,276,0),(25,248,0),(7,130,0),(3,26,0),(5,82,0),(29,222,0),(8,117,0),(31,212,0),(1,1,11),(1,4,8),(13,288,0),(2,39,0),(3,52,0),(1,22,0),(13,248,0),(7,117,0),(1,20,0),(14,247,0),(15,236,0),(7,104,0),(1,5,0),(2,9,0),(1,4,7),(12,275,0),(57,128,0),(4,3,0),(1,1,3),(5,4,0),(4,5,15),(4,5,16),(2,3,10),(1,2,6),(5,6,23),(4,5,18),(5,6,25),(2,3,12),(1,5,10),(6,7,32),(5,6,26),(6,7,36),(1,1,13),(7,8,43),(4,5,24),(3,4,23),(1,3,12),(1,22,29),(8,9,0),(7,9,51),(7,8,48),(4,5,28),(3,4,27),(1,1,12),(1,4,15),(1,1,18),(7,9,57),(7,9,56),(4,5,31),(1,2,12),(6,7,54),(7,9,62),(7,9,61),(1,2,13),(5,6,50),(6,7,58),(1,1,15),(1,1,14),(66,299,0),(4,5,45),(5,6,54),(4,5,43),(1,1,17),(57,308,0),(46,315,0),(61,293,0),(76,271,0),(31,105,463),(4,5,51),(33,320,0),(49,300,0),(13,56,0),(81,260,0),(17,80,270),(33,76,493),(18,323,0),(7,61,0),(52,287,0),(69,269,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x110620b34f452,0x0,0⟩,
  ⟨[2],0x1,0x0,0⟩,
  ⟨[3],0xc,0x0,0⟩,
  ⟨[4],0xc51c9310,0x1c11110000000000000000000000000000000000000000000000000000001c1c1c1c11000000000000000000000000000000000000000000000000001c1c1c1c1c1c1c00000000000000000000000000000000000000000000001c1c1c1c1c1c1c1c1c00000000000000000000000000000000000000007f7f1c1c1c1c1c1c1c1c1c1c000000000000000000000000000000007e7d0000000000000000000000000000,0⟩,
  ⟨[5],0x8624b390,0xa0a000000000000000000000000000000000000000000000000000084110a0a0a0a0000000000000000000000000000000000000000000000831111111111110a0a000000000000000000000000000000000000000000821c1c11111111111111110000000000000000000000000000000000001c811c1c1c1c1c11111111111111000000000000000000000000000000007e800000000000000000000000000000,0⟩,
  ⟨[6],0x4520a34f,0x2d000000000000000000000000000000000000000000000000000000893737363600000000000000000000000000000000000000000000000088480a0a37373737000000000000000000000000000000000000000000008711110a0a0a0a0a0a370000000000000000000000000000000000000086851111111111110a0a0a0a0a0000000000000000000000000000000000800000000000000000000000000000,0⟩,
  ⟨[7],0x4318930f,0x8d00000000000000000000000000000000000000000000000000000000003b3b3b00000000000000000000000000000000000000000000000000003c363636362d00000000000000000000000000000000000000000000008c0a3737373737363600000000000000000000000000000000000000008b8a0a0a0a0a0a0a373737370000000000000000000000000000000000800000000000000000000000000000,0⟩,
  ⟨[8],0x314830e,0x928d8d000000000000000000000000000000000000000000000000000000913b3b3b6d000000000000000000000000000000000000000000000000903c3636362d2d2d00000000000000000000000000000000000000008f8c8e3737373737373636360000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x11072cd,0x9a000000000000000000000000000000000000000000000000000000009998988d00000000000000000000000000000000000000000000000000972d2d3b3b3b3b0000000000000000000000000000000000000000009695943736363636362d2d0000000000000000000000000000000000000000000093000000000000000000,0⟩,
  ⟨[10],0x528d,0x9e6d6d6d98000000000000000000000000000000000000000000009d9c9b362d2d2d2d3b3b0000000000000000000000000000000000000000000093930000000000000000,0⟩,
  ⟨[11],0x424c,0xa28d8d8d0000000000000000000000000000000000000000000000a1a09f2d3b3b3b3b6d0000000000000000000000000000000000000000000093930000000000000000,0⟩,
  ⟨[12],0x31cc,0xa6a5a500000000000000000000000000000000000000000000000000a4a33b6d6d6d980000000000000000000000000000000000000000000093930000000000000000,0⟩,
  ⟨[13],0x21cb,0xabab00000000000000000000000000000000000000000000000000aaa9a89898988d0000000000000000000000000000000000000000000093930000a70000000000,0⟩,
  ⟨[14],0x7,0x4ac00000000,0⟩,
  ⟨[15],0x14a,0xb18db0a6a60000000000000000000000000000000000000000000093930000afaead000000,0⟩,
  ⟨[16],0x10a,0xa6b7b6a50000000000000000000000000000000000000000000093930000b5b4b3b20000,0⟩]

def gateData1 : Array RowGate := #[
  ⟨[17],0x6,0xbbbab9b800,0⟩,
  ⟨[18],0x1,0x0,0⟩,
  ⟨[19],0x1,0x0,0⟩,
  ⟨[20],0x1,0x0,0⟩,
  ⟨[21],0x1,0x0,0⟩,
  ⟨[22],0x1,0x0,0⟩,
  ⟨[23],0x1,0x0,0⟩,
  ⟨[24],0x1,0x0,0⟩,
  ⟨[25],0x1,0x0,0⟩,
  ⟨[26],0x1,0x0,0⟩,
  ⟨[52],0x1,0x0,0⟩,
  ⟨[8,7],0x318a,0x484837000000000000000000000000000000000000000000000000000047460a0a37370000000000000000000000000000000000000000000002022b00000000000000,6⟩,
  ⟨[8,8],0x2189,0x4837000000000000000000000000000000000000000000000000000054480a0a0a37000000000000000000000000000000000000000000000002022b000000000000,7⟩,
  ⟨[9,6],0x318a,0x3a392d0000000000000000000000000000000000000000000000000000383837373736000000000000000000000000000000000000000000002c2c2b2c000000000000,5⟩,
  ⟨[9,7],0x1149,0x360000000000000000000000000000000000000000000000000000004b4a3737370000000000000000000000000000000000000000000000020249000000000000,6⟩,
  ⟨[9,8],0x1108,0x3600000000000000000000000000000000000000000000000000000000553737370000000000000000000000000000000000000000000000000202490000000000,7⟩]

def gateData2 : Array RowGate := #[
  ⟨[9,9],0x108,0x616137370000000000000000000000000000000000000000000000000202024d00000000,8⟩,
  ⟨[9,11],0xc6,0x7b7b370000000000000000000000000000000000000000000000000000010101000000,10⟩,
  ⟨[10,6],0x1149,0x3b000000000000000000000000000000000000000000000000000000383636363600000000000000000000000000000000000000000000002c2b2c2b0000000000,5⟩,
  ⟨[10,7],0x109,0x4c3836360000000000000000000000000000000000000000000000020249490000000000,6⟩,
  ⟨[10,8],0xc7,0x5636360000000000000000000000000000000000000000000000000002494d00000000,7⟩,
  ⟨[10,9],0x107,0x635562360000000000000000000000000000000000000000000000000002024d02000000,8⟩,
  ⟨[10,10],0xc6,0x6e6e370000000000000000000000000000000000000000000000000000010109000000,9⟩,
  ⟨[11,5],0x14a,0x2f2e2d2d2d000000000000000000000000000000000000000000002c2b2b2c2b0000000000,4⟩,
  ⟨[11,6],0x109,0x3c2d2d2d00000000000000000000000000000000000000000000002c2b2b2b2c00000000,5⟩,
  ⟨[11,7],0x108,0x3c3c4e2d0000000000000000000000000000000000000000000000000249494d00000000,6⟩,
  ⟨[11,8],0x108,0x5958572d0000000000000000000000000000000000000000000000000202494d02000000,7⟩,
  ⟨[11,9],0x86,0x59360000000000000000000000000000000000000000000000000000024d02640000,8⟩,
  ⟨[11,10],0x5,0x109010000,9⟩,
  ⟨[11,11],0x85,0x6e360000000000000000000000000000000000000000000000000000000101017200,10⟩,
  ⟨[11,12],0x45,0x370000000000000000000000000000000000000000000000000000000505057c00,11⟩,
  ⟨[12,5],0x6,0x2b2c00000000,4⟩]

def gateData3 : Array RowGate := #[
  ⟨[12,6],0x6,0x2b2c3d000000,5⟩,
  ⟨[12,7],0x6,0x494d02000000,6⟩,
  ⟨[12,8],0x5,0x4d025a0000,7⟩,
  ⟨[12,9],0x86,0x592d0000000000000000000000000000000000000000000000000000020202666500,8⟩,
  ⟨[12,10],0x5,0x101016f00,9⟩,
  ⟨[12,11],0x4,0x1017300,10⟩,
  ⟨[12,12],0x4,0x5057500,11⟩,
  ⟨[13,4],0x6,0x201f1e000000,3⟩,
  ⟨[13,5],0x6,0x2b2c30000000,4⟩,
  ⟨[13,6],0x6,0x2b2c3f3e0000,5⟩,
  ⟨[13,7],0x5,0x4d024f0000,6⟩,
  ⟨[13,8],0x87,0x5d3b0000000000000000000000000000000000000000000000000002494d025c5b00,7⟩,
  ⟨[13,9],0x5,0x202686700,8⟩,
  ⟨[13,10],0x45,0x2d0000000000000000000000000000000000000000000000000000000101017000,9⟩,
  ⟨[13,11],0x4,0x1017400,10⟩,
  ⟨[13,12],0x4,0x5057600,11⟩]

def gateData4 : Array RowGate := #[
  ⟨[13,13],0x4,0x5057800,12⟩,
  ⟨[13,16],0x3,0x797900,15⟩,
  ⟨[14,4],0x6,0x202322210000,3⟩,
  ⟨[14,5],0x6,0x2b2c32310000,4⟩,
  ⟨[14,6],0x5,0x2c42414000,5⟩,
  ⟨[14,7],0x5,0x4d02515000,6⟩,
  ⟨[14,8],0x86,0x603b00000000000000000000000000000000000000000000000000004902025f5e00,7⟩,
  ⟨[14,9],0x5,0x2026a6900,8⟩,
  ⟨[14,10],0x4,0x1017100,9⟩,
  ⟨[14,11],0x1,0x0,10⟩,
  ⟨[14,12],0x4,0x5057700,11⟩,
  ⟨[14,13],0x1,0x0,12⟩,
  ⟨[14,14],0x1,0x0,13⟩,
  ⟨[14,15],0x3,0x7a7900,14⟩,
  ⟨[15,4],0x6,0x202726252400,3⟩,
  ⟨[15,5],0x5,0x2c35343300,4⟩]

def gateData5 : Array RowGate := #[
  ⟨[15,6],0x5,0x2c45444300,5⟩,
  ⟨[15,7],0x5,0x4d02535200,6⟩,
  ⟨[15,8],0x1,0x0,7⟩,
  ⟨[15,9],0x45,0x6d00000000000000000000000000000000000000000000000000000002026c6b00,8⟩,
  ⟨[15,10],0x1,0x0,9⟩,
  ⟨[15,11],0x1,0x0,10⟩,
  ⟨[15,12],0x1,0x0,11⟩,
  ⟨[15,13],0x1,0x0,12⟩,
  ⟨[15,14],0x1,0x0,13⟩,
  ⟨[15,15],0x1,0x0,14⟩,
  ⟨[16,4],0x5,0x272a292800,3⟩,
  ⟨[16,5],0x1,0x0,4⟩,
  ⟨[16,6],0x1,0x0,5⟩,
  ⟨[16,7],0x1,0x0,6⟩,
  ⟨[16,8],0x1,0x0,7⟩,
  ⟨[16,9],0x1,0x0,8⟩]

def gateData6 : Array RowGate := #[
  ⟨[16,10],0x1,0x0,9⟩,
  ⟨[16,11],0x1,0x0,10⟩,
  ⟨[16,12],0x1,0x0,11⟩,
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
  ⟨[17,12],0x1,0x0,11⟩]

def gateData7 : Array RowGate := #[
  ⟨[17,13],0x1,0x0,12⟩,
  ⟨[17,14],0x1,0x0,13⟩,
  ⟨[17,15],0x1,0x0,14⟩,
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
  ⟨[18,13],0x1,0x0,12⟩]

def gateData8 : Array RowGate := #[
  ⟨[18,14],0x1,0x0,13⟩,
  ⟨[18,15],0x1,0x0,14⟩,
  ⟨[18,16],0x1,0x0,15⟩,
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
  ⟨[20,3],0x1,0x0,2⟩]

def gateData9 : Array RowGate := #[
  ⟨[20,4],0x1,0x0,3⟩,
  ⟨[20,5],0x1,0x0,4⟩,
  ⟨[20,6],0x1,0x0,5⟩,
  ⟨[20,7],0x1,0x0,6⟩,
  ⟨[20,8],0x1,0x0,7⟩,
  ⟨[20,9],0x1,0x0,8⟩,
  ⟨[20,10],0x1,0x0,9⟩,
  ⟨[20,11],0x1,0x0,10⟩,
  ⟨[20,12],0x1,0x0,11⟩,
  ⟨[21,3],0x1,0x0,2⟩,
  ⟨[21,4],0x1,0x0,3⟩,
  ⟨[21,5],0x1,0x0,4⟩,
  ⟨[21,6],0x1,0x0,5⟩,
  ⟨[21,7],0x1,0x0,6⟩,
  ⟨[21,8],0x1,0x0,7⟩,
  ⟨[21,9],0x1,0x0,8⟩]

def gateData10 : Array RowGate := #[
  ⟨[21,10],0x1,0x0,9⟩,
  ⟨[22,3],0x1,0x0,2⟩,
  ⟨[22,4],0x1,0x0,3⟩,
  ⟨[22,5],0x1,0x0,4⟩,
  ⟨[22,6],0x1,0x0,5⟩,
  ⟨[22,7],0x1,0x0,6⟩,
  ⟨[22,8],0x1,0x0,7⟩,
  ⟨[23,3],0x1,0x0,2⟩,
  ⟨[23,4],0x1,0x0,3⟩,
  ⟨[23,5],0x1,0x0,4⟩,
  ⟨[23,6],0x1,0x0,5⟩,
  ⟨[24,3],0x1,0x0,2⟩,
  ⟨[24,4],0x1,0x0,3⟩,
  ⟨[26,26],0x1,0x0,25⟩,
  ⟨[27,25],0x1,0x0,24⟩,
  ⟨[28,24],0x1,0x0,23⟩]

def gateData11 : Array RowGate := #[
  ⟨[29,23],0x1,0x0,22⟩,
  ⟨[30,22],0x1,0x0,21⟩,
  ⟨[31,21],0x1,0x0,20⟩,
  ⟨[32,20],0x1,0x0,19⟩,
  ⟨[33,19],0x1,0x0,18⟩,
  ⟨[34,18],0x1,0x0,17⟩,
  ⟨[35,17],0x1,0x0,16⟩,
  ⟨[36,16],0x1,0x0,15⟩,
  ⟨[37,15],0x1,0x0,14⟩,
  ⟨[38,14],0x1,0x0,13⟩,
  ⟨[39,13],0x1,0x0,12⟩,
  ⟨[40,12],0x1,0x0,11⟩,
  ⟨[41,11],0x1,0x0,10⟩,
  ⟨[42,10],0x1,0x0,9⟩,
  ⟨[43,9],0x1,0x0,8⟩,
  ⟨[44,8],0x1,0x0,7⟩]

def gateData12 : Array RowGate := #[
  ⟨[45,7],0x1,0x0,6⟩,
  ⟨[46,6],0x1,0x0,5⟩,
  ⟨[47,5],0x1,0x0,4⟩,
  ⟨[48,4],0x1,0x0,3⟩,
  ⟨[49,3],0x1,0x0,2⟩,
  ⟨[50,2],0x1,0x0,1⟩,
  ⟨[7,8,8],0x86,0x16110000000000000000000000000000000000000000000000000000020808080000,28⟩,
  ⟨[7,9,11],0x3,0x20200,33⟩,
  ⟨[7,10,9],0x44,0x1c0000000000000000000000000000000000000000000000000000000002081d00,37⟩,
  ⟨[7,11,8],0x44,0x1c0000000000000000000000000000000000000000000000000000000008011b00,42⟩,
  ⟨[8,8,7],0x85,0x12110000000000000000000000000000000000000000000000000000000809080000,27⟩,
  ⟨[8,8,8],0x85,0x16110000000000000000000000000000000000000000000000000000000808081500,28⟩,
  ⟨[8,14,12],0x2,0x100,74⟩,
  ⟨[9,8,7],0x4,0x9080700,27⟩,
  ⟨[9,8,8],0x4,0x8081300,28⟩,
  ⟨[9,9,6],0x45,0xa0000000000000000000000000000000000000000000000000000000809080700,29⟩]

def gateData13 : Array RowGate := #[
  ⟨[9,9,7],0x4,0x8081300,30⟩,
  ⟨[9,9,8],0x3,0x81700,31⟩,
  ⟨[9,9,9],0x4,0x1011a00,32⟩,
  ⟨[9,13,10],0x2,0x100,61⟩,
  ⟨[9,15,9],0x2,0x100,83⟩,
  ⟨[10,8,7],0x4,0x9080b00,27⟩,
  ⟨[10,8,8],0x1,0x0,28⟩,
  ⟨[10,9,6],0x4,0x9080b00,29⟩,
  ⟨[10,9,7],0x1,0x0,30⟩,
  ⟨[10,9,8],0x3,0x81800,31⟩,
  ⟨[10,9,9],0x1,0x0,32⟩,
  ⟨[10,10,6],0x4,0x1010d00,34⟩,
  ⟨[10,10,7],0x3,0x51400,35⟩,
  ⟨[10,10,8],0x1,0x0,36⟩,
  ⟨[10,10,9],0x3,0x80200,37⟩,
  ⟨[10,10,10],0x1,0x0,38⟩]

def gateData14 : Array RowGate := #[
  ⟨[10,11,11],0x2,0x200,45⟩,
  ⟨[10,11,12],0x2,0x100,46⟩,
  ⟨[10,13,10],0x2,0x100,61⟩,
  ⟨[10,14,8],0x2,0x100,70⟩,
  ⟨[11,8,7],0x4,0x9080c00,27⟩,
  ⟨[11,8,8],0x3,0x80e00,28⟩,
  ⟨[11,9,6],0x4,0x9080c00,29⟩,
  ⟨[11,9,7],0x3,0x80e00,30⟩,
  ⟨[11,9,8],0x3,0x81900,31⟩,
  ⟨[11,9,9],0x1,0x0,32⟩,
  ⟨[11,10,6],0x4,0x1010e00,34⟩,
  ⟨[11,10,7],0x3,0x51000,35⟩,
  ⟨[11,10,8],0x1,0x0,36⟩,
  ⟨[11,10,9],0x3,0x80200,37⟩,
  ⟨[11,10,10],0x1,0x0,38⟩,
  ⟨[11,11,5],0x4,0x5040300,39⟩]

def gateData15 : Array RowGate := #[
  ⟨[11,11,6],0x3,0x51000,40⟩,
  ⟨[11,11,7],0x3,0x10100,41⟩,
  ⟨[11,11,8],0x3,0x10100,42⟩,
  ⟨[11,11,9],0x1,0x0,43⟩,
  ⟨[11,11,10],0x1,0x0,44⟩,
  ⟨[11,11,11],0x1,0x0,45⟩,
  ⟨[12,8,7],0x1,0x0,27⟩,
  ⟨[12,8,8],0x3,0x80f00,28⟩,
  ⟨[12,9,6],0x1,0x0,29⟩,
  ⟨[12,9,7],0x3,0x80f00,30⟩,
  ⟨[12,9,8],0x1,0x0,31⟩,
  ⟨[12,9,9],0x1,0x0,32⟩,
  ⟨[12,10,6],0x3,0x10f00,34⟩,
  ⟨[12,10,7],0x1,0x0,35⟩,
  ⟨[12,10,8],0x1,0x0,36⟩,
  ⟨[12,10,9],0x1,0x0,37⟩]

def gateData16 : Array RowGate := #[
  ⟨[12,10,10],0x2,0x200,38⟩,
  ⟨[12,11,5],0x3,0x40600,39⟩,
  ⟨[12,11,6],0x1,0x0,40⟩,
  ⟨[12,11,7],0x1,0x0,41⟩,
  ⟨[12,11,8],0x1,0x0,42⟩,
  ⟨[12,11,9],0x2,0x100,43⟩,
  ⟨[12,11,10],0x1,0x0,44⟩,
  ⟨[12,11,11],0x1,0x0,45⟩,
  ⟨[12,12,5],0x1,0x0,47⟩,
  ⟨[12,12,6],0x1,0x0,48⟩,
  ⟨[12,12,7],0x1,0x0,49⟩,
  ⟨[12,12,8],0x1,0x0,50⟩,
  ⟨[12,12,9],0x2,0x100,51⟩,
  ⟨[12,12,10],0x1,0x0,52⟩,
  ⟨[12,12,11],0x1,0x0,53⟩,
  ⟨[12,12,12],0x1,0x0,54⟩]

def gateData17 : Array RowGate := #[
  ⟨[12,13,8],0x2,0x400,59⟩,
  ⟨[12,13,16],0x1,0x0,65⟩,
  ⟨[12,14,15],0x1,0x0,77⟩,
  ⟨[13,8,7],0x1,0x0,27⟩,
  ⟨[13,8,8],0x1,0x0,28⟩,
  ⟨[13,9,6],0x1,0x0,29⟩,
  ⟨[13,9,7],0x1,0x0,30⟩,
  ⟨[13,9,8],0x1,0x0,31⟩,
  ⟨[13,9,9],0x1,0x0,32⟩,
  ⟨[13,10,6],0x1,0x0,34⟩,
  ⟨[13,10,7],0x1,0x0,35⟩,
  ⟨[13,10,8],0x1,0x0,36⟩,
  ⟨[13,10,9],0x1,0x0,37⟩,
  ⟨[13,10,10],0x1,0x0,38⟩,
  ⟨[13,11,5],0x1,0x0,39⟩,
  ⟨[13,11,6],0x1,0x0,40⟩]

def gateData18 : Array RowGate := #[
  ⟨[13,11,7],0x1,0x0,41⟩,
  ⟨[13,11,8],0x1,0x0,42⟩,
  ⟨[13,11,9],0x1,0x0,43⟩,
  ⟨[13,11,10],0x1,0x0,44⟩,
  ⟨[13,11,11],0x1,0x0,45⟩,
  ⟨[13,12,5],0x1,0x0,47⟩,
  ⟨[13,12,6],0x1,0x0,48⟩,
  ⟨[13,12,7],0x1,0x0,49⟩,
  ⟨[13,12,8],0x1,0x0,50⟩,
  ⟨[13,12,9],0x2,0x100,51⟩,
  ⟨[13,12,10],0x1,0x0,52⟩,
  ⟨[13,12,12],0x1,0x0,54⟩,
  ⟨[13,13,4],0x1,0x0,55⟩,
  ⟨[13,13,5],0x1,0x0,56⟩,
  ⟨[13,13,6],0x1,0x0,57⟩,
  ⟨[13,13,7],0x1,0x0,58⟩]

def gateData19 : Array RowGate := #[
  ⟨[13,13,8],0x2,0x400,59⟩,
  ⟨[13,13,9],0x1,0x0,60⟩,
  ⟨[13,13,10],0x1,0x0,61⟩,
  ⟨[13,13,11],0x1,0x0,62⟩,
  ⟨[13,13,12],0x1,0x0,63⟩,
  ⟨[13,13,13],0x1,0x0,64⟩,
  ⟨[14,8,7],0x1,0x0,27⟩,
  ⟨[14,8,8],0x1,0x0,28⟩,
  ⟨[14,9,6],0x1,0x0,29⟩,
  ⟨[14,9,7],0x1,0x0,30⟩,
  ⟨[14,9,8],0x1,0x0,31⟩,
  ⟨[14,9,9],0x1,0x0,32⟩,
  ⟨[14,10,6],0x1,0x0,34⟩,
  ⟨[14,10,7],0x1,0x0,35⟩,
  ⟨[14,10,8],0x1,0x0,36⟩,
  ⟨[14,10,9],0x2,0x200,37⟩]

def gateData20 : Array RowGate := #[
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
  ⟨[14,12,9],0x2,0x100,51⟩,
  ⟨[14,12,10],0x1,0x0,52⟩,
  ⟨[14,12,12],0x1,0x0,54⟩,
  ⟨[14,13,4],0x1,0x0,55⟩]

def gateData21 : Array RowGate := #[
  ⟨[14,13,5],0x1,0x0,56⟩,
  ⟨[14,13,6],0x1,0x0,57⟩,
  ⟨[14,13,7],0x1,0x0,58⟩,
  ⟨[14,13,8],0x1,0x0,59⟩,
  ⟨[14,13,9],0x1,0x0,60⟩,
  ⟨[14,13,10],0x1,0x0,61⟩,
  ⟨[14,13,11],0x1,0x0,62⟩,
  ⟨[14,14,4],0x1,0x0,66⟩,
  ⟨[14,14,5],0x1,0x0,67⟩,
  ⟨[14,14,6],0x1,0x0,68⟩,
  ⟨[14,14,7],0x1,0x0,69⟩,
  ⟨[14,14,8],0x1,0x0,70⟩,
  ⟨[14,14,9],0x1,0x0,71⟩,
  ⟨[14,14,10],0x1,0x0,72⟩,
  ⟨[15,8,7],0x1,0x0,27⟩,
  ⟨[15,8,8],0x1,0x0,28⟩]

def gateData22 : Array RowGate := #[
  ⟨[15,9,6],0x1,0x0,29⟩,
  ⟨[15,9,7],0x1,0x0,30⟩,
  ⟨[15,9,8],0x1,0x0,31⟩,
  ⟨[15,9,9],0x1,0x0,32⟩,
  ⟨[15,10,6],0x1,0x0,34⟩,
  ⟨[15,10,7],0x1,0x0,35⟩,
  ⟨[15,10,8],0x1,0x0,36⟩,
  ⟨[15,10,9],0x1,0x0,37⟩,
  ⟨[15,10,10],0x1,0x0,38⟩,
  ⟨[15,11,5],0x1,0x0,39⟩,
  ⟨[15,11,6],0x1,0x0,40⟩,
  ⟨[15,11,7],0x1,0x0,41⟩,
  ⟨[15,11,8],0x2,0x100,42⟩,
  ⟨[15,11,9],0x1,0x0,43⟩,
  ⟨[15,11,10],0x1,0x0,44⟩,
  ⟨[15,11,11],0x1,0x0,45⟩]

def gateData23 : Array RowGate := #[
  ⟨[15,12,5],0x1,0x0,47⟩,
  ⟨[15,12,6],0x1,0x0,48⟩,
  ⟨[15,12,7],0x1,0x0,49⟩,
  ⟨[15,12,8],0x1,0x0,50⟩,
  ⟨[15,12,9],0x1,0x0,51⟩,
  ⟨[15,12,10],0x1,0x0,52⟩,
  ⟨[15,13,4],0x1,0x0,55⟩,
  ⟨[15,13,5],0x1,0x0,56⟩,
  ⟨[15,13,6],0x1,0x0,57⟩,
  ⟨[15,13,7],0x1,0x0,58⟩,
  ⟨[15,13,8],0x1,0x0,59⟩,
  ⟨[15,13,9],0x1,0x0,60⟩,
  ⟨[15,14,4],0x1,0x0,66⟩,
  ⟨[15,14,5],0x1,0x0,67⟩,
  ⟨[15,14,6],0x1,0x0,68⟩,
  ⟨[15,14,7],0x1,0x0,69⟩]

def gateData24 : Array RowGate := #[
  ⟨[15,14,8],0x1,0x0,70⟩,
  ⟨[15,15,4],0x1,0x0,78⟩,
  ⟨[15,15,5],0x1,0x0,79⟩,
  ⟨[15,15,6],0x1,0x0,80⟩,
  ⟨[15,15,7],0x1,0x0,81⟩,
  ⟨[16,8,7],0x1,0x0,27⟩,
  ⟨[16,8,8],0x1,0x0,28⟩,
  ⟨[16,9,6],0x1,0x0,29⟩,
  ⟨[16,9,7],0x1,0x0,30⟩,
  ⟨[16,9,8],0x1,0x0,31⟩,
  ⟨[16,9,9],0x1,0x0,32⟩,
  ⟨[16,10,6],0x1,0x0,34⟩,
  ⟨[16,10,7],0x1,0x0,35⟩,
  ⟨[16,10,8],0x2,0x100,36⟩,
  ⟨[16,10,9],0x2,0x200,37⟩,
  ⟨[16,10,10],0x1,0x0,38⟩]

def gateData25 : Array RowGate := #[
  ⟨[16,11,5],0x1,0x0,39⟩,
  ⟨[16,11,6],0x1,0x0,40⟩,
  ⟨[16,11,7],0x1,0x0,41⟩,
  ⟨[16,11,8],0x1,0x0,42⟩,
  ⟨[16,11,9],0x1,0x0,43⟩,
  ⟨[16,12,5],0x1,0x0,47⟩,
  ⟨[16,12,6],0x1,0x0,48⟩,
  ⟨[16,12,7],0x1,0x0,49⟩,
  ⟨[16,12,8],0x1,0x0,50⟩,
  ⟨[16,13,4],0x1,0x0,55⟩,
  ⟨[16,13,5],0x1,0x0,56⟩,
  ⟨[16,13,6],0x1,0x0,57⟩,
  ⟨[16,13,7],0x1,0x0,58⟩,
  ⟨[16,14,4],0x1,0x0,66⟩,
  ⟨[16,14,5],0x1,0x0,67⟩,
  ⟨[16,14,6],0x1,0x0,68⟩]

def gateData26 : Array RowGate := #[
  ⟨[16,15,4],0x1,0x0,78⟩,
  ⟨[16,15,5],0x1,0x0,79⟩,
  ⟨[16,16,4],0x1,0x0,90⟩,
  ⟨[17,8,7],0x1,0x0,27⟩,
  ⟨[17,8,8],0x1,0x0,28⟩,
  ⟨[17,9,6],0x1,0x0,29⟩,
  ⟨[17,9,7],0x1,0x0,30⟩,
  ⟨[17,9,8],0x1,0x0,31⟩,
  ⟨[17,9,9],0x1,0x0,32⟩,
  ⟨[17,10,6],0x1,0x0,34⟩,
  ⟨[17,10,7],0x1,0x0,35⟩,
  ⟨[17,10,8],0x1,0x0,36⟩,
  ⟨[17,11,5],0x1,0x0,39⟩,
  ⟨[17,11,6],0x1,0x0,40⟩,
  ⟨[17,11,7],0x1,0x0,41⟩,
  ⟨[17,12,5],0x1,0x0,47⟩]

def gateData27 : Array RowGate := #[
  ⟨[17,12,6],0x1,0x0,48⟩,
  ⟨[17,13,4],0x1,0x0,55⟩,
  ⟨[17,13,5],0x1,0x0,56⟩,
  ⟨[17,14,4],0x1,0x0,66⟩,
  ⟨[18,8,7],0x1,0x0,27⟩,
  ⟨[18,8,8],0x1,0x0,28⟩,
  ⟨[18,9,6],0x1,0x0,29⟩,
  ⟨[18,9,7],0x1,0x0,30⟩,
  ⟨[18,10,6],0x1,0x0,34⟩,
  ⟨[18,11,5],0x1,0x0,39⟩,
  ⟨[18,17,17],0x1,0x0,116⟩,
  ⟨[18,18,16],0x1,0x0,130⟩,
  ⟨[19,17,16],0x1,0x0,115⟩,
  ⟨[19,18,15],0x1,0x0,129⟩,
  ⟨[19,19,14],0x1,0x0,142⟩,
  ⟨[20,16,16],0x1,0x0,102⟩]

def gateData28 : Array RowGate := #[
  ⟨[20,17,15],0x1,0x0,114⟩,
  ⟨[20,18,14],0x1,0x0,128⟩,
  ⟨[20,19,13],0x1,0x0,141⟩,
  ⟨[20,20,12],0x1,0x0,152⟩,
  ⟨[21,16,15],0x1,0x0,101⟩,
  ⟨[21,17,14],0x1,0x0,113⟩,
  ⟨[21,18,13],0x1,0x0,127⟩,
  ⟨[21,19,12],0x1,0x0,140⟩,
  ⟨[21,20,11],0x1,0x0,151⟩,
  ⟨[21,21,10],0x1,0x0,160⟩,
  ⟨[22,15,15],0x1,0x0,89⟩,
  ⟨[22,16,14],0x1,0x0,100⟩,
  ⟨[22,17,13],0x1,0x0,112⟩,
  ⟨[22,18,12],0x1,0x0,126⟩,
  ⟨[22,19,11],0x1,0x0,139⟩,
  ⟨[22,20,10],0x1,0x0,150⟩]

def gateData29 : Array RowGate := #[
  ⟨[22,21,9],0x1,0x0,159⟩,
  ⟨[22,22,8],0x1,0x0,166⟩,
  ⟨[23,15,14],0x1,0x0,88⟩,
  ⟨[23,16,13],0x1,0x0,99⟩,
  ⟨[23,17,12],0x1,0x0,111⟩,
  ⟨[23,18,11],0x1,0x0,125⟩,
  ⟨[23,19,10],0x1,0x0,138⟩,
  ⟨[23,20,9],0x1,0x0,149⟩,
  ⟨[23,21,8],0x1,0x0,158⟩,
  ⟨[23,22,7],0x1,0x0,165⟩,
  ⟨[23,23,6],0x1,0x0,170⟩,
  ⟨[24,14,14],0x1,0x0,76⟩,
  ⟨[24,15,13],0x1,0x0,87⟩,
  ⟨[24,16,12],0x1,0x0,98⟩,
  ⟨[24,17,11],0x1,0x0,110⟩,
  ⟨[24,18,10],0x1,0x0,124⟩]

def gateData30 : Array RowGate := #[
  ⟨[24,19,9],0x1,0x0,137⟩,
  ⟨[24,20,8],0x1,0x0,148⟩,
  ⟨[24,21,7],0x1,0x0,157⟩,
  ⟨[24,22,6],0x1,0x0,164⟩,
  ⟨[24,23,5],0x1,0x0,169⟩,
  ⟨[24,24,4],0x1,0x0,172⟩,
  ⟨[25,14,13],0x1,0x0,75⟩,
  ⟨[25,15,12],0x1,0x0,86⟩,
  ⟨[25,16,11],0x1,0x0,97⟩,
  ⟨[25,17,10],0x1,0x0,109⟩,
  ⟨[25,18,9],0x1,0x0,123⟩,
  ⟨[25,19,8],0x1,0x0,136⟩,
  ⟨[25,20,7],0x1,0x0,147⟩,
  ⟨[25,21,6],0x1,0x0,156⟩,
  ⟨[25,22,5],0x1,0x0,163⟩,
  ⟨[25,23,4],0x1,0x0,168⟩]

def gateData31 : Array RowGate := #[
  ⟨[25,24,3],0x1,0x0,171⟩,
  ⟨[26,13,13],0x1,0x0,64⟩,
  ⟨[26,14,12],0x1,0x0,74⟩,
  ⟨[26,15,11],0x1,0x0,85⟩,
  ⟨[26,16,10],0x1,0x0,96⟩,
  ⟨[26,17,9],0x1,0x0,108⟩,
  ⟨[26,18,8],0x1,0x0,122⟩,
  ⟨[26,19,7],0x1,0x0,135⟩,
  ⟨[26,20,6],0x1,0x0,146⟩,
  ⟨[26,21,5],0x1,0x0,155⟩,
  ⟨[26,22,4],0x1,0x0,162⟩,
  ⟨[26,23,3],0x1,0x0,167⟩,
  ⟨[27,13,12],0x1,0x0,63⟩,
  ⟨[27,14,11],0x1,0x0,73⟩,
  ⟨[27,15,10],0x1,0x0,84⟩,
  ⟨[27,16,9],0x1,0x0,95⟩]

def gateData32 : Array RowGate := #[
  ⟨[27,17,8],0x1,0x0,107⟩,
  ⟨[27,18,7],0x1,0x0,121⟩,
  ⟨[27,19,6],0x1,0x0,134⟩,
  ⟨[27,20,5],0x1,0x0,145⟩,
  ⟨[27,21,4],0x1,0x0,154⟩,
  ⟨[27,22,3],0x1,0x0,161⟩,
  ⟨[28,12,12],0x1,0x0,54⟩,
  ⟨[28,13,11],0x1,0x0,62⟩,
  ⟨[28,14,10],0x1,0x0,72⟩,
  ⟨[28,15,9],0x1,0x0,83⟩,
  ⟨[28,16,8],0x1,0x0,94⟩,
  ⟨[28,17,7],0x1,0x0,106⟩,
  ⟨[28,18,6],0x1,0x0,120⟩,
  ⟨[28,19,5],0x1,0x0,133⟩,
  ⟨[28,20,4],0x1,0x0,144⟩,
  ⟨[28,21,3],0x1,0x0,153⟩]

def gateData33 : Array RowGate := #[
  ⟨[29,12,11],0x1,0x0,53⟩,
  ⟨[29,13,10],0x1,0x0,61⟩,
  ⟨[29,14,9],0x1,0x0,71⟩,
  ⟨[29,15,8],0x1,0x0,82⟩,
  ⟨[29,16,7],0x1,0x0,93⟩,
  ⟨[29,17,6],0x1,0x0,105⟩,
  ⟨[29,18,5],0x1,0x0,119⟩,
  ⟨[29,19,4],0x1,0x0,132⟩,
  ⟨[29,20,3],0x1,0x0,143⟩,
  ⟨[30,11,11],0x1,0x0,45⟩,
  ⟨[30,12,10],0x1,0x0,52⟩,
  ⟨[30,13,9],0x1,0x0,60⟩,
  ⟨[30,14,8],0x1,0x0,70⟩,
  ⟨[30,15,7],0x1,0x0,81⟩,
  ⟨[30,16,6],0x1,0x0,92⟩,
  ⟨[30,17,5],0x1,0x0,104⟩]

def gateData34 : Array RowGate := #[
  ⟨[30,18,4],0x1,0x0,118⟩,
  ⟨[30,19,3],0x1,0x0,131⟩,
  ⟨[31,11,10],0x1,0x0,44⟩,
  ⟨[31,12,9],0x1,0x0,51⟩,
  ⟨[31,13,8],0x1,0x0,59⟩,
  ⟨[31,14,7],0x1,0x0,69⟩,
  ⟨[31,15,6],0x1,0x0,80⟩,
  ⟨[31,16,5],0x1,0x0,91⟩,
  ⟨[31,17,4],0x1,0x0,103⟩,
  ⟨[31,18,3],0x1,0x0,117⟩,
  ⟨[32,10,10],0x1,0x0,38⟩,
  ⟨[32,11,9],0x1,0x0,43⟩,
  ⟨[32,12,8],0x1,0x0,50⟩,
  ⟨[32,13,7],0x1,0x0,58⟩,
  ⟨[32,14,6],0x1,0x0,68⟩,
  ⟨[32,15,5],0x1,0x0,79⟩]

def gateData35 : Array RowGate := #[
  ⟨[32,16,4],0x1,0x0,90⟩,
  ⟨[33,10,9],0x1,0x0,37⟩,
  ⟨[33,11,8],0x1,0x0,42⟩,
  ⟨[33,12,7],0x1,0x0,49⟩,
  ⟨[33,13,6],0x1,0x0,57⟩,
  ⟨[33,14,5],0x1,0x0,67⟩,
  ⟨[33,15,4],0x1,0x0,78⟩,
  ⟨[34,9,9],0x1,0x0,32⟩,
  ⟨[34,10,8],0x1,0x0,36⟩,
  ⟨[34,11,7],0x1,0x0,41⟩,
  ⟨[34,12,6],0x1,0x0,48⟩,
  ⟨[34,13,5],0x1,0x0,56⟩,
  ⟨[34,14,4],0x1,0x0,66⟩,
  ⟨[35,9,8],0x1,0x0,31⟩,
  ⟨[35,10,7],0x1,0x0,35⟩,
  ⟨[35,11,6],0x1,0x0,40⟩]

def gateData36 : Array RowGate := #[
  ⟨[35,12,5],0x1,0x0,47⟩,
  ⟨[35,13,4],0x1,0x0,55⟩,
  ⟨[36,8,8],0x1,0x0,28⟩,
  ⟨[36,9,7],0x1,0x0,30⟩,
  ⟨[36,10,6],0x1,0x0,34⟩,
  ⟨[36,11,5],0x1,0x0,39⟩,
  ⟨[37,8,7],0x1,0x0,27⟩,
  ⟨[37,9,6],0x1,0x0,29⟩,
  ⟨[8,7,8,8],0x3,0x10100,198⟩,
  ⟨[8,7,10,9],0x2,0x200,200⟩,
  ⟨[8,7,11,8],0x2,0x200,201⟩,
  ⟨[8,8,8,7],0x1,0x0,202⟩,
  ⟨[8,8,8,8],0x2,0x200,203⟩,
  ⟨[9,8,8,7],0x2,0x200,202⟩,
  ⟨[9,8,8,8],0x2,0x200,203⟩,
  ⟨[9,9,8,7],0x1,0x0,205⟩]

def gateData37 : Array RowGate := #[
  ⟨[9,9,8,8],0x1,0x0,206⟩,
  ⟨[9,9,9,6],0x2,0x100,207⟩,
  ⟨[9,9,9,7],0x1,0x0,208⟩,
  ⟨[9,9,9,8],0x1,0x0,209⟩,
  ⟨[9,9,9,9],0x2,0x100,210⟩,
  ⟨[9,13,12,9],0x1,0x0,297⟩,
  ⟨[9,13,13,8],0x1,0x0,304⟩,
  ⟨[9,14,12,9],0x1,0x0,332⟩,
  ⟨[9,16,10,9],0x1,0x0,398⟩,
  ⟨[10,7,9,11],0x1,0x0,199⟩,
  ⟨[10,8,8,7],0x1,0x0,202⟩,
  ⟨[10,8,8,8],0x1,0x0,203⟩,
  ⟨[10,8,14,12],0x1,0x0,204⟩,
  ⟨[10,9,8,7],0x1,0x0,205⟩,
  ⟨[10,9,8,8],0x1,0x0,206⟩,
  ⟨[10,9,9,6],0x1,0x0,207⟩]

def gateData38 : Array RowGate := #[
  ⟨[10,9,9,7],0x1,0x0,208⟩,
  ⟨[10,9,9,9],0x1,0x0,210⟩,
  ⟨[10,10,8,7],0x1,0x0,213⟩,
  ⟨[10,10,9,6],0x1,0x0,215⟩,
  ⟨[10,10,9,8],0x1,0x0,217⟩,
  ⟨[10,10,10,6],0x1,0x0,219⟩,
  ⟨[10,10,10,7],0x1,0x0,220⟩,
  ⟨[10,10,10,9],0x1,0x0,222⟩,
  ⟨[10,10,11,11],0x1,0x0,224⟩,
  ⟨[10,10,14,8],0x1,0x0,227⟩,
  ⟨[10,12,10,10],0x1,0x0,256⟩,
  ⟨[10,12,12,9],0x1,0x0,268⟩,
  ⟨[10,13,12,9],0x1,0x0,297⟩,
  ⟨[10,13,13,8],0x1,0x0,304⟩,
  ⟨[10,14,10,9],0x1,0x0,319⟩,
  ⟨[10,14,12,9],0x1,0x0,332⟩]

def gateData39 : Array RowGate := #[
  ⟨[10,15,11,8],0x1,0x0,364⟩,
  ⟨[10,16,10,8],0x1,0x0,397⟩,
  ⟨[10,16,10,9],0x1,0x0,398⟩,
  ⟨[11,8,8,7],0x1,0x0,202⟩,
  ⟨[11,8,8,8],0x1,0x0,203⟩,
  ⟨[11,9,8,7],0x1,0x0,205⟩,
  ⟨[11,9,8,8],0x1,0x0,206⟩,
  ⟨[11,9,9,6],0x1,0x0,207⟩,
  ⟨[11,9,9,7],0x1,0x0,208⟩,
  ⟨[11,9,9,9],0x1,0x0,210⟩,
  ⟨[11,9,13,10],0x1,0x0,211⟩,
  ⟨[11,9,15,9],0x1,0x0,212⟩,
  ⟨[11,10,8,7],0x1,0x0,213⟩,
  ⟨[11,10,9,6],0x1,0x0,215⟩,
  ⟨[11,10,9,8],0x1,0x0,217⟩,
  ⟨[11,10,10,6],0x1,0x0,219⟩]

def gateData40 : Array RowGate := #[
  ⟨[11,10,10,7],0x1,0x0,220⟩,
  ⟨[11,10,10,9],0x1,0x0,222⟩,
  ⟨[11,10,11,12],0x1,0x0,225⟩,
  ⟨[11,10,13,10],0x1,0x0,226⟩,
  ⟨[11,11,8,7],0x1,0x0,228⟩,
  ⟨[11,11,8,8],0x1,0x0,229⟩,
  ⟨[11,11,9,6],0x1,0x0,230⟩,
  ⟨[11,11,9,7],0x1,0x0,231⟩,
  ⟨[11,11,9,8],0x1,0x0,232⟩,
  ⟨[11,11,10,6],0x1,0x0,234⟩,
  ⟨[11,11,10,7],0x1,0x0,235⟩,
  ⟨[11,11,10,9],0x1,0x0,237⟩,
  ⟨[11,11,11,5],0x1,0x0,239⟩,
  ⟨[11,11,11,6],0x1,0x0,240⟩,
  ⟨[11,11,11,7],0x1,0x0,241⟩,
  ⟨[11,11,11,8],0x1,0x0,242⟩]

def gateData41 : Array RowGate := #[
  ⟨[11,12,11,9],0x1,0x0,261⟩,
  ⟨[11,12,13,8],0x1,0x0,272⟩,
  ⟨[11,12,13,16],0x1,0x0,273⟩,
  ⟨[11,12,14,15],0x1,0x0,274⟩,
  ⟨[11,13,12,9],0x1,0x0,297⟩,
  ⟨[12,8,8,7],0x2,0x200,202⟩,
  ⟨[12,8,8,8],0x1,0x0,203⟩,
  ⟨[12,9,8,7],0x1,0x0,205⟩,
  ⟨[12,9,8,8],0x1,0x0,206⟩,
  ⟨[12,9,9,6],0x1,0x0,207⟩,
  ⟨[12,9,9,7],0x1,0x0,208⟩,
  ⟨[12,10,8,7],0x1,0x0,213⟩,
  ⟨[12,10,9,6],0x1,0x0,215⟩,
  ⟨[12,10,10,6],0x1,0x0,219⟩,
  ⟨[12,10,13,10],0x1,0x0,226⟩,
  ⟨[12,11,8,7],0x1,0x0,228⟩]

def gateData42 : Array RowGate := #[
  ⟨[12,11,9,6],0x1,0x0,230⟩,
  ⟨[12,11,9,8],0x1,0x0,232⟩,
  ⟨[12,11,10,6],0x1,0x0,234⟩,
  ⟨[12,11,10,7],0x1,0x0,235⟩,
  ⟨[12,11,11,5],0x1,0x0,239⟩,
  ⟨[12,11,11,6],0x1,0x0,240⟩,
  ⟨[12,12,8,8],0x1,0x0,247⟩,
  ⟨[12,12,9,7],0x1,0x0,249⟩,
  ⟨[12,12,10,6],0x1,0x0,252⟩,
  ⟨[12,12,10,10],0x1,0x0,256⟩,
  ⟨[12,12,11,5],0x1,0x0,257⟩,
  ⟨[12,12,13,8],0x1,0x0,272⟩,
  ⟨[12,13,12,9],0x1,0x0,297⟩,
  ⟨[13,8,8,7],0x1,0x0,202⟩,
  ⟨[13,8,8,8],0x1,0x0,203⟩,
  ⟨[13,9,8,7],0x1,0x0,205⟩]

def gateData43 : Array RowGate := #[
  ⟨[13,9,8,8],0x1,0x0,206⟩,
  ⟨[13,9,9,6],0x1,0x0,207⟩,
  ⟨[13,9,9,7],0x1,0x0,208⟩,
  ⟨[13,9,13,10],0x1,0x0,211⟩,
  ⟨[13,10,8,7],0x1,0x0,213⟩,
  ⟨[13,10,9,6],0x1,0x0,215⟩,
  ⟨[13,10,10,6],0x1,0x0,219⟩,
  ⟨[13,11,8,7],0x1,0x0,228⟩,
  ⟨[13,11,9,6],0x1,0x0,230⟩,
  ⟨[13,13,13,13],0x1,0x0,309⟩,
  ⟨[14,8,8,7],0x1,0x0,202⟩,
  ⟨[14,8,8,8],0x1,0x0,203⟩,
  ⟨[14,9,8,7],0x1,0x0,205⟩,
  ⟨[14,9,9,6],0x1,0x0,207⟩,
  ⟨[14,13,13,12],0x1,0x0,308⟩,
  ⟨[14,14,12,12],0x1,0x0,334⟩]

def gateData44 : Array RowGate := #[
  ⟨[14,14,13,11],0x1,0x0,342⟩,
  ⟨[14,14,14,10],0x1,0x0,349⟩,
  ⟨[15,13,12,12],0x1,0x0,299⟩,
  ⟨[15,13,13,11],0x1,0x0,307⟩,
  ⟨[15,14,13,10],0x1,0x0,341⟩,
  ⟨[15,14,14,9],0x1,0x0,348⟩,
  ⟨[15,15,11,11],0x1,0x0,367⟩,
  ⟨[15,15,12,10],0x1,0x0,373⟩,
  ⟨[15,15,13,9],0x1,0x0,379⟩,
  ⟨[15,15,14,8],0x1,0x0,384⟩,
  ⟨[15,15,15,7],0x1,0x0,388⟩,
  ⟨[16,12,12,12],0x1,0x0,271⟩,
  ⟨[16,13,13,10],0x1,0x0,306⟩,
  ⟨[16,14,11,11],0x1,0x0,327⟩,
  ⟨[16,14,12,10],0x1,0x0,333⟩,
  ⟨[16,14,13,9],0x1,0x0,340⟩]

def gateData45 : Array RowGate := #[
  ⟨[16,14,14,8],0x1,0x0,347⟩,
  ⟨[16,15,11,10],0x1,0x0,366⟩,
  ⟨[16,15,12,9],0x1,0x0,372⟩,
  ⟨[16,15,13,8],0x1,0x0,378⟩,
  ⟨[16,15,14,7],0x1,0x0,383⟩,
  ⟨[16,15,15,6],0x1,0x0,387⟩,
  ⟨[16,16,10,10],0x1,0x0,399⟩,
  ⟨[16,16,11,9],0x1,0x0,404⟩,
  ⟨[16,16,12,8],0x1,0x0,408⟩,
  ⟨[16,16,13,7],0x1,0x0,412⟩,
  ⟨[16,16,14,6],0x1,0x0,415⟩,
  ⟨[16,16,15,5],0x1,0x0,417⟩,
  ⟨[16,16,16,4],0x1,0x0,418⟩,
  ⟨[17,12,12,11],0x1,0x0,270⟩,
  ⟨[17,13,11,11],0x1,0x0,292⟩,
  ⟨[17,13,12,10],0x1,0x0,298⟩]

def gateData46 : Array RowGate := #[
  ⟨[17,13,13,9],0x1,0x0,305⟩,
  ⟨[17,14,11,10],0x1,0x0,326⟩,
  ⟨[17,14,12,9],0x1,0x0,332⟩,
  ⟨[17,14,13,8],0x1,0x0,339⟩,
  ⟨[17,14,14,7],0x1,0x0,346⟩,
  ⟨[17,15,10,10],0x1,0x0,360⟩,
  ⟨[17,15,11,9],0x1,0x0,365⟩,
  ⟨[17,15,12,8],0x1,0x0,371⟩,
  ⟨[17,15,13,7],0x1,0x0,377⟩,
  ⟨[17,15,14,6],0x1,0x0,382⟩,
  ⟨[17,15,15,5],0x1,0x0,386⟩,
  ⟨[17,16,10,9],0x1,0x0,398⟩,
  ⟨[17,16,11,8],0x1,0x0,403⟩,
  ⟨[17,16,12,7],0x1,0x0,407⟩,
  ⟨[17,16,13,6],0x1,0x0,411⟩,
  ⟨[17,16,14,5],0x1,0x0,414⟩]

def gateData47 : Array RowGate := #[
  ⟨[17,16,15,4],0x1,0x0,416⟩,
  ⟨[17,17,9,9],0x1,0x0,424⟩,
  ⟨[17,17,10,8],0x1,0x0,427⟩,
  ⟨[17,17,11,7],0x1,0x0,430⟩,
  ⟨[17,17,12,6],0x1,0x0,432⟩,
  ⟨[17,17,13,5],0x1,0x0,434⟩,
  ⟨[17,17,14,4],0x1,0x0,435⟩,
  ⟨[18,12,11,11],0x1,0x0,263⟩,
  ⟨[18,12,12,10],0x1,0x0,269⟩,
  ⟨[18,13,11,10],0x1,0x0,291⟩,
  ⟨[18,13,12,9],0x1,0x0,297⟩,
  ⟨[18,13,13,8],0x1,0x0,304⟩,
  ⟨[18,14,10,10],0x1,0x0,320⟩,
  ⟨[18,14,11,9],0x1,0x0,325⟩,
  ⟨[18,14,12,8],0x1,0x0,331⟩,
  ⟨[18,14,13,7],0x1,0x0,338⟩]

def gateData48 : Array RowGate := #[
  ⟨[18,14,14,6],0x1,0x0,345⟩,
  ⟨[18,15,10,9],0x1,0x0,359⟩,
  ⟨[18,15,11,8],0x1,0x0,364⟩,
  ⟨[18,15,12,7],0x1,0x0,370⟩,
  ⟨[18,15,13,6],0x1,0x0,376⟩,
  ⟨[18,15,14,5],0x1,0x0,381⟩,
  ⟨[18,15,15,4],0x1,0x0,385⟩,
  ⟨[18,16,9,9],0x1,0x0,394⟩,
  ⟨[18,16,10,8],0x1,0x0,397⟩,
  ⟨[18,16,11,7],0x1,0x0,402⟩,
  ⟨[18,16,12,6],0x1,0x0,406⟩,
  ⟨[18,16,13,5],0x1,0x0,410⟩,
  ⟨[18,16,14,4],0x1,0x0,413⟩,
  ⟨[18,17,9,8],0x1,0x0,423⟩,
  ⟨[18,17,10,7],0x1,0x0,426⟩,
  ⟨[18,17,11,6],0x1,0x0,429⟩]

def gateData49 : Array RowGate := #[
  ⟨[18,17,12,5],0x1,0x0,431⟩,
  ⟨[18,17,13,4],0x1,0x0,433⟩,
  ⟨[18,18,8,8],0x1,0x0,437⟩,
  ⟨[18,18,9,7],0x1,0x0,439⟩,
  ⟨[18,18,10,6],0x1,0x0,440⟩,
  ⟨[18,18,11,5],0x1,0x0,441⟩,
  ⟨[19,11,11,11],0x1,0x0,245⟩,
  ⟨[19,12,11,10],0x1,0x0,262⟩,
  ⟨[19,12,12,9],0x1,0x0,268⟩,
  ⟨[19,13,10,10],0x1,0x0,285⟩,
  ⟨[19,13,11,9],0x1,0x0,290⟩,
  ⟨[19,13,12,8],0x1,0x0,296⟩,
  ⟨[19,13,13,7],0x1,0x0,303⟩,
  ⟨[19,14,10,9],0x1,0x0,319⟩,
  ⟨[19,14,11,8],0x1,0x0,324⟩,
  ⟨[19,14,12,7],0x1,0x0,330⟩]

def gateData50 : Array RowGate := #[
  ⟨[19,14,13,6],0x1,0x0,337⟩,
  ⟨[19,14,14,5],0x1,0x0,344⟩,
  ⟨[19,15,9,9],0x1,0x0,355⟩,
  ⟨[19,15,10,8],0x1,0x0,358⟩,
  ⟨[19,15,11,7],0x1,0x0,363⟩,
  ⟨[19,15,12,6],0x1,0x0,369⟩,
  ⟨[19,15,13,5],0x1,0x0,375⟩,
  ⟨[19,15,14,4],0x1,0x0,380⟩,
  ⟨[19,16,9,8],0x1,0x0,393⟩,
  ⟨[19,16,10,7],0x1,0x0,396⟩,
  ⟨[19,16,11,6],0x1,0x0,401⟩,
  ⟨[19,16,12,5],0x1,0x0,405⟩,
  ⟨[19,16,13,4],0x1,0x0,409⟩,
  ⟨[19,17,8,8],0x1,0x0,420⟩,
  ⟨[19,17,9,7],0x1,0x0,422⟩,
  ⟨[19,17,10,6],0x1,0x0,425⟩]

def gateData51 : Array RowGate := #[
  ⟨[19,17,11,5],0x1,0x0,428⟩,
  ⟨[19,18,8,7],0x1,0x0,436⟩,
  ⟨[19,18,9,6],0x1,0x0,438⟩,
  ⟨[20,11,11,10],0x1,0x0,244⟩,
  ⟨[20,12,10,10],0x1,0x0,256⟩,
  ⟨[20,12,11,9],0x1,0x0,261⟩,
  ⟨[20,12,12,8],0x1,0x0,267⟩,
  ⟨[20,13,10,9],0x1,0x0,284⟩,
  ⟨[20,13,11,8],0x1,0x0,289⟩,
  ⟨[20,13,12,7],0x1,0x0,295⟩,
  ⟨[20,13,13,6],0x1,0x0,302⟩,
  ⟨[20,14,9,9],0x1,0x0,315⟩,
  ⟨[20,14,10,8],0x1,0x0,318⟩,
  ⟨[20,14,11,7],0x1,0x0,323⟩,
  ⟨[20,14,12,6],0x1,0x0,329⟩,
  ⟨[20,14,13,5],0x1,0x0,336⟩]

def gateData52 : Array RowGate := #[
  ⟨[20,14,14,4],0x1,0x0,343⟩,
  ⟨[20,15,9,8],0x1,0x0,354⟩,
  ⟨[20,15,10,7],0x1,0x0,357⟩,
  ⟨[20,15,11,6],0x1,0x0,362⟩,
  ⟨[20,15,12,5],0x1,0x0,368⟩,
  ⟨[20,15,13,4],0x1,0x0,374⟩,
  ⟨[20,16,8,8],0x1,0x0,390⟩,
  ⟨[20,16,9,7],0x1,0x0,392⟩,
  ⟨[20,16,10,6],0x1,0x0,395⟩,
  ⟨[20,16,11,5],0x1,0x0,400⟩,
  ⟨[20,17,8,7],0x1,0x0,419⟩,
  ⟨[20,17,9,6],0x1,0x0,421⟩,
  ⟨[21,11,10,10],0x1,0x0,238⟩,
  ⟨[21,11,11,9],0x1,0x0,243⟩,
  ⟨[21,12,10,9],0x1,0x0,255⟩,
  ⟨[21,12,11,8],0x1,0x0,260⟩]

def gateData53 : Array RowGate := #[
  ⟨[21,12,12,7],0x1,0x0,266⟩,
  ⟨[21,13,9,9],0x1,0x0,280⟩,
  ⟨[21,13,10,8],0x1,0x0,283⟩,
  ⟨[21,13,11,7],0x1,0x0,288⟩,
  ⟨[21,13,12,6],0x1,0x0,294⟩,
  ⟨[21,13,13,5],0x1,0x0,301⟩,
  ⟨[21,14,9,8],0x1,0x0,314⟩,
  ⟨[21,14,10,7],0x1,0x0,317⟩,
  ⟨[21,14,11,6],0x1,0x0,322⟩,
  ⟨[21,14,12,5],0x1,0x0,328⟩,
  ⟨[21,14,13,4],0x1,0x0,335⟩,
  ⟨[21,15,8,8],0x1,0x0,351⟩,
  ⟨[21,15,9,7],0x1,0x0,353⟩,
  ⟨[21,15,10,6],0x1,0x0,356⟩,
  ⟨[21,15,11,5],0x1,0x0,361⟩,
  ⟨[21,16,8,7],0x1,0x0,389⟩]

def gateData54 : Array RowGate := #[
  ⟨[21,16,9,6],0x1,0x0,391⟩,
  ⟨[22,10,10,10],0x1,0x0,223⟩,
  ⟨[22,11,10,9],0x1,0x0,237⟩,
  ⟨[22,11,11,8],0x1,0x0,242⟩,
  ⟨[22,12,9,9],0x1,0x0,251⟩,
  ⟨[22,12,10,8],0x1,0x0,254⟩,
  ⟨[22,12,11,7],0x1,0x0,259⟩,
  ⟨[22,12,12,6],0x1,0x0,265⟩,
  ⟨[22,13,9,8],0x1,0x0,279⟩,
  ⟨[22,13,10,7],0x1,0x0,282⟩,
  ⟨[22,13,11,6],0x1,0x0,287⟩,
  ⟨[22,13,12,5],0x1,0x0,293⟩,
  ⟨[22,13,13,4],0x1,0x0,300⟩,
  ⟨[22,14,8,8],0x1,0x0,311⟩,
  ⟨[22,14,9,7],0x1,0x0,313⟩,
  ⟨[22,14,10,6],0x1,0x0,316⟩]

def gateData55 : Array RowGate := #[
  ⟨[22,14,11,5],0x1,0x0,321⟩,
  ⟨[22,15,8,7],0x1,0x0,350⟩,
  ⟨[22,15,9,6],0x1,0x0,352⟩,
  ⟨[23,10,10,9],0x1,0x0,222⟩,
  ⟨[23,11,9,9],0x1,0x0,233⟩,
  ⟨[23,11,10,8],0x1,0x0,236⟩,
  ⟨[23,11,11,7],0x1,0x0,241⟩,
  ⟨[23,12,9,8],0x1,0x0,250⟩,
  ⟨[23,12,10,7],0x1,0x0,253⟩,
  ⟨[23,12,11,6],0x1,0x0,258⟩,
  ⟨[23,12,12,5],0x1,0x0,264⟩,
  ⟨[23,13,8,8],0x1,0x0,276⟩,
  ⟨[23,13,9,7],0x1,0x0,278⟩,
  ⟨[23,13,10,6],0x1,0x0,281⟩,
  ⟨[23,13,11,5],0x1,0x0,286⟩,
  ⟨[23,14,8,7],0x1,0x0,310⟩]

def gateData56 : Array RowGate := #[
  ⟨[23,14,9,6],0x1,0x0,312⟩,
  ⟨[24,10,9,9],0x1,0x0,218⟩,
  ⟨[24,10,10,8],0x1,0x0,221⟩,
  ⟨[24,11,9,8],0x1,0x0,232⟩,
  ⟨[24,11,10,7],0x1,0x0,235⟩,
  ⟨[24,11,11,6],0x1,0x0,240⟩,
  ⟨[24,12,8,8],0x1,0x0,247⟩,
  ⟨[24,12,9,7],0x1,0x0,249⟩,
  ⟨[24,12,10,6],0x1,0x0,252⟩,
  ⟨[24,12,11,5],0x1,0x0,257⟩,
  ⟨[24,13,8,7],0x1,0x0,275⟩,
  ⟨[24,13,9,6],0x1,0x0,277⟩,
  ⟨[25,9,9,9],0x1,0x0,210⟩,
  ⟨[25,10,9,8],0x1,0x0,217⟩,
  ⟨[25,10,10,7],0x1,0x0,220⟩,
  ⟨[25,11,8,8],0x1,0x0,229⟩]

def gateData57 : Array RowGate := #[
  ⟨[25,11,9,7],0x1,0x0,231⟩,
  ⟨[25,11,10,6],0x1,0x0,234⟩,
  ⟨[25,11,11,5],0x1,0x0,239⟩,
  ⟨[25,12,8,7],0x1,0x0,246⟩,
  ⟨[25,12,9,6],0x1,0x0,248⟩,
  ⟨[26,9,9,8],0x1,0x0,209⟩,
  ⟨[26,10,8,8],0x1,0x0,214⟩,
  ⟨[26,10,9,7],0x1,0x0,216⟩,
  ⟨[26,10,10,6],0x1,0x0,219⟩,
  ⟨[26,11,8,7],0x1,0x0,228⟩,
  ⟨[26,11,9,6],0x1,0x0,230⟩,
  ⟨[27,9,8,8],0x1,0x0,206⟩,
  ⟨[27,9,9,7],0x1,0x0,208⟩,
  ⟨[27,10,8,7],0x1,0x0,213⟩,
  ⟨[27,10,9,6],0x1,0x0,215⟩,
  ⟨[28,8,8,8],0x1,0x0,203⟩]

def gateData58 : Array RowGate := #[
  ⟨[28,9,8,7],0x1,0x0,205⟩,
  ⟨[28,9,9,6],0x1,0x0,207⟩,
  ⟨[29,8,8,7],0x1,0x0,202⟩,
  ⟨[6,12,13,12,9],0x1,0x0,684⟩,
  ⟨[7,10,14,12,9],0x1,0x0,623⟩,
  ⟨[7,10,16,10,9],0x1,0x0,626⟩,
  ⟨[7,11,13,12,9],0x1,0x0,660⟩,
  ⟨[7,12,10,13,10],0x1,0x0,670⟩,
  ⟨[7,12,12,13,8],0x1,0x0,683⟩,
  ⟨[7,13,9,13,10],0x1,0x0,691⟩,
  ⟨[8,8,7,8,8],0x1,0x0,584⟩,
  ⟨[8,8,8,8,8],0x1,0x0,588⟩,
  ⟨[8,9,9,9,9],0x1,0x0,596⟩,
  ⟨[8,9,14,12,9],0x1,0x0,599⟩,
  ⟨[8,9,16,10,9],0x1,0x0,600⟩,
  ⟨[8,10,8,14,12],0x1,0x0,604⟩]

def gateData59 : Array RowGate := #[
  ⟨[8,10,13,12,9],0x1,0x0,620⟩,
  ⟨[8,10,13,13,8],0x1,0x0,621⟩,
  ⟨[8,10,15,11,8],0x1,0x0,624⟩,
  ⟨[8,10,16,10,8],0x1,0x0,625⟩,
  ⟨[8,11,9,15,9],0x1,0x0,635⟩,
  ⟨[8,11,10,11,12],0x1,0x0,642⟩,
  ⟨[8,11,10,13,10],0x1,0x0,643⟩,
  ⟨[8,11,12,13,8],0x1,0x0,657⟩,
  ⟨[8,12,12,10,10],0x1,0x0,681⟩,
  ⟨[9,8,7,10,9],0x1,0x0,585⟩,
  ⟨[9,8,8,8,8],0x1,0x0,588⟩,
  ⟨[9,9,8,8,7],0x1,0x0,589⟩,
  ⟨[9,9,8,8,8],0x1,0x0,590⟩,
  ⟨[9,9,9,9,6],0x1,0x0,593⟩,
  ⟨[9,9,9,9,9],0x1,0x0,596⟩,
  ⟨[9,9,13,12,9],0x1,0x0,597⟩]

def gateData60 : Array RowGate := #[
  ⟨[9,9,13,13,8],0x1,0x0,598⟩,
  ⟨[9,10,12,12,9],0x1,0x0,619⟩,
  ⟨[9,10,14,10,9],0x1,0x0,622⟩,
  ⟨[9,11,9,13,10],0x1,0x0,634⟩,
  ⟨[9,11,12,11,9],0x1,0x0,656⟩,
  ⟨[9,12,8,8,7],0x1,0x0,661⟩,
  ⟨[10,8,7,11,8],0x1,0x0,586⟩,
  ⟨[10,8,8,8,8],0x1,0x0,588⟩,
  ⟨[10,9,8,8,7],0x1,0x0,589⟩,
  ⟨[10,10,10,11,11],0x1,0x0,616⟩,
  ⟨[10,10,10,14,8],0x1,0x0,617⟩,
  ⟨[10,10,12,10,10],0x1,0x0,618⟩,
  ⟨[11,11,11,10,9],0x1,0x0,651⟩,
  ⟨[11,11,11,11,8],0x1,0x0,655⟩,
  ⟨[12,11,10,10,9],0x1,0x0,641⟩,
  ⟨[12,11,11,11,7],0x1,0x0,654⟩]

def gateData61 : Array RowGate := #[
  ⟨[12,12,11,9,8],0x1,0x0,673⟩,
  ⟨[12,12,11,10,7],0x1,0x0,675⟩,
  ⟨[12,12,11,11,6],0x1,0x0,677⟩,
  ⟨[12,12,12,8,8],0x1,0x0,678⟩,
  ⟨[12,12,12,9,7],0x1,0x0,679⟩,
  ⟨[12,12,12,10,6],0x1,0x0,680⟩,
  ⟨[12,12,12,11,5],0x1,0x0,682⟩,
  ⟨[13,10,10,10,9],0x1,0x0,615⟩,
  ⟨[13,11,11,9,8],0x1,0x0,648⟩,
  ⟨[13,11,11,10,7],0x1,0x0,650⟩,
  ⟨[13,11,11,11,6],0x1,0x0,653⟩,
  ⟨[13,12,11,10,6],0x1,0x0,674⟩,
  ⟨[13,12,11,11,5],0x1,0x0,676⟩,
  ⟨[13,13,10,10,6],0x1,0x0,694⟩,
  ⟨[13,13,11,8,7],0x1,0x0,695⟩,
  ⟨[13,13,11,9,6],0x1,0x0,696⟩]

def gateData62 : Array RowGate := #[
  ⟨[14,11,9,9,9],0x1,0x0,633⟩,
  ⟨[14,11,10,9,8],0x1,0x0,638⟩,
  ⟨[14,11,10,10,7],0x1,0x0,640⟩,
  ⟨[14,11,11,8,8],0x1,0x0,645⟩,
  ⟨[14,11,11,9,7],0x1,0x0,647⟩,
  ⟨[14,11,11,10,6],0x1,0x0,649⟩,
  ⟨[14,11,11,11,5],0x1,0x0,652⟩,
  ⟨[14,12,10,10,6],0x1,0x0,669⟩,
  ⟨[14,12,11,8,7],0x1,0x0,671⟩,
  ⟨[14,12,11,9,6],0x1,0x0,672⟩,
  ⟨[14,13,9,8,8],0x1,0x0,688⟩,
  ⟨[14,13,9,9,7],0x1,0x0,690⟩,
  ⟨[14,13,10,8,7],0x1,0x0,692⟩,
  ⟨[14,13,10,9,6],0x1,0x0,693⟩,
  ⟨[14,14,8,8,8],0x1,0x0,699⟩,
  ⟨[14,14,9,8,7],0x1,0x0,700⟩]

def gateData63 : Array RowGate := #[
  ⟨[14,14,9,9,6],0x1,0x0,701⟩,
  ⟨[15,10,7,9,11],0x1,0x0,601⟩,
  ⟨[15,10,9,9,9],0x1,0x0,609⟩,
  ⟨[15,10,10,9,8],0x1,0x0,612⟩,
  ⟨[15,10,10,10,7],0x1,0x0,614⟩,
  ⟨[15,11,10,10,6],0x1,0x0,639⟩,
  ⟨[15,11,11,8,7],0x1,0x0,644⟩,
  ⟨[15,11,11,9,6],0x1,0x0,646⟩,
  ⟨[15,12,9,8,8],0x1,0x0,664⟩,
  ⟨[15,12,9,9,7],0x1,0x0,666⟩,
  ⟨[15,12,10,8,7],0x1,0x0,667⟩,
  ⟨[15,12,10,9,6],0x1,0x0,668⟩,
  ⟨[15,13,8,8,8],0x1,0x0,686⟩,
  ⟨[15,13,9,8,7],0x1,0x0,687⟩,
  ⟨[15,13,9,9,6],0x1,0x0,689⟩,
  ⟨[15,14,8,8,7],0x1,0x0,698⟩]

def gateData64 : Array RowGate := #[
  ⟨[16,9,9,9,9],0x1,0x0,596⟩,
  ⟨[16,10,10,10,6],0x1,0x0,613⟩,
  ⟨[16,11,9,8,8],0x1,0x0,630⟩,
  ⟨[16,11,9,9,7],0x1,0x0,632⟩,
  ⟨[16,11,10,8,7],0x1,0x0,636⟩,
  ⟨[16,11,10,9,6],0x1,0x0,637⟩,
  ⟨[16,12,8,8,8],0x1,0x0,662⟩,
  ⟨[16,12,9,8,7],0x1,0x0,663⟩,
  ⟨[16,12,9,9,6],0x1,0x0,665⟩,
  ⟨[16,13,8,8,7],0x1,0x0,685⟩,
  ⟨[17,9,9,9,8],0x1,0x0,595⟩,
  ⟨[17,10,9,8,8],0x1,0x0,606⟩,
  ⟨[17,10,9,9,7],0x1,0x0,608⟩,
  ⟨[17,10,10,8,7],0x1,0x0,610⟩,
  ⟨[17,10,10,9,6],0x1,0x0,611⟩,
  ⟨[17,11,8,8,8],0x1,0x0,628⟩]

def gateData65 : Array RowGate := #[
  ⟨[17,11,9,8,7],0x1,0x0,629⟩,
  ⟨[17,11,9,9,6],0x1,0x0,631⟩,
  ⟨[17,12,8,8,7],0x1,0x0,661⟩,
  ⟨[18,9,9,8,8],0x1,0x0,592⟩,
  ⟨[18,9,9,9,7],0x1,0x0,594⟩,
  ⟨[18,10,8,8,8],0x1,0x0,603⟩,
  ⟨[18,10,9,8,7],0x1,0x0,605⟩,
  ⟨[18,10,9,9,6],0x1,0x0,607⟩,
  ⟨[18,11,8,8,7],0x1,0x0,627⟩,
  ⟨[19,9,8,8,8],0x1,0x0,590⟩,
  ⟨[19,9,9,8,7],0x1,0x0,591⟩,
  ⟨[19,9,9,9,6],0x1,0x0,593⟩,
  ⟨[19,10,8,8,7],0x1,0x0,602⟩,
  ⟨[20,8,8,8,8],0x1,0x0,588⟩,
  ⟨[20,9,8,8,7],0x1,0x0,589⟩,
  ⟨[21,8,8,8,7],0x1,0x0,587⟩]

def gateData66 : Array RowGate := #[
  ⟨[7,9,9,9,9,9],0x1,0x0,958⟩,
  ⟨[8,8,9,9,9,9],0x1,0x0,940⟩,
  ⟨[8,9,12,8,8,7],0x1,0x0,965⟩,
  ⟨[8,10,8,7,11,8],0x1,0x0,966⟩,
  ⟨[9,9,8,7,10,9],0x1,0x0,953⟩,
  ⟨[10,9,9,8,8,8],0x1,0x0,956⟩,
  ⟨[10,9,9,9,9,6],0x1,0x0,957⟩,
  ⟨[10,10,8,8,8,8],0x1,0x0,967⟩,
  ⟨[10,10,9,8,8,7],0x1,0x0,968⟩,
  ⟨[11,9,8,8,8,8],0x1,0x0,954⟩,
  ⟨[11,9,9,8,8,7],0x1,0x0,955⟩,
  ⟨[12,8,8,8,8,8],0x1,0x0,939⟩,
  ⟨[13,8,8,7,8,8],0x1,0x0,938⟩]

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
  | _ => default

def gateCount : ℕ := 1069
def rootIDs : List ℕ := [197,553,545,536,527,517,507,496,196,876,858,837,812,785,577,832,807,780,758,572,774,752,566,732,560,552,544,535,526,516,506,495,485,195,998,988,914,982,905,894,880,862,841,816,789,581,890,875,857,836,811,784,576,853,831,806,779,757,571,801,773,751,565,746,731,559,551,543,534,525,515,505,494,484,194,1062,1051,1047,1041,1032,1022,1008,929,1038,1029,1019,1005,926,1015,1001,991,922,931,916,907,896,882,864,843,818,583,1025,1013,999,989,920,997,987,913,981,904,893,879,861,840,815,788,580,986,978,901,889,874,856,835,810,783,575,871,852,830,805,778,756,570,826,800,772,750,564,768,745,730,558,725,550,542,533,524,514,504,493,483,474,193,1068,1058,1059,1055,1066,1064,1054,1052,1048,1042,1033,1023,930,1060,1050,1046,1040,1031,1021,1007,928,1037,1028,1018,1004,925,1014,1000,990,921,936,915,906,895,881,863,842,817,582,1056,1044,1036,1027,1017,1003,924,933,1009,932,937,919,996,934,912,980,903,892,878,860,839,814,787,579,1012,994,935,910,985,977,900,888,873,855,834,809,782,574,975,886,870,851,829,804,777,755,569,848,825,799,771,749,563,796,767,744,729,557,740,724,549,714,541,532,523,513,503,492,482,473,192,1067,1065,1063,1053,1061,1049,1045,1039,1030,1020,1006,927,1057,1043,1035,1026,1016,1002,923,947,946,943,945,918,995,951,911,979,902,891,877,859,838,813,786,578,1034,942,948,941,960,917,1011,993,944,909,984,976,899,887,872,854,833,808,781,573,970,950,952,898,949,885,869,850,828,803,776,754,568,973,867,847,824,798,770,748,562,822,795,766,743,728,556,763,739,723,548,720,713,540,531,522,512,502,491,481,472,465,191,1024,1010,992,959,908,962,963,961,897,964,884,868,849,827,802,775,753,567,983,974,883,972,866,846,823,797,769,747,561,845,821,794,765,742,727,555,792,762,738,722,547,736,719,712,539,709,530,521,511,501,490,480,471,464,190,971,969,865,844,820,793,764,741,726,554,819,791,761,737,721,546,760,735,718,711,538,716,708,529,705,520,510,500,489,479,470,463,457,189,790,759,734,717,710,537,733,658,659,528,707,704,519,509,499,488,478,469,462,456,188,715,706,703,518,702,508,498,487,477,468,461,455,451,187,697,497,486,476,467,460,454,450,186,475,466,459,453,449,446,185,458,452,448,445,184,447,444,443,183,442,182,181,180,179,178,177,176,175,174,173,26]

end ToroidalSide52Irreducible

namespace ToroidalSide52Irreducible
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

theorem gateBlocks (b:ℕ) (h:b<67) : gateBlock b=true := by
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
theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i<1069:=hi
  have group:=gateBlocks (i/16) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide52Irreducible

namespace ToroidalSide52Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 52 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 26 2 0 52

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 52 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=>52 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=52) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=>52 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 26 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide52Irreducible

namespace ToroidalSide52Irreducible
open ToroidalSide52Strong

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order.Perm s ∧
      (gateData id).order.sum=52 ∧ 0 < width (gateData id).cap 0)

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
    ∃w,w.Perm s ∧ Wins w [52,0,0,0] := by
  obtain ⟨id,h⟩:=cover_mem profiles rootIDs covered s mem
  have facts : id < gateCount ∧ (gateData id).order.Perm s ∧ (gateData id).order.sum=52 ∧
        0 < width (gateData id).cap 0 := of_decide_eq_true h
  obtain ⟨inside,perm,total,low⟩:=facts
  have win:=gates_win gateData coeffId gateCount checkedGate id inside 0 0 low
  rw [total] at win
  exact ⟨_,perm,win⟩

end ToroidalSide52Irreducible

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

namespace ToroidalSide52Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 52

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

end ToroidalSide52Strong

namespace ToroidalSide52Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 52 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [52,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 3 (fun _=>0)=[52,0,0,0] := hist_initial 3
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
    (win : Wins sizes [52,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide52Strong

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

namespace ToroidalSide52Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide52Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→52 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=>52 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [52,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=52)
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
  change c.sum=52 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=>52 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=52)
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

end ToroidalSide52Irreducible

namespace ToroidalSide52Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide52Strong
theorem shape52 (A : K→Finset K) (mass : (∑i,(A i).card)=52)
    (two : ∀i,(A i).Nonempty→2≤(A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3) ∧ permitted (r.count 2) (r.count 3) :=
  shape_of_wins winner A mass two
end ToroidalSide52Irreducible

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := ToroidalSide52Irreducible.shape52
