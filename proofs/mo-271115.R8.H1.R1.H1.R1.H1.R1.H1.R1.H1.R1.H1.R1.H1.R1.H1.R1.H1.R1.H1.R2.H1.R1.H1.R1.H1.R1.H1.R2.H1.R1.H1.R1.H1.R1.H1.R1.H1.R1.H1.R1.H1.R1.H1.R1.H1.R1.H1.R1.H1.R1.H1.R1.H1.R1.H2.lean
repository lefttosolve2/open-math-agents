import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 98 by 98 board to meet the bounds for rows of size two to four.
Ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
For seven columns of size fourteen, take finite differences modulo seven.
They rule out constant projected overlap for four of the columns, forcing a
choice of three with at most four pairs of marks in common rows.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical98
section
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

/-- In particular, a single shuffle suffices for any ceil(2n/3) marks. -/
theorem two_thirds {n : Nat} [NeZero n] (hn : 3 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  apply board S (by omega)
  have h1 : 3*S.card ≤ 2*n+2 := by omega
  have h2 : 3*(S.card-1) ≤ 2*n-1 := by omega
  have pair := Nat.mul_le_mul h1 h2
  have high : 2*((2*n+2)*(2*n-1)) < 9*(n*n) := by
    zify [show 1 ≤ 2*n by omega]
    nlinarith [sq_pos_of_pos (show (0:Int) < n-2 by omega)]
  nlinarith only [pair, high]

private def allowance (k : Nat) : Nat :=
  [0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,7,8,8,9][k]?.getD 0

private theorem cert : ∀ b t : Fin 33, b.val+t.val ≤ 32 →
    b.val*t.val + (35-b.val)*allowance t.val < 35*(allowance (b.val+t.val)+1) := by decide +kernel
private theorem nine : ∀ k : Fin 33, allowance k.val ≤ 9 := by decide +kernel

private theorem overlap (A B : Finset K) :
    ∃ x : K, Fintype.card K * (A ∩ B.image (fun b => b+x)).card ≤ A.card*B.card := by
  classical
  let pairs := fun x => (A ×ˢ B).filter (fun p => p.1-p.2=x)
  have sum : (∑ x : K, (pairs x).card) = A.card*B.card := by
    simpa [pairs] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) (univ : Finset K)
      (fun p => p.1-p.2)
  obtain ⟨x,hx⟩ : ∃ x, Fintype.card K * (pairs x).card ≤ A.card*B.card := by
    by_contra! no
    have gt := sum_lt_sum_of_nonempty (univ_nonempty (α:=K)) (fun x _ => no x)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum] at gt
    simp at gt
  refine ⟨x, (Nat.mul_le_mul_left _ ?_).trans hx⟩
  apply card_le_card_of_injOn (fun y => (y,y-x))
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hy
    obtain ⟨b,hb,eq⟩ := mem_image.mp hb
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa using hb⟩,by simp⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

private def covered {I : Type*} (B : I → Finset K) (s : Finset I) (v : I → K) :=
  s.biUnion (fun i => (B i).image (fun y => y+v i))

private theorem vertical32 {I : Type*} [DecidableEq I] (B : I → Finset K) (s : Finset I)
    (hn : 35 ≤ Fintype.card K) (small : (∑ j ∈ s, (B j).card) ≤ 32) :
    ∃ v : I → K, (∑ j ∈ s, (B j).card) ≤ (covered B s v).card + allowance (∑ j ∈ s, (B j).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i s fresh ih =>
    simp only [sum_insert fresh] at small ⊢
    let b := (B i).card
    let t := ∑ j ∈ s, (B j).card
    change b+t ≤ 32 at small
    obtain ⟨v,old⟩ := ih (by omega)
    let A := covered B s v
    change t ≤ A.card + allowance t at old
    have limit : A.card ≤ t := calc
      _ ≤ ∑ j ∈ s, ((B j).image (fun y => y+v j)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_image_le
    obtain ⟨x,hx⟩ := overlap A (B i)
    let X := (B i).image (fun y => y+x)
    let l := (A ∩ X).card
    have cardX : X.card = b := card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    have combine := card_union_add_card_inter A X
    change (A ∪ X).card + l = A.card + X.card at combine
    rw [cardX] at combine
    let w := Function.update v i x
    have cover : covered B (insert i s) w = A ∪ X := by
      unfold covered
      rw [Finset.biUnion_insert]
      have oldsets : s.biUnion (fun j => (B j).image (fun y => y+w j)) = A := by
        apply Finset.biUnion_congr rfl
        intro j hj
        have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
        simp [w,Function.update_of_ne ne]
      rw [oldsets]
      simp [w,X,union_comm]
    refine ⟨w,?_⟩
    change b+t ≤ (covered B (insert i s) w).card + allowance (b+t)
    rw [cover]
    have L : 35*l ≤ A.card*b := (Nat.mul_le_mul_right l hn).trans hx
    have c := cert ⟨b,by omega⟩ ⟨t,by omega⟩ small
    change b*t + (35-b)*allowance t < 35*(allowance (b+t)+1) at c
    have e : t - A.card ≤ allowance t := by omega
    have product := Nat.mul_le_mul_left (35-b) e
    have hb : b ≤ 35 := by omega
    zify [hb,limit] at product c L combine ⊢
    nlinarith

private theorem horizontal_cert : ∀ k t e : Fin 11, 2 ≤ k.val → t.val*(k.val-1) ≤ e.val →
    e.val+(k.val-1) ≤ 9 → k.val*(e.val+t.val) ≤ 32 := by decide +kernel

private theorem horizontal32 {I : Type*} [Fintype I] [DecidableEq I] (R : I → Finset K)
    (hn : 35 ≤ Fintype.card K) (size : (∑ i, (R i).card) ≤ 32)
    (excess : (∑ i, ((R i).card-1)) ≤ 9) :
    ∃ h : I → K, ∀ i ∈ univ, ∀ j ∈ univ, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  apply ordered_pack R univ
  intro s _ i hi minimum
  let t := s.erase i
  let k := (R i).card
  let e := ∑ j ∈ t, ((R j).card-1)
  have subsize : (∑ j ∈ t, (R j).card) ≤ 32 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ t) (by intros; omega)).trans size
  have subex : (∑ j ∈ s, ((R j).card-1)) ≤ 9 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (by intros; omega)).trans excess
  have exactSum := s.sum_erase_add (fun j => (R j).card-1) hi
  change e+(k-1) = _ at exactSum
  change (∑ j ∈ t, k*(R j).card) < Fintype.card K
  rw [← Finset.mul_sum]
  by_cases low : k ≤ 1
  · have := Nat.mul_le_mul_right (∑ j ∈ t, (R j).card) low
    omega
  · have card (j) (hj : j ∈ t) : k ≤ (R j).card := minimum j (mem_of_mem_erase hj)
    have total : (∑ j ∈ t, (R j).card) = e+t.card := calc
      _ = ∑ j ∈ t, (((R j).card-1)+1) :=
        sum_congr rfl fun j hj => by have := card j hj; omega
      _ = _ := by simp [e,Finset.sum_add_distrib]
    have lower : t.card*(k-1) ≤ e := calc
      _ = ∑ _j ∈ t, (k-1) := by simp
      _ ≤ _ := sum_le_sum fun j hj => Nat.sub_le_sub_right (card j hj) 1
    have tc : t.card ≤ e := by
      have one := Nat.mul_le_mul_left t.card (show 1 ≤ k-1 by omega)
      omega
    have hk : 2 ≤ k := by omega
    have h9 : e+(k-1) ≤ 9 := by omega
    have b := horizontal_cert ⟨k,by omega⟩ ⟨t.card,by omega⟩ ⟨e,by omega⟩ hk lower h9
    change k*(e+t.card) ≤ 32 at b
    rw [total]
    omega

/-- The 32-mark one-shuffle packing lemma, in (column,row) coordinates. -/
theorem group32 (S : Finset (K×K)) (hn : 35 ≤ Fintype.card K) (hs : S.card ≤ 32) :
    ∃ v h : K → K, Function.Injective (fun P : S => P.val.1 + h (height v P.val)) := by
  classical
  let col := fun c => S.filter (fun P => P.1=c)
  let B := fun c => (col c).image Prod.snd
  have bc (c : K) : (B c).card = (col c).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have columnTotal : (∑ c, (B c).card) = S.card := by
    simp_rw [bc]
    simpa [col] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) Prod.fst
  obtain ⟨v,spread⟩ := vertical32 B univ hn (columnTotal.trans_le hs)
  rw [columnTotal] at spread
  let R := fun y => (fiber S v y).image Prod.fst
  have unique {P Q : K×K} (hx : P.1=Q.1) (hy : height v P=height v Q) : P=Q := by
    apply Prod.ext hx
    unfold height at hy
    rw [hx] at hy
    exact add_right_cancel hy
  have rc (y : K) : (R y).card = (fiber S v y).card := by
    apply card_image_of_injOn
    intro P hp Q hq eq
    exact unique eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have rowTotal : (∑ y, (R y).card) = S.card := by
    simp_rw [rc]
    simpa [fiber] using sum_card_fiberwise_eq_card_filter S (univ : Finset K) (height v)
  have cover : covered B univ v = univ.filter (fun y => 0 < (R y).card) := by
    ext y
    simp only [covered,mem_biUnion,mem_univ,true_and,mem_image,mem_filter,rc,card_pos]
    constructor
    · rintro ⟨c,r,hr,rfl⟩
      obtain ⟨P,hp,rfl⟩ := mem_image.mp hr
      obtain ⟨hp,ex⟩ := mem_filter.mp hp
      exact ⟨P,mem_filter.mpr ⟨hp,by simp [height,ex]⟩⟩
    · rintro ⟨P,hp⟩
      obtain ⟨hp,hy⟩ := mem_filter.mp hp
      exact ⟨P.1,P.2,mem_image_of_mem Prod.snd (mem_filter.mpr ⟨hp,rfl⟩),hy⟩
  rw [cover,card_filter] at spread
  have eq : (∑ y, ((R y).card-1)) + (∑ y, if 0 < (R y).card then 1 else 0) = S.card := by
    rw [← rowTotal, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split <;> omega
  have bounded := nine ⟨S.card,by omega⟩
  change allowance S.card ≤ 9 at bounded
  obtain ⟨h,sep⟩ := horizontal32 R hn (rowTotal.trans_le hs) (by omega)
  refine ⟨v,h,?_⟩
  intro P Q eq'
  change P.val.1+h (height v P.val) = Q.val.1+h (height v Q.val) at eq'
  by_cases same : height v P.val = height v Q.val
  · rw [same] at eq'
    exact Subtype.ext (unique (add_right_cancel eq') same)
  · have mem (X : S) : X.val.1 ∈ R (height v X.val) :=
      mem_image_of_mem Prod.fst (mem_filter.mpr ⟨X.property,rfl⟩)
    exact (sep _ (mem_univ _) _ (mem_univ _) same _ (mem P) _ (mem Q) eq').elim

/-- Exactly the support used by the all-size diameter argument. -/
theorem repair_board {n : Nat} [NeZero n] (hn : 35 ≤ n) (S : Finset (Fin n × Fin n))
    (hm : S.card ≤ if n < 48 then 32 else (2*n+2)/3) :
    ∃ v h : Fin n → Fin n,
      Function.Injective (fun P : S => P.val.2 + h (P.val.1 + v P.val.2)) := by
  classical
  split at hm
  · let T := S.image Prod.swap
    have card : T.card = S.card := Finset.card_image_of_injective _ Prod.swap_injective
    obtain ⟨v,h,hh⟩ := group32 T (by simpa using hn) (card.trans_le hm)
    refine ⟨v,h,?_⟩
    intro P Q eq
    let sw (X : S) : T := ⟨X.val.swap, mem_image_of_mem _ X.property⟩
    exact Subtype.ext (Prod.swap_injective (congrArg Subtype.val (hh (a₁:=sw P) (a₂:=sw Q) eq)))
  · exact two_thirds (by omega) S hm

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
      (∀ y, next y ≤ 2) ∧ ((doubles next).card ≤ (doubles l).card ∨
        (A.card=2 ∧ (doubles next).card ≤ (doubles l).card+1 ∧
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
  change (doubles next).card ≤ (doubles l).card ∨
    (A.card=2 ∧ (doubles next).card ≤ (doubles l).card+1 ∧ _)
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
end

section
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
end

section
namespace ToroidalSide98Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (98*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 98+15 ∧ 3*(3*t+4*q) ≤ 98+8 ∧ 3*p+2*(3*t+4*q) ≤ 98+1
instance (p t q : ℕ) : Decidable (permitted p t q) := by unfold permitted; infer_instance

def terminal (u : State) : Bool :=
  decide (permitted (u.getD 2 0) (u.getD 3 0) (u.getD 4 0))

def Wins : List ℕ→State→Prop
  | [],u => terminal u=true
  | a::rest,u => ∃w : List ℤ, ∀h : State, h.length=5 → h.sum=a →
      (∀j < 5,h.getD j 0 ≤ u.getD j 0) → score 4 a u h w ≤ 0 →
        h.getD 4 0=0 ∧ Wins rest (next 4 u h)

theorem tab_at (d : ℕ) (f : ℕ → ℕ) {k : ℕ} (h : k < d+1) :
    (tab d f).getD k 0=f k := by
  rw [List.getD_eq_getElem _ _ (by simpa [tab] using h)]
  simp [tab]

theorem tab_total (d : ℕ) (f : ℕ → ℕ) : (tab d f).sum=∑ k∈range (d+1), f k := by
  have eq : (List.range (d+1)).toFinset=range (d+1) := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=d+1))).symm

end ToroidalSide98Strong
end

section
namespace ToroidalSide98Irreducible
open ToroidalSide98Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  /-- Price indices follow one another in slice order, with no gaps. -/
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 1024 then 1 else if word < 1329227995784915872903807060280344576 then 12 else 96

def width (word t q : ℕ) : ℕ :=
  if t < 12 ∧ t+12*q < spanCells word then (word >>> (10*(t+12*q)))%1024 else 0

def shape (r p t q : ℕ) : State :=
  let y:=98-r-2*p-3*t-4*q
  [98-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=98-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 98 ∧ (q=0 ∨ bound < 98*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 98*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 98*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((98*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(98*(e:ℤ)-a*x)+(b:ℤ)*(98*f-a*y)+(c:ℤ)*(98*g-a*p)+(d:ℤ)*(98*k-a*t)+(u:ℤ)*(98*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=98-(a+rest.sum)-2*p-3*t-4*q
  let x:=98-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 98 ∧ (q=0 ∨ bound < 98*u) := of_decide_eq_true ok
  refine ⟨[0,b,c,d,u],?_⟩
  intro h len mass cap scoreOK
  rcases h with _|⟨e,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨f,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨g,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨k,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨l,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨m,h⟩
  case cons => simp only [List.length_cons] at len;omega
  have hx : e ≤ x := cap 0 (by decide)
  have hy : f ≤ y := cap 1 (by decide)
  have hp : g ≤ p := cap 2 (by decide)
  have ht : k ≤ t := cap 3 (by decide)
  have hq : l ≤ q := cap 4 (by decide)
  change score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] ≤ 0 at scoreOK
  rw [expand_score] at scoreOK
  have sc : 98*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((98*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
    exact_mod_cast z
  have l0 : l=0 := by
    rcases input.2 with hz|hz
    · omega
    · by_contra! pos
      have ul : u ≤ u*l := by simpa using (Nat.mul_le_mul_left u (show 1 ≤ l by omega))
      omega
  subst l
  simp only [Nat.mul_zero,Nat.add_zero] at sc
  refine ⟨rfl,?_⟩
  change e+(f+(g+(k+0)))=a at mass
  have ik : k∈List.range (min t a+1) := List.mem_range.mpr (by omega)
  have ig : g∈List.range (min p (a-k)+1) := List.mem_range.mpr (by omega)
  have rule : min (a-k-g) y < width nextCap (t-k+g) (q+k)-(p-g) ∨
      bound < 98*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 98*(d*k) := of_decide_eq_true high
      omega
    · exact of_decide_eq_true (List.all_eq_true.mp rows g ig)
  have admits : p-g+f < width nextCap (t-k+g) (q+k) := by
    by_contra! h
    have hf : width nextCap (t-k+g) (q+k)-(p-g) ≤ f := by omega
    have bf:=Nat.mul_le_mul_left b hf
    omega
  have nextShape : next 4 [x,y,p,t,q] [e,f,g,k,0]=shape rest.sum (p-g+f) (t-k+g) (q+k) := by
    change [x-e,y-f+e,p-g+f,t-k+g,q+k]=_
    unfold shape
    have total:=input.1
    dsimp [x,y] at hx hy ⊢
    simp only [List.cons.injEq, and_true]
    omega
  change Wins rest (next 4 [x,y,p,t,q] [e,f,g,k,0])
  rw [nextShape]
  exact after _ _ _ admits

private theorem hitsFive (h : State) (len : h.length = 5) :
    ∃ e f g k l : ℕ, h = [e,f,g,k,l] := by
  rcases h with _|⟨e,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨f,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨g,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨k,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨l,h⟩ <;> simp only [List.length_cons,List.length_nil] at len
  · contradiction
  rcases h with _|⟨m,h⟩
  · exact ⟨e,f,g,k,l,rfl⟩
  · simp only [List.length_cons] at len
    omega

private theorem firstStart (a : ℕ) (rest : List ℕ)
    (later : Wins rest [98-a,a,0,0,0]) : Wins (a::rest) [98,0,0,0,0] := by
  refine ⟨[0,0,0,0,0],?_⟩
  intro h len mass cap _
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hf : f = 0 := le_antisymm (cap 1 (by decide)) (Nat.zero_le _)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst f; subst g; subst k; subst l
  change e = a at mass
  subst e
  refine ⟨rfl, ?_⟩
  change Wins rest [98-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=98)
    (later : ∀ f : ℕ, f ≤ b*a/98 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [98,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 98-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 98*f ≤ b*a := by
    change score 4 b [98-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((98*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [98-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [98-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [98] [98,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,98,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%12) (l/12))).all (fun p => test p (l%12) (l/12)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 12 ∧ t+12*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+12*q) (List.mem_range.mpr ht.2)
  have rem : (t+12*q)%12=t := by omega
  have div : (t+12*q)/12=q := by omega
  rw [rem,div] at all
  exact List.all_eq_true.mp all p (List.mem_range.mpr fits)

def gateOK (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ×ℕ) (i : ℕ) : Bool :=
  let row:=get i
  match row.order with
  | [] => cellsOK row.cap (fun p t q => terminal (shape 0 p t q))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      cellsOK row.cap (fun p t q =>
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (12*(p+((row.cap % (1 <<< (10*(t+12*q))))%1023))))%4096)) child.cap)

theorem gates_win (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ×ℕ) (count : ℕ)
    (checks : ∀i < count,gateOK get prices i=true) (i : ℕ) (inside : i < count)
    (p t q : ℕ) (fits : p < width (get i).cap t q) : Wins (get i).order (shape (get i).order.sum p t q) := by
  induction i using Nat.strong_induction_on generalizing p t q with
  | h i ih =>
    have check:=checks i inside
    cases eq : (get i).order with
    | nil =>
      simp only [gateOK,eq] at check
      exact cellOK _ _ check p t q fits
    | cons a tail =>
      simp only [gateOK,eq] at check
      obtain ⟨less,steps⟩:=Bool.and_eq_true_iff.mp check
      have lc : (get i).tailId < i ∧ (get (get i).tailId).order=tail := of_decide_eq_true less
      obtain ⟨smaller,correct⟩:=lc
      have step:=cellOK _ _ steps p t q fits
      let vec:=prices (((get i).coeff >>> (12*(p+(((get i).cap % (1 <<< (10*(t+12*q))))%1023))))%4096)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide98Irreducible

end

section
namespace ToroidalSide98Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,2,0,0),(1,1,1,12),(1,1,1,11),(1,1,1,10),(1,2,2,0),(1,1,1,9),(1,1,1,13),(1,1,1,5),(1,1,8,0),(1,1,1,14),(1,1,1,8),(1,1,1,6),(1,1,1,7),(1,1,9,0),(1,1,1,15),(1,1,1,16),(1,1,7,0),(1,1,1,4),(1,1,1,17),(1,3,0,0),(1,2,8,0),(1,2,1,13),(1,1,6,0),(1,2,1,11),(1,1,1,18),(1,2,1,12),(1,2,1,10),(1,2,1,14),(1,2,1,9),(1,2,1,8),(1,1,10,0),(1,2,1,7),(1,1,1,19),(1,2,1,6),(1,2,1,15),(1,2,9,0),(1,2,1,5),(1,1,1,21),(1,1,1,20),(1,3,2,0),(1,2,2,12),(1,2,2,11),(1,2,2,10),(1,2,6,0),(1,2,7,0),(1,1,2,12),(1,1,2,10),(1,1,1,22),(1,1,2,11),(1,1,2,9),(1,2,1,16),(1,1,2,14),(1,3,2,8),(1,1,2,8),(1,2,2,9),(1,2,2,8),(1,3,2,12),(1,1,1,25),(1,2,3,12),(1,2,2,14),(1,2,2,13),(1,3,2,10),(2,3,0,0),(1,1,1,23),(1,3,2,14),(1,1,11,0),(1,2,1,17),(1,1,2,13),(1,2,2,6),(1,2,3,13),(1,1,2,7),(1,3,2,9),(1,1,2,6),(1,3,2,5),(1,3,6,0),(1,2,10,0),(1,2,3,11),(1,1,1,24),(1,2,3,10),(1,3,2,13),(1,2,3,14),(1,3,2,16),(1,3,2,11),(1,2,1,4),(1,1,2,15),(1,1,1,31),(1,1,2,5),(1,3,2,6),(1,1,1,26),(1,2,1,18),(1,2,2,5),(1,1,1,28),(1,3,2,19),(1,2,2,16),(1,1,2,16),(1,3,2,15),(1,3,2,18),(1,3,2,17),(1,3,2,7),(2,3,14,0),(1,1,1,27),(1,1,5,0),(196,1,980,0),(1,2,2,15),(1,2,3,16),(1,2,3,9),(1,1,1,30),(1,3,3,9),(1,2,3,8),(1,2,3,7),(1,3,3,6),(1,3,3,0),(1,3,2,21),(1,2,3,15),(1,1,1,32),(1,3,3,7),(2,5,12,0),(1,2,11,0),(2,3,18,0),(98,1,490,0),(392,392,1372,0),(1,2,2,18),(1,1,0,10),(1,2,3,17),(1,3,2,20),(1,1,1,40),(1,1,0,5),(1,2,3,6),(1,1,4,0),(2,5,0,0),(162,1,608,0),(2,3,1,0),(1,1,2,17),(1,2,1,19),(1,1,1,29),(1,3,3,12),(1,1,0,6),(1,2,3,5),(1,1,0,4),(1,1,12,0),(2,3,16,0),(3,4,0,0),(267,236,939,0),(488,414,1614,0),(392,446,1416,0),(35,1,259,0),(196,1,1078,0),(311,454,1555,0),(716,668,2548,0),(392,588,1568,0),(98,1,539,0),(260,1,946,0),(686,882,1,0),(588,784,1,0),(94,139,388,0),(131,1,463,0),(382,642,1602,0),(253,339,1012,0),(292,357,864,0),(458,546,1,0),(47,82,158,0),(6,1,22,0),(14,21,56,0),(14,1,49,0),(24,34,1,0),(16,1,41,0),(25,36,1,0),(16,23,1,0),(84,112,1,0),(811,1099,2433,0),(588,784,1568,0),(245,343,1,0),(784,1078,1,0),(882,1078,1,0),(686,784,1,0),(147,196,1,0),(42,70,126,0),(1,1,1,37),(1,3,2,23),(1,1,1,39),(1,2,4,0),(1,3,7,0),(1,2,5,0),(1,2,12,0),(21168,35280,144649,0),(21675,36125,146966,0),(15552,25920,123553,0),(3,4,24,0),(2,3,12,0),(1375,1315,4246,0),(111,254,620,0),(209,167,925,0),(122,229,652,0),(176,255,709,0),(226,181,934,0),(218,261,1001,0),(196,337,835,0),(117,166,489,0),(152,245,701,0),(214,307,981,0),(288,346,1296,0),(332,341,1303,0),(317,290,1241,0),(409,472,1713,0),(294,343,1078,0),(352,410,1323,0),(279,237,1066,0),(347,375,1163,0),(730,730,2360,0),(228,376,1451,0),(801,748,3000,0),(329,278,1143,0),(334,432,1325,0),(373,398,1464,0),(545,632,1978,0),(592,591,2093,0),(694,634,2262,0),(337,290,1211,0),(276,414,1051,0),(614,711,2161,0),(565,552,1775,0),(664,775,2090,0),(144,162,603,0),(537,745,2176,0),(17,1,88,0),(440,476,1494,0),(703,957,2666,0),(51,1,345,0),(171,190,777,0),(143,165,583,0),(205,383,820,0),(323,454,1176,0),(392,588,1372,0),(215,280,847,0),(175,256,741,0),(452,534,1818,0),(51,1,296,0),(202,283,765,0),(77,175,420,0),(258,188,946,0),(85,159,329,0),(290,508,1064,0),(292,310,998,0),(125,220,489,0),(263,324,943,0),(48,83,165,0),(399,531,1084,0),(433,630,1199,0),(516,688,1367,0),(507,866,2472,0),(345,665,1903,0),(410,682,2183,0),(419,695,2253,0),(392,588,1,0),(475,510,2837,0),(379,571,1857,0),(277,295,1336,0),(733,948,3567,0),(352,663,1756,0),(554,831,2350,0),(555,567,2668,0),(742,816,3333,0),(296,589,1379,0),(358,397,1531,0),(281,424,1267,0),(804,806,2976,0),(983,1002,3658,0),(980,1372,4116,0),(810,1025,3229,0),(562,739,2040,0),(750,655,3064,0),(385,382,1985,0),(280,379,1201,0),(617,589,2360,0),(1014,1101,3882,0),(311,352,1244,0),(179,248,716,0),(247,337,1332,0),(588,882,1,0),(682,959,3005,0),(615,977,3135,0),(277,344,1385,0),(537,752,2685,0),(328,488,1686,0),(426,541,2158,0),(345,575,1816,0),(162,1,662,0),(679,798,3066,0),(539,784,2205,0),(44,1,222,0),(341,450,1365,0),(554,901,2314,0),(1074,1191,4217,0),(1179,1296,4442,0),(646,746,2560,0),(358,508,1344,0),(525,714,2772,0),(304,369,1339,0),(1538,1796,4908,0),(458,570,1472,0),(588,1176,3038,0),(52,1,594,0),(294,392,1764,0),(358,716,1941,0),(324,648,1922,0),(490,784,1,0),(311,678,1541,0),(294,392,1519,0),(520,816,2488,0),(547,777,2286,0),(311,437,1555,0),(554,590,2591,0),(294,490,1470,0),(840,784,3577,0),(310,482,1313,0),(554,831,2073,0),(309,372,1224,0),(490,735,2058,0),(452,750,1880,0),(818,1030,2821,0),(784,1176,2744,0),(517,529,1744,0),(1419,1643,4223,0),(407,439,1240,0),(1952,1873,5521,0),(669,1111,3192,0),(311,339,1555,0),(376,550,1754,0),(537,769,2685,0),(46,1,240,0),(196,294,882,0),(564,900,2339,0),(306,472,1413,0),(1206,1715,4824,0),(294,1,1176,0),(1415,1890,5293,0),(411,984,1837,0),(652,837,2608,0),(549,777,2206,0),(524,629,1892,0),(1368,1466,4078,0),(373,359,1098,0),(1990,2186,6204,0),(831,1287,3282,0),(780,1030,3363,0),(588,980,2352,0),(377,276,1603,0),(362,520,1586,0),(421,631,1684,0),(669,485,2670,0),(118,281,517,0),(173,358,748,0),(723,948,2409,0),(814,1068,2500,0),(993,1200,2761,0),(64,204,314,0),(57,1,363,0),(86,102,446,0),(303,573,1546,0),(45,1,237,0),(110,188,677,0),(82,188,434,0),(65,92,1,0),(286,482,1226,0),(86,1,374,0),(73,115,468,0),(135,165,675,0),(87,143,422,0),(49,1,245,0),(267,446,1094,0),(145,82,690,0),(270,335,1210,0),(123,159,621,0),(122,104,642,0),(450,481,2005,0),(147,224,728,0),(61,1,310,0),(297,421,1424,0),(77,143,313,0),(335,433,1311,0),(300,321,1209,0),(204,368,816,0),(70,125,274,0),(622,654,2176,0),(429,444,1537,0),(480,566,1589,0),(666,771,2218,0),(172,159,589,0),(229,222,789,0),(246,466,1061,0),(155,292,794,0),(57,1,453,0),(62,55,348,0),(144,275,817,0),(60,131,343,0),(37,1,221,0),(57,1,400,0),(137,125,628,0),(155,212,841,0),(85,146,464,0),(41,1,199,0),(117,98,513,0),(450,481,2054,0),(131,200,655,0),(39,1,150,0),(139,219,695,0),(49,98,245,0),(508,650,2153,0),(26,55,122,0),(278,417,1021,0),(59,100,236,0),(184,153,717,0),(176,320,645,0),(71,131,287,0),(498,607,1724,0),(172,241,585,0),(582,663,1940,0),(145,80,692,0),(270,339,1218,0),(227,263,1135,0),(96,125,468,0),(307,499,1357,0),(121,206,537,0),(605,841,2420,0),(129,1,429,0),(188,214,653,0),(397,547,1568,0),(179,543,782,0),(326,283,1106,0),(204,395,816,0),(230,265,730,0),(116,179,381,0),(245,441,882,0),(156,297,541,0),(346,322,1264,0),(378,512,1720,0),(142,229,679,0),(180,165,626,0),(155,275,682,0),(58,111,256,0),(343,588,1372,0),(139,37,486,0),(409,482,1373,0),(129,177,516,0),(203,96,664,0),(516,613,1644,0),(177,199,607,0),(556,612,1823,0),(850,1128,2717,0),(222,310,717,0),(210,298,683,0),(196,371,1008,0),(196,1,1274,0),(240,138,1146,0),(436,674,2251,0),(272,468,1366,0),(62,1,332,0),(267,390,1112,0),(282,380,1403,0),(480,566,2203,0),(206,351,911,0),(160,1,736,0),(337,537,1173,0),(430,309,1727,0),(611,763,2428,0),(396,453,1658,0),(156,1,548,0),(377,493,1787,0),(136,220,628,0),(534,663,2160,0),(416,430,1656,0),(1159,1191,3545,0),(577,856,2140,0),(196,1,882,0),(71,121,309,0),(706,936,2319,0),(1023,971,3036,0),(360,358,1096,0),(1014,1124,3084,0),(1293,1364,3470,0),(528,644,1700,0),(1248,1196,3654,0),(193,200,592,0),(239,295,1369,0),(468,528,1698,0),(208,351,909,0),(289,195,1343,0),(470,564,2238,0),(430,476,1948,0),(564,867,2580,0),(231,345,1103,0),(728,726,2838,0),(421,618,1781,0),(202,301,922,0),(1115,1471,4384,0),(246,202,896,0),(371,481,1479,0),(234,182,884,0),(1096,1124,2776,0),(724,768,2462,0),(314,378,1224,0),(222,392,725,0),(679,841,1845,0),(1412,1508,4114,0),(488,616,1592,0),(717,862,2419,0),(181,172,543,0),(1452,1479,3892,0),(580,625,1580,0),(267,304,909,0),(908,1001,3417,0),(433,621,1821,0),(460,911,1858,0),(435,680,1756,0),(435,503,1592,0),(213,336,807,0),(1282,1715,4344,0),(220,82,786,0),(290,507,1087,0),(549,741,1714,0),(98,1,392,0),(324,454,1264,0),(358,590,1173,0),(263,289,1,0),(835,1009,2037,0),(1042,1286,2883,0),(458,587,1419,0),(248,175,835,0),(598,803,2081,0),(994,1238,2787,0),(208,415,665,0),(315,551,1199,0),(438,585,1614,0),(22,32,1,0),(589,745,1333,0),(447,600,1259,0),(57,94,207,0),(555,626,1925,0),(990,1413,3127,0),(171,178,529,0),(448,566,1250,0),(334,344,1027,0),(724,924,1784,0),(360,448,1,0),(638,834,1814,0),(976,1232,2568,0),(132,175,350,0),(840,1008,2058,0),(672,868,1799,0),(78,92,1,0),(440,586,1040,0),(36,59,157,0),(29,40,145,0),(34,46,145,0),(44,57,210,0),(10,17,50,0),(12,1,50,0),(12,24,64,0),(14,28,70,0),(13,22,1,0),(56,91,231,0),(12,20,53,0),(38,62,158,0),(41,48,181,0),(15,35,88,0),(26,45,114,0),(20,42,97,0),(26,52,123,0),(29,49,126,0),(7,1,28,0),(14,21,1,0),(39,54,143,0),(60,72,240,0),(19,29,79,0),(18,18,82,0),(20,28,82,0),(11,12,44,0),(10,14,1,0),(15,21,62,0),(69,98,254,0),(37,59,157,0),(14,15,54,0),(13,19,52,0),(31,37,100,0),(78,104,253,0),(39,52,136,0),(24,42,92,0),(19,39,67,0),(42,56,140,0),(32,40,122,0),(28,35,91,0),(24,27,72,0),(28,35,98,0),(66,82,227,0),(43,53,150,0),(28,42,1,0),(30,44,104,0),(57,63,265,0),(43,80,206,0),(40,64,184,0),(11,46,61,0),(33,49,129,0),(25,50,112,0),(20,39,80,0),(27,35,1,0),(41,55,131,0),(37,54,154,0),(51,82,192,0),(22,34,110,0),(9,16,37,0),(20,33,80,0),(42,61,153,0),(45,69,157,0),(29,51,113,0),(42,70,147,0),(61,79,192,0),(28,28,98,0),(17,25,65,0),(28,33,94,0),(36,52,128,0),(25,35,80,0),(97,116,277,0),(42,57,123,0),(24,48,94,0),(14,31,73,0),(8,13,28,0),(42,56,1,0),(38,57,123,0),(21,28,1,0),(17,20,51,0),(52,66,124,0),(52,75,149,0),(27,26,81,0),(18,27,58,0),(3,4,1,0),(13,16,33,0),(98,140,259,0),(35,49,98,0),(20,27,59,0),(28,39,81,0),(48,65,160,0),(78,104,196,0),(38,53,102,0),(83,112,238,0),(42,56,126,0),(49,63,1,0),(23,28,80,0),(10,15,29,0),(119,168,301,0),(76,114,197,0),(266,798,1743,0),(876,1297,3778,0),(171,301,708,0),(427,610,1588,0),(483,905,2060,0),(281,499,1124,0),(490,686,1,0),(660,941,2332,0),(922,1402,3407,0),(261,436,1133,0),(134,243,536,0),(276,448,1,0),(552,810,2088,0),(244,334,1130,0),(254,495,1005,0),(944,1413,3049,0),(307,579,1092,0),(196,1,686,0),(119,159,1,0),(850,1034,2158,0),(276,470,1028,0),(471,613,1353,0),(349,514,1260,0),(718,1094,2391,0),(458,556,1,0),(252,446,920,0),(497,644,1491,0),(294,392,1,0),(617,880,1858,0),(1268,2000,4246,0),(746,1074,2521,0),(1124,1166,3814,0),(785,1127,2877,0),(206,307,665,0),(76,1,320,0),(126,163,1,0),(450,566,1428,0),(333,557,1108,0),(732,1098,2515,0),(850,1373,2624,0),(126,310,470,0),(532,697,1296,0),(588,784,1764,0),(360,458,1,0),(444,583,1193,0),(679,921,1849,0),(70,98,1,0),(457,707,1328,0),(319,707,1280,0),(262,384,772,0),(392,490,1,0),(1470,2058,3920,0),(800,1001,2287,0),(882,1176,2450,0),(796,1078,2131,0),(548,805,1265,0),(980,1372,2450,0),(392,539,1127,0),(308,424,964,0),(392,521,1353,0),(31,61,124,0),(98,147,343,0),(13,20,1,0),(245,343,735,0),(184,276,609,0),(379,587,1221,0),(91,140,1,0),(86,111,261,0),(351,523,1104,0),(143,189,1,0),(93,130,205,0),(146,192,1,0),(467,523,1157,0),(105,142,315,0),(186,268,480,0),(273,365,746,0),(20,33,59,0),(261,339,728,0),(133,198,396,0),(113,158,1,0),(358,551,923,0),(642,816,1398,0),(85,122,223,0),(32,53,94,0),(230,378,1,0),(566,849,1613,0),(804,1191,2426,0),(229,351,682,0),(328,518,915,0),(446,610,1115,0),(380,511,1027,0),(738,1000,1762,0),(696,1044,1721,0),(116,160,1,0),(126,168,1,0),(9,16,1,0),(166,213,110,0),(282,330,1,0),(427,500,1523,0),(362,543,1722,0),(436,399,1865,0),(700,662,2790,0),(329,440,1669,0),(114,81,414,0),(396,402,1596,0),(361,513,1376,0),(440,422,1638,0),(200,249,735,0),(331,242,1216,0),(168,227,647,0),(172,189,549,0),(191,210,873,0),(250,262,764,0),(284,330,1083,0),(358,367,1320,0),(381,490,1358,0),(476,702,1508,0),(165,227,664,0),(167,262,645,0),(624,880,1845,0),(121,183,364,0),(1353,1824,6473,0),(553,695,3029,0),(667,1040,3925,0),(381,449,1903,0),(1451,1628,6197,0),(294,441,1568,0),(667,687,2845,0),(746,844,3156,0),(79,1,326,0),(746,1119,3601,0),(1824,1922,7222,0),(1182,1351,5079,0),(480,528,2108,0),(271,364,1224,0),(415,662,2311,0),(1299,1304,4495,0),(354,440,1476,0),(961,1063,3710,0),(923,1100,3733,0),(392,490,1470,0),(1252,1776,4596,0),(1018,1372,4056,0),(866,1397,3525,0),(354,433,1259,0),(335,473,1340,0),(1704,2216,6059,0),(286,569,1322,0),(579,1209,2726,0),(676,923,2642,0),(879,938,3398,0),(158,237,622,0),(882,1176,1,0),(702,917,2382,0),(557,744,2366,0),(257,374,1239,0),(137,225,721,0),(508,546,2063,0),(519,542,2109,0),(320,453,1241,0),(172,202,669,0),(294,490,1372,0),(637,735,2450,0),(406,598,1689,0),(91,78,325,0),(153,199,604,0),(724,995,2566,0),(215,471,890,0),(210,284,851,0),(178,267,691,0),(400,654,1482,0),(71,98,267,0),(80,153,320,0),(56,79,1,0),(79,112,278,0),(740,963,1726,0),(725,946,624,0),(1241,2015,1878,0),(268,515,402,0),(29920,38080,80,403921),(8000,10400,80,107281),(50400,69120,36000,673921),(31280,42320,48880,421921),(29440,41440,39360,393841),(14560,18640,23440,195121),(3720,4030,62,64171),(922,1123,1155,0),(608,941,554,0),(25,33,41,0),(893,1148,978,0),(650,889,687,0),(1285,1896,1355,0),(187,326,289,0),(462,889,504,0),(29440,37600,80,399601),(32000,41600,80,431281),(3280,5120,5920,46801),(28400,39760,53840,391681),(8240,13680,9040,115201),(65360,106240,77920,896401),(82080,126560,99760,1100161),(42880,62720,59520,572401),(482,634,622,0),(808,1212,606,0),(1170,1500,1320,0),(790,1084,732,0),(368,614,493,0),(97,194,140,0),(28960,37120,80,395281),(20000,28480,18720,277201),(3680,6400,6560,54001),(12560,18640,32800,184321),(1,1,0,17),(655,913,2921,0),(392,588,1666,0),(1364,1728,4908,0),(701,881,2641,0),(844,1249,3323,0),(324,199,1084,0),(294,392,1176,0),(1004,1612,4010,0),(1654,1776,5257,0),(699,1260,2960,0),(810,1313,3134,0),(275,479,1334,0),(324,486,1259,0),(848,1189,2705,0),(1121,1653,4085,0),(94,147,389,0),(639,734,2363,0),(383,687,1619,0),(604,837,1877,0),(972,1620,3227,0),(59049,78732,81,718795),(33939,45927,110727,425494),(1283,1578,2360,0),(1662,2314,3834,0),(1008,1500,2532,0),(52164,67068,81,633421),(192,209,1,0),(814,1034,1412,0),(2273,3077,4543,0),(1029,1764,2401,0),(1404,2454,3248,0),(59049,78732,81,727057),(6144,8192,64,96833),(1483,1781,1799,0),(1714,2038,2820,0),(1362,1976,2590,0),(1327,2035,2326,0),(65610,91854,81,831709),(9963,15147,81,128062),(35559,60426,78408,469558),(16384,20480,64,257857),(1752,2174,2279,0),(51840,59373,81,637552),(41067,54999,81,517753),(60588,83673,65043,761482),(91692,135756,97119,1153927),(52731,72819,84564,665092),(59049,85293,98415,749089),(29322,50625,50625,375922),(6272,8448,64,100097),(24576,32640,41472,391681),(1566,2111,2167,0),(3210,4387,3156,0),(13689,19197,81,177634),(65610,85293,81,824824),(67311,92421,60426,856495),(103275,139887,104166,1298512),(130167,185409,127575,1633123),(204849,292329,288441,2588761),(117450,172206,176175,1487161),(23490,33453,35235,294679),(13122,19683,19683,163864),(28672,36864,64,456961),(36864,49152,49152,587521),(44800,59392,67200,713729),(18560,18560,31104,295937),(1466,1824,1228,0),(1258,1490,2163,0),(1683,2224,1869,0),(2196,3028,2347,0),(3010,4540,3602,0),(3332,6076,4116,0),(65610,85293,81,838594),(42444,56376,81,539785),(90477,121905,105381,1158058),(8019,10692,18954,103276),(137133,194562,130572,1729513),(135432,217485,135432,1729513),(17253,30294,21870,223075),(106191,173826,136890,1337068),(44226,71442,66339,559063),(22144,25088,64,352513),(18560,24832,18560,295937),(24576,32640,33024,391681),(36864,49536,52992,587521),(4096,64,6144,65281),(1924,2256,1618,0),(1268,1904,2544,0),(3512,4876,2925,0),(1168,1647,1752,0),(737,1308,1588,0),(1372,2156,2058,0),(396,1033,553,0),(21060,34668,81,291925),(39366,52164,62937,508114),(141102,207684,176094,1842427),(15228,26649,27864,209305),(28188,50706,45441,380053),(365,520,1295,0),(330,473,1187,0),(62,71,216,0),(613,767,2207,0),(322,430,1274,0),(66,88,231,0),(199,196,697,0),(6724,10086,82,76097),(12792,12136,55514,150225),(8856,13120,40508,106273),(5740,6232,23452,70849),(3362,6724,16810,43297),(344,516,1209,0),(86,129,336,0),(183,286,812,0),(331,527,1380,0),(52,60,173,0),(155,230,592,0),(4674,6888,82,53137),(17466,23534,83558,211889),(7544,11070,34768,91185),(10086,10578,43214,125297),(279,340,1,0),(233,327,521,0),(353,450,1117,0),(712,988,2572,0),(143,239,449,0),(306,472,1115,0),(612,773,1906,0),(79,125,340,0),(272,408,881,0),(105,121,324,0),(2214,3034,82,24929),(24600,33866,107666,295857),(13694,22140,65436,168593),(5740,10004,24764,73473),(2050,3526,9676,27553),(137,182,1,0),(315,462,672,0),(359,547,1306,0),(686,1078,2205,0),(468,737,1458,0),(94,153,284,0),(25338,32226,82,285361),(343,392,1,0),(300,375,425,0),(388,648,798,0),(205,271,542,0),(728,1012,1900,0),(503,806,1412,0),(51,95,134,0),(24846,31734,82,281425),(448,626,670,0),(1029,1470,2401,0),(760,1237,1885,0),(30258,40344,82,352273),(24354,31242,82,277489),(41328,58958,118490,505777),(15580,24354,46330,196801),(7790,12874,20992,98401),(4290,6798,66,63361),(1914,2838,5742,28513),(419,478,616,0),(230,422,340,0),(1021,1289,1808,0),(892,1316,1638,0),(30258,40344,82,354241),(21894,27798,82,249937),(53792,77326,104222,643537),(5148,7656,66,76033),(6534,8712,15246,96097),(850,4500,50,17217),(571,731,874,0),(622,858,737,0),(541,848,1118,0),(378,625,715,0),(20746,28946,82,249937),(23862,27880,82,270929),(53546,71668,47724,629761),(39770,54612,47888,463793),(50430,74210,83476,602865),(35670,51824,58220,423121),(7462,12382,12382,89217),(13068,17424,66,191137),(16302,23364,22110,239185),(6534,8646,14256,97153),(850,2700,50,17233),(380,567,492,0),(1372,2058,2058,0),(510,847,879,0),(763,1352,1232,0),(21074,29274,82,255185),(23370,27388,82,266337),(44854,56416,40508,522833),(36982,50922,41246,432961),(117670,171462,164738,1409745),(6150,9430,8118,73473),(32144,47806,47806,381793),(19352,30914,28700,229601),(2376,2574,66,34321),(7524,10692,66,111937),(22374,30558,23760,326833),(23430,31152,36366,343201),(5874,9966,10098,87649),(6534,66,10890,96097),(1700,1700,10200,34817),(856,1019,1415,0),(452,600,324,0),(2205,3430,2597,0),(777,1384,959,0),(1225,2695,1715,0),(13530,16318,82,158097),(29930,37146,46084,352929),(63058,89216,69946,755057),(9020,14842,16318,112833),(17424,21780,66,257665),(15246,21780,15246,225457),(26664,37092,33198,390721),(30690,41844,41844,447745),(8976,9108,14916,132001),(850,50,2700,17233),(418,536,1,0),(707,1008,2163,0),(618,1334,2745,0),(574,737,1901,0),(723,1180,3158,0),(201,300,898,0),(394,1034,1804,0),(1002,1388,3758,0),(916,1374,3776,0),(749,784,2338,0),(423,613,1606,0),(550,659,1961,0),(13363,22493,83,146911),(16351,34860,94039,199201),(23157,34113,121097,263941),(11786,22825,55444,143176),(6059,5976,24153,72211),(494,542,1,0),(436,532,1,0),(364,478,644,0),(1764,2548,6272,0),(1088,1508,3742,0),(1192,1886,4114,0),(590,725,1879,0),(485,729,1816,0),(27556,41334,83,296311),(50630,76360,204180,572701),(11869,18509,56855,135706),(4648,6640,21082,54781),(13446,18758,59843,165586),(482,530,1,0),(253,317,1,0),(713,854,1479,0),(1224,1702,3509,0),(696,1042,2256,0),(271,443,899,0),(2573,3486,83,27391),(506,546,1,0),(729,859,769,0),(856,1134,1907,0),(1248,1760,3040,0),(20667,27556,83,222856),(37018,45318,83,385951),(65238,89391,175960,730816),(18592,21165,58930,221611),(398,438,1,0),(974,1117,1068,0),(787,968,1448,0),(2218,2812,4914,0),(482,659,1094,0),(1817,2772,4403,0),(186,273,422,0),(954,1763,2185,0),(16932,20584,83,179281),(32204,42745,83,344866),(20335,29133,61171,229081),(69471,99268,147574,774391),(28220,45152,69222,326191),(13872,20808,68,186661),(8228,11968,24684,112201),(594,644,1,0),(864,995,981,0),(1793,2110,2966,0),(578,810,1042,0),(15687,18592,83,165586),(39508,49634,83,418321),(27805,39425,65155,311251),(109560,160024,183513,1217611),(32368,46240,68,435541),(1219,6042,53,23086),(186,277,368,0),(51211,57187,83,541576),(32287,40919,83,348601),(62665,87980,15023,687241),(120848,172557,179529,1342111),(18496,25432,68,248881),(27268,37740,29036,363121),(8228,11968,16456,112201),(2014,53,7632,35791),(1219,9593,10812,25441),(1968,2263,2132,0),(1907,2768,3118,0),(1485,1739,1756,0),(413,896,740,0),(156,298,248,0),(50381,56357,83,534106),(25896,37350,17513,290086),(98355,124666,104082,1058251),(118524,161850,78684,1284841),(58598,82419,57436,637441),(10790,16932,16600,122011),(36992,50864,68,500821),(55488,78608,50864,744601),(48824,69224,61608,652801),(21352,30872,39848,291721),(2014,2014,9646,35791),(1219,53,6042,23086),(1210,1456,1126,0),(1276,1475,1355,0),(657,895,643,0),(3074,4420,3448,0),(297,538,356,0),(400,880,482,0),(361,718,499,0),(20003,37516,83,253981),(49551,55527,83,526636),(44073,56606,55693,485551),(115453,152969,101094,1258696),(69056,110722,76443,769411),(143839,257300,184509,1620991),(3672,3876,68,48961),(36992,46240,68,499801),(65280,99484,116144,906781),(31892,46580,29376,426361),(38012,58276,49844,512041),(23120,34680,34680,311101),(1,3,3,19),(26,31,1,0),(17,24,47,0),(126,182,448,0),(39,61,149,0),(76,116,252,0),(72,108,259,0),(54,67,178,0),(43,69,157,0),(34,49,107,0),(21,32,71,0),(2688,3360,84,25873),(5376,7392,22512,56281),(2016,3024,10080,21505),(2520,3696,10668,27637),(840,1176,3696,9661),(40,49,1,0),(35,42,1,0),(41,51,109,0),(113,157,346,0),(53,74,164,0),(68,102,201,0),(31,47,96,0),(3528,4536,84,34777),(3528,4536,84,34357),(3864,5712,13272,40405),(3108,4452,10416,33013),(3360,4620,11424,36793),(34,39,1,0),(51,59,168,0),(67,88,176,0),(112,162,260,0),(56,78,143,0),(42,70,112,0),(1764,2268,84,17473),(3528,4536,84,34525),(3864,5712,11424,40405),(1344,2016,4620,14533),(1008,1512,3528,11509),(140,176,294,0),(45,60,107,0),(109,144,227,0),(93,125,217,0),(99,150,208,0),(112,182,266,0),(45,80,118,0),(3528,4536,84,35113),(1512,2016,84,15037),(5376,7560,14952,55777),(8568,12600,22680,90721),(1680,2310,70,20371),(1470,2240,4410,18411),(43,63,64,0),(154,189,252,0),(155,219,291,0),(71,95,126,0),(60,93,107,0),(114,152,213,0),(1764,2268,84,17641),(2520,3192,84,24781),(2688,3612,7392,27721),(2100,3192,5124,22429),(3024,5040,7560,33181),(2450,3500,70,30101),(56,280,56,995),(44,60,85,0),(57,67,93,0),(124,170,179,0),(49,63,98,0),(196,273,343,0),(45,82,89,0),(4536,5544,84,45445),(4032,4536,84,38893),(3780,4452,6048,37633),(3696,4620,5460,36793),(6384,8988,7476,65353),(9408,13440,14280,97189),(7224,11424,12264,76189),(5964,9576,9576,62077),(3150,4550,70,39061),(2870,3920,4060,35001),(1120,1540,2240,13861),(56,504,560,1177),(85,108,90,0),(38,47,89,0),(74,101,151,0),(37,47,74,0),(62,84,108,0),(45,77,86,0),(137,229,208,0),(1512,1848,84,15205),(7812,9912,6468,78541),(9660,13440,11676,99373),(2436,3696,3948,25789),(11928,17808,17892,124153),(12600,19572,17724,129781),(1596,2688,2940,17053),(1750,2520,70,21841),(3290,4760,6160,41091),(490,770,840,6161),(2100,3570,3640,26461),(112,280,840,1961),(168,224,616,2717),(51,65,107,0),(159,199,148,0),(82,101,106,0),(195,265,223,0),(206,281,229,0),(152,230,182,0),(69,127,98,0),(121,228,149,0),(28,70,42,0),(25,61,50,0),(4536,5544,84,45781),(2856,3528,3864,29233),(4788,5712,6720,47965),(8736,11760,8736,89041),(11256,16044,11592,115081),(14112,21000,17472,145489),(12852,23016,16632,135409),(1848,3612,2772,19657),(5292,10416,7896,55021),(3150,3990,70,38851),(1,1,0,12),(4270,6230,6720,53551),(5530,8890,7700,69721),(7350,11550,9450,90721),(3850,6300,5600,47531),(56,56,280,995),(126,840,42,3151),(126,140,1,0),(94,100,1,0),(517,641,1485,0),(595,825,1834,0),(340,510,1086,0),(239,394,867,0),(43945,53210,85,393381),(20400,26350,85,183431),(64515,85170,204425,605541),(45050,63750,153850,442001),(32470,47685,115090,332606),(1078,1274,2254,0),(1142,1590,3057,0),(575,701,1402,0),(842,1263,2080,0),(890,1335,2387,0),(20400,31450,85,196691),(42840,56270,118745,401116),(171,214,1,0),(1380,1648,2972,0),(278,348,591,0),(1656,2252,3732,0),(1556,2334,3526,0),(42840,52105,85,386751),(76160,103955,152235,714936),(104040,151470,270045,1014391),(1020,1170,1216,0),(562,681,913,0),(2450,3332,4312,0),(2392,3320,4229,0),(588,882,1176,0),(1093,1961,2178,0),(18700,29325,85,184536),(55845,74460,118405,524876),(115600,166175,238425,1112736),(35615,57970,71230,351391),(36288,51840,72,405289),(350,420,840,0),(588,686,1176,0),(1194,1548,1754,0),(434,551,818,0),(378,581,756,0),(22695,26350,85,203321),(69190,87805,95540,644216),(98770,126905,152745,924886),(131835,182750,219725,1259701),(112370,168555,177480,1079586),(122400,203065,206975,1193401),(16992,21600,72,186265),(413,4661,5074,9205),(491,547,982,0),(510,595,1008,0),(2589,3127,3413,0),(1173,1583,1867,0),(822,1209,1309,0),(812,1827,1330,0),(75395,95030,90865,701676),(29155,33320,39100,260781),(125035,168385,148750,1176826),(79900,116450,125800,773501),(124185,179690,174420,1181246),(77860,126990,116790,753611),(32112,40464,72,352873),(50760,73008,58320,569089),(96192,144288,129456,1080145),(1518,46,9338,27522),(426,562,897,0),(43,60,112,0),(94,167,237,0),(310,469,876,0),(159,260,410,0),(5074,6966,86,43345),(23220,31218,61748,200209),(12986,18146,41452,116617),(603,744,1182,0),(138,184,317,0),(435,618,861,0),(448,656,985,0),(241,459,569,0),(20726,25198,86,171313),(33626,44978,66478,287929),(12126,16426,29842,106297),(467,535,665,0),(729,859,1345,0),(100,129,181,0),(450,625,891,0),(40,1,98,0),(6278,8342,86,53665),(29584,37238,44462,248197),(31992,44204,65102,279673),(5676,11782,14878,56245),(19166,27380,74,193585),(4292,7178,11470,45733),(424,501,683,0),(345,452,594,0),(31304,36292,52030,261613),(24854,32766,32680,213109),(20640,27520,33282,179053),(11782,17888,19350,104749),(9202,15308,15308,82561),(13394,19684,74,137197),(6882,9102,74,67933),(15614,22274,20054,155845),(2976,4402,62,35341),(98,126,1,0),(490,588,980,0),(989,1224,1978,0),(882,1176,2058,0),(712,962,1607,0),(11223,16008,87,89959),(4176,4698,87,30625),(65250,87000,125889,508168),(74559,107880,173304,608653),(31494,49764,79692,266047),(15399,25839,40716,133024),(841,1009,1345,0),(1045,1257,1777,0),(644,972,1312,0),(1367,1710,2404,0),(41499,46458,87,309112),(37845,45414,87,284230),(44544,62205,81519,356962),(32973,43152,62292,256477),(76386,118494,179046,645019),(27968,36632,76,245785),(228,261,456,0),(380,456,754,0),(2121,2730,3311,0),(2156,3038,3920,0),(1372,2214,2461,0),(38106,43500,63423,288058),(52635,62553,111621,410554),(46023,62988,78213,367489),(9120,14136,76,85273),(34656,46208,76,307649),(11700,15600,65,120121),(499,668,757,0),(735,931,1421,0),(119,161,238,0),(316,473,631,0),(9680,11616,88,65561),(37400,48576,57288,263561),(20592,29392,40568,150921),(23056,35816,50600,174681),(18252,24336,78,143521),(43,77,1,0),(1095,2428,265,0),(1176,1666,1,0),(1676,2636,2180,0),(4107,9876,3328,0),(3609,10333,3119,0),(588,833,1,0),(2422,5717,1932,0),(92,142,1,0),(138,213,358,0),(188,442,268,0),(376,1090,244,0),(814,1211,2286,0),(1648,1956,1740,0),(1474,1997,1141,0),(1637,2053,1637,0),(2065,3136,2058,0),(2720,3691,1563,0),(3496,8960,2178,0),(1900,4478,1568,0),(68651,112338,79,1160274),(58144,88322,79,954637),(26860,45662,41317,451802),(141252,265519,129639,2365577),(110205,232892,121818,1861241),(70389,178619,53167,1172282),(1,2,2,17),(823,1032,934,0),(59,74,75,0),(964,1354,374,0),(40,55,36,0),(1749,2685,1219,0),(623,1539,391,0),(1342,2834,967,0),(874,2599,948,0),(658,1700,636,0),(85,299,149,0),(256,1127,490,0),(79,1,193,0),(17600,27200,80,275761),(35200,51200,80,537121),(6880,9280,80,101521),(30080,45600,12640,454321),(31200,57280,20960,488161),(25680,66560,24720,412561),(91280,215200,73600,1432081),(67200,188800,64000,1055521),(22400,80,54400,362881),(11920,14720,26960,187921),(1,1,0,18),(1,1,1,45),(1,1,1,44),(1,1,1,43),(1609,2063,2302,0),(1497,2165,949,0),(2920,3564,1512,0),(4110,5631,1962,0),(2617,4292,2134,0),(2800,7574,2432,0),(716,2443,1253,0),(733,3286,1230,0),(452,1,968,0),(72171,104976,81,1042390),(61155,80190,81,846856),(45198,66906,21951,637552),(141669,232227,96471,2022814),(204606,490293,176256,3058318),(173340,377379,153009,2544697),(64719,186948,82134,988687),(72495,183870,84483,1080946),(53055,176661,53460,783514),(47061,69741,112509,713287),(29160,62613,62613,436510),(40419,81,85698,593488),(1,2,1,20),(1,3,2,22),(1,1,1,36),(1062,1189,427,0),(1377,1574,979,0),(1285,1751,420,0),(209,302,183,0),(582,907,582,0),(1288,3409,1257,0),(1300,3072,949,0),(81,299,165,0),(135,453,236,0),(144,624,233,0),(51,358,111,0),(36982,50430,82,489377),(31406,37966,82,395569),(36982,43706,82,456577),(27634,29766,82,326033),(18778,27880,14350,249281),(22058,29274,22058,280769),(43706,67240,36982,577281),(30258,43706,30258,390977),(73308,131610,36490,976129),(42640,114554,37474,594993),(72980,177120,62238,1000401),(31980,97170,30750,442801),(850,2750,50,21729),(2006,2389,843,0),(607,614,322,0),(3433,4299,2321,0),(364,427,231,0),(3235,4821,2549,0),(574,811,546,0),(657,1670,438,0),(527,1146,450,0),(212,907,547,0),(1594,5782,2891,0),(554,1627,817,0),(1024,5022,1664,0),(208,829,308,0),(266,1556,634,0),(75779,96446,83,912586),(64574,71546,83,734551),(12782,17679,22742,156871),(38180,44156,8715,427036),(17098,18841,17181,187996),(65570,98272,27473,791821),(90636,118524,55776,1045801),(216796,343371,161352,2634421),(239538,602165,164755,3075151),(70135,157036,63329,892666),(178948,572534,142013,2320681),(87150,240119,81506,1120501),(55693,180774,115038,766921),(45318,146661,90470,591376),(7049,22313,14098,155926),(1,1,1,42),(1,1,1,41),(209,228,85,0),(95,105,95,0),(68,96,85,0),(46,74,34,0),(204,492,185,0),(235,505,184,0),(105,294,147,0),(66,352,99,0),(126,471,178,0),(42,273,91,0),(19,112,38,0),(5964,7308,10332,65941),(3360,4872,5040,38725),(4620,6552,3192,51325),(6552,7812,4788,68293),(16800,24948,8484,184297),(9660,12936,6804,102817),(14700,25200,10248,165733),(4536,12180,5796,55777),(4956,12600,4368,58717),(10920,35196,19992,139609),(3528,16380,6552,44773),(2520,84,6552,32089),(700,1050,70,9661),(3150,4900,4900,43611),(2800,6510,140,39061),(56,280,504,1429),(952,3080,952,18243),(1,3,3,20),(280,56,1120,5391),(294,1176,42,8037),(504,2310,504,13693),(1,1,1,33),(4316,4609,1417,0),(1037,1291,1159,0),(399,609,413,0),(1642,4958,2479,0),(680,1695,850,0),(1716,5672,2078,0),(460,1897,652,0),(1936,6748,2662,0),(536,3022,1072,0),(169065,194310,102935,1618826),(137360,146710,120360,1279591),(156910,211565,114325,1561366),(172975,210970,99875,1640926),(165750,250665,125205,1677391),(260100,664700,238425,2879631),(91970,209525,79135,990081),(172465,517395,289425,2024361),(73525,299625,119850,834276),(80155,339915,136425,948091),(38016,44352,72,442729),(51840,62208,72,600913),(47664,70056,25848,582193),(38232,50760,50112,454897),(57240,95256,48816,713233),(61344,147744,49248,787177),(13924,48380,27376,237069),(13688,52215,22774,240917),(1,3,3,17),(6785,59,22302,111281),(6785,13570,22302,111281),(966,3036,46,21022),(10028,31740,46,221963),(9430,30544,46,213604),(506,2438,9108,14431),(8510,31740,8510,190256),(828,3036,3036,18019),(19458,96324,39284,449762),(2024,46,11408,45501),(3960,22770,33,136501),(1650,11616,11616,57981),(1,1,1,38),(1345,1536,680,0),(221,245,246,0),(266,456,188,0),(47,63,46,0),(110,275,146,0),(163,368,184,0),(145,611,211,0),(154,511,196,0),(255,1097,327,0),(220,747,275,0),(39,199,71,0),(15,91,30,0),(38,1,151,0),(102598,125990,43086,897325),(100448,108102,50052,836953),(80324,115498,58480,735301),(48160,60028,34916,418993),(122980,203992,70778,1134685),(29584,89698,48848,325081),(4988,23822,9030,56245),(33110,131064,52030,362233),(12814,87462,28638,142933),(10434,10730,74,105673),(15096,19684,8806,161173),(21460,28416,12654,227773),(18352,27824,5920,198913),(30118,43808,24642,325009),(7992,17020,5698,90577),(27084,73038,24346,314797),(1036,5624,26270,37369),(9176,29636,13330,138469),(2852,12152,3224,41713),(3968,16926,6138,61069),(1,3,3,15),(950,2850,950,16873),(900,2750,900,16285),(50,250,850,1297),(1,3,3,18),(6200,24950,12850,116461),(4550,18200,12250,88873),(1750,5550,8300,33073),(4200,21700,9850,81349),(950,50,4400,17449),(950,1900,4400,17449),(494,2090,38,12385),(114,532,38,3049),(1482,6308,12578,37681),(3116,18392,14554,85789),(760,4142,12350,24685),(494,38,4370,13033),(182,2132,26,8473),(1,1,1,50),(1,1,1,49),(2168,2583,1535,0),(1931,2877,1570,0),(199,1224,260,0),(131,1136,426,0),(358,1036,430,0),(872,3051,1090,0),(2154,6462,2356,0),(412,2043,681,0),(417,1965,655,0),(588,2940,980,0),(173,1,595,0),(189138,233334,113361,1498663),(167910,184005,126411,1283338),(188616,265437,120669,1528330),(158340,375231,219327,1487179),(108315,402288,159993,1040260),(54810,183483,82998,530179),(151380,529830,227070,1502491),(10962,80910,35496,125467),(12615,80475,26970,133981),(25080,35948,21584,242441),(46208,51984,51984,415493),(59432,85120,80560,578513),(118864,221160,77824,1173745),(39672,108680,22952,413821),(86944,283176,188784,994841),(912,33060,13224,30097),(49075,158080,42835,592780),(46215,154505,51220,579921),(37765,123045,42770,479832),(13975,73775,49855,207351),(19175,105300,67015,296726),(23790,95485,79430,318242),(30726,99252,44280,463376),(28944,95094,36990,443785),(27162,92124,40716,430134),(11016,33318,33318,166387),(19980,82026,41364,311895),(21384,94500,39582,346952),(9288,54,35100,140229),(9288,9288,34506,137853),(5076,11178,39852,93897),(1242,54,4806,19064),(8256,26058,43,156157),(7783,25112,43,150492),(430,1462,43,8603),(860,3354,3354,16611),(6966,28896,32422,141483),(5246,25112,18705,113114),(5031,26058,26058,104116),(3741,26058,3225,79036),(2064,43,13760,41185),(516,4128,3827,11386),(2688,19392,32,77485),(2336,18688,32,74680),(224,2496,2016,7426),(448,32,6720,13399),(776,869,584,0),(137,199,137,0),(876,2221,876,0),(107,552,184,0),(199,1074,358,0),(103,447,149,0),(319,1422,492,0),(77,892,274,0),(73304,97504,54648,533281),(63712,102960,41624,475641),(89936,190344,115632,745361),(13640,46376,18832,118801),(47168,149248,60104,407441),(25432,79376,33264,223081),(6600,17600,29216,73131),(12320,65032,30448,120121),(2816,16544,5632,27721),(1672,88,11968,23861),(70590,96408,48438,586561),(36348,44538,24570,289771),(97188,157950,67080,830311),(18486,50076,30108,180181),(27456,122772,65208,283601),(30420,142272,71136,325261),(7878,72306,24102,88531),(3400,3944,68,31281),(18496,20808,68,166261),(9996,13668,6188,95201),(4896,22372,17340,62221),(4556,21692,16660,60521),(4216,21012,15980,58821),(1564,11152,5712,20741),(2788,21624,10880,40461),(4556,68,18768,56171),(3536,60996,20332,57461),(14152,48198,17806,176651),(13282,47038,20648,172601),(10208,35438,19778,136651),(464,58,1508,5841),(2784,5568,8758,34841),(3596,10904,16588,49921),(2204,12586,9164,33351),(232,3712,5046,8121),(5278,58,16588,66171),(4872,37178,17748,67911),(4118,37468,18734,66701),(240,768,768,3651),(4272,15936,3552,66291),(3984,15360,3408,63901),(3696,14784,3264,61511),(2784,13488,1008,41331),(1776,8928,3984,29081),(5184,25488,15888,89331),(2736,48,14208,42511),(48,2736,528,1471),(2688,15936,26928,54271),(2016,13872,13872,39601),(624,48,3408,10121),(38,228,38,801),(646,3458,38,13731),(874,4978,38,19821),(1596,10678,1596,31951),(1406,10298,1406,30821),(532,38,5548,11041),(38,1064,608,1161),(38,1292,1292,1901),(28,308,28,871),(84,28,2688,2671),(252,252,7868,7851),(560,649,514,0),(664,1609,664,0),(1135,2593,983,0),(148,623,257,0),(139,733,337,0),(130,551,175,0),(151,599,215,0),(184,736,242,0),(28,407,173,0),(47,632,242,0),(80990,93094,58651,505432),(144981,195800,102083,929962),(98078,169901,99235,678448),(125668,359204,143468,967609),(35066,174796,79922,299575),(26700,170969,60698,247510),(30883,147651,62923,273142),(712,89,4094,8101),(6230,93539,43966,87310),(59840,85600,39600,436321),(45840,58000,30720,320401),(13920,32480,23360,118081),(3840,19520,44240,63424),(20640,84080,38800,184321),(12480,56480,31360,123121),(17280,64000,25600,153361),(18320,138640,80000,200953),(21120,165440,82720,237601),(23998,28755,4899,189145),(18815,22436,25347,148888),(13277,18318,8165,107992),(27903,47428,21655,237070),(18815,82715,42103,191701),(8875,40825,22720,95851),(16685,60847,37843,172531),(1562,17395,8875,28756),(36352,199013,75970,361675),(33157,194540,77816,355924),(29962,186233,71497,342505),(1775,71,6035,17956),(2911,42529,16117,39619),(568,14555,6745,13420),(1,3,3,11),(992,17608,7750,20089),(10168,43090,31682,121645),(9424,51832,34162,127225),(16368,75082,63116,189766),(10354,75640,37820,130573),(9238,73408,36704,128341),(868,62,6200,12331),(4187,9116,27242,54424),(10547,35510,30899,133120),(9911,34715,34132,130267),(9275,32966,28514,123598),(583,53,2438,7183),(1166,2332,4823,14338),(1696,5618,18020,27217),(1855,11395,11395,28621),(424,3127,4399,8110),(2173,53,9116,27226),(1272,5671,28196,31996),(4293,44785,35192,77752),(6160,22616,44,90325),(5764,21824,44,87166),(5368,21032,44,84007),(4972,20240,44,80848),(220,1232,1540,3592),(704,3740,1408,11125),(1276,7040,1276,21034),(3080,44,23408,46747),(3080,3080,23012,45955),(2288,23716,23716,45145),(1892,24860,24860,45937),(2684,44,22220,44380),(1892,46640,23320,44749),(910,5810,35,17353),(805,5600,35,16732),(455,35,9170,9145),(455,910,9170,9145),(595,9275,19145,17956),(595,35,17360,17344),(378,431,347,0),(57,94,62,0),(115,467,125,0),(109,471,157,0),(103,459,153,0),(97,447,149,0),(105,363,121,0),(209,753,251,0),(91,807,269,0),(79,783,261,0),(67,759,253,0),(67500,75600,41400,361441),(45900,68400,38700,266401),(1,2,2,7),(37620,87030,42930,246241),(3150,29610,9720,28441),(16470,72990,25380,117361),(6750,46170,15480,59401),(16470,74790,26280,126001),(2250,90,10170,20241),(630,12330,7110,10441),(1530,24570,13050,23041),(62238,98482,47560,402129),(23862,45100,28454,163345),(1968,9594,20828,27945),(656,7462,6314,9841),(2050,13940,12546,24273),(82,82,3690,3681),(82,20746,20746,20665),(1,1,0,7),(5550,6068,2442,36113),(16428,19166,16428,109225),(23532,32782,23532,163097),(10434,53650,17982,86433),(9694,52762,19166,86137),(8954,51282,18722,84657),(8214,49210,16946,81993),(5254,57054,19018,51801),(4366,55278,18426,50913),(12276,13068,66,89233),(5082,6600,3498,38545),(6402,10164,5940,50689),(4950,17754,17028,48313),(4686,17226,16434,46993),(4422,16698,15840,45673),(4158,16170,15246,44353),(3234,9372,11418,30401),(1584,8844,5610,16105),(1452,9504,5478,16105),(1320,7326,3762,13993),(198,66,1122,2161),(1122,17226,9174,16105),(4350,58,14210,42481),(4350,4350,13978,41785),(4872,17574,26970,54313),(3654,14442,14442,39673),(3422,17342,17342,41761),(3190,13398,15950,38281),(4118,58,13514,40401),(1276,7830,15138,19289),(4176,35902,20706,52433),(3596,34742,20126,51273),(522,58,12818,12801),(1050,4050,3150,12025),(2950,11250,2950,33633),(2750,10850,2750,32441),(50,450,2550,1249),(350,50,2050,4017),(1050,1050,5950,11817),(850,6850,6850,12001),(250,2350,2850,4201),(50,1650,1650,2001),(50,50,350,625),(150,3350,1550,2601),(550,12150,6350,11601),(2142,9450,42,28249),(1974,9114,42,27249),(1806,8778,42,26249),(714,42,9954,9921),(714,714,9786,9753),(546,5418,10290,9745),(462,5250,10038,9577),(546,42,9450,9425),(42,1890,1890,1513),(267,301,211,0),(73,121,73,0),(13,109,19,0),(62,201,67,0),(59,237,79,0),(8,63,21,0),(115,447,149,0),(20,62,20,0),(1,48,16,0),(25,204,68,0),(11,110,30,0),(19,192,64,0),(3367,4186,3549,16654),(5824,20657,8463,34126),(7644,30485,12194,47230),(4186,15106,8008,26937),(6734,28119,10192,43772),(7553,27937,12467,49414),(1456,91,5278,10445),(1274,11921,5642,10648),(1092,11284,5915,10739),(910,10829,5005,9920),(10920,10920,5376,53677),(15624,15624,10248,76777),(15204,15204,9912,74257),(25704,31164,17136,132553),(4536,5040,3024,22597),(3444,17724,9744,24333),(4032,20496,10248,28729),(3696,21840,10920,29065),(2688,15288,6216,20665),(252,84,4788,4768),(84,3276,3276,3109),(84,5376,5376,5293),(5698,6237,4620,30955),(3080,4620,3003,18173),(9471,21329,12705,62833),(6776,25949,9702,45123),(6391,25410,10164,44430),(6006,24255,8701,42505),(5621,23870,9548,42120),(5236,22869,8624,40503),(1771,15477,5159,13707),(770,7777,2849,7008),(1309,14553,4851,13245),(539,6853,2156,6315),(9800,13300,7700,61601),(2170,10640,5320,16941),(2030,10360,5180,16661),(1890,10080,5040,16381),(70,840,420,981),(980,70,4060,8023),(840,8820,4130,7981),(700,8120,4060,7771),(3402,3969,63,22744),(2835,3969,3969,19783),(756,3843,4914,7400),(1953,11907,7308,17830),(1764,11718,7812,17767),(945,6930,4977,10648),(63,63,945,918),(63,1701,1701,1513),(504,1568,1008,4579),(952,2912,952,8618),(784,56,3472,6847),(784,784,3416,6735),(224,1512,1512,2353),(56,1176,1176,1121),(560,3416,3416,6273),(168,1848,1848,2689),(728,56,3304,6518),(616,7168,3584,6553),(56,1456,560,953),(392,6720,3360,6329),(294,980,49,2815),(833,2744,49,8114),(784,2646,49,7827),(245,882,49,2542),(49,49,539,498),(147,294,1519,1478),(245,1568,3381,2892),(49,441,1176,736),(98,833,1862,1471),(245,49,2842,2808),(196,2989,2891,2794),(147,2940,2940,2794),(184,453,189,0),(35,242,104,0),(32,217,99,0),(29,230,96,0),(26,205,90,0),(23,218,88,0),(92,9016,4508,3865),(2300,18032,8096,15733),(1012,15640,7820,11593),(1748,18032,9016,16285),(28724,39388,31476,131581),(5676,28552,8600,30961),(14964,70520,35260,90817),(4558,20984,13502,29929),(12900,66392,33196,86689),(1376,86,14792,14761),(1118,17888,17888,16771),(860,16684,17114,16255),(602,16856,16856,16255),(22480,27040,22480,103921),(14240,23680,14240,70801),(10960,38000,15200,65041),(20720,61120,28000,119281),(11600,33680,13360,66241),(800,8880,4560,6481),(2160,17520,7280,15361),(1920,15280,6800,14641),(560,6960,2000,5281),(1702,14948,4070,12877),(8066,34484,17242,52837),(7622,33596,16798,51949),(7178,32708,16354,51061),(2072,74,6512,12913),(1850,17242,7696,13543),(1628,15392,8510,13765),(1406,16354,7474,13543),(11424,12988,12104,60181),(4692,7208,5168,26317),(1700,5984,8024,12061),(2584,10948,9792,18157),(3468,13736,15708,25705),(1496,7412,5508,11425),(2924,12104,14212,23257),(68,68,680,643),(1088,13532,13532,12445),(884,13124,13124,12241),(1736,62,5828,11545),(868,3472,3038,5965),(1550,7316,7316,11533),(2914,14260,14260,22693),(1364,6076,6758,10789),(2542,13516,13516,21949),(1178,6572,6572,10789),(3286,62,11036,21967),(2914,25048,12524,22135),(2542,24304,12152,21763),(2170,23560,11780,21391),(1798,22816,11408,21019),(1400,56,10304,10255),(1400,1400,10136,10087),(2464,11144,22288,19825),(2296,10808,21616,19321),(2128,10472,20944,18817),(1960,9016,19600,17641),(616,56,4928,4885),(1064,10976,10976,9913),(448,5320,5320,4873),(56,2240,2240,1513),(112,729,243,0),(209,1084,298,0),(97,699,233,0),(179,1074,358,0),(82,669,223,0),(3906,32643,13392,20926),(10788,62124,33759,56731),(186,15903,5487,6046),(3784,88,25608,25566),(1672,20064,20064,16721),(968,13024,11088,10121),(16517,92877,30959,76361),(1909,20501,9379,12866),(14027,87897,29299,73871),(6391,41666,12367,35276),(9048,56628,28314,47581),(8268,48984,24492,44851),(7488,45396,22698,42901),(1752,73,10658,10611),(3139,25769,25769,22631),(1387,13432,14819,12046),(7548,48008,21488,40461),(6868,47328,23664,40461),(6188,45968,22984,39781),(1827,63,9828,9771),(1827,3654,9828,9771),(3339,11277,25893,19216),(6363,21609,43218,36856),(1008,4977,12978,6931),(3339,63,18648,18596),(1008,9639,8127,6616),(2709,21294,21294,18586),(119,501,167,0),(113,489,163,0),(107,477,159,0),(101,465,155,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xa0340f000000000000000000000300e040120000000000000000280c038100481400000000000000b0340f044130541700000000000300e04012050160601a000000280c0381004814058180681c0000b0340f04413054170641b0741f0300e04012050160601a0701e08022,0x0,0⟩,
  ⟨[3],0x18,0x0,0⟩,
  ⟨[4],0x14070240b0340f044130541806c1e,0x8a98a88a78a6000003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x30140700000000000000000000010060200a00000000000000000c0501c090300f000000000000004018080280d040120000000000014070240b0381104c160000000c060200a0300f0481405c19000040200a0300e04013054180681c0180a0300e04012050160641b0741f,0x8a58a48a38a28a18a089f89e02602602602601001001089d89c89b08407307307307308408402902902902902900c00c00c02602602602602602600c00c01001089a89989807304e04e04e05b05f05f05f05f05f05b05b02902902902902905b00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01089789689508e04e04e04e04e05b05b05f05f05f05f05f05b05b05b01602902902902902900c00c00c00c01601600c00c00c00c00c00c00c00c00c00c00c01601601600c00c00c00c00c00c00c00c00c00c00c00c00c01601601600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c89489389289105b04e04e04e04e04e05b00c02902902902902902900c00c00c01601601601608f08f08f00c00c00c00c01601601601601600c00c00c00c00c00c00c00c00c01601601601601601600c00c00c00c00c00c00c00c00c00c00c01601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c01601601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c89088f88e04e04e04e04e08e01602902902902902902901600c01601601601601601601600c00c00c01601601601601601601600c00c00c00c00c01601601601601601601601600c00c00c00c00c00c00c01601601601601601601601601600c00c00c00c00c00c00c00c00c01601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c01601601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c01601601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c88d88c88b08e05805805805805805805b01605805805805805805805801601601601601601601601601601601601601601600c01601601601601601601601601601601600c00c00c01601601601601601601601601601601600c00c00c00c00c01601601601601601601601601601601601600c00c00c00c00c00c00c01601601601601601601601601601601601600c00c00c00c00c00c00c00c00c01601601601601601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c01601601601601601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c01601601601601601601601601601601601601600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c88a889888887886002003003003003003003003003000000003003003003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x40180800000000000000000000014070240c00000000000000000c060200b0340f00000000000000401c0a0300f044130000000000014090300e040120501600000010060280c038100481405818000050200a0381004814058180681c0180a0300e04413054170641a0741f,0x88588488388288188087f87e87d87c03903903903903901101101187b87a87987887787687587487387287187003903903906706706701101101102402402402402402402402401101101101186f86e86d86c86b86a86986807207807807807807807207207286702402402402402402402401001001186602402402402402402402404d01001101101101001001001001001001001001001001101101101101186586486386286186085f85e05c04904d04904904904904904904904d04d04d02602602602602602602602604d01001001000c00c00c00c02602602602602602601001001001001000c00c00c00c01001001001001001001001001001001001001100c00c00c00c01001001001001001001001001001001001001101101185d85c85b85a04d85985885705c05c05c05c04d04d85604904904904904904904904904d04d04d85502602602602602602602602602601001001001000c00c00c00c00c00c00c00c08308308301001001001001000c00c00c00c00c00c00c00c01001001001001001001001001001000c00c00c00c00c00c00c00c01001001001001001001001001001001001000c00c00c00c00c00c00c00c01001001001001001001001001001001001001001185485385285185084f84e84d07304d02902902902902902902902900c00c84c02602602602602602602602600c00c01000c00c00c00c00c00c00c00c00c00c00c01001001000c00c00c00c00c00c00c00c00c00c00c01001001001001000c00c00c00c00c00c00c00c00c00c00c01001001001001001001000c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001000c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001001001000c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001001001001001084b84a84984808405c05c05c05c05c05c04900c02902902902902902902904d00c00c01602902902902902902902902902900c00c00c00c01600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001001001600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001001001001001600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001001001600c00c00c00c00c00c00c00c00c00c00c00c00c00c00c01001001001001001001001001001001001084784684584484300284202c02c02c02c02c02c02c002000003003003003003003003003003000000000000000000003003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x30140700000000000000000000010060200b0000000000000000080501c090300e0000000000000030180802c0d040120000000000014070280d03c1104c150000000c050200b0381004814058170000401c0a0340f04413054170641b014090300e04012050160601a0701e,0x84184083f83e83d83c83b83a83983883783600a00a00883583483383283183082f82e82d82c82b82a04c04c04c00f00a00a04204204204204204204c00a00a00a00a82982882782682582407107007007007007007107103c03c03c03c03c03c00f00f00f82302202202202202202202200f00f00f00f82202202202202202202202200f00f00f00f00f00f82182081f81e81d81c81b07103a03903903903903903c03a03a02402402402402402402404b01101101181a02202202202202202202204b01101100f00f01001008d02202202202202202202201101100f00f00f00f01001001101101101101101101101101101100f00f00f00f00f00f81981881781607181581481381281104b04b81003903903903903903904b04b04b80f02402402402402402402402404b01101101180e02402402402402402402402402401101101101101101001001001001001001008d08d02402401101101101101101101001001001001001001001101101101101101101101101101101100f01001001001001001001001101101101101101101101101101101100f00f00f80d80c80b80a80980880704b06706706706706707204b0100260260260260260260260260100100108068050240240240240240240240240100100110118040100100100100100100100100100100100110110110118030100100100100100100100100100100100110110110110110118020100100100100100100100100100100100110110110110110110110110830100100100100100100100100100100100110110110110110110110110110110100100100100100100100100100100100110110110110110110110110110110110118018007ff7fe7fd7fc7fb7fa7f907204b02602602602602602602604d0100107f802602602602602602602602604d01001001000c00c00c00c02602602602602602601001001001001000c00c00c00c01001001001001001001001001001001001001000c00c00c00c01001001001001001001001001001001001001001101100c00c00c00c01001001001001001001001001001001001001001101101101100c00c00c00c01001001001001001001001001001001001001001101101101101101100c00c00c00c01001001001001001001001001001001001001001101101101101101101101100c00c00c00c0100100100100100100100100100100100100100110110110110110110110110110117f77f67f57f40027f37f27f17f07ef7ee02c0020007ed0030030030030030030030030020000007ec003003003003003003003003003000000000000000000000000000000000000003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x2010060000000000000000000000c0501c0900000000000000000404018080280c000000000000002014070240c03810000000000000c060200b0381004814000000080401c0a0300f044130541700003018090300e04012050160601a0100802c0d04012050160601a0701e,0x7eb7ea7e97e87e77e67e57e47e30060060067e27e17e07df7de7dd7dc7db7da7d97d87d700800700703d03d03d03d03d0070070070077d67d57d47d37d27d17d07cf7ce7cd7cc05705705704204200a00a00802f02f02f02f02f02f00a00800800801f01f01f01f01f01f00a0080080080080087cb7ca7c97c87c77c606e7c57c47c37c206e06e06e04204204204204203b00a00a00a7c102102102102102102102100a00a00a00a7c002102102102102102102100a00a00a00a00a00a7bf02102102102102102102102100a00a00a00a00a00a00a7be7bd06e7bc7bb7ba7b903c03a04c04c04c04c04c03a03a03a02202202202202202202203a00f00f00f7b802202202202202202202202203a00f00f00f00f7b77b602102102102102102102102100f00f00f00f00f00a0110110110110110117b502102102102100f00f00f00f00a00a00a01101101101101101100f00f00f00f00f00f00f00f00f00a00a00a00a00a7b47b37b27b17b003a03903903903903903a03a7af03c03c03c03c03c03c03a03a03a7ae02202202202202202202201101101100f01001002202202202202202202202201101100f00f00f01001001101101101101101101101101101100f00f00f00f00f01001001101101101101101101101101101100f00f00f00f00f00f00f01001001101101101101101101101101101100f00f00f00f00f00f00f00f00f01001001101101101101101101101101101100f00f00f00f00f00f00f00f00f00f00a7ad7ac7ab7aa7a97a87a707104b7a60390390390390397a504b0117a402402402402402402402404b0110110117a302402402402402402402402404b01101101101101001001001001001001002402402401101101101101101101001001001001001001001101101101101101101101101101101101001001001001001001001101101101101101101101101101101100f00f01001001001001001001001101101101101101101101101101101100f00f00f00f01001001001001001001001101101101101101101101101101101100f00f00f00f00f00f01001001001001001001001101101101101101101101101101101100f00f00f00f00f00f00f00f7a27a17a000479f79e79d79c79b79a002000003003003003003003003003002000000799003003003003003003003003000000000000000798003003003003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x100c0500000000000000000000008040180800000000000000000003014070240b000000000000001010060200a0300e000000000000c0501c090300e0441300000000030180802c0e0401205016000020140802c0d03c1104c1505c1900c070280c03c1104c1505c1906c1d,0x79779679579479379201401401479179078f78e78d78c78b78a78900b00b00b78878778678500b00b00e00e78478378278178077f77e77d77c77b77a77900700700605405405405405400700600600601e01e01e01e01e00700600600600600677877777677505177477377277105105103d03d05705705100800800803d03d03d03d03d02e00800800800701c01c01c01c01c01c00800800800700700701c01c01c01c01c01c01c00800800700700700700777076f76e76d76c76b05303376a76976876702f03303305705705704204203600a00a00a76601f01f01f01f01f01f03600a00a00a00876501f01f01f01f01f01f01f00a00a00a00800800876476301f01f01f01f01f01f01f01f00a00a00800800800800800f00f00f00f00f01f01f01f01f01f01f00a00800800800800800800876276105376075f75e75d03603675c04204204c04c03603603602202202202202202202203600f00f00f75b75a02102102102102102102100f00f00f00a00a01101101102102102102102102102100f00f00a00a00a00a01101101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a01101101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a01101101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a00800875975875775675507003a75404c04c04c04c03c03a01175303c03c03c03c03c03c03c01103a03a75202202202202202202202203a00f00f00f00f75102202202202202202202202203a00f00f00f00f00f01101101101101101101101101102200f00f00f00f00f00f00f01101101101101101101101101100f00f00f00f00f00f00f00f00f00f01101101101101101101101101100f00f00f00f00f00f00f00f00f00f00a00a01101101101101101101101101100f00f00f00f00f00f00f00f00f00f00a00a00a00a01101101101101101101101101100f00f00f00f00f00f00f00f00f00f00a00a00a00a00a00a75074f00474e74d74c74b74a00900274974802c02c02c02c02c002000000003003003003003003003003002000000000747003003003003003003003003003000000000000000000000000000000003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x80400000000000000000000000030140700000000000000000001010060200a00000000000000000c0501c0902c0d000000000000804018080280c03c120000000002010070280c03c1104c1500001010070240c0381104c1505c19008060240b0381004814058180681c,0x74674574402a03403474374274174073f01401701773e73d73c01701701701773b73a73973873773673573400b00e00e73373273173000e00e00e00e06605605605600e00e00e00e00e01372f72e72d72c72b72a72972872772672505400600600604504504505404a00600600600604504504504504500600600600600600b01a01a01a01a01a01a00600600600600b00b00b72472372272108c03f72071f71e03f03f03f03d03d03d03d02e00800800705403d03d03d03d01c00800700700701c01c01c01c01c01c00800700700700700771d01c01c01c01c01c01c01c00700700700700700700771c71b01e01e01e01e01e01e01e01e00700700700700700700600671a05171971802f03371705705704203303303302102102102102102103300a00a00a71601f01f01f01f01f01f03300a00a00800871571401f01f01f01f01f01f01f00a00a00800800800800f00f00f01f01f01f01f01f01f01f00a00800800800800800800f00f00f00a00a00a00a00a00a00a00a00800800800800800800800700f00f00f00a00a00a00a00a00a00a00a00800800800800800800800700700771371271171003670f70e70d04c05303603670c04204204204203b03603603670b02102102102102102102100f00f00a00a70a02102102102102102102103600f00a00a00a00a01101102102102102102102102102100f00a00a00a00a00a00a01101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a01101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a00a00801101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a00a00800800801101100f00f00f00f00f00f00f00f00f00a00a00a00a00a00a00a00a00a00800800800800870900470870770670500900270402c02c02c02c02c002002000003003003003003003003002000000000703003003003003003003003003002000000000000702003003003003003003003003003000000000000000000000000000000000000000000003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x3000000000000000000000000101006000000000000000000000080501c0900000000000000000403018080280c000000000000002014070240b0340f000000000100c050200b03410048140000000c060200b034100481405818004050200b0340f04814058180681c,0x6f05a05a70170002a02a02a6ff6fe02a02a0340346fd6fc6fb6fa0140140176f96f86f70140170170176f66f56f401401701701701701d6f36f26f16f06ef6ee6ed00b00e00e6ec6eb6ea06400e00e00e00e06605605605600e00e00e00e00e01306606606606605600e00e00e00e0130130136e904a6e86e704a04a04a6e66e56e404a00600600604504504504504100600600600606404504504504500600600600600600b01a01a01a01a01a01a00600600600600b00b00b01a01a01a01a01a01a01a00600600600b00b00b00b00b03f6e303f0356e208c02e0350356e103d03d03d0350080080086e001c01c01c01c01c0350080080070076df01c01c01c01c01c01c0080080070070070076de6dd01c01c01c01c01c01c01c00800700700700700700700a00a00a01e01e01e01e01e01e01e00700700700700700700600600a00a00a0080080080080080080080070070070070070070060060060066dc6db0336da6d96d80420330336d705705705702f03303303302102102102102102102103300a00a00a6d601f01f01f01f01f01f01f00a00a00a0080086d56d401f01f01f01f01f01f01f03300a00a00800800800800f00f00f00f01f01f01f01f01f01f00a00a00800800800800800800f00f00f00f00a00a00a00a00a00a00a00a00800800800800800800800800f00f00f00f00a00a00a00a00a00a00a00a00800800800800800800800800700700f00f00f00f00a00a00a00a00a00a00a00a0080080080080080080080080070070070076d36d26d16d00040026cf6ce6cd6cc6cb0090020000030030030030030030030020000000006ca0030030030030030030030020000000000006c9003003003003003003003003000000000000000000000000000003003003003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x2000000000000000000000000000c0500000000000000000000004040180800000000000000000002014070240b00000000000000100c060200a0300e00000000000080401c0902c0e04013000000080501c0a0300f04413054170040401c0a0300f04413054170641b,0x6c86c70690600606c606006008b08b6c56c402502b02b6c36c202b02b02b02a6c16c002b02b02b02a02a02a6bf6be6bd6bc0130140146bb6ba6b90140140140146b86b76b60140140140140170170810610610610140140140170170170170766b50760766b46b307600b00b00b6b206406404000b00b00b00e05605605605600b00b00b00e00e00e02002002002002000b00b00e00e00e00e00e02702702702702702700b00e00e00e00e00e01301304a0326b102d0320326b005405402d0070070066af04505404a03200700600600601e01e01e01e01e0070060060060060066ae6ad01a01a01a01a01a00600600600600600600b6ac6ab01a01a01a01a01a01a00600600600600600b00b00b0080086aa01a01a01a01a01a01a00600600600600600b00b00b00b00b6a903f6a86a708c0350356a603d03d03f03503503501f01f01f01f01f01f0350080080086a501c01c01c01c01c01c0350080080080076a46a301c01c01c01c01c01c01c0080080080070070076a26a101c01c01c01c01c01c01c03500800800700700700700700a00a00a00a00a01c01c01c01c01c00800800700700700700700700700a00a00a00a00a00800800800800800800800700700700700700700700600600a00a00a00a00a0080080080080080080080070070070070070070070060060060066a069f69e00400269d69c69b69a00900200269969802c02c02c02c009002002002003003003003003003003002000000000000697696003003003003003003003002000000000000000695694003003003003003003003003000000000000000000000000000000000000000003003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x4040000000000000000000000002014070000000000000000000100c060200a0000000000000000080401c0902c0d000000000000403014080280c03c1100000004040180902c0d0401205016000030180902c0e04013054170641b,0xb86930b808208205203e69205203e03e03e69105203e03e03e05d05d69001d01d01d68f68e01d01d02502568d68c01d01d02502502502568b68a68901d02502502502502b02b68868768600e01301368568408001301301301306506506601301301301301301406106506506501301301301301401401406106106106106501301301301401401401401705505505505504504000600600b68306406404000600b00b00b01a01a01a01a00600b00b00b00b00b68202002002002000b00b00b00b00b00e00e68168002002002002002000b00b00b00b00e00e00e00e67f67e02002002002002000b00b00b00b00e00e00e00e00e00e04a67d67c02d03267b03d03d03203203267a67905405402d03200700700701c01c01c01c01c01c03200700700700767801e01e01e01e01e01e00700700700700600667767601e01e01e01e01e01e03500700700700600600600667567401e01e01e01e01e01e01e03500700700600600600600600600800800800800800807f01a01a01a00700700600600600600600600600b00800800800800800800700700700700700700600600600600600600600b00b00b67307400267267167000400200266f66e02c02c02c00900200200200300300300300300300200200000000066d00300300300300300300300200000000000000066c00300300300300300300300300200000000000000000000000066b003003003003003003003003000000000000000000000000000000000000000000000000000003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0xc06000000000000000000000080401c0800000000000000000403014080240c000000000000002010060240a0340f0000000403014080280c03c110501600003014080280d03c12050160601a,0x5a05a07706f05a05a07707766a02a02a02a02a03403466902a02a03403403404466802a03403403404404404466701401401766601401701701766566401401701701701701d08108101701701701701d01d01d07507507507501701701701d01d01d01d02506d06d06d00b00e00e05606c00e00e00e00e66306605600e00e00e00e00e01302702702700e00e00e00e01301301366202702702702700e00e00e01301301301301366103703703703700e00e00e01301301301301301401466065f05504865e05403204804865d65c04505503200600600601e01e01e01e01e03200600600600665b01a01a01a01a01a00600600600600600b65a65901a01a01a01a01a01a00600600600600b00b00b65865701a01a01a01a01a01a03200600600600b00b00b00b00b00807f65665502002002002002002000600600600b00b00b00b00b00b00e00800700700700700700702002002002000600600b00b00b00b00b00b00e00e00e65465300265265100400200265002c02c02c00900200200264f64e02c02c02c00300200000000064d00300300300300300300200000000000000064c00300300300300300300300200000000000000000064b64a003003003003003003003003000000000000000000000000000000000000003003003003003003003000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x400000000000000000000000030140700000000000000000002010060200a00000000000000100c0501c0902c0d0000000002010070240b0341004c1500002014070280c03c11050160601a,0x8208264964803e03e03e03e03e03e05d05d03e03e03e05d05d06906901d01d01d01d02502501d01d02502502502564701d02502502502502b02b0b70b702502502502502b02b02b02a08000e01301306201301301301306501301301301301401406508001301301301401401401404704704701301301401401401401401704704704701301301401401401401401701701764604864504004803864464304504800600600b64264106404004800600b00b00b01a01a01a01a01a00600b00b00b00b00b64002002002002002000b00b00b00b00b00e00e63f63e02002002002002002000b00b00b00b00e00e00e00e63d63c63b02002002002002002000b00b00b00b00e00e00e00e00e00e00700763a63902702702702702702700b00b00b00e00e00e00e00e00e01301363800263763600400200263563463300900200200263263102c02c02c00300200000000000300300300300300300300200000000000063062f00300300300300300300200000000000000000062e62d00300300300300300300300200000000000000000000000062c62b003003003003003003003003000000000000000000000000000000000000000000000000000001001003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x806000000000000000000000080501c0900000000000000000804018080280c000000000100c060200a0300f0441400002010060240b038100481505c19,0x6f05a08b06f06f05a05a07702a02a02b02a02a02a03402b02a02a02a03403403462a02a02a02a03403403404404401401401401401401701401401401701701708101401401701701701701707e07e01401701701701701701d01d05e05e01401701701701701701d01d01d01d03804003803862906406c00b00b00b62862706d03800b00b00e00e02002002002000b00b00e00e00e00e62602702702702700b00e00e00e00e00e01362562402702702702702700e00e00e00e00e01301301362362202702702702702700e00e00e00e00e01301301301301362162061f61e03703703703703700e00e00e00e01301301301301301401461d00261c07400200261b61a00400200200261961802c02c009002000000000003003003003003003002000000000000617003003003003003003002000000000000000000616615003003003003003003002000000000000000000000614613003003003003003003003002000000000000000000000000000000000000001001003003003003003000000000000000000000000000000000000000000000000000000000000001003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x300000000000000000000000030180800000000000000000403014070240b000000000100c0501c0902c0d03c110000100c050200b0340f0441305819,0x6120b60b604405205204404405205205203e04404405205205203e03e03e01701701d01d01701d01d01d01d01701d01d01d01d02502561101d01d01d01d02502502502561001d01d01d01d02502502502502b02b60f60e60d08060c06c00e00e00e60b60a06200e00e00e01360960806200e00e00e01301301302702702702700e00e01301301301301360703703703703700e01301301301301301401460603703703703700e01301301301301301401401401460560404704704704701301301301301301401401401401401760360200200260100400200200260002c02c0090020000000000030030030030030030020000000000005ff0030030030030030030000000000000000005fe0030030030030030030020000000000000000000005fd5fc0030030030030030030020000000000000000000000000015fb003003003003003003003000000000000000000000000000000000000000000000000001003003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x300000000000000000000000000140600000000000000000002010070200a000000000000804018080280c038110000100c050200a0300e0441305418,0x5fa5f95f805d05d06906906005d06906906006006002502502502502502b5f702502502502b02b02b02502502502b02b02b02a02a02502502502b02b02b02a02a02a02a5f65f506200e0130135f40620130130130135f35f20130130130130140140370370370130130130140140140145f10470470470130130140140140140140175f00470470470130130140140140140140170170175ef5ee5ed05e05e05e01301401401401401401701701701701d5ec5eb0020025ea0040020020025e95e802c0090020000000005e75e602c02c0030020000000000000030030030030030030000000000000000005e50030030030030030020000000000000000000005e45e30030030030030030030020000000000000000000000005e25e1003003003003003003003000000000000000000000000000000000000001003003003003003003003000000000000000000000000000000000000000000000000000000000000003003003000000000000000000000000000000000000,0⟩,
  ⟨[19],0x4040000000000000000000000c0501c09000000000000003014070240b0340f00000008040180902c0d0401205418,0x5a06f05a05a07702b02a02a02b02a02a02a03402b02a02a02a03403403402b02a02a02a0340340340440440130130145e00130140140145df0130140140140140175de07e0140140140140170170175dd05e05e01401401401701701701701d5dc05e05e01401401401701701701701d01d01d5db5da08a08a01401401701701701701d01d01d01d02500900202c00200200202c0090020000000005d95d802c0030020000000000000030030030030030000000000000000000030030030030030030000000000000000000005d75d60030030030030030020000000000000000000000005d55d40030030030030030030000000000000000000000000000000015d35d2003003003003003003003000000000000000000000000000000000000000000000000000003003003003003003000000000000000000000000000000000000,0⟩,
  ⟨[20],0x3014070240b0340f04413,0x200200200400200000000002c009002000000000000003003003000000000000000000003003003003000000000000000000000003003003003002000000000000000000000000003003003003003000000000000000000000000000000003003003003003003000000000000000000000000000000000003003003003003003003000000000000000000000000000000000000,0⟩,
  ⟨[21],0x3014070240b0340f04413,0x900200202c0020000000005d10090020000000000005d002c0030000000000000000000030030030030000000000000000000000030030030030030000000000000000000000000030030030030030000000000000000000000000000005cf0030030030030030000000000000000000000000000000005ce003003003003003003000000000000000000000000000000000000,0⟩,
  ⟨[22],0x10060200a0300e04012,0x20000000000090020000000000005cd0030000000000000000000030030030000000000000000000000030030030030000000000000000000000000030030030030000000000000000000000000000000030030030030030000000000000000000000000000000005cc003003003003003000000000000000000000000000000000000,0⟩,
  ⟨[23],0x60200a0300e04012,0x5cb0020000000000005ca0090000000000000000000030030030000000000000000000000030030030030000000000000000000000000030030030030000000000000000000000000000005c90030030030030000000000000000000000000000000005c8003003003003003000000000000000000000000000000000000,0⟩,
  ⟨[24],0x501c0902c0d03c11,0x20000000000000090000000000000000005c70030000000000000000000000030030030000000000000000000000000030030030000000000000000000000000000000030030030030000000000000000000000000000000005c6003003003003000000000000000000000000000000000000,0⟩,
  ⟨[25],0xe,0x3003000000000000000000000000000000000000,0⟩,
  ⟨[26],0xe,0x3003000000000000000000000000000000000000,0⟩,
  ⟨[27],0xd,0x3000000000000000000000000000000000000,0⟩,
  ⟨[28],0xd,0x3000000000000000000000000000000000000,0⟩,
  ⟨[29],0xd,0x3000000000000000000000000000000000000,0⟩,
  ⟨[30],0xc,0x0,0⟩,
  ⟨[31],0xc,0x0,0⟩,
  ⟨[32],0xc,0x0,0⟩,
  ⟨[10,10],0x4030000000000000000000000804018090000000000000000080401c0902c0e00000000000080501c090300e04013000000080401c0a0300e0401305417,0x700700700700a00a00a00a00a00800a00a00a00800800801f00a00a00a00800800800800800f00f02200f00f00f06e03b00f00f00f00a00a03b03b00f00f00f00a00a00a00a02102100f00f00f00a00a00a00a00a00a5c502102100f00f00f00a00a00a00a00a00a00a00a02401103c03c01101100f03c03c01101100f00f00f03c03c01101100f00f00f00f00f5c403b03b01101100f00f00f00f00f00f00f5c304b01101101100f00f00f00f00f00f00f00f00f5c201101101101100f00f00f00f00f00f00f00f00f00a00a5c101101101101101100f00f00f00f00f00f00f00f00f00a00a00a00a0020020090020000000090090030000000000005c00090090030000000000000000005bf0090090030000000000000000000000005be0090020000000000000000000000000000000005bd002002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,9],0x4030000000000000000000000804018090000000000000000080501c0902c0e00000000000080501c090300e040120000000c050200a0300e0441305417,0xb00b00b00b0080070080070070070080070070070070075bc00800700700700700700600600a00a02f00a00a00a00a02f02f00a00a00a00800802f02f00a00a00a00800800800801f01f01f00a00a0080080080080080085bb5ba01c00a00a00a00800800800800800800800703603603b02200f00f00f03b03b00f00f00f00f00a03b03b02100f00f00f00a00a00a5b903b03b00f00f00f00f00a00a00a00a00a5b802100f00f00f00f00f00a00a00a00a00a00a00a5b703a00f00f00f00f00f00a00a00a00a00a00a00a00a00800f00f00f00f00f00f00f00a00a00a00a00a00a00a00a00800800802c0020000090030000000000090090090030000000000005b60090090030000000000000000005b50090090000000000000000000000000005b40020000000000000000000000000000000000005b30020000000000000000000000000000000000000000000005b2000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x200000000000000000000004030140700000000000000000403018080280d0000000000004040180902c0d04012000000040401c0902c0d0401205016,0xb00b00800800700700800700700700700800700700700700700600a00a00a00a05302f00a00a00a00802f02f00a00a00a00800800801f01f00a00a00a0080080080080085b101f01f00a00a00a00800800800800800800803603b02200f00f03b02200f00f00f00f5b003b03b00f00f00f00f00a00a03b03b03b00f00f00f00f00a00a00a00a03b02103a00f00f00f00f00a00a00a00a00a00a5af5ae03a00f00f00f00f00f00a00a00a00a00a00a00a00a5ad5ac00f00f00f00f00f00f00a00a00a00a00a00a00a00a0080080020090020000000090090090000000000000090090090000000000000000005ab0090090000000000000000000000005aa0020000000000000000000000000000000005a90020020000000000000000000000000000000000000005a8002000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,11],0x100000000000000000000000020100600000000000000000002010070240b000000000000002014080280c03c110000000003014080280d03c1205016,0xb00800700800700700700800700700700700700a00a02100a00a00a05302f00a00a00a00800805302f00a00a00a00800800800801f01f00a00a00a00800800800800800802200f03b02200f00f00f5a703b03a00f00f00f00f00a5a603b03b00f00f00f00f00a00a00a5a503b03a00f00f00f00f00a00a00a00a00a5a403b03a03a00f00f00f00f00a00a00a00a00a00a00a5a35a200f00f00f00f00f00f00a00a00a00a00a00a00a00a0080040020000090020000000000090090090000000000000000090090090000000000000000000005a10040020090000000000000000000000000005a000200200000000000000000000000000000000000059f00200200000000000000000000000000000000000000000000059e00200000000000000000000000000000000000000000000000000000059d000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,9],0x2000000000000000000000000201408000000000000000004040180802c0d00000000000040401c0902c0d03c12000000080401c0902c0e0401205417,0x1301300600604a00600600b00b59c01a00600600b00b00b00b00802e00800800802e00800800800700702e02e00800800700700700759b01c01c00800800700700700700700759a59901e01e00800700700700700700700600603302f00a00a00a59802f03600a00a00a00a59702f02f00a00a00a00a00a00859602f02f03600a00a00a00a00800800859501f01f00a00a00a00a00a00800800800800859401f00a00a00a00a00a00a00800800800800800800800f00f00a00a00a00a00a00a00a008008008008008008008007007009000009002000000009009003000000000000009009003003000000000000000009009009003000000000000000000000593009009009000000000000000000000000000000592000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x1000000000000000000000000100c0600000000000000000002014070240b000000000000003014080280d03c1100000004030180802c0d03c1105016,0x1300600600600b01a00600600b00b00b00800859100800800800702e02e00800800700700701c01c00800800700700700700759001e00800800700700700700700700602f00a00a02f03600a00a00a58f02f03600a00a00a00a00a02f02f02f00a00a00a00a00a00800858e02f01f01f00a00a00a00a00a00800800800858d02f01f03600a00a00a00a00a00800800800800800858c00f00a00a00a00a00a00a00a00800800800800800800800758b00900200000900900200000000000900900300000000000000058a009009009000000000000000000000589009009009000000000000000000000000000588009002000000000000000000000000000000000000587000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x8040000000000000000000100c060200a000000000000002010070240c038100000000002014070280c03c1104c15,0x600600600600b00b00800800800805102e00800800700705102e00800800700700700701c01c00800800700700700700700705300a02f03600a00a05302f03600a00a00a00a05302f03600a00a00a00a00a00858605302f02f00a00a00a00a00a00800800858502f01f03600a00a00a00a00a00800800800800858400f00a00a00a00a00a00a00a00800800800800800800800400258300200200000000900900200000000000058200900900300000000000000000058100900900900000000000000000000000058057f009002002000000000000000000000000000000002009000002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x40300000000000000000000008040180900000000000000100c050200b0340f0000000001010060240b0381004815,0x600600600b00800800800800800702e00800800700700701c01c00800800700700700700703605300a00a05303600a00a00a05302f03600a00a00a00a00a57e05302f03600a00a00a00a00a00800857d02f01f03600a00a00a00a00a00800800800857c00f00a00a00a00a00a00a00a00800800800800800800457b00200200000400200200000000057a004009002000000000000000579009009002000000000000000000000578577009002002000000000000000000000000000002009002002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,8],0x40300000000000000000000004030140700000000000000000404018080280c00000000000080401c0902c0d04011000000080501c090300e0401305417,0x57601701701d03804003800e07603800e00e00e02702700e00e00e01301300702d00700700602d00700700600600657501e00700600600600600657401a00700600600600600600600b57301a00700600600600600600600b00b00b03303502e00800800857202e03300800800800857102e01f00800800800800800857002e01c03300800800800800800700756f01c01c01c00800800800800800700700700756e56d00a01c00800800800800800800700700700700700700a00a00800800800800800800800700700700700700700600600200056c00900000000200900900300000000000000900900300000000000000000056b00900900300300000000000000000000056a009009000000003000000000000000000000000569000000000000000000000000000000000000000000000568002000000000000000000000000000000000000000000000000000567000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x100000000000000000000000010100600000000000000000003014070240b000000000000403018080280c0381100000004030180802c0d03c1205016,0x1703856603800e00e02702700e00e00e01302d00700702d00700700600602d00700700600600600601e01e00700600600600600600656501a00700600600600600600600b00b03300a00800856402e00800800800856302e03300800800800800856202e02e00800800800800800800756101c01c03300800800800800800700700756000a01c00800800800800800800700700700700755f00a00a00800800800800800800800700700700700700700600000200000000900900000000000000900900300000000000000055e00900900300000000000000000000055d00900900000000000000000000000000000055c00200000000000000000000000000000000000000055b00200000000000000000000000000000000000000000000000055a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x8050000000000000000000100c060200a000000000000003014070240c038100000000003014080280c0381104c15,0x4000e02002000e00e00e00700700700602d00700700600600601e01e00700600600600600655901a00700600600600600600600b02f00a00855802e00800800805102e03300800800800802e02e03300800800800800800855702e01c01c00800800800800800800700755602e01c01c00800800800800800800700700700755500a00a00800800800800800800800700700700700700700900200000900200000000055400900900000000000000055300900900000000000000000000055200900900000000000000000000000000055100200000000000000000000000000000000000055000200000000000000000000000000000000000000000000054f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x2000000000000000000000080501c09000000000000001010060200b0340f0000000002010060240c0381104815,0xe00e00700703f00700700600603f02d00700600600600601e01e00700600600600600600600a02f02f00800805102e03300800800805102e03300800800800800854e05102e03300800800800800800800754d02e01c01c00800800800800800800700700754c00a00a00800800800800800800800700700700700700400200900200000000900200000000000000400900900000000000000000054b00400900900000000000000000000000054a004002009000000000000000000000000000000549548002002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000547000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x10000000000000000000000403014080000000000000000080401c090300e000000000100c060200b0341004814,0xe00700700700600700700600600601e01e00700600600600600600a00802f00800800805102e03300800800800805102e03300800800800800800854602e01c03300800800800800800800700754500a00a0080080080080080080080070070070070040090020000040090020000000000040040020000000000000005440040090090000000000000000000005430040020090000000000000000000000000005425410020020000000000000000000000000000000000005400020000000000000000000000000000000000000000000000000b3000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x201006000000000000000004030180902c0e00000000000080501c0a0340f04414,0x700700700700600601e00700600600600600a02f00800853f02f03300800800853e05102e03300800800800800853d05102e03300800800800800800800753c53b00a00a00800800800800800800800700700700400200400900200000000400900200000000000053a004004002000000000000000000539004004002009000000000000000000000000538004002002002000000000000000000000000000000537002000000000000000000000000000000000000000000000536535000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,7],0x40400000000000000000000004030140700000000000000000404018080280b000000000000c0501c0902c0d03c110000000c0501c090300e0401205417,0x2b53402b02a02a53306201401403701401401401404701401401401401701700653200600b00b53100600b00b00b00b53002000b00b00b00b00b00e52f02052e00b00b00b00b00e00e00e52d02000b00b00b00b00e00e00e00e00e52c03503252b02d00800700752a01c03500700700700752901c01c00700700700700700752801e01e03500700700700700700600652701e01e01e03500700700700700600600600652652500807f01e00700700700700600600600600600652400800800700700700700700700600600600600600600b00b52300200252200900200200252102c00300000000000052000300300200000000000000051f51e00300300300000000000000000000051d00300300300300300000000000000000000000051c51b00300000000000000000000000000000000000000051a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x200000000000000000000000020100600000000000000000003014070240b000000000000804018080280c03810000000080401c0902c0d0401204c15,0x2b02a51906351801401401404701401401401401704100600b51700600b00b00b51600600b00b00b00b00b51502000b00b00b00b00b00e00e51402002000b00b00b00b00e00e00e00e02e03551300800800751202d00800700700751102d00800700700700700751002d01e00700700700700700700650f01e01e03500700700700700700600600650e01e00807f00700700700700700600600600600650d00800800700700700700700700600600600600600600b00900200900200200200900900300000000000050c00900900300000000000000050b00900900300000000000000000000050a009003003003000000000000000000000000509508009003000000000000000000000000000000000000507506000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0xc0500000000000000000002010060200a000000000000003014070240b038100000000403018080280c03c1104c14,0x50506d01403701401401401404100604100600b00b50400600b00b00b00b50300600b00b00b00b00b00e50202000b00b00b00b00b00e00e00e02e00800850100800800700750002d0080070070070074ff02d0080070070070070070074fe01e01e0070070070070070070060064fd4fc01e0080350070070070070070060060060064fb4fa0080080070070070070070070060060060060060060020090020020090090020000000000090090090000000000000004f90090090030000000000000000004f80090090030000000000000000000000004f74f60030030000000000000000000000000000000004f54f4002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x404000000000000000000000080501c09000000000000002010060240b034100000000002014070240c0381004814,0x6d4f303701401400600b04100600b00b00b01a00600b00b00b00b00b4f202000b00b00b00b00b00e00e02e00802e00800800703f02d0080070070074f102d02d0080070070070070074f002d01e0080070070070070070070064ef02d01e0080070070070070070070060060064ee4ed01e0080080070070070070070070060060060060060090020090090020000000090090020000000000000090090090000000000000000004ec4eb0090090000000000000000000000004ea4e90030030000000000000000000000000000004e84e7002000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x100000000000000000000004030180800000000000000000c0501c0a0300f0000000001010060240b0381004814,0x1400600600b00b4e600600b00b00b00b4e502000b00b00b00b00b00e02e00800802e02e00800700703f02d0080070070070074e403f02d0080070070070070070074e302d01e0080070070070070070070060064e24e101e0080080070070070070070070060060060060044e00090020000090090020000000004df0090090020000000000000004de0090090090000000000000000000004dd4dc0040090090000000000000000000000000004db4da009002002000000000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x201007000000000000000004040180902c0e000000000000c050200a0300f04414,0x600b00600b00b00b01a00600b00b00b00b00b0084d900800800702e02e0080070070074d803f02d0080070070070070074d702d0330080070070070070070070064d64d501e0080080070070070070070070060060064d40090000040090020000000b50040020020000000000004d30090090020000000000000000004d20090090020000000000000000000000004d14d00090020020000000000000000000000000000000020000020000000000000000000000000000000000000000004cf000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x100c0500000000000000000002014080280d00000000000040401c090300f04414,0x600600b00b00600b00b00b00b0080084ce02e0080070074cd02e02e0080070070070074cc03f0330080070070070070070074cb4ca01e0080080070070070070070070060060040040090020000b50040020020000000004c90040020020000000000000004c80040090090020000000000000000000004c74c60040090020020000000000000000000000000004c50020000020000000000000000000000000000000000000004c44c3000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x4030000000000000000000100c060240c0000000000000030180802c0d04013,0xb01a00b00b0084c20080074c102e0080070070074c04bf0330080070070070070074be01e0080080080070070070070070070064bd0040024bc0040020020000004bb4ba0020020000000000004b94b80040020020000000000000000004b74b60040020020000000000000000000000004b50020000020000000000000000000000000000000000004b40ab000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,7],0x200000000000000000000000020100600000000000000000003014070240a000000000000804018080280c03810000000080401c0902c0d0401104c15,0x520524b301707e01701d01d08a01701d01d01d0254b203800e4b103800e00e00e4b002700e00e00e00e0134af02700e00e00e00e0130130134ae4ad00e00e00e01301301301301402d03202d0070070074ac01e0070070060064ab01e00700700600600600601e01e01e0070060060060060060064aa01a01a03200600600600600600600b00b4a904101a01a00600600600600600600b00b00b00b4a84a700700702000600600600600600b00b00b00b00b00e0090020090020020024a64a50030020000000004a40030030020000000000000004a30090030030020000000000000000004a20030030030030000000000000000000000004a14a0003000003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x1000000000000000000000000100c0500000000000000000002010060200a000000000000403014070240b0380f0000000404018080280c03c1104814,0x5249f49e01701d05e01701d01d01d04003849d03800e00e49c03800e00e00e00e49b02700e00e00e00e01301349a02700e00e00e00e01301301301303202d00700702d00700700700649904100700700600600649801e00700700600600600600649701a01a00700600600600600600600b49649501a01a00700600600600600600600b00b00b49401a00700700600600600600600600b00b00b00b00b00249300200200249200900000000000000900900300000000000000000900900300200000000000000000000900900300300000000000000000000000049149000300000300300000000000000000000000000048f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x8040000000000000000000100c0501c09000000000000002010060200a0300f0000000003014070240b0340f04813,0x48e48d06101701d01d03804003800e48c03800e00e00e48b02700e00e00e00e01348a02700e00e00e00e01301301302d00702d00700700702d00700700700600648904100700700600600600601e01e00700700600600600600600648801a03500700600600600600600600b00b48748601a00700700600600600600600600b00b00b00b485002002009002000000000009009000000000000000009009003000000000000000000009009009002000000000000000000000009003000003000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x300000000000000000000004040180800000000000000100c0501c0a0300f0000000002010060200b0340f04414,0x48401701d03804003800e00e02003800e00e00e00e48302700e00e00e00e01301303202d00700702d00700700700602d02d00700700600600648201e03500700700600600600600648104101a00700700600600600600600600b48047f01a01a00700700600600600600600600b00b00b00900200900200000000900200000000000000900900000000000000000047e00900900000000000000000000000047d00900300000000000000000000000000000047c00200000000000000000000000000000000000000000200000000000000000000000000000000000000000000000047b000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x2014070000000000000000080401c0902c0e000000000000c050200b0340f04414,0x3800e47a03800e00e00e47902700e00e00e00e01302d00702d00700700747802d02d00700700600647702d03500700700600600600647601e03500700700600600600600600647547401a01a00700700600600600600600600b00b00900200000900200000000047300900200000000000000047247100900900000000000000000000047046f00900900000000000000000000000000046e00900200300000000000000000000000000000000046d00200000000000000000000000000000000000000000000046c000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0xc0600000000000000000003014080280d00000000000080401c090300e04013,0x4000e00e02002000e00e00e00e46b00700702d00700700700646a02d03500700700600600602d01e03500700700600600600600646946801a00700700700600600600600600600b009000009002000000004004002000000000000004009002000000000000000000467004009009000000000000000000000000466009002003000000000000000000000000000000465002000000000000000000000000000000000000000000464000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x80400000000000000000002010070240c000000000000404018090300e04013,0x4000e02000e00e00e03f00703f00700700703f02d03500700700600603f02d03500700700600600600646301e01e00700700700600600600600600600400400900200000400900200000000046200400400200000000000000046100400400900200000000000000000000046000400400200900000000000000000000000000045f00400200000000000000000000000000000000000000045e45d000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x20000000000000000000100c060240c000000000000002014080280d03c12,0xe00e03f45c03f00745b03f03500700700645a45903f03500700700600600645801e01e007007007007006006006006006004002004009002000000457456004002000000000000455004004002000000000000000000454453004002002000000000000000000000000452009002000000000000000000000000000000000000451450000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x80401c0b000000000000002010070280d03c12,0x44f03f44e03500700744d44c03500700700600644b01e01e00700700700700600600600607d00444a00400200044944800400200000000044744644500400200000000000000044444344244100200200000000000000000000044000400200200000000000000000000000000000000043f000003000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,7],0x1000000000000000000000000100c05000000000000000000020100602009000000000000403014070240b0340f0000000403018080280c0381004413,0x6043e07502b02b02502b02b02b02a43d01343c06301301343b05901301301401443a03701301301401401401443901301301401401401401701704804100600601e00600600600643801a00600600600b00b01a01a00600600600b00b00b00b43702003200600600b00b00b00b00b00e43604002000600600b00b00b00b00b00e00e00e43502002002000600b00b00b00b00b00e00e00e00e00e002002002002434003002000000000433003003000000000000000432003003002000000000000000000003003003003000000000000000000000000431003003003003000000000000000000000000000430009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x8040000000000000000000100c0501c09000000000000002014070240b0300f0000000003014080280c0381004813,0x42f02b02502b02b02b42e42d06301342c05901301301442b05901301301401401442a42901301301401401401401704800642804100600600642704100600600600600b42642503200600600600b00b00b42401a01a00600600600b00b00b00b00b42302000600600600b00b00b00b00b00e00e42242102002000600600b00b00b00b00b00e00e00e00e00900200200900200000000042000900900000000000000041f00900900300000000000000000041e00900300300000000000000000000000041d009003003003000000000000000000000000000000009003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,9],0x3000000000000000000000080401808000000000000001010060200a02c0e0000000002010070240b0340f04412,0x41c02b02b05906341b05901301341a05901301301401441903701301301401401401404841804100600641703200600600600641604100600600600600b00b41501a03200600600600b00b00b00b41402000600600600b00b00b00b00b00e41341202000600600600b00b00b00b00b00e00e00e00200200900000000000900900200000000000041100900900000000000000000041000900900300000000000000000000040f00300300300000000000000000000000000040e009003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x2000000000000000000000000201407000000000000000008040180902c0e0000000001010060200a0340e04013,0x40d02b05901340c05901301301440b01301301301401401404800603200600600604100600600600600b04101a03200600600600b00b00b40a01a03200600600600b00b00b00b00b40940802002000600600600b00b00b00b00b00e00e002009009000000009009002000000000009009002000000000000000407009009000000000000000000000406405003003000000000000000000000000000404009003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x10100600000000000000000004018080280d00000000000080401c0a0300e04013,0x594030590130134020130130130140144010320060064000410060060060063ff04103200600600600b00b04101a03200600600600b00b00b00b3fe3fd02000600600600600b00b00b00b00b00e0090000090020000000090020020000000000003fc0090090020000000000000000003fb0040090090000000000000000000000003fa009003003000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x80400000000000000000002014070240c0000000000008040180902c0e04013,0x5901303701301301403200604a03200600600604a04100600600600600b04101a03200600600600b00b00b3f901a01a00600600600600b00b00b00b00b3f80020040090000000040020020000000003f70090020020000000000000003f60090090020000000000000000000003f53f40090030020000000000000000000000000003f30020000000000000000000000000000000000000000003f2000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x4030000000000000000000100c060200b0000000000000030180802c0d03c12,0x5902701301303203200600604a04100600600600604a04103200600600600b00b3f101a00600600600600600b00b00b00b0040090003f00040020020000003ef0040020020000000000003ee0040090020020000000000000000003ed0040090090020000000000000000000000003ec0020000000000000000000000000000000000000003eb000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x100000000000000000000008050200b000000000000002014070280c03c11,0x133ea0323e904a0320060063e83e704a03200600600600b3e601a00700600600600600600b00b00b3e50043e40040020020003e33e20020020000000003e13e00040020020000000000000003df3de0040020020000000000000000000003dd0090020000000000000000000000000000000000003dc000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x30180a000000000000000010060200c03811,0x3db0320063da3d90320060060063d801a00700600600600600600b00b3d70040020023d60040020020000003d50040020020000000000003d43d33d20040020020000000000000000000040020020000000000000000000000000000000000b4003000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,16],0x30140900000000000000000c050200a03810,0x3d13d00323cf3ce0320060063cd01a00700600600600600600b3cc0040023cb0040020020003ca3c90040020020000000003c83c70040020020000000000000003c60040020020000000000000000000000000000000b4003000000000000000000000000000000000000000000,14⟩,
  ⟨[17,6],0xc050000000000000000000100c0501c08000000000000403014070240b0340f00000004030180802c0d0381004413,0x3403404403403404404404401401401401701401401701701701401401701701701d01d01401701701701d01d01d01d03800600b00b01a00b00b00b00b3c502000b00b00b00e00e3c402000b00b00b00e00e00e00e3c306c02700b00b00e00e00e00e00e0133c206c02700b00b00e00e00e00e00e0130130133c102702702700b00e00e00e00e00e0130130130130130020020020023c00030020000000000030030030020000000000003bf3be0030030020000000000000000003bd3bc0030030030020000000000000000000003bb0030030030030000000000000000000000000003ba000003001003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x8040000000000000000000100c0501c08000000000000003014070240b0340f0000000403014080280c0381004413,0x340340340340440443b93b80140143b70140140170173b601401401701701701d3b501401701701701d01d01d3b400600b3b300600b00b00b3b204000b00b00b00b00e3b102004800b00b00b00e00e00e3b002002000b00b00b00e00e00e00e00e3af3ae06c00b00b00b00e00e00e00e00e0130133ad3ac02702700b00b00e00e00e00e00e0130130130130020090020020090020000000003ab0030030020000000000003aa0090030020000000000000000003a90030030030020000000000000000000003a80030030030030000000000000000000000000003a73a6000003001003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x3000000000000000000000080401808000000000000002010060200a0300e0000000002014070240b0340f04012,0x340340443a50893a40140140173a30140140170170173a201401401701701701d01d3a10063a000600b00b39f00600b00b00b00b39e04000b00b00b00b00e00e39d02004800b00b00b00e00e00e00e39c39b02700b00b00b00e00e00e00e00e01339a39902700b00b00b00e00e00e00e00e013013013002002009002000000000009009000000000000000009009003000000000000000000009009003002000000000000000000000398003003003000000000000000000000000000397003000003001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0x100000000000000000000000030140700000000000000000c0501c0902c0d0000000002010060200a0300e04012,0x3406308901439601401401701739501401401701701701d39400600b39300600b00b00b39200600b00b00b00b00e39102000b00b00b00b00e00e00e39002004800b00b00b00e00e00e00e00e38f38e02700b00b00b00e00e00e00e00e01301300200200900000000000900200000000000000900900000000000000000000900900900000000000000000000000900300300200000000000000000000000038d003000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0x100c0600000000000000000804018080280d000000000000c0501c0a0300e04011,0x8906301401738c01401401701701704800638b00600b00b04000600b00b00b00b04002000b00b00b00b00e00e04002004800b00b00b00e00e00e00e38a38902700b00b00b00b00e00e00e00e00e013009000000009002000000000009002000000000000000388009009000000000000000000000387009003000000000000000000000000000386009003000000000000000000000000000000000385000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[17,11],0x80500000000000000000003014070240c00000000000080401c0902c0d04013,0x6301438401401401701705500600b05500600b00b00b05504000b00b00b00b00e04002004800b00b00b00e00e00e38302000600b00b00b00b00e00e00e00e00e00900000900200000038200900200000000000038100900200000000000000000038000900900000000000000000000000000900900300000000000000000000000000000037f00900000000000000000000000000000000000000000037e0b2000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[17,12],0x40000000000000000000001010060200b0000000000004040180802c0d03c12,0x6300605500600b00b05500600b00b00b00b04002000b00b00b00b00e00e37d02000600b00b00b00b00e00e00e00e00200400900000000400400200000000000400900200000000000000037c00400900200000000000000000000037b00900900300000000000000000000000000037a0090000000000000000000000000000000000000000b30b2000000000000000000000000000000000000000000000000,10⟩,
  ⟨[17,13],0x8050200a000000000000003014080280d03810,0x600b05500600b00b00b37905504000b00b00b00b00e37800600600b00b00b00b00e00e00e004009000004009002000000377004004002000000000000004004009002000000000000000000376004004009002000000000000000000000000004009000000000000000000000000000000000000003000000000000000000000000000000000000000000000,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,14],0x10060200a03410,0x400900200037500400200000000000400400200000000000000000400200200000000000000000000000900200000000000000000000000000000000009d003000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0xc0501c090300f,0x374004002373004002000000372004002000000000000371002002000000000000000000009002000000000000000000000000000000003000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0x501c090300f,0x37036f00400200036e36d00400200000000036c36b0020020000000000000000040030020000000000000000000000000000b1003000000000000000000000000000000000000000,14⟩,
  ⟨[17,17],0x40180802c0e,0x36a369004002368367004002000000366365002002000000000000364002000000000000000000000000000003003000000000000000000000000000000000000,15⟩,
  ⟨[18,6],0x4000000000000000000000040301807000000000000002010060200a0300e0000000002014080280c0380f04012,0x3e03e03e05d01d01d01d02536301d01d02502502501d01d02502502502502b00b00e00b00e00e00e02000e00e00e00e00e36203800e00e00e00e01301336102700e00e00e00e01301301301336006200e00e00e00e01301301301301401435f03703700e00e00e01301301301301401401401400200200900200000000035e00300300200000000000035d00300300200000000000000000035c00900300300200000000000000000000035b35a003003003002000000000000000000000000359003003003003000000000000000000000000000000000000000001003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[18,7],0x2000000000000000000000000201406000000000000002010060200a0300e0000000002010070240c0380f04012,0x3e03e01d01d01d01d01d02502501d01d02502502502503800b35800b00e00e35700b00e00e00e00e35602700e00e00e00e00e01335502703800e00e00e00e01301301335435306200e00e00e00e01301301301301435235103700e00e00e00e01301301301301401401400200200200000000035000300200000000000034f00300300000000000000000034e00300300300200000000000000000000034d34c00300300300000000000000000000000000034b34a003003003000000000000000000000000000000349000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[18,8],0x100000000000000000000000000100600000000000000100c0501c0902c0d0000000002010070240a0300f04012,0x3e01d01d01d02534801d01d02502502503803800b00e34700b00e00e00e34600b00e00e00e00e00e34502700e00e00e00e00e01301334402703800e00e00e00e01301301301334334203700e00e00e00e01301301301301401400200200900000000034100900200000000000034000900900000000000000000000900300300000000000000000000000900300300000000000000000000000000033f00900300300300000000000000000000000000000033e003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[18,9],0x804018080280c03810,0x2000000000000000009000000000000000000000003003000000000000000000000000003003000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[18,10],0x4018080280c03810,0x9000000000009002000000000000009002000000000000000000003003000000000000000000000000009003000000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[18,11],0x3014070240b0340f,0x9000000009002000000000002002000000000000000009002000000000000000000000003003000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[18,12],0x3014070240b0340f,0x4002000004009000000000009002002000000000000009002002000000000000000000009003002000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[18,13],0x2010060200a0300e,0x4002004009000000004002002000000000009002002000000000000000009002002000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[18,14],0xc0501c090300f,0x400900033d00200200000000400200200000000000000400200200000000000000000000200000000000000000000000000000000033c000000000000000000000000000000000000000000,12⟩,
  ⟨[18,15],0xc0501c090300f,0x33b00400433a004002002000339004002002000000000338004002002000000000000000009002000000000000000000000000000000003000000000000000000000000000000000000000000,13⟩,
  ⟨[18,16],0x40180802c0e,0x337004002002336004002002000000335004002002000000000000009002000000000000000000000000000003000000000000000000000000000000000000000,14⟩,
  ⟨[18,17],0x40180802c0e,0x33433300400233233100400200200033032f00400200200000000032e002000000000000000000000000000003003000000000000000000000000000000000000,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,18],0x1014070280d,0x232d32c00400200232b32a004002002000000329002000000000000000000000000003000000000000000000000000000000000000,16⟩,
  ⟨[19,6],0xc0501c0902c0d03c11,0x2000000000000003000000000000000000003002000000000000000000000003003002000000000000000000000000003003003000000000000000000000000000000001003003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0x80501c0902c0d03c11,0x2000000000000003000000000000000000003002000000000000000000000003003002000000000000000000000000009003003000000000000000000000000000000000001003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[19,8],0x4018080280c03810,0x3000000000000000000000003002000000000000000000000000003003000000000000000000000000000000000001003000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[19,9],0x4018080280c03810,0x2000000000000000009000000000000000000000003003000000000000000000000000003003002000000000000000000000000000009000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[19,10],0x3014070240b0340f,0x2000000000000002000000000000000000003000000000000000000000000003000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[19,11],0x3014070240b0340f,0x9000000009002000000000009002000000000000000009002000000000000000000000009003000000000000000000000000000003003000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[19,12],0x10060200a0300e,0x4000000000009002000000000000009002000000000000000000009002000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[19,13],0x10060200a0300e,0x4009000000004004002000000000004009002000000000000000004002002000000000000000000000009003000000000000000000000000000000003000000000000000000000000000000000000000,11⟩,
  ⟨[19,14],0xc0501c090300f,0x4009000328004002000000004004002000000000000004002002000000000000000000009003000000000000000000000000000000327003000000000000000000000000000000000000000,12⟩,
  ⟨[19,15],0x501c0902c0e,0x326325004002000324323004002000000000322321002002000000000000000009002000000000000000000000000000000003000000000000000000000000000000000000,13⟩,
  ⟨[19,16],0x40180802c0e,0x32031f00400231e31d00400200000031c31b0020020000000000000040030020000000000000000000000000b1000000000000000000000000000000000000000,14⟩,
  ⟨[19,17],0x1014070280d,0x431a319004002000318317002002000000000316002000000000000000000000000003000000000000000000000000000000000000,15⟩,
  ⟨[19,18],0x1014070280d,0x4315314004004002313312004002002000000311004002000000000000000000000003000000000000000000000000000000000000,16⟩,
  ⟨[19,19],0x1010070280d,0x31030f30e00400430d30c30b00400200200030a309308002000000000000000000003003000000000000000000000000000000000,17⟩,
  ⟨[20,5],0xc0501c0902c0d03c11,0x2000000000000003000000000000000000003002000000000000000000000003003002000000000000000000000000003003003000000000000000000000000000000003003003003000000000000000000000000000000000000000003003003000000000000000000000000000000000000,3⟩]
def gateData7 : Array RowGate := #[
  ⟨[20,6],0x501c0902c0d03c11,0x2000000000000003000000000000000000003002000000000000000000000003003002000000000000000000000000003003003000000000000000000000000000000003003003003000000000000000000000000000000000000000000003003000000000000000000000000000000000000,4⟩,
  ⟨[20,7],0x4018080280c03810,0x3000000000000000000000003002000000000000000000000000003003000000000000000000000000000000003003003000000000000000000000000000000000000000000003000000000000000000000000000000000000,5⟩,
  ⟨[20,8],0x4018080280c03810,0x2000000000000000003000000000000000000000003003000000000000000000000000003003000000000000000000000000000000003003003000000000000000000000000000000000003000000000000000000000000000000000000000000000,6⟩,
  ⟨[20,9],0x3014070240b0340f,0x2000000000000000000003000000000000000000000000003002000000000000000000000000000003003000000000000000000000000000000000003000000000000000000000000000000000000000000,7⟩,
  ⟨[20,10],0x14070240b0340f,0x9000000000000002002000000000000000003002000000000000000000000009003000000000000000000000000000003003000000000000000000000000000000000003003000000000000000000000000000000000000000,8⟩,
  ⟨[20,11],0x10060200a0300e,0x9000000000002002000000000000002002000000000000000000003002000000000000000000000000003003000000000000000000000000000000003003000000000000000000000000000000000000,9⟩,
  ⟨[20,12],0x10060200a0300e,0x4002000000009002000000000000009002002000000000000000009002002000000000000000000000009003000000000000000000000000000000000003000000000000000000000000000000000000,10⟩,
  ⟨[20,13],0x10060200a0300e,0x307004002000306004002000000000004009002002000000000000004009002002000000000000000000004003002000000000000000000000000000003000003000000000000000000000000000000000,11⟩,
  ⟨[20,14],0x501c0902c0d,0x305304002002000303004002002000000000302004002002000000000000000003000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[20,15],0x40180802c0e,0x3010040020023000040020020000002ff004002002000000000000009002000000000000000000000000000003003000000000000000000000000000000000000,13⟩,
  ⟨[20,16],0x1014070280d,0x22fe0040020020002fd004002002000000000009002000000000000000000000000003000000000000000000000000000000000000,14⟩,
  ⟨[20,17],0x1014070280d,0x42fc2fb0040020022fa2f90040020020000002f8002000000000000000000000000003003000000000000000000000000000000000,15⟩,
  ⟨[20,18],0x1010070280d,0x42f72f60040022f52f42f30040020020002f22f10020000000000000000000002f0003000000000000000000000000000000000,16⟩,
  ⟨[20,19],0x9,0x0,17⟩,
  ⟨[20,20],0x9,0x0,18⟩,
  ⟨[21,5],0x501c0902c0d03c11,0x20000000000000030000000000000000000030030000000000000000000000030030020000000000000000000000000030030030000000000000000000000000000002ef0030030030000000000000000000000000000000002ee003003003003000000000000000000000000000000000000,3⟩]
def gateData8 : Array RowGate := #[
  ⟨[21,6],0x4018080280c03810,0x2000000000000000000000003002000000000000000000000000003003000000000000000000000000000000003003003000000000000000000000000000000000003003003003000000000000000000000000000000000000,4⟩,
  ⟨[21,7],0x4018080280c03810,0x3000000000000000000000003002000000000000000000000000009003000000000000000000000000000000003003003000000000000000000000000000000000000003003003000000000000000000000000000000000000,5⟩,
  ⟨[21,8],0x14070240b0340f,0x3000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000000003003000000000000000000000000000000000000,6⟩,
  ⟨[21,9],0x14070240b0340f,0x2000000000000000000003000000000000000000000000003003000000000000000000000000000009003000000000000000000000000000000000003000003000000000000000000000000000000000000,7⟩,
  ⟨[21,10],0x10060200a0300e,0x2000000000000000002000000000000000000000003000000000000000000000000000003000000000000000000000000000000000003000000000000000000000000000000000000000,8⟩,
  ⟨[21,11],0x10060200a0300e,0x9000000000009002000000000000009002000000000000000000009002000000000000000000000000003003000000000000000000000000000000003003000000000000000000000000000000000000,9⟩,
  ⟨[21,12],0x501c0902c0d,0x9000000000000009002000000000000000002002000000000000000000000003000000000000000000000000000000003000000000000000000000000000000000000,10⟩,
  ⟨[21,13],0x501c0902c0d,0x4009000000000004009002000000000000004002002000000000000000000009002000000000000000000000000000003003000000000000000000000000000000000,11⟩,
  ⟨[21,14],0x20180802c0e,0x20000040090020000000000040020020000000000000000090020000000000000000000000000002ed000003000000000000000000000000000000000,12⟩,
  ⟨[21,15],0xa,0x0,13⟩,
  ⟨[21,16],0xa,0x0,14⟩,
  ⟨[21,17],0xa,0x0,15⟩,
  ⟨[21,18],0x9,0x0,16⟩,
  ⟨[21,19],0x9,0x0,17⟩,
  ⟨[21,20],0x9,0x0,18⟩,
  ⟨[21,21],0x9,0x0,19⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,5],0x4018080280c03810,0x3000000000000000000000003002000000000000000000000000003003000000000000000000000000000000003003003000000000000000000000000000000000003003003003000000000000000000000000000000000000,3⟩,
  ⟨[22,6],0x14070240b0340f,0x2000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000003003003000000000000000000000000000000000000,4⟩,
  ⟨[22,7],0x14070240b0340f,0x3000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000003003003000000000000000000000000000000000000,5⟩,
  ⟨[22,8],0x14070240b0340f,0x2000000000000000000003000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000003003003000000000000000000000000000000000000,6⟩,
  ⟨[22,9],0x10060200a0300e,0x2000000000000000000000003000000000000000000000000000003000000000000000000000000000000000003003000000000000000000000000000000000000,7⟩,
  ⟨[22,10],0x501c0902c0d,0x2000000000000000000002000000000000000000000000003000000000000000000000000000000003000000000000000000000000000000000000,8⟩,
  ⟨[22,11],0xb,0x0,9⟩,
  ⟨[22,12],0xb,0x0,10⟩,
  ⟨[22,13],0xb,0x0,11⟩,
  ⟨[22,14],0xa,0x0,12⟩,
  ⟨[22,15],0xa,0x0,13⟩,
  ⟨[22,16],0xa,0x0,14⟩,
  ⟨[22,17],0x9,0x0,15⟩,
  ⟨[22,18],0x9,0x0,16⟩,
  ⟨[22,19],0x9,0x0,17⟩,
  ⟨[22,20],0x9,0x0,18⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,21],0x8,0x0,19⟩,
  ⟨[22,22],0x8,0x0,20⟩,
  ⟨[23,5],0x14070240b0340f,0x2000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000003003003000000000000000000000000000000000000,3⟩,
  ⟨[23,6],0x14070240b0340f,0x2000000000000000000000000003000000000000000000000000000000003003000000000000000000000000000000000003003003000000000000000000000000000000000000,4⟩,
  ⟨[23,7],0xc,0x0,5⟩,
  ⟨[23,8],0xc,0x0,6⟩,
  ⟨[23,9],0xc,0x0,7⟩,
  ⟨[23,10],0xb,0x0,8⟩,
  ⟨[23,11],0xb,0x0,9⟩,
  ⟨[23,12],0xb,0x0,10⟩,
  ⟨[23,13],0xa,0x0,11⟩,
  ⟨[23,14],0xa,0x0,12⟩,
  ⟨[23,15],0xa,0x0,13⟩,
  ⟨[23,16],0x9,0x0,14⟩,
  ⟨[23,17],0x9,0x0,15⟩,
  ⟨[23,18],0x9,0x0,16⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,19],0x9,0x0,17⟩,
  ⟨[23,20],0x8,0x0,18⟩,
  ⟨[23,21],0x8,0x0,19⟩,
  ⟨[23,22],0x8,0x0,20⟩,
  ⟨[23,23],0x7,0x0,21⟩,
  ⟨[24,5],0xd,0x3000000000000000000000000000000000000,3⟩,
  ⟨[24,6],0xc,0x0,4⟩,
  ⟨[24,7],0xc,0x0,5⟩,
  ⟨[24,8],0xc,0x0,6⟩,
  ⟨[24,9],0xb,0x0,7⟩,
  ⟨[24,10],0xb,0x0,8⟩,
  ⟨[24,11],0xb,0x0,9⟩,
  ⟨[24,12],0xa,0x0,10⟩,
  ⟨[24,13],0xa,0x0,11⟩,
  ⟨[24,14],0xa,0x0,12⟩,
  ⟨[24,15],0x9,0x0,13⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,16],0x9,0x0,14⟩,
  ⟨[24,17],0x9,0x0,15⟩,
  ⟨[24,18],0x9,0x0,16⟩,
  ⟨[24,19],0x8,0x0,17⟩,
  ⟨[24,20],0x8,0x0,18⟩,
  ⟨[24,21],0x8,0x0,19⟩,
  ⟨[24,22],0x7,0x0,20⟩,
  ⟨[24,23],0x7,0x0,21⟩,
  ⟨[24,24],0x7,0x0,22⟩,
  ⟨[25,4],0xd,0x3000000000000000000000000000000000000,2⟩,
  ⟨[25,5],0xc,0x0,3⟩,
  ⟨[25,6],0xc,0x0,4⟩,
  ⟨[25,7],0xc,0x0,5⟩,
  ⟨[25,8],0xb,0x0,6⟩,
  ⟨[25,9],0xb,0x0,7⟩,
  ⟨[25,10],0xb,0x0,8⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,11],0xa,0x0,9⟩,
  ⟨[25,12],0xa,0x0,10⟩,
  ⟨[25,13],0xa,0x0,11⟩,
  ⟨[25,14],0x9,0x0,12⟩,
  ⟨[25,15],0x9,0x0,13⟩,
  ⟨[25,16],0x9,0x0,14⟩,
  ⟨[25,17],0x9,0x0,15⟩,
  ⟨[25,18],0x8,0x0,16⟩,
  ⟨[25,19],0x8,0x0,17⟩,
  ⟨[25,20],0x8,0x0,18⟩,
  ⟨[25,21],0x7,0x0,19⟩,
  ⟨[25,22],0x7,0x0,20⟩,
  ⟨[25,23],0x7,0x0,21⟩,
  ⟨[26,4],0xc,0x0,2⟩,
  ⟨[26,5],0xc,0x0,3⟩,
  ⟨[26,6],0xc,0x0,4⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,7],0xb,0x0,5⟩,
  ⟨[26,8],0xb,0x0,6⟩,
  ⟨[26,9],0xb,0x0,7⟩,
  ⟨[26,10],0xa,0x0,8⟩,
  ⟨[26,11],0xa,0x0,9⟩,
  ⟨[26,12],0xa,0x0,10⟩,
  ⟨[26,13],0x9,0x0,11⟩,
  ⟨[26,14],0x9,0x0,12⟩,
  ⟨[26,15],0x9,0x0,13⟩,
  ⟨[26,16],0x9,0x0,14⟩,
  ⟨[26,17],0x8,0x0,15⟩,
  ⟨[26,18],0x8,0x0,16⟩,
  ⟨[26,19],0x8,0x0,17⟩,
  ⟨[26,20],0x7,0x0,18⟩,
  ⟨[27,4],0xc,0x0,2⟩,
  ⟨[27,5],0xc,0x0,3⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,6],0xb,0x0,4⟩,
  ⟨[27,7],0xb,0x0,5⟩,
  ⟨[27,8],0xb,0x0,6⟩,
  ⟨[27,9],0xa,0x0,7⟩,
  ⟨[27,10],0xa,0x0,8⟩,
  ⟨[27,11],0xa,0x0,9⟩,
  ⟨[27,12],0x9,0x0,10⟩,
  ⟨[27,13],0x9,0x0,11⟩,
  ⟨[27,14],0x9,0x0,12⟩,
  ⟨[27,15],0x9,0x0,13⟩,
  ⟨[27,16],0x8,0x0,14⟩,
  ⟨[27,17],0x8,0x0,15⟩,
  ⟨[28,4],0xc,0x0,2⟩,
  ⟨[28,5],0xb,0x0,3⟩,
  ⟨[28,6],0xb,0x0,4⟩,
  ⟨[28,7],0xb,0x0,5⟩]
def gateData16 : Array RowGate := #[
  ⟨[28,8],0xa,0x0,6⟩,
  ⟨[28,9],0xa,0x0,7⟩,
  ⟨[28,10],0xa,0x0,8⟩,
  ⟨[28,11],0x9,0x0,9⟩,
  ⟨[28,12],0x9,0x0,10⟩,
  ⟨[28,13],0x9,0x0,11⟩,
  ⟨[28,14],0x9,0x0,12⟩,
  ⟨[29,4],0xb,0x0,2⟩,
  ⟨[29,5],0xb,0x0,3⟩,
  ⟨[29,6],0xb,0x0,4⟩,
  ⟨[29,7],0xa,0x0,5⟩,
  ⟨[29,8],0xa,0x0,6⟩,
  ⟨[29,9],0xa,0x0,7⟩,
  ⟨[29,10],0x9,0x0,8⟩,
  ⟨[29,11],0x9,0x0,9⟩,
  ⟨[30,4],0xb,0x0,2⟩]
def gateData17 : Array RowGate := #[
  ⟨[30,5],0xb,0x0,3⟩,
  ⟨[30,6],0xa,0x0,4⟩,
  ⟨[30,7],0xa,0x0,5⟩,
  ⟨[30,8],0xa,0x0,6⟩,
  ⟨[31,4],0xb,0x0,2⟩,
  ⟨[31,5],0xa,0x0,3⟩,
  ⟨[10,10,10],0x404018080280d03c12,0x40040040020020040040020020020020040020020020020020020000040020020020000000000000000000040020020000000000000000000000000000000020020000000000000000000000000000000000000002ec000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[11,10,10],0x3014080280c03c11,0x40020020040020020020022eb0040020020020020020002ea004002002002000000000000000004009002002000000000000000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[11,11,9],0x403014080280d03c11,0x40040020020040020020020020af0040020020020020020000040020020020020000000000000002e9004002002000000000000000000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[11,11,10],0x2010070240c03810,0x40020040020020022e80040020020020020020040040020020020000000000002e7004002002002000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[11,11,11],0x100c060240b03810,0x40040020020040040020020020022e60040040020020020000000002e50040020020020000000000000000002e40020000000000000000000000000000000000002e3000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,10,10],0x2014070240c03811,0x40022e20040020020022e10020020020020020022e00020020020000000000000002df0090020020000000000000000000000000090020000000000000000000000000000000000002de000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,11,9],0x3014070280c03c11,0x2dd0040022dc0040020020022db0020020020020020022da0020020020020000000000000002d90020020000000000000000000000000002d82d70020000000000000000000000000000000000002d6000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,11,10],0x2010060240b03810,0x40040040040020020040020020020020020040040020020020000000000000040020020020000000000000000000002d50020020000000000000000000000000000000002d4000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,11,11],0x100c060200b03410,0x40040040020040040020020020020040040020020020000000002d30040020020020000000000000000000040090020000000000000000000000000000000b0003000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,9],0x2010070240b03811,0x40040040040040020040040020090020020020040020020020020020000000000040020020000000000000000000000000040020000000000000000000000000000000000000b0003000000000000000000000000000000000000000000000,35⟩]
def gateData18 : Array RowGate := #[
  ⟨[12,12,10],0x1010060200b03410,0x40040040040040040040040040020020040040020020020020000002d20040020020020000000000000000000040020020000000000000000000000000000002d1003000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,11],0x8050200a0340f,0x40040040040040040022d00040040040020020020002cf0040020020020000000000000002ce0040020020000000000000000000000000002cd003000000000000000000000000000000000000000,37⟩,
  ⟨[12,12,12],0x40401c090300e,0x42cc0040040042cb2ca0040040020020022c90040040020020000000000002c8004009002000000000000000000000000003003000000000000000000000000000000000000,38⟩,
  ⟨[13,10,10],0x2010060240b03810,0x40020040020020020040020020020020022c70040020020020000000000000040090020020000000000000000000002c6002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[13,11,9],0x2010070240c03810,0x40020040020020022c50040020020020020020040040020020020000000000002c40040020020020000000000000000000002c3002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,11,10],0x100c060200b03410,0x40040020022c20040020020020020040040020020020000000000af0040090020020000000000000000000020020000000000000000000000000000000002c1000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,11,11],0x8050200a0340f,0x40020040040020020022c00040040020020020000002bf0040040020020000000000000002be0040020000020000000000000000000000002bd000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,9],0x100c060240b03410,0x40040040020040040090020020022bc0040040020020020020000002bb0040020020020000000000000000000020000000000000000000000000000000000002ba000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,10],0xc050200a0340f,0x40040040040040040020020ae0040040090020020020002b90040020020020000000000000002b80020020000000000000000000000000000000ad000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,11],0x80401c0a0300f,0x2b70040040040040022b60040040040020020022b52b40040090020020000000000002b30020020000000000000000000000000002b209e000000000000000000000000000000000000000,37⟩,
  ⟨[13,12,12],0x4030180902c0e,0x2b12b00040042af2ae0040040020022ad2ac0040090020020000000002ab0090020000000000000000000000002aa003000000000000000000000000000000000000,38⟩,
  ⟨[13,13,8],0x1010060240b03410,0x40040040020020040040020020020022a90040040020020020000000002a80040020020020000000000000000000020000000000000000000000000000000000002a7000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,9],0xc050200a0340f,0x40040040040040090020020ae0040040020020020000002a60040020020020000000000000002a50020000000000000000000000000000000000ad000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,10],0x80401c090300f,0x7d0040040040040022a40040040090020020002a30040090020020000000000002a20020000000000000000000000000000002a1000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,11],0x4040180902c0e,0x2a029f00400400429e00400400400400229d29c00400900200200000000029b00200000000000000000000000000029a003000000000000000000000000000000000000,42⟩,
  ⟨[13,13,12],0x30140802c0e,0x299004004298004004004004297004004009002002000000296004009002000000000000000000000295003000000000000000000000000000000000000,43⟩]
def gateData19 : Array RowGate := #[
  ⟨[13,13,13],0x2014080280d,0x29400429329200400400429129028f004004002002000004009003002000000000000000000003003000000000000000000000000000000000,44⟩,
  ⟨[14,10,10],0x100c060200b03410,0x400400400228e00400400200200228d00200200200000000000028c00900200200000000000000000000028b0030000000000000000000000000000000000ac28a000000000000000000000000000000000000000000,31⟩,
  ⟨[14,11,9],0x1010060240b03410,0x42890040040022880040040020020022870040020020020000000000002860020020020000000000000000000002850020000000000000000000000000000000000ac000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,11,10],0xc050200a0340f,0x28400400428300400400200228200400200200200000000028100900200200000000000000000028000900200000000000000000000000000000027f000000000000000000000000000000000000000000,33⟩,
  ⟨[14,11,11],0x80501c0a0300e,0x400400400400400400200400400200200200000027e004004002002000000000000000004009002002000000000000000000000000003003000000000000000000000000000000000000,34⟩,
  ⟨[14,12,9],0xc050200a03410,0x27d00400400400400400200227c00400200900200200000027b00200200200000000000000000027a0090020000000000000000000000000000000ab088000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,10],0xc0501c090300f,0x4004004004004004004002004004004009002002000004002002002000000000000000004009002000000000000000000000000000279003000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,11],0x40180902c0e,0x4004004004004004004004002002278004004002002000000000000004009002000000000000000000000000277003000000000000000000000000000000000000,37⟩,
  ⟨[14,12,12],0x30140802c0d,0x276004004275004004004002274004004002002000000000273004009002000000000000000000000003003000000000000000000000000000000000,38⟩,
  ⟨[14,13,8],0x100c050200b03410,0xaa00400400200400400200200227200400200200200000000027127000200200200000000000000000026f0020020000000000000000000000000000000a9088000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,9],0xc0501c0a02c0e,0x400400400400400400400200400400200900200000026e004002002002000000000000000009002000000000000000000000000000003000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,10],0x8040180902c0e,0x26d00400400400400400400400400900200026c004004002002000000000000004002000000000000000000000000000000003000000000000000000000000000000000000,41⟩,
  ⟨[14,13,11],0x4030180902c0d,0xa800400400426b00400400400400426a269004004002002000000000268004002002000000000000000000000003003000000000000000000000000000000000,42⟩,
  ⟨[14,13,12],0x20140802c0d,0x2670042662650040040042642630040040020020000000a7262004009002000000000000000000261000003000000000000000000000000000000,43⟩,
  ⟨[14,13,13],0x2014070280d,0x2600a625f25e25d00400425c25b25a004002002000259004009003002000000000000000258003000003000000000000000000000000000,44⟩,
  ⟨[14,14,7],0x100c050200a03410,0xaa0040040020040040020020002570040020020020000000002562550020020000000000000000002540020000000000000000000000000000000000a9088000000000000000000000000000000000000000000,45⟩]
def gateData20 : Array RowGate := #[
  ⟨[14,14,8],0x100c050200a02c0d,0x4004004004004004004002002253004004002002002000000252004002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,9],0x8040180902c0e,0x4004004004004004004004002009002000251004002002000000000000000004002000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,10],0x4040180902c0d,0xa825000400400424f00400400400900224e24d00400400200200000000024c009002000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,11],0x30140802c0d,0x24b24a0042490040040040042480a7004004002002000000247004009002002000000000000000000246000000000000000000000000000000000000,49⟩,
  ⟨[14,14,12],0x2010070280d,0x2450a624424300400424224100400400200200024000400900300200000000000000023f003000000000000000000000000000000000,50⟩,
  ⟨[14,14,13],0x1010070280d,0x23e23d23c23b00423a239238237004002002236235004003003002000000000000234003003000003000000000000000000000000,51⟩,
  ⟨[14,14,14],0xc050200b,0x23323223123022f22e22d00422c009003003002000000000003003000003000000000000000000000,52⟩,
  ⟨[15,10,10],0x100c0501c0a0340f,0x400400400200400400200200200400200200200000000000400900200200000000000000000022b00900000000000000000000000000000000022a000000000000000000000000000000000000000000,31⟩,
  ⟨[15,11,9],0x100c050200b0340f,0x4004004002004004002002002004004002002002000000000229002009002002000000000000000000228002000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[15,11,10],0x80501c0a02c0e,0x4004227004004002002004004002002002000000226004009002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,11,11],0x40180902c0e,0x4004004002004004002002002000225004004002002000000000000004002002000000000000000000000000224003000000000000000000000000000000000000,34⟩,
  ⟨[15,12,9],0x80501c0a02c0e,0x4004004004004002002004004009002002000000223002009002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,10],0x8040180902c0e,0xa50042220040040020040040090020020002210020040020020000000000000040020000000000000000000000000000a4000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,11],0x30180902c0d,0x22000400421f21e00400400200221d21c00400900200200000000021b00400200000000000000000000000021a000000000000000000000000000000000000,37⟩,
  ⟨[15,12,12],0x14070240c,0x219218004004002217004009002002000000009002000000000000000000000003000000000000000000000000000000000,38⟩,
  ⟨[15,13,8],0x80501c0a02c0e,0x4002004004002002002004004002002002000000216002002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,39⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,13,9],0x8040180902c0e,0xa50040040040040020040040090020020002150020020020000000000000000040020000000000000000000000000000a4000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,10],0x30180802c0d,0x214004004213004004009002002212004009002002000000000211002000000000000000000000000000210000000000000000000000000000000000000,41⟩,
  ⟨[15,13,11],0x3014070240b,0x20f20e20d20c20b20a004004209004009002000000000002002000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[15,13,12],0x2010060240c,0x208004207004004004004004009002002000004009002000000000000000000003003000000000000000000000000000000,43⟩,
  ⟨[15,13,13],0x10060200b,0x206205004004204203004004002002009003002000000000000000003003000000000000000000000000000,44⟩,
  ⟨[15,14,7],0x80501c0a02c0e,0x4002004004002002002004004002002002000000202201004002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[15,14,8],0x80501c0902c0e,0x40040a30040040020020a2004004002002002000200002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,9],0x40180902c0d,0x1ff0040040041fe0040040090020021fd1fc0020020000000000000001fb002000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,10],0x3014070240b,0x1fa1f90041f80040040090021f7004009002000000000002000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[15,14,11],0x2010060240c,0x1f6004004004004004004004009002000000009002002000000000000000000003000000000000000000000000000000000,49⟩,
  ⟨[15,14,12],0x10060200b,0x1f51f40040041f3004004009002000009003002000000000000000003000000000000000000000000000000,50⟩,
  ⟨[15,14,13],0xc050200b,0x1f20a10041f11f0004004002004009003002000000000000003003003000000000000000000000000,51⟩,
  ⟨[15,14,14],0x8050200b,0x1ef06b1ee1ed1ec1eb0041ea004009003002000000000003003003003000000000000000000000,52⟩,
  ⟨[15,15,7],0x80501c0902c0e,0x40040a30040040020020a20040040020020020001e91e8004002002000000000000002000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[15,15,8],0x40180902c0d,0x1e70040040021e60040040020020021e51e40020020000000000000001e3002000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,9],0x3014070240b,0x1e20040041e10040040020021e0002002000000000000002000000000000000000000000000000000000000000000000000000000,55⟩]
def gateData22 : Array RowGate := #[
  ⟨[15,15,10],0x2010060240c,0x4004004004004002004004009000000000009002000000000000000000000003000000000000000000000000000000000,56⟩,
  ⟨[15,15,11],0x2010060200b,0x1df1de1dd0040040041dc004004009000000009002000000000000000000003000000000000000000000000000000,57⟩,
  ⟨[15,15,12],0xc050200b,0x1db0a10041da004004009000004009003000000000000000003003000000000000000000000000000,58⟩,
  ⟨[15,15,13],0xc050200b,0x1d91d81d71d61d51d40040041d3004009002000000000000003003003000000000000000000000000,59⟩,
  ⟨[15,15,14],0x40501c0a,0x1d21d11d01cf1ce09b004003003002000000000003003003000000000000000000000,60⟩,
  ⟨[15,15,15],0x40401c0a,0x1cd1cc1cb1ca1c91c8074009003002000000003003003000000000000000000000,61⟩,
  ⟨[16,10,10],0x804018080280c,0x4004004004002002002002002000000000002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[16,11,9],0x804018080280c,0x4004004004002002002002002000000000002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[16,11,10],0x804018080280c,0x4004004004004002004002002002000000009002002000000000000000003002000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[16,11,11],0x4018080280c,0x4004004004004004002002002000004004002002000000000000009003002000000000000000000000003000000000000000000000000000000000,34⟩,
  ⟨[16,12,9],0x804018080280c,0x4004004004004002004009002002000000009002002000000000000000002002000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[16,12,10],0x4018080280c,0x1c7004004004004004004002002000004004002002000000000000009002002000000000000000000000003000000000000000000000000000000000,36⟩,
  ⟨[16,12,11],0x3014070240b,0x1c60040041c5004004002002004004002002000000000009002000000000000000000000003000000000000000000000000000000,37⟩,
  ⟨[16,12,12],0x10060240c,0x1c4004004002004004002002000000004009002000000000000000000003000003000000000000000000000000000,38⟩,
  ⟨[16,13,8],0x804018080280c,0x4004004002002002004002002002000000002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,9],0x4018080280c,0x4004004004004004004002002000004002002000000000000000009002000000000000000000000000003000000000000000000000000000000000,40⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,13,10],0x3014070240b,0x1c3004004004004004002002004004002002000000000009002000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[16,13,11],0x10060240c,0x1c21c1004004004004002000000000004009002000000000000000000003000000000000000000000000000000000,42⟩,
  ⟨[16,13,12],0x10060200b,0x1c01bf1be0041bd004009002002000004003002000000000000000003000000000000000000000000000000,43⟩,
  ⟨[16,13,13],0x10060200b,0x1bc1bb1ba0a01b91b81b7004002002009003003002000000000000003003000000000000000000000000000,44⟩,
  ⟨[16,14,7],0x804018080280c,0x4004004002002002004002002002000000004002002000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[16,14,8],0x4018080280c,0x4004002002004004002002002000004002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,9],0x3014070240b,0x4004004004004004002002004002002000000000000002002000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[16,14,10],0x3014070240b,0x1b61b50041b40040040090021b3004004002000000000009002000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[16,14,11],0x10060200b,0x1b21b11b00041af004009002000000003003000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[16,14,12],0x8050200b,0x1ae1ad1ac004009002000009003003000000000000000003000000000000000000000000000000,50⟩,
  ⟨[16,14,13],0xc0501c0a,0x1ab09f0041aa1a9004004002009003003000000000000003003000000000000000000000000,51⟩,
  ⟨[16,14,14],0x40401c0a,0x7c1a81a71a6004004009003003000000000003003003000000000000000000000,52⟩,
  ⟨[16,15,7],0x4018080280c,0x40040020020040040020020020001a5004002002000000000000002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[16,15,8],0x3014070240b,0x4004002004004002002002004002002000000000000002000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[16,15,9],0x10060240c,0x4004002002004002002000000000004002000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[16,15,10],0x10060200b,0x1a40040040021a3004009002000000003002000000000000000000000000000000000000000000000000000,56⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,15,11],0x10060200b,0x1a21a11a00a019f19e004009002000009003002000000000000000003000000000000000000000000000000,57⟩,
  ⟨[16,15,12],0xc0501c0a,0x19d09f00419c004004009002009003002000000000000003000000000000000000000000000,58⟩,
  ⟨[16,15,13],0xc0501c0a,0x19b19a199198197196004004004009003002000000000003003000000000000000000000000,59⟩,
  ⟨[16,15,14],0x40401c0a,0x195194193192191004009003003000000000003003003000000000000000000000,60⟩,
  ⟨[16,15,15],0x40401c0a,0x19018f18e18d18c18b18a004009003000000003003003000000000000000000000,61⟩,
  ⟨[16,16,7],0x3014070240b,0x4004002004004002002002189004002002000000000002000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[16,16,8],0x3014070240b,0x188004004187004004002002186004002002000000000004002000000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[16,16,9],0x10060200b,0x185004004002184004002002000000004002000000000000000000000000000000000000000000000000000,64⟩,
  ⟨[16,16,10],0x10060200b,0x183182004004181180004009002000009003002000000000000000000000000000000000000000000000000,65⟩,
  ⟨[16,16,11],0xc0501c0a,0x17f00400417e004004002002009003000000000000000003000000000000000000000000000,66⟩,
  ⟨[16,16,12],0x40501c0a,0x17d17c17b17a004004004009003000000000000003000000000000000000000000000,67⟩,
  ⟨[16,16,13],0x40401c0a,0x7c179178177004176004009003000000000003003003000000000000000000000,68⟩,
  ⟨[16,16,14],0x40401c0a,0x17517417317217117000400900300000000016f003003000000000000000000000,69⟩,
  ⟨[16,16,15],0x301809,0x16e16d16c16b074004009000000003003003000000000000000000,70⟩,
  ⟨[16,16,16],0x201408,0x16a169168074004002000003003000000000000000000,71⟩,
  ⟨[17,10,10],0x4018080280c,0x4004002002004002002002000000009002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,31⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,11,9],0x4018080280c,0x4004002002004002002002000000009002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[17,11,10],0x4018080280c,0x167004004002004004002002002000004009002002000000000000009002000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[17,11,11],0x3014070240b,0x4004004004004002002002004009002002000000000003002000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[17,12,9],0x4018080280c,0x4004004002004009009002002000004009002000000000000000002002000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[17,12,10],0x3014070240b,0x166004004004004009002002004009002000000000000002002000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[17,12,11],0x10060240c,0x16500400400200400900200000000000900200000000000000000000009e003000000000000000000000000000000,37⟩,
  ⟨[17,12,12],0x10060200b,0x164004004004004004009002002000009002000000000000000000003003000000000000000000000000000,38⟩,
  ⟨[17,13,8],0x4018080280c,0x4004002002004004002002002000002004002000000000000000002000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[17,13,9],0x3014070240b,0x4004004004004009002002002009000000000000000002000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[17,13,10],0x10060240c,0x400400900200400900200000000000900200000000000000000000009d000000000000000000000000000000000,41⟩,
  ⟨[17,13,11],0x10060200b,0x163162004004004004009000000000009002000000000000000000003000000000000000000000000000000,42⟩,
  ⟨[17,13,12],0x10060200a,0x16116015f00415e004004009002000004009002000000000000000003000000000000000000000000000,43⟩,
  ⟨[17,13,13],0x40501c0a,0x9c15d15c004004002009003002000000000000003003000000000000000000000000,44⟩,
  ⟨[17,14,7],0x4018080280c,0x400400200200400400200200200015b004002002000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[17,14,8],0x3014070240b,0x4004002004004002002002002009000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[17,14,9],0x3014070240b,0x15a004004159004004002002158002002000000000000002002000000000000000000000000000000000000000000000000000000,47⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,14,10],0x10060200b,0x4004004002004004009000000000002000000000000000000000003000000000000000000000000000000,48⟩,
  ⟨[17,14,11],0x10060200a,0x157156155004154004004009000000009003000000000000000000003000000000000000000000000000,49⟩,
  ⟨[17,14,12],0x40501c0a,0x153152004004009000009003000000000000000000003000000000000000000000000,50⟩,
  ⟨[17,14,13],0x40501c0a,0x8715115014f004004004009003000000000000003003003000000000000000000000,51⟩,
  ⟨[17,14,14],0x40401c0a,0x14e14d14c14b06b14a004003003000000000003003003000000000000000000000,52⟩,
  ⟨[17,15,7],0x3014070240b,0x4004002004004002002002149004002002000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[17,15,8],0x3014070240b,0x148004004147004004002002146002002000000000000002000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[17,15,9],0x10060200b,0x4004004002004002002000000000002000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[17,15,10],0x10060200a,0x145004004004144004004002000000009002000000000000000000000000000000000000000000000000,56⟩,
  ⟨[17,15,11],0x10060200a,0x14314214109c09a140004004002000004009002000000000000000000003000000000000000000000000,57⟩,
  ⟨[17,15,12],0x40501c0a,0x8713f13e004004002004009002000000000000003000000000000000000000000000,58⟩,
  ⟨[17,15,13],0x40401c0a,0x6b13d13c13b00413a004003002000000000003003000000000000000000000000,59⟩,
  ⟨[17,15,14],0x40180a,0x13913813709b009003003000000000136003003000000000000000000000,60⟩,
  ⟨[17,15,15],0x401808,0x135134133132131004009003000000003000000000000000000000,61⟩,
  ⟨[17,16,7],0x3014070240b,0x13000400412f00400400200212e12d004002002000000002000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[17,16,8],0x3014070240b,0x7d00400412c00400400400212b004002002000000000004002000000000000000000000000000000000000000000000000000000,63⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,16,9],0x10060200a,0x9900400400412a004002002000000004002000000000000000000000000000000000000000000000000,64⟩,
  ⟨[17,16,10],0x40501c0a,0x4129004004002000009002000000000000000000000000000000000000000000000,65⟩,
  ⟨[17,16,11],0xc0501c0a,0x128127126125124004002002004009000000000000000003000000000000000000000000000,66⟩,
  ⟨[17,16,12],0x40401c0a,0x12312212112000409a004003000000000000003000000000000000000000000000,67⟩,
  ⟨[17,16,13],0x40401c0a,0x6b11f11e09807c11d11c00900300000000011b003003000000000000000000000,68⟩,
  ⟨[17,16,14],0x201408,0x11a097009003002000000003000000000000000000000,69⟩,
  ⟨[17,16,15],0x7,0x3000000000000000000,70⟩,
  ⟨[17,16,16],0x7,0x3000000000000000000,71⟩,
  ⟨[17,17,6],0x3014070240b,0x119118004117116004002002115114113004002002000002000000000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[17,17,7],0x3014070240b,0x7d004004112004004004002111110004004002002000002002000000000000000000000000000000000000000000000000000000,73⟩,
  ⟨[17,17,8],0x10060200a,0x9900400400410f004002002000000002000000000000000000000000000000000000000000000000000,74⟩,
  ⟨[17,17,9],0x40501c0a,0x410e004002002000004000000000000000000000000000000000000000000000000,75⟩,
  ⟨[17,17,10],0xc0501c0a,0x10d10c08710b10a004004002004002000000000000000000000000000000000000000000000,76⟩,
  ⟨[17,17,11],0x40401c0a,0x6b109108004002107004002000000000000003000000000000000000000000000,77⟩,
  ⟨[17,17,12],0x40401c0a,0x6b10610509807c104103009002000000000102003000000000000000000000000,78⟩,
  ⟨[17,17,13],0x401808,0x1011000ff0970fe004009002000000003000000000000000000000,79⟩]
def gateData28 : Array RowGate := #[
  ⟨[17,17,14],0x7,0x3000000000000000000,80⟩,
  ⟨[17,17,15],0x7,0x3000000000000000000,81⟩,
  ⟨[17,17,16],0x6,0x3000000000000000,82⟩,
  ⟨[17,17,17],0x6,0x3000000000000000,83⟩,
  ⟨[18,10,10],0x4018080280c,0xfd0040040020fc002002002000000009002002000000000000000003002000000000000000000000000003000000000000000000000000000000000,31⟩,
  ⟨[18,11,9],0x4018080280c,0xfb004004002004002002002000000009002002000000000000000009002000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[18,11,10],0x3014070240b,0x4004004004002002002000009002002000000000000003002000000000000000000000003000000000000000000000000000000,33⟩,
  ⟨[18,11,11],0x3014070240b,0x4004004004004002002002004004002002000000000009003002000000000000000000000003000000000000000000000000000,34⟩,
  ⟨[18,12,9],0x3014070240b,0x4004004004009002002000009002000000000000000003002000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[18,12,10],0x3014070240b,0xfa004004004004004002002004004002000000000000009003000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[18,12,11],0x10060200a,0xf9004004002004004002000000000009002000000000000000000000000000000000000000000000000,37⟩,
  ⟨[18,12,12],0x10060200a,0xf80f70040040f6004009002002000004003002000000000000000003000000000000000000000000000,38⟩,
  ⟨[18,13,8],0x3014070240b,0x4002002004002002002000004002000000000000000002000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[18,13,9],0x3014070240b,0x4004004004004004002002004004002000000000000009002000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[18,13,10],0x10060200a,0x4004009002004004002000000000009000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[18,13,11],0x10060200a,0xf50f40f30040f2004009002000000004003000000000000000000000000000000000000000000000000,42⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,13,12],0x40501c0a,0xf10f0004009002000009003002000000000000003000000000000000000000000000,43⟩,
  ⟨[18,13,13],0x40501c0a,0x960ef0ee004004002009003003000000000000003003000000000000000000000000,44⟩,
  ⟨[18,14,7],0x3014070240b,0x4002002004002002002000004002002000000000000002000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[18,14,8],0x3014070240b,0x4004002004004002002002004004002000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[18,14,9],0x10060200a,0x4004002002004002002000000000009000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[18,14,10],0x10060200a,0xed0040040020ec004009002000000002000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[18,14,11],0x10060200a,0xeb0ea0e90e80e70e6004009002000009003000000000000000000003000000000000000000000000000,49⟩,
  ⟨[18,14,12],0x40501c0a,0xe50e4004004009002009003000000000000000003003000000000000000000000000,50⟩,
  ⟨[18,14,13],0x8,0x3000000000000000000000,51⟩,
  ⟨[18,14,14],0x7,0x0,52⟩,
  ⟨[18,15,7],0x3014070240b,0x40040020040040020020020e3004002002000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[18,15,8],0x10060200a,0x4004002002004002002000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[18,15,9],0x10060200a,0xe20040040020e1004002002000000002000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[18,15,10],0x40501c0a,0x40e0004002002000002000000000000000000000000000000000000000000000000,56⟩,
  ⟨[18,15,11],0x40501c0a,0x960df004004002002009002000000000000000003003000000000000000000000000,57⟩,
  ⟨[18,15,12],0x8,0x0,58⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,15,13],0x7,0x0,59⟩,
  ⟨[18,15,14],0x7,0x3000000000000000000,60⟩,
  ⟨[18,15,15],0x7,0x3000000000000000000,61⟩,
  ⟨[18,16,7],0x10060200a,0x40040020020de004002002000000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[18,16,8],0x10060200a,0xdd0040040020dc004002002000000002000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[18,16,9],0x10060200a,0x950940040040db0930040020020000da002000000000000000000000000000000000000000000000000,64⟩,
  ⟨[18,16,10],0x40501c0a,0x40d9004004002002009002000000000000000003000000000000000000000000000,65⟩,
  ⟨[18,16,11],0x8,0x0,66⟩,
  ⟨[18,16,12],0x7,0x0,67⟩,
  ⟨[18,16,13],0x7,0x0,68⟩,
  ⟨[18,16,14],0x7,0x3000000000000000000,69⟩,
  ⟨[18,16,15],0x7,0x3000000000000000000,70⟩,
  ⟨[18,16,16],0x6,0x0,71⟩,
  ⟨[18,17,6],0x10060200a,0xd80040020020d70d6004002002000000000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[18,17,7],0x10060200a,0xd50040040020d40d3004002002000002000000000000000000000000000000000000000000000000000,73⟩,
  ⟨[18,17,8],0x10060200a,0x950940040040d2093004002002000002000000000000000000000000000000000000000000000000000,74⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,17,9],0x40501c0a,0x40d1004004002002004000000000000000000000000000000000000000000000000,75⟩,
  ⟨[18,17,10],0x8,0x0,76⟩,
  ⟨[18,17,11],0x7,0x0,77⟩,
  ⟨[18,17,12],0x7,0x0,78⟩,
  ⟨[18,17,13],0x7,0x0,79⟩,
  ⟨[18,17,14],0x7,0x3000000000000000000,80⟩,
  ⟨[18,17,15],0x6,0x0,81⟩,
  ⟨[18,17,16],0x6,0x3000000000000000,82⟩,
  ⟨[18,17,17],0x6,0x3000000000000000,83⟩,
  ⟨[18,18,6],0x10060200a,0xd00cf0040020ce0cd0cc004002002002000000000000000000000000000000000000000000000000000,84⟩,
  ⟨[18,18,7],0x10060200a,0xcb0ca0c90040c80c70c60c5004002002000000000000000000000000000000000000000000000000000,85⟩,
  ⟨[18,18,8],0x40501c0a,0x40c40c3004004002002000000000000000000000000000000000000000000000000,86⟩,
  ⟨[18,18,9],0x8,0x0,87⟩,
  ⟨[18,18,10],0x7,0x0,88⟩,
  ⟨[18,18,11],0x7,0x0,89⟩,
  ⟨[18,18,12],0x7,0x0,90⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,18,13],0x7,0x0,91⟩,
  ⟨[18,18,14],0x6,0x0,92⟩,
  ⟨[18,18,15],0x6,0x0,93⟩,
  ⟨[18,18,16],0x6,0x3000000000000000,94⟩,
  ⟨[18,18,17],0x6,0x3000000000000000,95⟩,
  ⟨[18,18,18],0x5,0x3000000000000,96⟩,
  ⟨[19,10,10],0x3014070240b,0x4004002009002002002000002002000000000000000002000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[19,11,9],0x3014070240b,0x4004002009002002002000002002000000000000000002000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[19,11,10],0x10060200a,0x4002002002002002000000000000002000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[19,11,11],0x10060200a,0x4004002002004002002000000000003002000000000000000000003000000000000000000000000000,34⟩,
  ⟨[19,12,9],0x10060200a,0x9009002000002000000000000000002000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[19,12,10],0x10060200a,0x4004009002004002000000000000003000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[19,12,11],0x9,0x0,37⟩,
  ⟨[19,12,12],0x8,0x0,38⟩,
  ⟨[19,13,8],0x10060200a,0x4002002002002000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[19,13,9],0x10060200a,0x4004002002004002000000000000002000000000000000000000000000000000000000000000000000,40⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,13,10],0x9,0x0,41⟩,
  ⟨[19,13,11],0x8,0x0,42⟩,
  ⟨[19,13,12],0x8,0x0,43⟩,
  ⟨[19,13,13],0x8,0x0,44⟩,
  ⟨[19,14,7],0x10060200a,0x4002002002002002000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[19,14,8],0x10060200a,0x4004002002004002000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[19,14,9],0x9,0x0,47⟩,
  ⟨[19,14,10],0x8,0x0,48⟩,
  ⟨[19,14,11],0x8,0x0,49⟩,
  ⟨[19,14,12],0x8,0x0,50⟩,
  ⟨[19,14,13],0x7,0x0,51⟩,
  ⟨[19,14,14],0x7,0x0,52⟩,
  ⟨[19,15,7],0x10060200a,0x40040020020c2002002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[19,15,8],0x9,0x0,54⟩,
  ⟨[19,15,9],0x8,0x0,55⟩,
  ⟨[19,15,10],0x8,0x0,56⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,15,11],0x8,0x0,57⟩,
  ⟨[19,15,12],0x7,0x0,58⟩,
  ⟨[19,15,13],0x7,0x0,59⟩,
  ⟨[19,15,14],0x7,0x3000000000000000000,60⟩,
  ⟨[19,15,15],0x7,0x3000000000000000000,61⟩,
  ⟨[19,16,7],0x9,0x0,62⟩,
  ⟨[19,16,8],0x8,0x0,63⟩,
  ⟨[19,16,9],0x8,0x0,64⟩,
  ⟨[19,16,10],0x8,0x0,65⟩,
  ⟨[19,16,11],0x7,0x0,66⟩,
  ⟨[19,16,12],0x7,0x0,67⟩,
  ⟨[19,16,13],0x7,0x0,68⟩,
  ⟨[19,16,14],0x7,0x3000000000000000000,69⟩,
  ⟨[19,16,15],0x6,0x0,70⟩,
  ⟨[19,16,16],0x6,0x3000000000000000,71⟩,
  ⟨[19,17,6],0x9,0x0,72⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,17,7],0x8,0x0,73⟩,
  ⟨[19,17,8],0x8,0x0,74⟩,
  ⟨[19,17,9],0x8,0x0,75⟩,
  ⟨[19,17,10],0x7,0x0,76⟩,
  ⟨[19,17,11],0x7,0x0,77⟩,
  ⟨[19,17,12],0x7,0x0,78⟩,
  ⟨[19,17,13],0x7,0x0,79⟩,
  ⟨[19,17,14],0x6,0x0,80⟩,
  ⟨[19,17,15],0x6,0x3000000000000000,81⟩,
  ⟨[19,17,16],0x6,0x3000000000000000,82⟩,
  ⟨[19,17,17],0x6,0x3000000000000000,83⟩,
  ⟨[19,18,6],0x8,0x0,84⟩,
  ⟨[19,18,7],0x8,0x0,85⟩,
  ⟨[19,18,8],0x8,0x0,86⟩,
  ⟨[19,18,9],0x7,0x0,87⟩,
  ⟨[19,18,10],0x7,0x0,88⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,18,11],0x7,0x0,89⟩,
  ⟨[19,18,12],0x7,0x0,90⟩,
  ⟨[19,18,13],0x6,0x0,91⟩,
  ⟨[19,18,14],0x6,0x3000000000000000,92⟩,
  ⟨[19,18,15],0x6,0x0,93⟩,
  ⟨[19,18,16],0x6,0x3000000000000000,94⟩,
  ⟨[19,18,17],0x5,0x0,95⟩,
  ⟨[19,18,18],0x5,0x3000000000000,96⟩,
  ⟨[19,19,6],0x8,0x0,97⟩,
  ⟨[19,19,7],0x8,0x0,98⟩,
  ⟨[19,19,8],0x7,0x0,99⟩,
  ⟨[19,19,9],0x7,0x0,100⟩,
  ⟨[19,19,10],0x7,0x0,101⟩,
  ⟨[19,19,11],0x7,0x0,102⟩,
  ⟨[19,19,12],0x6,0x0,103⟩,
  ⟨[19,19,13],0x6,0x0,104⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,19,14],0x6,0x0,105⟩,
  ⟨[19,19,15],0x6,0x3000000000000000,106⟩,
  ⟨[19,19,16],0x5,0x0,107⟩,
  ⟨[19,19,17],0x5,0x3000000000000,108⟩,
  ⟨[19,19,18],0x5,0x3000000000000,109⟩,
  ⟨[19,19,19],0x5,0x3003000000000,110⟩,
  ⟨[20,10,10],0x9,0x0,31⟩,
  ⟨[20,11,9],0x9,0x0,32⟩,
  ⟨[20,11,10],0x9,0x0,33⟩,
  ⟨[20,11,11],0x9,0x0,34⟩,
  ⟨[20,12,9],0x9,0x0,35⟩,
  ⟨[20,12,10],0x9,0x0,36⟩,
  ⟨[20,12,11],0x8,0x0,37⟩,
  ⟨[20,12,12],0x8,0x0,38⟩,
  ⟨[20,13,8],0x9,0x0,39⟩,
  ⟨[20,13,9],0x9,0x0,40⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,13,10],0x8,0x0,41⟩,
  ⟨[20,13,11],0x8,0x0,42⟩,
  ⟨[20,13,12],0x8,0x0,43⟩,
  ⟨[20,13,13],0x7,0x0,44⟩,
  ⟨[20,14,7],0x9,0x0,45⟩,
  ⟨[20,14,8],0x9,0x0,46⟩,
  ⟨[20,14,9],0x8,0x0,47⟩,
  ⟨[20,14,10],0x8,0x0,48⟩,
  ⟨[20,14,11],0x8,0x0,49⟩,
  ⟨[20,14,12],0x7,0x0,50⟩,
  ⟨[20,14,13],0x7,0x0,51⟩,
  ⟨[20,14,14],0x7,0x0,52⟩,
  ⟨[20,15,7],0x9,0x0,53⟩,
  ⟨[20,15,8],0x8,0x0,54⟩,
  ⟨[20,15,9],0x8,0x0,55⟩,
  ⟨[20,15,10],0x8,0x0,56⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,15,11],0x7,0x0,57⟩,
  ⟨[20,15,12],0x7,0x0,58⟩,
  ⟨[20,15,13],0x7,0x0,59⟩,
  ⟨[20,15,14],0x7,0x3000000000000000000,60⟩,
  ⟨[20,15,15],0x6,0x0,61⟩,
  ⟨[20,16,7],0x8,0x0,62⟩,
  ⟨[20,16,8],0x8,0x0,63⟩,
  ⟨[20,16,9],0x8,0x0,64⟩,
  ⟨[20,16,10],0x7,0x0,65⟩,
  ⟨[20,16,11],0x7,0x0,66⟩,
  ⟨[20,16,12],0x7,0x0,67⟩,
  ⟨[20,16,13],0x7,0x0,68⟩,
  ⟨[20,16,14],0x6,0x0,69⟩,
  ⟨[20,16,15],0x6,0x0,70⟩,
  ⟨[20,16,16],0x6,0x3000000000000000,71⟩,
  ⟨[20,17,6],0x8,0x0,72⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,17,7],0x8,0x0,73⟩,
  ⟨[20,17,8],0x8,0x0,74⟩,
  ⟨[20,17,9],0x7,0x0,75⟩,
  ⟨[20,17,10],0x7,0x0,76⟩,
  ⟨[20,17,11],0x7,0x0,77⟩,
  ⟨[20,17,12],0x7,0x0,78⟩,
  ⟨[20,17,13],0x6,0x0,79⟩,
  ⟨[20,17,14],0x6,0x0,80⟩,
  ⟨[20,17,15],0x6,0x3000000000000000,81⟩,
  ⟨[20,17,16],0x6,0x3000000000000000,82⟩,
  ⟨[20,17,17],0x5,0x3000000000000,83⟩,
  ⟨[20,18,6],0x8,0x0,84⟩,
  ⟨[20,18,7],0x8,0x0,85⟩,
  ⟨[20,18,8],0x7,0x0,86⟩,
  ⟨[20,18,9],0x7,0x0,87⟩,
  ⟨[20,18,10],0x7,0x0,88⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,18,11],0x7,0x0,89⟩,
  ⟨[20,18,12],0x6,0x0,90⟩,
  ⟨[20,18,13],0x6,0x0,91⟩,
  ⟨[20,18,14],0x6,0x3000000000000000,92⟩,
  ⟨[20,18,15],0x6,0x3000000000000000,93⟩,
  ⟨[20,18,16],0x5,0x3000000000000,94⟩,
  ⟨[20,18,17],0x5,0x0,95⟩,
  ⟨[20,18,18],0x5,0x3000000000000,96⟩,
  ⟨[20,19,6],0x8,0x0,97⟩,
  ⟨[20,19,7],0x7,0x0,98⟩,
  ⟨[20,19,8],0x7,0x0,99⟩,
  ⟨[20,19,9],0x7,0x0,100⟩,
  ⟨[20,19,10],0x7,0x0,101⟩,
  ⟨[20,19,11],0x6,0x0,102⟩,
  ⟨[20,19,12],0x6,0x0,103⟩,
  ⟨[20,19,13],0x6,0x0,104⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,19,14],0x6,0x3000000000000000,105⟩,
  ⟨[20,19,15],0x5,0x0,106⟩,
  ⟨[20,19,16],0x5,0x0,107⟩,
  ⟨[20,19,17],0x5,0x3000000000000,108⟩,
  ⟨[20,19,18],0x5,0x3000000000000,109⟩,
  ⟨[20,19,19],0x5,0x3003000000000,110⟩,
  ⟨[20,20,5],0x8,0x0,111⟩,
  ⟨[20,20,6],0x7,0x0,112⟩,
  ⟨[20,20,7],0x7,0x0,113⟩,
  ⟨[20,20,8],0x7,0x0,114⟩,
  ⟨[20,20,9],0x7,0x0,115⟩,
  ⟨[20,20,10],0x6,0x0,116⟩,
  ⟨[20,20,11],0x6,0x0,117⟩,
  ⟨[20,20,12],0x6,0x0,118⟩,
  ⟨[20,20,13],0x6,0x0,119⟩,
  ⟨[20,20,14],0x5,0x0,120⟩]
def gateData43 : Array RowGate := #[
  ⟨[20,20,15],0x5,0x0,121⟩,
  ⟨[20,20,16],0x5,0x3000000000000,122⟩,
  ⟨[20,20,17],0x5,0x3000000000000,123⟩,
  ⟨[20,20,18],0x5,0x3003000000000,124⟩,
  ⟨[21,10,10],0x9,0x0,31⟩,
  ⟨[21,11,9],0x9,0x0,32⟩,
  ⟨[21,11,10],0x9,0x0,33⟩,
  ⟨[21,11,11],0x8,0x0,34⟩,
  ⟨[21,12,9],0x9,0x0,35⟩,
  ⟨[21,12,10],0x8,0x0,36⟩,
  ⟨[21,12,11],0x8,0x0,37⟩,
  ⟨[21,12,12],0x8,0x0,38⟩,
  ⟨[21,13,8],0x9,0x0,39⟩,
  ⟨[21,13,9],0x8,0x0,40⟩,
  ⟨[21,13,10],0x8,0x0,41⟩,
  ⟨[21,13,11],0x8,0x0,42⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,13,12],0x7,0x0,43⟩,
  ⟨[21,13,13],0x7,0x0,44⟩,
  ⟨[21,14,7],0x9,0x0,45⟩,
  ⟨[21,14,8],0x8,0x0,46⟩,
  ⟨[21,14,9],0x8,0x0,47⟩,
  ⟨[21,14,10],0x8,0x0,48⟩,
  ⟨[21,14,11],0x7,0x0,49⟩,
  ⟨[21,14,12],0x7,0x0,50⟩,
  ⟨[21,14,13],0x7,0x0,51⟩,
  ⟨[21,14,14],0x7,0x3000000000000000000,52⟩,
  ⟨[21,15,7],0x8,0x0,53⟩,
  ⟨[21,15,8],0x8,0x0,54⟩,
  ⟨[21,15,9],0x8,0x0,55⟩,
  ⟨[21,15,10],0x7,0x0,56⟩,
  ⟨[21,15,11],0x7,0x0,57⟩,
  ⟨[21,15,12],0x7,0x0,58⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,15,13],0x7,0x0,59⟩,
  ⟨[21,15,14],0x6,0x0,60⟩,
  ⟨[21,15,15],0x6,0x3000000000000000,61⟩,
  ⟨[21,16,7],0x8,0x0,62⟩,
  ⟨[21,16,8],0x8,0x0,63⟩,
  ⟨[21,16,9],0x7,0x0,64⟩,
  ⟨[21,16,10],0x7,0x0,65⟩,
  ⟨[21,16,11],0x7,0x0,66⟩,
  ⟨[21,16,12],0x7,0x0,67⟩,
  ⟨[21,16,13],0x6,0x0,68⟩,
  ⟨[21,16,14],0x6,0x0,69⟩,
  ⟨[21,16,15],0x6,0x0,70⟩,
  ⟨[21,16,16],0x6,0x3000000000000000,71⟩,
  ⟨[21,17,6],0x8,0x0,72⟩,
  ⟨[21,17,7],0x8,0x0,73⟩,
  ⟨[21,17,8],0x7,0x0,74⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,17,9],0x7,0x0,75⟩,
  ⟨[21,17,10],0x7,0x0,76⟩,
  ⟨[21,17,11],0x7,0x0,77⟩,
  ⟨[21,17,12],0x6,0x0,78⟩,
  ⟨[21,17,13],0x6,0x0,79⟩,
  ⟨[21,17,14],0x6,0x0,80⟩,
  ⟨[21,17,15],0x6,0x3000000000000000,81⟩,
  ⟨[21,17,16],0x5,0x0,82⟩,
  ⟨[21,17,17],0x5,0x3000000000000,83⟩,
  ⟨[21,18,6],0x8,0x0,84⟩,
  ⟨[21,18,7],0x7,0x0,85⟩,
  ⟨[21,18,8],0x7,0x0,86⟩,
  ⟨[21,18,9],0x7,0x0,87⟩,
  ⟨[21,18,10],0x7,0x0,88⟩,
  ⟨[21,18,11],0x6,0x0,89⟩,
  ⟨[21,18,12],0x6,0x0,90⟩]
def gateData47 : Array RowGate := #[
  ⟨[21,18,13],0x6,0x0,91⟩,
  ⟨[21,18,14],0x6,0x3000000000000000,92⟩,
  ⟨[21,18,15],0x5,0x0,93⟩,
  ⟨[21,18,16],0x5,0x3000000000000,94⟩,
  ⟨[21,18,17],0x5,0x3000000000000,95⟩,
  ⟨[21,19,6],0x7,0x0,97⟩,
  ⟨[21,19,7],0x7,0x0,98⟩,
  ⟨[21,19,8],0x7,0x0,99⟩,
  ⟨[21,19,9],0x7,0x0,100⟩,
  ⟨[21,19,10],0x6,0x0,101⟩,
  ⟨[21,19,11],0x6,0x0,102⟩,
  ⟨[21,19,12],0x6,0x0,103⟩,
  ⟨[21,19,13],0x6,0x0,104⟩,
  ⟨[21,19,14],0x5,0x0,105⟩,
  ⟨[21,19,15],0x5,0x0,106⟩,
  ⟨[21,19,16],0x5,0x3000000000000,107⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,20,5],0x7,0x0,111⟩,
  ⟨[21,20,6],0x7,0x0,112⟩,
  ⟨[21,20,7],0x7,0x0,113⟩,
  ⟨[21,20,8],0x7,0x0,114⟩,
  ⟨[21,20,9],0x6,0x0,115⟩,
  ⟨[21,20,10],0x6,0x0,116⟩,
  ⟨[21,20,11],0x6,0x0,117⟩,
  ⟨[21,20,12],0x6,0x0,118⟩,
  ⟨[21,20,13],0x5,0x0,119⟩,
  ⟨[21,20,14],0x5,0x0,120⟩,
  ⟨[21,20,15],0x5,0x3000000000000,121⟩,
  ⟨[21,21,5],0x7,0x0,127⟩,
  ⟨[21,21,6],0x7,0x0,128⟩,
  ⟨[21,21,7],0x7,0x0,129⟩,
  ⟨[21,21,8],0x6,0x0,130⟩,
  ⟨[21,21,9],0x6,0x0,131⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,21,10],0x6,0x0,132⟩,
  ⟨[21,21,11],0x6,0x0,133⟩,
  ⟨[21,21,12],0x5,0x0,134⟩,
  ⟨[21,21,13],0x5,0x0,135⟩,
  ⟨[21,21,14],0x5,0x3000000000000,136⟩,
  ⟨[22,10,10],0x9,0x0,31⟩,
  ⟨[22,11,9],0x9,0x0,32⟩,
  ⟨[22,11,10],0x8,0x0,33⟩,
  ⟨[22,11,11],0x8,0x0,34⟩,
  ⟨[22,12,9],0x8,0x0,35⟩,
  ⟨[22,12,10],0x8,0x0,36⟩,
  ⟨[22,12,11],0x8,0x0,37⟩,
  ⟨[22,12,12],0x7,0x0,38⟩,
  ⟨[22,13,8],0x8,0x0,39⟩,
  ⟨[22,13,9],0x8,0x0,40⟩,
  ⟨[22,13,10],0x8,0x0,41⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,13,11],0x7,0x0,42⟩,
  ⟨[22,13,12],0x7,0x0,43⟩,
  ⟨[22,13,13],0x7,0x0,44⟩,
  ⟨[22,14,7],0x8,0x0,45⟩,
  ⟨[22,14,8],0x8,0x0,46⟩,
  ⟨[22,14,9],0x8,0x0,47⟩,
  ⟨[22,14,10],0x7,0x0,48⟩,
  ⟨[22,14,11],0x7,0x0,49⟩,
  ⟨[22,14,12],0x7,0x0,50⟩,
  ⟨[22,14,13],0x7,0x0,51⟩,
  ⟨[22,14,14],0x6,0x0,52⟩,
  ⟨[22,15,7],0x8,0x0,53⟩,
  ⟨[22,15,8],0x8,0x0,54⟩,
  ⟨[22,15,9],0x7,0x0,55⟩,
  ⟨[22,15,10],0x7,0x0,56⟩,
  ⟨[22,15,11],0x7,0x0,57⟩]
def gateData51 : Array RowGate := #[
  ⟨[22,15,12],0x7,0x0,58⟩,
  ⟨[22,15,13],0x6,0x0,59⟩,
  ⟨[22,15,14],0x6,0x0,60⟩,
  ⟨[22,15,15],0x6,0x3000000000000000,61⟩,
  ⟨[22,16,7],0x8,0x0,62⟩,
  ⟨[22,16,8],0x7,0x0,63⟩,
  ⟨[22,16,9],0x7,0x0,64⟩,
  ⟨[22,16,10],0x7,0x0,65⟩,
  ⟨[22,16,11],0x7,0x0,66⟩,
  ⟨[22,16,12],0x6,0x0,67⟩,
  ⟨[22,16,13],0x6,0x0,68⟩,
  ⟨[22,16,14],0x6,0x0,69⟩,
  ⟨[22,16,15],0x6,0x0,70⟩,
  ⟨[22,16,16],0x5,0x0,71⟩,
  ⟨[22,17,6],0x8,0x0,72⟩,
  ⟨[22,17,7],0x7,0x0,73⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,17,8],0x7,0x0,74⟩,
  ⟨[22,17,9],0x7,0x0,75⟩,
  ⟨[22,17,10],0x7,0x0,76⟩,
  ⟨[22,17,11],0x6,0x0,77⟩,
  ⟨[22,17,12],0x6,0x0,78⟩,
  ⟨[22,17,13],0x6,0x0,79⟩,
  ⟨[22,17,14],0x6,0x0,80⟩,
  ⟨[22,17,15],0x5,0x0,81⟩,
  ⟨[22,18,6],0x7,0x0,84⟩,
  ⟨[22,18,7],0x7,0x0,85⟩,
  ⟨[22,18,8],0x7,0x0,86⟩,
  ⟨[22,18,9],0x7,0x0,87⟩,
  ⟨[22,18,10],0x6,0x0,88⟩,
  ⟨[22,18,11],0x6,0x0,89⟩,
  ⟨[22,18,12],0x6,0x0,90⟩,
  ⟨[22,18,13],0x6,0x0,91⟩]
def gateData53 : Array RowGate := #[
  ⟨[22,18,14],0x5,0x0,92⟩,
  ⟨[22,19,6],0x7,0x0,97⟩,
  ⟨[22,19,7],0x7,0x0,98⟩,
  ⟨[22,19,8],0x7,0x0,99⟩,
  ⟨[22,19,9],0x6,0x0,100⟩,
  ⟨[22,19,10],0x6,0x0,101⟩,
  ⟨[22,19,11],0x6,0x0,102⟩,
  ⟨[22,19,12],0x6,0x0,103⟩,
  ⟨[22,19,13],0x5,0x0,104⟩,
  ⟨[22,20,5],0x7,0x0,111⟩,
  ⟨[22,20,6],0x7,0x0,112⟩,
  ⟨[22,20,7],0x7,0x0,113⟩,
  ⟨[22,20,8],0x6,0x0,114⟩,
  ⟨[22,20,9],0x6,0x0,115⟩,
  ⟨[22,20,10],0x6,0x0,116⟩,
  ⟨[22,20,11],0x6,0x0,117⟩]
def gateData54 : Array RowGate := #[
  ⟨[22,20,12],0x5,0x0,118⟩,
  ⟨[22,21,5],0x7,0x0,127⟩,
  ⟨[22,21,6],0x7,0x0,128⟩,
  ⟨[22,21,7],0x6,0x0,129⟩,
  ⟨[22,21,8],0x6,0x0,130⟩,
  ⟨[22,21,9],0x6,0x0,131⟩,
  ⟨[22,21,10],0x6,0x0,132⟩,
  ⟨[22,21,11],0x5,0x0,133⟩,
  ⟨[22,22,5],0x7,0x0,144⟩,
  ⟨[22,22,6],0x6,0x0,145⟩,
  ⟨[22,22,7],0x6,0x0,146⟩,
  ⟨[22,22,8],0x6,0x0,147⟩,
  ⟨[22,22,9],0x6,0x0,148⟩,
  ⟨[22,22,10],0x5,0x0,149⟩,
  ⟨[23,10,10],0x8,0x0,31⟩,
  ⟨[23,11,9],0x8,0x0,32⟩]
def gateData55 : Array RowGate := #[
  ⟨[23,11,10],0x8,0x0,33⟩,
  ⟨[23,11,11],0x8,0x0,34⟩,
  ⟨[23,12,9],0x8,0x0,35⟩,
  ⟨[23,12,10],0x8,0x0,36⟩,
  ⟨[23,12,11],0x7,0x0,37⟩,
  ⟨[23,12,12],0x7,0x0,38⟩,
  ⟨[23,13,8],0x8,0x0,39⟩,
  ⟨[23,13,9],0x8,0x0,40⟩,
  ⟨[23,13,10],0x7,0x0,41⟩,
  ⟨[23,13,11],0x7,0x0,42⟩,
  ⟨[23,13,12],0x7,0x0,43⟩,
  ⟨[23,13,13],0x7,0x0,44⟩,
  ⟨[23,14,7],0x8,0x0,45⟩,
  ⟨[23,14,8],0x8,0x0,46⟩,
  ⟨[23,14,9],0x7,0x0,47⟩,
  ⟨[23,14,10],0x7,0x0,48⟩]
def gateData56 : Array RowGate := #[
  ⟨[23,14,11],0x7,0x0,49⟩,
  ⟨[23,14,12],0x7,0x0,50⟩,
  ⟨[23,14,13],0x6,0x0,51⟩,
  ⟨[23,14,14],0x6,0x0,52⟩,
  ⟨[23,15,7],0x8,0x0,53⟩,
  ⟨[23,15,8],0x7,0x0,54⟩,
  ⟨[23,15,9],0x7,0x0,55⟩,
  ⟨[23,15,10],0x7,0x0,56⟩,
  ⟨[23,15,11],0x7,0x0,57⟩,
  ⟨[23,15,12],0x6,0x0,58⟩,
  ⟨[23,15,13],0x6,0x0,59⟩,
  ⟨[23,15,14],0x6,0x0,60⟩,
  ⟨[23,16,7],0x7,0x0,62⟩,
  ⟨[23,16,8],0x7,0x0,63⟩,
  ⟨[23,16,9],0x7,0x0,64⟩,
  ⟨[23,16,10],0x7,0x0,65⟩]
def gateData57 : Array RowGate := #[
  ⟨[23,16,11],0x6,0x0,66⟩,
  ⟨[23,16,12],0x6,0x0,67⟩,
  ⟨[23,16,13],0x6,0x0,68⟩,
  ⟨[23,17,6],0x7,0x0,72⟩,
  ⟨[23,17,7],0x7,0x0,73⟩,
  ⟨[23,17,8],0x7,0x0,74⟩,
  ⟨[23,17,9],0x7,0x0,75⟩,
  ⟨[23,17,10],0x6,0x0,76⟩,
  ⟨[23,17,11],0x6,0x0,77⟩,
  ⟨[23,17,12],0x6,0x0,78⟩,
  ⟨[23,18,6],0x7,0x0,84⟩,
  ⟨[23,18,7],0x7,0x0,85⟩,
  ⟨[23,18,8],0x7,0x0,86⟩,
  ⟨[23,18,9],0x6,0x0,87⟩,
  ⟨[23,18,10],0x6,0x0,88⟩,
  ⟨[23,18,11],0x6,0x0,89⟩]
def gateData58 : Array RowGate := #[
  ⟨[23,19,6],0x7,0x0,97⟩,
  ⟨[23,19,7],0x7,0x0,98⟩,
  ⟨[23,19,8],0x6,0x0,99⟩,
  ⟨[23,19,9],0x6,0x0,100⟩,
  ⟨[23,19,10],0x6,0x0,101⟩,
  ⟨[23,20,5],0x7,0x0,111⟩,
  ⟨[23,20,6],0x7,0x0,112⟩,
  ⟨[23,20,7],0x6,0x0,113⟩,
  ⟨[23,20,8],0x6,0x0,114⟩,
  ⟨[23,20,9],0x6,0x0,115⟩,
  ⟨[23,21,5],0x7,0x0,127⟩,
  ⟨[23,21,6],0x6,0x0,128⟩,
  ⟨[23,21,7],0x6,0x0,129⟩,
  ⟨[23,21,8],0x6,0x0,130⟩,
  ⟨[23,22,5],0x6,0x0,144⟩,
  ⟨[23,22,6],0x6,0x0,145⟩]
def gateData59 : Array RowGate := #[
  ⟨[23,22,7],0x6,0x0,146⟩,
  ⟨[23,23,5],0x6,0x0,162⟩,
  ⟨[23,23,6],0x6,0x0,163⟩,
  ⟨[24,10,10],0x8,0x0,31⟩,
  ⟨[24,11,9],0x8,0x0,32⟩,
  ⟨[24,11,10],0x8,0x0,33⟩,
  ⟨[24,11,11],0x7,0x0,34⟩,
  ⟨[24,12,9],0x8,0x0,35⟩,
  ⟨[24,12,10],0x7,0x0,36⟩,
  ⟨[24,12,11],0x7,0x0,37⟩,
  ⟨[24,12,12],0x7,0x0,38⟩,
  ⟨[24,13,8],0x8,0x0,39⟩,
  ⟨[24,13,9],0x7,0x0,40⟩,
  ⟨[24,13,10],0x7,0x0,41⟩,
  ⟨[24,13,11],0x7,0x0,42⟩,
  ⟨[24,13,12],0x7,0x0,43⟩]
def gateData60 : Array RowGate := #[
  ⟨[24,13,13],0x6,0x0,44⟩,
  ⟨[24,14,7],0x8,0x0,45⟩,
  ⟨[24,14,8],0x7,0x0,46⟩,
  ⟨[24,14,9],0x7,0x0,47⟩,
  ⟨[24,14,10],0x7,0x0,48⟩,
  ⟨[24,14,11],0x7,0x0,49⟩,
  ⟨[24,14,12],0x6,0x0,50⟩,
  ⟨[24,15,7],0x7,0x0,53⟩,
  ⟨[24,15,8],0x7,0x0,54⟩,
  ⟨[24,15,9],0x7,0x0,55⟩,
  ⟨[24,15,10],0x7,0x0,56⟩,
  ⟨[24,15,11],0x6,0x0,57⟩,
  ⟨[24,16,7],0x7,0x0,62⟩,
  ⟨[24,16,8],0x7,0x0,63⟩,
  ⟨[24,16,9],0x7,0x0,64⟩,
  ⟨[24,16,10],0x6,0x0,65⟩]
def gateData61 : Array RowGate := #[
  ⟨[24,17,6],0x7,0x0,72⟩,
  ⟨[24,17,7],0x7,0x0,73⟩,
  ⟨[24,17,8],0x7,0x0,74⟩,
  ⟨[24,17,9],0x6,0x0,75⟩,
  ⟨[24,18,6],0x7,0x0,84⟩,
  ⟨[24,18,7],0x7,0x0,85⟩,
  ⟨[24,18,8],0x6,0x0,86⟩,
  ⟨[24,19,6],0x7,0x0,97⟩,
  ⟨[24,19,7],0x6,0x0,98⟩,
  ⟨[24,20,5],0x7,0x0,111⟩,
  ⟨[24,20,6],0x6,0x0,112⟩,
  ⟨[24,21,5],0x6,0x0,127⟩,
  ⟨[25,10,10],0x8,0x0,31⟩,
  ⟨[25,11,9],0x8,0x0,32⟩,
  ⟨[25,11,10],0x7,0x0,33⟩,
  ⟨[25,11,11],0x7,0x0,34⟩]
def gateData62 : Array RowGate := #[
  ⟨[25,12,9],0x7,0x0,35⟩,
  ⟨[25,12,10],0x7,0x0,36⟩,
  ⟨[25,12,11],0x7,0x0,37⟩,
  ⟨[25,13,8],0x7,0x0,39⟩,
  ⟨[25,13,9],0x7,0x0,40⟩,
  ⟨[25,13,10],0x7,0x0,41⟩,
  ⟨[25,14,7],0x7,0x0,45⟩,
  ⟨[25,14,8],0x7,0x0,46⟩,
  ⟨[25,14,9],0x7,0x0,47⟩,
  ⟨[25,15,7],0x7,0x0,53⟩,
  ⟨[25,15,8],0x7,0x0,54⟩,
  ⟨[25,16,7],0x7,0x0,62⟩,
  ⟨[25,17,6],0x7,0x0,72⟩,
  ⟨[26,10,10],0x7,0x0,31⟩,
  ⟨[26,11,9],0x7,0x0,32⟩,
  ⟨[10,10,10,10],0x1010070280d,0xd01501500d00d0310310150150150150150c101b01b01b01b01b01b015015015005001001001001001001001001001001001001,278⟩]
def gateData63 : Array RowGate := #[
  ⟨[11,10,10,10],0xc060240c,0xd00d01201901501500d00d00d01b01b015015015015015015015005001001001001001001001001001001001,278⟩,
  ⟨[11,11,10,10],0xc060240c,0x1900d00d06801501501500d00d03101b01b015015015015015015043005001001001001001001001001001001,279⟩,
  ⟨[11,11,11,9],0xc060240c,0x1900d00d01901501501500d00d03101b01b015015015015015015043005001001001001001001001001001001,280⟩,
  ⟨[11,11,11,10],0x8050200b,0xd00d01901501501500d03101b01b015015015015015043005001001001001001001001001001,281⟩,
  ⟨[11,11,11,11],0x8050200b,0x1900d03103101501501503103101b01b015015015015043005005001001001001001001001001,282⟩,
  ⟨[12,10,10,10],0x8050240c,0x1202300d00d00d00d01206801901501501501500d00d00d005001001001001001001001001001001001,278⟩,
  ⟨[12,11,10,10],0x8050200b,0x1201201900d00d00d00d01901901501501501500d00d005001001001001001001001001001001,279⟩,
  ⟨[12,11,11,9],0x8060240c,0x1201201901900d00d00d00d06801901501501501501500d00d092005001001001001001001001001001001,280⟩,
  ⟨[12,11,11,10],0x4050200b,0x1201901900d00d00d06801901501501501501500d092005001001001001001001001001001,281⟩,
  ⟨[12,11,11,11],0x4040200b,0x1201900d00d00d031031031015015015015015043005005001001001001001001001001,282⟩,
  ⟨[12,12,10,10],0x4050200b,0x1201900d00d00d00d06801901501501501501500d005001001001001001001001001001001,283⟩,
  ⟨[12,12,11,9],0x8050200c,0x2801201900d00d00d00d01901901501501501501500d043005001001001001001001001001001001,284⟩,
  ⟨[12,12,11,10],0x4040200b,0x1201900d00d00d031031015015015015015015043005001001001001001001001001001,285⟩,
  ⟨[12,12,11,11],0x401c0a,0x1900d00d00d031031015015015015015005005001001001001001001001001,286⟩,
  ⟨[12,12,12,9],0x4040200b,0x1201900d00d00d031031015015015015015015005005001001001001001001001001001,287⟩,
  ⟨[12,12,12,10],0x401c0a,0x1500d00d00d031031015015015015015005001001001001001001001001001,288⟩]
def gateData64 : Array RowGate := #[
  ⟨[12,12,12,11],0x301c09,0x1500d00d031031031015015015015005005001001001001001001001,289⟩,
  ⟨[12,12,12,12],0x301809,0x6801500d031031015015015015043005005001001001001001001,290⟩,
  ⟨[13,10,10,10],0x501c0b,0x2801201201201201900d00d00d00d00d00d001001001001001001001001001001001,278⟩,
  ⟨[13,11,10,10],0x4040200b,0x2302801201201201901900d00d00d00d00d00d043001001001001001001001001001001,279⟩,
  ⟨[13,11,11,9],0x4050200b,0x2302802801201201201901500d00d00d00d00d00d043001001001001001001001001001001,280⟩,
  ⟨[13,11,11,10],0x401c0a,0x2801201201201901500d00d00d00d00d043001001001001001001001001001,281⟩,
  ⟨[13,11,11,11],0x301c0a,0xd01201201901901500d00d00d00d005005001001001001001001001001,282⟩,
  ⟨[13,12,10,10],0x401c0a,0xd01201201201901500d00d00d00d00d001001001001001001001001001001,283⟩,
  ⟨[13,12,11,9],0x4040200a,0x2300d01201201201901901500d00d00d00d00d001001001001001001001001001001,284⟩,
  ⟨[13,12,11,10],0x301c0a,0xd01201201901501500d00d00d00d005001001001001001001001001001,285⟩,
  ⟨[13,12,11,11],0x301809,0xd00d01201901501500d00d00d005001001001001001001001001,286⟩,
  ⟨[13,12,12,9],0x401c0a,0xc000d01201201901501500d00d00d00d005001001001001001001001001001,287⟩,
  ⟨[13,12,12,10],0x301809,0xd00d01201901501500d00d00d001001001001001001001001001,288⟩,
  ⟨[13,12,12,11],0x301809,0x1900d00d01901901501500d00d005005001001001001001001001,289⟩,
  ⟨[13,12,12,12],0x201409,0xd00d01901501501500d043005005001001001001001001,290⟩,
  ⟨[13,13,10,10],0x301c0a,0xd01201201901501500d00d00d00d005001001001001001001001001001,291⟩]
def gateData65 : Array RowGate := #[
  ⟨[13,13,11,9],0x40200a,0x2800d01201206801901501500d00d00d00d005001001001001001001001001001,292⟩,
  ⟨[13,13,11,10],0x301809,0xd00d01201901501500d00d00d005001001001001001001001001,293⟩,
  ⟨[13,13,11,11],0x301809,0x1900d00d01901901501500d00d005005001001001001001001001,294⟩,
  ⟨[13,13,12,9],0x401809,0xbf00d00d01201901501500d00d00d005001001001001001001001001,295⟩,
  ⟨[13,13,12,10],0x301809,0x1900d00d01901501501500d00d005001001001001001001001001,296⟩,
  ⟨[13,13,12,11],0x301809,0x1900d00d0be01901501501500d005005001001001001001001001,297⟩,
  ⟨[13,13,12,12],0x201408,0x1900d031031015015015005005001001001001001001,298⟩,
  ⟨[13,13,13,8],0x401809,0x9100d00d01201901501500d00d00d001001001001001001001001001,299⟩,
  ⟨[13,13,13,9],0x301809,0x1900d00d01901501501500d00d005001001001001001001001001,300⟩,
  ⟨[13,13,13,10],0x201409,0xd00d01901501501500d005005001001001001001001001,301⟩,
  ⟨[13,13,13,11],0x201408,0x1900d031015015015015005005001001001001001001,302⟩,
  ⟨[13,13,13,12],0x101007,0xd031015015015005005001001001001001,303⟩,
  ⟨[13,13,13,13],0x101007,0xd031015015015005005001001001001001,304⟩,
  ⟨[14,10,10,10],0x401c0b,0x5002302302302800d00d012012012012005001001001001001001001001001001,278⟩,
  ⟨[14,11,10,10],0x30180a,0x2302302300d00d00d012012012005001001001001001001001001001,279⟩,
  ⟨[14,11,11,9],0x40180a,0x5002302302300d00d00d012012012005001001001001001001001001001,280⟩]
def gateData66 : Array RowGate := #[
  ⟨[14,11,11,10],0x30180a,0x1202302302800d00d00d012012043005001001001001001001001001,281⟩,
  ⟨[14,11,11,11],0x301809,0x7b01202302802800d00d00d012005005001001001001001001001,282⟩,
  ⟨[14,12,10,10],0x301c0a,0x1202302309102800d00d00d012012005005001001001001001001001001,283⟩,
  ⟨[14,12,11,9],0x40180a,0x7b01202302300d00d00d00d012012005001001001001001001001001001,284⟩,
  ⟨[14,12,11,10],0x301809,0x7b01202302800d00d00d00d012005001001001001001001001001,285⟩,
  ⟨[14,12,11,11],0x301809,0x2801201201901900d00d00d00d005005001001001001001001001,286⟩,
  ⟨[14,12,12,9],0x301809,0x1201202302800d00d00d00d012005001001001001001001001001,287⟩,
  ⟨[14,12,12,10],0x301809,0x2801201201900d00d00d00d00d005005001001001001001001001,288⟩,
  ⟨[14,12,12,11],0x201809,0x1201201901900d00d00d00d043005005001001001001001001,289⟩,
  ⟨[14,12,12,12],0x101408,0x1201901900d00d00d005005005001001001001001,290⟩,
  ⟨[14,13,10,10],0x301809,0x7b01202302800d00d00d00d012005001001001001001001001001,291⟩,
  ⟨[14,13,11,9],0x301809,0x1201202302800d00d00d00d012005001001001001001001001001,292⟩,
  ⟨[14,13,11,10],0x301809,0x2801201201901900d00d00d00d005005001001001001001001001,293⟩,
  ⟨[14,13,11,11],0x201809,0x1201201901900d00d00d00d043005005001001001001001001,294⟩,
  ⟨[14,13,12,9],0x301809,0x2801201201901900d00d00d00d005005001001001001001001001,295⟩,
  ⟨[14,13,12,10],0x201809,0x1201201901900d00d00d00d043005005001001001001001001,296⟩]
def gateData67 : Array RowGate := #[
  ⟨[14,13,12,11],0x201408,0x2801201901900d00d00d005005001001001001001001,297⟩,
  ⟨[14,13,12,12],0x101007,0x1201900d00d00d005005001001001001001,298⟩,
  ⟨[14,13,13,8],0x301809,0x2801201201900d00d00d00d00d005005001001001001001001001,299⟩,
  ⟨[14,13,13,9],0x201409,0x1201201900d00d00d00d043005005001001001001001001,300⟩,
  ⟨[14,13,13,10],0x101409,0x1201901900d00d00d005005005001001001001001001,301⟩,
  ⟨[14,13,13,11],0x101007,0x1201500d00d00d005005001001001001001,302⟩,
  ⟨[14,13,13,12],0x1008,0x1901500d00d005005005001001001001001,303⟩,
  ⟨[14,13,13,13],0x101007,0xd0bd01501500d005005001001001001001,304⟩,
  ⟨[14,14,10,10],0x301809,0x2801201201901900d00d00d00d005005001001001001001001001,305⟩,
  ⟨[14,14,11,9],0x301809,0x2801201201900d00d00d00d00d005005001001001001001001001,306⟩,
  ⟨[14,14,11,10],0x201809,0x1201201901900d00d00d00d043005005001001001001001001,307⟩,
  ⟨[14,14,11,11],0x201408,0x2801201900d00d00d00d005005001001001001001001,308⟩,
  ⟨[14,14,12,9],0x201409,0x1201201900d00d00d00d005005005001001001001001001,309⟩,
  ⟨[14,14,12,10],0x101409,0x1201500d00d00d00d005001005001001001001001001,310⟩,
  ⟨[14,14,12,11],0x101007,0x1201500d00d00d005005001001001001001,311⟩,
  ⟨[14,14,12,12],0x1007,0x1901500d00d005005001001001001001,312⟩]
def gateData68 : Array RowGate := #[
  ⟨[14,14,13,8],0x301809,0x2801201201901900d00d00d00d005005001001001001001001001,313⟩,
  ⟨[14,14,13,9],0x201408,0x2801201500d00d00d00d001005001001001001001001,314⟩,
  ⟨[14,14,13,10],0x101007,0x1201500d00d00d001001001001001001001,315⟩,
  ⟨[14,14,13,11],0x101007,0x1201901500d00d005001001001001001001,316⟩,
  ⟨[14,14,13,12],0x101007,0xd01901501500d005005001001001001001,317⟩,
  ⟨[14,14,13,13],0x1007,0x31015015015005005001001001001001,318⟩,
  ⟨[14,14,14,7],0x201409,0x1201201900d00d00d00d005005001001001001001001001,319⟩,
  ⟨[14,14,14,8],0x201408,0x1201201500d00d00d00d001001001001001001001001,320⟩,
  ⟨[14,14,14,9],0x101007,0x1201500d00d00d001001001001001001001,321⟩,
  ⟨[14,14,14,10],0x101007,0x1201501500d00d005001001001001001001,322⟩,
  ⟨[14,14,14,11],0x101007,0xd01901501500d005005001001001001001,323⟩,
  ⟨[14,14,14,12],0x1007,0x31031015015005005001001001001001,324⟩,
  ⟨[14,14,14,13],0x1007,0x31031015015005005005001001001001,325⟩,
  ⟨[14,14,14,14],0x805,0x31015005001001001001,326⟩,
  ⟨[15,10,10,10],0x30180a,0x23046046012012012012012023001001001001001001001001001001,278⟩,
  ⟨[15,11,10,10],0x30180a,0x2302304600d012012012012012005001001001001001001001001001,279⟩]
def gateData69 : Array RowGate := #[
  ⟨[15,11,11,9],0x30180a,0x2302304600d012012012012012005001001001001001001001001001,280⟩,
  ⟨[15,11,11,10],0x301809,0x5002302302800d012012012012005001001001001001001001001,281⟩,
  ⟨[15,11,11,11],0x201409,0x2302302800d012012012005005001001001001001001001,282⟩,
  ⟨[15,12,10,10],0x301809,0x5002302302800d012012012012005001001001001001001001001,283⟩,
  ⟨[15,12,11,9],0x301809,0x5002302300d00d012012012012001001001001001001001001001,284⟩,
  ⟨[15,12,11,10],0x201409,0x2302300d00d012012012005001001001001001001001001,285⟩,
  ⟨[15,12,11,11],0x201408,0x5002302800d00d012012005001001001001001001001,286⟩,
  ⟨[15,12,12,9],0x201409,0x2302300d00d012012012005001001001001001001001001,287⟩,
  ⟨[15,12,12,10],0x201408,0x5002300d00d00d012012005001001001001001001001,288⟩,
  ⟨[15,12,12,11],0x1408,0x2800d00d00d012005005001001001001001001,289⟩,
  ⟨[15,12,12,12],0x1008,0x1900d00d00d043005005001001001001001,290⟩,
  ⟨[15,13,10,10],0x201409,0x2302300d00d012012012005001001001001001001001001,291⟩,
  ⟨[15,13,11,9],0x301809,0x5002302302800d00d012012012005001001001001001001001001,292⟩,
  ⟨[15,13,11,10],0x201408,0x5002302800d00d012012005001001001001001001001,293⟩,
  ⟨[15,13,11,11],0x1408,0x2800d00d00d012005005001001001001001001,294⟩,
  ⟨[15,13,12,9],0x201408,0x2302302800d00d012012005001001001001001001001,295⟩]
def gateData70 : Array RowGate := #[
  ⟨[15,13,12,10],0x1408,0x2800d00d00d012005005001001001001001001,296⟩,
  ⟨[15,13,12,11],0x101007,0x2301900d00d00d005001001001001001001,297⟩,
  ⟨[15,13,12,12],0x101007,0x1201900d00d00d005005001001001001001,298⟩,
  ⟨[15,13,13,8],0x201408,0x2302300d00d00d012012005001001001001001001001,299⟩,
  ⟨[15,13,13,9],0x1408,0x2800d00d00d012005005001001001001001001,300⟩,
  ⟨[15,13,13,10],0x1008,0x1900d00d00d005005001001001001001001,301⟩,
  ⟨[15,13,13,11],0x101007,0x1201900d00d00d005005001001001001001,302⟩,
  ⟨[15,13,13,12],0x1007,0x1901900d00d005005001001001001001,303⟩,
  ⟨[15,13,13,13],0x5,0x5001001001001,304⟩,
  ⟨[15,14,10,10],0x201408,0x5002302800d00d012012005001001001001001001001,305⟩,
  ⟨[15,14,11,9],0x201408,0x2302300d00d00d012012005001001001001001001001,306⟩,
  ⟨[15,14,11,10],0x1408,0x2800d00d00d012005005001001001001001001,307⟩,
  ⟨[15,14,11,11],0x101007,0x2300d00d00d00d005001001001001001001,308⟩,
  ⟨[15,14,12,9],0x1408,0x2800d00d00d012005005001001001001001001,309⟩,
  ⟨[15,14,12,10],0x1008,0xd00d00d00d005005001001001001001001,310⟩,
  ⟨[15,14,12,11],0x101007,0x1201900d00d00d005005001001001001001,311⟩]
def gateData71 : Array RowGate := #[
  ⟨[15,14,12,12],0x1007,0x1901900d00d005005001001001001001,312⟩,
  ⟨[15,14,13,8],0x201408,0x5002302800d00d00d012005001001001001001001001,313⟩,
  ⟨[15,14,13,9],0x101007,0x2300d00d00d00d005001001001001001001,314⟩,
  ⟨[15,14,13,10],0x101007,0x1201900d00d00d005001001001001001001,315⟩,
  ⟨[15,14,13,11],0x101007,0x1201900d00d00d005005001001001001001,316⟩,
  ⟨[15,14,13,12],0x5,0x5001001001001,317⟩,
  ⟨[15,14,13,13],0x5,0x1001001001001,318⟩,
  ⟨[15,14,14,7],0x1408,0x2800d00d00d012005001001001001001001001,319⟩,
  ⟨[15,14,14,8],0x101007,0x2300d00d00d00d001001001001001001001,320⟩,
  ⟨[15,14,14,9],0x101007,0x1201900d00d00d005001001001001001001,321⟩,
  ⟨[15,14,14,10],0x101007,0x1201900d00d00d005005001001001001001,322⟩,
  ⟨[15,14,14,11],0x5,0x1001001001001,323⟩,
  ⟨[15,14,14,12],0x5,0x1001001001001,324⟩,
  ⟨[15,14,14,13],0x5,0x5001001001001,325⟩,
  ⟨[15,14,14,14],0x5,0x5001001001001,326⟩,
  ⟨[15,15,10,10],0x1408,0x2800d00d00d012005001001001001001001001,327⟩]
def gateData72 : Array RowGate := #[
  ⟨[15,15,11,9],0x201408,0x5002302800d00d00d012005001001001001001001001,328⟩,
  ⟨[15,15,11,10],0x101007,0x2300d00d00d00d005001001001001001001,329⟩,
  ⟨[15,15,11,11],0x101007,0x1201900d00d00d005005001001001001001,330⟩,
  ⟨[15,15,12,9],0x101007,0x2300d00d00d00d005001001001001001001,331⟩,
  ⟨[15,15,12,10],0x101007,0x1201900d00d00d005001001001001001001,332⟩,
  ⟨[15,15,12,11],0x101007,0x1201900d00d00d005005001001001001001,333⟩,
  ⟨[15,15,12,12],0x5,0x5001001001001,334⟩,
  ⟨[15,15,13,8],0x101007,0x2300d00d00d00d005001001001001001001,335⟩,
  ⟨[15,15,13,9],0x101007,0x1201900d00d00d005001001001001001001,336⟩,
  ⟨[15,15,13,10],0x1007,0x1900d00d00d005005001001001001001,337⟩,
  ⟨[15,15,13,11],0x5,0x1001001001001,338⟩,
  ⟨[15,15,13,12],0x5,0x1001001001001,339⟩,
  ⟨[15,15,13,13],0x5,0x5001001001001,340⟩,
  ⟨[15,15,14,7],0x101007,0x2300d00d00d00d005001001001001001001,341⟩,
  ⟨[15,15,14,8],0x101007,0x1200d00d00d00d005001001001001001001,342⟩,
  ⟨[15,15,14,9],0x101007,0x1201900d00d00d005005001001001001001,343⟩]
def gateData73 : Array RowGate := #[
  ⟨[15,15,14,10],0x5,0x1001001001001,344⟩,
  ⟨[15,15,14,11],0x5,0x1001001001001,345⟩,
  ⟨[15,15,14,12],0x5,0x5001001001001,346⟩,
  ⟨[15,15,14,13],0x5,0x5001001001001,347⟩,
  ⟨[15,15,14,14],0x5,0x5005001001001,348⟩,
  ⟨[15,15,15,7],0x101007,0x1200d00d00d00d005001001001001001001,349⟩,
  ⟨[15,15,15,8],0x101007,0x1201900d00d00d005005001001001001001,350⟩,
  ⟨[15,15,15,9],0x5,0x1001001001001,351⟩,
  ⟨[15,15,15,10],0x5,0x1001001001001,352⟩,
  ⟨[15,15,15,11],0x5,0x1001001001001,353⟩,
  ⟨[15,15,15,12],0x5,0x5001001001001,354⟩,
  ⟨[15,15,15,13],0x5,0x5001001001001,355⟩,
  ⟨[15,15,15,14],0x4,0x5001001001,356⟩,
  ⟨[15,15,15,15],0x4,0x5001001001,357⟩,
  ⟨[16,10,10,10],0x20180a,0x46090012012012023023023005005001001001001001001001001,278⟩,
  ⟨[16,11,10,10],0x20180a,0x46046050012012012023023043005005001001001001001001001,279⟩]
def gateData74 : Array RowGate := #[
  ⟨[16,11,11,9],0x301809,0x7a046046050012012012023023005001001001001001001001001,280⟩,
  ⟨[16,11,11,10],0x201408,0x7a046050012012012023005001001001001001001001,281⟩,
  ⟨[16,11,11,11],0x1408,0x28012012012012005005001001001001001001,282⟩,
  ⟨[16,12,10,10],0x201408,0x7a046012012012012023005001001001001001001001,283⟩,
  ⟨[16,12,11,9],0x201408,0x46046012012012012023005001001001001001001001,284⟩,
  ⟨[16,12,11,10],0x1408,0x28012012012012001001001001001001001001,285⟩,
  ⟨[16,12,11,11],0x1408,0x28012012012012005001001001001001001001,286⟩,
  ⟨[16,12,12,9],0x1408,0x28012012012012001001001001001001001001,287⟩,
  ⟨[16,12,12,10],0x1408,0x28012012012012005001001001001001001001,288⟩,
  ⟨[16,12,12,11],0x6,0x1001001001001001,289⟩,
  ⟨[16,12,12,12],0x6,0x5001001001001001,290⟩,
  ⟨[16,13,10,10],0x1408,0x28012012012012001001001001001001001001,291⟩,
  ⟨[16,13,11,9],0x201408,0x7a046028012012012012001001001001001001001001,292⟩,
  ⟨[16,13,11,10],0x1408,0x28012012012012005001001001001001001001,293⟩,
  ⟨[16,13,11,11],0x6,0x1001001001001001,294⟩,
  ⟨[16,13,12,9],0x201408,0x23046028012012012012005001001001001001001001,295⟩]
def gateData75 : Array RowGate := #[
  ⟨[16,13,12,10],0x6,0x1001001001001001,296⟩,
  ⟨[16,13,12,11],0x6,0x1001001001001001,297⟩,
  ⟨[16,13,12,12],0x6,0x5001001001001001,298⟩,
  ⟨[16,13,13,8],0x201408,0x23046028012012012012005001001001001001001001,299⟩,
  ⟨[16,13,13,9],0x6,0x1001001001001001,300⟩,
  ⟨[16,13,13,10],0x6,0x1001001001001001,301⟩,
  ⟨[16,13,13,11],0x6,0x5001001001001001,302⟩,
  ⟨[16,13,13,12],0x5,0x1001001001001,303⟩,
  ⟨[16,13,13,13],0x5,0x5001001001001,304⟩,
  ⟨[16,14,10,10],0x1408,0x28012012012012005001001001001001001001,305⟩,
  ⟨[16,14,11,9],0x201408,0x23046028012012012012005001001001001001001001,306⟩,
  ⟨[16,14,11,10],0x6,0x1001001001001001,307⟩,
  ⟨[16,14,11,11],0x6,0x1001001001001001,308⟩,
  ⟨[16,14,12,9],0x6,0x1001001001001001,309⟩,
  ⟨[16,14,12,10],0x6,0x1001001001001001,310⟩,
  ⟨[16,14,12,11],0x6,0x5001001001001001,311⟩]
def gateData76 : Array RowGate := #[
  ⟨[16,14,12,12],0x5,0x1001001001001,312⟩,
  ⟨[16,14,13,8],0x6,0x1001001001001001,313⟩,
  ⟨[16,14,13,9],0x6,0x1001001001001001,314⟩,
  ⟨[16,14,13,10],0x6,0x1001001001001001,315⟩,
  ⟨[16,14,13,11],0x5,0x1001001001001,316⟩,
  ⟨[16,14,13,12],0x5,0x5001001001001,317⟩,
  ⟨[16,14,13,13],0x5,0x5001001001001,318⟩,
  ⟨[16,14,14,7],0x6,0x1001001001001001,319⟩,
  ⟨[16,14,14,8],0x6,0x1001001001001001,320⟩,
  ⟨[16,14,14,9],0x6,0x1001001001001001,321⟩,
  ⟨[16,14,14,10],0x5,0x1001001001001,322⟩,
  ⟨[16,14,14,11],0x5,0x1001001001001,323⟩,
  ⟨[16,14,14,12],0x5,0x5001001001001,324⟩,
  ⟨[16,14,14,13],0x5,0x5001001001001,325⟩,
  ⟨[16,14,14,14],0x5,0x5005001001001,326⟩,
  ⟨[16,15,10,10],0x6,0x1001001001001001,327⟩]
def gateData77 : Array RowGate := #[
  ⟨[16,15,11,9],0x6,0x1001001001001001,328⟩,
  ⟨[16,15,11,10],0x6,0x1001001001001001,329⟩,
  ⟨[16,15,11,11],0x6,0x5001001001001001,330⟩,
  ⟨[16,15,12,9],0x6,0x1001001001001001,331⟩,
  ⟨[16,15,12,10],0x6,0x1001001001001001,332⟩,
  ⟨[16,15,12,11],0x5,0x1001001001001,333⟩,
  ⟨[16,15,12,12],0x5,0x5001001001001,334⟩,
  ⟨[16,15,13,8],0x6,0x1001001001001001,335⟩,
  ⟨[16,15,13,9],0x6,0x1001001001001001,336⟩,
  ⟨[16,15,13,10],0x5,0x1001001001001,337⟩,
  ⟨[16,15,13,11],0x5,0x1001001001001,338⟩,
  ⟨[16,15,13,12],0x5,0x5001001001001,339⟩,
  ⟨[16,15,13,13],0x5,0x5001001001001,340⟩,
  ⟨[16,15,14,7],0x6,0x1001001001001001,341⟩,
  ⟨[16,15,14,8],0x6,0x1001001001001001,342⟩,
  ⟨[16,15,14,9],0x5,0x1001001001001,343⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,15,14,10],0x5,0x1001001001001,344⟩,
  ⟨[16,15,14,11],0x5,0x5001001001001,345⟩,
  ⟨[16,15,14,12],0x5,0x5001001001001,346⟩,
  ⟨[16,15,14,13],0x5,0x5005001001001,347⟩,
  ⟨[16,15,14,14],0x4,0x5001001001,348⟩,
  ⟨[16,15,15,7],0x6,0x1001001001001001,349⟩,
  ⟨[16,15,15,8],0x5,0x1001001001001,350⟩,
  ⟨[16,15,15,9],0x5,0x1001001001001,351⟩,
  ⟨[16,15,15,10],0x5,0x5001001001001,352⟩,
  ⟨[16,15,15,11],0x5,0x5001001001001,353⟩,
  ⟨[16,15,15,12],0x5,0x5005001001001,354⟩,
  ⟨[16,15,15,13],0x4,0x1001001001,355⟩,
  ⟨[16,15,15,14],0x4,0x5001001001,356⟩,
  ⟨[16,15,15,15],0x4,0x5001001001,357⟩,
  ⟨[16,16,10,10],0x6,0x1001001001001001,358⟩,
  ⟨[16,16,11,9],0x6,0x1001001001001001,359⟩]
def gateData79 : Array RowGate := #[
  ⟨[16,16,11,10],0x6,0x1001001001001001,360⟩,
  ⟨[16,16,11,11],0x5,0x1001001001001,361⟩,
  ⟨[16,16,12,9],0x6,0x1001001001001001,362⟩,
  ⟨[16,16,12,10],0x5,0x1001001001001,363⟩,
  ⟨[16,16,12,11],0x5,0x1001001001001,364⟩,
  ⟨[16,16,12,12],0x5,0x5001001001001,365⟩,
  ⟨[16,16,13,8],0x6,0x1001001001001001,366⟩,
  ⟨[16,16,13,9],0x5,0x1001001001001,367⟩,
  ⟨[16,16,13,10],0x5,0x1001001001001,368⟩,
  ⟨[16,16,13,11],0x5,0x5001001001001,369⟩,
  ⟨[16,16,13,12],0x5,0x5001001001001,370⟩,
  ⟨[16,16,13,13],0x5,0x5001001001001,371⟩,
  ⟨[16,16,14,7],0x6,0x1001001001001001,372⟩,
  ⟨[16,16,14,8],0x5,0x1001001001001,373⟩,
  ⟨[16,16,14,9],0x5,0x1001001001001,374⟩,
  ⟨[16,16,14,10],0x5,0x1001001001001,375⟩]
def gateData80 : Array RowGate := #[
  ⟨[16,16,14,11],0x5,0x5001001001001,376⟩,
  ⟨[16,16,14,12],0x5,0x5005001001001,377⟩,
  ⟨[16,16,14,13],0x4,0x1001001001,378⟩,
  ⟨[16,16,14,14],0x4,0x5001001001,379⟩,
  ⟨[16,16,15,7],0x5,0x1001001001001,380⟩,
  ⟨[16,16,15,8],0x5,0x1001001001001,381⟩,
  ⟨[16,16,15,9],0x5,0x5001001001001,382⟩,
  ⟨[16,16,15,10],0x5,0x5001001001001,383⟩,
  ⟨[16,16,15,11],0x5,0x5001001001001,384⟩,
  ⟨[16,16,15,12],0x4,0x1001001001,385⟩,
  ⟨[16,16,15,13],0x4,0x1001001001,386⟩,
  ⟨[16,16,15,14],0x4,0x5001001001,387⟩,
  ⟨[16,16,15,15],0x4,0x5001001001,388⟩,
  ⟨[16,16,16,7],0x5,0x1001001001001,389⟩,
  ⟨[16,16,16,8],0x5,0x1001001001001,390⟩,
  ⟨[16,16,16,9],0x5,0x5001001001001,391⟩]
def gateData81 : Array RowGate := #[
  ⟨[16,16,16,10],0x5,0x5001001001001,392⟩,
  ⟨[16,16,16,11],0x4,0x1001001001,393⟩,
  ⟨[16,16,16,12],0x4,0x5001001001,394⟩,
  ⟨[16,16,16,13],0x4,0x5001001001,395⟩,
  ⟨[16,16,16,14],0x4,0x5001001001,396⟩,
  ⟨[16,16,16,15],0x4,0x5005001001,397⟩,
  ⟨[16,16,16,16],0x3,0x5001001,398⟩,
  ⟨[17,10,10,10],0x201408,0xbc090023023023023046001001001001001001001001,278⟩,
  ⟨[17,11,10,10],0x7,0x1001001001001001001,279⟩,
  ⟨[17,11,11,9],0x7,0x1001001001001001001,280⟩,
  ⟨[17,11,11,10],0x7,0x1001001001001001001,281⟩,
  ⟨[17,11,11,11],0x6,0x1001001001001001,282⟩,
  ⟨[17,12,10,10],0x7,0x1001001001001001001,283⟩,
  ⟨[17,12,11,9],0x7,0x1001001001001001001,284⟩,
  ⟨[17,12,11,10],0x6,0x1001001001001001,285⟩,
  ⟨[17,12,11,11],0x6,0x1001001001001001,286⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,12,12,9],0x6,0x1001001001001001,287⟩,
  ⟨[17,12,12,10],0x6,0x1001001001001001,288⟩,
  ⟨[17,12,12,11],0x6,0x5001001001001001,289⟩,
  ⟨[17,12,12,12],0x6,0x5001001001001001,290⟩,
  ⟨[17,13,10,10],0x6,0x1001001001001001,291⟩,
  ⟨[17,13,11,9],0x6,0x1001001001001001,292⟩,
  ⟨[17,13,11,10],0x6,0x1001001001001001,293⟩,
  ⟨[17,13,11,11],0x6,0x5001001001001001,294⟩,
  ⟨[17,13,12,9],0x6,0x1001001001001001,295⟩,
  ⟨[17,13,12,10],0x6,0x1001001001001001,296⟩,
  ⟨[17,13,12,11],0x6,0x1001001001001001,297⟩,
  ⟨[17,13,12,12],0x5,0x1001001001001,298⟩,
  ⟨[17,13,13,8],0x6,0x1001001001001001,299⟩,
  ⟨[17,13,13,9],0x6,0x1001001001001001,300⟩,
  ⟨[17,13,13,10],0x6,0x1001001001001001,301⟩,
  ⟨[17,13,13,11],0x5,0x1001001001001,302⟩]
def gateData83 : Array RowGate := #[
  ⟨[17,13,13,12],0x5,0x1001001001001,303⟩,
  ⟨[17,13,13,13],0x5,0x5001001001001,304⟩,
  ⟨[17,14,10,10],0x6,0x1001001001001001,305⟩,
  ⟨[17,14,11,9],0x6,0x1001001001001001,306⟩,
  ⟨[17,14,11,10],0x6,0x1001001001001001,307⟩,
  ⟨[17,14,11,11],0x6,0x1001001001001001,308⟩,
  ⟨[17,14,12,9],0x6,0x1001001001001001,309⟩,
  ⟨[17,14,12,10],0x6,0x1001001001001001,310⟩,
  ⟨[17,14,12,11],0x5,0x1001001001001,311⟩,
  ⟨[17,14,12,12],0x5,0x1001001001001,312⟩,
  ⟨[17,14,13,8],0x6,0x1001001001001001,313⟩,
  ⟨[17,14,13,9],0x6,0x1001001001001001,314⟩,
  ⟨[17,14,13,10],0x5,0x1001001001001,315⟩,
  ⟨[17,14,13,11],0x5,0x1001001001001,316⟩,
  ⟨[17,14,13,12],0x5,0x5001001001001,317⟩,
  ⟨[17,14,13,13],0x5,0x5001001001001,318⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,14,14,7],0x6,0x1001001001001001,319⟩,
  ⟨[17,14,14,8],0x6,0x1001001001001001,320⟩,
  ⟨[17,14,14,9],0x5,0x1001001001001,321⟩,
  ⟨[17,14,14,10],0x5,0x1001001001001,322⟩,
  ⟨[17,14,14,11],0x5,0x1001001001001,323⟩,
  ⟨[17,14,14,12],0x5,0x5001001001001,324⟩,
  ⟨[17,14,14,13],0x5,0x5001001001001,325⟩,
  ⟨[17,14,14,14],0x4,0x5001001001,326⟩,
  ⟨[17,15,10,10],0x6,0x1001001001001001,327⟩,
  ⟨[17,15,11,9],0x6,0x1001001001001001,328⟩,
  ⟨[17,15,11,10],0x6,0x1001001001001001,329⟩,
  ⟨[17,15,11,11],0x5,0x1001001001001,330⟩,
  ⟨[17,15,12,9],0x6,0x1001001001001001,331⟩,
  ⟨[17,15,12,10],0x5,0x1001001001001,332⟩,
  ⟨[17,15,12,11],0x5,0x1001001001001,333⟩,
  ⟨[17,15,12,12],0x5,0x5001001001001,334⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,15,13,8],0x6,0x1001001001001001,335⟩,
  ⟨[17,15,13,9],0x5,0x1001001001001,336⟩,
  ⟨[17,15,13,10],0x5,0x1001001001001,337⟩,
  ⟨[17,15,13,11],0x5,0x1001001001001,338⟩,
  ⟨[17,15,13,12],0x5,0x5001001001001,339⟩,
  ⟨[17,15,13,13],0x5,0x5001001001001,340⟩,
  ⟨[17,15,14,7],0x6,0x1001001001001001,341⟩,
  ⟨[17,15,14,8],0x5,0x1001001001001,342⟩,
  ⟨[17,15,14,9],0x5,0x1001001001001,343⟩,
  ⟨[17,15,14,10],0x5,0x1001001001001,344⟩,
  ⟨[17,15,14,11],0x5,0x5001001001001,345⟩,
  ⟨[17,15,14,12],0x5,0x5001001001001,346⟩,
  ⟨[17,15,14,13],0x4,0x5001001001,347⟩,
  ⟨[17,15,14,14],0x4,0x5001001001,348⟩,
  ⟨[17,15,15,7],0x5,0x1001001001001,349⟩,
  ⟨[17,15,15,8],0x5,0x1001001001001,350⟩]
def gateData86 : Array RowGate := #[
  ⟨[17,15,15,9],0x5,0x1001001001001,351⟩,
  ⟨[17,15,15,10],0x5,0x5001001001001,352⟩,
  ⟨[17,15,15,11],0x5,0x5001001001001,353⟩,
  ⟨[17,15,15,12],0x4,0x5001001001,354⟩,
  ⟨[17,15,15,13],0x4,0x5001001001,355⟩,
  ⟨[17,15,15,14],0x4,0x5001001001,356⟩,
  ⟨[17,15,15,15],0x4,0x5001001001,357⟩,
  ⟨[17,16,10,10],0x6,0x1001001001001001,358⟩,
  ⟨[17,16,11,9],0x6,0x1001001001001001,359⟩,
  ⟨[17,16,11,10],0x5,0x1001001001001,360⟩,
  ⟨[17,16,11,11],0x5,0x1001001001001,361⟩,
  ⟨[17,16,12,9],0x5,0x1001001001001,362⟩,
  ⟨[17,16,12,10],0x5,0x1001001001001,363⟩,
  ⟨[17,16,12,11],0x5,0x1001001001001,364⟩,
  ⟨[17,16,12,12],0x5,0x5001001001001,365⟩,
  ⟨[17,16,13,8],0x5,0x1001001001001,366⟩]
def gateData87 : Array RowGate := #[
  ⟨[17,16,13,9],0x5,0x1001001001001,367⟩,
  ⟨[17,16,13,10],0x5,0x1001001001001,368⟩,
  ⟨[17,16,13,11],0x5,0x5001001001001,369⟩,
  ⟨[17,16,13,12],0x5,0x5001001001001,370⟩,
  ⟨[17,16,13,13],0x4,0x1001001001,371⟩,
  ⟨[17,16,14,7],0x5,0x1001001001001,372⟩,
  ⟨[17,16,14,8],0x5,0x1001001001001,373⟩,
  ⟨[17,16,14,9],0x5,0x1001001001001,374⟩,
  ⟨[17,16,14,10],0x5,0x1001001001001,375⟩,
  ⟨[17,16,14,11],0x5,0x5001001001001,376⟩,
  ⟨[17,16,14,12],0x4,0x5001001001,377⟩,
  ⟨[17,16,14,13],0x4,0x5001001001,378⟩,
  ⟨[17,16,14,14],0x4,0x5005001001,379⟩,
  ⟨[17,16,15,7],0x5,0x1001001001001,380⟩,
  ⟨[17,16,15,8],0x5,0x1001001001001,381⟩,
  ⟨[17,16,15,9],0x5,0x5001001001001,382⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,16,15,10],0x5,0x5001001001001,383⟩,
  ⟨[17,16,15,11],0x4,0x1001001001,384⟩,
  ⟨[17,16,15,12],0x4,0x5001001001,385⟩,
  ⟨[17,16,15,13],0x4,0x1001001001,386⟩,
  ⟨[17,16,15,14],0x4,0x5001001001,387⟩,
  ⟨[17,16,15,15],0x4,0x5001001001,388⟩,
  ⟨[17,16,16,7],0x5,0x1001001001001,389⟩,
  ⟨[17,16,16,8],0x5,0x1001001001001,390⟩,
  ⟨[17,16,16,9],0x5,0x5001001001001,391⟩,
  ⟨[17,16,16,10],0x4,0x1001001001,392⟩,
  ⟨[17,16,16,11],0x4,0x5001001001,393⟩,
  ⟨[17,16,16,12],0x4,0x5001001001,394⟩,
  ⟨[17,16,16,13],0x4,0x5001001001,395⟩,
  ⟨[17,16,16,14],0x4,0x5001001001,396⟩,
  ⟨[17,16,16,15],0x3,0x5001001,397⟩,
  ⟨[17,17,10,10],0x5,0x1001001001001,399⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,17,11,9],0x5,0x1001001001001,400⟩,
  ⟨[17,17,11,10],0x5,0x1001001001001,401⟩,
  ⟨[17,17,11,11],0x5,0x1001001001001,402⟩,
  ⟨[17,17,12,9],0x5,0x1001001001001,403⟩,
  ⟨[17,17,12,10],0x5,0x1001001001001,404⟩,
  ⟨[17,17,12,11],0x5,0x5001001001001,405⟩,
  ⟨[17,17,12,12],0x5,0x5001001001001,406⟩,
  ⟨[17,17,13,8],0x5,0x1001001001001,407⟩,
  ⟨[17,17,13,9],0x5,0x1001001001001,408⟩,
  ⟨[17,17,13,10],0x5,0x5001001001001,409⟩,
  ⟨[17,17,13,11],0x5,0x5001001001001,410⟩,
  ⟨[17,17,13,12],0x4,0x1001001001,411⟩,
  ⟨[17,17,13,13],0x4,0x5001001001,412⟩,
  ⟨[17,17,14,7],0x5,0x1001001001001,413⟩,
  ⟨[17,17,14,8],0x5,0x1001001001001,414⟩,
  ⟨[17,17,14,9],0x5,0x1001001001001,415⟩]
def gateData90 : Array RowGate := #[
  ⟨[17,17,14,10],0x5,0x5001001001001,416⟩,
  ⟨[17,17,14,11],0x4,0x1001001001,417⟩,
  ⟨[17,17,14,12],0x4,0x5001001001,418⟩,
  ⟨[17,17,14,13],0x4,0x5001001001,419⟩,
  ⟨[17,17,14,14],0x4,0x5001001001,420⟩,
  ⟨[17,17,15,7],0x5,0x1001001001001,421⟩,
  ⟨[17,17,15,8],0x5,0x1001001001001,422⟩,
  ⟨[17,17,15,9],0x5,0x5001001001001,423⟩,
  ⟨[17,17,15,10],0x4,0x1001001001,424⟩,
  ⟨[17,17,15,11],0x4,0x1001001001,425⟩,
  ⟨[17,17,15,12],0x4,0x5001001001,426⟩,
  ⟨[17,17,15,13],0x4,0x5001001001,427⟩,
  ⟨[17,17,15,14],0x4,0x18001001001,428⟩,
  ⟨[17,17,15,15],0x3,0x1001001,429⟩,
  ⟨[17,17,16,7],0x5,0x1001001001001,430⟩,
  ⟨[17,17,16,8],0x5,0x1001001001001,431⟩]
def gateData91 : Array RowGate := #[
  ⟨[17,17,16,9],0x4,0x1001001001,432⟩,
  ⟨[17,17,16,10],0x4,0x5001001001,433⟩,
  ⟨[17,17,16,11],0x4,0x1001001001,434⟩,
  ⟨[17,17,16,12],0x4,0x5001001001,435⟩,
  ⟨[17,17,16,13],0x4,0x5001001001,436⟩,
  ⟨[17,17,16,14],0x3,0x5001001,437⟩,
  ⟨[17,17,17,6],0x5,0x1001001001001,440⟩,
  ⟨[17,17,17,7],0x5,0x1001001001001,441⟩,
  ⟨[17,17,17,8],0x4,0x1001001001,442⟩,
  ⟨[17,17,17,9],0x4,0x5001001001,443⟩,
  ⟨[17,17,17,10],0x4,0x1001001001,444⟩,
  ⟨[17,17,17,11],0x4,0x5001001001,445⟩,
  ⟨[17,17,17,12],0x4,0x5001001001,446⟩,
  ⟨[17,17,17,13],0x3,0x1001001,447⟩,
  ⟨[18,10,10,10],0x7,0x1001001001001001001,278⟩,
  ⟨[18,11,10,10],0x7,0x1001001001001001001,279⟩]
def gateData92 : Array RowGate := #[
  ⟨[18,11,11,9],0x7,0x1001001001001001001,280⟩,
  ⟨[18,11,11,10],0x6,0x1001001001001001,281⟩,
  ⟨[18,11,11,11],0x6,0x1001001001001001,282⟩,
  ⟨[18,12,10,10],0x6,0x1001001001001001,283⟩,
  ⟨[18,12,11,9],0x6,0x1001001001001001,284⟩,
  ⟨[18,12,11,10],0x6,0x1001001001001001,285⟩,
  ⟨[18,12,11,11],0x6,0x1001001001001001,286⟩,
  ⟨[18,12,12,9],0x6,0x1001001001001001,287⟩,
  ⟨[18,12,12,10],0x6,0x1001001001001001,288⟩,
  ⟨[18,12,12,11],0x6,0x5001001001001001,289⟩,
  ⟨[18,12,12,12],0x5,0x1001001001001,290⟩,
  ⟨[18,13,10,10],0x6,0x1001001001001001,291⟩,
  ⟨[18,13,11,9],0x6,0x1001001001001001,292⟩,
  ⟨[18,13,11,10],0x6,0x1001001001001001,293⟩,
  ⟨[18,13,11,11],0x6,0x5001001001001001,294⟩,
  ⟨[18,13,12,9],0x6,0x1001001001001001,295⟩]
def gateData93 : Array RowGate := #[
  ⟨[18,13,12,10],0x6,0x1001001001001001,296⟩,
  ⟨[18,13,12,11],0x5,0x1001001001001,297⟩,
  ⟨[18,13,12,12],0x5,0x5001001001001,298⟩,
  ⟨[18,13,13,8],0x6,0x1001001001001001,299⟩,
  ⟨[18,13,13,9],0x6,0x1001001001001001,300⟩,
  ⟨[18,13,13,10],0x5,0x1001001001001,301⟩,
  ⟨[18,13,13,11],0x5,0x1001001001001,302⟩,
  ⟨[18,13,13,12],0x5,0x1001001001001,303⟩,
  ⟨[18,13,13,13],0x5,0x5001001001001,304⟩,
  ⟨[18,14,10,10],0x6,0x1001001001001001,305⟩,
  ⟨[18,14,11,9],0x6,0x1001001001001001,306⟩,
  ⟨[18,14,11,10],0x6,0x1001001001001001,307⟩,
  ⟨[18,14,11,11],0x5,0x1001001001001,308⟩,
  ⟨[18,14,12,9],0x6,0x1001001001001001,309⟩,
  ⟨[18,14,12,10],0x5,0x1001001001001,310⟩,
  ⟨[18,14,12,11],0x5,0x1001001001001,311⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,14,12,12],0x5,0x1001001001001,312⟩,
  ⟨[18,14,13,8],0x6,0x1001001001001001,313⟩,
  ⟨[18,14,13,9],0x5,0x1001001001001,314⟩,
  ⟨[18,14,13,10],0x5,0x1001001001001,315⟩,
  ⟨[18,14,13,11],0x5,0x1001001001001,316⟩,
  ⟨[18,14,13,12],0x5,0x5001001001001,317⟩,
  ⟨[18,14,13,13],0x5,0x5001001001001,318⟩,
  ⟨[18,14,14,7],0x6,0x1001001001001001,319⟩,
  ⟨[18,14,14,8],0x5,0x1001001001001,320⟩,
  ⟨[18,14,14,9],0x5,0x1001001001001,321⟩,
  ⟨[18,14,14,10],0x5,0x1001001001001,322⟩,
  ⟨[18,14,14,11],0x5,0x1001001001001,323⟩,
  ⟨[18,14,14,12],0x5,0x5001001001001,324⟩,
  ⟨[18,14,14,13],0x4,0x1001001001,325⟩,
  ⟨[18,14,14,14],0x4,0x5001001001,326⟩,
  ⟨[18,15,10,10],0x6,0x1001001001001001,327⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,15,11,9],0x6,0x1001001001001001,328⟩,
  ⟨[18,15,11,10],0x5,0x1001001001001,329⟩,
  ⟨[18,15,11,11],0x5,0x1001001001001,330⟩,
  ⟨[18,15,12,9],0x5,0x1001001001001,331⟩,
  ⟨[18,15,12,10],0x5,0x1001001001001,332⟩,
  ⟨[18,15,12,11],0x5,0x1001001001001,333⟩,
  ⟨[18,15,12,12],0x5,0x5001001001001,334⟩,
  ⟨[18,15,13,8],0x5,0x1001001001001,335⟩,
  ⟨[18,15,13,9],0x5,0x1001001001001,336⟩,
  ⟨[18,15,13,10],0x5,0x1001001001001,337⟩,
  ⟨[18,15,13,11],0x5,0x1001001001001,338⟩,
  ⟨[18,15,13,12],0x5,0x5001001001001,339⟩,
  ⟨[18,15,13,13],0x4,0x1001001001,340⟩,
  ⟨[18,15,14,7],0x5,0x1001001001001,341⟩,
  ⟨[18,15,14,8],0x5,0x1001001001001,342⟩,
  ⟨[18,15,14,9],0x5,0x1001001001001,343⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,15,14,10],0x5,0x1001001001001,344⟩,
  ⟨[18,15,14,11],0x5,0x5001001001001,345⟩,
  ⟨[18,15,14,12],0x4,0x1001001001,346⟩,
  ⟨[18,15,14,13],0x4,0x5001001001,347⟩,
  ⟨[18,15,14,14],0x4,0x5001001001,348⟩,
  ⟨[18,15,15,7],0x5,0x1001001001001,349⟩,
  ⟨[18,15,15,8],0x5,0x1001001001001,350⟩,
  ⟨[18,15,15,9],0x5,0x1001001001001,351⟩,
  ⟨[18,15,15,10],0x5,0x5001001001001,352⟩,
  ⟨[18,15,15,11],0x4,0x1001001001,353⟩,
  ⟨[18,15,15,12],0x4,0x5001001001,354⟩,
  ⟨[18,15,15,13],0x4,0x5001001001,355⟩,
  ⟨[18,15,15,14],0x4,0x5001001001,356⟩,
  ⟨[18,16,10,10],0x5,0x1001001001001,358⟩,
  ⟨[18,16,11,9],0x5,0x1001001001001,359⟩,
  ⟨[18,16,11,10],0x5,0x1001001001001,360⟩]
def gateData97 : Array RowGate := #[
  ⟨[18,16,11,11],0x5,0x1001001001001,361⟩,
  ⟨[18,16,12,9],0x5,0x1001001001001,362⟩,
  ⟨[18,16,12,10],0x5,0x1001001001001,363⟩,
  ⟨[18,16,12,11],0x5,0x1001001001001,364⟩,
  ⟨[18,16,12,12],0x5,0x5001001001001,365⟩,
  ⟨[18,16,13,8],0x5,0x1001001001001,366⟩,
  ⟨[18,16,13,9],0x5,0x1001001001001,367⟩,
  ⟨[18,16,13,10],0x5,0x1001001001001,368⟩,
  ⟨[18,16,13,11],0x5,0x5001001001001,369⟩,
  ⟨[18,16,13,12],0x4,0x1001001001,370⟩,
  ⟨[18,16,13,13],0x4,0x1001001001,371⟩,
  ⟨[18,16,14,7],0x5,0x1001001001001,372⟩,
  ⟨[18,16,14,8],0x5,0x1001001001001,373⟩,
  ⟨[18,16,14,9],0x5,0x1001001001001,374⟩,
  ⟨[18,16,14,10],0x5,0x1001001001001,375⟩,
  ⟨[18,16,14,11],0x4,0x1001001001,376⟩]
def gateData98 : Array RowGate := #[
  ⟨[18,16,14,12],0x4,0x5001001001,377⟩,
  ⟨[18,16,14,13],0x4,0x5001001001,378⟩,
  ⟨[18,16,14,14],0x4,0x5005001001,379⟩,
  ⟨[18,16,15,7],0x5,0x1001001001001,380⟩,
  ⟨[18,16,15,8],0x5,0x1001001001001,381⟩,
  ⟨[18,16,15,9],0x5,0x5001001001001,382⟩,
  ⟨[18,16,15,10],0x4,0x1001001001,383⟩,
  ⟨[18,16,15,11],0x4,0x1001001001,384⟩,
  ⟨[18,16,15,12],0x4,0x5001001001,385⟩,
  ⟨[18,16,15,13],0x4,0x5001001001,386⟩,
  ⟨[18,16,16,7],0x5,0x1001001001001,389⟩,
  ⟨[18,16,16,8],0x5,0x1001001001001,390⟩,
  ⟨[18,16,16,9],0x4,0x1001001001,391⟩,
  ⟨[18,16,16,10],0x4,0x1001001001,392⟩,
  ⟨[18,16,16,11],0x4,0x5001001001,393⟩,
  ⟨[18,16,16,12],0x4,0x5001001001,394⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,17,10,10],0x5,0x1001001001001,399⟩,
  ⟨[18,17,11,9],0x5,0x1001001001001,400⟩,
  ⟨[18,17,11,10],0x5,0x1001001001001,401⟩,
  ⟨[18,17,11,11],0x5,0x1001001001001,402⟩,
  ⟨[18,17,12,9],0x5,0x1001001001001,403⟩,
  ⟨[18,17,12,10],0x5,0x1001001001001,404⟩,
  ⟨[18,17,12,11],0x5,0x5001001001001,405⟩,
  ⟨[18,17,12,12],0x4,0x1001001001,406⟩,
  ⟨[18,17,13,8],0x5,0x1001001001001,407⟩,
  ⟨[18,17,13,9],0x5,0x1001001001001,408⟩,
  ⟨[18,17,13,10],0x5,0x5001001001001,409⟩,
  ⟨[18,17,13,11],0x4,0x1001001001,410⟩,
  ⟨[18,17,13,12],0x4,0x1001001001,411⟩,
  ⟨[18,17,13,13],0x4,0x5001001001,412⟩,
  ⟨[18,17,14,7],0x5,0x1001001001001,413⟩,
  ⟨[18,17,14,8],0x5,0x1001001001001,414⟩]
def gateData100 : Array RowGate := #[
  ⟨[18,17,14,9],0x5,0x1001001001001,415⟩,
  ⟨[18,17,14,10],0x4,0x1001001001,416⟩,
  ⟨[18,17,14,11],0x4,0x1001001001,417⟩,
  ⟨[18,17,14,12],0x4,0x5001001001,418⟩,
  ⟨[18,17,14,13],0x4,0x5001001001,419⟩,
  ⟨[18,17,15,7],0x5,0x1001001001001,421⟩,
  ⟨[18,17,15,8],0x5,0x1001001001001,422⟩,
  ⟨[18,17,15,9],0x4,0x1001001001,423⟩,
  ⟨[18,17,15,10],0x4,0x1001001001,424⟩,
  ⟨[18,17,15,11],0x4,0x1001001001,425⟩,
  ⟨[18,17,15,12],0x4,0x5001001001,426⟩,
  ⟨[18,17,16,7],0x5,0x1001001001001,430⟩,
  ⟨[18,17,16,8],0x4,0x1001001001,431⟩,
  ⟨[18,17,16,9],0x4,0x1001001001,432⟩,
  ⟨[18,17,16,10],0x4,0x5001001001,433⟩,
  ⟨[18,17,16,11],0x4,0x5001001001,434⟩]
def gateData101 : Array RowGate := #[
  ⟨[18,17,17,6],0x5,0x1001001001001,440⟩,
  ⟨[18,17,17,7],0x4,0x1001001001,441⟩,
  ⟨[18,17,17,8],0x4,0x1001001001,442⟩,
  ⟨[18,17,17,9],0x4,0x5001001001,443⟩,
  ⟨[18,17,17,10],0x4,0x5001001001,444⟩,
  ⟨[18,18,10,10],0x5,0x1001001001001,452⟩,
  ⟨[18,18,11,9],0x5,0x1001001001001,453⟩,
  ⟨[18,18,11,10],0x5,0x1001001001001,454⟩,
  ⟨[18,18,11,11],0x5,0x1001001001001,455⟩,
  ⟨[18,18,12,9],0x5,0x1001001001001,456⟩,
  ⟨[18,18,12,10],0x5,0x1001001001001,457⟩,
  ⟨[18,18,12,11],0x4,0x1001001001,458⟩,
  ⟨[18,18,12,12],0x4,0x1001001001,459⟩,
  ⟨[18,18,13,8],0x5,0x1001001001001,460⟩,
  ⟨[18,18,13,9],0x5,0x1001001001001,461⟩,
  ⟨[18,18,13,10],0x4,0x1001001001,462⟩]
def gateData102 : Array RowGate := #[
  ⟨[18,18,13,11],0x4,0x1001001001,463⟩,
  ⟨[18,18,13,12],0x4,0x5001001001,464⟩,
  ⟨[18,18,13,13],0x4,0x5001001001,465⟩,
  ⟨[18,18,14,7],0x5,0x1001001001001,466⟩,
  ⟨[18,18,14,8],0x5,0x1001001001001,467⟩,
  ⟨[18,18,14,9],0x4,0x1001001001,468⟩,
  ⟨[18,18,14,10],0x4,0x1001001001,469⟩,
  ⟨[18,18,14,11],0x4,0x1001001001,470⟩,
  ⟨[18,18,14,12],0x4,0x5001001001,471⟩,
  ⟨[18,18,15,7],0x5,0x1001001001001,474⟩,
  ⟨[18,18,15,8],0x4,0x1001001001,475⟩,
  ⟨[18,18,15,9],0x4,0x1001001001,476⟩,
  ⟨[18,18,15,10],0x4,0x5001001001,477⟩,
  ⟨[18,18,15,11],0x4,0x5001001001,478⟩,
  ⟨[18,18,16,7],0x4,0x1001001001,483⟩,
  ⟨[18,18,16,8],0x4,0x1001001001,484⟩]
def gateData103 : Array RowGate := #[
  ⟨[18,18,16,9],0x4,0x1001001001,485⟩,
  ⟨[18,18,16,10],0x4,0x5001001001,486⟩,
  ⟨[18,18,17,6],0x4,0x1001001001,493⟩,
  ⟨[18,18,17,7],0x4,0x1001001001,494⟩,
  ⟨[18,18,17,8],0x4,0x1001001001,495⟩,
  ⟨[18,18,17,9],0x4,0x5001001001,496⟩,
  ⟨[18,18,18,6],0x4,0x1001001001,505⟩,
  ⟨[18,18,18,7],0x4,0x1001001001,506⟩,
  ⟨[18,18,18,8],0x4,0x5001001001,507⟩,
  ⟨[19,10,10,10],0x7,0x1001001001001001001,278⟩,
  ⟨[19,11,10,10],0x6,0x1001001001001001,279⟩,
  ⟨[19,11,11,9],0x6,0x1001001001001001,280⟩,
  ⟨[19,11,11,10],0x6,0x1001001001001001,281⟩,
  ⟨[19,11,11,11],0x6,0x1001001001001001,282⟩,
  ⟨[19,12,10,10],0x6,0x1001001001001001,283⟩,
  ⟨[19,12,11,9],0x6,0x1001001001001001,284⟩]
def gateData104 : Array RowGate := #[
  ⟨[19,12,11,10],0x6,0x1001001001001001,285⟩,
  ⟨[19,12,11,11],0x6,0x1001001001001001,286⟩,
  ⟨[19,12,12,9],0x6,0x1001001001001001,287⟩,
  ⟨[19,12,12,10],0x6,0x1001001001001001,288⟩,
  ⟨[19,12,12,11],0x5,0x1001001001001,289⟩,
  ⟨[19,12,12,12],0x5,0x1001001001001,290⟩,
  ⟨[19,13,10,10],0x6,0x1001001001001001,291⟩,
  ⟨[19,13,11,9],0x6,0x1001001001001001,292⟩,
  ⟨[19,13,11,10],0x6,0x1001001001001001,293⟩,
  ⟨[19,13,11,11],0x5,0x1001001001001,294⟩,
  ⟨[19,13,12,9],0x6,0x1001001001001001,295⟩,
  ⟨[19,13,12,10],0x5,0x1001001001001,296⟩,
  ⟨[19,13,12,11],0x5,0x1001001001001,297⟩,
  ⟨[19,13,12,12],0x5,0x5001001001001,298⟩,
  ⟨[19,13,13,8],0x6,0x1001001001001001,299⟩,
  ⟨[19,13,13,9],0x5,0x1001001001001,300⟩]
def gateData105 : Array RowGate := #[
  ⟨[19,13,13,10],0x5,0x1001001001001,301⟩,
  ⟨[19,13,13,11],0x5,0x1001001001001,302⟩,
  ⟨[19,13,13,12],0x5,0x5001001001001,303⟩,
  ⟨[19,13,13,13],0x5,0x5001001001001,304⟩,
  ⟨[19,14,10,10],0x6,0x1001001001001001,305⟩,
  ⟨[19,14,11,9],0x6,0x1001001001001001,306⟩,
  ⟨[19,14,11,10],0x5,0x1001001001001,307⟩,
  ⟨[19,14,11,11],0x5,0x1001001001001,308⟩,
  ⟨[19,14,12,9],0x5,0x1001001001001,309⟩,
  ⟨[19,14,12,10],0x5,0x1001001001001,310⟩,
  ⟨[19,14,12,11],0x5,0x1001001001001,311⟩,
  ⟨[19,14,12,12],0x5,0x5001001001001,312⟩,
  ⟨[19,14,13,8],0x5,0x1001001001001,313⟩,
  ⟨[19,14,13,9],0x5,0x1001001001001,314⟩,
  ⟨[19,14,13,10],0x5,0x1001001001001,315⟩,
  ⟨[19,14,13,11],0x5,0x5001001001001,316⟩]
def gateData106 : Array RowGate := #[
  ⟨[19,14,13,12],0x5,0x5001001001001,317⟩,
  ⟨[19,14,13,13],0x4,0x1001001001,318⟩,
  ⟨[19,14,14,7],0x5,0x1001001001001,319⟩,
  ⟨[19,14,14,8],0x5,0x1001001001001,320⟩,
  ⟨[19,14,14,9],0x5,0x1001001001001,321⟩,
  ⟨[19,14,14,10],0x5,0x1001001001001,322⟩,
  ⟨[19,14,14,11],0x5,0x1001001001001,323⟩,
  ⟨[19,14,14,12],0x4,0x1001001001,324⟩,
  ⟨[19,14,14,13],0x4,0x1001001001,325⟩,
  ⟨[19,15,10,10],0x5,0x1001001001001,327⟩,
  ⟨[19,15,11,9],0x5,0x1001001001001,328⟩,
  ⟨[19,15,11,10],0x5,0x1001001001001,329⟩,
  ⟨[19,15,11,11],0x5,0x1001001001001,330⟩,
  ⟨[19,15,12,9],0x5,0x1001001001001,331⟩,
  ⟨[19,15,12,10],0x5,0x1001001001001,332⟩,
  ⟨[19,15,12,11],0x5,0x5001001001001,333⟩]
def gateData107 : Array RowGate := #[
  ⟨[19,15,12,12],0x5,0x5001001001001,334⟩,
  ⟨[19,15,13,8],0x5,0x1001001001001,335⟩,
  ⟨[19,15,13,9],0x5,0x1001001001001,336⟩,
  ⟨[19,15,13,10],0x5,0x5001001001001,337⟩,
  ⟨[19,15,13,11],0x5,0x1001001001001,338⟩,
  ⟨[19,15,13,12],0x4,0x1001001001,339⟩,
  ⟨[19,15,13,13],0x4,0x1001001001,340⟩,
  ⟨[19,15,14,7],0x5,0x1001001001001,341⟩,
  ⟨[19,15,14,8],0x5,0x1001001001001,342⟩,
  ⟨[19,15,14,9],0x5,0x1001001001001,343⟩,
  ⟨[19,15,14,10],0x5,0x1001001001001,344⟩,
  ⟨[19,15,14,11],0x4,0x1001001001,345⟩,
  ⟨[19,15,14,12],0x4,0x1001001001,346⟩,
  ⟨[19,15,15,7],0x5,0x1001001001001,349⟩,
  ⟨[19,15,15,8],0x5,0x1001001001001,350⟩,
  ⟨[19,15,15,9],0x5,0x1001001001001,351⟩]
def gateData108 : Array RowGate := #[
  ⟨[19,15,15,10],0x4,0x1001001001,352⟩,
  ⟨[19,15,15,11],0x4,0x1001001001,353⟩,
  ⟨[19,16,10,10],0x5,0x1001001001001,358⟩,
  ⟨[19,16,11,9],0x5,0x1001001001001,359⟩,
  ⟨[19,16,11,10],0x5,0x1001001001001,360⟩,
  ⟨[19,16,11,11],0x5,0x1001001001001,361⟩,
  ⟨[19,16,12,9],0x5,0x1001001001001,362⟩,
  ⟨[19,16,12,10],0x5,0x1001001001001,363⟩,
  ⟨[19,16,12,11],0x5,0x1001001001001,364⟩,
  ⟨[19,16,12,12],0x4,0x1001001001,365⟩,
  ⟨[19,16,13,8],0x5,0x1001001001001,366⟩,
  ⟨[19,16,13,9],0x5,0x1001001001001,367⟩,
  ⟨[19,16,13,10],0x5,0x1001001001001,368⟩,
  ⟨[19,16,13,11],0x4,0x1001001001,369⟩,
  ⟨[19,16,13,12],0x4,0x1001001001,370⟩,
  ⟨[19,16,14,7],0x5,0x1001001001001,372⟩]
def gateData109 : Array RowGate := #[
  ⟨[19,16,14,8],0x5,0x1001001001001,373⟩,
  ⟨[19,16,14,9],0x5,0x1001001001001,374⟩,
  ⟨[19,16,14,10],0x4,0x1001001001,375⟩,
  ⟨[19,16,14,11],0x4,0x1001001001,376⟩,
  ⟨[19,16,15,7],0x5,0x1001001001001,380⟩,
  ⟨[19,16,15,8],0x5,0x1001001001001,381⟩,
  ⟨[19,16,15,9],0x4,0x1001001001,382⟩,
  ⟨[19,16,15,10],0x4,0x1001001001,383⟩,
  ⟨[19,16,16,7],0x5,0x1001001001001,389⟩,
  ⟨[19,16,16,8],0x4,0x1001001001,390⟩,
  ⟨[19,16,16,9],0x4,0x1001001001,391⟩,
  ⟨[19,17,10,10],0x5,0x1001001001001,399⟩,
  ⟨[19,17,11,9],0x5,0x1001001001001,400⟩,
  ⟨[19,17,11,10],0x5,0x1001001001001,401⟩,
  ⟨[19,17,11,11],0x5,0x1001001001001,402⟩,
  ⟨[19,17,12,9],0x5,0x1001001001001,403⟩]
def gateData110 : Array RowGate := #[
  ⟨[19,17,12,10],0x5,0x1001001001001,404⟩,
  ⟨[19,17,12,11],0x4,0x1001001001,405⟩,
  ⟨[19,17,12,12],0x4,0x1001001001,406⟩,
  ⟨[19,17,13,8],0x5,0x1001001001001,407⟩,
  ⟨[19,17,13,9],0x5,0x1001001001001,408⟩,
  ⟨[19,17,13,10],0x4,0x1001001001,409⟩,
  ⟨[19,17,13,11],0x4,0x1001001001,410⟩,
  ⟨[19,17,14,7],0x5,0x1001001001001,413⟩,
  ⟨[19,17,14,8],0x5,0x1001001001001,414⟩,
  ⟨[19,17,14,9],0x4,0x1001001001,415⟩,
  ⟨[19,17,14,10],0x4,0x1001001001,416⟩,
  ⟨[19,17,15,7],0x5,0x1001001001001,421⟩,
  ⟨[19,17,15,8],0x4,0x1001001001,422⟩,
  ⟨[19,17,15,9],0x4,0x1001001001,423⟩,
  ⟨[19,17,16,7],0x4,0x1001001001,430⟩,
  ⟨[19,17,16,8],0x4,0x1001001001,431⟩]
def gateData111 : Array RowGate := #[
  ⟨[19,17,17,6],0x4,0x1001001001,440⟩,
  ⟨[19,17,17,7],0x4,0x1001001001,441⟩,
  ⟨[19,18,10,10],0x5,0x1001001001001,452⟩,
  ⟨[19,18,11,9],0x5,0x1001001001001,453⟩,
  ⟨[19,18,11,10],0x5,0x1001001001001,454⟩,
  ⟨[19,18,11,11],0x4,0x1001001001,455⟩,
  ⟨[19,18,12,9],0x5,0x1001001001001,456⟩,
  ⟨[19,18,12,10],0x4,0x1001001001,457⟩,
  ⟨[19,18,12,11],0x4,0x1001001001,458⟩,
  ⟨[19,18,13,8],0x5,0x1001001001001,460⟩,
  ⟨[19,18,13,9],0x4,0x1001001001,461⟩,
  ⟨[19,18,13,10],0x4,0x1001001001,462⟩,
  ⟨[19,18,14,7],0x5,0x1001001001001,466⟩,
  ⟨[19,18,14,8],0x4,0x1001001001,467⟩,
  ⟨[19,18,14,9],0x4,0x1001001001,468⟩,
  ⟨[19,18,15,7],0x4,0x1001001001,474⟩]
def gateData112 : Array RowGate := #[
  ⟨[19,18,15,8],0x4,0x1001001001,475⟩,
  ⟨[19,18,16,7],0x4,0x1001001001,483⟩,
  ⟨[19,18,17,6],0x4,0x1001001001,493⟩,
  ⟨[19,19,10,10],0x5,0x1001001001001,518⟩,
  ⟨[19,19,11,9],0x5,0x1001001001001,519⟩,
  ⟨[19,19,11,10],0x4,0x1001001001,520⟩,
  ⟨[19,19,11,11],0x4,0x1001001001,521⟩,
  ⟨[19,19,12,9],0x4,0x1001001001,522⟩,
  ⟨[19,19,12,10],0x4,0x1001001001,523⟩,
  ⟨[19,19,13,8],0x4,0x1001001001,526⟩,
  ⟨[19,19,13,9],0x4,0x1001001001,527⟩,
  ⟨[19,19,14,7],0x4,0x1001001001,532⟩,
  ⟨[19,19,14,8],0x4,0x1001001001,533⟩,
  ⟨[19,19,15,7],0x4,0x1001001001,540⟩,
  ⟨[20,10,10,10],0x6,0x1001001001001001,278⟩,
  ⟨[20,11,10,10],0x6,0x1001001001001001,279⟩]
def gateData113 : Array RowGate := #[
  ⟨[20,11,11,9],0x6,0x1001001001001001,280⟩,
  ⟨[20,11,11,10],0x6,0x1001001001001001,281⟩,
  ⟨[20,11,11,11],0x6,0x5001001001001001,282⟩,
  ⟨[20,12,10,10],0x6,0x1001001001001001,283⟩,
  ⟨[20,12,11,9],0x6,0x1001001001001001,284⟩,
  ⟨[20,12,11,10],0x6,0x1001001001001001,285⟩,
  ⟨[20,12,11,11],0x5,0x1001001001001,286⟩,
  ⟨[20,12,12,9],0x6,0x1001001001001001,287⟩,
  ⟨[20,12,12,10],0x5,0x1001001001001,288⟩,
  ⟨[20,12,12,11],0x5,0x1001001001001,289⟩,
  ⟨[20,12,12,12],0x5,0x1001001001001,290⟩,
  ⟨[20,13,10,10],0x6,0x1001001001001001,291⟩,
  ⟨[20,13,11,9],0x6,0x1001001001001001,292⟩,
  ⟨[20,13,11,10],0x5,0x1001001001001,293⟩,
  ⟨[20,13,11,11],0x5,0x1001001001001,294⟩,
  ⟨[20,13,12,9],0x5,0x1001001001001,295⟩]
def gateData114 : Array RowGate := #[
  ⟨[20,13,12,10],0x5,0x1001001001001,296⟩,
  ⟨[20,13,12,11],0x5,0x1001001001001,297⟩,
  ⟨[20,13,12,12],0x5,0x5001001001001,298⟩,
  ⟨[20,13,13,8],0x5,0x1001001001001,299⟩,
  ⟨[20,13,13,9],0x5,0x1001001001001,300⟩,
  ⟨[20,13,13,10],0x5,0x1001001001001,301⟩,
  ⟨[20,13,13,11],0x5,0x1001001001001,302⟩,
  ⟨[20,13,13,12],0x5,0x5001001001001,303⟩,
  ⟨[20,14,10,10],0x5,0x1001001001001,305⟩,
  ⟨[20,14,11,9],0x5,0x1001001001001,306⟩,
  ⟨[20,14,11,10],0x5,0x1001001001001,307⟩,
  ⟨[20,14,11,11],0x5,0x1001001001001,308⟩,
  ⟨[20,14,12,9],0x5,0x1001001001001,309⟩,
  ⟨[20,14,12,10],0x5,0x1001001001001,310⟩,
  ⟨[20,14,12,11],0x5,0x1001001001001,311⟩,
  ⟨[20,14,12,12],0x5,0x5001001001001,312⟩]
def gateData115 : Array RowGate := #[
  ⟨[20,14,13,8],0x5,0x1001001001001,313⟩,
  ⟨[20,14,13,9],0x5,0x1001001001001,314⟩,
  ⟨[20,14,13,10],0x5,0x1001001001001,315⟩,
  ⟨[20,14,13,11],0x5,0x5001001001001,316⟩,
  ⟨[20,14,14,7],0x5,0x1001001001001,319⟩,
  ⟨[20,14,14,8],0x5,0x1001001001001,320⟩,
  ⟨[20,14,14,9],0x5,0x1001001001001,321⟩,
  ⟨[20,14,14,10],0x5,0x1001001001001,322⟩,
  ⟨[20,15,10,10],0x5,0x1001001001001,327⟩,
  ⟨[20,15,11,9],0x5,0x1001001001001,328⟩,
  ⟨[20,15,11,10],0x5,0x1001001001001,329⟩,
  ⟨[20,15,11,11],0x5,0x1001001001001,330⟩,
  ⟨[20,15,12,9],0x5,0x1001001001001,331⟩,
  ⟨[20,15,12,10],0x5,0x1001001001001,332⟩,
  ⟨[20,15,12,11],0x5,0x5001001001001,333⟩,
  ⟨[20,15,13,8],0x5,0x1001001001001,335⟩]
def gateData116 : Array RowGate := #[
  ⟨[20,15,13,9],0x5,0x1001001001001,336⟩,
  ⟨[20,15,13,10],0x5,0x5001001001001,337⟩,
  ⟨[20,15,14,7],0x5,0x1001001001001,341⟩,
  ⟨[20,15,14,8],0x5,0x1001001001001,342⟩,
  ⟨[20,15,14,9],0x5,0x1001001001001,343⟩,
  ⟨[20,15,15,7],0x5,0x1001001001001,349⟩,
  ⟨[20,15,15,8],0x5,0x1001001001001,350⟩,
  ⟨[20,16,10,10],0x5,0x1001001001001,358⟩,
  ⟨[20,16,11,9],0x5,0x1001001001001,359⟩,
  ⟨[20,16,11,10],0x5,0x1001001001001,360⟩,
  ⟨[20,16,11,11],0x5,0x1001001001001,361⟩,
  ⟨[20,16,12,9],0x5,0x1001001001001,362⟩,
  ⟨[20,16,12,10],0x5,0x1001001001001,363⟩,
  ⟨[20,16,13,8],0x5,0x1001001001001,366⟩,
  ⟨[20,16,13,9],0x5,0x1001001001001,367⟩,
  ⟨[20,16,14,7],0x5,0x1001001001001,372⟩]
def gateData117 : Array RowGate := #[
  ⟨[20,16,14,8],0x5,0x1001001001001,373⟩,
  ⟨[20,16,15,7],0x5,0x1001001001001,380⟩,
  ⟨[20,17,10,10],0x5,0x1001001001001,399⟩,
  ⟨[20,17,11,9],0x5,0x1001001001001,400⟩,
  ⟨[20,17,11,10],0x5,0x1001001001001,401⟩,
  ⟨[20,17,12,9],0x5,0x1001001001001,403⟩,
  ⟨[20,17,13,8],0x5,0x1001001001001,407⟩,
  ⟨[20,17,14,7],0x5,0x1001001001001,413⟩,
  ⟨[20,18,10,10],0x5,0x1001001001001,452⟩,
  ⟨[20,18,11,9],0x5,0x1001001001001,453⟩,
  ⟨[21,10,10,10],0x6,0x1001001001001001,278⟩,
  ⟨[21,11,10,10],0x6,0x1001001001001001,279⟩,
  ⟨[21,11,11,9],0x6,0x1001001001001001,280⟩,
  ⟨[21,11,11,10],0x6,0x1001001001001001,281⟩,
  ⟨[21,11,11,11],0x5,0x1001001001001,282⟩,
  ⟨[21,12,10,10],0x6,0x1001001001001001,283⟩]
def gateData118 : Array RowGate := #[
  ⟨[21,12,11,9],0x6,0x1001001001001001,284⟩,
  ⟨[21,12,11,10],0x5,0x1001001001001,285⟩,
  ⟨[21,12,11,11],0x5,0x1001001001001,286⟩,
  ⟨[21,12,12,9],0x5,0x1001001001001,287⟩,
  ⟨[21,12,12,10],0x5,0x1001001001001,288⟩,
  ⟨[21,12,12,11],0x5,0x1001001001001,289⟩,
  ⟨[21,13,10,10],0x5,0x1001001001001,291⟩,
  ⟨[21,13,11,9],0x5,0x1001001001001,292⟩,
  ⟨[21,13,11,10],0x5,0x1001001001001,293⟩,
  ⟨[21,13,11,11],0x5,0x1001001001001,294⟩,
  ⟨[21,13,12,9],0x5,0x1001001001001,295⟩,
  ⟨[21,13,12,10],0x5,0x1001001001001,296⟩,
  ⟨[21,13,13,8],0x5,0x1001001001001,299⟩,
  ⟨[21,13,13,9],0x5,0x1001001001001,300⟩,
  ⟨[21,14,10,10],0x5,0x1001001001001,305⟩,
  ⟨[21,14,11,9],0x5,0x1001001001001,306⟩]
def gateData119 : Array RowGate := #[
  ⟨[21,14,11,10],0x5,0x1001001001001,307⟩,
  ⟨[21,14,12,9],0x5,0x1001001001001,309⟩,
  ⟨[21,14,13,8],0x5,0x1001001001001,313⟩,
  ⟨[21,14,14,7],0x5,0x1001001001001,319⟩,
  ⟨[21,15,10,10],0x5,0x1001001001001,327⟩,
  ⟨[21,15,11,9],0x5,0x1001001001001,328⟩,
  ⟨[22,10,10,10],0x6,0x1001001001001001,278⟩,
  ⟨[22,11,10,10],0x6,0x1001001001001001,279⟩,
  ⟨[22,11,11,9],0x6,0x1001001001001001,280⟩,
  ⟨[22,11,11,10],0x5,0x1001001001001,281⟩,
  ⟨[22,12,10,10],0x5,0x1001001001001,283⟩,
  ⟨[22,12,11,9],0x5,0x1001001001001,284⟩,
  ⟨[10,10,10,10,10],0x201409,0x3001b03003006a01b01b005005005005001001001001001,1007⟩,
  ⟨[11,10,10,10,10],0x201408,0x3001b03003001b01b01b005005005001001001001001,1007⟩,
  ⟨[11,11,10,10,10],0x101007,0x1b03003001b01b005005005001001001001,1008⟩,
  ⟨[11,11,11,10,10],0x101007,0x1b03003001b01b005005005001001001001,1009⟩]
def gateData120 : Array RowGate := #[
  ⟨[11,11,11,11,9],0x101007,0x1b03003001b01b005005005001001001001,1010⟩,
  ⟨[11,11,11,11,10],0xc07,0x3001b01b005005005001001001001,1011⟩,
  ⟨[11,11,11,11,11],0xc07,0x3006a01b005005005001001001001,1012⟩,
  ⟨[12,10,10,10,10],0x101007,0x1503101b01b015005005005001001001001,1007⟩,
  ⟨[12,11,10,10,10],0x1007,0x3003001b01b005005005001001001001,1008⟩,
  ⟨[12,11,11,10,10],0x1007,0x3003001b01b005005005001001001001,1009⟩,
  ⟨[12,11,11,11,9],0x1007,0x3003001b01b005005005001001001001,1010⟩,
  ⟨[12,11,11,11,10],0xc06,0x3001b01b005005001001001001,1011⟩,
  ⟨[12,11,11,11,11],0xc06,0x3001b01b005005001001001001,1012⟩,
  ⟨[12,12,10,10,10],0xc07,0x3001b01b086005005005001001001,1013⟩,
  ⟨[12,12,11,10,10],0xc06,0x3001b01b005005001001001001,1014⟩,
  ⟨[12,12,11,11,9],0x1007,0x7903001b01b005005005001001001001,1015⟩,
  ⟨[12,12,11,11,10],0xc06,0x4f01b01b005005005001001001,1016⟩,
  ⟨[12,12,11,11,11],0xc06,0x4f03001b018005005001001001,1017⟩,
  ⟨[12,12,12,10,10],0xc06,0x4f01b01b005005005001001001,1018⟩,
  ⟨[12,12,12,11,9],0xc07,0x3001b01b018005005001001001001,1019⟩]
def gateData121 : Array RowGate := #[
  ⟨[12,12,12,11,10],0xc06,0x4f03001b018005005001001001,1020⟩,
  ⟨[12,12,12,11,11],0x806,0x3001b005005005001001001,1021⟩,
  ⟨[12,12,12,12,9],0xc06,0x4f03001b018005005001001001,1022⟩,
  ⟨[12,12,12,12,10],0x806,0x3001b005005005001001001,1023⟩,
  ⟨[12,12,12,12,11],0x805,0x4f01b005005001001001,1024⟩,
  ⟨[12,12,12,12,12],0x805,0xbb06a005005001001001,1025⟩,
  ⟨[12,14,12,10,10],0x805,0x4f01b005005001001001,1058⟩,
  ⟨[13,10,10,10,10],0x1007,0x31031015015005005005001001001001,1007⟩,
  ⟨[13,11,10,10,10],0xc07,0x31015015005005005001001001001,1008⟩,
  ⟨[13,11,11,10,10],0xc07,0x3101b015005005005001001001001,1009⟩,
  ⟨[13,11,11,11,9],0xc07,0x3101b015005005005001001001001,1010⟩,
  ⟨[13,11,11,11,10],0xc06,0x3001b01b005005005001001001,1011⟩,
  ⟨[13,11,11,11,11],0xc06,0x3001b01b005005005001001001,1012⟩,
  ⟨[13,12,10,10,10],0xc06,0xba01b015005005005001001001,1013⟩,
  ⟨[13,12,11,10,10],0xc06,0x3001b01b005005005001001001,1014⟩,
  ⟨[13,12,11,11,9],0xc07,0x3001b01b005005005005001001001,1015⟩]
def gateData122 : Array RowGate := #[
  ⟨[13,12,11,11,10],0xc06,0x7901b01b005005005001001001,1016⟩,
  ⟨[13,12,11,11,11],0xc05,0x4f03001b005005001001001,1017⟩,
  ⟨[13,12,12,10,10],0xc06,0x7901b01b005005005001001001,1018⟩,
  ⟨[13,12,12,11,9],0xc06,0x3001b01b005005005001001001,1019⟩,
  ⟨[13,12,12,11,10],0xc05,0x4f03001b005005001001001,1020⟩,
  ⟨[13,12,12,11,11],0x805,0x3001b005005001001001,1021⟩,
  ⟨[13,12,12,12,9],0xc05,0x4f03001b005005001001001,1022⟩,
  ⟨[13,12,12,12,10],0x805,0x3001b005005001001001,1023⟩,
  ⟨[13,12,12,12,11],0x4,0x5001001001,1024⟩,
  ⟨[13,12,12,12,12],0x4,0x5001001001,1025⟩,
  ⟨[13,13,10,10,10],0x5,0x5005001001001,1026⟩,
  ⟨[13,13,11,10,10],0x806,0x3001b086005005001001001,1027⟩,
  ⟨[13,13,11,11,9],0xc06,0x7901b01b005005005001001001,1028⟩,
  ⟨[13,13,11,11,10],0x805,0x3001b005005001001001,1029⟩,
  ⟨[13,13,11,11,11],0x805,0x4f01b018005001001001,1030⟩,
  ⟨[13,13,12,10,10],0x805,0x3001b005005001001001,1031⟩]
def gateData123 : Array RowGate := #[
  ⟨[13,13,12,11,9],0xc05,0x4f03001b005005001001001,1032⟩,
  ⟨[13,13,12,11,10],0x805,0x4f01b018005001001001,1033⟩,
  ⟨[13,13,12,11,11],0x4,0x5001001001,1034⟩,
  ⟨[13,13,12,12,9],0x805,0x3001b005005001001001,1035⟩,
  ⟨[13,13,12,12,10],0x4,0x5001001001,1036⟩,
  ⟨[13,13,12,12,11],0x4,0x5001001001,1037⟩,
  ⟨[13,13,12,12,12],0x4,0x5005001001,1038⟩,
  ⟨[13,13,13,10,10],0x805,0x4f01b018005001001001,1039⟩,
  ⟨[13,13,13,11,9],0xc05,0x4f03001b005005001001001,1040⟩,
  ⟨[13,13,13,11,10],0x4,0x5001001001,1041⟩,
  ⟨[13,13,13,11,11],0x4,0x5001001001,1042⟩,
  ⟨[13,13,13,12,9],0x4,0x5001001001,1043⟩,
  ⟨[13,13,13,12,10],0x4,0x5001001001,1044⟩,
  ⟨[13,13,13,12,11],0x4,0x5001001001,1045⟩,
  ⟨[13,13,13,12,12],0x4,0x5005001001,1046⟩,
  ⟨[13,13,13,13,8],0x4,0x5001001001,1047⟩]
def gateData124 : Array RowGate := #[
  ⟨[13,13,13,13,9],0x4,0x5001001001,1048⟩,
  ⟨[13,13,13,13,10],0x4,0x5005001001,1049⟩,
  ⟨[13,13,13,13,11],0x4,0x5005001001,1050⟩,
  ⟨[13,13,13,13,12],0x3,0x5001001,1051⟩,
  ⟨[13,13,13,13,13],0x3,0x5001001,1052⟩,
  ⟨[14,10,10,10,10],0x1007,0x31031015015005005005001001001001,1007⟩,
  ⟨[14,11,10,10,10],0x5,0x5001001001001,1008⟩,
  ⟨[14,11,11,10,10],0x5,0x5001001001001,1009⟩,
  ⟨[14,11,11,11,9],0x5,0x5001001001001,1010⟩,
  ⟨[14,11,11,11,10],0x5,0x5005001001001,1011⟩,
  ⟨[14,11,11,11,11],0x5,0x5005001001001,1012⟩,
  ⟨[14,12,10,10,10],0x5,0x5005001001001,1013⟩,
  ⟨[14,12,11,10,10],0x5,0x5005001001001,1014⟩,
  ⟨[14,12,11,11,9],0x5,0x5005001001001,1015⟩,
  ⟨[14,12,11,11,10],0x5,0x5005001001001,1016⟩,
  ⟨[14,12,11,11,11],0x4,0x5001001001,1017⟩]
def gateData125 : Array RowGate := #[
  ⟨[14,12,12,10,10],0x5,0x5005001001001,1018⟩,
  ⟨[14,12,12,11,9],0x5,0x5005001001001,1019⟩,
  ⟨[14,12,12,11,10],0x4,0x5001001001,1020⟩,
  ⟨[14,12,12,11,11],0x4,0x5001001001,1021⟩,
  ⟨[14,12,12,12,9],0x4,0x5001001001,1022⟩,
  ⟨[14,12,12,12,10],0x4,0x5001001001,1023⟩,
  ⟨[14,12,12,12,11],0x4,0x5005001001,1024⟩,
  ⟨[14,12,12,12,12],0x4,0x5001001001,1025⟩,
  ⟨[14,13,10,10,10],0x5,0x5005001001001,1026⟩,
  ⟨[14,13,11,10,10],0x5,0x5005001001001,1027⟩,
  ⟨[14,13,11,11,9],0x5,0x5005001001001,1028⟩,
  ⟨[14,13,11,11,10],0x4,0x5001001001,1029⟩,
  ⟨[14,13,11,11,11],0x4,0x5005001001,1030⟩,
  ⟨[14,13,12,10,10],0x4,0x5001001001,1031⟩,
  ⟨[14,13,12,11,9],0x4,0x5001001001,1032⟩,
  ⟨[14,13,12,11,10],0x4,0x5005001001,1033⟩]
def gateData126 : Array RowGate := #[
  ⟨[14,13,12,11,11],0x4,0x5005001001,1034⟩,
  ⟨[14,13,12,12,9],0x4,0x5001001001,1035⟩,
  ⟨[14,13,12,12,10],0x4,0x5005001001,1036⟩,
  ⟨[14,13,12,12,11],0x4,0x5001001001,1037⟩,
  ⟨[14,13,12,12,12],0x4,0x18005001001,1038⟩,
  ⟨[14,13,13,10,10],0x4,0x5005001001,1039⟩,
  ⟨[14,13,13,11,9],0x4,0x5001001001,1040⟩,
  ⟨[14,13,13,11,10],0x4,0x5005001001,1041⟩,
  ⟨[14,13,13,11,11],0x4,0x5001001001,1042⟩,
  ⟨[14,13,13,12,9],0x4,0x5001001001,1043⟩,
  ⟨[14,13,13,12,10],0x4,0x5001001001,1044⟩,
  ⟨[14,13,13,12,11],0x4,0x5001001001,1045⟩,
  ⟨[14,13,13,12,12],0x3,0x5001001,1046⟩,
  ⟨[14,13,13,13,8],0x4,0x5001001001,1047⟩,
  ⟨[14,13,13,13,9],0x4,0x5001001001,1048⟩,
  ⟨[14,13,13,13,10],0x4,0x18005001001,1049⟩]
def gateData127 : Array RowGate := #[
  ⟨[14,13,13,13,11],0x3,0x5001001,1050⟩,
  ⟨[14,13,13,13,12],0x3,0x5001001,1051⟩,
  ⟨[14,13,13,13,13],0x3,0x5001001,1052⟩,
  ⟨[14,14,10,10,10],0x5,0x5005001001001,1053⟩,
  ⟨[14,14,11,10,10],0x4,0x5005001001,1054⟩,
  ⟨[14,14,11,11,9],0x4,0x5001001001,1055⟩,
  ⟨[14,14,11,11,10],0x4,0x5005001001,1056⟩,
  ⟨[14,14,11,11,11],0x4,0x5005001001,1057⟩,
  ⟨[14,14,12,10,10],0x4,0x5005001001,1058⟩,
  ⟨[14,14,12,11,9],0x4,0x5001001001,1059⟩,
  ⟨[14,14,12,11,10],0x4,0x5005001001,1060⟩,
  ⟨[14,14,12,11,11],0x404,0x1b005001001001,1061⟩,
  ⟨[14,14,12,12,9],0x4,0x5005001001,1062⟩,
  ⟨[14,14,12,12,10],0x4,0x5001001001,1063⟩,
  ⟨[14,14,12,12,11],0x404,0x1b018005001001,1064⟩,
  ⟨[14,14,12,12,12],0x3,0x5001001,1065⟩]
def gateData128 : Array RowGate := #[
  ⟨[14,14,13,10,10],0x4,0x5005001001,1066⟩,
  ⟨[14,14,13,11,9],0x4,0x5005001001,1067⟩,
  ⟨[14,14,13,11,10],0x4,0x5001001001,1068⟩,
  ⟨[14,14,13,11,11],0x404,0x1b018005001001,1069⟩,
  ⟨[14,14,13,12,9],0x4,0x5001001001,1070⟩,
  ⟨[14,14,13,12,10],0x404,0x1b018005001001,1071⟩,
  ⟨[14,14,13,12,11],0x4,0x5005001001,1072⟩,
  ⟨[14,14,13,12,12],0x3,0x5001001,1073⟩,
  ⟨[14,14,13,13,8],0x4,0x5001001001,1074⟩,
  ⟨[14,14,13,13,9],0x4,0x18005001001,1075⟩,
  ⟨[14,14,13,13,10],0x4,0x18005001001,1076⟩,
  ⟨[14,14,13,13,11],0x3,0x5001001,1077⟩,
  ⟨[14,14,13,13,12],0x3,0x18001001,1078⟩,
  ⟨[14,14,13,13,13],0x3,0x5001001,1079⟩,
  ⟨[14,14,14,10,10],0x4,0x5001001001,1080⟩,
  ⟨[14,14,14,11,9],0x4,0x5001001001,1081⟩]
def gateData129 : Array RowGate := #[
  ⟨[14,14,14,11,10],0x404,0x1b018005001001,1082⟩,
  ⟨[14,14,14,11,11],0x4,0x5005001001,1083⟩,
  ⟨[14,14,14,12,9],0x4,0x18005001001,1084⟩,
  ⟨[14,14,14,12,10],0x4,0x18005001001,1085⟩,
  ⟨[14,14,14,12,11],0x3,0x5001001,1086⟩,
  ⟨[14,14,14,12,12],0x3,0x18001001,1087⟩,
  ⟨[14,14,14,13,8],0x4,0x5001001001,1088⟩,
  ⟨[14,14,14,13,9],0x3,0x5001001,1089⟩,
  ⟨[14,14,14,13,10],0x3,0x5001001,1090⟩,
  ⟨[14,14,14,13,11],0x3,0x5001001,1091⟩,
  ⟨[14,14,14,13,12],0x3,0x5001001,1092⟩,
  ⟨[14,14,14,13,13],0x3,0x18001001,1093⟩,
  ⟨[14,14,14,14,7],0x4,0x18005001001,1094⟩,
  ⟨[14,14,14,14,8],0x3,0x5001001,1095⟩,
  ⟨[14,14,14,14,9],0x3,0x5001001,1096⟩,
  ⟨[14,14,14,14,10],0x3,0x5001001,1097⟩]
def gateData130 : Array RowGate := #[
  ⟨[14,14,14,14,11],0x3,0x5001001,1098⟩,
  ⟨[14,14,14,14,12],0x3,0x18001001,1099⟩,
  ⟨[14,14,14,14,13],0x3,0x18001001,1100⟩,
  ⟨[15,10,10,10,10],0x5,0x5001001001001,1007⟩,
  ⟨[15,11,10,10,10],0x5,0x5001001001001,1008⟩,
  ⟨[15,11,11,10,10],0x5,0x5001001001001,1009⟩,
  ⟨[15,11,11,11,9],0x5,0x5001001001001,1010⟩,
  ⟨[15,11,11,11,10],0x5,0x5005001001001,1011⟩,
  ⟨[15,11,11,11,11],0x4,0x5001001001,1012⟩,
  ⟨[15,12,10,10,10],0x5,0x5005001001001,1013⟩,
  ⟨[15,12,11,10,10],0x5,0x5005001001001,1014⟩,
  ⟨[15,12,11,11,9],0x5,0x5005001001001,1015⟩,
  ⟨[15,12,11,11,10],0x4,0x5001001001,1016⟩,
  ⟨[15,12,11,11,11],0x4,0x5001001001,1017⟩,
  ⟨[15,12,12,10,10],0x4,0x5001001001,1018⟩,
  ⟨[15,12,12,11,9],0x4,0x5001001001,1019⟩]
def gateData131 : Array RowGate := #[
  ⟨[15,12,12,11,10],0x4,0x5001001001,1020⟩,
  ⟨[15,12,12,11,11],0x4,0x5001001001,1021⟩,
  ⟨[15,12,12,12,9],0x4,0x5001001001,1022⟩,
  ⟨[15,12,12,12,10],0x4,0x5001001001,1023⟩,
  ⟨[15,12,12,12,11],0x4,0x5005001001,1024⟩,
  ⟨[15,12,12,12,12],0x4,0x5005001001,1025⟩,
  ⟨[15,13,10,10,10],0x5,0x18018001001001,1026⟩,
  ⟨[15,13,11,10,10],0x4,0x5001001001,1027⟩,
  ⟨[15,13,11,11,9],0x4,0x5001001001,1028⟩,
  ⟨[15,13,11,11,10],0x4,0x5001001001,1029⟩,
  ⟨[15,13,11,11,11],0x4,0x5005001001,1030⟩,
  ⟨[15,13,12,10,10],0x4,0x5001001001,1031⟩,
  ⟨[15,13,12,11,9],0x4,0x5001001001,1032⟩,
  ⟨[15,13,12,11,10],0x4,0x5005001001,1033⟩,
  ⟨[15,13,12,11,11],0x4,0x5005001001,1034⟩,
  ⟨[15,13,12,12,9],0x4,0x5001001001,1035⟩]
def gateData132 : Array RowGate := #[
  ⟨[15,13,12,12,10],0x4,0x5005001001,1036⟩,
  ⟨[15,13,12,12,11],0x4,0x5005001001,1037⟩,
  ⟨[15,13,12,12,12],0x3,0x5001001,1038⟩,
  ⟨[15,13,13,10,10],0x4,0x5005001001,1039⟩,
  ⟨[15,13,13,11,9],0x4,0x5001001001,1040⟩,
  ⟨[15,13,13,11,10],0x4,0x5005001001,1041⟩,
  ⟨[15,13,13,11,11],0x4,0x5005001001,1042⟩,
  ⟨[15,13,13,12,9],0x4,0x5001001001,1043⟩,
  ⟨[15,13,13,12,10],0x4,0x5005001001,1044⟩,
  ⟨[15,13,13,12,11],0x3,0x1001001,1045⟩,
  ⟨[15,13,13,12,12],0x3,0x5001001,1046⟩,
  ⟨[15,13,13,13,8],0x4,0x5001001001,1047⟩,
  ⟨[15,13,13,13,9],0x4,0x5005001001,1048⟩,
  ⟨[15,13,13,13,10],0x3,0x5001001,1049⟩,
  ⟨[15,13,13,13,11],0x3,0x5001001,1050⟩,
  ⟨[15,13,13,13,12],0x3,0x5001001,1051⟩]
def gateData133 : Array RowGate := #[
  ⟨[15,13,13,13,13],0x3,0x5001001,1052⟩,
  ⟨[15,14,10,10,10],0x4,0x5001001001,1053⟩,
  ⟨[15,14,11,10,10],0x4,0x5005001001,1054⟩,
  ⟨[15,14,11,11,9],0x4,0x5001001001,1055⟩,
  ⟨[15,14,11,11,10],0x4,0x5005001001,1056⟩,
  ⟨[15,14,11,11,11],0x4,0x5005001001,1057⟩,
  ⟨[15,14,12,10,10],0x4,0x5005001001,1058⟩,
  ⟨[15,14,12,11,9],0x4,0x5001001001,1059⟩,
  ⟨[15,14,12,11,10],0x4,0x5005001001,1060⟩,
  ⟨[15,14,12,11,11],0x4,0x5005001001,1061⟩,
  ⟨[15,14,12,12,9],0x4,0x5005001001,1062⟩,
  ⟨[15,14,12,12,10],0x4,0x5005001001,1063⟩,
  ⟨[15,14,12,12,11],0x3,0x5001001,1064⟩,
  ⟨[15,14,12,12,12],0x3,0x18001001,1065⟩,
  ⟨[15,14,13,10,10],0x4,0x5005001001,1066⟩,
  ⟨[15,14,13,11,9],0x4,0x5005001001,1067⟩]
def gateData134 : Array RowGate := #[
  ⟨[15,14,13,11,10],0x4,0x5005001001,1068⟩,
  ⟨[15,14,13,11,11],0x3,0x5001001,1069⟩,
  ⟨[15,14,13,12,9],0x4,0x5005001001,1070⟩,
  ⟨[15,14,13,12,10],0x3,0x5001001,1071⟩,
  ⟨[15,14,13,12,11],0x3,0x5001001,1072⟩,
  ⟨[15,14,13,12,12],0x3,0x5001001,1073⟩,
  ⟨[15,14,13,13,8],0x4,0x5005001001,1074⟩,
  ⟨[15,14,13,13,9],0x3,0x5001001,1075⟩,
  ⟨[15,14,13,13,10],0x3,0x18001001,1076⟩,
  ⟨[15,14,13,13,11],0x3,0x5001001,1077⟩,
  ⟨[15,14,13,13,12],0x3,0x18001001,1078⟩,
  ⟨[15,14,13,13,13],0x3,0x5001001,1079⟩,
  ⟨[15,14,14,10,10],0x4,0x5005001001,1080⟩,
  ⟨[15,14,14,11,9],0x4,0x5005001001,1081⟩,
  ⟨[15,14,14,11,10],0x3,0x5001001,1082⟩,
  ⟨[15,14,14,11,11],0x3,0x5001001,1083⟩]
def gateData135 : Array RowGate := #[
  ⟨[15,14,14,12,9],0x3,0x5001001,1084⟩,
  ⟨[15,14,14,12,10],0x3,0x18001001,1085⟩,
  ⟨[15,14,14,12,11],0x3,0x5001001,1086⟩,
  ⟨[15,14,14,12,12],0x3,0x86001001,1087⟩,
  ⟨[15,14,14,13,8],0x3,0x1001001,1088⟩,
  ⟨[15,14,14,13,9],0x3,0x5001001,1089⟩,
  ⟨[15,14,14,13,10],0x3,0x5001001,1090⟩,
  ⟨[15,14,14,13,11],0x3,0x5001001,1091⟩,
  ⟨[15,14,14,13,12],0x3,0x5001001,1092⟩,
  ⟨[15,14,14,14,7],0x3,0x5001001,1094⟩,
  ⟨[15,14,14,14,8],0x3,0x5001001,1095⟩,
  ⟨[15,14,14,14,9],0x3,0x5001001,1096⟩,
  ⟨[15,14,14,14,10],0x3,0x5001001,1097⟩,
  ⟨[15,14,14,14,11],0x3,0x5001001,1098⟩,
  ⟨[15,15,10,10,10],0x4,0x5005001001,1102⟩,
  ⟨[15,15,11,10,10],0x4,0x5005001001,1103⟩]
def gateData136 : Array RowGate := #[
  ⟨[15,15,11,11,9],0x4,0x5005001001,1104⟩,
  ⟨[15,15,11,11,10],0x4,0x5005001001,1105⟩,
  ⟨[15,15,11,11,11],0x4,0x18005001001,1106⟩,
  ⟨[15,15,12,10,10],0x4,0x5005001001,1107⟩,
  ⟨[15,15,12,11,9],0x4,0x5005001001,1108⟩,
  ⟨[15,15,12,11,10],0x4,0x18005001001,1109⟩,
  ⟨[15,15,12,11,11],0x3,0x5001001,1110⟩,
  ⟨[15,15,12,12,9],0x4,0x18005001001,1111⟩,
  ⟨[15,15,12,12,10],0x3,0x5001001,1112⟩,
  ⟨[15,15,12,12,11],0x3,0x18001001,1113⟩,
  ⟨[15,15,12,12,12],0x3,0x18001001,1114⟩,
  ⟨[15,15,13,10,10],0x4,0x18005001001,1115⟩,
  ⟨[15,15,13,11,9],0x4,0x5005001001,1116⟩,
  ⟨[15,15,13,11,10],0x3,0x5001001,1117⟩,
  ⟨[15,15,13,11,11],0x3,0x18001001,1118⟩,
  ⟨[15,15,13,12,9],0x3,0x5001001,1119⟩]
def gateData137 : Array RowGate := #[
  ⟨[15,15,13,12,10],0x3,0x18001001,1120⟩,
  ⟨[15,15,13,12,11],0x3,0x5001001,1121⟩,
  ⟨[15,15,13,12,12],0x3,0x5001001,1122⟩,
  ⟨[15,15,13,13,8],0x3,0x5001001,1123⟩,
  ⟨[15,15,13,13,9],0x3,0x18001001,1124⟩,
  ⟨[15,15,13,13,10],0x3,0x18001001,1125⟩,
  ⟨[15,15,13,13,11],0x3,0x5001001,1126⟩,
  ⟨[15,15,13,13,12],0x3,0x18001001,1127⟩,
  ⟨[15,15,14,10,10],0x3,0x5001001,1129⟩,
  ⟨[15,15,14,11,9],0x3,0x5001001,1130⟩,
  ⟨[15,15,14,11,10],0x3,0x18001001,1131⟩,
  ⟨[15,15,14,11,11],0x3,0x5001001,1132⟩,
  ⟨[15,15,14,12,9],0x3,0x18001001,1133⟩,
  ⟨[15,15,14,12,10],0x3,0x18001001,1134⟩,
  ⟨[15,15,14,12,11],0x3,0x5001001,1135⟩,
  ⟨[15,15,14,12,12],0x3,0x18001001,1136⟩]
def gateData138 : Array RowGate := #[
  ⟨[15,15,14,13,8],0x3,0x5001001,1137⟩,
  ⟨[15,15,14,13,9],0x3,0x5001001,1138⟩,
  ⟨[15,15,14,13,10],0x3,0x5001001,1139⟩,
  ⟨[15,15,14,13,11],0x3,0x5001001,1140⟩,
  ⟨[15,15,14,14,7],0x3,0x18001001,1143⟩,
  ⟨[15,15,14,14,8],0x3,0x5001001,1144⟩,
  ⟨[15,15,14,14,9],0x3,0x5001001,1145⟩,
  ⟨[15,15,14,14,10],0x3,0x5001001,1146⟩,
  ⟨[15,15,15,10,10],0x3,0x18001001,1151⟩,
  ⟨[15,15,15,11,9],0x3,0x5001001,1152⟩,
  ⟨[15,15,15,11,10],0x3,0x5001001,1153⟩,
  ⟨[15,15,15,11,11],0x3,0x5001001,1154⟩,
  ⟨[15,15,15,12,9],0x3,0x5001001,1155⟩,
  ⟨[15,15,15,12,10],0x3,0x5001001,1156⟩,
  ⟨[15,15,15,12,11],0x3,0x5001001,1157⟩,
  ⟨[15,15,15,13,8],0x3,0x5001001,1159⟩]
def gateData139 : Array RowGate := #[
  ⟨[15,15,15,13,9],0x3,0x5001001,1160⟩,
  ⟨[15,15,15,13,10],0x3,0x18001001,1161⟩,
  ⟨[15,15,15,14,7],0x3,0x5001001,1165⟩,
  ⟨[15,15,15,14,8],0x3,0x5001001,1166⟩,
  ⟨[15,15,15,14,9],0x3,0x5001001,1167⟩,
  ⟨[15,15,15,15,7],0x3,0x5001001,1173⟩,
  ⟨[15,15,15,15,8],0x3,0x5001001,1174⟩,
  ⟨[16,10,10,10,10],0x5,0x5001001001001,1007⟩,
  ⟨[16,11,10,10,10],0x5,0x5005001001001,1008⟩,
  ⟨[16,11,11,10,10],0x5,0x5005001001001,1009⟩,
  ⟨[16,11,11,11,9],0x5,0x5005001001001,1010⟩,
  ⟨[16,11,11,11,10],0x4,0x5001001001,1011⟩,
  ⟨[16,11,11,11,11],0x4,0x5001001001,1012⟩,
  ⟨[16,12,10,10,10],0x5,0x5005001001001,1013⟩,
  ⟨[16,12,11,10,10],0x4,0x5001001001,1014⟩,
  ⟨[16,12,11,11,9],0x4,0x5001001001,1015⟩]
def gateData140 : Array RowGate := #[
  ⟨[16,12,11,11,10],0x4,0x5001001001,1016⟩,
  ⟨[16,12,11,11,11],0x4,0x5001001001,1017⟩,
  ⟨[16,12,12,10,10],0x4,0x5001001001,1018⟩,
  ⟨[16,12,12,11,9],0x4,0x5001001001,1019⟩,
  ⟨[16,12,12,11,10],0x4,0x5001001001,1020⟩,
  ⟨[16,12,12,11,11],0x4,0x5001001001,1021⟩,
  ⟨[16,12,12,12,9],0x4,0x5001001001,1022⟩,
  ⟨[16,12,12,12,10],0x4,0x5001001001,1023⟩,
  ⟨[16,12,12,12,11],0x4,0x5005001001,1024⟩,
  ⟨[16,12,12,12,12],0x3,0x5001001,1025⟩,
  ⟨[16,13,10,10,10],0x4,0x18001001001,1026⟩,
  ⟨[16,13,11,10,10],0x4,0x5001001001,1027⟩,
  ⟨[16,13,11,11,9],0x4,0x5001001001,1028⟩,
  ⟨[16,13,11,11,10],0x4,0x18001001001,1029⟩,
  ⟨[16,13,11,11,11],0x4,0x5005001001,1030⟩,
  ⟨[16,13,12,10,10],0x4,0x18001001001,1031⟩]
def gateData141 : Array RowGate := #[
  ⟨[16,13,12,11,9],0x4,0x5001001001,1032⟩,
  ⟨[16,13,12,11,10],0x4,0x5005001001,1033⟩,
  ⟨[16,13,12,11,11],0x4,0x5005001001,1034⟩,
  ⟨[16,13,12,12,9],0x4,0x5001001001,1035⟩,
  ⟨[16,13,12,12,10],0x4,0x5005001001,1036⟩,
  ⟨[16,13,12,12,11],0x3,0x5001001,1037⟩,
  ⟨[16,13,12,12,12],0x3,0x5001001,1038⟩,
  ⟨[16,13,13,10,10],0x4,0x5005001001,1039⟩,
  ⟨[16,13,13,11,9],0x4,0x5001001001,1040⟩,
  ⟨[16,13,13,11,10],0x4,0x5005001001,1041⟩,
  ⟨[16,13,13,11,11],0x3,0x5001001,1042⟩,
  ⟨[16,13,13,12,9],0x4,0x5001001001,1043⟩,
  ⟨[16,13,13,12,10],0x3,0x5001001,1044⟩,
  ⟨[16,13,13,12,11],0x3,0x5001001,1045⟩,
  ⟨[16,13,13,12,12],0x3,0x5001001,1046⟩,
  ⟨[16,13,13,13,8],0x4,0x5001001001,1047⟩]
def gateData142 : Array RowGate := #[
  ⟨[16,13,13,13,9],0x3,0x5001001,1048⟩,
  ⟨[16,13,13,13,10],0x3,0x5001001,1049⟩,
  ⟨[16,13,13,13,11],0x3,0x5001001,1050⟩,
  ⟨[16,14,10,10,10],0x4,0x18001001001,1053⟩,
  ⟨[16,14,11,10,10],0x4,0x18005001001,1054⟩,
  ⟨[16,14,11,11,9],0x4,0x18001001001,1055⟩,
  ⟨[16,14,11,11,10],0x4,0x5005001001,1056⟩,
  ⟨[16,14,11,11,11],0x4,0x5005001001,1057⟩,
  ⟨[16,14,12,10,10],0x4,0x5005001001,1058⟩,
  ⟨[16,14,12,11,9],0x4,0x5001001001,1059⟩,
  ⟨[16,14,12,11,10],0x4,0x5005001001,1060⟩,
  ⟨[16,14,12,11,11],0x3,0x5001001,1061⟩,
  ⟨[16,14,12,12,9],0x4,0x5005001001,1062⟩,
  ⟨[16,14,12,12,10],0x3,0x5001001,1063⟩,
  ⟨[16,14,12,12,11],0x3,0x5001001,1064⟩,
  ⟨[16,14,12,12,12],0x3,0x18001001,1065⟩]
def gateData143 : Array RowGate := #[
  ⟨[16,14,13,10,10],0x4,0x5005001001,1066⟩,
  ⟨[16,14,13,11,9],0x4,0x5005001001,1067⟩,
  ⟨[16,14,13,11,10],0x3,0x5001001,1068⟩,
  ⟨[16,14,13,11,11],0x3,0x5001001,1069⟩,
  ⟨[16,14,13,12,9],0x3,0x5001001,1070⟩,
  ⟨[16,14,13,12,10],0x3,0x5001001,1071⟩,
  ⟨[16,14,13,12,11],0x3,0x5001001,1072⟩,
  ⟨[16,14,13,13,8],0x3,0x5001001,1074⟩,
  ⟨[16,14,13,13,9],0x3,0x5001001,1075⟩,
  ⟨[16,14,13,13,10],0x3,0x18001001,1076⟩,
  ⟨[16,14,14,10,10],0x3,0x5001001,1080⟩,
  ⟨[16,14,14,11,9],0x3,0x5001001,1081⟩,
  ⟨[16,14,14,11,10],0x3,0x5001001,1082⟩,
  ⟨[16,14,14,11,11],0x3,0x5001001,1083⟩,
  ⟨[16,14,14,12,9],0x3,0x5001001,1084⟩,
  ⟨[16,14,14,12,10],0x3,0x18001001,1085⟩]
def gateData144 : Array RowGate := #[
  ⟨[16,14,14,13,8],0x3,0x5001001,1088⟩,
  ⟨[16,14,14,13,9],0x3,0x5001001,1089⟩,
  ⟨[16,14,14,14,7],0x3,0x5001001,1094⟩,
  ⟨[16,14,14,14,8],0x3,0x5001001,1095⟩,
  ⟨[16,15,10,10,10],0x4,0x18005001001,1102⟩,
  ⟨[16,15,11,10,10],0x4,0x5005001001,1103⟩,
  ⟨[16,15,11,11,9],0x4,0x5005001001,1104⟩,
  ⟨[16,15,11,11,10],0x4,0x5005001001,1105⟩,
  ⟨[16,15,11,11,11],0x3,0x5001001,1106⟩,
  ⟨[16,15,12,10,10],0x4,0x5005001001,1107⟩,
  ⟨[16,15,12,11,9],0x4,0x5005001001,1108⟩,
  ⟨[16,15,12,11,10],0x3,0x5001001,1109⟩,
  ⟨[16,15,12,11,11],0x3,0x5001001,1110⟩,
  ⟨[16,15,12,12,9],0x3,0x5001001,1111⟩,
  ⟨[16,15,12,12,10],0x3,0x5001001,1112⟩,
  ⟨[16,15,12,12,11],0x3,0x18001001,1113⟩]
def gateData145 : Array RowGate := #[
  ⟨[16,15,13,10,10],0x3,0x5001001,1115⟩,
  ⟨[16,15,13,11,9],0x3,0x5001001,1116⟩,
  ⟨[16,15,13,11,10],0x3,0x5001001,1117⟩,
  ⟨[16,15,13,11,11],0x3,0x18001001,1118⟩,
  ⟨[16,15,13,12,9],0x3,0x5001001,1119⟩,
  ⟨[16,15,13,12,10],0x3,0x18001001,1120⟩,
  ⟨[16,15,13,13,8],0x3,0x5001001,1123⟩,
  ⟨[16,15,13,13,9],0x3,0x18001001,1124⟩,
  ⟨[16,15,14,10,10],0x3,0x5001001,1129⟩,
  ⟨[16,15,14,11,9],0x3,0x5001001,1130⟩,
  ⟨[16,15,14,11,10],0x3,0x18001001,1131⟩,
  ⟨[16,15,14,12,9],0x3,0x18001001,1133⟩,
  ⟨[16,15,14,13,8],0x3,0x5001001,1137⟩,
  ⟨[16,15,14,14,7],0x3,0x18001001,1143⟩,
  ⟨[16,15,15,10,10],0x3,0x18001001,1151⟩,
  ⟨[16,15,15,11,9],0x3,0x5001001,1152⟩]
def gateData146 : Array RowGate := #[
  ⟨[16,16,10,10,10],0x4,0x18005001001,1182⟩,
  ⟨[16,16,11,10,10],0x4,0x18005001001,1183⟩,
  ⟨[16,16,11,11,9],0x4,0x5005001001,1184⟩,
  ⟨[16,16,11,11,10],0x3,0x5001001,1185⟩,
  ⟨[16,16,11,11,11],0x3,0x18001001,1186⟩,
  ⟨[16,16,12,10,10],0x3,0x5001001,1187⟩,
  ⟨[16,16,12,11,9],0x3,0x5001001,1188⟩,
  ⟨[16,16,12,11,10],0x3,0x18001001,1189⟩,
  ⟨[16,16,12,11,11],0x3,0x18001001,1190⟩,
  ⟨[16,16,12,12,9],0x3,0x18001001,1191⟩,
  ⟨[16,16,12,12,10],0x3,0x18001001,1192⟩,
  ⟨[16,16,13,10,10],0x3,0x18001001,1195⟩,
  ⟨[16,16,13,11,9],0x3,0x5001001,1196⟩,
  ⟨[16,16,13,11,10],0x3,0x18001001,1197⟩,
  ⟨[16,16,13,12,9],0x3,0x5001001,1199⟩,
  ⟨[16,16,13,13,8],0x3,0x5001001,1203⟩]
def gateData147 : Array RowGate := #[
  ⟨[16,16,14,10,10],0x3,0x18001001,1209⟩,
  ⟨[16,16,14,11,9],0x3,0x5001001,1210⟩,
  ⟨[17,10,10,10,10],0x5,0x5001001001001,1007⟩,
  ⟨[17,11,10,10,10],0x5,0x5005001001001,1008⟩,
  ⟨[17,11,11,10,10],0x4,0x5001001001,1009⟩,
  ⟨[17,11,11,11,9],0x4,0x5001001001,1010⟩,
  ⟨[17,11,11,11,10],0x4,0x5001001001,1011⟩,
  ⟨[17,11,11,11,11],0x4,0x5001001001,1012⟩,
  ⟨[17,12,10,10,10],0x4,0x5001001001,1013⟩,
  ⟨[17,12,11,10,10],0x4,0x5001001001,1014⟩,
  ⟨[17,12,11,11,9],0x4,0x5001001001,1015⟩,
  ⟨[17,12,11,11,10],0x4,0x5001001001,1016⟩,
  ⟨[17,12,11,11,11],0x4,0x5001001001,1017⟩,
  ⟨[17,12,12,10,10],0x4,0x5001001001,1018⟩,
  ⟨[17,12,12,11,9],0x4,0x5001001001,1019⟩,
  ⟨[17,12,12,11,10],0x4,0x5001001001,1020⟩]
def gateData148 : Array RowGate := #[
  ⟨[17,12,12,11,11],0x4,0x18001001001,1021⟩,
  ⟨[17,12,12,12,9],0x4,0x5001001001,1022⟩,
  ⟨[17,12,12,12,10],0x4,0x18001001001,1023⟩,
  ⟨[17,12,12,12,11],0x3,0x5001001,1024⟩,
  ⟨[17,13,10,10,10],0x4,0x18001001001,1026⟩,
  ⟨[17,13,11,10,10],0x4,0x5005001001,1027⟩,
  ⟨[17,13,11,11,9],0x4,0x5001001001,1028⟩,
  ⟨[17,13,11,11,10],0x4,0x18001001001,1029⟩,
  ⟨[17,13,11,11,11],0x4,0x18005001001,1030⟩,
  ⟨[17,13,12,10,10],0x4,0x18001001001,1031⟩,
  ⟨[17,13,12,11,9],0x4,0x5001001001,1032⟩,
  ⟨[17,13,12,11,10],0x4,0x18005001001,1033⟩,
  ⟨[17,13,12,11,11],0x3,0x5001001,1034⟩,
  ⟨[17,13,12,12,9],0x4,0x18001001001,1035⟩,
  ⟨[17,13,12,12,10],0x3,0x5001001,1036⟩,
  ⟨[17,13,13,10,10],0x4,0x18005001001,1039⟩]
def gateData149 : Array RowGate := #[
  ⟨[17,13,13,11,9],0x4,0x18001001001,1040⟩,
  ⟨[17,13,13,11,10],0x3,0x5001001,1041⟩,
  ⟨[17,13,13,12,9],0x3,0x1001001,1043⟩,
  ⟨[17,13,13,13,8],0x3,0x1001001,1047⟩,
  ⟨[17,14,10,10,10],0x4,0x18005001001,1053⟩,
  ⟨[17,14,11,10,10],0x4,0x18005001001,1054⟩,
  ⟨[17,14,11,11,9],0x4,0x18001001001,1055⟩,
  ⟨[17,14,11,11,10],0x4,0x18005001001,1056⟩,
  ⟨[17,14,11,11,11],0x3,0x5001001,1057⟩,
  ⟨[17,14,12,10,10],0x4,0x18005001001,1058⟩,
  ⟨[17,14,12,11,9],0x4,0x18001001001,1059⟩,
  ⟨[17,14,12,11,10],0x3,0x5001001,1060⟩,
  ⟨[17,14,12,12,9],0x3,0x5001001,1062⟩,
  ⟨[17,14,13,10,10],0x3,0x5001001,1066⟩,
  ⟨[17,14,13,11,9],0x3,0x5001001,1067⟩,
  ⟨[17,15,10,10,10],0x4,0x18005001001,1102⟩]
def gateData150 : Array RowGate := #[
  ⟨[17,15,11,10,10],0x4,0x18005001001,1103⟩,
  ⟨[17,15,11,11,9],0x4,0x18005001001,1104⟩,
  ⟨[17,15,11,11,10],0x3,0x5001001,1105⟩,
  ⟨[17,15,12,10,10],0x3,0x5001001,1107⟩,
  ⟨[17,15,12,11,9],0x3,0x5001001,1108⟩,
  ⟨[17,16,10,10,10],0x4,0x18018001001,1182⟩,
  ⟨[17,16,11,10,10],0x3,0x5001001,1183⟩,
  ⟨[17,16,11,11,9],0x3,0x5001001,1184⟩,
  ⟨[17,17,10,10,10],0x3,0x5001001,1303⟩,
  ⟨[18,10,10,10,10],0x5,0x5001001001001,1007⟩,
  ⟨[18,11,10,10,10],0x4,0x5001001001,1008⟩,
  ⟨[18,11,11,10,10],0x4,0x5001001001,1009⟩,
  ⟨[18,11,11,11,9],0x4,0x5001001001,1010⟩,
  ⟨[18,11,11,11,10],0x4,0x5001001001,1011⟩,
  ⟨[18,11,11,11,11],0x4,0x5001001001,1012⟩,
  ⟨[18,12,10,10,10],0x4,0x5001001001,1013⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,12,11,10,10],0x4,0x5001001001,1014⟩,
  ⟨[18,12,11,11,9],0x4,0x5001001001,1015⟩,
  ⟨[18,12,11,11,10],0x4,0x5001001001,1016⟩,
  ⟨[18,12,12,10,10],0x4,0x5001001001,1018⟩,
  ⟨[18,12,12,11,9],0x4,0x5001001001,1019⟩,
  ⟨[18,13,10,10,10],0x4,0x18001001001,1026⟩,
  ⟨[18,13,11,10,10],0x4,0x5005001001,1027⟩,
  ⟨[18,13,11,11,9],0x4,0x5001001001,1028⟩,
  ⟨[18,14,10,10,10],0x4,0x18005001001,1053⟩,
  ⟨[19,10,10,10,10],0x4,0x1001001001,1007⟩,
  ⟨[19,11,10,10,10],0x4,0x5001001001,1008⟩,
  ⟨[10,10,10,10,10,10],0x805,0xb9085005005001001001,1916⟩,
  ⟨[10,13,13,13,13,10],0x2,0x18001,1985⟩,
  ⟨[10,14,13,13,13,10],0x2,0x18001,2031⟩,
  ⟨[10,14,14,12,12,11],0x2,0x5001,2046⟩,
  ⟨[10,14,14,13,12,10],0x2,0x5001,2053⟩]
def gateData152 : Array RowGate := #[
  ⟨[10,14,14,13,12,11],0x2,0x18001,2054⟩,
  ⟨[10,14,14,13,13,10],0x2,0x18001,2058⟩,
  ⟨[10,14,14,14,11,10],0x2,0x5001,2064⟩,
  ⟨[10,14,14,14,11,11],0x2,0x18001,2065⟩,
  ⟨[10,14,14,14,12,10],0x2,0x18001,2067⟩,
  ⟨[11,10,10,10,10,10],0x405,0x6a018005001001001,1916⟩,
  ⟨[11,11,10,10,10,10],0x404,0x6a005001001001,1917⟩,
  ⟨[11,11,11,10,10,10],0x4,0x5005001001,1918⟩,
  ⟨[11,11,11,11,10,10],0x404,0x85005005001001,1919⟩,
  ⟨[11,11,11,11,11,9],0x404,0x85005005001001,1920⟩,
  ⟨[11,11,11,11,11,10],0x3,0x5001001,1921⟩,
  ⟨[11,11,11,11,11,11],0x4,0x18005001001,1922⟩,
  ⟨[11,14,14,12,11,11],0x2,0x5001,2043⟩,
  ⟨[11,14,14,12,12,11],0x2,0x5001,2046⟩,
  ⟨[11,14,14,13,11,11],0x2,0x5001,2051⟩,
  ⟨[11,14,14,14,11,11],0x2,0x18001,2065⟩]
def gateData153 : Array RowGate := #[
  ⟨[12,10,10,10,10,10],0x404,0x6a005005001001,1916⟩,
  ⟨[12,11,10,10,10,10],0x4,0x5005001001,1917⟩,
  ⟨[12,11,11,10,10,10],0x3,0x5001001,1918⟩,
  ⟨[12,11,11,11,10,10],0x3,0x5001001,1919⟩,
  ⟨[12,11,11,11,11,9],0x3,0x5001001,1920⟩,
  ⟨[12,11,11,11,11,10],0x3,0x5001001,1921⟩,
  ⟨[12,11,11,11,11,11],0x3,0x5001001,1922⟩,
  ⟨[12,12,10,10,10,10],0x3,0x5001001,1923⟩,
  ⟨[12,12,11,10,10,10],0x3,0x18001001,1924⟩,
  ⟨[12,12,11,11,10,10],0x3,0x5001001,1925⟩,
  ⟨[12,12,11,11,11,9],0x3,0x5001001,1926⟩,
  ⟨[12,12,11,11,11,10],0x3,0x5001001,1927⟩,
  ⟨[12,12,11,11,11,11],0x3,0x5001001,1928⟩,
  ⟨[12,12,12,10,10,10],0x3,0x5001001,1929⟩,
  ⟨[12,12,12,11,10,10],0x3,0x5001001,1930⟩,
  ⟨[12,12,12,11,11,9],0x3,0x5001001,1931⟩]
def gateData154 : Array RowGate := #[
  ⟨[12,12,12,11,11,10],0x3,0x5001001,1932⟩,
  ⟨[12,12,12,11,11,11],0x3,0x5001001,1933⟩,
  ⟨[12,12,12,12,10,10],0x3,0x5001001,1934⟩,
  ⟨[12,12,12,12,11,9],0x3,0x5001001,1935⟩,
  ⟨[12,12,12,12,11,10],0x3,0x5001001,1936⟩,
  ⟨[12,12,12,12,11,11],0x3,0x18005001,1937⟩,
  ⟨[12,12,12,12,12,9],0x3,0x5001001,1938⟩,
  ⟨[12,12,12,12,12,10],0x3,0x18005001,1939⟩,
  ⟨[12,12,12,12,12,11],0x2,0x5001,1940⟩,
  ⟨[12,12,12,12,12,12],0x2,0x5001,1941⟩,
  ⟨[13,10,10,10,10,10],0x4,0x5005001001,1916⟩,
  ⟨[13,11,10,10,10,10],0x3,0x5001001,1917⟩,
  ⟨[13,11,11,10,10,10],0x3,0x5001001,1918⟩,
  ⟨[13,11,11,11,10,10],0x3,0x5001001,1919⟩,
  ⟨[13,11,11,11,11,9],0x3,0x5001001,1920⟩,
  ⟨[13,11,11,11,11,10],0x3,0x18001001,1921⟩]
def gateData155 : Array RowGate := #[
  ⟨[13,11,11,11,11,11],0x3,0x5001001,1922⟩,
  ⟨[13,12,10,10,10,10],0x3,0x5001001,1923⟩,
  ⟨[13,12,11,10,10,10],0x3,0x18001001,1924⟩,
  ⟨[13,12,11,11,10,10],0x3,0x18001001,1925⟩,
  ⟨[13,12,11,11,11,9],0x3,0x18001001,1926⟩,
  ⟨[13,12,11,11,11,10],0x3,0x5001001,1927⟩,
  ⟨[13,12,11,11,11,11],0x3,0x5001001,1928⟩,
  ⟨[13,12,12,10,10,10],0x3,0x18001001,1929⟩,
  ⟨[13,12,12,11,10,10],0x3,0x5001001,1930⟩,
  ⟨[13,12,12,11,11,9],0x3,0x5001001,1931⟩,
  ⟨[13,12,12,11,11,10],0x3,0x5001001,1932⟩,
  ⟨[13,12,12,11,11,11],0x3,0x5001001,1933⟩,
  ⟨[13,12,12,12,10,10],0x3,0x5001001,1934⟩,
  ⟨[13,12,12,12,11,9],0x3,0x5001001,1935⟩,
  ⟨[13,12,12,12,11,10],0x3,0x5001001,1936⟩,
  ⟨[13,12,12,12,11,11],0x2,0x5001,1937⟩]
def gateData156 : Array RowGate := #[
  ⟨[13,12,12,12,12,9],0x3,0x5001001,1938⟩,
  ⟨[13,12,12,12,12,10],0x2,0x5001,1939⟩,
  ⟨[13,12,12,12,12,11],0x2,0x5001,1940⟩,
  ⟨[13,13,10,10,10,10],0x3,0x18001001,1943⟩,
  ⟨[13,13,11,10,10,10],0x3,0x18001001,1944⟩,
  ⟨[13,13,11,11,10,10],0x3,0x5001001,1945⟩,
  ⟨[13,13,11,11,11,9],0x3,0x5001001,1946⟩,
  ⟨[13,13,11,11,11,10],0x3,0x5001001,1947⟩,
  ⟨[13,13,11,11,11,11],0x3,0x5001001,1948⟩,
  ⟨[13,13,12,10,10,10],0x3,0x5001001,1949⟩,
  ⟨[13,13,12,11,10,10],0x3,0x5001001,1950⟩,
  ⟨[13,13,12,11,11,9],0x3,0x5001001,1951⟩,
  ⟨[13,13,12,11,11,10],0x3,0x5001001,1952⟩,
  ⟨[13,13,12,11,11,11],0x2,0x1001,1953⟩,
  ⟨[13,13,12,12,10,10],0x3,0x5001001,1954⟩,
  ⟨[13,13,12,12,11,9],0x3,0x5001001,1955⟩]
def gateData157 : Array RowGate := #[
  ⟨[13,13,12,12,11,10],0x2,0x1001,1956⟩,
  ⟨[13,13,12,12,11,11],0x2,0x5001,1957⟩,
  ⟨[13,13,12,12,12,9],0x2,0x1001,1958⟩,
  ⟨[13,13,12,12,12,10],0x2,0x5001,1959⟩,
  ⟨[13,13,13,11,10,10],0x3,0x18005001,1963⟩,
  ⟨[13,13,13,11,11,9],0x3,0x5001001,1964⟩,
  ⟨[13,13,13,11,11,10],0x2,0x5001,1965⟩,
  ⟨[13,13,13,11,11,11],0x2,0x5001,1966⟩,
  ⟨[13,13,13,12,10,10],0x2,0x5001,1967⟩,
  ⟨[13,13,13,12,11,9],0x2,0x1001,1968⟩,
  ⟨[13,13,13,12,11,10],0x2,0x5001,1969⟩,
  ⟨[13,13,13,12,12,9],0x2,0x5001,1971⟩,
  ⟨[13,13,13,13,10,10],0x2,0x5001,1975⟩,
  ⟨[13,13,13,13,11,9],0x2,0x1001,1976⟩,
  ⟨[14,10,10,10,10,10],0x3,0x5001001,1916⟩,
  ⟨[14,11,10,10,10,10],0x3,0x5001001,1917⟩]
def gateData158 : Array RowGate := #[
  ⟨[14,11,11,10,10,10],0x3,0x5001001,1918⟩,
  ⟨[14,11,11,11,10,10],0x3,0x5001001,1919⟩,
  ⟨[14,11,11,11,11,9],0x3,0x5001001,1920⟩,
  ⟨[14,11,11,11,11,10],0x3,0x18005001,1921⟩,
  ⟨[14,11,11,11,11,11],0x3,0x18005001,1922⟩,
  ⟨[14,12,10,10,10,10],0x3,0x5001001,1923⟩,
  ⟨[14,12,11,10,10,10],0x3,0x18001001,1924⟩,
  ⟨[14,12,11,11,10,10],0x3,0x18001001,1925⟩,
  ⟨[14,12,11,11,11,9],0x3,0x18001001,1926⟩,
  ⟨[14,12,12,10,10,10],0x3,0x18005001,1929⟩,
  ⟨[14,12,12,11,11,9],0x3,0x18001001,1931⟩,
  ⟨[14,12,12,12,11,9],0x3,0x18001001,1935⟩,
  ⟨[14,12,14,12,10,10],0x2,0x5001,1942⟩,
  ⟨[14,13,10,10,10,10],0x3,0x18001001,1943⟩,
  ⟨[14,13,11,10,10,10],0x3,0x18005001,1944⟩,
  ⟨[14,13,11,11,10,10],0x3,0x18005001,1945⟩]
def gateData159 : Array RowGate := #[
  ⟨[14,13,11,11,11,9],0x3,0x18005001,1946⟩,
  ⟨[14,13,12,11,11,9],0x3,0x18001001,1951⟩,
  ⟨[14,14,10,10,10,10],0x3,0x18001001,1989⟩,
  ⟨[15,10,10,10,10,10],0x3,0x5001001,1916⟩,
  ⟨[15,11,10,10,10,10],0x3,0x5001001,1917⟩,
  ⟨[15,11,11,10,10,10],0x3,0x5001001,1918⟩,
  ⟨[15,11,11,11,10,10],0x3,0x5001001,1919⟩,
  ⟨[15,11,11,11,11,9],0x3,0x5001001,1920⟩,
  ⟨[15,12,10,10,10,10],0x3,0x5001001,1923⟩,
  ⟨[15,12,11,10,10,10],0x3,0x18001001,1924⟩,
  ⟨[15,13,10,10,10,10],0x3,0x18001001,1943⟩,
  ⟨[16,10,10,10,10,10],0x3,0x5001001,1916⟩,
  ⟨[10,10,10,10,10,10,10],0x3,0x5001001,2427⟩,
  ⟨[11,10,10,10,10,10,10],0x2,0x1001,2427⟩,
  ⟨[11,11,10,10,10,10,10],0x2,0x5001,2437⟩,
  ⟨[11,11,11,10,10,10,10],0x2,0x5001,2438⟩]
def gateData160 : Array RowGate := #[
  ⟨[11,11,11,11,10,10,10],0x2,0x18001,2439⟩,
  ⟨[11,11,11,11,11,10,10],0x2,0x5001,2440⟩,
  ⟨[11,11,11,11,11,11,9],0x2,0x5001,2441⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0x18001,2443⟩,
  ⟨[12,10,10,10,10,10,10],0x2,0x5001,2427⟩,
  ⟨[12,11,10,10,10,10,10],0x2,0x18001,2437⟩,
  ⟨[12,11,11,10,10,10,10],0x2,0x5001,2438⟩,
  ⟨[12,12,10,10,10,10,10],0x2,0x5001,2448⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2568
def originRuns : ℕ → List ℕ
  | 2 => [0]
  | 3 => [30,0]
  | 4 => [3225,32,3544,32,3814,32,4037,32,4211,32,4338,32,4416,47,32,0]
  | 5 => [10854,1776,12293,1776,13715,1776,14930,1776,15760,1788,48,12468,2032,13843,2032,15009,2032,15792,2044,48,13954,2304,15073,2316,48,15120,2604,48,2906,48,3241,48,3559,48,3830,48,4052,48,4227,48,4353,48,4432,63,0]
  | 6 => [23395,7040,25858,7040,28416,7050,1152,26401,7888,28704,7897,1152,8953,1152,10231,1152,11734,1152,13284,1152,14643,1152,15617,1152,16064,1164,64,26465,8090,1344,9144,1344,10423,1344,11925,1344,13444,1344,14754,1344,15681,1357,64,9352,1552,10630,1552,12117,1552,13587,1552,14850,1552,15728,1564,64,10870,1792,12308,1792,13731,1792,14945,1792,15776,1804,64,12484,2048,13858,2048,15025,2060,64,13970,2320,15088,2332,64,15136,2619,64,2922,64,3256,64,3575,64,3845,64,4068,64,4242,64,4369,79,64,0]
  | 7 => [33219,17504,34706,17504,36896,17512,5104,35393,18288,37328,18296,5104,19575,5104,21510,5104,24180,5104,27171,5104,29505,5104,30512,5114,720,35617,18648,5456,19927,5456,21861,5456,24532,5456,27506,5456,29729,5467,720,20422,5952,22357,5952,25011,5952,27890,5952,29936,5962,720,22996,6608,25571,6608,28273,6608,30064,6618,720,26162,7456,28609,7466,720,28848,8522,720,9800,720,11303,720,12853,720,14276,720,15378,720,15969,733,80,35664,18776,5584,20054,5584,21989,5584,24659,5584,27602,5584,29776,5594,848,20550,6080,22484,6080,25139,6080,27969,6080,29968,6090,848,23124,6736,25682,6736,28337,6746,848,26258,7584,28656,7594,848,28880,8649,848,9928,848,11430,848,12981,848,14403,848,15474,848,16016,861,80,20693,6224,22628,6224,25250,6224,28033,6234,992,23267,6880,25778,6880,28384,6890,992,26337,7728,28688,7737,992,8793,992,10071,992,11574,992,13124,992,14531,992,15553,992,16048,1004,80,23411,7056,25873,7056,28432,7065,1168,26417,7914,1168,8968,1168,10247,1168,11749,1168,13300,1168,14658,1168,15633,1181,80,26480,8105,1360,9160,1360,10438,1360,11941,1360,13459,1360,14770,1360,15696,1372,80,9367,1568,10646,1568,12132,1568,13603,1568,14865,1568,15744,1580,80,10885,1808,12324,1808,13746,1808,14961,1820,80,12499,2064,13874,2064,15040,2076,80,13985,2336,15104,2347,80,2635,80,2937,80,3272,80,3590,80,3861,80,4083,80,4258,80,4384,95,0]
  | 8 => [31734,16752,32468,16752,33971,16752,36337,16752,38192,16760,4784,32900,17184,34402,17184,36721,17193,4784,35122,17968,37216,17976,4784,37616,19256,4784,21190,4784,23861,4784,26851,4784,29234,4784,30400,4795,624,33123,17408,34626,17408,36864,17416,5008,35329,18192,37312,18200,5008,19479,5008,21414,5008,24084,5008,27075,5008,29441,5008,30496,5018,624,35569,18552,5360,19831,5360,21765,5360,24436,5360,27410,5360,29681,5371,624,20326,5856,22261,5856,24915,5856,27810,5856,29904,5866,624,22900,6512,25475,6512,28209,6512,30048,6522,624,26066,7360,28561,7370,624,28816,8426,624,9704,624,11207,624,12757,624,14180,624,15282,624,15921,637,96,33235,17520,34721,17520,36912,17528,5120,35409,18312,5120,19591,5120,21525,5120,24196,5120,27186,5120,29521,5131,736,35632,18664,5472,19942,5472,21877,5472,24547,5472,27522,5472,29744,5482,736,20438,5968,22372,5968,25027,5968,27905,5968,29952,5978,736,23012,6624,25586,6624,28289,6634,736,26178,7472,28624,7482,736,28864,8537,736,9816,736,11318,736,12869,736,14291,736,15394,736,15984,749,96,35680,18791,5600,20070,5600,22004,5600,24675,5600,27617,5600,29792,5610,864,20565,6096,22500,6096,25154,6096,27985,6106,864,23139,6752,25698,6752,28352,6762,864,26273,7600,28672,7609,864,8665,864,9943,864,11446,864,12996,864,14419,864,15489,864,16032,876,96,20709,6240,22643,6240,25266,6240,28048,6250,1008,23283,6896,25793,6896,28400,6905,1008,26353,7754,1008,8808,1008,10087,1008,11589,1008,13140,1008,14546,1008,15569,1021,96,23426,7072,25889,7082,1184,26432,7929,1184,8984,1184,10262,1184,11765,1184,13315,1184,14674,1184,15648,1196,96,26496,8121,1376,9175,1376,10454,1376,11956,1376,13475,1376,14785,1376,15712,1388,96,9383,1584,10661,1584,12148,1584,13618,1584,14881,1596,96,10901,1824,12339,1824,13762,1824,14976,1836,96,12515,2080,13889,2080,15056,2091,96,14001,2364,96,2650,96,2953,96,3287,96,3606,96,3876,96,4099,96,4273,96,4400,111,0]
  | 9 => [40992,39062,30720,39236,30720,39651,30720,40481,30720,40816,30727,16160,39332,30816,39746,30816,40577,30824,16160,40034,31136,40704,31143,16160,39152,31879,16160,33381,16160,35748,16160,37714,16160,38593,16170,4480,39411,30896,39826,30896,40608,30903,16240,40113,31216,40720,31223,16240,31958,16240,33461,16240,35827,16240,37794,16240,38672,16249,4480,40273,31431,16448,32166,16448,33668,16448,36035,16448,37985,16448,38768,16457,4480,32597,16880,34100,16880,36434,16880,38241,16889,4480,34819,17664,36962,17664,38416,17673,4480,37409,18944,38512,18952,4480,20888,4480,23558,4480,26549,4480,28931,4480,30146,4480,30592,4491,512,39475,30960,39889,30960,40624,30967,16304,40177,31287,16304,32022,16304,33524,16304,35891,16304,37857,16304,38720,16313,4544,40336,31495,16512,32229,16512,33732,16512,36098,16512,38049,16521,4544,32661,16944,34163,16944,36498,16944,38304,16953,4544,34883,17728,37025,17728,38464,17736,4544,37473,19017,4544,20951,4544,23622,4544,26612,4544,28995,4544,30209,4544,30640,4555,512,40400,31622,16640,32357,16640,33859,16640,36226,16640,38144,16649,4672,32788,17072,34291,17072,36625,17072,38368,17080,4672,35010,17856,37137,17865,4672,37568,19144,4672,21079,4672,23749,4672,26740,4672,29122,4672,30321,4683,512,33012,17296,34514,17296,36785,17305,4896,35218,18080,37264,18088,4896,37648,19368,4896,21302,4896,23973,4896,26963,4896,29330,4896,30448,4907,512,35473,18432,37360,18440,5248,19719,5248,21654,5248,24324,5248,27299,5248,29585,5248,30544,5258,512,20215,5744,22149,5744,24804,5744,27698,5744,29825,5755,512,22789,6400,25363,6400,28098,6400,30000,6410,512,25955,7248,28465,7248,30096,7258,512,28737,8314,512,9593,512,11095,512,12646,512,14068,512,15171,512,15825,512,16096,525,112,39522,31008,39937,31015,16352,40224,31335,16352,32069,16352,33572,16352,35938,16352,37905,16361,4592,40368,31542,16560,32277,16560,33779,16560,36146,16560,38096,16569,4592,32708,16992,34211,16992,36545,16992,38336,17000,4592,34930,17776,37073,17785,4592,37520,19064,4592,20999,4592,23669,4592,26660,4592,29042,4592,30257,4603,560,31670,16688,32404,16688,33907,16688,36273,16688,38176,16696,4720,32836,17120,34338,17120,36673,17129,4720,35058,17904,37184,17912,4720,37600,19192,4720,21126,4720,23797,4720,26787,4720,29170,4720,30368,4731,560,33059,17344,34562,17344,36832,17352,4944,35265,18128,37296,18136,4944,19415,4944,21350,4944,24020,4944,27011,4944,29377,4944,30480,4954,560,35521,18488,5296,19767,5296,21701,5296,24372,5296,27346,5296,29633,5307,560,20262,5792,22197,5792,24851,5792,27746,5792,29872,5802,560,22836,6448,25411,6448,28145,6448,30032,6458,560,26002,7296,28513,7306,560,28784,8362,560,9640,560,11143,560,12693,560,14116,560,15218,560,15873,573,112,31749,16768,32484,16768,33986,16768,36353,16777,4800,32915,17200,34418,17200,36736,17208,4800,35137,17984,37232,17992,4800,19271,4800,21206,4800,23876,4800,26867,4800,29249,4800,30416,4810,640,33139,17424,34641,17424,36880,17432,5024,35345,18216,5024,19495,5024,21429,5024,24100,5024,27090,5024,29457,5035,640,35584,18568,5376,19846,5376,21781,5376,24451,5376,27426,5376,29696,5386,640,20342,5872,22276,5872,24931,5872,27825,5872,29920,5882,640,22916,6528,25490,6528,28225,6538,640,26082,7376,28576,7386,640,28832,8441,640,9720,640,11222,640,12773,640,14195,640,15298,640,15936,653,112,33250,17536,34737,17544,5136,35424,18328,5136,19606,5136,21541,5136,24211,5136,27202,5136,29536,5146,752,35648,18679,5488,19958,5488,21892,5488,24563,5488,27537,5488,29760,5498,752,20453,5984,22388,5984,25042,5984,27921,5994,752,23027,6640,25602,6640,28304,6650,752,26193,7488,28640,7497,752,8553,752,9831,752,11334,752,12884,752,14307,752,15409,752,16000,764,112,18807,5616,20085,5616,22020,5616,24690,5616,27633,5626,880,20581,6112,22515,6112,25170,6112,28000,6122,880,23155,6768,25713,6768,28368,6777,880,26289,7626,880,8680,880,9959,880,11461,880,13012,880,14434,880,15505,893,112,20724,6256,22659,6256,25281,6256,28064,6265,1024,23298,6912,25809,6922,1024,26368,7769,1024,8824,1024,10102,1024,11605,1024,13155,1024,14562,1024,15584,1036,112,23442,7088,25904,7097,1200,26448,7945,1200,8999,1200,10278,1200,11780,1200,13331,1200,14689,1200,15664,1212,112,8136,1392,9191,1392,10469,1392,11972,1392,13490,1392,14801,1404,112,9398,1600,10677,1600,12163,1600,13634,1600,14896,1612,112,10916,1840,12355,1840,13777,1840,14992,1851,112,12530,2096,13905,2108,112,14016,2379,112,2666,112,2968,112,3303,112,3621,112,3892,112,4114,112,4289,127,0]
  | 10 => [40900,38832,40914,38832,41025,38839,30656,40930,38992,41040,38998,30656,41072,39174,30656,39588,30656,40419,30656,40753,30656,40880,30664,16112,40945,39008,41056,39014,30672,39189,30672,39604,30672,40434,30672,40769,30680,16112,39285,30768,39699,30768,40530,30768,40832,30776,16112,39987,31088,40657,31088,40864,31095,16112,40737,31832,16112,33334,16112,35701,16112,37667,16112,38546,16112,38800,16122,4448,40961,39030,30688,39205,30688,39619,30688,40450,30688,40784,30696,16128,39300,30784,39715,30784,40545,30784,40848,30791,16128,40002,31104,40673,31112,16128,38944,31847,16128,33350,16128,35716,16128,37683,16128,38561,16128,38816,16137,4448,39380,30864,39794,30864,40593,30872,16208,40082,31184,38896,31191,16208,38976,31927,16208,33429,16208,35796,16208,37762,16208,38641,16218,4448,38848,38864,31392,38928,31399,16416,32134,16416,33637,16416,36003,16416,37954,16416,38736,16425,4448,32566,16848,34068,16848,36403,16848,38209,16848,38784,16857,4448,34788,17632,36930,17632,38385,17641,4448,37378,18912,38480,18921,4448,38528,20856,4448,23527,4448,26517,4448,28900,4448,30114,4448,30561,4460,496,40976,39046,30704,39220,30704,39635,30704,40465,30704,40800,30711,16144,39316,30800,39730,30800,40561,30808,16144,40018,31120,40688,31127,16144,38960,31863,16144,33365,16144,35732,16144,37698,16144,38577,16154,4464,39395,30880,39810,30880,38880,30887,16224,40097,31200,38912,31207,16224,31942,16224,33445,16224,35811,16224,37778,16224,38656,16233,4464,40257,31415,16432,32150,16432,33652,16432,36019,16432,37969,16432,38752,16441,4464,32581,16864,34084,16864,36418,16864,38225,16873,4464,34803,17648,36946,17648,38400,17657,4464,37393,18928,38496,18936,4464,20872,4464,23542,4464,26533,4464,28915,4464,30130,4464,30576,4475,496,39459,30944,39873,30944,40640,30951,16288,40161,31271,16288,32006,16288,33508,16288,35875,16288,37841,16288,38704,16297,4528,40320,31479,16496,32213,16496,33716,16496,36082,16496,38033,16505,4528,32645,16928,34147,16928,36482,16928,38288,16937,4528,34867,17712,37009,17712,38448,17720,4528,37457,19001,4528,20935,4528,23606,4528,26596,4528,28979,4528,30193,4528,30624,4539,496,40384,31606,16624,32341,16624,33843,16624,36210,16624,38128,16633,4656,32772,17056,34275,17056,36609,17056,38352,17064,4656,34994,17840,37121,17849,4656,37552,19128,4656,21063,4656,23733,4656,26724,4656,29106,4656,30305,4667,496,32996,17280,34498,17280,36769,17289,4880,35202,18064,37248,18072,4880,37632,19352,4880,21286,4880,23957,4880,26947,4880,29314,4880,30432,4891,496,35457,18416,37344,18424,5232,19703,5232,21638,5232,24308,5232,27283,5232,29569,5232,30528,5242,496,20199,5728,22133,5728,24788,5728,27682,5728,29809,5739,496,22773,6384,25347,6384,28082,6384,29984,6394,496,25939,7232,28449,7232,30080,7242,496,28721,8298,496,9577,496,11079,496,12630,496,14052,496,15155,496,15809,496,16080,509,128,41008,39077,30736,39252,30736,39666,30736,40497,30744,16176,39347,30832,39762,30832,39104,30839,16176,40049,31152,39136,31159,16176,31894,16176,33397,16176,35763,16176,37730,16176,38608,16185,4496,39427,30912,39841,30912,39120,30919,16256,40129,31239,16256,31974,16256,33476,16256,35843,16256,37809,16256,38688,16265,4496,40288,31447,16464,32181,16464,33684,16464,36050,16464,38001,16473,4496,32613,16896,34115,16896,36450,16896,38256,16905,4496,34835,17680,36977,17680,38432,17688,4496,37425,18969,4496,20903,4496,23574,4496,26564,4496,28947,4496,30161,4496,30608,4507,528,39490,30976,39905,30983,16320,40192,31303,16320,32037,16320,33540,16320,35906,16320,37873,16329,4560,40352,31510,16528,32245,16528,33747,16528,36114,16528,38064,16537,4560,32676,16960,34179,16960,36513,16960,38320,16968,4560,34898,17744,37041,17753,4560,37488,19032,4560,20967,4560,23637,4560,26628,4560,29010,4560,30225,4571,528,31638,16656,32372,16656,33875,16656,36241,16656,38160,16664,4688,32804,17088,34306,17088,36641,17097,4688,35026,17872,37152,17880,4688,37584,19160,4688,21094,4688,23765,4688,26755,4688,29138,4688,30336,4699,528,33027,17312,34530,17312,36800,17320,4912,35233,18096,37280,18104,4912,19383,4912,21318,4912,23988,4912,26979,4912,29345,4912,30464,4922,528,35489,18456,5264,19735,5264,21669,5264,24340,5264,27314,5264,29601,5275,528,20230,5760,22165,5760,24819,5760,27714,5760,29840,5770,528,22804,6416,25379,6416,28113,6416,30016,6426,528,25970,7264,28481,7274,528,28752,8330,528,9608,528,11111,528,12661,528,14084,528,15186,528,15841,541,128,39538,31024,39952,31031,16368,40240,31350,16368,32085,16368,33587,16368,35954,16368,37920,16377,4608,31558,16576,32292,16576,33795,16576,36161,16576,38112,16584,4608,32724,17008,34226,17008,36561,17017,4608,34946,17792,37088,17800,4608,37536,19080,4608,21014,4608,23685,4608,26675,4608,29058,4608,30272,4619,576,31685,16704,32420,16704,33922,16704,36289,16713,4736,32851,17136,34354,17136,36688,17144,4736,35073,17920,37200,17928,4736,19207,4736,21142,4736,23812,4736,26803,4736,29185,4736,30384,4746,576,33075,17360,34577,17360,36848,17368,4960,35281,18152,4960,19431,4960,21365,4960,24036,4960,27026,4960,29393,4971,576,35536,18504,5312,19782,5312,21717,5312,24387,5312,27362,5312,29648,5322,576,20278,5808,22212,5808,24867,5808,27761,5808,29888,5818,576,22852,6464,25426,6464,28161,6474,576,26018,7312,28528,7322,576,28800,8377,576,9656,576,11158,576,12709,576,14131,576,15234,576,15888,589,128,31765,16784,32499,16784,34002,16784,36368,16792,4816,32931,17216,34433,17216,36752,17224,4816,35153,18008,4816,19287,4816,21221,4816,23892,4816,26882,4816,29265,4827,656,33154,17440,34657,17448,5040,35360,18232,5040,19510,5040,21445,5040,24115,5040,27106,5040,29472,5050,656,35600,18583,5392,19862,5392,21796,5392,24467,5392,27441,5392,29712,5402,656,20357,5888,22292,5888,24946,5888,27841,5898,656,22931,6544,25506,6544,28240,6554,656,26097,7392,28592,7401,656,8457,656,9735,656,11238,656,12788,656,14211,656,15313,656,15952,668,128,33266,17552,34752,17560,5152,35440,18343,5152,19622,5152,21556,5152,24227,5152,27217,5152,29552,5162,768,18695,5504,19973,5504,21908,5504,24578,5504,27553,5514,768,20469,6000,22403,6000,25058,6000,27936,6010,768,23043,6656,25617,6656,28320,6665,768,26209,7514,768,8568,768,9847,768,11349,768,12900,768,14322,768,15425,781,128,18822,5632,20101,5632,22035,5632,24706,5632,27648,5642,896,20596,6128,22531,6128,25185,6128,28016,6137,896,23170,6784,25729,6794,896,26304,7641,896,8696,896,9974,896,11477,896,13027,896,14450,896,15520,908,128,20740,6272,22674,6272,25297,6282,1040,23314,6928,25824,6937,1040,26384,7785,1040,8839,1040,10118,1040,11620,1040,13171,1040,14577,1040,15600,1052,128,23457,7104,25920,7113,1216,7960,1216,9015,1216,10293,1216,11796,1216,13346,1216,14705,1228,128,8152,1408,9206,1408,10485,1408,11987,1408,13506,1408,14816,1420,128,9414,1616,10692,1616,12179,1616,13649,1616,14912,1627,128,10932,1856,12370,1856,13793,1868,128,12546,2112,13920,2123,128,14032,2395,128,2681,128,2984,128,3318,128,3637,128,3907,128,4130,128,4304,143,0]
  | 11 => [39093,30752,39267,30752,39682,30752,40512,30759,16192,39363,30848,39777,30848,39104,30855,16192,40065,31175,16192,31910,16192,33412,16192,35779,16192,37745,16192,38624,16201,4512,39442,30928,39857,30935,16272,40144,31255,16272,31989,16272,33492,16272,35858,16272,37825,16281,4512,40304,31462,16480,32197,16480,33699,16480,36066,16480,38016,16489,4512,32628,16912,34131,16912,36465,16912,38272,16920,4512,34850,17696,36993,17705,4512,37440,18984,4512,20919,4512,23589,4512,26580,4512,28962,4512,30177,4523,544,39506,30992,39920,30999,16336,40208,31318,16336,32053,16336,33555,16336,35922,16336,37888,16345,4576,31526,16544,32260,16544,33763,16544,36129,16544,38080,16552,4576,32692,16976,34194,16976,36529,16985,4576,34914,17760,37056,17768,4576,37504,19048,4576,20982,4576,23653,4576,26643,4576,29026,4576,30240,4587,544,31653,16672,32388,16672,33890,16672,36257,16681,4704,32819,17104,34322,17104,36656,17112,4704,35041,17888,37168,17896,4704,19175,4704,21110,4704,23780,4704,26771,4704,29153,4704,30352,4714,544,33043,17328,34545,17328,36816,17336,4928,35249,18120,4928,19399,4928,21333,4928,24004,4928,26994,4928,29361,4939,544,35504,18472,5280,19750,5280,21685,5280,24355,5280,27330,5280,29616,5290,544,20246,5776,22180,5776,24835,5776,27729,5776,29856,5786,544,22820,6432,25394,6432,28129,6442,544,25986,7280,28496,7290,544,28768,8345,544,9624,544,11126,544,12677,544,14099,544,15202,544,15856,557,144,39553,31040,39968,31046,16384,31366,16384,32100,16384,33603,16384,35969,16384,37936,16392,4624,31573,16592,32308,16592,33810,16592,36177,16601,4624,32739,17024,34242,17024,36576,17032,4624,34961,17808,37104,17816,4624,19095,4624,21030,4624,23700,4624,26691,4624,29073,4624,30288,4634,592,31701,16720,32435,16720,33938,16720,36304,16728,4752,32867,17152,34369,17152,36704,17160,4752,35089,17944,4752,19223,4752,21157,4752,23828,4752,26818,4752,29201,4763,592,33090,17376,34593,17384,4976,35296,18168,4976,19446,4976,21381,4976,24051,4976,27042,4976,29408,4986,592,35552,18519,5328,19798,5328,21732,5328,24403,5328,27377,5328,29664,5338,592,20293,5824,22228,5824,24882,5824,27777,5834,592,22867,6480,25442,6480,28176,6490,592,26033,7328,28544,7337,592,8393,592,9671,592,11174,592,12724,592,14147,592,15249,592,15904,604,144,31780,16800,32515,16800,34017,16800,36384,16808,4832,32946,17232,34449,17240,4832,35168,18024,4832,19302,4832,21237,4832,23907,4832,26898,4832,29280,4842,672,33170,17456,34672,17464,5056,35376,18247,5056,19526,5056,21460,5056,24131,5056,27121,5056,29488,5066,672,18599,5408,19877,5408,21812,5408,24482,5408,27457,5418,672,20373,5904,22307,5904,24962,5904,27856,5914,672,22947,6560,25521,6560,28256,6569,672,26113,7418,672,8472,672,9751,672,11253,672,12804,672,14226,672,15329,685,144,33281,17568,34768,17575,5168,18359,5168,19637,5168,21572,5168,24242,5168,27233,5178,784,18710,5520,19989,5520,21923,5520,24594,5520,27568,5530,784,20484,6016,22419,6016,25073,6016,27952,6025,784,23058,6672,25633,6682,784,26224,7529,784,8584,784,9862,784,11365,784,12915,784,14338,784,15440,796,144,18838,5648,20116,5648,22051,5648,24721,5648,27664,5657,912,20612,6144,22546,6144,25201,6154,912,23186,6800,25744,6809,912,26320,7657,912,8711,912,9990,912,11492,912,13043,912,14465,912,15536,924,144,20755,6288,22690,6288,25312,6297,1056,23329,6944,25840,6953,1056,7800,1056,8855,1056,10133,1056,11636,1056,13186,1056,14593,1068,144,23473,7129,1232,7976,1232,9030,1232,10309,1232,11811,1232,13362,1232,14720,1244,144,8167,1424,9222,1424,10500,1424,12003,1424,13521,1424,14832,1435,144,9429,1632,10708,1632,12194,1632,13665,1644,144,10947,1872,12386,1872,13808,1883,144,12561,2128,13936,2139,144,2410,144,2697,144,2999,144,3334,144,3652,144,3923,144,4145,144,4320,158,0]
  | 12 => [39569,31063,16400,31381,16400,32116,16400,33618,16400,35985,16409,4640,31589,16608,32323,16608,33826,16608,36192,16616,4640,32755,17040,34257,17040,36592,17048,4640,34977,17832,4640,19111,4640,21045,4640,23716,4640,26706,4640,29089,4651,608,31716,16736,32451,16736,33953,16736,36320,16744,4768,32882,17168,34385,17176,4768,35104,17960,4768,19238,4768,21173,4768,23843,4768,26834,4768,29216,4778,608,33106,17392,34608,17400,4992,35312,18183,4992,19462,4992,21396,4992,24067,4992,27057,4992,29424,5002,608,18535,5344,19813,5344,21748,5344,24418,5344,27393,5354,608,20309,5840,22243,5840,24898,5840,27792,5850,608,22883,6496,25457,6496,28192,6505,608,26049,7354,608,8408,608,9687,608,11189,608,12740,608,14162,608,15265,621,160,31796,16816,32530,16816,34033,16824,4848,32962,17248,34464,17256,4848,35184,18039,4848,19318,4848,21252,4848,23923,4848,26913,4848,29296,4858,688,33185,17472,34688,17479,5072,18263,5072,19541,5072,21476,5072,24146,5072,27137,5082,688,18614,5424,19893,5424,21827,5424,24498,5424,27472,5434,688,20388,5920,22323,5920,24977,5920,27872,5929,688,22962,6576,25537,6586,688,26128,7433,688,8488,688,9766,688,11269,688,12819,688,14242,688,15344,700,160,33297,17592,5184,18374,5184,19653,5184,21587,5184,24258,5184,27248,5194,800,18726,5536,20004,5536,21939,5536,24609,5536,27584,5545,800,20500,6032,22434,6032,25089,6042,800,23074,6688,25648,6697,800,26240,7545,800,8599,800,9878,800,11380,800,12931,800,14353,800,15456,812,160,18853,5664,20132,5664,22066,5664,24737,5674,928,20627,6160,22562,6160,25216,6169,928,23201,6816,25760,6825,928,7672,928,8727,928,10005,928,11508,928,13058,928,14481,940,160,20771,6304,22705,6304,25328,6313,1072,23345,6969,1072,7816,1072,8870,1072,10149,1072,11651,1072,13202,1072,14608,1084,160,23488,7145,1248,7991,1248,9046,1248,10324,1248,11827,1248,13377,1248,14736,1259,160,8183,1440,9237,1440,10516,1440,12018,1440,13537,1452,160,9445,1648,10723,1648,12210,1648,13680,1659,160,10963,1888,12401,1888,13824,1899,160,12577,2155,160,2426,160,2712,160,3015,160,3349,160,3668,160,3938,160,4161,175,0]
  | 13 => [31811,16832,32546,16832,34048,16840,4864,32977,17264,34480,17271,4864,18055,4864,19333,4864,21268,4864,23938,4864,26929,4874,704,33201,17496,5088,18278,5088,19557,5088,21491,5088,24162,5088,27152,5098,704,18630,5440,19908,5440,21843,5440,24513,5440,27488,5449,704,20404,5936,22338,5936,24993,5946,704,22978,6592,25552,6601,704,26144,7449,704,8503,704,9782,704,11284,704,12835,704,14257,704,15360,716,176,33312,17607,5200,18390,5200,19668,5200,21603,5200,24273,5200,27264,5209,816,18741,5552,20020,5552,21954,5552,24625,5562,816,20515,6048,22450,6048,25104,6057,816,23089,6704,25664,6713,816,7560,816,8615,816,9893,816,11396,816,12946,816,14369,828,176,18869,5680,20147,5680,22082,5680,24752,5689,944,20643,6176,22577,6176,25232,6185,944,23217,6841,944,7688,944,8742,944,10021,944,11523,944,13074,944,14496,956,176,20786,6320,22721,6329,1088,23360,6985,1088,7831,1088,8886,1088,10164,1088,11667,1088,13217,1088,14624,1099,176,23504,7160,1264,8007,1264,9061,1264,10340,1264,11842,1264,13393,1276,176,8198,1456,9253,1456,10531,1456,12034,1456,13552,1467,176,9460,1664,10739,1664,12225,1664,13696,1675,176,10978,1904,12417,1915,176,12592,2171,176,2441,176,2728,176,3030,176,3365,176,3683,176,3954,176,4176,190,0]
  | 14 => [0,17623,5216,18405,5216,19684,5216,21618,5216,24289,5226,832,18757,5568,20035,5568,21970,5568,24640,5577,832,20531,6064,22465,6064,25120,6073,832,23105,6729,832,7576,832,8630,832,9909,832,11411,832,12962,832,14384,844,192,18884,5696,20163,5696,22097,5696,24768,5705,960,20658,6192,22593,6201,960,23232,6857,960,7703,960,8758,960,10036,960,11539,960,13089,960,14512,971,192,20802,6336,22736,6345,1104,23376,7000,1104,7847,1104,8901,1104,10180,1104,11682,1104,13233,1116,192,7176,1280,8022,1280,9077,1280,10355,1280,11858,1280,13408,1291,192,8214,1472,9268,1472,10547,1472,12049,1472,13568,1483,192,9476,1680,10754,1680,12241,1691,192,10994,1920,12432,1931,192,12608,2186,192,2457,192,2743,192,3046,192,3380,192,3699,192,3969,192,4192,206,0]
  | 15 => [18900,5712,20178,5712,22113,5721,976,20674,6208,22608,6217,976,23248,6872,976,7719,976,8773,976,10052,976,11554,976,13105,988,208,20817,6352,22752,6360,1120,7016,1120,7862,1120,8917,1120,10195,1120,11698,1120,13248,1131,208,7191,1296,8038,1296,9092,1296,10371,1296,11873,1296,13424,1307,208,8229,1488,9284,1488,10562,1488,12065,1499,208,9491,1696,10770,1696,12256,1707,208,11009,1936,12448,1946,208,2202,208,2472,208,2759,208,3061,208,3396,208,3714,208,3985,222,0]
  | 16 => [20833,6377,1136,7031,1136,7878,1136,8932,1136,10211,1136,11713,1136,13264,1147,224,7207,1312,8053,1312,9108,1312,10386,1312,11889,1323,224,8245,1504,9299,1504,10578,1504,12080,1515,224,9507,1712,10785,1712,12272,1722,224,11025,1963,224,2217,224,2488,224,2774,224,3077,224,3411,224,3730,224,4000,238,0]
  | 17 => [7222,1328,8069,1328,9123,1328,10402,1328,11904,1339,240,8260,1520,9315,1520,10593,1520,12096,1530,240,9522,1728,10801,1739,240,11040,1978,240,2233,240,2503,240,2790,240,3092,240,3427,240,3745,240,4016,253,0]
  | 18 => [8276,1536,9330,1536,10609,1547,256,9538,1744,10816,1754,256,11056,1994,256,2248,256,2519,256,2805,256,3108,256,3442,256,3761,270,0]
  | 19 => [9553,1760,10832,1770,272,2009,272,2264,272,2534,272,2821,272,3123,272,3458,272,3776,285,0]
  | 20 => [2025,288,2279,288,2550,288,2836,288,3139,288,3473,288,3792,301,0]
  | 21 => [2295,304,2565,304,2852,304,3154,304,3489,317,0]
  | 22 => [2581,320,2867,320,3170,320,3504,333,0]
  | 23 => [2883,336,3185,336,3520,348,0]
  | 24 => [3201,365,0]
  | 25 => [379,0]
  | 26 => [394,0]
  | 27 => [408,0]
  | 28 => [423,0]
  | 29 => [437,0]
  | 30 => [452,0]
  | 31 => [466,0]
  | 32 => [481,0]
  | 33 => [0]
  | 34 => [0]
  | 35 => [0]
  | 36 => [0]
  | 37 => [0]
  | 38 => [0]
  | 39 => [0]
  | 40 => [0]
  | 41 => [0]
  | 42 => [0]
  | 43 => [0]
  | 44 => [0]
  | 45 => [0]
  | 46 => [0]
  | 47 => [0]
  | 48 => [0]
  | 49 => [0]
  | 50 => []
  | 51 => []
  | 52 => []
  | 53 => []
  | 54 => []
  | 55 => []
  | 56 => []
  | 57 => []
  | 58 => []
  | 59 => []
  | 60 => []
  | 61 => []
  | 62 => []
  | 63 => []
  | 64 => []
  | 65 => []
  | 66 => []
  | 67 => []
  | 68 => []
  | 69 => []
  | 70 => []
  | 71 => []
  | 72 => []
  | 73 => []
  | 74 => []
  | 75 => []
  | 76 => []
  | 77 => []
  | 78 => []
  | 79 => []
  | 80 => []
  | 81 => []
  | 82 => []
  | 83 => []
  | 84 => []
  | 85 => []
  | 86 => []
  | 87 => []
  | 88 => []
  | 89 => []
  | 90 => []
  | 91 => []
  | 92 => []
  | 93 => []
  | 94 => []
  | 95 => []
  | 96 => []
  | 97 => []
  | 98 => [0]
  | _ => []

def origins (b : ℕ) : List ℕ :=
  (originRuns b).flatMap (fun z => List.replicate (z%16+1) (z/16))


end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
def gateBlock (b : ℕ) : Bool :=
  let size := if b < 64 then 1 else 8
  let start := if b < 64 then 1*b else 64+8*(b-64)
  (List.range size).all (fun j=> if start+j < gateCount then gateOK gateData coeffId (start+j) else true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock14 : gateBlock 14=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock15 : gateBlock 15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock16 : gateBlock 16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock17 : gateBlock 17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock18 : gateBlock 18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock19 : gateBlock 19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock20 : gateBlock 20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock21 : gateBlock 21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock22 : gateBlock 22=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock23 : gateBlock 23=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock24 : gateBlock 24=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock25 : gateBlock 25=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock26 : gateBlock 26=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock27 : gateBlock 27=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock28 : gateBlock 28=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock29 : gateBlock 29=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock30 : gateBlock 30=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock31 : gateBlock 31=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock32 : gateBlock 32=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock33 : gateBlock 33=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock34 : gateBlock 34=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock35 : gateBlock 35=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock36 : gateBlock 36=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock37 : gateBlock 37=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock38 : gateBlock 38=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock39 : gateBlock 39=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock40 : gateBlock 40=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock41 : gateBlock 41=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock42 : gateBlock 42=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock43 : gateBlock 43=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock44 : gateBlock 44=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock45 : gateBlock 45=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock46 : gateBlock 46=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock47 : gateBlock 47=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock48 : gateBlock 48=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock49 : gateBlock 49=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock50 : gateBlock 50=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock51 : gateBlock 51=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock52 : gateBlock 52=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock53 : gateBlock 53=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock54 : gateBlock 54=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock55 : gateBlock 55=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock56 : gateBlock 56=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock57 : gateBlock 57=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock58 : gateBlock 58=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock59 : gateBlock 59=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock60 : gateBlock 60=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock61 : gateBlock 61=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock62 : gateBlock 62=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock63 : gateBlock 63=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock68 : gateBlock 68=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock69 : gateBlock 69=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock70 : gateBlock 70=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock71 : gateBlock 71=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock72 : gateBlock 72=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock73 : gateBlock 73=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock74 : gateBlock 74=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock75 : gateBlock 75=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock76 : gateBlock 76=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock77 : gateBlock 77=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock78 : gateBlock 78=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock79 : gateBlock 79=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock80 : gateBlock 80=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock81 : gateBlock 81=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock82 : gateBlock 82=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock83 : gateBlock 83=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock84 : gateBlock 84=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock85 : gateBlock 85=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock86 : gateBlock 86=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock87 : gateBlock 87=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock88 : gateBlock 88=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock89 : gateBlock 89=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock90 : gateBlock 90=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock91 : gateBlock 91=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock92 : gateBlock 92=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock93 : gateBlock 93=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock94 : gateBlock 94=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock95 : gateBlock 95=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock96 : gateBlock 96=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock97 : gateBlock 97=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock98 : gateBlock 98=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock99 : gateBlock 99=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock100 : gateBlock 100=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock101 : gateBlock 101=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock102 : gateBlock 102=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock103 : gateBlock 103=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock104 : gateBlock 104=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock105 : gateBlock 105=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock106 : gateBlock 106=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock107 : gateBlock 107=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock108 : gateBlock 108=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock109 : gateBlock 109=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock110 : gateBlock 110=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock111 : gateBlock 111=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock112 : gateBlock 112=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock113 : gateBlock 113=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock114 : gateBlock 114=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock115 : gateBlock 115=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock116 : gateBlock 116=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock117 : gateBlock 117=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock118 : gateBlock 118=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock119 : gateBlock 119=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock120 : gateBlock 120=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock121 : gateBlock 121=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock122 : gateBlock 122=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock123 : gateBlock 123=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock124 : gateBlock 124=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock125 : gateBlock 125=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock126 : gateBlock 126=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock127 : gateBlock 127=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock128 : gateBlock 128=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock129 : gateBlock 129=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock130 : gateBlock 130=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock131 : gateBlock 131=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock132 : gateBlock 132=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock133 : gateBlock 133=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock134 : gateBlock 134=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock135 : gateBlock 135=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock136 : gateBlock 136=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock137 : gateBlock 137=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock138 : gateBlock 138=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock139 : gateBlock 139=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock140 : gateBlock 140=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock141 : gateBlock 141=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock142 : gateBlock 142=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock143 : gateBlock 143=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock144 : gateBlock 144=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock145 : gateBlock 145=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock146 : gateBlock 146=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock147 : gateBlock 147=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock148 : gateBlock 148=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock149 : gateBlock 149=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock150 : gateBlock 150=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock151 : gateBlock 151=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock152 : gateBlock 152=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock153 : gateBlock 153=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock154 : gateBlock 154=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock155 : gateBlock 155=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock156 : gateBlock 156=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock157 : gateBlock 157=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock158 : gateBlock 158=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock159 : gateBlock 159=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock160 : gateBlock 160=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock161 : gateBlock 161=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock162 : gateBlock 162=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock163 : gateBlock 163=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock164 : gateBlock 164=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock165 : gateBlock 165=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock166 : gateBlock 166=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock167 : gateBlock 167=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock168 : gateBlock 168=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock169 : gateBlock 169=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock170 : gateBlock 170=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock171 : gateBlock 171=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock172 : gateBlock 172=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock173 : gateBlock 173=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock174 : gateBlock 174=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock175 : gateBlock 175=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock176 : gateBlock 176=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock177 : gateBlock 177=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock178 : gateBlock 178=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock179 : gateBlock 179=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock180 : gateBlock 180=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock181 : gateBlock 181=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock182 : gateBlock 182=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock183 : gateBlock 183=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock184 : gateBlock 184=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock185 : gateBlock 185=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock186 : gateBlock 186=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock187 : gateBlock 187=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock188 : gateBlock 188=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock189 : gateBlock 189=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock190 : gateBlock 190=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock191 : gateBlock 191=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock192 : gateBlock 192=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock193 : gateBlock 193=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock194 : gateBlock 194=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock195 : gateBlock 195=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock196 : gateBlock 196=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock197 : gateBlock 197=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock198 : gateBlock 198=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock199 : gateBlock 199=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock200 : gateBlock 200=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock201 : gateBlock 201=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock202 : gateBlock 202=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock203 : gateBlock 203=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock204 : gateBlock 204=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock205 : gateBlock 205=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock206 : gateBlock 206=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock207 : gateBlock 207=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock208 : gateBlock 208=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock209 : gateBlock 209=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock210 : gateBlock 210=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock211 : gateBlock 211=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock212 : gateBlock 212=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock213 : gateBlock 213=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock214 : gateBlock 214=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock215 : gateBlock 215=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock216 : gateBlock 216=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock217 : gateBlock 217=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock218 : gateBlock 218=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock219 : gateBlock 219=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock220 : gateBlock 220=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock221 : gateBlock 221=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock222 : gateBlock 222=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock223 : gateBlock 223=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock224 : gateBlock 224=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock225 : gateBlock 225=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock226 : gateBlock 226=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock227 : gateBlock 227=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock228 : gateBlock 228=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock229 : gateBlock 229=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock230 : gateBlock 230=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock231 : gateBlock 231=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock232 : gateBlock 232=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock233 : gateBlock 233=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock234 : gateBlock 234=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock235 : gateBlock 235=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock236 : gateBlock 236=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock237 : gateBlock 237=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock238 : gateBlock 238=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock239 : gateBlock 239=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock240 : gateBlock 240=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock241 : gateBlock 241=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock242 : gateBlock 242=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock243 : gateBlock 243=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock244 : gateBlock 244=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock245 : gateBlock 245=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock246 : gateBlock 246=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock247 : gateBlock 247=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock248 : gateBlock 248=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock249 : gateBlock 249=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock250 : gateBlock 250=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock251 : gateBlock 251=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock252 : gateBlock 252=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock253 : gateBlock 253=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock254 : gateBlock 254=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock255 : gateBlock 255=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock256 : gateBlock 256=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock257 : gateBlock 257=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock258 : gateBlock 258=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock259 : gateBlock 259=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock260 : gateBlock 260=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock261 : gateBlock 261=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock262 : gateBlock 262=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock263 : gateBlock 263=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock264 : gateBlock 264=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock265 : gateBlock 265=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock266 : gateBlock 266=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock267 : gateBlock 267=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock268 : gateBlock 268=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock269 : gateBlock 269=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock270 : gateBlock 270=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock271 : gateBlock 271=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock272 : gateBlock 272=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock273 : gateBlock 273=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock274 : gateBlock 274=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock275 : gateBlock 275=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock276 : gateBlock 276=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock277 : gateBlock 277=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock278 : gateBlock 278=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock279 : gateBlock 279=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock280 : gateBlock 280=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock281 : gateBlock 281=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock282 : gateBlock 282=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock283 : gateBlock 283=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock284 : gateBlock 284=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock285 : gateBlock 285=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock286 : gateBlock 286=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock287 : gateBlock 287=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock288 : gateBlock 288=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock289 : gateBlock 289=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock290 : gateBlock 290=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock291 : gateBlock 291=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock292 : gateBlock 292=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock293 : gateBlock 293=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock294 : gateBlock 294=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock295 : gateBlock 295=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock296 : gateBlock 296=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock297 : gateBlock 297=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock298 : gateBlock 298=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock299 : gateBlock 299=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock300 : gateBlock 300=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock301 : gateBlock 301=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock302 : gateBlock 302=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock303 : gateBlock 303=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock304 : gateBlock 304=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock305 : gateBlock 305=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock306 : gateBlock 306=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock307 : gateBlock 307=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock308 : gateBlock 308=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock309 : gateBlock 309=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock310 : gateBlock 310=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock311 : gateBlock 311=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock312 : gateBlock 312=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock313 : gateBlock 313=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock314 : gateBlock 314=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock315 : gateBlock 315=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock316 : gateBlock 316=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock317 : gateBlock 317=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock318 : gateBlock 318=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock319 : gateBlock 319=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock320 : gateBlock 320=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock321 : gateBlock 321=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock322 : gateBlock 322=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock323 : gateBlock 323=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock324 : gateBlock 324=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock325 : gateBlock 325=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock326 : gateBlock 326=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock327 : gateBlock 327=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock328 : gateBlock 328=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock329 : gateBlock 329=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock330 : gateBlock 330=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock331 : gateBlock 331=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock332 : gateBlock 332=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock333 : gateBlock 333=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock334 : gateBlock 334=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock335 : gateBlock 335=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock336 : gateBlock 336=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock337 : gateBlock 337=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock338 : gateBlock 338=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock339 : gateBlock 339=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock340 : gateBlock 340=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock341 : gateBlock 341=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock342 : gateBlock 342=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock343 : gateBlock 343=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock344 : gateBlock 344=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock345 : gateBlock 345=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock346 : gateBlock 346=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock347 : gateBlock 347=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock348 : gateBlock 348=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock349 : gateBlock 349=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock350 : gateBlock 350=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock351 : gateBlock 351=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock352 : gateBlock 352=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock353 : gateBlock 353=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock354 : gateBlock 354=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock355 : gateBlock 355=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock356 : gateBlock 356=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock357 : gateBlock 357=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock358 : gateBlock 358=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock359 : gateBlock 359=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock360 : gateBlock 360=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock361 : gateBlock 361=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock362 : gateBlock 362=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock363 : gateBlock 363=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock364 : gateBlock 364=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock365 : gateBlock 365=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock366 : gateBlock 366=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock367 : gateBlock 367=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock368 : gateBlock 368=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock369 : gateBlock 369=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock370 : gateBlock 370=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock371 : gateBlock 371=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock372 : gateBlock 372=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock373 : gateBlock 373=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock374 : gateBlock 374=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock375 : gateBlock 375=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock376 : gateBlock 376=true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
private theorem gateBlocks_0_11 (b : ℕ) (low : 0 ≤ b) (high : b < 11) : gateBlock b=true := by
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

private theorem gateBlocks_11_23 (b : ℕ) (low : 11 ≤ b) (high : b < 23) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_23 (b : ℕ) (low : 0 ≤ b) (high : b < 23) : gateBlock b=true := by
  by_cases bound : b < 11
  · exact gateBlocks_0_11 b low bound
  · exact gateBlocks_11_23 b (by omega) high

private theorem gateBlocks_23_35 (b : ℕ) (low : 23 ≤ b) (high : b < 35) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_35_47 (b : ℕ) (low : 35 ≤ b) (high : b < 47) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_23_47 (b : ℕ) (low : 23 ≤ b) (high : b < 47) : gateBlock b=true := by
  by_cases bound : b < 35
  · exact gateBlocks_23_35 b low bound
  · exact gateBlocks_35_47 b (by omega) high

private theorem gateBlocks_0_47 (b : ℕ) (low : 0 ≤ b) (high : b < 47) : gateBlock b=true := by
  by_cases bound : b < 23
  · exact gateBlocks_0_23 b low bound
  · exact gateBlocks_23_47 b (by omega) high

private theorem gateBlocks_47_58 (b : ℕ) (low : 47 ≤ b) (high : b < 58) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_58_70 (b : ℕ) (low : 58 ≤ b) (high : b < 70) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_47_70 (b : ℕ) (low : 47 ≤ b) (high : b < 70) : gateBlock b=true := by
  by_cases bound : b < 58
  · exact gateBlocks_47_58 b low bound
  · exact gateBlocks_58_70 b (by omega) high

private theorem gateBlocks_70_82 (b : ℕ) (low : 70 ≤ b) (high : b < 82) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_82_94 (b : ℕ) (low : 82 ≤ b) (high : b < 94) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_70_94 (b : ℕ) (low : 70 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_70_82 b low bound
  · exact gateBlocks_82_94 b (by omega) high

private theorem gateBlocks_47_94 (b : ℕ) (low : 47 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 70
  · exact gateBlocks_47_70 b low bound
  · exact gateBlocks_70_94 b (by omega) high

private theorem gateBlocks_0_94 (b : ℕ) (low : 0 ≤ b) (high : b < 94) : gateBlock b=true := by
  by_cases bound : b < 47
  · exact gateBlocks_0_47 b low bound
  · exact gateBlocks_47_94 b (by omega) high

private theorem gateBlocks_94_105 (b : ℕ) (low : 94 ≤ b) (high : b < 105) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104

private theorem gateBlocks_105_117 (b : ℕ) (low : 105 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock105
  · exact gateBlock106
  · exact gateBlock107
  · exact gateBlock108
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114
  · exact gateBlock115
  · exact gateBlock116

private theorem gateBlocks_94_117 (b : ℕ) (low : 94 ≤ b) (high : b < 117) : gateBlock b=true := by
  by_cases bound : b < 105
  · exact gateBlocks_94_105 b low bound
  · exact gateBlocks_105_117 b (by omega) high

private theorem gateBlocks_117_129 (b : ℕ) (low : 117 ≤ b) (high : b < 129) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123
  · exact gateBlock124
  · exact gateBlock125
  · exact gateBlock126
  · exact gateBlock127
  · exact gateBlock128

private theorem gateBlocks_129_141 (b : ℕ) (low : 129 ≤ b) (high : b < 141) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock129
  · exact gateBlock130
  · exact gateBlock131
  · exact gateBlock132
  · exact gateBlock133
  · exact gateBlock134
  · exact gateBlock135
  · exact gateBlock136
  · exact gateBlock137
  · exact gateBlock138
  · exact gateBlock139
  · exact gateBlock140

private theorem gateBlocks_117_141 (b : ℕ) (low : 117 ≤ b) (high : b < 141) : gateBlock b=true := by
  by_cases bound : b < 129
  · exact gateBlocks_117_129 b low bound
  · exact gateBlocks_129_141 b (by omega) high

private theorem gateBlocks_94_141 (b : ℕ) (low : 94 ≤ b) (high : b < 141) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_94_117 b low bound
  · exact gateBlocks_117_141 b (by omega) high

private theorem gateBlocks_141_152 (b : ℕ) (low : 141 ≤ b) (high : b < 152) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock141
  · exact gateBlock142
  · exact gateBlock143
  · exact gateBlock144
  · exact gateBlock145
  · exact gateBlock146
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151

private theorem gateBlocks_152_164 (b : ℕ) (low : 152 ≤ b) (high : b < 164) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154
  · exact gateBlock155
  · exact gateBlock156
  · exact gateBlock157
  · exact gateBlock158
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162
  · exact gateBlock163

private theorem gateBlocks_141_164 (b : ℕ) (low : 141 ≤ b) (high : b < 164) : gateBlock b=true := by
  by_cases bound : b < 152
  · exact gateBlocks_141_152 b low bound
  · exact gateBlocks_152_164 b (by omega) high

private theorem gateBlocks_164_176 (b : ℕ) (low : 164 ≤ b) (high : b < 176) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock164
  · exact gateBlock165
  · exact gateBlock166
  · exact gateBlock167
  · exact gateBlock168
  · exact gateBlock169
  · exact gateBlock170
  · exact gateBlock171
  · exact gateBlock172
  · exact gateBlock173
  · exact gateBlock174
  · exact gateBlock175

private theorem gateBlocks_176_188 (b : ℕ) (low : 176 ≤ b) (high : b < 188) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187

private theorem gateBlocks_164_188 (b : ℕ) (low : 164 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 176
  · exact gateBlocks_164_176 b low bound
  · exact gateBlocks_176_188 b (by omega) high

private theorem gateBlocks_141_188 (b : ℕ) (low : 141 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 164
  · exact gateBlocks_141_164 b low bound
  · exact gateBlocks_164_188 b (by omega) high

private theorem gateBlocks_94_188 (b : ℕ) (low : 94 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 141
  · exact gateBlocks_94_141 b low bound
  · exact gateBlocks_141_188 b (by omega) high

private theorem gateBlocks_0_188 (b : ℕ) (low : 0 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 94
  · exact gateBlocks_0_94 b low bound
  · exact gateBlocks_94_188 b (by omega) high

private theorem gateBlocks_188_199 (b : ℕ) (low : 188 ≤ b) (high : b < 199) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock188
  · exact gateBlock189
  · exact gateBlock190
  · exact gateBlock191
  · exact gateBlock192
  · exact gateBlock193
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198

private theorem gateBlocks_199_211 (b : ℕ) (low : 199 ≤ b) (high : b < 211) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201
  · exact gateBlock202
  · exact gateBlock203
  · exact gateBlock204
  · exact gateBlock205
  · exact gateBlock206
  · exact gateBlock207
  · exact gateBlock208
  · exact gateBlock209
  · exact gateBlock210

private theorem gateBlocks_188_211 (b : ℕ) (low : 188 ≤ b) (high : b < 211) : gateBlock b=true := by
  by_cases bound : b < 199
  · exact gateBlocks_188_199 b low bound
  · exact gateBlocks_199_211 b (by omega) high

private theorem gateBlocks_211_223 (b : ℕ) (low : 211 ≤ b) (high : b < 223) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220
  · exact gateBlock221
  · exact gateBlock222

private theorem gateBlocks_223_235 (b : ℕ) (low : 223 ≤ b) (high : b < 235) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock223
  · exact gateBlock224
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234

private theorem gateBlocks_211_235 (b : ℕ) (low : 211 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 223
  · exact gateBlocks_211_223 b low bound
  · exact gateBlocks_223_235 b (by omega) high

private theorem gateBlocks_188_235 (b : ℕ) (low : 188 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 211
  · exact gateBlocks_188_211 b low bound
  · exact gateBlocks_211_235 b (by omega) high

private theorem gateBlocks_235_246 (b : ℕ) (low : 235 ≤ b) (high : b < 246) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock235
  · exact gateBlock236
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245

private theorem gateBlocks_246_258 (b : ℕ) (low : 246 ≤ b) (high : b < 258) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257

private theorem gateBlocks_235_258 (b : ℕ) (low : 235 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 246
  · exact gateBlocks_235_246 b low bound
  · exact gateBlocks_246_258 b (by omega) high

private theorem gateBlocks_258_270 (b : ℕ) (low : 258 ≤ b) (high : b < 270) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269

private theorem gateBlocks_270_282 (b : ℕ) (low : 270 ≤ b) (high : b < 282) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock270
  · exact gateBlock271
  · exact gateBlock272
  · exact gateBlock273
  · exact gateBlock274
  · exact gateBlock275
  · exact gateBlock276
  · exact gateBlock277
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281

private theorem gateBlocks_258_282 (b : ℕ) (low : 258 ≤ b) (high : b < 282) : gateBlock b=true := by
  by_cases bound : b < 270
  · exact gateBlocks_258_270 b low bound
  · exact gateBlocks_270_282 b (by omega) high

private theorem gateBlocks_235_282 (b : ℕ) (low : 235 ≤ b) (high : b < 282) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_235_258 b low bound
  · exact gateBlocks_258_282 b (by omega) high

private theorem gateBlocks_188_282 (b : ℕ) (low : 188 ≤ b) (high : b < 282) : gateBlock b=true := by
  by_cases bound : b < 235
  · exact gateBlocks_188_235 b low bound
  · exact gateBlocks_235_282 b (by omega) high

private theorem gateBlocks_282_293 (b : ℕ) (low : 282 ≤ b) (high : b < 293) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286
  · exact gateBlock287
  · exact gateBlock288
  · exact gateBlock289
  · exact gateBlock290
  · exact gateBlock291
  · exact gateBlock292

private theorem gateBlocks_293_305 (b : ℕ) (low : 293 ≤ b) (high : b < 305) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302
  · exact gateBlock303
  · exact gateBlock304

private theorem gateBlocks_282_305 (b : ℕ) (low : 282 ≤ b) (high : b < 305) : gateBlock b=true := by
  by_cases bound : b < 293
  · exact gateBlocks_282_293 b low bound
  · exact gateBlocks_293_305 b (by omega) high

private theorem gateBlocks_305_317 (b : ℕ) (low : 305 ≤ b) (high : b < 317) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock305
  · exact gateBlock306
  · exact gateBlock307
  · exact gateBlock308
  · exact gateBlock309
  · exact gateBlock310
  · exact gateBlock311
  · exact gateBlock312
  · exact gateBlock313
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316

private theorem gateBlocks_317_329 (b : ℕ) (low : 317 ≤ b) (high : b < 329) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock317
  · exact gateBlock318
  · exact gateBlock319
  · exact gateBlock320
  · exact gateBlock321
  · exact gateBlock322
  · exact gateBlock323
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326
  · exact gateBlock327
  · exact gateBlock328

private theorem gateBlocks_305_329 (b : ℕ) (low : 305 ≤ b) (high : b < 329) : gateBlock b=true := by
  by_cases bound : b < 317
  · exact gateBlocks_305_317 b low bound
  · exact gateBlocks_317_329 b (by omega) high

private theorem gateBlocks_282_329 (b : ℕ) (low : 282 ≤ b) (high : b < 329) : gateBlock b=true := by
  by_cases bound : b < 305
  · exact gateBlocks_282_305 b low bound
  · exact gateBlocks_305_329 b (by omega) high

private theorem gateBlocks_329_341 (b : ℕ) (low : 329 ≤ b) (high : b < 341) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334
  · exact gateBlock335
  · exact gateBlock336
  · exact gateBlock337
  · exact gateBlock338
  · exact gateBlock339
  · exact gateBlock340

private theorem gateBlocks_341_353 (b : ℕ) (low : 341 ≤ b) (high : b < 353) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock341
  · exact gateBlock342
  · exact gateBlock343
  · exact gateBlock344
  · exact gateBlock345
  · exact gateBlock346
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350
  · exact gateBlock351
  · exact gateBlock352

private theorem gateBlocks_329_353 (b : ℕ) (low : 329 ≤ b) (high : b < 353) : gateBlock b=true := by
  by_cases bound : b < 341
  · exact gateBlocks_329_341 b low bound
  · exact gateBlocks_341_353 b (by omega) high

private theorem gateBlocks_353_365 (b : ℕ) (low : 353 ≤ b) (high : b < 365) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355
  · exact gateBlock356
  · exact gateBlock357
  · exact gateBlock358
  · exact gateBlock359
  · exact gateBlock360
  · exact gateBlock361
  · exact gateBlock362
  · exact gateBlock363
  · exact gateBlock364

private theorem gateBlocks_365_377 (b : ℕ) (low : 365 ≤ b) (high : b < 377) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock365
  · exact gateBlock366
  · exact gateBlock367
  · exact gateBlock368
  · exact gateBlock369
  · exact gateBlock370
  · exact gateBlock371
  · exact gateBlock372
  · exact gateBlock373
  · exact gateBlock374
  · exact gateBlock375
  · exact gateBlock376

private theorem gateBlocks_353_377 (b : ℕ) (low : 353 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 365
  · exact gateBlocks_353_365 b low bound
  · exact gateBlocks_365_377 b (by omega) high

private theorem gateBlocks_329_377 (b : ℕ) (low : 329 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 353
  · exact gateBlocks_329_353 b low bound
  · exact gateBlocks_353_377 b (by omega) high

private theorem gateBlocks_282_377 (b : ℕ) (low : 282 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 329
  · exact gateBlocks_282_329 b low bound
  · exact gateBlocks_329_377 b (by omega) high

private theorem gateBlocks_188_377 (b : ℕ) (low : 188 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 282
  · exact gateBlocks_188_282 b low bound
  · exact gateBlocks_282_377 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 188
  · exact gateBlocks_0_188 b low bound
  · exact gateBlocks_188_377 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2568 := hi
  by_cases early : i < 64
  · have group := gateBlocks (i/1) (Nat.zero_le _) (by omega)
    simp only [gateBlock, if_pos (show i/1 < 64 by omega)] at group
    have bit := List.all_eq_true.mp group (i%1) (List.mem_range.mpr (by omega))
    rw [show 1*(i/1)+i%1=i by omega,if_pos hi] at bit
    exact bit
  have group := gateBlocks (64+(i-64)/8) (Nat.zero_le _) (by omega)
  simp only [gateBlock, if_neg (show ¬64+(i-64)/8 < 64 by omega)] at group
  have bit := List.all_eq_true.mp group ((i-64)%8) (List.mem_range.mpr (by omega))
  rw [show 64+8*(64+(i-64)/8-64)+(i-64)%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 98 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 49 2 0 98

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 98 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 98 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=98) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 98 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 49 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
open ToroidalSide98Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 98)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=98 ∧ b*a/98 < width (gateData id).cap 0 0)
  | [],_ => false

def nextFirst : List ℕ → List ℕ
  | a::b::xs =>
    match xs.reverse with
    | [] => [a,b]
    | c::cs => a::c::b::cs
  | xs => xs

theorem nextFirst_perm (s : List ℕ) : (nextFirst s).Perm s := by
  rcases s with _|⟨a,_|⟨b,xs⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  have p := ((List.reverse_perm xs).cons b).cons a
  cases eq : xs.reverse with
  | nil => rw [eq] at p; simpa only [nextFirst,eq] using p
  | cons c cs =>
    rw [eq] at p
    simp only [nextFirst,eq]
    exact ((List.Perm.swap b c cs).cons a).trans p

def firstFifth : List ℕ → List ℕ
  | a::b::c::d::e::xs => e::b::c::d::a::xs
  | xs => xs

theorem firstFifth_perm (s : List ℕ) : (firstFifth s).Perm s := by
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,xs⟩⟩⟩⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  have cycle (x : ℕ) : (x::b::c::d::xs).Perm (b::c::d::x::xs) :=
    (List.Perm.swap b x (c::d::xs)).trans
      (((List.Perm.swap c x (d::xs)).cons b).trans (((List.Perm.swap d x xs).cons c).cons b))
  exact ((cycle a).symm.cons e).trans
    ((List.Perm.swap a e (b::c::d::xs)).trans ((cycle e).cons a))

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  if s=[14,14,14,14,14,14,14] then true else
    canStart s.reverse id || (canStart (nextFirst s) id || canStart (firstFifth s.reverse) id)

def cover : List (List ℕ)→List ℕ→Bool
  | [],ids => ids.isEmpty
  | _::_,[] => false
  | s::ss,id::ids => rootOK s id && cover ss ids

theorem cover_mem (ss : List (List ℕ)) (ids : List ℕ) (ok : cover ss ids=true)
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

def initial (b : ℕ) : List (List ℕ) :=
  (enum 48 b b (98-b)).map (b::·)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first2 : cover (initial 2) (origins 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first3 : cover (initial 3) (origins 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first4 : cover (initial 4) (origins 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first5 : cover (initial 5) (origins 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first6 : cover (initial 6) (origins 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first7 : cover (initial 7) (origins 7) = true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
open ToroidalSide98Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first8 : cover (initial 8) (origins 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first9 : cover (initial 9) (origins 9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first10 : cover (initial 10) (origins 10) = true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
open ToroidalSide98Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first11 : cover (initial 11) (origins 11) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first12 : cover (initial 12) (origins 12) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first13 : cover (initial 13) (origins 13) = true := by decide +kernel

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
open ToroidalSide98Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first14 : cover (initial 14) (origins 14) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first15 : cover (initial 15) (origins 15) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first16 : cover (initial 16) (origins 16) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first17 : cover (initial 17) (origins 17) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first18 : cover (initial 18) (origins 18) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first19 : cover (initial 19) (origins 19) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first20 : cover (initial 20) (origins 20) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first21 : cover (initial 21) (origins 21) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first22 : cover (initial 22) (origins 22) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first23 : cover (initial 23) (origins 23) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first24 : cover (initial 24) (origins 24) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first25 : cover (initial 25) (origins 25) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first26 : cover (initial 26) (origins 26) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first27 : cover (initial 27) (origins 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first28 : cover (initial 28) (origins 28) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first29 : cover (initial 29) (origins 29) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first30 : cover (initial 30) (origins 30) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first31 : cover (initial 31) (origins 31) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first32 : cover (initial 32) (origins 32) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first33 : cover (initial 33) (origins 33) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first34 : cover (initial 34) (origins 34) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first35 : cover (initial 35) (origins 35) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first36 : cover (initial 36) (origins 36) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first37 : cover (initial 37) (origins 37) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first38 : cover (initial 38) (origins 38) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first39 : cover (initial 39) (origins 39) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first40 : cover (initial 40) (origins 40) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first41 : cover (initial 41) (origins 41) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first42 : cover (initial 42) (origins 42) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first43 : cover (initial 43) (origins 43) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first44 : cover (initial 44) (origins 44) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first45 : cover (initial 45) (origins 45) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first46 : cover (initial 46) (origins 46) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first47 : cover (initial 47) (origins 47) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first48 : cover (initial 48) (origins 48) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first49 : cover (initial 49) (origins 49) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first50 : cover (initial 50) (origins 50) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first51 : cover (initial 51) (origins 51) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first52 : cover (initial 52) (origins 52) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first53 : cover (initial 53) (origins 53) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first54 : cover (initial 54) (origins 54) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first55 : cover (initial 55) (origins 55) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first56 : cover (initial 56) (origins 56) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first57 : cover (initial 57) (origins 57) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first58 : cover (initial 58) (origins 58) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first59 : cover (initial 59) (origins 59) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first60 : cover (initial 60) (origins 60) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first61 : cover (initial 61) (origins 61) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first62 : cover (initial 62) (origins 62) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first63 : cover (initial 63) (origins 63) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first64 : cover (initial 64) (origins 64) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first65 : cover (initial 65) (origins 65) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first66 : cover (initial 66) (origins 66) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first67 : cover (initial 67) (origins 67) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first68 : cover (initial 68) (origins 68) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first69 : cover (initial 69) (origins 69) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first70 : cover (initial 70) (origins 70) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first71 : cover (initial 71) (origins 71) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first72 : cover (initial 72) (origins 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first73 : cover (initial 73) (origins 73) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first74 : cover (initial 74) (origins 74) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first75 : cover (initial 75) (origins 75) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first76 : cover (initial 76) (origins 76) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first77 : cover (initial 77) (origins 77) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first78 : cover (initial 78) (origins 78) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first79 : cover (initial 79) (origins 79) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first80 : cover (initial 80) (origins 80) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first81 : cover (initial 81) (origins 81) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first82 : cover (initial 82) (origins 82) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first83 : cover (initial 83) (origins 83) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first84 : cover (initial 84) (origins 84) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first85 : cover (initial 85) (origins 85) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first86 : cover (initial 86) (origins 86) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first87 : cover (initial 87) (origins 87) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first88 : cover (initial 88) (origins 88) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first89 : cover (initial 89) (origins 89) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first90 : cover (initial 90) (origins 90) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first91 : cover (initial 91) (origins 91) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first92 : cover (initial 92) (origins 92) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first93 : cover (initial 93) (origins 93) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first94 : cover (initial 94) (origins 94) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first95 : cover (initial 95) (origins 95) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first96 : cover (initial 96) (origins 96) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first97 : cover (initial 97) (origins 97) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first98 : cover (initial 98) (origins 98) = true := by decide +kernel
private theorem byFirst_2_14 (b : ℕ) (low : 2 ≤ b) (high : b < 14) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first2
  · exact first3
  · exact first4
  · exact first5
  · exact first6
  · exact first7
  · exact first8
  · exact first9
  · exact first10
  · exact first11
  · exact first12
  · exact first13

private theorem byFirst_14_26 (b : ℕ) (low : 14 ≤ b) (high : b < 26) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first14
  · exact first15
  · exact first16
  · exact first17
  · exact first18
  · exact first19
  · exact first20
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25

private theorem byFirst_2_26 (b : ℕ) (low : 2 ≤ b) (high : b < 26) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 14
  · exact byFirst_2_14 b low bound
  · exact byFirst_14_26 b (by omega) high

private theorem byFirst_26_38 (b : ℕ) (low : 26 ≤ b) (high : b < 38) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first26
  · exact first27
  · exact first28
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37

private theorem byFirst_38_50 (b : ℕ) (low : 38 ≤ b) (high : b < 50) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first38
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49

private theorem byFirst_26_50 (b : ℕ) (low : 26 ≤ b) (high : b < 50) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 38
  · exact byFirst_26_38 b low bound
  · exact byFirst_38_50 b (by omega) high

private theorem byFirst_2_50 (b : ℕ) (low : 2 ≤ b) (high : b < 50) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 26
  · exact byFirst_2_26 b low bound
  · exact byFirst_26_50 b (by omega) high

private theorem byFirst_50_62 (b : ℕ) (low : 50 ≤ b) (high : b < 62) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54
  · exact first55
  · exact first56
  · exact first57
  · exact first58
  · exact first59
  · exact first60
  · exact first61

private theorem byFirst_62_74 (b : ℕ) (low : 62 ≤ b) (high : b < 74) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70
  · exact first71
  · exact first72
  · exact first73

private theorem byFirst_50_74 (b : ℕ) (low : 50 ≤ b) (high : b < 74) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 62
  · exact byFirst_50_62 b low bound
  · exact byFirst_62_74 b (by omega) high

private theorem byFirst_74_86 (b : ℕ) (low : 74 ≤ b) (high : b < 86) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first74
  · exact first75
  · exact first76
  · exact first77
  · exact first78
  · exact first79
  · exact first80
  · exact first81
  · exact first82
  · exact first83
  · exact first84
  · exact first85

private theorem byFirst_86_99 (b : ℕ) (low : 86 ≤ b) (high : b < 99) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first86
  · exact first87
  · exact first88
  · exact first89
  · exact first90
  · exact first91
  · exact first92
  · exact first93
  · exact first94
  · exact first95
  · exact first96
  · exact first97
  · exact first98

private theorem byFirst_74_99 (b : ℕ) (low : 74 ≤ b) (high : b < 99) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 86
  · exact byFirst_74_86 b low bound
  · exact byFirst_86_99 b (by omega) high

private theorem byFirst_50_99 (b : ℕ) (low : 50 ≤ b) (high : b < 99) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 74
  · exact byFirst_50_74 b low bound
  · exact byFirst_74_99 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 99) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 50
  · exact byFirst_2_50 b low bound
  · exact byFirst_50_99 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem afterThree (p t : ℕ) (small : t ≤ 1) (budget : p+3*t ≤ 4) :
    Wins [14,14,14,14] (shape 56 p t 0) := by
  let i : ℕ := 1101
  have good : i < gateCount ∧ (gateData i).order = [14,14,14,14] ∧
      4 < width (gateData i).cap 0 0 ∧ 1 < width (gateData i).cap 1 0 := by
    unfold i
    decide +kernel
  obtain ⟨bound,eq,pairs,triple⟩ := good
  have low : p < width (gateData i).cap t 0 := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;> omega
  have win := gates_win gateData coeffId gateCount checkedGate i bound p t 0 low
  rw [eq] at win
  exact win

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) (ne : s ≠ [14,14,14,14,14,14,14]) :
    ∃w,w.Perm s ∧ Wins w [98,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  rw [rootOK, if_neg ne] at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · rcases Bool.or_eq_true_iff.mp alt with nxt|fifth
      · exact ⟨_,nextFirst_perm s,nxt⟩
      · exact ⟨_,(firstFifth_perm s.reverse).trans (List.reverse_perm s),fifth⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 98 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=98 ∧
      b*a/98 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide98Irreducible
end

section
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
end

section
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
end

section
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
  change s*f ≤ (Fintype.card K-s)*u
  have eq := Nat.sub_add_cancel cap
  have prod := congrArg (fun x => x*u) eq
  simp only [Nat.add_mul] at prod
  nlinarith only [b,prod]

end ToroidalSide40Incidence
end

section
namespace ToroidalSide98Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 98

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
        ∀ j < d+1, (hitvec d r A z).getD j 0 ≤ (hist d r).getD j 0 := by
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

end ToroidalSide98Strong
end

section
namespace ToroidalSide98Strong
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

def Reached (r : K→ℕ) : Prop := (∀y,r y ≤ 4) ∧ terminal (hist 4 r)=true

theorem follow (R : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (r : K→ℕ) (cap : ∀y,r y ≤ 4)
    (win : Wins (cols.map (fun i=>(R i).card)) (hist 4 r)) :
    ∃v : K→K, Reached (finish R r cols v) := by
  induction cols generalizing r with
  | nil =>
    have final : finish R r [] (fun _=> 0)=r := by funext y; simp [finish,row]
    refine ⟨fun _=> 0,?_⟩
    rw [final]
    exact ⟨cap,win⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨w,step⟩ := win
    obtain ⟨z,hz⟩ := choose_offset 4 r (R i) w
    obtain ⟨len,total,box⟩ := physical_hits 4 r (R i) z cap
    obtain ⟨noTop,cont⟩ := step _ len total box hz
    rw [←hist_after 4 r (R i) z] at cont
    obtain ⟨v,h⟩ := ih rest _ (cap_after 4 r (R i) z cap noTop) cont
    exact ⟨Function.update v i z,by rw [finish_cons R r i z tail fresh v]; exact h⟩

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 98 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [98,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[98,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [98,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide98Strong
end

namespace ToroidalSide98Irreducible
open Finset ToroidalSide40Reshift ToroidalSide98Strong

def varies (A B : Finset K) := ∃ d : K, hits A B d + hits A B (d+49) ≠ 4

private abbrev F := ZMod 7
private abbrev Seq98 := K → F
private def diff98 (u : K) (f : Seq98) : Seq98 := fun y => f (y+u) - f y
private abbrev D := diff98 1

/- In characteristic seven the seventh difference is a single step of length seven. -/
set_option maxHeartbeats 1500000 in
private theorem diff7 (u : K) : (diff98 u)^[7] = diff98 ((7:ℕ) • u) := by
  funext f x
  let v (i : ℕ) := f (x+i • u)
  have e : (diff98 u)^[7] f x = f (x+(7:ℕ) • u) - f x +
      (7:F)*(-v 6 + 3*v 5 - 5*v 4 + 5*v 3 - 3*v 2 + v 1) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, diff98,v,
      succ_nsmul, zero_nsmul,add_zero,←add_assoc]
    ring
  rw [e,show (7:F)=0 by decide,zero_mul,add_zero]
  rfl

private theorem jump7 : D^[7] = diff98 7 := by
  exact (diff7 1).trans (by rw [show (7:ℕ) • (1:K)=7 by decide])

private theorem jump49 : D^[49] = diff98 49 := by
  rw [show (49:ℕ)=7*7 by rfl, Function.iterate_mul, jump7, diff7,
    show (7:ℕ) • (7:K)=49 by decide]

private theorem constant98 (f : Seq98) (h : D f = 0) (y : K) : f y = f 0 := by
  have step (x : K) : f (x+1) = f x := sub_eq_zero.mp (congrFun h x)
  have iter (i : ℕ) : ∀ p : i < 98, f ⟨i,p⟩ = f 0 := by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro p
      let x : K := ⟨i,by omega⟩
      have eq : (⟨i.succ,p⟩ : K) = x+1 := by
        apply Fin.ext
        change i+1 = (x+1).val
        rw [Fin.val_add_eq_ite,show x.val=i by rfl,show (1:K).val=1 by rfl]
        split <;> omega
      rw [eq,step]
      exact ih x.isLt
  exact iter y.val y.isLt

private def kills (B : Finset K) (f : Seq98) := ∀ x, ∑ b∈B, f (x+b) = 0

private theorem killStep (B : Finset K) (f : Seq98) (h : kills B f) : kills B (D f) := by
  intro x
  simp only [D,diff98,sum_sub_distrib,add_right_comm x _ (1:K)]
  rw [h (x+1),h x,sub_self]

private theorem killLin (B : Finset K) (f g : Seq98) (c : F) (hf : kills B f)
    (hg : kills B (fun x => g x - c*f x)) : kills B g := by
  intro x
  have hx := hg x
  rw [sum_sub_distrib,←mul_sum,hf,mul_zero,sub_zero] at hx
  exact hx

private theorem diffLin (f g : Seq98) (c : F) (i : ℕ) (x : K) :
    D^[i] (fun y => g y - c*f y) x = D^[i] g x - c*D^[i] f x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply',D,diff98] at ih ⊢
    rw [ih,ih]
    ring

/-- A sequence whose last nonzero difference has index r generates all
sequences killed by r+1 differences under shifts and linear combinations. -/
private theorem lower98 (B : Finset K) (r : ℕ) (f : Seq98) (hf : kills B f)
    (top : D^[r] f ≠ 0) (last : D^[r+1] f = 0) (prev : ∀ w : Seq98, D^[r] w = 0 → kills B w) (g : Seq98) (small : D^[r+1] g = 0) :
    kills B g := by
  rw [Function.iterate_succ_apply'] at last small
  have nz : D^[r] f 0 ≠ 0 := by
    intro z
    exact top (funext fun x => (constant98 _ last x).trans z)
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let c := (D^[r] g 0)/(D^[r] f 0)
  apply killLin B f g c hf
  apply prev
  funext x
  rw [diffLin,constant98 _ last,constant98 _ small]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm

private theorem span98 (B : Finset K) (r : ℕ) (f : Seq98) (hf : kills B f)
    (top : D^[r] f ≠ 0) (last : D^[r+1] f = 0) :
    ∀ g : Seq98, D^[r+1] g = 0 → kills B g := by
  induction r generalizing f with
  | zero =>
    apply lower98 B 0 f hf top last
    intro w hw
    change w = 0 at hw
    subst w
    intro x
    simp
  | succ r ih =>
    apply lower98 B (r+1) f hf top last
    have earlier : D^[r] (D f) ≠ 0 := by rwa [← Function.iterate_succ_apply]
    have next : D^[r+1] (D f) = 0 := by rwa [← Function.iterate_succ_apply]
    exact ih (D f) (killStep B f hf) earlier next

private theorem all7 (B : Finset K) (f g : Seq98)
    (ann : kills B f) (alive : D^[6] f ≠ 0) (period : D^[7] g = 0)
    (k : ℕ) (dead : D^[k+7] f = 0) : kills B g := by
  induction k with
  | zero => exact span98 B 6 f ann alive dead g period
  | succ k ih =>
    by_cases early : D^[k+7] f = 0
    · exact ih early
    apply span98 B (k+7) f ann early (by rwa [show k+7+1=k.succ+7 by omega]) g
    rw [show k+7+1=(k+1)+7 by omega, Function.iterate_add_apply, period]
    have iz (m : ℕ) : D^[m] 0 = 0 := by
      induction m with
      | zero => rfl
      | succ i h =>
        rw [Function.iterate_succ_apply',h]
        funext x
        exact sub_self _
    exact iz _

def thin (A : Finset K) : Prop := ∀ r : ℕ, 7 ∣ (A.filter fun x => x.val % 7 = r).card

private def mask98 (r : ℕ) (x : K) : F := if x.val%7 = r then 1 else 0
private def bit98 (A : Finset K) (x : K) : F := if x∈A then 1 else 0
private def fold98 (A : Finset K) (x : K) : F := bit98 A x + bit98 A (x+49)

private theorem mask7 (r : ℕ) (x : K) : mask98 r (x+7) = mask98 r x := by
  have mod7 : ∀ y : K, (y+7).val%7=y.val%7 := by decide +kernel
  simp only [mask98,mod7]

private theorem maskSum (A : Finset K) (r : ℕ) :
    ∑ x∈A, mask98 r x = ((A.filter (fun x => x.val % 7 = r)).card : F) := by
  simp only [mask98,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- A period of seven gives fourteen identical copies, zero in the field. -/
private theorem periodSum (f : Seq98) (p : ∀ x, f (x+7)=f x) : ∑ x, f x = 0 := by
  let w (x : K) : F := ↑(x.val/7)
  have step : ∀ x, w (x+7)=w x + 1 := by unfold w; decide +kernel
  have eq : (∑ x : K, w (x+7) * f (x+7)) = ∑ x, w x * f x :=
    Equiv.sum_comp (Equiv.addRight (7:K)) (fun x => w x * f x)
  simp only [step,p,add_mul,one_mul,sum_add_distrib] at eq
  exact add_left_cancel (eq.trans (add_zero _).symm)

private theorem flatThin (A : Finset K) (h : D^[7] (fold98 A) = 0) : thin A := by
  rw [jump7] at h
  have step (x : K) : fold98 A (x+7)=fold98 A x := sub_eq_zero.mp (congrFun h x)
  intro r
  have zero := periodSum (fun x => fold98 A x * mask98 r x)
    (fun x => by rw [step x, mask7 r x])
  let f (x : K) := bit98 A x * mask98 r x
  have mod49 : ∀ y : K, (y+49).val%7=y.val%7 := by decide +kernel
  have same (x : K) : mask98 r (x+49)=mask98 r x := by simp only [mask98,mod49]
  have pair (x : K) : fold98 A x * mask98 r x = f x + f (x+49) := by
    simp only [fold98,f,same,add_mul]
  have shift : (∑ x : K, f (x+49)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight (49:K)) f
  simp only [pair,sum_add_distrib,shift,←two_mul] at zero
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have vanish := (mul_eq_zero.mp zero).resolve_left (by decide : (2:F)≠0)
  have eq : ∑ x, f x = ∑ x∈A, mask98 r x := by
    simp only [f,bit98,ite_mul,one_mul,zero_mul,←sum_filter]
    rw [show (univ.filter fun x : K => x∈A)=A by ext; simp]
  rw [eq,maskSum] at vanish
  exact (ZMod.natCast_eq_zero_iff _ _).mp vanish

private theorem hitsBit (A B : Finset K) (d : K) :
    ∑ x∈B, bit98 A (d+x) = (hits A B d : F) := by
  simp only [bit98,←sum_filter,sum_const,nsmul_eq_mul,mul_one,hits]
  congr 1
  refine card_bij (fun x _ => d+x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by simpa using (mem_filter.mp hx).1⟩
  · intro x _ y _ eq
    exact add_left_cancel eq
  · intro y hy
    have h := mem_filter.mp hy
    exact ⟨y-d,mem_filter.mpr ⟨h.2,by simpa using h.1⟩,by abel⟩

/-- A constant projected overlap would force one column to have all of its
residue counts divisible by seven. -/
theorem spread (A B : Finset K) (ha : ¬ thin A) (hb : ¬ thin B) : varies A B := by
  by_contra no
  have full (x : K) : ∑ b∈B, fold98 A (x+b) = (4:F) := by
    have e : hits A B x + hits A B (x+49) = 4 := by
      by_contra h
      exact no ⟨x,h⟩
    simp only [fold98,sum_add_distrib,add_right_comm x _ (49:K),hitsBit]
    exact_mod_cast congrArg (fun z : ℕ => (z:F)) e
  have ann : kills B (D (fold98 A)) := by
    intro x
    simp only [D,diff98,sum_sub_distrib,add_right_comm x _ (1:K)]
    rw [full (x+1),full x,sub_self]
  have alive : D^[6] (D (fold98 A)) ≠ 0 := by
    intro h
    exact ha (flatThin A h)
  have dead : D^[48] (D (fold98 A)) = 0 := by
    rw [← Function.iterate_succ_apply,show Nat.succ 48=49 by rfl,jump49]
    funext x
    change fold98 A (x+49) - fold98 A x = 0
    simp only [fold98,add_assoc,show (49:K)+49=0 by decide,add_zero]
    rw [add_comm,sub_self]
  apply hb
  intro r
  have peri : D^[7] (mask98 r)=0 := by
    rw [jump7]
    funext x
    exact sub_eq_zero.mpr (mask7 r x)
  have flat := all7 B _ _ ann alive peri 41 dead 0
  simp only [zero_add,maskSum] at flat
  exact (ZMod.natCast_eq_zero_iff _ _).mp flat

end ToroidalSide98Irreducible

namespace ToroidalSide98Irreducible
open Finset ToroidalSide40Reshift ToroidalSide98Strong

private def residues98 (A : Finset K) := A.image (fun x => x.val%7)

private theorem few98 (A : Finset K) (size : A.card=14) (h : thin A) :
    (residues98 A).card ≤ 2 := by
  have bound : (residues98 A).card * 7 ≤ A.card := by
    calc
      _ = ∑ _r∈residues98 A, (7:ℕ) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ r∈residues98 A, (A.filter (fun x => x.val%7=r)).card := by
        apply sum_le_sum
        intro r hr
        obtain ⟨x,hx,eq⟩ := mem_image.mp hr
        have pos : 0 < (A.filter (fun y => y.val%7=r)).card :=
          card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
        exact Nat.le_of_dvd pos (h r)
      _ ≤ A.card := by
        rw [sum_card_fiberwise_eq_card_filter A (residues98 A) (fun x => x.val%7)]
        exact card_filter_le _ _
  omega

private theorem clash98 (A B : Finset K) (a : A.card=14) (b : B.card=14)
    (ha : thin A) (hb : thin B) (meet : ∀ z : K, hits A B z ≠ 0) : False := by
  let P := residues98 A ×ˢ residues98 B
  let f := fun p : ℕ × ℕ => (p.1+7-p.2)%7
  have cover : range 7 ⊆ P.image f := by
    intro r hr
    have lt := mem_range.mp hr
    let z : K := ⟨r,by omega⟩
    obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero (meet z))
    obtain ⟨left,right⟩ := mem_filter.mp hu
    refine mem_image.mpr ⟨(u.val%7,(u-z).val%7),mem_product.mpr
      ⟨mem_image.mpr ⟨u,left,rfl⟩,mem_image.mpr ⟨u-z,right,rfl⟩⟩,?_⟩
    change (u.val%7+7-(u-z).val%7)%7=r
    have val := congrArg Fin.val (sub_add_cancel u z)
    rw [Fin.val_add_eq_ite,show z.val=r by rfl] at val
    split at val <;> omega
  have bound := (card_le_card cover).trans card_image_le
  dsimp only [P] at bound
  rw [card_range,card_product] at bound
  have small := Nat.mul_le_mul (few98 A a ha) (few98 B b hb)
  omega

theorem getFour (B : K → Finset K) (I : Finset K) (size : I.card=7)
    (live : ∀ i∈I, (B i).card=14)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀ z:K, hits (B i) (B j) z ≠ 0) :
    ∃ a∈I, ∃ b∈I, ∃ c∈I, ∃ d∈I,
      a≠b ∧ b≠c ∧ c≠a ∧ a≠d ∧ b≠d ∧ c≠d ∧ varies (B a) (B b) ∧
      varies (B b) (B c) ∧ varies (B c) (B a) ∧ varies (B a) (B d) := by
  classical
  let T := I.filter (fun i => thin (B i))
  have active (i) (hi : i∈I) : (B i).Nonempty := card_pos.mp (by rw [live i hi]; decide)
  have few : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu⟩ := mem_filter.mp hi
    obtain ⟨v,hv⟩ := mem_filter.mp hj
    by_contra ne
    exact clash98 _ _ (live i u) (live j v) hu hv (meet i j ne (active i u) (active j v))
  let J := I \ T
  have many : 6 ≤ J.card := by
    dsimp only [J]
    rw [card_sdiff_of_subset (show T ⊆ I from filter_subset _ _)]
    omega
  have inside (i) (hi : i∈J) : i∈I := (mem_sdiff.mp hi).1
  have rich (i) (hi : i∈J) : ¬thin (B i) :=
    fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨inside i hi,h⟩)
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < J.card)
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset K).card < J.card by rw [card_singleton]; omega)
  have ab : a≠b := fun eq => ba (mem_singleton.mpr eq.symm)
  have pair : ({a,b}:Finset K).card ≤ 2 := by
    simpa using card_insert_le a ({b}:Finset K)
  obtain ⟨c,hc,out⟩ := exists_mem_notMem_of_card_lt_card (pair.trans_lt (by omega : 2 < J.card))
  have ca : c≠a := fun eq => out (mem_insert.mpr (Or.inl eq))
  have bc : b≠c := fun eq => out (by simp [eq])
  obtain ⟨d,hd,last⟩ := exists_mem_notMem_of_card_lt_card
    ((card_insert_le c ({a,b}:Finset K)).trans_lt (by omega : _ < J.card))
  exact ⟨a,inside _ ha,b,inside _ hb,c,inside _ hc,d,inside _ hd,ab,bc,ca,
    fun e => last (by simp [e]),fun e => last (by simp [e]),fun e => last (by simp [e]),
    spread _ _ (rich _ ha) (rich _ hb),spread _ _ (rich _ hb) (rich _ hc),
    spread _ _ (rich _ hc) (rich _ ha),spread _ _ (rich _ ha) (rich _ hd)⟩

end ToroidalSide98Irreducible

namespace ToroidalSide98Irreducible
open Finset ToroidalSide40Reshift ToroidalSide98Strong

private theorem flat98 (f : K → ℕ) (t : ℕ) (low : ∀ d, t ≤ f d)
    (total : (∑ d, f d) = 98*t) (d : K) : f d = t := by
  by_contra ne
  have strict : t < f d := lt_of_le_of_ne (low d) (Ne.symm ne)
  have h := Finset.sum_lt_sum (s:=univ) (fun i _ => low i) ⟨d,mem_univ _,strict⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,total] at h
  exact lt_irrefl _ h

private theorem half98 : ∀ u : K, (49:ℕ) • u = 0 ∨ (49:ℕ) • u = 49 := by
  decide +kernel

/-- After 49 steps a complementing shift is either zero or a half-turn. -/
private theorem complement98 (f : K → ℕ) (u : K) (alt : ∀ z, f z + f (z+u) = 4) :
    ∀ z, f z + f (z+49) = 4 := by
  have odd (m : ℕ) (z : K) : f z + f (z+(2*m+1) • u) = 4 := by
    induction m with
    | zero => simpa using alt z
    | succ m ih =>
      rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega,succ_nsmul,succ_nsmul,
        ←add_assoc,←add_assoc]
      have p := alt (z+(2*m+1) • u)
      have q := alt (z+(2*m+1) • u+u)
      omega
  have step : ∀ z, f z + f (z+(49:ℕ) • u) = 4 := odd 24
  intro z
  rcases half98 u with hu|hu
  · have h := step z
    have k := step (z+49)
    rw [hu,add_zero] at h k
    omega
  · simpa only [hu] using step z

theorem chooseThree (B : K → Finset K) (I : Finset K) (size : I.card=7)
    (live : ∀ i∈I, (B i).card=14)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀ z:K, hits (B i) (B j) z ≠ 0) :
    ∃ i∈I, ∃ j∈I, ∃ k∈I, i≠j ∧ i≠k ∧ j≠k ∧ ∃ x y : K,
      hits (B i) (B j) x = 1 ∧ hits (B i) (B k) y + hits (B j) (B k) (y-x) ≤ 3 := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,bc,ca,ad,bd,cd,vab,vbc,vca,vad⟩ :=
    getFour B I size live meet
  have nonempty (i) (hi : i∈I) : (B i).Nonempty := card_pos.mp (by rw [live i hi]; decide)
  have single (i j : K) (hi : i∈I) (hj : j∈I) (ne : i≠j) (v : varies (B i) (B j)) :
      ∃ x, hits (B i) (B j) x = 1 := by
    by_contra! none
    have low (x : K) : 2 ≤ hits (B i) (B j) x := by
      have nz := meet i j ne (nonempty i hi) (nonempty j hj) x
      have no := none x
      omega
    have flat := flat98 _ 2 low (by rw [sum_hits,live i hi,live j hj])
    obtain ⟨x,hx⟩ := v
    exact hx (by rw [flat x,flat (x+49)])
  obtain ⟨x,hx⟩ := single a b ha hb ab vab
  obtain ⟨y,hy⟩ := single b c hb hc bc vbc
  obtain ⟨z,hz⟩ := single c a hc ha ca vca
  by_contra fail
  let f (i : K) := hits (B i) (B d)
  have force (i j : K) (hi : i∈I) (hj : j∈I) (ij : i≠j) (id' : i≠d) (jd : j≠d)
      (w : K) (hw : hits (B i) (B j) w = 1) : ∀ t, f i t + f j (t-w) = 4 := by
    refine flat98 (fun t => f i t + f j (t-w)) 4 ?_ ?_
    · intro t
      by_contra! bad
      exact fail ⟨i,hi,j,hj,d,hd,ij,id',jd,w,t,hw,Nat.le_of_lt_succ bad⟩
    · have shift : (∑ t : K, f j (t-w)) = ∑ t : K, f j t :=
        (Equiv.subRight w).sum_comp (f j)
      change (∑ t : K, (f i t + f j (t-w))) = 98*4
      rw [sum_add_distrib,shift]
      dsimp only [f]
      rw [sum_hits,sum_hits,live i hi,live j hj,live d hd]
  obtain ⟨t,ht⟩ := vad
  apply ht
  refine complement98 (f a) (-(x+y+z)) ?_ t
  intro u
  have e₁ := force a b ha hb ab ad bd x hx u
  have e₂ := force b c hb hc bc bd cd y hy (u-x)
  have e₃ := force c a hc ha ca cd ad z hz (u-x-y)
  rw [show u + -(x+y+z) = u-x-y-z by abel]
  omega

end ToroidalSide98Irreducible

namespace ToroidalSide98Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide98Strong

private def mark98 (A : Finset K) (x y : K) : ℕ := if y-x ∈ A then 1 else 0

private theorem count98 (A : Finset K) (x : K) :
    (∑ y : K, mark98 A x y) = A.card := by
  change (∑ y : K, (fun w : K => if w∈A then (1:ℕ) else 0) ((Equiv.subRight x) y)) = _
  rw [(Equiv.subRight x).sum_comp (fun w : K => if w∈A then (1:ℕ) else 0), ← card_filter]
  simp

private theorem overlap98 (A B : Finset K) (x z : K) :
    (∑ y : K, mark98 A x y * mark98 B z y) = hits A B (z-x) := by
  let f := fun w : K => if w∈A then (if w-(z-x)∈B then (1:ℕ) else 0) else 0
  have eq : (∑ y : K, mark98 A x y * mark98 B z y) =
      ∑ y : K, f ((Equiv.subRight x) y) := by
    apply sum_congr rfl
    intro y _
    change (if y-x∈A then (1:ℕ) else 0) * (if y-z∈B then 1 else 0) =
      if y-x∈A then (if y-x-(z-x)∈B then 1 else 0) else 0
    rw [show y-x-(z-x)=y-z by abel]
    by_cases h : y-x∈A <;> simp [h]
  rw [eq,(Equiv.subRight x).sum_comp f]
  dsimp only [f]
  rw [← sum_filter]
  rw [show (univ.filter (fun y : K => y ∈ A)) = A by ext; simp, hits, card_filter]

private theorem anchor_hist (l : K → ℕ) (cap : ∀ y, l y ≤ 3) (mass : (∑ y,l y)=42) :
    hist 4 l = shape 56 (level l 2).card (level l 3).card 0 := by
  have poss (y : K) : l y=0 ∨ l y=1 ∨ l y=2 ∨ l y=3 := by
    have := cap y
    omega
  have marks : (level l 1).card + 2*(level l 2).card + 3*(level l 3).card = ∑ y, l y := by
    simp only [level,card_filter]
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases poss y with h|h|h|h <;> simp [h]
  have rows : (level l 0).card + (level l 1).card + (level l 2).card + (level l 3).card = 98 := by
    have total : (univ : Finset K).card = 98 := by rw [card_univ,Fintype.card_fin]
    simp only [level,card_filter]
    refine Eq.trans ?_ total
    rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases poss y with h|h|h|h <;> simp [h]
  have missing : level l 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have high : l y=4 := (mem_filter.mp hy).2
    have := cap y
    omega
  rw [mass] at marks
  change [(level l 0).card,(level l 1).card,(level l 2).card,(level l 3).card,
    (level l 4).card] = _
  rw [missing,card_empty]
  simp only [shape,List.cons.injEq,and_true]
  omega

private theorem firstThree (A B C : Finset K) (a : A.card=14) (b : B.card=14)
    (c : C.card=14) (x z : K) (ab : hits A B x=1)
    (ac : hits A C z + hits B C (z-x) ≤ 3) :
    let l := added (added (added (fun _ : K => 0) A 0) B x) C z
    (∀ y, l y ≤ 4) ∧ ∃ p t : ℕ, t ≤ 1 ∧ p+3*t ≤ 4 ∧ hist 4 l = shape 56 p t 0 := by
  intro l
  have form (y : K) : l y = mark98 A 0 y + mark98 B x y + mark98 C z y := by
    simp only [l,added,mark98,Nat.zero_add]
  have cap (y : K) : l y ≤ 3 := by
    rw [form]
    unfold mark98
    split_ifs <;> omega
  have mass : (∑ y,l y)=42 := by
    simp_rw [form]
    rw [sum_add_distrib,sum_add_distrib,count98,count98,count98,a,b,c]
  have pairs : (level l 2).card+3*(level l 3).card =
      ∑ y : K, (mark98 A 0 y * mark98 B x y + mark98 A 0 y * mark98 C z y +
        mark98 B x y * mark98 C z y) := by
    simp only [level,card_filter]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [form y]
    by_cases ha : y-0 ∈ A <;> by_cases hb : y-x ∈ B <;> by_cases hc : y-z ∈ C <;>
      simp only [mark98,ha,hb,hc,if_true,if_false] <;> decide
  rw [sum_add_distrib,sum_add_distrib,overlap98,overlap98,overlap98,sub_zero,sub_zero,ab] at pairs
  exact ⟨fun y => (cap y).trans (by decide), (level l 2).card, (level l 3).card,
    by omega, by omega, anchor_hist l cap mass⟩

theorem play_anchor (B : K → Finset K) (C : Finset K)
    (cover : ∀ i, (B i).Nonempty → i∈C)
    (meet : ∀ i j, i≠j → (B i).Nonempty → (B j).Nonempty → ∀z:K,hits (B i) (B j) z ≠ 0)
    (xs : List K) (p : xs.Perm C.toList)
    (sizes : xs.map (fun i => (B i).card) = [14,14,14,14,14,14,14])
    (win : ∀ p t : ℕ, t ≤ 1 → p+3*t ≤ 4 → Wins [14,14,14,14] (shape 56 p t 0)) :
    ∃ v : K→K, Reached (load B v) := by
  classical
  have size : C.card=7 := by
    have eq := congrArg List.length sizes
    rw [List.length_map,p.length_eq,length_toList] at eq
    exact eq
  have live (i : K) (hi : i∈C) : (B i).card=14 := by
    have m : (B i).card ∈ xs.map (fun j => (B j).card) :=
      List.mem_map_of_mem (p.mem_iff.mpr (mem_toList.mpr hi))
    rw [sizes] at m
    simpa using m
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk,x,z,ab,ac⟩ := chooseThree B C size live meet
  let V := C \ {i,j,k}
  let cols := V.toList
  have sub : ({i,j,k} : Finset K) ⊆ C :=
    insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
  have len : V.card=4 := by
    dsimp only [V]
    rw [card_sdiff_of_subset sub,size,card_insert_of_notMem (by simp [ij,ik] : i∉({j,k}:Finset K)),
      card_insert_of_notMem (by simp [jk] : j∉({k}:Finset K)),card_singleton]
  have tail : cols.map (fun r => (B r).card)=[14,14,14,14] := by
    have e := (List.map_eq_replicate_iff (l:=V.toList) (f:=fun r => (B r).card) (b:=14)).mpr
      (fun r h => live r (mem_sdiff.mp (mem_toList.mp h)).1)
    rw [length_toList,len] at e
    exact e
  have oi : i∉j::k::cols := by simp [cols,V,ij,ik]
  have oj : j∉k::cols := by simp [cols,V,jk]
  have ok : k∉cols := by simp [cols,V]
  have all (r : K) (hr : (B r).Nonempty) : r∈i::j::k::cols := by
    simp only [List.mem_cons,cols,mem_toList,V,mem_sdiff,mem_insert,mem_singleton,cover r hr]
    tauto
  let l := added (added (added (fun _ : K => 0) (B i) 0) (B j) x) (B k) z
  obtain ⟨cap,u,t,small,limit,history⟩ := firstThree (B i) (B j) (B k)
    (live i hi) (live j hj) (live k hk) x z ab ac
  have after : Wins (cols.map (fun r => (B r).card)) (hist 4 l) := by
    change hist 4 l = shape 56 u t 0 at history
    rw [tail,history]
    exact win u t small limit
  obtain ⟨w,done⟩ := follow B cols V.nodup_toList l cap after
  let v := Function.update (Function.update (Function.update w k z) j x) i 0
  have whole : Reached (finish B (fun _ => 0) (i::j::k::cols) v) := by
    dsimp only [v]
    rw [finish_cons B _ i 0 _ oi,finish_cons B _ j x _ oj,finish_cons B _ k z _ ok]
    exact done
  have same : finish B (fun _ => 0) (i::j::k::cols) v = load B v := by
    funext y
    have eq : row B (i::j::k::cols).toFinset v y = row B univ v y := by
      ext a
      simp only [row,mem_filter,mem_univ,true_and,List.mem_toFinset]
      exact ⟨And.right,fun h => ⟨all a ⟨_,h⟩,h⟩⟩
    simp only [finish,eq,load,zero_add]
  exact ⟨v,same ▸ whole⟩

end ToroidalSide98Irreducible

section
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
    (free:∃z:K,hits (A i) (A j) z=0) :
    ∃B:K→Finset K, (∑k,(B k).card)=(∑k,(A k).card) ∧
      (univ.filter (fun k=>(B k).Nonempty)).card < (univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2 ≤ (A i).card→(∀u,(A u).Nonempty→2 ≤ (A u).card)→2 ≤ (B k).card) ∧
      ∀v:K→K,∃w:K→K,load A w=load B v := by
  classical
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
      (∀i,(A i).Nonempty→2 ≤ (A i).card)→
      (∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→∀z:K,hits (A i) (A j) z ≠ 0)→
      ∃v:K→K,G (load A v)) (A:K→Finset K) (mass:(∑i,(A i).card)=Fintype.card K)
    (two:∀i,(A i).Nonempty→2 ≤ (A i).card) : ∃v:K→K,G (load A v) := by
  classical
  let size (X:K→Finset K):=(univ.filter (fun k=>(X k).Nonempty)).card
  generalize e:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→∀z:K,hits (A i) (A j) z ≠ 0
    · exact irreducible A mass two stop
    · push Not at stop
      obtain ⟨i,j,ij,hi,hj,z,zero⟩:=stop
      obtain ⟨B,sz,less,lower,lift⟩:=merge_pair A i j ij hi hj ⟨z,zero⟩
      have smaller:size B < s:=e ▸ less
      obtain ⟨v,hv⟩:=ih (size B) smaller B (sz.trans mass) (fun k h=> lower k h (two i hi) two) rfl
      obtain ⟨w,eq⟩:=lift v
      exact ⟨w,by rwa [eq]⟩
end ToroidalSide50Merge
end

section
namespace ToroidalSide98Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide98Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→98 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 98 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,s ≠ [14,14,14,14,14,14,14] → ∃w,w.Perm s ∧ Wins w [98,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=98)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) : ∃v:K→K,Reached (load A v) := by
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
  change c.sum=98 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 98 ≤ x*y) := by
    rw [eq]
    apply sizes_pairwise _ _ (p.nodup_iff.mpr C.nodup_toList)
    intro i hi j hj ne
    have h : (∑ _z:K, 1) ≤ ∑ z:K,hits (B i) (B j) z :=
      sum_le_sum (fun z _ => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (separated i j ne (on i hi) (on j hj) z)))
    rw [sum_hits] at h
    simpa [f,K] using h
  have mem := listed s (order.sum_eq.trans data.1) (fun x h=> data.2 _ (order.mem_iff.mp h)) sorted large
  by_cases same : s = [14,14,14,14,14,14,14]
  · exact play_anchor B C cover separated xs p (eq.symm.trans same) afterThree
  obtain ⟨w,ord,win⟩:=winner s mem same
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=98)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) := by
  have result := attained winner A mass two
  obtain ⟨v,cap,ok⟩ := result
  let f := load A v
  let r := (univ.filter (fun y=> 2 ≤ f y)).toList.map f
  have cnt (k : ℕ) (lo : 2 ≤ k) (hi : k < 5) : r.count k=(hist 4 f).getD k 0 :=
    (body_count f r (List.Perm.refl _) k lo).trans (hist_at 4 f hi).symm
  refine ⟨v,r,List.Perm.refl _,?_,?_⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have lo := (mem_filter.mp (mem_toList.mp hy)).2
    have hi := cap y
    change 2 ≤ f y at lo
    change f y ≤ 4 at hi
    omega
  · rw [cnt 4 (by decide) (by decide),cnt 3 (by decide) (by decide),cnt 2 (by decide) (by decide)]
    exact of_decide_eq_true ok

end ToroidalSide98Irreducible
end

section
namespace ToroidalSide98Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide98Strong
theorem shape98 (A : K→Finset K) (mass : (∑i,(A i).card)=98)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide98Irreducible
end
end ToroidalR8Vertical98

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical98.ToroidalSide98Irreducible.shape98
