import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 106 by 106 board to meet the bounds for rows of size two to four.
Start with the two largest columns and bound their overlap using their total size.
A single price can cover an interval of possible numbers of pairs.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical106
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
namespace ToroidalSide106Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (106*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 106+15 ∧ 3*(3*t+4*q) ≤ 106+8 ∧ 3*p+5*t+7*q ≤ 106+1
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

end ToroidalSide106Strong
end

section
namespace ToroidalSide106Irreducible
open ToroidalSide106Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 65536 then 1 else if word < 411376139330301510538742295639337626245683966408394965837152256 then 13 else 104

def width (word t q : ℕ) : ℕ :=
  if t < 13 ∧ t+13*q < spanCells word then (word >>> (16*(t+13*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=106-r-2*p-3*t-4*q
  [106-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=106-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 106 ∧ (q=0 ∨ bound < 106*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 106*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 106*(b*first+c*g+d*k))))

/-- Check all pair counts in [lo, hi] at once with a common price vector. -/
def spanMove (r a lo hi t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let yL:=106-r-2*lo-3*t-4*q
  let yH:=106-r-2*hi-3*t-4*q
  let (b,c,d,u):=prices
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  decide (r+2*hi+3*t+4*q ≤ 106 ∧ 2*a ≤ 106 ∧ (q=0 ∨ M < 106*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (M < 106*(d*k)) ||
      (List.range (min hi (a-k)+1)).all (fun g =>
        let W:=width nextCap (t-k+g) (q+k)
        decide (M < 106*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
          HH+106*(b*(hi-g)) < 106*(b*W+c*g+d*k))))

private theorem span_diff (a b c e f x z y w : ℕ)
    (le : x ≤ z) (diff : y = w + 2*(z-x)) :
    a*(b*y+c*x+e+f) + a*c*(z-x) = a*(b*w+c*z+e+f) + 2*a*b*(z-x) := by
  calc
    _ = a*(b*w+c*(x+(z-x))+e+f) + 2*a*b*(z-x) := by rw [diff]; ring
    _ = _ := by rw [show x+(z-x) = z by omega]

private theorem span_adjust (g p hi b W e f H HH : ℕ) (gp : g ≤ p) (ph : p ≤ hi)
    (inc : H ≤ HH+106*(b*(hi-p)))
    (less : HH+106*(b*(hi-g)) < 106*(b*W+e+f)) :
    H < 106*(b*(W-(p-g))+e+f) := by
  rw [show hi-g = (hi-p)+(p-g) by omega, Nat.mul_add b] at less
  have w := Nat.mul_le_mul_left b (show W ≤ (W-(p-g))+(p-g) by omega)
  rw [Nat.mul_add] at w
  omega

theorem span_ok (r a lo hi p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ)
    (low : lo ≤ p) (high : p ≤ hi)
    (ok : spanMove r a lo hi t q prices nextCap = true) :
    smallMove r a p t q prices nextCap = true := by
  obtain ⟨b,c,d,u⟩ := prices
  let yL:=106-r-2*lo-3*t-4*q
  let y:=106-r-2*p-3*t-4*q
  let yH:=106-r-2*hi-3*t-4*q
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let H:=a*(b*y+c*p+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  obtain ⟨top,rows⟩ := Bool.and_eq_true_iff.mp ok
  have input : r+2*hi+3*t+4*q ≤ 106 ∧ 2*a ≤ 106 ∧ (q=0 ∨ M < 106*u) :=
    of_decide_eq_true top
  have dl := span_diff a b c (d*t) (u*q) lo p yL y low (by dsimp [yL,y]; omega)
  have dh := span_diff a b c (d*t) (u*q) p hi y yH high (by dsimp [y,yH]; omega)
  have upper : H ≤ M := by
    by_cases slope : a*c ≤ 2*a*b
    · have cmp := Nat.mul_le_mul_right (p-lo) slope
      exact le_trans (show H ≤ HL by omega) (le_max_left _ _)
    · have cmp := Nat.mul_le_mul_right (hi-p) (show 2*a*b ≤ a*c by omega)
      exact le_trans (show H ≤ HH by omega) (le_max_right _ _)
  have inc : H ≤ HH+106*(b*(hi-p)) := by
    have cmp := Nat.mul_le_mul_right (b*(hi-p)) input.2.1
    rw [← Nat.mul_assoc (2*a) b (hi-p)] at cmp
    omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
  · change r+2*p+3*t+4*q ≤ 106 ∧ (q=0 ∨ H < 106*u)
    omega
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows k hk) with skip|all
  · have lt : M < 106*(d*k) := of_decide_eq_true skip
    exact Or.inl (decide_eq_true (lt_of_le_of_lt upper lt))
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro g hg
  have bound := List.mem_range.mp hg
  have ig : g ∈ List.range (min hi (a-k)+1) := List.mem_range.mpr (by omega)
  let W:=width nextCap (t-k+g) (q+k)
  have cert : M < 106*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
      HH+106*(b*(hi-g)) < 106*(b*W+c*g+d*k) :=
    of_decide_eq_true (List.all_eq_true.mp all g ig)
  apply decide_eq_true
  change min (a-k-g) y < W-(p-g) ∨ H < 106*(b*(W-(p-g))+c*g+d*k)
  rcases cert with skip|fits|adj
  · right; omega
  · have yy : y ≤ yL := by dsimp [y,yL]; omega
    left; omega
  · exact Or.inr (span_adjust g p hi b W (c*g) (d*k) H HH (by omega) high inc adj)

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((106*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(106*(e:ℤ)-a*x)+(b:ℤ)*(106*f-a*y)+(c:ℤ)*(106*g-a*p)+(d:ℤ)*(106*k-a*t)+(u:ℤ)*(106*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=106-(a+rest.sum)-2*p-3*t-4*q
  let x:=106-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 106 ∧ (q=0 ∨ bound < 106*u) := of_decide_eq_true ok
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
  have sc : 106*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((106*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 106*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 106*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [106-a,a,0,0,0]) : Wins (a::rest) [106,0,0,0,0] := by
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
  change Wins rest [106-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=106)
    (later : ∀ f : ℕ, f ≤ b*a/106 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [106,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 106-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 106*f ≤ b*a := by
    change score 4 b [106-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((106*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [106-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [106-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [106] [106,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,106,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%13) (l/13))).all (fun p => test p (l%13) (l/13)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 13 ∧ t+13*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+13*q) (List.mem_range.mpr ht.2)
  have rem : (t+13*q)%13=t := by omega
  have div : (t+13*q)/13=q := by omega
  rw [rem,div] at all
  exact List.all_eq_true.mp all p (List.mem_range.mpr fits)

/-- Read the intervals from the largest possible number of pairs down.
The six low bits give the first member of the interval. -/
def verifyRuns (test : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, count, _ => decide (count = 0)
  | fuel+1, count, code =>
    if count = 0 then true else
    let lo := code%64
    decide (lo < count) && test lo (count-1) ((code >>> 6)%4096) &&
      verifyRuns test fuel lo (code >>> 18)

private theorem verify_member (test : ℕ → ℕ → ℕ → Bool)
    (fuel count code p : ℕ) (fits : p < count) (valid : verifyRuns test fuel count code = true) :
    ∃ lo hi j, lo ≤ p ∧ p ≤ hi ∧ test lo hi j = true := by
  induction fuel generalizing count code with
  | zero =>
    have hz : count = 0 := of_decide_eq_true valid
    omega
  | succ fuel ih =>
    rw [verifyRuns,if_neg (by omega : count ≠ 0)] at valid
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨_,good⟩ := Bool.and_eq_true_iff.mp both
    by_cases low : code%64 ≤ p
    · exact ⟨code%64,count-1,_,low,by omega,good⟩
    exact ih _ _ (by omega : p < code%64) rest

def spansOK (row : RowGate) (test : ℕ→ℕ→ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells row.cap)).all (fun l =>
    let w := width row.cap (l%13) (l/13)
    let offset := (row.cap >>> (16*l+6))%1024
    verifyRuns (test (l%13) (l/13)) w w (row.coeff >>> (18*offset)))

private theorem spans_member (row : RowGate) (test : ℕ→ℕ→ℕ→ℕ→ℕ→Bool)
    (ok : spansOK row test=true) (p t q : ℕ) (fits : p < width row.cap t q) :
    ∃ lo hi j, lo ≤ p ∧ p ≤ hi ∧ test t q lo hi j = true := by
  have ht : t < 13 ∧ t+13*q < spanCells row.cap := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have check := List.all_eq_true.mp ok (t+13*q) (List.mem_range.mpr ht.2)
  have rem : (t+13*q)%13=t := by omega
  have div : (t+13*q)/13=q := by omega
  rw [rem,div] at check
  exact verify_member _ _ _ _ p fits check


def gateOK (get : ℕ→RowGate) (prices : ℕ→ℕ×ℕ×ℕ×ℕ) (i : ℕ) : Bool :=
  let row:=get i
  match row.order with
  | [] => cellsOK row.cap (fun p t q => terminal (shape 0 p t q))
  | a::tail =>
    let child:=get row.tailId
    decide (row.tailId < i ∧ child.order=tail) &&
      spansOK row (fun t q lo hi j =>
        spanMove (a+tail.sum) a lo hi t q (prices j) child.cap)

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
      obtain ⟨lo,hi,j,low,high,valid⟩ := spans_member _ _ steps p t q fits
      let vec := prices j
      have step := span_ok (a+tail.sum) a lo hi p t q vec (get (get i).tailId).cap low high valid
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide106Irreducible

end

section
namespace ToroidalSide106Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,3,0),(1,1,2,0),(1,2,1,0),(1,1,9,0),(1,1,10,0),(1,1,8,0),(1,2,2,0),(1,1,1,11),(1,1,1,12),(1,1,1,10),(1,1,1,13),(1,1,1,14),(1,1,11,0),(1,1,1,9),(1,1,1,5),(1,1,1,6),(1,1,1,16),(1,1,1,8),(1,2,9,0),(1,1,1,7),(1,1,1,15),(1,2,10,0),(1,1,12,0),(1,1,1,17),(1,2,8,0),(1,1,1,18),(1,2,7,0),(1,1,2,13),(1,2,1,15),(1,2,1,14),(1,2,1,16),(1,1,1,19),(1,1,2,12),(1,2,1,13),(1,1,1,4),(1,3,2,0),(1,1,2,11),(1,3,0,0),(1,1,7,0),(1,3,7,0),(1,2,2,13),(1,2,6,0),(1,1,2,10),(1,2,2,12),(1,2,11,0),(1,2,1,12),(1,1,2,14),(1,1,1,20),(1,1,1,22),(1,2,2,14),(1,2,2,10),(1,2,2,15),(1,1,13,0),(1,2,2,11),(1,2,1,17),(1,1,1,21),(1,2,1,11),(1,2,3,13),(1,1,1,23),(1,1,1,25),(1,2,1,10),(1,2,3,14),(1,2,3,11),(1,3,8,0),(1,2,3,16),(1,2,3,17),(1,1,1,26),(1,2,3,12),(1,1,1,24),(1,2,1,9),(1,2,2,16),(1,2,2,9),(1,1,2,9),(1,2,1,18),(1,2,3,15),(1,2,3,10),(1,2,1,8),(1,2,5,0),(1,2,12,0),(1,2,1,7),(1,1,1,29),(2,3,18,0),(1,1,6,0),(1,2,1,5),(1,1,1,34),(1,1,1,35),(1,2,3,18),(1,1,1,30),(1,1,2,17),(1,1,2,8),(1,2,1,6),(1,1,1,28),(1,2,2,8),(1,3,2,14),(1,1,2,19),(1,2,1,20),(1,1,2,15),(1,1,2,18),(2,3,16,0),(1,2,1,19),(1,1,1,27),(1,3,2,11),(1,1,1,33),(1,1,14,0),(1,3,2,20),(1,2,2,5),(1,2,2,6),(1,1,2,16),(1,3,2,23),(1,3,2,13),(1,3,2,12),(1,3,2,21),(1,1,1,31),(2,3,15,0),(1,3,2,16),(1,3,2,22),(1,3,2,19),(1,3,2,18),(1,1,1,52),(1,1,1,53),(1,1,1,36),(1,3,2,5),(1,1,1,42),(1,2,2,17),(1,1,0,7),(1,3,3,0),(1,2,3,20),(1,1,5,0),(2,5,14,0),(1,2,13,0),(1,3,2,24),(1,1,1,54),(1,1,1,37),(1,2,1,4),(1,3,3,6),(1,1,1,40),(1,1,1,41),(730,1030,3084,0),(689,901,1,0),(1,2,2,7),(1,1,0,6),(1,3,2,8),(1,3,3,9),(915,541,2818,0),(1,3,2,9),(1,3,3,11),(744,934,2145,0),(396,503,1231,0),(89,133,267,0),(1,2,1,22),(1,1,0,9),(2,3,20,0),(1,1,15,0),(420,536,1410,0),(318,477,954,0),(841,1145,2444,0),(265,371,901,0),(1831,2431,5956,0),(976,504,4097,0),(477,318,318,0),(2,3,14,0),(737,906,2096,0),(481,622,1414,0),(477,583,1007,0),(127,1,445,0),(71,124,276,0),(140,1,458,0),(209,64,715,0),(80,143,359,0),(256,324,924,0),(180,270,665,0),(462,486,1848,0),(958,1066,3687,0),(235,277,940,0),(96,126,413,0),(670,1307,3306,0),(144,1,876,0),(1,1,0,11),(1,3,2,25),(1,1,1,39),(1,1,1,100),(1,1,1,101),(1,1,1,103),(424,530,1,0),(1,1,1,55),(1,2,1,21),(1,1,1,38),(1,1,1,75),(1,2,3,19),(1,1,1,43),(1,1,1,44),(1,3,2,27),(1,1,1,32),(111,491,139,0),(88,48,1,0),(183,1103,327,0),(11817,69084,38481,65146),(3456,32928,32928,31201),(14378,98098,30303,83721),(8342,62952,31476,54611),(972,9477,8991,8506),(1,2,3,6),(6992,46208,23104,44461),(11573,24921,74763,63191),(6887,25276,50552,43666),(2911,25631,25631,22721),(7,128,45,0),(1,3,2,6),(1900,38200,19100,36301),(13066,8366,10340,45403),(11092,9118,6768,41737),(34404,25286,25286,123799),(35908,29704,23218,132823),(10152,68432,34216,92497),(94,10340,10246,10153),(12144,8800,88,46465),(1,1,0,5),(58432,64328,58432,253441),(4048,6864,4048,19801),(20504,78760,31504,137017),(792,14608,5632,14521),(3526,18040,9020,29029),(1066,29848,14924,28783),(1,2,3,7),(1,3,3,8),(3724,19836,18240,35113),(304,7220,7372,7069),(9450,10150,70,49561),(1400,4480,7070,11341),(2170,14770,14770,25201),(560,14980,7210,13861),(1152,4928,12480,11329),(896,5824,11648,10753),(512,12224,12224,11713),(1265,1331,1117,0),(998,2668,1637,0),(937,3082,1541,0),(24464,30976,88,327889),(7744,9680,88,104545),(66792,84040,51040,883081),(47344,61512,22880,635977),(87560,124784,34496,1169785),(4900,5390,70,81901),(902,817,3717,0),(758,614,2853,0),(1900,1624,7950,0),(600,785,3283,0),(935,961,3627,0),(832,647,3292,0),(480,406,2107,0),(323,247,1257,0),(4982,5406,3074,0),(3376,4460,3475,0),(1827,3892,2088,0),(90828,105966,87,1246363),(26100,34452,87,376885),(90828,121104,87,1329013),(66729,84912,66729,933946),(101442,133719,76908,1444723),(92046,140418,137025,1393480),(239685,348348,172956,3420058),(51591,83955,51591,753769),(202275,375144,194706,2983666),(333036,756900,393588,5078017),(227070,620658,264915,3454771),(147813,205929,352437,2287753),(34816,31280,51680,614993),(427,712,3646,0),(1495,1366,5241,0),(50,91,454,0),(463,336,1577,0),(17888,23048,86,271761),(16082,26746,86,266601),(25198,35088,16254,385281),(44978,66220,55986,710361),(6534,5808,66,122761),(543,484,1631,0),(636,424,1,0),(578,412,380,0),(549,367,370,0),(1028,754,754,0),(1893,1971,1262,0),(228,390,243,0),(468,1378,468,0),(66,1146,382,0),(55143,35937,37125,214138),(119295,82071,80982,468469),(25344,30393,21483,116425),(7623,26136,13068,51976),(2277,86130,43065,83854),(75348,195316,94760,479137),(8004,93104,46552,123649),(92,43884,43884,43793),(16320,9605,85,71401),(76585,53635,45900,346291),(73100,64345,55590,355216),(92395,101660,78540,480166),(38250,55505,46835,220151),(9690,22185,13005,64261),(17085,88570,38845,160056),(2635,105570,35190,102936),(6318,4524,3588,31123),(79716,90792,50544,444445),(16614,27378,28314,109201),(11232,54756,28626,107017),(1794,66768,33384,64975),(34151,36920,28897,209238),(7171,11360,3621,48210),(1,2,3,8),(2627,32518,24992,47713),(71,31382,31382,31312),(12928,48000,72000,137537),(3264,29696,27520,52865),(1024,49792,24896,49281),(4959,23199,69597,64639),(2109,23598,47196,45088),(57,23997,23997,23941),(929,1083,1336,0),(407,598,412,0),(423,607,564,0),(559,1168,656,0),(263,597,423,0),(359,1502,793,0),(121,670,235,0),(81630,105480,63540,938161),(90090,117900,83430,1021681),(27380,38332,74,397825),(23902,31894,74,346321),(36556,56610,35594,537537),(56018,96200,67562,834129),(1,2,2,20),(1,3,3,21),(1,3,3,20),(1050,9198,8652,39713),(546,546,3948,15489),(26,3588,26,7537),(427,488,1548,0),(645,788,2339,0),(194,229,698,0),(48,75,198,0),(1116,2116,1488,0),(1715,6230,3115,0),(136259,179068,243949,1730873),(186989,257388,165006,2345151),(28512,41472,72,454105),(44352,65088,72,713593),(48240,80784,65088,790705),(4620,13970,24970,113187),(266,38,2888,9725),(1474,1180,5560,0),(528,574,2178,0),(622,1170,2672,0),(802,752,2683,0),(865,709,2850,0),(301,192,1103,0),(358,400,319,0),(24464,27632,88,311257),(23936,30448,88,319969),(15488,19360,88,208297),(66792,88704,67232,887041),(56672,74448,64064,759529),(34672,50688,36520,468865),(80256,120208,60720,1062865),(58520,123200,78848,831601),(87120,210320,84480,1191961),(73568,90288,158224,1034353),(18900,24780,70,321301),(1,2,3,24),(728,830,2590,0),(1060,1060,4240,0),(645,1214,4413,0),(1037,780,3590,0),(133,163,653,0),(657,455,2071,0),(29319,34800,87,403333),(27666,40803,87,411598),(45414,60552,87,661201),(90393,128499,135546,1310830),(175479,250212,171129,2548927),(170607,246210,109011,2406769),(241860,386193,199143,3456424),(84477,84477,180003,1252975),(848,674,3490,0),(149,133,1,0),(414,525,276,0),(118,453,151,0),(9,351,117,0),(28812,19208,98,130145),(42042,28028,21462,190513),(92708,63504,59682,419049),(83496,62622,55664,389649),(20188,16366,14798,95257),(154742,154742,110054,770281),(133378,150038,101038,700113),(12936,87906,29890,132497),(294,24402,12446,24305),(55440,37530,35820,270361),(28080,33750,31950,164881),(18360,27090,25830,118441),(39780,76770,48150,270721),(2520,26910,16650,41041),(90,24930,24930,24841),(10086,6724,82,54449),(14596,9758,9512,77409),(20172,16810,16810,114801),(9594,9594,6314,57073),(50184,60024,29848,318817),(28372,38622,28372,187617),(7954,55842,20746,95777),(1558,59286,19762,57729),(16428,19166,16428,113369),(2146,2738,2072,15393),(9694,15392,6364,72521),(4440,17168,12654,47065),(1258,10582,5920,18649),(74,8806,4514,8585),(11880,13068,66,90289),(3762,15642,17094,47521),(3366,19734,19734,49105),(2772,39534,23166,59929),(66,16962,16962,16897),(2262,13514,21402,38281),(174,3422,3074,5801),(58,14210,7134,14153),(150,550,50,2081),(1550,11450,34350,32801),(250,6250,12250,12001),(50,12250,12250,12201),(360,510,485,0),(1464,1952,1999,0),(1443,2405,2200,0),(123,261,220,0),(560,1922,774,0),(371,1696,636,0),(66148,72772,70380,622749),(39100,44068,43056,370301),(90712,124384,99912,904177),(69368,97980,89884,698097),(34684,57684,50692,363861),(40756,99544,96876,485577),(30420,36504,78,349441),(13338,19890,78,164893),(24102,32136,19110,281737),(38844,55848,36504,468469),(34710,58344,59826,435709),(17082,33852,25038,218401),(43368,95706,72774,548185),(29484,61308,63648,376741),(550,2600,5750,13301),(100,2050,3800,4901),(50,50,1150,1793),(379,355,959,0),(398,457,1178,0),(1132,1410,3114,0),(697,943,2091,0),(110,1,348,0),(1397,1399,3646,0),(909,1116,2907,0),(365,458,1052,0),(575,768,1688,0),(936,1075,990,0),(2510,2870,2942,0),(2486,3304,3134,0),(41314,50505,25298,431341),(157521,197470,157430,1643461),(154518,228228,188734,1684411),(103285,173355,162071,1173901),(150332,334607,233142,1781326),(24320,32224,76,314641),(23408,36176,76,319201),(25688,42104,25688,349981),(41648,72884,59204,570001),(132848,242592,184832,1803481),(30856,63308,57456,430921),(8540,16897,41968,152806),(3599,9211,19398,69541),(3904,15921,17873,78691),(5014,16100,46,119446),(1012,17434,9752,39376),(782,782,14674,24871),(745,857,2327,0),(728,843,2185,0),(515,658,1868,0),(107,127,330,0),(933,1213,2783,0),(293,376,350,0),(611,816,857,0),(1855,2915,2597,0),(624,1366,951,0),(72990,84690,49140,799201),(81990,105840,62820,937441),(41220,53820,52110,467281),(37710,56160,52110,449281),(67230,122490,82980,826561),(17242,26270,74,254561),(20942,28194,74,302513),(49284,76664,49284,719873),(8880,15836,13394,132609),(16058,30932,25382,240353),(56314,86802,101972,815185),(3422,7134,17922,68673),(406,3944,11020,16705),(1044,4814,4988,23201),(546,2268,42,15521),(1302,8064,15666,41377),(42,42,1428,2049),(65,104,260,0),(335,416,1340,0),(218,269,728,0),(1622,3300,2998,0),(163315,193397,194643,1963875),(120239,163938,213689,1535696),(80367,109203,135458,1013711),(155750,229264,259079,1998674),(51840,77760,72,826201),(40320,55872,72,636481),(3685,13255,41965,97241),(660,8525,24365,34596),(2530,11880,20790,68307),(532,5738,5738,19415),(1437,1549,4766,0),(523,690,1797,0),(1243,1238,4915,0),(837,987,3530,0),(1052,868,3518,0),(743,455,2329,0),(1155,1151,879,0),(5984,7744,88,79201),(15488,19360,88,205129),(83688,105952,90200,1092169),(76560,102080,65648,1020889),(27808,38456,35728,370657),(27650,37450,35700,455491),(11130,15610,19950,187111),(832,4524,15600,28081),(312,416,4784,9865),(1,3,3,24),(487,487,1769,0),(1124,805,3518,0),(810,597,3372,0),(494,322,1365,0),(23664,27405,87,322336),(90828,121104,87,1302565),(129369,178089,188442,1846402),(80127,117189,106488,1150489),(36992,41616,68,652461),(49096,57596,52972,868225),(810,524,508,0),(2039,1370,1362,0),(1686,1130,1124,0),(3898,4446,2740,0),(731,1088,544,0),(1274,2864,1081,0),(77,335,117,0),(16,503,169,0),(56454,37636,97,291583),(47045,65863,47045,305551),(152872,433784,177704,1215217),(36666,260930,104372,433009),(97,28906,14647,28810),(69696,46464,46464,389665),(58960,40920,30272,333433),(83336,99528,50160,546481),(90200,127336,47784,625681),(85360,131912,132352,645481),(17160,39424,33264,148897),(19712,79552,39776,196417),(13200,189376,94688,270865),(12324,10507,79,83899),(10902,9085,9717,72523),(1,1,0,8),(20856,28282,8058,163531),(11455,15958,9006,89587),(15168,22910,2370,119449),(16274,85715,43292,208324),(27571,208955,83582,390340),(790,39974,13667,39817),(29120,30100,70,238141),(12740,15330,1680,107101),(12110,17990,11550,107731),(1,3,3,12),(9730,59500,39760,149311),(8260,74060,37030,139861),(350,75320,37660,74971),(7747,32269,48190,121330),(1708,9943,10126,29098),(732,17446,15128,29647),(427,61,32452,32446),(1,3,2,15),(3068,12220,6136,48763),(1976,18304,26468,51949),(1196,29744,29744,57097),(728,56888,28444,56161),(3913,19780,43,79030),(43,2107,5203,4645),(215,21500,43172,42958),(301,24295,24295,23995),(451,410,635,0),(659,674,981,0),(433,569,729,0),(649,893,1109,0),(45,101,96,0),(225,1188,387,0),(23030,27918,32806,189505),(24252,32336,38446,206425),(1,3,2,10),(23452,28946,40098,220417),(11808,16318,19926,114637),(30668,66502,61336,327673),(10710,13230,70,117181),(6580,8470,70,73501),(9450,13580,18900,107521),(9800,16450,17150,114661),(28700,42700,42700,324241),(341,341,780,0),(139,174,382,0),(123,183,338,0),(359,491,993,0),(201,297,543,0),(3,4,24,0),(872,886,2145,0),(2148,2466,5434,0),(272,356,783,0),(148,185,408,0),(104,138,284,0),(108,163,338,0),(246,390,664,0),(159,1,530,0),(1536,1848,3874,0),(144,183,360,0),(897,1080,2221,0),(416,586,1224,0),(230,342,681,0),(1603,1276,2003,0),(2786,3184,3991,0),(1563,1921,2652,0),(2373,3570,3740,0),(2014,3286,3604,0),(657,2422,1653,0),(76353,91140,137268,681877),(144801,176979,170562,1293631),(108903,154101,199299,1039741),(42873,63054,74400,411061),(9280,10240,80,95681),(55680,71280,106080,586561),(83360,106880,81440,875681),(51200,70400,92800,550161),(76560,106560,101280,820561),(38000,90320,72480,447201),(31825,45493,67,409371),(43952,57754,85492,560925),(17554,21172,21038,216009),(54,4320,4320,4915),(975,1092,2574,0),(449,437,1481,0),(341,399,947,0),(438,598,1367,0),(1387,1389,3578,0),(829,958,2336,0),(66,102,195,0),(807,829,1054,0),(1373,1421,1798,0),(803,1031,1383,0),(494,792,729,0),(1125,1875,1868,0),(318,1166,795,0),(30728,36340,46828,297529),(82616,106168,106352,815305),(8372,10396,11316,81789),(43424,57960,72404,434057),(122728,165048,194672,1235193),(30420,36504,78,348349),(30420,39546,78,359815),(24102,32136,43212,281737),(27378,39546,54756,330877),(44928,73008,67392,550369),(42198,88530,67626,530167),(4288,5760,8704,61377),(171,209,513,0),(416,475,1204,0),(149,194,430,0),(610,934,2055,0),(131,193,458,0),(764,765,1988,0),(752,842,2646,0),(331,419,993,0),(747,1062,2437,0),(79,100,254,0),(646,715,1938,0),(144,280,579,0),(861,1022,2464,0),(484,559,1537,0),(264,398,820,0),(368,329,368,0),(897,968,1149,0),(1202,1340,1718,0),(1981,2682,3157,0),(254,378,395,0),(270,578,540,0),(1122,3056,2244,0),(424,1,742,0),(147420,181818,158522,1531531),(140595,193193,177450,1501501),(23408,31312,76,302101),(11248,17632,76,152761),(25688,42104,51376,349981),(83296,145768,126540,1130881),(488,2989,5551,11896),(1020,1036,3110,0),(1288,1508,4202,0),(587,847,1988,0),(565,746,2140,0),(368,556,1489,0),(170,246,558,0),(441,569,1623,0),(179,245,683,0),(1854,2064,2344,0),(46,161,112,0),(71730,91350,84600,815041),(141750,210600,210600,1683361),(9990,15910,74,148001),(21090,35150,39664,312577),(12728,24124,19758,190625),(70374,94572,135272,1001665),(174,812,1798,4177),(1508,1508,9570,30657),(405,417,1439,0),(219,283,689,0),(491,501,1490,0),(795,1007,2862,0),(2729,2434,9326,0),(1060,1246,3703,0),(3552,4900,3754,0),(181471,216181,197669,2175695),(181471,233536,253027,2257397),(151923,205590,143646,1860991),(27432,39312,53784,428401),(2200,5995,12760,49624),(165,1155,2090,4710),(504,1066,3983,0),(1613,1817,6033,0),(840,966,2943,0),(70,147,427,0),(1279,1226,4287,0),(318,237,1028,0),(772,492,2914,0),(23408,30448,88,308881),(15488,19360,88,204337),(73480,96624,79904,964657),(988,1664,6500,23923),(682,676,2124,0),(784,635,2689,0),(282,229,1006,0),(1937,4277,3510,0),(56985,75516,87,803359),(90828,121104,87,1295953),(162255,219849,181047,2281141),(43065,87,92394,639712),(18496,20808,68,325585),(1294,1340,5192,0),(134,83,1,0),(857,595,524,0),(1189,872,753,0),(410,285,271,0),(689,505,428,0),(534,441,395,0),(2001,1992,1401,0),(222,340,224,0),(859,1528,753,0),(197,521,201,0),(166,821,274,0),(12,489,157,0),(46176,29952,28704,262081),(94368,62976,62880,534241),(102912,77184,66336,603841),(45504,52416,41952,308641),(89088,110304,51456,605761),(29568,46656,33792,225121),(32256,72576,41472,273121),(55872,185088,78144,520321),(4128,29664,15936,56641),(96,58176,29088,58081),(16340,10836,8428,104061),(32078,27090,22532,220591),(92966,109478,68284,702191),(127108,160992,102684,997601),(55470,81356,36980,440751),(47300,75422,44290,396031),(66392,124442,99588,597271),(24768,138718,60802,313471),(5848,102512,51256,147921),(13984,12464,76,111721),(23104,25992,23104,198741),(17556,18848,2812,148961),(20216,25992,20216,180501),(8284,10564,2204,72961),(38456,60496,19152,356821),(6232,23028,23408,85881),(2128,10944,8588,32301),(2432,24396,11704,46361),(532,33972,11324,33441),(4422,25212,25212,83161),(11946,76032,57024,216151),(66,9372,4686,11881),(66,7656,3828,6931),(2184,8512,1904,35381),(2912,18424,22624,64961),(952,9632,9632,26041),(1680,49224,32816,80361),(276,1196,46,5861),(2162,12006,2162,47931),(874,13846,20332,39791),(276,13846,13662,27141),(138,14398,7268,14261),(288,2376,36,9441),(324,10188,30564,30241),(36,10728,21456,21421),(108,36,10656,10651),(1010,841,1429,0),(1908,2226,3710,0),(1025,1337,1812,0),(254,1132,400,0),(103360,126920,195700,785841),(153045,204060,354730,1210111),(71820,93480,151620,564301),(145730,218595,315400,1200706),(90250,144400,225625,774346),(27075,45125,63175,231991),(25368,34188,50316,219913),(65940,92316,163632,588589),(53928,65016,134820,469393),(89544,127260,191688,804805),(31248,52080,88116,301225),(38640,26712,57960,329869),(15987,21316,73,156586),(39201,41099,73,369381),(31609,38909,68474,310762),(22119,32266,49640,225644),(20805,31974,25185,204766),(11388,73,23506,117239),(186,62,248,2003),(414,406,1013,0),(1054,1368,2736,0),(91,132,250,0),(15987,26645,124466,0),(1,3,9,0),(14700,24500,128521,0),(13467,22445,131522,0),(12288,20480,133505,0),(294,294,677,0),(113,141,272,0),(303,409,850,0),(126,192,336,0),(32000,44800,255841,0),(2,3,24,0),(533,526,1301,0),(70,90,195,0),(190,229,458,0),(499,775,1343,0),(547,669,1354,0),(366,427,1027,0),(145,194,388,0),(1286,1748,3496,0),(541,494,852,0),(320,350,640,0),(73,95,142,0),(510,707,1013,0),(635,1109,1428,0),(158,395,357,0),(28952,39010,73038,256621),(7332,10340,16450,65425),(21338,29234,41078,186121),(17484,29046,43710,165817),(11316,15334,19106,108733),(20828,28700,51414,205657),(19844,29110,61254,204181),(16154,27388,55186,176137),(4838,9020,14514,53137),(4510,82,7790,44281),(6300,7910,70,69721),(2030,3010,5530,23521),(45570,51100,51100,490981),(406,406,1095,0),(128,161,384,0),(265,318,795,0),(195,242,519,0),(62,91,194,0),(163,261,506,0),(12800,44800,89441,0),(604,785,1576,0),(47,57,141,0),(331,451,962,0),(113,163,401,0),(165,234,538,0),(638,813,1914,0),(361,442,1024,0),(728,1039,2219,0),(2305,2603,4610,0),(2344,2787,4688,0),(317,448,810,0),(558,837,1085,0),(942,1550,1916,0),(614,1535,1521,0),(64728,74958,131874,575485),(74028,105462,134292,703639),(111321,165168,274071,1091728),(164703,235290,332847,1580164),(136338,204507,280116,1328692),(106578,157728,257796,1063921),(45849,80724,110298,472720),(64000,76800,80,671841),(38160,52720,74480,408721),(31920,45280,55680,346321),(58800,82320,146240,643761),(17120,30000,44960,199681),(89600,153600,224000,1036881),(33165,47101,67,423307),(592,718,2105,0),(1696,2120,4664,0),(346,519,1180,0),(2,3,22,0),(545,619,1635,0),(446,525,1259,0),(643,1089,2030,0),(326,468,1099,0),(215,350,783,0),(219,326,710,0),(759,760,1954,0),(846,1254,3365,0),(195,255,612,0),(318,371,954,0),(653,751,1831,0),(393,544,1340,0),(538,717,1635,0),(266,328,846,0),(901,893,1479,0),(920,1163,1307,0),(260,339,520,0),(137,183,274,0),(318,477,636,0),(169,494,429,0),(52348,60536,108652,499745),(28888,38732,84824,296241),(26588,33304,44620,259533),(43976,56028,60168,432125),(3220,5060,8096,34777),(65872,98808,147384,696165),(11132,25116,21988,121717),(30420,36504,78,347257),(18486,25896,78,221677),(33228,44304,60372,386569),(23712,35256,56472,288289),(33618,56160,90168,424789),(12636,24336,31590,163255),(27534,37518,56784,331423),(64,832,2432,2241),(331,423,1177,0),(1014,1189,3257,0),(447,492,1256,0),(673,903,2148,0),(681,986,2240,0),(394,372,1320,0),(554,627,1740,0),(57,76,197,0),(586,799,1977,0),(659,482,2281,0),(1187,738,4218,0),(267,312,468,0),(478,562,864,0),(1807,2462,3438,0),(360,526,692,0),(354,800,708,0),(104741,132678,204841,1123396),(22496,30400,76,289561),(13072,23408,76,182401),(9652,16872,30248,134521),(20824,36176,52060,287281),(39368,59052,92872,528961),(1952,7015,15006,38431),(61,7442,7503,8236),(416,546,1495,0),(487,569,1367,0),(965,1129,2932,0),(284,379,928,0),(712,638,2622,0),(297,328,1184,0),(566,639,1774,0),(441,541,1387,0),(331,455,1185,0),(533,727,2039,0),(123,1,441,0),(1147,1540,3983,0),(1067,1301,1468,0),(268,391,536,0),(316,459,632,0),(371,583,742,0),(275,525,550,0),(150,344,321,0),(42480,52650,53640,473041),(84510,105390,109080,954721),(65250,101790,174870,814321),(20340,39870,47970,264241),(24300,90,40500,282241),(16650,25678,74,242721),(21090,35150,37296,309025),(16650,23310,45436,242129),(9176,13764,22126,134385),(174,1276,2726,4641),(290,5220,5510,9281),(300,382,1241,0),(151,184,532,0),(382,573,1540,0),(254,338,973,0),(106,1,424,0),(2010,2328,8315,0),(2027,2488,7676,0),(539,705,2285,0),(612,903,2882,0),(997,883,3265,0),(408,544,1464,0),(2729,3347,5458,0),(33375,39516,89,394894),(126736,150499,213867,1508462),(163315,200606,287826,1988083),(123087,156284,186010,1487280),(177555,258990,414295,2292196),(147740,258545,313369,1960849),(13973,27679,35422,193665),(35689,58562,77430,467518),(770,5555,12265,21506),(2226,2544,8904,0),(1202,1447,4881,0),(824,970,3220,0),(186,361,1013,0),(699,776,2352,0),(361,372,1331,0),(232,515,566,0),(38720,42592,88,479161),(11440,14960,88,150481),(15488,19360,88,203545),(65912,82192,123992,850609),(102872,143088,134288,1344817),(3696,7216,9504,54649),(31416,54208,70224,443521),(39600,56672,66352,522721),(1768,1768,16172,43543),(884,52,6552,21547),(118,158,440,0),(501,362,2000,0),(52,53,223,0),(1256,1060,4934,0),(2394,3506,2878,0),(1509,3521,3306,0),(90828,105966,87,1216609),(90828,113535,87,1254628),(85260,112665,183309,1191814),(152424,217674,173826,2115841),(21924,87,49068,323989),(32368,36992,68,569773),(1389,964,6899,0),(1033,1195,4492,0),(1361,913,904,0),(2102,1488,1384,0),(3326,3723,1769,0),(2975,4415,2975,0),(3624,6104,4077,0),(1444,4351,1659,0),(317,2286,762,0),(18,720,240,0),(81225,54150,95,517276),(135375,90250,54150,863171),(16910,11305,11780,106591),(192375,139935,119985,1244596),(131955,111625,79895,891386),(87115,99275,100890,668801),(379335,446215,280060,2885246),(174515,222775,125210,1328196),(453245,648280,255740,3560316),(315875,568575,406125,2794331),(143450,370500,206625,1410751),(49685,183350,84455,533996),(34200,275500,110200,489061),(285,122360,61275,122266),(4368,3192,84,32341),(127008,98784,98784,962809),(169344,155232,112896,1345345),(17976,20244,24360,156157),(45948,53844,32340,397321),(81648,106512,96852,733657),(218736,324576,197568,2030029),(177072,329364,130956,1713097),(102984,232680,186144,1115269),(85008,319536,213024,1086625),(50400,303912,151956,734581),(10920,220416,110208,319705),(47961,53290,73,477786),(34164,38690,73,346897),(9344,12337,5256,97164),(6059,9417,5475,65847),(10877,66795,53436,212796),(37376,229001,133663,649628),(21973,230607,88476,439242),(949,42486,14162,37742),(27032,87358,46500,419541),(7192,38626,38626,147313),(19530,154504,111972,443983),(7192,90396,45198,166409),(1550,84072,42036,82523),(7854,28662,23460,157763),(8619,38760,32589,184108),(12699,95319,127092,368578),(2754,36414,35037,100981),(2652,65892,48501,112762),(1200,7520,40,37511),(2440,22480,2440,89860),(2560,51600,77400,152241),(40,10240,10160,20241),(560,53360,26680,52801),(1131,16936,29,67706),(145,9512,28681,28392),(203,203,19169,19163),(203,29,19488,19482),(742,636,848,0),(1534,1754,3068,0),(1040,1238,2060,0),(306,487,753,0),(530,1,742,0),(1,1,2,7),(89205,110675,264670,700151),(70870,116755,190190,608191),(32870,57950,87305,288421),(15960,25175,47880,140031),(9576,11592,84,79465),(54264,71400,157080,471241),(42336,84,63504,363133),(11972,15549,73,117239),(186,62,186,2014),(636,848,1802,0),(91,110,240,0),(135,189,351,0),(128,177,424,0),(250,345,750,0),(194,290,582,0),(1436,1634,3654,0),(895,1146,2382,0),(99,121,286,0),(520,735,1560,0),(926,1375,2905,0),(580,762,1740,0),(453,609,1176,0),(818,1102,2847,0),(510,714,1622,0),(654,829,1787,0),(603,745,1691,0),(969,1363,3166,0),(848,1219,2650,0),(456,603,1363,0),(464,481,918,0),(246,272,462,0),(149,206,330,0),(503,746,1043,0),(36848,46530,91744,311329),(37694,54426,97854,339529),(44368,67116,104904,402697),(14570,23312,45778,141565),(17014,28388,44932,161869),(12314,15792,18612,103213),(16892,19926,82,154981),(18204,24272,50676,176137),(24518,31078,38868,233209),(74,121,222,0),(77,118,231,0),(274,366,820,0),(111,141,319,0),(226,315,613,0),(212,318,636,0),(517,736,1472,0),(140,199,412,0),(666,891,1965,0),(534,818,1606,0),(40,55,123,0),(219,326,604,0),(535,750,1554,0),(348,473,1178,0),(416,592,1698,0),(504,684,1596,0),(536,680,1427,0),(255,426,993,0),(981,1375,3200,0),(636,954,2014,0),(144,143,427,0),(1758,1966,3516,0),(532,617,1064,0),(1006,1549,2097,0),(795,1272,1855,0),(112437,129735,138384,972037),(135408,182745,356841,1277914),(155682,224874,397854,1511251),(12320,17120,80,131041),(48240,63440,139440,514801),(70560,94080,166880,757121),(64320,96480,153040,713441),(13120,22800,43760,156001),(1943,2412,67,24389),(3350,4623,5896,42680),(13467,8978,8978,161136),(424,636,1272,0),(212,424,742,0),(298,421,865,0),(323,422,964,0),(333,535,1030,0),(594,542,1948,0),(547,944,2038,0),(115,278,420,0),(954,954,3180,0),(607,652,1054,0),(381,513,801,0),(758,1137,1451,0),(405,686,945,0),(31464,39008,60352,305257),(72220,90436,95588,704537),(78936,104236,180136,793409),(52992,73784,121072,544825),(14196,19110,78,164347),(25506,29952,78,288835),(33228,44304,95784,390937),(26520,36738,80106,318319),(16692,26130,44772,206389),(8892,13338,30108,113569),(7098,8502,9984,80809),(444,551,1306,0),(325,404,1010,0),(191,191,668,0),(1041,1414,3237,0),(648,744,2304,0),(335,445,1115,0),(640,490,2214,0),(70,46,233,0),(534,724,1721,0),(425,566,1304,0),(915,791,2965,0),(699,821,2404,0),(397,401,1375,0),(1338,1190,5436,0),(1034,590,3540,0),(687,802,2519,0),(679,498,2585,0),(180,305,648,0),(1758,1670,5868,0),(1025,924,3614,0),(665,454,2379,0),(104,94,216,0),(1099,1212,1829,0),(572,642,1144,0),(625,875,1208,0),(1092,1608,2302,0),(1431,2078,2819,0),(392,991,991,0),(19110,21021,91,188371),(57330,76713,60879,606061),(143962,185094,308490,1542451),(103558,141960,228228,1138411),(5624,7828,76,71821),(21584,35264,76,289561),(18924,32224,61788,259921),(31312,44992,85424,417241),(8208,4864,18392,107161),(423,619,1543,0),(1067,1315,3608,0),(373,414,1722,0),(1162,1436,4078,0),(192,321,683,0),(130,195,493,0),(210,335,755,0),(2247,2777,8349,0),(1276,1120,4786,0),(691,628,2723,0),(341,285,1269,0),(2014,2544,7844,0),(802,708,2840,0),(660,379,2547,0),(86,125,207,0),(1225,1653,2503,0),(281,498,572,0),(595,935,1400,0),(13690,19166,74,190625),(16650,25974,74,239761),(22866,30488,62012,323233),(812,1624,3596,15329),(729,641,2426,0),(246,449,1043,0),(1797,1823,6644,0),(903,1494,3442,0),(120,150,637,0),(144,125,623,0),(1419,1405,5824,0),(891,1198,898,0),(1672,2348,3928,0),(1113,1908,2597,0),(79210,95052,89,938061),(67017,92827,126113,830638),(190816,263974,409044,2387515),(138662,200161,287292,1753568),(54735,96832,163849,756501),(41385,64258,116323,559811),(36288,46656,72,544681),(33552,46224,96192,518977),(36288,51840,114048,577729),(2090,55,10560,43963),(922,978,3794,0),(712,1168,2695,0),(282,536,1586,0),(299,294,1117,0),(122,148,545,0),(669,686,3176,0),(918,1118,1658,0),(38720,46464,88,489457),(69872,89672,108416,899713),(14630,17920,70,236251),(8260,11130,23730,137971),(394,850,1647,0),(291,665,1480,0),(1408,2006,5697,0),(848,1286,3696,0),(1474,1952,1831,0),(2245,2978,4785,0),(2226,4134,5194,0),(90828,113535,87,1234792),(175479,242643,217413,2431564),(32368,41616,68,569773),(22372,25296,57052,400521),(2176,3264,5304,40053),(1167,1373,5822,0),(696,650,3174,0),(280,1,1032,0),(477,318,1,0),(565,402,345,0),(918,618,641,0),(810,573,532,0),(446,389,334,0),(236,239,160,0),(669,771,314,0),(363,459,270,0),(438,762,501,0),(185,440,245,0),(331,1302,475,0),(9,126,60,0),(11,413,145,0),(39762,26508,94,280873),(50196,33464,32054,347989),(46718,32618,19458,335017),(4606,3948,4042,34969),(44838,39950,29892,341785),(15792,15792,10058,124081),(90522,97854,36190,728689),(89018,104434,27166,740533),(125490,150024,87608,1038325),(63168,87702,57058,562309),(154630,340186,242990,1622629),(19834,109040,40232,258877),(10622,112330,35908,173713),(188,36754,18518,36661),(30258,23534,82,256333),(26240,23370,23616,232717),(49774,57646,23452,479209),(31734,41820,24108,324721),(5658,7298,4182,58057),(29848,37884,32144,296185),(51414,71668,49036,527917),(52562,85362,65026,566785),(1,3,3,14),(8774,37966,30668,135793),(4592,33866,20008,83149),(2706,58876,29438,85609),(7770,23800,15050,117721),(700,14350,9100,33601),(5530,46970,25970,124321),(5110,66430,25550,122641),(490,27370,9450,26881),(6554,27724,14152,129565),(1450,12412,12412,43849),(1566,15834,11484,42805),(638,12238,5800,21925),(116,22040,11078,21925),(4370,14398,46,100597),(3404,17158,3082,88153),(3036,18538,17434,88969),(874,8786,12006,33397),(414,5750,6026,16837),(138,10902,9568,20149),(1258,11050,34,55177),(442,5542,442,22117),(102,4318,6426,12649),(68,6256,6290,12445),(170,34,5950,11881),(44,1804,22,7201),(110,110,8074,8065),(110,110,8206,8197),(110,22,8338,8329),(249,279,641,0),(535,655,1270,0),(133,225,349,0),(503,885,1296,0),(274,321,331,0),(9400,10904,94,74449),(39386,52170,78396,329377),(46060,59596,146734,402697),(6204,8460,9870,52453),(13366,18040,82,126937),(10086,13448,43706,100369),(8610,9922,33210,83641),(3608,4838,10742,35917),(103,172,360,0),(930,1273,2790,0),(636,1060,2226,0),(242,460,817,0),(852,1160,2544,0),(278,353,828,0),(318,470,1002,0),(70,137,242,0),(639,846,2049,0),(518,836,2744,0),(825,1605,3775,0),(655,917,2033,0),(367,407,898,0),(2167,2302,5540,0),(992,1304,2557,0),(1648,2472,4366,0),(49662,55056,93,423151),(70680,91512,151218,640771),(76260,118761,266910,770134),(19680,29280,80,212161),(10880,14400,54400,120641),(28560,36320,152800,319281),(775,852,2221,0),(505,604,1515,0),(197,256,709,0),(973,1396,3638,0),(761,1154,2859,0),(158,259,575,0),(60,99,240,0),(276,407,1051,0),(233,288,720,0),(1144,1426,3706,0),(387,531,1394,0),(342,585,1341,0),(128,166,422,0),(949,878,2999,0),(222,208,713,0),(290,245,1050,0),(530,636,2120,0),(1348,1044,5180,0),(585,506,2053,0),(235,230,940,0),(534,575,1975,0),(584,746,2788,0),(808,1000,3294,0),(460,371,1751,0),(456,519,1268,0),(250,395,649,0),(849,1415,2235,0),(19044,23276,92,184185),(55016,76176,118496,551909),(50876,72680,166704,535165),(25760,36800,73324,269837),(3432,4524,78,39313),(24336,33462,106470,295933),(5694,6162,29172,68251),(256,128,64,3557),(297,396,977,0),(399,654,1442,0),(170,255,668,0),(283,405,1079,0),(942,1164,2841,0),(589,863,2001,0),(819,944,2962,0),(226,667,993,0),(698,343,2490,0),(1262,1445,2391,0),(1590,1823,3817,0),(983,1288,3300,0),(311,571,972,0),(561,935,1435,0),(842,1296,1547,0),(38402,53599,69069,413596),(11102,16380,49413,131041),(72982,116753,255437,861316),(23114,33397,64246,262081),(39221,44772,54145,405406),(14833,15379,23660,156976),(17480,22952,76,218881),(20672,34352,76,275881),(14592,19456,61712,192661),(6916,8740,44764,94621),(144,189,506,0),(662,841,2523,0),(166,291,745,0),(190,359,754,0),(647,913,2133,0),(267,335,1197,0),(1641,2065,6180,0),(1026,1628,4347,0),(374,306,1562,0),(171,265,766,0),(647,445,3100,0),(706,983,1601,0),(162,203,430,0),(453,720,1208,0),(32400,39150,103950,383041),(13690,19166,74,191217),(3034,3626,13986,43809),(740,1258,2442,11249),(530,734,2148,0),(142,248,696,0),(234,244,1006,0),(1090,1375,4970,0),(270,405,1265,0),(381,413,1254,0),(284,309,1153,0),(176,230,758,0),(783,1170,3670,0),(2133,3093,2771,0),(1881,2523,5016,0),(2226,3498,5936,0),(621,1089,1764,0),(30794,39516,89,366147),(51620,54735,89,590071),(25920,36288,72,392905),(13824,16128,57600,215425),(15552,20736,67392,248473),(13104,16848,39312,206857),(540,728,2588,0),(1323,1535,5773,0),(159,251,749,0),(821,1121,3343,0),(264,352,1076,0),(1570,2042,7028,0),(946,1158,4292,0),(298,469,354,0),(780,971,1898,0),(17424,21296,88,217801),(18480,26048,88,243145),(78056,95216,211112,1028017),(5390,8820,70,90721),(3150,4130,14630,54181),(7420,7070,21210,123481),(7350,7350,22050,124741),(305,470,1218,0),(397,397,1739,0),(1176,1658,5031,0),(791,791,3505,0),(1716,1153,1144,0),(2796,1855,1852,0),(3282,3643,2188,0),(2226,2862,1484,0),(2140,2988,1536,0),(3148,6164,3803,0),(1979,5740,2870,0),(1400,5225,1960,0),(337,2664,888,0),(84,2187,722,0),(18321,12183,93,139036),(54219,39432,37758,425569),(197532,225897,120993,1834054),(155589,174189,101463,1386724),(300669,373674,172329,2791582),(173445,243381,61287,1669630),(166284,229431,145452,1591045),(137361,230175,160890,1439920),(113925,278628,204600,1354081),(137454,420639,240219,1680511),(98022,500619,214551,1332319),(35526,363630,145452,619009),(1581,147870,73935,146290),(89200,100080,93680,962001),(116400,140960,101920,1298961),(82400,105280,34240,939121),(116320,156960,78000,1321841),(77440,105440,54320,891281),(51120,79280,61360,605281),(3200,7680,2560,40561),(22560,87840,81520,380641),(74240,362880,241920,1256321),(46080,340320,170160,839281),(11360,250240,125120,364001),(53935,188203,61640,894622),(41875,248905,199124,953746),(34237,261970,157182,751674),(11993,136211,56883,260430),(6499,67,49714,149046),(29214,113076,48384,641044),(23976,115884,47574,541334),(486,15174,15174,39313),(16038,168912,126684,490699),(6588,87480,54108,189619),(6437,28290,41,197874),(5904,38950,15416,204777),(7667,59737,34522,269244),(1845,24846,34973,97540),(615,13489,13489,36778),(41,41,574,1665),(1372,20048,28,100192),(1316,20776,1316,83058),(112,14840,22372,44409),(476,476,21504,42992),(476,28,21868,43720),(120,11130,15,44513),(15,15,5865,5864),(15,30,6060,6059),(1051,1208,2996,0),(746,942,2238,0),(265,371,795,0),(1012,1518,2750,0),(60543,77841,93,534379),(60543,77841,93,540424),(65565,90303,193905,610546),(76260,111321,266910,745954),(61752,83049,252309,606919),(22320,33480,83607,228502),(39600,46000,106000,418081),(618,874,2298,0),(1064,1474,3740,0),(943,1312,3772,0),(506,759,1849,0),(189,368,756,0),(71,83,278,0),(499,715,1771,0),(376,485,1412,0),(80,127,321,0),(166,272,696,0),(1190,1645,4716,0),(1043,1310,3612,0),(131,249,521,0),(229,406,960,0),(867,997,3122,0),(130,85,457,0),(502,637,1825,0),(698,396,2437,0),(297,396,844,0),(171,265,513,0),(849,1415,2221,0),(29624,38088,92,283361),(23552,35328,94208,247297),(24472,43792,81236,273057),(18216,23736,43608,185473),(30420,36504,78,343981),(7644,11934,26910,93913),(192,64,64,2675),(258,368,920,0),(481,643,1924,0),(212,318,848,0),(216,266,832,0),(1045,1328,4182,0),(718,809,2436,0),(70,91,252,0),(353,525,1368,0),(1041,1082,3581,0),(218,306,816,0),(121,229,484,0),(467,721,2316,0),(585,808,2340,0),(253,216,1054,0),(37,60,150,0),(424,530,1802,0),(375,468,1053,0),(418,596,1250,0),(161,269,603,0),(561,935,1425,0),(260,453,740,0),(50141,78169,244153,606061),(148057,166712,297752,1562926),(11102,16198,29484,128311),(49049,91,73437,513241),(11552,17328,76,149341),(8588,10184,26828,110581),(1512,1731,5434,0),(1197,1576,4586,0),(390,806,1739,0),(181,324,708,0),(562,782,2474,0),(134,236,601,0),(191,287,877,0),(1060,1433,4202,0),(372,558,1843,0),(402,439,1424,0),(134,203,547,0),(203,254,873,0),(897,1322,4496,0),(229,338,687,0),(582,901,1746,0),(12510,16290,90,137521),(28350,35370,90,311041),(28440,38700,80190,326161),(33390,47700,129060,409681),(3700,3996,11026,51505),(379,427,1992,0),(294,379,1419,0),(130,196,586,0),(708,883,3206,0),(1289,1501,5493,0),(215,324,971,0),(697,724,2947,0),(139,190,545,0),(1313,1168,5494,0),(587,825,2492,0),(867,1246,1935,0),(1796,2513,4845,0),(1297,1978,3891,0),(1653,2755,4230,0),(941,1690,2823,0),(8722,12015,89,104398),(71289,95052,89,853333),(54735,78943,193664,688416),(69064,106889,241724,909314),(25128,16776,53424,374545),(491,1009,3351,0),(871,1083,4445,0),(217,313,1312,0),(291,315,1450,0),(1177,1605,6097,0),(889,925,4437,0),(338,738,1956,0),(256,365,729,0),(127,199,377,0),(189,313,499,0),(34848,46464,88,439561),(34848,46464,88,444313),(38720,54208,123904,511633),(34672,40568,99528,454609),(3780,1750,9800,61741),(551,653,2760,0),(264,352,1411,0),(159,106,1,0),(934,640,416,0),(1485,1188,879,0),(333,285,285,0),(1030,1162,705,0),(465,639,310,0),(1026,1585,755,0),(628,1364,913,0),(194,628,314,0),(832,3713,1352,0),(171,1170,391,0),(1,138,37,0),(38640,27600,92,328441),(33580,27784,14996,298817),(22264,24564,24012,220893),(73416,84088,51336,734161),(166152,217304,75256,1734293),(51888,73784,31280,546113),(118220,184184,55200,1281561),(5060,7912,4692,54741),(40480,105248,75256,526149),(11592,39744,22908,158425),(19412,101844,54372,293021),(9384,97520,39008,166153),(276,92,7176,14323),(23088,24648,78,270817),(21918,26988,78,273001),(8112,9126,78,99373),(42822,56082,57720,542725),(42666,57798,29640,546547),(27768,42198,29484,365821),(40638,72150,45708,550369),(7020,15210,6552,97735),(40950,159120,123630,715261),(35256,180336,125736,655201),(11154,84708,36114,194377),(2418,78,10452,41623),(29632,95488,26496,548927),(24576,98624,31296,468707),(4160,28480,26112,109761),(15936,133888,78208,385729),(9216,58176,51584,206627),(1450,4600,50,36569),(750,2750,750,19041),(2600,13000,5500,71513),(4350,28050,8000,120835),(550,6150,6150,22401),(1100,9900,14050,42771),(50,50,400,1485),(36,252,36,1639),(3348,28008,15984,154071),(2808,28764,16092,129599),(36,936,1404,3529),(468,936,7596,22737),(286,8646,22,43205),(352,8954,352,35785),(88,88,4642,9269),(44,176,2486,4957),(22,22,9108,18215),(1,1,1,107),(1,1,1,109),(1,1,1,111),(1,1,1,113),(248,343,773,0),(573,764,1783,0),(70,135,291,0),(336,504,989,0),(425,724,1369,0),(14812,19044,92,141037),(33856,46552,143888,345829),(9752,13708,50784,107549),(21160,29624,93104,236349),(12052,16744,39008,130733),(3900,5850,7176,45865),(363,590,1533,0),(530,742,2385,0),(315,472,1416,0),(152,257,608,0),(594,762,2689,0),(1078,1340,4428,0),(680,944,2984,0),(170,288,668,0),(805,983,3509,0),(155,266,889,0),(75,142,365,0),(1300,1956,5985,0),(1166,1590,5300,0),(78,157,369,0),(290,692,1748,0),(422,394,1597,0),(1525,1901,6927,0),(590,804,2450,0),(938,1080,2749,0),(705,892,2196,0),(922,1383,3440,0),(57967,74529,91,595141),(24843,33124,91,260716),(49868,63063,178906,532351),(44772,74256,200291,537811),(41405,57967,182182,498226),(25753,39494,54964,285286),(18018,36036,70889,230686),(380,498,1591,0),(292,376,1336,0),(46,84,226,0),(152,1,564,0),(808,962,3698,0),(356,527,1549,0),(122,191,599,0),(901,1219,4081,0),(236,341,1180,0),(89,173,445,0),(324,485,1388,0),(163,187,779,0),(1609,2370,7827,0),(791,890,3743,0),(427,549,1573,0),(267,424,856,0),(286,429,1051,0),(670,1047,2010,0),(9450,12150,90,102961),(28890,35910,90,315361),(21960,29250,86400,253441),(16290,21420,63450,195841),(7020,9900,30960,90721),(539,617,2367,0),(352,363,1565,0),(1543,2071,6910,0),(173,295,913,0),(172,278,834,0),(237,291,1135,0),(742,1272,3710,0),(465,613,2311,0),(1508,1854,4020,0),(1696,2332,5618,0),(984,1520,4013,0),(1772,2699,5210,0),(694,1138,2137,0),(369,595,1167,0),(71289,95052,89,839716),(32574,49929,89,403972),(63368,87131,269314,791300),(48861,72090,197758,643026),(56604,72446,223568,759527),(1560,1770,6858,0),(801,841,4002,0),(432,565,2160,0),(86,176,475,0),(578,756,1779,0),(363,581,1361,0),(34848,46464,88,437185),(17424,23232,88,220969),(27808,36872,120912,367489),(24024,32912,103136,335017),(305,354,1526,0),(148,215,827,0),(1108,688,1,0),(1782,1246,1205,0),(503,404,336,0),(3720,4006,1115,0),(2231,2589,1176,0),(968,1307,606,0),(2392,3512,1496,0),(614,1454,907,0),(1973,6704,3352,0),(788,3633,1379,0),(56,413,143,0),(46,1,276,0),(46683,39039,91,454546),(10465,9464,2548,103741),(13741,15470,14924,148786),(156247,175539,65884,1678951),(50687,68250,29848,588316),(233870,308217,109382,2613976),(195923,269815,78260,2235871),(225407,335062,134953,2589406),(236782,370006,141960,2781871),(299117,679861,228046,3775591),(36309,103467,73983,515971),(140413,564382,322504,2117116),(80626,467467,183001,1220311),(7644,50596,90454,226741),(63536,80864,76,876661),(7600,10032,76,107161),(46056,71212,31084,671461),(32604,60420,380,483361),(1,3,2,17),(28728,118104,95988,554041),(5244,31768,30248,118561),(16568,22952,72656,305641),(16897,50386,16897,352426),(6954,27328,10492,153841),(3233,15433,5978,72376),(6649,56791,50752,220516),(4148,13054,28243,106231),(1220,61,5368,26641),(9338,36616,46,292726),(8602,37996,8602,265786),(5014,27324,15272,162256),(7452,54556,9154,233986),(5796,31924,80776,244321),(5014,5014,40756,162916),(5014,46,41446,165676),(3007,25606,31,179146),(1240,14074,9672,79141),(2015,26536,26536,132616),(248,248,4681,13996),(124,496,2511,7486),(341,31,9176,27496),(16,2752,16,13756),(1,1,1,59),(1,1,1,60),(1,1,1,61),(32,32,14416,28831),(32,16,14656,29311),(1,1,1,916),(1,1,1,931),(1,1,1,946),(750,864,1642,0),(1500,2212,5191,0),(1001,1398,3617,0),(863,1284,3175,0),(1484,2332,5194,0),(146,257,514,0),(57967,82810,91,611521),(8554,14287,37037,98281),(18109,36582,88270,226591),(14014,20293,52416,163801),(268,436,1144,0),(224,356,1158,0),(167,225,784,0),(216,387,1060,0),(524,555,2322,0),(364,432,1740,0),(1539,2141,7086,0),(585,795,2921,0),(226,332,1102,0),(291,416,1455,0),(1042,1139,5158,0),(756,922,2322,0),(270,405,1058,0),(271,396,986,0),(98,148,301,0),(299,454,1016,0),(318,1,424,0),(21330,28350,90,236161),(11700,23490,49950,150481),(10800,16020,47970,133921),(14130,20250,54810,172801),(9720,14580,35370,121681),(305,488,1842,0),(133,197,679,0),(444,676,2766,0),(95,204,519,0),(217,322,1133,0),(185,370,1015,0),(394,643,1654,0),(1492,2296,5611,0),(574,932,1988,0),(25632,36935,89,307140),(43343,56960,89,511395),(41474,62211,177199,525012),(36045,49039,129139,446336),(11392,16643,49039,149788),(11570,19669,43966,157353),(12816,12816,50285,175509),(1136,1558,5850,0),(636,848,3286,0),(361,450,1854,0),(106,212,583,0),(189,265,443,0),(372,753,1339,0),(131,194,516,0),(484,737,1738,0),(327,527,1108,0),(27104,38720,88,344521),(9680,18128,88,133849),(16896,24376,69256,224929),(6512,9240,22528,86329),(10384,15224,41888,144145),(3784,3080,14960,55441),(220,364,1122,0),(132,264,785,0),(131,87,1,0),(368,263,210,0),(513,407,298,0),(579,513,386,0),(397,433,397,0),(1507,1677,533,0),(597,792,383,0),(594,907,544,0),(545,1417,925,0),(70,240,133,0),(113,529,204,0),(108,795,265,0),(20520,18900,90,223201),(35730,37530,5310,407521),(52470,62010,44910,637201),(42030,50310,35010,518401),(15030,17910,14400,177841),(93510,117990,68220,1133281),(33480,45990,31770,424081),(92970,135810,73530,1169281),(54810,87030,38610,710641),(90540,152190,56250,1159201),(59580,144720,53010,822241),(90720,281610,201690,1406161),(5850,46710,19170,116641),(19080,120870,60930,327025),(13050,90,40410,201761),(20794,29822,74,327969),(9102,31672,26788,178289),(4958,27972,26344,118401),(3552,11766,14726,71153),(1102,3306,1102,26145),(7598,26042,7598,182033),(5336,26970,3654,136065),(17516,86362,32074,425105),(7888,19662,53418,213985),(5626,58,27898,139297),(126,630,42,4849),(3486,18858,3486,131841),(2604,20538,2310,104257),(672,4830,3234,25649),(546,546,5082,20225),(546,546,5166,20561),(546,42,5250,20897),(130,1690,26,11761),(780,11882,11882,71233),(390,390,12506,37489),(390,26,12714,38113),(1,1,1,105),(1,1,1,106),(531,793,2379,0),(65,98,292,0),(508,762,2105,0),(62,79,181,0),(135,207,478,0),(46,106,155,0),(24300,32400,90,267841),(9090,11790,39780,105121),(26190,37620,104850,309601),(14490,21330,73620,182881),(21420,32130,96660,268561),(14040,9180,57420,172801),(350,486,2034,0),(125,256,728,0),(304,496,1959,0),(200,378,1196,0),(141,228,770,0),(106,1,636,0),(793,1095,3815,0),(690,1229,2814,0),(1120,1820,5066,0),(653,1019,2246,0),(14062,19847,89,167944),(42987,57316,188235,534090),(48861,52154,183340,590071),(7743,13528,50107,110450),(24831,41830,124600,340426),(38448,30527,164561,508369),(17355,11926,77341,234516),(9612,10591,37469,131632),(223,371,1253,0),(212,1,1272,0),(132,201,669,0),(327,332,1614,0),(91,1,394,0),(88,1,488,0),(457,534,1144,0),(236,467,987,0),(686,1029,2814,0),(152,241,655,0),(310,506,1085,0),(197,353,659,0),(62,160,217,0),(10120,15312,42680,136225),(12320,18480,67144,177409),(13376,13376,57376,182161),(10208,5456,41536,142561),(313,485,1737,0),(246,428,1294,0),(106,1,583,0),(1354,2031,4704,0),(1566,1847,5170,0),(162,267,507,0),(122,147,375,0),(205,276,859,0),(279,400,884,0),(2080,2590,6866,0),(1022,1606,3951,0),(248,352,799,0),(490,643,2222,0),(1378,954,1,0),(2963,3029,1992,0),(839,1119,944,0),(3187,3643,2052,0),(4826,5624,2049,0),(2225,3028,1818,0),(980,1540,654,0),(5508,9108,3457,0),(1244,2737,1526,0),(3220,8892,5635,0),(1919,7620,3810,0),(2068,10145,4136,0),(585,4618,1560,0),(73870,77697,89,918392),(95052,110894,89,1240661),(95052,118815,89,1284538),(76896,91670,89,1034893),(59986,72713,26700,773144),(90157,111428,72980,1189219),(52599,80990,122286,768605),(175686,237808,132788,2333047),(179780,252404,108580,2426853),(178712,274476,138306,2435931),(273675,448293,159043,3799144),(268869,480422,200339,3759806),(171681,366769,185832,2522172),(32485,84283,33375,487187),(177555,593719,424085,2965481),(111072,459418,337488,1945855),(4176,18144,22248,102902),(25776,54432,94320,519079),(22536,72,73512,440760),(1540,4730,55,42263),(2255,8470,15785,67474),(13695,53350,13695,373202),(44330,210430,56540,1209993),(5775,2860,53350,171242),(1045,10450,6600,32811),(2128,12312,38,98329),(798,5852,5586,40818),(1862,12312,12312,86038),(1,1,1,56),(1,1,1,264),(1,1,1,268),(1,1,1,273),(1,1,1,277),(610,760,2440,0),(1365,1950,6082,0),(755,1189,3341,0),(377,603,1696,0),(753,1266,3125,0),(21004,27501,89,245107),(42987,57316,202564,534090),(14596,23051,94073,192152),(26611,22962,106889,332861),(22250,15041,96921,295036),(390,614,2340,0),(566,798,3223,0),(24,1,162,0),(190,327,1175,0),(155,337,877,0),(40,1,248,0),(340,580,2594,0),(593,880,2217,0),(355,568,1774,0),(350,556,1527,0),(246,443,935,0),(1060,1484,4664,0),(731,1241,3145,0),(530,848,2385,0),(504,941,2290,0),(242,464,948,0),(228,241,861,0),(433,444,1264,0),(165,212,645,0),(125,178,474,0),(1701,1724,4958,0),(240,407,1033,0),(535,752,2050,0),(510,759,2001,0),(721,810,3248,0),(329,415,1086,0),(307,414,1292,0),(572,427,1,0),(386,431,412,0),(908,1122,1100,0),(296,373,158,0),(1030,1482,634,0),(1388,3390,908,0),(379,1469,758,0),(356,2609,721,0),(154,1175,481,0),(3344,3872,88,45937),(15488,19360,88,220969),(12496,18304,88,190081),(13904,26752,88,235225),(36520,48136,9152,520345),(51304,74624,51832,769033),(46816,76560,36872,709633),(221320,551584,201960,3530737),(80344,243408,79992,1301257),(16632,53064,41448,289873),(41160,141260,46200,858169),(1,3,3,22),(910,3640,3430,20269),(104,416,52,3457),(7072,27196,7072,217297),(884,4732,6188,32887),(1,1,1,71),(1,1,1,73),(1,1,1,74),(1,1,1,76),(1,1,1,77),(826,1134,3088,0),(469,753,1831,0),(274,415,1215,0),(2120,2756,8586,0),(235,358,1250,0),(619,1059,3222,0),(636,954,2862,0),(543,534,1752,0),(385,381,1121,0),(264,306,1031,0),(1454,1418,4278,0),(233,400,998,0),(836,974,3195,0),(382,481,2021,0),(117,193,509,0),(369,480,1557,0),(1945,2539,2644,0),(1701,2129,1784,0),(5646,8108,3572,0),(1000,1541,651,0),(3816,6996,2438,0),(2121,4937,1715,0),(3309,10341,6618,0),(639,2532,1262,0),(1019,6341,2091,0),(37062,59247,87,616570),(90828,136242,87,1487701),(72210,115449,84738,1185202),(134328,219675,136503,2168737),(174522,384540,124932,2892751),(227505,609522,184353,3849838),(181395,549927,210540,3096070),(1,3,2,26),(4080,10404,72420,144895),(19992,68,78880,472987),(4410,17738,49,159373),(1,1,1,45),(1,1,1,115),(1,1,1,116),(1445,1811,7620,0),(946,1010,4094,0),(1354,1514,5192,0),(416,537,1626,0),(186,192,814,0),(403,489,1440,0),(748,874,2941,0),(550,612,2038,0),(365,457,1442,0),(1578,1754,6826,0),(1729,1992,6473,0),(840,1032,3140,0),(689,583,1,0),(526,700,536,0),(762,1104,312,0),(1395,2021,933,0),(1985,3363,1168,0),(1050,2649,732,0),(182,626,407,0),(467,2074,1037,0),(227,1108,559,0),(29498,42226,86,496221),(14534,22532,86,252841),(20038,30874,86,350021),(50138,77486,8686,843661),(17286,28036,16512,300141),(34056,61404,25284,593401),(65102,154542,40162,1148101),(65446,181460,95804,1213461),(104748,161164,302892,1945321),(538,578,2409,0),(736,796,2811,0),(476,545,1722,0),(342,321,1472,0),(1317,1479,4888,0),(616,698,2394,0),(313,313,1573,0),(930,832,1,0),(787,914,100,0),(1289,1545,238,0),(692,924,340,0),(408,962,377,0),(1788,5397,1560,0),(2980,10188,6435,0),(46750,76585,85,872866),(45560,81430,85,878221),(70975,124780,48110,1324471),(175610,329800,168470,3273691),(63920,135150,64770,1203091),(188785,460955,162095,3543226),(214285,643110,192695,4050166),(256,64,448,5230),(1,1,1,64),(1,1,1,65),(1,1,1,66),(315,458,2155,0),(78,117,452,0),(456,461,1852,0),(524,575,1,0),(674,1100,1704,0),(1378,1802,1,0),(244,436,52,0),(577,1487,276,0),(978,1212,1,0),(239,432,1,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xe00110012001400000000000000000000000000000000000f0011001300150016000000000000000000000000000f00100012001400150017001900000000000000000000000f001100130014001600180019001b0000000000000000001000120013001500170018001a001c001d00000000000f001100120014001600170019001b001c001e00200000001000110013001500160018001a001b001d001f00200022001000120014001500170019001a001c001e001f002100230024,0x0,0⟩,
  ⟨[3],0x1a,0x0,0⟩,
  ⟨[4],0x3450308028a024c020e01d001920154011600d8009b005e0021,0xc4000140000000003000000000000000000000000000000000000000000000,0⟩,
  ⟨[27,4],0xe,0x140,2⟩,
  ⟨[28,4],0xd,0x0,2⟩,
  ⟨[29,4],0xd,0x0,2⟩,
  ⟨[30,4],0xd,0x0,2⟩,
  ⟨[31,4],0xc,0x0,2⟩,
  ⟨[32,4],0xc,0x0,2⟩,
  ⟨[33,4],0xc,0x0,2⟩,
  ⟨[34,4],0xb,0x0,2⟩,
  ⟨[5],0x18841846180817ca0000000000000000000000000000000017851747170916cb164d000000000000000000000000160415c61588154a150c14ce145100000000000000000000140513c71389130b128d120f11921115000000000000000010c61088104a0fcc0f4e0ed00e530dd60d58000000000d030cc70c890c0b0b8d0b0f0a910a1409970919089c00000844080807ca074c06ce065005d2055504d8045a03dd035f030602ca028c024e021001d201940156011900db009e00600022,0x34000cf00338005d0033400890033000560004800110832c0089001b0006c00044001100048001104328007c001b0006c00094901100094b01100094d01100094f0110009510c9001f000560015800251c04400252404400252c04400253404400253c044002544320007c00158001100094301100094501100094701100094901100094b01100094d01100094f0110009510c70022000880004400250404400250c04400251404400251c04400252404400252c04400253404400253c0440025443180005000140000000000000000000000000000000000000000003140,0⟩,
  ⟨[22,5],0x20401c60188014a010c00ce00900012,0x4000140005000140005000140005000011,11⟩,
  ⟨[22,22,5],0x8,0x0,12⟩,
  ⟨[23,22,5],0x8,0x0,12⟩,
  ⟨[24,22,5],0x8,0x0,12⟩]
def gateData1 : Array RowGate := #[
  ⟨[25,22,5],0x7,0x0,12⟩,
  ⟨[26,22,5],0x7,0x0,12⟩,
  ⟨[23,5],0x1c401860148010a00cc008e00500012,0x100005000140005000140005000140,11⟩,
  ⟨[23,23,5],0x8,0x0,18⟩,
  ⟨[24,23,5],0x7,0x0,18⟩,
  ⟨[25,23,5],0x7,0x0,18⟩,
  ⟨[26,23,5],0x7,0x0,18⟩,
  ⟨[24,5],0x1850147010900cb008d004f0011,0x140005000140005000140,11⟩,
  ⟨[24,24,5],0x7,0x0,23⟩,
  ⟨[25,24,5],0x7,0x0,23⟩,
  ⟨[25,5],0x1850147010900cb008d004f0011,0x140005000140005000140,11⟩,
  ⟨[25,25,5],0x7,0x0,26⟩,
  ⟨[26,5],0xe,0x140,11⟩,
  ⟨[27,5],0xd,0x0,11⟩,
  ⟨[28,5],0xd,0x0,11⟩,
  ⟨[29,5],0xd,0x0,11⟩]
def gateData2 : Array RowGate := #[
  ⟨[30,5],0xc,0x0,11⟩,
  ⟨[31,5],0xc,0x0,11⟩,
  ⟨[32,5],0xc,0x0,11⟩,
  ⟨[33,5],0xb,0x0,11⟩,
  ⟨[6],0x1d861d491d0c1cce000000000000000000000000000000001c881c4b1c0d1bcf1b510000000000000000000000001b051aca1a8c1a4e19d01912185400000000000000000000180917cb178d174f16d11653159514d70000000000000000148a144c13cf13511293121411961118101a000000000fc60f8b0f4d0f100e920dd40d160c970bd90b1b0a9c00000a490a0c09cf095208d308150757069805da051c045d039f034a030c02ce0252021401d601970159011b00dc009e005f0021,0x3b000eb003a80052003a400e80039c00520014800e64039400e40038c00e20014800113405800120c044f0160004850114438400e0001b4006d00174001128048001130058001204044e0160004830114037c00de001b400dd381b400dc4004800db0c044701200044901200044b01200044d0160004810113c36990d90036000560015800120004420120004440d74c048001118359501200044801200044a0d560048001130351a01200044e0d300348005600158002538044002540048001104095201200044302550048001114095601200044702560048001124095a01200044b02570048001134095e0d1000980005000140000300000000000000000000000000000000000000000,0⟩,
  ⟨[18,6],0xf020e840000000000000000000000000000000000000e020d840cc60bc800000000000000000000000000000b430ac50a46098808c9078b00000000000000000742070406c60688064a060c058e04d004120000000003c103860348030a02cc028d024f01d2011200930015,0x15c00580015c203d000cc103d000cc3047000f42033140f80047040f440331c068001308068001310070001a08088001c04068402200070301a180c8002204070501a203d4a0430010c004300080001f0007c0021003d0d021003cce0f23c08400f1403c11004003bc00ee0001400050001400050001400ed3c014000130000e00000000a000000006,36⟩,
  ⟨[18,18,6],0x10400c60088004a000c,0xc00f7003d80000000000,37⟩,
  ⟨[18,18,18,6],0x5,0x40,38⟩,
  ⟨[19,18,18,6],0x5,0x40,38⟩,
  ⟨[20,18,18,6],0x5,0x40,38⟩,
  ⟨[21,18,18,6],0x5,0x40,38⟩,
  ⟨[19,18,6],0x10400c60088004a000c,0x3e800f9003e00000000000,37⟩,
  ⟨[19,19,18,6],0x5,0x40,43⟩,
  ⟨[20,19,18,6],0x5,0x40,43⟩,
  ⟨[21,19,18,6],0x5,0x40,43⟩,
  ⟨[20,18,6],0x10400c60088004a000c,0x3f400fc003ec0000000000,37⟩]
def gateData3 : Array RowGate := #[
  ⟨[20,20,18,6],0x5,0x40,47⟩,
  ⟨[21,18,6],0x9,0x0,37⟩,
  ⟨[22,18,6],0x9,0x0,37⟩,
  ⟨[23,18,6],0x9,0x0,37⟩,
  ⟨[24,18,6],0x8,0x0,37⟩,
  ⟨[25,18,6],0x8,0x0,37⟩,
  ⟨[26,18,6],0x8,0x0,37⟩,
  ⟨[27,18,6],0x8,0x0,37⟩,
  ⟨[19,6],0xec300000000000000000000000000000000000000000e430dc50d0700000000000000000000000000000c830c040b860ac80a09090a000000000000000008c20844080607c8074a06cc064e0550045200000000040103c303860349030b02cc024f01d2011400930015,0x7d0022c108a08114003e04114003e0c19c0045080f8501c00434202200070102200070303200088201c140c8002210070703a000c8202218070904400110010c0c42c010a0008401092408401082c0840107340e4010634414e1043c0e401033c40901014401000040009801000001400050001400ff2801400fe3c014000138001000100000d000000009,36⟩,
  ⟨[19,19,6],0x10400c60088004a000c,0x43c008c004380000000000,56⟩,
  ⟨[19,19,19,6],0x5,0x40,57⟩,
  ⟨[20,19,19,6],0x5,0x40,57⟩,
  ⟨[20,19,6],0xc500870049000b,0x111004400000000000,56⟩,
  ⟨[20,20,19,6],0x4,0x40,60⟩,
  ⟨[21,19,6],0x9,0x0,56⟩,
  ⟨[22,19,6],0x9,0x0,56⟩]
def gateData4 : Array RowGate := #[
  ⟨[23,19,6],0x8,0x0,56⟩,
  ⟨[24,19,6],0x8,0x0,56⟩,
  ⟨[25,19,6],0x8,0x0,56⟩,
  ⟨[26,19,6],0x8,0x0,56⟩,
  ⟨[27,19,6],0x7,0x0,56⟩,
  ⟨[20,6],0xa44098600000000000000000000000000000000094208c408460749064a00000000000000000000060205c405860548050a04cc040e0350000000000000030102c302860248020a01cc018f015000910013,0x14c005e081680053081784032000e80032040e800320c0cc003a040c85022200cc003a0c0c87116241640017001f80021000e4003900130011530450d04c0044ce1123c010000400014000500014000500014000500014000138000f00000000c,36⟩,
  ⟨[20,20,6],0xc400860048000a,0x30045c0000000000,69⟩,
  ⟨[20,20,20,6],0x4,0x40,70⟩,
  ⟨[21,20,6],0x9,0x0,69⟩,
  ⟨[22,20,6],0x8,0x0,69⟩,
  ⟨[23,20,6],0x8,0x0,69⟩,
  ⟨[24,20,6],0x8,0x0,69⟩,
  ⟨[25,20,6],0x8,0x0,69⟩,
  ⟨[26,20,6],0x7,0x0,69⟩,
  ⟨[21,6],0x20401c60188014a010c00ce00900012,0x400014000500014000500014000500000e,36⟩,
  ⟨[21,21,6],0x8,0x0,78⟩]
def gateData5 : Array RowGate := #[
  ⟨[22,21,6],0x8,0x0,78⟩,
  ⟨[23,21,6],0x8,0x0,78⟩,
  ⟨[24,21,6],0x8,0x0,78⟩,
  ⟨[25,21,6],0x7,0x0,78⟩,
  ⟨[26,21,6],0x7,0x0,78⟩,
  ⟨[22,6],0x20401c60188014a010c00ce00900012,0x4000140005000140005000140005000010,36⟩,
  ⟨[22,22,6],0x8,0x0,85⟩,
  ⟨[23,22,6],0x8,0x0,85⟩,
  ⟨[24,22,6],0x7,0x0,85⟩,
  ⟨[25,22,6],0x7,0x0,85⟩,
  ⟨[26,22,6],0x7,0x0,85⟩,
  ⟨[23,6],0x1850147010900cb008d004f0011,0x140005000140005000140,36⟩,
  ⟨[23,23,6],0x7,0x0,91⟩,
  ⟨[24,23,6],0x7,0x0,91⟩,
  ⟨[25,23,6],0x7,0x0,91⟩,
  ⟨[24,6],0x1c501870149010b00cd008f0011,0x5000140005000140000002342,36⟩]
def gateData6 : Array RowGate := #[
  ⟨[24,24,6],0x7,0x0,95⟩,
  ⟨[25,24,6],0x7,0x0,95⟩,
  ⟨[25,6],0x146010800ca008c004e0010,0x4000140005000140,36⟩,
  ⟨[25,25,6],0x6,0x0,98⟩,
  ⟨[26,6],0xd,0x0,36⟩,
  ⟨[27,6],0xd,0x0,36⟩,
  ⟨[28,6],0xd,0x0,36⟩,
  ⟨[29,6],0xc,0x0,36⟩,
  ⟨[30,6],0xc,0x0,36⟩,
  ⟨[31,6],0xc,0x0,36⟩,
  ⟨[32,6],0xb,0x0,36⟩,
  ⟨[33,6],0xb,0x0,36⟩,
  ⟨[7],0x1fc61f881f4a1f0d000000000000000000000000000000001ec71e891e4b1e0e1dcf0000000000000000000000001d851d481d0b1ccd1c4f1b921ad4000000000000000000001a871a4a1a0c198e19111893179516d600000000000000001689164b160d159015121414135612971199000000001144110a10cc108f10120f530e950dd70d180c5a0b9c00000b480b0b0ace0a5109d209540896079806d9061b051d045e040903cd035002d10253021501970159011a00dc009d005f0021,0x13f004f8013d001a0013c004ec013a0013c0048004e401380024401370013c01363813c013540049104f0005890124c4d0013300240005f004c8d052004c5004f00048d0140005840123c4c14014000586012444bc012e004b4008e004b0f052004ad10160023c6012244a9301600048b12954050001604048d0140005830123c4a1812700498012500174008e00044e01600048301140058001214045201600048701150058001224045601600048b01160058001234045a1240048c005d0017401224017400112c048001134058001204044f0160004830114448570160004850114c05800121c04550160004890115c481c01600048b0116447c011e00014011d1c014011c4001400002000000000046c711a000000119000000000004600,0⟩,
  ⟨[16,7],0xf4400000000000000000000000000000000000000000ec20e850dc6000000000000000000000000000000000d820d440d060c470b890000000000000000000000000b420ac40a860a4909ca094c088e00000000000000000843080507c70789074c06ce064f05d2049300000442040403c60388034b02ce028f01d1015300d500550016,0x152000f80151045400045000f820471453c014e00534003200088101c100c800220c07060440005c000e04124001f00084014c24084014b2c0e4014a30524d02b001800030000d0002400090014834080014738080000a4005c000e04034600b3002921460051400260051001430002401423050400000050090004001400002c00000001c0000000080000,108⟩,
  ⟨[16,16,7],0x1830145010800ca008d004d000e,0x55800030055401540054c0004000000,109⟩,
  ⟨[16,16,16,7],0xc400460008,0x18000180008100040,110⟩]
def gateData7 : Array RowGate := #[
  ⟨[16,16,16,16,7],0x3,0x40,111⟩,
  ⟨[17,16,16,16,7],0x3,0x40,111⟩,
  ⟨[17,16,16,7],0x6,0x40,110⟩,
  ⟨[18,16,16,7],0x6,0x40,110⟩,
  ⟨[19,16,16,7],0x6,0x40,110⟩,
  ⟨[20,16,16,7],0x6,0x40,110⟩,
  ⟨[21,16,16,7],0x5,0x40,110⟩,
  ⟨[22,16,16,7],0x5,0x40,110⟩,
  ⟨[17,16,7],0x143010500c70089004b000d,0x40000c0003000100000000000,109⟩,
  ⟨[17,17,16,7],0x6,0x40,120⟩,
  ⟨[18,17,16,7],0x6,0x40,120⟩,
  ⟨[19,17,16,7],0x6,0x40,120⟩,
  ⟨[20,17,16,7],0x5,0x40,120⟩,
  ⟨[21,17,16,7],0x5,0x40,120⟩,
  ⟨[22,17,16,7],0x5,0x40,120⟩,
  ⟨[18,16,7],0x1830145010700c9004b000d,0x1000030000c0004000000000140000,109⟩]
def gateData8 : Array RowGate := #[
  ⟨[18,18,16,7],0x6,0x40,127⟩,
  ⟨[19,18,16,7],0x5,0x40,127⟩,
  ⟨[20,18,16,7],0x5,0x40,127⟩,
  ⟨[21,18,16,7],0x5,0x40,127⟩,
  ⟨[19,16,7],0x10400c60088004a000c,0xc0003000100000000000,109⟩,
  ⟨[19,19,16,7],0x5,0x40,132⟩,
  ⟨[20,19,16,7],0x5,0x40,132⟩,
  ⟨[21,19,16,7],0x5,0x40,132⟩,
  ⟨[20,16,7],0x10400c60088004a000c,0xc0003000100000000000,109⟩,
  ⟨[20,20,16,7],0x5,0x40,136⟩,
  ⟨[21,20,16,7],0x5,0x40,136⟩,
  ⟨[21,16,7],0xa,0x0,109⟩,
  ⟨[22,16,7],0x9,0x0,109⟩,
  ⟨[23,16,7],0x9,0x0,109⟩,
  ⟨[24,16,7],0x9,0x0,109⟩,
  ⟨[25,16,7],0x8,0x0,109⟩]
def gateData9 : Array RowGate := #[
  ⟨[26,16,7],0x8,0x0,109⟩,
  ⟨[27,16,7],0x8,0x0,109⟩,
  ⟨[17,7],0xe810e030d840000000000000000000000000000000000000d430d050c460b880000000000000000000000000b410ac30a45098708c807ca070d000000000000000006c20644060605c8058a054c04ce045003d20000000003810345030702ca028c024d020f0191011300930015,0x57c005300178205a0014c215e001bc0033000e81032100cc003a0c0c860590004c00170404c00170c0680013041b8401a0004c30171c070001a0404c515d24130015c2c56cc031000c4001e0c0d000240008000200007c015a3407c01593c07c000b4001001580009800050055c000500014000500000e00000000a000000006000000001,108⟩,
  ⟨[17,17,7],0x143010500c70089004b000d,0x30058401600000c0000000000,146⟩,
  ⟨[17,17,17,7],0x6,0x40,147⟩,
  ⟨[18,17,17,7],0x6,0x40,147⟩,
  ⟨[19,17,17,7],0x5,0x40,147⟩,
  ⟨[20,17,17,7],0x5,0x40,147⟩,
  ⟨[21,17,17,7],0x5,0x40,147⟩,
  ⟨[18,17,7],0x10400c60088004a000c,0xc00030000c0000000000,146⟩,
  ⟨[18,18,17,7],0x5,0x40,153⟩,
  ⟨[19,18,17,7],0x5,0x40,153⟩,
  ⟨[20,18,17,7],0x5,0x40,153⟩,
  ⟨[21,18,17,7],0x5,0x40,153⟩,
  ⟨[19,17,7],0x10400c60088004a000c,0x58c01620000c0000000000,146⟩,
  ⟨[19,19,17,7],0x5,0x40,158⟩]
def gateData10 : Array RowGate := #[
  ⟨[20,19,17,7],0x5,0x40,158⟩,
  ⟨[21,19,17,7],0x5,0x40,158⟩,
  ⟨[20,17,7],0x10400c60088004a000c,0x59401640000c0000000000,146⟩,
  ⟨[20,20,17,7],0x5,0x40,162⟩,
  ⟨[21,17,7],0x9,0x0,146⟩,
  ⟨[22,17,7],0x9,0x0,146⟩,
  ⟨[23,17,7],0x9,0x0,146⟩,
  ⟨[24,17,7],0x8,0x0,146⟩,
  ⟨[25,17,7],0x8,0x0,146⟩,
  ⟨[26,17,7],0x8,0x0,146⟩,
  ⟨[27,17,7],0x8,0x0,146⟩,
  ⟨[18,7],0xfc10f430000000000000000000000000000000000000f010e830dc50d0700000000000000000000000000000c820c040b460a8809c908cb0000000000000000084207840746070806ca064c05ce051004120000000003c103830346030902cb028d024e01d1011400930015,0x57001600057045c8003d000cc2047000f410331011c003d0c0cc601a0004c101a0004c301c00068101314070001a0c04c702200070201a14088001c1006871712810c00310410c0031085c0316f005b8001f0007c016d2c07c016c34084016b385a8f021005a4f1684059d10040001000260001400090001400050001401662c00000012c000d000000009000000005,108⟩,
  ⟨[18,18,7],0x10400c60088004a000c,0xc0174005cc0000000000,171⟩,
  ⟨[18,18,18,7],0x5,0x40,172⟩,
  ⟨[19,18,18,7],0x5,0x40,172⟩,
  ⟨[20,18,18,7],0x5,0x40,172⟩]
def gateData11 : Array RowGate := #[
  ⟨[21,18,18,7],0x5,0x40,172⟩,
  ⟨[19,18,7],0x10400c60088004a000c,0x5d8008c005d40000000000,171⟩,
  ⟨[19,19,18,7],0x5,0x40,177⟩,
  ⟨[20,19,18,7],0x5,0x40,177⟩,
  ⟨[20,18,7],0xc500870049000b,0x178005dc0000000000,171⟩,
  ⟨[20,20,18,7],0x4,0x40,180⟩,
  ⟨[21,18,7],0x9,0x0,171⟩,
  ⟨[22,18,7],0x9,0x0,171⟩,
  ⟨[23,18,7],0x8,0x0,171⟩,
  ⟨[24,18,7],0x8,0x0,171⟩,
  ⟨[25,18,7],0x8,0x0,171⟩,
  ⟨[26,18,7],0x8,0x0,171⟩,
  ⟨[27,18,7],0x7,0x0,171⟩,
  ⟨[19,7],0xc040b4600000000000000000000000000000b010a830a0509470889078a0000000000000000074106c3068506470609058b050d044f0351000000000000030202c602880249020b01cd018f011100920014,0x45000f8206700114103e10070001c00184102200070203200088101c100c800220c070603a000c810221407080440011001800812400490007c0021005fca021005f8c039005f4d17c380e4017b385e8f17940010002600014000500014000500014000500000f00000000c000000008,108⟩,
  ⟨[19,19,7],0x10300c500870049000b,0xc0003006040000000000,189⟩,
  ⟨[19,19,19,7],0x5,0x40,190⟩]
def gateData12 : Array RowGate := #[
  ⟨[20,19,19,7],0x4,0x40,190⟩,
  ⟨[20,19,7],0xc400860048000a,0x3002480000000000,189⟩,
  ⟨[20,20,19,7],0x4,0x40,193⟩,
  ⟨[21,19,7],0x9,0x0,189⟩,
  ⟨[22,19,7],0x8,0x0,189⟩,
  ⟨[23,19,7],0x8,0x0,189⟩,
  ⟨[24,19,7],0x8,0x0,189⟩,
  ⟨[25,19,7],0x8,0x0,189⟩,
  ⟨[26,19,7],0x7,0x0,189⟩,
  ⟨[20,7],0x2c202840246020801ca018c014e00900012,0x400000000400010000500014000500014000134000e00000000b,108⟩,
  ⟨[20,20,7],0x9,0x0,201⟩,
  ⟨[21,20,7],0x8,0x0,201⟩,
  ⟨[22,20,7],0x8,0x0,201⟩,
  ⟨[23,20,7],0x8,0x0,201⟩,
  ⟨[24,20,7],0x8,0x0,201⟩,
  ⟨[25,20,7],0x7,0x0,201⟩]
def gateData13 : Array RowGate := #[
  ⟨[26,20,7],0x7,0x0,201⟩,
  ⟨[21,7],0x244020601c8018a014c010e00900012,0x10000500014000500014000500004f00000000d,108⟩,
  ⟨[21,21,7],0x8,0x0,209⟩,
  ⟨[22,21,7],0x8,0x0,209⟩,
  ⟨[23,21,7],0x8,0x0,209⟩,
  ⟨[24,21,7],0x7,0x0,209⟩,
  ⟨[25,21,7],0x7,0x0,209⟩,
  ⟨[26,21,7],0x7,0x0,209⟩,
  ⟨[22,7],0x20301c501870149010b00cd008f0011,0x400014000500014000500000f,108⟩,
  ⟨[22,22,7],0x8,0x0,216⟩,
  ⟨[23,22,7],0x7,0x0,216⟩,
  ⟨[24,22,7],0x7,0x0,216⟩,
  ⟨[25,22,7],0x7,0x0,216⟩,
  ⟨[23,7],0x1850147010900cb008d004f0011,0x100005000140005000140,108⟩,
  ⟨[23,23,7],0x7,0x0,221⟩,
  ⟨[24,23,7],0x7,0x0,221⟩]
def gateData14 : Array RowGate := #[
  ⟨[25,23,7],0x7,0x0,221⟩,
  ⟨[24,7],0x1850147010900cb008d004f0011,0x140005000140005000140,108⟩,
  ⟨[24,24,7],0x7,0x0,225⟩,
  ⟨[25,24,7],0x6,0x0,225⟩,
  ⟨[25,7],0xd,0x0,108⟩,
  ⟨[26,7],0xd,0x0,108⟩,
  ⟨[27,7],0xd,0x0,108⟩,
  ⟨[28,7],0xc,0x0,108⟩,
  ⟨[29,7],0xc,0x0,108⟩,
  ⟨[30,7],0xc,0x0,108⟩,
  ⟨[31,7],0xb,0x0,108⟩,
  ⟨[32,7],0xb,0x0,108⟩,
  ⟨[33,7],0xb,0x0,108⟩,
  ⟨[8],0x1f841f471f091ecb000000000000000000000000000000001e861e481e0a1dcc1d8e0000000000000000000000001d431d071cc91c8b1c4d1c0f1b92000000000000000000001b461b081aca1a8c1a0f1952189317d5000000000000000017871749170b16ce16511593149513971298000000001242120811ca114e109110120f540e960d980cd90bdb00000b870b490b0c0acf0a12095408d507d706d9061a051c041e03c8038b034e02d1025301d501960158011a00db009d005e0020,0x6b801ad006b001ab006a801a9006a00071001c001a70069801a5006900048000fc003f0068d11a20068401a00025000480067ce04800679019d44120007f3c059004800050901648670019b0024c005f0013c019a4013c0199446612048001fc90162c65d40100005030163465960100005050163c65571940064c00910017c01923417c01913c641004f00048d0140005840123c05000161804910140005880124c63d701400058a01254040001404058c0125c638018d00240005200148018c4062d105200048918a4c05800122c050001604048d1895805000160c048f1886005000161404910140005870124c61db01400058901254619d185006100005000140183380140000400000000140000000000000000000000000006080,0⟩,
  ⟨[14,8],0xf430000000000000000000000000000000000000f010ec30e850e47000000000000000000000000000000000e030dc50d870d490d0a000000000000000000000cc10c840c460c080b8a0b0c0a4e09900000000000000942090408c70889080b078d070f0651055304550000040203c40387034a030c028e025001920114009600560017,0x3e0071401c40070c0072000d800430010c00430008400400070801c1000ac0024007009024006fcb020006f8c1bd3408001bc386ecf038001c401ba000b8002e006e4a03b006e0c02e006dce03000030b1b64002c000a18030d1b548034000b08028800c3c6d001b30009801b2006c40000006c061af00000000020001000000000a000000005000000000,237⟩,
  ⟨[14,14,8],0x2810243020501c8018a010d008e004f0010,0x72800030000c01c90025401c80071cb00400718c000000000,238⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,14,14,8],0x10300c50048000a,0xf0001c2006000180008040040,239⟩,
  ⟨[14,14,14,14,8],0x430005,0x2c000080,240⟩,
  ⟨[14,14,14,14,14,8],0x2,0x40,241⟩,
  ⟨[15,14,14,14,8],0x4,0x40,240⟩,
  ⟨[16,14,14,14,8],0x4,0x40,240⟩,
  ⟨[17,14,14,14,8],0x4,0x40,240⟩,
  ⟨[18,14,14,14,8],0x4,0x40,240⟩,
  ⟨[15,14,14,8],0x10100c40047000a,0x640007000180008100040,239⟩,
  ⟨[15,15,14,14,8],0x4,0x80,247⟩,
  ⟨[16,15,14,14,8],0x4,0x80,247⟩,
  ⟨[17,15,14,14,8],0x4,0x80,247⟩,
  ⟨[18,15,14,14,8],0x4,0x80,247⟩,
  ⟨[16,14,14,8],0x14100c40047000a,0x370003c00070801c0006040040,239⟩,
  ⟨[16,16,14,14,8],0x4,0x80,252⟩,
  ⟨[17,16,14,14,8],0x4,0x80,252⟩,
  ⟨[18,16,14,14,8],0x4,0x80,252⟩]
def gateData16 : Array RowGate := #[
  ⟨[17,14,14,8],0xc400460009,0x64000f0401c00060c0040,239⟩,
  ⟨[17,17,14,14,8],0x4,0x80,256⟩,
  ⟨[18,14,14,8],0x7,0x40,239⟩,
  ⟨[19,14,14,8],0x7,0x40,239⟩,
  ⟨[20,14,14,8],0x6,0x40,239⟩,
  ⟨[21,14,14,8],0x6,0x40,239⟩,
  ⟨[22,14,14,8],0x6,0x40,239⟩,
  ⟨[23,14,14,8],0x6,0x40,239⟩,
  ⟨[15,14,8],0x242020401c70189010c008e004e0010,0x30000c00030000c00000025850040072cc000000000,238⟩,
  ⟨[15,15,14,8],0x14100c40047000a,0x190001c00060c01800080c0040,264⟩,
  ⟨[15,15,15,14,8],0x4,0x80,265⟩,
  ⟨[16,15,15,14,8],0x4,0x80,265⟩,
  ⟨[17,15,15,14,8],0x4,0x80,265⟩,
  ⟨[18,15,15,14,8],0x4,0x80,265⟩,
  ⟨[16,15,14,8],0x8400460009,0xf0001c1006000040,264⟩,
  ⟨[16,16,15,14,8],0x4,0x80,270⟩]
def gateData17 : Array RowGate := #[
  ⟨[17,16,15,14,8],0x4,0x80,270⟩,
  ⟨[17,15,14,8],0xc400460008,0x2f0001c0006080040,264⟩,
  ⟨[17,17,15,14,8],0x3,0x40,273⟩,
  ⟨[18,15,14,8],0x7,0x40,264⟩,
  ⟨[19,15,14,8],0x6,0x40,264⟩,
  ⟨[20,15,14,8],0x6,0x40,264⟩,
  ⟨[21,15,14,8],0x6,0x40,264⟩,
  ⟨[22,15,14,8],0x6,0x40,264⟩,
  ⟨[23,15,14,8],0x5,0x40,264⟩,
  ⟨[16,14,8],0x20101c401870149010b00cd004e000f,0xc00030073801cd0073000970000000001c0000,238⟩,
  ⟨[16,16,14,8],0xc400460009,0x7000180008140040,281⟩,
  ⟨[16,16,16,14,8],0x4,0x80,282⟩,
  ⟨[17,16,16,14,8],0x3,0x40,282⟩,
  ⟨[17,16,14,8],0xc400460008,0x3c00070c01c0006040040,281⟩,
  ⟨[17,17,16,14,8],0x3,0x40,285⟩,
  ⟨[18,16,14,8],0x6,0x40,281⟩]
def gateData18 : Array RowGate := #[
  ⟨[19,16,14,8],0x6,0x40,281⟩,
  ⟨[20,16,14,8],0x6,0x40,281⟩,
  ⟨[21,16,14,8],0x6,0x40,281⟩,
  ⟨[22,16,14,8],0x5,0x40,281⟩,
  ⟨[17,14,8],0x143010500c70089004b000d,0x4000100004000000000000000,238⟩,
  ⟨[17,17,14,8],0x6,0x40,292⟩,
  ⟨[18,17,14,8],0x6,0x40,292⟩,
  ⟨[19,17,14,8],0x6,0x40,292⟩,
  ⟨[20,17,14,8],0x6,0x40,292⟩,
  ⟨[21,17,14,8],0x5,0x40,292⟩,
  ⟨[22,17,14,8],0x5,0x40,292⟩,
  ⟨[18,14,8],0x143010500c70089004b000d,0x4000100004000100000000000,238⟩,
  ⟨[18,18,14,8],0x6,0x40,299⟩,
  ⟨[19,18,14,8],0x6,0x40,299⟩,
  ⟨[20,18,14,8],0x5,0x40,299⟩,
  ⟨[21,18,14,8],0x5,0x40,299⟩]
def gateData19 : Array RowGate := #[
  ⟨[22,18,14,8],0x5,0x40,299⟩,
  ⟨[19,14,8],0x10400c60088004a000c,0x100004000000000000000,238⟩,
  ⟨[19,19,14,8],0x5,0x40,305⟩,
  ⟨[20,19,14,8],0x5,0x40,305⟩,
  ⟨[21,19,14,8],0x5,0x40,305⟩,
  ⟨[20,14,8],0x10400c60088004a000c,0x100004000100000000000,238⟩,
  ⟨[20,20,14,8],0x5,0x40,309⟩,
  ⟨[21,20,14,8],0x5,0x40,309⟩,
  ⟨[21,14,8],0x10400c60088004a000c,0x100004000100000000000,238⟩,
  ⟨[21,21,14,8],0x5,0x40,312⟩,
  ⟨[22,14,8],0xa,0x0,238⟩,
  ⟨[23,14,8],0x9,0x0,238⟩,
  ⟨[24,14,8],0x9,0x0,238⟩,
  ⟨[25,14,8],0x9,0x0,238⟩,
  ⟨[26,14,8],0x8,0x0,238⟩,
  ⟨[27,14,8],0x8,0x0,238⟩]
def gateData20 : Array RowGate := #[
  ⟨[28,14,8],0x8,0x0,238⟩,
  ⟨[15,8],0xf4200000000000000000000000000000000000000000ec20e840e46000000000000000000000000000000000e010dc40d860d080cc90000000000000000000000000c820c440c070b890b0b0a8c09cf0000000000000000098309460908088a080c078e06d005d2049400000441040303c60388034a02cd024f01d10113009500550016,0x73000e801e20478401e00016c01df00778003900774704c0013400240077000200076c803600768a01f00764b01f00760d1d7380b8007000758002b00754903000750b02b0074cd02400748e00c3c034000b14028b00c44038000d0402c700a3403130040000c00260009800090002401d12c01401d02c00001cf0c00000001c000e000000009000000000,237⟩,
  ⟨[15,15,8],0x20101c301860148010a008d004d000f,0xc00030000c00030079000000078c4000000000,321⟩,
  ⟨[15,15,15,8],0xc400460009,0x1c0006080180008080040,322⟩,
  ⟨[15,15,15,15,8],0x4,0x80,323⟩,
  ⟨[16,15,15,15,8],0x4,0x80,323⟩,
  ⟨[17,15,15,15,8],0x4,0x80,323⟩,
  ⟨[16,15,15,8],0xc400460009,0x18000180008140040,322⟩,
  ⟨[16,16,15,15,8],0x4,0x80,327⟩,
  ⟨[17,16,15,15,8],0x3,0x40,327⟩,
  ⟨[17,15,15,8],0xc200450008,0xf0001c0006040040,322⟩,
  ⟨[17,17,15,15,8],0x3,0x80,330⟩,
  ⟨[18,15,15,8],0x6,0x40,322⟩,
  ⟨[19,15,15,8],0x6,0x40,322⟩,
  ⟨[20,15,15,8],0x6,0x40,322⟩,
  ⟨[21,15,15,8],0x6,0x40,322⟩]
def gateData21 : Array RowGate := #[
  ⟨[22,15,15,8],0x5,0x40,322⟩,
  ⟨[16,15,8],0x1c301850148010a00cd004d000e,0x30000c01e70079801e5000000000180000,321⟩,
  ⟨[16,16,15,8],0xc400460008,0x18000180008100040,337⟩,
  ⟨[16,16,16,15,8],0x3,0x40,338⟩,
  ⟨[17,16,16,15,8],0x3,0x40,338⟩,
  ⟨[17,16,15,8],0x6,0x40,337⟩,
  ⟨[18,16,15,8],0x6,0x40,337⟩,
  ⟨[19,16,15,8],0x6,0x40,337⟩,
  ⟨[20,16,15,8],0x6,0x40,337⟩,
  ⟨[21,16,15,8],0x5,0x40,337⟩,
  ⟨[22,16,15,8],0x5,0x40,337⟩,
  ⟨[17,15,8],0x143010500c70089004b000d,0x9000240003000100000000000,321⟩,
  ⟨[17,17,15,8],0x6,0x40,347⟩,
  ⟨[18,17,15,8],0x6,0x40,347⟩,
  ⟨[19,17,15,8],0x6,0x40,347⟩,
  ⟨[20,17,15,8],0x5,0x40,347⟩]
def gateData22 : Array RowGate := #[
  ⟨[21,17,15,8],0x5,0x40,347⟩,
  ⟨[22,17,15,8],0x5,0x40,347⟩,
  ⟨[18,15,8],0x1830145010700c9004b000d,0xc00030000c0004000000000140000,321⟩,
  ⟨[18,18,15,8],0x6,0x40,354⟩,
  ⟨[19,18,15,8],0x5,0x40,354⟩,
  ⟨[20,18,15,8],0x5,0x40,354⟩,
  ⟨[21,18,15,8],0x5,0x40,354⟩,
  ⟨[19,15,8],0x10400c60088004a000c,0x240003000100000000000,321⟩,
  ⟨[19,19,15,8],0x5,0x40,359⟩,
  ⟨[20,19,15,8],0x5,0x40,359⟩,
  ⟨[21,19,15,8],0x5,0x40,359⟩,
  ⟨[20,15,8],0x10400c60088004a000c,0xc0003000100000000000,321⟩,
  ⟨[20,20,15,8],0x5,0x40,363⟩,
  ⟨[21,20,15,8],0x5,0x40,363⟩,
  ⟨[21,15,8],0xa,0x0,321⟩,
  ⟨[22,15,8],0x9,0x0,321⟩]
def gateData23 : Array RowGate := #[
  ⟨[23,15,8],0x9,0x0,321⟩,
  ⟨[24,15,8],0x9,0x0,321⟩,
  ⟨[25,15,8],0x8,0x0,321⟩,
  ⟨[26,15,8],0x8,0x0,321⟩,
  ⟨[27,15,8],0x8,0x0,321⟩,
  ⟨[16,8],0xdc10d830d450000000000000000000000000000000000000d030cc50c870c480000000000000000000000000c010bc30b060a880a0a098b08cd000000000000000008820845080707c9074b068e05cf055104530000040103c303860348030a02cc024f0211015300d500540015,0x1fc007ec01fa007e401f8007dc006200110000e0005c000e087d8501f007d47049007d09021007cca039007c8b1f130078006000180002b0009001f02809001ef307b8d020007b4d1ec38080000a3c038000d1402cb00a4401000260009801eb0002401ea0000001e9147a0000000000a000440000000300000000040000,237⟩,
  ⟨[16,16,8],0x1c101840148010a00cc004c000d,0x30000c01ff007f801fd000000000140000,373⟩,
  ⟨[16,16,16,8],0xc300450007,0x70001800080c0040,374⟩,
  ⟨[16,16,16,16,8],0x3,0x40,375⟩,
  ⟨[17,16,16,8],0x6,0x40,374⟩,
  ⟨[18,16,16,8],0x6,0x40,374⟩,
  ⟨[19,16,16,8],0x6,0x40,374⟩,
  ⟨[20,16,16,8],0x5,0x40,374⟩,
  ⟨[21,16,16,8],0x5,0x40,374⟩,
  ⟨[22,16,16,8],0x5,0x40,374⟩,
  ⟨[17,16,8],0x143010500c70089004b000d,0x30000c0003000100000000000,373⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,17,16,8],0x6,0x40,383⟩,
  ⟨[18,17,16,8],0x6,0x40,383⟩,
  ⟨[19,17,16,8],0x5,0x40,383⟩,
  ⟨[20,17,16,8],0x5,0x40,383⟩,
  ⟨[21,17,16,8],0x5,0x40,383⟩,
  ⟨[18,16,8],0x10400c60088004a000c,0xc0003000100000000000,373⟩,
  ⟨[18,18,16,8],0x5,0x40,389⟩,
  ⟨[19,18,16,8],0x5,0x40,389⟩,
  ⟨[20,18,16,8],0x5,0x40,389⟩,
  ⟨[21,18,16,8],0x5,0x40,389⟩,
  ⟨[19,16,8],0x10400c60088004a000c,0xc0003000100000000000,373⟩,
  ⟨[19,19,16,8],0x5,0x40,394⟩,
  ⟨[20,19,16,8],0x5,0x40,394⟩,
  ⟨[21,19,16,8],0x5,0x40,394⟩,
  ⟨[20,16,8],0x10400c60088004a000c,0xc00030000c0000000000,373⟩,
  ⟨[20,20,16,8],0x5,0x40,398⟩]
def gateData25 : Array RowGate := #[
  ⟨[21,16,8],0x9,0x0,373⟩,
  ⟨[22,16,8],0x9,0x0,373⟩,
  ⟨[23,16,8],0x9,0x0,373⟩,
  ⟨[24,16,8],0x8,0x0,373⟩,
  ⟨[25,16,8],0x8,0x0,373⟩,
  ⟨[26,16,8],0x8,0x0,373⟩,
  ⟨[27,16,8],0x8,0x0,373⟩,
  ⟨[17,8],0xd020c440000000000000000000000000000000000000c020bc40b860b4700000000000000000000000000000b020a840a0609480889074c000000000000000006c206840646060805ca054c04ce04100392000000000341030402c60289024b020c01ce015100d200530015,0x828005a0014c105e0c82402080081c00980005c00130005c20130005c401a0004c20171806800131005c801c00068201318818a2052c0c4001e040d00034000d000340008002042c08002033407c020238804f01f0002cf004000240026000240200000140005000140000340000000240000000140000,237⟩,
  ⟨[17,17,8],0x142010400c60088004a000c,0x30000c020b0000c0000000000,407⟩,
  ⟨[17,17,17,8],0x6,0x40,408⟩,
  ⟨[18,17,17,8],0x5,0x40,408⟩,
  ⟨[19,17,17,8],0x5,0x40,408⟩,
  ⟨[20,17,17,8],0x5,0x40,408⟩,
  ⟨[21,17,17,8],0x5,0x40,408⟩,
  ⟨[18,17,8],0x10400c60088004a000c,0xc020c0000c0000000000,407⟩,
  ⟨[18,18,17,8],0x5,0x40,414⟩]
def gateData26 : Array RowGate := #[
  ⟨[19,18,17,8],0x5,0x40,414⟩,
  ⟨[20,18,17,8],0x5,0x40,414⟩,
  ⟨[21,18,17,8],0x5,0x40,414⟩,
  ⟨[19,17,8],0x10400c60088004a000c,0x83c020e008340000000000,407⟩,
  ⟨[19,19,17,8],0x5,0x40,419⟩,
  ⟨[20,19,17,8],0x5,0x40,419⟩,
  ⟨[20,17,8],0xc500870049000b,0x2100000c0000000000,407⟩,
  ⟨[20,20,17,8],0x4,0x40,422⟩,
  ⟨[21,17,8],0x9,0x0,407⟩,
  ⟨[22,17,8],0x9,0x0,407⟩,
  ⟨[23,17,8],0x8,0x0,407⟩,
  ⟨[24,17,8],0x8,0x0,407⟩,
  ⟨[25,17,8],0x8,0x0,407⟩,
  ⟨[26,17,8],0x8,0x0,407⟩,
  ⟨[27,17,8],0x7,0x0,407⟩,
  ⟨[18,8],0xdc10d4300000000000000000000000000000000000000000cc30c850bc600000000000000000000000000000b420a840a0509080809074a0000000000000000070106830645060705c9058b050d044f03910000000000000343030602c8028a024c020e0190011300920014,0x690015c00690886c021a088640047000f420331404c005b04068001308860301a0004c401c0006820131885c702200070101a1004c802200070301a180c40043000c41036000d80020000d8001f00858c02100854d2143808402133c849000400098002600024000500024000500844f00100000c000000008000000004,237⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,18,8],0x10400c60088004a000c,0xc021d008700000000000,431⟩,
  ⟨[18,18,18,8],0x5,0x40,432⟩,
  ⟨[19,18,18,8],0x5,0x40,432⟩,
  ⟨[20,18,18,8],0x5,0x40,432⟩,
  ⟨[19,18,8],0x10300c500870049000b,0xc0003008780000000000,431⟩,
  ⟨[19,19,18,8],0x5,0x40,436⟩,
  ⟨[20,19,18,8],0x4,0x40,436⟩,
  ⟨[20,18,8],0xc400860048000a,0x30087c0000000000,431⟩,
  ⟨[20,20,18,8],0x4,0x40,439⟩,
  ⟨[21,18,8],0x9,0x0,431⟩,
  ⟨[22,18,8],0x8,0x0,431⟩,
  ⟨[23,18,8],0x8,0x0,431⟩,
  ⟨[24,18,8],0x8,0x0,431⟩,
  ⟨[25,18,8],0x8,0x0,431⟩,
  ⟨[26,18,8],0x7,0x0,431⟩,
  ⟨[19,8],0xa050000000000000000000000000000000009c2094408860788068a00000000000000000000064205c405860548050a048c040e0350000000000000030102c302850247020901cb018e011000910013,0x45000f8306100088006104088001c0c190503200088201c14894703200088401c1c890904400038006304124001f0012400210088cb02100888d03900884e2203c010000400010000500014000500014000500000e00000000b000000007,237⟩]
def gateData28 : Array RowGate := #[
  ⟨[19,19,8],0xc400860048000a,0x30000c0000000000,447⟩,
  ⟨[19,19,19,8],0x4,0x40,448⟩,
  ⟨[20,19,19,8],0x4,0x40,448⟩,
  ⟨[20,19,8],0x9,0x0,447⟩,
  ⟨[21,19,8],0x8,0x0,447⟩,
  ⟨[22,19,8],0x8,0x0,447⟩,
  ⟨[23,19,8],0x8,0x0,447⟩,
  ⟨[24,19,8],0x8,0x0,447⟩,
  ⟨[25,19,8],0x7,0x0,447⟩,
  ⟨[26,19,8],0x7,0x0,447⟩,
  ⟨[20,8],0x244020601c8018a014c010e00900012,0x10000400014000500014000100000d00000000a,237⟩,
  ⟨[20,20,8],0x8,0x0,458⟩,
  ⟨[21,20,8],0x8,0x0,458⟩,
  ⟨[22,20,8],0x8,0x0,458⟩,
  ⟨[23,20,8],0x8,0x0,458⟩,
  ⟨[24,20,8],0x7,0x0,458⟩]
def gateData29 : Array RowGate := #[
  ⟨[25,20,8],0x7,0x0,458⟩,
  ⟨[26,20,8],0x7,0x0,458⟩,
  ⟨[21,8],0x243020501c70189014b010d008f0011,0x10000500014000500004e00000000c,237⟩,
  ⟨[21,21,8],0x8,0x0,466⟩,
  ⟨[22,21,8],0x8,0x0,466⟩,
  ⟨[23,21,8],0x7,0x0,466⟩,
  ⟨[24,21,8],0x7,0x0,466⟩,
  ⟨[25,21,8],0x7,0x0,466⟩,
  ⟨[22,8],0x1c501870149010b00cd008f0011,0x400014000500014000500000e,237⟩,
  ⟨[22,22,8],0x7,0x0,472⟩,
  ⟨[23,22,8],0x7,0x0,472⟩,
  ⟨[24,22,8],0x7,0x0,472⟩,
  ⟨[25,22,8],0x7,0x0,472⟩,
  ⟨[23,8],0x1c501870149010b00cd008f0011,0x4000140005000140005000010,237⟩,
  ⟨[23,23,8],0x7,0x0,477⟩,
  ⟨[24,23,8],0x7,0x0,477⟩]
def gateData30 : Array RowGate := #[
  ⟨[25,23,8],0x6,0x0,477⟩,
  ⟨[24,8],0x146010800ca008c004e0010,0x4000140005000140,237⟩,
  ⟨[24,24,8],0x6,0x0,481⟩,
  ⟨[25,8],0xd,0x0,237⟩,
  ⟨[26,8],0xd,0x0,237⟩,
  ⟨[27,8],0xc,0x0,237⟩,
  ⟨[28,8],0xc,0x0,237⟩,
  ⟨[29,8],0xc,0x0,237⟩,
  ⟨[30,8],0xb,0x0,237⟩,
  ⟨[31,8],0xb,0x0,237⟩,
  ⟨[32,8],0xb,0x0,237⟩,
  ⟨[9],0x1e021dc61d881d4a000000000000000000000000000000001d041cc71c891c4b1c0d0000000000000000000000001bc11b861b481b0a1acc1a8e1a50000000000000000000001a0519c71989194b190d1890181117540000000000000000170616c8168a164c160f15511493139612970000000000001247120911cc114f109110130f550e570d590c5a00000c060bc80b8c0b4e0ad00a53099508d607d806da05db04dd0487044a040e03900312029401d60158011900db009c005e001f,0x95c02560095402540094c02520094402500093c024e00934024c0092c0070000b80030009280249009200247000fc003f00918f03b00915003b0091120144c90c024200904009400120003f00900f23f400fc023e441fd203f008f4c014348f1500c0004070143c8ed623a008e402380012802373812002363c8d5004800058d0100005050163c04000141c059123458040001424059323360030001008050b016548c80231008c0005f0017c022f3c13c00124413c001620049301400058a01254040001404058c0125c04000140c058e01264040001414059008f6804000141c059222e708b4022c008ac0005008a8d005008a4f00500000d000000003228540000227440000226000000000000000,0⟩,
  ⟨[12,9],0x124100000000000000000000000000000000000000000000120211c400000000000000000000000000000000000011811143110510870000000000000000000000000000000010440f860f080e8b0dcd000000000000000000000d820d040cc70c890c4b0bce0ad009d100000000000009820945090708ca088c07ce06d005d304d403d6000003820345030802ca028c020f01d1015300d5009600580018,0x3300068001a00038000e00038001700038202e0002c000a0c9a050300099c702b00998a02400994b264300e00027000b43263000e00038000e00262340ec009934040e2613c02c000a080309010400d40260000d40035000d4003f00050b25f34030001014050d25e3c03000101c050f05c44028000c04040901444028000c0c040b0144c97400260097000090002400000096c725a0000002594400002583c0000000000000,491⟩,
  ⟨[12,12,9],0x242020501c7018a014c010f009000520012,0x3009b40003009b0026b009a80000009a41004000000,492⟩,
  ⟨[12,12,12,9],0x183014700c9004b000d,0x3c0007042682015000540074200200029100040,493⟩,
  ⟨[12,12,12,12,9],0xc1008300460008,0x2900074002c000080,494⟩]
def gateData31 : Array RowGate := #[
  ⟨[12,12,12,12,12,9],0x420004,0x50000040,495⟩,
  ⟨[12,12,12,12,12,12,9],0x2,0x40,496⟩,
  ⟨[13,12,12,12,12,9],0x4,0x80,495⟩,
  ⟨[14,12,12,12,12,9],0x3,0x40,495⟩,
  ⟨[15,12,12,12,12,9],0x3,0x40,495⟩,
  ⟨[16,12,12,12,12,9],0x3,0x40,495⟩,
  ⟨[13,12,12,12,9],0x8300450007,0x74001d000080,494⟩,
  ⟨[13,13,12,12,12,9],0x3,0x40,502⟩,
  ⟨[14,13,12,12,12,9],0x3,0x40,502⟩,
  ⟨[15,13,12,12,12,9],0x3,0x40,502⟩,
  ⟨[16,13,12,12,12,9],0x3,0x40,502⟩,
  ⟨[14,12,12,12,9],0x8100440007,0x20001d000080,494⟩,
  ⟨[14,14,12,12,12,9],0x3,0x80,507⟩,
  ⟨[15,14,12,12,12,9],0x3,0x80,507⟩,
  ⟨[15,12,12,12,9],0x8100440007,0x20001b000080,494⟩,
  ⟨[15,15,12,12,12,9],0x3,0x80,510⟩]
def gateData32 : Array RowGate := #[
  ⟨[16,12,12,12,9],0x5,0x40,494⟩,
  ⟨[17,12,12,12,9],0x5,0x40,494⟩,
  ⟨[18,12,12,12,9],0x5,0x40,494⟩,
  ⟨[19,12,12,12,9],0x5,0x40,494⟩,
  ⟨[20,12,12,12,9],0x4,0x40,494⟩,
  ⟨[13,12,12,9],0x181014600c9004b000d,0x64001800054026e2002000291c0040,493⟩,
  ⟨[13,13,12,12,9],0x8300450007,0xa8002a000080,517⟩,
  ⟨[13,13,13,12,12,9],0x3,0x40,518⟩,
  ⟨[14,13,13,12,12,9],0x3,0x40,518⟩,
  ⟨[15,13,13,12,12,9],0x3,0x40,518⟩,
  ⟨[14,13,12,12,9],0x8200440007,0x6c001d000080,517⟩,
  ⟨[14,14,13,12,12,9],0x3,0x40,522⟩,
  ⟨[15,14,13,12,12,9],0x3,0x80,522⟩,
  ⟨[15,13,12,12,9],0x8200440006,0x6c001d000080,517⟩,
  ⟨[15,15,13,12,12,9],0x3,0x40,525⟩,
  ⟨[16,13,12,12,9],0x5,0x80,517⟩]
def gateData33 : Array RowGate := #[
  ⟨[17,13,12,12,9],0x5,0x80,517⟩,
  ⟨[18,13,12,12,9],0x5,0x80,517⟩,
  ⟨[19,13,12,12,9],0x4,0x40,517⟩,
  ⟨[20,13,12,12,9],0x4,0x40,517⟩,
  ⟨[14,12,12,9],0x1450088004a000c,0x2f0001c00060c1506015000040,493⟩,
  ⟨[14,14,12,12,9],0x8100440007,0x20002a000080,532⟩,
  ⟨[14,14,14,12,12,9],0x3,0x80,533⟩,
  ⟨[15,14,14,12,12,9],0x3,0x80,533⟩,
  ⟨[15,14,12,12,9],0x5,0x80,532⟩,
  ⟨[16,14,12,12,9],0x5,0x80,532⟩,
  ⟨[17,14,12,12,9],0x5,0x80,532⟩,
  ⟨[18,14,12,12,9],0x4,0x40,532⟩,
  ⟨[19,14,12,12,9],0x4,0x40,532⟩,
  ⟨[15,12,12,9],0x18301050048000b,0x3700064100f0001c20070001810081c0040,493⟩,
  ⟨[15,15,12,12,9],0x5,0x80,541⟩,
  ⟨[16,15,12,12,9],0x5,0x80,541⟩]
def gateData34 : Array RowGate := #[
  ⟨[17,15,12,12,9],0x4,0x80,541⟩,
  ⟨[18,15,12,12,9],0x4,0x80,541⟩,
  ⟨[19,15,12,12,9],0x4,0x80,541⟩,
  ⟨[16,12,12,9],0x14100c50047000a,0x6a00064000f0401c0006100040,493⟩,
  ⟨[16,16,12,12,9],0x4,0x80,547⟩,
  ⟨[17,16,12,12,9],0x4,0x80,547⟩,
  ⟨[18,16,12,12,9],0x4,0x80,547⟩,
  ⟨[19,16,12,12,9],0x4,0x80,547⟩,
  ⟨[17,12,12,9],0x18101050047000a,0x26c00190003c400f0001c1006180040,493⟩,
  ⟨[17,17,12,12,9],0x4,0x80,552⟩,
  ⟨[18,17,12,12,9],0x4,0x80,552⟩,
  ⟨[18,12,12,9],0xc40046000a,0xdc00190c03c0007100040,493⟩,
  ⟨[18,18,12,12,9],0x4,0xa00,555⟩,
  ⟨[19,12,12,9],0x7,0x40,493⟩,
  ⟨[20,12,12,9],0x7,0x40,493⟩,
  ⟨[21,12,12,9],0x7,0x40,493⟩]
def gateData35 : Array RowGate := #[
  ⟨[22,12,12,9],0x7,0x40,493⟩,
  ⟨[23,12,12,9],0x6,0x40,493⟩,
  ⟨[24,12,12,9],0x6,0x40,493⟩,
  ⟨[13,12,9],0x2820244020701c9018c010e009000520011,0xc00030000c0003009c40000009c06000009bc5004000000,492⟩,
  ⟨[13,13,12,9],0x14101050089004b000c,0x1900060001500194801b000040,563⟩,
  ⟨[13,13,13,12,9],0x8300450007,0xa8002a000080,564⟩,
  ⟨[13,13,13,13,12,9],0x3,0x40,565⟩,
  ⟨[14,13,13,13,12,9],0x3,0x40,565⟩,
  ⟨[15,13,13,13,12,9],0x3,0x40,565⟩,
  ⟨[14,13,13,12,9],0x8200440006,0x108001d000080,564⟩,
  ⟨[14,14,13,13,12,9],0x3,0x40,569⟩,
  ⟨[15,14,13,13,12,9],0x3,0x40,569⟩,
  ⟨[15,13,13,12,9],0x5,0x80,564⟩,
  ⟨[16,13,13,12,9],0x5,0x80,564⟩,
  ⟨[17,13,13,12,9],0x5,0x80,564⟩,
  ⟨[18,13,13,12,9],0x4,0x40,564⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,13,13,12,9],0x4,0x40,564⟩,
  ⟨[14,13,12,9],0x14400c60048000b,0x2f0001c00060801800080c0040,563⟩,
  ⟨[14,14,13,12,9],0x430006,0xa40055080080,577⟩,
  ⟨[14,14,14,13,12,9],0x3,0x80,578⟩,
  ⟨[15,14,13,12,9],0x5,0x80,577⟩,
  ⟨[16,14,13,12,9],0x5,0x80,577⟩,
  ⟨[17,14,13,12,9],0x4,0x40,577⟩,
  ⟨[18,14,13,12,9],0x4,0x40,577⟩,
  ⟨[19,14,13,12,9],0x4,0x40,577⟩,
  ⟨[15,13,12,9],0x14300c50047000a,0x510003c0007040180008180040,563⟩,
  ⟨[15,15,13,12,9],0x5,0x80,585⟩,
  ⟨[16,15,13,12,9],0x4,0x40,585⟩,
  ⟨[17,15,13,12,9],0x4,0x40,585⟩,
  ⟨[18,15,13,12,9],0x4,0x80,585⟩,
  ⟨[19,15,13,12,9],0x4,0x80,585⟩,
  ⟨[16,13,12,9],0x14100c50047000a,0x370003c00071001c00060c0040,563⟩]
def gateData37 : Array RowGate := #[
  ⟨[16,16,13,12,9],0x4,0x80,591⟩,
  ⟨[17,16,13,12,9],0x4,0x80,591⟩,
  ⟨[18,16,13,12,9],0x4,0x80,591⟩,
  ⟨[17,13,12,9],0xc40046000a,0x64000f0c01c0006140040,563⟩,
  ⟨[17,17,13,12,9],0x4,0xa00,595⟩,
  ⟨[18,17,13,12,9],0x4,0xa00,595⟩,
  ⟨[18,13,12,9],0xc40046000a,0xdc00190803c00070c0040,563⟩,
  ⟨[18,18,13,12,9],0x4,0xa00,598⟩,
  ⟨[19,13,12,9],0x7,0x40,563⟩,
  ⟨[20,13,12,9],0x7,0x40,563⟩,
  ⟨[21,13,12,9],0x7,0x40,563⟩,
  ⟨[22,13,12,9],0x6,0x40,563⟩,
  ⟨[23,13,12,9],0x6,0x40,563⟩,
  ⟨[24,13,12,9],0x6,0x40,563⟩,
  ⟨[14,12,9],0x2810244020601c9018b010e008e004f0011,0x9d802750000c0274009cc0000009c86000000101000000000,492⟩,
  ⟨[14,14,12,9],0x14400c60048000a,0x2f0001c0006040180008080040,606⟩]
def gateData38 : Array RowGate := #[
  ⟨[14,14,14,12,9],0x430005,0xa40055040080,607⟩,
  ⟨[14,14,14,14,12,9],0x2,0x40,608⟩,
  ⟨[15,14,14,12,9],0x5,0x80,607⟩,
  ⟨[16,14,14,12,9],0x4,0x40,607⟩,
  ⟨[17,14,14,12,9],0x4,0x40,607⟩,
  ⟨[18,14,14,12,9],0x4,0x40,607⟩,
  ⟨[19,14,14,12,9],0x4,0x40,607⟩,
  ⟨[15,14,12,9],0x10300c500470009,0x1440007000180008140040,606⟩,
  ⟨[15,15,14,12,9],0x4,0x40,615⟩,
  ⟨[16,15,14,12,9],0x4,0x40,615⟩,
  ⟨[17,15,14,12,9],0x4,0x40,615⟩,
  ⟨[18,15,14,12,9],0x4,0x40,615⟩,
  ⟨[16,14,12,9],0x14100c40047000a,0x370003c00070c01c0006080040,606⟩,
  ⟨[16,16,14,12,9],0x4,0x80,620⟩,
  ⟨[17,16,14,12,9],0x4,0x80,620⟩,
  ⟨[18,16,14,12,9],0x4,0x80,620⟩]
def gateData39 : Array RowGate := #[
  ⟨[17,14,12,9],0x14100c40047000a,0x6a00064000f0801c0006100040,606⟩,
  ⟨[17,17,14,12,9],0x4,0x80,624⟩,
  ⟨[18,17,14,12,9],0x4,0x80,624⟩,
  ⟨[18,14,12,9],0x7,0x40,606⟩,
  ⟨[19,14,12,9],0x7,0x40,606⟩,
  ⟨[20,14,12,9],0x7,0x40,606⟩,
  ⟨[21,14,12,9],0x6,0x40,606⟩,
  ⟨[22,14,12,9],0x6,0x40,606⟩,
  ⟨[23,14,12,9],0x6,0x40,606⟩,
  ⟨[15,12,9],0x243020501c8018a010d008e004f0010,0x30000c00030000c0000009dc1000000105000000000,492⟩,
  ⟨[15,15,12,9],0x10100c40047000a,0x640007000180008100040,633⟩,
  ⟨[15,15,15,12,9],0x4,0x80,634⟩,
  ⟨[16,15,15,12,9],0x4,0x80,634⟩,
  ⟨[17,15,15,12,9],0x4,0x80,634⟩,
  ⟨[18,15,15,12,9],0x4,0x80,634⟩,
  ⟨[16,15,12,9],0x14100c40047000a,0x370003c00070801c0006040040,633⟩]
def gateData40 : Array RowGate := #[
  ⟨[16,16,15,12,9],0x4,0x80,639⟩,
  ⟨[17,16,15,12,9],0x4,0x80,639⟩,
  ⟨[18,16,15,12,9],0x4,0x80,639⟩,
  ⟨[17,15,12,9],0xc400460009,0x64000f0401c00060c0040,633⟩,
  ⟨[17,17,15,12,9],0x4,0x80,643⟩,
  ⟨[18,15,12,9],0x7,0x40,633⟩,
  ⟨[19,15,12,9],0x7,0x40,633⟩,
  ⟨[20,15,12,9],0x6,0x40,633⟩,
  ⟨[21,15,12,9],0x6,0x40,633⟩,
  ⟨[22,15,12,9],0x6,0x40,633⟩,
  ⟨[23,15,12,9],0x6,0x40,633⟩,
  ⟨[16,12,9],0x241020401c8018a010c00ce004e000f,0x30000c027b009e80000009e45278000000000040000,492⟩,
  ⟨[16,16,12,9],0x8400460009,0xf0001c1006000040,651⟩,
  ⟨[16,16,16,12,9],0x4,0x80,652⟩,
  ⟨[17,16,16,12,9],0x4,0x80,652⟩,
  ⟨[17,16,12,9],0xc400460008,0xf0001c0006080040,651⟩]
def gateData41 : Array RowGate := #[
  ⟨[17,17,16,12,9],0x3,0x40,655⟩,
  ⟨[18,16,12,9],0x7,0x40,651⟩,
  ⟨[19,16,12,9],0x6,0x40,651⟩,
  ⟨[20,16,12,9],0x6,0x40,651⟩,
  ⟨[21,16,12,9],0x6,0x40,651⟩,
  ⟨[22,16,12,9],0x6,0x40,651⟩,
  ⟨[23,16,12,9],0x5,0x40,651⟩,
  ⟨[17,12,9],0x241020401c70189014b00cd004e000f,0x30000c00030000c0003000000004280000000100000,492⟩,
  ⟨[17,17,12,9],0xc400460008,0x3c00070c01c0006040040,663⟩,
  ⟨[17,17,17,12,9],0x3,0x40,664⟩,
  ⟨[18,17,12,9],0x6,0x40,663⟩,
  ⟨[19,17,12,9],0x6,0x40,663⟩,
  ⟨[20,17,12,9],0x6,0x40,663⟩,
  ⟨[21,17,12,9],0x6,0x40,663⟩,
  ⟨[22,17,12,9],0x5,0x40,663⟩,
  ⟨[18,12,9],0x143010500c70089004b000d,0x4000240004000000000000000,492⟩]
def gateData42 : Array RowGate := #[
  ⟨[18,18,12,9],0x6,0x40,671⟩,
  ⟨[19,18,12,9],0x6,0x40,671⟩,
  ⟨[20,18,12,9],0x6,0x40,671⟩,
  ⟨[21,18,12,9],0x5,0x40,671⟩,
  ⟨[22,18,12,9],0x5,0x40,671⟩,
  ⟨[19,12,9],0x183014500c70089004b000d,0x100003000000004080000000000000,492⟩,
  ⟨[19,19,12,9],0x6,0x40,677⟩,
  ⟨[20,19,12,9],0x5,0x40,677⟩,
  ⟨[21,19,12,9],0x5,0x40,677⟩,
  ⟨[22,19,12,9],0x5,0x40,677⟩,
  ⟨[20,12,9],0x10400c60088004a000c,0x100004000000000000000,492⟩,
  ⟨[20,20,12,9],0x5,0x40,682⟩,
  ⟨[21,20,12,9],0x5,0x40,682⟩,
  ⟨[21,12,9],0x10400c60088004a000c,0x100009000000000000000,492⟩,
  ⟨[21,21,12,9],0x5,0x40,685⟩,
  ⟨[22,12,9],0xa,0x0,492⟩]
def gateData43 : Array RowGate := #[
  ⟨[23,12,9],0xa,0x0,492⟩,
  ⟨[24,12,9],0x9,0x0,492⟩,
  ⟨[25,12,9],0x9,0x0,492⟩,
  ⟨[26,12,9],0x9,0x0,492⟩,
  ⟨[27,12,9],0x8,0x0,492⟩,
  ⟨[28,12,9],0x8,0x0,492⟩,
  ⟨[13,9],0x10830000000000000000000000000000000000000000104310040f86000000000000000000000000000000000f420ec50e070dc90d4b000000000000000000000d010cc30c860c480c0a0b4d0a8f09d000000000000009810944090608c9088b080d074f0612055304550000040103c403870349030c02ce021001920114009600570017,0x3a000c8128f0004c001a0004c200d00034028e10038000d08a34603400080028c2808c002e00a2c002e000b8003000a28b289300ac028834a1ce02400a18e00c3c0b40068001a00038000e0003800a14c03b00040a28438028000c14040c28340a09100a0003070103802c000a08030901040010028100098000900a00027f000140000249f8a000009f44000000110000009f13000000000,491⟩,
  ⟨[13,13,9],0x241020401c60188014a00cd008f00510011,0x30000c00030000c00030001002901c2700004000000,694⟩,
  ⟨[13,13,13,9],0x18400c80049000b,0x7000183006000203065180200029140040,695⟩,
  ⟨[13,13,13,13,9],0x8200440006,0xa8002c000080,696⟩,
  ⟨[13,13,13,13,13,9],0x3,0x40,697⟩,
  ⟨[14,13,13,13,13,9],0x3,0x40,697⟩,
  ⟨[15,13,13,13,13,9],0x3,0x40,697⟩,
  ⟨[14,13,13,13,9],0x430006,0xa40055080080,696⟩,
  ⟨[14,14,13,13,13,9],0x3,0x80,701⟩,
  ⟨[15,13,13,13,9],0x5,0x80,696⟩]
def gateData44 : Array RowGate := #[
  ⟨[16,13,13,13,9],0x5,0x80,696⟩,
  ⟨[17,13,13,13,9],0x4,0x40,696⟩,
  ⟨[18,13,13,13,9],0x4,0x40,696⟩,
  ⟨[19,13,13,13,9],0x4,0x40,696⟩,
  ⟨[14,13,13,9],0x10300860049000a,0xbc0007000181015000040,695⟩,
  ⟨[14,14,13,13,9],0x430005,0x1d000080,708⟩,
  ⟨[14,14,14,13,13,9],0x2,0x40,709⟩,
  ⟨[15,14,13,13,9],0x5,0x80,708⟩,
  ⟨[16,14,13,13,9],0x4,0x40,708⟩,
  ⟨[17,14,13,13,9],0x4,0x40,708⟩,
  ⟨[18,14,13,13,9],0x4,0x80,708⟩,
  ⟨[19,14,13,13,9],0x4,0x80,708⟩,
  ⟨[15,13,13,9],0x10100c50047000a,0x640007000180008140040,695⟩,
  ⟨[15,15,13,13,9],0x4,0x80,716⟩,
  ⟨[16,15,13,13,9],0x4,0x80,716⟩,
  ⟨[17,15,13,13,9],0x4,0x80,716⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,15,13,13,9],0x4,0x80,716⟩,
  ⟨[16,13,13,9],0x14100c40047000a,0x370003c00070c01c0006080040,695⟩,
  ⟨[16,16,13,13,9],0x4,0x80,721⟩,
  ⟨[17,16,13,13,9],0x4,0x80,721⟩,
  ⟨[18,16,13,13,9],0x4,0x80,721⟩,
  ⟨[17,13,13,9],0xc40046000a,0x64000f0801c0006100040,695⟩,
  ⟨[17,17,13,13,9],0x4,0x80,725⟩,
  ⟨[18,17,13,13,9],0x4,0xa00,725⟩,
  ⟨[18,13,13,9],0x7,0x40,695⟩,
  ⟨[19,13,13,9],0x7,0x40,695⟩,
  ⟨[20,13,13,9],0x7,0x40,695⟩,
  ⟨[21,13,13,9],0x6,0x40,695⟩,
  ⟨[22,13,13,9],0x6,0x40,695⟩,
  ⟨[23,13,13,9],0x6,0x40,695⟩,
  ⟨[14,13,9],0x2c30285024801ca014d00ce00500010,0x2930000c009d000100095140100292240100291300000004040000,694⟩,
  ⟨[14,14,13,9],0xc300850048000a,0x3c0007080180015000040,734⟩]
def gateData46 : Array RowGate := #[
  ⟨[14,14,14,13,9],0x430005,0x2c000080,735⟩,
  ⟨[14,14,14,14,13,9],0x2,0x40,736⟩,
  ⟨[15,14,14,13,9],0x4,0x40,735⟩,
  ⟨[16,14,14,13,9],0x4,0x40,735⟩,
  ⟨[17,14,14,13,9],0x4,0x40,735⟩,
  ⟨[18,14,14,13,9],0x4,0x40,735⟩,
  ⟨[15,14,13,9],0x10100c40047000a,0x640007000180008100040,734⟩,
  ⟨[15,15,14,13,9],0x4,0x80,742⟩,
  ⟨[16,15,14,13,9],0x4,0x80,742⟩,
  ⟨[17,15,14,13,9],0x4,0x80,742⟩,
  ⟨[18,15,14,13,9],0x4,0x80,742⟩,
  ⟨[16,14,13,9],0x14100c40047000a,0x370003c00070801c0006040040,734⟩,
  ⟨[16,16,14,13,9],0x4,0x80,747⟩,
  ⟨[17,16,14,13,9],0x4,0x80,747⟩,
  ⟨[18,16,14,13,9],0x4,0x80,747⟩,
  ⟨[17,14,13,9],0xc400460009,0x64000f0401c00060c0040,734⟩]
def gateData47 : Array RowGate := #[
  ⟨[17,17,14,13,9],0x4,0x80,751⟩,
  ⟨[18,14,13,9],0x7,0x40,734⟩,
  ⟨[19,14,13,9],0x7,0x40,734⟩,
  ⟨[20,14,13,9],0x6,0x40,734⟩,
  ⟨[21,14,13,9],0x6,0x40,734⟩,
  ⟨[22,14,13,9],0x6,0x40,734⟩,
  ⟨[23,14,13,9],0x6,0x40,734⟩,
  ⟨[15,13,9],0x20201c401870149010c008e004e0010,0xc00030000c000300258000400a50c000000000,694⟩,
  ⟨[15,15,13,9],0x14100c40047000a,0x190001c00060c01800080c0040,759⟩,
  ⟨[15,15,15,13,9],0x4,0x80,760⟩,
  ⟨[16,15,15,13,9],0x4,0x80,760⟩,
  ⟨[17,15,15,13,9],0x4,0x80,760⟩,
  ⟨[18,15,15,13,9],0x4,0x80,760⟩,
  ⟨[16,15,13,9],0x8400460009,0xf0001c1006000040,759⟩,
  ⟨[16,16,15,13,9],0x4,0x80,765⟩,
  ⟨[17,16,15,13,9],0x4,0x80,765⟩]
def gateData48 : Array RowGate := #[
  ⟨[17,15,13,9],0xc400460008,0x2f0001c0006080040,759⟩,
  ⟨[17,17,15,13,9],0x3,0x40,768⟩,
  ⟨[18,15,13,9],0x7,0x40,759⟩,
  ⟨[19,15,13,9],0x6,0x40,759⟩,
  ⟨[20,15,13,9],0x6,0x40,759⟩,
  ⟨[21,15,13,9],0x6,0x40,759⟩,
  ⟨[22,15,13,9],0x6,0x40,759⟩,
  ⟨[23,15,13,9],0x5,0x40,759⟩,
  ⟨[16,13,9],0x241020401c70189010b00cd004e000f,0x30000c029600278000400a548097000000004040000,694⟩,
  ⟨[16,16,13,9],0xc400460009,0x7000180008140040,776⟩,
  ⟨[16,16,16,13,9],0x4,0x80,777⟩,
  ⟨[17,16,16,13,9],0x3,0x40,777⟩,
  ⟨[17,16,13,9],0xc400460008,0x3c00070c01c0006040040,776⟩,
  ⟨[17,17,16,13,9],0x3,0x40,780⟩,
  ⟨[18,16,13,9],0x6,0x40,776⟩,
  ⟨[19,16,13,9],0x6,0x40,776⟩]
def gateData49 : Array RowGate := #[
  ⟨[20,16,13,9],0x6,0x40,776⟩,
  ⟨[21,16,13,9],0x6,0x40,776⟩,
  ⟨[22,16,13,9],0x5,0x40,776⟩,
  ⟨[17,13,9],0x143010500c70089004b000d,0x4000100004000000000000000,694⟩,
  ⟨[17,17,13,9],0x6,0x40,787⟩,
  ⟨[18,17,13,9],0x6,0x40,787⟩,
  ⟨[19,17,13,9],0x6,0x40,787⟩,
  ⟨[20,17,13,9],0x6,0x40,787⟩,
  ⟨[21,17,13,9],0x5,0x40,787⟩,
  ⟨[22,17,13,9],0x5,0x40,787⟩,
  ⟨[18,13,9],0x143010500c70089004b000d,0x3000100004000100000000000,694⟩,
  ⟨[18,18,13,9],0x6,0x40,794⟩,
  ⟨[19,18,13,9],0x6,0x40,794⟩,
  ⟨[20,18,13,9],0x5,0x40,794⟩,
  ⟨[21,18,13,9],0x5,0x40,794⟩,
  ⟨[22,18,13,9],0x5,0x40,794⟩]
def gateData50 : Array RowGate := #[
  ⟨[19,13,9],0x10400c60088004a000c,0x100004000000000000000,694⟩,
  ⟨[19,19,13,9],0x5,0x40,800⟩,
  ⟨[20,19,13,9],0x5,0x40,800⟩,
  ⟨[21,19,13,9],0x5,0x40,800⟩,
  ⟨[20,13,9],0x10400c60088004a000c,0x100004000100000000000,694⟩,
  ⟨[20,20,13,9],0x5,0x40,804⟩,
  ⟨[21,20,13,9],0x5,0x40,804⟩,
  ⟨[21,13,9],0x10400c60088004a000c,0xc0004000100000000000,694⟩,
  ⟨[21,21,13,9],0x5,0x40,807⟩,
  ⟨[22,13,9],0xa,0x0,694⟩,
  ⟨[23,13,9],0x9,0x0,694⟩,
  ⟨[24,13,9],0x9,0x0,694⟩,
  ⟨[25,13,9],0x9,0x0,694⟩,
  ⟨[26,13,9],0x8,0x0,694⟩,
  ⟨[27,13,9],0x8,0x0,694⟩,
  ⟨[28,13,9],0x8,0x0,694⟩]
def gateData51 : Array RowGate := #[
  ⟨[14,9],0x11810000000000000000000000000000000000000000114110c310450000000000000000000000000000000010010f830f050e080d490000000000000000000000000d020cc50c870c490bcb0b0e0a4f0000000000000a0109c309850948090a084d07ce06900592049400000441040403c60389034b030d029001d10114009500550017,0xf8001c00088001c04088001c0c03800170003820170003840130005c100e18aa070130005c300e20100002b00a9c002b0009002a6280d002a530a90d02000a8cd2a23809c0038001c4002e000b8002e00a84b2a0300b8029f3402c000a0c09c500c28a78f00b00028500c30a75100d0002c100a1c030e00400a70002600024029b00a68000500a64c0000000072983c000000008a5d1000000004000000000,491⟩,
  ⟨[14,14,9],0x242020401c70189010c00ce004e0010,0x9f00ab402ac00aac000000aa852a90000000001c0000,816⟩,
  ⟨[14,14,14,9],0xc100840047000a,0xf000180008000040,817⟩,
  ⟨[14,14,14,14,9],0x4,0x80,818⟩,
  ⟨[15,14,14,14,9],0x4,0x80,818⟩,
  ⟨[16,14,14,14,9],0x4,0x80,818⟩,
  ⟨[17,14,14,14,9],0x4,0x80,818⟩,
  ⟨[18,14,14,14,9],0x4,0x80,818⟩,
  ⟨[15,14,14,9],0x14100c40047000a,0x190001c00060c01800080c0040,817⟩,
  ⟨[15,15,14,14,9],0x4,0x80,824⟩,
  ⟨[16,15,14,14,9],0x4,0x80,824⟩,
  ⟨[17,15,14,14,9],0x4,0x80,824⟩,
  ⟨[18,15,14,14,9],0x4,0x80,824⟩,
  ⟨[16,14,14,9],0x8400460009,0xf0001c1006000040,817⟩,
  ⟨[16,16,14,14,9],0x4,0x80,829⟩,
  ⟨[17,16,14,14,9],0x4,0x80,829⟩]
def gateData52 : Array RowGate := #[
  ⟨[17,14,14,9],0xc400460008,0x2f0001c0006080040,817⟩,
  ⟨[17,17,14,14,9],0x3,0x40,832⟩,
  ⟨[18,14,14,9],0x7,0x40,817⟩,
  ⟨[19,14,14,9],0x6,0x40,817⟩,
  ⟨[20,14,14,9],0x6,0x40,817⟩,
  ⟨[21,14,14,9],0x6,0x40,817⟩,
  ⟨[22,14,14,9],0x6,0x40,817⟩,
  ⟨[23,14,14,9],0x5,0x40,817⟩,
  ⟨[15,14,9],0x2c10284020701c9014b00cd004e000f,0x300ac8000400ac412b00000c02af2000002ae1c0000000280000,816⟩,
  ⟨[15,15,14,9],0xc400460009,0x1c0006080180008080040,840⟩,
  ⟨[15,15,15,14,9],0x4,0x80,841⟩,
  ⟨[16,15,15,14,9],0x4,0x80,841⟩,
  ⟨[17,15,15,14,9],0x4,0x80,841⟩,
  ⟨[16,15,14,9],0xc400460009,0x7000180008140040,840⟩,
  ⟨[16,16,15,14,9],0x4,0x80,845⟩,
  ⟨[17,16,15,14,9],0x3,0x40,845⟩]
def gateData53 : Array RowGate := #[
  ⟨[17,15,14,9],0xc400460008,0x3c00070c01c0006040040,840⟩,
  ⟨[17,17,15,14,9],0x3,0x40,848⟩,
  ⟨[18,15,14,9],0x6,0x40,840⟩,
  ⟨[19,15,14,9],0x6,0x40,840⟩,
  ⟨[20,15,14,9],0x6,0x40,840⟩,
  ⟨[21,15,14,9],0x6,0x40,840⟩,
  ⟨[22,15,14,9],0x5,0x40,840⟩,
  ⟨[16,14,9],0x20301c50148010a008d004d000e,0xadc02b60001002b50cad0000000acc2004000000,816⟩,
  ⟨[16,16,14,9],0xc400460008,0x18000180008100040,855⟩,
  ⟨[16,16,16,14,9],0x3,0x40,856⟩,
  ⟨[17,16,16,14,9],0x3,0x40,856⟩,
  ⟨[17,16,14,9],0x6,0x40,855⟩,
  ⟨[18,16,14,9],0x6,0x40,855⟩,
  ⟨[19,16,14,9],0x6,0x40,855⟩,
  ⟨[20,16,14,9],0x6,0x40,855⟩,
  ⟨[21,16,14,9],0x5,0x40,855⟩]
def gateData54 : Array RowGate := #[
  ⟨[22,16,14,9],0x5,0x40,855⟩,
  ⟨[17,14,9],0x143010500c70089004b000d,0x30000c0003000100000000000,816⟩,
  ⟨[17,17,14,9],0x6,0x40,865⟩,
  ⟨[18,17,14,9],0x6,0x40,865⟩,
  ⟨[19,17,14,9],0x6,0x40,865⟩,
  ⟨[20,17,14,9],0x5,0x40,865⟩,
  ⟨[21,17,14,9],0x5,0x40,865⟩,
  ⟨[22,17,14,9],0x5,0x40,865⟩,
  ⟨[18,14,9],0x143010500c70089004b000d,0x30000c0003000100000000000,816⟩,
  ⟨[18,18,14,9],0x6,0x40,872⟩,
  ⟨[19,18,14,9],0x5,0x40,872⟩,
  ⟨[20,18,14,9],0x5,0x40,872⟩,
  ⟨[21,18,14,9],0x5,0x40,872⟩,
  ⟨[19,14,9],0x10400c60088004a000c,0xc0003000100000000000,816⟩,
  ⟨[19,19,14,9],0x5,0x40,877⟩,
  ⟨[20,19,14,9],0x5,0x40,877⟩]
def gateData55 : Array RowGate := #[
  ⟨[21,19,14,9],0x5,0x40,877⟩,
  ⟨[20,14,9],0x10400c60088004a000c,0xc0003000100000000000,816⟩,
  ⟨[20,20,14,9],0x5,0x40,881⟩,
  ⟨[21,20,14,9],0x5,0x40,881⟩,
  ⟨[21,14,9],0xa,0x0,816⟩,
  ⟨[22,14,9],0x9,0x0,816⟩,
  ⟨[23,14,9],0x9,0x0,816⟩,
  ⟨[24,14,9],0x9,0x0,816⟩,
  ⟨[25,14,9],0x8,0x0,816⟩,
  ⟨[26,14,9],0x8,0x0,816⟩,
  ⟨[27,14,9],0x8,0x0,816⟩,
  ⟨[15,9],0xdc20d440000000000000000000000000000000000000d020cc40c860c480000000000000000000000000c010bc30b850ac70a4a09cc090e000000000000000008c2088408470809078b070d068f0591049300000441040303c60388034a030d02cf02110153009500540016,0x3a000cc003a081f802c6001f8004c00134000d000d0000e00034301e1808002c5240d802c42c07c02c330b08d023000b8002e000ac002b00b04a03000b00c02b00030e00d0002c400a28031000d0002c600a3003122bf0020002be00af4000900af002bb0001400002cae8f0000000062b934000000020ae14000000000,491⟩,
  ⟨[15,15,9],0x20301c60188014a00cd004d000f,0xb2c02ca00b2402c80001002c7280000000240000,891⟩,
  ⟨[15,15,15,9],0x10400860009,0x7000181006000201001000043,892⟩,
  ⟨[15,15,15,15,9],0x4,0x80,893⟩,
  ⟨[16,15,15,15,9],0x4,0x80,893⟩]
def gateData56 : Array RowGate := #[
  ⟨[17,15,15,15,9],0x3,0x40,893⟩,
  ⟨[16,15,15,9],0xc400460008,0x18000180008100040,892⟩,
  ⟨[16,16,15,15,9],0x3,0x40,897⟩,
  ⟨[17,16,15,15,9],0x3,0x40,897⟩,
  ⟨[17,15,15,9],0x6,0x40,892⟩,
  ⟨[18,15,15,9],0x6,0x40,892⟩,
  ⟨[19,15,15,9],0x6,0x40,892⟩,
  ⟨[20,15,15,9],0x6,0x40,892⟩,
  ⟨[21,15,15,9],0x5,0x40,892⟩,
  ⟨[22,15,15,9],0x5,0x40,892⟩,
  ⟨[16,15,9],0x1810144010800ca008c004c000d,0xc000300b3802cd00b300004000000,891⟩,
  ⟨[16,16,15,9],0xc300450007,0x70001800080c0040,906⟩,
  ⟨[16,16,16,15,9],0x3,0x40,907⟩,
  ⟨[17,16,15,9],0x6,0x40,906⟩,
  ⟨[18,16,15,9],0x6,0x40,906⟩,
  ⟨[19,16,15,9],0x6,0x40,906⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,16,15,9],0x5,0x40,906⟩,
  ⟨[21,16,15,9],0x5,0x40,906⟩,
  ⟨[22,16,15,9],0x5,0x40,906⟩,
  ⟨[17,15,9],0x143010500c70089004b000d,0x30000c0003000100000000000,891⟩,
  ⟨[17,17,15,9],0x6,0x40,915⟩,
  ⟨[18,17,15,9],0x6,0x40,915⟩,
  ⟨[19,17,15,9],0x5,0x40,915⟩,
  ⟨[20,17,15,9],0x5,0x40,915⟩,
  ⟨[21,17,15,9],0x5,0x40,915⟩,
  ⟨[18,15,9],0x10400c60088004a000c,0xc0003000100000000000,891⟩,
  ⟨[18,18,15,9],0x5,0x40,921⟩,
  ⟨[19,18,15,9],0x5,0x40,921⟩,
  ⟨[20,18,15,9],0x5,0x40,921⟩,
  ⟨[21,18,15,9],0x5,0x40,921⟩,
  ⟨[19,15,9],0x10400c60088004a000c,0xc0003000100000000000,891⟩,
  ⟨[19,19,15,9],0x5,0x40,926⟩]
def gateData58 : Array RowGate := #[
  ⟨[20,19,15,9],0x5,0x40,926⟩,
  ⟨[21,19,15,9],0x5,0x40,926⟩,
  ⟨[20,15,9],0x10400c60088004a000c,0xc00030000c0000000000,891⟩,
  ⟨[20,20,15,9],0x5,0x40,930⟩,
  ⟨[21,15,9],0x9,0x0,891⟩,
  ⟨[22,15,9],0x9,0x0,891⟩,
  ⟨[23,15,9],0x9,0x0,891⟩,
  ⟨[24,15,9],0x8,0x0,891⟩,
  ⟨[25,15,9],0x8,0x0,891⟩,
  ⟨[26,15,9],0x8,0x0,891⟩,
  ⟨[27,15,9],0x8,0x0,891⟩,
  ⟨[16,9],0xbc10b830000000000000000000000000000000000000b410ac30a850a4700000000000000000000000000000a0309c50907084907cb074c0000000000000000070206c406860648060a058c050e04900392000000000343030502c70289024b020d018f0112009300530015,0x3e000f800810007002d808b5c0062000d800360005c000e0cb5860170003852d52012402d42808402d32c0ac002b00180002b000ac002400b48b02400b44d02000028e00e00034400b2802902d000098002600024000900024000900000e00000b3cb000000005000000000,491⟩,
  ⟨[16,16,9],0x241020401870109008b004c000d,0x300b70000300b6c500400b68500000b645000000000,939⟩,
  ⟨[16,16,16,9],0xc300450007,0x1c0006080180008080040,940⟩,
  ⟨[16,16,16,16,9],0x3,0x40,941⟩,
  ⟨[17,16,16,9],0x6,0x40,940⟩]
def gateData59 : Array RowGate := #[
  ⟨[18,16,16,9],0x6,0x40,940⟩,
  ⟨[19,16,16,9],0x5,0x40,940⟩,
  ⟨[20,16,16,9],0x5,0x40,940⟩,
  ⟨[21,16,16,9],0x5,0x40,940⟩,
  ⟨[17,16,9],0x142010400c60088004a000c,0x30000c0003000100000000000,939⟩,
  ⟨[17,17,16,9],0x6,0x40,948⟩,
  ⟨[18,17,16,9],0x5,0x40,948⟩,
  ⟨[19,17,16,9],0x5,0x40,948⟩,
  ⟨[20,17,16,9],0x5,0x40,948⟩,
  ⟨[21,17,16,9],0x5,0x40,948⟩,
  ⟨[18,16,9],0x10400c60088004a000c,0xc00030000c0000000000,939⟩,
  ⟨[18,18,16,9],0x5,0x40,954⟩,
  ⟨[19,18,16,9],0x5,0x40,954⟩,
  ⟨[20,18,16,9],0x5,0x40,954⟩,
  ⟨[21,18,16,9],0x5,0x40,954⟩,
  ⟨[19,16,9],0x10400c60088004a000c,0xb7800a000b740000000000,939⟩]
def gateData60 : Array RowGate := #[
  ⟨[19,19,16,9],0x5,0x40,959⟩,
  ⟨[20,19,16,9],0x5,0x40,959⟩,
  ⟨[20,16,9],0xc500870049000b,0x30000c0000000000,939⟩,
  ⟨[20,20,16,9],0x4,0x40,962⟩,
  ⟨[21,16,9],0x9,0x0,939⟩,
  ⟨[22,16,9],0x9,0x0,939⟩,
  ⟨[23,16,9],0x8,0x0,939⟩,
  ⟨[24,16,9],0x8,0x0,939⟩,
  ⟨[25,16,9],0x8,0x0,939⟩,
  ⟨[26,16,9],0x8,0x0,939⟩,
  ⟨[27,16,9],0x7,0x0,939⟩,
  ⟨[17,9],0xbc200000000000000000000000000000000000000000b820b440b0600000000000000000000000000000ac20a04098508c70809070a000000000000000006c10643060505c70589054b04cd040f03910000000000000342030602c8028a024c020e019000d300520014,0x5300b9402e40026000490004c001704b8c30130005c301a0004c10171406800130c05c701c0006810131405c901e000c4001e040d00034000d000340008002e23007c02e134b80e01f0002ce00400098000900024000900b7c000500000c000000008000380000000100000,491⟩,
  ⟨[17,17,9],0x10400c60088004a000c,0xba002e700b980000000000,971⟩,
  ⟨[17,17,17,9],0x5,0x40,972⟩,
  ⟨[18,17,17,9],0x5,0x40,972⟩,
  ⟨[19,17,17,9],0x5,0x40,972⟩]
def gateData61 : Array RowGate := #[
  ⟨[20,17,17,9],0x5,0x40,972⟩,
  ⟨[21,17,17,9],0x5,0x40,972⟩,
  ⟨[18,17,9],0x10400c60088004a000c,0xbac02ea00ba40000000000,971⟩,
  ⟨[18,18,17,9],0x5,0x40,978⟩,
  ⟨[19,18,17,9],0x5,0x40,978⟩,
  ⟨[20,18,17,9],0x5,0x40,978⟩,
  ⟨[19,17,9],0x10300c500870049000b,0xc000300bb00000000000,971⟩,
  ⟨[19,19,17,9],0x5,0x40,982⟩,
  ⟨[20,19,17,9],0x4,0x40,982⟩,
  ⟨[20,17,9],0xc400860048000a,0x3002480000000000,971⟩,
  ⟨[20,20,17,9],0x4,0x40,985⟩,
  ⟨[21,17,9],0x9,0x0,971⟩,
  ⟨[22,17,9],0x8,0x0,971⟩,
  ⟨[23,17,9],0x8,0x0,971⟩,
  ⟨[24,17,9],0x8,0x0,971⟩,
  ⟨[25,17,9],0x8,0x0,971⟩]
def gateData62 : Array RowGate := #[
  ⟨[26,17,9],0x7,0x0,971⟩,
  ⟨[18,9],0xa8309c500000000000000000000000000000000094208c408060748064a00000000000000000000060205840546050804ca048c040e0350000000000000030102c402870249020b01cd018e011000910013,0x3d00bc02047000f410331006800130406800130c070001a0404c501c0006830131c088001c080685013240c4000d000c41036000d80036000d8001f00bbcd02100bb8e2ed3c010000400098000900024000900014000000000b000000007000000003,491⟩,
  ⟨[18,18,9],0x10300c500870049000b,0xbcc02f200bc40000000000,993⟩,
  ⟨[18,18,18,9],0x5,0x40,994⟩,
  ⟨[19,18,18,9],0x5,0x40,994⟩,
  ⟨[20,18,18,9],0x4,0x40,994⟩,
  ⟨[19,18,9],0xc400860048000a,0x30000c0000000000,993⟩,
  ⟨[19,19,18,9],0x4,0x40,998⟩,
  ⟨[20,19,18,9],0x4,0x40,998⟩,
  ⟨[20,18,9],0x9,0x0,993⟩,
  ⟨[21,18,9],0x8,0x0,993⟩,
  ⟨[22,18,9],0x8,0x0,993⟩,
  ⟨[23,18,9],0x8,0x0,993⟩,
  ⟨[24,18,9],0x8,0x0,993⟩,
  ⟨[25,18,9],0x7,0x0,993⟩,
  ⟨[26,18,9],0x7,0x0,993⟩]
def gateData63 : Array RowGate := #[
  ⟨[19,9],0x98400000000000000000000000000000000000009430885078706890000000000000000000006410603058504c70489044b03cd030f000000000000000002c202880249020b01cc018e010f00900012,0x45000f8206100088001c08190403200088101c10190503200088301c18be482f800038000e0018c10170003820311807c00490008402f7300e402f634bd4e00400bd0000900024000500014000500000d00000000a000000006,491⟩,
  ⟨[19,19,9],0x10400860048000a,0xbe80004002843000000000,1008⟩,
  ⟨[19,19,19,9],0x4,0x40,1009⟩,
  ⟨[20,19,9],0x8,0x0,1008⟩,
  ⟨[21,19,9],0x8,0x0,1008⟩,
  ⟨[22,19,9],0x8,0x0,1008⟩,
  ⟨[23,19,9],0x8,0x0,1008⟩,
  ⟨[24,19,9],0x7,0x0,1008⟩,
  ⟨[25,19,9],0x7,0x0,1008⟩,
  ⟨[26,19,9],0x7,0x0,1008⟩,
  ⟨[20,9],0x243020501c70189014b010d008f0011,0x14000500014000000000c000000009,491⟩,
  ⟨[20,20,9],0x8,0x0,1018⟩,
  ⟨[21,20,9],0x8,0x0,1018⟩,
  ⟨[22,20,9],0x8,0x0,1018⟩,
  ⟨[23,20,9],0x7,0x0,1018⟩,
  ⟨[24,20,9],0x7,0x0,1018⟩]
def gateData64 : Array RowGate := #[
  ⟨[25,20,9],0x7,0x0,1018⟩,
  ⟨[21,9],0x2830245020701c9018b014d008f0011,0x500014000500014000134000e00000000b,491⟩,
  ⟨[21,21,9],0x8,0x0,1025⟩,
  ⟨[22,21,9],0x7,0x0,1025⟩,
  ⟨[23,21,9],0x7,0x0,1025⟩,
  ⟨[24,21,9],0x7,0x0,1025⟩,
  ⟨[25,21,9],0x7,0x0,1025⟩,
  ⟨[22,9],0x1c501870149010b00cd008f0011,0x10000500014000500014000000000d,491⟩,
  ⟨[22,22,9],0x7,0x0,1031⟩,
  ⟨[23,22,9],0x7,0x0,1031⟩,
  ⟨[24,22,9],0x7,0x0,1031⟩,
  ⟨[25,22,9],0x6,0x0,1031⟩,
  ⟨[23,9],0x1c401860148010a00cc008e0010,0x14000500014000500000f,491⟩,
  ⟨[23,23,9],0x7,0x0,1036⟩,
  ⟨[24,23,9],0x6,0x0,1036⟩,
  ⟨[24,9],0x145010700c9008b004d000f,0x100005000140,491⟩]
def gateData65 : Array RowGate := #[
  ⟨[24,24,9],0x6,0x0,1039⟩,
  ⟨[25,9],0xd,0x0,491⟩,
  ⟨[26,9],0xc,0x0,491⟩,
  ⟨[27,9],0xc,0x0,491⟩,
  ⟨[28,9],0xc,0x0,491⟩,
  ⟨[29,9],0xb,0x0,491⟩,
  ⟨[30,9],0xb,0x0,491⟩,
  ⟨[31,9],0xb,0x0,491⟩,
  ⟨[32,9],0xa,0x0,491⟩,
  ⟨[10],0x1d811d441d071cc9000000000000000000000000000000001c831c461c081bca1b8c00000000000000000000000000001b451b071ac91a8b1a4d1a0f0000000000000000000019c319861948190a18cc188e184f1811000000000000000017c517871749170b16cd164f159214d4141600000000000013c61388134a12ce1210115210d40fd60e980d9900000d450d070cca0c8d0c0f0b520ad409d608d807d9069b059c0546050904cd044f04110354029501d7015900da009c005e001f,0xcd0033300cc8033100cc0032f00cb8032d00cb0032b00ca8032900ca0007500080032700c98032500c900060000c0003000090032300c88032100c800070000ec031f380ec031e40c75103b00c71231b4c0c0001040c69531900c600068000d40317340fc031638c54f03f00c510313440fc00143803000101c051031254028000c04040901448c45700a0003030102c051431000c3c030e00c34004a00c30e04800c2d030a4412000163c04000142005913095404000142805933085c030001008050c01654030001010050e0165cc1da00c00040601440059930600c14030400014030330c08000500c0510004c014000028c0130000000022ff4800002fe4000002fd24bf000a200bec0,0⟩,
  ⟨[11,10],0x158100000000000000000000000000000000000000000000154214c40000000000000000000000000000000000001481144313c5134600000000000000000000000000001301128411c610c8104a0f8d000000000000000000000f020e840e460dc90d4b0c8e0b900a910000000000000a420a0409c7094a08cc084e079106920594049600000442040403c7038a034c02ce021101930114009700580018,0x68000e0005c000e0402c000b0002c034b10034000b08d28000c000b4300a00030134914028000c0c0b453481c0e00347240c003462cd14c02d00d10102d0012c3048000d40343200d40342280d4034130d00d00c00040701438cfcf00a00030101024051004a0024c004a00128033e24128033d2c128033c34138033b3cce9001000050805c28ce5100c00040201428059300c00040401430059533800098000900024000300000033710000000434cd8f00000010e00000010500000cd52004000000,1049⟩,
  ⟨[11,11,10],0x2830245020701ca018d010f009100530013,0xc00030000c000300d38034d00010e00000d307004000000,1050⟩,
  ⟨[11,11,11,10],0x1c40148008b004d000e,0x1800054034f1c02000291028c801d000040,1051⟩,
  ⟨[11,11,11,11,10],0xc2008500480009,0x2a000a8002c000080,1052⟩,
  ⟨[11,11,11,11,11,10],0x8100430005,0x2080050000040,1053⟩,
  ⟨[11,11,11,11,11,11,10],0x3,0x40,1054⟩]
def gateData66 : Array RowGate := #[
  ⟨[12,11,11,11,11,11,10],0x2,0x40,1054⟩,
  ⟨[13,11,11,11,11,11,10],0x2,0x40,1054⟩,
  ⟨[12,11,11,11,11,10],0x430005,0x50000080,1053⟩,
  ⟨[12,12,11,11,11,11,10],0x2,0x40,1058⟩,
  ⟨[13,12,11,11,11,11,10],0x2,0x40,1058⟩,
  ⟨[13,11,11,11,11,10],0x430005,0x2c000080,1053⟩,
  ⟨[13,13,11,11,11,11,10],0x2,0x40,1061⟩,
  ⟨[14,11,11,11,11,10],0x4,0x40,1053⟩,
  ⟨[15,11,11,11,11,10],0x4,0x40,1053⟩,
  ⟨[16,11,11,11,11,10],0x4,0x40,1053⟩,
  ⟨[17,11,11,11,11,10],0x3,0x40,1053⟩,
  ⟨[12,11,11,11,10],0xc1008400470009,0x800108001d000080,1052⟩,
  ⟨[12,12,11,11,11,10],0x430005,0x50000080,1067⟩,
  ⟨[12,12,12,11,11,11,10],0x2,0x40,1068⟩,
  ⟨[13,12,12,11,11,11,10],0x2,0x40,1068⟩,
  ⟨[13,12,11,11,11,10],0x4,0x80,1067⟩]
def gateData67 : Array RowGate := #[
  ⟨[14,12,11,11,11,10],0x4,0x80,1067⟩,
  ⟨[15,12,11,11,11,10],0x4,0x80,1067⟩,
  ⟨[16,12,11,11,11,10],0x3,0x40,1067⟩,
  ⟨[17,12,11,11,11,10],0x3,0x40,1067⟩,
  ⟨[13,11,11,11,10],0x8300450008,0x6c001d000080,1052⟩,
  ⟨[13,13,11,11,11,10],0x4,0x80,1076⟩,
  ⟨[14,13,11,11,11,10],0x4,0x80,1076⟩,
  ⟨[15,13,11,11,11,10],0x3,0x40,1076⟩,
  ⟨[16,13,11,11,11,10],0x3,0x40,1076⟩,
  ⟨[14,11,11,11,10],0x8300450007,0x6c001b000080,1052⟩,
  ⟨[14,14,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[15,14,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[16,14,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[15,11,11,11,10],0x8300450007,0xd40001b000080,1052⟩,
  ⟨[15,15,11,11,11,10],0x3,0x40,1085⟩,
  ⟨[16,15,11,11,11,10],0x3,0x40,1085⟩]
def gateData68 : Array RowGate := #[
  ⟨[16,11,11,11,10],0x6,0x80,1052⟩,
  ⟨[17,11,11,11,10],0x5,0x40,1052⟩,
  ⟨[18,11,11,11,10],0x5,0x40,1052⟩,
  ⟨[19,11,11,11,10],0x5,0x40,1052⟩,
  ⟨[20,11,11,11,10],0x5,0x40,1052⟩,
  ⟨[21,11,11,11,10],0x5,0x40,1052⟩,
  ⟨[12,11,11,10],0x1c30147008a004c000e,0x2f00060035118018000808194301b000040,1051⟩,
  ⟨[12,12,11,11,10],0x8400460008,0xa8001d000080,1094⟩,
  ⟨[12,12,12,11,11,10],0x420004,0x82000080,1095⟩,
  ⟨[12,12,12,12,11,11,10],0x2,0x40,1096⟩,
  ⟨[13,12,12,11,11,10],0x4,0x80,1095⟩,
  ⟨[14,12,12,11,11,10],0x4,0x80,1095⟩,
  ⟨[15,12,12,11,11,10],0x3,0x40,1095⟩,
  ⟨[16,12,12,11,11,10],0x3,0x40,1095⟩,
  ⟨[13,12,11,11,10],0x8300450008,0x74001d000080,1094⟩,
  ⟨[13,13,12,11,11,10],0x4,0x80,1102⟩]
def gateData69 : Array RowGate := #[
  ⟨[14,13,12,11,11,10],0x3,0x40,1102⟩,
  ⟨[15,13,12,11,11,10],0x3,0x40,1102⟩,
  ⟨[16,13,12,11,11,10],0x3,0x40,1102⟩,
  ⟨[14,12,11,11,10],0x8300450007,0x108001d000080,1094⟩,
  ⟨[14,14,12,11,11,10],0x3,0x40,1107⟩,
  ⟨[15,14,12,11,11,10],0x3,0x40,1107⟩,
  ⟨[16,14,12,11,11,10],0x3,0x40,1107⟩,
  ⟨[15,12,11,11,10],0x8100440007,0x18001b000080,1094⟩,
  ⟨[15,15,12,11,11,10],0x3,0x80,1111⟩,
  ⟨[16,12,11,11,10],0x5,0x40,1094⟩,
  ⟨[17,12,11,11,10],0x5,0x40,1094⟩,
  ⟨[18,12,11,11,10],0x5,0x40,1094⟩,
  ⟨[19,12,11,11,10],0x5,0x40,1094⟩,
  ⟨[20,12,11,11,10],0x5,0x80,1094⟩,
  ⟨[13,11,11,10],0x1c201460109004b000d,0x51000bc0352140540006000201029200040,1051⟩,
  ⟨[13,13,11,11,10],0x8300450007,0x20c001d000080,1118⟩]
def gateData70 : Array RowGate := #[
  ⟨[13,13,13,11,11,10],0x3,0x40,1119⟩,
  ⟨[14,13,13,11,11,10],0x3,0x40,1119⟩,
  ⟨[15,13,13,11,11,10],0x3,0x40,1119⟩,
  ⟨[16,13,13,11,11,10],0x3,0x40,1119⟩,
  ⟨[14,13,11,11,10],0x8100440007,0x20001d000080,1118⟩,
  ⟨[14,14,13,11,11,10],0x3,0x80,1124⟩,
  ⟨[15,14,13,11,11,10],0x3,0x80,1124⟩,
  ⟨[15,13,11,11,10],0x8100440007,0x20001b000080,1118⟩,
  ⟨[15,15,13,11,11,10],0x3,0x80,1127⟩,
  ⟨[16,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[17,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[18,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[19,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[20,13,11,11,10],0x4,0x40,1118⟩,
  ⟨[14,11,11,10],0x1050089004b000d,0x5100d4c4018001508015000040,1051⟩,
  ⟨[14,14,11,11,10],0x8200440007,0x1080042000080,1134⟩]
def gateData71 : Array RowGate := #[
  ⟨[14,14,14,11,11,10],0x3,0x40,1135⟩,
  ⟨[15,14,14,11,11,10],0x3,0x80,1135⟩,
  ⟨[15,14,11,11,10],0x8200440006,0x1080042000080,1134⟩,
  ⟨[15,15,14,11,11,10],0x3,0x40,1138⟩,
  ⟨[16,14,11,11,10],0x5,0x80,1134⟩,
  ⟨[17,14,11,11,10],0x5,0x80,1134⟩,
  ⟨[18,14,11,11,10],0x5,0x80,1134⟩,
  ⟨[19,14,11,11,10],0x4,0x40,1134⟩,
  ⟨[20,14,11,11,10],0x4,0x40,1134⟩,
  ⟨[15,11,11,10],0x14300c50048000b,0xdc00190803c00070c01c0006080040,1051⟩,
  ⟨[15,15,11,11,10],0x5,0x80,1145⟩,
  ⟨[16,15,11,11,10],0x5,0x80,1145⟩,
  ⟨[17,15,11,11,10],0x5,0x80,1145⟩,
  ⟨[18,15,11,11,10],0x4,0x80,1145⟩,
  ⟨[19,15,11,11,10],0x4,0x80,1145⟩,
  ⟨[16,11,11,10],0x14200c50048000b,0x6a00064000f0801c0006140040,1051⟩]
def gateData72 : Array RowGate := #[
  ⟨[16,16,11,11,10],0x5,0x80,1151⟩,
  ⟨[17,16,11,11,10],0x4,0x80,1151⟩,
  ⟨[18,16,11,11,10],0x4,0x80,1151⟩,
  ⟨[19,16,11,11,10],0x4,0x80,1151⟩,
  ⟨[17,11,11,10],0x10100c50047000a,0x26c00840003c0007080040,1051⟩,
  ⟨[17,17,11,11,10],0x4,0x80,1156⟩,
  ⟨[18,17,11,11,10],0x4,0x80,1156⟩,
  ⟨[19,17,11,11,10],0x4,0x80,1156⟩,
  ⟨[18,11,11,10],0xc50047000a,0x840003c0007140040,1051⟩,
  ⟨[18,18,11,11,10],0x4,0xa00,1160⟩,
  ⟨[19,11,11,10],0x8,0x40,1051⟩,
  ⟨[20,11,11,10],0x7,0x40,1051⟩,
  ⟨[21,11,11,10],0x7,0x40,1051⟩,
  ⟨[22,11,11,10],0x7,0x40,1051⟩,
  ⟨[23,11,11,10],0x7,0x40,1051⟩,
  ⟨[24,11,11,10],0x6,0x40,1051⟩]
def gateData73 : Array RowGate := #[
  ⟨[12,11,10],0x2c2028402470209018c014e00d000520012,0x30000c03570000c000000d582355000000354280000004080000,1050⟩,
  ⟨[12,12,11,10],0x14201060089004b000d,0x3c0007040540015001d0801b000040,1168⟩,
  ⟨[12,12,12,11,10],0x8300460008,0xa8002c000080,1169⟩,
  ⟨[12,12,12,12,11,10],0x420004,0x50000080,1170⟩,
  ⟨[12,12,12,12,12,11,10],0x2,0x40,1171⟩,
  ⟨[13,12,12,12,11,10],0x4,0x80,1170⟩,
  ⟨[14,12,12,12,11,10],0x3,0x40,1170⟩,
  ⟨[15,12,12,12,11,10],0x3,0x40,1170⟩,
  ⟨[16,12,12,12,11,10],0x3,0x40,1170⟩,
  ⟨[13,12,12,11,10],0x8300450007,0x20c001d000080,1169⟩,
  ⟨[13,13,12,12,11,10],0x3,0x40,1177⟩,
  ⟨[14,13,12,12,11,10],0x3,0x40,1177⟩,
  ⟨[15,13,12,12,11,10],0x3,0x40,1177⟩,
  ⟨[16,13,12,12,11,10],0x3,0x40,1177⟩,
  ⟨[14,12,12,11,10],0x8100440007,0x20001d000080,1169⟩,
  ⟨[14,14,12,12,11,10],0x3,0x80,1182⟩]
def gateData74 : Array RowGate := #[
  ⟨[15,14,12,12,11,10],0x3,0x80,1182⟩,
  ⟨[15,12,12,11,10],0x8100440007,0x20001b000080,1169⟩,
  ⟨[15,15,12,12,11,10],0x3,0x80,1185⟩,
  ⟨[16,12,12,11,10],0x5,0x80,1169⟩,
  ⟨[17,12,12,11,10],0x5,0x80,1169⟩,
  ⟨[18,12,12,11,10],0x5,0x80,1169⟩,
  ⟨[19,12,12,11,10],0x5,0x80,1169⟩,
  ⟨[20,12,12,11,10],0x4,0x40,1169⟩,
  ⟨[13,12,11,10],0x14101050089004b000d,0x1900060001500d60801b000040,1168⟩,
  ⟨[13,13,12,11,10],0x8300450007,0xa8002a000080,1192⟩,
  ⟨[13,13,13,12,11,10],0x3,0x40,1193⟩,
  ⟨[14,13,13,12,11,10],0x3,0x40,1193⟩,
  ⟨[15,13,13,12,11,10],0x3,0x40,1193⟩,
  ⟨[14,13,12,11,10],0x8200440007,0x108001d000080,1192⟩,
  ⟨[14,14,13,12,11,10],0x3,0x40,1197⟩,
  ⟨[15,14,13,12,11,10],0x3,0x80,1197⟩]
def gateData75 : Array RowGate := #[
  ⟨[15,13,12,11,10],0x8200440006,0x108001d000080,1192⟩,
  ⟨[15,15,13,12,11,10],0x3,0x40,1200⟩,
  ⟨[16,13,12,11,10],0x5,0x80,1192⟩,
  ⟨[17,13,12,11,10],0x5,0x80,1192⟩,
  ⟨[18,13,12,11,10],0x5,0x80,1192⟩,
  ⟨[19,13,12,11,10],0x4,0x40,1192⟩,
  ⟨[20,13,12,11,10],0x4,0x40,1192⟩,
  ⟨[14,12,11,10],0x1440088004a000c,0x2f0001c00060c1506015000040,1168⟩,
  ⟨[14,14,12,11,10],0x8100440007,0x20002a000080,1207⟩,
  ⟨[14,14,14,12,11,10],0x3,0x80,1208⟩,
  ⟨[15,14,14,12,11,10],0x3,0x80,1208⟩,
  ⟨[15,14,12,11,10],0x5,0x80,1207⟩,
  ⟨[16,14,12,11,10],0x5,0x80,1207⟩,
  ⟨[17,14,12,11,10],0x5,0x80,1207⟩,
  ⟨[18,14,12,11,10],0x4,0x40,1207⟩,
  ⟨[19,14,12,11,10],0x4,0x40,1207⟩]
def gateData76 : Array RowGate := #[
  ⟨[15,12,11,10],0x18301050048000b,0x3700d64100f0001c20070001810081c0040,1168⟩,
  ⟨[15,15,12,11,10],0x5,0x80,1216⟩,
  ⟨[16,15,12,11,10],0x5,0x80,1216⟩,
  ⟨[17,15,12,11,10],0x4,0x80,1216⟩,
  ⟨[18,15,12,11,10],0x4,0x80,1216⟩,
  ⟨[19,15,12,11,10],0x4,0x80,1216⟩,
  ⟨[16,12,11,10],0x14100c50047000a,0x6a00064000f0401c0006100040,1168⟩,
  ⟨[16,16,12,11,10],0x4,0x80,1222⟩,
  ⟨[17,16,12,11,10],0x4,0x80,1222⟩,
  ⟨[18,16,12,11,10],0x4,0x80,1222⟩,
  ⟨[19,16,12,11,10],0x4,0x80,1222⟩,
  ⟨[17,12,11,10],0x1050047000a,0x190003c400f0001c1006180040,1168⟩,
  ⟨[17,17,12,11,10],0x4,0xa00,1227⟩,
  ⟨[18,17,12,11,10],0x4,0xa00,1227⟩,
  ⟨[18,12,11,10],0xc40046000a,0xdc00190c03c0007100040,1168⟩,
  ⟨[18,18,12,11,10],0x4,0xa00,1230⟩]
def gateData77 : Array RowGate := #[
  ⟨[19,12,11,10],0x7,0x40,1168⟩,
  ⟨[20,12,11,10],0x7,0x40,1168⟩,
  ⟨[21,12,11,10],0x7,0x40,1168⟩,
  ⟨[22,12,11,10],0x7,0x40,1168⟩,
  ⟨[23,12,11,10],0x6,0x40,1168⟩,
  ⟨[24,12,11,10],0x6,0x40,1168⟩,
  ⟨[13,11,10],0x2c202840246020901cb014d009000500011,0x30000c00030000c00030000c000430000000414d68f000000000,1050⟩,
  ⟨[13,13,11,10],0x10400c8004a000c,0x600015000200029180040,1238⟩,
  ⟨[13,13,13,11,10],0x8200440007,0xa8002a000080,1239⟩,
  ⟨[13,13,13,13,11,10],0x3,0x40,1240⟩,
  ⟨[14,13,13,13,11,10],0x3,0x40,1240⟩,
  ⟨[15,13,13,13,11,10],0x3,0x80,1240⟩,
  ⟨[14,13,13,11,10],0x8100440007,0x20002a000080,1239⟩,
  ⟨[14,14,13,13,11,10],0x3,0x80,1244⟩,
  ⟨[15,14,13,13,11,10],0x3,0x80,1244⟩,
  ⟨[15,13,13,11,10],0x5,0x80,1239⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,13,13,11,10],0x5,0x80,1239⟩,
  ⟨[17,13,13,11,10],0x5,0x80,1239⟩,
  ⟨[18,13,13,11,10],0x4,0x40,1239⟩,
  ⟨[19,13,13,11,10],0x4,0x40,1239⟩,
  ⟨[14,13,11,10],0x14300c60049000b,0xf0001c00060801800080c0040,1238⟩,
  ⟨[14,14,13,11,10],0x430006,0x1d000080,1252⟩,
  ⟨[14,14,14,13,11,10],0x3,0x80,1253⟩,
  ⟨[15,14,13,11,10],0x5,0x80,1252⟩,
  ⟨[16,14,13,11,10],0x5,0x80,1252⟩,
  ⟨[17,14,13,11,10],0x4,0x80,1252⟩,
  ⟨[18,14,13,11,10],0x4,0x80,1252⟩,
  ⟨[19,14,13,11,10],0x4,0x80,1252⟩,
  ⟨[15,13,11,10],0x14100c50047000a,0x190003c0007040180008180040,1238⟩,
  ⟨[15,15,13,11,10],0x5,0x80,1260⟩,
  ⟨[16,15,13,11,10],0x4,0x80,1260⟩,
  ⟨[17,15,13,11,10],0x4,0x80,1260⟩]
def gateData79 : Array RowGate := #[
  ⟨[18,15,13,11,10],0x4,0x80,1260⟩,
  ⟨[19,15,13,11,10],0x4,0x80,1260⟩,
  ⟨[16,13,11,10],0x14100c50047000a,0x370003c00071001c00060c0040,1238⟩,
  ⟨[16,16,13,11,10],0x4,0x80,1266⟩,
  ⟨[17,16,13,11,10],0x4,0x80,1266⟩,
  ⟨[18,16,13,11,10],0x4,0x80,1266⟩,
  ⟨[17,13,11,10],0xc40046000a,0x64000f0c01c0006140040,1238⟩,
  ⟨[17,17,13,11,10],0x4,0xa00,1270⟩,
  ⟨[18,17,13,11,10],0x4,0xa00,1270⟩,
  ⟨[18,13,11,10],0xc40046000a,0xdc00190803c00070c0040,1238⟩,
  ⟨[18,18,13,11,10],0x4,0xa00,1273⟩,
  ⟨[19,13,11,10],0x7,0x40,1238⟩,
  ⟨[20,13,11,10],0x7,0x40,1238⟩,
  ⟨[21,13,11,10],0x7,0x40,1238⟩,
  ⟨[22,13,11,10],0x6,0x40,1238⟩,
  ⟨[23,13,11,10],0x6,0x40,1238⟩]
def gateData80 : Array RowGate := #[
  ⟨[24,13,11,10],0x6,0x40,1238⟩,
  ⟨[14,11,10],0x2810243020601c8018a010d00cf00510011,0xc000300d7400030000c000000d70735b000000004280000,1050⟩,
  ⟨[14,14,11,10],0xc300860049000a,0x2f000600015000040,1281⟩,
  ⟨[14,14,14,11,10],0x430005,0x1d000080,1282⟩,
  ⟨[14,14,14,14,11,10],0x2,0x40,1283⟩,
  ⟨[15,14,14,11,10],0x5,0x80,1282⟩,
  ⟨[16,14,14,11,10],0x4,0x40,1282⟩,
  ⟨[17,14,14,11,10],0x4,0x40,1282⟩,
  ⟨[18,14,14,11,10],0x4,0x80,1282⟩,
  ⟨[19,14,14,11,10],0x4,0x80,1282⟩,
  ⟨[15,14,11,10],0x10100c50047000a,0x640007000180008140040,1281⟩,
  ⟨[15,15,14,11,10],0x4,0x80,1290⟩,
  ⟨[16,15,14,11,10],0x4,0x80,1290⟩,
  ⟨[17,15,14,11,10],0x4,0x80,1290⟩,
  ⟨[18,15,14,11,10],0x4,0x80,1290⟩,
  ⟨[16,14,11,10],0x14100c40047000a,0x370003c00070c01c0006080040,1281⟩]
def gateData81 : Array RowGate := #[
  ⟨[16,16,14,11,10],0x4,0x80,1295⟩,
  ⟨[17,16,14,11,10],0x4,0x80,1295⟩,
  ⟨[18,16,14,11,10],0x4,0x80,1295⟩,
  ⟨[17,14,11,10],0xc40046000a,0x64000f0801c0006100040,1281⟩,
  ⟨[17,17,14,11,10],0x4,0x80,1299⟩,
  ⟨[18,17,14,11,10],0x4,0xa00,1299⟩,
  ⟨[18,14,11,10],0x7,0x40,1281⟩,
  ⟨[19,14,11,10],0x7,0x40,1281⟩,
  ⟨[20,14,11,10],0x7,0x40,1281⟩,
  ⟨[21,14,11,10],0x6,0x40,1281⟩,
  ⟨[22,14,11,10],0x6,0x40,1281⟩,
  ⟨[23,14,11,10],0x6,0x40,1281⟩,
  ⟨[15,11,10],0x20201c40188014a010c008e004e0010,0xc00030000c000300d78000400010c000000000,1050⟩,
  ⟨[15,15,11,10],0x10100c40047000a,0x640007000180008100040,1308⟩,
  ⟨[15,15,15,11,10],0x4,0x80,1309⟩,
  ⟨[16,15,15,11,10],0x4,0x80,1309⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,15,15,11,10],0x4,0x80,1309⟩,
  ⟨[18,15,15,11,10],0x4,0x80,1309⟩,
  ⟨[16,15,11,10],0xc40046000a,0x3c00070801c0006040040,1308⟩,
  ⟨[16,16,15,11,10],0x4,0x80,1314⟩,
  ⟨[17,16,15,11,10],0x4,0x80,1314⟩,
  ⟨[18,16,15,11,10],0x4,0xa00,1314⟩,
  ⟨[17,15,11,10],0xc400460009,0x64000f0401c00060c0040,1308⟩,
  ⟨[17,17,15,11,10],0x4,0x80,1318⟩,
  ⟨[18,15,11,10],0x7,0x40,1308⟩,
  ⟨[19,15,11,10],0x7,0x40,1308⟩,
  ⟨[20,15,11,10],0x6,0x40,1308⟩,
  ⟨[21,15,11,10],0x6,0x40,1308⟩,
  ⟨[22,15,11,10],0x6,0x40,1308⟩,
  ⟨[23,15,11,10],0x6,0x40,1308⟩,
  ⟨[16,11,10],0x241020401c70189014b00ce004e000f,0x30000c00030000c036000000035f240000000200000,1050⟩,
  ⟨[16,16,11,10],0x8400460009,0xf0001c1006000040,1326⟩]
def gateData83 : Array RowGate := #[
  ⟨[16,16,16,11,10],0x4,0x80,1327⟩,
  ⟨[17,16,16,11,10],0x4,0x80,1327⟩,
  ⟨[17,16,11,10],0xc400460008,0x2f0001c0006080040,1326⟩,
  ⟨[17,17,16,11,10],0x3,0x40,1330⟩,
  ⟨[18,16,11,10],0x7,0x40,1326⟩,
  ⟨[19,16,11,10],0x6,0x40,1326⟩,
  ⟨[20,16,11,10],0x6,0x40,1326⟩,
  ⟨[21,16,11,10],0x6,0x40,1326⟩,
  ⟨[22,16,11,10],0x6,0x40,1326⟩,
  ⟨[23,16,11,10],0x5,0x40,1326⟩,
  ⟨[17,11,10],0x20101c401870149010b00cd004e000f,0xc00030000c000300d840003000000000280000,1050⟩,
  ⟨[17,17,11,10],0xc400460008,0x3c00070c01c0006040040,1338⟩,
  ⟨[17,17,17,11,10],0x3,0x40,1339⟩,
  ⟨[18,17,11,10],0x6,0x40,1338⟩,
  ⟨[19,17,11,10],0x6,0x40,1338⟩,
  ⟨[20,17,11,10],0x6,0x40,1338⟩]
def gateData84 : Array RowGate := #[
  ⟨[21,17,11,10],0x6,0x40,1338⟩,
  ⟨[22,17,11,10],0x5,0x40,1338⟩,
  ⟨[18,11,10],0x143010500c70089004b000d,0x40000c0004000000000000000,1050⟩,
  ⟨[18,18,11,10],0x6,0x40,1346⟩,
  ⟨[19,18,11,10],0x6,0x40,1346⟩,
  ⟨[20,18,11,10],0x6,0x40,1346⟩,
  ⟨[21,18,11,10],0x5,0x40,1346⟩,
  ⟨[22,18,11,10],0x5,0x40,1346⟩,
  ⟨[19,11,10],0x143010500c70089004b000d,0x40000c0004000000000000000,1050⟩,
  ⟨[19,19,11,10],0x6,0x40,1352⟩,
  ⟨[20,19,11,10],0x5,0x40,1352⟩,
  ⟨[21,19,11,10],0x5,0x40,1352⟩,
  ⟨[22,19,11,10],0x5,0x40,1352⟩,
  ⟨[20,11,10],0x10400c60088004a000c,0x100004000000000000000,1050⟩,
  ⟨[20,20,11,10],0x5,0x40,1357⟩,
  ⟨[21,20,11,10],0x5,0x40,1357⟩]
def gateData85 : Array RowGate := #[
  ⟨[21,11,10],0x10400c60088004a000c,0xc0004000000000000000,1050⟩,
  ⟨[21,21,11,10],0x5,0x40,1360⟩,
  ⟨[22,11,10],0xa,0x0,1050⟩,
  ⟨[23,11,10],0xa,0x0,1050⟩,
  ⟨[24,11,10],0x9,0x0,1050⟩,
  ⟨[25,11,10],0x9,0x0,1050⟩,
  ⟨[26,11,10],0x9,0x0,1050⟩,
  ⟨[27,11,10],0x8,0x0,1050⟩,
  ⟨[28,11,10],0x8,0x0,1050⟩,
  ⟨[12,10],0x12c100000000000000000000000000000000000000001282124311c500000000000000000000000000000000118310c510460f490ecb000000000000000000000e810e030d850d080c8a0bcd0acf09d00000000000000981090308c6084907cb074d06cf05d105130415000003c103840346030902cc024e021001920114009600580018,0x1a00038000e0005c000e040ec000b0002823741002c000a10034000b04028637320090037228dc40027000b4200c000b4303f00dc0703800dbc903800db8b36d300ec009930040d36c3802c000a0403080103c0b4002d0012c2035000d4036b200d4036a280d40369300d4036838030001018050e05c40030001020051000a00030201028051200400098036700024036600014036520d90000000d8ce00000d88e000000103004000000,1049⟩,
  ⟨[12,12,10],0x2c1028402460209018b010e00d000520012,0x300de8000300de4000000de0100400ddcb376000000375280000,1369⟩,
  ⟨[12,12,12,10],0x10200c60089004b000d,0x1c00150006c001b000040,1370⟩,
  ⟨[12,12,12,12,10],0x8300460008,0xa8002c000080,1371⟩,
  ⟨[12,12,12,12,12,10],0x420004,0x50000080,1372⟩,
  ⟨[12,12,12,12,12,12,10],0x2,0x40,1373⟩,
  ⟨[13,12,12,12,12,10],0x3,0x40,1372⟩]
def gateData86 : Array RowGate := #[
  ⟨[14,12,12,12,12,10],0x3,0x40,1372⟩,
  ⟨[15,12,12,12,12,10],0x3,0x40,1372⟩,
  ⟨[16,12,12,12,12,10],0x3,0x40,1372⟩,
  ⟨[13,12,12,12,10],0x8300450007,0xa8001d000080,1371⟩,
  ⟨[13,13,12,12,12,10],0x3,0x40,1379⟩,
  ⟨[14,13,12,12,12,10],0x3,0x40,1379⟩,
  ⟨[15,13,12,12,12,10],0x3,0x40,1379⟩,
  ⟨[14,12,12,12,10],0x8200440007,0x6c001d000080,1371⟩,
  ⟨[14,14,12,12,12,10],0x3,0x40,1383⟩,
  ⟨[15,14,12,12,12,10],0x3,0x80,1383⟩,
  ⟨[15,12,12,12,10],0x8200440006,0x6c001d000080,1371⟩,
  ⟨[15,15,12,12,12,10],0x3,0x40,1386⟩,
  ⟨[16,12,12,12,10],0x5,0x80,1371⟩,
  ⟨[17,12,12,12,10],0x5,0x80,1371⟩,
  ⟨[18,12,12,12,10],0x5,0x80,1371⟩,
  ⟨[19,12,12,12,10],0x4,0x40,1371⟩]
def gateData87 : Array RowGate := #[
  ⟨[20,12,12,12,10],0x4,0x40,1371⟩,
  ⟨[13,12,12,10],0x1050089004b000c,0x60001500194801b000040,1370⟩,
  ⟨[13,13,12,12,10],0x8300450007,0xdec002a000080,1393⟩,
  ⟨[13,13,13,12,12,10],0x3,0x40,1394⟩,
  ⟨[14,13,13,12,12,10],0x3,0x40,1394⟩,
  ⟨[15,13,13,12,12,10],0x3,0x40,1394⟩,
  ⟨[14,13,12,12,10],0x8200440006,0x108002a000080,1393⟩,
  ⟨[14,14,13,12,12,10],0x3,0x40,1398⟩,
  ⟨[15,14,13,12,12,10],0x3,0x40,1398⟩,
  ⟨[15,13,12,12,10],0x5,0x80,1393⟩,
  ⟨[16,13,12,12,10],0x5,0x80,1393⟩,
  ⟨[17,13,12,12,10],0x5,0x80,1393⟩,
  ⟨[18,13,12,12,10],0x4,0x40,1393⟩,
  ⟨[19,13,12,12,10],0x4,0x40,1393⟩,
  ⟨[14,12,12,10],0x14400c60048000b,0x2f0001c00060801800080c0040,1370⟩,
  ⟨[14,14,12,12,10],0x430006,0xa40055080080,1406⟩]
def gateData88 : Array RowGate := #[
  ⟨[14,14,14,12,12,10],0x3,0x80,1407⟩,
  ⟨[15,14,12,12,10],0x5,0x80,1406⟩,
  ⟨[16,14,12,12,10],0x5,0x80,1406⟩,
  ⟨[17,14,12,12,10],0x4,0x40,1406⟩,
  ⟨[18,14,12,12,10],0x4,0x40,1406⟩,
  ⟨[19,14,12,12,10],0x4,0x40,1406⟩,
  ⟨[15,12,12,10],0x14300c50047000a,0x510003c0007040180008180040,1370⟩,
  ⟨[15,15,12,12,10],0x5,0x80,1414⟩,
  ⟨[16,15,12,12,10],0x4,0x40,1414⟩,
  ⟨[17,15,12,12,10],0x4,0x40,1414⟩,
  ⟨[18,15,12,12,10],0x4,0x80,1414⟩,
  ⟨[19,15,12,12,10],0x4,0x80,1414⟩,
  ⟨[16,12,12,10],0x14100c50047000a,0x370003c00071001c00060c0040,1370⟩,
  ⟨[16,16,12,12,10],0x4,0x80,1420⟩,
  ⟨[17,16,12,12,10],0x4,0x80,1420⟩,
  ⟨[18,16,12,12,10],0x4,0x80,1420⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,12,12,10],0xc40046000a,0x64000f0c01c0006140040,1370⟩,
  ⟨[17,17,12,12,10],0x4,0xa00,1424⟩,
  ⟨[18,17,12,12,10],0x4,0xa00,1424⟩,
  ⟨[18,12,12,10],0xc40046000a,0xdc00190803c00070c0040,1370⟩,
  ⟨[18,18,12,12,10],0x4,0xa00,1427⟩,
  ⟨[19,12,12,10],0x7,0x40,1370⟩,
  ⟨[20,12,12,10],0x7,0x40,1370⟩,
  ⟨[21,12,12,10],0x7,0x40,1370⟩,
  ⟨[22,12,12,10],0x6,0x40,1370⟩,
  ⟨[23,12,12,10],0x6,0x40,1370⟩,
  ⟨[24,12,12,10],0x6,0x40,1370⟩,
  ⟨[13,12,10],0x2810243020601c8018a010d00cf00510011,0xc00030000c00030000c000400df0909c000000004140000,1369⟩,
  ⟨[13,13,12,10],0x18400c80049000b,0x7000183006000203065180200029140040,1435⟩,
  ⟨[13,13,13,12,10],0x8200440006,0xa8002c000080,1436⟩,
  ⟨[13,13,13,13,12,10],0x3,0x40,1437⟩,
  ⟨[14,13,13,13,12,10],0x3,0x40,1437⟩]
def gateData90 : Array RowGate := #[
  ⟨[15,13,13,13,12,10],0x3,0x40,1437⟩,
  ⟨[14,13,13,12,10],0x430006,0xa40055080080,1436⟩,
  ⟨[14,14,13,13,12,10],0x3,0x80,1441⟩,
  ⟨[15,13,13,12,10],0x5,0x80,1436⟩,
  ⟨[16,13,13,12,10],0x5,0x80,1436⟩,
  ⟨[17,13,13,12,10],0x4,0x40,1436⟩,
  ⟨[18,13,13,12,10],0x4,0x40,1436⟩,
  ⟨[19,13,13,12,10],0x4,0x40,1436⟩,
  ⟨[14,13,12,10],0xc300860049000a,0x2f000600015000040,1435⟩,
  ⟨[14,14,13,12,10],0x430005,0x1d000080,1448⟩,
  ⟨[14,14,14,13,12,10],0x2,0x40,1449⟩,
  ⟨[15,14,13,12,10],0x5,0x80,1448⟩,
  ⟨[16,14,13,12,10],0x4,0x40,1448⟩,
  ⟨[17,14,13,12,10],0x4,0x40,1448⟩,
  ⟨[18,14,13,12,10],0x4,0x80,1448⟩,
  ⟨[19,14,13,12,10],0x4,0x80,1448⟩]
def gateData91 : Array RowGate := #[
  ⟨[15,13,12,10],0x10100c50047000a,0x640007000180008140040,1435⟩,
  ⟨[15,15,13,12,10],0x4,0x80,1456⟩,
  ⟨[16,15,13,12,10],0x4,0x80,1456⟩,
  ⟨[17,15,13,12,10],0x4,0x80,1456⟩,
  ⟨[18,15,13,12,10],0x4,0x80,1456⟩,
  ⟨[16,13,12,10],0x14100c40047000a,0x370003c00070c01c0006080040,1435⟩,
  ⟨[16,16,13,12,10],0x4,0x80,1461⟩,
  ⟨[17,16,13,12,10],0x4,0x80,1461⟩,
  ⟨[18,16,13,12,10],0x4,0x80,1461⟩,
  ⟨[17,13,12,10],0xc40046000a,0x64000f0801c0006100040,1435⟩,
  ⟨[17,17,13,12,10],0x4,0x80,1465⟩,
  ⟨[18,17,13,12,10],0x4,0xa00,1465⟩,
  ⟨[18,13,12,10],0x7,0x40,1435⟩,
  ⟨[19,13,12,10],0x7,0x40,1435⟩,
  ⟨[20,13,12,10],0x7,0x40,1435⟩,
  ⟨[21,13,12,10],0x6,0x40,1435⟩]
def gateData92 : Array RowGate := #[
  ⟨[22,13,12,10],0x6,0x40,1435⟩,
  ⟨[23,13,12,10],0x6,0x40,1435⟩,
  ⟨[14,12,10],0x24202050188014a010c00ce00500010,0x30000c000300274437e00290037d000000004240000,1369⟩,
  ⟨[14,14,12,10],0xc300850048000a,0x3c0007080180015000040,1474⟩,
  ⟨[14,14,14,12,10],0x430005,0x2c000080,1475⟩,
  ⟨[14,14,14,14,12,10],0x2,0x40,1476⟩,
  ⟨[15,14,14,12,10],0x4,0x40,1475⟩,
  ⟨[16,14,14,12,10],0x4,0x40,1475⟩,
  ⟨[17,14,14,12,10],0x4,0x40,1475⟩,
  ⟨[18,14,14,12,10],0x4,0x40,1475⟩,
  ⟨[15,14,12,10],0x10100c40047000a,0x640007000180008100040,1474⟩,
  ⟨[15,15,14,12,10],0x4,0x80,1482⟩,
  ⟨[16,15,14,12,10],0x4,0x80,1482⟩,
  ⟨[17,15,14,12,10],0x4,0x80,1482⟩,
  ⟨[18,15,14,12,10],0x4,0x80,1482⟩,
  ⟨[16,14,12,10],0xc40046000a,0x3c00070801c0006040040,1474⟩]
def gateData93 : Array RowGate := #[
  ⟨[16,16,14,12,10],0x4,0x80,1487⟩,
  ⟨[17,16,14,12,10],0x4,0x80,1487⟩,
  ⟨[18,16,14,12,10],0x4,0xa00,1487⟩,
  ⟨[17,14,12,10],0xc400460009,0x64000f0401c00060c0040,1474⟩,
  ⟨[17,17,14,12,10],0x4,0x80,1491⟩,
  ⟨[18,14,12,10],0x7,0x40,1474⟩,
  ⟨[19,14,12,10],0x7,0x40,1474⟩,
  ⟨[20,14,12,10],0x6,0x40,1474⟩,
  ⟨[21,14,12,10],0x6,0x40,1474⟩,
  ⟨[22,14,12,10],0x6,0x40,1474⟩,
  ⟨[23,14,12,10],0x6,0x40,1474⟩,
  ⟨[15,12,10],0x20201c401870149010c00ce004e0010,0xc000300e00000300294037f000000000100000,1369⟩,
  ⟨[15,15,12,10],0x14100c40047000a,0x190001c00060c01800080c0040,1499⟩,
  ⟨[15,15,15,12,10],0x4,0x80,1500⟩,
  ⟨[16,15,15,12,10],0x4,0x80,1500⟩,
  ⟨[17,15,15,12,10],0x4,0x80,1500⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,15,15,12,10],0x4,0x80,1500⟩,
  ⟨[16,15,12,10],0x8400460009,0xf0001c1006000040,1499⟩,
  ⟨[16,16,15,12,10],0x4,0x80,1505⟩,
  ⟨[17,16,15,12,10],0x4,0x80,1505⟩,
  ⟨[17,15,12,10],0xc400460008,0x2f0001c0006080040,1499⟩,
  ⟨[17,17,15,12,10],0x3,0x40,1508⟩,
  ⟨[18,15,12,10],0x7,0x40,1499⟩,
  ⟨[19,15,12,10],0x6,0x40,1499⟩,
  ⟨[20,15,12,10],0x6,0x40,1499⟩,
  ⟨[21,15,12,10],0x6,0x40,1499⟩,
  ⟨[22,15,12,10],0x6,0x40,1499⟩,
  ⟨[23,15,12,10],0x5,0x40,1499⟩,
  ⟨[16,12,10],0x281024402060189010b00ce004e000f,0xc000300e0c000400278200000e084381000000004040000,1369⟩,
  ⟨[16,16,12,10],0xc400460009,0x18000180008140040,1516⟩,
  ⟨[16,16,16,12,10],0x4,0x80,1517⟩,
  ⟨[17,16,16,12,10],0x3,0x40,1517⟩]
def gateData95 : Array RowGate := #[
  ⟨[17,16,12,10],0xc400460008,0x2f0001c0006040040,1516⟩,
  ⟨[17,17,16,12,10],0x3,0x40,1520⟩,
  ⟨[18,16,12,10],0x6,0x40,1516⟩,
  ⟨[19,16,12,10],0x6,0x40,1516⟩,
  ⟨[20,16,12,10],0x6,0x40,1516⟩,
  ⟨[21,16,12,10],0x6,0x40,1516⟩,
  ⟨[22,16,12,10],0x5,0x40,1516⟩,
  ⟨[17,12,10],0x143010500c70089004b000d,0x30000c0004000000000000000,1369⟩,
  ⟨[17,17,12,10],0x6,0x40,1527⟩,
  ⟨[18,17,12,10],0x6,0x40,1527⟩,
  ⟨[19,17,12,10],0x6,0x40,1527⟩,
  ⟨[20,17,12,10],0x6,0x40,1527⟩,
  ⟨[21,17,12,10],0x5,0x40,1527⟩,
  ⟨[22,17,12,10],0x5,0x40,1527⟩,
  ⟨[18,12,10],0x143010500c70089004b000d,0x30000c0004000100000000000,1369⟩,
  ⟨[18,18,12,10],0x6,0x40,1534⟩]
def gateData96 : Array RowGate := #[
  ⟨[19,18,12,10],0x6,0x40,1534⟩,
  ⟨[20,18,12,10],0x5,0x40,1534⟩,
  ⟨[21,18,12,10],0x5,0x40,1534⟩,
  ⟨[22,18,12,10],0x5,0x40,1534⟩,
  ⟨[19,12,10],0x10400c60088004a000c,0xc0004000000000000000,1369⟩,
  ⟨[19,19,12,10],0x5,0x40,1540⟩,
  ⟨[20,19,12,10],0x5,0x40,1540⟩,
  ⟨[21,19,12,10],0x5,0x40,1540⟩,
  ⟨[20,12,10],0x10400c60088004a000c,0xc0004000100000000000,1369⟩,
  ⟨[20,20,12,10],0x5,0x40,1544⟩,
  ⟨[21,20,12,10],0x5,0x40,1544⟩,
  ⟨[21,12,10],0x10400c60088004a000c,0xc0004000100000000000,1369⟩,
  ⟨[21,21,12,10],0x5,0x40,1547⟩,
  ⟨[22,12,10],0xa,0x0,1369⟩,
  ⟨[23,12,10],0x9,0x0,1369⟩,
  ⟨[24,12,10],0x9,0x0,1369⟩]
def gateData97 : Array RowGate := #[
  ⟨[25,12,10],0x9,0x0,1369⟩,
  ⟨[26,12,10],0x8,0x0,1369⟩,
  ⟨[27,12,10],0x8,0x0,1369⟩,
  ⟨[28,12,10],0x8,0x0,1369⟩,
  ⟨[13,10],0x12c1128212040000000000000000000000000000000011c1118310c510070f4a0000000000000000000000000f020e840e060d890ccc0c0e0b4f00000000000000000b030ac50a4809ca094c078f0651055204540000040103c303860348030b02cd024f01920113009500560017,0x130004c001a0004c100d00034000e00034101e0c038000d0c078400e000345397240b8000a0009c300a0009c402e00e58802e00e54a3942c0c0039330e48d02400e44d00c380d40068000e003901c0e0038f240e0038e2c028000c080b450102412cc38d34e30e00a0003040102ce2cf38a40028000c18040d04b3802c000a0403080103c010002600e24000900e20038700000038604000038508e11100000010f000000108000000000,1049⟩,
  ⟨[13,13,10],0x20201c50187014a00cc008e00500010,0xc039a0000c00030000003990ce600004000000,1556⟩,
  ⟨[13,13,13,10],0xc300860049000b,0x1c000608054001b000040,1557⟩,
  ⟨[13,13,13,13,10],0x430006,0x2c000080,1558⟩,
  ⟨[13,13,13,13,13,10],0x3,0x80,1559⟩,
  ⟨[14,13,13,13,13,10],0x3,0x80,1559⟩,
  ⟨[14,13,13,13,10],0x430005,0x1d000080,1558⟩,
  ⟨[14,14,13,13,13,10],0x2,0x40,1562⟩,
  ⟨[15,13,13,13,10],0x5,0x80,1558⟩,
  ⟨[16,13,13,13,10],0x4,0x40,1558⟩,
  ⟨[17,13,13,13,10],0x4,0x40,1558⟩,
  ⟨[18,13,13,13,10],0x4,0x80,1558⟩]
def gateData98 : Array RowGate := #[
  ⟨[19,13,13,13,10],0x4,0x80,1558⟩,
  ⟨[14,13,13,10],0xc200850048000a,0xf000180015000040,1557⟩,
  ⟨[14,14,13,13,10],0x430005,0x2c000080,1569⟩,
  ⟨[14,14,14,13,13,10],0x2,0x40,1570⟩,
  ⟨[15,14,13,13,10],0x4,0x80,1569⟩,
  ⟨[16,14,13,13,10],0x4,0x80,1569⟩,
  ⟨[17,14,13,13,10],0x4,0x80,1569⟩,
  ⟨[18,14,13,13,10],0x4,0x80,1569⟩,
  ⟨[15,13,13,10],0x10100c40047000a,0x640007000180008100040,1557⟩,
  ⟨[15,15,13,13,10],0x4,0x80,1576⟩,
  ⟨[16,15,13,13,10],0x4,0x80,1576⟩,
  ⟨[17,15,13,13,10],0x4,0x80,1576⟩,
  ⟨[18,15,13,13,10],0x4,0x80,1576⟩,
  ⟨[16,13,13,10],0xc40046000a,0x3c00070801c0006040040,1557⟩,
  ⟨[16,16,13,13,10],0x4,0x80,1581⟩,
  ⟨[17,16,13,13,10],0x4,0x80,1581⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,16,13,13,10],0x4,0xa00,1581⟩,
  ⟨[17,13,13,10],0xc400460009,0x64039b0401c00060c0040,1557⟩,
  ⟨[17,17,13,13,10],0x4,0x80,1585⟩,
  ⟨[18,13,13,10],0x7,0x40,1557⟩,
  ⟨[19,13,13,10],0x7,0x40,1557⟩,
  ⟨[20,13,13,10],0x6,0x40,1557⟩,
  ⟨[21,13,13,10],0x6,0x40,1557⟩,
  ⟨[22,13,13,10],0x6,0x40,1557⟩,
  ⟨[23,13,13,10],0x6,0x40,1557⟩,
  ⟨[14,13,10],0x2820244020701c9014c00ce004e0010,0xe8403a000e7c039e00010039d20000039c0400000001c0000,1556⟩,
  ⟨[14,14,13,10],0xc100840047000a,0xf000180008000040,1593⟩,
  ⟨[14,14,14,13,10],0x4,0x80,1594⟩,
  ⟨[15,14,14,13,10],0x4,0x80,1594⟩,
  ⟨[16,14,14,13,10],0x4,0x80,1594⟩,
  ⟨[17,14,14,13,10],0x4,0x80,1594⟩,
  ⟨[18,14,14,13,10],0x4,0x80,1594⟩]
def gateData100 : Array RowGate := #[
  ⟨[15,14,13,10],0x14100c40047000a,0x190001c00060c01800080c0040,1593⟩,
  ⟨[15,15,14,13,10],0x4,0x80,1600⟩,
  ⟨[16,15,14,13,10],0x4,0x80,1600⟩,
  ⟨[17,15,14,13,10],0x4,0x80,1600⟩,
  ⟨[18,15,14,13,10],0x4,0x80,1600⟩,
  ⟨[16,14,13,10],0x8400460009,0xf0001c1006000040,1593⟩,
  ⟨[16,16,14,13,10],0x4,0x80,1605⟩,
  ⟨[17,16,14,13,10],0x4,0x80,1605⟩,
  ⟨[17,14,13,10],0xc400460008,0x2f0001c0006080040,1593⟩,
  ⟨[17,17,14,13,10],0x3,0x40,1608⟩,
  ⟨[18,14,13,10],0x7,0x40,1593⟩,
  ⟨[19,14,13,10],0x6,0x40,1593⟩,
  ⟨[20,14,13,10],0x6,0x40,1593⟩,
  ⟨[21,14,13,10],0x6,0x40,1593⟩,
  ⟨[22,14,13,10],0x6,0x40,1593⟩,
  ⟨[23,14,13,10],0x5,0x40,1593⟩]
def gateData101 : Array RowGate := #[
  ⟨[15,13,10],0x20101c301860148010a008d004d000f,0xc000300e9003a30000c000400e88b000000000,1556⟩,
  ⟨[15,15,13,10],0xc400460009,0x1c0006080180008080040,1616⟩,
  ⟨[15,15,15,13,10],0x4,0x80,1617⟩,
  ⟨[16,15,15,13,10],0x4,0x80,1617⟩,
  ⟨[17,15,15,13,10],0x4,0x80,1617⟩,
  ⟨[16,15,13,10],0xc400460009,0x18000180008140040,1616⟩,
  ⟨[16,16,15,13,10],0x4,0x80,1621⟩,
  ⟨[17,16,15,13,10],0x3,0x40,1621⟩,
  ⟨[17,15,13,10],0xc200450008,0xf0001c0006040040,1616⟩,
  ⟨[17,17,15,13,10],0x3,0x80,1624⟩,
  ⟨[18,15,13,10],0x6,0x40,1616⟩,
  ⟨[19,15,13,10],0x6,0x40,1616⟩,
  ⟨[20,15,13,10],0x6,0x40,1616⟩,
  ⟨[21,15,13,10],0x6,0x40,1616⟩,
  ⟨[22,15,13,10],0x5,0x40,1616⟩,
  ⟨[16,13,10],0x20301c50188010a008d004d000e,0xea403a800e9c000000e98400000e947004000000,1556⟩]
def gateData102 : Array RowGate := #[
  ⟨[16,16,13,10],0xc400460008,0x18000180008100040,1631⟩,
  ⟨[16,16,16,13,10],0x3,0x40,1632⟩,
  ⟨[17,16,16,13,10],0x3,0x40,1632⟩,
  ⟨[17,16,13,10],0x6,0x40,1631⟩,
  ⟨[18,16,13,10],0x6,0x40,1631⟩,
  ⟨[19,16,13,10],0x6,0x40,1631⟩,
  ⟨[20,16,13,10],0x6,0x40,1631⟩,
  ⟨[21,16,13,10],0x5,0x40,1631⟩,
  ⟨[22,16,13,10],0x5,0x40,1631⟩,
  ⟨[17,13,10],0x143010500c70089004b000d,0x30000c0003000100000000000,1556⟩,
  ⟨[17,17,13,10],0x6,0x40,1641⟩,
  ⟨[18,17,13,10],0x6,0x40,1641⟩,
  ⟨[19,17,13,10],0x6,0x40,1641⟩,
  ⟨[20,17,13,10],0x5,0x40,1641⟩,
  ⟨[21,17,13,10],0x5,0x40,1641⟩,
  ⟨[22,17,13,10],0x5,0x40,1641⟩]
def gateData103 : Array RowGate := #[
  ⟨[18,13,10],0x1830145010700c9004b000d,0xc00030000c0004000000000140000,1556⟩,
  ⟨[18,18,13,10],0x6,0x40,1648⟩,
  ⟨[19,18,13,10],0x5,0x40,1648⟩,
  ⟨[20,18,13,10],0x5,0x40,1648⟩,
  ⟨[21,18,13,10],0x5,0x40,1648⟩,
  ⟨[19,13,10],0x10400c60088004a000c,0xc0009000100000000000,1556⟩,
  ⟨[19,19,13,10],0x5,0x40,1653⟩,
  ⟨[20,19,13,10],0x5,0x40,1653⟩,
  ⟨[21,19,13,10],0x5,0x40,1653⟩,
  ⟨[20,13,10],0x10400c60088004a000c,0xc0003000100000000000,1556⟩,
  ⟨[20,20,13,10],0x5,0x40,1657⟩,
  ⟨[21,20,13,10],0x5,0x40,1657⟩,
  ⟨[21,13,10],0xa,0x0,1556⟩,
  ⟨[22,13,10],0x9,0x0,1556⟩,
  ⟨[23,13,10],0x9,0x0,1556⟩,
  ⟨[24,13,10],0x9,0x0,1556⟩]
def gateData104 : Array RowGate := #[
  ⟨[25,13,10],0x8,0x0,1556⟩,
  ⟨[26,13,10],0x8,0x0,1556⟩,
  ⟨[27,13,10],0x8,0x0,1556⟩,
  ⟨[14,10],0xf410ec30000000000000000000000000000000000000e420e030dc60d080000000000000000000000000cc10c830bc60ac80a4a098d08ce000000000000000008820845080707c9074c06ce059004520393000000000343030502c8028a024c01cf01910113009500550016,0x1c00088001c0805c000e0418c03be0004c0017080387040000c0000b0008c43bd14034000b0808c53bc1c0ac03bb2409003ba2cee4c02000ee0c3b73409c03b6000e000460011803b52c11803b43402c000a0803093b338ec8f00b00028400c2cec503b04402c000a18030d02600ebc00090002403ae0001403ad28eb003ab00ea9200000010c000000000,1049⟩,
  ⟨[14,14,10],0x1c101840146010900cb008e004e000f,0x30000c00030027c000300efc0004000000,1667⟩,
  ⟨[14,14,14,10],0x10200c40047000a,0x1c0006000200029180040,1668⟩,
  ⟨[14,14,14,14,10],0x4,0x40,1669⟩,
  ⟨[15,14,14,14,10],0x4,0x80,1669⟩,
  ⟨[16,14,14,14,10],0x4,0x80,1669⟩,
  ⟨[17,14,14,14,10],0x4,0x80,1669⟩,
  ⟨[18,14,14,14,10],0x4,0x80,1669⟩,
  ⟨[15,14,14,10],0xc400460009,0x1c0006080180008080040,1668⟩,
  ⟨[15,15,14,14,10],0x4,0x80,1675⟩,
  ⟨[16,15,14,14,10],0x4,0x80,1675⟩,
  ⟨[17,15,14,14,10],0x4,0x80,1675⟩,
  ⟨[16,14,14,10],0xc400460009,0x18000180008140040,1668⟩]
def gateData105 : Array RowGate := #[
  ⟨[16,16,14,14,10],0x4,0x80,1679⟩,
  ⟨[17,16,14,14,10],0x3,0x40,1679⟩,
  ⟨[17,14,14,10],0xc400460008,0x2f0001c0006040040,1668⟩,
  ⟨[17,17,14,14,10],0x3,0x40,1682⟩,
  ⟨[18,14,14,10],0x6,0x40,1668⟩,
  ⟨[19,14,14,10],0x6,0x40,1668⟩,
  ⟨[20,14,14,10],0x6,0x40,1668⟩,
  ⟨[21,14,14,10],0x6,0x40,1668⟩,
  ⟨[22,14,14,10],0x5,0x40,1668⟩,
  ⟨[15,14,10],0x24302060188010a00cd004d000f,0x3c400f0c000400f08100300f0483c0000000000080000,1667⟩,
  ⟨[15,15,14,10],0x10400860009,0x7000181006000201001000043,1689⟩,
  ⟨[15,15,15,14,10],0x4,0x80,1690⟩,
  ⟨[16,15,15,14,10],0x4,0x80,1690⟩,
  ⟨[17,15,15,14,10],0x3,0x40,1690⟩,
  ⟨[16,15,14,10],0xc400460008,0x18000180008100040,1689⟩,
  ⟨[16,16,15,14,10],0x3,0x40,1694⟩]
def gateData106 : Array RowGate := #[
  ⟨[17,16,15,14,10],0x3,0x40,1694⟩,
  ⟨[17,15,14,10],0x6,0x40,1689⟩,
  ⟨[18,15,14,10],0x6,0x40,1689⟩,
  ⟨[19,15,14,10],0x6,0x40,1689⟩,
  ⟨[20,15,14,10],0x6,0x40,1689⟩,
  ⟨[21,15,14,10],0x5,0x40,1689⟩,
  ⟨[22,15,14,10],0x5,0x40,1689⟩,
  ⟨[16,14,10],0x20101c40148010a00cc004c000d,0xc03c80001003c704f1803c5000000000140000,1667⟩,
  ⟨[16,16,14,10],0xc300450007,0x70001800080c0040,1703⟩,
  ⟨[16,16,16,14,10],0x3,0x40,1704⟩,
  ⟨[17,16,14,10],0x6,0x40,1703⟩,
  ⟨[18,16,14,10],0x6,0x40,1703⟩,
  ⟨[19,16,14,10],0x6,0x40,1703⟩,
  ⟨[20,16,14,10],0x5,0x40,1703⟩,
  ⟨[21,16,14,10],0x5,0x40,1703⟩,
  ⟨[22,16,14,10],0x5,0x40,1703⟩]
def gateData107 : Array RowGate := #[
  ⟨[17,14,10],0x143010500c70089004b000d,0x3c90000c0003000100000000000,1667⟩,
  ⟨[17,17,14,10],0x6,0x40,1712⟩,
  ⟨[18,17,14,10],0x6,0x40,1712⟩,
  ⟨[19,17,14,10],0x5,0x40,1712⟩,
  ⟨[20,17,14,10],0x5,0x40,1712⟩,
  ⟨[21,17,14,10],0x5,0x40,1712⟩,
  ⟨[18,14,10],0x10400c60088004a000c,0xc0003000100000000000,1667⟩,
  ⟨[18,18,14,10],0x5,0x40,1718⟩,
  ⟨[19,18,14,10],0x5,0x40,1718⟩,
  ⟨[20,18,14,10],0x5,0x40,1718⟩,
  ⟨[21,18,14,10],0x5,0x40,1718⟩,
  ⟨[19,14,10],0x10400c60088004a000c,0xc0003000100000000000,1667⟩,
  ⟨[19,19,14,10],0x5,0x40,1723⟩,
  ⟨[20,19,14,10],0x5,0x40,1723⟩,
  ⟨[21,19,14,10],0x5,0x40,1723⟩,
  ⟨[20,14,10],0x10400c60088004a000c,0xc00030000c0000000000,1667⟩]
def gateData108 : Array RowGate := #[
  ⟨[20,20,14,10],0x5,0x40,1727⟩,
  ⟨[21,14,10],0x9,0x0,1667⟩,
  ⟨[22,14,10],0x9,0x0,1667⟩,
  ⟨[23,14,10],0x9,0x0,1667⟩,
  ⟨[24,14,10],0x8,0x0,1667⟩,
  ⟨[25,14,10],0x8,0x0,1667⟩,
  ⟨[26,14,10],0x8,0x0,1667⟩,
  ⟨[27,14,10],0x8,0x0,1667⟩,
  ⟨[15,10],0xd0200000000000000000000000000000000000000000cc30c850c4700000000000000000000000000000c020bc40ac709c9094b088d00000000000000000841080407c60788074a06cd064e0550045200000000040203c40387034902cc028e01d0015200d400550017,0x33000e813d600f54003900034000d00038000d0807853d418038000d1007863d3200d803d22807c03d12cf40c023000b8002e000b8003c000f003cf300ac000c34034000b0c028900c3c034000b14028b00c44010000300f3800090000003cd14f30000500000a3cb3000003ca100000004400000000080000,1049⟩,
  ⟨[15,15,10],0x20201c40187010900cc008d0010,0xf7003db00f6803d900f6083d7000100000000003,1736⟩,
  ⟨[15,15,15,10],0x8400460009,0x54001b000080,1737⟩,
  ⟨[15,15,15,15,10],0x4,0x80,1738⟩,
  ⟨[16,15,15,15,10],0x3,0x40,1738⟩,
  ⟨[17,15,15,15,10],0x3,0x40,1738⟩,
  ⟨[16,15,15,10],0xc300450007,0x180001800080c0040,1737⟩,
  ⟨[16,16,15,15,10],0x3,0x40,1742⟩]
def gateData109 : Array RowGate := #[
  ⟨[17,15,15,10],0x6,0x40,1737⟩,
  ⟨[18,15,15,10],0x6,0x40,1737⟩,
  ⟨[19,15,15,10],0x6,0x40,1737⟩,
  ⟨[20,15,15,10],0x5,0x40,1737⟩,
  ⟨[21,15,15,10],0x5,0x40,1737⟩,
  ⟨[22,15,15,10],0x5,0x40,1737⟩,
  ⟨[16,15,10],0x20101c40187010900cb004c000d,0xf8403e000f7c000400f7843dd000000000100000,1736⟩,
  ⟨[16,16,15,10],0xc300450007,0x1c0006080180008080040,1750⟩,
  ⟨[16,16,16,15,10],0x3,0x40,1751⟩,
  ⟨[17,16,15,10],0x6,0x40,1750⟩,
  ⟨[18,16,15,10],0x6,0x40,1750⟩,
  ⟨[19,16,15,10],0x5,0x40,1750⟩,
  ⟨[20,16,15,10],0x5,0x40,1750⟩,
  ⟨[21,16,15,10],0x5,0x40,1750⟩,
  ⟨[17,15,10],0x142010400c60088004a000c,0x30000c0003000100000000000,1736⟩,
  ⟨[17,17,15,10],0x6,0x40,1758⟩]
def gateData110 : Array RowGate := #[
  ⟨[18,17,15,10],0x5,0x40,1758⟩,
  ⟨[19,17,15,10],0x5,0x40,1758⟩,
  ⟨[20,17,15,10],0x5,0x40,1758⟩,
  ⟨[21,17,15,10],0x5,0x40,1758⟩,
  ⟨[18,15,10],0x10400c60088004a000c,0xc00030000c0000000000,1736⟩,
  ⟨[18,18,15,10],0x5,0x40,1764⟩,
  ⟨[19,18,15,10],0x5,0x40,1764⟩,
  ⟨[20,18,15,10],0x5,0x40,1764⟩,
  ⟨[21,18,15,10],0x5,0x40,1764⟩,
  ⟨[19,15,10],0x10400c60088004a000c,0xf8800a00000c0004000000,1736⟩,
  ⟨[19,19,15,10],0x5,0x40,1769⟩,
  ⟨[20,19,15,10],0x5,0x40,1769⟩,
  ⟨[20,15,10],0xc500870049000b,0x30000c0000000000,1736⟩,
  ⟨[20,20,15,10],0x4,0x40,1772⟩,
  ⟨[21,15,10],0x9,0x0,1736⟩,
  ⟨[22,15,10],0x9,0x0,1736⟩]
def gateData111 : Array RowGate := #[
  ⟨[23,15,10],0x8,0x0,1736⟩,
  ⟨[24,15,10],0x8,0x0,1736⟩,
  ⟨[25,15,10],0x8,0x0,1736⟩,
  ⟨[26,15,10],0x8,0x0,1736⟩,
  ⟨[27,15,10],0x7,0x0,1736⟩,
  ⟨[16,10],0xc820c440c0600000000000000000000000000000bc10b830b060a08090a080b000000000000000007c10743070506c7064a05cc050e048f0391000000000342030402c60289020b01cd018f0151009300530014,0xfcc03f200198000e00038003600fc4501700038403118fc070130005c100e18fbc90130005c300e20fb8a3ed000780023080ac002b000ac03ec240ac03eb2c09003ea30fa4d02000028d00e00034300b24028f00900fa0002600f9c000000f9833e500f9003e3000000000100011000000000,1049⟩,
  ⟨[16,16,10],0x1810144010600c9008b004c000d,0xfe003f700fd803f500fd00004000000,1781⟩,
  ⟨[16,16,16,10],0xc300450007,0x1c0054040180008040040,1782⟩,
  ⟨[16,16,16,16,10],0x3,0x40,1783⟩,
  ⟨[17,16,16,10],0x6,0x40,1782⟩,
  ⟨[18,16,16,10],0x5,0x40,1782⟩,
  ⟨[19,16,16,10],0x5,0x40,1782⟩,
  ⟨[20,16,16,10],0x5,0x40,1782⟩,
  ⟨[21,16,16,10],0x5,0x40,1782⟩,
  ⟨[17,16,10],0x10400c60088004a000c,0xfec03fa00fe40000000000,1781⟩,
  ⟨[17,17,16,10],0x5,0x40,1790⟩]
def gateData112 : Array RowGate := #[
  ⟨[18,17,16,10],0x5,0x40,1790⟩,
  ⟨[19,17,16,10],0x5,0x40,1790⟩,
  ⟨[20,17,16,10],0x5,0x40,1790⟩,
  ⟨[21,17,16,10],0x5,0x40,1790⟩,
  ⟨[18,16,10],0x10400c60088004a000c,0xff803fd00ff00000000000,1781⟩,
  ⟨[18,18,16,10],0x5,0x40,1796⟩,
  ⟨[19,18,16,10],0x5,0x40,1796⟩,
  ⟨[20,18,16,10],0x5,0x40,1796⟩,
  ⟨[19,16,10],0x10300c500870049000b,0xc00030000c0000000000,1781⟩,
  ⟨[19,19,16,10],0x5,0x40,1800⟩,
  ⟨[20,19,16,10],0x4,0x40,1800⟩,
  ⟨[20,16,10],0xc400860048000a,0x30000c0000000000,1781⟩,
  ⟨[20,20,16,10],0x4,0x40,1803⟩,
  ⟨[21,16,10],0x9,0x0,1781⟩,
  ⟨[22,16,10],0x8,0x0,1781⟩,
  ⟨[23,16,10],0x8,0x0,1781⟩]
def gateData113 : Array RowGate := #[
  ⟨[24,16,10],0x8,0x0,1781⟩,
  ⟨[25,16,10],0x8,0x0,1781⟩,
  ⟨[26,16,10],0x7,0x0,1781⟩,
  ⟨[17,10],0xb030ac5000000000000000000000000000000000a820a0409c60908084a000000000000000000000803074506c7064905cb054d048f03d100000000000003820344030702c9028b020e018f00d200520014,0x102000760005c0013001b810440006800130805c601a0004c4017200ac000d000781407100d00406180d00405200d00404280d0040330080040235004e01f0002cd40040010000400024000900024000000ffc800500000b0000000070043c00000000c0000,1049⟩,
  ⟨[17,17,10],0x144010600c8004a000c,0x40b010280409000000000100000,1811⟩,
  ⟨[17,17,17,10],0x5,0x40,1812⟩,
  ⟨[18,17,17,10],0x5,0x40,1812⟩,
  ⟨[19,17,17,10],0x5,0x40,1812⟩,
  ⟨[20,17,17,10],0x5,0x40,1812⟩,
  ⟨[18,17,10],0x10300c500870049000b,0x1038040d010300000000000,1811⟩,
  ⟨[18,18,17,10],0x5,0x40,1817⟩,
  ⟨[19,18,17,10],0x5,0x40,1817⟩,
  ⟨[20,18,17,10],0x4,0x40,1817⟩,
  ⟨[19,17,10],0xc400860048000a,0x30000c0000000000,1811⟩,
  ⟨[19,19,17,10],0x4,0x40,1821⟩,
  ⟨[20,19,17,10],0x4,0x40,1821⟩]
def gateData114 : Array RowGate := #[
  ⟨[20,17,10],0x9,0x0,1811⟩,
  ⟨[21,17,10],0x8,0x0,1811⟩,
  ⟨[22,17,10],0x8,0x0,1811⟩,
  ⟨[23,17,10],0x8,0x0,1811⟩,
  ⟨[24,17,10],0x8,0x0,1811⟩,
  ⟨[25,17,10],0x7,0x0,1811⟩,
  ⟨[26,17,10],0x7,0x0,1811⟩,
  ⟨[18,10],0xac20a84000000000000000000000000000000000a4109c30945088707890000000000000000000007420704064605c8054a04cc044e0350000000000000030102c302880249020b01cd018e011000910013,0x1064041804214001300068005b04068005b08070001a0804c602200070101a1004c8034000d0000e000c41417140d804161c0d80415240d804142c0d8041334084041235044e4103c01000040103c000900024000900024000000000a000000006000000002,1049⟩,
  ⟨[18,18,10],0x10300c500870049000b,0x1070041b010680000000000,1831⟩,
  ⟨[18,18,18,10],0x5,0x40,1832⟩,
  ⟨[19,18,18,10],0x4,0x40,1832⟩,
  ⟨[20,18,18,10],0x4,0x40,1832⟩,
  ⟨[19,18,10],0xc400860048000a,0x41d002840000000000,1831⟩,
  ⟨[19,19,18,10],0x4,0x40,1836⟩,
  ⟨[20,18,10],0x8,0x0,1831⟩,
  ⟨[21,18,10],0x8,0x0,1831⟩]
def gateData115 : Array RowGate := #[
  ⟨[22,18,10],0x8,0x0,1831⟩,
  ⟨[23,18,10],0x8,0x0,1831⟩,
  ⟨[24,18,10],0x7,0x0,1831⟩,
  ⟨[25,18,10],0x7,0x0,1831⟩,
  ⟨[26,18,10],0x7,0x0,1831⟩,
  ⟨[19,10],0x883000000000000000000000000000000000000000008040746064800000000000000000000060105c30545050704c9044b03cd030f000000000000000002c202870249020a01cc018e010f00900012,0x45000f81061001903022000703064100c800220807054251d09000360003800311010c004300124042328124042230084042135080e0040107c000900024000901078000500000c000000009000000005,1049⟩,
  ⟨[19,19,10],0xc400860048000a,0xc0427050980000000000,1845⟩,
  ⟨[19,19,19,10],0x4,0x40,1846⟩,
  ⟨[20,19,10],0x8,0x0,1845⟩,
  ⟨[21,19,10],0x8,0x0,1845⟩,
  ⟨[22,19,10],0x8,0x0,1845⟩,
  ⟨[23,19,10],0x7,0x0,1845⟩,
  ⟨[24,19,10],0x7,0x0,1845⟩,
  ⟨[25,19,10],0x7,0x0,1845⟩,
  ⟨[20,10],0x243020501c70189014b010d008f0011,0x400014000500014000000000b000000008,1049⟩,
  ⟨[20,20,10],0x8,0x0,1854⟩]
def gateData116 : Array RowGate := #[
  ⟨[21,20,10],0x8,0x0,1854⟩,
  ⟨[22,20,10],0x7,0x0,1854⟩,
  ⟨[23,20,10],0x7,0x0,1854⟩,
  ⟨[24,20,10],0x7,0x0,1854⟩,
  ⟨[25,20,10],0x7,0x0,1854⟩,
  ⟨[21,10],0x20501c70189014b010d008f0011,0x400024000500014000100000d00000000a,1049⟩,
  ⟨[21,21,10],0x7,0x0,1861⟩,
  ⟨[22,21,10],0x7,0x0,1861⟩,
  ⟨[23,21,10],0x7,0x0,1861⟩,
  ⟨[24,21,10],0x7,0x0,1861⟩,
  ⟨[25,21,10],0x6,0x0,1861⟩,
  ⟨[22,10],0x1c401860148010a00cc008e0010,0x10000500014000000000c,1049⟩,
  ⟨[22,22,10],0x7,0x0,1867⟩,
  ⟨[23,22,10],0x7,0x0,1867⟩,
  ⟨[24,22,10],0x6,0x0,1867⟩,
  ⟨[23,10],0x1850147010900cb008d000f,0x400014000500000e,1049⟩]
def gateData117 : Array RowGate := #[
  ⟨[23,23,10],0x6,0x0,1871⟩,
  ⟨[24,23,10],0x6,0x0,1871⟩,
  ⟨[24,10],0x145010700c9008b004d000f,0x100005000140,1049⟩,
  ⟨[24,24,10],0x6,0x0,1874⟩,
  ⟨[25,10],0xc,0x0,1049⟩,
  ⟨[26,10],0xc,0x0,1049⟩,
  ⟨[27,10],0xc,0x0,1049⟩,
  ⟨[28,10],0xb,0x0,1049⟩,
  ⟨[29,10],0xb,0x0,1049⟩,
  ⟨[30,10],0xb,0x0,1049⟩,
  ⟨[31,10],0xa,0x0,1049⟩,
  ⟨[32,10],0xa,0x0,1049⟩,
  ⟨[11],0x1c421c051bc8000000000000000000000000000000001b821b451b061aca1a8b00000000000000000000000000001a431a0619c8198a194c190e0000000000000000000018c218841847180917cb178d174e1710000000000000000016c316861648160a15cc158d1510149213d400000000000013851347130912cc124e119110d310150ed70d9900000d440d060cc90c8c0c0e0b510a9309d508d70799065a051c04c50487044b040e03900312029402160198011a009c005d001e,0x1190046305188046101180045f01178045d01170045b011680459011600457001dc04560115404540114c0452001d400200007c045101140044f011380060000c0003001134f0240113110240112d244a4d12404480111c0446000ec0445340ec04443d10d003b011091441480ec00103d101400b00028200c24041143f5802c000a10030b0104d0f9843d010f0043b010e80035010e4d03f010e0f437400fc0436450d5203f00050e43450030001020051043358028000c04040a014490c9800a00030301030051443164028000c14040e014590c1b42f010b8042d00014042c010acf005010a8f005000010000000008000000001000010a50000010a0f000000000,0⟩,
  ⟨[11,11],0x118111430000000000000000000000000000000000000000110210841005000000000000000000000000000000000f830f440ec60e480dcb000000000000000000000d810d030c850c470c0a0bcc0b4f0a510000000000000a0109c30986094808cb084d07cf06d10594049600000441040403c60389034b030d025001d2015400d600580018,0x38000e0002c000b011cc300d0002c100c000b4200c00028000c08028000c100ec0472291c4002d0012c20100012c304e00138004e00138047038030001020050f46f4012c004a00128004a00138046e28128046d30128046c3804000141c170946b400300010040509016491a9300c0004030142c0594469000980009000240009011a00000000102467340000466100000004380000004140000465300000,1884⟩,
  ⟨[11,11,11],0x242020401c60189014b010e009000520013,0x30000c00030000c0003011d0000400010e004000000,1885⟩,
  ⟨[11,11,11,11],0x1c3018700ca008c000e,0x150006c0008000a430a3180740001000045,1886⟩]
def gateData118 : Array RowGate := #[
  ⟨[11,11,11,11,11],0xc1008400470009,0x29000b0002c000080,1887⟩,
  ⟨[11,11,11,11,11,11],0x430005,0x50000080,1888⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0x40,1889⟩,
  ⟨[12,11,11,11,11,11,11],0x2,0x40,1889⟩,
  ⟨[13,11,11,11,11,11,11],0x2,0x40,1889⟩,
  ⟨[12,11,11,11,11,11],0x430005,0x50000080,1888⟩,
  ⟨[12,12,11,11,11,11,11],0x2,0x40,1893⟩,
  ⟨[13,12,11,11,11,11,11],0x2,0x40,1893⟩,
  ⟨[13,11,11,11,11,11],0x4,0x80,1888⟩,
  ⟨[14,11,11,11,11,11],0x4,0x80,1888⟩,
  ⟨[15,11,11,11,11,11],0x4,0x80,1888⟩,
  ⟨[16,11,11,11,11,11],0x3,0x40,1888⟩,
  ⟨[17,11,11,11,11,11],0x3,0x40,1888⟩,
  ⟨[12,11,11,11,11],0x8400460008,0xa8001d000080,1887⟩,
  ⟨[12,12,11,11,11,11],0x420004,0x82000080,1901⟩,
  ⟨[12,12,12,11,11,11,11],0x2,0x40,1902⟩]
def gateData119 : Array RowGate := #[
  ⟨[13,12,11,11,11,11],0x4,0x80,1901⟩,
  ⟨[14,12,11,11,11,11],0x4,0x80,1901⟩,
  ⟨[15,12,11,11,11,11],0x3,0x40,1901⟩,
  ⟨[16,12,11,11,11,11],0x3,0x40,1901⟩,
  ⟨[13,11,11,11,11],0x8300450008,0x74001d000080,1887⟩,
  ⟨[13,13,11,11,11,11],0x4,0x80,1908⟩,
  ⟨[14,13,11,11,11,11],0x3,0x40,1908⟩,
  ⟨[15,13,11,11,11,11],0x3,0x40,1908⟩,
  ⟨[16,13,11,11,11,11],0x3,0x40,1908⟩,
  ⟨[14,11,11,11,11],0x8300450007,0x108001d000080,1887⟩,
  ⟨[14,14,11,11,11,11],0x3,0x40,1913⟩,
  ⟨[15,14,11,11,11,11],0x3,0x40,1913⟩,
  ⟨[16,14,11,11,11,11],0x3,0x40,1913⟩,
  ⟨[15,11,11,11,11],0x8100440007,0x18001b000080,1887⟩,
  ⟨[15,15,11,11,11,11],0x3,0x80,1917⟩,
  ⟨[16,11,11,11,11],0x5,0x40,1887⟩]
def gateData120 : Array RowGate := #[
  ⟨[17,11,11,11,11],0x5,0x40,1887⟩,
  ⟨[18,11,11,11,11],0x5,0x40,1887⟩,
  ⟨[19,11,11,11,11],0x5,0x40,1887⟩,
  ⟨[20,11,11,11,11],0x5,0x80,1887⟩,
  ⟨[12,11,11,11],0x14201060089004b000d,0x3c0007040540015001d0801b000040,1886⟩,
  ⟨[12,12,11,11,11],0x8300460008,0xa8002c000080,1924⟩,
  ⟨[12,12,12,11,11,11],0x420004,0x50000080,1925⟩,
  ⟨[12,12,12,12,11,11,11],0x2,0x40,1926⟩,
  ⟨[13,12,12,11,11,11],0x4,0x80,1925⟩,
  ⟨[14,12,12,11,11,11],0x3,0x40,1925⟩,
  ⟨[15,12,12,11,11,11],0x3,0x40,1925⟩,
  ⟨[16,12,12,11,11,11],0x3,0x40,1925⟩,
  ⟨[13,12,11,11,11],0x8300450007,0x20c001d000080,1924⟩,
  ⟨[13,13,12,11,11,11],0x3,0x40,1932⟩,
  ⟨[14,13,12,11,11,11],0x3,0x40,1932⟩,
  ⟨[15,13,12,11,11,11],0x3,0x40,1932⟩]
def gateData121 : Array RowGate := #[
  ⟨[16,13,12,11,11,11],0x3,0x40,1932⟩,
  ⟨[14,12,11,11,11],0x8100440007,0x20001d000080,1924⟩,
  ⟨[14,14,12,11,11,11],0x3,0x80,1937⟩,
  ⟨[15,14,12,11,11,11],0x3,0x80,1937⟩,
  ⟨[15,12,11,11,11],0x8100440007,0x20001b000080,1924⟩,
  ⟨[15,15,12,11,11,11],0x3,0x80,1940⟩,
  ⟨[16,12,11,11,11],0x5,0x80,1924⟩,
  ⟨[17,12,11,11,11],0x5,0x80,1924⟩,
  ⟨[18,12,11,11,11],0x5,0x80,1924⟩,
  ⟨[19,12,11,11,11],0x5,0x80,1924⟩,
  ⟨[20,12,11,11,11],0x4,0x40,1924⟩,
  ⟨[13,11,11,11],0xc50088004b000d,0x1800054001b000040,1886⟩,
  ⟨[13,13,11,11,11],0x8200440007,0x74002a000080,1947⟩,
  ⟨[13,13,13,11,11,11],0x3,0x40,1948⟩,
  ⟨[14,13,13,11,11,11],0x3,0x80,1948⟩,
  ⟨[15,13,13,11,11,11],0x3,0x80,1948⟩]
def gateData122 : Array RowGate := #[
  ⟨[14,13,11,11,11],0x8100440007,0x200042000080,1947⟩,
  ⟨[14,14,13,11,11,11],0x3,0x80,1952⟩,
  ⟨[15,14,13,11,11,11],0x3,0x80,1952⟩,
  ⟨[15,13,11,11,11],0x8100440007,0x200042000080,1947⟩,
  ⟨[15,15,13,11,11,11],0x3,0x80,1955⟩,
  ⟨[16,13,11,11,11],0x5,0x80,1947⟩,
  ⟨[17,13,11,11,11],0x5,0x80,1947⟩,
  ⟨[18,13,11,11,11],0x5,0x80,1947⟩,
  ⟨[19,13,11,11,11],0x4,0x40,1947⟩,
  ⟨[20,13,11,11,11],0x4,0x40,1947⟩,
  ⟨[14,11,11,11],0x1440088004a000c,0x2f0001c00060c1506015000040,1886⟩,
  ⟨[14,14,11,11,11],0x8100440007,0x20002a000080,1962⟩,
  ⟨[14,14,14,11,11,11],0x3,0x80,1963⟩,
  ⟨[15,14,14,11,11,11],0x3,0x80,1963⟩,
  ⟨[15,14,11,11,11],0x5,0x80,1962⟩,
  ⟨[16,14,11,11,11],0x5,0x80,1962⟩]
def gateData123 : Array RowGate := #[
  ⟨[17,14,11,11,11],0x5,0x80,1962⟩,
  ⟨[18,14,11,11,11],0x4,0x40,1962⟩,
  ⟨[19,14,11,11,11],0x4,0x40,1962⟩,
  ⟨[15,11,11,11],0x18201050048000b,0x3700064100f0001c20070001810081c0040,1886⟩,
  ⟨[15,15,11,11,11],0x5,0x80,1971⟩,
  ⟨[16,15,11,11,11],0x5,0x80,1971⟩,
  ⟨[17,15,11,11,11],0x4,0x80,1971⟩,
  ⟨[18,15,11,11,11],0x4,0x80,1971⟩,
  ⟨[19,15,11,11,11],0x4,0x80,1971⟩,
  ⟨[16,11,11,11],0x10100c50047000a,0x1a800510001c0006100040,1886⟩,
  ⟨[16,16,11,11,11],0x4,0x80,1977⟩,
  ⟨[17,16,11,11,11],0x4,0x80,1977⟩,
  ⟨[18,16,11,11,11],0x4,0x80,1977⟩,
  ⟨[19,16,11,11,11],0x4,0x80,1977⟩,
  ⟨[17,11,11,11],0x1050047000a,0x144000f0001c1006180040,1886⟩,
  ⟨[17,17,11,11,11],0x4,0xa00,1982⟩]
def gateData124 : Array RowGate := #[
  ⟨[18,17,11,11,11],0x4,0xa00,1982⟩,
  ⟨[18,11,11,11],0xc40046000a,0xdc00190c03c0007100040,1886⟩,
  ⟨[18,18,11,11,11],0x4,0xa00,1985⟩,
  ⟨[19,11,11,11],0x7,0x40,1886⟩,
  ⟨[20,11,11,11],0x7,0x40,1886⟩,
  ⟨[21,11,11,11],0x7,0x40,1886⟩,
  ⟨[22,11,11,11],0x7,0x40,1886⟩,
  ⟨[23,11,11,11],0x6,0x40,1886⟩,
  ⟨[24,11,11,11],0x6,0x40,1886⟩,
  ⟨[12,11,11],0x2810244020601c8018b010d009000520012,0xc0479011e00003011dc0000011d84000011d450a6000000,1885⟩,
  ⟨[12,12,11,11],0x10200c50089004b000d,0x6000150006c001b000040,1993⟩,
  ⟨[12,12,12,11,11],0x8300460008,0xa8002c000080,1994⟩,
  ⟨[12,12,12,12,11,11],0x420004,0x50000080,1995⟩,
  ⟨[12,12,12,12,12,11,11],0x2,0x40,1996⟩,
  ⟨[13,12,12,12,11,11],0x3,0x40,1995⟩,
  ⟨[14,12,12,12,11,11],0x3,0x40,1995⟩]
def gateData125 : Array RowGate := #[
  ⟨[15,12,12,12,11,11],0x3,0x40,1995⟩,
  ⟨[16,12,12,12,11,11],0x3,0x40,1995⟩,
  ⟨[13,12,12,11,11],0x8300450007,0xa8001d000080,1994⟩,
  ⟨[13,13,12,12,11,11],0x3,0x40,2002⟩,
  ⟨[14,13,12,12,11,11],0x3,0x40,2002⟩,
  ⟨[15,13,12,12,11,11],0x3,0x40,2002⟩,
  ⟨[14,12,12,11,11],0x8200440007,0x108001d000080,1994⟩,
  ⟨[14,14,12,12,11,11],0x3,0x40,2006⟩,
  ⟨[15,14,12,12,11,11],0x3,0x80,2006⟩,
  ⟨[15,12,12,11,11],0x8200440006,0x108001d000080,1994⟩,
  ⟨[15,15,12,12,11,11],0x3,0x40,2009⟩,
  ⟨[16,12,12,11,11],0x5,0x80,1994⟩,
  ⟨[17,12,12,11,11],0x5,0x80,1994⟩,
  ⟨[18,12,12,11,11],0x5,0x80,1994⟩,
  ⟨[19,12,12,11,11],0x4,0x40,1994⟩,
  ⟨[20,12,12,11,11],0x4,0x40,1994⟩]
def gateData126 : Array RowGate := #[
  ⟨[13,12,11,11],0x10400c8004a000c,0x600015000200029180040,1993⟩,
  ⟨[13,13,12,11,11],0x8200440007,0xa8002a000080,2016⟩,
  ⟨[13,13,13,12,11,11],0x3,0x40,2017⟩,
  ⟨[14,13,13,12,11,11],0x3,0x40,2017⟩,
  ⟨[15,13,13,12,11,11],0x3,0x80,2017⟩,
  ⟨[14,13,12,11,11],0x8100440007,0x20002a000080,2016⟩,
  ⟨[14,14,13,12,11,11],0x3,0x80,2021⟩,
  ⟨[15,14,13,12,11,11],0x3,0x80,2021⟩,
  ⟨[15,13,12,11,11],0x5,0x80,2016⟩,
  ⟨[16,13,12,11,11],0x5,0x80,2016⟩,
  ⟨[17,13,12,11,11],0x5,0x80,2016⟩,
  ⟨[18,13,12,11,11],0x4,0x40,2016⟩,
  ⟨[19,13,12,11,11],0x4,0x40,2016⟩,
  ⟨[14,12,11,11],0x10300860049000b,0xbc0007000182015000040,1993⟩,
  ⟨[14,14,12,11,11],0x430006,0x1d000080,2029⟩,
  ⟨[14,14,14,12,11,11],0x3,0x80,2030⟩]
def gateData127 : Array RowGate := #[
  ⟨[15,14,12,11,11],0x5,0x80,2029⟩,
  ⟨[16,14,12,11,11],0x5,0x80,2029⟩,
  ⟨[17,14,12,11,11],0x4,0x80,2029⟩,
  ⟨[18,14,12,11,11],0x4,0x80,2029⟩,
  ⟨[19,14,12,11,11],0x4,0x80,2029⟩,
  ⟨[15,12,11,11],0x14100c50047000a,0x190003c0007040180008180040,1993⟩,
  ⟨[15,15,12,11,11],0x5,0x80,2037⟩,
  ⟨[16,15,12,11,11],0x4,0x80,2037⟩,
  ⟨[17,15,12,11,11],0x4,0x80,2037⟩,
  ⟨[18,15,12,11,11],0x4,0x80,2037⟩,
  ⟨[19,15,12,11,11],0x4,0x80,2037⟩,
  ⟨[16,12,11,11],0x14100c50047000a,0x370003c00071001c00060c0040,1993⟩,
  ⟨[16,16,12,11,11],0x4,0x80,2043⟩,
  ⟨[17,16,12,11,11],0x4,0x80,2043⟩,
  ⟨[18,16,12,11,11],0x4,0x80,2043⟩,
  ⟨[17,12,11,11],0xc40046000a,0x64000f0c01c0006140040,1993⟩]
def gateData128 : Array RowGate := #[
  ⟨[17,17,12,11,11],0x4,0xa00,2047⟩,
  ⟨[18,17,12,11,11],0x4,0xa00,2047⟩,
  ⟨[18,12,11,11],0xc40046000a,0x840003c00070c0040,1993⟩,
  ⟨[18,18,12,11,11],0x4,0xa00,2050⟩,
  ⟨[19,12,11,11],0x7,0x40,1993⟩,
  ⟨[20,12,11,11],0x7,0x40,1993⟩,
  ⟨[21,12,11,11],0x7,0x40,1993⟩,
  ⟨[22,12,11,11],0x6,0x40,1993⟩,
  ⟨[23,12,11,11],0x6,0x40,1993⟩,
  ⟨[24,12,11,11],0x6,0x40,1993⟩,
  ⟨[13,11,11],0x2c102830245020801ca014d00cf00510011,0x30000c00030000c000300010047b1c000047a180000004140000,1885⟩,
  ⟨[13,13,11,11],0x18400c80049000b,0x600006000203065180200029140040,2058⟩,
  ⟨[13,13,13,11,11],0x8200440006,0xa8002c000080,2059⟩,
  ⟨[13,13,13,13,11,11],0x3,0x40,2060⟩,
  ⟨[14,13,13,13,11,11],0x3,0x40,2060⟩,
  ⟨[15,13,13,13,11,11],0x3,0x40,2060⟩]
def gateData129 : Array RowGate := #[
  ⟨[14,13,13,11,11],0x430006,0xa40055080080,2059⟩,
  ⟨[14,14,13,13,11,11],0x3,0x80,2064⟩,
  ⟨[15,13,13,11,11],0x5,0x80,2059⟩,
  ⟨[16,13,13,11,11],0x5,0x80,2059⟩,
  ⟨[17,13,13,11,11],0x4,0x40,2059⟩,
  ⟨[18,13,13,11,11],0x4,0x40,2059⟩,
  ⟨[19,13,13,11,11],0x4,0x40,2059⟩,
  ⟨[14,13,11,11],0xc300860049000a,0x2f000600015000040,2058⟩,
  ⟨[14,14,13,11,11],0x430005,0x1d000080,2071⟩,
  ⟨[14,14,14,13,11,11],0x2,0x40,2072⟩,
  ⟨[15,14,13,11,11],0x5,0x80,2071⟩,
  ⟨[16,14,13,11,11],0x4,0x40,2071⟩,
  ⟨[17,14,13,11,11],0x4,0x40,2071⟩,
  ⟨[18,14,13,11,11],0x4,0x80,2071⟩,
  ⟨[19,14,13,11,11],0x4,0x80,2071⟩,
  ⟨[15,13,11,11],0x10100c50047000a,0x640018000180008140040,2058⟩]
def gateData130 : Array RowGate := #[
  ⟨[15,15,13,11,11],0x4,0x80,2079⟩,
  ⟨[16,15,13,11,11],0x4,0x80,2079⟩,
  ⟨[17,15,13,11,11],0x4,0x80,2079⟩,
  ⟨[18,15,13,11,11],0x4,0x80,2079⟩,
  ⟨[16,13,11,11],0x14100c40047000a,0x370003c00070c01c0006080040,2058⟩,
  ⟨[16,16,13,11,11],0x4,0x80,2084⟩,
  ⟨[17,16,13,11,11],0x4,0x80,2084⟩,
  ⟨[18,16,13,11,11],0x4,0x80,2084⟩,
  ⟨[17,13,11,11],0xc40046000a,0x64000f0801c0006100040,2058⟩,
  ⟨[17,17,13,11,11],0x4,0x80,2088⟩,
  ⟨[18,17,13,11,11],0x4,0xa00,2088⟩,
  ⟨[18,13,11,11],0x7,0x40,2058⟩,
  ⟨[19,13,11,11],0x7,0x40,2058⟩,
  ⟨[20,13,11,11],0x7,0x40,2058⟩,
  ⟨[21,13,11,11],0x6,0x40,2058⟩,
  ⟨[22,13,11,11],0x6,0x40,2058⟩]
def gateData131 : Array RowGate := #[
  ⟨[23,13,11,11],0x6,0x40,2058⟩,
  ⟨[14,11,11],0x28202450207018a014c00cf00500010,0xc047f011f80004011f440a400000047c1c0000004240000,1885⟩,
  ⟨[14,14,11,11],0xc200850048000a,0xf000180015000040,2097⟩,
  ⟨[14,14,14,11,11],0x430005,0x2c000080,2098⟩,
  ⟨[14,14,14,14,11,11],0x2,0x40,2099⟩,
  ⟨[15,14,14,11,11],0x4,0x80,2098⟩,
  ⟨[16,14,14,11,11],0x4,0x80,2098⟩,
  ⟨[17,14,14,11,11],0x4,0x80,2098⟩,
  ⟨[18,14,14,11,11],0x4,0x80,2098⟩,
  ⟨[15,14,11,11],0x10100c40047000a,0x640007000180008100040,2097⟩,
  ⟨[15,15,14,11,11],0x4,0x80,2105⟩,
  ⟨[16,15,14,11,11],0x4,0x80,2105⟩,
  ⟨[17,15,14,11,11],0x4,0x80,2105⟩,
  ⟨[18,15,14,11,11],0x4,0x80,2105⟩,
  ⟨[16,14,11,11],0xc40046000a,0x3c00070801c0006040040,2097⟩,
  ⟨[16,16,14,11,11],0x4,0x80,2110⟩]
def gateData132 : Array RowGate := #[
  ⟨[17,16,14,11,11],0x4,0x80,2110⟩,
  ⟨[18,16,14,11,11],0x4,0xa00,2110⟩,
  ⟨[17,14,11,11],0xc400460009,0x510001c00060c0040,2097⟩,
  ⟨[17,17,14,11,11],0x4,0x80,2114⟩,
  ⟨[18,14,11,11],0x7,0x40,2097⟩,
  ⟨[19,14,11,11],0x7,0x40,2097⟩,
  ⟨[20,14,11,11],0x6,0x40,2097⟩,
  ⟨[21,14,11,11],0x6,0x40,2097⟩,
  ⟨[22,14,11,11],0x6,0x40,2097⟩,
  ⟨[23,14,11,11],0x6,0x40,2097⟩,
  ⟨[15,11,11],0x20201c401870149010c00ce004e0010,0xc0003012080481002940480000000000100000,1885⟩,
  ⟨[15,15,11,11],0x14100c40047000a,0x190001c00060c01800080c0040,2122⟩,
  ⟨[15,15,15,11,11],0x4,0x80,2123⟩,
  ⟨[16,15,15,11,11],0x4,0x80,2123⟩,
  ⟨[17,15,15,11,11],0x4,0x80,2123⟩,
  ⟨[18,15,15,11,11],0x4,0x80,2123⟩]
def gateData133 : Array RowGate := #[
  ⟨[16,15,11,11],0x8400460009,0xf0001c1006000040,2122⟩,
  ⟨[16,16,15,11,11],0x4,0x80,2128⟩,
  ⟨[17,16,15,11,11],0x4,0x80,2128⟩,
  ⟨[17,15,11,11],0xc400460008,0x2f0001c0006080040,2122⟩,
  ⟨[17,17,15,11,11],0x3,0x40,2131⟩,
  ⟨[18,15,11,11],0x7,0x40,2122⟩,
  ⟨[19,15,11,11],0x6,0x40,2122⟩,
  ⟨[20,15,11,11],0x6,0x40,2122⟩,
  ⟨[21,15,11,11],0x6,0x40,2122⟩,
  ⟨[22,15,11,11],0x6,0x40,2122⟩,
  ⟨[23,15,11,11],0x5,0x40,2122⟩,
  ⟨[16,11,11],0x241020401c60189010b00ce004e000f,0x30121c0486012140000012105483000000004040000,1885⟩,
  ⟨[16,16,11,11],0xc400460009,0x18000180008140040,2139⟩,
  ⟨[16,16,16,11,11],0x4,0x80,2140⟩,
  ⟨[17,16,16,11,11],0x3,0x40,2140⟩,
  ⟨[17,16,11,11],0xc400460008,0x2f0001c0006040040,2139⟩]
def gateData134 : Array RowGate := #[
  ⟨[17,17,16,11,11],0x3,0x40,2143⟩,
  ⟨[18,16,11,11],0x6,0x40,2139⟩,
  ⟨[19,16,11,11],0x6,0x40,2139⟩,
  ⟨[20,16,11,11],0x6,0x40,2139⟩,
  ⟨[21,16,11,11],0x6,0x40,2139⟩,
  ⟨[22,16,11,11],0x5,0x40,2139⟩,
  ⟨[17,11,11],0x143010500c70089004b000d,0x40000c0004000000000000000,1885⟩,
  ⟨[17,17,11,11],0x6,0x40,2150⟩,
  ⟨[18,17,11,11],0x6,0x40,2150⟩,
  ⟨[19,17,11,11],0x6,0x40,2150⟩,
  ⟨[20,17,11,11],0x6,0x40,2150⟩,
  ⟨[21,17,11,11],0x5,0x40,2150⟩,
  ⟨[22,17,11,11],0x5,0x40,2150⟩,
  ⟨[18,11,11],0x143010500c70089004b000d,0x30000c0004000100000000000,1885⟩,
  ⟨[18,18,11,11],0x6,0x40,2157⟩,
  ⟨[19,18,11,11],0x6,0x40,2157⟩]
def gateData135 : Array RowGate := #[
  ⟨[20,18,11,11],0x5,0x40,2157⟩,
  ⟨[21,18,11,11],0x5,0x40,2157⟩,
  ⟨[22,18,11,11],0x5,0x40,2157⟩,
  ⟨[19,11,11],0x10400c60088004a000c,0xc0004000000000000000,1885⟩,
  ⟨[19,19,11,11],0x5,0x40,2163⟩,
  ⟨[20,19,11,11],0x5,0x40,2163⟩,
  ⟨[21,19,11,11],0x5,0x40,2163⟩,
  ⟨[20,11,11],0x10400c60088004a000c,0xc0004000100000000000,1885⟩,
  ⟨[20,20,11,11],0x5,0x40,2167⟩,
  ⟨[21,20,11,11],0x5,0x40,2167⟩,
  ⟨[21,11,11],0x10400c60088004a000c,0xc0004000100000000000,1885⟩,
  ⟨[21,21,11,11],0x5,0x40,2170⟩,
  ⟨[22,11,11],0xa,0x0,1885⟩,
  ⟨[23,11,11],0x9,0x0,1885⟩,
  ⟨[24,11,11],0x9,0x0,1885⟩,
  ⟨[25,11,11],0x9,0x0,1885⟩]
def gateData136 : Array RowGate := #[
  ⟨[26,11,11],0x8,0x0,1885⟩,
  ⟨[27,11,11],0x8,0x0,1885⟩,
  ⟨[28,11,11],0x8,0x0,1885⟩,
  ⟨[12,11],0x10c1108210440000000000000000000000000000000010020f830f050e870dc90000000000000000000000000d420c850c060bc90b8b0b0e0a100000000000000000094309050888080a078c070e06510553045500000000040303c50388034a030c024f01d10114009600570017,0xe00038000e000ec000b00028100b00028300b00028500d0002c200a1c09c002d04030002d09250400c000b430410010400410124cd00a00030701039248f02d0012c1491080d400350124070410123c903501238b03501234d03500170f48c4003000101c050f05c40028000c0404090144409800260002400090122c000000000348a2800004893000004881c011300000010b000000000,1884⟩,
  ⟨[12,12,11],0x1c301850147010a00cd008f00510011,0x4990126000030125c04960125400a6000000,2179⟩,
  ⟨[12,12,12,11],0x10100c50088004a000c,0x1c00150006c001b000040,2180⟩,
  ⟨[12,12,12,12,11],0x8200440007,0x2900154102c000080,2181⟩,
  ⟨[12,12,12,12,12,11],0x3,0x40,2182⟩,
  ⟨[13,12,12,12,12,11],0x3,0x40,2182⟩,
  ⟨[14,12,12,12,12,11],0x3,0x80,2182⟩,
  ⟨[15,12,12,12,12,11],0x3,0x80,2182⟩,
  ⟨[13,12,12,12,11],0x8200440007,0x74001d000080,2181⟩,
  ⟨[13,13,12,12,12,11],0x3,0x40,2187⟩,
  ⟨[14,13,12,12,12,11],0x3,0x40,2187⟩,
  ⟨[15,13,12,12,12,11],0x3,0x80,2187⟩,
  ⟨[14,12,12,12,11],0x8100440007,0x20001d000080,2181⟩]
def gateData137 : Array RowGate := #[
  ⟨[14,14,12,12,12,11],0x3,0x80,2191⟩,
  ⟨[15,14,12,12,12,11],0x3,0x80,2191⟩,
  ⟨[15,12,12,12,11],0x5,0x80,2181⟩,
  ⟨[16,12,12,12,11],0x5,0x80,2181⟩,
  ⟨[17,12,12,12,11],0x5,0x80,2181⟩,
  ⟨[18,12,12,12,11],0x4,0x40,2181⟩,
  ⟨[19,12,12,12,11],0x4,0x40,2181⟩,
  ⟨[13,12,12,11],0x10400c70049000c,0x600015000200029140040,2180⟩,
  ⟨[13,13,12,12,11],0x8100440007,0xa4002c000080,2199⟩,
  ⟨[13,13,13,12,12,11],0x3,0x80,2200⟩,
  ⟨[14,13,13,12,12,11],0x3,0x80,2200⟩,
  ⟨[15,13,13,12,12,11],0x3,0x80,2200⟩,
  ⟨[14,13,12,12,11],0x430006,0xa40055080080,2199⟩,
  ⟨[14,14,13,12,12,11],0x3,0x80,2204⟩,
  ⟨[15,13,12,12,11],0x5,0x80,2199⟩,
  ⟨[16,13,12,12,11],0x5,0x80,2199⟩]
def gateData138 : Array RowGate := #[
  ⟨[17,13,12,12,11],0x4,0x40,2199⟩,
  ⟨[18,13,12,12,11],0x4,0x40,2199⟩,
  ⟨[19,13,12,12,11],0x4,0x40,2199⟩,
  ⟨[14,12,12,11],0xc300860049000a,0x2f000600015000040,2180⟩,
  ⟨[14,14,12,12,11],0x430005,0x1d000080,2211⟩,
  ⟨[14,14,14,12,12,11],0x2,0x40,2212⟩,
  ⟨[15,14,12,12,11],0x5,0x80,2211⟩,
  ⟨[16,14,12,12,11],0x4,0x40,2211⟩,
  ⟨[17,14,12,12,11],0x4,0x40,2211⟩,
  ⟨[18,14,12,12,11],0x4,0x80,2211⟩,
  ⟨[19,14,12,12,11],0x4,0x80,2211⟩,
  ⟨[15,12,12,11],0x10100c50047000a,0x640018000180008140040,2180⟩,
  ⟨[15,15,12,12,11],0x4,0x80,2219⟩,
  ⟨[16,15,12,12,11],0x4,0x80,2219⟩,
  ⟨[17,15,12,12,11],0x4,0x80,2219⟩,
  ⟨[18,15,12,12,11],0x4,0x80,2219⟩]
def gateData139 : Array RowGate := #[
  ⟨[16,12,12,11],0x14100c40047000a,0x370003c00070c01c0006080040,2180⟩,
  ⟨[16,16,12,12,11],0x4,0x80,2224⟩,
  ⟨[17,16,12,12,11],0x4,0x80,2224⟩,
  ⟨[18,16,12,12,11],0x4,0x80,2224⟩,
  ⟨[17,12,12,11],0x1040086000a,0x1440007000184001000045,2180⟩,
  ⟨[17,17,12,12,11],0x4,0x80,2228⟩,
  ⟨[18,17,12,12,11],0x4,0xa00,2228⟩,
  ⟨[18,12,12,11],0x7,0x40,2180⟩,
  ⟨[19,12,12,11],0x7,0x40,2180⟩,
  ⟨[20,12,12,11],0x7,0x40,2180⟩,
  ⟨[21,12,12,11],0x6,0x40,2180⟩,
  ⟨[22,12,12,11],0x6,0x40,2180⟩,
  ⟨[23,12,12,11],0x6,0x40,2180⟩,
  ⟨[13,12,11],0x20201c401870149010c00cf00500010,0xc00030000c00030000c049a000000004100000,2179⟩,
  ⟨[13,13,12,11],0xc300860049000b,0x1c000608054001b000040,2237⟩,
  ⟨[13,13,13,12,11],0x430006,0x2c000080,2238⟩]
def gateData140 : Array RowGate := #[
  ⟨[13,13,13,13,12,11],0x3,0x80,2239⟩,
  ⟨[14,13,13,13,12,11],0x3,0x80,2239⟩,
  ⟨[14,13,13,12,11],0x430005,0x1d000080,2238⟩,
  ⟨[14,14,13,13,12,11],0x2,0x40,2242⟩,
  ⟨[15,13,13,12,11],0x5,0x80,2238⟩,
  ⟨[16,13,13,12,11],0x4,0x40,2238⟩,
  ⟨[17,13,13,12,11],0x4,0x40,2238⟩,
  ⟨[18,13,13,12,11],0x4,0x80,2238⟩,
  ⟨[19,13,13,12,11],0x4,0x80,2238⟩,
  ⟨[14,13,12,11],0xc200850048000a,0x2f000540015000040,2237⟩,
  ⟨[14,14,13,12,11],0x430005,0x2c000080,2249⟩,
  ⟨[14,14,14,13,12,11],0x2,0x40,2250⟩,
  ⟨[15,14,13,12,11],0x4,0x80,2249⟩,
  ⟨[16,14,13,12,11],0x4,0x80,2249⟩,
  ⟨[17,14,13,12,11],0x4,0x80,2249⟩,
  ⟨[18,14,13,12,11],0x4,0x80,2249⟩]
def gateData141 : Array RowGate := #[
  ⟨[15,13,12,11],0x10100c40047000a,0x640007000180008100040,2237⟩,
  ⟨[15,15,13,12,11],0x4,0x80,2256⟩,
  ⟨[16,15,13,12,11],0x4,0x80,2256⟩,
  ⟨[17,15,13,12,11],0x4,0x80,2256⟩,
  ⟨[18,15,13,12,11],0x4,0x80,2256⟩,
  ⟨[16,13,12,11],0xc40046000a,0x3c00070801c0006040040,2237⟩,
  ⟨[16,16,13,12,11],0x4,0x80,2261⟩,
  ⟨[17,16,13,12,11],0x4,0x80,2261⟩,
  ⟨[18,16,13,12,11],0x4,0xa00,2261⟩,
  ⟨[17,13,12,11],0xc400460009,0x510001c00060c0040,2237⟩,
  ⟨[17,17,13,12,11],0x4,0x80,2265⟩,
  ⟨[18,13,12,11],0x7,0x40,2237⟩,
  ⟨[19,13,12,11],0x7,0x40,2237⟩,
  ⟨[20,13,12,11],0x6,0x40,2237⟩,
  ⟨[21,13,12,11],0x6,0x40,2237⟩,
  ⟨[22,13,12,11],0x6,0x40,2237⟩]
def gateData142 : Array RowGate := #[
  ⟨[23,13,12,11],0x6,0x40,2237⟩,
  ⟨[14,12,11],0x282024402060189010c00ce004e0010,0x1280049f01278000401274300001270449b0000000001c0000,2179⟩,
  ⟨[14,14,12,11],0xc100840047000a,0xf000180008000040,2273⟩,
  ⟨[14,14,14,12,11],0x4,0x80,2274⟩,
  ⟨[15,14,14,12,11],0x4,0x80,2274⟩,
  ⟨[16,14,14,12,11],0x4,0x80,2274⟩,
  ⟨[17,14,14,12,11],0x4,0x80,2274⟩,
  ⟨[18,14,14,12,11],0x4,0x80,2274⟩,
  ⟨[15,14,12,11],0x14100c40047000a,0x190001c00060c01800080c0040,2273⟩,
  ⟨[15,15,14,12,11],0x4,0x80,2280⟩,
  ⟨[16,15,14,12,11],0x4,0x80,2280⟩,
  ⟨[17,15,14,12,11],0x4,0x80,2280⟩,
  ⟨[18,15,14,12,11],0x4,0x80,2280⟩,
  ⟨[16,14,12,11],0x8400460009,0xbc0006000040,2273⟩,
  ⟨[16,16,14,12,11],0x4,0x80,2285⟩,
  ⟨[17,16,14,12,11],0x4,0x80,2285⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,14,12,11],0xc400460008,0x2f0001c0006080040,2273⟩,
  ⟨[17,17,14,12,11],0x3,0x40,2288⟩,
  ⟨[18,14,12,11],0x7,0x40,2273⟩,
  ⟨[19,14,12,11],0x6,0x40,2273⟩,
  ⟨[20,14,12,11],0x6,0x40,2273⟩,
  ⟨[21,14,12,11],0x6,0x40,2273⟩,
  ⟨[22,14,12,11],0x6,0x40,2273⟩,
  ⟨[23,14,12,11],0x5,0x40,2273⟩,
  ⟨[15,12,11],0x20101c301860148010b00ce004f000f,0xc00030129004a30128804a10000000042c0000,2179⟩,
  ⟨[15,15,12,11],0xc400460009,0x1c0006080180008080040,2296⟩,
  ⟨[15,15,15,12,11],0x4,0x80,2297⟩,
  ⟨[16,15,15,12,11],0x4,0x80,2297⟩,
  ⟨[17,15,15,12,11],0x4,0x80,2297⟩,
  ⟨[16,15,12,11],0xc400460009,0x18000180008140040,2296⟩,
  ⟨[16,16,15,12,11],0x4,0x80,2301⟩,
  ⟨[17,16,15,12,11],0x3,0x40,2301⟩]
def gateData144 : Array RowGate := #[
  ⟨[17,15,12,11],0x8400460008,0xbc0018000040,2296⟩,
  ⟨[17,17,15,12,11],0x3,0x40,2304⟩,
  ⟨[18,15,12,11],0x6,0x40,2296⟩,
  ⟨[19,15,12,11],0x6,0x40,2296⟩,
  ⟨[20,15,12,11],0x6,0x40,2296⟩,
  ⟨[21,15,12,11],0x6,0x40,2296⟩,
  ⟨[22,15,12,11],0x5,0x40,2296⟩,
  ⟨[16,12,11],0x1830145010800ca008d004d000e,0x12a404a80129c04a6012940004000000,2179⟩,
  ⟨[16,16,12,11],0xc400460008,0x18000180008100040,2311⟩,
  ⟨[16,16,16,12,11],0x3,0x40,2312⟩,
  ⟨[17,16,16,12,11],0x3,0x40,2312⟩,
  ⟨[17,16,12,11],0x6,0x40,2311⟩,
  ⟨[18,16,12,11],0x6,0x40,2311⟩,
  ⟨[19,16,12,11],0x6,0x40,2311⟩,
  ⟨[20,16,12,11],0x6,0x40,2311⟩,
  ⟨[21,16,12,11],0x5,0x40,2311⟩]
def gateData145 : Array RowGate := #[
  ⟨[22,16,12,11],0x5,0x40,2311⟩,
  ⟨[17,12,11],0x143010500c70089004b000d,0x30000c0003000100000000000,2179⟩,
  ⟨[17,17,12,11],0x6,0x40,2321⟩,
  ⟨[18,17,12,11],0x6,0x40,2321⟩,
  ⟨[19,17,12,11],0x6,0x40,2321⟩,
  ⟨[20,17,12,11],0x5,0x40,2321⟩,
  ⟨[21,17,12,11],0x5,0x40,2321⟩,
  ⟨[22,17,12,11],0x5,0x40,2321⟩,
  ⟨[18,12,11],0x1830145010700c9004b000d,0xc00030000c0004000000000140000,2179⟩,
  ⟨[18,18,12,11],0x6,0x40,2328⟩,
  ⟨[19,18,12,11],0x5,0x40,2328⟩,
  ⟨[20,18,12,11],0x5,0x40,2328⟩,
  ⟨[21,18,12,11],0x5,0x40,2328⟩,
  ⟨[19,12,11],0x10400c60088004a000c,0xc0003000100000000000,2179⟩,
  ⟨[19,19,12,11],0x5,0x40,2333⟩,
  ⟨[20,19,12,11],0x5,0x40,2333⟩]
def gateData146 : Array RowGate := #[
  ⟨[21,19,12,11],0x5,0x40,2333⟩,
  ⟨[20,12,11],0x10400c60088004a000c,0xc0003000100000000000,2179⟩,
  ⟨[20,20,12,11],0x5,0x40,2337⟩,
  ⟨[21,20,12,11],0x5,0x40,2337⟩,
  ⟨[21,12,11],0xa,0x0,2179⟩,
  ⟨[22,12,11],0x9,0x0,2179⟩,
  ⟨[23,12,11],0x9,0x0,2179⟩,
  ⟨[24,12,11],0x9,0x0,2179⟩,
  ⟨[25,12,11],0x8,0x0,2179⟩,
  ⟨[26,12,11],0x8,0x0,2179⟩,
  ⟨[27,12,11],0x8,0x0,2179⟩,
  ⟨[13,11],0xe810e430000000000000000000000000000000000000dc20d830cc60c080000000000000000000000000bc10b430ac509c8094a088d07cf000000000000000007820745070706c9068b060e059004520393000000000341030402c70289024b020e01910113009500550017,0x4c00130003404b804034000e0003424b714038000d112d870230002800270802800270c02c000a0409c44b51c0b804b4240b804b32d2c8c02400030d4b1380b40035001040041001040041012c0d041012bcf00a0003050103012cd4ae44028000c1c040e0040002400090002404ad012b00009012acf000012a8700000010f000000000,1884⟩,
  ⟨[13,13,11],0x20101c301860149010b00ce004f0011,0xc00030000c04ba0000c04b90000000040c0000,2347⟩,
  ⟨[13,13,13,11],0x10300c50088000b,0x1c00060415020150006c0001000048,2348⟩,
  ⟨[13,13,13,13,11],0x430006,0x2c000080,2349⟩,
  ⟨[13,13,13,13,13,11],0x3,0x80,2350⟩]
def gateData147 : Array RowGate := #[
  ⟨[14,13,13,13,13,11],0x2,0x40,2350⟩,
  ⟨[14,13,13,13,11],0x430005,0x2c000080,2349⟩,
  ⟨[14,14,13,13,13,11],0x2,0x40,2353⟩,
  ⟨[15,13,13,13,11],0x4,0x40,2349⟩,
  ⟨[16,13,13,13,11],0x4,0x40,2349⟩,
  ⟨[17,13,13,13,11],0x4,0x40,2349⟩,
  ⟨[18,13,13,13,11],0x4,0x40,2349⟩,
  ⟨[14,13,13,11],0xc100840047000a,0xf00018001b000080,2348⟩,
  ⟨[14,14,13,13,11],0x4,0x80,2359⟩,
  ⟨[15,14,13,13,11],0x4,0x80,2359⟩,
  ⟨[16,14,13,13,11],0x4,0x80,2359⟩,
  ⟨[17,14,13,13,11],0x4,0x80,2359⟩,
  ⟨[18,14,13,13,11],0x4,0x80,2359⟩,
  ⟨[15,13,13,11],0xc40046000a,0x1c00060c01800080c0080,2348⟩,
  ⟨[15,15,13,13,11],0x4,0x80,2365⟩,
  ⟨[16,15,13,13,11],0x4,0x80,2365⟩]
def gateData148 : Array RowGate := #[
  ⟨[17,15,13,13,11],0x4,0x80,2365⟩,
  ⟨[18,15,13,13,11],0x4,0xa00,2365⟩,
  ⟨[16,13,13,11],0x8400460009,0xbc0015000040,2348⟩,
  ⟨[16,16,13,13,11],0x4,0x80,2370⟩,
  ⟨[17,16,13,13,11],0x4,0x80,2370⟩,
  ⟨[17,13,13,11],0x8400460008,0xbc0018000040,2348⟩,
  ⟨[17,17,13,13,11],0x3,0x40,2373⟩,
  ⟨[18,13,13,11],0x7,0x40,2348⟩,
  ⟨[19,13,13,11],0x6,0x40,2348⟩,
  ⟨[20,13,13,11],0x6,0x40,2348⟩,
  ⟨[21,13,13,11],0x6,0x40,2348⟩,
  ⟨[22,13,13,11],0x6,0x40,2348⟩,
  ⟨[23,13,13,11],0x5,0x40,2348⟩,
  ⟨[14,13,11],0x1c101830146010800cb008d004d000f,0x30000c00030000c00030000c0000000000,2347⟩,
  ⟨[14,14,13,11],0x10200c40047000a,0x600006000200029180040,2381⟩,
  ⟨[14,14,14,13,11],0x4,0x40,2382⟩]
def gateData149 : Array RowGate := #[
  ⟨[15,14,14,13,11],0x4,0x80,2382⟩,
  ⟨[16,14,14,13,11],0x4,0x80,2382⟩,
  ⟨[17,14,14,13,11],0x4,0x80,2382⟩,
  ⟨[18,14,14,13,11],0x4,0x80,2382⟩,
  ⟨[15,14,13,11],0xc400460009,0x1c0006080180008080040,2381⟩,
  ⟨[15,15,14,13,11],0x4,0x80,2388⟩,
  ⟨[16,15,14,13,11],0x4,0x80,2388⟩,
  ⟨[17,15,14,13,11],0x4,0x80,2388⟩,
  ⟨[16,14,13,11],0xc400460009,0x18000180008140040,2381⟩,
  ⟨[16,16,14,13,11],0x4,0x80,2392⟩,
  ⟨[17,16,14,13,11],0x3,0x40,2392⟩,
  ⟨[17,14,13,11],0xc200450008,0xf0001c0006040040,2381⟩,
  ⟨[17,17,14,13,11],0x3,0x80,2395⟩,
  ⟨[18,14,13,11],0x6,0x40,2381⟩,
  ⟨[19,14,13,11],0x6,0x40,2381⟩,
  ⟨[20,14,13,11],0x6,0x40,2381⟩]
def gateData150 : Array RowGate := #[
  ⟨[21,14,13,11],0x6,0x40,2381⟩,
  ⟨[22,14,13,11],0x5,0x40,2381⟩,
  ⟨[15,13,11],0x282024401c8014a010d008e0010,0xc04be0000c04bd1400c04bc192ec000000010a000000004,2347⟩,
  ⟨[15,15,13,11],0x8400460009,0x600015000080,2402⟩,
  ⟨[15,15,15,13,11],0x4,0x80,2403⟩,
  ⟨[16,15,15,13,11],0x4,0x80,2403⟩,
  ⟨[17,15,15,13,11],0x3,0x40,2403⟩,
  ⟨[16,15,13,11],0x8400460008,0x600015000040,2402⟩,
  ⟨[16,16,15,13,11],0x3,0x40,2407⟩,
  ⟨[17,16,15,13,11],0x3,0x40,2407⟩,
  ⟨[17,15,13,11],0x6,0x40,2402⟩,
  ⟨[18,15,13,11],0x6,0x40,2402⟩,
  ⟨[19,15,13,11],0x6,0x40,2402⟩,
  ⟨[20,15,13,11],0x6,0x40,2402⟩,
  ⟨[21,15,13,11],0x5,0x40,2402⟩,
  ⟨[22,15,13,11],0x5,0x40,2402⟩]
def gateData151 : Array RowGate := #[
  ⟨[16,13,11],0x1c101840146010900cc004c000d,0x3013000003012fc0003000000000140000,2347⟩,
  ⟨[16,16,13,11],0xc300450007,0x180001800080c0040,2416⟩,
  ⟨[16,16,16,13,11],0x3,0x40,2417⟩,
  ⟨[17,16,13,11],0x6,0x40,2416⟩,
  ⟨[18,16,13,11],0x6,0x40,2416⟩,
  ⟨[19,16,13,11],0x6,0x40,2416⟩,
  ⟨[20,16,13,11],0x5,0x40,2416⟩,
  ⟨[21,16,13,11],0x5,0x40,2416⟩,
  ⟨[22,16,13,11],0x5,0x40,2416⟩,
  ⟨[17,13,11],0x143010500c70089004b000d,0x4c10000c0003000100000000000,2347⟩,
  ⟨[17,17,13,11],0x6,0x40,2425⟩,
  ⟨[18,17,13,11],0x6,0x40,2425⟩,
  ⟨[19,17,13,11],0x5,0x40,2425⟩,
  ⟨[20,17,13,11],0x5,0x40,2425⟩,
  ⟨[21,17,13,11],0x5,0x40,2425⟩,
  ⟨[18,13,11],0x10400c60088004a000c,0xc0003000100000000000,2347⟩]
def gateData152 : Array RowGate := #[
  ⟨[18,18,13,11],0x5,0x40,2431⟩,
  ⟨[19,18,13,11],0x5,0x40,2431⟩,
  ⟨[20,18,13,11],0x5,0x40,2431⟩,
  ⟨[21,18,13,11],0x5,0x40,2431⟩,
  ⟨[19,13,11],0x10400c60088004a000c,0xc0003000100000000000,2347⟩,
  ⟨[19,19,13,11],0x5,0x40,2436⟩,
  ⟨[20,19,13,11],0x5,0x40,2436⟩,
  ⟨[21,19,13,11],0x5,0x40,2436⟩,
  ⟨[20,13,11],0x10400c60088004a000c,0xc0003000240000000000,2347⟩,
  ⟨[20,20,13,11],0x5,0x40,2440⟩,
  ⟨[21,13,11],0x9,0x0,2347⟩,
  ⟨[22,13,11],0x9,0x0,2347⟩,
  ⟨[23,13,11],0x9,0x0,2347⟩,
  ⟨[24,13,11],0x8,0x0,2347⟩,
  ⟨[25,13,11],0x8,0x0,2347⟩,
  ⟨[26,13,11],0x8,0x0,2347⟩]
def gateData153 : Array RowGate := #[
  ⟨[27,13,11],0x8,0x0,2347⟩,
  ⟨[14,11],0xd8200000000000000000000000000000000000000000d420d040cc600000000000000000000000000000c430bc40ac709c9090c084e0000000000000000080107c407860748070a068d060f04d104120000000003c203840347030902cb028d0210015200d400550017,0x22000701036000d800210007804d00802c00230c034000b0408c44cf18034000b0c08c54ce200ac04cd29330b0200132cc4ca3409c0038000e0004600118004601324c04601320e00b00028300c2931cf4c64002c000a14030c0260002400090002404c50131000000130ca0000001034c23c00000042c0000000100000,1884⟩,
  ⟨[14,14,11],0x20301c50148010a008d004d000f,0x134c00030000c04d20c00c0000013445004000000,2449⟩,
  ⟨[14,14,14,11],0xc400460009,0x1800080c0200029140040,2450⟩,
  ⟨[14,14,14,14,11],0x4,0x80,2451⟩,
  ⟨[15,14,14,14,11],0x4,0x80,2451⟩,
  ⟨[16,14,14,14,11],0x4,0x80,2451⟩,
  ⟨[17,14,14,14,11],0x4,0x80,2451⟩,
  ⟨[15,14,14,11],0x10400860009,0x600006000201001000043,2450⟩,
  ⟨[15,15,14,14,11],0x4,0x80,2456⟩,
  ⟨[16,15,14,14,11],0x4,0x80,2456⟩,
  ⟨[17,15,14,14,11],0x3,0x40,2456⟩,
  ⟨[16,14,14,11],0xc400460008,0x18000180008100040,2450⟩,
  ⟨[16,16,14,14,11],0x3,0x40,2460⟩,
  ⟨[17,16,14,14,11],0x3,0x40,2460⟩,
  ⟨[17,14,14,11],0x6,0x40,2450⟩]
def gateData154 : Array RowGate := #[
  ⟨[18,14,14,11],0x6,0x40,2450⟩,
  ⟨[19,14,14,11],0x6,0x40,2450⟩,
  ⟨[20,14,14,11],0x6,0x40,2450⟩,
  ⟨[21,14,14,11],0x5,0x40,2450⟩,
  ⟨[22,14,14,11],0x5,0x40,2450⟩,
  ⟨[15,14,11],0x1c201840147010900cc008d0010,0x4d80135c04d60135404d4000100000000003,2449⟩,
  ⟨[15,15,14,11],0x8400460009,0x54001b000080,2469⟩,
  ⟨[15,15,15,14,11],0x4,0x80,2470⟩,
  ⟨[16,15,15,14,11],0x3,0x40,2470⟩,
  ⟨[17,15,15,14,11],0x3,0x40,2470⟩,
  ⟨[16,15,14,11],0xc300450007,0x180001800080c0040,2469⟩,
  ⟨[16,16,15,14,11],0x3,0x40,2474⟩,
  ⟨[17,15,14,11],0x6,0x40,2469⟩,
  ⟨[18,15,14,11],0x6,0x40,2469⟩,
  ⟨[19,15,14,11],0x6,0x40,2469⟩,
  ⟨[20,15,14,11],0x5,0x40,2469⟩]
def gateData155 : Array RowGate := #[
  ⟨[21,15,14,11],0x5,0x40,2469⟩,
  ⟨[22,15,14,11],0x5,0x40,2469⟩,
  ⟨[16,14,11],0x20101c40186010900cc004c000d,0x29c04dd0137004db0136874d9000000000100000,2449⟩,
  ⟨[16,16,14,11],0xc300450007,0x18000180008080040,2482⟩,
  ⟨[16,16,16,14,11],0x3,0x40,2483⟩,
  ⟨[17,16,14,11],0x6,0x40,2482⟩,
  ⟨[18,16,14,11],0x6,0x40,2482⟩,
  ⟨[19,16,14,11],0x5,0x40,2482⟩,
  ⟨[20,16,14,11],0x5,0x40,2482⟩,
  ⟨[21,16,14,11],0x5,0x40,2482⟩,
  ⟨[17,14,11],0x142010400c60088004a000c,0x4e00137c04de000100000000000,2449⟩,
  ⟨[17,17,14,11],0x6,0x40,2490⟩,
  ⟨[18,17,14,11],0x5,0x40,2490⟩,
  ⟨[19,17,14,11],0x5,0x40,2490⟩,
  ⟨[20,17,14,11],0x5,0x40,2490⟩,
  ⟨[21,17,14,11],0x5,0x40,2490⟩]
def gateData156 : Array RowGate := #[
  ⟨[18,14,11],0x10400c60088004a000c,0x138804e1000240000000000,2449⟩,
  ⟨[18,18,14,11],0x5,0x40,2496⟩,
  ⟨[19,18,14,11],0x5,0x40,2496⟩,
  ⟨[20,18,14,11],0x5,0x40,2496⟩,
  ⟨[21,18,14,11],0x5,0x40,2496⟩,
  ⟨[19,14,11],0x10400c60088004a000c,0x139004e3000240004000000,2449⟩,
  ⟨[19,19,14,11],0x5,0x40,2501⟩,
  ⟨[20,19,14,11],0x5,0x40,2501⟩,
  ⟨[20,14,11],0xc500870049000b,0x4e5000240000000000,2449⟩,
  ⟨[20,20,14,11],0x4,0x40,2504⟩,
  ⟨[21,14,11],0x9,0x0,2449⟩,
  ⟨[22,14,11],0x9,0x0,2449⟩,
  ⟨[23,14,11],0x8,0x0,2449⟩,
  ⟨[24,14,11],0x8,0x0,2449⟩,
  ⟨[25,14,11],0x8,0x0,2449⟩,
  ⟨[26,14,11],0x8,0x0,2449⟩]
def gateData157 : Array RowGate := #[
  ⟨[27,14,11],0x7,0x0,2449⟩,
  ⟨[15,11],0xd4100000000000000000000000000000000000000000d010cc30c8500000000000000000000000000000c410bc30b050a08090a084d00000000000000000000080307c50787074906cc064e051003d3000000000000038403460308028a024d020f0192011400560015,0x3a001100044000e4000d0003404f508038000d04078400e00034301e153d0700e00034501e193cc901f013c8b4f1300b8002e000f0002e000f004f02c0f004ef34034000b08028800c393b8f00d0002c400a2803104ed493b00026000240000013ac44ea013a40009013a100000139c90000000084e6500000,1884⟩,
  ⟨[15,15,11],0x20101c40186010900cc004c000d,0x2a400a8013e404f8013dc74f6000000004040000,2513⟩,
  ⟨[15,15,15,11],0x8300450007,0x540008000040,2514⟩,
  ⟨[15,15,15,15,11],0x3,0x40,2515⟩,
  ⟨[16,15,15,15,11],0x3,0x40,2515⟩,
  ⟨[16,15,15,11],0xc300450007,0x18000180008080040,2514⟩,
  ⟨[16,16,15,15,11],0x3,0x40,2518⟩,
  ⟨[17,15,15,11],0x6,0x40,2514⟩,
  ⟨[18,15,15,11],0x6,0x40,2514⟩,
  ⟨[19,15,15,11],0x5,0x40,2514⟩,
  ⟨[20,15,15,11],0x5,0x40,2514⟩,
  ⟨[21,15,15,11],0x5,0x40,2514⟩,
  ⟨[16,15,11],0x142010600c9008b004d000e,0xaa013f004fb013e80003000000,2513⟩,
  ⟨[16,16,15,11],0x8300450007,0x7001501015000080,2525⟩,
  ⟨[16,16,16,15,11],0x3,0x40,2526⟩]
def gateData158 : Array RowGate := #[
  ⟨[17,16,15,11],0x6,0x40,2525⟩,
  ⟨[18,16,15,11],0x5,0x40,2525⟩,
  ⟨[19,16,15,11],0x5,0x40,2525⟩,
  ⟨[20,16,15,11],0x5,0x40,2525⟩,
  ⟨[21,16,15,11],0x5,0x40,2525⟩,
  ⟨[17,15,11],0x144010600c8004a000c,0x4fe013f40009000000000140000,2513⟩,
  ⟨[17,17,15,11],0x5,0x40,2533⟩,
  ⟨[18,17,15,11],0x5,0x40,2533⟩,
  ⟨[19,17,15,11],0x5,0x40,2533⟩,
  ⟨[20,17,15,11],0x5,0x40,2533⟩,
  ⟨[21,17,15,11],0x5,0x40,2533⟩,
  ⟨[18,15,11],0x144010600c8004a000c,0x500013fc0003000000000200000,2513⟩,
  ⟨[18,18,15,11],0x5,0x40,2539⟩,
  ⟨[19,18,15,11],0x5,0x40,2539⟩,
  ⟨[20,18,15,11],0x5,0x40,2539⟩,
  ⟨[19,15,11],0x10300c500870049000b,0x14080501000240004000000,2513⟩]
def gateData159 : Array RowGate := #[
  ⟨[19,19,15,11],0x5,0x40,2543⟩,
  ⟨[20,19,15,11],0x4,0x40,2543⟩,
  ⟨[20,15,11],0xc400860048000a,0x503000240000000000,2513⟩,
  ⟨[20,20,15,11],0x4,0x40,2546⟩,
  ⟨[21,15,11],0x9,0x0,2513⟩,
  ⟨[22,15,11],0x8,0x0,2513⟩,
  ⟨[23,15,11],0x8,0x0,2513⟩,
  ⟨[24,15,11],0x8,0x0,2513⟩,
  ⟨[25,15,11],0x8,0x0,2513⟩,
  ⟨[26,15,11],0x7,0x0,2513⟩,
  ⟨[16,11],0xa420a040000000000000000000000000000000009c1098408c607c9068c00000000000000000000060205840546050804ca048c040e031000000000000002c20285024701ca018c014e0110009100520014,0x50b00198000e000d800170003830311405c000e140c4650a2004c001708038750929420b01e0008c100b0008c2040000ac002b000ac002400028c00e00034200b20028e004000240009000000507194180505014100000000003000000000,1884⟩,
  ⟨[16,16,11],0x182014400c60088004a000c,0x2ac050d0000c050c0c00c0000000000,2554⟩,
  ⟨[16,16,16,11],0x6,0x40,2555⟩,
  ⟨[17,16,16,11],0x5,0x40,2555⟩,
  ⟨[18,16,16,11],0x5,0x40,2555⟩,
  ⟨[19,16,16,11],0x5,0x40,2555⟩]
def gateData160 : Array RowGate := #[
  ⟨[20,16,16,11],0x5,0x40,2555⟩,
  ⟨[21,16,16,11],0x5,0x40,2555⟩,
  ⟨[17,16,11],0x10400c60088004a000c,0x143c050e0000c0004000000,2554⟩,
  ⟨[17,17,16,11],0x5,0x40,2562⟩,
  ⟨[18,17,16,11],0x5,0x40,2562⟩,
  ⟨[19,17,16,11],0x5,0x40,2562⟩,
  ⟨[20,17,16,11],0x5,0x40,2562⟩,
  ⟨[18,16,11],0x10300c500870049000b,0x144405100000c0000000000,2554⟩,
  ⟨[18,18,16,11],0x5,0x40,2567⟩,
  ⟨[19,18,16,11],0x5,0x40,2567⟩,
  ⟨[20,18,16,11],0x4,0x40,2567⟩,
  ⟨[19,16,11],0xc400860048000a,0x512000240000000000,2554⟩,
  ⟨[19,19,16,11],0x4,0x40,2571⟩,
  ⟨[20,19,16,11],0x4,0x40,2571⟩,
  ⟨[20,16,11],0x9,0x0,2554⟩,
  ⟨[21,16,11],0x8,0x0,2554⟩]
def gateData161 : Array RowGate := #[
  ⟨[22,16,11],0x8,0x0,2554⟩,
  ⟨[23,16,11],0x8,0x0,2554⟩,
  ⟨[24,16,11],0x8,0x0,2554⟩,
  ⟨[25,16,11],0x7,0x0,2554⟩,
  ⟨[26,16,11],0x7,0x0,2554⟩,
  ⟨[17,11],0xac10a430000000000000000000000000000000000000a0309860848074a00000000000000000000070206c406060588050a048c040e02d000000000000002810243020601c9018b014d010f00d100510013,0x51f000e8003208124004401478501a0004c10171418c651d1c06800130c05c751c240ac002b00034001e0546c503401468703401464903401460b0200145cd01700038100d1802cc5163c0100004000240515000240009014500513000000000080000,1884⟩,
  ⟨[17,17,11],0x10300c500870049000b,0x148405200000c0000000000,2581⟩,
  ⟨[17,17,17,11],0x5,0x40,2582⟩,
  ⟨[18,17,17,11],0x5,0x40,2582⟩,
  ⟨[19,17,17,11],0x5,0x40,2582⟩,
  ⟨[20,17,17,11],0x4,0x40,2582⟩,
  ⟨[18,17,11],0x14300c500870049000b,0x5240000c0523054880000000000,2581⟩,
  ⟨[18,18,17,11],0x5,0x40,2587⟩,
  ⟨[19,18,17,11],0x4,0x40,2587⟩,
  ⟨[20,18,17,11],0x4,0x40,2587⟩,
  ⟨[19,17,11],0xc400860048000a,0x5250000c0000000000,2581⟩]
def gateData162 : Array RowGate := #[
  ⟨[19,19,17,11],0x4,0x40,2591⟩,
  ⟨[20,17,11],0x8,0x0,2581⟩,
  ⟨[21,17,11],0x8,0x0,2581⟩,
  ⟨[22,17,11],0x8,0x0,2581⟩,
  ⟨[23,17,11],0x8,0x0,2581⟩,
  ⟨[24,17,11],0x7,0x0,2581⟩,
  ⟨[25,17,11],0x7,0x0,2581⟩,
  ⟨[26,17,11],0x7,0x0,2581⟩,
  ⟨[18,11],0x7820000000000000000000000000000000000000000074406c705c90000000000000000000005810543050504c70489044b03cd034f0000000000000000030202c40287024a020c018f011000900012,0xf4005900164052a18070001a0c04c7529200c4003400134004d00134004d0007c05283007c0527380100004000240009000240000014983000000009000000005000000001,1884⟩,
  ⟨[18,18,11],0xc400860048000a,0x52c014ac0000000000,2600⟩,
  ⟨[18,18,18,11],0x4,0x40,2601⟩,
  ⟨[19,18,18,11],0x4,0x40,2601⟩,
  ⟨[19,18,11],0xc400860048000a,0x52e014b40000000000,2600⟩,
  ⟨[19,19,18,11],0x4,0x40,2604⟩,
  ⟨[20,18,11],0x8,0x0,2600⟩,
  ⟨[21,18,11],0x8,0x0,2600⟩]
def gateData163 : Array RowGate := #[
  ⟨[22,18,11],0x8,0x0,2600⟩,
  ⟨[23,18,11],0x7,0x0,2600⟩,
  ⟨[24,18,11],0x7,0x0,2600⟩,
  ⟨[25,18,11],0x7,0x0,2600⟩,
  ⟨[19,11],0x78306850588000000000000000000000000054204c40446040803ca034c02ce000000000000000002820245020801ca018c014e011000900012,0x61014d820220007020640d4d4403200088101c114d070630018c00310c03800311010c00430008405332c0840532340100009014c40009000240530014bc0000000008000000004,1884⟩,
  ⟨[19,19,11],0xc400860048000a,0x14e40538054dc0004000000,2612⟩,
  ⟨[19,19,19,11],0x4,0x40,2613⟩,
  ⟨[20,19,11],0x8,0x0,2612⟩,
  ⟨[21,19,11],0x8,0x0,2612⟩,
  ⟨[22,19,11],0x7,0x0,2612⟩,
  ⟨[23,19,11],0x7,0x0,2612⟩,
  ⟨[24,19,11],0x7,0x0,2612⟩,
  ⟨[25,19,11],0x7,0x0,2612⟩,
  ⟨[20,11],0x243020501c70189014b010d008f0011,0x400000000400010000900014000000000a000000007,1884⟩,
  ⟨[20,20,11],0x8,0x0,2621⟩,
  ⟨[21,20,11],0x7,0x0,2621⟩]
def gateData164 : Array RowGate := #[
  ⟨[22,20,11],0x7,0x0,2621⟩,
  ⟨[23,20,11],0x7,0x0,2621⟩,
  ⟨[24,20,11],0x7,0x0,2621⟩,
  ⟨[25,20,11],0x6,0x0,2621⟩,
  ⟨[21,11],0x20401c60188014a010c008e0010,0x400014000000000c000000009,1884⟩,
  ⟨[21,21,11],0x7,0x0,2628⟩,
  ⟨[22,21,11],0x7,0x0,2628⟩,
  ⟨[23,21,11],0x7,0x0,2628⟩,
  ⟨[24,21,11],0x6,0x0,2628⟩,
  ⟨[22,11],0x20401c60188014a010c008e0010,0x400014000500004d00000000b,1884⟩,
  ⟨[22,22,11],0x7,0x0,2633⟩,
  ⟨[23,22,11],0x6,0x0,2633⟩,
  ⟨[24,22,11],0x6,0x0,2633⟩,
  ⟨[23,11],0x1850147010900cb008d000f,0x400014000000000d,1884⟩,
  ⟨[23,23,11],0x6,0x0,2637⟩,
  ⟨[24,23,11],0x6,0x0,2637⟩]
def gateData165 : Array RowGate := #[
  ⟨[24,11],0xc,0x0,1884⟩,
  ⟨[25,11],0xc,0x0,1884⟩,
  ⟨[26,11],0xc,0x0,1884⟩,
  ⟨[27,11],0xb,0x0,1884⟩,
  ⟨[28,11],0xb,0x0,1884⟩,
  ⟨[29,11],0xb,0x0,1884⟩,
  ⟨[30,11],0xa,0x0,1884⟩,
  ⟨[31,11],0xa,0x0,1884⟩,
  ⟨[12],0x1a831a47000000000000000000000000000000001a0119c3198519481909000000000000000000000000000018c318841846180917ca178c000000000000000000001742170416c51688164a160b15cd158f00000000000000001543150514c71489144b140c13ce13901351000000000000130412c61288124a120c118f10d20fd30f160dd800000d830d450d070cca0c8c0c4f0b920a9409d608d8075a061b05c40586054a050c048f04120354029601d8015900db005d001e,0x15e40578055dc2576015d40574015cc0572015c40570015bc056e015b4056c015ac056a015a405680159c0566001e00077001ac0565015900563015880561001d4002000080001f01580055f01578055d000b8003001570e0300156d055a44090055941561155748090000c41559500d0002c500a2c03125555d550055301548007101544003f000ec05504153d103b01539154d49531303b00040e54b54028000c20041054a5c02c000a08030a0104952585486402c000a10030c0105151da5460151405440150c000901508900501505000501500953f480140000394f9300000000753d58000053c54000053b4000000a2414e80,0⟩,
  ⟨[12,12],0xf010ec30000000000000000000000000000000000000e820e040d860cc70000000000000000000000000c810c030b850b070a8a09cc08cf0000000000000000088207c407860749070b06cd064f051204140000000003c203840346030902cc028e0210019200d500570017,0x38000e00028000b00028200b00028400d0002c100a180b4000c000b4100c000b4200c000b4304101618904101614a5842c028000c18040d58338128002d0012c15820c138004e00138004e00138058138030001018050e05c3d601100c000408014415fd357e0002400090000c057d015f00000015ec5000015e820000000110044c00000042c0000,2648⟩,
  ⟨[12,12,12],0x1c201840147010900cb008e00500011,0x30000c05870000c00030000c0003000000,2649⟩,
  ⟨[12,12,12,12],0x10300c70089000c,0x18001b0006c0001000046,2650⟩,
  ⟨[12,12,12,12,12],0x8100440007,0x154002c000080,2651⟩,
  ⟨[12,12,12,12,12,12],0x3,0x80,2652⟩,
  ⟨[13,12,12,12,12,12],0x3,0x80,2652⟩,
  ⟨[14,12,12,12,12,12],0x3,0x80,2652⟩]
def gateData166 : Array RowGate := #[
  ⟨[15,12,12,12,12,12],0x3,0x80,2652⟩,
  ⟨[13,12,12,12,12],0x8100440007,0xa4002c000080,2651⟩,
  ⟨[13,13,12,12,12,12],0x3,0x80,2657⟩,
  ⟨[14,13,12,12,12,12],0x3,0x80,2657⟩,
  ⟨[15,13,12,12,12,12],0x3,0x80,2657⟩,
  ⟨[14,12,12,12,12],0x430006,0x1d000080,2651⟩,
  ⟨[14,14,12,12,12,12],0x3,0x80,2661⟩,
  ⟨[15,12,12,12,12],0x5,0x80,2651⟩,
  ⟨[16,12,12,12,12],0x5,0x80,2651⟩,
  ⟨[17,12,12,12,12],0x4,0x80,2651⟩,
  ⟨[18,12,12,12,12],0x4,0x80,2651⟩,
  ⟨[19,12,12,12,12],0x4,0x80,2651⟩,
  ⟨[13,12,12,12],0xc300860049000b,0x1c000608054001b000040,2650⟩,
  ⟨[13,13,12,12,12],0x430006,0x2c000080,2668⟩,
  ⟨[13,13,13,12,12,12],0x3,0x80,2669⟩,
  ⟨[14,13,13,12,12,12],0x3,0x80,2669⟩]
def gateData167 : Array RowGate := #[
  ⟨[14,13,12,12,12],0x430005,0x1d000080,2668⟩,
  ⟨[14,14,13,12,12,12],0x2,0x40,2672⟩,
  ⟨[15,13,12,12,12],0x5,0x80,2668⟩,
  ⟨[16,13,12,12,12],0x4,0x40,2668⟩,
  ⟨[17,13,12,12,12],0x4,0x40,2668⟩,
  ⟨[18,13,12,12,12],0x4,0x80,2668⟩,
  ⟨[19,13,12,12,12],0x4,0x80,2668⟩,
  ⟨[14,12,12,12],0x10100c50049000a,0x3c0015000540074200040,2650⟩,
  ⟨[14,14,12,12,12],0x430005,0x2a000080,2679⟩,
  ⟨[14,14,14,12,12,12],0x2,0x40,2680⟩,
  ⟨[15,14,12,12,12],0x4,0x80,2679⟩,
  ⟨[16,14,12,12,12],0x4,0x80,2679⟩,
  ⟨[17,14,12,12,12],0x4,0x80,2679⟩,
  ⟨[18,14,12,12,12],0x4,0x80,2679⟩,
  ⟨[15,12,12,12],0xc40046000a,0x7000180008100040,2650⟩,
  ⟨[15,15,12,12,12],0x4,0x80,2686⟩]
def gateData168 : Array RowGate := #[
  ⟨[16,15,12,12,12],0x4,0x80,2686⟩,
  ⟨[17,15,12,12,12],0x4,0xa00,2686⟩,
  ⟨[18,15,12,12,12],0x4,0xa00,2686⟩,
  ⟨[16,12,12,12],0xc40046000a,0x3c00070801c0006040040,2650⟩,
  ⟨[16,16,12,12,12],0x4,0x80,2691⟩,
  ⟨[17,16,12,12,12],0x4,0x80,2691⟩,
  ⟨[18,16,12,12,12],0x4,0xa00,2691⟩,
  ⟨[17,12,12,12],0xc300460009,0x64000f0401c00060c0040,2650⟩,
  ⟨[17,17,12,12,12],0x4,0x80,2695⟩,
  ⟨[18,12,12,12],0x7,0x40,2650⟩,
  ⟨[19,12,12,12],0x7,0x40,2650⟩,
  ⟨[20,12,12,12],0x6,0x40,2650⟩,
  ⟨[21,12,12,12],0x6,0x40,2650⟩,
  ⟨[22,12,12,12],0x6,0x40,2650⟩,
  ⟨[23,12,12,12],0x6,0x40,2650⟩,
  ⟨[13,12,12],0x20101c401860148010b00cd004f0010,0xc058a0162400030162000030000000042c0000,2649⟩]
def gateData169 : Array RowGate := #[
  ⟨[13,13,12,12],0x10200850048000b,0x700018100600020101b000040,2703⟩,
  ⟨[13,13,13,12,12],0x430006,0x2c000080,2704⟩,
  ⟨[13,13,13,13,12,12],0x3,0x80,2705⟩,
  ⟨[14,13,13,13,12,12],0x2,0x40,2705⟩,
  ⟨[14,13,13,12,12],0x430005,0x2c000080,2704⟩,
  ⟨[14,14,13,13,12,12],0x2,0x40,2708⟩,
  ⟨[15,13,13,12,12],0x4,0x80,2704⟩,
  ⟨[16,13,13,12,12],0x4,0x80,2704⟩,
  ⟨[17,13,13,12,12],0x4,0x80,2704⟩,
  ⟨[18,13,13,12,12],0x4,0x80,2704⟩,
  ⟨[14,13,12,12],0x10100c40087000a,0x3c00060006c0001000043,2703⟩,
  ⟨[14,14,13,12,12],0x4,0x80,2714⟩,
  ⟨[15,14,13,12,12],0x4,0x80,2714⟩,
  ⟨[16,14,13,12,12],0x4,0x80,2714⟩,
  ⟨[17,14,13,12,12],0x4,0x80,2714⟩,
  ⟨[18,14,13,12,12],0x4,0x80,2714⟩]
def gateData170 : Array RowGate := #[
  ⟨[15,13,12,12],0x1040086000a,0x7000183006000203001000045,2703⟩,
  ⟨[15,15,13,12,12],0x4,0x80,2720⟩,
  ⟨[16,15,13,12,12],0x4,0x80,2720⟩,
  ⟨[17,15,13,12,12],0x4,0x80,2720⟩,
  ⟨[18,15,13,12,12],0x4,0xa00,2720⟩,
  ⟨[16,13,12,12],0x8400460009,0x3c0007042682006000040,2703⟩,
  ⟨[16,16,13,12,12],0x4,0x80,2725⟩,
  ⟨[17,16,13,12,12],0x4,0x80,2725⟩,
  ⟨[17,13,12,12],0xc200450008,0xf0001c0006080040,2703⟩,
  ⟨[17,17,13,12,12],0x3,0x80,2728⟩,
  ⟨[18,13,12,12],0x7,0x40,2703⟩,
  ⟨[19,13,12,12],0x6,0x40,2703⟩,
  ⟨[20,13,12,12],0x6,0x40,2703⟩,
  ⟨[21,13,12,12],0x6,0x40,2703⟩,
  ⟨[22,13,12,12],0x6,0x40,2703⟩,
  ⟨[23,13,12,12],0x5,0x40,2703⟩]
def gateData171 : Array RowGate := #[
  ⟨[14,12,12],0x1c101830145010800ca008d004d000f,0x30000c00030000c00030000c0004000000,2649⟩,
  ⟨[14,14,12,12],0x10100c40047000a,0x1c0015000200029180040,2736⟩,
  ⟨[14,14,14,12,12],0x4,0x80,2737⟩,
  ⟨[15,14,14,12,12],0x4,0x80,2737⟩,
  ⟨[16,14,14,12,12],0x4,0x80,2737⟩,
  ⟨[17,14,14,12,12],0x4,0x80,2737⟩,
  ⟨[18,14,14,12,12],0x4,0x80,2737⟩,
  ⟨[15,14,12,12],0xc400460009,0x18000180008080040,2736⟩,
  ⟨[15,15,14,12,12],0x4,0x80,2743⟩,
  ⟨[16,15,14,12,12],0x4,0x80,2743⟩,
  ⟨[17,15,14,12,12],0x4,0x80,2743⟩,
  ⟨[16,14,12,12],0xc400460009,0x18000180008140040,2736⟩,
  ⟨[16,16,14,12,12],0x4,0x80,2747⟩,
  ⟨[17,16,14,12,12],0x3,0x40,2747⟩,
  ⟨[17,14,12,12],0xc200450008,0xf0001c0006040040,2736⟩,
  ⟨[17,17,14,12,12],0x3,0x80,2750⟩]
def gateData172 : Array RowGate := #[
  ⟨[18,14,12,12],0x6,0x40,2736⟩,
  ⟨[19,14,12,12],0x6,0x40,2736⟩,
  ⟨[20,14,12,12],0x6,0x40,2736⟩,
  ⟨[21,14,12,12],0x6,0x40,2736⟩,
  ⟨[22,14,12,12],0x5,0x40,2736⟩,
  ⟨[15,12,12],0x1c30185014700ca008c004d000f,0x58e01634058c0000c058b1800c0004000000,2649⟩,
  ⟨[15,15,12,12],0x10400860009,0x7001501006000201001000043,2757⟩,
  ⟨[15,15,15,12,12],0x4,0x80,2758⟩,
  ⟨[16,15,15,12,12],0x4,0x80,2758⟩,
  ⟨[17,15,15,12,12],0x3,0x40,2758⟩,
  ⟨[16,15,12,12],0xc300450008,0x18000180008100040,2757⟩,
  ⟨[16,16,15,12,12],0x3,0x40,2762⟩,
  ⟨[17,16,15,12,12],0x3,0x80,2762⟩,
  ⟨[17,15,12,12],0x6,0x40,2757⟩,
  ⟨[18,15,12,12],0x6,0x40,2757⟩,
  ⟨[19,15,12,12],0x6,0x40,2757⟩]
def gateData173 : Array RowGate := #[
  ⟨[20,15,12,12],0x6,0x40,2757⟩,
  ⟨[21,15,12,12],0x5,0x40,2757⟩,
  ⟨[22,15,12,12],0x5,0x40,2757⟩,
  ⟨[16,12,12],0x1c10184014600c9008c004c000d,0x30000c000300010058f1400c0004000000,2649⟩,
  ⟨[16,16,12,12],0xc300450007,0x180001800080c0040,2771⟩,
  ⟨[16,16,16,12,12],0x3,0x40,2772⟩,
  ⟨[17,16,12,12],0x6,0x40,2771⟩,
  ⟨[18,16,12,12],0x6,0x40,2771⟩,
  ⟨[19,16,12,12],0x6,0x40,2771⟩,
  ⟨[20,16,12,12],0x5,0x40,2771⟩,
  ⟨[21,16,12,12],0x5,0x40,2771⟩,
  ⟨[22,16,12,12],0x5,0x40,2771⟩,
  ⟨[17,12,12],0x143010500c70089004b000d,0x30000c0590000100000000000,2649⟩,
  ⟨[17,17,12,12],0x6,0x40,2780⟩,
  ⟨[18,17,12,12],0x6,0x40,2780⟩,
  ⟨[19,17,12,12],0x5,0x40,2780⟩]
def gateData174 : Array RowGate := #[
  ⟨[20,17,12,12],0x5,0x40,2780⟩,
  ⟨[21,17,12,12],0x5,0x40,2780⟩,
  ⟨[18,12,12],0x10400c60088004a000c,0xc0003000100000000000,2649⟩,
  ⟨[18,18,12,12],0x5,0x40,2786⟩,
  ⟨[19,18,12,12],0x5,0x40,2786⟩,
  ⟨[20,18,12,12],0x5,0x40,2786⟩,
  ⟨[21,18,12,12],0x5,0x40,2786⟩,
  ⟨[19,12,12],0x10400c60088004a000c,0xc0591000100000000000,2649⟩,
  ⟨[19,19,12,12],0x5,0x40,2791⟩,
  ⟨[20,19,12,12],0x5,0x40,2791⟩,
  ⟨[21,19,12,12],0x5,0x40,2791⟩,
  ⟨[20,12,12],0x10400c60088004a000c,0xc0592000240000000000,2649⟩,
  ⟨[20,20,12,12],0x5,0x40,2795⟩,
  ⟨[21,12,12],0x9,0x0,2649⟩,
  ⟨[22,12,12],0x9,0x0,2649⟩,
  ⟨[23,12,12],0x9,0x0,2649⟩]
def gateData175 : Array RowGate := #[
  ⟨[24,12,12],0x8,0x0,2649⟩,
  ⟨[25,12,12],0x8,0x0,2649⟩,
  ⟨[26,12,12],0x8,0x0,2649⟩,
  ⟨[27,12,12],0x8,0x0,2649⟩,
  ⟨[13,12],0xd8200000000000000000000000000000000000000000d420cc40c4500000000000000000000000000000bc20b440ac60a0808cb080e000000000000000007c107830745070806ca068c054e04d103d30000000003810344030602c9028b020e0190011100d400560017,0x4c000d00038000d04038000d0c02800270402800270802800270c02c000a0809c400b00028402715670959b280c0000c31668d02d000d4003500104004100104000a0003020102412cb599340e0059840028000c18040d5974801000090002400030000c000301658c00001654700001650c5930000000043c0000,2648⟩,
  ⟨[13,13,12],0x1c301860148010a00cd004f0010,0x5a20168405a00167c059e00000059d180000,2804⟩,
  ⟨[13,13,13,12],0xc200850048000a,0x60006c001b000040,2805⟩,
  ⟨[13,13,13,13,12],0x430005,0x2c000080,2806⟩,
  ⟨[13,13,13,13,13,12],0x2,0x40,2807⟩,
  ⟨[14,13,13,13,13,12],0x2,0x40,2807⟩,
  ⟨[14,13,13,13,12],0x4,0x80,2806⟩,
  ⟨[15,13,13,13,12],0x4,0x80,2806⟩,
  ⟨[16,13,13,13,12],0x4,0x80,2806⟩,
  ⟨[17,13,13,13,12],0x4,0x80,2806⟩,
  ⟨[18,13,13,13,12],0x4,0x80,2806⟩,
  ⟨[14,13,13,12],0x10100c40087000a,0x1c00060006c0001000042,2805⟩]
def gateData176 : Array RowGate := #[
  ⟨[14,14,13,13,12],0x4,0x80,2815⟩,
  ⟨[15,14,13,13,12],0x4,0x80,2815⟩,
  ⟨[16,14,13,13,12],0x4,0x80,2815⟩,
  ⟨[17,14,13,13,12],0x4,0x80,2815⟩,
  ⟨[18,14,13,13,12],0x4,0x80,2815⟩,
  ⟨[15,13,13,12],0x10400860009,0x7000182006000202001000044,2805⟩,
  ⟨[15,15,13,13,12],0x4,0x80,2821⟩,
  ⟨[16,15,13,13,12],0x4,0x80,2821⟩,
  ⟨[17,15,13,13,12],0x4,0x80,2821⟩,
  ⟨[16,13,13,12],0x10400860009,0x600006000205001000046,2805⟩,
  ⟨[16,16,13,13,12],0x4,0x80,2825⟩,
  ⟨[17,16,13,13,12],0x3,0x40,2825⟩,
  ⟨[17,13,13,12],0xc200450008,0xf0001c0006040080,2805⟩,
  ⟨[17,17,13,13,12],0x3,0x80,2828⟩,
  ⟨[18,13,13,12],0x6,0x40,2805⟩,
  ⟨[19,13,13,12],0x6,0x40,2805⟩]
def gateData177 : Array RowGate := #[
  ⟨[20,13,13,12],0x6,0x40,2805⟩,
  ⟨[21,13,13,12],0x6,0x40,2805⟩,
  ⟨[22,13,13,12],0x5,0x40,2805⟩,
  ⟨[14,13,12],0x1820145010700c9008c004e0010,0xc05a40168c00030000c0003000000,2804⟩,
  ⟨[14,14,13,12],0xc400460009,0x1800080c0200029140040,2835⟩,
  ⟨[14,14,14,13,12],0x4,0x80,2836⟩,
  ⟨[15,14,14,13,12],0x4,0x80,2836⟩,
  ⟨[16,14,14,13,12],0x4,0x80,2836⟩,
  ⟨[17,14,14,13,12],0x4,0x80,2836⟩,
  ⟨[15,14,13,12],0x8300460009,0x7000181015000080,2835⟩,
  ⟨[15,15,14,13,12],0x4,0x80,2841⟩,
  ⟨[16,15,14,13,12],0x4,0x80,2841⟩,
  ⟨[17,15,14,13,12],0x3,0x80,2841⟩,
  ⟨[16,14,13,12],0xc300450008,0x18000180008100040,2835⟩,
  ⟨[16,16,14,13,12],0x3,0x40,2845⟩,
  ⟨[17,16,14,13,12],0x3,0x80,2845⟩]
def gateData178 : Array RowGate := #[
  ⟨[17,14,13,12],0x6,0x40,2835⟩,
  ⟨[18,14,13,12],0x6,0x40,2835⟩,
  ⟨[19,14,13,12],0x6,0x40,2835⟩,
  ⟨[20,14,13,12],0x6,0x40,2835⟩,
  ⟨[21,14,13,12],0x5,0x40,2835⟩,
  ⟨[22,14,13,12],0x5,0x40,2835⟩,
  ⟨[15,13,12],0x242020401c70189010c008d0010,0x5a9016a005a701698000001694700000010900000000a,2804⟩,
  ⟨[15,15,13,12],0x8400460009,0x54001b000080,2854⟩,
  ⟨[15,15,15,13,12],0x4,0x80,2855⟩,
  ⟨[16,15,15,13,12],0x3,0x40,2855⟩,
  ⟨[17,15,15,13,12],0x3,0x40,2855⟩,
  ⟨[16,15,13,12],0xc300450007,0x180001800080c0040,2854⟩,
  ⟨[16,16,15,13,12],0x3,0x40,2859⟩,
  ⟨[17,15,13,12],0x6,0x40,2854⟩,
  ⟨[18,15,13,12],0x6,0x40,2854⟩,
  ⟨[19,15,13,12],0x6,0x40,2854⟩]
def gateData179 : Array RowGate := #[
  ⟨[20,15,13,12],0x5,0x40,2854⟩,
  ⟨[21,15,13,12],0x5,0x40,2854⟩,
  ⟨[22,15,13,12],0x5,0x40,2854⟩,
  ⟨[16,13,12],0x1c10183014500c7008a004b000d,0xa7016b005ab0000c05aa0c00c0004000000,2804⟩,
  ⟨[16,16,13,12],0xc100440007,0x7000180008080040,2867⟩,
  ⟨[16,16,16,13,12],0x3,0x80,2868⟩,
  ⟨[17,16,13,12],0x6,0x40,2867⟩,
  ⟨[18,16,13,12],0x6,0x40,2867⟩,
  ⟨[19,16,13,12],0x5,0x40,2867⟩,
  ⟨[20,16,13,12],0x5,0x40,2867⟩,
  ⟨[21,16,13,12],0x5,0x40,2867⟩,
  ⟨[17,13,12],0x142010400c60088004a000c,0x5af016b805ad000100000000000,2804⟩,
  ⟨[17,17,13,12],0x6,0x40,2875⟩,
  ⟨[18,17,13,12],0x5,0x40,2875⟩,
  ⟨[19,17,13,12],0x5,0x40,2875⟩,
  ⟨[20,17,13,12],0x5,0x40,2875⟩]
def gateData180 : Array RowGate := #[
  ⟨[21,17,13,12],0x5,0x40,2875⟩,
  ⟨[18,13,12],0x10400c60088004a000c,0x16c405b0000240000000000,2804⟩,
  ⟨[18,18,13,12],0x5,0x40,2881⟩,
  ⟨[19,18,13,12],0x5,0x40,2881⟩,
  ⟨[20,18,13,12],0x5,0x40,2881⟩,
  ⟨[21,18,13,12],0x5,0x40,2881⟩,
  ⟨[19,13,12],0x10400c60088004a000c,0x16cc05b2000240004000000,2804⟩,
  ⟨[19,19,13,12],0x5,0x40,2886⟩,
  ⟨[20,19,13,12],0x5,0x40,2886⟩,
  ⟨[20,13,12],0xc500870049000b,0x5b4000240000000000,2804⟩,
  ⟨[20,20,13,12],0x4,0x40,2889⟩,
  ⟨[21,13,12],0x9,0x0,2804⟩,
  ⟨[22,13,12],0x9,0x0,2804⟩,
  ⟨[23,13,12],0x8,0x0,2804⟩,
  ⟨[24,13,12],0x8,0x0,2804⟩,
  ⟨[25,13,12],0x8,0x0,2804⟩]
def gateData181 : Array RowGate := #[
  ⟨[26,13,12],0x8,0x0,2804⟩,
  ⟨[27,13,12],0x7,0x0,2804⟩,
  ⟨[14,12],0xc020b8400000000000000000000000000000b410ac30a450987084a07cd0000000000000000000007820744070706c9068b054e04d003920000000000000343030502c8028a024d020f015100d300550016,0x5c0017016fc300b0002c00230802c00230c034000b0808c400d0002c4023156f885bd2409005bc3009c003800118004600118000a00030702d256ecc5ba340b805b93c02c000a10030b5b84004110090002400030000c05b7016d800000001025b5340000004280000000480000,2648⟩,
  ⟨[14,14,12],0x1c101840147010900cc008d0010,0x30170c05c20170405c00000c0000000006,2898⟩,
  ⟨[14,14,14,12],0xc400860009,0x150006c0001000047,2899⟩,
  ⟨[14,14,14,14,12],0x4,0x80,2900⟩,
  ⟨[15,14,14,14,12],0x4,0x80,2900⟩,
  ⟨[16,14,14,14,12],0x4,0x80,2900⟩,
  ⟨[17,14,14,14,12],0x3,0x40,2900⟩,
  ⟨[15,14,14,12],0x8400460009,0x54001b000080,2899⟩,
  ⟨[15,15,14,14,12],0x4,0x80,2905⟩,
  ⟨[16,15,14,14,12],0x3,0x40,2905⟩,
  ⟨[17,15,14,14,12],0x3,0x40,2905⟩,
  ⟨[16,14,14,12],0xc300450007,0x180001800080c0040,2899⟩,
  ⟨[16,16,14,14,12],0x3,0x40,2909⟩,
  ⟨[17,14,14,12],0x6,0x40,2899⟩]
def gateData182 : Array RowGate := #[
  ⟨[18,14,14,12],0x6,0x40,2899⟩,
  ⟨[19,14,14,12],0x6,0x40,2899⟩,
  ⟨[20,14,14,12],0x5,0x40,2899⟩,
  ⟨[21,14,14,12],0x5,0x40,2899⟩,
  ⟨[22,14,14,12],0x5,0x40,2899⟩,
  ⟨[15,14,12],0x20101c40186014800cb004c000d,0x2a400a8002b005c50001005c41c0000004200000,2898⟩,
  ⟨[15,15,14,12],0x8300450007,0x540008000040,2917⟩,
  ⟨[15,15,15,14,12],0x3,0x40,2918⟩,
  ⟨[16,15,15,14,12],0x3,0x40,2918⟩,
  ⟨[16,15,14,12],0xc100440007,0x7000180008080040,2917⟩,
  ⟨[16,16,15,14,12],0x3,0x80,2921⟩,
  ⟨[17,15,14,12],0x6,0x40,2917⟩,
  ⟨[18,15,14,12],0x6,0x40,2917⟩,
  ⟨[19,15,14,12],0x5,0x40,2917⟩,
  ⟨[20,15,14,12],0x5,0x40,2917⟩,
  ⟨[21,15,14,12],0x5,0x40,2917⟩]
def gateData183 : Array RowGate := #[
  ⟨[16,14,12],0x142010500c7008a004b000e,0xaa002b405c60000c0009000000,2898⟩,
  ⟨[16,16,14,12],0xc100440007,0x7000180008040080,2928⟩,
  ⟨[16,16,16,14,12],0x3,0x80,2929⟩,
  ⟨[17,16,14,12],0x6,0x40,2928⟩,
  ⟨[18,16,14,12],0x5,0x40,2928⟩,
  ⟨[19,16,14,12],0x5,0x40,2928⟩,
  ⟨[20,16,14,12],0x5,0x40,2928⟩,
  ⟨[21,16,14,12],0x5,0x40,2928⟩,
  ⟨[17,14,12],0x10400c60088004a000c,0x2bc00ae000240004000000,2898⟩,
  ⟨[17,17,14,12],0x5,0x40,2936⟩,
  ⟨[18,17,14,12],0x5,0x40,2936⟩,
  ⟨[19,17,14,12],0x5,0x40,2936⟩,
  ⟨[20,17,14,12],0x5,0x40,2936⟩,
  ⟨[21,17,14,12],0x5,0x40,2936⟩,
  ⟨[18,14,12],0x10400c60088004a000c,0x2c400b00000c0004000000,2898⟩,
  ⟨[18,18,14,12],0x5,0x40,2942⟩]
def gateData184 : Array RowGate := #[
  ⟨[19,18,14,12],0x5,0x40,2942⟩,
  ⟨[20,18,14,12],0x5,0x40,2942⟩,
  ⟨[19,14,12],0x10300c500870049000b,0x171c00b2000240004000000,2898⟩,
  ⟨[19,19,14,12],0x5,0x40,2946⟩,
  ⟨[20,19,14,12],0x4,0x40,2946⟩,
  ⟨[20,14,12],0xc400860048000a,0x5c8000240000000000,2898⟩,
  ⟨[20,20,14,12],0x4,0x40,2949⟩,
  ⟨[21,14,12],0x9,0x0,2898⟩,
  ⟨[22,14,12],0x8,0x0,2898⟩,
  ⟨[23,14,12],0x8,0x0,2898⟩,
  ⟨[24,14,12],0x8,0x0,2898⟩,
  ⟨[25,14,12],0x8,0x0,2898⟩,
  ⟨[26,14,12],0x7,0x0,2898⟩,
  ⟨[15,12],0xcc10c82000000000000000000000000000000000c410bc40b0609c9088c000000000000000000000802078407460708068b05cd048f03900000000000000343030502c70289024c020e0190011300930015,0x1300068000d00034001e0c038000d08078400e00034401e1576075d72005c000e0403465d629754b0230175010230174c303c000f0003c01748a03c01744b5d030034000b04028700c3573ce00d0002c300a24030f0090173800030000c05cd0173005cb01728f00001724c000000007000000002,2648⟩,
  ⟨[15,15,12],0x143010500c8008b004b000e,0x5dc0176c05da017640004000000,2957⟩,
  ⟨[15,15,15,12],0xc300450007,0x15000200029100080,2958⟩]
def gateData185 : Array RowGate := #[
  ⟨[15,15,15,15,12],0x3,0x40,2959⟩,
  ⟨[16,15,15,15,12],0x3,0x40,2959⟩,
  ⟨[16,15,15,12],0xc100440007,0x7000180008040080,2958⟩,
  ⟨[16,16,15,15,12],0x3,0x80,2962⟩,
  ⟨[17,15,15,12],0x6,0x40,2958⟩,
  ⟨[18,15,15,12],0x5,0x40,2958⟩,
  ⟨[19,15,15,12],0x5,0x40,2958⟩,
  ⟨[20,15,15,12],0x5,0x40,2958⟩,
  ⟨[21,15,15,12],0x5,0x40,2958⟩,
  ⟨[16,15,12],0x142010400c60088004a000c,0xab0177805dd0000c0000000000,2957⟩,
  ⟨[16,16,15,12],0x6,0x40,2969⟩,
  ⟨[17,16,15,12],0x5,0x40,2969⟩,
  ⟨[18,16,15,12],0x5,0x40,2969⟩,
  ⟨[19,16,15,12],0x5,0x40,2969⟩,
  ⟨[20,16,15,12],0x5,0x40,2969⟩,
  ⟨[21,16,15,12],0x5,0x40,2969⟩]
def gateData186 : Array RowGate := #[
  ⟨[17,15,12],0x10400c60088004a000c,0x178005df0000c0004000000,2957⟩,
  ⟨[17,17,15,12],0x5,0x40,2976⟩,
  ⟨[18,17,15,12],0x5,0x40,2976⟩,
  ⟨[19,17,15,12],0x5,0x40,2976⟩,
  ⟨[20,17,15,12],0x5,0x40,2976⟩,
  ⟨[18,15,12],0x10300c500870049000b,0x178805e10000c0000000000,2957⟩,
  ⟨[18,18,15,12],0x5,0x40,2981⟩,
  ⟨[19,18,15,12],0x5,0x40,2981⟩,
  ⟨[20,18,15,12],0x4,0x40,2981⟩,
  ⟨[19,15,12],0xc400860048000a,0x5e3000240000000000,2957⟩,
  ⟨[19,19,15,12],0x4,0x40,2985⟩,
  ⟨[20,19,15,12],0x4,0x40,2985⟩,
  ⟨[20,15,12],0x9,0x0,2957⟩,
  ⟨[21,15,12],0x8,0x0,2957⟩,
  ⟨[22,15,12],0x8,0x0,2957⟩,
  ⟨[23,15,12],0x8,0x0,2957⟩]
def gateData187 : Array RowGate := #[
  ⟨[24,15,12],0x8,0x0,2957⟩,
  ⟨[25,15,12],0x7,0x0,2957⟩,
  ⟨[26,15,12],0x7,0x0,2957⟩,
  ⟨[16,12],0xa01000000000000000000000000000000000000098308c507c706ca000000000000000000000681060305c50587054904cb03cd02cf00000000000002810243020701c9018b014d00d0009100510013,0x88000e017a820170003820311005c000e100c455e91804c00170403865e82408c000b0008c10400010000400010005e728034000b1408c600a2c038000d0402c700a3401000040000c00030000c00030179805e53d7900000000000,2648⟩,
  ⟨[16,16,12],0x10400c60088004a000c,0x17b405ec017ac0004000000,2995⟩,
  ⟨[16,16,16,12],0x5,0x40,2996⟩,
  ⟨[17,16,16,12],0x5,0x40,2996⟩,
  ⟨[18,16,16,12],0x5,0x40,2996⟩,
  ⟨[19,16,16,12],0x5,0x40,2996⟩,
  ⟨[20,16,16,12],0x5,0x40,2996⟩,
  ⟨[17,16,12],0x10300c500870049000b,0x17bc05ee0000c0004000000,2995⟩,
  ⟨[17,17,16,12],0x5,0x40,3002⟩,
  ⟨[18,17,16,12],0x5,0x40,3002⟩,
  ⟨[19,17,16,12],0x5,0x40,3002⟩,
  ⟨[20,17,16,12],0x4,0x40,3002⟩,
  ⟨[18,16,12],0x10300c500870049000b,0x17c805f1017c00004000000,2995⟩]
def gateData188 : Array RowGate := #[
  ⟨[18,18,16,12],0x5,0x40,3007⟩,
  ⟨[19,18,16,12],0x4,0x40,3007⟩,
  ⟨[20,18,16,12],0x4,0x40,3007⟩,
  ⟨[19,16,12],0xc400860048000a,0x5f30000c0000000000,2995⟩,
  ⟨[19,19,16,12],0x4,0x40,3011⟩,
  ⟨[20,16,12],0x8,0x0,2995⟩,
  ⟨[21,16,12],0x8,0x0,2995⟩,
  ⟨[22,16,12],0x8,0x0,2995⟩,
  ⟨[23,16,12],0x8,0x0,2995⟩,
  ⟨[24,16,12],0x7,0x0,2995⟩,
  ⟨[25,16,12],0x7,0x0,2995⟩,
  ⟨[26,16,12],0x7,0x0,2995⟩,
  ⟨[17,12],0x74406460549000000000000000000000000050204c404860448040a03cd029000000000000000000243020601c8018b014d010f00d000520013,0x130005c25fd0c04c006e057f045fb1406800130805c65fa20078001e00100004000100003400038000d1402cb5f9397e0f0040000c0003017dc05f6017d405f4000000000340000,2648⟩,
  ⟨[17,17,12],0x143010500c70089000b,0x600017fc05fe000240000000004,3020⟩,
  ⟨[17,17,17,12],0x5,0x40,3021⟩,
  ⟨[18,17,17,12],0x5,0x40,3021⟩]
def gateData189 : Array RowGate := #[
  ⟨[19,17,17,12],0x4,0x40,3021⟩,
  ⟨[20,17,17,12],0x4,0x40,3021⟩,
  ⟨[18,17,12],0xc400860048000a,0x602018040004000000,3020⟩,
  ⟨[18,18,17,12],0x4,0x40,3026⟩,
  ⟨[19,18,17,12],0x4,0x40,3026⟩,
  ⟨[19,17,12],0xc400860048000a,0x6040180c0004000000,3020⟩,
  ⟨[19,19,17,12],0x4,0x40,3029⟩,
  ⟨[20,17,12],0x8,0x0,3020⟩,
  ⟨[21,17,12],0x8,0x0,3020⟩,
  ⟨[22,17,12],0x8,0x0,3020⟩,
  ⟨[23,17,12],0x7,0x0,3020⟩,
  ⟨[24,17,12],0x7,0x0,3020⟩,
  ⟨[25,17,12],0x7,0x0,3020⟩,
  ⟨[18,12],0x8030705060800000000000000000000000005c1058405460508040a03cc030f000000000000000002c202840248020a01cc014e011000520012,0x5b01834201a0016c160c0d82c401c00068201319828700d00134004d00134000e00034501e1d82490360007c06083581ce0040001000030000c0003000000606098140000000004000400000,2648⟩,
  ⟨[18,18,12],0xc400860048000a,0x60f018380009000000,3037⟩,
  ⟨[18,18,18,12],0x4,0x40,3038⟩]
def gateData190 : Array RowGate := #[
  ⟨[19,18,18,12],0x4,0x40,3038⟩,
  ⟨[19,18,12],0xc400860048000a,0x2cc0611058400003000000,3037⟩,
  ⟨[19,19,18,12],0x4,0x40,3041⟩,
  ⟨[20,18,12],0x8,0x0,3037⟩,
  ⟨[21,18,12],0x8,0x0,3037⟩,
  ⟨[22,18,12],0x7,0x0,3037⟩,
  ⟨[23,18,12],0x7,0x0,3037⟩,
  ⟨[24,18,12],0x7,0x0,3037⟩,
  ⟨[25,18,12],0x7,0x0,3037⟩,
  ⟨[19,12],0x2830245020701c9018b010d008f0011,0x10000000000000400024000000000a000000007000000003,2648⟩,
  ⟨[19,19,12],0x8,0x0,3049⟩,
  ⟨[20,19,12],0x8,0x0,3049⟩,
  ⟨[21,19,12],0x7,0x0,3049⟩,
  ⟨[22,19,12],0x7,0x0,3049⟩,
  ⟨[23,19,12],0x7,0x0,3049⟩,
  ⟨[24,19,12],0x7,0x0,3049⟩]
def gateData191 : Array RowGate := #[
  ⟨[25,19,12],0x6,0x0,3049⟩,
  ⟨[20,12],0x20401c60188014a010c008e0010,0x4000140000000009000000006,2648⟩,
  ⟨[20,20,12],0x7,0x0,3057⟩,
  ⟨[21,20,12],0x7,0x0,3057⟩,
  ⟨[22,20,12],0x7,0x0,3057⟩,
  ⟨[23,20,12],0x7,0x0,3057⟩,
  ⟨[24,20,12],0x6,0x0,3057⟩,
  ⟨[21,12],0x20401c60188014a010c008e0010,0x400014000000000b000000008,2648⟩,
  ⟨[21,21,12],0x7,0x0,3063⟩,
  ⟨[22,21,12],0x7,0x0,3063⟩,
  ⟨[23,21,12],0x6,0x0,3063⟩,
  ⟨[24,21,12],0x6,0x0,3063⟩,
  ⟨[22,12],0x1850147010900cb008d000f,0x10000400004000000000a,2648⟩,
  ⟨[22,22,12],0x6,0x0,3068⟩,
  ⟨[23,22,12],0x6,0x0,3068⟩,
  ⟨[24,22,12],0x6,0x0,3068⟩]
def gateData192 : Array RowGate := #[
  ⟨[23,12],0x1850147010900cb008d000f,0x10000400014000000000c,2648⟩,
  ⟨[23,23,12],0x6,0x0,3072⟩,
  ⟨[24,12],0xc,0x0,2648⟩,
  ⟨[25,12],0xc,0x0,2648⟩,
  ⟨[26,12],0xb,0x0,2648⟩,
  ⟨[27,12],0xb,0x0,2648⟩,
  ⟨[28,12],0xb,0x0,2648⟩,
  ⟨[29,12],0xa,0x0,2648⟩,
  ⟨[30,12],0xa,0x0,2648⟩,
  ⟨[31,12],0xa,0x0,2648⟩,
  ⟨[13],0x1843180500000000000000000000000000000000000017821744170616c8000000000000000000000000000016811643160515c71589154b000000000000000000000000150214c414861448140a13cc138e00000000000000001341130312c512881249120b11cd118f1150000000000000110310c510871049100b0fcd0f500e910d940d1600000cc20c840c460c090bcb0b8e0ad109d30915085706d9055b050304c50489044b040e039102d3025501d70119009b005c001d,0x192c064a0992406480191c16460191406440190c0642019040640018fc063e018f4063c018ec063a018e40072001d80638018dc0636018d40634001e00078000840021018cc0632018c40630018bc002400090062e3c080062d3d8b10020018ad162a498a530200002926280189c0626018940624000ec00300188cf622400c0062141881161f480c0061e48041303000030e01054034000b08028900c40041761d60034000b10028b00c48041961c6986c061a0186406180185c000501858f0050185486144801400004801400003000000001984d8000018496000000000,0⟩,
  ⟨[13,13],0xdc100000000000000000000000000000000000000000d810d430cc400000000000000000000000000000c810c030b850ac709c9094c00000000000000000000090208c408860849074b05ce0550041300000000000003c303850348030a028d020f01d1011400560016,0x1300034000d00038000d0809c000a0009c100a0009c200b0002810270c02c000a0c09c4656200c0000c2c0b40035000d400410003000101812c965528028000c04040804b29950c6533410406523c028000c14040c6514594120090002400030000c00030193cb00001938164d00000000415931100000010e000540000,3082⟩,
  ⟨[13,13,13],0x1c201850147010a00cc008f0010,0x65c0196c065a0196406580195c0000000002,3083⟩,
  ⟨[13,13,13,13],0x10200c50088000a,0x54001b0006c0001000046,3084⟩,
  ⟨[13,13,13,13,13],0x430005,0x2c000080,3085⟩,
  ⟨[13,13,13,13,13,13],0x2,0x40,3086⟩]
def gateData193 : Array RowGate := #[
  ⟨[14,13,13,13,13],0x4,0x40,3085⟩,
  ⟨[15,13,13,13,13],0x4,0x80,3085⟩,
  ⟨[16,13,13,13,13],0x4,0x80,3085⟩,
  ⟨[17,13,13,13,13],0x4,0x80,3085⟩,
  ⟨[18,13,13,13,13],0x4,0x80,3085⟩,
  ⟨[14,13,13,13],0xc400460009,0x1800080c0200029140040,3084⟩,
  ⟨[14,14,13,13,13],0x4,0x80,3093⟩,
  ⟨[15,14,13,13,13],0x4,0x80,3093⟩,
  ⟨[16,14,13,13,13],0x4,0x80,3093⟩,
  ⟨[17,14,13,13,13],0x4,0x80,3093⟩,
  ⟨[15,13,13,13],0x8400460009,0x7001501015000080,3084⟩,
  ⟨[15,15,13,13,13],0x4,0x80,3098⟩,
  ⟨[16,15,13,13,13],0x4,0x80,3098⟩,
  ⟨[17,15,13,13,13],0x3,0x40,3098⟩,
  ⟨[16,13,13,13],0xc300450008,0x18000180008100040,3084⟩,
  ⟨[16,16,13,13,13],0x3,0x40,3102⟩]
def gateData194 : Array RowGate := #[
  ⟨[17,16,13,13,13],0x3,0x80,3102⟩,
  ⟨[17,13,13,13],0x6,0x40,3084⟩,
  ⟨[18,13,13,13],0x6,0x40,3084⟩,
  ⟨[19,13,13,13],0x6,0x40,3084⟩,
  ⟨[20,13,13,13],0x6,0x40,3084⟩,
  ⟨[21,13,13,13],0x5,0x40,3084⟩,
  ⟨[22,13,13,13],0x5,0x40,3084⟩,
  ⟨[14,13,13],0x20101c40187014900cc008d0010,0xc06600197c065e00000065d140240000000006,3083⟩,
  ⟨[14,14,13,13],0xc400860009,0x150006c0001000047,3111⟩,
  ⟨[14,14,14,13,13],0x4,0x80,3112⟩,
  ⟨[15,14,14,13,13],0x4,0x80,3112⟩,
  ⟨[16,14,14,13,13],0x4,0x80,3112⟩,
  ⟨[17,14,14,13,13],0x3,0x40,3112⟩,
  ⟨[15,14,13,13],0x8400460009,0x54001b000080,3111⟩,
  ⟨[15,15,14,13,13],0x4,0x80,3117⟩,
  ⟨[16,15,14,13,13],0x3,0x40,3117⟩]
def gateData195 : Array RowGate := #[
  ⟨[17,15,14,13,13],0x3,0x40,3117⟩,
  ⟨[16,14,13,13],0xc300450007,0x180001800080c0040,3111⟩,
  ⟨[16,16,14,13,13],0x3,0x40,3121⟩,
  ⟨[17,14,13,13],0x6,0x40,3111⟩,
  ⟨[18,14,13,13],0x6,0x40,3111⟩,
  ⟨[19,14,13,13],0x6,0x40,3111⟩,
  ⟨[20,14,13,13],0x5,0x40,3111⟩,
  ⟨[21,14,13,13],0x5,0x40,3111⟩,
  ⟨[22,14,13,13],0x5,0x40,3111⟩,
  ⟨[15,13,13],0x144010600c8008b004c000e,0x663002b00662019840005000000,3083⟩,
  ⟨[15,15,13,13],0x8300450007,0x540008000080,3129⟩,
  ⟨[15,15,15,13,13],0x3,0x40,3130⟩,
  ⟨[16,15,15,13,13],0x3,0x40,3130⟩,
  ⟨[16,15,13,13],0xc100440007,0x7000180008080080,3129⟩,
  ⟨[16,16,15,13,13],0x3,0x80,3133⟩,
  ⟨[17,15,13,13],0x6,0x40,3129⟩]
def gateData196 : Array RowGate := #[
  ⟨[18,15,13,13],0x6,0x40,3129⟩,
  ⟨[19,15,13,13],0x5,0x40,3129⟩,
  ⟨[20,15,13,13],0x5,0x40,3129⟩,
  ⟨[21,15,13,13],0x5,0x40,3129⟩,
  ⟨[16,13,13],0x142010500c7008a004b000e,0x666002b40665019900005000000,3083⟩,
  ⟨[16,16,13,13],0xc100440007,0x7000180008040080,3140⟩,
  ⟨[16,16,16,13,13],0x3,0x80,3141⟩,
  ⟨[17,16,13,13],0x6,0x40,3140⟩,
  ⟨[18,16,13,13],0x5,0x40,3140⟩,
  ⟨[19,16,13,13],0x5,0x40,3140⟩,
  ⟨[20,16,13,13],0x5,0x40,3140⟩,
  ⟨[21,16,13,13],0x5,0x40,3140⟩,
  ⟨[17,13,13],0x10400c60088004a000c,0x2bc00ae0000c0004000000,3083⟩,
  ⟨[17,17,13,13],0x5,0x40,3148⟩,
  ⟨[18,17,13,13],0x5,0x40,3148⟩,
  ⟨[19,17,13,13],0x5,0x40,3148⟩]
def gateData197 : Array RowGate := #[
  ⟨[20,17,13,13],0x5,0x40,3148⟩,
  ⟨[21,17,13,13],0x5,0x40,3148⟩,
  ⟨[18,13,13],0x10400c60088004a000c,0x2c400b00000c0004000000,3083⟩,
  ⟨[18,18,13,13],0x5,0x40,3154⟩,
  ⟨[19,18,13,13],0x5,0x40,3154⟩,
  ⟨[20,18,13,13],0x5,0x40,3154⟩,
  ⟨[19,13,13],0x10300c500870049000b,0x199c00b20000c0004000000,3083⟩,
  ⟨[19,19,13,13],0x5,0x40,3158⟩,
  ⟨[20,19,13,13],0x4,0x40,3158⟩,
  ⟨[20,13,13],0xc400860048000a,0x668000240000000000,3083⟩,
  ⟨[20,20,13,13],0x4,0x40,3161⟩,
  ⟨[21,13,13],0x9,0x0,3083⟩,
  ⟨[22,13,13],0x8,0x0,3083⟩,
  ⟨[23,13,13],0x8,0x0,3083⟩,
  ⟨[24,13,13],0x8,0x0,3083⟩,
  ⟨[25,13,13],0x8,0x0,3083⟩]
def gateData198 : Array RowGate := #[
  ⟨[26,13,13],0x7,0x0,3083⟩,
  ⟨[14,13],0xb410ac3000000000000000000000000000000000a4209c409060808074b00000000000000000000070106c306850648054a044c03cf031200000000000002c202840247020901cc018e015000d200550015,0x170005c06720802c00230402c002308034000b0408c300d0002c3023119c4700d0002c56702809c0027000e0004600028000c100b4766f24028000c180b4866e2c118066d380c00010419b110090002400030000c066b019a80669000000004240000004480000,3082⟩,
  ⟨[14,14,13],0x1c30186014800cb008d000f,0x676019d406740000006730c00c0000000005,3169⟩,
  ⟨[14,14,14,13],0x8300460009,0x600020101b000080,3170⟩,
  ⟨[14,14,14,14,13],0x4,0x80,3171⟩,
  ⟨[15,14,14,14,13],0x4,0x80,3171⟩,
  ⟨[16,14,14,14,13],0x3,0x40,3171⟩,
  ⟨[17,14,14,14,13],0x3,0x80,3171⟩,
  ⟨[15,14,14,13],0x8300450007,0x54001b000080,3170⟩,
  ⟨[15,15,14,14,13],0x3,0x40,3176⟩,
  ⟨[16,15,14,14,13],0x3,0x40,3176⟩,
  ⟨[16,14,14,13],0xc100440007,0x7000180008080080,3170⟩,
  ⟨[16,16,14,14,13],0x3,0x80,3179⟩,
  ⟨[17,14,14,13],0x6,0x40,3170⟩,
  ⟨[18,14,14,13],0x6,0x40,3170⟩,
  ⟨[19,14,14,13],0x5,0x40,3170⟩]
def gateData199 : Array RowGate := #[
  ⟨[20,14,14,13],0x5,0x40,3170⟩,
  ⟨[21,14,14,13],0x5,0x40,3170⟩,
  ⟨[15,14,13],0x1820145010700ca008b000e,0x19e80679019e00677000140000000008,3169⟩,
  ⟨[15,15,14,13],0x8100440007,0x180008000080,3186⟩,
  ⟨[15,15,15,14,13],0x3,0x80,3187⟩,
  ⟨[16,15,15,14,13],0x3,0x80,3187⟩,
  ⟨[16,15,14,13],0xc100440007,0x7000180008040080,3186⟩,
  ⟨[16,16,15,14,13],0x3,0x80,3190⟩,
  ⟨[17,15,14,13],0x6,0x40,3186⟩,
  ⟨[18,15,14,13],0x5,0x40,3186⟩,
  ⟨[19,15,14,13],0x5,0x40,3186⟩,
  ⟨[20,15,14,13],0x5,0x40,3186⟩,
  ⟨[21,15,14,13],0x5,0x40,3186⟩,
  ⟨[16,14,13],0x142010400c60088004a000c,0x67d019f0067b0000c0005000000,3169⟩,
  ⟨[16,16,14,13],0x6,0x40,3197⟩,
  ⟨[17,16,14,13],0x5,0x40,3197⟩]
def gateData200 : Array RowGate := #[
  ⟨[18,16,14,13],0x5,0x40,3197⟩,
  ⟨[19,16,14,13],0x5,0x40,3197⟩,
  ⟨[20,16,14,13],0x5,0x40,3197⟩,
  ⟨[21,16,14,13],0x5,0x40,3197⟩,
  ⟨[17,14,13],0x10400c60088004a000c,0x19fc067e0000c0005000000,3169⟩,
  ⟨[17,17,14,13],0x5,0x40,3204⟩,
  ⟨[18,17,14,13],0x5,0x40,3204⟩,
  ⟨[19,17,14,13],0x5,0x40,3204⟩,
  ⟨[20,17,14,13],0x5,0x40,3204⟩,
  ⟨[18,14,13],0x10300c500870049000b,0x1a0406800000c0004000000,3169⟩,
  ⟨[18,18,14,13],0x5,0x40,3209⟩,
  ⟨[19,18,14,13],0x5,0x40,3209⟩,
  ⟨[20,18,14,13],0x4,0x40,3209⟩,
  ⟨[19,14,13],0xc400860048000a,0x6820000c0004000000,3169⟩,
  ⟨[19,19,14,13],0x4,0x40,3213⟩,
  ⟨[20,19,14,13],0x4,0x40,3213⟩]
def gateData201 : Array RowGate := #[
  ⟨[20,14,13],0x9,0x0,3169⟩,
  ⟨[21,14,13],0x8,0x0,3169⟩,
  ⟨[22,14,13],0x8,0x0,3169⟩,
  ⟨[23,14,13],0x8,0x0,3169⟩,
  ⟨[24,14,13],0x8,0x0,3169⟩,
  ⟨[25,14,13],0x7,0x0,3169⟩,
  ⟨[26,14,13],0x7,0x0,3169⟩,
  ⟨[15,13],0xbc10000000000000000000000000000000000000b430a85098708ca0000000000000000000008810803074507070609050b044d034f000000000000030202c402860249020b018e0110009100510013,0x1a00034001e08038000d04078300e00034301e11a34600e00034568c25a2c00230009c200a0009c368a100f0000b00028202715a24800b00028402719a20a00b00028600c30034000b08028800c3802400090000c068701a18068501a10d00001a0ca00000010d000000000,3082⟩,
  ⟨[15,15,13],0x142010400c60089004a000c,0x69101a40068f01a380004000000,3223⟩,
  ⟨[15,15,15,13],0xc100440007,0x60002000290c0040,3224⟩,
  ⟨[15,15,15,15,13],0x3,0x80,3225⟩,
  ⟨[16,15,15,15,13],0x3,0x80,3225⟩,
  ⟨[16,15,15,13],0x6,0x40,3224⟩,
  ⟨[17,15,15,13],0x5,0x40,3224⟩,
  ⟨[18,15,15,13],0x5,0x40,3224⟩,
  ⟨[19,15,15,13],0x5,0x40,3224⟩]
def gateData202 : Array RowGate := #[
  ⟨[20,15,15,13],0x5,0x40,3224⟩,
  ⟨[21,15,15,13],0x5,0x40,3224⟩,
  ⟨[16,15,13],0x10400c60088004a000c,0x1a50069301a480004000000,3223⟩,
  ⟨[16,16,15,13],0x5,0x40,3234⟩,
  ⟨[17,16,15,13],0x5,0x40,3234⟩,
  ⟨[18,16,15,13],0x5,0x40,3234⟩,
  ⟨[19,16,15,13],0x5,0x40,3234⟩,
  ⟨[20,16,15,13],0x5,0x40,3234⟩,
  ⟨[17,15,13],0x10300c500870049000b,0x1a5806950000c0004000000,3223⟩,
  ⟨[17,17,15,13],0x5,0x40,3240⟩,
  ⟨[18,17,15,13],0x5,0x40,3240⟩,
  ⟨[19,17,15,13],0x5,0x40,3240⟩,
  ⟨[20,17,15,13],0x4,0x40,3240⟩,
  ⟨[18,15,13],0x10300c500870049000b,0x1a64069801a5c0004000000,3223⟩,
  ⟨[18,18,15,13],0x5,0x40,3245⟩,
  ⟨[19,18,15,13],0x4,0x40,3245⟩]
def gateData203 : Array RowGate := #[
  ⟨[20,18,15,13],0x4,0x40,3245⟩,
  ⟨[19,15,13],0xc400860048000a,0x69a0000c0000000000,3223⟩,
  ⟨[19,19,15,13],0x4,0x40,3249⟩,
  ⟨[20,15,13],0x8,0x0,3223⟩,
  ⟨[21,15,13],0x8,0x0,3223⟩,
  ⟨[22,15,13],0x8,0x0,3223⟩,
  ⟨[23,15,13],0x8,0x0,3223⟩,
  ⟨[24,15,13],0x7,0x0,3223⟩,
  ⟨[25,15,13],0x7,0x0,3223⟩,
  ⟨[26,15,13],0x7,0x0,3223⟩,
  ⟨[16,13],0x7c2070406060588000000000000000000000000054204c40486044803cb034e029100000000000000000243020601c8018a014d010f00d000520013,0x4d0005c000e040c4301700038303111a8450170003850230002c0023040f0003c000f006a0280f0069f34090069e3da7500090000c00030000c069c01a6c0003000000000240000,3082⟩,
  ⟨[16,16,13],0x10300c500870049000b,0x1a9006a301a880004000000,3258⟩,
  ⟨[16,16,16,13],0x5,0x40,3259⟩,
  ⟨[17,16,16,13],0x5,0x40,3259⟩,
  ⟨[18,16,16,13],0x5,0x40,3259⟩,
  ⟨[19,16,16,13],0x5,0x40,3259⟩]
def gateData204 : Array RowGate := #[
  ⟨[20,16,16,13],0x4,0x40,3259⟩,
  ⟨[17,16,13],0x143010500c70089000b,0x6a701a9806a5000140000000004,3258⟩,
  ⟨[17,17,16,13],0x5,0x40,3265⟩,
  ⟨[18,17,16,13],0x5,0x40,3265⟩,
  ⟨[19,17,16,13],0x4,0x40,3265⟩,
  ⟨[20,17,16,13],0x4,0x40,3265⟩,
  ⟨[18,16,13],0xc400860048000a,0x6a901aa00004000000,3258⟩,
  ⟨[18,18,16,13],0x4,0x40,3270⟩,
  ⟨[19,18,16,13],0x4,0x40,3270⟩,
  ⟨[19,16,13],0xc400860048000a,0x6ab01aa80004000000,3258⟩,
  ⟨[19,19,16,13],0x4,0x40,3273⟩,
  ⟨[20,16,13],0x8,0x0,3258⟩,
  ⟨[21,16,13],0x8,0x0,3258⟩,
  ⟨[22,16,13],0x8,0x0,3258⟩,
  ⟨[23,16,13],0x7,0x0,3258⟩,
  ⟨[24,16,13],0x7,0x0,3258⟩]
def gateData205 : Array RowGate := #[
  ⟨[25,16,13],0x7,0x0,3258⟩,
  ⟨[17,13],0x701068405c700000000000000000000000005810543050504c703ca034d029000000000000000000242020401c8018a014c010e00d000510012,0x4c006e01ad4301a0004c101714078001e00078004000034001e0808c86b42410006b33008006b239ac4f0040001006b001abc06ae01ab406ac000000000300000,3082⟩,
  ⟨[17,17,13],0xc400860048000b,0x6b701ad80005000000,3281⟩,
  ⟨[17,17,17,13],0x5,0x80,3282⟩,
  ⟨[18,17,17,13],0x4,0x40,3282⟩,
  ⟨[19,17,17,13],0x4,0x40,3282⟩,
  ⟨[18,17,13],0xc400860048000a,0x6b901ae00005000000,3281⟩,
  ⟨[18,18,17,13],0x4,0x40,3286⟩,
  ⟨[19,18,17,13],0x4,0x40,3286⟩,
  ⟨[19,17,13],0xc400860048000a,0x1af006bb09ae80005000000,3281⟩,
  ⟨[19,19,17,13],0x4,0x40,3289⟩,
  ⟨[20,17,13],0x8,0x0,3281⟩,
  ⟨[21,17,13],0x8,0x0,3281⟩,
  ⟨[22,17,13],0x7,0x0,3281⟩,
  ⟨[23,17,13],0x7,0x0,3281⟩,
  ⟨[24,17,13],0x7,0x0,3281⟩]
def gateData206 : Array RowGate := #[
  ⟨[25,17,13],0x7,0x0,3281⟩,
  ⟨[18,13],0x74306860000000000000000000000000000064205c505060409038c02cf000000000000000002820244020701ca018c014e010f00510012,0x16c06c408070001a0404c5031000c4001e10038000d08078500e00034401e19b0c804d01b08b01f01b04d6c03801000090000c06bf01af806bd0000c00000000030003c0000,3082⟩,
  ⟨[18,18,13],0xc400860048000a,0x6c601b140009000000,3297⟩,
  ⟨[18,18,18,13],0x4,0x40,3298⟩,
  ⟨[19,18,18,13],0x4,0x40,3298⟩,
  ⟨[19,18,13],0x8,0x0,3297⟩,
  ⟨[20,18,13],0x8,0x0,3297⟩,
  ⟨[21,18,13],0x7,0x0,3297⟩,
  ⟨[22,18,13],0x7,0x0,3297⟩,
  ⟨[23,18,13],0x7,0x0,3297⟩,
  ⟨[24,18,13],0x7,0x0,3297⟩,
  ⟨[25,18,13],0x6,0x0,3297⟩,
  ⟨[19,13],0x1c201840146010800ca008c004e0010,0x4000000000000000,3082⟩,
  ⟨[19,19,13],0x8,0x0,3308⟩,
  ⟨[20,19,13],0x7,0x0,3308⟩,
  ⟨[21,19,13],0x7,0x0,3308⟩]
def gateData207 : Array RowGate := #[
  ⟨[22,19,13],0x7,0x0,3308⟩,
  ⟨[23,19,13],0x7,0x0,3308⟩,
  ⟨[24,19,13],0x6,0x0,3308⟩,
  ⟨[20,13],0x1840146010800ca008c004e0010,0x4000000000000000,3082⟩,
  ⟨[20,20,13],0x7,0x0,3315⟩,
  ⟨[21,20,13],0x7,0x0,3315⟩,
  ⟨[22,20,13],0x7,0x0,3315⟩,
  ⟨[23,20,13],0x6,0x0,3315⟩,
  ⟨[24,20,13],0x6,0x0,3315⟩,
  ⟨[21,13],0x1830145010700c9008b004d000f,0x4000000000000000,3082⟩,
  ⟨[21,21,13],0x7,0x0,3321⟩,
  ⟨[22,21,13],0x6,0x0,3321⟩,
  ⟨[23,21,13],0x6,0x0,3321⟩,
  ⟨[24,21,13],0x6,0x0,3321⟩,
  ⟨[22,13],0x145010700c9008b004d000f,0x4000000000000000,3082⟩,
  ⟨[22,22,13],0x6,0x0,3326⟩]
def gateData208 : Array RowGate := #[
  ⟨[23,22,13],0x6,0x0,3326⟩,
  ⟨[23,13],0x1850147010900cb008d000f,0x10000400010000400004000000000b,3082⟩,
  ⟨[23,23,13],0x6,0x0,3329⟩,
  ⟨[24,13],0xc,0x0,3082⟩,
  ⟨[25,13],0xb,0x0,3082⟩,
  ⟨[26,13],0xb,0x0,3082⟩,
  ⟨[27,13],0xb,0x0,3082⟩,
  ⟨[28,13],0xa,0x0,3082⟩,
  ⟨[29,13],0xa,0x0,3082⟩,
  ⟨[30,13],0xa,0x0,3082⟩,
  ⟨[31,13],0xa,0x0,3082⟩,
  ⟨[14],0x174400000000000000000000000000000000000017011683164516070000000000000000000000000000000015c215841546150814ca00000000000000000000000014811443140513c71389134b130d0000000000000000000012c212841246120811ca118c114e110f00000000000010c11083104610080fc90f8c0f0e0e8f0dd20cd500000c810c430c050bc80b8a0b4d0ad00a1109140896075805da05820545050804ca048d0410039203140257019800da009b001d,0x1c14070405c0c27020dc04070001bfc26fe01bf406fc01bec06fa01be406f801bdc06f601bd406f401bcc06f201bc406f001bbc06ee01bb406ec001ac00720013006eb01ba806e901ba0007501b9c001f01b98d01f01b94e01f01b9106e34408406e249b8536e051b7c06de01b7406dc01b6c0030000c006da3c09006d93db61002401b5d16d649b553024000313020002d0d00a3803156d45c038000d0c02ca00a4003176d365b4806d101b4006cf01b38000501b34e00501b30900501b2ce0050000106ca5801400002db2550000000056c85c000000001b1d4,0⟩,
  ⟨[14,14],0x9c1000000000000000000000000000000000981090308c4080607c90000000000000000000000000781074406470549044b03ce031100000000000002c102830246020801cb018d014f011200940016,0x170008c000b01c40200b00034000b0808c302400030003800028000c040b4570f18028000c0c0b4670e20028000c140b4770d28118070c340c000103dc2d000400010070a0000c070901c20070701c18000000011100000000a,3339⟩,
  ⟨[14,14,14],0x1820145010700ca008c000e,0x1c50071301c4807110000c0000000004,3340⟩,
  ⟨[14,14,14,14],0x8300450008,0x6c001b000080,3341⟩,
  ⟨[14,14,14,14,14],0x4,0x80,3342⟩]
def gateData209 : Array RowGate := #[
  ⟨[15,14,14,14,14],0x3,0x40,3342⟩,
  ⟨[16,14,14,14,14],0x3,0x40,3342⟩,
  ⟨[15,14,14,14],0x8100440007,0x180008000080,3341⟩,
  ⟨[15,15,14,14,14],0x3,0x80,3346⟩,
  ⟨[16,15,14,14,14],0x3,0x80,3346⟩,
  ⟨[16,14,14,14],0xc100440007,0x7000180008040080,3341⟩,
  ⟨[16,16,14,14,14],0x3,0x80,3349⟩,
  ⟨[17,14,14,14],0x6,0x40,3341⟩,
  ⟨[18,14,14,14],0x5,0x40,3341⟩,
  ⟨[19,14,14,14],0x5,0x40,3341⟩,
  ⟨[20,14,14,14],0x5,0x40,3341⟩,
  ⟨[21,14,14,14],0x5,0x40,3341⟩,
  ⟨[15,14,14],0x142010400c60089004a000c,0x71801c5c071601c540005000000,3340⟩,
  ⟨[15,15,14,14],0xc100440007,0x60002000290c0040,3356⟩,
  ⟨[15,15,15,14,14],0x3,0x80,3357⟩,
  ⟨[16,15,15,14,14],0x3,0x80,3357⟩]
def gateData210 : Array RowGate := #[
  ⟨[16,15,14,14],0x6,0x40,3356⟩,
  ⟨[17,15,14,14],0x5,0x40,3356⟩,
  ⟨[18,15,14,14],0x5,0x40,3356⟩,
  ⟨[19,15,14,14],0x5,0x40,3356⟩,
  ⟨[20,15,14,14],0x5,0x40,3356⟩,
  ⟨[21,15,14,14],0x5,0x40,3356⟩,
  ⟨[16,14,14],0x10300c500870049000c,0x1c6c071a01c640005000000,3340⟩,
  ⟨[16,16,14,14],0x5,0x40,3366⟩,
  ⟨[17,16,14,14],0x5,0x40,3366⟩,
  ⟨[18,16,14,14],0x5,0x40,3366⟩,
  ⟨[19,16,14,14],0x5,0x40,3366⟩,
  ⟨[20,16,14,14],0x5,0x80,3366⟩,
  ⟨[17,14,14],0x10300c500870049000b,0x1c78071d01c700005000000,3340⟩,
  ⟨[17,17,14,14],0x5,0x40,3372⟩,
  ⟨[18,17,14,14],0x5,0x40,3372⟩,
  ⟨[19,17,14,14],0x5,0x40,3372⟩]
def gateData211 : Array RowGate := #[
  ⟨[20,17,14,14],0x4,0x40,3372⟩,
  ⟨[18,14,14],0xc400860049000c,0x72001c7c0005000140,3340⟩,
  ⟨[18,18,14,14],0x5,0x80,3377⟩,
  ⟨[19,18,14,14],0x4,0x40,3377⟩,
  ⟨[20,18,14,14],0x4,0x40,3377⟩,
  ⟨[19,14,14],0xc400860048000a,0x72201c840005000000,3340⟩,
  ⟨[19,19,14,14],0x4,0x40,3381⟩,
  ⟨[20,14,14],0x8,0x0,3340⟩,
  ⟨[21,14,14],0x8,0x0,3340⟩,
  ⟨[22,14,14],0x8,0x0,3340⟩,
  ⟨[23,14,14],0x8,0x0,3340⟩,
  ⟨[24,14,14],0x7,0x0,3340⟩,
  ⟨[25,14,14],0x7,0x0,3340⟩,
  ⟨[26,14,14],0x7,0x0,3340⟩,
  ⟨[15,14],0x9c2098308c508880000000000000000000000000000084407860688058a050d03900000000000000341030302c50288024a020d018f011100920015,0x34001e04034000e00034201e0c080072c0002800270dcac500b00028102711ca8700b00028302715ca4902e01ca0c00d0002c100a1c030d72739c98f0040002400030000c000301c94000001c90800001c8c500000010600000000e,3339⟩,
  ⟨[15,15,14],0x141010400c60089004a000d,0x73001cbc072e01cb40009000140,3390⟩]
def gateData212 : Array RowGate := #[
  ⟨[15,15,15,14],0xc100440007,0x6000200029080080,3391⟩,
  ⟨[15,15,15,15,14],0x3,0x80,3392⟩,
  ⟨[16,15,15,14],0x5,0x40,3391⟩,
  ⟨[17,15,15,14],0x5,0x40,3391⟩,
  ⟨[18,15,15,14],0x5,0x40,3391⟩,
  ⟨[19,15,15,14],0x5,0x40,3391⟩,
  ⟨[20,15,15,14],0x5,0x40,3391⟩,
  ⟨[16,15,14],0x143010500c70049000b,0x73301cc80731000140004200000,3390⟩,
  ⟨[16,16,15,14],0x5,0x40,3399⟩,
  ⟨[17,16,15,14],0x5,0x40,3399⟩,
  ⟨[18,16,15,14],0x5,0x40,3399⟩,
  ⟨[19,16,15,14],0x5,0x40,3399⟩,
  ⟨[20,16,15,14],0x4,0x40,3399⟩,
  ⟨[17,15,14],0x10300c500870049000b,0x1cd8073501cd00009000000,3390⟩,
  ⟨[17,17,15,14],0x5,0x40,3405⟩,
  ⟨[18,17,15,14],0x5,0x40,3405⟩]
def gateData213 : Array RowGate := #[
  ⟨[19,17,15,14],0x4,0x40,3405⟩,
  ⟨[20,17,15,14],0x4,0x40,3405⟩,
  ⟨[18,15,14],0xc400860048000a,0x73801cdc0005000000,3390⟩,
  ⟨[18,18,15,14],0x4,0x40,3410⟩,
  ⟨[19,18,15,14],0x4,0x40,3410⟩,
  ⟨[19,15,14],0xc400860048000a,0x73a01ce40009000000,3390⟩,
  ⟨[19,19,15,14],0x4,0x40,3413⟩,
  ⟨[20,15,14],0x8,0x0,3390⟩,
  ⟨[21,15,14],0x8,0x0,3390⟩,
  ⟨[22,15,14],0x8,0x0,3390⟩,
  ⟨[23,15,14],0x7,0x0,3390⟩,
  ⟨[24,15,14],0x7,0x0,3390⟩,
  ⟨[25,15,14],0x7,0x0,3390⟩,
  ⟨[16,14],0x6c2060405c70000000000000000000000000000058305450487040a038d02d0000000000000000002820244020701ca018c014e011000920015,0xe0005c000e080c4301f000b8003c0002c000a15d0c603c01d08903c01d04c02401d00e73f3c01000040000c073e01cf4073c01cec0000000109000000011,3339⟩,
  ⟨[16,16,14],0xc400860049000c,0x74501d100005000140,3421⟩,
  ⟨[16,16,16,14],0x5,0x80,3422⟩]
def gateData214 : Array RowGate := #[
  ⟨[17,16,16,14],0x5,0x80,3422⟩,
  ⟨[18,16,16,14],0x5,0x80,3422⟩,
  ⟨[19,16,16,14],0x4,0x40,3422⟩,
  ⟨[20,16,16,14],0x4,0x40,3422⟩,
  ⟨[17,16,14],0xc400860048000b,0x74701d180005000000,3421⟩,
  ⟨[17,17,16,14],0x5,0x80,3428⟩,
  ⟨[18,17,16,14],0x4,0x40,3428⟩,
  ⟨[19,17,16,14],0x4,0x40,3428⟩,
  ⟨[18,16,14],0xc400860048000a,0x74901d200005000000,3421⟩,
  ⟨[18,18,16,14],0x4,0x40,3432⟩,
  ⟨[19,18,16,14],0x4,0x40,3432⟩,
  ⟨[19,16,14],0xc400860048000a,0x74b01d280005000000,3421⟩,
  ⟨[19,19,16,14],0x4,0x40,3435⟩,
  ⟨[20,16,14],0x8,0x0,3421⟩,
  ⟨[21,16,14],0x8,0x0,3421⟩,
  ⟨[22,16,14],0x7,0x0,3421⟩]
def gateData215 : Array RowGate := #[
  ⟨[23,16,14],0x7,0x0,3421⟩,
  ⟨[24,16,14],0x7,0x0,3421⟩,
  ⟨[25,16,14],0x7,0x0,3421⟩,
  ⟨[17,14],0x68306460000000000000000000000000000060205c405060409038c02cf000000000000000002820244020701c9018b014e010f00910012,0x10c0021000ac002b00034000b0dd58500d0007810231dd54804001d50b02001d4cd75238010075101d40074f01d38074d01d30000000010c000000001,3339⟩,
  ⟨[17,17,14],0xc400860048000a,0x75801d5c0005000000,3443⟩,
  ⟨[17,17,17,14],0x4,0x40,3444⟩,
  ⟨[18,17,17,14],0x4,0x40,3444⟩,
  ⟨[19,17,17,14],0x4,0x40,3444⟩,
  ⟨[18,17,14],0xc400860048000a,0x75a01d640009000000,3443⟩,
  ⟨[18,18,17,14],0x4,0x40,3448⟩,
  ⟨[19,18,17,14],0x4,0x40,3448⟩,
  ⟨[19,17,14],0x8,0x0,3443⟩,
  ⟨[20,17,14],0x8,0x0,3443⟩,
  ⟨[21,17,14],0x7,0x0,3443⟩,
  ⟨[22,17,14],0x7,0x0,3443⟩,
  ⟨[23,17,14],0x7,0x0,3443⟩]
def gateData216 : Array RowGate := #[
  ⟨[24,17,14],0x7,0x0,3443⟩,
  ⟨[25,17,14],0x6,0x0,3443⟩,
  ⟨[18,14],0x64206050000000000000000000000000000000005c305050408038b02ce000000000000000002810243020501c8018b010d00ce00500011,0x44000e4003400038000d04078400e00034301e15d80704d01d7ca01f01d78c75d34010000300010000301d70000001d6c8003000000000380000,3339⟩,
  ⟨[18,18,14],0xc3008500470009,0x76201d840009000000,3458⟩,
  ⟨[18,18,18,14],0x4,0x40,3459⟩,
  ⟨[19,18,14],0x8,0x0,3458⟩,
  ⟨[20,18,14],0x7,0x0,3458⟩,
  ⟨[21,18,14],0x7,0x0,3458⟩,
  ⟨[22,18,14],0x7,0x0,3458⟩,
  ⟨[23,18,14],0x7,0x0,3458⟩,
  ⟨[24,18,14],0x6,0x0,3458⟩,
  ⟨[19,14],0x1840146010800ca008c004e0010,0x100004000100004000100000000000,3339⟩,
  ⟨[19,19,14],0x7,0x0,3467⟩,
  ⟨[20,19,14],0x7,0x0,3467⟩,
  ⟨[21,19,14],0x7,0x0,3467⟩,
  ⟨[22,19,14],0x7,0x0,3467⟩]
def gateData217 : Array RowGate := #[
  ⟨[23,19,14],0x6,0x0,3467⟩,
  ⟨[24,19,14],0x6,0x0,3467⟩,
  ⟨[20,14],0x1830145010700c9008b004d000f,0x4000000000000000,3339⟩,
  ⟨[20,20,14],0x7,0x0,3474⟩,
  ⟨[21,20,14],0x7,0x0,3474⟩,
  ⟨[22,20,14],0x6,0x0,3474⟩,
  ⟨[23,20,14],0x6,0x0,3474⟩,
  ⟨[24,20,14],0x6,0x0,3474⟩,
  ⟨[21,14],0x145010700c9008b004d000f,0x4000100004000100000000000,3339⟩,
  ⟨[21,21,14],0x6,0x0,3480⟩,
  ⟨[22,21,14],0x6,0x0,3480⟩,
  ⟨[23,21,14],0x6,0x0,3480⟩,
  ⟨[22,14],0x145010700c9008b004d000f,0x4000100004000240000000000,3339⟩,
  ⟨[22,22,14],0x6,0x0,3484⟩,
  ⟨[23,22,14],0x6,0x0,3484⟩,
  ⟨[23,14],0x10600c8008a004c000e,0x100004000100000000000,3339⟩]
def gateData218 : Array RowGate := #[
  ⟨[23,23,14],0x5,0x0,3487⟩,
  ⟨[24,14],0xb,0x0,3339⟩,
  ⟨[25,14],0xb,0x0,3339⟩,
  ⟨[26,14],0xb,0x0,3339⟩,
  ⟨[27,14],0xa,0x0,3339⟩,
  ⟨[28,14],0xa,0x0,3339⟩,
  ⟨[29,14],0xa,0x0,3339⟩,
  ⟨[30,14],0xa,0x0,3339⟩,
  ⟨[15],0x1643000000000000000000000000000000000000000015c2150414c6000000000000000000000000000000001481140313c513871349000000000000000000000000000012c212841246120811ca118c000000000000000000001141110310c610871049100b0fcd0f8e00000000000000000f020ec40e870e480e0a0dcc0d4e0cd00c13000000000bc20b840b460b080acc0a8e09d0091208150717061905c105840547050904cc048f03d10353029601d8011a009b001c,0x7a001e7c179e09e74079c05e6c079a09e64379801e5c079601e54279401e4c079201e44079005e3c078e01e34078c01e2c078a01e24078801e1c078601e14006f001bc004401e10178301e080781001e0004900084078034084077f3c0e4077e45df5277c01dec077a01de4077800090002001ddce7763c080077541dd1102001dcd27724ddc5401f002d1200a4ddc1601f0002cf00a55dbd876e01db4076c01dac076a00014000501da487684001407674001407663c001400500000f7655c000000029d91900000000500001d8d9,0⟩,
  ⟨[15,15],0x702064405c60000000000000000000000000000054204c4040703c9034c02cf000000000000000002810244020701c9018c014e011000930015,0x34000e00034101e08038000d0c02800270402800270802800270dea867a90011807a82c0c007a738010000301e9807a501e9007a301e88000001e84c00000000d,3496⟩,
  ⟨[15,15,15],0x143010500c8008b000d,0x7ae01eb407ac01eac000500000c,3497⟩,
  ⟨[15,15,15,15],0x8100440007,0x20001b000080,3498⟩,
  ⟨[15,15,15,15,15],0x3,0x80,3499⟩,
  ⟨[16,15,15,15],0x5,0x40,3498⟩,
  ⟨[17,15,15,15],0x5,0x40,3498⟩,
  ⟨[18,15,15,15],0x5,0x40,3498⟩]
def gateData219 : Array RowGate := #[
  ⟨[19,15,15,15],0x5,0x40,3498⟩,
  ⟨[20,15,15,15],0x4,0x40,3498⟩,
  ⟨[16,15,15],0xc400860049000c,0x7b001ebc0009000140,3497⟩,
  ⟨[16,16,15,15],0x5,0x80,3506⟩,
  ⟨[17,16,15,15],0x5,0x80,3506⟩,
  ⟨[18,16,15,15],0x5,0x80,3506⟩,
  ⟨[19,16,15,15],0x4,0x40,3506⟩,
  ⟨[20,16,15,15],0x4,0x40,3506⟩,
  ⟨[17,15,15],0x10400c60088000b,0x1ec807b100024000500000a,3497⟩,
  ⟨[17,17,15,15],0x5,0x80,3512⟩,
  ⟨[18,17,15,15],0x4,0x40,3512⟩,
  ⟨[19,17,15,15],0x4,0x40,3512⟩,
  ⟨[18,15,15],0xc400860048000a,0x7b401ecc0009000140,3497⟩,
  ⟨[18,18,15,15],0x4,0x40,3516⟩,
  ⟨[19,18,15,15],0x4,0x40,3516⟩,
  ⟨[19,15,15],0xc100850047000a,0xb301ed40005000140,3497⟩]
def gateData220 : Array RowGate := #[
  ⟨[19,19,15,15],0x4,0x80,3519⟩,
  ⟨[20,15,15],0x8,0x0,3497⟩,
  ⟨[21,15,15],0x8,0x0,3497⟩,
  ⟨[22,15,15],0x7,0x0,3497⟩,
  ⟨[23,15,15],0x7,0x0,3497⟩,
  ⟨[24,15,15],0x7,0x0,3497⟩,
  ⟨[25,15,15],0x7,0x0,3497⟩,
  ⟨[16,15],0x6c3064500000000000000000000000000000601058304c603c9038b030e000000000000000002c1028302460208018b014e010f00910013,0x170003810310805c000e0c028000b00028200b0002847c01402c002309efc77be21ef4002401ef0d7bb0001007ba01ee4000001ee017b701ed8000000010f000000003,3496⟩,
  ⟨[16,16,15],0xc400860048000b,0x7c201f040009000140,3527⟩,
  ⟨[16,16,16,15],0x5,0x80,3528⟩,
  ⟨[17,16,16,15],0x5,0x80,3528⟩,
  ⟨[18,16,16,15],0x4,0x40,3528⟩,
  ⟨[19,16,16,15],0x4,0x40,3528⟩,
  ⟨[17,16,15],0xc400860048000a,0x7c401f0c0003000000,3527⟩,
  ⟨[17,17,16,15],0x4,0x40,3533⟩,
  ⟨[18,17,16,15],0x4,0x40,3533⟩]
def gateData221 : Array RowGate := #[
  ⟨[19,17,16,15],0x4,0x40,3533⟩,
  ⟨[18,16,15],0xc400860048000a,0x7c601f140003000140,3527⟩,
  ⟨[18,18,16,15],0x4,0x40,3537⟩,
  ⟨[19,18,16,15],0x4,0x40,3537⟩,
  ⟨[19,16,15],0x8,0x0,3527⟩,
  ⟨[20,16,15],0x8,0x0,3527⟩,
  ⟨[21,16,15],0x7,0x0,3527⟩,
  ⟨[22,16,15],0x7,0x0,3527⟩,
  ⟨[23,16,15],0x7,0x0,3527⟩,
  ⟨[24,16,15],0x7,0x0,3527⟩,
  ⟨[25,16,15],0x6,0x0,3527⟩,
  ⟨[17,15],0x6440000000000000000000000000000000005c305050448030b024e00000000000000000000020301c50188014a010d00ce00900012,0x4c00170c02c07d008034000b09f3c401e0008c67ce1c034000b1808c77cd25f30a02001f2cc7ca3400c000301f2407c801f1c0003000240000000006,3496⟩,
  ⟨[17,17,15],0x10300c50087000a,0x1f4807d1000140000000008,3547⟩,
  ⟨[17,17,17,15],0x4,0x40,3548⟩,
  ⟨[18,17,17,15],0x4,0x80,3548⟩,
  ⟨[19,17,17,15],0x4,0x80,3548⟩]
def gateData222 : Array RowGate := #[
  ⟨[18,17,15],0xc3008500470009,0x7d401f4c0009000140,3547⟩,
  ⟨[18,18,17,15],0x4,0x40,3552⟩,
  ⟨[19,17,15],0x8,0x0,3547⟩,
  ⟨[20,17,15],0x7,0x0,3547⟩,
  ⟨[21,17,15],0x7,0x0,3547⟩,
  ⟨[22,17,15],0x7,0x0,3547⟩,
  ⟨[23,17,15],0x7,0x0,3547⟩,
  ⟨[24,17,15],0x6,0x0,3547⟩,
  ⟨[18,15],0x6020000000000000000000000000000000005820504040702ca020d0000000000000000000001c201840147010a00cd008e00500010,0x68000d01f7c100d00078300e00034201e11f78600e00034401e15f7487dc2407c07db2df68c0030001007d901f6007d701f5807d5000000,3496⟩,
  ⟨[18,18,15],0xc3008500470009,0x7e101f800003000000,3560⟩,
  ⟨[18,18,18,15],0x4,0x40,3561⟩,
  ⟨[19,18,15],0x7,0x0,3560⟩,
  ⟨[20,18,15],0x7,0x0,3560⟩,
  ⟨[21,18,15],0x7,0x0,3560⟩,
  ⟨[22,18,15],0x7,0x0,3560⟩,
  ⟨[23,18,15],0x6,0x0,3560⟩]
def gateData223 : Array RowGate := #[
  ⟨[24,18,15],0x6,0x0,3560⟩,
  ⟨[19,15],0x1830145010700c9008b004d000f,0x100004000100004000100000000000,3496⟩,
  ⟨[19,19,15],0x7,0x0,3569⟩,
  ⟨[20,19,15],0x7,0x0,3569⟩,
  ⟨[21,19,15],0x7,0x0,3569⟩,
  ⟨[22,19,15],0x6,0x0,3569⟩,
  ⟨[23,19,15],0x6,0x0,3569⟩,
  ⟨[24,19,15],0x6,0x0,3569⟩,
  ⟨[20,15],0x1830145010700c9008b004d000f,0x1000040001000040000c0000000000,3496⟩,
  ⟨[20,20,15],0x7,0x0,3576⟩,
  ⟨[21,20,15],0x6,0x0,3576⟩,
  ⟨[22,20,15],0x6,0x0,3576⟩,
  ⟨[23,20,15],0x6,0x0,3576⟩,
  ⟨[21,15],0x1850147010900cb008d000f,0xc000400010000300014000000000a,3496⟩,
  ⟨[21,21,15],0x6,0x0,3581⟩,
  ⟨[22,21,15],0x6,0x0,3581⟩]
def gateData224 : Array RowGate := #[
  ⟨[23,21,15],0x6,0x0,3581⟩,
  ⟨[22,15],0x144010600c8008a004c000e,0x4000100004000100000000000,3496⟩,
  ⟨[22,22,15],0x6,0x0,3585⟩,
  ⟨[23,22,15],0x5,0x0,3585⟩,
  ⟨[23,15],0xb,0x0,3496⟩,
  ⟨[24,15],0xb,0x0,3496⟩,
  ⟨[25,15],0xb,0x0,3496⟩,
  ⟨[26,15],0xa,0x0,3496⟩,
  ⟨[27,15],0xa,0x0,3496⟩,
  ⟨[28,15],0xa,0x0,3496⟩,
  ⟨[29,15],0xa,0x0,3496⟩,
  ⟨[30,15],0x9,0x0,3496⟩,
  ⟨[16],0x14c3138500000000000000000000000000000000000013021244120611c800000000000000000000000000000000110310c510871049100a0000000000000000000000000fc10f840f460f080eca0e8b0e4d00000000000000000e010dc30d850d470d090ccb0c8c0c4e0bd1000000000b810b430b050ac70a8b0a4d09cf09110814071506580000060305c60588054b050e0490041203550297019900db001d,0xb9002e010b70a04c0812042e420b80c2dc481102040108b0022820b60e03c080e02034080c0602c280a0202408080201c08060201408040200c08020200400b500164080001ffc07fe001dc006b000e4004c0013007fd41ff007fb01fe807f901fe000200008007f73807c07f63dfd5001f01fd117f349fc9301f01fc527f04dfbd40210002d37ee5dfb407ec01fac07ea00014000501fa4f00501fa0c00501f9d07e64c014000049f95600500004c00039f9170000000097e360000000011f899,0⟩,
  ⟨[16,16],0x5c300000000000000000000000000000000054204c403c7030a028d000000000000000000000243020501c7018a014d010f00900013,0x5c000e0802c000a0408c081f0c02c002306078581d180f0081c2206c902402068c81902060081702058081502050000000010e00000000f,3596⟩,
  ⟨[16,16,16],0xc300850048000b,0x821020800003000140,3597⟩,
  ⟨[16,16,16,16],0x5,0x80,3598⟩]
def gateData225 : Array RowGate := #[
  ⟨[17,16,16,16],0x4,0x80,3598⟩,
  ⟨[18,16,16,16],0x4,0x80,3598⟩,
  ⟨[19,16,16,16],0x4,0x80,3598⟩,
  ⟨[17,16,16],0x10300c50087000a,0x208c0822000240000000008,3597⟩,
  ⟨[17,17,16,16],0x4,0x40,3603⟩,
  ⟨[18,17,16,16],0x4,0x80,3603⟩,
  ⟨[19,17,16,16],0x4,0x80,3603⟩,
  ⟨[18,16,16],0x10100c50087000a,0x209408240000c0005000009,3597⟩,
  ⟨[18,18,16,16],0x4,0x80,3607⟩,
  ⟨[19,16,16],0x8,0x0,3597⟩,
  ⟨[20,16,16],0x7,0x0,3597⟩,
  ⟨[21,16,16],0x7,0x0,3597⟩,
  ⟨[22,16,16],0x7,0x0,3597⟩,
  ⟨[23,16,16],0x7,0x0,3597⟩,
  ⟨[24,16,16],0x6,0x0,3597⟩,
  ⟨[17,16],0x6c2000000000000000000000000000000000642054404460309028c000000000000000000000242020401c70189014b010e00d00013,0x210002c083104034000b060c0282f0c034000b0e0b8482d14034000b1408c682c1e0ac8020020a8b0030000c0829020a00827020980003000000000140011,3596⟩]
def gateData226 : Array RowGate := #[
  ⟨[17,17,16],0xc100850047000a,0x833020c80003000140,3615⟩,
  ⟨[17,17,17,16],0x4,0x80,3616⟩,
  ⟨[18,17,17,16],0x4,0x80,3616⟩,
  ⟨[18,17,16],0x10100840047000a,0x20dc0836020d41834000140,3615⟩,
  ⟨[18,18,17,16],0x4,0x80,3619⟩,
  ⟨[19,17,16],0x7,0x0,3615⟩,
  ⟨[20,17,16],0x7,0x0,3615⟩,
  ⟨[21,17,16],0x7,0x0,3615⟩,
  ⟨[22,17,16],0x7,0x0,3615⟩,
  ⟨[23,17,16],0x6,0x0,3615⟩,
  ⟨[24,17,16],0x6,0x0,3615⟩,
  ⟨[18,16],0x44303060288024b00000000000000000000020201c401860149010b00cd00500013,0x100084208038000d040783841121005040020fc7020020f8083d020f0083b020e808390000008382c2e80,3596⟩,
  ⟨[18,18,16],0xc100840047000a,0x845021100843000140,3627⟩,
  ⟨[18,18,18,16],0x4,0x80,3628⟩,
  ⟨[19,18,16],0x7,0x0,3627⟩,
  ⟨[20,18,16],0x7,0x0,3627⟩]
def gateData227 : Array RowGate := #[
  ⟨[21,18,16],0x7,0x0,3627⟩,
  ⟨[22,18,16],0x6,0x0,3627⟩,
  ⟨[23,18,16],0x6,0x0,3627⟩,
  ⟨[24,18,16],0x6,0x0,3627⟩,
  ⟨[19,16],0x20301c501870149010b008d000f,0xc00030211c08460000c0000000109000000005,3596⟩,
  ⟨[19,19,16],0x7,0x0,3636⟩,
  ⟨[20,19,16],0x7,0x0,3636⟩,
  ⟨[21,19,16],0x6,0x0,3636⟩,
  ⟨[22,19,16],0x6,0x0,3636⟩,
  ⟨[23,19,16],0x6,0x0,3636⟩,
  ⟨[20,16],0x1c501870149010b008d000f,0x84b02128084902120000000010b000000007,3596⟩,
  ⟨[20,20,16],0x6,0x0,3642⟩,
  ⟨[21,20,16],0x6,0x0,3642⟩,
  ⟨[22,20,16],0x6,0x0,3642⟩,
  ⟨[23,20,16],0x6,0x0,3642⟩,
  ⟨[21,16],0x1840146010800ca008c000e,0xc084d021300003000140000000009,3596⟩]
def gateData228 : Array RowGate := #[
  ⟨[21,21,16],0x6,0x0,3647⟩,
  ⟨[22,21,16],0x6,0x0,3647⟩,
  ⟨[23,21,16],0x5,0x0,3647⟩,
  ⟨[22,16],0x10500c70089004b000d,0x213c084e0000c0000000000,3596⟩,
  ⟨[22,22,16],0x5,0x0,3651⟩,
  ⟨[23,16],0xb,0x0,3596⟩,
  ⟨[24,16],0xb,0x0,3596⟩,
  ⟨[25,16],0xa,0x0,3596⟩,
  ⟨[26,16],0xa,0x0,3596⟩,
  ⟨[27,16],0xa,0x0,3596⟩,
  ⟨[28,16],0xa,0x0,3596⟩,
  ⟨[29,16],0x9,0x0,3596⟩,
  ⟨[30,16],0x9,0x0,3596⟩,
  ⟨[17],0x13c400000000000000000000000000000000000000001343124511070000000000000000000000000000000000001084104610080fc900000000000000000000000000000f820ec50e870e490e0a0dcc000000000000000000000d810d440d060cc80c8a0c4b0c0d0bcf0000000000000b820b440b060aca0a8c0a0e09500892079406560000060305c50587054a050d045003d203140216015800da001c,0x21f4087c061ec287a0c1e80079042ec0086041e820790e1e400bb08218307a101e4505a0014c3878021dc0876021d40033000e82874121cc0872021c40870021bc086e021b4006b001c8007600198006200110086c021ac086a021a4001f021a0d0210219ce8663c08408654219110210218d18624a185303902181285f4e179485d56170085b0216808590216000050215c88563c01408554001408544214d30000214818514c001500500004f00044004000034000000022141a,0⟩,
  ⟨[17,17],0x483040502c8024b00000000000000000000020101c301860149010b00ce00900013,0x3c0221c203c02218400d0002c40231621468841c09008832800c000302208088102200087f021f80000002e83,3661⟩,
  ⟨[17,17,17],0xc100840047000a,0x88a022240888000140,3662⟩]
def gateData229 : Array RowGate := #[
  ⟨[17,17,17,17],0x4,0x80,3663⟩,
  ⟨[18,17,17,17],0x4,0x80,3663⟩,
  ⟨[18,17,17],0xc100840047000a,0x88d02230088b000140,3662⟩,
  ⟨[18,18,17,17],0x4,0x80,3666⟩,
  ⟨[19,17,17],0x7,0x0,3662⟩,
  ⟨[20,17,17],0x7,0x0,3662⟩,
  ⟨[21,17,17],0x7,0x0,3662⟩,
  ⟨[22,17,17],0x6,0x0,3662⟩,
  ⟨[23,17,17],0x6,0x0,3662⟩,
  ⟨[24,17,17],0x6,0x0,3662⟩,
  ⟨[18,17],0x1830145010700c9008b004d000f,0x2248089102240088f022380004000000,3661⟩,
  ⟨[18,18,17],0x7,0x0,3674⟩,
  ⟨[19,18,17],0x7,0x0,3674⟩,
  ⟨[20,18,17],0x7,0x0,3674⟩,
  ⟨[21,18,17],0x6,0x0,3674⟩,
  ⟨[22,18,17],0x6,0x0,3674⟩]
def gateData230 : Array RowGate := #[
  ⟨[23,18,17],0x6,0x0,3674⟩,
  ⟨[19,17],0x1c301850147010900cb008d000f,0x8970225808950225008930000c0000000004,3661⟩,
  ⟨[19,19,17],0x7,0x0,3681⟩,
  ⟨[20,19,17],0x6,0x0,3681⟩,
  ⟨[21,19,17],0x6,0x0,3681⟩,
  ⟨[22,19,17],0x6,0x0,3681⟩,
  ⟨[23,19,17],0x6,0x0,3681⟩,
  ⟨[20,17],0x144010600c8008a004c000e,0x89b022680899022600004000000,3661⟩,
  ⟨[20,20,17],0x6,0x0,3687⟩,
  ⟨[21,20,17],0x6,0x0,3687⟩,
  ⟨[22,20,17],0x6,0x0,3687⟩,
  ⟨[23,20,17],0x5,0x0,3687⟩,
  ⟨[21,17],0x144010600c8008a004c000e,0x89f02278089d022700003000000,3661⟩,
  ⟨[21,21,17],0x6,0x0,3692⟩,
  ⟨[22,21,17],0x5,0x0,3692⟩,
  ⟨[22,17],0x10500c70089004b000d,0x228808a1022800004000000,3661⟩]
def gateData231 : Array RowGate := #[
  ⟨[22,22,17],0x5,0x0,3695⟩,
  ⟨[23,17],0xb,0x0,3661⟩,
  ⟨[24,17],0xa,0x0,3661⟩,
  ⟨[25,17],0xa,0x0,3661⟩,
  ⟨[26,17],0xa,0x0,3661⟩,
  ⟨[27,17],0xa,0x0,3661⟩,
  ⟨[28,17],0x9,0x0,3661⟩,
  ⟨[29,17],0x9,0x0,3661⟩,
  ⟨[18],0x1281110600000000000000000000000000000000000010c110030ec70d88000000000000000000000000000000000d030c450c080bc90b8b0000000000000000000000000b420b050ac70a890a4a0a0c09ce00000000000009810943090508c8088a084c080e079006d2059500000542050404c60489044c040e039103130255019600d8001b,0x2f808c0022fc10be0a2f838bd122f050580021c007b0416020bd0021c107b0c1604057182d800bd0421c307b141606047000f4203e0011c103d122ec08ba022e408b8022dc08b6001d8006f0021400bc001640059022d408b4022cc0021000840039022c8f039022c508b04413008af462b928ad4e2b148ab022a808a90009808a80001400050229cf00502299000502294d8a44c014000148001400500004f0004000000003228d9,0⟩,
  ⟨[18,18],0x1820144010600c8008a004d0010,0xc00030230c08c2023040003000140,3704⟩,
  ⟨[18,18,18],0x7,0x0,3705⟩,
  ⟨[19,18,18],0x7,0x140,3705⟩,
  ⟨[20,18,18],0x6,0x0,3705⟩,
  ⟨[21,18,18],0x6,0x0,3705⟩,
  ⟨[22,18,18],0x6,0x0,3705⟩,
  ⟨[23,18,18],0x6,0x140,3705⟩]
def gateData232 : Array RowGate := #[
  ⟨[19,18],0x144010600c8008a004c000e,0x8c70231808c5023100003000000,3704⟩,
  ⟨[19,19,18],0x6,0x0,3712⟩,
  ⟨[20,19,18],0x6,0x0,3712⟩,
  ⟨[21,19,18],0x6,0x0,3712⟩,
  ⟨[22,19,18],0x6,0x0,3712⟩,
  ⟨[23,19,18],0x5,0x0,3712⟩,
  ⟨[20,18],0x10500c70089004c000f,0x232808c9023200003000140,3704⟩,
  ⟨[20,20,18],0x6,0x140,3718⟩,
  ⟨[21,20,18],0x6,0x140,3718⟩,
  ⟨[22,20,18],0x5,0x0,3718⟩,
  ⟨[21,18],0x10500c70089004b000d,0x233408cc0232c0003000000,3704⟩,
  ⟨[21,21,18],0x5,0x0,3722⟩,
  ⟨[22,21,18],0x5,0x0,3722⟩,
  ⟨[22,18],0x10500c70089004b000d,0x234008cf023380003000000,3704⟩,
  ⟨[22,22,18],0x5,0x0,3725⟩,
  ⟨[23,18],0xa,0x0,3704⟩]
def gateData233 : Array RowGate := #[
  ⟨[24,18],0xa,0x0,3704⟩,
  ⟨[25,18],0xa,0x0,3704⟩,
  ⟨[26,18],0xa,0x0,3704⟩,
  ⟨[27,18],0x9,0x0,3704⟩,
  ⟨[28,18],0x9,0x0,3704⟩,
  ⟨[29,18],0x9,0x0,3704⟩,
  ⟨[19],0xf02000000000000000000000000000000000000000000000e440d47000000000000000000000000000000000d010c830bc60ac80a8a0000000000000000000000000a4109c30945090808c9088b084d0000000000000000080207c407870749070b06cd064f05d00512000004c104840446040803cc034e02d0025101d3015400970018,0x8e70239810c100300207d0e39400c108300407d14114006700114205e0019c20451014c005e0419c40451a39008e3000c80022080c80022123880085002d408e1002fc00bf0238008df0237800390013008dd3813008dc3c19808db4236910030236408d80235c08d60001408d52001408d43c01408d32801408d24000008d118014000148001300500000f,0⟩,
  ⟨[19,19],0x1830145010700c9008c000f,0x23b008eb023a808e9023a00000000007,3734⟩,
  ⟨[19,19,19],0x6,0x0,3735⟩,
  ⟨[20,19,19],0x6,0x140,3735⟩,
  ⟨[21,19,19],0x6,0x140,3735⟩,
  ⟨[22,19,19],0x5,0x0,3735⟩,
  ⟨[20,19],0x145010700c9008b000e,0x8f0023bc08ee023b40000000009,3734⟩,
  ⟨[20,20,19],0x6,0x140,3740⟩,
  ⟨[21,20,19],0x5,0x0,3740⟩,
  ⟨[22,20,19],0x5,0x0,3740⟩]
def gateData234 : Array RowGate := #[
  ⟨[21,19],0x142010600c8008b000e,0x3023cc08f2023c4000000000b,3734⟩,
  ⟨[21,21,19],0x5,0x140,3744⟩,
  ⟨[22,21,19],0x5,0x140,3744⟩,
  ⟨[22,19],0xa,0x0,3734⟩,
  ⟨[23,19],0xa,0x0,3734⟩,
  ⟨[24,19],0xa,0x0,3734⟩,
  ⟨[25,19],0xa,0x0,3734⟩,
  ⟨[26,19],0x9,0x0,3734⟩,
  ⟨[27,19],0x9,0x0,3734⟩,
  ⟨[28,19],0x9,0x0,3734⟩,
  ⟨[29,19],0x8,0x0,3734⟩,
  ⟨[20],0xe0400000000000000000000000000000000000000000d840cc60b8900000000000000000000000000000b420ac40a460988094a090c000000000000000008c20844080607c8078a074c06ce06100512000004c104830445040703cb038d030f02910212019400d7001a,0x218007a081e430730016820c3001cc105a101a400c3041cc305a1814c803a000cc003a040cc003a0c0f40033080e850c20030800810020409050c1dc09040240c004c0019809023419809013a400f062023fcf8fe423f51003023f008fb023e808f9000140000023e07005023dce000023d85000023d470050000540005401400004a3d19,0⟩,
  ⟨[20,20],0x10400c60088004b000e,0x242409080241c0906000140,3755⟩,
  ⟨[20,20,20],0x5,0x0,3756⟩,
  ⟨[21,20,20],0x5,0x140,3756⟩,
  ⟨[22,20,20],0x5,0x140,3756⟩]
def gateData235 : Array RowGate := #[
  ⟨[21,20],0x10400c60088004a000c,0x2430090b024280004000000,3755⟩,
  ⟨[21,21,20],0x5,0x0,3760⟩,
  ⟨[22,20],0xa,0x0,3755⟩,
  ⟨[23,20],0xa,0x0,3755⟩,
  ⟨[24,20],0xa,0x0,3755⟩,
  ⟨[25,20],0x9,0x0,3755⟩,
  ⟨[26,20],0x9,0x0,3755⟩,
  ⟨[27,20],0x9,0x0,3755⟩,
  ⟨[28,20],0x8,0x0,3755⟩,
  ⟨[21],0xd44000000000000000000000000000000000000000000000c860b8700000000000000000000000000000b410ac30a050908080906cb00000000000000000000000006850647060905cb054d04ce04100000000003c203840346030902cb028d024f01d2015400d60019,0x91e02474191c081600057081a4407b001602057101a46033000f400330811c003d040cc4047000f430331a46c703e0011c203d140cc8045000f81047100f47033281ac091a024640918001880917301880916342f009153a450f00300200091302448091100014000500014091040014090f40014090e3c0140000524358,0⟩,
  ⟨[21,21],0x10100c50087004a000d,0x10092102480091f000140,3769⟩,
  ⟨[21,21,21],0x5,0x140,3770⟩,
  ⟨[22,21],0xa,0x0,3769⟩,
  ⟨[23,21],0xa,0x0,3769⟩,
  ⟨[24,21],0x9,0x0,3769⟩,
  ⟨[25,21],0x9,0x0,3769⟩]
def gateData236 : Array RowGate := #[
  ⟨[26,21],0x9,0x0,3769⟩,
  ⟨[27,21],0x8,0x0,3769⟩,
  ⟨[28,21],0x8,0x0,3769⟩,
  ⟨[22],0x2830245020701c9018b014d010f00d100930015,0x2400800009800260001400050001400050248c0005024891,0⟩,
  ⟨[22,22],0xa,0x0,3779⟩,
  ⟨[23,22],0x9,0x0,3779⟩,
  ⟨[24,22],0x9,0x0,3779⟩,
  ⟨[25,22],0x9,0x0,3779⟩,
  ⟨[26,22],0x8,0x0,3779⟩,
  ⟨[27,22],0x8,0x0,3779⟩,
  ⟨[28,22],0x8,0x0,3779⟩,
  ⟨[23],0x244020601c8018a014c010e00d000920014,0x30000c0026000140005000140005000140000024907,0⟩,
  ⟨[23,23],0x9,0x0,3787⟩,
  ⟨[24,23],0x9,0x0,3787⟩,
  ⟨[25,23],0x8,0x0,3787⟩,
  ⟨[26,23],0x8,0x0,3787⟩]
def gateData237 : Array RowGate := #[
  ⟨[27,23],0x8,0x0,3787⟩,
  ⟨[24],0x20601c8018a014c010e00d000920014,0xc002602498000500014000502494000000234a,0⟩,
  ⟨[24,24],0x8,0x0,3793⟩,
  ⟨[25,24],0x8,0x0,3793⟩,
  ⟨[26,24],0x8,0x0,3793⟩,
  ⟨[27,24],0x8,0x0,3793⟩,
  ⟨[25],0x20501c70189014b010d00cf00910013,0x2400090009800050001400050001400050249d1,0⟩,
  ⟨[25,25],0x8,0x0,3798⟩,
  ⟨[26,25],0x8,0x0,3798⟩,
  ⟨[27,25],0x7,0x0,3798⟩,
  ⟨[26],0x1860148010a00cc008e00500012,0x100009000140005000140005024a00,0⟩,
  ⟨[26,26],0x7,0x0,3802⟩,
  ⟨[27],0xf,0x140,0⟩,
  ⟨[28],0xf,0x140,0⟩,
  ⟨[29],0xe,0x140,0⟩,
  ⟨[30],0xe,0x140,0⟩]
def gateData238 : Array RowGate := #[
  ⟨[31],0xe,0x140,0⟩,
  ⟨[32],0xd,0x0,0⟩,
  ⟨[33],0xd,0x0,0⟩,
  ⟨[34],0xd,0x0,0⟩,
  ⟨[35],0xc,0x0,0⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 3813

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock14 : gateBlock 14=true := by decide +kernel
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock63 : gateBlock 63=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock64 : gateBlock 64=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock98 : gateBlock 98=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock187 : gateBlock 187=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock188 : gateBlock 188=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock189 : gateBlock 189=true := by decide +kernel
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock377 : gateBlock 377=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock378 : gateBlock 378=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock379 : gateBlock 379=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock380 : gateBlock 380=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock381 : gateBlock 381=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock382 : gateBlock 382=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock383 : gateBlock 383=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock384 : gateBlock 384=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock385 : gateBlock 385=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock386 : gateBlock 386=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock387 : gateBlock 387=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock388 : gateBlock 388=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock389 : gateBlock 389=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock390 : gateBlock 390=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock391 : gateBlock 391=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock392 : gateBlock 392=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock393 : gateBlock 393=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock394 : gateBlock 394=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock395 : gateBlock 395=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock396 : gateBlock 396=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock397 : gateBlock 397=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock398 : gateBlock 398=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock399 : gateBlock 399=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock400 : gateBlock 400=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock401 : gateBlock 401=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock402 : gateBlock 402=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock403 : gateBlock 403=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock404 : gateBlock 404=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock405 : gateBlock 405=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock406 : gateBlock 406=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock407 : gateBlock 407=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock408 : gateBlock 408=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock409 : gateBlock 409=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock410 : gateBlock 410=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock411 : gateBlock 411=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock412 : gateBlock 412=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock413 : gateBlock 413=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock414 : gateBlock 414=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock415 : gateBlock 415=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock416 : gateBlock 416=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock417 : gateBlock 417=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock418 : gateBlock 418=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock419 : gateBlock 419=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock420 : gateBlock 420=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock421 : gateBlock 421=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock422 : gateBlock 422=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock423 : gateBlock 423=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock424 : gateBlock 424=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock425 : gateBlock 425=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock426 : gateBlock 426=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock427 : gateBlock 427=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock428 : gateBlock 428=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock429 : gateBlock 429=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock430 : gateBlock 430=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock431 : gateBlock 431=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock432 : gateBlock 432=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock433 : gateBlock 433=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock434 : gateBlock 434=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock435 : gateBlock 435=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock436 : gateBlock 436=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock437 : gateBlock 437=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock438 : gateBlock 438=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock439 : gateBlock 439=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock440 : gateBlock 440=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock441 : gateBlock 441=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock442 : gateBlock 442=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock443 : gateBlock 443=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock444 : gateBlock 444=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock445 : gateBlock 445=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock446 : gateBlock 446=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock447 : gateBlock 447=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock448 : gateBlock 448=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock449 : gateBlock 449=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock450 : gateBlock 450=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock451 : gateBlock 451=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock452 : gateBlock 452=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock453 : gateBlock 453=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock454 : gateBlock 454=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock455 : gateBlock 455=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock456 : gateBlock 456=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock457 : gateBlock 457=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock458 : gateBlock 458=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock459 : gateBlock 459=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock460 : gateBlock 460=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock461 : gateBlock 461=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock462 : gateBlock 462=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock463 : gateBlock 463=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock464 : gateBlock 464=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock465 : gateBlock 465=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock466 : gateBlock 466=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock467 : gateBlock 467=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock468 : gateBlock 468=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock469 : gateBlock 469=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock470 : gateBlock 470=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock471 : gateBlock 471=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock472 : gateBlock 472=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock473 : gateBlock 473=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock474 : gateBlock 474=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock475 : gateBlock 475=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock476 : gateBlock 476=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock477 : gateBlock 477=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock478 : gateBlock 478=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock479 : gateBlock 479=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock480 : gateBlock 480=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock481 : gateBlock 481=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock482 : gateBlock 482=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock483 : gateBlock 483=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock484 : gateBlock 484=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock485 : gateBlock 485=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock486 : gateBlock 486=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock487 : gateBlock 487=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock488 : gateBlock 488=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock489 : gateBlock 489=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock490 : gateBlock 490=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock491 : gateBlock 491=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock492 : gateBlock 492=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock493 : gateBlock 493=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock494 : gateBlock 494=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock495 : gateBlock 495=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock496 : gateBlock 496=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock497 : gateBlock 497=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock498 : gateBlock 498=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock499 : gateBlock 499=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock500 : gateBlock 500=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock501 : gateBlock 501=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock502 : gateBlock 502=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock503 : gateBlock 503=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock504 : gateBlock 504=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock505 : gateBlock 505=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock506 : gateBlock 506=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock507 : gateBlock 507=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock508 : gateBlock 508=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock509 : gateBlock 509=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock510 : gateBlock 510=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock511 : gateBlock 511=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock512 : gateBlock 512=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock513 : gateBlock 513=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock514 : gateBlock 514=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock515 : gateBlock 515=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock516 : gateBlock 516=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock517 : gateBlock 517=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock518 : gateBlock 518=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock519 : gateBlock 519=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock520 : gateBlock 520=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock521 : gateBlock 521=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock522 : gateBlock 522=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock523 : gateBlock 523=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock524 : gateBlock 524=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock525 : gateBlock 525=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock526 : gateBlock 526=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock527 : gateBlock 527=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock528 : gateBlock 528=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock529 : gateBlock 529=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock530 : gateBlock 530=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock531 : gateBlock 531=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock532 : gateBlock 532=true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
private theorem gateBlocks_0_16 (b : ℕ) (low : 0 ≤ b) (high : b < 16) : gateBlock b=true := by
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

private theorem gateBlocks_16_24 (b : ℕ) (low : 16 ≤ b) (high : b < 24) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock16
  · exact gateBlock17
  · exact gateBlock18
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23

private theorem gateBlocks_24_33 (b : ℕ) (low : 24 ≤ b) (high : b < 33) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26
  · exact gateBlock27
  · exact gateBlock28
  · exact gateBlock29
  · exact gateBlock30
  · exact gateBlock31
  · exact gateBlock32

private theorem gateBlocks_16_33 (b : ℕ) (low : 16 ≤ b) (high : b < 33) : gateBlock b=true := by
  by_cases bound : b < 24
  · exact gateBlocks_16_24 b low bound
  · exact gateBlocks_24_33 b (by omega) high

private theorem gateBlocks_0_33 (b : ℕ) (low : 0 ≤ b) (high : b < 33) : gateBlock b=true := by
  by_cases bound : b < 16
  · exact gateBlocks_0_16 b low bound
  · exact gateBlocks_16_33 b (by omega) high

private theorem gateBlocks_33_49 (b : ℕ) (low : 33 ≤ b) (high : b < 49) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_49_57 (b : ℕ) (low : 49 ≤ b) (high : b < 57) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock49
  · exact gateBlock50
  · exact gateBlock51
  · exact gateBlock52
  · exact gateBlock53
  · exact gateBlock54
  · exact gateBlock55
  · exact gateBlock56

private theorem gateBlocks_57_66 (b : ℕ) (low : 57 ≤ b) (high : b < 66) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63
  · exact gateBlock64
  · exact gateBlock65

private theorem gateBlocks_49_66 (b : ℕ) (low : 49 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 57
  · exact gateBlocks_49_57 b low bound
  · exact gateBlocks_57_66 b (by omega) high

private theorem gateBlocks_33_66 (b : ℕ) (low : 33 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 49
  · exact gateBlocks_33_49 b low bound
  · exact gateBlocks_49_66 b (by omega) high

private theorem gateBlocks_0_66 (b : ℕ) (low : 0 ≤ b) (high : b < 66) : gateBlock b=true := by
  by_cases bound : b < 33
  · exact gateBlocks_0_33 b low bound
  · exact gateBlocks_33_66 b (by omega) high

private theorem gateBlocks_66_82 (b : ℕ) (low : 66 ≤ b) (high : b < 82) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_82_90 (b : ℕ) (low : 82 ≤ b) (high : b < 90) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89

private theorem gateBlocks_90_99 (b : ℕ) (low : 90 ≤ b) (high : b < 99) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock90
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98

private theorem gateBlocks_82_99 (b : ℕ) (low : 82 ≤ b) (high : b < 99) : gateBlock b=true := by
  by_cases bound : b < 90
  · exact gateBlocks_82_90 b low bound
  · exact gateBlocks_90_99 b (by omega) high

private theorem gateBlocks_66_99 (b : ℕ) (low : 66 ≤ b) (high : b < 99) : gateBlock b=true := by
  by_cases bound : b < 82
  · exact gateBlocks_66_82 b low bound
  · exact gateBlocks_82_99 b (by omega) high

private theorem gateBlocks_99_107 (b : ℕ) (low : 99 ≤ b) (high : b < 107) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock99
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104
  · exact gateBlock105
  · exact gateBlock106

private theorem gateBlocks_107_116 (b : ℕ) (low : 107 ≤ b) (high : b < 116) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock107
  · exact gateBlock108
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114
  · exact gateBlock115

private theorem gateBlocks_99_116 (b : ℕ) (low : 99 ≤ b) (high : b < 116) : gateBlock b=true := by
  by_cases bound : b < 107
  · exact gateBlocks_99_107 b low bound
  · exact gateBlocks_107_116 b (by omega) high

private theorem gateBlocks_116_124 (b : ℕ) (low : 116 ≤ b) (high : b < 124) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123

private theorem gateBlocks_124_133 (b : ℕ) (low : 124 ≤ b) (high : b < 133) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock124
  · exact gateBlock125
  · exact gateBlock126
  · exact gateBlock127
  · exact gateBlock128
  · exact gateBlock129
  · exact gateBlock130
  · exact gateBlock131
  · exact gateBlock132

private theorem gateBlocks_116_133 (b : ℕ) (low : 116 ≤ b) (high : b < 133) : gateBlock b=true := by
  by_cases bound : b < 124
  · exact gateBlocks_116_124 b low bound
  · exact gateBlocks_124_133 b (by omega) high

private theorem gateBlocks_99_133 (b : ℕ) (low : 99 ≤ b) (high : b < 133) : gateBlock b=true := by
  by_cases bound : b < 116
  · exact gateBlocks_99_116 b low bound
  · exact gateBlocks_116_133 b (by omega) high

private theorem gateBlocks_66_133 (b : ℕ) (low : 66 ≤ b) (high : b < 133) : gateBlock b=true := by
  by_cases bound : b < 99
  · exact gateBlocks_66_99 b low bound
  · exact gateBlocks_99_133 b (by omega) high

private theorem gateBlocks_0_133 (b : ℕ) (low : 0 ≤ b) (high : b < 133) : gateBlock b=true := by
  by_cases bound : b < 66
  · exact gateBlocks_0_66 b low bound
  · exact gateBlocks_66_133 b (by omega) high

private theorem gateBlocks_133_149 (b : ℕ) (low : 133 ≤ b) (high : b < 149) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock133
  · exact gateBlock134
  · exact gateBlock135
  · exact gateBlock136
  · exact gateBlock137
  · exact gateBlock138
  · exact gateBlock139
  · exact gateBlock140
  · exact gateBlock141
  · exact gateBlock142
  · exact gateBlock143
  · exact gateBlock144
  · exact gateBlock145
  · exact gateBlock146
  · exact gateBlock147
  · exact gateBlock148

private theorem gateBlocks_149_157 (b : ℕ) (low : 149 ≤ b) (high : b < 157) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154
  · exact gateBlock155
  · exact gateBlock156

private theorem gateBlocks_157_166 (b : ℕ) (low : 157 ≤ b) (high : b < 166) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock157
  · exact gateBlock158
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162
  · exact gateBlock163
  · exact gateBlock164
  · exact gateBlock165

private theorem gateBlocks_149_166 (b : ℕ) (low : 149 ≤ b) (high : b < 166) : gateBlock b=true := by
  by_cases bound : b < 157
  · exact gateBlocks_149_157 b low bound
  · exact gateBlocks_157_166 b (by omega) high

private theorem gateBlocks_133_166 (b : ℕ) (low : 133 ≤ b) (high : b < 166) : gateBlock b=true := by
  by_cases bound : b < 149
  · exact gateBlocks_133_149 b low bound
  · exact gateBlocks_149_166 b (by omega) high

private theorem gateBlocks_166_182 (b : ℕ) (low : 166 ≤ b) (high : b < 182) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181

private theorem gateBlocks_182_190 (b : ℕ) (low : 182 ≤ b) (high : b < 190) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187
  · exact gateBlock188
  · exact gateBlock189

private theorem gateBlocks_190_199 (b : ℕ) (low : 190 ≤ b) (high : b < 199) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock190
  · exact gateBlock191
  · exact gateBlock192
  · exact gateBlock193
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198

private theorem gateBlocks_182_199 (b : ℕ) (low : 182 ≤ b) (high : b < 199) : gateBlock b=true := by
  by_cases bound : b < 190
  · exact gateBlocks_182_190 b low bound
  · exact gateBlocks_190_199 b (by omega) high

private theorem gateBlocks_166_199 (b : ℕ) (low : 166 ≤ b) (high : b < 199) : gateBlock b=true := by
  by_cases bound : b < 182
  · exact gateBlocks_166_182 b low bound
  · exact gateBlocks_182_199 b (by omega) high

private theorem gateBlocks_133_199 (b : ℕ) (low : 133 ≤ b) (high : b < 199) : gateBlock b=true := by
  by_cases bound : b < 166
  · exact gateBlocks_133_166 b low bound
  · exact gateBlocks_166_199 b (by omega) high

private theorem gateBlocks_199_215 (b : ℕ) (low : 199 ≤ b) (high : b < 215) : gateBlock b=true := by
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
  · exact gateBlock211
  · exact gateBlock212
  · exact gateBlock213
  · exact gateBlock214

private theorem gateBlocks_215_223 (b : ℕ) (low : 215 ≤ b) (high : b < 223) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218
  · exact gateBlock219
  · exact gateBlock220
  · exact gateBlock221
  · exact gateBlock222

private theorem gateBlocks_223_232 (b : ℕ) (low : 223 ≤ b) (high : b < 232) : gateBlock b=true := by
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

private theorem gateBlocks_215_232 (b : ℕ) (low : 215 ≤ b) (high : b < 232) : gateBlock b=true := by
  by_cases bound : b < 223
  · exact gateBlocks_215_223 b low bound
  · exact gateBlocks_223_232 b (by omega) high

private theorem gateBlocks_199_232 (b : ℕ) (low : 199 ≤ b) (high : b < 232) : gateBlock b=true := by
  by_cases bound : b < 215
  · exact gateBlocks_199_215 b low bound
  · exact gateBlocks_215_232 b (by omega) high

private theorem gateBlocks_232_240 (b : ℕ) (low : 232 ≤ b) (high : b < 240) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234
  · exact gateBlock235
  · exact gateBlock236
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239

private theorem gateBlocks_240_249 (b : ℕ) (low : 240 ≤ b) (high : b < 249) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock240
  · exact gateBlock241
  · exact gateBlock242
  · exact gateBlock243
  · exact gateBlock244
  · exact gateBlock245
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248

private theorem gateBlocks_232_249 (b : ℕ) (low : 232 ≤ b) (high : b < 249) : gateBlock b=true := by
  by_cases bound : b < 240
  · exact gateBlocks_232_240 b low bound
  · exact gateBlocks_240_249 b (by omega) high

private theorem gateBlocks_249_257 (b : ℕ) (low : 249 ≤ b) (high : b < 257) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock249
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256

private theorem gateBlocks_257_266 (b : ℕ) (low : 257 ≤ b) (high : b < 266) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265

private theorem gateBlocks_249_266 (b : ℕ) (low : 249 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 257
  · exact gateBlocks_249_257 b low bound
  · exact gateBlocks_257_266 b (by omega) high

private theorem gateBlocks_232_266 (b : ℕ) (low : 232 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 249
  · exact gateBlocks_232_249 b low bound
  · exact gateBlocks_249_266 b (by omega) high

private theorem gateBlocks_199_266 (b : ℕ) (low : 199 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 232
  · exact gateBlocks_199_232 b low bound
  · exact gateBlocks_232_266 b (by omega) high

private theorem gateBlocks_133_266 (b : ℕ) (low : 133 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 199
  · exact gateBlocks_133_199 b low bound
  · exact gateBlocks_199_266 b (by omega) high

private theorem gateBlocks_0_266 (b : ℕ) (low : 0 ≤ b) (high : b < 266) : gateBlock b=true := by
  by_cases bound : b < 133
  · exact gateBlocks_0_133 b low bound
  · exact gateBlocks_133_266 b (by omega) high

private theorem gateBlocks_266_282 (b : ℕ) (low : 266 ≤ b) (high : b < 282) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269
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

private theorem gateBlocks_282_290 (b : ℕ) (low : 282 ≤ b) (high : b < 290) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286
  · exact gateBlock287
  · exact gateBlock288
  · exact gateBlock289

private theorem gateBlocks_290_299 (b : ℕ) (low : 290 ≤ b) (high : b < 299) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock290
  · exact gateBlock291
  · exact gateBlock292
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298

private theorem gateBlocks_282_299 (b : ℕ) (low : 282 ≤ b) (high : b < 299) : gateBlock b=true := by
  by_cases bound : b < 290
  · exact gateBlocks_282_290 b low bound
  · exact gateBlocks_290_299 b (by omega) high

private theorem gateBlocks_266_299 (b : ℕ) (low : 266 ≤ b) (high : b < 299) : gateBlock b=true := by
  by_cases bound : b < 282
  · exact gateBlocks_266_282 b low bound
  · exact gateBlocks_282_299 b (by omega) high

private theorem gateBlocks_299_315 (b : ℕ) (low : 299 ≤ b) (high : b < 315) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock299
  · exact gateBlock300
  · exact gateBlock301
  · exact gateBlock302
  · exact gateBlock303
  · exact gateBlock304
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

private theorem gateBlocks_315_323 (b : ℕ) (low : 315 ≤ b) (high : b < 323) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317
  · exact gateBlock318
  · exact gateBlock319
  · exact gateBlock320
  · exact gateBlock321
  · exact gateBlock322

private theorem gateBlocks_323_332 (b : ℕ) (low : 323 ≤ b) (high : b < 332) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock323
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326
  · exact gateBlock327
  · exact gateBlock328
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331

private theorem gateBlocks_315_332 (b : ℕ) (low : 315 ≤ b) (high : b < 332) : gateBlock b=true := by
  by_cases bound : b < 323
  · exact gateBlocks_315_323 b low bound
  · exact gateBlocks_323_332 b (by omega) high

private theorem gateBlocks_299_332 (b : ℕ) (low : 299 ≤ b) (high : b < 332) : gateBlock b=true := by
  by_cases bound : b < 315
  · exact gateBlocks_299_315 b low bound
  · exact gateBlocks_315_332 b (by omega) high

private theorem gateBlocks_266_332 (b : ℕ) (low : 266 ≤ b) (high : b < 332) : gateBlock b=true := by
  by_cases bound : b < 299
  · exact gateBlocks_266_299 b low bound
  · exact gateBlocks_299_332 b (by omega) high

private theorem gateBlocks_332_348 (b : ℕ) (low : 332 ≤ b) (high : b < 348) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334
  · exact gateBlock335
  · exact gateBlock336
  · exact gateBlock337
  · exact gateBlock338
  · exact gateBlock339
  · exact gateBlock340
  · exact gateBlock341
  · exact gateBlock342
  · exact gateBlock343
  · exact gateBlock344
  · exact gateBlock345
  · exact gateBlock346
  · exact gateBlock347

private theorem gateBlocks_348_356 (b : ℕ) (low : 348 ≤ b) (high : b < 356) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350
  · exact gateBlock351
  · exact gateBlock352
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355

private theorem gateBlocks_356_365 (b : ℕ) (low : 356 ≤ b) (high : b < 365) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock356
  · exact gateBlock357
  · exact gateBlock358
  · exact gateBlock359
  · exact gateBlock360
  · exact gateBlock361
  · exact gateBlock362
  · exact gateBlock363
  · exact gateBlock364

private theorem gateBlocks_348_365 (b : ℕ) (low : 348 ≤ b) (high : b < 365) : gateBlock b=true := by
  by_cases bound : b < 356
  · exact gateBlocks_348_356 b low bound
  · exact gateBlocks_356_365 b (by omega) high

private theorem gateBlocks_332_365 (b : ℕ) (low : 332 ≤ b) (high : b < 365) : gateBlock b=true := by
  by_cases bound : b < 348
  · exact gateBlocks_332_348 b low bound
  · exact gateBlocks_348_365 b (by omega) high

private theorem gateBlocks_365_373 (b : ℕ) (low : 365 ≤ b) (high : b < 373) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock365
  · exact gateBlock366
  · exact gateBlock367
  · exact gateBlock368
  · exact gateBlock369
  · exact gateBlock370
  · exact gateBlock371
  · exact gateBlock372

private theorem gateBlocks_373_382 (b : ℕ) (low : 373 ≤ b) (high : b < 382) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock373
  · exact gateBlock374
  · exact gateBlock375
  · exact gateBlock376
  · exact gateBlock377
  · exact gateBlock378
  · exact gateBlock379
  · exact gateBlock380
  · exact gateBlock381

private theorem gateBlocks_365_382 (b : ℕ) (low : 365 ≤ b) (high : b < 382) : gateBlock b=true := by
  by_cases bound : b < 373
  · exact gateBlocks_365_373 b low bound
  · exact gateBlocks_373_382 b (by omega) high

private theorem gateBlocks_382_390 (b : ℕ) (low : 382 ≤ b) (high : b < 390) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock382
  · exact gateBlock383
  · exact gateBlock384
  · exact gateBlock385
  · exact gateBlock386
  · exact gateBlock387
  · exact gateBlock388
  · exact gateBlock389

private theorem gateBlocks_390_399 (b : ℕ) (low : 390 ≤ b) (high : b < 399) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock390
  · exact gateBlock391
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394
  · exact gateBlock395
  · exact gateBlock396
  · exact gateBlock397
  · exact gateBlock398

private theorem gateBlocks_382_399 (b : ℕ) (low : 382 ≤ b) (high : b < 399) : gateBlock b=true := by
  by_cases bound : b < 390
  · exact gateBlocks_382_390 b low bound
  · exact gateBlocks_390_399 b (by omega) high

private theorem gateBlocks_365_399 (b : ℕ) (low : 365 ≤ b) (high : b < 399) : gateBlock b=true := by
  by_cases bound : b < 382
  · exact gateBlocks_365_382 b low bound
  · exact gateBlocks_382_399 b (by omega) high

private theorem gateBlocks_332_399 (b : ℕ) (low : 332 ≤ b) (high : b < 399) : gateBlock b=true := by
  by_cases bound : b < 365
  · exact gateBlocks_332_365 b low bound
  · exact gateBlocks_365_399 b (by omega) high

private theorem gateBlocks_266_399 (b : ℕ) (low : 266 ≤ b) (high : b < 399) : gateBlock b=true := by
  by_cases bound : b < 332
  · exact gateBlocks_266_332 b low bound
  · exact gateBlocks_332_399 b (by omega) high

private theorem gateBlocks_399_415 (b : ℕ) (low : 399 ≤ b) (high : b < 415) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock399
  · exact gateBlock400
  · exact gateBlock401
  · exact gateBlock402
  · exact gateBlock403
  · exact gateBlock404
  · exact gateBlock405
  · exact gateBlock406
  · exact gateBlock407
  · exact gateBlock408
  · exact gateBlock409
  · exact gateBlock410
  · exact gateBlock411
  · exact gateBlock412
  · exact gateBlock413
  · exact gateBlock414

private theorem gateBlocks_415_423 (b : ℕ) (low : 415 ≤ b) (high : b < 423) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock415
  · exact gateBlock416
  · exact gateBlock417
  · exact gateBlock418
  · exact gateBlock419
  · exact gateBlock420
  · exact gateBlock421
  · exact gateBlock422

private theorem gateBlocks_423_432 (b : ℕ) (low : 423 ≤ b) (high : b < 432) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock423
  · exact gateBlock424
  · exact gateBlock425
  · exact gateBlock426
  · exact gateBlock427
  · exact gateBlock428
  · exact gateBlock429
  · exact gateBlock430
  · exact gateBlock431

private theorem gateBlocks_415_432 (b : ℕ) (low : 415 ≤ b) (high : b < 432) : gateBlock b=true := by
  by_cases bound : b < 423
  · exact gateBlocks_415_423 b low bound
  · exact gateBlocks_423_432 b (by omega) high

private theorem gateBlocks_399_432 (b : ℕ) (low : 399 ≤ b) (high : b < 432) : gateBlock b=true := by
  by_cases bound : b < 415
  · exact gateBlocks_399_415 b low bound
  · exact gateBlocks_415_432 b (by omega) high

private theorem gateBlocks_432_440 (b : ℕ) (low : 432 ≤ b) (high : b < 440) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock432
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439

private theorem gateBlocks_440_449 (b : ℕ) (low : 440 ≤ b) (high : b < 449) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock440
  · exact gateBlock441
  · exact gateBlock442
  · exact gateBlock443
  · exact gateBlock444
  · exact gateBlock445
  · exact gateBlock446
  · exact gateBlock447
  · exact gateBlock448

private theorem gateBlocks_432_449 (b : ℕ) (low : 432 ≤ b) (high : b < 449) : gateBlock b=true := by
  by_cases bound : b < 440
  · exact gateBlocks_432_440 b low bound
  · exact gateBlocks_440_449 b (by omega) high

private theorem gateBlocks_449_457 (b : ℕ) (low : 449 ≤ b) (high : b < 457) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452
  · exact gateBlock453
  · exact gateBlock454
  · exact gateBlock455
  · exact gateBlock456

private theorem gateBlocks_457_466 (b : ℕ) (low : 457 ≤ b) (high : b < 466) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462
  · exact gateBlock463
  · exact gateBlock464
  · exact gateBlock465

private theorem gateBlocks_449_466 (b : ℕ) (low : 449 ≤ b) (high : b < 466) : gateBlock b=true := by
  by_cases bound : b < 457
  · exact gateBlocks_449_457 b low bound
  · exact gateBlocks_457_466 b (by omega) high

private theorem gateBlocks_432_466 (b : ℕ) (low : 432 ≤ b) (high : b < 466) : gateBlock b=true := by
  by_cases bound : b < 449
  · exact gateBlocks_432_449 b low bound
  · exact gateBlocks_449_466 b (by omega) high

private theorem gateBlocks_399_466 (b : ℕ) (low : 399 ≤ b) (high : b < 466) : gateBlock b=true := by
  by_cases bound : b < 432
  · exact gateBlocks_399_432 b low bound
  · exact gateBlocks_432_466 b (by omega) high

private theorem gateBlocks_466_482 (b : ℕ) (low : 466 ≤ b) (high : b < 482) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470
  · exact gateBlock471
  · exact gateBlock472
  · exact gateBlock473
  · exact gateBlock474
  · exact gateBlock475
  · exact gateBlock476
  · exact gateBlock477
  · exact gateBlock478
  · exact gateBlock479
  · exact gateBlock480
  · exact gateBlock481

private theorem gateBlocks_482_490 (b : ℕ) (low : 482 ≤ b) (high : b < 490) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock482
  · exact gateBlock483
  · exact gateBlock484
  · exact gateBlock485
  · exact gateBlock486
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489

private theorem gateBlocks_490_499 (b : ℕ) (low : 490 ≤ b) (high : b < 499) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock490
  · exact gateBlock491
  · exact gateBlock492
  · exact gateBlock493
  · exact gateBlock494
  · exact gateBlock495
  · exact gateBlock496
  · exact gateBlock497
  · exact gateBlock498

private theorem gateBlocks_482_499 (b : ℕ) (low : 482 ≤ b) (high : b < 499) : gateBlock b=true := by
  by_cases bound : b < 490
  · exact gateBlocks_482_490 b low bound
  · exact gateBlocks_490_499 b (by omega) high

private theorem gateBlocks_466_499 (b : ℕ) (low : 466 ≤ b) (high : b < 499) : gateBlock b=true := by
  by_cases bound : b < 482
  · exact gateBlocks_466_482 b low bound
  · exact gateBlocks_482_499 b (by omega) high

private theorem gateBlocks_499_507 (b : ℕ) (low : 499 ≤ b) (high : b < 507) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock499
  · exact gateBlock500
  · exact gateBlock501
  · exact gateBlock502
  · exact gateBlock503
  · exact gateBlock504
  · exact gateBlock505
  · exact gateBlock506

private theorem gateBlocks_507_516 (b : ℕ) (low : 507 ≤ b) (high : b < 516) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock507
  · exact gateBlock508
  · exact gateBlock509
  · exact gateBlock510
  · exact gateBlock511
  · exact gateBlock512
  · exact gateBlock513
  · exact gateBlock514
  · exact gateBlock515

private theorem gateBlocks_499_516 (b : ℕ) (low : 499 ≤ b) (high : b < 516) : gateBlock b=true := by
  by_cases bound : b < 507
  · exact gateBlocks_499_507 b low bound
  · exact gateBlocks_507_516 b (by omega) high

private theorem gateBlocks_516_524 (b : ℕ) (low : 516 ≤ b) (high : b < 524) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock516
  · exact gateBlock517
  · exact gateBlock518
  · exact gateBlock519
  · exact gateBlock520
  · exact gateBlock521
  · exact gateBlock522
  · exact gateBlock523

private theorem gateBlocks_524_533 (b : ℕ) (low : 524 ≤ b) (high : b < 533) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock524
  · exact gateBlock525
  · exact gateBlock526
  · exact gateBlock527
  · exact gateBlock528
  · exact gateBlock529
  · exact gateBlock530
  · exact gateBlock531
  · exact gateBlock532

private theorem gateBlocks_516_533 (b : ℕ) (low : 516 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 524
  · exact gateBlocks_516_524 b low bound
  · exact gateBlocks_524_533 b (by omega) high

private theorem gateBlocks_499_533 (b : ℕ) (low : 499 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 516
  · exact gateBlocks_499_516 b low bound
  · exact gateBlocks_516_533 b (by omega) high

private theorem gateBlocks_466_533 (b : ℕ) (low : 466 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 499
  · exact gateBlocks_466_499 b low bound
  · exact gateBlocks_499_533 b (by omega) high

private theorem gateBlocks_399_533 (b : ℕ) (low : 399 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 466
  · exact gateBlocks_399_466 b low bound
  · exact gateBlocks_466_533 b (by omega) high

private theorem gateBlocks_266_533 (b : ℕ) (low : 266 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 399
  · exact gateBlocks_266_399 b low bound
  · exact gateBlocks_399_533 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 533) : gateBlock b=true := by
  by_cases bound : b < 266
  · exact gateBlocks_0_266 b low bound
  · exact gateBlocks_266_533 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 3813 := hi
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible

/-- The two largest columns are omitted. List the rest from smallest to largest.
For a new size x, the smaller of the two omitted sizes cannot exceed (r-x)/2. -/
def enum : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => [[]]
  | fuel+1,lo,prev,r =>
    [] :: ((List.range (r/3+1)).filter (fun x =>
      decide (lo ≤ x ∧ (prev=0 ∨ 106 ≤ prev*x) ∧ 106 ≤ x*((r-x)/2)))).flatMap
        (fun x => (enum fuel x x (r-x)).map (x::·))

def allTails := enum (106/2) 2 0 106

def profiles : Set (List ℕ) := {s | s.sum = 106 ∧ (∀ x ∈ s, 2 ≤ x) ∧
  s.Pairwise (·≤·) ∧ s.Pairwise (fun x y => 106 ≤ x*y)}

theorem listed (s : List ℕ) (sum : s.sum=106) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 106 ≤ x*y)) : s∈profiles :=
  ⟨sum,two,sort,pairs⟩

theorem mass_length (s : List ℕ) (bounds : ∀x∈s,2 ≤ x) : 2*s.length ≤ s.sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    have h := bounds x (by simp)
    have q := ih (fun y hy=> bounds y (by simp [hy]))
    simp only [List.length_cons,List.sum_cons]
    omega

/-- Omit the two largest columns b,a. Each earlier x fits alongside both,
and its product with the smaller of b,a is at least the side length. -/
theorem member_enum (a b fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 106 ≤ prev*x))
    (sort : (s ++ [b,a]).Pairwise (·≤·))
    (large : (s ++ [b,a]).Pairwise (fun x y=> 106 ≤ x*y)) :
    s ∈ enum fuel lo prev (s.sum+b+a) := by
  induction fuel generalizing s lo prev with
  | zero =>
    have e : s=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,enum]
  | succ fuel ih =>
    cases s with
    | nil => rw [enum]; exact List.mem_cons.mpr (Or.inl rfl)
    | cons x xs =>
      have base := bounds x (by simp)
      have next : xs.length ≤ fuel := by simpa using len
      rw [List.cons_append] at sort large
      obtain ⟨xsLo,xsSort⟩ := List.pairwise_cons.mp sort
      obtain ⟨xsProd,xsLarge⟩ := List.pairwise_cons.mp large
      have xb := xsLo b (by simp)
      have xa := xsLo a (by simp)
      have prod : 106 ≤ x*((x+xs.sum+b+a-x)/2) := by
        by_cases le : b ≤ a
        · exact le_trans (xsProd b (by simp)) (Nat.mul_le_mul_left x (by omega))
        · exact le_trans (xsProd a (by simp)) (Nat.mul_le_mul_left x (by omega))
      rw [List.sum_cons,enum]
      refine List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨x,?_,?_⟩))
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
          decide_eq_true ⟨base.1,base.2,prod⟩⟩
      apply List.mem_map.mpr
      refine ⟨xs,?_,rfl⟩
      rw [show x+xs.sum+b+a-x=xs.sum+b+a by omega]
      exact ih xs x x next (fun y hy =>
        ⟨xsLo y (List.mem_append.mpr (Or.inl hy)),
         Or.inr (xsProd y (List.mem_append.mpr (Or.inl hy)))⟩) xsSort xsLarge

/-- With the tail fixed, balancing the other two sizes maximizes their product. -/
def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  decide (id < gateCount ∧ (gateData id).order = s.reverse ∧
    (106-s.sum)^2/(4*106) < width (gateData id).cap 0 0)

def cover : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | s::ss,i => rootOK s i && cover ss (i+1)

theorem cover_mem (ss : List (List ℕ)) (i : ℕ) (ok : cover ss i=true)
    (s : List ℕ) (mem : s∈ss) : ∃id,rootOK s id=true := by
  induction ss generalizing i with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨first,more⟩:=Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp mem with h|h
    · subst s;exact ⟨i,first⟩
    · exact ih (i+1) more h

def firstSizes (x : ℕ) : List (List ℕ) :=
  if 2 ≤ x ∧ 106 ≤ x*((106-x)/2)
  then (enum (106/2-1) x x (106-x)).map (x::·)
  else []

def startAt (x : ℕ) : ℕ := (#[1,1,1,1,2,11,36,108,237,491,1049,1884,2648,3082,3339,3496,3596,3661,3704,3734,3755,3769,3779,3787,3793,3798,3802,3804,3805,3806,3807,3808,3809,3810,3811,3812][x]?).getD 0

def checkSizes (lo len : ℕ) : Bool :=
  (List.range len).all fun i => cover (firstSizes (lo+i)) (startAt (lo+i))

theorem checkAt (lo len x : ℕ) (good : checkSizes lo len = true)
    (h : lo ≤ x) (k : x < lo+len) : cover (firstSizes x) (startAt x) = true := by
  have ok := List.all_eq_true.mp good (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at ok
  exact ok


end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group0 : checkSizes 0 9 = true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group1 : checkSizes 9 1 = true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group2 : checkSizes 10 1 = true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group3 : checkSizes 11 1 = true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group4 : checkSizes 12 3 = true := by decide +kernel

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group5 : checkSizes 15 21 = true := by decide +kernel

theorem allStarts (x : ℕ) (h : x < 36) : cover (firstSizes x) (startAt x) = true := by
  by_cases b0 : x < 9
  · exact checkAt 0 9 x group0 (by omega) (by omega)
  by_cases b1 : x < 10
  · exact checkAt 9 1 x group1 (by omega) (by omega)
  by_cases b2 : x < 11
  · exact checkAt 10 1 x group2 (by omega) (by omega)
  by_cases b3 : x < 12
  · exact checkAt 11 1 x group3 (by omega) (by omega)
  by_cases b4 : x < 15
  · exact checkAt 12 3 x group4 (by omega) (by omega)
  exact checkAt 15 21 x group5 (by omega) (by omega)


theorem launch (s : List ℕ) (mem : s∈allTails) : ∃id,rootOK s id=true := by
  change s∈enum 53 2 0 106 at mem
  rw [enum] at mem
  rcases List.mem_cons.mp mem with empty|rest
  · subst s
    exact ⟨0,by decide +kernel⟩
  obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp rest
  obtain ⟨ub,p⟩ := List.mem_filter.mp hx
  have conditions := of_decide_eq_true p
  apply cover_mem _ _ (allStarts x (List.mem_range.mp ub))
  rw [firstSizes,if_pos ⟨conditions.1,conditions.2.2⟩]
  exact inside

open ToroidalSide106Strong

set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [106,0,0,0,0] := by
  obtain ⟨total,two,sort,large⟩ := mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  have rev : s.reverse.sum = 106 := (List.reverse_perm s).sum_eq.trans total
  generalize h : s.reverse = w at rev ⊢
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · simp at rev
  · have ha : a = 106 := by simpa using rev
    subst a
    exact oneStart
  have split : s = t.reverse ++ [b,a] := by
    simpa using congrArg List.reverse h
  simp only [List.sum_cons] at rev
  have mass : a+b+t.sum=106 := by omega
  have len := mass_length s two
  rw [total,split,List.length_append] at len
  rw [split] at two sort large
  have m := member_enum a b (106/2) t.reverse 2 0 (by omega)
    (fun x hx => ⟨two x (List.mem_append.mpr (Or.inl hx)),Or.inl rfl⟩) sort large
  have size : t.reverse.sum+b+a=106 := by rw [(List.reverse_perm t).sum_eq]; omega
  rw [size] at m
  obtain ⟨id,hid⟩ := launch _ m
  have facts : id < gateCount ∧ (gateData id).order = t.reverse.reverse ∧
      (106-t.reverse.sum)^2/(4*106) < width (gateData id).cap 0 0 := of_decide_eq_true hid
  rw [List.reverse_reverse,(List.reverse_perm t).sum_eq] at facts
  have bal : 4*(b*a) ≤ (106-t.sum)^2 := by
    rw [show 106-t.sum = a+b by omega]
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have cost : b*a/106 ≤ (106-t.sum)^2/(4*106) := by omega
  obtain ⟨inside,rfl,wide⟩ := facts
  apply twoStart a b _ mass
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0
    (lt_of_le_of_lt (bound.trans cost) wide)

end ToroidalSide106Irreducible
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
namespace ToroidalSide106Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 106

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

end ToroidalSide106Strong
end

section
namespace ToroidalSide106Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 106 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [106,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[106,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [106,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide106Strong
end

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
    (space:(A i).card*(A j).card < Fintype.card K) :
    ∃B:K→Finset K, (∑k,(B k).card)=(∑k,(A k).card) ∧
      (univ.filter (fun k=>(B k).Nonempty)).card < (univ.filter (fun k=>(A k).Nonempty)).card ∧
      (∀k,(B k).Nonempty→2 ≤ (A i).card→(∀u,(A u).Nonempty→2 ≤ (A u).card)→2 ≤ (B k).card) ∧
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
      (∀i,(A i).Nonempty→2 ≤ (A i).card)→
      (∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K ≤ (A i).card*(A j).card)→
      ∃v:K→K,G (load A v)) (A:K→Finset K) (mass:(∑i,(A i).card)=Fintype.card K)
    (two:∀i,(A i).Nonempty→2 ≤ (A i).card) : ∃v:K→K,G (load A v) := by
  classical
  let size (X:K→Finset K):=(univ.filter (fun k=>(X k).Nonempty)).card
  generalize e:size A=s
  induction s using Nat.strong_induction_on generalizing A with
  | h s ih =>
    by_cases stop:∀i j,i≠j→(A i).Nonempty→(A j).Nonempty→Fintype.card K ≤ (A i).card*(A j).card
    · exact irreducible A mass two stop
    · push Not at stop
      obtain ⟨i,j,ij,hi,hj,space⟩:=stop
      obtain ⟨B,sz,less,lower,lift⟩:=merge_pair A i j ij hi hj space
      have smaller:size B < s:=e ▸ less
      obtain ⟨v,hv⟩:=ih (size B) smaller B (sz.trans mass) (fun k h=> lower k h (two i hi) two) rfl
      obtain ⟨w,eq⟩:=lift v
      exact ⟨w,by rwa [eq]⟩
end ToroidalSide50Merge
end

section
namespace ToroidalSide106Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide106Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→106 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 106 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [106,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=106)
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
  change c.sum=106 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 106 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=106)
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

end ToroidalSide106Irreducible
end

section
namespace ToroidalSide106Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide106Strong
theorem shape106 (A : K→Finset K) (mass : (∑i,(A i).card)=106)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide106Irreducible
end
end ToroidalR8Vertical106

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical106.ToroidalSide106Irreducible.shape106
