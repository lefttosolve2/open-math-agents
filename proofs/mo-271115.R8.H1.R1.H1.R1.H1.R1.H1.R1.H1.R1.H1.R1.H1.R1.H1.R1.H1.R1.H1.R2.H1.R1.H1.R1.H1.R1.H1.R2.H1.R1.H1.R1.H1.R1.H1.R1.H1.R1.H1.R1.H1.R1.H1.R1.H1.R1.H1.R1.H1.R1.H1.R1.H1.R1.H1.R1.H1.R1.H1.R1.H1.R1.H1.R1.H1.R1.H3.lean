import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 108 by 108 board to meet the bounds for rows of size two to four.
Start with the two largest columns and bound their overlap using their total size.
A single price can cover an interval of possible numbers of pairs.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical108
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
namespace ToroidalSide108Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (108*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 108+15 ∧ 3*(3*t+4*q) ≤ 108+8 ∧ 3*p+5*t+7*q ≤ 108+1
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

end ToroidalSide108Strong
end

section
namespace ToroidalSide108Irreducible
open ToroidalSide108Strong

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
  let y:=108-r-2*p-3*t-4*q
  [108-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=108-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 108 ∧ (q=0 ∨ bound < 108*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 108*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 108*(b*first+c*g+d*k))))

/-- Check all pair counts in [lo, hi] at once with a common price vector. -/
def spanMove (r a lo hi t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let yL:=108-r-2*lo-3*t-4*q
  let yH:=108-r-2*hi-3*t-4*q
  let (b,c,d,u):=prices
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  decide (r+2*hi+3*t+4*q ≤ 108 ∧ 2*a ≤ 108 ∧ (q=0 ∨ M < 108*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (M < 108*(d*k)) ||
      (List.range (min hi (a-k)+1)).all (fun g =>
        let W:=width nextCap (t-k+g) (q+k)
        decide (M < 108*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
          HH+108*(b*(hi-g)) < 108*(b*W+c*g+d*k))))

private theorem span_diff (a b c e f x z y w : ℕ)
    (le : x ≤ z) (diff : y = w + 2*(z-x)) :
    a*(b*y+c*x+e+f) + a*c*(z-x) = a*(b*w+c*z+e+f) + 2*a*b*(z-x) := by
  calc
    _ = a*(b*w+c*(x+(z-x))+e+f) + 2*a*b*(z-x) := by rw [diff]; ring
    _ = _ := by rw [show x+(z-x) = z by omega]

private theorem span_adjust (g p hi b W e f H HH : ℕ) (gp : g ≤ p) (ph : p ≤ hi)
    (inc : H ≤ HH+108*(b*(hi-p)))
    (less : HH+108*(b*(hi-g)) < 108*(b*W+e+f)) :
    H < 108*(b*(W-(p-g))+e+f) := by
  rw [show hi-g = (hi-p)+(p-g) by omega, Nat.mul_add b] at less
  have w := Nat.mul_le_mul_left b (show W ≤ (W-(p-g))+(p-g) by omega)
  rw [Nat.mul_add] at w
  omega

theorem span_ok (r a lo hi p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ)
    (low : lo ≤ p) (high : p ≤ hi)
    (ok : spanMove r a lo hi t q prices nextCap = true) :
    smallMove r a p t q prices nextCap = true := by
  obtain ⟨b,c,d,u⟩ := prices
  let yL:=108-r-2*lo-3*t-4*q
  let y:=108-r-2*p-3*t-4*q
  let yH:=108-r-2*hi-3*t-4*q
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let H:=a*(b*y+c*p+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  obtain ⟨top,rows⟩ := Bool.and_eq_true_iff.mp ok
  have input : r+2*hi+3*t+4*q ≤ 108 ∧ 2*a ≤ 108 ∧ (q=0 ∨ M < 108*u) :=
    of_decide_eq_true top
  have dl := span_diff a b c (d*t) (u*q) lo p yL y low (by dsimp [yL,y]; omega)
  have dh := span_diff a b c (d*t) (u*q) p hi y yH high (by dsimp [y,yH]; omega)
  have upper : H ≤ M := by
    by_cases slope : a*c ≤ 2*a*b
    · have cmp := Nat.mul_le_mul_right (p-lo) slope
      exact le_trans (show H ≤ HL by omega) (le_max_left _ _)
    · have cmp := Nat.mul_le_mul_right (hi-p) (show 2*a*b ≤ a*c by omega)
      exact le_trans (show H ≤ HH by omega) (le_max_right _ _)
  have inc : H ≤ HH+108*(b*(hi-p)) := by
    have cmp := Nat.mul_le_mul_right (b*(hi-p)) input.2.1
    rw [← Nat.mul_assoc (2*a) b (hi-p)] at cmp
    omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
  · change r+2*p+3*t+4*q ≤ 108 ∧ (q=0 ∨ H < 108*u)
    omega
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows k hk) with skip|all
  · have lt : M < 108*(d*k) := of_decide_eq_true skip
    exact Or.inl (decide_eq_true (lt_of_le_of_lt upper lt))
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro g hg
  have bound := List.mem_range.mp hg
  have ig : g ∈ List.range (min hi (a-k)+1) := List.mem_range.mpr (by omega)
  let W:=width nextCap (t-k+g) (q+k)
  have cert : M < 108*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
      HH+108*(b*(hi-g)) < 108*(b*W+c*g+d*k) :=
    of_decide_eq_true (List.all_eq_true.mp all g ig)
  apply decide_eq_true
  change min (a-k-g) y < W-(p-g) ∨ H < 108*(b*(W-(p-g))+c*g+d*k)
  rcases cert with skip|fits|adj
  · right; omega
  · have yy : y ≤ yL := by dsimp [y,yL]; omega
    left; omega
  · exact Or.inr (span_adjust g p hi b W (c*g) (d*k) H HH (by omega) high inc adj)

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((108*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(108*(e:ℤ)-a*x)+(b:ℤ)*(108*f-a*y)+(c:ℤ)*(108*g-a*p)+(d:ℤ)*(108*k-a*t)+(u:ℤ)*(108*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=108-(a+rest.sum)-2*p-3*t-4*q
  let x:=108-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 108 ∧ (q=0 ∨ bound < 108*u) := of_decide_eq_true ok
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
  have sc : 108*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((108*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 108*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 108*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [108-a,a,0,0,0]) : Wins (a::rest) [108,0,0,0,0] := by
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
  change Wins rest [108-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=108)
    (later : ∀ f : ℕ, f ≤ b*a/108 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [108,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 108-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 108*f ≤ b*a := by
    change score 4 b [108-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((108*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [108-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [108-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [108] [108,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,108,0,0,0] = true)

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
end ToroidalSide108Irreducible

end

section
namespace ToroidalSide108Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,1,2,0),(1,2,3,0),(1,2,1,0),(1,1,9,0),(1,1,10,0),(1,1,11,0),(1,1,8,0),(1,2,2,0),(1,1,1,12),(1,1,1,11),(1,3,0,0),(1,1,1,13),(1,1,1,14),(1,1,1,10),(1,2,9,0),(1,2,10,0),(1,1,1,9),(1,1,1,15),(1,1,1,5),(1,1,12,0),(1,1,1,18),(1,1,1,6),(1,1,1,8),(1,1,1,16),(1,1,1,7),(1,1,1,17),(1,2,8,0),(1,1,1,19),(1,1,2,13),(1,2,1,14),(1,1,2,12),(1,3,7,0),(1,2,1,15),(1,2,1,16),(1,2,11,0),(1,1,2,11),(1,2,7,0),(1,1,2,14),(1,1,13,0),(1,3,2,0),(1,1,1,4),(1,2,1,13),(1,1,7,0),(1,3,8,0),(1,2,2,12),(1,1,1,20),(1,2,1,17),(1,2,2,10),(1,2,2,14),(1,2,1,12),(1,2,2,11),(1,1,2,10),(1,2,2,13),(1,2,6,0),(1,1,1,21),(1,1,1,24),(1,2,12,0),(1,2,2,16),(1,2,1,11),(1,1,1,25),(1,2,1,18),(1,2,2,15),(1,2,3,11),(1,1,1,22),(1,2,1,10),(1,1,2,15),(1,2,3,12),(1,1,1,28),(1,1,2,9),(1,1,1,23),(1,2,1,9),(1,2,3,17),(1,1,2,17),(1,2,3,14),(1,2,3,13),(1,2,3,15),(1,1,1,33),(1,1,1,26),(1,1,1,29),(1,2,1,8),(2,3,20,0),(1,2,2,9),(1,1,2,8),(2,3,18,0),(1,2,1,7),(1,1,1,34),(1,1,1,27),(1,2,3,18),(1,1,2,18),(1,2,2,17),(2,3,24,0),(1,2,1,19),(1,2,3,16),(2,3,16,0),(1,2,1,5),(1,2,1,6),(1,3,2,14),(1,1,14,0),(1,2,5,0),(1,2,1,20),(1,1,1,35),(1,1,1,30),(1,3,2,13),(1,3,5,0),(1,2,3,10),(1,2,2,8),(1,3,2,22),(1,2,1,21),(1,1,2,19),(2,3,17,0),(2,3,22,0),(2,5,14,0),(1,3,2,20),(1,2,2,5),(1,2,2,6),(1,1,1,32),(1,1,1,39),(1,1,1,40),(1,3,2,11),(1,1,2,16),(1,2,3,22),(1,2,3,24),(1,3,2,9),(1,3,2,12),(1,1,0,10),(1,2,3,20),(2,3,14,0),(1,2,13,0),(1,2,3,19),(1,3,2,16),(1,1,0,11),(1,1,5,0),(1,3,2,18),(1,1,1,49),(1,1,1,50),(1,3,2,5),(1,1,1,48),(1,2,2,19),(1,3,2,15),(1,2,1,22),(1,3,2,21),(3,183,61,0),(1,1,15,0),(1,2,3,21),(1,3,2,25),(1,2,14,0),(1,3,2,19),(1,1,0,14),(1,1,1,89),(1,1,1,51),(1,3,3,0),(1,1,1,36),(1,1,1,41),(1,2,1,4),(1,3,3,6),(117,153,1,0),(1,2,2,7),(1,3,2,8),(1,3,3,9),(1,2,1,24),(1630,1736,7040,0),(480,468,1736,0),(287,362,1347,0),(1,1,0,7),(1,3,3,14),(3,4,30,0),(536,708,1652,0),(424,602,1334,0),(567,810,1890,0),(239,392,752,0),(2268,3240,7560,0),(1451,2120,4686,0),(1,1,1,37),(1,3,3,12),(1,3,2,10),(1,1,0,9),(3,4,24,0),(323,509,844,0),(331,500,948,0),(336,499,934,0),(324,486,972,0),(274,360,840,0),(463,651,1519,0),(1605,2094,4944,0),(324,216,1,0),(1,3,6,0),(2,3,0,0),(2,3,15,0),(431,595,1264,0),(112,160,384,0),(77,91,262,0),(119,92,416,0),(699,709,2533,0),(884,1133,2984,0),(141,131,492,0),(88,112,296,0),(2459,2547,9090,0),(1080,1248,3789,0),(563,586,1899,0),(242,285,864,0),(79,76,283,0),(77,95,324,0),(410,749,2330,0),(27,1,99,0),(243,378,972,0),(1,3,2,17),(1,1,1,90),(72,1,396,0),(1,3,2,23),(1,1,1,86),(1,1,1,87),(12,1,72,0),(1,1,1,52),(1,1,1,179),(1,1,1,182),(1,1,1,185),(1,3,2,24),(1,1,1,68),(1,1,1,69),(1,1,1,42),(1,1,1,43),(1,3,2,27),(1,1,1,31),(27,162,45,0),(323,193,232,0),(174,879,293,0),(12463,77868,33269,65406),(3724,34692,34692,32831),(15252,102672,30411,87421),(8888,66528,33264,57641),(3154,30129,28552,26976),(1,2,3,6),(7488,49452,25662,47581),(12337,26499,79497,67161),(7373,26864,53728,46356),(3139,27229,27229,24091),(252,404,1,0),(514,836,1,0),(6,93,30,0),(1,3,2,6),(306,6936,3468,6019),(4608,3072,96,16321),(9984,6912,6528,35329),(20832,13248,13152,72289),(11040,7968,7968,39361),(4608,3744,3360,16993),(3648,19968,11328,29569),(96,6720,6720,6625),(6480,4680,3510,24571),(8910,7560,5940,34921),(1,1,0,5),(9270,27630,11070,55081),(450,10170,3240,9271),(1176,8568,4284,12433),(420,10584,5292,10165),(3900,5850,7488,21529),(1,2,3,7),(1,3,3,8),(1950,12714,8970,20281),(234,5070,4914,4837),(4320,5184,72,23185),(1296,1944,648,7345),(1440,5040,7560,12241),(720,5112,5112,8785),(72,5184,2592,5041),(1188,3498,11088,9901),(66,1056,1848,1585),(66,4092,4092,4027),(174,189,129,0),(73,98,54,0),(39,132,67,0),(2700,3150,90,35101),(5400,6750,90,72631),(1080,1260,90,14401),(5490,6750,9000,72811),(6750,8910,8550,91891),(5310,7200,4320,70741),(2610,4320,2880,37441),(12600,26550,13050,179011),(11790,29880,11070,167041),(11700,33570,26460,183241),(7200,12330,17730,108181),(2430,90,5040,34831),(1,1,1,65),(24,46,185,0),(21,28,101,0),(18,21,78,0),(33,51,141,0),(2141,2281,9130,0),(1112,923,5099,0),(503,633,2714,0),(434,325,1532,0),(154,126,711,0),(209,77,799,0),(456,574,1849,0),(536,541,2469,0),(239,231,1053,0),(4468,5274,3712,0),(3710,5199,3319,0),(3396,6928,3396,0),(1225,5208,2240,0),(42008,57939,89,613834),(95052,126736,89,1386621),(64525,91403,96565,946961),(129406,189748,146138,1924359),(162247,237452,129050,2342036),(167676,258189,164739,2485771),(190816,429514,164650,2854409),(242347,656820,280261,3735420),(7280,8960,70,133001),(117600,147000,147000,2042881),(3927,51,15606,109574),(2434,1954,9165,0),(1620,1569,7357,0),(915,1014,3324,0),(327,307,1318,0),(180,207,840,0),(212,188,876,0),(351,398,576,0),(117,150,113,0),(504,696,534,0),(447,969,447,0),(3872,5808,88,61601),(12144,18832,88,196681),(15576,21824,15576,239361),(31856,49368,33352,508201),(17512,27368,13728,271921),(42240,98472,42152,674961),(16808,47168,25520,279401),(13804,15572,13804,259421),(1,1,1,46),(1,1,1,47),(94,181,673,0),(480,441,1736,0),(209,179,692,0),(633,445,353,0),(1154,839,828,0),(857,575,575,0),(814,631,631,0),(699,870,758,0),(972,1620,648,0),(317,949,319,0),(51,1095,365,0),(138673,93425,90496,542977),(80901,54742,56257,316030),(34744,41511,24543,158369),(42319,178467,74538,313202),(1313,88274,44137,86962),(75012,194110,98700,483631),(5828,74824,41360,98701),(94,19834,20022,19741),(13050,9918,87,60901),(57768,36018,32277,255172),(57594,45066,41760,267961),(1,1,0,6),(86130,85695,56115,426301),(143550,166257,87174,752116),(70209,155295,93177,461623),(18357,94134,41325,169912),(3219,112230,37410,109012),(48880,56880,42960,275521),(16480,26960,27440,107521),(12160,80480,40240,136641),(1040,68800,34400,67761),(16425,23506,16352,107822),(1,2,3,8),(3431,32850,19710,51101),(219,31390,31244,31172),(13200,53988,80982,148765),(1584,14454,14454,26797),(132,24420,12210,24025),(2537,12272,39353,34280),(118,4307,7611,6609),(59,10089,9971,9913),(1320,1485,1293,0),(245,295,233,0),(483,687,644,0),(978,1479,1304,0),(186,333,270,0),(675,1485,945,0),(54,162,81,0),(83,317,123,0),(90,447,213,0),(20700,23552,15088,225585),(14996,19688,21712,176273),(45908,59800,42136,518881),(44068,62744,61732,526609),(34408,64400,51060,431665),(4324,10948,9752,60353),(13524,41860,27692,180321),(14440,20216,76,210369),(13148,17860,76,191825),(16720,25688,19608,245025),(23180,40128,24852,343825),(5472,12844,8588,84513),(2280,3268,5928,35265),(3800,76,10032,59585),(1364,4752,44,38641),(1012,5588,1408,29985),(264,1364,3476,9185),(252,4088,28,15505),(326,369,1304,0),(81,99,255,0),(274,339,928,0),(392,407,1187,0),(96,105,312,0),(443,506,1885,0),(1524,1905,5230,0),(2268,2808,7560,0),(2592,2808,8208,0),(354,606,1421,0),(1274,1451,1247,0),(1706,3412,2142,0),(2976,8104,5065,0),(1833,6438,3219,0),(189371,225589,191009,2301937),(173901,220402,246519,2190553),(97370,133952,85540,1219037),(289835,621075,405769,3960321),(231868,621075,496860,3322957),(23828,34558,74,379917),(16280,24124,74,262923),(79698,135568,82510,1300773),(1,2,2,21),(200,920,40,6886),(51,49,212,0),(30,29,130,0),(16,23,90,0),(40,51,164,0),(436,302,1521,0),(204,138,750,0),(371,267,1548,0),(306,342,222,0),(107,127,92,0),(189,394,252,0),(65,240,120,0),(72,285,111,0),(5400,6300,90,70021),(4320,4860,90,56161),(9450,12150,10800,125551),(2970,4410,9000,42661),(8910,12690,6480,119341),(9450,23040,12060,134731),(1440,2160,72,25201),(3456,4608,4608,57025),(936,1584,1440,15625),(1,2,2,24),(108,54,648,2989),(110,98,444,0),(54,59,294,0),(36,41,151,0),(2567,2106,10999,0),(1430,1341,5655,0),(1039,938,3602,0),(377,365,1930,0),(160,185,693,0),(222,122,759,0),(4458,5073,3263,0),(2226,2680,1602,0),(1358,1786,1198,0),(1780,4808,3115,0),(1187,4262,2131,0),(95052,110894,89,1295307),(61054,79922,89,872557),(48594,72624,89,730513),(40851,52599,50018,571559),(135191,186099,189392,1953106),(183251,261304,170613,2678545),(172749,262372,174974,2499299),(248132,396139,204789,3551101),(277235,633680,388129,4261321),(120150,331347,168210,1851646),(142400,252671,332059,2208447),(80812,68708,182984,1224285),(50820,56840,55720,883121),(31220,41300,46830,553281),(19600,29400,29400,348461),(408,700,3520,0),(1092,1060,4200,0),(89,103,754,0),(256,247,880,0),(969,1032,726,0),(283,385,107,0),(18832,24112,88,283361),(23232,32912,88,363441),(33176,47608,28600,509081),(19008,30448,35552,307121),(10676,11900,12648,201281),(544,508,2089,0),(49,81,1,0),(276,321,1,0),(162,108,1,0),(108,153,94,0),(81,324,108,0),(3,177,59,0),(22200,14800,14200,100001),(26400,16900,16200,118001),(36900,25300,24600,166601),(46600,37100,35700,222001),(82300,95600,66500,437201),(12200,18300,10700,69801),(2800,18400,7000,29601),(200,13100,6700,13001),(9384,6072,92,45265),(20884,13984,13892,101201),(16836,20424,18124,99361),(31280,41492,41768,195593),(19412,36340,25116,132113),(1748,21712,10212,30545),(92,13156,13156,13065),(10584,7056,84,56449),(5628,3780,1848,30073),(8148,6468,6384,45193),(25452,28812,12684,157249),(26460,37044,17640,174049),(3864,28812,10752,49897),(84,10332,3444,9913),(12464,14896,6384,85729),(8664,11932,2736,62625),(9424,14440,8816,70225),(1,3,3,11),(4484,18164,14744,50009),(608,4560,2812,8817),(152,10032,5092,9881),(6936,7752,68,53041),(3264,4352,4284,25977),(3876,13260,16388,45289),(68,3740,3740,6121),(1224,20196,11492,30737),(68,9044,9044,8977),(1140,7020,11100,19921),(240,3420,3600,6721),(60,7620,3840,7561),(156,572,52,2169),(260,2444,7332,6553),(52,1872,3588,3537),(52,6604,6604,6553),(330,435,462,0),(302,422,422,0),(1035,1563,1449,0),(627,1450,1272,0),(190,689,373,0),(336,1852,586,0),(44180,39762,94,387563),(75106,83942,79524,708009),(89676,102930,98136,850795),(72192,86762,90146,706693),(131412,161116,125114,1257439),(55836,67962,55836,540877),(90804,122764,115338,901461),(84318,138368,112800,875799),(79336,146170,121636,848163),(46342,114210,104716,549431),(16000,19200,80,182561),(32000,41600,80,378001),(21520,28160,15120,248641),(41120,59280,40080,494481),(11680,17520,11360,138881),(15600,30000,26000,199921),(8646,66,27786,137677),(104,1820,5252,5461),(884,7592,7592,24025),(473,526,1419,0),(134,166,402,0),(248,350,749,0),(452,678,1462,0),(424,650,1470,0),(167,334,573,0),(117,162,354,0),(163,196,489,0),(155,320,523,0),(1221,1731,4626,0),(802,974,902,0),(405,455,507,0),(1001,1331,1214,0),(143,241,193,0),(268,592,463,0),(291,796,502,0),(247,907,386,0),(179,957,343,0),(47523,54405,40734,483136),(48546,60729,33573,510106),(51150,62217,51150,528241),(71889,92814,64821,759346),(59892,82305,73935,641701),(40362,72354,71517,473836),(68448,149079,114204,819796),(8736,11700,78,112711),(3744,5148,78,49141),(16146,25428,19188,217621),(14664,25662,12870,198121),(23868,50466,36972,329941),(1632,5280,48,38971),(624,4992,13728,21841),(192,2160,2160,6241),(360,396,1188,0),(567,627,1657,0),(232,266,686,0),(212,272,680,0),(201,227,719,0),(213,255,720,0),(122,159,416,0),(295,360,878,0),(115,127,370,0),(796,995,2558,0),(1274,1638,4366,0),(1638,2076,5061,0),(740,1036,2428,0),(201,292,702,0),(719,835,963,0),(201,254,300,0),(487,692,663,0),(330,497,440,0),(297,605,451,0),(396,918,630,0),(406,1466,576,0),(20700,23644,5060,225585),(32292,37812,18492,352177),(35512,46368,33028,408481),(47564,61824,42780,534337),(46644,72680,61456,554945),(47472,88044,76636,592481),(34592,77740,51888,437553),(9196,14060,76,135281),(5472,8056,76,80257),(8132,13300,6460,119473),(15200,26144,14212,221921),(4484,3724,12160,69009),(264,1144,44,7649),(396,4224,11880,17425),(181,218,707,0),(72,87,259,0),(112,145,413,0),(24,34,89,0),(42,83,168,0),(4483,5203,4198,0),(3810,5715,4545,0),(1665,2667,2726,0),(1476,5022,2760,0),(170807,209118,243425,2099280),(188552,258622,131859,2332877),(41736,62752,74,666741),(2850,7068,22344,69803),(921,1120,3446,0),(731,731,2873,0),(426,497,2110,0),(52,54,190,0),(129,129,500,0),(48,56,229,0),(1293,1876,5164,0),(1079,1521,5652,0),(1188,1008,4455,0),(608,600,2108,0),(179,292,830,0),(385,267,1449,0),(195,219,145,0),(150,303,210,0),(4950,5400,90,61921),(2160,2340,90,27361),(1800,2250,90,24031),(3510,4500,7650,46621),(10350,14310,14310,140221),(10530,14760,10620,139501),(12870,20250,15120,174601),(15750,33300,22050,223021),(6750,15660,11700,97201),(5220,8550,11790,74881),(1440,2304,72,25201),(2520,3312,3744,41689),(792,1224,1224,13033),(216,216,972,5113),(96,96,414,0),(83,87,298,0),(2154,1998,8904,0),(601,932,2484,0),(959,631,3372,0),(238,292,1054,0),(360,357,1337,0),(236,179,773,0),(2846,3170,3040,0),(4399,5072,3720,0),(3422,4145,2797,0),(2505,4455,4122,0),(95052,110894,89,1291925),(95052,118815,89,1334200),(95052,126736,89,1373093),(76896,105732,147028,1102533),(183251,270916,252671,2683618),(86953,128160,106533,1246268),(77252,131364,100392,1136353),(65593,85440,157085,999382),(55447,89,126736,843810),(63700,73500,68600,1111881),(34160,38640,42280,595841),(427,780,3801,0),(1323,1431,6192,0),(362,512,1547,0),(392,367,1460,0),(366,437,509,0),(597,728,369,0),(16896,20592,88,246841),(8976,11264,88,133761),(23232,32912,88,361241),(28688,42064,48576,441761),(30096,49808,24024,463761),(19712,17864,47608,317241),(9248,10404,68,174421),(15028,17340,16184,283561),(14484,17408,15640,273361),(1,1,2,20),(31,47,267,0),(81,86,310,0),(91,59,54,0),(219,157,146,0),(242,163,162,0),(327,269,218,0),(408,444,306,0),(273,637,236,0),(73,328,110,0),(5940,3762,99,29899),(8217,4950,4950,40987),(15840,12771,9009,86824),(2574,3465,2772,16633),(31185,44352,35640,207901),(19899,33858,19602,135136),(2079,16731,7029,27820),(99,12474,6237,12376),(8100,5400,90,45631),(8730,5850,5940,48691),(8010,6120,5760,46621),(16110,19440,14400,107911),(18270,23670,14400,125461),(18000,29250,23400,135991),(15480,36540,25920,133201),(6480,31860,15930,73171),(270,7200,4500,10441),(5832,4374,81,37747),(2106,1782,1701,14176),(1,1,0,8),(2835,3645,5751,22519),(1377,2187,4374,12232),(7371,9639,5184,55972),(12555,16848,5589,95986),(10935,17496,7290,87076),(5427,23490,14094,65044),(1458,12231,5184,23005),(81,14580,4860,14500),(1440,2016,72,12889),(2880,3816,3672,25129),(5616,8352,4104,49681),(648,3168,2448,9145),(288,4464,1944,7201),(72,8928,4464,8857),(1323,5355,6993,20098),(189,2394,2394,5482),(189,4158,3150,6679),(63,63,3906,3898),(702,2808,702,11116),(216,2484,3726,6805),(54,2052,2052,3889),(108,6804,3402,6697),(450,2340,45,9271),(45,675,2160,1981),(45,2700,5400,5356),(45,2925,2925,2881),(152,154,225,0),(21,27,39,0),(111,168,174,0),(60,147,116,0),(74,236,146,0),(41,206,82,0),(9792,13824,14976,84673),(5184,7392,9792,45697),(7392,11328,11904,65089),(2976,12192,5184,28225),(6132,7812,10500,58045),(8988,11508,16212,86353),(5292,11508,10584,56869),(7812,21336,14280,83581),(3528,84,5880,34441),(3888,4752,72,42049),(1296,1728,72,14473),(3024,4536,3024,34273),(2016,3528,4608,24049),(2160,2160,5184,25561),(240,240,540,3133),(115,110,255,0),(53,61,136,0),(126,162,306,0),(135,189,360,0),(135,216,360,0),(84,147,222,0),(334,346,832,0),(116,142,299,0),(478,565,1217,0),(145,219,408,0),(168,230,448,0),(100,125,221,0),(271,370,709,0),(916,1242,2387,0),(2536,3514,5756,0),(427,513,709,0),(2335,2750,3767,0),(539,779,943,0),(1045,1714,1957,0),(285,933,570,0),(488,2716,976,0),(213655,243865,240730,1861146),(103455,139460,193420,974416),(111340,172045,194845,1083096),(23750,35625,45410,230946),(199880,427025,353115,2029106),(86674,102910,79950,886913),(77572,105616,43788,827217),(57482,80032,117752,621479),(43214,60680,57892,462645),(60844,145714,121688,727013),(17250,24495,69,219766),(2408,2408,8288,37142),(394,390,964,0),(531,576,1416,0),(345,483,1032,0),(56,70,147,0),(225,265,605,0),(185,253,555,0),(240,355,704,0),(832,1248,2578,0),(480,840,1666,0),(275,550,897,0),(67,1,219,0),(1,1,6,0),(648,756,1728,0),(186,217,523,0),(141,171,392,0),(872,1183,2502,0),(1473,1563,1959,0),(230,290,368,0),(534,846,935,0),(1092,1832,1832,0),(438,1079,714,0),(790,2702,1280,0),(46436,53204,60912,442177),(76234,88830,78020,723143),(52734,64296,87420,523111),(104340,144572,139496,1047537),(77644,99546,115714,767229),(15792,23876,22560,160553),(8084,28482,17860,95411),(32000,38400,80,364001),(32000,41600,80,376321),(25440,33920,17920,294001),(26160,39520,41760,319201),(54400,86400,92800,665281),(34480,74640,68960,447441),(8640,16640,18720,108641),(19200,80,41600,239121),(988,988,5408,18215),(363,423,972,0),(480,555,1420,0),(286,441,862,0),(762,954,2193,0),(494,741,1489,0),(446,557,1446,0),(310,310,879,0),(552,612,1612,0),(224,321,698,0),(326,361,978,0),(175,212,605,0),(325,455,978,0),(121,150,390,0),(756,864,2268,0),(2030,2610,6634,0),(575,928,1903,0),(273,364,894,0),(180,195,210,0),(840,980,1204,0),(432,630,717,0),(188,312,332,0),(21,46,41,0),(272,748,392,0),(201,736,402,0),(47802,56637,41478,489646),(40827,47802,35247,422221),(95139,126852,135501,1022071),(81096,121644,128247,900241),(72075,123969,121086,823981),(1872,2418,78,23791),(8112,12792,78,109981),(14742,21216,14742,190711),(26052,39936,20748,343981),(3744,6786,8346,52261),(8736,17862,16926,122851),(10998,8892,25662,149761),(819,2457,5733,16381),(126,1575,3087,4726),(63,63,441,1321),(528,528,4416,11776),(568,575,1638,0),(293,352,1016,0),(696,1000,2297,0),(468,479,1429,0),(36,60,144,0),(144,324,540,0),(330,365,990,0),(113,132,377,0),(519,746,1750,0),(46,58,162,0),(102,165,398,0),(633,633,820,0),(252,326,343,0),(385,500,623,0),(327,510,665,0),(173,380,284,0),(142,556,219,0),(14904,16836,3772,161553),(43516,49772,32016,472881),(30912,40664,33396,356225),(57132,78384,71576,657985),(26312,41032,40020,314273),(6612,9804,76,95761),(4332,7676,5548,64753),(540,2400,6120,13681),(240,360,2040,5569),(308,308,3872,8465),(298,381,1192,0),(69,92,262,0),(109,150,436,0),(88,132,335,0),(108,192,395,0),(3130,4285,4270,0),(42497,56602,91,529075),(110201,132496,133770,1322686),(167713,205387,255801,2057511),(211757,273000,236600,2571115),(281554,438893,422331,3610699),(54760,87616,74,875569),(7104,11470,74,114479),(21904,29674,36038,332113),(6213,16245,36309,139537),(2622,2622,22743,62051),(342,57,7182,12649),(920,40,17280,31978),(2428,2334,8500,0),(1944,1944,7668,0),(1296,1495,4040,0),(887,928,2938,0),(110,108,390,0),(2224,2138,8691,0),(671,415,2400,0),(273,354,1344,0),(252,157,843,0),(46,53,45,0),(174,208,208,0),(110,165,168,0),(78,200,156,0),(4950,5850,90,63271),(5400,6750,90,71011),(6930,9180,9450,91351),(9270,12150,13590,123301),(9900,13590,9810,129601),(2970,6750,5400,43201),(108,108,864,2557),(108,108,1404,3169),(216,54,864,5113),(28,48,208,0),(98,88,344,0),(31,41,162,0),(408,742,3091,0),(1000,844,3844,0),(852,948,2985,0),(392,375,1436,0),(212,209,752,0),(1423,1585,1520,0),(4571,5201,2479,0),(1862,3060,3633,0),(4320,7020,6912,0),(95052,118815,89,1313908),(47526,63368,89,676401),(183251,253383,204433,2585540),(159221,234604,147918,2245649),(79121,82236,181293,1183701),(28560,29540,70,490771),(50820,56840,60620,883121),(3927,16575,31773,113431),(902,1010,4145,0),(936,936,4212,0),(934,1267,4168,0),(72,240,408,0),(110,119,436,0),(101,115,1,0),(720,454,316,0),(216,144,144,0),(1109,788,715,0),(879,647,525,0),(1479,1015,986,0),(882,714,573,0),(611,627,402,0),(259,386,254,0),(418,1107,418,0),(149,1059,353,0),(6,397,132,0),(41160,28126,26068,236671),(22932,26754,21364,155821),(57722,80458,45864,415031),(74774,128968,85456,586531),(81928,192766,101724,703641),(58016,196196,84084,555661),(4606,40572,21560,74481),(294,61544,30772,61251),(34848,23232,88,224401),(34848,23232,23232,220441),(15488,11616,11616,102081),(112288,100672,81312,779681),(17688,20680,22264,136841),(91432,116864,89936,723801),(111760,175384,82632,917401),(13200,69344,35464,170281),(4752,105248,52624,153121),(24336,21294,78,191101),(27456,30888,11934,235171),(19032,21138,2652,163801),(13104,17238,15912,117781),(13806,17940,7566,122461),(58500,92508,27378,540931),(4758,9672,2730,46801),(6318,23712,24024,88531),(2106,10998,7020,31591),(2262,25116,11856,47971),(78,37986,12636,37831),(2244,13124,13124,43521),(11764,78608,58956,224061),(1564,22304,11152,41481),(204,40528,20332,40461),(4002,16066,1972,65651),(174,2204,5568,7831),(464,7946,6554,18271),(1160,51156,34104,84101),(288,1248,48,6121),(2208,12528,2208,50021),(816,13632,20448,40081),(144,13488,13488,26881),(192,15072,7536,14881),(1178,9918,38,39611),(266,10336,31236,30971),(114,11514,23104,22991),(152,38,11628,11621),(756,540,1,0),(524,389,636,0),(1032,1257,2064,0),(1698,2613,3396,0),(864,1512,1836,0),(281,1478,442,0),(117176,143657,219123,887745),(77891,89919,170623,592186),(165579,191381,331158,1264396),(126682,167034,250551,996579),(15480,21672,44548,137171),(55384,75680,125818,490975),(103544,147920,221880,928973),(13650,14175,75,127051),(22500,28125,45000,219451),(24600,35625,54975,249151),(16875,2625,34350,169126),(4352,192,192,43583),(554,570,1383,0),(743,900,1693,0),(163,214,428,0),(2,3,13,0),(1,3,9,0),(2,5,16,0),(54,63,135,0),(65,79,158,0),(80,118,219,0),(91,138,258,0),(1490,1788,3806,0),(479,628,1259,0),(3,4,36,0),(396,492,708,0),(331,381,874,0),(486,585,1299,0),(492,718,1343,0),(523,773,1390,0),(252,324,672,0),(515,658,1158,0),(163,211,364,0),(225,300,625,0),(457,635,1177,0),(1881,2424,4557,0),(1075,1369,2705,0),(1376,1873,3784,0),(169,169,275,0),(77,110,144,0),(80,105,156,0),(63,138,126,0),(8352,10560,17952,71425),(9312,11904,17280,79201),(4608,6912,9216,41185),(1932,2604,5124,18733),(2184,3444,6300,22681),(7728,12180,17808,79129),(1428,2352,2436,14113),(3024,2436,4872,28981),(3456,4320,72,37873),(3024,4536,4752,34561),(2160,72,5184,25561),(38,56,136,0),(69,99,180,0),(55,73,167,0),(42,67,126,0),(270,360,837,0),(1210,1605,3349,0),(120,168,270,0),(183,244,566,0),(216,270,594,0),(142,174,426,0),(422,794,1372,0),(216,288,612,0),(87,115,259,0),(290,520,986,0),(750,1000,2197,0),(2136,2468,3785,0),(1747,2532,3376,0),(1393,2191,2744,0),(560,1093,1292,0),(921,2915,1719,0),(129580,161975,196080,1170781),(35910,46170,79135,337156),(150005,204630,300010,1423956),(33250,49875,69065,324806),(20500,29848,57892,224927),(20418,27634,92906,227059),(94792,135464,203770,1037219),(94136,161376,235340,1088387),(40344,82,73964,440259),(697,750,1973,0),(315,398,865,0),(475,662,1425,0),(132,216,396,0),(685,796,1934,0),(317,455,1073,0),(221,355,703,0),(282,453,940,0),(379,448,1137,0),(263,320,823,0),(194,282,614,0),(326,415,978,0),(94,122,320,0),(161,290,545,0),(45,76,160,0),(603,723,1809,0),(1695,2280,5609,0),(1234,1905,4093,0),(440,505,754,0),(157,213,278,0),(862,1185,1580,0),(138,207,276,0),(66270,75106,79524,626417),(20304,25380,47752,203981),(35344,48598,70688,362559),(62510,83848,108664,630365),(16638,27166,33276,177661),(16000,19200,80,181441),(32000,41600,80,374641),(12080,20320,53840,155681),(9120,15200,30400,117041),(14080,27040,35200,182001),(8480,80,17760,104721),(525,604,1543,0),(257,332,835,0),(248,344,785,0),(270,432,864,0),(510,832,1632,0),(123,297,474,0),(180,216,576,0),(503,646,1472,0),(560,732,1708,0),(271,386,858,0),(28,48,96,0),(309,403,918,0),(342,414,1050,0),(151,225,525,0),(264,396,909,0),(78,153,305,0),(50,39,172,0),(1044,1188,1728,0),(602,686,905,0),(90,231,225,0),(168,591,261,0),(46314,61752,65193,496621),(33201,42222,77376,365491),(45942,64821,76539,502201),(8112,11076,78,104131),(7800,12480,78,105301),(16302,24726,40482,216841),(13104,22932,39234,183301),(76,106,296,0),(492,640,1604,0),(479,614,1609,0),(520,613,1720,0),(178,225,570,0),(134,309,513,0),(355,389,1285,0),(1120,874,4156,0),(61,48,226,0),(324,351,567,0),(62,81,103,0),(520,654,893,0),(88,141,170,0),(592,897,1155,0),(184,338,383,0),(104,245,251,0),(18032,20976,5980,196881),(50600,63940,61548,570769),(49036,66516,98072,579233),(14904,32568,32752,192097),(5852,8436,76,83601),(1320,1320,5580,24017),(840,840,4200,16353),(193,278,825,0),(45,57,187,0),(123,170,492,0),(297,405,1134,0),(21,1,75,0),(606,733,3047,0),(213,336,956,0),(648,752,2650,0),(158,183,590,0),(116,108,384,0),(67,54,242,0),(1092,1826,4799,0),(2110,1856,8332,0),(952,764,3432,0),(152,323,605,0),(251,275,930,0),(149,137,533,0),(1484,1952,2905,0),(165,429,396,0),(19747,26754,91,245974),(65065,81809,68432,785877),(189371,243698,271271,2340612),(190099,246519,260169,2318954),(54760,87616,74,868021),(570,1425,4104,12615),(114,5301,5244,6784),(2052,2342,7571,0),(2036,1734,6962,0),(1109,918,4054,0),(682,854,2620,0),(96,120,411,0),(72,72,304,0),(58,50,210,0),(1162,1680,4818,0),(1402,1450,5640,0),(413,380,1652,0),(346,366,1615,0),(340,289,1207,0),(52,60,80,0),(56,73,98,0),(4050,4410,90,50491),(3330,4590,90,44821),(10350,13320,11790,134281),(864,1296,2376,14905),(1008,1440,2160,17065),(216,216,1620,5149),(22,36,94,0),(793,1507,4072,0),(966,905,4070,0),(62,236,314,0),(134,152,538,0),(83215,99146,89,1131280),(95052,126736,89,1346037),(68708,96565,121574,977399),(25721,89,57316,382167),(29400,34300,70,513381),(11620,12320,15260,200831),(10220,13160,20510,183541),(619,1072,2710,0),(413,590,1711,0),(728,512,416,0),(2267,1518,1508,0),(3576,2491,2277,0),(1505,1739,1138,0),(3088,4637,3088,0),(2019,4872,2436,0),(1932,6087,2415,0),(148,1473,491,0),(9,885,295,0),(24541,16296,97,154716),(85845,54999,59461,538836),(190799,127361,109513,1215314),(107864,76921,76339,691417),(65863,56454,56454,451342),(365981,397603,215825,2677104),(324659,427091,163930,2536260),(56454,75272,56454,446007),(264907,359676,164221,2056110),(91665,163445,122511,814122),(246380,615950,347163,2396483),(36763,157043,85845,438538),(19885,180711,80898,329704),(679,134054,67027,133376),(12900,10320,86,99331),(44376,33282,33282,329209),(118336,103544,103544,925189),(171914,193844,141728,1468193),(183008,245100,114380,1653609),(104576,137256,111886,930865),(228760,324908,198316,2083093),(158240,279328,146544,1524953),(109564,247680,198144,1187231),(42570,180600,106124,575169),(16168,140868,70434,303667),(2494,66650,38958,104061),(10125,11250,75,99826),(36375,40875,75,364651),(32850,42450,2175,337426),(21525,33150,19275,231826),(5475,23850,20175,89926),(36525,238500,143100,678976),(9975,119250,46275,228526),(2850,149700,49425,146851),(6400,23296,19776,109242),(7232,52288,52288,180225),(7232,58496,47488,168257),(6528,84224,41024,161921),(64,15232,7424,14785),(7420,30952,11024,156377),(7155,31535,37948,156938),(3180,27825,39220,104941),(636,8215,8374,22738),(1484,57399,38266,92698),(3738,23604,42,117932),(2898,24528,2898,98044),(1344,52500,78750,156157),(42,7224,7224,13861),(756,58044,29022,57289),(775,17422,31,69664),(155,19561,58807,58653),(279,279,21173,21165),(31,31,2418,2410),(864,648,1,0),(188,157,344,0),(521,450,900,0),(961,1108,2001,0),(1713,2284,3619,0),(1400,1960,2836,0),(1455,2328,3347,0),(599,1562,878,0),(1,1,2,7),(50052,55290,134927,375585),(131726,169362,310497,1034991),(84099,120959,231539,694618),(45008,68288,110968,375585),(61789,97873,149283,524965),(84681,150544,131726,660474),(6966,9288,24854,63383),(22188,29584,59168,199607),(22500,28125,22500,217801),(470,668,1405,0),(511,715,1328,0),(27,36,63,0),(75,98,216,0),(37,51,102,0),(27,44,79,0),(78,119,217,0),(63,84,162,0),(575,850,1246,0),(176,252,578,0),(960,1318,2579,0),(573,782,1117,0),(221,289,636,0),(84,117,240,0),(643,788,1803,0),(162,216,432,0),(280,380,800,0),(291,366,898,0),(115,149,343,0),(531,762,1597,0),(120,179,357,0),(55,72,145,0),(417,619,1330,0),(1791,2388,5420,0),(46,61,132,0),(150,200,347,0),(87,126,191,0),(68,119,165,0),(39,81,68,0),(28,1,46,0),(7488,9984,18720,64897),(6336,8928,15936,56449),(4608,7200,11232,42337),(1920,3168,5664,18625),(1344,96,1920,11233),(588,840,4368,6217),(3612,4536,10920,35533),(2016,3024,11088,22177),(840,1680,3108,9577),(504,84,840,4873),(864,1152,72,9649),(36,45,90,0),(54,72,162,0),(72,95,199,0),(83,113,249,0),(28,42,82,0),(227,315,718,0),(269,364,771,0),(15552,25920,182737,0),(384,582,600,0),(324,432,972,0),(476,602,1472,0),(972,1458,3078,0),(726,988,2178,0),(174,261,519,0),(141,172,397,0),(612,792,1956,0),(268,370,838,0),(158,235,318,0),(162,216,486,0),(401,538,1266,0),(273,460,857,0),(1860,2384,6092,0),(764,883,1761,0),(141,188,349,0),(1684,2526,3548,0),(891,1620,2160,0),(1246,2252,3042,0),(586,1172,1275,0),(301,846,421,0),(88920,112670,136325,803986),(44555,57285,137940,423606),(46835,70395,117135,468066),(40918,58302,153094,453051),(23534,33620,80688,265435),(42886,61664,147272,488229),(3036,69,2070,35881),(653,779,2021,0),(908,1355,3049,0),(307,505,1034,0),(341,416,1023,0),(867,1200,2817,0),(235,317,746,0),(400,506,1186,0),(141,188,418,0),(209,206,627,0),(404,483,1212,0),(415,554,1332,0),(565,739,1723,0),(136,190,442,0),(54,48,173,0),(330,419,990,0),(201,367,769,0),(179,263,610,0),(308,454,1066,0),(59,99,209,0),(26,33,108,0),(16,26,60,0),(51,53,175,0),(323,409,1277,0),(277,193,906,0),(408,556,910,0),(432,714,1008,0),(713,1019,1427,0),(670,1072,1504,0),(648,1134,1512,0),(202,501,404,0),(28576,29422,94,261885),(32712,40890,60442,317157),(36190,46718,63544,357953),(44744,53486,81216,435597),(17860,28952,44650,195427),(32000,38400,80,361761),(32000,41600,80,372961),(24320,32960,85440,291201),(20800,33760,75360,266561),(282,350,933,0),(218,277,760,0),(564,752,1909,0),(164,240,574,0),(176,222,580,0),(417,576,1357,0),(243,282,711,0),(385,546,1478,0),(436,440,1304,0),(416,590,1510,0),(137,190,482,0),(531,762,1766,0),(405,513,1458,0),(1052,717,3670,0),(61,55,216,0),(423,488,683,0),(466,546,916,0),(450,628,1011,0),(208,309,443,0),(143,257,335,0),(558,987,1302,0),(342,684,504,0),(25668,30132,40176,262261),(10881,13764,23529,117181),(23064,40362,60543,276676),(1482,2106,78,19111),(7488,12168,78,100621),(6552,10374,30576,90091),(3432,702,4134,41731),(1,3,3,17),(402,536,1345,0),(198,291,676,0),(82,107,290,0),(305,370,1076,0),(72,48,250,0),(131,183,461,0),(91,113,327,0),(33,50,132,0),(98,169,399,0),(468,676,2800,0),(956,1120,3353,0),(662,633,2534,0),(22,36,156,0),(44,70,196,0),(905,1549,3765,0),(533,1017,2448,0),(345,483,1351,0),(151,250,676,0),(219,247,297,0),(365,460,807,0),(423,564,987,0),(265,418,540,0),(295,482,705,0),(100,228,215,0),(50,115,100,0),(19044,23276,92,208657),(14352,16100,92,154929),(17572,20608,20148,191729),(23184,30544,31556,265329),(4416,5704,9568,50785),(21988,31924,46092,262385),(14076,24472,38088,181057),(21712,27876,35696,249505),(11960,92,19688,137633),(7220,10108,76,100929),(8740,13604,76,126161),(11172,18620,35568,165073),(420,60,1680,7953),(155,186,570,0),(135,180,537,0),(71,91,284,0),(66,105,285,0),(39,1,176,0),(1446,2511,6309,0),(1035,1242,3987,0),(324,281,1391,0),(60,108,276,0),(59,75,243,0),(1107,1467,4728,0),(973,1192,3820,0),(111,171,520,0),(3240,3888,4536,0),(1857,2757,4576,0),(553,802,1302,0),(1605,2656,3578,0),(41678,50505,91,499682),(181090,225589,273728,2189006),(199836,241787,371462,2476748),(171,4104,57,6835),(1586,1984,6207,0),(1237,1400,4544,0),(961,1161,4275,0),(47,72,212,0),(1274,2126,5588,0),(750,1125,3042,0),(376,545,1692,0),(135,189,594,0),(78,136,252,0),(3780,3960,90,46621),(6660,7920,11700,87301),(1728,2016,72,27433),(864,1152,2880,14905),(54,702,54,1603),(52,62,217,0),(70,94,318,0),(30,45,132,0),(504,684,2268,0),(2098,2618,4722,0),(4200,4900,70,73151),(816,7650,51,22307),(1322,1630,6058,0),(1023,1229,5223,0),(12,9,1,0),(45,32,31,0),(108,72,72,0),(218,154,141,0),(198,162,117,0),(99,82,82,0),(207,234,129,0),(162,216,108,0),(118,202,129,0),(35,90,45,0),(106,417,150,0),(25,207,69,0),(6912,4608,96,48385),(15456,10560,7968,109345),(7392,5568,3168,53761),(7776,6432,5856,57793),(22080,24576,17568,183073),(12096,15360,7296,104737),(20928,27072,12288,177697),(35904,52608,16320,317377),(14976,23232,9504,133057),(20160,42336,31680,209665),(8064,39648,16992,105217),(1728,19008,7392,32353),(96,12096,6048,12001),(2688,2352,84,23857),(9408,8232,8232,82153),(7476,8484,6888,71989),(8484,10416,12180,86017),(3780,5292,2772,39565),(12348,16464,8232,122893),(10080,13944,11340,104413),(6048,9744,6216,64177),(6552,29232,19488,100633),(2184,17388,10248,42841),(336,9744,6720,15457),(1512,4824,1296,22009),(3960,20232,15552,76969),(504,3600,2160,10297),(1872,21960,8784,42049),(72,3528,1152,3385),(1140,5220,1320,22861),(120,960,1020,3601),(300,2880,2160,8341),(60,2040,1020,3121),(60,7440,3720,7381),(192,672,48,4513),(1104,5184,3216,28393),(432,2688,1584,12001),(864,8208,11136,32545),(48,816,816,2305),(96,5136,4032,8977),(36,360,36,1729),(36,468,180,1813),(36,2196,3276,6517),(36,2340,2340,4609),(36,36,1116,2209),(24,696,24,2761),(24,24,1536,1525),(24,24,1560,1549),(24,24,1584,1573),(54,63,144,0),(52,66,147,0),(90,135,225,0),(104,178,258,0),(68,126,180,0),(1344,1536,96,10561),(9216,11520,16128,76033),(4320,5760,12672,37729),(480,672,2688,4609),(5568,8352,17760,51553),(7104,11424,21696,67009),(3360,5184,7968,30625),(6048,10080,15840,57025),(1764,2352,84,16801),(2184,3276,9492,22261),(2772,4452,11340,28813),(4368,5964,14532,44269),(1596,84,2604,15457),(3,4,1,0),(27,36,72,0),(59,87,194,0),(61,74,179,0),(15,20,47,0),(44,72,162,0),(28,38,93,0),(25947,60543,179956,0),(689,851,1877,0),(869,1303,2719,0),(400,563,1216,0),(369,481,1101,0),(422,581,1242,0),(712,946,2136,0),(519,788,1669,0),(54,1,216,0),(150,221,465,0),(176,236,548,0),(388,480,1188,0),(410,601,1279,0),(201,285,637,0),(576,648,1836,0),(329,450,1079,0),(161,255,507,0),(39,49,131,0),(28,40,91,0),(625,617,1841,0),(259,347,885,0),(756,648,1,0),(358,327,654,0),(1084,1564,3288,0),(1090,1534,2947,0),(43320,51395,95,376676),(72200,90250,95,647141),(42655,52060,133095,389026),(39330,48830,117990,368031),(64790,97185,203205,650846),(40375,60230,99275,396436),(15416,23616,82,168429),(24764,37146,108158,278227),(46904,56006,154488,499955),(38868,58302,135382,443457),(8487,5658,6141,101362),(648,864,1,0),(568,684,1816,0),(1179,1572,3847,0),(1251,1740,4038,0),(633,1022,2137,0),(216,1,756,0),(410,506,1254,0),(702,972,2376,0),(249,376,782,0),(357,476,1145,0),(251,314,782,0),(281,401,923,0),(144,144,480,0),(194,264,624,0),(406,522,1276,0),(93,131,356,0),(270,405,945,0),(529,578,1925,0),(898,1163,3063,0),(628,827,2298,0),(9,15,42,0),(64,91,236,0),(44,66,158,0),(997,1125,4482,0),(1232,1796,4411,0),(475,491,1827,0),(212,332,795,0),(383,489,683,0),(409,537,1090,0),(207,336,552,0),(362,590,826,0),(477,1026,1431,0),(17672,22090,94,169765),(35344,44180,94,343477),(29046,38634,59126,286889),(32336,41830,68996,320447),(26508,35344,79524,273729),(62792,93530,185744,675767),(35814,50478,87326,375719),(12032,21150,30080,132259),(9600,12800,80,110881),(11680,17520,51520,143921),(11280,15920,42880,137201),(7040,11360,29360,90721),(282,470,1063,0),(486,681,1683,0),(241,341,820,0),(470,705,1632,0),(252,324,1,0),(360,504,1224,0),(420,579,1456,0),(477,591,1437,0),(205,293,703,0),(112,208,384,0),(239,332,877,0),(284,403,984,0),(193,259,665,0),(131,195,459,0),(801,1106,3644,0),(1176,1651,4478,0),(648,946,2300,0),(56,66,262,0),(58,58,215,0),(2122,2840,8496,0),(858,1022,3432,0),(513,702,2079,0),(89,114,353,0),(454,536,687,0),(438,513,1072,0),(476,676,1260,0),(453,736,1182,0),(123,215,285,0),(504,936,1296,0),(720,864,1008,0),(23064,28830,93,239011),(10230,15252,42408,117181),(40734,51801,107136,443611),(36270,54591,101649,418036),(17484,26226,38967,197161),(16368,28644,42966,194371),(7488,10452,78,95551),(7176,11856,78,95941),(13884,20826,62010,186811),(6552,8502,24336,85801),(5772,8658,22152,79561),(6084,10140,18252,83851),(274,337,930,0),(167,208,606,0),(110,154,426,0),(193,264,751,0),(76,148,300,0),(155,259,598,0),(270,436,1225,0),(219,314,847,0),(49,98,212,0),(1570,1974,6280,0),(1137,1378,4548,0),(267,493,1150,0),(100,122,370,0),(57,73,228,0),(1614,2118,6456,0),(663,924,2652,0),(152,227,735,0),(601,722,905,0),(177,248,472,0),(281,436,830,0),(360,572,858,0),(2576,3496,92,29441),(19320,26956,40756,225953),(29624,37260,75440,344817),(24472,33304,66056,295137),(22724,33304,57592,278209),(5612,8464,13432,68817),(12328,92,20424,142785),(7220,10108,76,100321),(6840,8056,76,93025),(4788,6536,18696,69009),(1900,3116,5548,28273),(147,205,597,0),(114,151,512,0),(88,117,359,0),(1347,1434,5430,0),(409,529,1914,0),(63,75,275,0),(17,17,75,0),(987,1134,4352,0),(432,432,1944,0),(125,134,520,0),(2218,2789,3931,0),(863,1341,3188,0),(2268,3240,6048,0),(1792,3072,3902,0),(38584,49504,91,457913),(66248,82810,91,788971),(91091,115934,91,1103012),(112294,146965,260897,1370643),(82810,115934,248430,1067431),(84084,138502,280189,1149422),(25662,32760,58422,324871),(18018,41314,47866,250615),(32856,43808,74,490621),(13320,22052,74,208829),(16576,22274,66156,259149),(15096,10360,31968,226441),(1194,1626,5122,0),(270,270,1215,0),(80,113,341,0),(56,80,244,0),(24,24,108,0),(396,576,1764,0),(144,198,384,0),(162,234,432,0),(126,234,294,0),(2700,3240,90,33481),(4320,5220,90,54361),(5400,6750,13050,69571),(1728,2304,72,28225),(1152,1440,4608,19585),(504,360,1656,8569),(96,106,443,0),(14,20,66,0),(1417,1763,6869,0),(915,1190,4290,0),(2001,2452,1828,0),(2003,2389,3499,0),(1889,2570,4940,0),(2574,3718,6493,0),(87131,110894,89,1168482),(7120,8989,89,96388),(130741,165718,250268,1782315),(24080,30940,70,422941),(9450,6790,30030,167581),(532,830,2953,0),(597,842,3093,0),(420,284,1,0),(384,267,300,0),(1934,1308,1280,0),(2682,2086,1753,0),(3606,4172,2443,0),(2354,3231,1356,0),(2812,5462,3407,0),(2073,5916,2958,0),(1526,5732,2193,0),(155,1258,502,0),(51,2175,725,0),(69730,48735,48735,535991),(139175,173090,174705,1359736),(189050,225055,122740,1733941),(173280,253175,185250,1757406),(323000,454575,208240,3082561),(297825,482695,241395,3030691),(197505,481460,343900,2351441),(145730,446975,255265,1785811),(61750,316255,134330,864501),(31825,366225,142405,626146),(285,37810,18905,35816),(73964,67240,82,738739),(79048,87084,105616,844273),(89872,111848,81508,1005239),(19762,22796,26240,219597),(101516,137596,95940,1157677),(30996,48052,16072,367771),(122262,193766,87330,1432705),(76342,183762,60106,973259),(111848,357028,290936,1669357),(26568,155472,103648,490361),(43788,317094,138006,757927),(1804,54612,22960,66093),(43815,144486,51474,721306),(45885,245847,197202,976834),(32844,267789,157389,770524),(21597,274965,109986,528334),(4416,161391,52509,156976),(30016,116536,44352,660427),(22064,115808,46984,541022),(5264,46312,46312,174721),(15064,175616,131712,511785),(5264,89264,44632,173265),(1176,56,42280,84540),(6794,29670,43,207533),(4859,30788,21156,169495),(7697,62092,33411,279592),(7095,96363,130376,384034),(86,6106,5289,13417),(817,35647,17415,51429),(1380,21480,30,107355),(90,1980,1260,7879),(720,47820,71730,142741),(210,630,8220,16420),(17,4216,17,16862),(17,34,3553,3550),(557,688,1349,0),(1385,1740,3995,0),(648,972,1944,0),(48355,52630,95,407551),(25650,40850,95,249471),(50445,67260,130055,461891),(50445,67260,144400,476711),(73815,106210,229045,728651),(7954,10004,82,82083),(10988,15006,49118,121525),(26896,33620,80688,293151),(67240,80688,94136,695033),(14283,9522,9522,171328),(756,1080,2376,0),(768,1104,2592,0),(183,264,750,0),(216,432,864,0),(1002,1351,3244,0),(465,728,1654,0),(111,191,448,0),(199,274,667,0),(18252,30420,161461,0),(107,165,408,0),(320,417,1116,0),(32,60,124,0),(105,138,348,0),(84,1,268,0),(326,459,1094,0),(65,106,260,0),(176,197,614,0),(103,168,374,0),(597,800,2280,0),(864,1213,3215,0),(216,324,756,0),(53,63,246,0),(60,64,201,0),(2103,2859,8491,0),(863,1059,3051,0),(486,675,1971,0),(36,70,159,0),(994,1198,1867,0),(226,344,678,0),(282,423,813,0),(188,304,474,0),(432,756,1134,0),(35344,44180,94,338213),(11468,15792,94,114493),(51042,68056,121918,504687),(8366,12220,28294,88831),(28388,42582,93060,307945),(26414,35908,62980,273071),(19200,25600,80,220641),(11840,15440,33920,139441),(10560,13200,31600,126561),(8480,10960,16960,99681),(18080,21520,24400,204961),(164,222,603,0),(438,615,1624,0),(611,883,2161,0),(261,399,891,0),(60,84,1,0),(257,324,777,0),(201,268,742,0),(285,369,958,0),(148,216,629,0),(146,141,508,0),(338,465,1198,0),(150,227,532,0),(308,433,1178,0),(34,46,117,0),(1502,1872,5634,0),(446,564,1873,0),(232,380,940,0),(110,136,434,0),(60,68,225,0),(1614,2118,6348,0),(566,696,2135,0),(90,168,454,0),(252,288,594,0),(434,603,1270,0),(626,936,1878,0),(190,321,583,0),(245,377,523,0),(464,838,1196,0),(8184,12090,93,89281),(16275,21204,40362,172516),(13578,18042,40734,148801),(23157,30876,61473,253891),(37386,53754,104532,424081),(17019,24738,43803,193441),(13671,21948,38688,161356),(3588,5070,78,45631),(5382,7098,19344,70201),(2808,3900,5616,36271),(128,199,505,0),(242,345,967,0),(36,52,155,0),(85,117,316,0),(141,260,535,0),(113,174,454,0),(156,178,651,0),(104,133,389,0),(984,1647,4207,0),(267,387,1242,0),(64,108,264,0),(9,16,43,0),(1150,1825,5000,0),(110,193,502,0),(47,117,249,0),(273,353,557,0),(447,608,1341,0),(177,281,553,0),(372,576,897,0),(16928,21160,92,185473),(6164,6900,92,66241),(16008,23000,37444,186577),(29992,37628,75808,347393),(11224,18676,41032,144993),(11776,16100,27784,140577),(9292,15364,26496,117761),(2736,3420,9652,38609),(217,310,1148,0),(179,241,771,0),(150,233,723,0),(1080,1404,4752,0),(1234,1797,4942,0),(287,325,1370,0),(84,103,387,0),(24,57,118,0),(28,36,132,0),(956,1772,4940,0),(415,595,1928,0),(1412,1729,2586,0),(395,563,1194,0),(862,1278,2586,0),(857,1383,2435,0),(909,1500,2171,0),(66248,82810,91,776595),(66248,82810,91,785877),(13616,22496,74,211345),(7326,5772,18130,111963),(1308,1720,5814,0),(386,884,2376,0),(182,273,894,0),(97,110,450,0),(9,19,54,0),(1404,1836,6642,0),(921,1353,4723,0),(143,179,256,0),(98,143,282,0),(1800,2250,90,22501),(4950,6300,90,62911),(864,1296,72,14257),(1080,1368,3384,18073),(34,58,174,0),(30,50,152,0),(1036,1344,5016,0),(534,890,2796,0),(1727,2294,3297,0),(1245,1668,2334,0),(1756,2467,4767,0),(1850,2808,5550,0),(760,1223,2149,0),(864,1350,2052,0),(54557,72001,89,735586),(73603,85796,89,974017),(47526,63368,142578,676401),(54379,76184,166786,796462),(9800,14700,70,174231),(8540,8400,25760,152951),(792,1070,4246,0),(1458,1998,7506,0),(216,288,1188,0),(486,324,1,0),(1134,756,432,0),(372,243,243,0),(822,654,506,0),(481,438,352,0),(1360,1460,1156,0),(198,251,159,0),(1620,2592,972,0),(1296,2904,1815,0),(432,1296,648,0),(949,4216,1581,0),(163,1437,479,0),(2,123,38,0),(26226,18424,94,219773),(40890,32712,32430,359269),(25568,28670,30832,255305),(86386,103118,79148,880405),(49350,60254,20398,501397),(130096,177942,104528,1365351),(118816,167038,55178,1244937),(43992,72850,30550,480341),(12220,41924,24158,167133),(18800,104152,55272,300049),(5170,65048,31208,117125),(282,81216,40608,80935),(17600,19200,80,208881),(35200,41600,80,434001),(12800,14400,80,157361),(34640,44480,54480,434561),(52480,72000,31680,669761),(14720,21680,18880,190961),(37840,58400,32000,495601),(19360,33920,30560,266001),(52480,200640,167200,917281),(37920,204000,136000,710081),(24480,207360,103680,493921),(320,14640,4880,13441),(30228,99396,32934,571635),(22242,89232,32142,433469),(4092,30162,22902,110419),(15114,140250,84150,405637),(3564,50952,21450,96559),(2838,66,26862,80501),(468,1508,52,11831),(780,2860,780,19811),(7956,40092,14664,220711),(7384,40820,21424,203575),(2132,25792,25792,94641),(2132,30680,24076,89909),(1508,24336,21528,64877),(38,266,38,1737),(3420,29564,16834,162639),(2128,22914,16910,107017),(760,15770,21090,62511),(570,16644,16264,48413),(836,38,15732,47153),(264,9432,24,47139),(312,9768,312,39047),(24,120,1200,2381),(72,24,10272,20539),(1,1,1,92),(1,1,1,93),(99,133,297,0),(282,380,798,0),(459,670,1427,0),(543,905,1781,0),(214,388,704,0),(30926,44180,94,307945),(22466,30644,75388,225695),(39762,57434,132540,409277),(23782,33464,71346,246093),(17014,31302,64108,194769),(6240,7360,80,70561),(6400,9600,19200,76721),(12,18,1,0),(404,606,1380,0),(256,411,1087,0),(491,763,1964,0),(82,156,386,0),(195,137,740,0),(226,293,697,0),(352,528,1496,0),(195,309,758,0),(152,254,664,0),(84,72,324,0),(186,310,902,0),(213,360,957,0),(180,272,777,0),(1267,2259,5785,0),(698,1129,3181,0),(580,924,2502,0),(35,64,163,0),(66,87,246,0),(15,22,64,0),(978,1594,4755,0),(922,1255,3668,0),(178,333,801,0),(369,598,1349,0),(102,141,426,0),(426,602,1270,0),(357,595,1234,0),(16461,22971,93,173446),(15531,19716,93,160426),(14508,20739,51894,159496),(15717,27249,66030,185071),(11997,17298,33294,133456),(11625,21297,43524,142291),(6084,8112,78,76831),(83,111,315,0),(285,405,1218,0),(51,66,219,0),(195,238,663,0),(160,155,733,0),(66,98,296,0),(796,1194,3152,0),(1160,1194,4876,0),(159,263,740,0),(68,97,269,0),(14,29,82,0),(699,1402,3365,0),(218,309,1065,0),(284,403,925,0),(190,298,621,0),(55,94,189,0),(192,330,645,0),(9568,12420,92,105617),(12420,17756,39008,145361),(2356,2812,76,31921),(165,221,810,0),(88,132,385,0),(73,129,365,0),(1410,2197,7050,0),(301,493,1588,0),(214,423,1080,0),(87,108,378,0),(10,13,55,0),(1576,2100,7036,0),(807,1013,4035,0),(1728,2268,3240,0),(1204,1742,4211,0),(1274,1820,3860,0),(1274,2002,3911,0),(949,1652,3206,0),(22932,33943,91,281555),(43407,70707,177814,567750),(60606,85085,190099,768860),(4292,5772,74,64159),(1468,1864,7216,0),(271,434,1369,0),(43,73,222,0),(21,44,114,0),(743,1232,4105,0),(591,1074,3091,0),(102,134,309,0),(100,145,285,0),(2070,2880,90,26281),(2160,3330,90,28531),(3600,4950,11700,47071),(3060,4140,10710,40411),(2160,2880,6480,28801),(144,216,72,2377),(56,84,297,0),(12,24,66,0),(640,830,3156,0),(432,288,1,0),(306,215,171,0),(788,760,309,0),(1285,1527,551,0),(369,460,268,0),(543,759,367,0),(212,505,318,0),(231,768,384,0),(368,1703,687,0),(58,621,207,0),(7626,6324,93,73471),(61380,68634,23622,654721),(64728,83514,13392,730051),(43245,59706,13299,505456),(30318,40176,21576,342241),(55893,76632,71424,659371),(67332,98394,48267,773761),(126852,204693,98022,1520086),(66774,116064,52452,799801),(31806,68262,32364,404551),(9114,27342,19251,133456),(49755,185535,106020,741676),(20739,121179,57474,342241),(5301,58497,29202,112996),(93,93,3813,7606),(7332,9672,78,102571),(6552,8736,78,92821),(16692,26052,9984,242581),(16068,26988,23946,239461),(5928,12636,156,88531),(28704,113412,91260,539761),(21060,122148,71136,416521),(14196,115752,45084,269491),(4602,78,22698,90616),(5796,17073,2898,119236),(2520,9450,4536,55891),(5481,27909,3906,122011),(2457,20223,18144,78436),(630,6615,4158,19216),(1260,4536,11088,36961),(3504,13248,48,105766),(1488,6768,2976,47191),(5280,29328,14544,173161),(1632,12288,3168,54571),(384,5328,5328,20161),(384,2352,14928,31756),(1632,48,14208,56731),(1056,9108,33,63661),(462,5280,5643,31126),(165,2442,1980,11626),(396,9834,14817,44056),(429,429,9933,29761),(429,33,10098,30256),(18,1080,18,5386),(36,2718,72,10861),(36,36,5598,11191),(36,18,5688,11371),(1,1,1,311),(1,1,1,316),(1,1,1,321),(1,1,1,326),(184,199,258,0),(160,188,498,0),(308,436,1064,0),(377,612,1388,0),(229,393,810,0),(17298,23064,93,178561),(8649,11532,34596,93466),(6603,11904,35619,79051),(6231,10137,24924,73006),(6882,10323,26133,80911),(176,257,764,0),(341,401,1424,0),(376,446,1620,0),(46,53,189,0),(54,81,270,0),(130,189,597,0),(42,62,188,0),(358,604,1723,0),(580,895,2792,0),(83,92,353,0),(5,10,29,0),(1379,1579,5932,0),(591,905,2847,0),(51,66,201,0),(231,330,853,0),(210,286,581,0),(33,60,108,0),(123,206,392,0),(12696,16928,92,140577),(1748,2484,7268,20609),(134,198,656,0),(19,37,95,0),(1626,2206,7097,0),(254,323,1231,0),(38,70,202,0),(9,17,45,0),(412,670,2124,0),(324,1,1512,0),(619,919,2438,0),(1422,2133,4494,0),(301,478,1191,0),(49686,66248,91,587861),(24843,33124,99372,307854),(944,1188,4976,0),(381,571,1905,0),(179,269,1000,0),(33,48,174,0),(12,1,60,0),(754,1001,4035,0),(72,1,360,0),(99,143,305,0),(78,117,231,0),(63,99,195,0),(57,95,191,0),(37,65,127,0),(2700,3600,90,34021),(2430,3240,8640,31861),(720,720,2790,10441),(62,73,333,0),(4,1,24,0),(150,100,96,0),(141,110,23,0),(384,293,293,0),(537,581,311,0),(608,705,251,0),(398,558,322,0),(339,528,323,0),(319,830,521,0),(79,280,140,0),(103,548,211,0),(61,483,161,0),(33,1,225,0),(5428,5060,92,58881),(14444,15180,8096,164865),(21896,24012,26220,259441),(28796,36064,22356,358433),(42780,52072,19964,506369),(18216,23644,15732,225217),(31280,44712,13984,398177),(40940,57960,39284,512257),(23644,35328,26588,305441),(17480,28244,14168,223377),(8556,20516,8556,119601),(47012,148948,106628,744465),(9292,48668,23828,157505),(3680,28980,18308,75217),(6900,92,21436,106881),(11172,16036,76,176321),(1900,8284,4864,39329),(8816,39596,36100,191217),(3876,12236,13832,73681),(1140,3420,1140,27057),(4140,13980,4140,97585),(4560,20940,4140,111713),(9240,44520,17220,220641),(9960,31620,57420,258561),(1020,3060,5100,25297),(132,660,44,5089),(660,3564,1980,24769),(2200,15532,3476,82817),(528,2640,5236,20881),(308,308,2772,10977),(308,308,2816,11153),(308,44,2860,11329),(264,44,2728,10817),(588,6524,28,45585),(504,6636,6636,39745),(1,1,1,38),(252,252,6972,20881),(28,28,812,2401),(1,1,1,91),(162,216,675,0),(330,463,1320,0),(46,69,173,0),(157,233,601,0),(102,171,378,0),(5704,8464,92,64769),(9384,13156,45540,110769),(12604,16560,63020,148673),(6164,9660,29164,77649),(2760,3680,9660,33121),(2852,4048,10028,35329),(4140,3496,16468,52993),(149,235,792,0),(14,26,70,0),(248,523,1582,0),(190,534,1138,0),(31,33,158,0),(12,1,66,0),(148,362,954,0),(826,1162,3661,0),(1325,1816,5300,0),(356,620,1381,0),(1040,1519,4134,0),(22204,34489,91,272273),(57967,82810,289835,734826),(57967,82810,289835,741014),(14560,25935,74620,201111),(29484,36673,133406,403768),(9828,11284,39312,136137),(267,504,1542,0),(84,1,608,0),(26,41,139,0),(4,1,22,0),(27,33,1,0),(69,92,199,0),(52,88,232,0),(59,83,230,0),(6,9,24,0),(54,85,216,0),(2700,3600,90,33841),(1890,2700,10260,25651),(3150,4500,15750,42841),(990,1710,5670,14671),(900,1350,4500,13411),(1170,1350,5670,17281),(270,90,1260,4141),(21,48,129,0),(18,29,101,0),(474,678,2886,0),(1431,1904,4746,0),(691,873,2530,0),(678,929,2347,0),(315,470,1664,0),(210,228,656,0),(204,232,552,0),(71,88,276,0),(430,645,2220,0),(335,398,1014,0),(352,432,1102,0),(166,238,664,0),(1154,1596,3914,0),(795,969,2474,0),(711,846,2844,0),(345,399,1380,0),(1296,864,1,0),(956,707,338,0),(2661,2916,2212,0),(5202,6106,2483,0),(2705,3722,1732,0),(3705,6067,2596,0),(4196,9061,3040,0),(2037,7860,3930,0),(2167,10835,4040,0),(393,3078,1026,0),(82355,87087,91,1019474),(36946,50960,91,510511),(16926,27300,91,250615),(99372,132496,91,1379925),(54054,63882,62153,694604),(78806,96005,82537,1033397),(108108,142506,145782,1475839),(291473,414687,142415,3929381),(215397,319046,99463,2962506),(140413,227318,78260,1939939),(143507,323050,106652,2103921),(123123,357630,110474,1898170),(25935,144599,103285,541451),(42042,162162,177996,804577),(84878,323380,166204,1728595),(82732,156880,298220,1640535),(25308,12654,78070,468079),(2812,25308,10138,60487),(4810,24050,16428,98244),(17613,53352,57,479860),(8151,28158,16302,224979),(14991,57228,14991,400334),(22344,111492,39843,641598),(9747,64980,5757,269468),(570,5700,3933,19466),(171,57,1026,4948),(6680,38800,40,310234),(6440,40160,6440,280960),(13600,117000,41520,663103),(1880,19760,1400,81720),(3680,3680,42200,168709),(3680,40,42880,171429),(1,1,1,53),(414,11362,11362,68137),(1,1,1,188),(1,1,1,190),(432,594,1,0),(939,1328,4373,0),(216,324,972,0),(114,189,471,0),(571,1070,2471,0),(26026,45773,171717,349623),(29484,44226,199836,389845),(17290,25025,70980,224316),(24843,33124,107653,337247),(593,830,3594,0),(318,535,1921,0),(72,1,432,0),(42,72,246,0),(40,62,224,0),(48,66,1,0),(30,42,126,0),(51,75,249,0),(91,127,368,0),(75,105,291,0),(40,68,166,0),(1260,1890,8370,17551),(3060,3060,12240,39781),(990,1170,3960,13411),(16,37,104,0),(20,32,125,0),(6,1,36,0),(833,1114,3081,0),(1716,2340,6548,0),(515,710,1935,0),(744,1241,2948,0),(41,56,161,0),(247,313,1048,0),(152,210,545,0),(139,225,543,0),(688,820,2518,0),(367,589,1576,0),(341,472,1285,0),(137,252,587,0),(257,463,1638,0),(722,1045,2835,0),(217,347,891,0),(216,366,882,0),(24,18,1,0),(89,74,17,0),(60,64,40,0),(312,351,130,0),(113,147,57,0),(330,495,222,0),(123,219,83,0),(171,386,111,0),(92,279,184,0),(14,55,28,0),(57,294,114,0),(11,74,43,0),(5400,6300,90,73981),(3600,4680,90,51841),(5400,7200,90,79201),(3510,5400,90,54541),(6120,7920,3600,86761),(7470,10890,7740,111781),(5130,7920,2520,75601),(6480,10890,4950,99451),(8190,13950,9630,125101),(19350,46980,15840,307171),(12600,37350,13050,206461),(8370,26280,22410,147817),(5832,20520,9576,127135),(1,3,3,22),(216,648,864,4861),(1224,72,4464,26479),(108,432,54,3601),(270,1134,810,8803),(378,1674,378,11467),(864,3240,3240,25633),(540,54,3456,17101),(144,1080,36,8497),(1,1,1,66),(1,1,1,67),(1,1,1,70),(1,1,1,71),(8,10,1,0),(17,19,1,0),(30,42,138,0),(23,33,111,0),(19,28,87,0),(36,57,156,0),(30,53,122,0),(450,450,2250,5851),(1800,2070,6570,23491),(1260,1080,4950,16741),(34,62,210,0),(11,19,69,0),(1736,1806,6481,0),(1779,2535,7633,0),(1296,2052,5616,0),(472,842,2054,0),(298,321,1057,0),(113,182,460,0),(240,349,916,0),(33,59,138,0),(444,558,1626,0),(185,256,800,0),(348,537,1320,0),(166,199,732,0),(777,1097,3345,0),(269,407,1090,0),(1296,972,1,0),(1296,1080,1,0),(1578,1605,1578,0),(1986,2485,2705,0),(4106,5331,2569,0),(4995,7035,2319,0),(1972,3144,1800,0),(2648,6465,1939,0),(3256,10373,6512,0),(1947,8760,4380,0),(2003,10805,4103,0),(229,1956,642,0),(62923,78231,89,938506),(95052,126736,89,1467789),(69687,91492,89,1080550),(95052,142578,89,1552339),(33553,48238,48683,529284),(36223,56248,92916,598615),(127982,203988,102973,2035965),(144002,236384,130830,2330199),(201852,437791,184942,3383692),(63279,161179,56159,1072095),(178801,546638,207993,3106368),(38181,128694,103062,720367),(1,3,3,24),(21420,21420,82530,494875),(2380,70,9380,55975),(13719,55284,51,497288),(6528,29121,13056,232713),(1,1,1,44),(1,1,1,100),(1,1,1,101),(538,1218,3313,0),(724,1141,3095,0),(719,988,2800,0),(327,472,1437,0),(149,261,868,0),(85,92,265,0),(183,217,626,0),(290,366,820,0),(246,335,1084,0),(180,242,764,0),(88,111,363,0),(362,669,1896,0),(324,479,1418,0),(516,666,2127,0),(324,270,1,0),(233,239,44,0),(352,416,274,0),(839,1043,387,0),(444,720,114,0),(447,653,287,0),(1161,2467,682,0),(838,2181,565,0),(312,1100,665,0),(501,2142,1071,0),(384,2207,816,0),(137,1178,411,0),(23232,34848,88,398641),(7568,12672,88,135521),(32736,52800,24288,564961),(40568,77792,15488,716321),(12232,27720,13200,219561),(9592,25872,8712,172481),(21296,70664,24200,390721),(1,3,2,26),(3024,13968,48,125461),(383,491,2025,0),(154,202,807,0),(75,105,406,0),(167,217,668,0),(419,455,2250,0),(612,766,2503,0),(300,372,1612,0),(615,695,3492,0),(645,894,2772,0),(91,122,531,0),(108,115,33,0),(167,296,230,0),(606,798,450,0),(726,2061,422,0),(1414,4140,1240,0),(1132,3974,2547,0),(251,1192,596,0),(492,2523,1107,0),(30276,45414,87,544447),(25404,39498,87,465277),(30276,50460,87,570025),(17226,29754,22359,322162),(51852,98832,46284,971965),(66816,147030,80040,1283773),(50112,126324,49851,957349),(57507,177393,43761,1087066),(1,3,2,28),(1,1,1,63),(248,325,1683,0),(120,179,579,0),(296,356,1,0),(780,1105,1446,0),(1404,1836,1,0),(924,1309,2298,0),(98,127,1,0),(40,52,17,0),(1404,1944,1,0),(1346,2019,313,0),(4121,10105,1513,0),(282,444,1,0),(674,1011,111,0),(2575,6195,1468,0),(52,76,1,0),(36,57,56,0),(148,316,132,0),(210,524,176,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x100011001300150000000000000000000000000000000000100012001400150017000000000000000000000000000e00110013001400160018001900000000000000000000001000120013001500170018001a001c0000000000000000001100120014001600170019001b001c001e00000000001000110013001500160018001a001b001d001f00200000001000120014001500170019001a001c001e001f00210023001100130014001600180019001b001d001e0020002200230025,0x0,0⟩,
  ⟨[3],0x1a,0x0,0⟩,
  ⟨[4],0x3460308028a024c020e01d001920154011600d9009c005f0022,0xe2000140001000004000000000000000000000000000000000000000000000,0⟩,
  ⟨[27,4],0xe,0x140,2⟩,
  ⟨[28,4],0xe,0x140,2⟩,
  ⟨[29,4],0xe,0x140,2⟩,
  ⟨[30,4],0xd,0x0,2⟩,
  ⟨[31,4],0xd,0x0,2⟩,
  ⟨[32,4],0xd,0x0,2⟩,
  ⟨[33,4],0xc,0x0,2⟩,
  ⟨[34,4],0xc,0x0,2⟩,
  ⟨[5],0x190418c61888184a00000000000000000000000000000000180517c71789174c16cf00000000000000000000000016841646160815ca158d1510145200000000000000000000140513c71389130b128e121111931116000000000000000010c61088104a0fcc0f4f0ed20e540dd70d59000000000d030cc70c890c0b0b8d0b100a930a150998091a089d00000844080907cb074d06cf065105d4055604d9045b03de0360030702cb028d024f021101d301950157011a00dc009f00610022,0x3b800ed003b00062003ac009d003a80061000600015083a4009d001d00074000540015000acf01800054102b443a0008a001d00074000ac9015000acb015000acd015000acf015000ad10e700228006100184002b1c054002b24054002b2c054002b34054002b3c054002b44398008a001840015000ac3015000ac5015000ac7015000ac9015000acb015000acd015000acf015000ad10e500270009c00054002b04054002b0c054002b14054002b1c054002b24054002b2c054002b34054002b3c054002b4439000050001400000000000000000000000000000000000000e3000000,0⟩,
  ⟨[22,5],0x243020501c70189014b010d00cf00910013,0x30000c0005000140005000140005000140005000012,11⟩,
  ⟨[22,22,5],0x9,0x0,12⟩,
  ⟨[23,22,5],0x8,0x0,12⟩,
  ⟨[24,22,5],0x8,0x0,12⟩]
def gateData1 : Array RowGate := #[
  ⟨[25,22,5],0x8,0x0,12⟩,
  ⟨[26,22,5],0x8,0x0,12⟩,
  ⟨[27,22,5],0x7,0x0,12⟩,
  ⟨[23,5],0x1c501870149010b00cd008f00510013,0x3000140005000140005000140005003bc0,11⟩,
  ⟨[23,23,5],0x8,0x0,19⟩,
  ⟨[24,23,5],0x8,0x0,19⟩,
  ⟨[25,23,5],0x8,0x0,19⟩,
  ⟨[26,23,5],0x7,0x0,19⟩,
  ⟨[24,5],0x20401c60188014a010c00ce00900012,0x3000140005000140005000140000002784,11⟩,
  ⟨[24,24,5],0x8,0x0,24⟩,
  ⟨[25,24,5],0x7,0x0,24⟩,
  ⟨[26,24,5],0x7,0x0,24⟩,
  ⟨[25,5],0x1860148010a00cc008e00500012,0xc0005000140005000140005003c00,11⟩,
  ⟨[25,25,5],0x7,0x0,28⟩,
  ⟨[26,25,5],0x7,0x0,28⟩,
  ⟨[26,5],0xe,0x140,11⟩]
def gateData2 : Array RowGate := #[
  ⟨[27,5],0xe,0x140,11⟩,
  ⟨[28,5],0xe,0x140,11⟩,
  ⟨[29,5],0xd,0x0,11⟩,
  ⟨[30,5],0xd,0x0,11⟩,
  ⟨[31,5],0xd,0x0,11⟩,
  ⟨[32,5],0xc,0x0,11⟩,
  ⟨[33,5],0xc,0x0,11⟩,
  ⟨[34,5],0xc,0x0,11⟩,
  ⟨[6],0x1e081dcb1d8d1d4f000000000000000000000000000000001d0a1ccc1c8e1c101b920000000000000000000000001b451b0b1acd1a4f19d21913185500000000000000000000180917cc178e175016d31654159614d80000000000000000148a144d140f13d112d4125511d71119105a0000000010060fcb0f8e0f500e930dd50d560c980bda0b5b0a9d00000a480a0c09cf095208d408160757069905db051c045e03a0034b030d02cf0253021501d60198015a011b00dd009f00600022,0x438010d0043000570042c010a00424005700420f0570041d11060041401040040c01023815c00153806c00180c055001b000605015484040100001d400750018800152c06000153406c001804054f01b000603015443fc00fe001d400750006000fd1005480fc4c0600015280600015300600015383ed801b000601015403e800f90018400620006000150c3e120180005450f75006000151c0600015243d9701800054b0f56406000153406000153c3d1c0f3003c8006100184002b3c054002b440600015080ad301800054402b540600015180ad701800054802b640600015280adb01800054c02b740600015380adf0f1000a80005000140000340000000000000000000000000000000000000000,0⟩,
  ⟨[18,6],0x1001000000000000000000000000000000000000000000000f830e860000000000000000000000000000000000000e410dc50d070c0800000000000000000000000000000bc30b450a8709c8090908cb0000000000000881080307c507870749070b06cd060f0551045300000000040203c60388034b030c02ce025001d2011500940016,0x47800580013c106700160104f0c1d850480012000420c0e8004808108503e000e8104810108701c0005c001c0405c001c0c12c601e0005c101c1407800170c070706600474004a00470211b0046801190008c00230009001183445ce02400458f115400c401144044d11124800c0111000a8000500014000500000011010014010f38014000134000f00000000b000000007,40⟩,
  ⟨[18,18,6],0x143010500c70089004b000d,0x1220048401200047c0000000000,41⟩,
  ⟨[18,18,18,6],0x6,0x40,42⟩,
  ⟨[19,18,18,6],0x6,0x40,42⟩,
  ⟨[20,18,18,6],0x5,0x40,42⟩,
  ⟨[21,18,18,6],0x5,0x40,42⟩,
  ⟨[22,18,18,6],0x5,0x40,42⟩]
def gateData3 : Array RowGate := #[
  ⟨[19,18,6],0x10400c60088004a000c,0x49401240048c0000000000,41⟩,
  ⟨[19,19,18,6],0x5,0x40,48⟩,
  ⟨[20,19,18,6],0x5,0x40,48⟩,
  ⟨[21,19,18,6],0x5,0x40,48⟩,
  ⟨[20,18,6],0x10400c60088004a000c,0x4a00127004980000000000,41⟩,
  ⟨[20,20,18,6],0x5,0x40,52⟩,
  ⟨[21,20,18,6],0x5,0x40,52⟩,
  ⟨[21,18,6],0x10400c60088004a000c,0x4ac012a004a40000000000,41⟩,
  ⟨[21,21,18,6],0x5,0x40,55⟩,
  ⟨[22,18,6],0x9,0x0,41⟩,
  ⟨[23,18,6],0x9,0x0,41⟩,
  ⟨[24,18,6],0x9,0x0,41⟩,
  ⟨[25,18,6],0x9,0x0,41⟩,
  ⟨[26,18,6],0x8,0x0,41⟩,
  ⟨[27,18,6],0x8,0x0,41⟩,
  ⟨[28,18,6],0x8,0x0,41⟩]
def gateData4 : Array RowGate := #[
  ⟨[19,6],0xf420ec4000000000000000000000000000000000e810e020d840cc60c0700000000000000000000000000000b840b050a8609c8090907cb000000000000000007820744070706c8068a064c058e04d004120000000003c103850347030a02cc028e020f0191011200930015,0x77001e00077084e8003e000e8103e000e83050000f8203a141640050080f84017004e4301e0005c101e0005c3030000782017140c0001e1005c7039000c0201e1805c913828128004a004dc0136000900024000c40135304d0d031004cce1323c0c40131404c11003004bc002a004b80005000140000004b45005004b0c00500001100100000d00000000a,40⟩,
  ⟨[19,19,6],0x10400c60088004a000c,0x4f4013c004ec0000000000,64⟩,
  ⟨[19,19,19,6],0x5,0x40,65⟩,
  ⟨[20,19,19,6],0x5,0x40,65⟩,
  ⟨[21,19,19,6],0x5,0x40,65⟩,
  ⟨[20,19,6],0x10400c60088004a000c,0x500013f004f80000000000,64⟩,
  ⟨[20,20,19,6],0x5,0x40,69⟩,
  ⟨[21,20,19,6],0x5,0x40,69⟩,
  ⟨[21,19,6],0x9,0x0,64⟩,
  ⟨[22,19,6],0x9,0x0,64⟩,
  ⟨[23,19,6],0x9,0x0,64⟩,
  ⟨[24,19,6],0x9,0x0,64⟩,
  ⟨[25,19,6],0x8,0x0,64⟩,
  ⟨[26,19,6],0x8,0x0,64⟩,
  ⟨[27,19,6],0x8,0x0,64⟩,
  ⟨[20,6],0xe4300000000000000000000000000000000000000000dc30d050c4600000000000000000000000000000c020b840ac609c808c9080a000000000000000007c107830746070806c9068b060d054f0491000000000441040303c70389034b030d028f0212015400930015,0x8b00538114d0811800590814400460416440680014410460c0780030000782039000c0101e100e400300c078614c1c1080039040c0501e2010800390c0c0705a00168014b005280024000c4003100524c03f00520d147380fc01463c51500030000c002a0051000050001400050050cc00300508a00500504e0004c01400013c001000000000c,40⟩]
def gateData5 : Array RowGate := #[
  ⟨[20,20,6],0x10400c60088004a000c,0x30054411500053c0003000000,79⟩,
  ⟨[20,20,20,6],0x5,0x40,80⟩,
  ⟨[21,20,6],0x9,0x0,79⟩,
  ⟨[22,20,6],0x9,0x0,79⟩,
  ⟨[23,20,6],0x9,0x0,79⟩,
  ⟨[24,20,6],0x8,0x0,79⟩,
  ⟨[25,20,6],0x8,0x0,79⟩,
  ⟨[26,20,6],0x8,0x0,79⟩,
  ⟨[27,20,6],0x8,0x0,79⟩,
  ⟨[21,6],0x243020501c70189014b010d00cf00910013,0x30000c000500014000500014000500014000500000f,40⟩,
  ⟨[21,21,6],0x9,0x0,89⟩,
  ⟨[22,21,6],0x9,0x0,89⟩,
  ⟨[23,21,6],0x8,0x0,89⟩,
  ⟨[24,21,6],0x8,0x0,89⟩,
  ⟨[25,21,6],0x8,0x0,89⟩,
  ⟨[26,21,6],0x8,0x0,89⟩]
def gateData6 : Array RowGate := #[
  ⟨[27,21,6],0x7,0x0,89⟩,
  ⟨[22,6],0x20501c70189014b010d00cf00910013,0xc0005000140005000140005000140005000011,40⟩,
  ⟨[22,22,6],0x8,0x0,97⟩,
  ⟨[23,22,6],0x8,0x0,97⟩,
  ⟨[24,22,6],0x8,0x0,97⟩,
  ⟨[25,22,6],0x8,0x0,97⟩,
  ⟨[26,22,6],0x7,0x0,97⟩,
  ⟨[23,6],0x1c401860148010a00cc008e00500012,0xc0005000140005000140005000140,40⟩,
  ⟨[23,23,6],0x8,0x0,103⟩,
  ⟨[24,23,6],0x8,0x0,103⟩,
  ⟨[25,23,6],0x7,0x0,103⟩,
  ⟨[26,23,6],0x7,0x0,103⟩,
  ⟨[24,6],0x1c60188014a010c00ce00900012,0x3000140005000140005000140000002783,40⟩,
  ⟨[24,24,6],0x7,0x0,108⟩,
  ⟨[25,24,6],0x7,0x0,108⟩,
  ⟨[26,24,6],0x7,0x0,108⟩]
def gateData7 : Array RowGate := #[
  ⟨[25,6],0x1850147010900cb008d004f0011,0x140005000140005000140,40⟩,
  ⟨[25,25,6],0x7,0x0,112⟩,
  ⟨[26,6],0xe,0x140,40⟩,
  ⟨[27,6],0xe,0x140,40⟩,
  ⟨[28,6],0xd,0x0,40⟩,
  ⟨[29,6],0xd,0x0,40⟩,
  ⟨[30,6],0xd,0x0,40⟩,
  ⟨[31,6],0xc,0x0,40⟩,
  ⟨[32,6],0xc,0x0,40⟩,
  ⟨[33,6],0xc,0x0,40⟩,
  ⟨[34,6],0xb,0x0,40⟩,
  ⟨[7],0x1f861f491f0b1ecd000000000000000000000000000000001e881e4a1e0c1dce1d900000000000000000000000001d451d091ccb1c8d1c101b921ad4000000000000000000001a881a4a1a0c198f1912189317d51717000000000000000016c9168b164e16101553145513d612d811da000000001184114a110d10d010520f940ed60e170d590c9b0bdc00000b890b4b0b0f0a910a130995089707d8071a061c055d049f044a040e039003120294021601980159011b00dc009e00600021,0x5e00177005d80079005d40174005cc0052001240172005c400a1005c00052005bcf0520006110520006c90184c5b8016d00280006c005b0e057005ad105200060d0190006c40183c064001b18061116a005a401680027c00570059d11664806c01651806091645006c00182c064001b04060d1635c064001b0c060f1626458401600057c00620027c00153806c00180c055001b0006050154806c00181c055401b0006090155806c00182c055801b00060d01568578015d00188006200571006200054b01800054d01b0006010153c56d601b0006030154406c001814055301b00060701554569b01b0006090155c06c00182c05591590056000000055c200500558a00500000800000554c00000550b0000054c0000000000152000000,0⟩,
  ⟨[16,7],0xf0400000000000000000000000000000000000000000ec30e850e47000000000000000000000000000000000e020dc40d860d480d0a000000000000000000000cc10c430c050bc70b890b0b0a8d09ce00000000000009820944090608c8084b080c074f0691061205540000050204c50487044a03cc030f029001d2015400d600560017,0x64c019200644019000230008c00178005e001b4018f00128018e080f0018d0008c002400630a0240062cc03100628c189341a401880018c0187000cc0186280b0002000614d1843808001833c60900200003100230002cd00c486040180005fc017e00014017d20014017c205ece005005e8d005005e4a0004401400003000000001c00000000c0000,123⟩,
  ⟨[16,16,7],0x20101c401860149010b008e004e000f,0x1001980065c0196006540000006503003000000,124⟩,
  ⟨[16,16,16,7],0xc400460009,0x12000180009140040,125⟩,
  ⟨[16,16,16,16,7],0x4,0x80,126⟩]
def gateData8 : Array RowGate := #[
  ⟨[17,16,16,16,7],0x4,0x80,126⟩,
  ⟨[17,16,16,7],0xc400460008,0x250001c0006040040,125⟩,
  ⟨[17,17,16,16,7],0x3,0x40,129⟩,
  ⟨[18,16,16,7],0x7,0x40,125⟩,
  ⟨[19,16,16,7],0x6,0x40,125⟩,
  ⟨[20,16,16,7],0x6,0x40,125⟩,
  ⟨[21,16,16,7],0x6,0x40,125⟩,
  ⟨[22,16,16,7],0x6,0x40,125⟩,
  ⟨[23,16,16,7],0x5,0x40,125⟩,
  ⟨[17,16,7],0x1c401860148010b008d004e000e,0x19d00670019b006680000006647003000000,124⟩,
  ⟨[17,17,16,7],0x8400460008,0x2000070814c3006000040,137⟩,
  ⟨[17,17,17,16,7],0x3,0x40,138⟩,
  ⟨[18,17,16,7],0x6,0x40,137⟩,
  ⟨[19,17,16,7],0x6,0x40,137⟩,
  ⟨[20,17,16,7],0x6,0x40,137⟩,
  ⟨[21,17,16,7],0x6,0x40,137⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,17,16,7],0x5,0x40,137⟩,
  ⟨[18,16,7],0x143010500c70089004b000d,0x40000c00030000c0000000000,124⟩,
  ⟨[18,18,16,7],0x6,0x40,145⟩,
  ⟨[19,18,16,7],0x6,0x40,145⟩,
  ⟨[20,18,16,7],0x6,0x40,145⟩,
  ⟨[21,18,16,7],0x5,0x40,145⟩,
  ⟨[22,18,16,7],0x5,0x40,145⟩,
  ⟨[19,16,7],0x143010500c70089004b000d,0x40001000040000c0000000000,124⟩,
  ⟨[19,19,16,7],0x6,0x40,151⟩,
  ⟨[20,19,16,7],0x5,0x40,151⟩,
  ⟨[21,19,16,7],0x5,0x40,151⟩,
  ⟨[22,19,16,7],0x5,0x40,151⟩,
  ⟨[20,16,7],0x10400c60088004a000c,0xc00030000c0000000000,124⟩,
  ⟨[20,20,16,7],0x5,0x40,156⟩,
  ⟨[21,20,16,7],0x5,0x40,156⟩,
  ⟨[21,16,7],0x10400c60088004a000c,0x1000030000c0000000000,124⟩]
def gateData10 : Array RowGate := #[
  ⟨[21,21,16,7],0x5,0x40,159⟩,
  ⟨[22,16,7],0xa,0x0,124⟩,
  ⟨[23,16,7],0x9,0x0,124⟩,
  ⟨[24,16,7],0x9,0x0,124⟩,
  ⟨[25,16,7],0x9,0x0,124⟩,
  ⟨[26,16,7],0x9,0x0,124⟩,
  ⟨[27,16,7],0x8,0x0,124⟩,
  ⟨[28,16,7],0x8,0x0,124⟩,
  ⟨[17,7],0xd4100000000000000000000000000000000000000000d010c830c46000000000000000000000000000000000c010bc30b850b470b090000000000000000000000000ac10a4309c5090708c9084b078d0000000000000741070306c506870649060b05cd054f049104130000000003c303860348030b02cc028e02110191011300940016,0x8b0011800510011811ab001ec007b006a8006e00238005a0006800140406800140c070001a041e84031000fc01a9280fc01a82c69cc028000cc01a60023401a50008000200008c01a43808c01a33c68900230002d002a0068401a00067c000a00014000500678d00500000f00000000b000000006000000002,123⟩,
  ⟨[17,17,7],0x143010500c70089004b000d,0x40001000040000c0000000000,168⟩,
  ⟨[17,17,17,7],0x6,0x40,169⟩,
  ⟨[18,17,17,7],0x6,0x40,169⟩,
  ⟨[19,17,17,7],0x6,0x40,169⟩,
  ⟨[20,17,17,7],0x6,0x40,169⟩,
  ⟨[21,17,17,7],0x5,0x40,169⟩,
  ⟨[22,17,17,7],0x5,0x40,169⟩]
def gateData11 : Array RowGate := #[
  ⟨[18,17,7],0x143010500c70089004b000d,0x1af006b801ad006b00000000000,168⟩,
  ⟨[18,18,17,7],0x6,0x40,176⟩,
  ⟨[19,18,17,7],0x6,0x40,176⟩,
  ⟨[20,18,17,7],0x5,0x40,176⟩,
  ⟨[21,18,17,7],0x5,0x40,176⟩,
  ⟨[22,18,17,7],0x5,0x40,176⟩,
  ⟨[19,17,7],0x10400c60088004a000c,0x1000040000c0000000000,168⟩,
  ⟨[19,19,17,7],0x5,0x40,182⟩,
  ⟨[20,19,17,7],0x5,0x40,182⟩,
  ⟨[21,19,17,7],0x5,0x40,182⟩,
  ⟨[20,17,7],0x10400c60088004a000c,0x100004000100000000000,168⟩,
  ⟨[20,20,17,7],0x5,0x40,186⟩,
  ⟨[21,20,17,7],0x5,0x40,186⟩,
  ⟨[21,17,7],0x10400c60088004a000c,0x6c801b1006c00000000000,168⟩,
  ⟨[21,21,17,7],0x5,0x40,189⟩,
  ⟨[22,17,7],0x9,0x0,168⟩]
def gateData12 : Array RowGate := #[
  ⟨[23,17,7],0x9,0x0,168⟩,
  ⟨[24,17,7],0x9,0x0,168⟩,
  ⟨[25,17,7],0x9,0x0,168⟩,
  ⟨[26,17,7],0x8,0x0,168⟩,
  ⟨[27,17,7],0x8,0x0,168⟩,
  ⟨[28,17,7],0x8,0x0,168⟩,
  ⟨[18,7],0xdc20d44000000000000000000000000000000000d010cc20c840c460c0800000000000000000000000000000b440ac50a07098808c907cb000000000000000007820744070706c8068a064c05ce0510045200000000040303c50387034a030c02cd025001d2011300930015,0x4f00160004f08708007c001f001c100288001c0006821c00c070001a1005c001c086fc601700070401e0005c201c1807800171007081be2817c005f006f400200008c00230009001bc3409001bb386e8f024006e501b8446dc01b6000a801b50002800050001401b43401401b32c014000130000e00000000a000000006,123⟩,
  ⟨[18,18,7],0x143010500c70089004b000d,0x40071401c40070c0000000000,198⟩,
  ⟨[18,18,18,7],0x6,0x40,199⟩,
  ⟨[19,18,18,7],0x5,0x40,199⟩,
  ⟨[20,18,18,7],0x5,0x40,199⟩,
  ⟨[21,18,18,7],0x5,0x40,199⟩,
  ⟨[19,18,7],0x10400c60088004a000c,0x72001c7007180000000000,198⟩,
  ⟨[19,19,18,7],0x5,0x40,204⟩,
  ⟨[20,19,18,7],0x5,0x40,204⟩,
  ⟨[21,19,18,7],0x5,0x40,204⟩]
def gateData13 : Array RowGate := #[
  ⟨[20,18,7],0x10400c60088004a000c,0x72c01ca007240000000000,198⟩,
  ⟨[20,20,18,7],0x5,0x40,208⟩,
  ⟨[21,20,18,7],0x5,0x40,208⟩,
  ⟨[21,18,7],0x9,0x0,198⟩,
  ⟨[22,18,7],0x9,0x0,198⟩,
  ⟨[23,18,7],0x9,0x0,198⟩,
  ⟨[24,18,7],0x9,0x0,198⟩,
  ⟨[25,18,7],0x8,0x0,198⟩,
  ⟨[26,18,7],0x8,0x0,198⟩,
  ⟨[27,18,7],0x8,0x0,198⟩,
  ⟨[19,7],0x100300000000000000000000000000000000000000000f830ec50dc700000000000000000000000000000d430c850bc60ac80a09090a00000000000000000882080407c60788074a06cc064e0550045200000000040103c503870349030b02cd02100192011400930015,0x78001dc103e000e82050000f8103a101640050040f8303a181bc01df0805c006f04778401e0005c205b140c0001e0405c41dd1c0c0001e0c05c6039000c0101e1405c804a00770104a0076c31da0076400230009001d82c09001d7340c401d634754e1d43c0c401d33c74901d14400c01d00073c00050002800050001401ce28734f00500730d00500001000000000c000000009,123⟩,
  ⟨[19,19,7],0x10400c60088004a000c,0x78400a3007800000000000,218⟩,
  ⟨[19,19,19,7],0x5,0x40,219⟩,
  ⟨[20,19,19,7],0x5,0x40,219⟩,
  ⟨[21,19,19,7],0x5,0x40,219⟩,
  ⟨[20,19,7],0x10400c60088004a000c,0x78c00a4007880000000000,218⟩]
def gateData14 : Array RowGate := #[
  ⟨[20,20,19,7],0x5,0x40,223⟩,
  ⟨[21,19,7],0x9,0x0,218⟩,
  ⟨[22,19,7],0x9,0x0,218⟩,
  ⟨[23,19,7],0x9,0x0,218⟩,
  ⟨[24,19,7],0x8,0x0,218⟩,
  ⟨[25,19,7],0x8,0x0,218⟩,
  ⟨[26,19,7],0x8,0x0,218⟩,
  ⟨[27,19,7],0x8,0x0,218⟩,
  ⟨[20,7],0xac40a06000000000000000000000000000000000000098408c607c906ca0000000000000000000006820644060605c8058a054c048e03d000000000000003820345030702c9028c024e01d0015200920014,0x11800590c1440046081645030000783039000c0201e140e400301007871ea201080039080c0601e241680014001700024000c40031000fc01e9307a0d03f0079ce1e63c00c000a000a800050001400050000001e51401401e43c014000138000f00000000b,123⟩,
  ⟨[20,20,7],0x10500870049000b,0x2940000007ac1003000000,232⟩,
  ⟨[20,20,20,7],0x4,0x40,233⟩,
  ⟨[21,20,7],0x9,0x0,232⟩,
  ⟨[22,20,7],0x9,0x0,232⟩,
  ⟨[23,20,7],0x8,0x0,232⟩,
  ⟨[24,20,7],0x8,0x0,232⟩,
  ⟨[25,20,7],0x8,0x0,232⟩]
def gateData15 : Array RowGate := #[
  ⟨[26,20,7],0x8,0x0,232⟩,
  ⟨[27,20,7],0x7,0x0,232⟩,
  ⟨[21,7],0x2820245020701c9018b014d010f00910013,0xc000300014000500014000500014000500005000500000e,123⟩,
  ⟨[21,21,7],0x9,0x0,242⟩,
  ⟨[22,21,7],0x8,0x0,242⟩,
  ⟨[23,21,7],0x8,0x0,242⟩,
  ⟨[24,21,7],0x8,0x0,242⟩,
  ⟨[25,21,7],0x8,0x0,242⟩,
  ⟨[26,21,7],0x7,0x0,242⟩,
  ⟨[22,7],0x20401c60188014a010c00ce00900012,0x3000140005000140005000140005000010,123⟩,
  ⟨[22,22,7],0x8,0x0,249⟩,
  ⟨[23,22,7],0x8,0x0,249⟩,
  ⟨[24,22,7],0x8,0x0,249⟩,
  ⟨[25,22,7],0x7,0x0,249⟩,
  ⟨[26,22,7],0x7,0x0,249⟩,
  ⟨[23,7],0x20401c60188014a010c00ce00900012,0x3000140005000140005000140005000011,123⟩]
def gateData16 : Array RowGate := #[
  ⟨[23,23,7],0x8,0x0,255⟩,
  ⟨[24,23,7],0x7,0x0,255⟩,
  ⟨[25,23,7],0x7,0x0,255⟩,
  ⟨[26,23,7],0x7,0x0,255⟩,
  ⟨[24,7],0x1850147010900cb008d004f0011,0x140005000140005007b00,123⟩,
  ⟨[24,24,7],0x7,0x0,260⟩,
  ⟨[25,24,7],0x7,0x0,260⟩,
  ⟨[25,7],0x1c501870149010b00cd008f0011,0x5000140005000140000007b4d,123⟩,
  ⟨[25,25,7],0x7,0x0,263⟩,
  ⟨[26,7],0xe,0x140,123⟩,
  ⟨[27,7],0xd,0x0,123⟩,
  ⟨[28,7],0xd,0x0,123⟩,
  ⟨[29,7],0xd,0x0,123⟩,
  ⟨[30,7],0xc,0x0,123⟩,
  ⟨[31,7],0xc,0x0,123⟩,
  ⟨[32,7],0xc,0x0,123⟩]
def gateData17 : Array RowGate := #[
  ⟨[33,7],0xb,0x0,123⟩,
  ⟨[8],0x1f841f481f0a1ecc000000000000000000000000000000001e861e491e0b1dcd1d8f0000000000000000000000001d431d081cca1c8c1c4e1bd11b52000000000000000000001b061ac91a8b1a4d19d019121854179600000000000000001748170a16cc168f16111593149613971299000000001242120911cb114f109110130f550e570d980cda0b9c00000b470b0a0acd0a5009d209540896079806d905db04dd041e03c9038c034f02d1025401d501970159011a00dc009e005f0021,0x86c021a0086402180085c021600854007e001a402140084c02120084400490010c02104010c020f44838020d00830020b00124020a3c124020940821104900298f01b4012400192406d220700818007d001b0005200815005200811204900298901b2c80d501300064301b34809601300064501b3c8058200007fc00a1001b001fe381b001fd3c7f1005200060e0190006c401840064001b1806121fb58064001b2006140190006ca0185804c00190406cc018607e9b1f9007e000a00015c01f73c15c01f64415c00182806c0018307d550190006c1018387d170190006c301840064001b1406121f368064001b1c06141f270064001b2406161f1007c000050001401ef200140000440000000180000000000000000000000001007b80,0⟩,
  ⟨[14,8],0x1182110400000000000000000000000000000000000010c110841046100800000000000000000000000000000fc10f430f050ec70e890e4b000000000000000000000e020dc40d860d480ccb0c4d0b8f0ad10000000000000a820a440a07098a090c088e07d006d205d4049600000442040503c7038a030d028f025101930115009700580018,0xe8003e000e81017008d002330023c023200050000f040f0003c0009000240029c004c0018c0037000cc0231280b0023030080022f348b8e020008b4f22c40098007e008ac002f008a8902f008a4b02f008a0d0340089ce2263c0d000102c89502244402c000c1c040d2234c038000b0803090103c889522100880002a0087c000a00878b00000874221c00000000024001100000000b000000005000000000,273⟩,
  ⟨[14,14,8],0x341030402c60289020b018d00d000510011,0x4008e80239008e00000008dc4000008d840000000c9235380000003280000,274⟩,
  ⟨[14,14,14,8],0x14400c8004a000b,0x80001c20a80c04800701c044002d240040,275⟩,
  ⟨[14,14,14,14,8],0x8200440006,0x880022000080,276⟩,
  ⟨[14,14,14,14,14,8],0x3,0x40,277⟩,
  ⟨[15,14,14,14,8],0x5,0x80,276⟩,
  ⟨[16,14,14,14,8],0x5,0x80,276⟩,
  ⟨[17,14,14,14,8],0x4,0x40,276⟩,
  ⟨[18,14,14,14,8],0x4,0x40,276⟩,
  ⟨[19,14,14,14,8],0x4,0x40,276⟩,
  ⟨[15,14,14,8],0x10300c50047000a,0x16000202007000180009140040,275⟩,
  ⟨[15,15,14,14,8],0x5,0x80,284⟩,
  ⟨[16,15,14,14,8],0x4,0x40,284⟩,
  ⟨[17,15,14,14,8],0x4,0x40,284⟩]
def gateData18 : Array RowGate := #[
  ⟨[18,15,14,14,8],0x4,0x80,284⟩,
  ⟨[19,15,14,14,8],0x4,0x80,284⟩,
  ⟨[16,14,14,8],0x14100c50047000a,0x290002000070c01c0006080040,275⟩,
  ⟨[16,16,14,14,8],0x4,0x80,290⟩,
  ⟨[17,16,14,14,8],0x4,0x80,290⟩,
  ⟨[18,16,14,14,8],0x4,0x80,290⟩,
  ⟨[17,14,14,8],0xc40046000a,0x5800080801c0006100040,275⟩,
  ⟨[17,17,14,14,8],0x4,0x80,294⟩,
  ⟨[18,17,14,14,8],0x4,0x340,294⟩,
  ⟨[18,14,14,8],0xc40046000a,0xa40016040200007080040,275⟩,
  ⟨[18,18,14,14,8],0x4,0x340,297⟩,
  ⟨[19,14,14,8],0x7,0x40,275⟩,
  ⟨[20,14,14,8],0x7,0x40,275⟩,
  ⟨[21,14,14,8],0x7,0x40,275⟩,
  ⟨[22,14,14,8],0x6,0x40,275⟩,
  ⟨[23,14,14,8],0x6,0x40,275⟩]
def gateData19 : Array RowGate := #[
  ⟨[24,14,14,8],0x6,0x40,275⟩,
  ⟨[15,14,8],0x2830245020801ca014d00ce004f0011,0x100004002a800a900010023b2800c0003300000000140000,274⟩,
  ⟨[15,15,14,8],0x14100c50047000a,0x160001c0006100180009100040,305⟩,
  ⟨[15,15,15,14,8],0x4,0x80,306⟩,
  ⟨[16,15,15,14,8],0x4,0x80,306⟩,
  ⟨[17,15,15,14,8],0x4,0x80,306⟩,
  ⟨[18,15,15,14,8],0x4,0x80,306⟩,
  ⟨[16,15,14,8],0x14100c40047000a,0x290002000070801c0006040040,305⟩,
  ⟨[16,16,15,14,8],0x4,0x80,311⟩,
  ⟨[17,16,15,14,8],0x4,0x80,311⟩,
  ⟨[18,16,15,14,8],0x4,0x80,311⟩,
  ⟨[17,15,14,8],0x1040086000a,0x16000201007000183001000044,305⟩,
  ⟨[17,17,15,14,8],0x4,0x80,315⟩,
  ⟨[18,17,15,14,8],0x4,0x340,315⟩,
  ⟨[18,15,14,8],0x7,0x40,305⟩,
  ⟨[19,15,14,8],0x7,0x40,305⟩]
def gateData20 : Array RowGate := #[
  ⟨[20,15,14,8],0x7,0x40,305⟩,
  ⟨[21,15,14,8],0x6,0x40,305⟩,
  ⟨[22,15,14,8],0x6,0x40,305⟩,
  ⟨[23,15,14,8],0x6,0x40,305⟩,
  ⟨[16,14,8],0x20201c401870149010b00ce004e0010,0x100004002b000ab008f4023c000000000200000,274⟩,
  ⟨[16,16,14,8],0x840046000a,0x80001c1006000040,324⟩,
  ⟨[16,16,16,14,8],0x4,0x80,325⟩,
  ⟨[17,16,16,14,8],0x4,0x80,325⟩,
  ⟨[18,16,16,14,8],0x4,0x340,325⟩,
  ⟨[17,16,14,8],0xc400460009,0x250001c0006080040,324⟩,
  ⟨[17,17,16,14,8],0x4,0x80,329⟩,
  ⟨[18,16,14,8],0x7,0x40,324⟩,
  ⟨[19,16,14,8],0x7,0x40,324⟩,
  ⟨[20,16,14,8],0x6,0x40,324⟩,
  ⟨[21,16,14,8],0x6,0x40,324⟩,
  ⟨[22,16,14,8],0x6,0x40,324⟩]
def gateData21 : Array RowGate := #[
  ⟨[23,16,14,8],0x6,0x40,324⟩,
  ⟨[17,14,8],0x20101c401870149010b00cd004e000f,0x100004002b800ad008f80004000000000280000,274⟩,
  ⟨[17,17,14,8],0xc400460008,0x2000070c01c0006040040,337⟩,
  ⟨[17,17,17,14,8],0x3,0x40,338⟩,
  ⟨[18,17,14,8],0x7,0x40,337⟩,
  ⟨[19,17,14,8],0x6,0x40,337⟩,
  ⟨[20,17,14,8],0x6,0x40,337⟩,
  ⟨[21,17,14,8],0x6,0x40,337⟩,
  ⟨[22,17,14,8],0x6,0x40,337⟩,
  ⟨[23,17,14,8],0x5,0x40,337⟩,
  ⟨[18,14,8],0x144010600c8008a004c000e,0x40000c00030000c0000000000,274⟩,
  ⟨[18,18,14,8],0x6,0x40,346⟩,
  ⟨[19,18,14,8],0x6,0x40,346⟩,
  ⟨[20,18,14,8],0x6,0x40,346⟩,
  ⟨[21,18,14,8],0x6,0x40,346⟩,
  ⟨[22,18,14,8],0x5,0x40,346⟩]
def gateData22 : Array RowGate := #[
  ⟨[19,14,8],0x143010500c70089004b000d,0x30000c0003000000000000000,274⟩,
  ⟨[19,19,14,8],0x6,0x40,352⟩,
  ⟨[20,19,14,8],0x6,0x40,352⟩,
  ⟨[21,19,14,8],0x5,0x40,352⟩,
  ⟨[22,19,14,8],0x5,0x40,352⟩,
  ⟨[20,14,8],0x10500c70089004b000d,0xc00030000c0000000000,274⟩,
  ⟨[20,20,14,8],0x5,0x40,357⟩,
  ⟨[21,20,14,8],0x5,0x40,357⟩,
  ⟨[22,20,14,8],0x5,0x40,357⟩,
  ⟨[21,14,8],0x10400c60088004a000c,0xc0003000000000000000,274⟩,
  ⟨[21,21,14,8],0x5,0x40,361⟩,
  ⟨[22,14,8],0xa,0x0,274⟩,
  ⟨[23,14,8],0xa,0x0,274⟩,
  ⟨[24,14,8],0x9,0x0,274⟩,
  ⟨[25,14,8],0x9,0x0,274⟩,
  ⟨[26,14,8],0x9,0x0,274⟩]
def gateData23 : Array RowGate := #[
  ⟨[27,14,8],0x9,0x0,274⟩,
  ⟨[28,14,8],0x8,0x0,274⟩,
  ⟨[15,8],0xf4200000000000000000000000000000000000000000f030ec50e87000000000000000000000000000000000e420e040dc60d880d4a000000000000000000000d010cc30c850c470c090b8b0b0d0a500000000000000a0109c40986094808cb084d078f06d10593049400000442040403c7038a030c028e021001d20114009600560017,0x680095402540094c005c00170005c000c4003f00138004e000cc025200100002300944a02300940c0230093ce24e3c0840069001a4024d000dc024c280dc024b300b0024a34924e02c00920f24740038000b14030b07f44041200f00038100b1c030d2460091402440090c000000908300500904b00a00900e23f00000000020000f00000000a000000000,273⟩,
  ⟨[15,15,8],0x20201c401870149010b008e004e0010,0x1000040096402580095c0000009589000000000,370⟩,
  ⟨[15,15,15,8],0x14100c40047000a,0x80001c00060c01800090c0040,371⟩,
  ⟨[15,15,15,15,8],0x4,0x80,372⟩,
  ⟨[16,15,15,15,8],0x4,0x80,372⟩,
  ⟨[17,15,15,15,8],0x4,0x80,372⟩,
  ⟨[18,15,15,15,8],0x4,0x80,372⟩,
  ⟨[16,15,15,8],0x840046000a,0x80001c1006000040,371⟩,
  ⟨[16,16,15,15,8],0x4,0x80,377⟩,
  ⟨[17,16,15,15,8],0x4,0x80,377⟩,
  ⟨[18,16,15,15,8],0x4,0x340,377⟩,
  ⟨[17,15,15,8],0xc400460009,0x250001c0006080040,371⟩,
  ⟨[17,17,15,15,8],0x4,0x80,381⟩,
  ⟨[18,15,15,8],0x7,0x40,371⟩]
def gateData24 : Array RowGate := #[
  ⟨[19,15,15,8],0x7,0x40,371⟩,
  ⟨[20,15,15,8],0x6,0x40,371⟩,
  ⟨[21,15,15,8],0x6,0x40,371⟩,
  ⟨[22,15,15,8],0x6,0x40,371⟩,
  ⟨[23,15,15,8],0x6,0x40,371⟩,
  ⟨[16,15,8],0x20101c401860149010b008e004e000f,0x10025e00974025c0096c000300968b003000000,370⟩,
  ⟨[16,16,15,8],0xc400460009,0x12000180009140040,389⟩,
  ⟨[16,16,16,15,8],0x4,0x80,390⟩,
  ⟨[17,16,16,15,8],0x4,0x80,390⟩,
  ⟨[17,16,15,8],0xc400460008,0x250001c0006040040,389⟩,
  ⟨[17,17,16,15,8],0x3,0x40,393⟩,
  ⟨[18,16,15,8],0x7,0x40,389⟩,
  ⟨[19,16,15,8],0x6,0x40,389⟩,
  ⟨[20,16,15,8],0x6,0x40,389⟩,
  ⟨[21,16,15,8],0x6,0x40,389⟩,
  ⟨[22,16,15,8],0x6,0x40,389⟩]
def gateData25 : Array RowGate := #[
  ⟨[23,16,15,8],0x5,0x40,389⟩,
  ⟨[17,15,8],0x1840146010800cb008d004e000e,0x98c02620098402600097c0003000000,370⟩,
  ⟨[17,17,15,8],0x8400460008,0x2000070814c3006000040,401⟩,
  ⟨[17,17,17,15,8],0x3,0x40,402⟩,
  ⟨[18,17,15,8],0x6,0x40,401⟩,
  ⟨[19,17,15,8],0x6,0x40,401⟩,
  ⟨[20,17,15,8],0x6,0x40,401⟩,
  ⟨[21,17,15,8],0x6,0x40,401⟩,
  ⟨[22,17,15,8],0x5,0x40,401⟩,
  ⟨[18,15,8],0x143010500c70089004b000d,0x40000c00030000c0000000000,370⟩,
  ⟨[18,18,15,8],0x6,0x40,409⟩,
  ⟨[19,18,15,8],0x6,0x40,409⟩,
  ⟨[20,18,15,8],0x6,0x40,409⟩,
  ⟨[21,18,15,8],0x5,0x40,409⟩,
  ⟨[22,18,15,8],0x5,0x40,409⟩,
  ⟨[19,15,8],0x143010500c70089004b000d,0x40001000040000c0000000000,370⟩]
def gateData26 : Array RowGate := #[
  ⟨[19,19,15,8],0x6,0x40,415⟩,
  ⟨[20,19,15,8],0x5,0x40,415⟩,
  ⟨[21,19,15,8],0x5,0x40,415⟩,
  ⟨[22,19,15,8],0x5,0x40,415⟩,
  ⟨[20,15,8],0x10400c60088004a000c,0xc00030000c0000000000,370⟩,
  ⟨[20,20,15,8],0x5,0x40,420⟩,
  ⟨[21,20,15,8],0x5,0x40,420⟩,
  ⟨[21,15,8],0x10400c60088004a000c,0x1000030000c0000000000,370⟩,
  ⟨[21,21,15,8],0x5,0x40,423⟩,
  ⟨[22,15,8],0xa,0x0,370⟩,
  ⟨[23,15,8],0x9,0x0,370⟩,
  ⟨[24,15,8],0x9,0x0,370⟩,
  ⟨[25,15,8],0x9,0x0,370⟩,
  ⟨[26,15,8],0x9,0x0,370⟩,
  ⟨[27,15,8],0x8,0x0,370⟩,
  ⟨[28,15,8],0x8,0x0,370⟩]
def gateData27 : Array RowGate := #[
  ⟨[16,8],0xf4100000000000000000000000000000000000000000f010ec40e86000000000000000000000000000000000e410e030dc50d870d490000000000000000000000000cc20c840c460c080b8a0b0c0a4e0000000000000a0109c30985094808ca084c07ce0710065205540000050104c404860449040b034e02d00211015400d500550017,0xaf000e80278009dc008000230008000178006600128027604080003c000f00024009d49024009d0b031009ccc2723407c00370018c0271000cc0270240cc026f2c0b0026e34080026d389b0f02000030f26b4403c000e1802cc00c4400c026a000a80269009a000000099c626634014026530000026424001000500000b000480000000180000000080000,273⟩,
  ⟨[16,16,8],0x20401c60188010b00cd004e000f,0x9f4027c009ec0003009e862790000c0000340000,432⟩,
  ⟨[16,16,16,8],0x10400860009,0x480006000244001000045,433⟩,
  ⟨[16,16,16,16,8],0x4,0x80,434⟩,
  ⟨[17,16,16,16,8],0x3,0x40,434⟩,
  ⟨[17,16,16,8],0x8400460008,0x2000070814c3006000040,433⟩,
  ⟨[17,17,16,16,8],0x3,0x40,437⟩,
  ⟨[18,16,16,8],0x6,0x40,433⟩,
  ⟨[19,16,16,8],0x6,0x40,433⟩,
  ⟨[20,16,16,8],0x6,0x40,433⟩,
  ⟨[21,16,16,8],0x6,0x40,433⟩,
  ⟨[22,16,16,8],0x5,0x40,433⟩,
  ⟨[17,16,8],0x143010500c70089004b000d,0x40001000040000c0000000000,432⟩,
  ⟨[17,17,16,8],0x6,0x40,444⟩,
  ⟨[18,17,16,8],0x6,0x40,444⟩,
  ⟨[19,17,16,8],0x6,0x40,444⟩]
def gateData28 : Array RowGate := #[
  ⟨[20,17,16,8],0x6,0x40,444⟩,
  ⟨[21,17,16,8],0x5,0x40,444⟩,
  ⟨[22,17,16,8],0x5,0x40,444⟩,
  ⟨[18,16,8],0x143010500c70089004b000d,0x40001000040000c0000000000,432⟩,
  ⟨[18,18,16,8],0x6,0x40,451⟩,
  ⟨[19,18,16,8],0x6,0x40,451⟩,
  ⟨[20,18,16,8],0x5,0x40,451⟩,
  ⟨[21,18,16,8],0x5,0x40,451⟩,
  ⟨[22,18,16,8],0x5,0x40,451⟩,
  ⟨[19,16,8],0x10400c60088004a000c,0x1000040000c0000000000,432⟩,
  ⟨[19,19,16,8],0x5,0x40,457⟩,
  ⟨[20,19,16,8],0x5,0x40,457⟩,
  ⟨[21,19,16,8],0x5,0x40,457⟩,
  ⟨[20,16,8],0x10400c60088004a000c,0x1000040000c0000000000,432⟩,
  ⟨[20,20,16,8],0x5,0x40,461⟩,
  ⟨[21,20,16,8],0x5,0x40,461⟩]
def gateData29 : Array RowGate := #[
  ⟨[21,16,8],0x10400c60088004a000c,0x1000040000c0000000000,432⟩,
  ⟨[21,21,16,8],0x5,0x40,464⟩,
  ⟨[22,16,8],0x9,0x0,432⟩,
  ⟨[23,16,8],0x9,0x0,432⟩,
  ⟨[24,16,8],0x9,0x0,432⟩,
  ⟨[25,16,8],0x9,0x0,432⟩,
  ⟨[26,16,8],0x8,0x0,432⟩,
  ⟨[27,16,8],0x8,0x0,432⟩,
  ⟨[28,16,8],0x8,0x0,432⟩,
  ⟨[17,8],0xb820b040000000000000000000000000000000000000ac20a840a460a08000000000000000000000000000009c2094409070848080a078c0000000000000000074206c406860648060a05cc054e04d0045200000000040203c50387034a02cc028e02100192011200930015,0x118005100118207b00a14006e00238001400068001408170001c000682014180c4003f00a10b028000a0001f0c0cc002c0010000200008c02833408c02823c08c000b3c00c0281000a8000a000140280289fc0005009f8a00500000e00000000a000000005000000001,273⟩,
  ⟨[17,17,8],0x143010500c70089004b000d,0x400a20028700a180000000000,473⟩,
  ⟨[17,17,17,8],0x6,0x40,474⟩,
  ⟨[18,17,17,8],0x6,0x40,474⟩,
  ⟨[19,17,17,8],0x6,0x40,474⟩,
  ⟨[20,17,17,8],0x5,0x40,474⟩,
  ⟨[21,17,17,8],0x5,0x40,474⟩]
def gateData30 : Array RowGate := #[
  ⟨[22,17,17,8],0x5,0x40,474⟩,
  ⟨[18,17,8],0x143010500c70089004b000d,0x400a2c028a00a240000000000,473⟩,
  ⟨[18,18,17,8],0x6,0x40,481⟩,
  ⟨[19,18,17,8],0x5,0x40,481⟩,
  ⟨[20,18,17,8],0x5,0x40,481⟩,
  ⟨[21,18,17,8],0x5,0x40,481⟩,
  ⟨[19,17,8],0x10400c60088004a000c,0xa38028d00a300000000000,473⟩,
  ⟨[19,19,17,8],0x5,0x40,486⟩,
  ⟨[20,19,17,8],0x5,0x40,486⟩,
  ⟨[21,19,17,8],0x5,0x40,486⟩,
  ⟨[20,17,8],0x10400c60088004a000c,0xa44029000a3c0000000000,473⟩,
  ⟨[20,20,17,8],0x5,0x40,490⟩,
  ⟨[21,20,17,8],0x5,0x40,490⟩,
  ⟨[21,17,8],0x9,0x0,473⟩,
  ⟨[22,17,8],0x9,0x0,473⟩,
  ⟨[23,17,8],0x9,0x0,473⟩]
def gateData31 : Array RowGate := #[
  ⟨[24,17,8],0x9,0x0,473⟩,
  ⟨[25,17,8],0x8,0x0,473⟩,
  ⟨[26,17,8],0x8,0x0,473⟩,
  ⟨[27,17,8],0x8,0x0,473⟩,
  ⟨[18,8],0xf010e830000000000000000000000000000000000000e410d830d450d0700000000000000000000000000000c430bc40b060a480989088b000000000000000008020744070606c8068a060c058e04d003d20000000003810344030602c9028b024d020e0191011300930015,0x13c00580013c107c00120004204a84207c00288001c0006812a008070001a0c05c001c04068501700070329f1c078001704070501e0005c301c1ca78a05f000a0105f000a0229d0ca70029b00100002300a68b02300a64d02400a60e2973c09002963ca5502944400c0004000a8029300028000a00014000000a48900500000d000000009000000005,273⟩,
  ⟨[18,18,8],0x10400c60088004a000c,0x1002a300a880000000000,500⟩,
  ⟨[18,18,18,8],0x5,0x40,501⟩,
  ⟨[19,18,18,8],0x5,0x40,501⟩,
  ⟨[20,18,18,8],0x5,0x40,501⟩,
  ⟨[21,18,18,8],0x5,0x40,501⟩,
  ⟨[19,18,8],0x10400c60088004a000c,0xa9802a500a900000000000,500⟩,
  ⟨[19,19,18,8],0x5,0x40,506⟩,
  ⟨[20,19,18,8],0x5,0x40,506⟩,
  ⟨[21,19,18,8],0x5,0x40,506⟩,
  ⟨[20,18,8],0x10400c60088004a000c,0xaa402a800a9c0000000000,500⟩,
  ⟨[20,20,18,8],0x5,0x40,510⟩]
def gateData32 : Array RowGate := #[
  ⟨[21,18,8],0x9,0x0,500⟩,
  ⟨[22,18,8],0x9,0x0,500⟩,
  ⟨[23,18,8],0x9,0x0,500⟩,
  ⟨[24,18,8],0x8,0x0,500⟩,
  ⟨[25,18,8],0x8,0x0,500⟩,
  ⟨[26,18,8],0x8,0x0,500⟩,
  ⟨[27,18,8],0x8,0x0,500⟩,
  ⟨[19,8],0xc040b46000000000000000000000000000000000b020a8409c708c9080a000000000000000007c10743070506c70689060b058d04cf03d100000000000003820346030802ca028d020f0191011400920014,0x3e000e83050000f8203a1405c001e0005c101e0005c32b8180c0001e0805c52b7200c0001e1005c72b60012802b5080f0003c000f0002400ad0a02400accc03100ac8d2b1380c402b038abcf2ae4000c002a00014000a00ab4000500ab0e00500aacb00000aa8900000000b000000008,273⟩,
  ⟨[19,19,8],0x10400c60088004a000c,0xaec02ba00ae40000000000,519⟩,
  ⟨[19,19,19,8],0x5,0x40,520⟩,
  ⟨[20,19,19,8],0x5,0x40,520⟩,
  ⟨[20,19,8],0xc500870049000b,0xa500af00000000000,519⟩,
  ⟨[20,20,19,8],0x4,0x40,523⟩,
  ⟨[21,19,8],0x9,0x0,519⟩,
  ⟨[22,19,8],0x9,0x0,519⟩,
  ⟨[23,19,8],0x8,0x0,519⟩]
def gateData33 : Array RowGate := #[
  ⟨[24,19,8],0x8,0x0,519⟩,
  ⟨[25,19,8],0x8,0x0,519⟩,
  ⟨[26,19,8],0x8,0x0,519⟩,
  ⟨[27,19,8],0x7,0x0,519⟩,
  ⟨[20,8],0xc420b85000000000000000000000000000000000b410ac409c608c8078a00000000000000000000070206c406860648060a058c050e041000000000000003c103830346030802cb028d0210015200910013,0x4600144004604164401e000c002c8080e400300407842c7140e400300c07862c61c1080039040c0501e20b14905a00b10107a00170005c00090003100b0cb03100b08d03f00b04d2c038afcf0030000c000500014000500014000000af8900000af4800044014000134000e00000000a,273⟩,
  ⟨[20,20,8],0xc400860048000a,0x2ca00b240000000000,532⟩,
  ⟨[20,20,20,8],0x4,0x40,533⟩,
  ⟨[21,20,8],0x9,0x0,532⟩,
  ⟨[22,20,8],0x8,0x0,532⟩,
  ⟨[23,20,8],0x8,0x0,532⟩,
  ⟨[24,20,8],0x8,0x0,532⟩,
  ⟨[25,20,8],0x8,0x0,532⟩,
  ⟨[26,20,8],0x7,0x0,532⟩,
  ⟨[21,8],0x244020601c8018a014c010e00900012,0xc000500014000500014000500004f00000000d,273⟩,
  ⟨[21,21,8],0x8,0x0,541⟩,
  ⟨[22,21,8],0x8,0x0,541⟩]
def gateData34 : Array RowGate := #[
  ⟨[23,21,8],0x8,0x0,541⟩,
  ⟨[24,21,8],0x8,0x0,541⟩,
  ⟨[25,21,8],0x7,0x0,541⟩,
  ⟨[26,21,8],0x7,0x0,541⟩,
  ⟨[22,8],0x20401c60188014a010c00ce00900012,0x300014000500014000500014000500000f,273⟩,
  ⟨[22,22,8],0x8,0x0,548⟩,
  ⟨[23,22,8],0x8,0x0,548⟩,
  ⟨[24,22,8],0x7,0x0,548⟩,
  ⟨[25,22,8],0x7,0x0,548⟩,
  ⟨[26,22,8],0x7,0x0,548⟩,
  ⟨[23,8],0x1c501870149010b00cd008f0011,0x3000140005000140005000010,273⟩,
  ⟨[23,23,8],0x7,0x0,554⟩,
  ⟨[24,23,8],0x7,0x0,554⟩,
  ⟨[25,23,8],0x7,0x0,554⟩,
  ⟨[24,8],0x1850147010900cb008d004f0011,0x140005000140005000140,273⟩,
  ⟨[24,24,8],0x7,0x0,558⟩]
def gateData35 : Array RowGate := #[
  ⟨[25,24,8],0x7,0x0,558⟩,
  ⟨[25,8],0x146010800ca008c004e0010,0x3000140005000140,273⟩,
  ⟨[25,25,8],0x6,0x0,561⟩,
  ⟨[26,8],0xd,0x0,273⟩,
  ⟨[27,8],0xd,0x0,273⟩,
  ⟨[28,8],0xd,0x0,273⟩,
  ⟨[29,8],0xc,0x0,273⟩,
  ⟨[30,8],0xc,0x0,273⟩,
  ⟨[31,8],0xc,0x0,273⟩,
  ⟨[32,8],0xb,0x0,273⟩,
  ⟨[33,8],0xb,0x0,273⟩,
  ⟨[9],0x1f021ec61e891e4b000000000000000000000000000000001e041dc81d8a1d4c1d0e0000000000000000000000001cc11c861c491c0b1bcd1b8f1b50000000000000000000001b051ac81a8a1a4c1a0e1990191218550000000000000000180717c9178b174d16d01612155414561358000000000000130812ca128d120f115210d40fd60ed80e190cdb00000c860c490c0c0b8f0ad10a54099508d707d906da05dc04de0488044b040e03d00353029501d70198011a00db009d005f0020,0xbfc02fe00bf402fc00bec02fa00be402f80023402f700bd802f500bd00069000bc003400bcc02f200bc400b00010c004300bc0f03d00bbd103d00bb9301950bb402ec00bac00b00012402ea3c10c02e940ba1104300b9d22e64c10c02e534064e2e45404000131c06502e35cb8802e100b80005400b7ce04900b7902dd44124001b3804c00191806d02dc5404c00192006d22db5c04c00192806d40100004c20193006d62da68b6402d8001f4006c00b5ce05400b58f2d540148001848148001b2406140190006cb0185804c00190806cd0186004c00191006cf2d46404c00191806d12d36c04c00192006d32d27424002d100b4000050001402cf48014000038b3940000000042cd58000000000b30a0000000002cb000000,0⟩,
  ⟨[12,9],0x1302000000000000000000000000000000000000000012c112431204000000000000000000000000000000000000118211041086104800000000000000000000000000000fc20f850f460ec90e4b0d8e00000000000000000d410d030cc50c880c4a0c0c0b4f0a9009920000000000000943090508c8088b080d078f069105930495039700000342030502c8028b024d020f01d1015400d5009700590019,0x42000e4101a00070001a08070000f00038100f00038300f00c505023001340313040bc0034000dc0312200b00311280b0031030c3cd30e000d4030d00c300035000d4003d00c2cd30a380d000b23804cf00b0003030102804d1309002c40032000c8003200c20c03200c1ce0100004c601938c1900100004c801940155200c00040201328065200c00040401330065430500c10030300028000a00c080301000000300480000000280000000000000,571⟩,
  ⟨[12,12,9],0x383034602c8028a01cd014f00d100530013,0x10031a0000c03190cc6000030000c93172c00003160800003153400000030c0000,572⟩,
  ⟨[12,12,12,9],0x24301c7010a004d000e,0x2000070801c0056040180009081803009000b45081240040,573⟩,
  ⟨[12,12,12,12,9],0x8400470009,0x880022000080,574⟩]
def gateData36 : Array RowGate := #[
  ⟨[12,12,12,12,12,9],0x430005,0x6a000080,575⟩,
  ⟨[12,12,12,12,12,12,9],0x2,0x40,576⟩,
  ⟨[13,12,12,12,12,12,9],0x2,0x40,576⟩,
  ⟨[13,12,12,12,12,9],0x4,0x80,575⟩,
  ⟨[14,12,12,12,12,9],0x4,0x80,575⟩,
  ⟨[15,12,12,12,12,9],0x4,0x80,575⟩,
  ⟨[16,12,12,12,12,9],0x3,0x40,575⟩,
  ⟨[17,12,12,12,12,9],0x3,0x40,575⟩,
  ⟨[13,12,12,12,9],0x8300450008,0x9c0027000080,574⟩,
  ⟨[13,13,12,12,12,9],0x4,0x80,584⟩,
  ⟨[14,13,12,12,12,9],0x4,0x80,584⟩,
  ⟨[15,13,12,12,12,9],0x3,0x40,584⟩,
  ⟨[16,13,12,12,12,9],0x3,0x40,584⟩,
  ⟨[14,12,12,12,9],0x8300450007,0xb80027000080,574⟩,
  ⟨[14,14,12,12,12,9],0x3,0x40,589⟩,
  ⟨[15,14,12,12,12,9],0x3,0x40,589⟩]
def gateData37 : Array RowGate := #[
  ⟨[16,14,12,12,12,9],0x3,0x40,589⟩,
  ⟨[15,12,12,12,9],0x8100440007,0x18001d000080,574⟩,
  ⟨[15,15,12,12,12,9],0x3,0x80,593⟩,
  ⟨[16,15,12,12,12,9],0x3,0x80,593⟩,
  ⟨[16,12,12,12,9],0x6,0x80,574⟩,
  ⟨[17,12,12,12,9],0x5,0x40,574⟩,
  ⟨[18,12,12,12,9],0x5,0x40,574⟩,
  ⟨[19,12,12,12,9],0x5,0x80,574⟩,
  ⟨[20,12,12,12,9],0x5,0x80,574⟩,
  ⟨[21,12,12,12,9],0x5,0x80,574⟩,
  ⟨[13,12,12,9],0x1c20186010a004b000d,0x3b000480011002cc900600024102d200040,573⟩,
  ⟨[13,13,12,12,9],0x8300450008,0xb80027000080,602⟩,
  ⟨[13,13,13,12,12,9],0x4,0x80,603⟩,
  ⟨[14,13,13,12,12,9],0x3,0x40,603⟩,
  ⟨[15,13,13,12,12,9],0x3,0x40,603⟩,
  ⟨[16,13,13,12,12,9],0x3,0x40,603⟩]
def gateData38 : Array RowGate := #[
  ⟨[14,13,12,12,9],0x8300450007,0xb80027000080,602⟩,
  ⟨[14,14,13,12,12,9],0x3,0x40,608⟩,
  ⟨[15,14,13,12,12,9],0x3,0x40,608⟩,
  ⟨[16,14,13,12,12,9],0x3,0x40,608⟩,
  ⟨[15,13,12,12,9],0x8100440007,0x24001d000080,602⟩,
  ⟨[15,15,13,12,12,9],0x3,0x80,612⟩,
  ⟨[16,13,12,12,9],0x5,0x80,602⟩,
  ⟨[17,13,12,12,9],0x5,0x80,602⟩,
  ⟨[18,13,12,12,9],0x5,0x80,602⟩,
  ⟨[19,13,12,12,9],0x5,0x80,602⟩,
  ⟨[20,13,12,12,9],0x5,0x80,602⟩,
  ⟨[14,12,12,9],0xc50088004b000d,0x580071040480011000040,573⟩,
  ⟨[14,14,12,12,9],0x8100440007,0x24002e000080,619⟩,
  ⟨[14,14,14,12,12,9],0x3,0x80,620⟩,
  ⟨[15,14,14,12,12,9],0x3,0x80,620⟩,
  ⟨[15,14,12,12,9],0x8100440007,0x24002e000080,619⟩]
def gateData39 : Array RowGate := #[
  ⟨[15,15,14,12,12,9],0x3,0x80,623⟩,
  ⟨[16,14,12,12,9],0x5,0x80,619⟩,
  ⟨[17,14,12,12,9],0x5,0x80,619⟩,
  ⟨[18,14,12,12,9],0x5,0x80,619⟩,
  ⟨[19,14,12,12,9],0x5,0x80,619⟩,
  ⟨[20,14,12,12,9],0x4,0x40,619⟩,
  ⟨[15,12,12,9],0x2040148004b000d,0xa400160417420080001c30531401c0006080248070240040,573⟩,
  ⟨[15,15,12,12,9],0x8100440007,0x24002e000080,630⟩,
  ⟨[15,15,15,12,12,9],0x3,0x80,631⟩,
  ⟨[16,15,12,12,9],0x5,0x80,630⟩,
  ⟨[17,15,12,12,9],0x5,0x80,630⟩,
  ⟨[18,15,12,12,9],0x5,0x80,630⟩,
  ⟨[19,15,12,12,9],0x4,0x40,630⟩,
  ⟨[20,15,12,12,9],0x4,0x40,630⟩,
  ⟨[16,12,12,9],0x14200c50048000b,0x640005800080401c0006140040,573⟩,
  ⟨[16,16,12,12,9],0x5,0x80,638⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,16,12,12,9],0x5,0x80,638⟩,
  ⟨[18,16,12,12,9],0x4,0x80,638⟩,
  ⟨[19,16,12,12,9],0x4,0x80,638⟩,
  ⟨[17,12,12,9],0x10100c50047000a,0x2440016000200007080040,573⟩,
  ⟨[17,17,12,12,9],0x4,0x80,643⟩,
  ⟨[18,17,12,12,9],0x4,0x80,643⟩,
  ⟨[19,17,12,12,9],0x4,0x80,643⟩,
  ⟨[18,12,12,9],0xc50047000b,0xa40016100200007140040,573⟩,
  ⟨[18,18,12,12,9],0x4,0x340,647⟩,
  ⟨[19,18,12,12,9],0x4,0x340,647⟩,
  ⟨[19,12,12,9],0x8,0x40,573⟩,
  ⟨[20,12,12,9],0x8,0x40,573⟩,
  ⟨[21,12,12,9],0x7,0x40,573⟩,
  ⟨[22,12,12,9],0x7,0x40,573⟩,
  ⟨[23,12,12,9],0x7,0x40,573⟩,
  ⟨[24,12,12,9],0x7,0x40,573⟩]
def gateData41 : Array RowGate := #[
  ⟨[25,12,12,9],0x6,0x40,573⟩,
  ⟨[13,12,9],0x30302c502870249020c018e00d100530013,0x1000040001000040001000040000cd00000000431b3800000031c0000,572⟩,
  ⟨[13,13,12,9],0x141010500c9004b000d,0x1600048001100024002d1c0040,657⟩,
  ⟨[13,13,13,12,9],0x8300450007,0x880022000080,658⟩,
  ⟨[13,13,13,13,12,9],0x3,0x40,659⟩,
  ⟨[14,13,13,13,12,9],0x3,0x40,659⟩,
  ⟨[15,13,13,13,12,9],0x3,0x40,659⟩,
  ⟨[16,13,13,13,12,9],0x3,0x40,659⟩,
  ⟨[14,13,13,12,9],0x8100440007,0x240027000080,658⟩,
  ⟨[14,14,13,13,12,9],0x3,0x80,664⟩,
  ⟨[15,14,13,13,12,9],0x3,0x80,664⟩,
  ⟨[15,13,13,12,9],0x8100440007,0x240027000080,658⟩,
  ⟨[15,15,13,13,12,9],0x3,0x80,667⟩,
  ⟨[16,13,13,12,9],0x5,0x80,658⟩,
  ⟨[17,13,13,12,9],0x5,0x80,658⟩,
  ⟨[18,13,13,12,9],0x5,0x80,658⟩]
def gateData42 : Array RowGate := #[
  ⟨[19,13,13,12,9],0x5,0x80,658⟩,
  ⟨[20,13,13,12,9],0x4,0x40,658⟩,
  ⟨[14,13,12,9],0xc40088004b000d,0x25000480011000040,657⟩,
  ⟨[14,14,13,12,9],0x8100440007,0x240022000080,674⟩,
  ⟨[14,14,14,13,12,9],0x3,0x80,675⟩,
  ⟨[15,14,14,13,12,9],0x3,0x80,675⟩,
  ⟨[15,14,13,12,9],0x8100440007,0x24002e000080,674⟩,
  ⟨[15,15,14,13,12,9],0x3,0x80,678⟩,
  ⟨[16,14,13,12,9],0x5,0x80,674⟩,
  ⟨[17,14,13,12,9],0x5,0x80,674⟩,
  ⟨[18,14,13,12,9],0x5,0x80,674⟩,
  ⟨[19,14,13,12,9],0x4,0x40,674⟩,
  ⟨[20,14,13,12,9],0x4,0x40,674⟩,
  ⟨[15,13,12,9],0x18301050048000b,0xec00080001c20070001810091c0040,657⟩,
  ⟨[15,15,13,12,9],0x5,0x80,685⟩,
  ⟨[16,15,13,12,9],0x5,0x80,685⟩]
def gateData43 : Array RowGate := #[
  ⟨[17,15,13,12,9],0x5,0x80,685⟩,
  ⟨[18,15,13,12,9],0x4,0x80,685⟩,
  ⟨[19,15,13,12,9],0x4,0x80,685⟩,
  ⟨[16,13,12,9],0x10200c50048000b,0x64000a410080001c0006100040,657⟩,
  ⟨[16,16,13,12,9],0x5,0x80,691⟩,
  ⟨[17,16,13,12,9],0x4,0x80,691⟩,
  ⟨[18,16,13,12,9],0x4,0x80,691⟩,
  ⟨[19,16,13,12,9],0x4,0x80,691⟩,
  ⟨[17,13,12,9],0x1050047000b,0x160002040080001c1006180040,657⟩,
  ⟨[17,17,13,12,9],0x4,0x340,696⟩,
  ⟨[18,17,13,12,9],0x4,0x340,696⟩,
  ⟨[19,17,13,12,9],0x4,0x340,696⟩,
  ⟨[18,13,12,9],0xc50047000a,0x82000200007100040,657⟩,
  ⟨[18,18,13,12,9],0x4,0x340,700⟩,
  ⟨[19,13,12,9],0x8,0x40,657⟩,
  ⟨[20,13,12,9],0x7,0x40,657⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,13,12,9],0x7,0x40,657⟩,
  ⟨[22,13,12,9],0x7,0x40,657⟩,
  ⟨[23,13,12,9],0x7,0x40,657⟩,
  ⟨[24,13,12,9],0x6,0x40,657⟩,
  ⟨[14,12,9],0x2820244020601c9018b010e00d000520012,0x10000400010031e00010000300c74a31c0000000032c0000,572⟩,
  ⟨[14,14,12,9],0xc40087004a000c,0x25000480011000040,708⟩,
  ⟨[14,14,14,12,9],0x8100440007,0xb40022000080,709⟩,
  ⟨[14,14,14,14,12,9],0x3,0x80,710⟩,
  ⟨[15,14,14,14,12,9],0x3,0x80,710⟩,
  ⟨[15,14,14,12,9],0x5,0x80,709⟩,
  ⟨[16,14,14,12,9],0x5,0x80,709⟩,
  ⟨[17,14,14,12,9],0x5,0x80,709⟩,
  ⟨[18,14,14,12,9],0x4,0x40,709⟩,
  ⟨[19,14,14,12,9],0x4,0x40,709⟩,
  ⟨[15,14,12,9],0x14300c50048000b,0x3b000200007040180009180040,708⟩,
  ⟨[15,15,14,12,9],0x5,0x80,718⟩]
def gateData45 : Array RowGate := #[
  ⟨[16,15,14,12,9],0x5,0x80,718⟩,
  ⟨[17,15,14,12,9],0x4,0x40,718⟩,
  ⟨[18,15,14,12,9],0x4,0x80,718⟩,
  ⟨[19,15,14,12,9],0x4,0x80,718⟩,
  ⟨[16,14,12,9],0x14100c50047000a,0x290002000071001c00060c0040,708⟩,
  ⟨[16,16,14,12,9],0x4,0x80,724⟩,
  ⟨[17,16,14,12,9],0x4,0x80,724⟩,
  ⟨[18,16,14,12,9],0x4,0x80,724⟩,
  ⟨[19,16,14,12,9],0x4,0x80,724⟩,
  ⟨[17,14,12,9],0xc50047000a,0x3b0001c0006140040,708⟩,
  ⟨[17,17,14,12,9],0x4,0x340,729⟩,
  ⟨[18,17,14,12,9],0x4,0x340,729⟩,
  ⟨[18,14,12,9],0xc40046000a,0xa400160802000070c0040,708⟩,
  ⟨[18,18,14,12,9],0x4,0x340,732⟩,
  ⟨[19,14,12,9],0x7,0x40,708⟩,
  ⟨[20,14,12,9],0x7,0x40,708⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,14,12,9],0x7,0x40,708⟩,
  ⟨[22,14,12,9],0x7,0x40,708⟩,
  ⟨[23,14,12,9],0x6,0x40,708⟩,
  ⟨[24,14,12,9],0x6,0x40,708⟩,
  ⟨[15,12,9],0x243020601c8018a014d008f004f0011,0x4002d400b400010031f0000000002c00cd000000000,572⟩,
  ⟨[15,15,12,9],0x10100c50047000a,0x580007000180009140040,740⟩,
  ⟨[15,15,15,12,9],0x5,0x80,741⟩,
  ⟨[16,15,15,12,9],0x4,0x80,741⟩,
  ⟨[17,15,15,12,9],0x4,0x80,741⟩,
  ⟨[18,15,15,12,9],0x4,0x80,741⟩,
  ⟨[19,15,15,12,9],0x4,0x80,741⟩,
  ⟨[16,15,12,9],0x14100c50047000a,0x290002000070c01c0006080040,740⟩,
  ⟨[16,16,15,12,9],0x4,0x80,747⟩,
  ⟨[17,16,15,12,9],0x4,0x80,747⟩,
  ⟨[18,16,15,12,9],0x4,0x80,747⟩,
  ⟨[17,15,12,9],0x1040086000a,0x16000202007000184001000045,740⟩]
def gateData47 : Array RowGate := #[
  ⟨[17,17,15,12,9],0x4,0x80,751⟩,
  ⟨[18,17,15,12,9],0x4,0x340,751⟩,
  ⟨[18,15,12,9],0x1040086000a,0x290017410080001c2001000047,740⟩,
  ⟨[18,18,15,12,9],0x4,0x340,754⟩,
  ⟨[19,15,12,9],0x7,0x40,740⟩,
  ⟨[20,15,12,9],0x7,0x40,740⟩,
  ⟨[21,15,12,9],0x7,0x40,740⟩,
  ⟨[22,15,12,9],0x6,0x40,740⟩,
  ⟨[23,15,12,9],0x6,0x40,740⟩,
  ⟨[24,15,12,9],0x6,0x40,740⟩,
  ⟨[16,12,9],0x20301c50188014a010c00ce004f0011,0x100004002d8000400c840320000000000240000,572⟩,
  ⟨[16,16,12,9],0xc40046000a,0x2000070801c0006040040,762⟩,
  ⟨[16,16,16,12,9],0x4,0x80,763⟩,
  ⟨[17,16,16,12,9],0x4,0x80,763⟩,
  ⟨[18,16,16,12,9],0x4,0x340,763⟩,
  ⟨[17,16,12,9],0x1040086000a,0x16000201007000183001000044,762⟩]
def gateData48 : Array RowGate := #[
  ⟨[17,17,16,12,9],0x4,0x80,767⟩,
  ⟨[18,17,16,12,9],0x4,0x340,767⟩,
  ⟨[18,16,12,9],0x7,0x40,762⟩,
  ⟨[19,16,12,9],0x7,0x40,762⟩,
  ⟨[20,16,12,9],0x7,0x40,762⟩,
  ⟨[21,16,12,9],0x6,0x40,762⟩,
  ⟨[22,16,12,9],0x6,0x40,762⟩,
  ⟨[23,16,12,9],0x6,0x40,762⟩,
  ⟨[17,12,9],0x1c201840146010900cb008e004e0010,0x400010000400010032300c880000000000,572⟩,
  ⟨[17,17,12,9],0xc400460009,0x250001c0006080040,776⟩,
  ⟨[17,17,17,12,9],0x4,0x80,777⟩,
  ⟨[18,17,12,9],0x7,0x40,776⟩,
  ⟨[19,17,12,9],0x7,0x40,776⟩,
  ⟨[20,17,12,9],0x6,0x40,776⟩,
  ⟨[21,17,12,9],0x6,0x40,776⟩,
  ⟨[22,17,12,9],0x6,0x40,776⟩]
def gateData49 : Array RowGate := #[
  ⟨[23,17,12,9],0x6,0x40,776⟩,
  ⟨[18,12,9],0x1820144010600c8008a004c000e,0xc00030000c0003000000000000000,572⟩,
  ⟨[18,18,12,9],0x7,0x40,785⟩,
  ⟨[19,18,12,9],0x6,0x40,785⟩,
  ⟨[20,18,12,9],0x6,0x40,785⟩,
  ⟨[21,18,12,9],0x6,0x40,785⟩,
  ⟨[22,18,12,9],0x6,0x40,785⟩,
  ⟨[23,18,12,9],0x5,0x40,785⟩,
  ⟨[19,12,9],0x144010600c8008a004c000e,0x30000c0003000000000000000,572⟩,
  ⟨[19,19,12,9],0x6,0x40,792⟩,
  ⟨[20,19,12,9],0x6,0x40,792⟩,
  ⟨[21,19,12,9],0x6,0x40,792⟩,
  ⟨[22,19,12,9],0x5,0x40,792⟩,
  ⟨[20,12,9],0x143010500c70089004b000d,0x30000c0003000000000000000,572⟩,
  ⟨[20,20,12,9],0x6,0x40,797⟩,
  ⟨[21,20,12,9],0x5,0x40,797⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,20,12,9],0x5,0x40,797⟩,
  ⟨[21,12,9],0x10500c70089004b000d,0xc0003000000000000000,572⟩,
  ⟨[21,21,12,9],0x5,0x40,801⟩,
  ⟨[22,21,12,9],0x5,0x40,801⟩,
  ⟨[22,12,9],0xa,0x0,572⟩,
  ⟨[23,12,9],0xa,0x0,572⟩,
  ⟨[24,12,9],0xa,0x0,572⟩,
  ⟨[25,12,9],0x9,0x0,572⟩,
  ⟨[26,12,9],0x9,0x0,572⟩,
  ⟨[27,12,9],0x9,0x0,572⟩,
  ⟨[28,12,9],0x9,0x0,572⟩,
  ⟨[29,12,9],0x8,0x0,572⟩,
  ⟨[13,9],0x108300000000000000000000000000000000000010410fc30f450e87000000000000000000000000000000000e030d850d470d090c8c000000000000000000000c420c040bc70b890b4b0a8e09cf0951000000000000090208c40887084a07cc074e06d005d205140416000003c203850347030a02cd028f01d1015300d4009600580018,0xc0001400068001408068033510070001a08050600e0007c200e0007c303300080002000cd0b02f000bc0333000bc002f000d0033230cc4d02c00cc0d32f380b000103c0d8007900cb80035000d4032d2c0d4032c340d4032b3c03000101404cd32a4403000101c04cf00b0003020102404d132900ca0002a00028032700c98000500000a325340000324040000000380000000000000,571⟩,
  ⟨[13,13,9],0x2820245020701c9018c014d00d000520012,0x10000400010000400ce003370000c03363c0000003180000,812⟩,
  ⟨[13,13,13,9],0x181010500c8004a000d,0x58000700018401100024002d180040,813⟩,
  ⟨[13,13,13,13,9],0x8200440007,0x9c0027000080,814⟩]
def gateData51 : Array RowGate := #[
  ⟨[13,13,13,13,13,9],0x3,0x40,815⟩,
  ⟨[14,13,13,13,13,9],0x3,0x80,815⟩,
  ⟨[15,13,13,13,13,9],0x3,0x80,815⟩,
  ⟨[14,13,13,13,9],0x8100440007,0x240027000080,814⟩,
  ⟨[14,14,13,13,13,9],0x3,0x80,819⟩,
  ⟨[15,14,13,13,13,9],0x3,0x80,819⟩,
  ⟨[15,13,13,13,9],0x8100440007,0x240027000080,814⟩,
  ⟨[15,15,13,13,13,9],0x3,0x80,822⟩,
  ⟨[16,13,13,13,9],0x5,0x80,814⟩,
  ⟨[17,13,13,13,9],0x5,0x80,814⟩,
  ⟨[18,13,13,13,9],0x5,0x80,814⟩,
  ⟨[19,13,13,13,9],0x4,0x40,814⟩,
  ⟨[20,13,13,13,9],0x4,0x40,814⟩,
  ⟨[14,13,13,9],0xc40087004a000c,0x2000070c0480011000040,813⟩,
  ⟨[14,14,13,13,9],0x8100440007,0xb40022000080,829⟩,
  ⟨[14,14,14,13,13,9],0x3,0x80,830⟩]
def gateData52 : Array RowGate := #[
  ⟨[15,14,14,13,13,9],0x3,0x80,830⟩,
  ⟨[15,14,13,13,9],0x5,0x80,829⟩,
  ⟨[16,14,13,13,9],0x5,0x80,829⟩,
  ⟨[17,14,13,13,9],0x5,0x80,829⟩,
  ⟨[18,14,13,13,9],0x4,0x40,829⟩,
  ⟨[19,14,13,13,9],0x4,0x40,829⟩,
  ⟨[15,13,13,9],0x14200c50048000b,0x16000200007040180009180040,813⟩,
  ⟨[15,15,13,13,9],0x5,0x80,838⟩,
  ⟨[16,15,13,13,9],0x5,0x80,838⟩,
  ⟨[17,15,13,13,9],0x4,0x80,838⟩,
  ⟨[18,15,13,13,9],0x4,0x80,838⟩,
  ⟨[19,15,13,13,9],0x4,0x80,838⟩,
  ⟨[16,13,13,9],0x14100c50047000a,0x290002000071001c00060c0040,813⟩,
  ⟨[16,16,13,13,9],0x4,0x80,844⟩,
  ⟨[17,16,13,13,9],0x4,0x80,844⟩,
  ⟨[18,16,13,13,9],0x4,0x80,844⟩]
def gateData53 : Array RowGate := #[
  ⟨[19,16,13,13,9],0x4,0x80,844⟩,
  ⟨[17,13,13,9],0xc50047000a,0x5800080c01c0006140040,813⟩,
  ⟨[17,17,13,13,9],0x4,0x340,849⟩,
  ⟨[18,17,13,13,9],0x4,0x340,849⟩,
  ⟨[18,13,13,9],0xc40046000a,0xa400160802000070c0040,813⟩,
  ⟨[18,18,13,13,9],0x4,0x340,852⟩,
  ⟨[19,13,13,9],0x7,0x40,813⟩,
  ⟨[20,13,13,9],0x7,0x40,813⟩,
  ⟨[21,13,13,9],0x7,0x40,813⟩,
  ⟨[22,13,13,9],0x7,0x40,813⟩,
  ⟨[23,13,13,9],0x6,0x40,813⟩,
  ⟨[24,13,13,9],0x6,0x40,813⟩,
  ⟨[14,13,9],0x2c10284024601c9014b010d00cf004f0011,0x34000cfc033e00cf4033c2000c033b14ce80339000000000040000,812⟩,
  ⟨[14,14,13,9],0x14400c60048000b,0x80001c20a80c01c0006040180009080040,860⟩,
  ⟨[14,14,14,13,9],0x430006,0xb40341040080,861⟩,
  ⟨[14,14,14,14,13,9],0x3,0x80,862⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,14,14,13,9],0x5,0x80,861⟩,
  ⟨[16,14,14,13,9],0x5,0x80,861⟩,
  ⟨[17,14,14,13,9],0x4,0x40,861⟩,
  ⟨[18,14,14,13,9],0x4,0x40,861⟩,
  ⟨[19,14,14,13,9],0x4,0x40,861⟩,
  ⟨[15,14,13,9],0x10300c50047000a,0x16000202007000180009140040,860⟩,
  ⟨[15,15,14,13,9],0x5,0x80,869⟩,
  ⟨[16,15,14,13,9],0x4,0x40,869⟩,
  ⟨[17,15,14,13,9],0x4,0x40,869⟩,
  ⟨[18,15,14,13,9],0x4,0x80,869⟩,
  ⟨[19,15,14,13,9],0x4,0x80,869⟩,
  ⟨[16,14,13,9],0x14100c50047000a,0x290002000070c01c0006080040,860⟩,
  ⟨[16,16,14,13,9],0x4,0x80,875⟩,
  ⟨[17,16,14,13,9],0x4,0x80,875⟩,
  ⟨[18,16,14,13,9],0x4,0x80,875⟩,
  ⟨[17,14,13,9],0xc40046000a,0x5800080801c0006100040,860⟩]
def gateData55 : Array RowGate := #[
  ⟨[17,17,14,13,9],0x4,0x80,879⟩,
  ⟨[18,17,14,13,9],0x4,0x340,879⟩,
  ⟨[18,14,13,9],0xc40046000a,0xa40016040200007080040,860⟩,
  ⟨[18,18,14,13,9],0x4,0x340,882⟩,
  ⟨[19,14,13,9],0x7,0x40,860⟩,
  ⟨[20,14,13,9],0x7,0x40,860⟩,
  ⟨[21,14,13,9],0x7,0x40,860⟩,
  ⟨[22,14,13,9],0x6,0x40,860⟩,
  ⟨[23,14,13,9],0x6,0x40,860⟩,
  ⟨[24,14,13,9],0x6,0x40,860⟩,
  ⟨[15,13,9],0x2830245020801ca014c00ce004f0011,0x100004002a800a9000000342140000003140000000140000,812⟩,
  ⟨[15,15,13,9],0x14100c50047000a,0x160001c0006100180009100040,890⟩,
  ⟨[15,15,15,13,9],0x4,0x80,891⟩,
  ⟨[16,15,15,13,9],0x4,0x80,891⟩,
  ⟨[17,15,15,13,9],0x4,0x80,891⟩,
  ⟨[18,15,15,13,9],0x4,0x80,891⟩]
def gateData56 : Array RowGate := #[
  ⟨[16,15,13,9],0xc40046000a,0x2000070801c0006040040,890⟩,
  ⟨[16,16,15,13,9],0x4,0x80,896⟩,
  ⟨[17,16,15,13,9],0x4,0x80,896⟩,
  ⟨[18,16,15,13,9],0x4,0x340,896⟩,
  ⟨[17,15,13,9],0x1040086000a,0x16000201007000183001000044,890⟩,
  ⟨[17,17,15,13,9],0x4,0x80,900⟩,
  ⟨[18,17,15,13,9],0x4,0x340,900⟩,
  ⟨[18,15,13,9],0x7,0x40,890⟩,
  ⟨[19,15,13,9],0x7,0x40,890⟩,
  ⟨[20,15,13,9],0x7,0x40,890⟩,
  ⟨[21,15,13,9],0x6,0x40,890⟩,
  ⟨[22,15,13,9],0x6,0x40,890⟩,
  ⟨[23,15,13,9],0x6,0x40,890⟩,
  ⟨[16,13,9],0x20201c401870149010b00ce004e0010,0x100004002b000ab00d100343000000000200000,812⟩,
  ⟨[16,16,13,9],0x840046000a,0x80001c1006000040,909⟩,
  ⟨[16,16,16,13,9],0x4,0x80,910⟩]
def gateData57 : Array RowGate := #[
  ⟨[17,16,16,13,9],0x4,0x80,910⟩,
  ⟨[18,16,16,13,9],0x4,0x340,910⟩,
  ⟨[17,16,13,9],0xc400460009,0x250001c0006080040,909⟩,
  ⟨[17,17,16,13,9],0x4,0x80,914⟩,
  ⟨[18,16,13,9],0x7,0x40,909⟩,
  ⟨[19,16,13,9],0x7,0x40,909⟩,
  ⟨[20,16,13,9],0x6,0x40,909⟩,
  ⟨[21,16,13,9],0x6,0x40,909⟩,
  ⟨[22,16,13,9],0x6,0x40,909⟩,
  ⟨[23,16,13,9],0x6,0x40,909⟩,
  ⟨[17,13,9],0x241020401c70189014b00cd004e000f,0x40001000ae002b40345000000003280000000280000,812⟩,
  ⟨[17,17,13,9],0xc400460008,0x2000070c01c0006040040,922⟩,
  ⟨[17,17,17,13,9],0x3,0x40,923⟩,
  ⟨[18,17,13,9],0x7,0x40,922⟩,
  ⟨[19,17,13,9],0x6,0x40,922⟩,
  ⟨[20,17,13,9],0x6,0x40,922⟩]
def gateData58 : Array RowGate := #[
  ⟨[21,17,13,9],0x6,0x40,922⟩,
  ⟨[22,17,13,9],0x6,0x40,922⟩,
  ⟨[23,17,13,9],0x5,0x40,922⟩,
  ⟨[18,13,9],0x184010600c8008a004c000e,0x10000a0000c50030000c0000000000,812⟩,
  ⟨[18,18,13,9],0x6,0x40,931⟩,
  ⟨[19,18,13,9],0x6,0x40,931⟩,
  ⟨[20,18,13,9],0x6,0x40,931⟩,
  ⟨[21,18,13,9],0x6,0x40,931⟩,
  ⟨[22,18,13,9],0x5,0x40,931⟩,
  ⟨[19,13,9],0x183014500c70089004b000d,0xc0004000000003080000000000000,812⟩,
  ⟨[19,19,13,9],0x6,0x40,937⟩,
  ⟨[20,19,13,9],0x6,0x40,937⟩,
  ⟨[21,19,13,9],0x5,0x40,937⟩,
  ⟨[22,19,13,9],0x5,0x40,937⟩,
  ⟨[20,13,9],0x14500c70089004b000d,0x40000000031000c0000000000,812⟩,
  ⟨[20,20,13,9],0x5,0x40,942⟩]
def gateData59 : Array RowGate := #[
  ⟨[21,20,13,9],0x5,0x40,942⟩,
  ⟨[22,20,13,9],0x5,0x40,942⟩,
  ⟨[21,13,9],0x10400c60088004a000c,0xc000a000000000000000,812⟩,
  ⟨[21,21,13,9],0x5,0x40,946⟩,
  ⟨[22,13,9],0xa,0x0,812⟩,
  ⟨[23,13,9],0xa,0x0,812⟩,
  ⟨[24,13,9],0x9,0x0,812⟩,
  ⟨[25,13,9],0x9,0x0,812⟩,
  ⟨[26,13,9],0x9,0x0,812⟩,
  ⟨[27,13,9],0x9,0x0,812⟩,
  ⟨[28,13,9],0x8,0x0,812⟩,
  ⟨[14,9],0x11c20000000000000000000000000000000000000000118210c410460000000000000000000000000000000010020f840f460e480e0a000000000000000000000dc10d430d050cc80c8a0c0c0b4e0a900000000000000a410a0409c60989090b088d080f06910593049500000441040403c7038a034c030e029001d20114009600570018,0x3a0005c001e0005c135b0c07800170c03c00140003c205f0006800140403c60281c090035a001300359080d00358000dc002c00d5cb02000d58c35534080035438d4cf02600d48007e000bc002f00d44a02f00d40c02f00d3ce00b00030402618040a34e3cd35000b00030601030d31200e0002c100c20040e00300d2c034a00028034900d20000000d1c1000000008346380000000080012000000004000000000,571⟩,
  ⟨[14,14,9],0x2c302850208018a010d00ce00500011,0x36100d800003002dc400300d7c635e00d74b35c000000003040000,955⟩,
  ⟨[14,14,14,9],0xc300850048000a,0x200007040180011000040,956⟩,
  ⟨[14,14,14,14,9],0x430005,0x38000080,957⟩,
  ⟨[14,14,14,14,14,9],0x2,0x40,958⟩]
def gateData60 : Array RowGate := #[
  ⟨[15,14,14,14,9],0x5,0x80,957⟩,
  ⟨[16,14,14,14,9],0x4,0x40,957⟩,
  ⟨[17,14,14,14,9],0x4,0x40,957⟩,
  ⟨[18,14,14,14,9],0x4,0x80,957⟩,
  ⟨[19,14,14,14,9],0x4,0x80,957⟩,
  ⟨[15,14,14,9],0x14100c50047000a,0x160001c0006100180009100040,956⟩,
  ⟨[15,15,14,14,9],0x4,0x80,965⟩,
  ⟨[16,15,14,14,9],0x4,0x80,965⟩,
  ⟨[17,15,14,14,9],0x4,0x80,965⟩,
  ⟨[18,15,14,14,9],0x4,0x80,965⟩,
  ⟨[16,14,14,9],0x14100c40047000a,0x290002000070801c0006040040,956⟩,
  ⟨[16,16,14,14,9],0x4,0x80,970⟩,
  ⟨[17,16,14,14,9],0x4,0x80,970⟩,
  ⟨[18,16,14,14,9],0x4,0x80,970⟩,
  ⟨[17,14,14,9],0x1040086000a,0x16000201007000183001000044,956⟩,
  ⟨[17,17,14,14,9],0x4,0x80,974⟩]
def gateData61 : Array RowGate := #[
  ⟨[18,17,14,14,9],0x4,0x340,974⟩,
  ⟨[18,14,14,9],0x7,0x40,956⟩,
  ⟨[19,14,14,9],0x7,0x40,956⟩,
  ⟨[20,14,14,9],0x7,0x40,956⟩,
  ⟨[21,14,14,9],0x6,0x40,956⟩,
  ⟨[22,14,14,9],0x6,0x40,956⟩,
  ⟨[23,14,14,9],0x6,0x40,956⟩,
  ⟨[15,14,9],0x2820244020701c9014b008e004e0010,0x10000400d9000b80000c03631c000000310d88d000000000,955⟩,
  ⟨[15,15,14,9],0x14100c40047000a,0x80001c00060c01800090c0040,983⟩,
  ⟨[15,15,15,14,9],0x4,0x80,984⟩,
  ⟨[16,15,15,14,9],0x4,0x80,984⟩,
  ⟨[17,15,15,14,9],0x4,0x80,984⟩,
  ⟨[18,15,15,14,9],0x4,0x80,984⟩,
  ⟨[16,15,14,9],0x840046000a,0x80001c1006000040,983⟩,
  ⟨[16,16,15,14,9],0x4,0x80,989⟩,
  ⟨[17,16,15,14,9],0x4,0x80,989⟩]
def gateData62 : Array RowGate := #[
  ⟨[18,16,15,14,9],0x4,0x340,989⟩,
  ⟨[17,15,14,9],0xc400460009,0x250001c0006080040,983⟩,
  ⟨[17,17,15,14,9],0x4,0x80,993⟩,
  ⟨[18,15,14,9],0x7,0x40,983⟩,
  ⟨[19,15,14,9],0x7,0x40,983⟩,
  ⟨[20,15,14,9],0x6,0x40,983⟩,
  ⟨[21,15,14,9],0x6,0x40,983⟩,
  ⟨[22,15,14,9],0x6,0x40,983⟩,
  ⟨[23,15,14,9],0x6,0x40,983⟩,
  ⟨[16,14,9],0x2810244020601c9014b00ce004e000f,0x10036800d9c00b90000c03661c00c03652c0000003040000,955⟩,
  ⟨[16,16,14,9],0xc400460009,0x12000180009140040,1001⟩,
  ⟨[16,16,16,14,9],0x4,0x80,1002⟩,
  ⟨[17,16,16,14,9],0x4,0x80,1002⟩,
  ⟨[17,16,14,9],0xc400460008,0x250001c0006040040,1001⟩,
  ⟨[17,17,16,14,9],0x3,0x40,1005⟩,
  ⟨[18,16,14,9],0x7,0x40,1001⟩]
def gateData63 : Array RowGate := #[
  ⟨[19,16,14,9],0x6,0x40,1001⟩,
  ⟨[20,16,14,9],0x6,0x40,1001⟩,
  ⟨[21,16,14,9],0x6,0x40,1001⟩,
  ⟨[22,16,14,9],0x6,0x40,1001⟩,
  ⟨[23,16,14,9],0x5,0x40,1001⟩,
  ⟨[17,14,9],0x28402460208018b00ce004e000e,0xdb0036b002e8000300da850000000c9369300000003100000,955⟩,
  ⟨[17,17,14,9],0x8400460008,0x940006000040,1013⟩,
  ⟨[17,17,17,14,9],0x3,0x40,1014⟩,
  ⟨[18,17,14,9],0x6,0x40,1013⟩,
  ⟨[19,17,14,9],0x6,0x40,1013⟩,
  ⟨[20,17,14,9],0x6,0x40,1013⟩,
  ⟨[21,17,14,9],0x6,0x40,1013⟩,
  ⟨[22,17,14,9],0x5,0x40,1013⟩,
  ⟨[18,14,9],0x143010500c70089004b000d,0x40000c00030000c0000000000,955⟩,
  ⟨[18,18,14,9],0x6,0x40,1021⟩,
  ⟨[19,18,14,9],0x6,0x40,1021⟩]
def gateData64 : Array RowGate := #[
  ⟨[20,18,14,9],0x6,0x40,1021⟩,
  ⟨[21,18,14,9],0x5,0x40,1021⟩,
  ⟨[22,18,14,9],0x5,0x40,1021⟩,
  ⟨[19,14,9],0x143010500c70089004b000d,0x40001000040000c0000000000,955⟩,
  ⟨[19,19,14,9],0x6,0x40,1027⟩,
  ⟨[20,19,14,9],0x5,0x40,1027⟩,
  ⟨[21,19,14,9],0x5,0x40,1027⟩,
  ⟨[22,19,14,9],0x5,0x40,1027⟩,
  ⟨[20,14,9],0x10400c60088004a000c,0xc00030000c0000000000,955⟩,
  ⟨[20,20,14,9],0x5,0x40,1032⟩,
  ⟨[21,20,14,9],0x5,0x40,1032⟩,
  ⟨[21,14,9],0x10400c60088004a000c,0x1000030000c0000000000,955⟩,
  ⟨[21,21,14,9],0x5,0x40,1035⟩,
  ⟨[22,14,9],0xa,0x0,955⟩,
  ⟨[23,14,9],0x9,0x0,955⟩,
  ⟨[24,14,9],0x9,0x0,955⟩]
def gateData65 : Array RowGate := #[
  ⟨[25,14,9],0x9,0x0,955⟩,
  ⟨[26,14,9],0x9,0x0,955⟩,
  ⟨[27,14,9],0x8,0x0,955⟩,
  ⟨[28,14,9],0x8,0x0,955⟩,
  ⟨[15,9],0xfc100000000000000000000000000000000000000000f810f030e85000000000000000000000000000000000e410e030dc50d870d490000000000000000000000000cc20c840c460c080b8b0acd0a0f00000000000009c1098309450908088a080c078e06d005920494000000000444040603c9034c02ce024f01d10113009500550017,0x68000e4003900e0c2042000e4138200e04038000170003f00138037f040b0003300df8002000df4a02300df0b37b3008c037a34de4e021000bc0069000bc003700de0903700ddcb03400dd8d02c00dd4e3743c038000b10030a07f40041100e0002c600c30041337300dc803710002803702c000036f14014036e2c000036d2000000001c00d1000000009000000000,571⟩,
  ⟨[15,15,9],0x2820244020601c8014b00cd004e0010,0xe24038800e1c0386000000385080000384180000000280000,1044⟩,
  ⟨[15,15,15,9],0x14100c40047000a,0x80001c0006080180009080040,1045⟩,
  ⟨[15,15,15,15,9],0x4,0x80,1046⟩,
  ⟨[16,15,15,15,9],0x4,0x80,1046⟩,
  ⟨[17,15,15,15,9],0x4,0x80,1046⟩,
  ⟨[18,15,15,15,9],0x4,0x80,1046⟩,
  ⟨[16,15,15,9],0xc400460009,0x12000180009140040,1045⟩,
  ⟨[16,16,15,15,9],0x4,0x80,1051⟩,
  ⟨[17,16,15,15,9],0x4,0x80,1051⟩,
  ⟨[17,15,15,9],0xc200450008,0x80001c0006040040,1045⟩,
  ⟨[17,17,15,15,9],0x3,0x80,1054⟩]
def gateData66 : Array RowGate := #[
  ⟨[18,15,15,9],0x7,0x40,1045⟩,
  ⟨[19,15,15,9],0x6,0x40,1045⟩,
  ⟨[20,15,15,9],0x6,0x40,1045⟩,
  ⟨[21,15,15,9],0x6,0x40,1045⟩,
  ⟨[22,15,15,9],0x6,0x40,1045⟩,
  ⟨[23,15,15,9],0x5,0x40,1045⟩,
  ⟨[16,15,9],0x244020601c8014b00cd004e000f,0x38e00e34038c00010038b20000038a1800c0000340000,1044⟩,
  ⟨[16,16,15,9],0x10400860009,0x480006000244001000045,1062⟩,
  ⟨[16,16,16,15,9],0x4,0x80,1063⟩,
  ⟨[17,16,16,15,9],0x3,0x40,1063⟩,
  ⟨[17,16,15,9],0x8400460008,0x2000070814c3006000040,1062⟩,
  ⟨[17,17,16,15,9],0x3,0x40,1066⟩,
  ⟨[18,16,15,9],0x6,0x40,1062⟩,
  ⟨[19,16,15,9],0x6,0x40,1062⟩,
  ⟨[20,16,15,9],0x6,0x40,1062⟩,
  ⟨[21,16,15,9],0x6,0x40,1062⟩]
def gateData67 : Array RowGate := #[
  ⟨[22,16,15,9],0x5,0x40,1062⟩,
  ⟨[17,15,9],0x143010500c70089004b000d,0x40001000040000c0000000000,1044⟩,
  ⟨[17,17,15,9],0x6,0x40,1073⟩,
  ⟨[18,17,15,9],0x6,0x40,1073⟩,
  ⟨[19,17,15,9],0x6,0x40,1073⟩,
  ⟨[20,17,15,9],0x6,0x40,1073⟩,
  ⟨[21,17,15,9],0x5,0x40,1073⟩,
  ⟨[22,17,15,9],0x5,0x40,1073⟩,
  ⟨[18,15,9],0x143010500c70089004b000d,0x40001000040000c0000000000,1044⟩,
  ⟨[18,18,15,9],0x6,0x40,1080⟩,
  ⟨[19,18,15,9],0x6,0x40,1080⟩,
  ⟨[20,18,15,9],0x5,0x40,1080⟩,
  ⟨[21,18,15,9],0x5,0x40,1080⟩,
  ⟨[22,18,15,9],0x5,0x40,1080⟩,
  ⟨[19,15,9],0x10400c60088004a000c,0x1000040000c0000000000,1044⟩,
  ⟨[19,19,15,9],0x5,0x40,1086⟩]
def gateData68 : Array RowGate := #[
  ⟨[20,19,15,9],0x5,0x40,1086⟩,
  ⟨[21,19,15,9],0x5,0x40,1086⟩,
  ⟨[20,15,9],0x10400c60088004a000c,0x1000040000c0000000000,1044⟩,
  ⟨[20,20,15,9],0x5,0x40,1090⟩,
  ⟨[21,20,15,9],0x5,0x40,1090⟩,
  ⟨[21,15,9],0x10400c60088004a000c,0x1000040000c0000000000,1044⟩,
  ⟨[21,21,15,9],0x5,0x40,1093⟩,
  ⟨[22,15,9],0x9,0x0,1044⟩,
  ⟨[23,15,9],0x9,0x0,1044⟩,
  ⟨[24,15,9],0x9,0x0,1044⟩,
  ⟨[25,15,9],0x9,0x0,1044⟩,
  ⟨[26,15,9],0x8,0x0,1044⟩,
  ⟨[27,15,9],0x8,0x0,1044⟩,
  ⟨[28,15,9],0x8,0x0,1044⟩,
  ⟨[16,9],0xcc20c440000000000000000000000000000000000000bc20b840b460b0800000000000000000000000000000ac30a860a470a09098b090d000000000000000008c2088408470809078b070d064f0591049300000441040303c50388034a02cd024f0211015300d500540016,0xe8039e040f8003a0805c039d04e70008300178004400100003c0008c002400e6ca02400e68c01f000dc0063000dc003300e64a02c00e60c02000e5cd39638080000c38e55000f00038500b2c031000300e50002a00e4c000a00014039220014039124e40000000000a38f480000000300000000040000,571⟩,
  ⟨[16,16,9],0x1c301850148010a00cd004d000e,0x3a300e8803a100e80039f0000c0000300000,1102⟩]
def gateData69 : Array RowGate := #[
  ⟨[16,16,16,9],0xc400460008,0x120001800090c0040,1103⟩,
  ⟨[16,16,16,16,9],0x3,0x40,1104⟩,
  ⟨[17,16,16,16,9],0x3,0x40,1104⟩,
  ⟨[17,16,16,9],0x6,0x40,1103⟩,
  ⟨[18,16,16,9],0x6,0x40,1103⟩,
  ⟨[19,16,16,9],0x6,0x40,1103⟩,
  ⟨[20,16,16,9],0x6,0x40,1103⟩,
  ⟨[21,16,16,9],0x5,0x40,1103⟩,
  ⟨[22,16,16,9],0x5,0x40,1103⟩,
  ⟨[17,16,9],0x183014501070089004b000d,0x1000040001000000000c1000000000,1102⟩,
  ⟨[17,17,16,9],0x6,0x40,1113⟩,
  ⟨[18,17,16,9],0x6,0x40,1113⟩,
  ⟨[19,17,16,9],0x6,0x40,1113⟩,
  ⟨[20,17,16,9],0x5,0x40,1113⟩,
  ⟨[21,17,16,9],0x5,0x40,1113⟩,
  ⟨[22,17,16,9],0x5,0x40,1113⟩]
def gateData70 : Array RowGate := #[
  ⟨[18,16,9],0x143010500c70089004b000d,0x4000100004000100000000000,1102⟩,
  ⟨[18,18,16,9],0x6,0x40,1120⟩,
  ⟨[19,18,16,9],0x5,0x40,1120⟩,
  ⟨[20,18,16,9],0x5,0x40,1120⟩,
  ⟨[21,18,16,9],0x5,0x40,1120⟩,
  ⟨[19,16,9],0x14401060088004a000c,0x40001000000000c6000000000,1102⟩,
  ⟨[19,19,16,9],0x5,0x40,1125⟩,
  ⟨[20,19,16,9],0x5,0x40,1125⟩,
  ⟨[21,19,16,9],0x5,0x40,1125⟩,
  ⟨[20,16,9],0x10400c60088004a000c,0x100004000100000000000,1102⟩,
  ⟨[20,20,16,9],0x5,0x40,1129⟩,
  ⟨[21,20,16,9],0x5,0x40,1129⟩,
  ⟨[21,16,9],0x9,0x0,1102⟩,
  ⟨[22,16,9],0x9,0x0,1102⟩,
  ⟨[23,16,9],0x9,0x0,1102⟩,
  ⟨[24,16,9],0x9,0x0,1102⟩]
def gateData71 : Array RowGate := #[
  ⟨[25,16,9],0x8,0x0,1102⟩,
  ⟨[26,16,9],0x8,0x0,1102⟩,
  ⟨[27,16,9],0x8,0x0,1102⟩,
  ⟨[17,9],0xe010d830000000000000000000000000000000000000d410cc30c850c4700000000000000000000000000000c030b450b060a08094907cc00000000000000000742070406c60688064a05cc054e049003d20000000003820344030702ca028b020d01ce015000d300530015,0xec000510011813af0024803ae08eb4006e000f0001a0005013ac10170001c00068101414110701c0006830141c05c001c04068501424eaca3aa2c0a0001f040cc008d000cc00330008003a92c08003a83408c03a738e98f0230002ce3a54400c002a000a8000a00028000000e907005000140000340000000240000000100000,571⟩,
  ⟨[17,17,9],0x143010500c70089004b000d,0x3b400ecc03b200ec40000000000,1139⟩,
  ⟨[17,17,17,9],0x6,0x40,1140⟩,
  ⟨[18,17,17,9],0x6,0x40,1140⟩,
  ⟨[19,17,17,9],0x5,0x40,1140⟩,
  ⟨[20,17,17,9],0x5,0x40,1140⟩,
  ⟨[21,17,17,9],0x5,0x40,1140⟩,
  ⟨[18,17,9],0x10400c60088004a000c,0x1003b5000100000000000,1139⟩,
  ⟨[18,18,17,9],0x5,0x40,1146⟩,
  ⟨[19,18,17,9],0x5,0x40,1146⟩,
  ⟨[20,18,17,9],0x5,0x40,1146⟩,
  ⟨[21,18,17,9],0x5,0x40,1146⟩,
  ⟨[19,17,9],0x10400c60088004a000c,0xedc00a300ed80000000000,1139⟩]
def gateData72 : Array RowGate := #[
  ⟨[19,19,17,9],0x5,0x40,1151⟩,
  ⟨[20,19,17,9],0x5,0x40,1151⟩,
  ⟨[21,19,17,9],0x5,0x40,1151⟩,
  ⟨[20,17,9],0x10400c60088004a000c,0xee400a400ee00000000000,1139⟩,
  ⟨[20,20,17,9],0x5,0x40,1155⟩,
  ⟨[21,17,9],0x9,0x0,1139⟩,
  ⟨[22,17,9],0x9,0x0,1139⟩,
  ⟨[23,17,9],0x9,0x0,1139⟩,
  ⟨[24,17,9],0x8,0x0,1139⟩,
  ⟨[25,17,9],0x8,0x0,1139⟩,
  ⟨[26,17,9],0x8,0x0,1139⟩,
  ⟨[27,17,9],0x8,0x0,1139⟩,
  ⟨[18,9],0xd4200000000000000000000000000000000000000000cc20c040bc600000000000000000000000000000b810b030a8509c70909084a0000000000000000080107830745070706c9068b060d054f04910000000000000442040703c8038b030d028f01d1011400920014,0x4f00f1803c504120004208f10309300068001c00068201c0012c301700070201a1805c001c10068801e0005c201c180a0005f000a0104000f0c004000100002300f08c02400f04d3c03809003bf3cef9000300ef4002a00028000000ef0400500eecc00000ee87000400140000300012000000008000000004,571⟩,
  ⟨[18,18,9],0x10400c60088004a000c,0xf2403c800f1c0000000000,1164⟩,
  ⟨[18,18,18,9],0x5,0x40,1165⟩,
  ⟨[19,18,18,9],0x5,0x40,1165⟩]
def gateData73 : Array RowGate := #[
  ⟨[20,18,18,9],0x5,0x40,1165⟩,
  ⟨[21,18,18,9],0x5,0x40,1165⟩,
  ⟨[19,18,9],0x10400c60088004a000c,0xf3003cb00f280000000000,1164⟩,
  ⟨[19,19,18,9],0x5,0x40,1170⟩,
  ⟨[20,19,18,9],0x5,0x40,1170⟩,
  ⟨[20,18,9],0xc500870049000b,0x3ce00f340000000000,1164⟩,
  ⟨[20,20,18,9],0x4,0x40,1173⟩,
  ⟨[21,18,9],0x9,0x0,1164⟩,
  ⟨[22,18,9],0x9,0x0,1164⟩,
  ⟨[23,18,9],0x8,0x0,1164⟩,
  ⟨[24,18,9],0x8,0x0,1164⟩,
  ⟨[25,18,9],0x8,0x0,1164⟩,
  ⟨[26,18,9],0x8,0x0,1164⟩,
  ⟨[27,18,9],0x7,0x0,1164⟩,
  ⟨[19,9],0xb030a45000000000000000000000000000000000a02098408c607c806ca000000000000000000000642060405c60588054a04cc044e03900000000000000341030402c70289024c020e018f011300910013,0xf680050000f8103a101bc006f0016c301e0005c205b100c0001e0405c43d91c0c0001e0c05c63d82412803d704110003c000f000230009003d62c09003d5340c403d438f4cf0030000c00050001403d200f44000300f40a00000f3c800000000a000000007,571⟩,
  ⟨[19,19,9],0x10300c500870049000b,0xf7403dc00f6c0000000000,1182⟩]
def gateData74 : Array RowGate := #[
  ⟨[19,19,19,9],0x5,0x40,1183⟩,
  ⟨[20,19,19,9],0x4,0x40,1183⟩,
  ⟨[20,19,9],0xc400860048000a,0x3df00f780000000000,1182⟩,
  ⟨[20,20,19,9],0x4,0x40,1186⟩,
  ⟨[21,19,9],0x9,0x0,1182⟩,
  ⟨[22,19,9],0x8,0x0,1182⟩,
  ⟨[23,19,9],0x8,0x0,1182⟩,
  ⟨[24,19,9],0x8,0x0,1182⟩,
  ⟨[25,19,9],0x8,0x0,1182⟩,
  ⟨[26,19,9],0x7,0x0,1182⟩,
  ⟨[20,9],0x2820244020601c8018a014c010e00900012,0xc00000000c000500014000500014000100000d000000009,571⟩,
  ⟨[20,20,9],0x9,0x0,1194⟩,
  ⟨[21,20,9],0x8,0x0,1194⟩,
  ⟨[22,20,9],0x8,0x0,1194⟩,
  ⟨[23,20,9],0x8,0x0,1194⟩,
  ⟨[24,20,9],0x8,0x0,1194⟩]
def gateData75 : Array RowGate := #[
  ⟨[25,20,9],0x7,0x0,1194⟩,
  ⟨[26,20,9],0x7,0x0,1194⟩,
  ⟨[21,9],0x2840246020801ca018c014e00900012,0x300014000500014000500014000138000f00000000c,571⟩,
  ⟨[21,21,9],0x8,0x0,1202⟩,
  ⟨[22,21,9],0x8,0x0,1202⟩,
  ⟨[23,21,9],0x8,0x0,1202⟩,
  ⟨[24,21,9],0x7,0x0,1202⟩,
  ⟨[25,21,9],0x7,0x0,1202⟩,
  ⟨[26,21,9],0x7,0x0,1202⟩,
  ⟨[22,9],0x20301c501870149010b00cd008f0011,0xc000500014000500014000500000e,571⟩,
  ⟨[22,22,9],0x8,0x0,1209⟩,
  ⟨[23,22,9],0x7,0x0,1209⟩,
  ⟨[24,22,9],0x7,0x0,1209⟩,
  ⟨[25,22,9],0x7,0x0,1209⟩,
  ⟨[23,9],0x1c501870149010b00cd008f0011,0xc000500014000500014000500000f,571⟩,
  ⟨[23,23,9],0x7,0x0,1214⟩]
def gateData76 : Array RowGate := #[
  ⟨[24,23,9],0x7,0x0,1214⟩,
  ⟨[25,23,9],0x7,0x0,1214⟩,
  ⟨[24,9],0x1c501870149010b00cd008f0011,0xc000500014000500014000000f80a,571⟩,
  ⟨[24,24,9],0x7,0x0,1218⟩,
  ⟨[25,24,9],0x6,0x0,1218⟩,
  ⟨[25,9],0xd,0x0,571⟩,
  ⟨[26,9],0xd,0x0,571⟩,
  ⟨[27,9],0xd,0x0,571⟩,
  ⟨[28,9],0xc,0x0,571⟩,
  ⟨[29,9],0xc,0x0,571⟩,
  ⟨[30,9],0xc,0x0,571⟩,
  ⟨[31,9],0xb,0x0,571⟩,
  ⟨[32,9],0xb,0x0,571⟩,
  ⟨[33,9],0xb,0x0,571⟩,
  ⟨[10],0x1cc11c841c481c0a000000000000000000000000000000001bc31b871b491b0b1acd00000000000000000000000000001a861a481a0a19cc198e194f00000000000000000000190418c71889184b180d17ce179017520000000000000000170616c8168a164c160e159014d314141357000000000000130712c9128b124d11d0111310550f570e190cda00000c850c480c0b0bcd0b500a930a1409560898075a065b055d050704c9048d044f03d20354029601d8015900db009d005e0020,0x4180105c04160105404140104c04120104404100103c040e01034040c0021000200102c040a0102404080018c0034000d0002c0101c04060101404040100c003d01008f03d010051400480f403ff48ff930340004d03fd58ff003fb001e400320010c03fa3c10c03f944fe1204300064e3f75004000131c06503f65803000100404c901948fd5800c0004030132c06543f464fcc03f200fc403f00015003ef3c12403ee44fb520490006d001300064801b4804c00192806d40100004c20193006d63ec64040001310064e01b60040001318065001b68fac03ea00fa400050000003e80c01403e74001400002cf9940000000023e55400003e43800003e330f8803e1002ec0,0⟩,
  ⟨[11,10],0x13c2000000000000000000000000000000000000000013811343130400000000000000000000000000000000000012c2124411c61147000000000000000000000000000010c2108510460fc90f4b0ecd000000000000000000000e820e040dc70d890d0c0c8e0b910a920000000000000a420a0509c7098a094c08cf07910693055504570000040203c50388034a030d02cf025101d3015501170099001b,0x1c0003c000f0003c000b0002c00850802c042a14038000b0811404290410c0035000d40428200d40427280d00426300d800360011c3049000c8003201094b03201090d0100004c70193d08d000c000401013240651047001f400540015000540015004223804c00191c154a4213d08100130006490552d07d20100004c20192c154c01b50040001310064d01b59078002a00028000401074041c00000041b3800000033c00000031800c0000010696000010653,1230⟩]
def gateData77 : Array RowGate := #[
  ⟨[11,11,10],0x341030302c60288024a020d018f00d200540014,0x4000100004000100004010b40000010b0900300000e42b3c00000031c0000,1231⟩,
  ⟨[11,11,11,10],0x2040148010b004e000f,0x70001810060002420600c0740009000b4142e280040,1232⟩,
  ⟨[11,11,11,11,10],0xc200850048000a,0x22000880038000080,1233⟩,
  ⟨[11,11,11,11,11,10],0x430006,0x65000080,1234⟩,
  ⟨[11,11,11,11,11,11,10],0x3,0x80,1235⟩,
  ⟨[12,11,11,11,11,11,10],0x3,0x80,1235⟩,
  ⟨[13,11,11,11,11,11,10],0x3,0x80,1235⟩,
  ⟨[14,11,11,11,11,11,10],0x2,0x40,1235⟩,
  ⟨[12,11,11,11,11,10],0x430006,0x65000080,1234⟩,
  ⟨[12,12,11,11,11,11,10],0x3,0x80,1240⟩,
  ⟨[13,12,11,11,11,11,10],0x2,0x40,1240⟩,
  ⟨[14,12,11,11,11,11,10],0x2,0x40,1240⟩,
  ⟨[13,11,11,11,11,10],0x430005,0x38000080,1234⟩,
  ⟨[13,13,11,11,11,11,10],0x2,0x40,1244⟩,
  ⟨[14,11,11,11,11,10],0x4,0x40,1234⟩,
  ⟨[15,11,11,11,11,10],0x4,0x80,1234⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,11,11,11,11,10],0x4,0x80,1234⟩,
  ⟨[17,11,11,11,11,10],0x4,0x80,1234⟩,
  ⟨[18,11,11,11,11,10],0x4,0x80,1234⟩,
  ⟨[12,11,11,11,10],0xc1008400480009,0x9000b80072000080,1233⟩,
  ⟨[12,12,11,11,11,10],0x430005,0x65000080,1251⟩,
  ⟨[12,12,12,11,11,11,10],0x2,0x40,1252⟩,
  ⟨[13,12,12,11,11,11,10],0x2,0x40,1252⟩,
  ⟨[13,12,11,11,11,10],0x430005,0xbc000080,1251⟩,
  ⟨[13,13,12,11,11,11,10],0x2,0x40,1255⟩,
  ⟨[14,12,11,11,11,10],0x4,0x80,1251⟩,
  ⟨[15,12,11,11,11,10],0x4,0x80,1251⟩,
  ⟨[16,12,11,11,11,10],0x4,0x80,1251⟩,
  ⟨[17,12,11,11,11,10],0x4,0x80,1251⟩,
  ⟨[13,11,11,11,10],0x8400460009,0xb80027000080,1233⟩,
  ⟨[13,13,11,11,11,10],0x420005,0x86000080,1261⟩,
  ⟨[13,13,13,11,11,11,10],0x2,0x80,1262⟩]
def gateData79 : Array RowGate := #[
  ⟨[14,13,11,11,11,10],0x4,0x80,1261⟩,
  ⟨[15,13,11,11,11,10],0x4,0x80,1261⟩,
  ⟨[16,13,11,11,11,10],0x4,0x80,1261⟩,
  ⟨[17,13,11,11,11,10],0x3,0x40,1261⟩,
  ⟨[14,11,11,11,10],0x8300460009,0x74001d000080,1233⟩,
  ⟨[14,14,11,11,11,10],0x4,0x80,1268⟩,
  ⟨[15,14,11,11,11,10],0x4,0x80,1268⟩,
  ⟨[16,14,11,11,11,10],0x3,0x40,1268⟩,
  ⟨[17,14,11,11,11,10],0x3,0x80,1268⟩,
  ⟨[15,11,11,11,10],0x8300450007,0x10bc001d000080,1233⟩,
  ⟨[15,15,11,11,11,10],0x3,0x40,1273⟩,
  ⟨[16,15,11,11,11,10],0x3,0x40,1273⟩,
  ⟨[16,11,11,11,10],0x8100440007,0x1c0011000080,1233⟩,
  ⟨[16,16,11,11,11,10],0x3,0x80,1276⟩,
  ⟨[17,11,11,11,10],0x6,0x80,1233⟩,
  ⟨[18,11,11,11,10],0x6,0x80,1233⟩]
def gateData80 : Array RowGate := #[
  ⟨[19,11,11,11,10],0x5,0x40,1233⟩,
  ⟨[20,11,11,11,10],0x5,0x40,1233⟩,
  ⟨[21,11,11,11,10],0x5,0x40,1233⟩,
  ⟨[12,11,11,10],0x18300c7008a004d000f,0x9400070001820560c044001d000040,1232⟩,
  ⟨[12,12,11,11,10],0x8400470009,0x1c80022000080,1283⟩,
  ⟨[12,12,12,11,11,10],0x430005,0x6a000080,1284⟩,
  ⟨[12,12,12,12,11,11,10],0x2,0x40,1285⟩,
  ⟨[13,12,12,12,11,11,10],0x2,0x40,1285⟩,
  ⟨[13,12,12,11,11,10],0x420005,0x86000080,1284⟩,
  ⟨[13,13,12,12,11,11,10],0x2,0x80,1288⟩,
  ⟨[14,12,12,11,11,10],0x4,0x80,1284⟩,
  ⟨[15,12,12,11,11,10],0x4,0x80,1284⟩,
  ⟨[16,12,12,11,11,10],0x4,0x80,1284⟩,
  ⟨[17,12,12,11,11,10],0x3,0x40,1284⟩,
  ⟨[13,12,11,11,10],0x8300460009,0xb80027000080,1283⟩,
  ⟨[13,13,12,11,11,10],0x4,0x80,1294⟩]
def gateData81 : Array RowGate := #[
  ⟨[14,13,12,11,11,10],0x4,0x80,1294⟩,
  ⟨[15,13,12,11,11,10],0x4,0x80,1294⟩,
  ⟨[16,13,12,11,11,10],0x3,0x40,1294⟩,
  ⟨[17,13,12,11,11,10],0x3,0x80,1294⟩,
  ⟨[14,12,11,11,10],0x8300450008,0x10c0001d000080,1283⟩,
  ⟨[14,14,12,11,11,10],0x4,0x80,1300⟩,
  ⟨[15,14,12,11,11,10],0x3,0x40,1300⟩,
  ⟨[16,14,12,11,11,10],0x3,0x40,1300⟩,
  ⟨[15,12,11,11,10],0x8100440007,0x18001d000080,1283⟩,
  ⟨[15,15,12,11,11,10],0x3,0x80,1304⟩,
  ⟨[16,15,12,11,11,10],0x3,0x80,1304⟩,
  ⟨[16,12,11,11,10],0x8100440007,0x18001d000080,1283⟩,
  ⟨[16,16,12,11,11,10],0x3,0x80,1307⟩,
  ⟨[17,12,11,11,10],0x6,0x80,1283⟩,
  ⟨[18,12,11,11,10],0x5,0x80,1283⟩,
  ⟨[19,12,11,11,10],0x5,0x80,1283⟩]
def gateData82 : Array RowGate := #[
  ⟨[20,12,11,11,10],0x5,0x80,1283⟩,
  ⟨[21,12,11,11,10],0x5,0x80,1283⟩,
  ⟨[13,11,11,10],0x28201c6010a004b000e,0xec00080001c10530801c0006041c0700600024202d240040,1232⟩,
  ⟨[13,13,11,11,10],0x8300450008,0xb80027000080,1314⟩,
  ⟨[13,13,13,11,11,10],0x4,0x80,1315⟩,
  ⟨[14,13,13,11,11,10],0x4,0x80,1315⟩,
  ⟨[15,13,13,11,11,10],0x3,0x40,1315⟩,
  ⟨[16,13,13,11,11,10],0x3,0x40,1315⟩,
  ⟨[14,13,11,11,10],0x8300450007,0xb80027000080,1314⟩,
  ⟨[14,14,13,11,11,10],0x3,0x40,1320⟩,
  ⟨[15,14,13,11,11,10],0x3,0x40,1320⟩,
  ⟨[16,14,13,11,11,10],0x3,0x40,1320⟩,
  ⟨[15,13,11,11,10],0x8100440007,0x18001d000080,1314⟩,
  ⟨[15,15,13,11,11,10],0x3,0x80,1324⟩,
  ⟨[16,15,13,11,11,10],0x3,0x80,1324⟩,
  ⟨[16,13,11,11,10],0x6,0x80,1314⟩]
def gateData83 : Array RowGate := #[
  ⟨[17,13,11,11,10],0x5,0x80,1314⟩,
  ⟨[18,13,11,11,10],0x5,0x80,1314⟩,
  ⟨[19,13,11,11,10],0x5,0x80,1314⟩,
  ⟨[20,13,11,11,10],0x5,0x80,1314⟩,
  ⟨[21,13,11,11,10],0x5,0x80,1314⟩,
  ⟨[14,11,11,10],0xc50088004b000d,0x160002020710c0480011000040,1232⟩,
  ⟨[14,14,11,11,10],0x8100440007,0x24002e000080,1333⟩,
  ⟨[14,14,14,11,11,10],0x3,0x80,1334⟩,
  ⟨[15,14,14,11,11,10],0x3,0x80,1334⟩,
  ⟨[16,14,14,11,11,10],0x3,0x80,1334⟩,
  ⟨[15,14,11,11,10],0x8100440007,0x24002e000080,1333⟩,
  ⟨[15,15,14,11,11,10],0x3,0x80,1338⟩,
  ⟨[16,14,11,11,10],0x5,0x80,1333⟩,
  ⟨[17,14,11,11,10],0x5,0x80,1333⟩,
  ⟨[18,14,11,11,10],0x5,0x80,1333⟩,
  ⟨[19,14,11,11,10],0x5,0x80,1333⟩]
def gateData84 : Array RowGate := #[
  ⟨[20,14,11,11,10],0x5,0x80,1333⟩,
  ⟨[15,11,11,10],0x10300c8008b000e,0x29000582025000480001000044,1232⟩,
  ⟨[15,15,11,11,10],0x8100440007,0x24002e000340,1345⟩,
  ⟨[15,15,15,11,11,10],0x3,0x80,1346⟩,
  ⟨[16,15,11,11,10],0x5,0x80,1345⟩,
  ⟨[17,15,11,11,10],0x5,0x80,1345⟩,
  ⟨[18,15,11,11,10],0x5,0x80,1345⟩,
  ⟨[19,15,11,11,10],0x5,0x80,1345⟩,
  ⟨[20,15,11,11,10],0x4,0x80,1345⟩,
  ⟨[16,11,11,10],0x14200c60048000c,0x640005800080801c0006180040,1232⟩,
  ⟨[16,16,11,11,10],0x5,0x80,1353⟩,
  ⟨[17,16,11,11,10],0x5,0x80,1353⟩,
  ⟨[18,16,11,11,10],0x5,0x340,1353⟩,
  ⟨[19,16,11,11,10],0x4,0x80,1353⟩,
  ⟨[20,16,11,11,10],0x4,0x80,1353⟩,
  ⟨[17,11,11,10],0x14100c50048000c,0x91000a400160402000070c0040,1232⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,17,11,11,10],0x5,0x340,1359⟩,
  ⟨[18,17,11,11,10],0x4,0x80,1359⟩,
  ⟨[19,17,11,11,10],0x4,0x340,1359⟩,
  ⟨[18,11,11,10],0x1050047000b,0x2500016000201007180040,1232⟩,
  ⟨[18,18,11,11,10],0x4,0x340,1363⟩,
  ⟨[19,18,11,11,10],0x4,0x340,1363⟩,
  ⟨[19,11,11,10],0xc50047000b,0x940005800080c0040,1232⟩,
  ⟨[19,19,11,11,10],0x4,0x340,1366⟩,
  ⟨[20,11,11,10],0x8,0x40,1232⟩,
  ⟨[21,11,11,10],0x8,0x40,1232⟩,
  ⟨[22,11,11,10],0x7,0x40,1232⟩,
  ⟨[23,11,11,10],0x7,0x40,1232⟩,
  ⟨[24,11,11,10],0x7,0x40,1232⟩,
  ⟨[25,11,11,10],0x7,0x40,1232⟩,
  ⟨[12,11,10],0x2c202850247020a01cc014f011100930015,0x4000100004010d004330000c0432290c400000000cc000000004,1231⟩,
  ⟨[12,12,11,10],0x20201c6010a004d000e,0x200012000180009081803009000b45081240040,1374⟩]
def gateData86 : Array RowGate := #[
  ⟨[12,12,12,11,10],0x8400470009,0x880022000080,1375⟩,
  ⟨[12,12,12,12,11,10],0x430005,0x6a000080,1376⟩,
  ⟨[12,12,12,12,12,11,10],0x2,0x40,1377⟩,
  ⟨[13,12,12,12,12,11,10],0x2,0x40,1377⟩,
  ⟨[13,12,12,12,11,10],0x4,0x80,1376⟩,
  ⟨[14,12,12,12,11,10],0x4,0x80,1376⟩,
  ⟨[15,12,12,12,11,10],0x4,0x80,1376⟩,
  ⟨[16,12,12,12,11,10],0x3,0x40,1376⟩,
  ⟨[17,12,12,12,11,10],0x3,0x40,1376⟩,
  ⟨[13,12,12,11,10],0x8300450008,0xb80027000080,1375⟩,
  ⟨[13,13,12,12,11,10],0x4,0x80,1385⟩,
  ⟨[14,13,12,12,11,10],0x4,0x80,1385⟩,
  ⟨[15,13,12,12,11,10],0x3,0x40,1385⟩,
  ⟨[16,13,12,12,11,10],0x3,0x40,1385⟩,
  ⟨[14,12,12,11,10],0x8300450007,0xb80027000080,1375⟩,
  ⟨[14,14,12,12,11,10],0x3,0x40,1390⟩]
def gateData87 : Array RowGate := #[
  ⟨[15,14,12,12,11,10],0x3,0x40,1390⟩,
  ⟨[16,14,12,12,11,10],0x3,0x40,1390⟩,
  ⟨[15,12,12,11,10],0x8100440007,0x18001d000080,1375⟩,
  ⟨[15,15,12,12,11,10],0x3,0x80,1394⟩,
  ⟨[16,15,12,12,11,10],0x3,0x80,1394⟩,
  ⟨[16,12,12,11,10],0x6,0x80,1375⟩,
  ⟨[17,12,12,11,10],0x5,0x80,1375⟩,
  ⟨[18,12,12,11,10],0x5,0x80,1375⟩,
  ⟨[19,12,12,11,10],0x5,0x80,1375⟩,
  ⟨[20,12,12,11,10],0x5,0x80,1375⟩,
  ⟨[21,12,12,11,10],0x5,0x80,1375⟩,
  ⟨[13,12,11,10],0x18101460108004b000d,0x58001200044000600024102d200040,1374⟩,
  ⟨[13,13,12,11,10],0x8200450008,0xb40022000080,1403⟩,
  ⟨[13,13,13,12,11,10],0x4,0x80,1404⟩,
  ⟨[14,13,13,12,11,10],0x3,0x80,1404⟩,
  ⟨[15,13,13,12,11,10],0x3,0x80,1404⟩]
def gateData88 : Array RowGate := #[
  ⟨[16,13,13,12,11,10],0x3,0x80,1404⟩,
  ⟨[14,13,12,11,10],0x8100440007,0x240027000080,1403⟩,
  ⟨[14,14,13,12,11,10],0x3,0x80,1409⟩,
  ⟨[15,14,13,12,11,10],0x3,0x80,1409⟩,
  ⟨[16,14,13,12,11,10],0x3,0x80,1409⟩,
  ⟨[15,13,12,11,10],0x8100440007,0x24002e000080,1403⟩,
  ⟨[15,15,13,12,11,10],0x3,0x80,1413⟩,
  ⟨[16,13,12,11,10],0x5,0x80,1403⟩,
  ⟨[17,13,12,11,10],0x5,0x80,1403⟩,
  ⟨[18,13,12,11,10],0x5,0x80,1403⟩,
  ⟨[19,13,12,11,10],0x5,0x80,1403⟩,
  ⟨[20,13,12,11,10],0x5,0x80,1403⟩,
  ⟨[14,12,11,10],0xc40088004b000d,0x3b000480011000040,1374⟩,
  ⟨[14,14,12,11,10],0x8100440007,0x24002e000080,1420⟩,
  ⟨[14,14,14,12,11,10],0x3,0x80,1421⟩,
  ⟨[15,14,14,12,11,10],0x3,0x80,1421⟩]
def gateData89 : Array RowGate := #[
  ⟨[15,14,12,11,10],0x8100440007,0x24002e000080,1420⟩,
  ⟨[15,15,14,12,11,10],0x3,0x80,1424⟩,
  ⟨[16,14,12,11,10],0x5,0x80,1420⟩,
  ⟨[17,14,12,11,10],0x5,0x80,1420⟩,
  ⟨[18,14,12,11,10],0x5,0x80,1420⟩,
  ⟨[19,14,12,11,10],0x5,0x80,1420⟩,
  ⟨[20,14,12,11,10],0x4,0x80,1420⟩,
  ⟨[15,12,11,10],0x2030148004b000e,0x290005810080001c30531401c0006080248070242f40,1374⟩,
  ⟨[15,15,12,11,10],0x8100440007,0x24002e000340,1431⟩,
  ⟨[15,15,15,12,11,10],0x3,0x80,1432⟩,
  ⟨[16,15,12,11,10],0x5,0x80,1431⟩,
  ⟨[17,15,12,11,10],0x5,0x80,1431⟩,
  ⟨[18,15,12,11,10],0x5,0x80,1431⟩,
  ⟨[19,15,12,11,10],0x4,0x80,1431⟩,
  ⟨[20,15,12,11,10],0x4,0x80,1431⟩,
  ⟨[16,12,11,10],0x14200c50048000b,0x940005800080401c0006140040,1374⟩]
def gateData90 : Array RowGate := #[
  ⟨[16,16,12,11,10],0x5,0x80,1439⟩,
  ⟨[17,16,12,11,10],0x5,0x80,1439⟩,
  ⟨[18,16,12,11,10],0x4,0x80,1439⟩,
  ⟨[19,16,12,11,10],0x4,0x80,1439⟩,
  ⟨[17,12,11,10],0x10100c50047000a,0x244003b000200007080040,1374⟩,
  ⟨[17,17,12,11,10],0x4,0x80,1444⟩,
  ⟨[18,17,12,11,10],0x4,0x80,1444⟩,
  ⟨[19,17,12,11,10],0x4,0x80,1444⟩,
  ⟨[18,12,11,10],0xc50047000b,0x82000200007140040,1374⟩,
  ⟨[18,18,12,11,10],0x4,0x340,1448⟩,
  ⟨[19,18,12,11,10],0x4,0x340,1448⟩,
  ⟨[19,12,11,10],0x8,0x40,1374⟩,
  ⟨[20,12,11,10],0x8,0x40,1374⟩,
  ⟨[21,12,11,10],0x7,0x40,1374⟩,
  ⟨[22,12,11,10],0x7,0x40,1374⟩,
  ⟨[23,12,11,10],0x7,0x40,1374⟩]
def gateData91 : Array RowGate := #[
  ⟨[24,12,11,10],0x7,0x40,1374⟩,
  ⟨[25,12,11,10],0x6,0x40,1374⟩,
  ⟨[13,11,10],0x2c202850247020901cc014e00d000530013,0x40001000040001004360000004351000000031800000033c0000,1231⟩,
  ⟨[13,13,11,10],0x1c1018500c9004b000d,0x160004800060002450b31c024002d1c0040,1458⟩,
  ⟨[13,13,13,11,10],0x8300450007,0x880022000080,1459⟩,
  ⟨[13,13,13,13,11,10],0x3,0x40,1460⟩,
  ⟨[14,13,13,13,11,10],0x3,0x40,1460⟩,
  ⟨[15,13,13,13,11,10],0x3,0x40,1460⟩,
  ⟨[16,13,13,13,11,10],0x3,0x40,1460⟩,
  ⟨[14,13,13,11,10],0x8100440007,0x240027000080,1459⟩,
  ⟨[14,14,13,13,11,10],0x3,0x80,1465⟩,
  ⟨[15,14,13,13,11,10],0x3,0x80,1465⟩,
  ⟨[15,13,13,11,10],0x8100440007,0x240027000080,1459⟩,
  ⟨[15,15,13,13,11,10],0x3,0x80,1468⟩,
  ⟨[16,13,13,11,10],0x5,0x80,1459⟩,
  ⟨[17,13,13,11,10],0x5,0x80,1459⟩]
def gateData92 : Array RowGate := #[
  ⟨[18,13,13,11,10],0x5,0x80,1459⟩,
  ⟨[19,13,13,11,10],0x5,0x80,1459⟩,
  ⟨[20,13,13,11,10],0x4,0x40,1459⟩,
  ⟨[14,13,11,10],0x1440088004b000d,0x250001c00060c1586011000040,1458⟩,
  ⟨[14,14,13,11,10],0x8100440007,0x240022000080,1475⟩,
  ⟨[14,14,14,13,11,10],0x3,0x80,1476⟩,
  ⟨[15,14,14,13,11,10],0x3,0x80,1476⟩,
  ⟨[15,14,13,11,10],0x8100440007,0x24002e000080,1475⟩,
  ⟨[15,15,14,13,11,10],0x3,0x80,1479⟩,
  ⟨[16,14,13,11,10],0x5,0x80,1475⟩,
  ⟨[17,14,13,11,10],0x5,0x80,1475⟩,
  ⟨[18,14,13,11,10],0x5,0x80,1475⟩,
  ⟨[19,14,13,11,10],0x4,0x40,1475⟩,
  ⟨[20,14,13,11,10],0x4,0x40,1475⟩,
  ⟨[15,13,11,10],0x18301050048000b,0xec00080001c20070001810091c0040,1458⟩,
  ⟨[15,15,13,11,10],0x5,0x80,1486⟩]
def gateData93 : Array RowGate := #[
  ⟨[16,15,13,11,10],0x5,0x80,1486⟩,
  ⟨[17,15,13,11,10],0x5,0x80,1486⟩,
  ⟨[18,15,13,11,10],0x4,0x80,1486⟩,
  ⟨[19,15,13,11,10],0x4,0x80,1486⟩,
  ⟨[16,13,11,10],0x10200c50048000b,0x64000a410080001c0006100040,1458⟩,
  ⟨[16,16,13,11,10],0x5,0x80,1492⟩,
  ⟨[17,16,13,11,10],0x4,0x80,1492⟩,
  ⟨[18,16,13,11,10],0x4,0x80,1492⟩,
  ⟨[19,16,13,11,10],0x4,0x80,1492⟩,
  ⟨[17,13,11,10],0x1050047000b,0x160002040080001c1006180040,1458⟩,
  ⟨[17,17,13,11,10],0x4,0x340,1497⟩,
  ⟨[18,17,13,11,10],0x4,0x340,1497⟩,
  ⟨[19,17,13,11,10],0x4,0x340,1497⟩,
  ⟨[18,13,11,10],0xc50047000a,0x29000583437100200007100040,1458⟩,
  ⟨[18,18,13,11,10],0x4,0x340,1501⟩,
  ⟨[19,13,11,10],0x8,0x40,1458⟩]
def gateData94 : Array RowGate := #[
  ⟨[20,13,11,10],0x7,0x40,1458⟩,
  ⟨[21,13,11,10],0x7,0x40,1458⟩,
  ⟨[22,13,11,10],0x7,0x40,1458⟩,
  ⟨[23,13,11,10],0x7,0x40,1458⟩,
  ⟨[24,13,11,10],0x6,0x40,1458⟩,
  ⟨[14,11,10],0x2810244020601c9018b010e009000520012,0x10000400010043c010ec0003010e89000010e42438000000,1231⟩,
  ⟨[14,14,11,10],0xc40087004a000c,0x25000480011000040,1509⟩,
  ⟨[14,14,14,11,10],0x8100440007,0xb40022000080,1510⟩,
  ⟨[14,14,14,14,11,10],0x3,0x80,1511⟩,
  ⟨[15,14,14,14,11,10],0x3,0x80,1511⟩,
  ⟨[15,14,14,11,10],0x5,0x80,1510⟩,
  ⟨[16,14,14,11,10],0x5,0x80,1510⟩,
  ⟨[17,14,14,11,10],0x5,0x80,1510⟩,
  ⟨[18,14,14,11,10],0x4,0x40,1510⟩,
  ⟨[19,14,14,11,10],0x4,0x40,1510⟩,
  ⟨[15,14,11,10],0x14300c50048000b,0x3b000200007040180009180040,1509⟩]
def gateData95 : Array RowGate := #[
  ⟨[15,15,14,11,10],0x5,0x80,1519⟩,
  ⟨[16,15,14,11,10],0x5,0x80,1519⟩,
  ⟨[17,15,14,11,10],0x4,0x40,1519⟩,
  ⟨[18,15,14,11,10],0x4,0x80,1519⟩,
  ⟨[19,15,14,11,10],0x4,0x80,1519⟩,
  ⟨[16,14,11,10],0x14100c50047000a,0x290002000071001c00060c0040,1509⟩,
  ⟨[16,16,14,11,10],0x4,0x80,1525⟩,
  ⟨[17,16,14,11,10],0x4,0x80,1525⟩,
  ⟨[18,16,14,11,10],0x4,0x80,1525⟩,
  ⟨[19,16,14,11,10],0x4,0x80,1525⟩,
  ⟨[17,14,11,10],0xc50047000a,0x3b0001c0006140040,1509⟩,
  ⟨[17,17,14,11,10],0x4,0x340,1530⟩,
  ⟨[18,17,14,11,10],0x4,0x340,1530⟩,
  ⟨[18,14,11,10],0xc40046000a,0xa400160802000070c0040,1509⟩,
  ⟨[18,18,14,11,10],0x4,0x340,1533⟩,
  ⟨[19,14,11,10],0x7,0x40,1509⟩]
def gateData96 : Array RowGate := #[
  ⟨[20,14,11,10],0x7,0x40,1509⟩,
  ⟨[21,14,11,10],0x7,0x40,1509⟩,
  ⟨[22,14,11,10],0x7,0x40,1509⟩,
  ⟨[23,14,11,10],0x6,0x40,1509⟩,
  ⟨[24,14,11,10],0x6,0x40,1509⟩,
  ⟨[15,11,10],0x28302460208018a014d008f004f0011,0x1000b5002d00003010f8643d0000000031800cd000000000,1231⟩,
  ⟨[15,15,11,10],0x10100c50047000a,0x580007000180009140040,1541⟩,
  ⟨[15,15,15,11,10],0x5,0x80,1542⟩,
  ⟨[16,15,15,11,10],0x4,0x80,1542⟩,
  ⟨[17,15,15,11,10],0x4,0x80,1542⟩,
  ⟨[18,15,15,11,10],0x4,0x80,1542⟩,
  ⟨[19,15,15,11,10],0x4,0x80,1542⟩,
  ⟨[16,15,11,10],0x14100c50047000a,0x290002000070c01c0006080040,1541⟩,
  ⟨[16,16,15,11,10],0x4,0x80,1548⟩,
  ⟨[17,16,15,11,10],0x4,0x80,1548⟩,
  ⟨[18,16,15,11,10],0x4,0x80,1548⟩]
def gateData97 : Array RowGate := #[
  ⟨[17,15,11,10],0x1040086000a,0x16000202007000184001000045,1541⟩,
  ⟨[17,17,15,11,10],0x4,0x80,1552⟩,
  ⟨[18,17,15,11,10],0x4,0x340,1552⟩,
  ⟨[18,15,11,10],0x1040086000a,0x290017410080001c2001000047,1541⟩,
  ⟨[18,18,15,11,10],0x4,0x340,1555⟩,
  ⟨[19,15,11,10],0x7,0x40,1541⟩,
  ⟨[20,15,11,10],0x7,0x40,1541⟩,
  ⟨[21,15,11,10],0x7,0x40,1541⟩,
  ⟨[22,15,11,10],0x6,0x40,1541⟩,
  ⟨[23,15,11,10],0x6,0x40,1541⟩,
  ⟨[24,15,11,10],0x6,0x40,1541⟩,
  ⟨[16,11,10],0x20301c50188014a010c00ce004f0011,0x100004002d8044101100043f0000000030c0000,1231⟩,
  ⟨[16,16,11,10],0xc40046000a,0x2000070801c0006040040,1563⟩,
  ⟨[16,16,16,11,10],0x4,0x80,1564⟩,
  ⟨[17,16,16,11,10],0x4,0x80,1564⟩,
  ⟨[18,16,16,11,10],0x4,0x340,1564⟩]
def gateData98 : Array RowGate := #[
  ⟨[17,16,11,10],0x1040086000a,0x16000201007000183001000044,1563⟩,
  ⟨[17,17,16,11,10],0x4,0x80,1568⟩,
  ⟨[18,17,16,11,10],0x4,0x340,1568⟩,
  ⟨[18,16,11,10],0x7,0x40,1563⟩,
  ⟨[19,16,11,10],0x7,0x40,1563⟩,
  ⟨[20,16,11,10],0x7,0x40,1563⟩,
  ⟨[21,16,11,10],0x6,0x40,1563⟩,
  ⟨[22,16,11,10],0x6,0x40,1563⟩,
  ⟨[23,16,11,10],0x6,0x40,1563⟩,
  ⟨[17,11,10],0x20201c401860149010b00ce004e0010,0x1000040001004440110c0442000000000140000,1231⟩,
  ⟨[17,17,11,10],0xc400460009,0x250001c0006080040,1577⟩,
  ⟨[17,17,17,11,10],0x4,0x80,1578⟩,
  ⟨[18,17,11,10],0x7,0x40,1577⟩,
  ⟨[19,17,11,10],0x7,0x40,1577⟩,
  ⟨[20,17,11,10],0x6,0x40,1577⟩,
  ⟨[21,17,11,10],0x6,0x40,1577⟩]
def gateData99 : Array RowGate := #[
  ⟨[22,17,11,10],0x6,0x40,1577⟩,
  ⟨[23,17,11,10],0x6,0x40,1577⟩,
  ⟨[18,11,10],0x1820144010600c8008a004c000e,0xc00030001000030000c0000000000,1231⟩,
  ⟨[18,18,11,10],0x7,0x40,1586⟩,
  ⟨[19,18,11,10],0x6,0x40,1586⟩,
  ⟨[20,18,11,10],0x6,0x40,1586⟩,
  ⟨[21,18,11,10],0x6,0x40,1586⟩,
  ⟨[22,18,11,10],0x6,0x40,1586⟩,
  ⟨[23,18,11,10],0x5,0x40,1586⟩,
  ⟨[19,11,10],0x144010600c8008a004c000e,0x30001000030000c0000000000,1231⟩,
  ⟨[19,19,11,10],0x6,0x40,1593⟩,
  ⟨[20,19,11,10],0x6,0x40,1593⟩,
  ⟨[21,19,11,10],0x6,0x40,1593⟩,
  ⟨[22,19,11,10],0x5,0x40,1593⟩,
  ⟨[20,11,10],0x143010500c70089004b000d,0x30000c00030000c0000000000,1231⟩,
  ⟨[20,20,11,10],0x6,0x40,1598⟩]
def gateData100 : Array RowGate := #[
  ⟨[21,20,11,10],0x5,0x40,1598⟩,
  ⟨[22,20,11,10],0x5,0x40,1598⟩,
  ⟨[21,11,10],0x10500c70089004b000d,0x1000030000c0000000000,1231⟩,
  ⟨[21,21,11,10],0x5,0x40,1602⟩,
  ⟨[22,21,11,10],0x5,0x40,1602⟩,
  ⟨[22,11,10],0xa,0x0,1231⟩,
  ⟨[23,11,10],0xa,0x0,1231⟩,
  ⟨[24,11,10],0xa,0x0,1231⟩,
  ⟨[25,11,10],0x9,0x0,1231⟩,
  ⟨[26,11,10],0x9,0x0,1231⟩,
  ⟨[27,11,10],0x9,0x0,1231⟩,
  ⟨[28,11,10],0x9,0x0,1231⟩,
  ⟨[29,11,10],0x8,0x0,1231⟩,
  ⟨[12,10],0x11c300000000000000000000000000000000000011811142110410860000000000000000000000000000104110030fc50f870e890e0c000000000000000000000d820d040cc60c880c0b0b8d0a9009910000000000000942090408c60889080c078e0710061204d403d6000003810345030702c9028c024e01d101920115009700580019,0x1c00038000f0003c00140003c145300084002100134000e0002c100c1d148802c01144b0260114010260113c3043000d4003501138a03501134c03d002c8d01339130f00b0003020102404d0032002c40032000c800320112cb03201128d03201124f0100004c70193c155100c0004010132406510554803000100c04cb0194c00c002a01120000a00028000a0002804473d118000001114e0000000c4000000000,1230⟩,
  ⟨[12,12,10],0x2810244020701c9018b010e00d000520013,0x1000040115c00040115800000115454540000000032c0000,1613⟩,
  ⟨[12,12,12,10],0x14201060089004b000d,0x200007040440011002f8801d000040,1614⟩]
def gateData101 : Array RowGate := #[
  ⟨[12,12,12,12,10],0x8300460008,0x880038000080,1615⟩,
  ⟨[12,12,12,12,12,10],0x420004,0x65000080,1616⟩,
  ⟨[12,12,12,12,12,12,10],0x2,0x40,1617⟩,
  ⟨[13,12,12,12,12,10],0x4,0x80,1616⟩,
  ⟨[14,12,12,12,12,10],0x4,0x80,1616⟩,
  ⟨[15,12,12,12,12,10],0x3,0x40,1616⟩,
  ⟨[16,12,12,12,12,10],0x3,0x40,1616⟩,
  ⟨[13,12,12,12,10],0x8300450008,0x1c80027000080,1615⟩,
  ⟨[13,13,12,12,12,10],0x4,0x80,1623⟩,
  ⟨[14,13,12,12,12,10],0x3,0x40,1623⟩,
  ⟨[15,13,12,12,12,10],0x3,0x40,1623⟩,
  ⟨[16,13,12,12,12,10],0x3,0x40,1623⟩,
  ⟨[14,12,12,12,10],0x8100440007,0x240027000080,1615⟩,
  ⟨[14,14,12,12,12,10],0x3,0x80,1628⟩,
  ⟨[15,14,12,12,12,10],0x3,0x80,1628⟩,
  ⟨[16,14,12,12,12,10],0x3,0x80,1628⟩]
def gateData102 : Array RowGate := #[
  ⟨[15,12,12,12,10],0x8100440007,0x24001d000080,1615⟩,
  ⟨[15,15,12,12,12,10],0x3,0x80,1632⟩,
  ⟨[16,12,12,12,10],0x5,0x80,1615⟩,
  ⟨[17,12,12,12,10],0x5,0x80,1615⟩,
  ⟨[18,12,12,12,10],0x5,0x80,1615⟩,
  ⟨[19,12,12,12,10],0x5,0x80,1615⟩,
  ⟨[20,12,12,12,10],0x5,0x80,1615⟩,
  ⟨[13,12,12,10],0xc50088004b000d,0x1200044001d000040,1614⟩,
  ⟨[13,13,12,12,10],0x8200440007,0x9c0022000080,1639⟩,
  ⟨[13,13,13,12,12,10],0x3,0x40,1640⟩,
  ⟨[14,13,13,12,12,10],0x3,0x80,1640⟩,
  ⟨[15,13,13,12,12,10],0x3,0x80,1640⟩,
  ⟨[16,13,13,12,12,10],0x3,0x80,1640⟩,
  ⟨[14,13,12,12,10],0x8100440007,0x24002e000080,1639⟩,
  ⟨[14,14,13,12,12,10],0x3,0x80,1645⟩,
  ⟨[15,14,13,12,12,10],0x3,0x80,1645⟩]
def gateData103 : Array RowGate := #[
  ⟨[15,13,12,12,10],0x8100440007,0x24002e000080,1639⟩,
  ⟨[15,15,13,12,12,10],0x3,0x80,1648⟩,
  ⟨[16,13,12,12,10],0x5,0x80,1639⟩,
  ⟨[17,13,12,12,10],0x5,0x80,1639⟩,
  ⟨[18,13,12,12,10],0x5,0x80,1639⟩,
  ⟨[19,13,12,12,10],0x5,0x80,1639⟩,
  ⟨[20,13,12,12,10],0x4,0x40,1639⟩,
  ⟨[14,12,12,10],0x2040148008b000d,0x940007000183056180180009101807001000047,1614⟩,
  ⟨[14,14,12,12,10],0x8100440007,0x240022000080,1655⟩,
  ⟨[14,14,14,12,12,10],0x3,0x80,1656⟩,
  ⟨[15,14,14,12,12,10],0x3,0x80,1656⟩,
  ⟨[15,14,12,12,10],0x8100440007,0x24002e000080,1655⟩,
  ⟨[15,15,14,12,12,10],0x3,0x80,1659⟩,
  ⟨[16,14,12,12,10],0x5,0x80,1655⟩,
  ⟨[17,14,12,12,10],0x5,0x80,1655⟩,
  ⟨[18,14,12,12,10],0x5,0x80,1655⟩]
def gateData104 : Array RowGate := #[
  ⟨[19,14,12,12,10],0x4,0x40,1655⟩,
  ⟨[20,14,12,12,10],0x4,0x40,1655⟩,
  ⟨[15,12,12,10],0x18301050048000b,0xec00080001c20070001810091c0040,1614⟩,
  ⟨[15,15,12,12,10],0x5,0x80,1666⟩,
  ⟨[16,15,12,12,10],0x5,0x80,1666⟩,
  ⟨[17,15,12,12,10],0x5,0x80,1666⟩,
  ⟨[18,15,12,12,10],0x4,0x80,1666⟩,
  ⟨[19,15,12,12,10],0x4,0x80,1666⟩,
  ⟨[16,12,12,10],0x14101050087000b,0x64000200007000184001000045,1614⟩,
  ⟨[16,16,12,12,10],0x5,0x340,1672⟩,
  ⟨[17,16,12,12,10],0x4,0x80,1672⟩,
  ⟨[18,16,12,12,10],0x4,0x80,1672⟩,
  ⟨[19,16,12,12,10],0x4,0x80,1672⟩,
  ⟨[17,12,12,10],0x1450087000b,0x580008100200007040186001000047,1614⟩,
  ⟨[17,17,12,12,10],0x4,0x340,1677⟩,
  ⟨[18,17,12,12,10],0x4,0x340,1677⟩]
def gateData105 : Array RowGate := #[
  ⟨[19,17,12,12,10],0x4,0x340,1677⟩,
  ⟨[18,12,12,10],0xc30046000a,0x29000200007100040,1614⟩,
  ⟨[18,18,12,12,10],0x4,0x340,1681⟩,
  ⟨[19,12,12,10],0x8,0x40,1614⟩,
  ⟨[20,12,12,10],0x7,0x40,1614⟩,
  ⟨[21,12,12,10],0x7,0x40,1614⟩,
  ⟨[22,12,12,10],0x7,0x40,1614⟩,
  ⟨[23,12,12,10],0x7,0x40,1614⟩,
  ⟨[24,12,12,10],0x6,0x40,1614⟩,
  ⟨[13,12,10],0x2810244020601c9014b010d00d000520012,0x1000040001000040000c0459140100458000000003380000,1613⟩,
  ⟨[13,13,12,10],0xc40088004b000d,0x1200044001d000040,1689⟩,
  ⟨[13,13,13,12,10],0x8200440007,0x880022000080,1690⟩,
  ⟨[13,13,13,13,12,10],0x3,0x40,1691⟩,
  ⟨[14,13,13,13,12,10],0x3,0x80,1691⟩,
  ⟨[15,13,13,13,12,10],0x3,0x80,1691⟩,
  ⟨[14,13,13,12,10],0x8100440007,0x240022000080,1690⟩]
def gateData106 : Array RowGate := #[
  ⟨[14,14,13,13,12,10],0x3,0x80,1695⟩,
  ⟨[15,14,13,13,12,10],0x3,0x80,1695⟩,
  ⟨[15,13,13,12,10],0x8100440007,0x24002e000080,1690⟩,
  ⟨[15,15,13,13,12,10],0x3,0x80,1698⟩,
  ⟨[16,13,13,12,10],0x5,0x80,1690⟩,
  ⟨[17,13,13,12,10],0x5,0x80,1690⟩,
  ⟨[18,13,13,12,10],0x5,0x80,1690⟩,
  ⟨[19,13,13,12,10],0x4,0x40,1690⟩,
  ⟨[20,13,13,12,10],0x4,0x40,1690⟩,
  ⟨[14,13,12,10],0xc30087004a000c,0x8000480011000040,1689⟩,
  ⟨[14,14,13,12,10],0x8100440007,0xb40022000080,1705⟩,
  ⟨[14,14,14,13,12,10],0x3,0x80,1706⟩,
  ⟨[15,14,14,13,12,10],0x3,0x80,1706⟩,
  ⟨[15,14,13,12,10],0x5,0x80,1705⟩,
  ⟨[16,14,13,12,10],0x5,0x80,1705⟩,
  ⟨[17,14,13,12,10],0x5,0x80,1705⟩]
def gateData107 : Array RowGate := #[
  ⟨[18,14,13,12,10],0x4,0x80,1705⟩,
  ⟨[19,14,13,12,10],0x4,0x80,1705⟩,
  ⟨[15,13,12,10],0x14200c50048000b,0x16000200007040180009180040,1689⟩,
  ⟨[15,15,13,12,10],0x5,0x80,1714⟩,
  ⟨[16,15,13,12,10],0x5,0x80,1714⟩,
  ⟨[17,15,13,12,10],0x4,0x80,1714⟩,
  ⟨[18,15,13,12,10],0x4,0x80,1714⟩,
  ⟨[19,15,13,12,10],0x4,0x80,1714⟩,
  ⟨[16,13,12,10],0x14100c50047000a,0x290002000071001c00060c0040,1689⟩,
  ⟨[16,16,13,12,10],0x4,0x80,1720⟩,
  ⟨[17,16,13,12,10],0x4,0x80,1720⟩,
  ⟨[18,16,13,12,10],0x4,0x80,1720⟩,
  ⟨[19,16,13,12,10],0x4,0x80,1720⟩,
  ⟨[17,13,12,10],0xc50047000a,0x3b0001c0006140040,1689⟩,
  ⟨[17,17,13,12,10],0x4,0x340,1725⟩,
  ⟨[18,17,13,12,10],0x4,0x340,1725⟩]
def gateData108 : Array RowGate := #[
  ⟨[18,13,12,10],0xc40046000a,0xa400160802000070c0040,1689⟩,
  ⟨[18,18,13,12,10],0x4,0x340,1728⟩,
  ⟨[19,13,12,10],0x7,0x40,1689⟩,
  ⟨[20,13,12,10],0x7,0x40,1689⟩,
  ⟨[21,13,12,10],0x7,0x40,1689⟩,
  ⟨[22,13,12,10],0x7,0x40,1689⟩,
  ⟨[23,13,12,10],0x6,0x40,1689⟩,
  ⟨[24,13,12,10],0x6,0x40,1689⟩,
  ⟨[14,12,10],0x28302450208014a00cd008f00510011,0x1000040117800040000c745d20000045c0d16c045a000000,1613⟩,
  ⟨[14,14,12,10],0xc300860049000b,0x200007080480011000040,1736⟩,
  ⟨[14,14,14,12,10],0x430006,0x27000080,1737⟩,
  ⟨[14,14,14,14,12,10],0x3,0x80,1738⟩,
  ⟨[15,14,14,12,10],0x5,0x80,1737⟩,
  ⟨[16,14,14,12,10],0x5,0x80,1737⟩,
  ⟨[17,14,14,12,10],0x4,0x40,1737⟩,
  ⟨[18,14,14,12,10],0x4,0x80,1737⟩]
def gateData109 : Array RowGate := #[
  ⟨[19,14,14,12,10],0x4,0x80,1737⟩,
  ⟨[15,14,12,10],0x10100c50047000a,0x580012000180009140040,1736⟩,
  ⟨[15,15,14,12,10],0x5,0x80,1745⟩,
  ⟨[16,15,14,12,10],0x4,0x80,1745⟩,
  ⟨[17,15,14,12,10],0x4,0x80,1745⟩,
  ⟨[18,15,14,12,10],0x4,0x80,1745⟩,
  ⟨[19,15,14,12,10],0x4,0x80,1745⟩,
  ⟨[16,14,12,10],0x10100c50047000a,0xa400250001c0006080040,1736⟩,
  ⟨[16,16,14,12,10],0x4,0x80,1751⟩,
  ⟨[17,16,14,12,10],0x4,0x80,1751⟩,
  ⟨[18,16,14,12,10],0x4,0x80,1751⟩,
  ⟨[17,14,12,10],0x1040086000a,0x16000202007000184001000045,1736⟩,
  ⟨[17,17,14,12,10],0x4,0x80,1755⟩,
  ⟨[18,17,14,12,10],0x4,0x340,1755⟩,
  ⟨[18,14,12,10],0x1040086000a,0x290017410080001c2001000047,1736⟩,
  ⟨[18,18,14,12,10],0x4,0x340,1758⟩]
def gateData110 : Array RowGate := #[
  ⟨[19,14,12,10],0x7,0x40,1736⟩,
  ⟨[20,14,12,10],0x7,0x40,1736⟩,
  ⟨[21,14,12,10],0x7,0x40,1736⟩,
  ⟨[22,14,12,10],0x6,0x40,1736⟩,
  ⟨[23,14,12,10],0x6,0x40,1736⟩,
  ⟨[24,14,12,10],0x6,0x40,1736⟩,
  ⟨[15,12,10],0x20301c501870149010c00cf004f0011,0x10000400010000400010045f000000000300000,1613⟩,
  ⟨[15,15,12,10],0x14100c50047000a,0x160001c0006100180009100040,1766⟩,
  ⟨[15,15,15,12,10],0x4,0x80,1767⟩,
  ⟨[16,15,15,12,10],0x4,0x80,1767⟩,
  ⟨[17,15,15,12,10],0x4,0x80,1767⟩,
  ⟨[18,15,15,12,10],0x4,0x80,1767⟩,
  ⟨[16,15,12,10],0xc40046000a,0x2000070801c0006040040,1766⟩,
  ⟨[16,16,15,12,10],0x4,0x80,1772⟩,
  ⟨[17,16,15,12,10],0x4,0x80,1772⟩,
  ⟨[18,16,15,12,10],0x4,0x340,1772⟩]
def gateData111 : Array RowGate := #[
  ⟨[17,15,12,10],0x1040086000a,0xec0007000183001000044,1766⟩,
  ⟨[17,17,15,12,10],0x4,0x80,1776⟩,
  ⟨[18,17,15,12,10],0x4,0x340,1776⟩,
  ⟨[18,15,12,10],0x7,0x40,1766⟩,
  ⟨[19,15,12,10],0x7,0x40,1766⟩,
  ⟨[20,15,12,10],0x7,0x40,1766⟩,
  ⟨[21,15,12,10],0x6,0x40,1766⟩,
  ⟨[22,15,12,10],0x6,0x40,1766⟩,
  ⟨[23,15,12,10],0x6,0x40,1766⟩,
  ⟨[16,12,10],0x20201c401870149010b00ce004e0010,0x1000040118400bf000100460000000003080000,1613⟩,
  ⟨[16,16,12,10],0x840046000a,0x80001c1006000040,1785⟩,
  ⟨[16,16,16,12,10],0x4,0x80,1786⟩,
  ⟨[17,16,16,12,10],0x4,0x80,1786⟩,
  ⟨[18,16,16,12,10],0x4,0x340,1786⟩,
  ⟨[17,16,12,10],0xc400460009,0x250001c0006080040,1785⟩,
  ⟨[17,17,16,12,10],0x4,0x80,1790⟩]
def gateData112 : Array RowGate := #[
  ⟨[18,16,12,10],0x7,0x40,1785⟩,
  ⟨[19,16,12,10],0x7,0x40,1785⟩,
  ⟨[20,16,12,10],0x6,0x40,1785⟩,
  ⟨[21,16,12,10],0x6,0x40,1785⟩,
  ⟨[22,16,12,10],0x6,0x40,1785⟩,
  ⟨[23,16,12,10],0x6,0x40,1785⟩,
  ⟨[17,12,10],0x20101c401860148010b00ce004e000f,0x100004000100004000100462000000003140000,1613⟩,
  ⟨[17,17,12,10],0xc400460008,0x250001c0006040040,1798⟩,
  ⟨[17,17,17,12,10],0x3,0x40,1799⟩,
  ⟨[18,17,12,10],0x7,0x40,1798⟩,
  ⟨[19,17,12,10],0x6,0x40,1798⟩,
  ⟨[20,17,12,10],0x6,0x40,1798⟩,
  ⟨[21,17,12,10],0x6,0x40,1798⟩,
  ⟨[22,17,12,10],0x6,0x40,1798⟩,
  ⟨[23,17,12,10],0x5,0x40,1798⟩,
  ⟨[18,12,10],0x144010600c8008a004c000e,0x40001000030000c0000000000,1613⟩]
def gateData113 : Array RowGate := #[
  ⟨[18,18,12,10],0x6,0x40,1807⟩,
  ⟨[19,18,12,10],0x6,0x40,1807⟩,
  ⟨[20,18,12,10],0x6,0x40,1807⟩,
  ⟨[21,18,12,10],0x6,0x40,1807⟩,
  ⟨[22,18,12,10],0x5,0x40,1807⟩,
  ⟨[19,12,10],0x143010500c70089004b000d,0x4000100003000000000000000,1613⟩,
  ⟨[19,19,12,10],0x6,0x40,1813⟩,
  ⟨[20,19,12,10],0x6,0x40,1813⟩,
  ⟨[21,19,12,10],0x5,0x40,1813⟩,
  ⟨[22,19,12,10],0x5,0x40,1813⟩,
  ⟨[20,12,10],0x10500c70089004b000d,0x1000030000c0000000000,1613⟩,
  ⟨[20,20,12,10],0x5,0x40,1818⟩,
  ⟨[21,20,12,10],0x5,0x40,1818⟩,
  ⟨[22,20,12,10],0x5,0x40,1818⟩,
  ⟨[21,12,10],0x10400c60088004a000c,0x100003000000000000000,1613⟩,
  ⟨[21,21,12,10],0x5,0x40,1822⟩]
def gateData114 : Array RowGate := #[
  ⟨[22,12,10],0xa,0x0,1613⟩,
  ⟨[23,12,10],0xa,0x0,1613⟩,
  ⟨[24,12,10],0x9,0x0,1613⟩,
  ⟨[25,12,10],0x9,0x0,1613⟩,
  ⟨[26,12,10],0x9,0x0,1613⟩,
  ⟨[27,12,10],0x9,0x0,1613⟩,
  ⟨[28,12,10],0x8,0x0,1613⟩,
  ⟨[13,10],0x10810000000000000000000000000000000000000000104110030f85000000000000000000000000000000000f420ec40e060d480d0a000000000000000000000cc10c430c050bc70b4a0acc0a0f09900000000000000941090308c50888080b078d070f061105130415000003c103840346030902cb028e025001920114009600570019,0xc0001a00068001c00068100e00038001f0803c000e0407c300f00038301f100800470000840026080f4002f000bc046f240bc046e2c0d0046d351b0e02c00040e036000d80079000d40035011aca035011a8c035011a4e00c000404013311a1000c0004060133811cf00b0003010102004d00030119c002a01198000a0119404640000000031d18d00000000d00000000c9000000000,1230⟩,
  ⟨[13,13,10],0x2c30285024801cb014d00cf00510011,0x4000100004000000473080000472100000471280000003140000,1831⟩,
  ⟨[13,13,13,10],0x18101440088004a000c,0x2000120001800090c180601d000040,1832⟩,
  ⟨[13,13,13,13,10],0x8200440007,0x880038000080,1833⟩,
  ⟨[13,13,13,13,13,10],0x3,0x40,1834⟩,
  ⟨[14,13,13,13,13,10],0x3,0x40,1834⟩,
  ⟨[15,13,13,13,13,10],0x3,0x80,1834⟩,
  ⟨[14,13,13,13,10],0x8100440007,0xb40027000080,1833⟩,
  ⟨[14,14,13,13,13,10],0x3,0x80,1838⟩]
def gateData115 : Array RowGate := #[
  ⟨[15,14,13,13,13,10],0x3,0x80,1838⟩,
  ⟨[15,13,13,13,10],0x5,0x80,1833⟩,
  ⟨[16,13,13,13,10],0x5,0x80,1833⟩,
  ⟨[17,13,13,13,10],0x5,0x80,1833⟩,
  ⟨[18,13,13,13,10],0x4,0x40,1833⟩,
  ⟨[19,13,13,13,10],0x4,0x40,1833⟩,
  ⟨[14,13,13,10],0xc300860049000b,0x200007080480011000040,1832⟩,
  ⟨[14,14,13,13,10],0x430006,0x27000080,1846⟩,
  ⟨[14,14,14,13,13,10],0x3,0x80,1847⟩,
  ⟨[15,14,13,13,10],0x5,0x80,1846⟩,
  ⟨[16,14,13,13,10],0x5,0x80,1846⟩,
  ⟨[17,14,13,13,10],0x4,0x40,1846⟩,
  ⟨[18,14,13,13,10],0x4,0x80,1846⟩,
  ⟨[19,14,13,13,10],0x4,0x80,1846⟩,
  ⟨[15,13,13,10],0x10100c50047000a,0x580012000180009140040,1832⟩,
  ⟨[15,15,13,13,10],0x5,0x80,1854⟩]
def gateData116 : Array RowGate := #[
  ⟨[16,15,13,13,10],0x4,0x80,1854⟩,
  ⟨[17,15,13,13,10],0x4,0x80,1854⟩,
  ⟨[18,15,13,13,10],0x4,0x80,1854⟩,
  ⟨[19,15,13,13,10],0x4,0x80,1854⟩,
  ⟨[16,13,13,10],0x10100c50047000a,0xa400250001c0006080040,1832⟩,
  ⟨[16,16,13,13,10],0x4,0x80,1860⟩,
  ⟨[17,16,13,13,10],0x4,0x80,1860⟩,
  ⟨[18,16,13,13,10],0x4,0x80,1860⟩,
  ⟨[17,13,13,10],0x1040086000a,0x16000202007000184001000045,1832⟩,
  ⟨[17,17,13,13,10],0x4,0x80,1864⟩,
  ⟨[18,17,13,13,10],0x4,0x340,1864⟩,
  ⟨[18,13,13,10],0x1040086000a,0x290017410080001c2001000047,1832⟩,
  ⟨[18,18,13,13,10],0x4,0x340,1867⟩,
  ⟨[19,13,13,10],0x7,0x40,1832⟩,
  ⟨[20,13,13,10],0x7,0x40,1832⟩,
  ⟨[21,13,13,10],0x7,0x40,1832⟩]
def gateData117 : Array RowGate := #[
  ⟨[22,13,13,10],0x6,0x40,1832⟩,
  ⟨[23,13,13,10],0x6,0x40,1832⟩,
  ⟨[24,13,13,10],0x6,0x40,1832⟩,
  ⟨[14,13,10],0x2820245020801ca014c010e00900012,0x100478011dc04760000c04751d1d000000000c9000000002,1831⟩,
  ⟨[14,14,13,10],0xc300850048000a,0x200007040180011000040,1875⟩,
  ⟨[14,14,14,13,10],0x430005,0x38000080,1876⟩,
  ⟨[14,14,14,14,13,10],0x2,0x40,1877⟩,
  ⟨[15,14,14,13,10],0x5,0x80,1876⟩,
  ⟨[16,14,14,13,10],0x4,0x40,1876⟩,
  ⟨[17,14,14,13,10],0x4,0x40,1876⟩,
  ⟨[18,14,14,13,10],0x4,0x80,1876⟩,
  ⟨[19,14,14,13,10],0x4,0x80,1876⟩,
  ⟨[15,14,13,10],0x14100c50047000a,0x160001c0006100180009100040,1875⟩,
  ⟨[15,15,14,13,10],0x4,0x80,1884⟩,
  ⟨[16,15,14,13,10],0x4,0x80,1884⟩,
  ⟨[17,15,14,13,10],0x4,0x80,1884⟩]
def gateData118 : Array RowGate := #[
  ⟨[18,15,14,13,10],0x4,0x80,1884⟩,
  ⟨[16,14,13,10],0xc40046000a,0x2000070801c0006040040,1875⟩,
  ⟨[16,16,14,13,10],0x4,0x80,1889⟩,
  ⟨[17,16,14,13,10],0x4,0x80,1889⟩,
  ⟨[18,16,14,13,10],0x4,0x340,1889⟩,
  ⟨[17,14,13,10],0xc40046000a,0x5800080401c00060c0080,1875⟩,
  ⟨[17,17,14,13,10],0x4,0x80,1893⟩,
  ⟨[18,17,14,13,10],0x4,0x340,1893⟩,
  ⟨[18,14,13,10],0x7,0x40,1875⟩,
  ⟨[19,14,13,10],0x7,0x40,1875⟩,
  ⟨[20,14,13,10],0x7,0x40,1875⟩,
  ⟨[21,14,13,10],0x6,0x40,1875⟩,
  ⟨[22,14,13,10],0x6,0x40,1875⟩,
  ⟨[23,14,13,10],0x6,0x40,1875⟩,
  ⟨[15,13,10],0x20201c401870149010b00ce004e0010,0x100004011ec00b8011e804790000000002c0000,1831⟩,
  ⟨[15,15,13,10],0x14100c40047000a,0x80001c00060c01800090c0040,1902⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,15,15,13,10],0x4,0x80,1903⟩,
  ⟨[16,15,15,13,10],0x4,0x80,1903⟩,
  ⟨[17,15,15,13,10],0x4,0x80,1903⟩,
  ⟨[18,15,15,13,10],0x4,0x80,1903⟩,
  ⟨[16,15,13,10],0x840046000a,0x80001c1006000040,1902⟩,
  ⟨[16,16,15,13,10],0x4,0x80,1908⟩,
  ⟨[17,16,15,13,10],0x4,0x80,1908⟩,
  ⟨[18,16,15,13,10],0x4,0x340,1908⟩,
  ⟨[17,15,13,10],0xc400460009,0x250001c0006080040,1902⟩,
  ⟨[17,17,15,13,10],0x4,0x80,1912⟩,
  ⟨[18,15,13,10],0x7,0x40,1902⟩,
  ⟨[19,15,13,10],0x7,0x40,1902⟩,
  ⟨[20,15,13,10],0x6,0x40,1902⟩,
  ⟨[21,15,13,10],0x6,0x40,1902⟩,
  ⟨[22,15,13,10],0x6,0x40,1902⟩,
  ⟨[23,15,13,10],0x6,0x40,1902⟩]
def gateData120 : Array RowGate := #[
  ⟨[16,13,10],0x20101c401860149010b00ce004e000f,0x10047f011f800b9011f4047c000000003200000,1831⟩,
  ⟨[16,16,13,10],0xc400460009,0x12000180009140040,1920⟩,
  ⟨[16,16,16,13,10],0x4,0x80,1921⟩,
  ⟨[17,16,16,13,10],0x4,0x80,1921⟩,
  ⟨[17,16,13,10],0xc400460008,0x250001c0006040040,1920⟩,
  ⟨[17,17,16,13,10],0x3,0x40,1924⟩,
  ⟨[18,16,13,10],0x7,0x40,1920⟩,
  ⟨[19,16,13,10],0x6,0x40,1920⟩,
  ⟨[20,16,13,10],0x6,0x40,1920⟩,
  ⟨[21,16,13,10],0x6,0x40,1920⟩,
  ⟨[22,16,13,10],0x6,0x40,1920⟩,
  ⟨[23,16,13,10],0x5,0x40,1920⟩,
  ⟨[17,13,10],0x20201c60188010b00cd004e000e,0x100482002e80000012041480000000003280000,1831⟩,
  ⟨[17,17,13,10],0x8400460008,0x2000070814c3011000040,1932⟩,
  ⟨[17,17,17,13,10],0x3,0x40,1933⟩,
  ⟨[18,17,13,10],0x6,0x40,1932⟩]
def gateData121 : Array RowGate := #[
  ⟨[19,17,13,10],0x6,0x40,1932⟩,
  ⟨[20,17,13,10],0x6,0x40,1932⟩,
  ⟨[21,17,13,10],0x6,0x40,1932⟩,
  ⟨[22,17,13,10],0x5,0x40,1932⟩,
  ⟨[18,13,10],0x143010500c70089004b000d,0x40001000030000c0000000000,1831⟩,
  ⟨[18,18,13,10],0x6,0x40,1940⟩,
  ⟨[19,18,13,10],0x6,0x40,1940⟩,
  ⟨[20,18,13,10],0x6,0x40,1940⟩,
  ⟨[21,18,13,10],0x5,0x40,1940⟩,
  ⟨[22,18,13,10],0x5,0x40,1940⟩,
  ⟨[19,13,10],0x143010500c70089004b000d,0x40001000040000c0000000000,1831⟩,
  ⟨[19,19,13,10],0x6,0x40,1946⟩,
  ⟨[20,19,13,10],0x5,0x40,1946⟩,
  ⟨[21,19,13,10],0x5,0x40,1946⟩,
  ⟨[22,19,13,10],0x5,0x40,1946⟩,
  ⟨[20,13,10],0x10400c60088004a000c,0x1000030000c0000000000,1831⟩]
def gateData122 : Array RowGate := #[
  ⟨[20,20,13,10],0x5,0x40,1951⟩,
  ⟨[21,20,13,10],0x5,0x40,1951⟩,
  ⟨[21,13,10],0x10400c60088004a000c,0x1000030000c0000000000,1831⟩,
  ⟨[21,21,13,10],0x5,0x40,1954⟩,
  ⟨[22,13,10],0xa,0x0,1831⟩,
  ⟨[23,13,10],0x9,0x0,1831⟩,
  ⟨[24,13,10],0x9,0x0,1831⟩,
  ⟨[25,13,10],0x9,0x0,1831⟩,
  ⟨[26,13,10],0x9,0x0,1831⟩,
  ⟨[27,13,10],0x8,0x0,1831⟩,
  ⟨[28,13,10],0x8,0x0,1831⟩,
  ⟨[14,10],0xe420dc4000000000000000000000000000000000d810d020c840bc70b090000000000000000000000000ac10a440a060989090b088d07cf0000000000000000078207440708068a060c058e05100412035400000000030302c50288024b020d01cf01910113009600560017,0x170007800170803c00140003c10140003c30140003c50281806800140803c74910007c00210c0dc00370124080370123ca02c01238c02001234d48c38098002600114002f0122c902f01228b02f01224d02f01220f00b0003050102d21d100b000307010340a8002a00028000a0121804850121000000120cb0000000cd000000000,1230⟩,
  ⟨[14,14,10],0x242020401c70189014b00ce004e0010,0x4970125804950125004930000c04922800000001c0000,1963⟩,
  ⟨[14,14,14,10],0x10200c50048000a,0x1c001100024002d1c0040,1964⟩,
  ⟨[14,14,14,14,10],0x430005,0x38000080,1965⟩,
  ⟨[14,14,14,14,14,10],0x2,0x40,1966⟩]
def gateData123 : Array RowGate := #[
  ⟨[15,14,14,14,10],0x4,0x80,1965⟩,
  ⟨[16,14,14,14,10],0x4,0x80,1965⟩,
  ⟨[17,14,14,14,10],0x4,0x80,1965⟩,
  ⟨[18,14,14,14,10],0x4,0x80,1965⟩,
  ⟨[15,14,14,10],0x14100c40047000a,0x80001c00060c01800090c0040,1964⟩,
  ⟨[15,15,14,14,10],0x4,0x80,1972⟩,
  ⟨[16,15,14,14,10],0x4,0x80,1972⟩,
  ⟨[17,15,14,14,10],0x4,0x80,1972⟩,
  ⟨[18,15,14,14,10],0x4,0x80,1972⟩,
  ⟨[16,14,14,10],0x840046000a,0x80001c1006000040,1964⟩,
  ⟨[16,16,14,14,10],0x4,0x80,1977⟩,
  ⟨[17,16,14,14,10],0x4,0x80,1977⟩,
  ⟨[18,16,14,14,10],0x4,0x340,1977⟩,
  ⟨[17,14,14,10],0xc400460009,0x250001c0006080040,1964⟩,
  ⟨[17,17,14,14,10],0x4,0x80,1981⟩,
  ⟨[18,14,14,10],0x7,0x40,1964⟩]
def gateData124 : Array RowGate := #[
  ⟨[19,14,14,10],0x7,0x40,1964⟩,
  ⟨[20,14,14,10],0x6,0x40,1964⟩,
  ⟨[21,14,14,10],0x6,0x40,1964⟩,
  ⟨[22,14,14,10],0x6,0x40,1964⟩,
  ⟨[23,14,14,10],0x6,0x40,1964⟩,
  ⟨[15,14,10],0x30102c402460208018b00ce004f0010,0x10049c00010049b0d26800040126480030000ca4983000000032c0000,1963⟩,
  ⟨[15,15,14,10],0x14100c40087000a,0x80001c0006080440001000044,1989⟩,
  ⟨[15,15,15,14,10],0x4,0x80,1990⟩,
  ⟨[16,15,15,14,10],0x4,0x80,1990⟩,
  ⟨[17,15,15,14,10],0x4,0x80,1990⟩,
  ⟨[18,15,15,14,10],0x4,0x80,1990⟩,
  ⟨[16,15,14,10],0xc400460009,0x12000180009140040,1989⟩,
  ⟨[16,16,15,14,10],0x4,0x80,1995⟩,
  ⟨[17,16,15,14,10],0x4,0x80,1995⟩,
  ⟨[17,15,14,10],0xc400460008,0x250001c0006040040,1989⟩,
  ⟨[17,17,15,14,10],0x3,0x40,1998⟩]
def gateData125 : Array RowGate := #[
  ⟨[18,15,14,10],0x7,0x40,1989⟩,
  ⟨[19,15,14,10],0x6,0x40,1989⟩,
  ⟨[20,15,14,10],0x6,0x40,1989⟩,
  ⟨[21,15,14,10],0x6,0x40,1989⟩,
  ⟨[22,15,14,10],0x6,0x40,1989⟩,
  ⟨[23,15,14,10],0x5,0x40,1989⟩,
  ⟨[16,14,10],0x20301c50188010a00cd004d000f,0x128404a00127c000301278449d0000000031c0000,1963⟩,
  ⟨[16,16,14,10],0x10400860009,0x480006000244001000045,2006⟩,
  ⟨[16,16,16,14,10],0x4,0x80,2007⟩,
  ⟨[17,16,16,14,10],0x3,0x40,2007⟩,
  ⟨[17,16,14,10],0x8200450008,0x200006000040,2006⟩,
  ⟨[17,17,16,14,10],0x3,0x80,2010⟩,
  ⟨[18,16,14,10],0x6,0x40,2006⟩,
  ⟨[19,16,14,10],0x6,0x40,2006⟩,
  ⟨[20,16,14,10],0x6,0x40,2006⟩,
  ⟨[21,16,14,10],0x6,0x40,2006⟩]
def gateData126 : Array RowGate := #[
  ⟨[22,16,14,10],0x5,0x40,2006⟩,
  ⟨[17,14,10],0x143010500c70089004b000d,0x40001000040000c0000000000,1963⟩,
  ⟨[17,17,14,10],0x6,0x40,2017⟩,
  ⟨[18,17,14,10],0x6,0x40,2017⟩,
  ⟨[19,17,14,10],0x6,0x40,2017⟩,
  ⟨[20,17,14,10],0x6,0x40,2017⟩,
  ⟨[21,17,14,10],0x5,0x40,2017⟩,
  ⟨[22,17,14,10],0x5,0x40,2017⟩,
  ⟨[18,14,10],0x183014501070089004b000d,0x128800040001000000000c5003000000,1963⟩,
  ⟨[18,18,14,10],0x6,0x40,2024⟩,
  ⟨[19,18,14,10],0x6,0x40,2024⟩,
  ⟨[20,18,14,10],0x5,0x40,2024⟩,
  ⟨[21,18,14,10],0x5,0x40,2024⟩,
  ⟨[22,18,14,10],0x5,0x40,2024⟩,
  ⟨[19,14,10],0x10400c60088004a000c,0x1000040000c0000000000,1963⟩,
  ⟨[19,19,14,10],0x5,0x40,2030⟩]
def gateData127 : Array RowGate := #[
  ⟨[20,19,14,10],0x5,0x40,2030⟩,
  ⟨[21,19,14,10],0x5,0x40,2030⟩,
  ⟨[20,14,10],0x10400c60088004a000c,0x100004000280000000000,1963⟩,
  ⟨[20,20,14,10],0x5,0x40,2034⟩,
  ⟨[21,20,14,10],0x5,0x40,2034⟩,
  ⟨[21,14,10],0x10400c60088004a000c,0x100004000280003000000,1963⟩,
  ⟨[21,21,14,10],0x5,0x40,2037⟩,
  ⟨[22,14,10],0x9,0x0,1963⟩,
  ⟨[23,14,10],0x9,0x0,1963⟩,
  ⟨[24,14,10],0x9,0x0,1963⟩,
  ⟨[25,14,10],0x9,0x0,1963⟩,
  ⟨[26,14,10],0x8,0x0,1963⟩,
  ⟨[27,14,10],0x8,0x0,1963⟩,
  ⟨[28,14,10],0x8,0x0,1963⟩,
  ⟨[15,10],0xd810d430000000000000000000000000000000000000d010c830bc50b4700000000000000000000000000000b030a850a4709ca094c088e00000000000000000842080407c70789070b068d060f04d103d30000000003830345030702ca028c024e01d00113009500540016,0xe4003900128001a001e8201c00068207a0c070001a100b0000e0007c40330013804ad2410004ac2c08c04ab312a8d021000bc002f000bc0037012a4a037012a0c0370129ce00e0002c300c241fcf01040038000b14030b01049298002a01294000a00028000a0000004a41000000001928d00000000d1000000000,1230⟩,
  ⟨[15,15,10],0x1c301850148010a00cd004d000f,0xc0012c404b0012bc04ae000000000240000,2046⟩]
def gateData128 : Array RowGate := #[
  ⟨[15,15,15,10],0x10400860009,0x480006000241001000043,2047⟩,
  ⟨[15,15,15,15,10],0x4,0x80,2048⟩,
  ⟨[16,15,15,15,10],0x4,0x80,2048⟩,
  ⟨[17,15,15,15,10],0x4,0x80,2048⟩,
  ⟨[16,15,15,10],0x10400860009,0x480006000244001000045,2047⟩,
  ⟨[16,16,15,15,10],0x4,0x80,2052⟩,
  ⟨[17,16,15,15,10],0x3,0x40,2052⟩,
  ⟨[17,15,15,10],0x8200450008,0x200006000040,2047⟩,
  ⟨[17,17,15,15,10],0x3,0x80,2055⟩,
  ⟨[18,15,15,10],0x6,0x40,2047⟩,
  ⟨[19,15,15,10],0x6,0x40,2047⟩,
  ⟨[20,15,15,10],0x6,0x40,2047⟩,
  ⟨[21,15,15,10],0x6,0x40,2047⟩,
  ⟨[22,15,15,10],0x5,0x40,2047⟩,
  ⟨[16,15,10],0x1820144010600c9008c004c000e,0x30804b40030404b3012c80003000000,2046⟩,
  ⟨[16,16,15,10],0xc300450008,0x120001800090c0040,2062⟩]
def gateData129 : Array RowGate := #[
  ⟨[16,16,16,15,10],0x3,0x40,2063⟩,
  ⟨[17,16,16,15,10],0x3,0x80,2063⟩,
  ⟨[17,16,15,10],0x6,0x40,2062⟩,
  ⟨[18,16,15,10],0x6,0x40,2062⟩,
  ⟨[19,16,15,10],0x6,0x40,2062⟩,
  ⟨[20,16,15,10],0x6,0x40,2062⟩,
  ⟨[21,16,15,10],0x5,0x40,2062⟩,
  ⟨[22,16,15,10],0x5,0x40,2062⟩,
  ⟨[17,15,10],0x183014501070089004b000d,0x12d400c40030c00000000c1000000000,2046⟩,
  ⟨[17,17,15,10],0x6,0x40,2072⟩,
  ⟨[18,17,15,10],0x6,0x40,2072⟩,
  ⟨[19,17,15,10],0x6,0x40,2072⟩,
  ⟨[20,17,15,10],0x5,0x40,2072⟩,
  ⟨[21,17,15,10],0x5,0x40,2072⟩,
  ⟨[22,17,15,10],0x5,0x40,2072⟩,
  ⟨[18,15,10],0x143010500c70089004b000d,0x4b60031800c5000100000000000,2046⟩]
def gateData130 : Array RowGate := #[
  ⟨[18,18,15,10],0x6,0x40,2079⟩,
  ⟨[19,18,15,10],0x5,0x40,2079⟩,
  ⟨[20,18,15,10],0x5,0x40,2079⟩,
  ⟨[21,18,15,10],0x5,0x40,2079⟩,
  ⟨[19,15,10],0x14401060088004a000c,0xc80031c00000000c6000000000,2046⟩,
  ⟨[19,19,15,10],0x5,0x40,2084⟩,
  ⟨[20,19,15,10],0x5,0x40,2084⟩,
  ⟨[21,19,15,10],0x5,0x40,2084⟩,
  ⟨[20,15,10],0x10400c60088004a000c,0x32800c9000100000000000,2046⟩,
  ⟨[20,20,15,10],0x5,0x40,2088⟩,
  ⟨[21,20,15,10],0x5,0x40,2088⟩,
  ⟨[21,15,10],0x9,0x0,2046⟩,
  ⟨[22,15,10],0x9,0x0,2046⟩,
  ⟨[23,15,10],0x9,0x0,2046⟩,
  ⟨[24,15,10],0x9,0x0,2046⟩,
  ⟨[25,15,10],0x8,0x0,2046⟩]
def gateData131 : Array RowGate := #[
  ⟨[26,15,10],0x8,0x0,2046⟩,
  ⟨[27,15,10],0x8,0x0,2046⟩,
  ⟨[16,10],0xc8200000000000000000000000000000000000000000c020b440ac600000000000000000000000000000a820a44098608c8088a080c000000000000000007c107830746070806ca064c05ce051004120000000003c20384034702ca024c020e01900152009400530015,0x3e000e8101701310101e0005c14c30c07800170c03c004000050000f080a050140003c4028180f0002401308b01f0007c04c1000dc0037000cc04c02c0b004bf34080000c352f8f00f00038400b28030f00a000a804bd0002804bc2002804bb252e80000012e414b8000000000112dcf000000000,1230⟩,
  ⟨[16,16,10],0x1c101840147010900cb004c000d,0x4c90132004c70131804c50000c00002c0000,2098⟩,
  ⟨[16,16,16,10],0xc300450007,0x1c0006080180009080040,2099⟩,
  ⟨[16,16,16,16,10],0x3,0x40,2100⟩,
  ⟨[17,16,16,10],0x6,0x40,2099⟩,
  ⟨[18,16,16,10],0x6,0x40,2099⟩,
  ⟨[19,16,16,10],0x6,0x40,2099⟩,
  ⟨[20,16,16,10],0x5,0x40,2099⟩,
  ⟨[21,16,16,10],0x5,0x40,2099⟩,
  ⟨[22,16,16,10],0x5,0x40,2099⟩,
  ⟨[17,16,10],0x143010500c70089004b000d,0x4cd0133004cb013280003000000,2098⟩,
  ⟨[17,17,16,10],0x6,0x40,2108⟩,
  ⟨[18,17,16,10],0x6,0x40,2108⟩,
  ⟨[19,17,16,10],0x5,0x40,2108⟩]
def gateData132 : Array RowGate := #[
  ⟨[20,17,16,10],0x5,0x40,2108⟩,
  ⟨[21,17,16,10],0x5,0x40,2108⟩,
  ⟨[18,16,10],0x10400c60088004a000c,0x133c04ce000100000000000,2098⟩,
  ⟨[18,18,16,10],0x5,0x40,2114⟩,
  ⟨[19,18,16,10],0x5,0x40,2114⟩,
  ⟨[20,18,16,10],0x5,0x40,2114⟩,
  ⟨[21,18,16,10],0x5,0x40,2114⟩,
  ⟨[19,16,10],0x10400c60088004a000c,0x134804d1013400003000000,2098⟩,
  ⟨[19,19,16,10],0x5,0x40,2119⟩,
  ⟨[20,19,16,10],0x5,0x40,2119⟩,
  ⟨[21,19,16,10],0x5,0x40,2119⟩,
  ⟨[20,16,10],0x10400c60088004a000c,0x135404d40134c0003000000,2098⟩,
  ⟨[20,20,16,10],0x5,0x40,2123⟩,
  ⟨[21,16,10],0x9,0x0,2098⟩,
  ⟨[22,16,10],0x9,0x0,2098⟩,
  ⟨[23,16,10],0x9,0x0,2098⟩]
def gateData133 : Array RowGate := #[
  ⟨[24,16,10],0x8,0x0,2098⟩,
  ⟨[25,16,10],0x8,0x0,2098⟩,
  ⟨[26,16,10],0x8,0x0,2098⟩,
  ⟨[27,16,10],0x8,0x0,2098⟩,
  ⟨[17,10],0xb420b030a8500000000000000000000000000000a410a0309c509070849074b0000000000000000070106830645060705c9058b050d044f03910000000000000342030602c9028b024d01cf015000d200520014,0x4de013740039000c02014000f0004a00068001410110601c00068201418070001a1005084dc2807c00280007c1033000cc0033000cc00200136cc02301368d4d93808c000b3536100030135c000a00028000a0000004d60c01400003000000002000000000c0000,1230⟩,
  ⟨[17,17,10],0x142010400c60088004a000c,0x4e20138404e00137c0000000000,2132⟩,
  ⟨[17,17,17,10],0x6,0x40,2133⟩,
  ⟨[18,17,17,10],0x5,0x40,2133⟩,
  ⟨[19,17,17,10],0x5,0x40,2133⟩,
  ⟨[20,17,17,10],0x5,0x40,2133⟩,
  ⟨[21,17,17,10],0x5,0x40,2133⟩,
  ⟨[18,17,10],0x10400c60088004a000c,0x139404e40138c0000000000,2132⟩,
  ⟨[18,18,17,10],0x5,0x40,2139⟩,
  ⟨[19,18,17,10],0x5,0x40,2139⟩,
  ⟨[20,18,17,10],0x5,0x40,2139⟩,
  ⟨[21,18,17,10],0x5,0x40,2139⟩]
def gateData134 : Array RowGate := #[
  ⟨[19,17,10],0x10400c60088004a000c,0x13a004e7013980000000000,2132⟩,
  ⟨[19,19,17,10],0x5,0x40,2144⟩,
  ⟨[20,19,17,10],0x5,0x40,2144⟩,
  ⟨[20,17,10],0xc500870049000b,0x4ea013a40000000000,2132⟩,
  ⟨[20,20,17,10],0x4,0x40,2147⟩,
  ⟨[21,17,10],0x9,0x0,2132⟩,
  ⟨[22,17,10],0x9,0x0,2132⟩,
  ⟨[23,17,10],0x8,0x0,2132⟩,
  ⟨[24,17,10],0x8,0x0,2132⟩,
  ⟨[25,17,10],0x8,0x0,2132⟩,
  ⟨[26,17,10],0x8,0x0,2132⟩,
  ⟨[27,17,10],0x7,0x0,2132⟩,
  ⟨[18,10],0xb420ac4000000000000000000000000000000000a420984088607c806ca000000000000000000000682060405c60588054a050c048e03d000000000000003830345030702ca028c020f0190011300920014,0x12004f20412000420c16c004b04070004b093c4301700070104b0d3c0501700070301a1c078001704070501a240a0000e000a01040001000040001000023013bcd024013b8e4ed3c0280004000a8000a000280000013b0700a00000f000013ac2000000007000000003,1230⟩,
  ⟨[18,18,10],0x10400c60088004a000c,0x13cc00cc0032c0003000000,2156⟩,
  ⟨[18,18,18,10],0x5,0x40,2157⟩,
  ⟨[19,18,18,10],0x5,0x40,2157⟩]
def gateData135 : Array RowGate := #[
  ⟨[20,18,18,10],0x5,0x40,2157⟩,
  ⟨[19,18,10],0x10300c500870049000b,0x13d404f4003340000000000,2156⟩,
  ⟨[19,19,18,10],0x5,0x40,2161⟩,
  ⟨[20,19,18,10],0x4,0x40,2161⟩,
  ⟨[20,18,10],0xc400860048000a,0x4f7013d80000000000,2156⟩,
  ⟨[20,20,18,10],0x4,0x40,2164⟩,
  ⟨[21,18,10],0x9,0x0,2156⟩,
  ⟨[22,18,10],0x8,0x0,2156⟩,
  ⟨[23,18,10],0x8,0x0,2156⟩,
  ⟨[24,18,10],0x8,0x0,2156⟩,
  ⟨[25,18,10],0x8,0x0,2156⟩,
  ⟨[26,18,10],0x7,0x0,2156⟩,
  ⟨[19,10],0x983000000000000000000000000000000000000090308050747064900000000000000000000060105c3058504c70489044b03cd030f000000000000000002c202840247020a01cc018e011000900012,0xf8006f0016c201e0005c105b0d3f8401e0005c34fd180c0001e0805c54fc213ec00440011000140003c2028180f0003c0009004fa300c404f9353e0e00300000000500028000a00014000500000d000000009000000006,1230⟩,
  ⟨[19,19,10],0xc400860048000a,0x500013fc0000000000,2172⟩,
  ⟨[19,19,19,10],0x4,0x40,2173⟩,
  ⟨[20,19,19,10],0x4,0x40,2173⟩]
def gateData136 : Array RowGate := #[
  ⟨[20,19,10],0x9,0x0,2172⟩,
  ⟨[21,19,10],0x8,0x0,2172⟩,
  ⟨[22,19,10],0x8,0x0,2172⟩,
  ⟨[23,19,10],0x8,0x0,2172⟩,
  ⟨[24,19,10],0x8,0x0,2172⟩,
  ⟨[25,19,10],0x7,0x0,2172⟩,
  ⟨[26,19,10],0x7,0x0,2172⟩,
  ⟨[20,10],0x244020601c8018a014c010e00900012,0x30000c000500014000500014000000000c000000008,1230⟩,
  ⟨[20,20,10],0x8,0x0,2183⟩,
  ⟨[21,20,10],0x8,0x0,2183⟩,
  ⟨[22,20,10],0x8,0x0,2183⟩,
  ⟨[23,20,10],0x8,0x0,2183⟩,
  ⟨[24,20,10],0x7,0x0,2183⟩,
  ⟨[25,20,10],0x7,0x0,2183⟩,
  ⟨[26,20,10],0x7,0x0,2183⟩,
  ⟨[21,10],0x2830245020701c9018b014d008f0011,0xc000500014000500014000134000e00000000b,1230⟩]
def gateData137 : Array RowGate := #[
  ⟨[21,21,10],0x8,0x0,2191⟩,
  ⟨[22,21,10],0x8,0x0,2191⟩,
  ⟨[23,21,10],0x7,0x0,2191⟩,
  ⟨[24,21,10],0x7,0x0,2191⟩,
  ⟨[25,21,10],0x7,0x0,2191⟩,
  ⟨[22,10],0x1c501870149010b00cd008f0011,0xc000500014000500014000000000d,1230⟩,
  ⟨[22,22,10],0x7,0x0,2197⟩,
  ⟨[23,22,10],0x7,0x0,2197⟩,
  ⟨[24,22,10],0x7,0x0,2197⟩,
  ⟨[25,22,10],0x7,0x0,2197⟩,
  ⟨[23,10],0x1c501870149010b00cd008f0011,0xc000a00014000500014000500000e,1230⟩,
  ⟨[23,23,10],0x7,0x0,2202⟩,
  ⟨[24,23,10],0x7,0x0,2202⟩,
  ⟨[25,23,10],0x6,0x0,2202⟩,
  ⟨[24,10],0x146010800ca008c004e0010,0x5000140005000140,1230⟩,
  ⟨[24,24,10],0x6,0x0,2206⟩]
def gateData138 : Array RowGate := #[
  ⟨[25,10],0xd,0x0,1230⟩,
  ⟨[26,10],0xd,0x0,1230⟩,
  ⟨[27,10],0xc,0x0,1230⟩,
  ⟨[28,10],0xc,0x0,1230⟩,
  ⟨[29,10],0xc,0x0,1230⟩,
  ⟨[30,10],0xb,0x0,1230⟩,
  ⟨[31,10],0xb,0x0,1230⟩,
  ⟨[32,10],0xb,0x0,1230⟩,
  ⟨[11],0x1c421c061bca000000000000000000000000000000001b821b451b081aca1a8c00000000000000000000000000001a441a0619c9198b194d190e0000000000000000000018c318851847180a17cc178d174f1711000000000000000016c416871649160b15cc158e1511149213d500000000000013861348130a12cc124f119210d310160ed80d9900000d440d070cc90c8c0c0f0b520a9309d608d80799065b051d04c60488044b040e0391031302950217015900db009c005e001f,0x14f8053d054f0053b014e80539014e00537014d80535014d00533014c80531002540530014bc052e014b4052c00210002000080052b014a80529014a00063000d000340149d002c01499102c0149535245148c0522014840520000f4051f380f4051e41475103d01471151b480f400133d469500b0003020102404d15195c02c000c10040b0134d46185170145805150145000320144ce0430144905114410c05104543d204300064f50e54040001320065150d5c03000100404ca0194d431800c00040301330065550b6803000101404ce0195d429c50901420050701418000a01414f0050141100050000110050000090000000015035000005024c0000501000000,0⟩,
  ⟨[11,11],0x1381000000000000000000000000000000000000000000001342130300000000000000000000000000000000000012c112431204118600000000000000000000000000001102108310050f470e890e4b000000000000000000000dc20d440d060cc80c4b0bcd0b8f0ad10000000000000a420a0409c60989090b088e081006d2055504570000040103c403870349030b02ce0290025201d501170099001a,0x70000f0003c000b0002c00850402c000e0002c1041000d81010000d82010000d8300c00040203610030001011540803d000d80047040d80047081ac006b000c8054f281ac054e301ac00100004c80194011c054d041f40054001ac005401530a0540152cd06b01528f01300064805529525054844040001304064a0552c06d35475004000130c064c01b5400c054600028000a000100545015100543000000542340000003195056000015011000014fd0,2216⟩,
  ⟨[11,11,11],0x2820244020701c9018c014e011100930015,0xc00040001000040154800040154400000000d0000000007,2217⟩,
  ⟨[11,11,11,11],0x14400c7008a004d000f,0x11000180060040740027000080,2218⟩,
  ⟨[11,11,11,11,11],0xc100840048000a,0x2d000880038000080,2219⟩,
  ⟨[11,11,11,11,11,11],0x430006,0x65000080,2220⟩,
  ⟨[11,11,11,11,11,11,11],0x3,0x80,2221⟩,
  ⟨[12,11,11,11,11,11,11],0x3,0x80,2221⟩]
def gateData139 : Array RowGate := #[
  ⟨[13,11,11,11,11,11,11],0x2,0x40,2221⟩,
  ⟨[14,11,11,11,11,11,11],0x2,0x40,2221⟩,
  ⟨[12,11,11,11,11,11],0x430005,0x65000080,2220⟩,
  ⟨[12,12,11,11,11,11,11],0x2,0x40,2226⟩,
  ⟨[13,12,11,11,11,11,11],0x2,0x40,2226⟩,
  ⟨[13,11,11,11,11,11],0x430005,0xbc000080,2220⟩,
  ⟨[13,13,11,11,11,11,11],0x2,0x40,2229⟩,
  ⟨[14,11,11,11,11,11],0x4,0x80,2220⟩,
  ⟨[15,11,11,11,11,11],0x4,0x80,2220⟩,
  ⟨[16,11,11,11,11,11],0x4,0x80,2220⟩,
  ⟨[17,11,11,11,11,11],0x4,0x80,2220⟩,
  ⟨[12,11,11,11,11],0x8400470009,0x1c80027000080,2219⟩,
  ⟨[12,12,11,11,11,11],0x430005,0x6a000080,2235⟩,
  ⟨[12,12,12,11,11,11,11],0x2,0x40,2236⟩,
  ⟨[13,12,12,11,11,11,11],0x2,0x40,2236⟩,
  ⟨[13,12,11,11,11,11],0x420005,0x86000080,2235⟩]
def gateData140 : Array RowGate := #[
  ⟨[13,13,12,11,11,11,11],0x2,0x80,2239⟩,
  ⟨[14,12,11,11,11,11],0x4,0x80,2235⟩,
  ⟨[15,12,11,11,11,11],0x4,0x80,2235⟩,
  ⟨[16,12,11,11,11,11],0x4,0x80,2235⟩,
  ⟨[17,12,11,11,11,11],0x3,0x40,2235⟩,
  ⟨[13,11,11,11,11],0x8300460009,0x740027000080,2219⟩,
  ⟨[13,13,11,11,11,11],0x4,0x80,2245⟩,
  ⟨[14,13,11,11,11,11],0x4,0x80,2245⟩,
  ⟨[15,13,11,11,11,11],0x4,0x80,2245⟩,
  ⟨[16,13,11,11,11,11],0x3,0x40,2245⟩,
  ⟨[17,13,11,11,11,11],0x3,0x80,2245⟩,
  ⟨[14,11,11,11,11],0x8300450008,0x74001d000080,2219⟩,
  ⟨[14,14,11,11,11,11],0x4,0x80,2251⟩,
  ⟨[15,14,11,11,11,11],0x3,0x40,2251⟩,
  ⟨[16,14,11,11,11,11],0x3,0x40,2251⟩,
  ⟨[15,11,11,11,11],0xc100440007,0x600024002d0c0080,2219⟩]
def gateData141 : Array RowGate := #[
  ⟨[15,15,11,11,11,11],0x3,0x80,2255⟩,
  ⟨[16,15,11,11,11,11],0x3,0x80,2255⟩,
  ⟨[16,11,11,11,11],0x8100440007,0x18001d000080,2219⟩,
  ⟨[16,16,11,11,11,11],0x3,0x80,2258⟩,
  ⟨[17,11,11,11,11],0x6,0x80,2219⟩,
  ⟨[18,11,11,11,11],0x5,0x40,2219⟩,
  ⟨[19,11,11,11,11],0x5,0x40,2219⟩,
  ⟨[20,11,11,11,11],0x5,0x40,2219⟩,
  ⟨[21,11,11,11,11],0x5,0x40,2219⟩,
  ⟨[12,11,11,11],0x20201860149008d000e,0x94000700158101100024002d142049001000041,2218⟩,
  ⟨[12,12,11,11,11],0x8300470009,0x880022000080,2265⟩,
  ⟨[12,12,12,11,11,11],0x430005,0x6a000080,2266⟩,
  ⟨[12,12,12,12,11,11,11],0x2,0x40,2267⟩,
  ⟨[13,12,12,12,11,11,11],0x2,0x40,2267⟩,
  ⟨[13,12,12,11,11,11],0x4,0x80,2266⟩,
  ⟨[14,12,12,11,11,11],0x4,0x80,2266⟩]
def gateData142 : Array RowGate := #[
  ⟨[15,12,12,11,11,11],0x4,0x80,2266⟩,
  ⟨[16,12,12,11,11,11],0x3,0x40,2266⟩,
  ⟨[17,12,12,11,11,11],0x3,0x80,2266⟩,
  ⟨[13,12,11,11,11],0x8200450008,0xb40027000080,2265⟩,
  ⟨[13,13,12,11,11,11],0x4,0x80,2275⟩,
  ⟨[14,13,12,11,11,11],0x4,0x80,2275⟩,
  ⟨[15,13,12,11,11,11],0x3,0x80,2275⟩,
  ⟨[16,13,12,11,11,11],0x3,0x80,2275⟩,
  ⟨[14,12,11,11,11],0x8100440007,0x240027000080,2265⟩,
  ⟨[14,14,12,11,11,11],0x3,0x80,2280⟩,
  ⟨[15,14,12,11,11,11],0x3,0x80,2280⟩,
  ⟨[16,14,12,11,11,11],0x3,0x80,2280⟩,
  ⟨[15,12,11,11,11],0x8100440007,0x18001d000080,2265⟩,
  ⟨[15,15,12,11,11,11],0x3,0x80,2284⟩,
  ⟨[16,15,12,11,11,11],0x3,0x80,2284⟩,
  ⟨[16,12,11,11,11],0x6,0x80,2265⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,12,11,11,11],0x5,0x80,2265⟩,
  ⟨[18,12,11,11,11],0x5,0x80,2265⟩,
  ⟨[19,12,11,11,11],0x5,0x80,2265⟩,
  ⟨[20,12,11,11,11],0x5,0x80,2265⟩,
  ⟨[21,12,11,11,11],0x5,0x80,2265⟩,
  ⟨[13,11,11,11],0x141010500c8008b000d,0x16000480011000440001000044,2218⟩,
  ⟨[13,13,11,11,11],0x8200450008,0x9c0022000080,2293⟩,
  ⟨[13,13,13,11,11,11],0x4,0x80,2294⟩,
  ⟨[14,13,13,11,11,11],0x3,0x80,2294⟩,
  ⟨[15,13,13,11,11,11],0x3,0x80,2294⟩,
  ⟨[16,13,13,11,11,11],0x3,0x80,2294⟩,
  ⟨[14,13,11,11,11],0x8100440007,0x240027000080,2293⟩,
  ⟨[14,14,13,11,11,11],0x3,0x80,2299⟩,
  ⟨[15,14,13,11,11,11],0x3,0x80,2299⟩,
  ⟨[16,14,13,11,11,11],0x3,0x80,2299⟩,
  ⟨[15,13,11,11,11],0x8100440007,0x24002e000080,2293⟩]
def gateData144 : Array RowGate := #[
  ⟨[15,15,13,11,11,11],0x3,0x80,2303⟩,
  ⟨[16,13,11,11,11],0x5,0x80,2293⟩,
  ⟨[17,13,11,11,11],0x5,0x80,2293⟩,
  ⟨[18,13,11,11,11],0x5,0x80,2293⟩,
  ⟨[19,13,11,11,11],0x5,0x80,2293⟩,
  ⟨[20,13,11,11,11],0x5,0x80,2293⟩,
  ⟨[14,11,11,11],0x10400c8008b000d,0x16001c41012000440001000048,2218⟩,
  ⟨[14,14,11,11,11],0x8100440007,0x24002e000080,2310⟩,
  ⟨[14,14,14,11,11,11],0x3,0x80,2311⟩,
  ⟨[15,14,14,11,11,11],0x3,0x80,2311⟩,
  ⟨[15,14,11,11,11],0x8100440007,0x24002e000080,2310⟩,
  ⟨[15,15,14,11,11,11],0x3,0x80,2314⟩,
  ⟨[16,14,11,11,11],0x5,0x80,2310⟩,
  ⟨[17,14,11,11,11],0x5,0x80,2310⟩,
  ⟨[18,14,11,11,11],0x5,0x80,2310⟩,
  ⟨[19,14,11,11,11],0x5,0x80,2310⟩]
def gateData145 : Array RowGate := #[
  ⟨[20,14,11,11,11],0x4,0x80,2310⟩,
  ⟨[15,11,11,11],0x1830147004b000e,0xa400160417420250001c0006080248070242f40,2218⟩,
  ⟨[15,15,11,11,11],0x440007,0x2e000340,2321⟩,
  ⟨[15,15,15,11,11,11],0x3,0x340,2322⟩,
  ⟨[16,15,11,11,11],0x5,0x80,2321⟩,
  ⟨[17,15,11,11,11],0x5,0x80,2321⟩,
  ⟨[18,15,11,11,11],0x5,0x80,2321⟩,
  ⟨[19,15,11,11,11],0x4,0x80,2321⟩,
  ⟨[20,15,11,11,11],0x4,0x80,2321⟩,
  ⟨[16,11,11,11],0x14100c50048000c,0x640005800080401c0006140080,2218⟩,
  ⟨[16,16,11,11,11],0x5,0x340,2329⟩,
  ⟨[17,16,11,11,11],0x5,0x340,2329⟩,
  ⟨[18,16,11,11,11],0x4,0x80,2329⟩,
  ⟨[19,16,11,11,11],0x4,0x340,2329⟩,
  ⟨[17,11,11,11],0xc50047000b,0x3b000200007080040,2218⟩,
  ⟨[17,17,11,11,11],0x4,0x340,2334⟩]
def gateData146 : Array RowGate := #[
  ⟨[18,17,11,11,11],0x4,0x340,2334⟩,
  ⟨[19,17,11,11,11],0x4,0x340,2334⟩,
  ⟨[18,11,11,11],0xc50047000b,0x82000200007140040,2218⟩,
  ⟨[18,18,11,11,11],0x4,0x340,2338⟩,
  ⟨[19,18,11,11,11],0x4,0x340,2338⟩,
  ⟨[19,11,11,11],0x8,0x40,2218⟩,
  ⟨[20,11,11,11],0x8,0x40,2218⟩,
  ⟨[21,11,11,11],0x7,0x40,2218⟩,
  ⟨[22,11,11,11],0x7,0x40,2218⟩,
  ⟨[23,11,11,11],0x7,0x40,2218⟩,
  ⟨[24,11,11,11],0x7,0x40,2218⟩,
  ⟨[25,11,11,11],0x6,0x40,2218⟩,
  ⟨[12,11,11],0x241020401c60189014b010e00d000930014,0x30156000040155c05560155405540154c000000000c,2217⟩,
  ⟨[12,12,11,11],0x14201060089004b000d,0x200007040440011002f8801d000040,2348⟩,
  ⟨[12,12,12,11,11],0x8300460008,0x880038000080,2349⟩,
  ⟨[12,12,12,12,11,11],0x420004,0x65000080,2350⟩]
def gateData147 : Array RowGate := #[
  ⟨[12,12,12,12,12,11,11],0x2,0x40,2351⟩,
  ⟨[13,12,12,12,11,11],0x4,0x80,2350⟩,
  ⟨[14,12,12,12,11,11],0x4,0x80,2350⟩,
  ⟨[15,12,12,12,11,11],0x3,0x40,2350⟩,
  ⟨[16,12,12,12,11,11],0x3,0x40,2350⟩,
  ⟨[13,12,12,11,11],0x8300450008,0x1c80027000080,2349⟩,
  ⟨[13,13,12,12,11,11],0x4,0x80,2357⟩,
  ⟨[14,13,12,12,11,11],0x3,0x40,2357⟩,
  ⟨[15,13,12,12,11,11],0x3,0x40,2357⟩,
  ⟨[16,13,12,12,11,11],0x3,0x40,2357⟩,
  ⟨[14,12,12,11,11],0x8100440007,0x240027000080,2349⟩,
  ⟨[14,14,12,12,11,11],0x3,0x80,2362⟩,
  ⟨[15,14,12,12,11,11],0x3,0x80,2362⟩,
  ⟨[16,14,12,12,11,11],0x3,0x80,2362⟩,
  ⟨[15,12,12,11,11],0x8100440007,0x24001d000080,2349⟩,
  ⟨[15,15,12,12,11,11],0x3,0x80,2366⟩]
def gateData148 : Array RowGate := #[
  ⟨[16,12,12,11,11],0x5,0x80,2349⟩,
  ⟨[17,12,12,11,11],0x5,0x80,2349⟩,
  ⟨[18,12,12,11,11],0x5,0x80,2349⟩,
  ⟨[19,12,12,11,11],0x5,0x80,2349⟩,
  ⟨[20,12,12,11,11],0x5,0x80,2349⟩,
  ⟨[13,12,11,11],0xc50088004b000d,0x1200044001d000040,2348⟩,
  ⟨[13,13,12,11,11],0x8200440007,0x9c0022000080,2373⟩,
  ⟨[13,13,13,12,11,11],0x3,0x40,2374⟩,
  ⟨[14,13,13,12,11,11],0x3,0x80,2374⟩,
  ⟨[15,13,13,12,11,11],0x3,0x80,2374⟩,
  ⟨[16,13,13,12,11,11],0x3,0x80,2374⟩,
  ⟨[14,13,12,11,11],0x8100440007,0x24002e000080,2373⟩,
  ⟨[14,14,13,12,11,11],0x3,0x80,2379⟩,
  ⟨[15,14,13,12,11,11],0x3,0x80,2379⟩,
  ⟨[15,13,12,11,11],0x8100440007,0x24002e000080,2373⟩,
  ⟨[15,15,13,12,11,11],0x3,0x80,2382⟩]
def gateData149 : Array RowGate := #[
  ⟨[16,13,12,11,11],0x5,0x80,2373⟩,
  ⟨[17,13,12,11,11],0x5,0x80,2373⟩,
  ⟨[18,13,12,11,11],0x5,0x80,2373⟩,
  ⟨[19,13,12,11,11],0x5,0x80,2373⟩,
  ⟨[20,13,12,11,11],0x4,0x40,2373⟩,
  ⟨[14,12,11,11],0x1440088004b000d,0x250001c00060c1586011000080,2348⟩,
  ⟨[14,14,12,11,11],0x8100440007,0x240022000080,2389⟩,
  ⟨[14,14,14,12,11,11],0x3,0x80,2390⟩,
  ⟨[15,14,14,12,11,11],0x3,0x80,2390⟩,
  ⟨[15,14,12,11,11],0x8100440007,0x24002e000080,2389⟩,
  ⟨[15,15,14,12,11,11],0x3,0x80,2393⟩,
  ⟨[16,14,12,11,11],0x5,0x80,2389⟩,
  ⟨[17,14,12,11,11],0x5,0x80,2389⟩,
  ⟨[18,14,12,11,11],0x5,0x80,2389⟩,
  ⟨[19,14,12,11,11],0x4,0x40,2389⟩,
  ⟨[20,14,12,11,11],0x4,0x40,2389⟩]
def gateData150 : Array RowGate := #[
  ⟨[15,12,11,11],0x18301050048000b,0xec00080001c20070001810091c0040,2348⟩,
  ⟨[15,15,12,11,11],0x5,0x80,2400⟩,
  ⟨[16,15,12,11,11],0x5,0x80,2400⟩,
  ⟨[17,15,12,11,11],0x5,0x80,2400⟩,
  ⟨[18,15,12,11,11],0x4,0x80,2400⟩,
  ⟨[19,15,12,11,11],0x4,0x80,2400⟩,
  ⟨[16,12,11,11],0x14101050087000b,0x64000940007000184001000045,2348⟩,
  ⟨[16,16,12,11,11],0x5,0x340,2406⟩,
  ⟨[17,16,12,11,11],0x4,0x80,2406⟩,
  ⟨[18,16,12,11,11],0x4,0x80,2406⟩,
  ⟨[19,16,12,11,11],0x4,0x80,2406⟩,
  ⟨[17,12,11,11],0x1450087000b,0x3b000200007040186001000047,2348⟩,
  ⟨[17,17,12,11,11],0x4,0x340,2411⟩,
  ⟨[18,17,12,11,11],0x4,0x340,2411⟩,
  ⟨[19,17,12,11,11],0x4,0x340,2411⟩,
  ⟨[18,12,11,11],0xc30046000a,0x29000200007100040,2348⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,18,12,11,11],0x4,0x340,2415⟩,
  ⟨[19,12,11,11],0x8,0x40,2348⟩,
  ⟨[20,12,11,11],0x7,0x40,2348⟩,
  ⟨[21,12,11,11],0x7,0x40,2348⟩,
  ⟨[22,12,11,11],0x7,0x40,2348⟩,
  ⟨[23,12,11,11],0x7,0x40,2348⟩,
  ⟨[24,12,11,11],0x6,0x40,2348⟩,
  ⟨[13,11,11],0x2810243020601c8010b00cd009000520012,0xc00040001000040000000030d56c8004015680559000000,2217⟩,
  ⟨[13,13,11,11],0x10400c8008b000d,0x480011000740001000042,2423⟩,
  ⟨[13,13,13,11,11],0x8200440007,0x880022000080,2424⟩,
  ⟨[13,13,13,13,11,11],0x3,0x40,2425⟩,
  ⟨[14,13,13,13,11,11],0x3,0x80,2425⟩,
  ⟨[15,13,13,13,11,11],0x3,0x80,2425⟩,
  ⟨[14,13,13,11,11],0x8100440007,0x240022000080,2424⟩,
  ⟨[14,14,13,13,11,11],0x3,0x80,2429⟩,
  ⟨[15,14,13,13,11,11],0x3,0x80,2429⟩]
def gateData152 : Array RowGate := #[
  ⟨[15,13,13,11,11],0x8100440007,0x24002e000080,2424⟩,
  ⟨[15,15,13,13,11,11],0x3,0x80,2432⟩,
  ⟨[16,13,13,11,11],0x5,0x80,2424⟩,
  ⟨[17,13,13,11,11],0x5,0x80,2424⟩,
  ⟨[18,13,13,11,11],0x5,0x80,2424⟩,
  ⟨[19,13,13,11,11],0x4,0x40,2424⟩,
  ⟨[20,13,13,11,11],0x4,0x40,2424⟩,
  ⟨[14,13,11,11],0x10300c7008a000c,0x940012000440001000046,2423⟩,
  ⟨[14,14,13,11,11],0x8100440007,0xb40022000080,2439⟩,
  ⟨[14,14,14,13,11,11],0x3,0x80,2440⟩,
  ⟨[15,14,14,13,11,11],0x3,0x80,2440⟩,
  ⟨[15,14,13,11,11],0x5,0x80,2439⟩,
  ⟨[16,14,13,11,11],0x5,0x80,2439⟩,
  ⟨[17,14,13,11,11],0x5,0x80,2439⟩,
  ⟨[18,14,13,11,11],0x4,0x80,2439⟩,
  ⟨[19,14,13,11,11],0x4,0x80,2439⟩]
def gateData153 : Array RowGate := #[
  ⟨[15,13,11,11],0x14200c50048000b,0x16000200007040180009180040,2423⟩,
  ⟨[15,15,13,11,11],0x5,0x80,2448⟩,
  ⟨[16,15,13,11,11],0x5,0x80,2448⟩,
  ⟨[17,15,13,11,11],0x4,0x80,2448⟩,
  ⟨[18,15,13,11,11],0x4,0x80,2448⟩,
  ⟨[19,15,13,11,11],0x4,0x80,2448⟩,
  ⟨[16,13,11,11],0x14100c50047000a,0x290002000071001c00060c0040,2423⟩,
  ⟨[16,16,13,11,11],0x4,0x80,2454⟩,
  ⟨[17,16,13,11,11],0x4,0x80,2454⟩,
  ⟨[18,16,13,11,11],0x4,0x80,2454⟩,
  ⟨[19,16,13,11,11],0x4,0x80,2454⟩,
  ⟨[17,13,11,11],0xc50047000a,0x3b0001c0006140040,2423⟩,
  ⟨[17,17,13,11,11],0x4,0x340,2459⟩,
  ⟨[18,17,13,11,11],0x4,0x340,2459⟩,
  ⟨[18,13,11,11],0xc40046000a,0x820002000070c0040,2423⟩,
  ⟨[18,18,13,11,11],0x4,0x340,2462⟩]
def gateData154 : Array RowGate := #[
  ⟨[19,13,11,11],0x7,0x40,2423⟩,
  ⟨[20,13,11,11],0x7,0x40,2423⟩,
  ⟨[21,13,11,11],0x7,0x40,2423⟩,
  ⟨[22,13,11,11],0x7,0x40,2423⟩,
  ⟨[23,13,11,11],0x6,0x40,2423⟩,
  ⟨[24,13,11,11],0x6,0x40,2423⟩,
  ⟨[14,11,11],0x243020501c8014a00cd008f00510011,0x5600001000b700010055f1c00c055e25574055c000000,2217⟩,
  ⟨[14,14,11,11],0xc300860049000b,0x200007080480011000040,2470⟩,
  ⟨[14,14,14,11,11],0x430006,0x27000080,2471⟩,
  ⟨[14,14,14,14,11,11],0x3,0x80,2472⟩,
  ⟨[15,14,14,11,11],0x5,0x80,2471⟩,
  ⟨[16,14,14,11,11],0x5,0x80,2471⟩,
  ⟨[17,14,14,11,11],0x4,0x40,2471⟩,
  ⟨[18,14,14,11,11],0x4,0x80,2471⟩,
  ⟨[19,14,14,11,11],0x4,0x80,2471⟩,
  ⟨[15,14,11,11],0x10100c50047000a,0x580012000180009140040,2470⟩]
def gateData155 : Array RowGate := #[
  ⟨[15,15,14,11,11],0x5,0x80,2479⟩,
  ⟨[16,15,14,11,11],0x4,0x80,2479⟩,
  ⟨[17,15,14,11,11],0x4,0x80,2479⟩,
  ⟨[18,15,14,11,11],0x4,0x80,2479⟩,
  ⟨[19,15,14,11,11],0x4,0x80,2479⟩,
  ⟨[16,14,11,11],0x10100c50047000a,0xa400250001c0006080040,2470⟩,
  ⟨[16,16,14,11,11],0x4,0x80,2485⟩,
  ⟨[17,16,14,11,11],0x4,0x80,2485⟩,
  ⟨[18,16,14,11,11],0x4,0x80,2485⟩,
  ⟨[17,14,11,11],0x1040086000a,0x16000202007000184001000045,2470⟩,
  ⟨[17,17,14,11,11],0x4,0x80,2489⟩,
  ⟨[18,17,14,11,11],0x4,0x340,2489⟩,
  ⟨[18,14,11,11],0x1040086000a,0x290017410080001c2001000047,2470⟩,
  ⟨[18,18,14,11,11],0x4,0x340,2492⟩,
  ⟨[19,14,11,11],0x7,0x40,2470⟩,
  ⟨[20,14,11,11],0x7,0x40,2470⟩]
def gateData156 : Array RowGate := #[
  ⟨[21,14,11,11],0x7,0x40,2470⟩,
  ⟨[22,14,11,11],0x6,0x40,2470⟩,
  ⟨[23,14,11,11],0x6,0x40,2470⟩,
  ⟨[24,14,11,11],0x6,0x40,2470⟩,
  ⟨[15,11,11],0x20201c501870149010c00cf004f0012,0x100004000100004015880561000000000300000,2217⟩,
  ⟨[15,15,11,11],0x14100c50047000a,0x160001c0006100180009100040,2500⟩,
  ⟨[15,15,15,11,11],0x4,0x80,2501⟩,
  ⟨[16,15,15,11,11],0x4,0x80,2501⟩,
  ⟨[17,15,15,11,11],0x4,0x80,2501⟩,
  ⟨[18,15,15,11,11],0x4,0x80,2501⟩,
  ⟨[16,15,11,11],0xc40046000a,0x2000070801c0006040040,2500⟩,
  ⟨[16,16,15,11,11],0x4,0x80,2506⟩,
  ⟨[17,16,15,11,11],0x4,0x80,2506⟩,
  ⟨[18,16,15,11,11],0x4,0x340,2506⟩,
  ⟨[17,15,11,11],0xc40046000a,0x3b0001c00060c0080,2500⟩,
  ⟨[17,17,15,11,11],0x4,0x80,2510⟩]
def gateData157 : Array RowGate := #[
  ⟨[18,17,15,11,11],0x4,0x340,2510⟩,
  ⟨[18,15,11,11],0x7,0x40,2500⟩,
  ⟨[19,15,11,11],0x7,0x40,2500⟩,
  ⟨[20,15,11,11],0x7,0x40,2500⟩,
  ⟨[21,15,11,11],0x6,0x40,2500⟩,
  ⟨[22,15,11,11],0x6,0x40,2500⟩,
  ⟨[23,15,11,11],0x6,0x40,2500⟩,
  ⟨[16,11,11],0x20201c401870149010b00ce004e0010,0x159800040159400bf015900563000000003080000,2217⟩,
  ⟨[16,16,11,11],0x840046000a,0x80001c1006000040,2519⟩,
  ⟨[16,16,16,11,11],0x4,0x80,2520⟩,
  ⟨[17,16,16,11,11],0x4,0x80,2520⟩,
  ⟨[18,16,16,11,11],0x4,0x340,2520⟩,
  ⟨[17,16,11,11],0xc400460009,0x250001c0006080040,2519⟩,
  ⟨[17,17,16,11,11],0x4,0x80,2524⟩,
  ⟨[18,16,11,11],0x7,0x40,2519⟩,
  ⟨[19,16,11,11],0x7,0x40,2519⟩]
def gateData158 : Array RowGate := #[
  ⟨[20,16,11,11],0x6,0x40,2519⟩,
  ⟨[21,16,11,11],0x6,0x40,2519⟩,
  ⟨[22,16,11,11],0x6,0x40,2519⟩,
  ⟨[23,16,11,11],0x6,0x40,2519⟩,
  ⟨[17,11,11],0x241020401c60188010b00ce004e000f,0x4000100004000100000015a02567000000003140000,2217⟩,
  ⟨[17,17,11,11],0xc400460008,0x250001c0006040040,2532⟩,
  ⟨[17,17,17,11,11],0x3,0x40,2533⟩,
  ⟨[18,17,11,11],0x7,0x40,2532⟩,
  ⟨[19,17,11,11],0x6,0x40,2532⟩,
  ⟨[20,17,11,11],0x6,0x40,2532⟩,
  ⟨[21,17,11,11],0x6,0x40,2532⟩,
  ⟨[22,17,11,11],0x6,0x40,2532⟩,
  ⟨[23,17,11,11],0x5,0x40,2532⟩,
  ⟨[18,11,11],0x144010600c8008a004c000e,0x40001000030000c0000000000,2217⟩,
  ⟨[18,18,11,11],0x6,0x40,2541⟩,
  ⟨[19,18,11,11],0x6,0x40,2541⟩]
def gateData159 : Array RowGate := #[
  ⟨[20,18,11,11],0x6,0x40,2541⟩,
  ⟨[21,18,11,11],0x6,0x40,2541⟩,
  ⟨[22,18,11,11],0x5,0x40,2541⟩,
  ⟨[19,11,11],0x143010500c70089004b000d,0x4000100003000000000000000,2217⟩,
  ⟨[19,19,11,11],0x6,0x40,2547⟩,
  ⟨[20,19,11,11],0x6,0x40,2547⟩,
  ⟨[21,19,11,11],0x5,0x40,2547⟩,
  ⟨[22,19,11,11],0x5,0x40,2547⟩,
  ⟨[20,11,11],0x10500c70089004b000d,0x1000030000c0000000000,2217⟩,
  ⟨[20,20,11,11],0x5,0x40,2552⟩,
  ⟨[21,20,11,11],0x5,0x40,2552⟩,
  ⟨[22,20,11,11],0x5,0x40,2552⟩,
  ⟨[21,11,11],0x10400c60088004a000c,0x100003000000000000000,2217⟩,
  ⟨[21,21,11,11],0x5,0x40,2556⟩,
  ⟨[22,11,11],0xa,0x0,2217⟩,
  ⟨[23,11,11],0xa,0x0,2217⟩]
def gateData160 : Array RowGate := #[
  ⟨[24,11,11],0x9,0x0,2217⟩,
  ⟨[25,11,11],0x9,0x0,2217⟩,
  ⟨[26,11,11],0x9,0x0,2217⟩,
  ⟨[27,11,11],0x9,0x0,2217⟩,
  ⟨[28,11,11],0x8,0x0,2217⟩,
  ⟨[12,11],0x1041000000000000000000000000000000000000000010010fc30f85000000000000000000000000000000000f420ec40e460dc80cca000000000000000000000c810c030b850b470b090a4c09ce08d00000000000000881080307c50788070a068d060f05910493039600000341030302c60288024b020d01cf0192015400d600580019,0x1c0003c000f0003c000c0002c000c0802c000c1002c000c18038000b080308579255e00026000d82026000d83577000d40035015d8a5752c0d405743402c000c0404080133d5cc00360011c2032001040032015c89032015c4c041015c0e032015bd00100004c801940155100c00040201328065256e000a8056d00028056c015ac000a015a805690000000033000000000c0000,2216⟩,
  ⟨[12,12,11],0x1c301860148010a00cd008f00520012,0x4015f8057d00010057c015ec057a000000,2565⟩,
  ⟨[12,12,12,11],0x10100c50088004b000d,0x1c001100074001d000040,2566⟩,
  ⟨[12,12,12,12,11],0x8200460008,0x9c0038000080,2567⟩,
  ⟨[12,12,12,12,12,11],0x420004,0x6a000080,2568⟩,
  ⟨[12,12,12,12,12,12,11],0x2,0x40,2569⟩,
  ⟨[13,12,12,12,12,11],0x4,0x80,2568⟩,
  ⟨[14,12,12,12,12,11],0x3,0x80,2568⟩,
  ⟨[15,12,12,12,12,11],0x3,0x80,2568⟩,
  ⟨[16,12,12,12,12,11],0x3,0x80,2568⟩,
  ⟨[13,12,12,12,11],0x8200440007,0x9c0027000080,2567⟩]
def gateData161 : Array RowGate := #[
  ⟨[13,13,12,12,12,11],0x3,0x40,2575⟩,
  ⟨[14,13,12,12,12,11],0x3,0x80,2575⟩,
  ⟨[15,13,12,12,12,11],0x3,0x80,2575⟩,
  ⟨[16,13,12,12,12,11],0x3,0x80,2575⟩,
  ⟨[14,12,12,12,11],0x8100440007,0x240027000080,2567⟩,
  ⟨[14,14,12,12,12,11],0x3,0x80,2580⟩,
  ⟨[15,14,12,12,12,11],0x3,0x80,2580⟩,
  ⟨[15,12,12,12,11],0x8100440007,0x240027000080,2567⟩,
  ⟨[15,15,12,12,12,11],0x3,0x80,2583⟩,
  ⟨[16,12,12,12,11],0x5,0x80,2567⟩,
  ⟨[17,12,12,12,11],0x5,0x80,2567⟩,
  ⟨[18,12,12,12,11],0x5,0x80,2567⟩,
  ⟨[19,12,12,12,11],0x5,0x80,2567⟩,
  ⟨[20,12,12,12,11],0x4,0x40,2567⟩,
  ⟨[13,12,12,11],0x10400c7008b000d,0x480011000740001000042,2566⟩,
  ⟨[13,13,12,12,11],0x8100440007,0xb40022000080,2590⟩]
def gateData162 : Array RowGate := #[
  ⟨[13,13,13,12,12,11],0x3,0x80,2591⟩,
  ⟨[14,13,13,12,12,11],0x3,0x80,2591⟩,
  ⟨[15,13,13,12,12,11],0x3,0x80,2591⟩,
  ⟨[14,13,12,12,11],0x440007,0x22000080,2590⟩,
  ⟨[14,14,13,12,12,11],0x3,0x340,2595⟩,
  ⟨[15,14,13,12,12,11],0x3,0x340,2595⟩,
  ⟨[15,13,12,12,11],0x440007,0x2e000080,2590⟩,
  ⟨[15,15,13,12,12,11],0x3,0x340,2598⟩,
  ⟨[16,13,12,12,11],0x5,0x80,2590⟩,
  ⟨[17,13,12,12,11],0x5,0x80,2590⟩,
  ⟨[18,13,12,12,11],0x5,0x80,2590⟩,
  ⟨[19,13,12,12,11],0x4,0x40,2590⟩,
  ⟨[20,13,12,12,11],0x4,0x40,2590⟩,
  ⟨[14,12,12,11],0x18300c7008a000c,0x940007000182056100440001000046,2566⟩,
  ⟨[14,14,12,12,11],0x8100440007,0xb40022000080,2605⟩,
  ⟨[14,14,14,12,12,11],0x3,0x80,2606⟩]
def gateData163 : Array RowGate := #[
  ⟨[15,14,14,12,12,11],0x3,0x80,2606⟩,
  ⟨[15,14,12,12,11],0x5,0x80,2605⟩,
  ⟨[16,14,12,12,11],0x5,0x80,2605⟩,
  ⟨[17,14,12,12,11],0x5,0x80,2605⟩,
  ⟨[18,14,12,12,11],0x4,0x80,2605⟩,
  ⟨[19,14,12,12,11],0x4,0x80,2605⟩,
  ⟨[15,12,12,11],0x14200c50088000b,0x3b000200007040440001000041,2566⟩,
  ⟨[15,15,12,12,11],0x5,0x80,2614⟩,
  ⟨[16,15,12,12,11],0x5,0x80,2614⟩,
  ⟨[17,15,12,12,11],0x4,0x80,2614⟩,
  ⟨[18,15,12,12,11],0x4,0x80,2614⟩,
  ⟨[19,15,12,12,11],0x4,0x80,2614⟩,
  ⟨[16,12,12,11],0x18101050087000a,0xa400080001c4007000183001000044,2566⟩,
  ⟨[16,16,12,12,11],0x4,0x80,2620⟩,
  ⟨[17,16,12,12,11],0x4,0x80,2620⟩,
  ⟨[18,16,12,12,11],0x4,0x80,2620⟩]
def gateData164 : Array RowGate := #[
  ⟨[19,16,12,12,11],0x4,0x80,2620⟩,
  ⟨[17,12,12,11],0x1040086000a,0x16000203007000185001000046,2566⟩,
  ⟨[17,17,12,12,11],0x4,0x340,2625⟩,
  ⟨[18,17,12,12,11],0x4,0x340,2625⟩,
  ⟨[18,12,12,11],0x1040086000a,0xa400160817430080001c3001000048,2566⟩,
  ⟨[18,18,12,12,11],0x4,0x340,2628⟩,
  ⟨[19,12,12,11],0x7,0x40,2566⟩,
  ⟨[20,12,12,11],0x7,0x40,2566⟩,
  ⟨[21,12,12,11],0x7,0x40,2566⟩,
  ⟨[22,12,12,11],0x7,0x40,2566⟩,
  ⟨[23,12,12,11],0x6,0x40,2566⟩,
  ⟨[24,12,12,11],0x6,0x40,2566⟩,
  ⟨[13,12,11],0x243020501c7018a010d00cf00510011,0x400010000400010000001600357f000000003340000,2565⟩,
  ⟨[13,13,12,11],0xc40087004a000c,0x1200044001d000040,2636⟩,
  ⟨[13,13,13,12,11],0x8100440007,0xb40038000080,2637⟩,
  ⟨[13,13,13,13,12,11],0x3,0x80,2638⟩]
def gateData165 : Array RowGate := #[
  ⟨[14,13,13,13,12,11],0x3,0x80,2638⟩,
  ⟨[15,13,13,13,12,11],0x3,0x80,2638⟩,
  ⟨[14,13,13,12,11],0x8100440007,0xb40022000080,2637⟩,
  ⟨[14,14,13,13,12,11],0x3,0x80,2642⟩,
  ⟨[15,14,13,13,12,11],0x3,0x80,2642⟩,
  ⟨[15,13,13,12,11],0x5,0x80,2637⟩,
  ⟨[16,13,13,12,11],0x5,0x80,2637⟩,
  ⟨[17,13,13,12,11],0x5,0x80,2637⟩,
  ⟨[18,13,13,12,11],0x4,0x40,2637⟩,
  ⟨[19,13,13,12,11],0x4,0x40,2637⟩,
  ⟨[14,13,12,11],0xc300860049000b,0x25000480011000040,2636⟩,
  ⟨[14,14,13,12,11],0x430006,0x27000080,2650⟩,
  ⟨[14,14,14,13,12,11],0x3,0x80,2651⟩,
  ⟨[15,14,13,12,11],0x5,0x80,2650⟩,
  ⟨[16,14,13,12,11],0x5,0x80,2650⟩,
  ⟨[17,14,13,12,11],0x4,0x40,2650⟩]
def gateData166 : Array RowGate := #[
  ⟨[18,14,13,12,11],0x4,0x80,2650⟩,
  ⟨[19,14,13,12,11],0x4,0x80,2650⟩,
  ⟨[15,13,12,11],0x10100c50047000a,0x580012000180009140040,2636⟩,
  ⟨[15,15,13,12,11],0x5,0x80,2658⟩,
  ⟨[16,15,13,12,11],0x4,0x80,2658⟩,
  ⟨[17,15,13,12,11],0x4,0x80,2658⟩,
  ⟨[18,15,13,12,11],0x4,0x80,2658⟩,
  ⟨[19,15,13,12,11],0x4,0x80,2658⟩,
  ⟨[16,13,12,11],0x10100c50047000a,0xa400250001c0006080040,2636⟩,
  ⟨[16,16,13,12,11],0x4,0x80,2664⟩,
  ⟨[17,16,13,12,11],0x4,0x80,2664⟩,
  ⟨[18,16,13,12,11],0x4,0x80,2664⟩,
  ⟨[17,13,12,11],0x1040086000a,0xec0007000184001000045,2636⟩,
  ⟨[17,17,13,12,11],0x4,0x80,2668⟩,
  ⟨[18,17,13,12,11],0x4,0x340,2668⟩,
  ⟨[18,13,12,11],0x1040086000a,0xa400160560430080001c2001000047,2636⟩]
def gateData167 : Array RowGate := #[
  ⟨[18,18,13,12,11],0x4,0x340,2671⟩,
  ⟨[19,13,12,11],0x7,0x40,2636⟩,
  ⟨[20,13,12,11],0x7,0x40,2636⟩,
  ⟨[21,13,12,11],0x7,0x40,2636⟩,
  ⟨[22,13,12,11],0x6,0x40,2636⟩,
  ⟨[23,13,12,11],0x6,0x40,2636⟩,
  ⟨[24,13,12,11],0x6,0x40,2636⟩,
  ⟨[14,12,11],0x242020501c70189010c00cf00900012,0x40161c058601614000001610558301608000000000a,2565⟩,
  ⟨[14,14,12,11],0xc200850048000a,0x200007040180011000040,2679⟩,
  ⟨[14,14,14,12,11],0x430005,0x38000080,2680⟩,
  ⟨[14,14,14,14,12,11],0x2,0x40,2681⟩,
  ⟨[15,14,14,12,11],0x5,0x80,2680⟩,
  ⟨[16,14,14,12,11],0x4,0x80,2680⟩,
  ⟨[17,14,14,12,11],0x4,0x80,2680⟩,
  ⟨[18,14,14,12,11],0x4,0x80,2680⟩,
  ⟨[19,14,14,12,11],0x4,0x80,2680⟩]
def gateData168 : Array RowGate := #[
  ⟨[15,14,12,11],0x14100c50047000a,0x160001c0006100180009100040,2679⟩,
  ⟨[15,15,14,12,11],0x4,0x80,2688⟩,
  ⟨[16,15,14,12,11],0x4,0x80,2688⟩,
  ⟨[17,15,14,12,11],0x4,0x80,2688⟩,
  ⟨[18,15,14,12,11],0x4,0x80,2688⟩,
  ⟨[16,14,12,11],0xc40046000a,0x2000070801c0006040040,2679⟩,
  ⟨[16,16,14,12,11],0x4,0x80,2693⟩,
  ⟨[17,16,14,12,11],0x4,0x80,2693⟩,
  ⟨[18,16,14,12,11],0x4,0x340,2693⟩,
  ⟨[17,14,12,11],0xc40046000a,0x3b0001c00060c0080,2679⟩,
  ⟨[17,17,14,12,11],0x4,0x80,2697⟩,
  ⟨[18,17,14,12,11],0x4,0x340,2697⟩,
  ⟨[18,14,12,11],0x7,0x40,2679⟩,
  ⟨[19,14,12,11],0x7,0x40,2679⟩,
  ⟨[20,14,12,11],0x7,0x40,2679⟩,
  ⟨[21,14,12,11],0x6,0x40,2679⟩]
def gateData169 : Array RowGate := #[
  ⟨[22,14,12,11],0x6,0x40,2679⟩,
  ⟨[23,14,12,11],0x6,0x40,2679⟩,
  ⟨[15,12,11],0x20201c401860149010b00ce004e0010,0x10000400010058a0162405880000000002c0000,2565⟩,
  ⟨[15,15,12,11],0x14100c40047000a,0x80001c00060c01800090c0040,2706⟩,
  ⟨[15,15,15,12,11],0x4,0x80,2707⟩,
  ⟨[16,15,15,12,11],0x4,0x80,2707⟩,
  ⟨[17,15,15,12,11],0x4,0x80,2707⟩,
  ⟨[18,15,15,12,11],0x4,0x80,2707⟩,
  ⟨[16,15,12,11],0x840046000a,0x940006000040,2706⟩,
  ⟨[16,16,15,12,11],0x4,0x80,2712⟩,
  ⟨[17,16,15,12,11],0x4,0x80,2712⟩,
  ⟨[18,16,15,12,11],0x4,0x340,2712⟩,
  ⟨[17,15,12,11],0xc400460009,0x250001c0006080040,2706⟩,
  ⟨[17,17,15,12,11],0x4,0x80,2716⟩,
  ⟨[18,15,12,11],0x7,0x40,2706⟩,
  ⟨[19,15,12,11],0x7,0x40,2706⟩]
def gateData170 : Array RowGate := #[
  ⟨[20,15,12,11],0x6,0x40,2706⟩,
  ⟨[21,15,12,11],0x6,0x40,2706⟩,
  ⟨[22,15,12,11],0x6,0x40,2706⟩,
  ⟨[23,15,12,11],0x6,0x40,2706⟩,
  ⟨[16,12,11],0x1c101830145010800cb008e004f000f,0x400010000401638058d01630058b000000,2565⟩,
  ⟨[16,16,12,11],0xc400460009,0x12000180009140040,2724⟩,
  ⟨[16,16,16,12,11],0x4,0x80,2725⟩,
  ⟨[17,16,16,12,11],0x4,0x80,2725⟩,
  ⟨[17,16,12,11],0x8400460008,0x940012000040,2724⟩,
  ⟨[17,17,16,12,11],0x3,0x40,2728⟩,
  ⟨[18,16,12,11],0x7,0x40,2724⟩,
  ⟨[19,16,12,11],0x6,0x40,2724⟩,
  ⟨[20,16,12,11],0x6,0x40,2724⟩,
  ⟨[21,16,12,11],0x6,0x40,2724⟩,
  ⟨[22,16,12,11],0x6,0x40,2724⟩,
  ⟨[23,16,12,11],0x5,0x40,2724⟩]
def gateData171 : Array RowGate := #[
  ⟨[17,12,11],0x1820145010700ca008c004d000e,0x10000400010058f000100003000000,2565⟩,
  ⟨[17,17,12,11],0x8200450008,0x200006000040,2736⟩,
  ⟨[17,17,17,12,11],0x3,0x80,2737⟩,
  ⟨[18,17,12,11],0x6,0x40,2736⟩,
  ⟨[19,17,12,11],0x6,0x40,2736⟩,
  ⟨[20,17,12,11],0x6,0x40,2736⟩,
  ⟨[21,17,12,11],0x6,0x40,2736⟩,
  ⟨[22,17,12,11],0x5,0x40,2736⟩,
  ⟨[18,12,11],0x143010500c70089004b000d,0x40001000030000c0000000000,2565⟩,
  ⟨[18,18,12,11],0x6,0x40,2744⟩,
  ⟨[19,18,12,11],0x6,0x40,2744⟩,
  ⟨[20,18,12,11],0x6,0x40,2744⟩,
  ⟨[21,18,12,11],0x5,0x40,2744⟩,
  ⟨[22,18,12,11],0x5,0x40,2744⟩,
  ⟨[19,12,11],0x143010500c70089004b000d,0x40001000040000c0000000000,2565⟩,
  ⟨[19,19,12,11],0x6,0x40,2750⟩]
def gateData172 : Array RowGate := #[
  ⟨[20,19,12,11],0x5,0x40,2750⟩,
  ⟨[21,19,12,11],0x5,0x40,2750⟩,
  ⟨[22,19,12,11],0x5,0x40,2750⟩,
  ⟨[20,12,11],0x10400c60088004a000c,0x1000030000c0000000000,2565⟩,
  ⟨[20,20,12,11],0x5,0x40,2755⟩,
  ⟨[21,20,12,11],0x5,0x40,2755⟩,
  ⟨[21,12,11],0x10400c60088004a000c,0x1000030000c0000000000,2565⟩,
  ⟨[21,21,12,11],0x5,0x40,2758⟩,
  ⟨[22,12,11],0xa,0x0,2565⟩,
  ⟨[23,12,11],0x9,0x0,2565⟩,
  ⟨[24,12,11],0x9,0x0,2565⟩,
  ⟨[25,12,11],0x9,0x0,2565⟩,
  ⟨[26,12,11],0x9,0x0,2565⟩,
  ⟨[27,12,11],0x8,0x0,2565⟩,
  ⟨[28,12,11],0x8,0x0,2565⟩,
  ⟨[13,11],0xe020dc4000000000000000000000000000000000d810d420d040c860c080000000000000000000000000b820b040a860a48098b090d088f00000000000000000843080507c8074a070c06ce0590049203d40000000003830345030802ca028c024f01d10114009500560018,0x68001a01674000e00038000f00038200f00038402100098100c00098200c00098302f000bc059c2566ca02f01668c02c00040d032000c800410010405992410400410003000100c04cb04735660f00c0004050133565d100c0004070133d658002a0165405940164c05920000005911c00000033d64120000000d0000000000,2216⟩]
def gateData173 : Array RowGate := #[
  ⟨[13,13,11],0x20201c401870149010c00ce00500012,0x1000040168000040167c059e000000003100000,2767⟩,
  ⟨[13,13,13,11],0x18300c70089000c,0x7000182006000242060100740001000049,2768⟩,
  ⟨[13,13,13,13,11],0x8100440007,0xb40038000080,2769⟩,
  ⟨[13,13,13,13,13,11],0x3,0x80,2770⟩,
  ⟨[14,13,13,13,13,11],0x3,0x80,2770⟩,
  ⟨[15,13,13,13,13,11],0x3,0x80,2770⟩,
  ⟨[14,13,13,13,11],0x430006,0x27000080,2769⟩,
  ⟨[14,14,13,13,13,11],0x3,0x80,2774⟩,
  ⟨[15,13,13,13,11],0x5,0x80,2769⟩,
  ⟨[16,13,13,13,11],0x5,0x80,2769⟩,
  ⟨[17,13,13,13,11],0x4,0x40,2769⟩,
  ⟨[18,13,13,13,11],0x4,0x80,2769⟩,
  ⟨[19,13,13,13,11],0x4,0x80,2769⟩,
  ⟨[14,13,13,11],0xc200850048000a,0x200007040440011000040,2768⟩,
  ⟨[14,14,13,13,11],0x430005,0x38000080,2781⟩,
  ⟨[14,14,14,13,13,11],0x2,0x40,2782⟩]
def gateData174 : Array RowGate := #[
  ⟨[15,14,13,13,11],0x5,0x80,2781⟩,
  ⟨[16,14,13,13,11],0x4,0x80,2781⟩,
  ⟨[17,14,13,13,11],0x4,0x80,2781⟩,
  ⟨[18,14,13,13,11],0x4,0x80,2781⟩,
  ⟨[19,14,13,13,11],0x4,0x80,2781⟩,
  ⟨[15,13,13,11],0x10100c50047000a,0x580012000180009100040,2768⟩,
  ⟨[15,15,13,13,11],0x4,0x80,2789⟩,
  ⟨[16,15,13,13,11],0x4,0x80,2789⟩,
  ⟨[17,15,13,13,11],0x4,0x80,2789⟩,
  ⟨[18,15,13,13,11],0x4,0x80,2789⟩,
  ⟨[16,13,13,11],0xc40046000a,0x2000070801c0006040040,2768⟩,
  ⟨[16,16,13,13,11],0x4,0x80,2794⟩,
  ⟨[17,16,13,13,11],0x4,0x80,2794⟩,
  ⟨[18,16,13,13,11],0x4,0x340,2794⟩,
  ⟨[17,13,13,11],0xc40046000a,0x5800710401c00060c0080,2768⟩,
  ⟨[17,17,13,13,11],0x4,0x80,2798⟩]
def gateData175 : Array RowGate := #[
  ⟨[18,17,13,13,11],0x4,0x340,2798⟩,
  ⟨[18,13,13,11],0x7,0x40,2768⟩,
  ⟨[19,13,13,11],0x7,0x40,2768⟩,
  ⟨[20,13,13,11],0x7,0x40,2768⟩,
  ⟨[21,13,13,11],0x6,0x40,2768⟩,
  ⟨[22,13,13,11],0x6,0x40,2768⟩,
  ⟨[23,13,13,11],0x6,0x40,2768⟩,
  ⟨[14,13,11],0x2c2024401c60189014b00ce004e0010,0x5a60001005a50800c05a40968c05a20000005a11800000001c0000,2767⟩,
  ⟨[14,14,13,11],0x10200c50048000a,0x1c001100024002d1c0040,2807⟩,
  ⟨[14,14,14,13,11],0x430005,0x38000080,2808⟩,
  ⟨[14,14,14,14,13,11],0x2,0x40,2809⟩,
  ⟨[15,14,14,13,11],0x4,0x80,2808⟩,
  ⟨[16,14,14,13,11],0x4,0x80,2808⟩,
  ⟨[17,14,14,13,11],0x4,0x80,2808⟩,
  ⟨[18,14,14,13,11],0x4,0x80,2808⟩,
  ⟨[15,14,13,11],0x14100c40047000a,0x80001c00060c01800090c0040,2807⟩]
def gateData176 : Array RowGate := #[
  ⟨[15,15,14,13,11],0x4,0x80,2815⟩,
  ⟨[16,15,14,13,11],0x4,0x80,2815⟩,
  ⟨[17,15,14,13,11],0x4,0x80,2815⟩,
  ⟨[18,15,14,13,11],0x4,0x80,2815⟩,
  ⟨[16,14,13,11],0x840046000a,0x940006000040,2807⟩,
  ⟨[16,16,14,13,11],0x4,0x80,2820⟩,
  ⟨[17,16,14,13,11],0x4,0x80,2820⟩,
  ⟨[18,16,14,13,11],0x4,0x340,2820⟩,
  ⟨[17,14,13,11],0xc400460009,0x250001c0006080040,2807⟩,
  ⟨[17,17,14,13,11],0x4,0x80,2824⟩,
  ⟨[18,14,13,11],0x7,0x40,2807⟩,
  ⟨[19,14,13,11],0x7,0x40,2807⟩,
  ⟨[20,14,13,11],0x6,0x40,2807⟩,
  ⟨[21,14,13,11],0x6,0x40,2807⟩,
  ⟨[22,14,13,11],0x6,0x40,2807⟩,
  ⟨[23,14,13,11],0x6,0x40,2807⟩]
def gateData177 : Array RowGate := #[
  ⟨[15,13,11],0x30102c3024601c8014b010d008f0011,0x1005ab0000c05aa0401005a91400005a80569c00000000cb000000005,2767⟩,
  ⟨[15,15,13,11],0x10100840047000a,0x200007000182011000080,2832⟩,
  ⟨[15,15,15,13,11],0x4,0x80,2833⟩,
  ⟨[16,15,15,13,11],0x4,0x80,2833⟩,
  ⟨[17,15,15,13,11],0x4,0x80,2833⟩,
  ⟨[18,15,15,13,11],0x4,0x80,2833⟩,
  ⟨[16,15,13,11],0xc400460009,0x12000180009140040,2832⟩,
  ⟨[16,16,15,13,11],0x4,0x80,2838⟩,
  ⟨[17,16,15,13,11],0x4,0x80,2838⟩,
  ⟨[17,15,13,11],0xc200450008,0x80001c0006040040,2832⟩,
  ⟨[17,17,15,13,11],0x3,0x80,2841⟩,
  ⟨[18,15,13,11],0x7,0x40,2832⟩,
  ⟨[19,15,13,11],0x6,0x40,2832⟩,
  ⟨[20,15,13,11],0x6,0x40,2832⟩,
  ⟨[21,15,13,11],0x6,0x40,2832⟩,
  ⟨[22,15,13,11],0x6,0x40,2832⟩]
def gateData178 : Array RowGate := #[
  ⟨[23,15,13,11],0x5,0x40,2832⟩,
  ⟨[16,13,11],0x20201c50148010a00cd004e0010,0x16c005af0000c05ae096b405ac0000c0000340000,2767⟩,
  ⟨[16,16,13,11],0x8400460009,0x480011000080,2849⟩,
  ⟨[16,16,16,13,11],0x4,0x80,2850⟩,
  ⟨[17,16,16,13,11],0x3,0x40,2850⟩,
  ⟨[17,16,13,11],0x8200450008,0x200006000040,2849⟩,
  ⟨[17,17,16,13,11],0x3,0x80,2853⟩,
  ⟨[18,16,13,11],0x6,0x40,2849⟩,
  ⟨[19,16,13,11],0x6,0x40,2849⟩,
  ⟨[20,16,13,11],0x6,0x40,2849⟩,
  ⟨[21,16,13,11],0x6,0x40,2849⟩,
  ⟨[22,16,13,11],0x5,0x40,2849⟩,
  ⟨[17,13,11],0x143010500c70089004b000d,0x40001000040000c0000000000,2767⟩,
  ⟨[17,17,13,11],0x6,0x40,2860⟩,
  ⟨[18,17,13,11],0x6,0x40,2860⟩,
  ⟨[19,17,13,11],0x6,0x40,2860⟩]
def gateData179 : Array RowGate := #[
  ⟨[20,17,13,11],0x6,0x40,2860⟩,
  ⟨[21,17,13,11],0x5,0x40,2860⟩,
  ⟨[22,17,13,11],0x5,0x40,2860⟩,
  ⟨[18,13,11],0x1830145010700c9004b000d,0x16cc05b2016c40003000000000140000,2767⟩,
  ⟨[18,18,13,11],0x6,0x40,2867⟩,
  ⟨[19,18,13,11],0x6,0x40,2867⟩,
  ⟨[20,18,13,11],0x5,0x40,2867⟩,
  ⟨[21,18,13,11],0x5,0x40,2867⟩,
  ⟨[22,18,13,11],0x5,0x40,2867⟩,
  ⟨[19,13,11],0x10400c60088004a000c,0x1000040000c0000000000,2767⟩,
  ⟨[19,19,13,11],0x5,0x40,2873⟩,
  ⟨[20,19,13,11],0x5,0x40,2873⟩,
  ⟨[21,19,13,11],0x5,0x40,2873⟩,
  ⟨[20,13,11],0x10400c60088004a000c,0x1000040000c0000000000,2767⟩,
  ⟨[20,20,13,11],0x5,0x40,2877⟩,
  ⟨[21,20,13,11],0x5,0x40,2877⟩]
def gateData180 : Array RowGate := #[
  ⟨[21,13,11],0x10400c60088004a000c,0x16d405b40000c0003000000,2767⟩,
  ⟨[21,21,13,11],0x5,0x40,2880⟩,
  ⟨[22,13,11],0x9,0x0,2767⟩,
  ⟨[23,13,11],0x9,0x0,2767⟩,
  ⟨[24,13,11],0x9,0x0,2767⟩,
  ⟨[25,13,11],0x9,0x0,2767⟩,
  ⟨[26,13,11],0x8,0x0,2767⟩,
  ⟨[27,13,11],0x8,0x0,2767⟩,
  ⟨[28,13,11],0x8,0x0,2767⟩,
  ⟨[14,11],0xe810e030000000000000000000000000000000000000dc10d430cc50c0700000000000000000000000000000b830b050a470989090c084e0000000000000000080207c40787070906cb068d060f04d20394000000000342030502c7028a024c020e01d0019300d500570017,0x5c001e0005c100f00050000f08050000f1006800140403c600b00084200b00084300e0002c102110038000b0d71080370170cb02001708c5c1340d4003500114004501700804500114002f016fce00b000304010296f905bd4402c000c18040c5bc4804d300a016ec000a016e805b9016e005b7016d80000000012003500000000300000,2216⟩,
  ⟨[14,14,11],0x20101c30186014800cb008d004f0011,0x1000040172005c70000005c60d7140004000000,2889⟩,
  ⟨[14,14,14,11],0x10200c40047000a,0x48000600024002d180040,2890⟩,
  ⟨[14,14,14,14,11],0x4,0x40,2891⟩,
  ⟨[15,14,14,14,11],0x4,0x80,2891⟩,
  ⟨[16,14,14,14,11],0x4,0x80,2891⟩,
  ⟨[17,14,14,14,11],0x4,0x80,2891⟩]
def gateData181 : Array RowGate := #[
  ⟨[18,14,14,14,11],0x4,0x80,2891⟩,
  ⟨[15,14,14,11],0x10100840047000a,0x200007000182011000080,2890⟩,
  ⟨[15,15,14,14,11],0x4,0x80,2897⟩,
  ⟨[16,15,14,14,11],0x4,0x80,2897⟩,
  ⟨[17,15,14,14,11],0x4,0x80,2897⟩,
  ⟨[18,15,14,14,11],0x4,0x80,2897⟩,
  ⟨[16,14,14,11],0xc400460009,0x12000180009140040,2890⟩,
  ⟨[16,16,14,14,11],0x4,0x80,2902⟩,
  ⟨[17,16,14,14,11],0x4,0x80,2902⟩,
  ⟨[17,14,14,11],0xc200450008,0x80001c0006040040,2890⟩,
  ⟨[17,17,14,14,11],0x3,0x80,2905⟩,
  ⟨[18,14,14,11],0x7,0x40,2890⟩,
  ⟨[19,14,14,11],0x6,0x40,2890⟩,
  ⟨[20,14,14,11],0x6,0x40,2890⟩,
  ⟨[21,14,14,11],0x6,0x40,2890⟩,
  ⟨[22,14,14,11],0x6,0x40,2890⟩]
def gateData182 : Array RowGate := #[
  ⟨[23,14,14,11],0x5,0x40,2890⟩,
  ⟨[15,14,11],0x28302050187014a00cd004d000f,0x30005ce0173445cc0172c65ca0000005c9140000000240000,2889⟩,
  ⟨[15,15,14,11],0x10400860009,0x480006000241001000043,2913⟩,
  ⟨[15,15,15,14,11],0x4,0x80,2914⟩,
  ⟨[16,15,15,14,11],0x4,0x80,2914⟩,
  ⟨[17,15,15,14,11],0x4,0x80,2914⟩,
  ⟨[16,15,14,11],0x10400860009,0x480006000244001000045,2913⟩,
  ⟨[16,16,15,14,11],0x4,0x80,2918⟩,
  ⟨[17,16,15,14,11],0x3,0x40,2918⟩,
  ⟨[17,15,14,11],0x8200450008,0x200006000040,2913⟩,
  ⟨[17,17,15,14,11],0x3,0x80,2921⟩,
  ⟨[18,15,14,11],0x6,0x40,2913⟩,
  ⟨[19,15,14,11],0x6,0x40,2913⟩,
  ⟨[20,15,14,11],0x6,0x40,2913⟩,
  ⟨[21,15,14,11],0x6,0x40,2913⟩,
  ⟨[22,15,14,11],0x5,0x40,2913⟩]
def gateData183 : Array RowGate := #[
  ⟨[16,14,11],0x1c20184014600c9008c004c000e,0xc20174400c10000005d00973c0003000000,2889⟩,
  ⟨[16,16,14,11],0xc300450008,0x120001800090c0040,2928⟩,
  ⟨[16,16,16,14,11],0x3,0x40,2929⟩,
  ⟨[17,16,16,14,11],0x3,0x80,2929⟩,
  ⟨[17,16,14,11],0x6,0x40,2928⟩,
  ⟨[18,16,14,11],0x6,0x40,2928⟩,
  ⟨[19,16,14,11],0x6,0x40,2928⟩,
  ⟨[20,16,14,11],0x6,0x40,2928⟩,
  ⟨[21,16,14,11],0x5,0x40,2928⟩,
  ⟨[22,16,14,11],0x5,0x40,2928⟩,
  ⟨[17,14,11],0x183014501070089004b000d,0x174800c40030c00000000c1000000000,2889⟩,
  ⟨[17,17,14,11],0x6,0x40,2938⟩,
  ⟨[18,17,14,11],0x6,0x40,2938⟩,
  ⟨[19,17,14,11],0x6,0x40,2938⟩,
  ⟨[20,17,14,11],0x5,0x40,2938⟩,
  ⟨[21,17,14,11],0x5,0x40,2938⟩]
def gateData184 : Array RowGate := #[
  ⟨[22,17,14,11],0x5,0x40,2938⟩,
  ⟨[18,14,11],0x143010500c70089004b000d,0x5d30031800c5000100000000000,2889⟩,
  ⟨[18,18,14,11],0x6,0x40,2945⟩,
  ⟨[19,18,14,11],0x5,0x40,2945⟩,
  ⟨[20,18,14,11],0x5,0x40,2945⟩,
  ⟨[21,18,14,11],0x5,0x40,2945⟩,
  ⟨[19,14,11],0x14401060088004a000c,0xc80031c00000000c6000000000,2889⟩,
  ⟨[19,19,14,11],0x5,0x40,2950⟩,
  ⟨[20,19,14,11],0x5,0x40,2950⟩,
  ⟨[21,19,14,11],0x5,0x40,2950⟩,
  ⟨[20,14,11],0x10400c60088004a000c,0x32800c9000100000000000,2889⟩,
  ⟨[20,20,14,11],0x5,0x40,2954⟩,
  ⟨[21,20,14,11],0x5,0x40,2954⟩,
  ⟨[21,14,11],0x9,0x0,2889⟩,
  ⟨[22,14,11],0x9,0x0,2889⟩,
  ⟨[23,14,11],0x9,0x0,2889⟩]
def gateData185 : Array RowGate := #[
  ⟨[24,14,11],0x9,0x0,2889⟩,
  ⟨[25,14,11],0x8,0x0,2889⟩,
  ⟨[26,14,11],0x8,0x0,2889⟩,
  ⟨[27,14,11],0x8,0x0,2889⟩,
  ⟨[15,11],0xe0100000000000000000000000000000000000000000dc20d430cc500000000000000000000000000000c420bc40b060a4809cb090d000000000000000008c10883084607c8078a074c06ce0551045200000000040203c40386030902cb028e02500192011400950017,0xe405e200070001a04070001a0c03805e104038001f0c03c000e0407c400f00038301f1413805e02808c05df2d778c021000bc004d000bc05dd1c0bc004d000dc05dc34038000b08030807f38040f5db40038000b10030a01045768002a000a800000176445d80175c05d600000000015754e000017506000000009000000003,2216⟩,
  ⟨[15,15,11],0x242020401c70189010c008d0010,0x5e70179805e50179000000178c10000000c200000000a,2964⟩,
  ⟨[15,15,15,11],0x8400460009,0x44001d000080,2965⟩,
  ⟨[15,15,15,15,11],0x4,0x80,2966⟩,
  ⟨[16,15,15,15,11],0x4,0x80,2966⟩,
  ⟨[17,15,15,15,11],0x3,0x40,2966⟩,
  ⟨[16,15,15,11],0xc300450008,0x120001800090c0040,2965⟩,
  ⟨[16,16,15,15,11],0x3,0x40,2970⟩,
  ⟨[17,16,15,15,11],0x3,0x80,2970⟩,
  ⟨[17,15,15,11],0x6,0x40,2965⟩,
  ⟨[18,15,15,11],0x6,0x40,2965⟩,
  ⟨[19,15,15,11],0x6,0x40,2965⟩]
def gateData186 : Array RowGate := #[
  ⟨[20,15,15,11],0x6,0x40,2965⟩,
  ⟨[21,15,15,11],0x5,0x40,2965⟩,
  ⟨[22,15,15,11],0x5,0x40,2965⟩,
  ⟨[16,15,11],0x1c101840147010900cb004c000d,0xce017ac05ea017a405e80000c00002c0000,2964⟩,
  ⟨[16,16,15,11],0xc300450007,0x1c0006080180009080040,2979⟩,
  ⟨[16,16,16,15,11],0x3,0x40,2980⟩,
  ⟨[17,16,15,11],0x6,0x40,2979⟩,
  ⟨[18,16,15,11],0x6,0x40,2979⟩,
  ⟨[19,16,15,11],0x6,0x40,2979⟩,
  ⟨[20,16,15,11],0x5,0x40,2979⟩,
  ⟨[21,16,15,11],0x5,0x40,2979⟩,
  ⟨[22,16,15,11],0x5,0x40,2979⟩,
  ⟨[17,15,11],0x183010500c70089004b000d,0x17b80004017b415ec000100003000000,2964⟩,
  ⟨[17,17,15,11],0x6,0x40,2988⟩,
  ⟨[18,17,15,11],0x6,0x40,2988⟩,
  ⟨[19,17,15,11],0x5,0x40,2988⟩]
def gateData187 : Array RowGate := #[
  ⟨[20,17,15,11],0x5,0x40,2988⟩,
  ⟨[21,17,15,11],0x5,0x40,2988⟩,
  ⟨[18,15,11],0x10400c60088004a000c,0x17c005ef000100000000000,2964⟩,
  ⟨[18,18,15,11],0x5,0x40,2994⟩,
  ⟨[19,18,15,11],0x5,0x40,2994⟩,
  ⟨[20,18,15,11],0x5,0x40,2994⟩,
  ⟨[21,18,15,11],0x5,0x40,2994⟩,
  ⟨[19,15,11],0x10400c60088004a000c,0x17c805f1000100003000000,2964⟩,
  ⟨[19,19,15,11],0x5,0x40,2999⟩,
  ⟨[20,19,15,11],0x5,0x40,2999⟩,
  ⟨[21,19,15,11],0x5,0x40,2999⟩,
  ⟨[20,15,11],0x10400c60088004a000c,0x17d005f3000100003000000,2964⟩,
  ⟨[20,20,15,11],0x5,0x40,3003⟩,
  ⟨[21,15,11],0x9,0x0,2964⟩,
  ⟨[22,15,11],0x9,0x0,2964⟩,
  ⟨[23,15,11],0x9,0x0,2964⟩]
def gateData188 : Array RowGate := #[
  ⟨[24,15,11],0x8,0x0,2964⟩,
  ⟨[25,15,11],0x8,0x0,2964⟩,
  ⟨[26,15,11],0x8,0x0,2964⟩,
  ⟨[27,15,11],0x8,0x0,2964⟩,
  ⟨[16,11],0xe010dc20d44000000000000000000000000000000000d020c450b870a8a094c000000000000000009010883084507870749070b064e055003d3000000000000038403460308028b024d020f015200d300560014,0x182000170007800170803c00140003c102810050000f0c0a050140003c50281981c901a00050200f1d818a6052d810001f0180c204c0002c002111808603700130003301804c60034080000c317fce5fe3c03c000e0c02c900c397f515fc497ec05fa000280000017e415f8017dc00000000cb5f63c00005f52c00000004c0000,2216⟩,
  ⟨[16,16,11],0x20101c301860109008b004d000d,0x1834060c0182c00cf018288000018242004000000,3012⟩,
  ⟨[16,16,16,11],0x8300450007,0x7001581011000040,3013⟩,
  ⟨[16,16,16,16,11],0x3,0x40,3014⟩,
  ⟨[17,16,16,11],0x6,0x40,3013⟩,
  ⟨[18,16,16,11],0x6,0x40,3013⟩,
  ⟨[19,16,16,11],0x5,0x40,3013⟩,
  ⟨[20,16,16,11],0x5,0x40,3013⟩,
  ⟨[21,16,16,11],0x5,0x40,3013⟩,
  ⟨[17,16,11],0x142010400c60088004a000c,0x6100183c060e000100000000000,3012⟩,
  ⟨[17,17,16,11],0x6,0x40,3021⟩,
  ⟨[18,17,16,11],0x5,0x40,3021⟩]
def gateData189 : Array RowGate := #[
  ⟨[19,17,16,11],0x5,0x40,3021⟩,
  ⟨[20,17,16,11],0x5,0x40,3021⟩,
  ⟨[21,17,16,11],0x5,0x40,3021⟩,
  ⟨[18,16,11],0x10400c60088004a000c,0x18480611000100000000000,3012⟩,
  ⟨[18,18,16,11],0x5,0x40,3027⟩,
  ⟨[19,18,16,11],0x5,0x40,3027⟩,
  ⟨[20,18,16,11],0x5,0x40,3027⟩,
  ⟨[21,18,16,11],0x5,0x40,3027⟩,
  ⟨[19,16,11],0x10400c60088004a000c,0x18500613000100000000000,3012⟩,
  ⟨[19,19,16,11],0x5,0x40,3032⟩,
  ⟨[20,19,16,11],0x5,0x40,3032⟩,
  ⟨[20,16,11],0xc500870049000b,0x615000100000000000,3012⟩,
  ⟨[20,20,16,11],0x4,0x40,3035⟩,
  ⟨[21,16,11],0x9,0x0,3012⟩,
  ⟨[22,16,11],0x9,0x0,3012⟩,
  ⟨[23,16,11],0x8,0x0,3012⟩]
def gateData190 : Array RowGate := #[
  ⟨[24,16,11],0x8,0x0,3012⟩,
  ⟨[25,16,11],0x8,0x0,3012⟩,
  ⟨[26,16,11],0x8,0x0,3012⟩,
  ⟨[27,16,11],0x7,0x0,3012⟩,
  ⟨[17,11],0xa0109c400000000000000000000000000000000098109440886078806ca000000000000000000000682064405860548050a04cc044e031000000000000002c30285024701ca018c014f011000d200520014,0xc0061d00050003c0006800140c110501c00068101414110601c0006830141c07c004e00038001f09870503300138003300080061b34050000f08038700b31868f00a00028000a0000006191802806180185c0616000000000080000,2216⟩,
  ⟨[17,17,11],0x10400c60088004a000c,0x1880061f018780003000000,3044⟩,
  ⟨[17,17,17,11],0x5,0x40,3045⟩,
  ⟨[18,17,17,11],0x5,0x40,3045⟩,
  ⟨[19,17,17,11],0x5,0x40,3045⟩,
  ⟨[20,17,17,11],0x5,0x40,3045⟩,
  ⟨[21,17,17,11],0x5,0x40,3045⟩,
  ⟨[18,17,11],0x10400c60088004a000c,0x188400cc0032c0003000000,3044⟩,
  ⟨[18,18,17,11],0x5,0x40,3051⟩,
  ⟨[19,18,17,11],0x5,0x40,3051⟩,
  ⟨[20,18,17,11],0x5,0x40,3051⟩,
  ⟨[19,17,11],0x10300c500870049000b,0x188c0622003340000000000,3044⟩]
def gateData191 : Array RowGate := #[
  ⟨[19,19,17,11],0x5,0x40,3055⟩,
  ⟨[20,19,17,11],0x4,0x40,3055⟩,
  ⟨[20,17,11],0xc400860048000a,0x625018900000000000,3044⟩,
  ⟨[20,20,17,11],0x4,0x40,3058⟩,
  ⟨[21,17,11],0x9,0x0,3044⟩,
  ⟨[22,17,11],0x8,0x0,3044⟩,
  ⟨[23,17,11],0x8,0x0,3044⟩,
  ⟨[24,17,11],0x8,0x0,3044⟩,
  ⟨[25,17,11],0x8,0x0,3044⟩,
  ⟨[26,17,11],0x7,0x0,3044⟩,
  ⟨[18,11],0x883000000000000000000000000000000000000080207450707060a0000000000000000000005c1058304c504870449040b03cd034f000000000000030102c302860248020b01cd018f011000910013,0x18ac001c0012c101c0012c262a10168001700070401a218a49028000a0000f00038162810100005f0010000400009006273800c000300028000a00028062600028000000000a000000006000000002,2216⟩,
  ⟨[18,18,11],0x10300c500870049000b,0x18b8062d018b00003000000,3066⟩,
  ⟨[18,18,18,11],0x5,0x40,3067⟩,
  ⟨[19,18,18,11],0x5,0x40,3067⟩,
  ⟨[20,18,18,11],0x4,0x40,3067⟩,
  ⟨[19,18,11],0xc400860048000a,0x62f000100000000000,3066⟩]
def gateData192 : Array RowGate := #[
  ⟨[19,19,18,11],0x4,0x40,3071⟩,
  ⟨[20,19,18,11],0x4,0x40,3071⟩,
  ⟨[20,18,11],0x9,0x0,3066⟩,
  ⟨[21,18,11],0x8,0x0,3066⟩,
  ⟨[22,18,11],0x8,0x0,3066⟩,
  ⟨[23,18,11],0x8,0x0,3066⟩,
  ⟨[24,18,11],0x8,0x0,3066⟩,
  ⟨[25,18,11],0x7,0x0,3066⟩,
  ⟨[26,18,11],0x7,0x0,3066⟩,
  ⟨[19,11],0x802000000000000000000000000000000000000000007c20705060800000000000000000000000005c2058404c6040803ca038c034e0000000000000000030202c50288024a020c018f011000900012,0x18c800170007800170816c3030000781017118c470440011000140003c102814050000f0c0a0603c000f000240000c000300028000a000100000018c0700500000c000000008000000005,2216⟩,
  ⟨[19,19,11],0xc400860048000a,0x634018cc0003000000,3081⟩,
  ⟨[19,19,19,11],0x4,0x40,3082⟩,
  ⟨[20,19,11],0x8,0x0,3081⟩,
  ⟨[21,19,11],0x8,0x0,3081⟩,
  ⟨[22,19,11],0x8,0x0,3081⟩,
  ⟨[23,19,11],0x8,0x0,3081⟩]
def gateData193 : Array RowGate := #[
  ⟨[24,19,11],0x7,0x0,3081⟩,
  ⟨[25,19,11],0x7,0x0,3081⟩,
  ⟨[26,19,11],0x7,0x0,3081⟩,
  ⟨[20,11],0x243020501c70189014b010d008f0011,0x300000000300014000500014000000000b000000007,2216⟩,
  ⟨[20,20,11],0x8,0x0,3091⟩,
  ⟨[21,20,11],0x8,0x0,3091⟩,
  ⟨[22,20,11],0x8,0x0,3091⟩,
  ⟨[23,20,11],0x7,0x0,3091⟩,
  ⟨[24,20,11],0x7,0x0,3091⟩,
  ⟨[25,20,11],0x7,0x0,3091⟩,
  ⟨[21,11],0x243020501c70189014b010d008f0011,0x300000000300028000500014000100000d00000000a,2216⟩,
  ⟨[21,21,11],0x8,0x0,3098⟩,
  ⟨[22,21,11],0x7,0x0,3098⟩,
  ⟨[23,21,11],0x7,0x0,3098⟩,
  ⟨[24,21,11],0x7,0x0,3098⟩,
  ⟨[25,21,11],0x7,0x0,3098⟩]
def gateData194 : Array RowGate := #[
  ⟨[22,11],0x20501c70189014b010d008f0011,0xc000300028000a00014000500004e00000000c,2216⟩,
  ⟨[22,22,11],0x7,0x0,3104⟩,
  ⟨[23,22,11],0x7,0x0,3104⟩,
  ⟨[24,22,11],0x7,0x0,3104⟩,
  ⟨[25,22,11],0x6,0x0,3104⟩,
  ⟨[23,11],0x1c401860148010a00cc008e0010,0x14000500014000000000d,2216⟩,
  ⟨[23,23,11],0x7,0x0,3109⟩,
  ⟨[24,23,11],0x6,0x0,3109⟩,
  ⟨[24,11],0x145010700c9008b004d000f,0xc0005000140,2216⟩,
  ⟨[24,24,11],0x6,0x0,3112⟩,
  ⟨[25,11],0xd,0x0,2216⟩,
  ⟨[26,11],0xc,0x0,2216⟩,
  ⟨[27,11],0xc,0x0,2216⟩,
  ⟨[28,11],0xc,0x0,2216⟩,
  ⟨[29,11],0xb,0x0,2216⟩,
  ⟨[30,11],0xb,0x0,2216⟩]
def gateData195 : Array RowGate := #[
  ⟨[31,11],0xb,0x0,2216⟩,
  ⟨[32,11],0xa,0x0,2216⟩,
  ⟨[12],0x1a431a070000000000000000000000000000000019c119831946190818ca000000000000000000000000000018831845180717c9178b174d00000000000000000000170216c416861649160b15cc158e15500000000000000000150314c51487144a140b13cd138f1350131200000000000012c412871249120a11cd115010920f940ed70dd800000d830d460d080cca0c8d0c100b520a9409d70898075a061c05c50587054a050d04900412039402d70218015a00dc005d001f,0x671019c0166f099b8066d019b0066b019a80669019a0066701998066501990066301988066101980065f01978008700254007301974065c0196c065a0196400840008000200008c06580195c06560029c002f000d006553c0d006544194d102c01949165149941302c00041164f580b0000c30041364e5d934064c0192c007e01928003d01924f03d019210647440f4064649915303d0004cf6445802c000c0404090134590d700b0003030102c04d36426402c000c14040d01355905b09001900063f018f8000a018f4d005018f0c005018ecd00500000f63a580000000218e52000000001638500000637500000636398d40,0⟩,
  ⟨[12,12],0x10c210840000000000000000000000000000000010410fc30f450ec60e080000000000000000000000000dc10d430d060cc80c4a0b8d0b0f00000000000000000a820a0409c60949088b07ce0690055204150000000003c203840347030a02cc024f01d0015300d500570019,0xf0003c000c0002c000c0402c000c0c02c000c14038000b0403076830009800360810400410010406822410406812da00c03d019fce0360011c10360011c2032000c8067e200c80019259f4a041019f0c67b3404000131411c767a399e4f0100004c70193c15506784403000100404c9019459dd400a000280004019d806750000006740800006731400006723000000032c00000002c0000,3122⟩,
  ⟨[12,12,12],0x20201c40187014900cc008e00510013,0x1a28000401a24068800010068725a18068501a100,3123⟩,
  ⟨[12,12,12,12],0xc40087004a000d,0x1100074001d000080,3124⟩,
  ⟨[12,12,12,12,12],0x8100450008,0xb40038000080,3125⟩,
  ⟨[12,12,12,12,12,12],0x410004,0x86000340,3126⟩,
  ⟨[12,12,12,12,12,12,12],0x2,0x80,3127⟩,
  ⟨[13,12,12,12,12,12],0x3,0x80,3126⟩,
  ⟨[14,12,12,12,12,12],0x3,0x80,3126⟩,
  ⟨[15,12,12,12,12,12],0x3,0x80,3126⟩,
  ⟨[16,12,12,12,12,12],0x3,0x80,3126⟩,
  ⟨[13,12,12,12,12],0x8100440007,0xb40022000080,3125⟩,
  ⟨[13,13,12,12,12,12],0x3,0x80,3133⟩,
  ⟨[14,13,12,12,12,12],0x3,0x80,3133⟩]
def gateData196 : Array RowGate := #[
  ⟨[15,13,12,12,12,12],0x3,0x80,3133⟩,
  ⟨[14,12,12,12,12],0x440007,0x22000080,3125⟩,
  ⟨[14,14,12,12,12,12],0x3,0x340,3137⟩,
  ⟨[15,14,12,12,12,12],0x3,0x340,3137⟩,
  ⟨[15,12,12,12,12],0x440007,0x68b000080,3125⟩,
  ⟨[15,15,12,12,12,12],0x3,0x340,3140⟩,
  ⟨[16,12,12,12,12],0x5,0x80,3125⟩,
  ⟨[17,12,12,12,12],0x5,0x80,3125⟩,
  ⟨[18,12,12,12,12],0x5,0x80,3125⟩,
  ⟨[19,12,12,12,12],0x4,0x40,3125⟩,
  ⟨[20,12,12,12,12],0x4,0x40,3125⟩,
  ⟨[13,12,12,12],0x14300c7008a000c,0x1200044006018074000100004a,3124⟩,
  ⟨[13,13,12,12,12],0x8100440007,0xb40038000080,3147⟩,
  ⟨[13,13,13,12,12,12],0x3,0x80,3148⟩,
  ⟨[14,13,13,12,12,12],0x3,0x80,3148⟩,
  ⟨[15,13,13,12,12,12],0x3,0x80,3148⟩]
def gateData197 : Array RowGate := #[
  ⟨[14,13,12,12,12],0x8100440007,0xb40022000080,3147⟩,
  ⟨[14,14,13,12,12,12],0x3,0x80,3152⟩,
  ⟨[15,14,13,12,12,12],0x3,0x80,3152⟩,
  ⟨[15,13,12,12,12],0x5,0x80,3147⟩,
  ⟨[16,13,12,12,12],0x5,0x80,3147⟩,
  ⟨[17,13,12,12,12],0x5,0x80,3147⟩,
  ⟨[18,13,12,12,12],0x4,0x80,3147⟩,
  ⟨[19,13,12,12,12],0x4,0x80,3147⟩,
  ⟨[14,12,12,12],0xc200850049000b,0x25000480011000080,3124⟩,
  ⟨[14,14,12,12,12],0x430006,0x22000080,3160⟩,
  ⟨[14,14,14,12,12,12],0x3,0x80,3161⟩,
  ⟨[15,14,12,12,12],0x5,0x80,3160⟩,
  ⟨[16,14,12,12,12],0x5,0x80,3160⟩,
  ⟨[17,14,12,12,12],0x4,0x80,3160⟩,
  ⟨[18,14,12,12,12],0x4,0x80,3160⟩,
  ⟨[19,14,12,12,12],0x4,0x80,3160⟩]
def gateData198 : Array RowGate := #[
  ⟨[15,12,12,12],0x10100c50047000a,0x580012000180009140040,3124⟩,
  ⟨[15,15,12,12,12],0x5,0x80,3168⟩,
  ⟨[16,15,12,12,12],0x4,0x80,3168⟩,
  ⟨[17,15,12,12,12],0x4,0x80,3168⟩,
  ⟨[18,15,12,12,12],0x4,0x80,3168⟩,
  ⟨[19,15,12,12,12],0x4,0x80,3168⟩,
  ⟨[16,12,12,12],0xc40046000a,0x2000070c01c0006080040,3124⟩,
  ⟨[16,16,12,12,12],0x4,0x80,3174⟩,
  ⟨[17,16,12,12,12],0x4,0x340,3174⟩,
  ⟨[18,16,12,12,12],0x4,0x340,3174⟩,
  ⟨[17,12,12,12],0xc40046000a,0x160002020710c01c0006100080,3124⟩,
  ⟨[17,17,12,12,12],0x4,0x80,3178⟩,
  ⟨[18,17,12,12,12],0x4,0x340,3178⟩,
  ⟨[18,12,12,12],0x830046000a,0x29001741025000080,3124⟩,
  ⟨[18,18,12,12,12],0x4,0x340,3181⟩,
  ⟨[19,12,12,12],0x7,0x40,3124⟩]
def gateData199 : Array RowGate := #[
  ⟨[20,12,12,12],0x7,0x40,3124⟩,
  ⟨[21,12,12,12],0x7,0x40,3124⟩,
  ⟨[22,12,12,12],0x6,0x40,3124⟩,
  ⟨[23,12,12,12],0x6,0x40,3124⟩,
  ⟨[24,12,12,12],0x6,0x40,3124⟩,
  ⟨[13,12,12],0x20101c401860149010b00ce00900012,0x10000400010068e00010068d01a300000000005,3123⟩,
  ⟨[13,13,12,12],0x10200c6004a000c,0x1c0011000740081200080,3189⟩,
  ⟨[13,13,13,12,12],0x440007,0x22000080,3190⟩,
  ⟨[13,13,13,13,12,12],0x3,0x80,3191⟩,
  ⟨[14,13,13,13,12,12],0x3,0x340,3191⟩,
  ⟨[15,13,13,13,12,12],0x3,0x340,3191⟩,
  ⟨[14,13,13,12,12],0x430006,0x22000080,3190⟩,
  ⟨[14,14,13,13,12,12],0x3,0x80,3195⟩,
  ⟨[15,13,13,12,12],0x5,0x80,3190⟩,
  ⟨[16,13,13,12,12],0x5,0x80,3190⟩,
  ⟨[17,13,13,12,12],0x4,0x80,3190⟩]
def gateData200 : Array RowGate := #[
  ⟨[18,13,13,12,12],0x4,0x80,3190⟩,
  ⟨[19,13,13,12,12],0x4,0x80,3190⟩,
  ⟨[14,13,12,12],0x10200c50088000a,0x80001c1011000440001000044,3189⟩,
  ⟨[14,14,13,12,12],0x430005,0x38000080,3202⟩,
  ⟨[14,14,14,13,12,12],0x2,0x40,3203⟩,
  ⟨[15,14,13,12,12],0x5,0x80,3202⟩,
  ⟨[16,14,13,12,12],0x4,0x80,3202⟩,
  ⟨[17,14,13,12,12],0x4,0x80,3202⟩,
  ⟨[18,14,13,12,12],0x4,0x80,3202⟩,
  ⟨[19,14,13,12,12],0x4,0x80,3202⟩,
  ⟨[15,13,12,12],0xc50087000a,0x12000440001000046,3189⟩,
  ⟨[15,15,13,12,12],0x4,0x80,3210⟩,
  ⟨[16,15,13,12,12],0x4,0x80,3210⟩,
  ⟨[17,15,13,12,12],0x4,0x340,3210⟩,
  ⟨[18,15,13,12,12],0x4,0x340,3210⟩,
  ⟨[16,13,12,12],0x1040086000a,0x940007000181001000048,3189⟩]
def gateData201 : Array RowGate := #[
  ⟨[16,16,13,12,12],0x4,0x80,3215⟩,
  ⟨[17,16,13,12,12],0x4,0x80,3215⟩,
  ⟨[18,16,13,12,12],0x4,0x340,3215⟩,
  ⟨[17,13,12,12],0xc30046000a,0x5800080401c00060c0080,3189⟩,
  ⟨[17,17,13,12,12],0x4,0x80,3219⟩,
  ⟨[18,17,13,12,12],0x4,0x340,3219⟩,
  ⟨[18,13,12,12],0x7,0x40,3189⟩,
  ⟨[19,13,12,12],0x7,0x40,3189⟩,
  ⟨[20,13,12,12],0x7,0x40,3189⟩,
  ⟨[21,13,12,12],0x6,0x40,3189⟩,
  ⟨[22,13,12,12],0x6,0x40,3189⟩,
  ⟨[23,13,12,12],0x6,0x40,3189⟩,
  ⟨[14,12,12],0x281024302060188010b00cd008f0012,0x1a4c000401a48000301a44100001a40368f000280000000009,3123⟩,
  ⟨[14,14,12,12],0xc200850048000a,0x1200044001d000080,3228⟩,
  ⟨[14,14,14,12,12],0x430005,0x38000080,3229⟩,
  ⟨[14,14,14,14,12,12],0x2,0x40,3230⟩]
def gateData202 : Array RowGate := #[
  ⟨[15,14,14,12,12],0x4,0x80,3229⟩,
  ⟨[16,14,14,12,12],0x4,0x80,3229⟩,
  ⟨[17,14,14,12,12],0x4,0x80,3229⟩,
  ⟨[18,14,14,12,12],0x4,0x80,3229⟩,
  ⟨[15,14,12,12],0x10100840047000a,0x200007000183011000080,3228⟩,
  ⟨[15,15,14,12,12],0x4,0x80,3236⟩,
  ⟨[16,15,14,12,12],0x4,0x80,3236⟩,
  ⟨[17,15,14,12,12],0x4,0x80,3236⟩,
  ⟨[18,15,14,12,12],0x4,0x80,3236⟩,
  ⟨[16,14,12,12],0x840046000a,0x2000070414c2011000080,3228⟩,
  ⟨[16,16,14,12,12],0x4,0x80,3241⟩,
  ⟨[17,16,14,12,12],0x4,0x80,3241⟩,
  ⟨[18,16,14,12,12],0x4,0x340,3241⟩,
  ⟨[17,14,12,12],0x8300460009,0x940012000080,3228⟩,
  ⟨[17,17,14,12,12],0x4,0x80,3245⟩,
  ⟨[18,14,12,12],0x7,0x40,3228⟩]
def gateData203 : Array RowGate := #[
  ⟨[19,14,12,12],0x7,0x40,3228⟩,
  ⟨[20,14,12,12],0x6,0x40,3228⟩,
  ⟨[21,14,12,12],0x6,0x40,3228⟩,
  ⟨[22,14,12,12],0x6,0x40,3228⟩,
  ⟨[23,14,12,12],0x6,0x40,3228⟩,
  ⟨[15,12,12],0x243020501c7014a010d008e0011,0x40001006960000c069511a5000000000cb00000000c,3123⟩,
  ⟨[15,15,12,12],0xc40046000a,0x12000180009080080,3253⟩,
  ⟨[15,15,15,12,12],0x4,0x80,3254⟩,
  ⟨[16,15,15,12,12],0x4,0x80,3254⟩,
  ⟨[17,15,15,12,12],0x4,0x80,3254⟩,
  ⟨[18,15,15,12,12],0x4,0x340,3254⟩,
  ⟨[16,15,12,12],0x10400860009,0x480006000245001000046,3253⟩,
  ⟨[16,16,15,12,12],0x4,0x80,3259⟩,
  ⟨[17,16,15,12,12],0x4,0x80,3259⟩,
  ⟨[17,15,12,12],0xc200450008,0x80001c0006040080,3253⟩,
  ⟨[17,17,15,12,12],0x3,0x80,3262⟩]
def gateData204 : Array RowGate := #[
  ⟨[18,15,12,12],0x7,0x40,3253⟩,
  ⟨[19,15,12,12],0x6,0x40,3253⟩,
  ⟨[20,15,12,12],0x6,0x40,3253⟩,
  ⟨[21,15,12,12],0x6,0x40,3253⟩,
  ⟨[22,15,12,12],0x6,0x40,3253⟩,
  ⟨[23,15,12,12],0x5,0x40,3253⟩,
  ⟨[16,12,12],0x20201c50187010a00cc008e0010,0x10069b01a68069901a608697000280000000008,3123⟩,
  ⟨[16,16,12,12],0x8300460009,0x480011000080,3270⟩,
  ⟨[16,16,16,12,12],0x4,0x80,3271⟩,
  ⟨[17,16,16,12,12],0x3,0x80,3271⟩,
  ⟨[17,16,12,12],0x8200450008,0x200006000040,3270⟩,
  ⟨[17,17,16,12,12],0x3,0x80,3274⟩,
  ⟨[18,16,12,12],0x6,0x40,3270⟩,
  ⟨[19,16,12,12],0x6,0x40,3270⟩,
  ⟨[20,16,12,12],0x6,0x40,3270⟩,
  ⟨[21,16,12,12],0x6,0x40,3270⟩]
def gateData205 : Array RowGate := #[
  ⟨[22,16,12,12],0x5,0x40,3270⟩,
  ⟨[17,12,12],0x143010500c70089004b000d,0x40001000040000c0000000000,3123⟩,
  ⟨[17,17,12,12],0x6,0x40,3281⟩,
  ⟨[18,17,12,12],0x6,0x40,3281⟩,
  ⟨[19,17,12,12],0x6,0x40,3281⟩,
  ⟨[20,17,12,12],0x6,0x40,3281⟩,
  ⟨[21,17,12,12],0x5,0x40,3281⟩,
  ⟨[22,17,12,12],0x5,0x40,3281⟩,
  ⟨[18,12,12],0x143010500c70089004b000d,0x401a74069c000280003000000,3123⟩,
  ⟨[18,18,12,12],0x6,0x40,3288⟩,
  ⟨[19,18,12,12],0x6,0x40,3288⟩,
  ⟨[20,18,12,12],0x5,0x40,3288⟩,
  ⟨[21,18,12,12],0x5,0x40,3288⟩,
  ⟨[22,18,12,12],0x5,0x40,3288⟩,
  ⟨[19,12,12],0x10400c60088004a000c,0x1000040000c0000000000,3123⟩,
  ⟨[19,19,12,12],0x5,0x40,3294⟩]
def gateData206 : Array RowGate := #[
  ⟨[20,19,12,12],0x5,0x40,3294⟩,
  ⟨[21,19,12,12],0x5,0x40,3294⟩,
  ⟨[20,12,12],0x10400c60088004a000c,0x100004000280000000000,3123⟩,
  ⟨[20,20,12,12],0x5,0x40,3298⟩,
  ⟨[21,20,12,12],0x5,0x40,3298⟩,
  ⟨[21,12,12],0x10400c60088004a000c,0x1a7c069e000280003000000,3123⟩,
  ⟨[21,21,12,12],0x5,0x40,3301⟩,
  ⟨[22,12,12],0x9,0x0,3123⟩,
  ⟨[23,12,12],0x9,0x0,3123⟩,
  ⟨[24,12,12],0x9,0x0,3123⟩,
  ⟨[25,12,12],0x9,0x0,3123⟩,
  ⟨[26,12,12],0x8,0x0,3123⟩,
  ⟨[27,12,12],0x8,0x0,3123⟩,
  ⟨[28,12,12],0x8,0x0,3123⟩,
  ⟨[13,12],0xec10e830000000000000000000000000000000000000e410e030d450cc600000000000000000000000000000c420c050bc70ac90a0c094e0000000000000000090108c30886084807cb074d060f04d10394000000000342030402c70289024b020e01d00192011400970019,0x1a00068000e00038000f0003816ae1003c000e0c03000260411400450002c000c0809846ad2011406ac29aacb03400040c6aa340d80036000c800410010406a92810406a83003000100804ca04731a9ce00c0004040133011cd6a64003000101804ce6a549a91300a0002800040001000040001006a301a8800000000cf00001a85400001a811,3122⟩,
  ⟨[13,13,12],0x20101c301860148010b00cd004f0012,0x1ad0000401acc06b201ac406b00000000032dabc0,3310⟩]
def gateData207 : Array RowGate := #[
  ⟨[13,13,13,12],0x10200c50088000b,0x7000181011000740001000048,3311⟩,
  ⟨[13,13,13,13,12],0x430006,0x38000080,3312⟩,
  ⟨[13,13,13,13,13,12],0x3,0x80,3313⟩,
  ⟨[14,13,13,13,13,12],0x3,0x80,3313⟩,
  ⟨[14,13,13,13,12],0x430005,0x38000080,3312⟩,
  ⟨[14,14,13,13,13,12],0x2,0x40,3316⟩,
  ⟨[15,13,13,13,12],0x5,0x80,3312⟩,
  ⟨[16,13,13,13,12],0x4,0x80,3312⟩,
  ⟨[17,13,13,13,12],0x4,0x80,3312⟩,
  ⟨[18,13,13,13,12],0x4,0x80,3312⟩,
  ⟨[19,13,13,13,12],0x4,0x80,3312⟩,
  ⟨[14,13,13,12],0xc200850048000a,0x1200044001d000080,3311⟩,
  ⟨[14,14,13,13,12],0x430005,0x38000080,3323⟩,
  ⟨[14,14,14,13,13,12],0x2,0x40,3324⟩,
  ⟨[15,14,13,13,12],0x4,0x80,3323⟩,
  ⟨[16,14,13,13,12],0x4,0x80,3323⟩]
def gateData208 : Array RowGate := #[
  ⟨[17,14,13,13,12],0x4,0x80,3323⟩,
  ⟨[18,14,13,13,12],0x4,0x80,3323⟩,
  ⟨[15,13,13,12],0x10100840047000a,0x200007000183011000080,3311⟩,
  ⟨[15,15,13,13,12],0x4,0x80,3330⟩,
  ⟨[16,15,13,13,12],0x4,0x80,3330⟩,
  ⟨[17,15,13,13,12],0x4,0x80,3330⟩,
  ⟨[18,15,13,13,12],0x4,0x80,3330⟩,
  ⟨[16,13,13,12],0x840046000a,0x2000070414c2011000080,3311⟩,
  ⟨[16,16,13,13,12],0x4,0x80,3335⟩,
  ⟨[17,16,13,13,12],0x4,0x80,3335⟩,
  ⟨[18,16,13,13,12],0x4,0x340,3335⟩,
  ⟨[17,13,13,12],0x8300460009,0x940012000080,3311⟩,
  ⟨[17,17,13,13,12],0x4,0x80,3339⟩,
  ⟨[18,13,13,12],0x7,0x40,3311⟩,
  ⟨[19,13,13,12],0x7,0x40,3311⟩,
  ⟨[20,13,13,12],0x6,0x40,3311⟩]
def gateData209 : Array RowGate := #[
  ⟨[21,13,13,12],0x6,0x40,3311⟩,
  ⟨[22,13,13,12],0x6,0x40,3311⟩,
  ⟨[23,13,13,12],0x6,0x40,3311⟩,
  ⟨[14,13,12],0x1c301850148010a008d004e0011,0x40001006b600010000001ad4400a000000,3310⟩,
  ⟨[14,14,13,12],0x10100c40087000a,0x1c0011000740001000042,3347⟩,
  ⟨[14,14,14,13,12],0x4,0x80,3348⟩,
  ⟨[15,14,14,13,12],0x4,0x80,3348⟩,
  ⟨[16,14,14,13,12],0x4,0x80,3348⟩,
  ⟨[17,14,14,13,12],0x4,0x80,3348⟩,
  ⟨[18,14,14,13,12],0x4,0x80,3348⟩,
  ⟨[15,14,13,12],0xc40046000a,0x12000180009080080,3347⟩,
  ⟨[15,15,14,13,12],0x4,0x80,3354⟩,
  ⟨[16,15,14,13,12],0x4,0x80,3354⟩,
  ⟨[17,15,14,13,12],0x4,0x80,3354⟩,
  ⟨[18,15,14,13,12],0x4,0x340,3354⟩,
  ⟨[16,14,13,12],0x10400860009,0x480006000245001000046,3347⟩]
def gateData210 : Array RowGate := #[
  ⟨[16,16,14,13,12],0x4,0x80,3359⟩,
  ⟨[17,16,14,13,12],0x4,0x80,3359⟩,
  ⟨[17,14,13,12],0xc200450008,0x80001c0006040080,3347⟩,
  ⟨[17,17,14,13,12],0x3,0x80,3362⟩,
  ⟨[18,14,13,12],0x7,0x40,3347⟩,
  ⟨[19,14,13,12],0x6,0x40,3347⟩,
  ⟨[20,14,13,12],0x6,0x40,3347⟩,
  ⟨[21,14,13,12],0x6,0x40,3347⟩,
  ⟨[22,14,13,12],0x6,0x40,3347⟩,
  ⟨[23,14,13,12],0x5,0x40,3347⟩,
  ⟨[15,13,12],0x20201c50147010a00cc008e0010,0x1aec06ba0000c06b909ae006b7000100000000004,3310⟩,
  ⟨[15,15,13,12],0x8400460009,0x7001581011000080,3370⟩,
  ⟨[15,15,15,13,12],0x4,0x80,3371⟩,
  ⟨[16,15,15,13,12],0x4,0x80,3371⟩,
  ⟨[17,15,15,13,12],0x4,0x80,3371⟩,
  ⟨[16,15,13,12],0x8300460009,0x480011000080,3370⟩]
def gateData211 : Array RowGate := #[
  ⟨[16,16,15,13,12],0x4,0x80,3375⟩,
  ⟨[17,16,15,13,12],0x3,0x80,3375⟩,
  ⟨[17,15,13,12],0x8200450008,0x200006000040,3370⟩,
  ⟨[17,17,15,13,12],0x3,0x80,3378⟩,
  ⟨[18,15,13,12],0x6,0x40,3370⟩,
  ⟨[19,15,13,12],0x6,0x40,3370⟩,
  ⟨[20,15,13,12],0x6,0x40,3370⟩,
  ⟨[21,15,13,12],0x6,0x40,3370⟩,
  ⟨[22,15,13,12],0x5,0x40,3370⟩,
  ⟨[16,13,12],0x20101c40186010900cc004c000f,0x1006bf01af8000401af466bc000000003180000,3310⟩,
  ⟨[16,16,13,12],0xc300450008,0x120001800090c0080,3385⟩,
  ⟨[16,16,16,13,12],0x3,0x40,3386⟩,
  ⟨[17,16,16,13,12],0x3,0x80,3386⟩,
  ⟨[17,16,13,12],0x6,0x40,3385⟩,
  ⟨[18,16,13,12],0x6,0x40,3385⟩,
  ⟨[19,16,13,12],0x6,0x40,3385⟩]
def gateData212 : Array RowGate := #[
  ⟨[20,16,13,12],0x6,0x40,3385⟩,
  ⟨[21,16,13,12],0x5,0x40,3385⟩,
  ⟨[22,16,13,12],0x5,0x40,3385⟩,
  ⟨[17,13,12],0x183014501070089004b000d,0x1b0806c101b0000030000c7003000000,3310⟩,
  ⟨[17,17,13,12],0x6,0x40,3395⟩,
  ⟨[18,17,13,12],0x6,0x40,3395⟩,
  ⟨[19,17,13,12],0x6,0x40,3395⟩,
  ⟨[20,17,13,12],0x5,0x40,3395⟩,
  ⟨[21,17,13,12],0x5,0x40,3395⟩,
  ⟨[22,17,13,12],0x5,0x40,3395⟩,
  ⟨[18,13,12],0x143010500c70089004b000d,0x6c501b1006c3000100005000000,3310⟩,
  ⟨[18,18,13,12],0x6,0x40,3402⟩,
  ⟨[19,18,13,12],0x5,0x40,3402⟩,
  ⟨[20,18,13,12],0x5,0x40,3402⟩,
  ⟨[21,18,13,12],0x5,0x40,3402⟩,
  ⟨[19,13,12],0x10400c60088004a000c,0x1b1c06c6000280003000000,3310⟩]
def gateData213 : Array RowGate := #[
  ⟨[19,19,13,12],0x5,0x40,3407⟩,
  ⟨[20,19,13,12],0x5,0x40,3407⟩,
  ⟨[21,19,13,12],0x5,0x40,3407⟩,
  ⟨[20,13,12],0x10400c60088004a000c,0x1b2406c8000100003000000,3310⟩,
  ⟨[20,20,13,12],0x5,0x40,3411⟩,
  ⟨[21,20,13,12],0x5,0x40,3411⟩,
  ⟨[21,13,12],0x9,0x0,3310⟩,
  ⟨[22,13,12],0x9,0x0,3310⟩,
  ⟨[23,13,12],0x9,0x0,3310⟩,
  ⟨[24,13,12],0x9,0x0,3310⟩,
  ⟨[25,13,12],0x8,0x0,3310⟩,
  ⟨[26,13,12],0x8,0x0,3310⟩,
  ⟨[27,13,12],0x8,0x0,3310⟩,
  ⟨[14,12],0xd4100000000000000000000000000000000000000000cc20c430c0400000000000000000000000000000bc10b840b460a48090b088d00000000000000000000084208050788070a068c060e0491035300000000030102c302860248020b01cd018f015200d400560017,0x1700050000f04050009608050000b00134004d00038000b0808446da1c038000b1008456d925b60a02c01b5cc026000d4003501b58704501b54904501b50b04501b4cd00b000303010240d8a6d23db45000b0003050102db4116cf4800c000a01b38000a01b34000401b3006cb01b2800034c00000004c0000,3122⟩,
  ⟨[14,14,12],0x1820145010700ca008c004e0010,0x1006de01b7406dc01b6c0004000000,3421⟩,
  ⟨[14,14,14,12],0x14100c40087000a,0x70001800090c0740001000048,3422⟩]
def gateData214 : Array RowGate := #[
  ⟨[14,14,14,14,12],0x4,0x80,3423⟩,
  ⟨[15,14,14,14,12],0x4,0x80,3423⟩,
  ⟨[16,14,14,14,12],0x4,0x80,3423⟩,
  ⟨[17,14,14,14,12],0x4,0x80,3423⟩,
  ⟨[18,14,14,14,12],0x4,0x80,3423⟩,
  ⟨[15,14,14,12],0x8400460009,0x7001581011000080,3422⟩,
  ⟨[15,15,14,14,12],0x4,0x80,3429⟩,
  ⟨[16,15,14,14,12],0x4,0x80,3429⟩,
  ⟨[17,15,14,14,12],0x4,0x80,3429⟩,
  ⟨[16,14,14,12],0x8300460009,0x480011000080,3422⟩,
  ⟨[16,16,14,14,12],0x4,0x80,3433⟩,
  ⟨[17,16,14,14,12],0x3,0x80,3433⟩,
  ⟨[17,14,14,12],0x8200450008,0x200006000040,3422⟩,
  ⟨[17,17,14,14,12],0x3,0x80,3436⟩,
  ⟨[18,14,14,12],0x6,0x40,3422⟩,
  ⟨[19,14,14,12],0x6,0x40,3422⟩]
def gateData215 : Array RowGate := #[
  ⟨[20,14,14,12],0x6,0x40,3422⟩,
  ⟨[21,14,14,12],0x6,0x40,3422⟩,
  ⟨[22,14,14,12],0x5,0x40,3422⟩,
  ⟨[15,14,12],0x20201c40146010900cc004d0010,0x1b9006e30001006e20db8406e000000000325b7c0,3421⟩,
  ⟨[15,15,14,12],0x8400460009,0x44001d000080,3443⟩,
  ⟨[15,15,15,14,12],0x4,0x80,3444⟩,
  ⟨[16,15,15,14,12],0x4,0x80,3444⟩,
  ⟨[17,15,15,14,12],0x3,0x40,3444⟩,
  ⟨[16,15,14,12],0xc300450008,0x120001800090c0040,3443⟩,
  ⟨[16,16,15,14,12],0x3,0x40,3448⟩,
  ⟨[17,16,15,14,12],0x3,0x80,3448⟩,
  ⟨[17,15,14,12],0x6,0x40,3443⟩,
  ⟨[18,15,14,12],0x6,0x40,3443⟩,
  ⟨[19,15,14,12],0x6,0x40,3443⟩,
  ⟨[20,15,14,12],0x6,0x40,3443⟩,
  ⟨[21,15,14,12],0x5,0x40,3443⟩]
def gateData216 : Array RowGate := #[
  ⟨[22,15,14,12],0x5,0x40,3443⟩,
  ⟨[16,14,12],0x1c101840146010900cb008c000f,0xce01ba006e701b9806e5000280000000006,3421⟩,
  ⟨[16,16,14,12],0xc200450008,0x7000180009080080,3457⟩,
  ⟨[16,16,16,14,12],0x3,0x80,3458⟩,
  ⟨[17,16,14,12],0x6,0x40,3457⟩,
  ⟨[18,16,14,12],0x6,0x40,3457⟩,
  ⟨[19,16,14,12],0x6,0x40,3457⟩,
  ⟨[20,16,14,12],0x5,0x40,3457⟩,
  ⟨[21,16,14,12],0x5,0x40,3457⟩,
  ⟨[22,16,14,12],0x5,0x40,3457⟩,
  ⟨[17,14,12],0x1830145010700c9004b000d,0x1bac06ea01ba400040000000031c0000,3421⟩,
  ⟨[17,17,14,12],0x6,0x40,3466⟩,
  ⟨[18,17,14,12],0x6,0x40,3466⟩,
  ⟨[19,17,14,12],0x5,0x40,3466⟩,
  ⟨[20,17,14,12],0x5,0x40,3466⟩,
  ⟨[21,17,14,12],0x5,0x40,3466⟩]
def gateData217 : Array RowGate := #[
  ⟨[18,14,12],0x10400c60088004a000c,0x1bb406ec000100005000000,3421⟩,
  ⟨[18,18,14,12],0x5,0x40,3472⟩,
  ⟨[19,18,14,12],0x5,0x40,3472⟩,
  ⟨[20,18,14,12],0x5,0x40,3472⟩,
  ⟨[21,18,14,12],0x5,0x40,3472⟩,
  ⟨[19,14,12],0x10400c60088004a000c,0x1bbc06ee000100005000000,3421⟩,
  ⟨[19,19,14,12],0x5,0x40,3477⟩,
  ⟨[20,19,14,12],0x5,0x40,3477⟩,
  ⟨[21,19,14,12],0x5,0x40,3477⟩,
  ⟨[20,14,12],0x10400c60088004a000c,0x1bc406f000010000a000000,3421⟩,
  ⟨[20,20,14,12],0x5,0x40,3481⟩,
  ⟨[21,14,12],0x9,0x0,3421⟩,
  ⟨[22,14,12],0x9,0x0,3421⟩,
  ⟨[23,14,12],0x9,0x0,3421⟩,
  ⟨[24,14,12],0x8,0x0,3421⟩,
  ⟨[25,14,12],0x8,0x0,3421⟩]
def gateData218 : Array RowGate := #[
  ⟨[26,14,12],0x8,0x0,3421⟩,
  ⟨[27,14,12],0x8,0x0,3421⟩,
  ⟨[15,12],0xd410cc3000000000000000000000000000000000c820c050b0709ca088c00000000000000000000084107c407070689060b058d050f03d200000000000003830345030802ca028d024f0191011300940016,0x1a00070001a08038000e01c10400f00038201f11c0c600f00038401f15c08870124050000f04038670029bfcb0210008400260c030002611bf8602f01bf4804d01bf0a04d01becc03701be8e00e0002c300c2404106f945be0000401bdc06f601bd406f40000000031dbccf00001bc8a00000000f000000002,3122⟩,
  ⟨[15,15,12],0x1840146010900cb008d000f,0x1c24070801c1c070601c140000000009,3490⟩,
  ⟨[15,15,15,12],0xc300860009,0x11000740002000048,3491⟩,
  ⟨[15,15,15,15,12],0x4,0x80,3492⟩,
  ⟨[16,15,15,15,12],0x3,0x40,3492⟩,
  ⟨[17,15,15,15,12],0x3,0x80,3492⟩,
  ⟨[16,15,15,12],0xc200450008,0x7000180009080080,3491⟩,
  ⟨[16,16,15,15,12],0x3,0x80,3496⟩,
  ⟨[17,15,15,12],0x6,0x40,3491⟩,
  ⟨[18,15,15,12],0x6,0x40,3491⟩,
  ⟨[19,15,15,12],0x6,0x40,3491⟩,
  ⟨[20,15,15,12],0x5,0x40,3491⟩,
  ⟨[21,15,15,12],0x5,0x40,3491⟩,
  ⟨[22,15,15,12],0x5,0x40,3491⟩]
def gateData219 : Array RowGate := #[
  ⟨[16,15,12],0x143010500c7008a004b000e,0x70d01c30070b01c28000a000000,3490⟩,
  ⟨[16,16,15,12],0xc100440007,0x7000180009040080,3504⟩,
  ⟨[16,16,16,15,12],0x3,0x80,3505⟩,
  ⟨[17,16,15,12],0x6,0x40,3504⟩,
  ⟨[18,16,15,12],0x6,0x40,3504⟩,
  ⟨[19,16,15,12],0x5,0x40,3504⟩,
  ⟨[20,16,15,12],0x5,0x40,3504⟩,
  ⟨[21,16,15,12],0x5,0x40,3504⟩,
  ⟨[17,15,12],0x1820144010600c8004a000c,0x1c40070f01c380004000000003180000,3490⟩,
  ⟨[17,17,15,12],0x6,0x40,3512⟩,
  ⟨[18,17,15,12],0x5,0x40,3512⟩,
  ⟨[19,17,15,12],0x5,0x40,3512⟩,
  ⟨[20,17,15,12],0x5,0x40,3512⟩,
  ⟨[21,17,15,12],0x5,0x40,3512⟩,
  ⟨[18,15,12],0x144010600c8004a000c,0x71201c440004000140003240000,3490⟩,
  ⟨[18,18,15,12],0x5,0x40,3518⟩]
def gateData220 : Array RowGate := #[
  ⟨[19,18,15,12],0x5,0x40,3518⟩,
  ⟨[20,18,15,12],0x5,0x40,3518⟩,
  ⟨[21,18,15,12],0x5,0x40,3518⟩,
  ⟨[19,15,12],0x10400c60088004a000c,0x1c50071300010000a000000,3490⟩,
  ⟨[19,19,15,12],0x5,0x40,3523⟩,
  ⟨[20,19,15,12],0x5,0x40,3523⟩,
  ⟨[20,15,12],0xc500870049000b,0x715000100005000000,3490⟩,
  ⟨[20,20,15,12],0x4,0x40,3526⟩,
  ⟨[21,15,12],0x9,0x0,3490⟩,
  ⟨[22,15,12],0x9,0x0,3490⟩,
  ⟨[23,15,12],0x8,0x0,3490⟩,
  ⟨[24,15,12],0x8,0x0,3490⟩,
  ⟨[25,15,12],0x8,0x0,3490⟩,
  ⟨[26,15,12],0x8,0x0,3490⟩,
  ⟨[27,15,12],0x7,0x0,3490⟩,
  ⟨[16,12],0xc82000000000000000000000000000000000c410bc40b050a0808cb000000000000000000000881080307460688060a058c044e031100000000000002c20285024701ca018c014e0110009200530015,0x1e0005c100f0003c07240c050000f080a040140003c402815c8c701a00050100f19c88972129c80001f00084200b00084371f1402c002111c78704c01c74904c01c70b00e0002c60211c030b71b3403c000e0802c800c35c69000300010000a0000007190c010071801c5c000001c58b000000000,3122⟩]
def gateData221 : Array RowGate := #[
  ⟨[16,16,12],0x1c2018501470109008b000e,0x72701c9807250033c000a0000ca000000004,3535⟩,
  ⟨[16,16,16,12],0x8100440007,0x180009000080,3536⟩,
  ⟨[16,16,16,16,12],0x3,0x80,3537⟩,
  ⟨[17,16,16,12],0x6,0x40,3536⟩,
  ⟨[18,16,16,12],0x5,0x40,3536⟩,
  ⟨[19,16,16,12],0x5,0x40,3536⟩,
  ⟨[20,16,16,12],0x5,0x40,3536⟩,
  ⟨[21,16,16,12],0x5,0x40,3536⟩,
  ⟨[17,16,12],0x10400c60088004a000c,0x1ca4072800010000a000000,3535⟩,
  ⟨[17,17,16,12],0x5,0x40,3544⟩,
  ⟨[18,17,16,12],0x5,0x40,3544⟩,
  ⟨[19,17,16,12],0x5,0x40,3544⟩,
  ⟨[20,17,16,12],0x5,0x40,3544⟩,
  ⟨[21,17,16,12],0x5,0x40,3544⟩,
  ⟨[18,16,12],0x10300c500870049000c,0x1cac072a000100003000000,3535⟩,
  ⟨[18,18,16,12],0x5,0x40,3550⟩]
def gateData222 : Array RowGate := #[
  ⟨[19,18,16,12],0x5,0x40,3550⟩,
  ⟨[20,18,16,12],0x5,0x80,3550⟩,
  ⟨[19,16,12],0x10300c500870049000b,0x1cb4072c00010000a000000,3535⟩,
  ⟨[19,19,16,12],0x5,0x40,3554⟩,
  ⟨[20,19,16,12],0x4,0x40,3554⟩,
  ⟨[20,16,12],0xc400860048000a,0x72e000100003000000,3535⟩,
  ⟨[20,20,16,12],0x4,0x40,3557⟩,
  ⟨[21,16,12],0x9,0x0,3535⟩,
  ⟨[22,16,12],0x8,0x0,3535⟩,
  ⟨[23,16,12],0x8,0x0,3535⟩,
  ⟨[24,16,12],0x8,0x0,3535⟩,
  ⟨[25,16,12],0x8,0x0,3535⟩,
  ⟨[26,16,12],0x7,0x0,3535⟩,
  ⟨[17,12],0xac10000000000000000000000000000000000000a8209c408c7078a0000000000000000000000000743070506470589050b048e02d100000000000002810244020601c9018b014d010f00d100520014,0x3000050001a00050273e0c068001410110573d18070001a08050673c21cec903701ce8000e0002c373918038001f0dce0804e01cdca03301cd8d0140003c100e1802cb73539cd0f7334000c000400028073200010073101cc0072f000000000040000,3122⟩,
  ⟨[17,17,12],0x183014501070089000c,0x1d00073f0001000000000c4000000005,3565⟩,
  ⟨[17,17,17,12],0x5,0x40,3566⟩]
def gateData223 : Array RowGate := #[
  ⟨[18,17,17,12],0x5,0x40,3566⟩,
  ⟨[19,17,17,12],0x5,0x40,3566⟩,
  ⟨[20,17,17,12],0x5,0x80,3566⟩,
  ⟨[18,17,12],0x143010500c70049000b,0x74301d0807410000000031c0000,3565⟩,
  ⟨[18,18,17,12],0x5,0x40,3571⟩,
  ⟨[19,18,17,12],0x5,0x40,3571⟩,
  ⟨[20,18,17,12],0x4,0x40,3571⟩,
  ⟨[19,17,12],0xc400860048000a,0x744000100005000000,3565⟩,
  ⟨[19,19,17,12],0x4,0x40,3575⟩,
  ⟨[20,19,17,12],0x4,0x40,3575⟩,
  ⟨[20,17,12],0x9,0x0,3565⟩,
  ⟨[21,17,12],0x8,0x0,3565⟩,
  ⟨[22,17,12],0x8,0x0,3565⟩,
  ⟨[23,17,12],0x8,0x0,3565⟩,
  ⟨[24,17,12],0x8,0x0,3565⟩,
  ⟨[25,17,12],0x7,0x0,3565⟩]
def gateData224 : Array RowGate := #[
  ⟨[26,17,12],0x7,0x0,3565⟩,
  ⟨[18,12],0x7c306c50648000000000000000000000000060205c4058604c8048a040d03500000000000000000030302c50288024a020c01ce019000d30016,0x1c0012c174d0805c001c0412c274c100fc074b1c0cc003300138000f000a0201f1c138004001d28c02301d24e7483c00c000a01d1c000401d180745000280000000005003480000000040013,3122⟩,
  ⟨[18,18,12],0xc400860049000c,0x74f01d38000a000140,3585⟩,
  ⟨[18,18,18,12],0x5,0x80,3586⟩,
  ⟨[19,18,18,12],0x4,0x40,3586⟩,
  ⟨[20,18,18,12],0x4,0x40,3586⟩,
  ⟨[19,18,12],0xc400860048000a,0x75101d400003000000,3585⟩,
  ⟨[19,19,18,12],0x4,0x40,3590⟩,
  ⟨[20,18,12],0x8,0x0,3585⟩,
  ⟨[21,18,12],0x8,0x0,3585⟩,
  ⟨[22,18,12],0x8,0x0,3585⟩,
  ⟨[23,18,12],0x8,0x0,3585⟩,
  ⟨[24,18,12],0x7,0x0,3585⟩,
  ⟨[25,18,12],0x7,0x0,3585⟩,
  ⟨[26,18,12],0x7,0x0,3585⟩,
  ⟨[19,12],0x8410744068700000000000000000000000006410603058504c70409038c02cf000000000000000002820244020701ca014c010f00d000920012,0x830007800170416c275a0c07800170dd64604400100000f000a040140003c202814050000f100a0603c01d60b02401d5cd7563800c00030002800040000007550dd50075301d480000000004,3122⟩]
def gateData225 : Array RowGate := #[
  ⟨[19,19,12],0xc400860048000a,0x75c01d6c0004000000,3599⟩,
  ⟨[19,19,19,12],0x4,0x40,3600⟩,
  ⟨[20,19,12],0x8,0x0,3599⟩,
  ⟨[21,19,12],0x8,0x0,3599⟩,
  ⟨[22,19,12],0x8,0x0,3599⟩,
  ⟨[23,19,12],0x7,0x0,3599⟩,
  ⟨[24,19,12],0x7,0x0,3599⟩,
  ⟨[25,19,12],0x7,0x0,3599⟩,
  ⟨[20,12],0x243020501c70189014b010d008f0011,0x30000c00030000c000a00014000000000a000000006,3122⟩,
  ⟨[20,20,12],0x8,0x0,3608⟩,
  ⟨[21,20,12],0x8,0x0,3608⟩,
  ⟨[22,20,12],0x7,0x0,3608⟩,
  ⟨[23,20,12],0x7,0x0,3608⟩,
  ⟨[24,20,12],0x7,0x0,3608⟩,
  ⟨[25,20,12],0x7,0x0,3608⟩,
  ⟨[21,12],0x20501c70189014b010d008f0011,0xc000300028000400014000000000c000000009,3122⟩]
def gateData226 : Array RowGate := #[
  ⟨[21,21,12],0x7,0x0,3615⟩,
  ⟨[22,21,12],0x7,0x0,3615⟩,
  ⟨[23,21,12],0x7,0x0,3615⟩,
  ⟨[24,21,12],0x7,0x0,3615⟩,
  ⟨[25,21,12],0x6,0x0,3615⟩,
  ⟨[22,12],0x20401c60188014a010c008e0010,0xc00000000c000300014000500004d00000000b,3122⟩,
  ⟨[22,22,12],0x7,0x0,3621⟩,
  ⟨[23,22,12],0x7,0x0,3621⟩,
  ⟨[24,22,12],0x6,0x0,3621⟩,
  ⟨[23,12],0x1850147010900cb008d000f,0x300014000000000c,3122⟩,
  ⟨[23,23,12],0x6,0x0,3625⟩,
  ⟨[24,23,12],0x6,0x0,3625⟩,
  ⟨[24,12],0x1850147010900cb008d000f,0x300014000500000e,3122⟩,
  ⟨[24,24,12],0x6,0x0,3628⟩,
  ⟨[25,12],0xc,0x0,3122⟩,
  ⟨[26,12],0xc,0x0,3122⟩]
def gateData227 : Array RowGate := #[
  ⟨[27,12],0xc,0x0,3122⟩,
  ⟨[28,12],0xb,0x0,3122⟩,
  ⟨[29,12],0xb,0x0,3122⟩,
  ⟨[30,12],0xb,0x0,3122⟩,
  ⟨[31,12],0xa,0x0,3122⟩,
  ⟨[32,12],0xa,0x0,3122⟩,
  ⟨[13],0x18831846000000000000000000000000000000000000180217c4178717490000000000000000000000000000170216c416861648160a15cc0000000000000000000015811543150514c7148a144b140d13cf000000000000000013821344130612c8128a124c120e11cf11910000000000001143110510c71089104c100e0f900ed20dd50d1700000cc20c850c470c090bcc0b8f0ad10a1309550897071a05db05840546050904cc044f03d1035302d60218015a011b009d001f,0x1e54079401e4c079201e44079001e3c078e01e34078c01e2c078a01e24078801e1c078601e1407840023c006d01e0c078201e04078001dfc00870021c002400090077e01df4077c01dec077a000b0002c01de4f02001de1077744080077649dd5377450080000c49dcd677201dc4077001dbc076e000f4003401db4f76c400d0076b45da9203401da53013500d000103804d600e0002c200c24041001361da1900e0002c400c2c041201369d9c076601d9407640000c07630c01407624001407614401400004c014000035d81700000000675f64000000001d79200001d751,0⟩,
  ⟨[13,13],0xd8200000000000000000000000000000000000000000d420cc40c4500000000000000000000000000000c020b440ac609c808ca080d0000000000000000000007c2078507470709068c054e04d10393000000000341030302c60288024a020d01d00152011400960019,0x68000e0003807a20c03c000e080d4000c0009817a10c03000101402c000c0409837a01c02c000c0c098479f240d000102de78c036000c8003200104004101e74b00c0004010132411cb79c34104079b4003000101404cd79a45e65200300028000400010000400010079800000079731e5800000000cf000000008,3638⟩,
  ⟨[13,13,13],0x1c201850148010a008d004f0011,0x401e9c07a601e94000001e9047a3000140,3639⟩,
  ⟨[13,13,13,13],0xc200850048000b,0x600074001d000080,3640⟩,
  ⟨[13,13,13,13,13],0x430006,0x38000080,3641⟩,
  ⟨[13,13,13,13,13,13],0x3,0x80,3642⟩,
  ⟨[14,13,13,13,13,13],0x2,0x40,3642⟩,
  ⟨[14,13,13,13,13],0x430005,0x38000080,3641⟩,
  ⟨[14,14,13,13,13,13],0x2,0x40,3645⟩,
  ⟨[15,13,13,13,13],0x4,0x80,3641⟩]
def gateData228 : Array RowGate := #[
  ⟨[16,13,13,13,13],0x4,0x80,3641⟩,
  ⟨[17,13,13,13,13],0x4,0x80,3641⟩,
  ⟨[18,13,13,13,13],0x4,0x80,3641⟩,
  ⟨[14,13,13,13],0x10100c40087000a,0x1c0011000740002000049,3640⟩,
  ⟨[14,14,13,13,13],0x4,0x80,3651⟩,
  ⟨[15,14,13,13,13],0x4,0x80,3651⟩,
  ⟨[16,14,13,13,13],0x4,0x80,3651⟩,
  ⟨[17,14,13,13,13],0x4,0x80,3651⟩,
  ⟨[18,14,13,13,13],0x4,0x80,3651⟩,
  ⟨[15,13,13,13],0x840046000a,0x480011000080,3640⟩,
  ⟨[15,15,13,13,13],0x4,0x80,3657⟩,
  ⟨[16,15,13,13,13],0x4,0x80,3657⟩,
  ⟨[17,15,13,13,13],0x4,0x80,3657⟩,
  ⟨[18,15,13,13,13],0x4,0x340,3657⟩,
  ⟨[16,13,13,13],0x8400460009,0x480011000080,3640⟩,
  ⟨[16,16,13,13,13],0x4,0x80,3662⟩]
def gateData229 : Array RowGate := #[
  ⟨[17,16,13,13,13],0x4,0x80,3662⟩,
  ⟨[17,13,13,13],0xc200450008,0x80001c0006040080,3640⟩,
  ⟨[17,17,13,13,13],0x3,0x80,3665⟩,
  ⟨[18,13,13,13],0x7,0x40,3640⟩,
  ⟨[19,13,13,13],0x6,0x40,3640⟩,
  ⟨[20,13,13,13],0x6,0x40,3640⟩,
  ⟨[21,13,13,13],0x6,0x40,3640⟩,
  ⟨[22,13,13,13],0x6,0x40,3640⟩,
  ⟨[23,13,13,13],0x5,0x40,3640⟩,
  ⟨[14,13,13],0x1820144010700ca008c004e0011,0x10000401ea807a901ea00004000140,3639⟩,
  ⟨[14,14,13,13],0xc100840047000a,0x700044001d000080,3673⟩,
  ⟨[14,14,14,13,13],0x4,0x80,3674⟩,
  ⟨[15,14,14,13,13],0x4,0x80,3674⟩,
  ⟨[16,14,14,13,13],0x4,0x80,3674⟩,
  ⟨[17,14,14,13,13],0x4,0x80,3674⟩,
  ⟨[18,14,14,13,13],0x4,0x80,3674⟩]
def gateData230 : Array RowGate := #[
  ⟨[15,14,13,13],0x8400460009,0x1c000605eac3011000080,3673⟩,
  ⟨[15,15,14,13,13],0x4,0x80,3680⟩,
  ⟨[16,15,14,13,13],0x4,0x80,3680⟩,
  ⟨[17,15,14,13,13],0x4,0x80,3680⟩,
  ⟨[16,14,13,13],0x8300460009,0x480011000080,3673⟩,
  ⟨[16,16,14,13,13],0x4,0x80,3684⟩,
  ⟨[17,16,14,13,13],0x3,0x80,3684⟩,
  ⟨[17,14,13,13],0x8200450008,0x200011000040,3673⟩,
  ⟨[17,17,14,13,13],0x3,0x80,3687⟩,
  ⟨[18,14,13,13],0x6,0x40,3673⟩,
  ⟨[19,14,13,13],0x6,0x40,3673⟩,
  ⟨[20,14,13,13],0x6,0x40,3673⟩,
  ⟨[21,14,13,13],0x6,0x40,3673⟩,
  ⟨[22,14,13,13],0x5,0x40,3673⟩,
  ⟨[15,13,13],0x1810144010700c9008c004d0010,0x1ec007af01eb807ad01eb00004000140,3639⟩,
  ⟨[15,15,13,13],0x8400460009,0x44001d000080,3694⟩]
def gateData231 : Array RowGate := #[
  ⟨[15,15,15,13,13],0x4,0x80,3695⟩,
  ⟨[16,15,15,13,13],0x4,0x80,3695⟩,
  ⟨[17,15,15,13,13],0x3,0x40,3695⟩,
  ⟨[16,15,13,13],0xc300450008,0x120001800090c0080,3694⟩,
  ⟨[16,16,15,13,13],0x3,0x40,3699⟩,
  ⟨[17,16,15,13,13],0x3,0x80,3699⟩,
  ⟨[17,15,13,13],0x6,0x40,3694⟩,
  ⟨[18,15,13,13],0x6,0x40,3694⟩,
  ⟨[19,15,13,13],0x6,0x40,3694⟩,
  ⟨[20,15,13,13],0x6,0x40,3694⟩,
  ⟨[21,15,13,13],0x5,0x40,3694⟩,
  ⟨[22,15,13,13],0x5,0x40,3694⟩,
  ⟨[16,13,13],0x1830145010900cb008d000f,0x1ed007b301ec807b1000100000000006,3639⟩,
  ⟨[16,16,13,13],0x8200450008,0x1c0011000080,3708⟩,
  ⟨[16,16,16,13,13],0x3,0x80,3709⟩,
  ⟨[17,16,13,13],0x6,0x40,3708⟩]
def gateData232 : Array RowGate := #[
  ⟨[18,16,13,13],0x6,0x40,3708⟩,
  ⟨[19,16,13,13],0x6,0x40,3708⟩,
  ⟨[20,16,13,13],0x5,0x40,3708⟩,
  ⟨[21,16,13,13],0x5,0x40,3708⟩,
  ⟨[22,16,13,13],0x5,0x40,3708⟩,
  ⟨[17,13,13],0x1830145010700c9004b000d,0x1edc07b601ed400040000000031c0000,3639⟩,
  ⟨[17,17,13,13],0x6,0x40,3717⟩,
  ⟨[18,17,13,13],0x6,0x40,3717⟩,
  ⟨[19,17,13,13],0x5,0x40,3717⟩,
  ⟨[20,17,13,13],0x5,0x40,3717⟩,
  ⟨[21,17,13,13],0x5,0x40,3717⟩,
  ⟨[18,13,13],0x10400c60088004a000c,0x1ee407b8000100005000000,3639⟩,
  ⟨[18,18,13,13],0x5,0x40,3723⟩,
  ⟨[19,18,13,13],0x5,0x40,3723⟩,
  ⟨[20,18,13,13],0x5,0x40,3723⟩,
  ⟨[21,18,13,13],0x5,0x40,3723⟩]
def gateData233 : Array RowGate := #[
  ⟨[19,13,13],0x10400c60088004a000c,0x1eec07ba000100005000000,3639⟩,
  ⟨[19,19,13,13],0x5,0x40,3728⟩,
  ⟨[20,19,13,13],0x5,0x40,3728⟩,
  ⟨[21,19,13,13],0x5,0x40,3728⟩,
  ⟨[20,13,13],0x10400c60088004a000c,0x1ef407bc00010000a000000,3639⟩,
  ⟨[20,20,13,13],0x5,0x40,3732⟩,
  ⟨[21,13,13],0x9,0x0,3639⟩,
  ⟨[22,13,13],0x9,0x0,3639⟩,
  ⟨[23,13,13],0x9,0x0,3639⟩,
  ⟨[24,13,13],0x8,0x0,3639⟩,
  ⟨[25,13,13],0x8,0x0,3639⟩,
  ⟨[26,13,13],0x8,0x0,3639⟩,
  ⟨[27,13,13],0x8,0x0,3639⟩,
  ⟨[14,13],0xc010b820b4300000000000000000000000000000b010a830a0509070809078c000000000000000000000741070406860609058b050d04900352000000000000030202c50288024a020c01cf0191011300950017,0x3c001400258101400084000b01f34200b01f30400e0002c10210df2c600e0002c302111f28802c01f24b026000d40026000d8503501f20804501f1ca04501f18c04501f14f00b00030401029f1107c34400c000401f0807c10001007c001efc07be0000d2000000012000000004,3638⟩,
  ⟨[14,14,13],0x20101c40186014900cc008d0010,0x1007d101f4007cf0000007ce080100000000006,3741⟩,
  ⟨[14,14,14,13],0xc400860009,0x11000740001000047,3742⟩]
def gateData234 : Array RowGate := #[
  ⟨[14,14,14,14,13],0x4,0x80,3743⟩,
  ⟨[15,14,14,14,13],0x4,0x80,3743⟩,
  ⟨[16,14,14,14,13],0x4,0x80,3743⟩,
  ⟨[17,14,14,14,13],0x4,0x80,3743⟩,
  ⟨[15,14,14,13],0x8400460009,0x44001d000080,3742⟩,
  ⟨[15,15,14,14,13],0x4,0x80,3748⟩,
  ⟨[16,15,14,14,13],0x4,0x80,3748⟩,
  ⟨[17,15,14,14,13],0x3,0x40,3748⟩,
  ⟨[16,14,14,13],0xc300450008,0x120001800090c0080,3742⟩,
  ⟨[16,16,14,14,13],0x3,0x40,3752⟩,
  ⟨[17,16,14,14,13],0x3,0x80,3752⟩,
  ⟨[17,14,14,13],0x6,0x40,3742⟩,
  ⟨[18,14,14,13],0x6,0x40,3742⟩,
  ⟨[19,14,14,13],0x6,0x40,3742⟩,
  ⟨[20,14,14,13],0x6,0x40,3742⟩,
  ⟨[21,14,14,13],0x5,0x40,3742⟩]
def gateData235 : Array RowGate := #[
  ⟨[22,14,14,13],0x5,0x40,3742⟩,
  ⟨[15,14,13],0x18301450108008b004d0010,0x1f5c07d601f54000001f5017d301f480,3741⟩,
  ⟨[15,15,14,13],0x8300460009,0x44001d000080,3761⟩,
  ⟨[15,15,15,14,13],0x4,0x80,3762⟩,
  ⟨[16,15,15,14,13],0x3,0x40,3762⟩,
  ⟨[17,15,15,14,13],0x3,0x80,3762⟩,
  ⟨[16,15,14,13],0x8200450008,0x480011000080,3761⟩,
  ⟨[16,16,15,14,13],0x3,0x80,3766⟩,
  ⟨[17,15,14,13],0x6,0x40,3761⟩,
  ⟨[18,15,14,13],0x6,0x40,3761⟩,
  ⟨[19,15,14,13],0x6,0x40,3761⟩,
  ⟨[20,15,14,13],0x5,0x40,3761⟩,
  ⟨[21,15,14,13],0x5,0x40,3761⟩,
  ⟨[22,15,14,13],0x5,0x40,3761⟩,
  ⟨[16,14,13],0x1830145010700ca008b000e,0x1f6c07da01f6407d8000280000000005,3741⟩,
  ⟨[16,16,14,13],0xc100440007,0x7000180009040080,3774⟩]
def gateData236 : Array RowGate := #[
  ⟨[16,16,16,14,13],0x3,0x80,3775⟩,
  ⟨[17,16,14,13],0x6,0x40,3774⟩,
  ⟨[18,16,14,13],0x6,0x40,3774⟩,
  ⟨[19,16,14,13],0x5,0x40,3774⟩,
  ⟨[20,16,14,13],0x5,0x40,3774⟩,
  ⟨[21,16,14,13],0x5,0x40,3774⟩,
  ⟨[17,14,13],0x1820144010600c8004a000c,0x1f7807dd01f700004000000003180000,3741⟩,
  ⟨[17,17,14,13],0x6,0x40,3782⟩,
  ⟨[18,17,14,13],0x5,0x40,3782⟩,
  ⟨[19,17,14,13],0x5,0x40,3782⟩,
  ⟨[20,17,14,13],0x5,0x40,3782⟩,
  ⟨[21,17,14,13],0x5,0x40,3782⟩,
  ⟨[18,14,13],0x144010600c8004a000c,0x7e001f7c0004000140003240000,3741⟩,
  ⟨[18,18,14,13],0x5,0x40,3788⟩,
  ⟨[19,18,14,13],0x5,0x40,3788⟩,
  ⟨[20,18,14,13],0x5,0x40,3788⟩]
def gateData237 : Array RowGate := #[
  ⟨[21,18,14,13],0x5,0x40,3788⟩,
  ⟨[19,14,13],0x10400c60088004a000c,0x401f8817e100010000a000000,3741⟩,
  ⟨[19,19,14,13],0x5,0x40,3793⟩,
  ⟨[20,19,14,13],0x5,0x40,3793⟩,
  ⟨[20,14,13],0xc500870049000b,0x7e3000100005000000,3741⟩,
  ⟨[20,20,14,13],0x4,0x40,3796⟩,
  ⟨[21,14,13],0x9,0x0,3741⟩,
  ⟨[22,14,13],0x9,0x0,3741⟩,
  ⟨[23,14,13],0x8,0x0,3741⟩,
  ⟨[24,14,13],0x8,0x0,3741⟩,
  ⟨[25,14,13],0x8,0x0,3741⟩,
  ⟨[26,14,13],0x8,0x0,3741⟩,
  ⟨[27,14,13],0x7,0x0,3741⟩,
  ⟨[15,13],0xb82000000000000000000000000000000000b020a8409c508c8084b00000000000000000000000007c30706064805ca050d048f0351000000000000030202c402870249020c01ce0191011300930015,0x1c00068100e0007c100e01fcc300f00038101f0c03c000e0c07c47f21c08007f12808400260803000260dfc0500c0009847ef1c13407ee2413407ed2dfb0c04d01face00e0002c200c20040f7ea4000c000401fa407e801f9c07e601f94000301f91000000000e000000001,3638⟩,
  ⟨[15,15,13],0x20301c50148010b008b000e,0x1fdc07f60001007f505fd000000000c7000000008,3805⟩,
  ⟨[15,15,15,13],0xc300450007,0x1100024002d100080,3806⟩]
def gateData238 : Array RowGate := #[
  ⟨[15,15,15,15,13],0x3,0x40,3807⟩,
  ⟨[16,15,15,15,13],0x3,0x40,3807⟩,
  ⟨[16,15,15,13],0xc100440007,0x7000180009040080,3806⟩,
  ⟨[16,16,15,15,13],0x3,0x80,3810⟩,
  ⟨[17,15,15,13],0x6,0x40,3806⟩,
  ⟨[18,15,15,13],0x6,0x40,3806⟩,
  ⟨[19,15,15,13],0x5,0x40,3806⟩,
  ⟨[20,15,15,13],0x5,0x40,3806⟩,
  ⟨[21,15,15,13],0x5,0x40,3806⟩,
  ⟨[16,15,13],0x1c2018401460109008b000e,0x7fb01fe807f901fe0000a0000ca00000000b,3805⟩,
  ⟨[16,16,15,13],0x8100440007,0x18001d000080,3817⟩,
  ⟨[16,16,16,15,13],0x3,0x80,3818⟩,
  ⟨[17,16,15,13],0x6,0x40,3817⟩,
  ⟨[18,16,15,13],0x5,0x40,3817⟩,
  ⟨[19,16,15,13],0x5,0x40,3817⟩,
  ⟨[20,16,15,13],0x5,0x40,3817⟩]
def gateData239 : Array RowGate := #[
  ⟨[21,16,15,13],0x5,0x40,3817⟩,
  ⟨[17,15,13],0x10400c60088004a000c,0x1ff407fc00010000a000000,3805⟩,
  ⟨[17,17,15,13],0x5,0x40,3825⟩,
  ⟨[18,17,15,13],0x5,0x40,3825⟩,
  ⟨[19,17,15,13],0x5,0x40,3825⟩,
  ⟨[20,17,15,13],0x5,0x40,3825⟩,
  ⟨[21,17,15,13],0x5,0x40,3825⟩,
  ⟨[18,15,13],0x143010500c70049000c,0x7ff01ff80004000140003200000,3805⟩,
  ⟨[18,18,15,13],0x5,0x40,3831⟩,
  ⟨[19,18,15,13],0x5,0x40,3831⟩,
  ⟨[20,18,15,13],0x5,0x80,3831⟩,
  ⟨[19,15,13],0x10300c500870049000b,0x2004080000010000a000000,3805⟩,
  ⟨[19,19,15,13],0x5,0x40,3835⟩,
  ⟨[20,19,15,13],0x4,0x40,3835⟩,
  ⟨[20,15,13],0xc400860048000a,0x802000100005000000,3805⟩,
  ⟨[20,20,15,13],0x4,0x40,3838⟩]
def gateData240 : Array RowGate := #[
  ⟨[21,15,13],0x9,0x0,3805⟩,
  ⟨[22,15,13],0x8,0x0,3805⟩,
  ⟨[23,15,13],0x8,0x0,3805⟩,
  ⟨[24,15,13],0x8,0x0,3805⟩,
  ⟨[25,15,13],0x8,0x0,3805⟩,
  ⟨[26,15,13],0x7,0x0,3805⟩,
  ⟨[16,13],0xa810000000000000000000000000000000000000a4209840887084900000000000000000000000007c207050647054904cb044e02d100000000000000000284024601c9018b014e00d0009100520014,0x5c000f00050000f040a030140003c30281203860230003000210402c00210a034400b00030480c18038000b04084480b20130080a280dc08093403c000e0402c700c32020f80740010000a0000c08061801008050000008042600c0000000000,3638⟩,
  ⟨[16,16,13],0x18401460108008a000c,0x204408100203c00050000c9000000003,3846⟩,
  ⟨[16,16,16,13],0x6,0x80,3847⟩,
  ⟨[17,16,16,13],0x5,0x40,3847⟩,
  ⟨[18,16,16,13],0x5,0x40,3847⟩,
  ⟨[19,16,16,13],0x5,0x40,3847⟩,
  ⟨[20,16,16,13],0x5,0x40,3847⟩,
  ⟨[21,16,16,13],0x5,0x40,3847⟩,
  ⟨[17,16,13],0x143010500c70089000c,0x8140204c0812000140000000005,3846⟩,
  ⟨[17,17,16,13],0x5,0x40,3854⟩]
def gateData241 : Array RowGate := #[
  ⟨[18,17,16,13],0x5,0x40,3854⟩,
  ⟨[19,17,16,13],0x5,0x40,3854⟩,
  ⟨[20,17,16,13],0x5,0x80,3854⟩,
  ⟨[18,16,13],0x143010500c70089000b,0x817020580815000140000000008,3846⟩,
  ⟨[18,18,16,13],0x5,0x40,3859⟩,
  ⟨[19,18,16,13],0x5,0x40,3859⟩,
  ⟨[20,18,16,13],0x4,0x40,3859⟩,
  ⟨[19,16,13],0xc400860048000a,0x819020600005000000,3846⟩,
  ⟨[19,19,16,13],0x4,0x40,3863⟩,
  ⟨[20,19,16,13],0x4,0x40,3863⟩,
  ⟨[20,16,13],0x9,0x0,3846⟩,
  ⟨[21,16,13],0x8,0x0,3846⟩,
  ⟨[22,16,13],0x8,0x0,3846⟩,
  ⟨[23,16,13],0x8,0x0,3846⟩,
  ⟨[24,16,13],0x8,0x0,3846⟩,
  ⟨[25,16,13],0x7,0x0,3846⟩]
def gateData242 : Array RowGate := #[
  ⟨[26,16,13],0x7,0x0,3846⟩,
  ⟨[17,13],0x743068505880000000000000000000000000542050404c6040803ca038d02d0000000000000000002830245020801cb018d011000d000930016,0x1a0005018220806800140c110401c000681014160847037000dc004c00038001f08084704c00130002002080e81f3c00c000a02078081d0207000000206ca00a02068000000000f,3638⟩,
  ⟨[17,17,13],0x143010500c70089000b,0x825020900823000280000000004,3873⟩,
  ⟨[17,17,17,13],0x5,0x40,3874⟩,
  ⟨[18,17,17,13],0x5,0x40,3874⟩,
  ⟨[19,17,17,13],0x5,0x40,3874⟩,
  ⟨[20,17,17,13],0x4,0x40,3874⟩,
  ⟨[18,17,13],0xc400860049000c,0x82702098000a000140,3873⟩,
  ⟨[18,18,17,13],0x5,0x80,3879⟩,
  ⟨[19,18,17,13],0x4,0x40,3879⟩,
  ⟨[20,18,17,13],0x4,0x40,3879⟩,
  ⟨[19,17,13],0xc400860048000a,0x829020a00003000000,3873⟩,
  ⟨[19,19,17,13],0x4,0x40,3883⟩,
  ⟨[20,17,13],0x8,0x0,3873⟩,
  ⟨[21,17,13],0x8,0x0,3873⟩,
  ⟨[22,17,13],0x8,0x0,3873⟩]
def gateData243 : Array RowGate := #[
  ⟨[23,17,13],0x8,0x0,3873⟩,
  ⟨[24,17,13],0x7,0x0,3873⟩,
  ⟨[25,17,13],0x7,0x0,3873⟩,
  ⟨[26,17,13],0x7,0x0,3873⟩,
  ⟨[18,13],0x78106c4060700000000000000000000000005c105830545048703c9038c02cf000000000000000002820244020701c9018c014f011000520012,0x12c001c0012c182f0c05c001c0a0b86028000cc00330003c00280407c600f00038501f1c1380023020b4d82c3800c000300028000400010082b020a80000000004003440000,3638⟩,
  ⟨[18,18,13],0xc400860048000a,0x831020c0000a000000,3892⟩,
  ⟨[18,18,18,13],0x4,0x40,3893⟩,
  ⟨[19,18,18,13],0x4,0x40,3893⟩,
  ⟨[19,18,13],0xc400860048000a,0x833020c80004000000,3892⟩,
  ⟨[19,19,18,13],0x4,0x40,3896⟩,
  ⟨[20,18,13],0x8,0x0,3892⟩,
  ⟨[21,18,13],0x8,0x0,3892⟩,
  ⟨[22,18,13],0x8,0x0,3892⟩,
  ⟨[23,18,13],0x7,0x0,3892⟩,
  ⟨[24,18,13],0x7,0x0,3892⟩,
  ⟨[25,18,13],0x7,0x0,3892⟩]
def gateData244 : Array RowGate := #[
  ⟨[19,13],0x74306860000000000000000000000000000064205c404c703c9038b02ce0000000000000000028202440207018a014c010e00d000910012,0x170016c183f0807800170a0f850440003c00280c050000f040a0483d18050000f0c0a0583c2017c0024020ecc83a3400c0003020e40000020e06837020d80835020d00000000003,3638⟩,
  ⟨[19,19,13],0xc400860048000a,0x842021040840000000,3904⟩,
  ⟨[19,19,19,13],0x4,0x40,3905⟩,
  ⟨[20,19,13],0x8,0x0,3904⟩,
  ⟨[21,19,13],0x8,0x0,3904⟩,
  ⟨[22,19,13],0x7,0x0,3904⟩,
  ⟨[23,19,13],0x7,0x0,3904⟩,
  ⟨[24,19,13],0x7,0x0,3904⟩,
  ⟨[25,19,13],0x7,0x0,3904⟩,
  ⟨[20,13],0x2820245020701c9018b010d008f0011,0xc000300000000300010000500000c000000009000000005,3638⟩,
  ⟨[20,20,13],0x8,0x0,3913⟩,
  ⟨[21,20,13],0x7,0x0,3913⟩,
  ⟨[22,20,13],0x7,0x0,3913⟩,
  ⟨[23,20,13],0x7,0x0,3913⟩,
  ⟨[24,20,13],0x7,0x0,3913⟩,
  ⟨[25,20,13],0x6,0x0,3913⟩]
def gateData245 : Array RowGate := #[
  ⟨[21,13],0x20401c60188014a010c008e0010,0xc00000000c000300014000000000b000000008,3638⟩,
  ⟨[21,21,13],0x7,0x0,3920⟩,
  ⟨[22,21,13],0x7,0x0,3920⟩,
  ⟨[23,21,13],0x7,0x0,3920⟩,
  ⟨[24,21,13],0x6,0x0,3920⟩,
  ⟨[22,13],0x20401c60188014a010c008e0010,0xc00000000c000300028000100000d00000000a,3638⟩,
  ⟨[22,22,13],0x7,0x0,3925⟩,
  ⟨[23,22,13],0x6,0x0,3925⟩,
  ⟨[24,22,13],0x6,0x0,3925⟩,
  ⟨[23,13],0x1850147010900cb008d000f,0x30000c000300014000000000b,3638⟩,
  ⟨[23,23,13],0x6,0x0,3929⟩,
  ⟨[24,23,13],0x6,0x0,3929⟩,
  ⟨[24,13],0xc,0x0,3638⟩,
  ⟨[25,13],0xc,0x0,3638⟩,
  ⟨[26,13],0xc,0x0,3638⟩,
  ⟨[27,13],0xb,0x0,3638⟩]
def gateData246 : Array RowGate := #[
  ⟨[28,13],0xb,0x0,3638⟩,
  ⟨[29,13],0xb,0x0,3638⟩,
  ⟨[30,13],0xa,0x0,3638⟩,
  ⟨[31,13],0xa,0x0,3638⟩,
  ⟨[14],0x180400000000000000000000000000000000000017c1178317461708000000000000000000000000000016c116831645160715c9158b0000000000000000000000001542150414c61488144a140c13ce000000000000000013811343130512c71289124b120d11ce11900000000000001142110410c61088104a100c0f8e0ed10e130d1500000cc20c840c460c080bca0b8e0b100a52095508d60799061b05c305850548050b04ce045003d30355029701d9011b009c001e,0x880021fc10d10825c387e021f4087c021ec087a021e40878021dc0876021d40874021cc0872021c40870021bc086e021b4086c021ac086a021a40868001cc0073000fc08670219808650219000840034000230218cd02302188f8614008c08604617d202402179285d4e171485b021680859021600063000d000340215cf02c021590855440b008544a14d3852500b000104c080008538030f01056145800f00038300b2803110105e141a84f02138084d02130084b00014084a2001408494401408484c01400004611d400500000b8465800000001a115a0000211170000210d5,0⟩,
  ⟨[14,14],0xbc10b82000000000000000000000000000000000b410b030a85098808ca000000000000000000000000088208050747064a054c03cf0351000000000000030102c302860249020b018e0150011300950017,0x9600050000b0002c000b00084200e0002c20210e230700e0002c488b240980026000d8400c0004010361403000100c0d8688a240300010140d878892c02c000c04040703622220d887380d008864000c00030001008850221000000220c38820220400000000d200000000b,3940⟩,
  ⟨[14,14,14],0x142010500c8008b004d0010,0x8920224408900223c088e022340,3941⟩,
  ⟨[14,14,14,14],0x8300460009,0x44001d000080,3942⟩,
  ⟨[14,14,14,14,14],0x4,0x80,3943⟩,
  ⟨[15,14,14,14,14],0x4,0x80,3943⟩,
  ⟨[16,14,14,14,14],0x4,0x80,3943⟩,
  ⟨[17,14,14,14,14],0x3,0x80,3943⟩,
  ⟨[15,14,14,14],0x8300460009,0x44001d000080,3942⟩,
  ⟨[15,15,14,14,14],0x4,0x80,3948⟩,
  ⟨[16,15,14,14,14],0x3,0x40,3948⟩,
  ⟨[17,15,14,14,14],0x3,0x80,3948⟩]
def gateData247 : Array RowGate := #[
  ⟨[16,14,14,14],0x8200450008,0x480011000080,3942⟩,
  ⟨[16,16,14,14,14],0x3,0x80,3952⟩,
  ⟨[17,14,14,14],0x6,0x40,3942⟩,
  ⟨[18,14,14,14],0x6,0x80,3942⟩,
  ⟨[19,14,14,14],0x6,0x80,3942⟩,
  ⟨[20,14,14,14],0x5,0x40,3942⟩,
  ⟨[21,14,14,14],0x5,0x40,3942⟩,
  ⟨[22,14,14,14],0x5,0x40,3942⟩,
  ⟨[15,14,14],0x142010500c7008a004c000e,0x897022580895022500893000140,3941⟩,
  ⟨[15,15,14,14],0x8200450008,0x44001d000080,3960⟩,
  ⟨[15,15,15,14,14],0x3,0x80,3961⟩,
  ⟨[16,15,15,14,14],0x3,0x80,3961⟩,
  ⟨[16,15,14,14],0xc100440007,0x7000180009040080,3960⟩,
  ⟨[16,16,15,14,14],0x3,0x80,3964⟩,
  ⟨[17,15,14,14],0x6,0x40,3960⟩,
  ⟨[18,15,14,14],0x6,0x80,3960⟩]
def gateData248 : Array RowGate := #[
  ⟨[19,15,14,14],0x5,0x40,3960⟩,
  ⟨[20,15,14,14],0x5,0x40,3960⟩,
  ⟨[21,15,14,14],0x5,0x40,3960⟩,
  ⟨[16,14,14],0x10400c60089004b000e,0x22680899022600004000140,3941⟩,
  ⟨[16,16,14,14],0x8100440007,0x18001d000080,3971⟩,
  ⟨[16,16,16,14,14],0x3,0x80,3972⟩,
  ⟨[17,16,14,14],0x6,0x80,3971⟩,
  ⟨[18,16,14,14],0x5,0x40,3971⟩,
  ⟨[19,16,14,14],0x5,0x40,3971⟩,
  ⟨[20,16,14,14],0x5,0x40,3971⟩,
  ⟨[21,16,14,14],0x5,0x40,3971⟩,
  ⟨[17,14,14],0x10400c60088004a000c,0x2274089c0226c000a000140,3941⟩,
  ⟨[17,17,14,14],0x5,0x40,3979⟩,
  ⟨[18,17,14,14],0x5,0x40,3979⟩,
  ⟨[19,17,14,14],0x5,0x40,3979⟩,
  ⟨[20,17,14,14],0x5,0x40,3979⟩]
def gateData249 : Array RowGate := #[
  ⟨[21,17,14,14],0x5,0x40,3979⟩,
  ⟨[18,14,14],0x10300c500870049000c,0x2280089f02278000a000140,3941⟩,
  ⟨[18,18,14,14],0x5,0x40,3985⟩,
  ⟨[19,18,14,14],0x5,0x40,3985⟩,
  ⟨[20,18,14,14],0x5,0x80,3985⟩,
  ⟨[19,14,14],0x10300c500870049000b,0x228c08a202284000a000000,3941⟩,
  ⟨[19,19,14,14],0x5,0x40,3989⟩,
  ⟨[20,19,14,14],0x4,0x40,3989⟩,
  ⟨[20,14,14],0xc400860048000a,0x8a5022900005000000,3941⟩,
  ⟨[20,20,14,14],0x4,0x40,3992⟩,
  ⟨[21,14,14],0x9,0x0,3941⟩,
  ⟨[22,14,14],0x8,0x0,3941⟩,
  ⟨[23,14,14],0x8,0x0,3941⟩,
  ⟨[24,14,14],0x8,0x0,3941⟩,
  ⟨[25,14,14],0x8,0x0,3941⟩,
  ⟨[26,14,14],0x7,0x0,3941⟩]
def gateData250 : Array RowGate := #[
  ⟨[15,14],0xb410000000000000000000000000000000000000b020a8409c609090000000000000000000000000882080407860689058b044e02d1000000000000000002830246020801cb018d0150011100930016,0x1a00038000e0007c200f00038201f0c03c000e122b8802100098100c00098200c00098300b000301026122b4800b000303026162b0a00b0003050261a2acc8aa34038000b0403070103a2a4f8a84000c00040001008a70001008a60001000000000ce00000000f,3940⟩,
  ⟨[15,15,14],0x14401060089004b000e,0x8b1022c00000022bc200a000140,4000⟩,
  ⟨[15,15,15,14],0xc100440007,0x600024002d0c0080,4001⟩,
  ⟨[15,15,15,15,14],0x3,0x80,4002⟩,
  ⟨[16,15,15,15,14],0x3,0x80,4002⟩,
  ⟨[16,15,15,14],0x8100440007,0x18001d000080,4001⟩,
  ⟨[16,16,15,15,14],0x3,0x80,4005⟩,
  ⟨[17,15,15,14],0x6,0x80,4001⟩,
  ⟨[18,15,15,14],0x5,0x40,4001⟩,
  ⟨[19,15,15,14],0x5,0x40,4001⟩,
  ⟨[20,15,15,14],0x5,0x40,4001⟩,
  ⟨[21,15,15,14],0x5,0x40,4001⟩,
  ⟨[16,15,14],0x143010500c7008a000d,0x8b4022cc08b200028000000000a,4000⟩,
  ⟨[16,16,15,14],0x6,0x80,4012⟩,
  ⟨[17,16,15,14],0x5,0x40,4012⟩,
  ⟨[18,16,15,14],0x5,0x40,4012⟩]
def gateData251 : Array RowGate := #[
  ⟨[19,16,15,14],0x5,0x80,4012⟩,
  ⟨[20,16,15,14],0x5,0x80,4012⟩,
  ⟨[21,16,15,14],0x5,0x80,4012⟩,
  ⟨[17,15,14],0x10300c500870049000c,0x22dc08b6022d40005000140,4000⟩,
  ⟨[17,17,15,14],0x5,0x40,4019⟩,
  ⟨[18,17,15,14],0x5,0x40,4019⟩,
  ⟨[19,17,15,14],0x5,0x40,4019⟩,
  ⟨[20,17,15,14],0x5,0x80,4019⟩,
  ⟨[18,15,14],0xc500870049000c,0x8b9022e00005000140,4000⟩,
  ⟨[18,18,15,14],0x5,0x80,4024⟩,
  ⟨[19,18,15,14],0x5,0x80,4024⟩,
  ⟨[20,18,15,14],0x4,0x40,4024⟩,
  ⟨[19,15,14],0xc400860048000a,0x8bb022e80005000000,4000⟩,
  ⟨[19,19,15,14],0x4,0x40,4028⟩,
  ⟨[20,19,15,14],0x4,0x40,4028⟩,
  ⟨[20,15,14],0x9,0x0,4000⟩]
def gateData252 : Array RowGate := #[
  ⟨[21,15,14],0x8,0x0,4000⟩,
  ⟨[22,15,14],0x8,0x0,4000⟩,
  ⟨[23,15,14],0x8,0x0,4000⟩,
  ⟨[24,15,14],0x8,0x0,4000⟩,
  ⟨[25,15,14],0x7,0x0,4000⟩,
  ⟨[26,15,14],0x7,0x0,4000⟩,
  ⟨[16,14],0x94108c30805074800000000000000000000000007010683060505c804ca038d0310000000000000000002c202850248020a01cd014f011000930016,0xf0003c002808050000f080a030140003c48c21c084000b00084100b00030304d00038000b08084402624038000b1003090262a304c02c02300f0030001008bf022f808bd0000008bc1001000000000d1000000012,3940⟩,
  ⟨[16,16,14],0x143010500c70089000c,0x8c50231008c3000140000000009,4038⟩,
  ⟨[16,16,16,14],0x5,0x40,4039⟩,
  ⟨[17,16,16,14],0x5,0x40,4039⟩,
  ⟨[18,16,16,14],0x5,0x40,4039⟩,
  ⟨[19,16,16,14],0x5,0x40,4039⟩,
  ⟨[20,16,16,14],0x5,0x80,4039⟩,
  ⟨[17,16,14],0x10300c500870049000b,0x232008c702318000a000140,4038⟩,
  ⟨[17,17,16,14],0x5,0x40,4045⟩,
  ⟨[18,17,16,14],0x5,0x40,4045⟩]
def gateData253 : Array RowGate := #[
  ⟨[19,17,16,14],0x5,0x40,4045⟩,
  ⟨[20,17,16,14],0x4,0x40,4045⟩,
  ⟨[18,16,14],0xc400860049000c,0x8ca02324000a000140,4038⟩,
  ⟨[18,18,16,14],0x5,0x80,4050⟩,
  ⟨[19,18,16,14],0x4,0x40,4050⟩,
  ⟨[20,18,16,14],0x4,0x40,4050⟩,
  ⟨[19,16,14],0xc400860048000a,0x8cc0232c000a000000,4038⟩,
  ⟨[19,19,16,14],0x4,0x40,4054⟩,
  ⟨[20,16,14],0x8,0x0,4038⟩,
  ⟨[21,16,14],0x8,0x0,4038⟩,
  ⟨[22,16,14],0x8,0x0,4038⟩,
  ⟨[23,16,14],0x8,0x0,4038⟩,
  ⟨[24,16,14],0x7,0x0,4038⟩,
  ⟨[25,16,14],0x7,0x0,4038⟩,
  ⟨[26,16,14],0x7,0x0,4038⟩,
  ⟨[17,14],0x88107c40707000000000000000000000000000006c206440587048a034c02cf000000000000000002820244020601c9018c010f00d000920015,0x50001a0005020440c068001412354600b00038000b04038001f04084600e0002c50211e350900f00038200b1c08488d32c08008d23800c00030001008d10234000000233c88ce02334000000000e,3940⟩]
def gateData254 : Array RowGate := #[
  ⟨[17,17,14],0xc400860049000c,0x8d7023580004000140,4063⟩,
  ⟨[17,17,17,14],0x5,0x80,4064⟩,
  ⟨[18,17,17,14],0x5,0x80,4064⟩,
  ⟨[19,17,17,14],0x4,0x40,4064⟩,
  ⟨[20,17,17,14],0x4,0x40,4064⟩,
  ⟨[18,17,14],0xc400860048000a,0x8d902360000a000000,4063⟩,
  ⟨[18,18,17,14],0x4,0x40,4069⟩,
  ⟨[19,18,17,14],0x4,0x40,4069⟩,
  ⟨[19,17,14],0xc400860048000a,0x8db023680004000000,4063⟩,
  ⟨[19,19,17,14],0x4,0x40,4072⟩,
  ⟨[20,17,14],0x8,0x0,4063⟩,
  ⟨[21,17,14],0x8,0x0,4063⟩,
  ⟨[22,17,14],0x8,0x0,4063⟩,
  ⟨[23,17,14],0x7,0x0,4063⟩,
  ⟨[24,17,14],0x7,0x0,4063⟩,
  ⟨[25,17,14],0x7,0x0,4063⟩]
def gateData255 : Array RowGate := #[
  ⟨[18,14],0x842078500000000000000000000000000000741070306860589040c034f0000000000000000030102c302860248020b01ce015000910014,0x4b0005c001c0638c400e0003800280007c500f00038401f1a38880140003c100e1807c78e12a380b0230237cd8de3800c00030001000040001008dd0000008dc2000000000c00d0000000011,3940⟩,
  ⟨[18,18,14],0xc400860048000a,0x8e502390000a000140,4080⟩,
  ⟨[18,18,18,14],0x4,0x40,4081⟩,
  ⟨[19,18,18,14],0x4,0x40,4081⟩,
  ⟨[19,18,14],0xc100850047000a,0xd2023980005000140,4080⟩,
  ⟨[19,19,18,14],0x4,0x80,4084⟩,
  ⟨[20,18,14],0x8,0x0,4080⟩,
  ⟨[21,18,14],0x8,0x0,4080⟩,
  ⟨[22,18,14],0x7,0x0,4080⟩,
  ⟨[23,18,14],0x7,0x0,4080⟩,
  ⟨[24,18,14],0x7,0x0,4080⟩,
  ⟨[25,18,14],0x7,0x0,4080⟩,
  ⟨[19,14],0x2820245020701c9018b010d008f0011,0xc00030001000040001000000000cb000000005000000002,3940⟩,
  ⟨[19,19,14],0x8,0x0,4092⟩,
  ⟨[20,19,14],0x8,0x0,4092⟩,
  ⟨[21,19,14],0x7,0x0,4092⟩]
def gateData256 : Array RowGate := #[
  ⟨[22,19,14],0x7,0x0,4092⟩,
  ⟨[23,19,14],0x7,0x0,4092⟩,
  ⟨[24,19,14],0x7,0x0,4092⟩,
  ⟨[25,19,14],0x6,0x0,4092⟩,
  ⟨[20,14],0x1840146010800ca008c004e0010,0xc00000000c0003000000000000000,3940⟩,
  ⟨[20,20,14],0x7,0x0,4100⟩,
  ⟨[21,20,14],0x7,0x0,4100⟩,
  ⟨[22,20,14],0x7,0x0,4100⟩,
  ⟨[23,20,14],0x7,0x0,4100⟩,
  ⟨[24,20,14],0x6,0x0,4100⟩,
  ⟨[21,14],0x20401c60188014a010c008e0010,0xc000300010000300028000000000a000000007,3940⟩,
  ⟨[21,21,14],0x7,0x0,4106⟩,
  ⟨[22,21,14],0x7,0x0,4106⟩,
  ⟨[23,21,14],0x6,0x0,4106⟩,
  ⟨[24,21,14],0x6,0x0,4106⟩,
  ⟨[22,14],0x145010700c9008b004d000f,0xc0003000000000000000,3940⟩]
def gateData257 : Array RowGate := #[
  ⟨[22,22,14],0x6,0x0,4111⟩,
  ⟨[23,22,14],0x6,0x0,4111⟩,
  ⟨[24,22,14],0x6,0x0,4111⟩,
  ⟨[23,14],0x1850147010900cb008d000f,0xc00030000c000300004000000000a,3940⟩,
  ⟨[23,23,14],0x6,0x0,4115⟩,
  ⟨[24,14],0xc,0x0,3940⟩,
  ⟨[25,14],0xc,0x0,3940⟩,
  ⟨[26,14],0xb,0x0,3940⟩,
  ⟨[27,14],0xb,0x0,3940⟩,
  ⟨[28,14],0xb,0x0,3940⟩,
  ⟨[29,14],0xa,0x0,3940⟩,
  ⟨[30,14],0xa,0x0,3940⟩,
  ⟨[31,14],0xa,0x0,3940⟩,
  ⟨[15],0x15c400000000000000000000000000000000000000001542150514c6000000000000000000000000000000001442140413c61388134a000000000000000000000000130112c312851247120911cb118c000000000000000000001142110410c61088104a100c0fcd0f8f0000000000000f410f030ec50e870e490e0b0dcd0d4f0cd10c1300000bc10b830b450b070ac90a8d0a0f09510893079506d705da05820544050704ca048d044f03d20354025601d8015a009c001d,0x248c09220648429200e47c091e06474091c0246c091a0646409180245c09160245409140244c09120244409100243c090e02434090c0242c090a02424006d0034c09080241c09060241400d00021c0904000900903380900902400c409014640128ff023f808fd023f008fb023e8002c023e4e020023e0f8f74008008f6463d52020023d128f34e3c9402300215200c4c08c000b3c03158f16424008f0023bc08ee023b400050001408ec3c01408eb3800008ea223a54000540140000400000000280000000163a180000239d7,0⟩,
  ⟨[15,15],0x903084507c700000000000000000000000007810703068505c804ca038d0310000000000000000002c202850247020a01cc018f011100930016,0xe0007c100f00038101f0803c000e0c098000c00098100c00098200c00098392d1c02c000c08098492c2402c000c10098592b2e4a8c034024a4f003000100004024a0092702498000002494d00002490d00000000e,4125⟩,
  ⟨[15,15,15],0x14301050089004b000d,0x931024c0092f024b86004000140,4126⟩]
def gateData258 : Array RowGate := #[
  ⟨[15,15,15,15],0x8100440007,0x18001d000080,4127⟩,
  ⟨[15,15,15,15,15],0x3,0x80,4128⟩,
  ⟨[16,15,15,15,15],0x3,0x80,4128⟩,
  ⟨[16,15,15,15],0x6,0x80,4127⟩,
  ⟨[17,15,15,15],0x5,0x40,4127⟩,
  ⟨[18,15,15,15],0x5,0x40,4127⟩,
  ⟨[19,15,15,15],0x5,0x80,4127⟩,
  ⟨[20,15,15,15],0x5,0x80,4127⟩,
  ⟨[21,15,15,15],0x5,0x80,4127⟩,
  ⟨[16,15,15],0x143010500c70089000c,0x934024cc0932000140000000009,4126⟩,
  ⟨[16,16,15,15],0x5,0x40,4137⟩,
  ⟨[17,16,15,15],0x5,0x40,4137⟩,
  ⟨[18,16,15,15],0x5,0x40,4137⟩,
  ⟨[19,16,15,15],0x5,0x40,4137⟩,
  ⟨[20,16,15,15],0x5,0x80,4137⟩,
  ⟨[17,15,15],0x10500c70089000c,0x24d8093500028000500000b,4126⟩]
def gateData259 : Array RowGate := #[
  ⟨[17,17,15,15],0x5,0x80,4143⟩,
  ⟨[18,17,15,15],0x5,0x80,4143⟩,
  ⟨[19,17,15,15],0x5,0x80,4143⟩,
  ⟨[20,17,15,15],0x4,0x40,4143⟩,
  ⟨[18,15,15],0xc400860049000c,0x938024dc000a000140,4126⟩,
  ⟨[18,18,15,15],0x5,0x80,4148⟩,
  ⟨[19,18,15,15],0x4,0x40,4148⟩,
  ⟨[20,18,15,15],0x4,0x40,4148⟩,
  ⟨[19,15,15],0xc400860048000a,0x93a024e4000a000000,4126⟩,
  ⟨[19,19,15,15],0x4,0x40,4152⟩,
  ⟨[20,15,15],0x8,0x0,4126⟩,
  ⟨[21,15,15],0x8,0x0,4126⟩,
  ⟨[22,15,15],0x8,0x0,4126⟩,
  ⟨[23,15,15],0x8,0x0,4126⟩,
  ⟨[24,15,15],0x7,0x0,4126⟩,
  ⟨[25,15,15],0x7,0x0,4126⟩]
def gateData260 : Array RowGate := #[
  ⟨[26,15,15],0x7,0x0,4126⟩,
  ⟨[16,15],0x88107c407460000000000000000000000000000070206840606050903cc034f0000000000000000030102c402870249020b018e011000920015,0x3c00140003c102808050000f0c084000b00030200b00084200e0002c10210c098800e0002c300c2009899412c0b009403800c0003024fc093e024f40000024f04000024ec10000000d0000000011,4125⟩,
  ⟨[16,16,15],0xc500870049000c,0x94302508000a000140,4161⟩,
  ⟨[16,16,16,15],0x5,0x80,4162⟩,
  ⟨[17,16,16,15],0x5,0x80,4162⟩,
  ⟨[18,16,16,15],0x5,0x80,4162⟩,
  ⟨[19,16,16,15],0x5,0x80,4162⟩,
  ⟨[20,16,16,15],0x4,0x40,4162⟩,
  ⟨[17,16,15],0xc400860049000c,0x945025100004000140,4161⟩,
  ⟨[17,17,16,15],0x5,0x80,4168⟩,
  ⟨[18,17,16,15],0x5,0x80,4168⟩,
  ⟨[19,17,16,15],0x4,0x40,4168⟩,
  ⟨[20,17,16,15],0x4,0x40,4168⟩,
  ⟨[18,16,15],0xc400860048000a,0x94702518000a000140,4161⟩,
  ⟨[18,18,16,15],0x4,0x40,4173⟩,
  ⟨[19,18,16,15],0x4,0x40,4173⟩]
def gateData261 : Array RowGate := #[
  ⟨[19,16,15],0xc100850047000a,0x949025200005000140,4161⟩,
  ⟨[19,19,16,15],0x4,0x80,4176⟩,
  ⟨[20,16,15],0x8,0x0,4161⟩,
  ⟨[21,16,15],0x8,0x0,4161⟩,
  ⟨[22,16,15],0x8,0x0,4161⟩,
  ⟨[23,16,15],0x7,0x0,4161⟩,
  ⟨[24,16,15],0x7,0x0,4161⟩,
  ⟨[25,16,15],0x7,0x0,4161⟩,
  ⟨[17,15],0x6820605000000000000000000000000000005c1058305060448030b028e00000000000000000241020401c60188014b010d00cf00910014,0x1a00050101a00050301f0002c001f00084500e0002c40211803c000e0402c60211e538a02002534d00300010000400010094c0252c094a00028000000000d,4125⟩,
  ⟨[17,17,15],0x10400c60088000b,0x95102540394f000100000000009,4184⟩,
  ⟨[17,17,17,15],0x5,0x80,4185⟩,
  ⟨[18,17,17,15],0x4,0x40,4185⟩,
  ⟨[19,17,17,15],0x4,0x40,4185⟩,
  ⟨[18,17,15],0xc100850047000a,0x95302548000a000140,4184⟩,
  ⟨[18,18,17,15],0x4,0x80,4189⟩,
  ⟨[19,18,17,15],0x4,0x80,4189⟩]
def gateData262 : Array RowGate := #[
  ⟨[19,17,15],0xc100850047000a,0x95502550000a000140,4184⟩,
  ⟨[19,19,17,15],0x4,0x80,4192⟩,
  ⟨[20,17,15],0x8,0x0,4184⟩,
  ⟨[21,17,15],0x8,0x0,4184⟩,
  ⟨[22,17,15],0x7,0x0,4184⟩,
  ⟨[23,17,15],0x7,0x0,4184⟩,
  ⟨[24,17,15],0x7,0x0,4184⟩,
  ⟨[25,17,15],0x7,0x0,4184⟩,
  ⟨[18,15],0x54304c50407030a028d000000000000000000000242020601c8018a014c010e00900013,0x38095d080a0001f1003c000e0c07c500f00038501f1a57090230256cc0030256809590256009570255800000000cf000000010,4125⟩,
  ⟨[18,18,15],0xc100850047000a,0x95f025780004000140,4200⟩,
  ⟨[18,18,18,15],0x4,0x80,4201⟩,
  ⟨[19,18,18,15],0x4,0x80,4201⟩,
  ⟨[19,18,15],0x8,0x0,4200⟩,
  ⟨[20,18,15],0x8,0x0,4200⟩,
  ⟨[21,18,15],0x7,0x0,4200⟩,
  ⟨[22,18,15],0x7,0x0,4200⟩]
def gateData263 : Array RowGate := #[
  ⟨[23,18,15],0x7,0x0,4200⟩,
  ⟨[24,18,15],0x7,0x0,4200⟩,
  ⟨[25,18,15],0x6,0x0,4200⟩,
  ⟨[19,15],0x1c201840146010800ca008c004e0010,0x30000c00030001000030000c0000000000,4125⟩,
  ⟨[19,19,15],0x8,0x0,4211⟩,
  ⟨[20,19,15],0x7,0x0,4211⟩,
  ⟨[21,19,15],0x7,0x0,4211⟩,
  ⟨[22,19,15],0x7,0x0,4211⟩,
  ⟨[23,19,15],0x7,0x0,4211⟩,
  ⟨[24,19,15],0x6,0x0,4211⟩,
  ⟨[20,15],0x1840146010800ca008c004e0010,0xc0003000100004000100000000000,4125⟩,
  ⟨[20,20,15],0x7,0x0,4218⟩,
  ⟨[21,20,15],0x7,0x0,4218⟩,
  ⟨[22,20,15],0x7,0x0,4218⟩,
  ⟨[23,20,15],0x6,0x0,4218⟩,
  ⟨[24,20,15],0x6,0x0,4218⟩]
def gateData264 : Array RowGate := #[
  ⟨[21,15],0x1830145010700c9008b004d000f,0xc00030000c00030000c0000000000,4125⟩,
  ⟨[21,21,15],0x7,0x0,4224⟩,
  ⟨[22,21,15],0x6,0x0,4224⟩,
  ⟨[23,21,15],0x6,0x0,4224⟩,
  ⟨[24,21,15],0x6,0x0,4224⟩,
  ⟨[22,15],0x145010700c9008b004d000f,0x30000c0004000100000000000,4125⟩,
  ⟨[22,22,15],0x6,0x0,4229⟩,
  ⟨[23,22,15],0x6,0x0,4229⟩,
  ⟨[23,15],0x144010600c8008a004c000e,0x30000c00030000c0000000000,4125⟩,
  ⟨[23,23,15],0x6,0x0,4232⟩,
  ⟨[24,15],0xc,0x0,4125⟩,
  ⟨[25,15],0xb,0x0,4125⟩,
  ⟨[26,15],0xb,0x0,4125⟩,
  ⟨[27,15],0xb,0x0,4125⟩,
  ⟨[28,15],0xa,0x0,4125⟩,
  ⟨[29,15],0xa,0x0,4125⟩]
def gateData265 : Array RowGate := #[
  ⟨[30,15],0xa,0x0,4125⟩,
  ⟨[31,15],0x9,0x0,4125⟩,
  ⟨[16],0x150313c5000000000000000000000000000000000000134212c412861248000000000000000000000000000012011143110510c71089104b00000000000000000000000010020fc40f860f480f0a0ecc0e8e00000000000000000e410e030dc60d880d4a0d0b0ccd0c8f0c11000000000bc10b830b450b080acc0a8d0a1009520854075606990641060405c60589054c050e04910413035502d701da00dc001d,0x25c00d50435029920034410970835430d4126440990041dc098f0a638098d02630098b0262819890a620098702618098502610098302608098102600097f0024c005a025f8097d025f00095001cc0031000fc003f025ed097a025e40978025dc0976000800020025d4f023025d109734408c0972465c529704c08c096f4e5b9496d54090000b525b1896b025a80969025a0096700014000502598e00502594900502590e9634c01400004c014000130000e9626400000002a58569606c0000000142eda,0⟩,
  ⟨[16,16],0x84207c40000000000000000000000000000078106c306050508038b030e0000000000000000000002c302860248020a01cd015000910014,0xf00050000f08084000b00030199e0802c000c0e674400b00030599c1a66c700e0002c200c1c098899a26664a02c02660d0040265c09960265409940000009932800c00003800cf000000010,4242⟩,
  ⟨[16,16,16],0xc400860049000c,0x9a00267c0004000140,4243⟩,
  ⟨[16,16,16,16],0x5,0x80,4244⟩,
  ⟨[17,16,16,16],0x5,0x80,4244⟩,
  ⟨[18,16,16,16],0x5,0x80,4244⟩,
  ⟨[19,16,16,16],0x4,0x40,4244⟩,
  ⟨[20,16,16,16],0x4,0x40,4244⟩,
  ⟨[17,16,16],0xc200850048000b,0x9a2026840004000140,4243⟩,
  ⟨[17,17,16,16],0x5,0x80,4250⟩,
  ⟨[18,17,16,16],0x4,0x80,4250⟩,
  ⟨[19,17,16,16],0x4,0x80,4250⟩,
  ⟨[18,16,16],0xc100850047000a,0x9a40268c000a000140,4243⟩,
  ⟨[18,18,16,16],0x4,0x80,4254⟩]
def gateData266 : Array RowGate := #[
  ⟨[19,18,16,16],0x4,0x80,4254⟩,
  ⟨[19,16,16],0xc100850047000a,0xd202694000a000140,4243⟩,
  ⟨[19,19,16,16],0x4,0x80,4257⟩,
  ⟨[20,16,16],0x8,0x0,4243⟩,
  ⟨[21,16,16],0x8,0x0,4243⟩,
  ⟨[22,16,16],0x7,0x0,4243⟩,
  ⟨[23,16,16],0x7,0x0,4243⟩,
  ⟨[24,16,16],0x7,0x0,4243⟩,
  ⟨[25,16,16],0x7,0x0,4243⟩,
  ⟨[17,16],0x5c20504040702ca024d00000000000000000000020301c501870149010c00cf00900013,0x2c09af04038000b066b8300e0002c3021166b4600e0002c50211a6b089ab2408009aa300100004026a409a80269c09a600028000000000c,4242⟩,
  ⟨[17,17,16],0x10100c50087000a,0x26c409b0000280000000008,4265⟩,
  ⟨[17,17,17,16],0x4,0x80,4266⟩,
  ⟨[18,17,17,16],0x4,0x80,4266⟩,
  ⟨[19,17,17,16],0x4,0x80,4266⟩,
  ⟨[18,17,16],0xc100850047000a,0x9b3026c80004000140,4265⟩,
  ⟨[18,18,17,16],0x4,0x80,4270⟩]
def gateData267 : Array RowGate := #[
  ⟨[19,18,17,16],0x4,0x80,4270⟩,
  ⟨[19,17,16],0x8,0x0,4265⟩,
  ⟨[20,17,16],0x8,0x0,4265⟩,
  ⟨[21,17,16],0x7,0x0,4265⟩,
  ⟨[22,17,16],0x7,0x0,4265⟩,
  ⟨[23,17,16],0x7,0x0,4265⟩,
  ⟨[24,17,16],0x7,0x0,4265⟩,
  ⟨[25,17,16],0x6,0x0,4265⟩,
  ⟨[18,16],0x5c10504040602c9024c00000000000000000000020201c40187014900cc008e00510013,0x9c00003809bf0a6f8300f00038201f126f4500f00038401f166f079bb2008c09ba2c0100004026e409b80000009b70a6d809b5026d00,4242⟩,
  ⟨[18,18,16],0xc100850047000a,0xd60270809c1000140,4280⟩,
  ⟨[18,18,18,16],0x4,0x80,4281⟩,
  ⟨[19,18,16],0x8,0x0,4280⟩,
  ⟨[20,18,16],0x7,0x0,4280⟩,
  ⟨[21,18,16],0x7,0x0,4280⟩,
  ⟨[22,18,16],0x7,0x0,4280⟩,
  ⟨[23,18,16],0x7,0x0,4280⟩]
def gateData268 : Array RowGate := #[
  ⟨[24,18,16],0x6,0x0,4280⟩,
  ⟨[19,16],0x1c401860148010a00cc008e0010,0x40271809c50271009c3000140000000005,4242⟩,
  ⟨[19,19,16],0x7,0x0,4289⟩,
  ⟨[20,19,16],0x7,0x0,4289⟩,
  ⟨[21,19,16],0x7,0x0,4289⟩,
  ⟨[22,19,16],0x7,0x0,4289⟩,
  ⟨[23,19,16],0x6,0x0,4289⟩,
  ⟨[24,19,16],0x6,0x0,4289⟩,
  ⟨[20,16],0x1830145010700c9008b004d000f,0xc09ca0272409c80271c0003000000,4242⟩,
  ⟨[20,20,16],0x7,0x0,4296⟩,
  ⟨[21,20,16],0x7,0x0,4296⟩,
  ⟨[22,20,16],0x6,0x0,4296⟩,
  ⟨[23,20,16],0x6,0x0,4296⟩,
  ⟨[24,20,16],0x6,0x0,4296⟩,
  ⟨[21,16],0x1850147010900cb008d000f,0x273809cd0273009cb00014000000000a,4242⟩,
  ⟨[21,21,16],0x6,0x0,4302⟩]
def gateData269 : Array RowGate := #[
  ⟨[22,21,16],0x6,0x0,4302⟩,
  ⟨[23,21,16],0x6,0x0,4302⟩,
  ⟨[22,16],0x144010600c8008a004c000e,0x9d20274409d00273c0003000000,4242⟩,
  ⟨[22,22,16],0x6,0x0,4306⟩,
  ⟨[23,22,16],0x6,0x0,4306⟩,
  ⟨[23,16],0x10500c70089004b000d,0xc00030000c0003000000,4242⟩,
  ⟨[23,23,16],0x5,0x0,4309⟩,
  ⟨[24,16],0xb,0x0,4242⟩,
  ⟨[25,16],0xb,0x0,4242⟩,
  ⟨[26,16],0xb,0x0,4242⟩,
  ⟨[27,16],0xa,0x0,4242⟩,
  ⟨[28,16],0xa,0x0,4242⟩,
  ⟨[29,16],0xa,0x0,4242⟩,
  ⟨[30,16],0x9,0x0,4242⟩,
  ⟨[17],0x1443130500000000000000000000000000000000000000001244120610c700000000000000000000000000000000104210050fc70f880f4a0000000000000000000000000f010ec30e860e480e090dcb0d8d000000000000000000000d420c840c470c090bca0b8c0b4e0b0f0000000000000ac20a840a460a0a09cc098e09100852075505d8000005830546050804ca048d0410039203140257019900db001d,0xda0036410d80a80009ff0436820d90c360408900220108b0e7f809fd0035c10980c2244088167f009fb067e809f9027e009f7027d809f5027d009f3027c809f1027c009ef027b809ed0a7b039eb001cc008f001b4005e00198004a027a809e9027a009e70008c002402798f0240279509e44409009e34a78939e1500c409e04e77d49de56775600b5e77009db02768002a02764000502760d0050275cf00502759100502755100058014000140001200000004c9d46800000002674db,0⟩,
  ⟨[17,17],0x48303860248020b0000000000000000000001c201840146010900cc008e00500013,0xb02824200e0002c202112820500e0002c40211681c6a061c0800099000100a05028100a03028080004028040,4318⟩]
def gateData270 : Array RowGate := #[
  ⟨[17,17,17],0xc100850047000a,0xa0c0282c0a0a000140,4319⟩,
  ⟨[17,17,17,17],0x4,0x80,4320⟩,
  ⟨[18,17,17,17],0x4,0x80,4320⟩,
  ⟨[19,17,17,17],0x4,0x80,4320⟩,
  ⟨[18,17,17],0xc100840047000a,0xd6028380a0d000140,4319⟩,
  ⟨[18,18,17,17],0x4,0x80,4324⟩,
  ⟨[19,17,17],0x8,0x0,4319⟩,
  ⟨[20,17,17],0x7,0x0,4319⟩,
  ⟨[21,17,17],0x7,0x0,4319⟩,
  ⟨[22,17,17],0x7,0x0,4319⟩,
  ⟨[23,17,17],0x7,0x0,4319⟩,
  ⟨[24,17,17],0x6,0x0,4319⟩,
  ⟨[18,17],0x48203850247020b00000000000000000000000001c30186014800cb008e00510013,0x130000f00038101f0e85c400f00038301f128585a15180800004028500a13000000a120a8440a100283c0,4318⟩,
  ⟨[18,18,17],0xc100840047000a,0xa1a028640a18000140,4332⟩,
  ⟨[18,18,18,17],0x4,0x80,4333⟩,
  ⟨[19,18,17],0x7,0x0,4332⟩]
def gateData271 : Array RowGate := #[
  ⟨[20,18,17],0x7,0x0,4332⟩,
  ⟨[21,18,17],0x7,0x0,4332⟩,
  ⟨[22,18,17],0x7,0x140,4332⟩,
  ⟨[23,18,17],0x6,0x0,4332⟩,
  ⟨[24,18,17],0x6,0x0,4332⟩,
  ⟨[19,17],0x1c301850147010900cb008d000f,0x4028780a1d028700a1b000140000000004,4318⟩,
  ⟨[19,19,17],0x7,0x0,4341⟩,
  ⟨[20,19,17],0x7,0x0,4341⟩,
  ⟨[21,19,17],0x7,0x0,4341⟩,
  ⟨[22,19,17],0x6,0x0,4341⟩,
  ⟨[23,19,17],0x6,0x0,4341⟩,
  ⟨[24,19,17],0x6,0x0,4341⟩,
  ⟨[20,17],0x1850147010900cb008d0010,0x28880a21028800a1f00014000000000c,4318⟩,
  ⟨[20,20,17],0x7,0x140,4348⟩,
  ⟨[21,20,17],0x6,0x0,4348⟩,
  ⟨[22,20,17],0x6,0x0,4348⟩]
def gateData272 : Array RowGate := #[
  ⟨[23,20,17],0x6,0x0,4348⟩,
  ⟨[21,17],0x1840146010800ca008c000e,0x28980a25028900a23000140000000009,4318⟩,
  ⟨[21,21,17],0x6,0x0,4353⟩,
  ⟨[22,21,17],0x6,0x0,4353⟩,
  ⟨[23,21,17],0x6,0x0,4353⟩,
  ⟨[22,17],0x1840146010800ca008c000e,0x28a80a29028a00a2700014000000000b,4318⟩,
  ⟨[22,22,17],0x6,0x0,4357⟩,
  ⟨[23,22,17],0x5,0x0,4357⟩,
  ⟨[23,17],0xb,0x0,4318⟩,
  ⟨[24,17],0xb,0x0,4318⟩,
  ⟨[25,17],0xb,0x0,4318⟩,
  ⟨[26,17],0xa,0x0,4318⟩,
  ⟨[27,17],0xa,0x0,4318⟩,
  ⟨[28,17],0xa,0x0,4318⟩,
  ⟨[29,17],0x9,0x0,4318⟩,
  ⟨[30,17],0x9,0x0,4318⟩]
def gateData273 : Array RowGate := #[
  ⟨[18],0x124210c600000000000000000000000000000000000010810fc50ec70e8900000000000000000000000000000e410dc40d860d480d0a0ccc000000000000000000000c810c430c050bc80b890b4b0b0d0ace0000000000000a810a430a0509c9098b094d08cf081107530616000005c205850547050904cd044f03d10353029601d800da001c,0x37400dc069400a4f0437420dc0e9384a4d1419c009a0019c10580c2bc009a0419c3058169300a4b000e800480a9280a49029200a47029180a45029100a43001b400d30036c006e00168005a029080a41029000024000c40a3f380c40a3e3e8f50031028f11a3b480fc0a3a4a8e53a38528dd5a36028d40a34028cc0a320000c0a31180140a30340140a2f380140a2e468b55005000053000540140001400011a2c600000000368ada,0⟩,
  ⟨[18,18],0x44103840246020900000000000000000000000001c101850147010a00cd00900013,0x4c00038001f0a968300f00038201f0e9644a581408000030295c0a56029540a540294c0a52029451,4368⟩,
  ⟨[18,18,18],0x830046000a,0x29700a5b000140,4369⟩,
  ⟨[18,18,18,18],0x4,0x340,4370⟩,
  ⟨[19,18,18],0x7,0x140,4369⟩,
  ⟨[20,18,18],0x7,0x140,4369⟩,
  ⟨[21,18,18],0x7,0x140,4369⟩,
  ⟨[22,18,18],0x6,0x0,4369⟩,
  ⟨[23,18,18],0x6,0x0,4369⟩,
  ⟨[24,18,18],0x6,0x0,4369⟩,
  ⟨[19,18],0x1840146010800ca008d0010,0x29800a5f029780a5d000100000000009,4368⟩,
  ⟨[19,19,18],0x7,0x140,4378⟩,
  ⟨[20,19,18],0x7,0x140,4378⟩,
  ⟨[21,19,18],0x6,0x0,4378⟩,
  ⟨[22,19,18],0x6,0x0,4378⟩,
  ⟨[23,19,18],0x6,0x140,4378⟩]
def gateData274 : Array RowGate := #[
  ⟨[20,18],0x144010600c8008a004c000e,0xa640298c0a6202984000a000000,4368⟩,
  ⟨[20,20,18],0x6,0x0,4384⟩,
  ⟨[21,20,18],0x6,0x0,4384⟩,
  ⟨[22,20,18],0x6,0x0,4384⟩,
  ⟨[23,20,18],0x6,0x0,4384⟩,
  ⟨[21,18],0x145010700c9008c000f,0xa67029980a6500010000000000d,4368⟩,
  ⟨[21,21,18],0x6,0x140,4389⟩,
  ⟨[22,21,18],0x6,0x140,4389⟩,
  ⟨[23,21,18],0x5,0x0,4389⟩,
  ⟨[22,18],0x10500c70089004b000d,0x29a80a69029a0000a000000,4368⟩,
  ⟨[22,22,18],0x5,0x0,4393⟩,
  ⟨[23,18],0xb,0x0,4368⟩,
  ⟨[24,18],0xb,0x0,4368⟩,
  ⟨[25,18],0xa,0x0,4368⟩,
  ⟨[26,18],0xa,0x0,4368⟩,
  ⟨[27,18],0xa,0x0,4368⟩]
def gateData275 : Array RowGate := #[
  ⟨[28,18],0x9,0x0,4368⟩,
  ⟨[29,18],0x9,0x0,4368⟩,
  ⟨[30,18],0x9,0x0,4368⟩,
  ⟨[19],0x11420000000000000000000000000000000000000000110210060ec8000000000000000000000000000000000e820dc50cc70c890c4b0000000000000000000000000bc20b440b060ac80a8a0a4c0a0d00000000000009c109830945090808ca088c084e079006d2059500000542050404c60489044c040e03910312029401970119001c,0x2a280a890426c00df00378109b081e04a880037c10de0c26c407818140005900140203e10118005904140403e1aa1c0a8602a140a84040c0001e081ec0a830036c00930023800830020c0a8202a040a80029fc0031000fc0a7e3a9f4f03f029f10a7b441780a7a469e52a784e9dd4a76029d40a74029cc0a72000140005029c4f005029c0c005029bcc000029b8b001569b56005000052005000010a6c629adb,0⟩,
  ⟨[19,19],0x144010600c8008a004c000f,0xa8e02a340a8c02a2c0004000000,4403⟩,
  ⟨[19,19,19],0x7,0x140,4404⟩,
  ⟨[20,19,19],0x6,0x0,4404⟩,
  ⟨[21,19,19],0x6,0x0,4404⟩,
  ⟨[22,19,19],0x6,0x0,4404⟩,
  ⟨[23,19,19],0x6,0x0,4404⟩,
  ⟨[20,19],0x10500c70089004c000f,0x2a440a9002a3c0004000140,4403⟩,
  ⟨[20,20,19],0x6,0x140,4410⟩,
  ⟨[21,20,19],0x6,0x140,4410⟩,
  ⟨[22,20,19],0x6,0x140,4410⟩,
  ⟨[23,20,19],0x5,0x0,4410⟩,
  ⟨[21,19],0x10500c70089004c000f,0x2a540a9402a4c0a92000140,4403⟩]
def gateData276 : Array RowGate := #[
  ⟨[21,21,19],0x6,0x140,4415⟩,
  ⟨[22,21,19],0x5,0x0,4415⟩,
  ⟨[22,19],0x10500c70089004b000d,0x2a600a9702a580004000000,4403⟩,
  ⟨[22,22,19],0x5,0x0,4418⟩,
  ⟨[23,19],0xb,0x0,4403⟩,
  ⟨[24,19],0xa,0x0,4403⟩,
  ⟨[25,19],0xa,0x0,4403⟩,
  ⟨[26,19],0xa,0x0,4403⟩,
  ⟨[27,19],0x9,0x0,4403⟩,
  ⟨[28,19],0x9,0x0,4403⟩,
  ⟨[29,19],0x9,0x0,4403⟩,
  ⟨[20],0xdc30cc50000000000000000000000000000000000000c430b850a880a4a00000000000000000000000000000a030985090708c9088b084c0000000000000000080207c407870749070b06cd064e05d00512000004c204840446040803cb038d034f02d2025401d500d8001b,0x980022410880835c0098042243088101a000510438400680414430e1001a03051141187aad000e40042000e41042000e43aac0038000e000200008002aac0aaa02aa4003f001780aa8341780aa73c1980aa642a951aa402a8c0aa202a840aa002a7c0005000140a9e3ea740a9c480140a9b440140a9a5000550005801400004aa65a,0⟩,
  ⟨[20,20],0x10500c70089004c000f,0x2ac40ab002abc0aae000140,4427⟩,
  ⟨[20,20,20],0x6,0x140,4428⟩,
  ⟨[21,20,20],0x6,0x140,4428⟩,
  ⟨[22,20,20],0x5,0x0,4428⟩]
def gateData277 : Array RowGate := #[
  ⟨[21,20],0x10200c60088004b000e,0x100ab402acc0ab2000000,4427⟩,
  ⟨[21,21,20],0x5,0x140,4432⟩,
  ⟨[22,21,20],0x5,0x140,4432⟩,
  ⟨[22,20],0x10100c60088004a000d,0xc0ab702ad80ab5000000,4427⟩,
  ⟨[22,22,20],0x5,0x140,4435⟩,
  ⟨[23,20],0xa,0x0,4427⟩,
  ⟨[24,20],0xa,0x0,4427⟩,
  ⟨[25,20],0xa,0x0,4427⟩,
  ⟨[26,20],0x9,0x0,4427⟩,
  ⟨[27,20],0x9,0x0,4427⟩,
  ⟨[28,20],0x9,0x0,4427⟩,
  ⟨[29,20],0x9,0x0,4427⟩,
  ⟨[21],0xd0100000000000000000000000000000000000000000c440b460a090000000000000000000000000000000009c109060848080a06cb0000000000000000000006830645060705c9058b050d048f0392000000000343030502c70289024b020d01cf0191011400960017,0x2b2400580013c10760c19c00580413c307614268006704160304f141d87048000e8004804108403a0012030421ab200050000f8103a10120704228248009202b1c0ac602b14006602b10c06602b0ce06e02b08fac142b011abf02af80abd02af00abb00014000500014000502ae8cab902ae14005000015,0⟩,
  ⟨[21,21],0x141010400c7008a000d,0x4000100acb02b28000000000a,4444⟩,
  ⟨[21,21,21],0x5,0x140,4445⟩,
  ⟨[22,21,21],0x5,0x140,4445⟩]
def gateData278 : Array RowGate := #[
  ⟨[22,21],0xa,0x0,4444⟩,
  ⟨[23,21],0xa,0x0,4444⟩,
  ⟨[24,21],0xa,0x0,4444⟩,
  ⟨[25,21],0x9,0x0,4444⟩,
  ⟨[26,21],0x9,0x0,4444⟩,
  ⟨[27,21],0x9,0x0,4444⟩,
  ⟨[28,21],0x9,0x0,4444⟩,
  ⟨[29,21],0x8,0x0,4444⟩,
  ⟨[22],0x2c302850247020901cb018d014f011100930015,0xa00264002a000a8000500014000500014000002b34300002b30c,0⟩,
  ⟨[22,22],0xa,0x0,4456⟩,
  ⟨[23,22],0xa,0x0,4456⟩,
  ⟨[24,22],0x9,0x0,4456⟩,
  ⟨[25,22],0x9,0x0,4456⟩,
  ⟨[26,22],0x9,0x0,4456⟩,
  ⟨[27,22],0x9,0x0,4456⟩,
  ⟨[28,22],0x8,0x0,4456⟩]
def gateData279 : Array RowGate := #[
  ⟨[23],0x2850247020901cb018d014f011100930015,0x264002a000a8000500014000500014000002b3c800002b388,0⟩,
  ⟨[23,23],0x9,0x0,4464⟩,
  ⟨[24,23],0x9,0x0,4464⟩,
  ⟨[25,23],0x9,0x0,4464⟩,
  ⟨[26,23],0x9,0x0,4464⟩,
  ⟨[27,23],0x8,0x0,4464⟩,
  ⟨[28,23],0x8,0x0,4464⟩,
  ⟨[24],0x2840246020801ca018c014e011000920014,0x100004000a8002a00014000500014000502b45100002b40c,0⟩,
  ⟨[24,24],0x9,0x0,4471⟩,
  ⟨[25,24],0x9,0x0,4471⟩,
  ⟨[26,24],0x8,0x0,4471⟩,
  ⟨[27,24],0x8,0x0,4471⟩,
  ⟨[28,24],0x8,0x0,4471⟩,
  ⟨[25],0x246020801ca018c014e011000920014,0x2a000a80ad400014000500014000002b4c500002b489,0⟩,
  ⟨[25,25],0x8,0x0,4477⟩,
  ⟨[26,25],0x8,0x0,4477⟩]
def gateData280 : Array RowGate := #[
  ⟨[27,25],0x8,0x0,4477⟩,
  ⟨[26],0x20601c8018a014c010e00d000520014,0xa8002a02b5c0005000140005000000ad626b540,0⟩,
  ⟨[26,26],0x8,0x0,4481⟩,
  ⟨[27,26],0x8,0x0,4481⟩,
  ⟨[27],0x20701c9018b014d010f00910013,0x100adb02b68000500014000002b64900002b60a,0⟩,
  ⟨[27,27],0x7,0x0,4484⟩,
  ⟨[28],0xf,0x140,0⟩,
  ⟨[29],0xf,0x140,0⟩,
  ⟨[30],0xf,0x140,0⟩,
  ⟨[31],0xe,0x140,0⟩,
  ⟨[32],0xe,0x140,0⟩,
  ⟨[33],0xe,0x140,0⟩,
  ⟨[34],0xd,0x0,0⟩,
  ⟨[35],0xd,0x0,0⟩,
  ⟨[36],0xd,0x0,0⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223,gateData224,gateData225,gateData226,gateData227,gateData228,gateData229,gateData230,gateData231,gateData232,gateData233,gateData234,gateData235,gateData236,gateData237,gateData238,gateData239,gateData240,gateData241,gateData242,gateData243,gateData244,gateData245,gateData246,gateData247,gateData248,gateData249,gateData250,gateData251,gateData252,gateData253,gateData254,gateData255,gateData256,gateData257,gateData258,gateData259,gateData260,gateData261,gateData262,gateData263,gateData264,gateData265,gateData266,gateData267,gateData268,gateData269,gateData270,gateData271,gateData272,gateData273,gateData274,gateData275,gateData276,gateData277,gateData278,gateData279,gateData280]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 4495

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock37 : gateBlock 37=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock38 : gateBlock 38=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock39 : gateBlock 39=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock482 : gateBlock 482=true := by decide +kernel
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock533 : gateBlock 533=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock534 : gateBlock 534=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock535 : gateBlock 535=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock536 : gateBlock 536=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock537 : gateBlock 537=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock538 : gateBlock 538=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock539 : gateBlock 539=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock540 : gateBlock 540=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock541 : gateBlock 541=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock542 : gateBlock 542=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock543 : gateBlock 543=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock544 : gateBlock 544=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock545 : gateBlock 545=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock546 : gateBlock 546=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock547 : gateBlock 547=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock548 : gateBlock 548=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock549 : gateBlock 549=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock550 : gateBlock 550=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock551 : gateBlock 551=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock552 : gateBlock 552=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock553 : gateBlock 553=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock554 : gateBlock 554=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock555 : gateBlock 555=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock556 : gateBlock 556=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock557 : gateBlock 557=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock558 : gateBlock 558=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock559 : gateBlock 559=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock560 : gateBlock 560=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock561 : gateBlock 561=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock562 : gateBlock 562=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock563 : gateBlock 563=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock564 : gateBlock 564=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock565 : gateBlock 565=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock566 : gateBlock 566=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock567 : gateBlock 567=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock568 : gateBlock 568=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock569 : gateBlock 569=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock570 : gateBlock 570=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock571 : gateBlock 571=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock572 : gateBlock 572=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock573 : gateBlock 573=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock574 : gateBlock 574=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock575 : gateBlock 575=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock576 : gateBlock 576=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock577 : gateBlock 577=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock578 : gateBlock 578=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock579 : gateBlock 579=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock580 : gateBlock 580=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock581 : gateBlock 581=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock582 : gateBlock 582=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock583 : gateBlock 583=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock584 : gateBlock 584=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock585 : gateBlock 585=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock586 : gateBlock 586=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock587 : gateBlock 587=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock588 : gateBlock 588=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock589 : gateBlock 589=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock590 : gateBlock 590=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock591 : gateBlock 591=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock592 : gateBlock 592=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock593 : gateBlock 593=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock594 : gateBlock 594=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock595 : gateBlock 595=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock596 : gateBlock 596=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock597 : gateBlock 597=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock598 : gateBlock 598=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock599 : gateBlock 599=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock600 : gateBlock 600=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock601 : gateBlock 601=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock602 : gateBlock 602=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock603 : gateBlock 603=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock604 : gateBlock 604=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock605 : gateBlock 605=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock606 : gateBlock 606=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock607 : gateBlock 607=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock608 : gateBlock 608=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock609 : gateBlock 609=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock610 : gateBlock 610=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock611 : gateBlock 611=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock612 : gateBlock 612=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock613 : gateBlock 613=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock614 : gateBlock 614=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock615 : gateBlock 615=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock616 : gateBlock 616=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock617 : gateBlock 617=true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
private theorem gateBlocks_0_9 (b : ℕ) (low : 0 ≤ b) (high : b < 9) : gateBlock b=true := by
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

private theorem gateBlocks_9_19 (b : ℕ) (low : 9 ≤ b) (high : b < 19) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_19 (b : ℕ) (low : 0 ≤ b) (high : b < 19) : gateBlock b=true := by
  by_cases bound : b < 9
  · exact gateBlocks_0_9 b low bound
  · exact gateBlocks_9_19 b (by omega) high

private theorem gateBlocks_19_28 (b : ℕ) (low : 19 ≤ b) (high : b < 28) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26
  · exact gateBlock27

private theorem gateBlocks_28_38 (b : ℕ) (low : 28 ≤ b) (high : b < 38) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_19_38 (b : ℕ) (low : 19 ≤ b) (high : b < 38) : gateBlock b=true := by
  by_cases bound : b < 28
  · exact gateBlocks_19_28 b low bound
  · exact gateBlocks_28_38 b (by omega) high

private theorem gateBlocks_0_38 (b : ℕ) (low : 0 ≤ b) (high : b < 38) : gateBlock b=true := by
  by_cases bound : b < 19
  · exact gateBlocks_0_19 b low bound
  · exact gateBlocks_19_38 b (by omega) high

private theorem gateBlocks_38_47 (b : ℕ) (low : 38 ≤ b) (high : b < 47) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock38
  · exact gateBlock39
  · exact gateBlock40
  · exact gateBlock41
  · exact gateBlock42
  · exact gateBlock43
  · exact gateBlock44
  · exact gateBlock45
  · exact gateBlock46

private theorem gateBlocks_47_57 (b : ℕ) (low : 47 ≤ b) (high : b < 57) : gateBlock b=true := by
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

private theorem gateBlocks_38_57 (b : ℕ) (low : 38 ≤ b) (high : b < 57) : gateBlock b=true := by
  by_cases bound : b < 47
  · exact gateBlocks_38_47 b low bound
  · exact gateBlocks_47_57 b (by omega) high

private theorem gateBlocks_57_67 (b : ℕ) (low : 57 ≤ b) (high : b < 67) : gateBlock b=true := by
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
  · exact gateBlock66

private theorem gateBlocks_67_77 (b : ℕ) (low : 67 ≤ b) (high : b < 77) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_57_77 (b : ℕ) (low : 57 ≤ b) (high : b < 77) : gateBlock b=true := by
  by_cases bound : b < 67
  · exact gateBlocks_57_67 b low bound
  · exact gateBlocks_67_77 b (by omega) high

private theorem gateBlocks_38_77 (b : ℕ) (low : 38 ≤ b) (high : b < 77) : gateBlock b=true := by
  by_cases bound : b < 57
  · exact gateBlocks_38_57 b low bound
  · exact gateBlocks_57_77 b (by omega) high

private theorem gateBlocks_0_77 (b : ℕ) (low : 0 ≤ b) (high : b < 77) : gateBlock b=true := by
  by_cases bound : b < 38
  · exact gateBlocks_0_38 b low bound
  · exact gateBlocks_38_77 b (by omega) high

private theorem gateBlocks_77_86 (b : ℕ) (low : 77 ≤ b) (high : b < 86) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock77
  · exact gateBlock78
  · exact gateBlock79
  · exact gateBlock80
  · exact gateBlock81
  · exact gateBlock82
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85

private theorem gateBlocks_86_96 (b : ℕ) (low : 86 ≤ b) (high : b < 96) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_77_96 (b : ℕ) (low : 77 ≤ b) (high : b < 96) : gateBlock b=true := by
  by_cases bound : b < 86
  · exact gateBlocks_77_86 b low bound
  · exact gateBlocks_86_96 b (by omega) high

private theorem gateBlocks_96_105 (b : ℕ) (low : 96 ≤ b) (high : b < 105) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104

private theorem gateBlocks_105_115 (b : ℕ) (low : 105 ≤ b) (high : b < 115) : gateBlock b=true := by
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

private theorem gateBlocks_96_115 (b : ℕ) (low : 96 ≤ b) (high : b < 115) : gateBlock b=true := by
  by_cases bound : b < 105
  · exact gateBlocks_96_105 b low bound
  · exact gateBlocks_105_115 b (by omega) high

private theorem gateBlocks_77_115 (b : ℕ) (low : 77 ≤ b) (high : b < 115) : gateBlock b=true := by
  by_cases bound : b < 96
  · exact gateBlocks_77_96 b low bound
  · exact gateBlocks_96_115 b (by omega) high

private theorem gateBlocks_115_124 (b : ℕ) (low : 115 ≤ b) (high : b < 124) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock115
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123

private theorem gateBlocks_124_134 (b : ℕ) (low : 124 ≤ b) (high : b < 134) : gateBlock b=true := by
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
  · exact gateBlock133

private theorem gateBlocks_115_134 (b : ℕ) (low : 115 ≤ b) (high : b < 134) : gateBlock b=true := by
  by_cases bound : b < 124
  · exact gateBlocks_115_124 b low bound
  · exact gateBlocks_124_134 b (by omega) high

private theorem gateBlocks_134_144 (b : ℕ) (low : 134 ≤ b) (high : b < 144) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_144_154 (b : ℕ) (low : 144 ≤ b) (high : b < 154) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock144
  · exact gateBlock145
  · exact gateBlock146
  · exact gateBlock147
  · exact gateBlock148
  · exact gateBlock149
  · exact gateBlock150
  · exact gateBlock151
  · exact gateBlock152
  · exact gateBlock153

private theorem gateBlocks_134_154 (b : ℕ) (low : 134 ≤ b) (high : b < 154) : gateBlock b=true := by
  by_cases bound : b < 144
  · exact gateBlocks_134_144 b low bound
  · exact gateBlocks_144_154 b (by omega) high

private theorem gateBlocks_115_154 (b : ℕ) (low : 115 ≤ b) (high : b < 154) : gateBlock b=true := by
  by_cases bound : b < 134
  · exact gateBlocks_115_134 b low bound
  · exact gateBlocks_134_154 b (by omega) high

private theorem gateBlocks_77_154 (b : ℕ) (low : 77 ≤ b) (high : b < 154) : gateBlock b=true := by
  by_cases bound : b < 115
  · exact gateBlocks_77_115 b low bound
  · exact gateBlocks_115_154 b (by omega) high

private theorem gateBlocks_0_154 (b : ℕ) (low : 0 ≤ b) (high : b < 154) : gateBlock b=true := by
  by_cases bound : b < 77
  · exact gateBlocks_0_77 b low bound
  · exact gateBlocks_77_154 b (by omega) high

private theorem gateBlocks_154_163 (b : ℕ) (low : 154 ≤ b) (high : b < 163) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock154
  · exact gateBlock155
  · exact gateBlock156
  · exact gateBlock157
  · exact gateBlock158
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162

private theorem gateBlocks_163_173 (b : ℕ) (low : 163 ≤ b) (high : b < 173) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock163
  · exact gateBlock164
  · exact gateBlock165
  · exact gateBlock166
  · exact gateBlock167
  · exact gateBlock168
  · exact gateBlock169
  · exact gateBlock170
  · exact gateBlock171
  · exact gateBlock172

private theorem gateBlocks_154_173 (b : ℕ) (low : 154 ≤ b) (high : b < 173) : gateBlock b=true := by
  by_cases bound : b < 163
  · exact gateBlocks_154_163 b low bound
  · exact gateBlocks_163_173 b (by omega) high

private theorem gateBlocks_173_182 (b : ℕ) (low : 173 ≤ b) (high : b < 182) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock173
  · exact gateBlock174
  · exact gateBlock175
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179
  · exact gateBlock180
  · exact gateBlock181

private theorem gateBlocks_182_192 (b : ℕ) (low : 182 ≤ b) (high : b < 192) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187
  · exact gateBlock188
  · exact gateBlock189
  · exact gateBlock190
  · exact gateBlock191

private theorem gateBlocks_173_192 (b : ℕ) (low : 173 ≤ b) (high : b < 192) : gateBlock b=true := by
  by_cases bound : b < 182
  · exact gateBlocks_173_182 b low bound
  · exact gateBlocks_182_192 b (by omega) high

private theorem gateBlocks_154_192 (b : ℕ) (low : 154 ≤ b) (high : b < 192) : gateBlock b=true := by
  by_cases bound : b < 173
  · exact gateBlocks_154_173 b low bound
  · exact gateBlocks_173_192 b (by omega) high

private theorem gateBlocks_192_201 (b : ℕ) (low : 192 ≤ b) (high : b < 201) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock192
  · exact gateBlock193
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200

private theorem gateBlocks_201_211 (b : ℕ) (low : 201 ≤ b) (high : b < 211) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_192_211 (b : ℕ) (low : 192 ≤ b) (high : b < 211) : gateBlock b=true := by
  by_cases bound : b < 201
  · exact gateBlocks_192_201 b low bound
  · exact gateBlocks_201_211 b (by omega) high

private theorem gateBlocks_211_221 (b : ℕ) (low : 211 ≤ b) (high : b < 221) : gateBlock b=true := by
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

private theorem gateBlocks_221_231 (b : ℕ) (low : 221 ≤ b) (high : b < 231) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock221
  · exact gateBlock222
  · exact gateBlock223
  · exact gateBlock224
  · exact gateBlock225
  · exact gateBlock226
  · exact gateBlock227
  · exact gateBlock228
  · exact gateBlock229
  · exact gateBlock230

private theorem gateBlocks_211_231 (b : ℕ) (low : 211 ≤ b) (high : b < 231) : gateBlock b=true := by
  by_cases bound : b < 221
  · exact gateBlocks_211_221 b low bound
  · exact gateBlocks_221_231 b (by omega) high

private theorem gateBlocks_192_231 (b : ℕ) (low : 192 ≤ b) (high : b < 231) : gateBlock b=true := by
  by_cases bound : b < 211
  · exact gateBlocks_192_211 b low bound
  · exact gateBlocks_211_231 b (by omega) high

private theorem gateBlocks_154_231 (b : ℕ) (low : 154 ≤ b) (high : b < 231) : gateBlock b=true := by
  by_cases bound : b < 192
  · exact gateBlocks_154_192 b low bound
  · exact gateBlocks_192_231 b (by omega) high

private theorem gateBlocks_231_240 (b : ℕ) (low : 231 ≤ b) (high : b < 240) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234
  · exact gateBlock235
  · exact gateBlock236
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239

private theorem gateBlocks_240_250 (b : ℕ) (low : 240 ≤ b) (high : b < 250) : gateBlock b=true := by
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
  · exact gateBlock249

private theorem gateBlocks_231_250 (b : ℕ) (low : 231 ≤ b) (high : b < 250) : gateBlock b=true := by
  by_cases bound : b < 240
  · exact gateBlocks_231_240 b low bound
  · exact gateBlocks_240_250 b (by omega) high

private theorem gateBlocks_250_260 (b : ℕ) (low : 250 ≤ b) (high : b < 260) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259

private theorem gateBlocks_260_270 (b : ℕ) (low : 260 ≤ b) (high : b < 270) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_250_270 (b : ℕ) (low : 250 ≤ b) (high : b < 270) : gateBlock b=true := by
  by_cases bound : b < 260
  · exact gateBlocks_250_260 b low bound
  · exact gateBlocks_260_270 b (by omega) high

private theorem gateBlocks_231_270 (b : ℕ) (low : 231 ≤ b) (high : b < 270) : gateBlock b=true := by
  by_cases bound : b < 250
  · exact gateBlocks_231_250 b low bound
  · exact gateBlocks_250_270 b (by omega) high

private theorem gateBlocks_270_279 (b : ℕ) (low : 270 ≤ b) (high : b < 279) : gateBlock b=true := by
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

private theorem gateBlocks_279_289 (b : ℕ) (low : 279 ≤ b) (high : b < 289) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286
  · exact gateBlock287
  · exact gateBlock288

private theorem gateBlocks_270_289 (b : ℕ) (low : 270 ≤ b) (high : b < 289) : gateBlock b=true := by
  by_cases bound : b < 279
  · exact gateBlocks_270_279 b low bound
  · exact gateBlocks_279_289 b (by omega) high

private theorem gateBlocks_289_299 (b : ℕ) (low : 289 ≤ b) (high : b < 299) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock289
  · exact gateBlock290
  · exact gateBlock291
  · exact gateBlock292
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297
  · exact gateBlock298

private theorem gateBlocks_299_309 (b : ℕ) (low : 299 ≤ b) (high : b < 309) : gateBlock b=true := by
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

private theorem gateBlocks_289_309 (b : ℕ) (low : 289 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 299
  · exact gateBlocks_289_299 b low bound
  · exact gateBlocks_299_309 b (by omega) high

private theorem gateBlocks_270_309 (b : ℕ) (low : 270 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 289
  · exact gateBlocks_270_289 b low bound
  · exact gateBlocks_289_309 b (by omega) high

private theorem gateBlocks_231_309 (b : ℕ) (low : 231 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 270
  · exact gateBlocks_231_270 b low bound
  · exact gateBlocks_270_309 b (by omega) high

private theorem gateBlocks_154_309 (b : ℕ) (low : 154 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 231
  · exact gateBlocks_154_231 b low bound
  · exact gateBlocks_231_309 b (by omega) high

private theorem gateBlocks_0_309 (b : ℕ) (low : 0 ≤ b) (high : b < 309) : gateBlock b=true := by
  by_cases bound : b < 154
  · exact gateBlocks_0_154 b low bound
  · exact gateBlocks_154_309 b (by omega) high

private theorem gateBlocks_309_318 (b : ℕ) (low : 309 ≤ b) (high : b < 318) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock309
  · exact gateBlock310
  · exact gateBlock311
  · exact gateBlock312
  · exact gateBlock313
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316
  · exact gateBlock317

private theorem gateBlocks_318_328 (b : ℕ) (low : 318 ≤ b) (high : b < 328) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_309_328 (b : ℕ) (low : 309 ≤ b) (high : b < 328) : gateBlock b=true := by
  by_cases bound : b < 318
  · exact gateBlocks_309_318 b low bound
  · exact gateBlocks_318_328 b (by omega) high

private theorem gateBlocks_328_337 (b : ℕ) (low : 328 ≤ b) (high : b < 337) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock328
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331
  · exact gateBlock332
  · exact gateBlock333
  · exact gateBlock334
  · exact gateBlock335
  · exact gateBlock336

private theorem gateBlocks_337_347 (b : ℕ) (low : 337 ≤ b) (high : b < 347) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_328_347 (b : ℕ) (low : 328 ≤ b) (high : b < 347) : gateBlock b=true := by
  by_cases bound : b < 337
  · exact gateBlocks_328_337 b low bound
  · exact gateBlocks_337_347 b (by omega) high

private theorem gateBlocks_309_347 (b : ℕ) (low : 309 ≤ b) (high : b < 347) : gateBlock b=true := by
  by_cases bound : b < 328
  · exact gateBlocks_309_328 b low bound
  · exact gateBlocks_328_347 b (by omega) high

private theorem gateBlocks_347_356 (b : ℕ) (low : 347 ≤ b) (high : b < 356) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350
  · exact gateBlock351
  · exact gateBlock352
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355

private theorem gateBlocks_356_366 (b : ℕ) (low : 356 ≤ b) (high : b < 366) : gateBlock b=true := by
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
  · exact gateBlock365

private theorem gateBlocks_347_366 (b : ℕ) (low : 347 ≤ b) (high : b < 366) : gateBlock b=true := by
  by_cases bound : b < 356
  · exact gateBlocks_347_356 b low bound
  · exact gateBlocks_356_366 b (by omega) high

private theorem gateBlocks_366_376 (b : ℕ) (low : 366 ≤ b) (high : b < 376) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_376_386 (b : ℕ) (low : 376 ≤ b) (high : b < 386) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock376
  · exact gateBlock377
  · exact gateBlock378
  · exact gateBlock379
  · exact gateBlock380
  · exact gateBlock381
  · exact gateBlock382
  · exact gateBlock383
  · exact gateBlock384
  · exact gateBlock385

private theorem gateBlocks_366_386 (b : ℕ) (low : 366 ≤ b) (high : b < 386) : gateBlock b=true := by
  by_cases bound : b < 376
  · exact gateBlocks_366_376 b low bound
  · exact gateBlocks_376_386 b (by omega) high

private theorem gateBlocks_347_386 (b : ℕ) (low : 347 ≤ b) (high : b < 386) : gateBlock b=true := by
  by_cases bound : b < 366
  · exact gateBlocks_347_366 b low bound
  · exact gateBlocks_366_386 b (by omega) high

private theorem gateBlocks_309_386 (b : ℕ) (low : 309 ≤ b) (high : b < 386) : gateBlock b=true := by
  by_cases bound : b < 347
  · exact gateBlocks_309_347 b low bound
  · exact gateBlocks_347_386 b (by omega) high

private theorem gateBlocks_386_395 (b : ℕ) (low : 386 ≤ b) (high : b < 395) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock386
  · exact gateBlock387
  · exact gateBlock388
  · exact gateBlock389
  · exact gateBlock390
  · exact gateBlock391
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394

private theorem gateBlocks_395_405 (b : ℕ) (low : 395 ≤ b) (high : b < 405) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock395
  · exact gateBlock396
  · exact gateBlock397
  · exact gateBlock398
  · exact gateBlock399
  · exact gateBlock400
  · exact gateBlock401
  · exact gateBlock402
  · exact gateBlock403
  · exact gateBlock404

private theorem gateBlocks_386_405 (b : ℕ) (low : 386 ≤ b) (high : b < 405) : gateBlock b=true := by
  by_cases bound : b < 395
  · exact gateBlocks_386_395 b low bound
  · exact gateBlocks_395_405 b (by omega) high

private theorem gateBlocks_405_414 (b : ℕ) (low : 405 ≤ b) (high : b < 414) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock405
  · exact gateBlock406
  · exact gateBlock407
  · exact gateBlock408
  · exact gateBlock409
  · exact gateBlock410
  · exact gateBlock411
  · exact gateBlock412
  · exact gateBlock413

private theorem gateBlocks_414_424 (b : ℕ) (low : 414 ≤ b) (high : b < 424) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock414
  · exact gateBlock415
  · exact gateBlock416
  · exact gateBlock417
  · exact gateBlock418
  · exact gateBlock419
  · exact gateBlock420
  · exact gateBlock421
  · exact gateBlock422
  · exact gateBlock423

private theorem gateBlocks_405_424 (b : ℕ) (low : 405 ≤ b) (high : b < 424) : gateBlock b=true := by
  by_cases bound : b < 414
  · exact gateBlocks_405_414 b low bound
  · exact gateBlocks_414_424 b (by omega) high

private theorem gateBlocks_386_424 (b : ℕ) (low : 386 ≤ b) (high : b < 424) : gateBlock b=true := by
  by_cases bound : b < 405
  · exact gateBlocks_386_405 b low bound
  · exact gateBlocks_405_424 b (by omega) high

private theorem gateBlocks_424_433 (b : ℕ) (low : 424 ≤ b) (high : b < 433) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock424
  · exact gateBlock425
  · exact gateBlock426
  · exact gateBlock427
  · exact gateBlock428
  · exact gateBlock429
  · exact gateBlock430
  · exact gateBlock431
  · exact gateBlock432

private theorem gateBlocks_433_443 (b : ℕ) (low : 433 ≤ b) (high : b < 443) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439
  · exact gateBlock440
  · exact gateBlock441
  · exact gateBlock442

private theorem gateBlocks_424_443 (b : ℕ) (low : 424 ≤ b) (high : b < 443) : gateBlock b=true := by
  by_cases bound : b < 433
  · exact gateBlocks_424_433 b low bound
  · exact gateBlocks_433_443 b (by omega) high

private theorem gateBlocks_443_453 (b : ℕ) (low : 443 ≤ b) (high : b < 453) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock443
  · exact gateBlock444
  · exact gateBlock445
  · exact gateBlock446
  · exact gateBlock447
  · exact gateBlock448
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452

private theorem gateBlocks_453_463 (b : ℕ) (low : 453 ≤ b) (high : b < 463) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock453
  · exact gateBlock454
  · exact gateBlock455
  · exact gateBlock456
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462

private theorem gateBlocks_443_463 (b : ℕ) (low : 443 ≤ b) (high : b < 463) : gateBlock b=true := by
  by_cases bound : b < 453
  · exact gateBlocks_443_453 b low bound
  · exact gateBlocks_453_463 b (by omega) high

private theorem gateBlocks_424_463 (b : ℕ) (low : 424 ≤ b) (high : b < 463) : gateBlock b=true := by
  by_cases bound : b < 443
  · exact gateBlocks_424_443 b low bound
  · exact gateBlocks_443_463 b (by omega) high

private theorem gateBlocks_386_463 (b : ℕ) (low : 386 ≤ b) (high : b < 463) : gateBlock b=true := by
  by_cases bound : b < 424
  · exact gateBlocks_386_424 b low bound
  · exact gateBlocks_424_463 b (by omega) high

private theorem gateBlocks_309_463 (b : ℕ) (low : 309 ≤ b) (high : b < 463) : gateBlock b=true := by
  by_cases bound : b < 386
  · exact gateBlocks_309_386 b low bound
  · exact gateBlocks_386_463 b (by omega) high

private theorem gateBlocks_463_472 (b : ℕ) (low : 463 ≤ b) (high : b < 472) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock463
  · exact gateBlock464
  · exact gateBlock465
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470
  · exact gateBlock471

private theorem gateBlocks_472_482 (b : ℕ) (low : 472 ≤ b) (high : b < 482) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_463_482 (b : ℕ) (low : 463 ≤ b) (high : b < 482) : gateBlock b=true := by
  by_cases bound : b < 472
  · exact gateBlocks_463_472 b low bound
  · exact gateBlocks_472_482 b (by omega) high

private theorem gateBlocks_482_491 (b : ℕ) (low : 482 ≤ b) (high : b < 491) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock482
  · exact gateBlock483
  · exact gateBlock484
  · exact gateBlock485
  · exact gateBlock486
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489
  · exact gateBlock490

private theorem gateBlocks_491_501 (b : ℕ) (low : 491 ≤ b) (high : b < 501) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock491
  · exact gateBlock492
  · exact gateBlock493
  · exact gateBlock494
  · exact gateBlock495
  · exact gateBlock496
  · exact gateBlock497
  · exact gateBlock498
  · exact gateBlock499
  · exact gateBlock500

private theorem gateBlocks_482_501 (b : ℕ) (low : 482 ≤ b) (high : b < 501) : gateBlock b=true := by
  by_cases bound : b < 491
  · exact gateBlocks_482_491 b low bound
  · exact gateBlocks_491_501 b (by omega) high

private theorem gateBlocks_463_501 (b : ℕ) (low : 463 ≤ b) (high : b < 501) : gateBlock b=true := by
  by_cases bound : b < 482
  · exact gateBlocks_463_482 b low bound
  · exact gateBlocks_482_501 b (by omega) high

private theorem gateBlocks_501_510 (b : ℕ) (low : 501 ≤ b) (high : b < 510) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock501
  · exact gateBlock502
  · exact gateBlock503
  · exact gateBlock504
  · exact gateBlock505
  · exact gateBlock506
  · exact gateBlock507
  · exact gateBlock508
  · exact gateBlock509

private theorem gateBlocks_510_520 (b : ℕ) (low : 510 ≤ b) (high : b < 520) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock510
  · exact gateBlock511
  · exact gateBlock512
  · exact gateBlock513
  · exact gateBlock514
  · exact gateBlock515
  · exact gateBlock516
  · exact gateBlock517
  · exact gateBlock518
  · exact gateBlock519

private theorem gateBlocks_501_520 (b : ℕ) (low : 501 ≤ b) (high : b < 520) : gateBlock b=true := by
  by_cases bound : b < 510
  · exact gateBlocks_501_510 b low bound
  · exact gateBlocks_510_520 b (by omega) high

private theorem gateBlocks_520_530 (b : ℕ) (low : 520 ≤ b) (high : b < 530) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock520
  · exact gateBlock521
  · exact gateBlock522
  · exact gateBlock523
  · exact gateBlock524
  · exact gateBlock525
  · exact gateBlock526
  · exact gateBlock527
  · exact gateBlock528
  · exact gateBlock529

private theorem gateBlocks_530_540 (b : ℕ) (low : 530 ≤ b) (high : b < 540) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock530
  · exact gateBlock531
  · exact gateBlock532
  · exact gateBlock533
  · exact gateBlock534
  · exact gateBlock535
  · exact gateBlock536
  · exact gateBlock537
  · exact gateBlock538
  · exact gateBlock539

private theorem gateBlocks_520_540 (b : ℕ) (low : 520 ≤ b) (high : b < 540) : gateBlock b=true := by
  by_cases bound : b < 530
  · exact gateBlocks_520_530 b low bound
  · exact gateBlocks_530_540 b (by omega) high

private theorem gateBlocks_501_540 (b : ℕ) (low : 501 ≤ b) (high : b < 540) : gateBlock b=true := by
  by_cases bound : b < 520
  · exact gateBlocks_501_520 b low bound
  · exact gateBlocks_520_540 b (by omega) high

private theorem gateBlocks_463_540 (b : ℕ) (low : 463 ≤ b) (high : b < 540) : gateBlock b=true := by
  by_cases bound : b < 501
  · exact gateBlocks_463_501 b low bound
  · exact gateBlocks_501_540 b (by omega) high

private theorem gateBlocks_540_549 (b : ℕ) (low : 540 ≤ b) (high : b < 549) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock540
  · exact gateBlock541
  · exact gateBlock542
  · exact gateBlock543
  · exact gateBlock544
  · exact gateBlock545
  · exact gateBlock546
  · exact gateBlock547
  · exact gateBlock548

private theorem gateBlocks_549_559 (b : ℕ) (low : 549 ≤ b) (high : b < 559) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock549
  · exact gateBlock550
  · exact gateBlock551
  · exact gateBlock552
  · exact gateBlock553
  · exact gateBlock554
  · exact gateBlock555
  · exact gateBlock556
  · exact gateBlock557
  · exact gateBlock558

private theorem gateBlocks_540_559 (b : ℕ) (low : 540 ≤ b) (high : b < 559) : gateBlock b=true := by
  by_cases bound : b < 549
  · exact gateBlocks_540_549 b low bound
  · exact gateBlocks_549_559 b (by omega) high

private theorem gateBlocks_559_569 (b : ℕ) (low : 559 ≤ b) (high : b < 569) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock559
  · exact gateBlock560
  · exact gateBlock561
  · exact gateBlock562
  · exact gateBlock563
  · exact gateBlock564
  · exact gateBlock565
  · exact gateBlock566
  · exact gateBlock567
  · exact gateBlock568

private theorem gateBlocks_569_579 (b : ℕ) (low : 569 ≤ b) (high : b < 579) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock569
  · exact gateBlock570
  · exact gateBlock571
  · exact gateBlock572
  · exact gateBlock573
  · exact gateBlock574
  · exact gateBlock575
  · exact gateBlock576
  · exact gateBlock577
  · exact gateBlock578

private theorem gateBlocks_559_579 (b : ℕ) (low : 559 ≤ b) (high : b < 579) : gateBlock b=true := by
  by_cases bound : b < 569
  · exact gateBlocks_559_569 b low bound
  · exact gateBlocks_569_579 b (by omega) high

private theorem gateBlocks_540_579 (b : ℕ) (low : 540 ≤ b) (high : b < 579) : gateBlock b=true := by
  by_cases bound : b < 559
  · exact gateBlocks_540_559 b low bound
  · exact gateBlocks_559_579 b (by omega) high

private theorem gateBlocks_579_588 (b : ℕ) (low : 579 ≤ b) (high : b < 588) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock579
  · exact gateBlock580
  · exact gateBlock581
  · exact gateBlock582
  · exact gateBlock583
  · exact gateBlock584
  · exact gateBlock585
  · exact gateBlock586
  · exact gateBlock587

private theorem gateBlocks_588_598 (b : ℕ) (low : 588 ≤ b) (high : b < 598) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock588
  · exact gateBlock589
  · exact gateBlock590
  · exact gateBlock591
  · exact gateBlock592
  · exact gateBlock593
  · exact gateBlock594
  · exact gateBlock595
  · exact gateBlock596
  · exact gateBlock597

private theorem gateBlocks_579_598 (b : ℕ) (low : 579 ≤ b) (high : b < 598) : gateBlock b=true := by
  by_cases bound : b < 588
  · exact gateBlocks_579_588 b low bound
  · exact gateBlocks_588_598 b (by omega) high

private theorem gateBlocks_598_608 (b : ℕ) (low : 598 ≤ b) (high : b < 608) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock598
  · exact gateBlock599
  · exact gateBlock600
  · exact gateBlock601
  · exact gateBlock602
  · exact gateBlock603
  · exact gateBlock604
  · exact gateBlock605
  · exact gateBlock606
  · exact gateBlock607

private theorem gateBlocks_608_618 (b : ℕ) (low : 608 ≤ b) (high : b < 618) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock608
  · exact gateBlock609
  · exact gateBlock610
  · exact gateBlock611
  · exact gateBlock612
  · exact gateBlock613
  · exact gateBlock614
  · exact gateBlock615
  · exact gateBlock616
  · exact gateBlock617

private theorem gateBlocks_598_618 (b : ℕ) (low : 598 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 608
  · exact gateBlocks_598_608 b low bound
  · exact gateBlocks_608_618 b (by omega) high

private theorem gateBlocks_579_618 (b : ℕ) (low : 579 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 598
  · exact gateBlocks_579_598 b low bound
  · exact gateBlocks_598_618 b (by omega) high

private theorem gateBlocks_540_618 (b : ℕ) (low : 540 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 579
  · exact gateBlocks_540_579 b low bound
  · exact gateBlocks_579_618 b (by omega) high

private theorem gateBlocks_463_618 (b : ℕ) (low : 463 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 540
  · exact gateBlocks_463_540 b low bound
  · exact gateBlocks_540_618 b (by omega) high

private theorem gateBlocks_309_618 (b : ℕ) (low : 309 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 463
  · exact gateBlocks_309_463 b low bound
  · exact gateBlocks_463_618 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 618) : gateBlock b=true := by
  by_cases bound : b < 309
  · exact gateBlocks_0_309 b low bound
  · exact gateBlocks_309_618 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 4495 := hi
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible

/-- The two largest columns are omitted. List the rest from smallest to largest.
For a new size x, the smaller of the two omitted sizes cannot exceed (r-x)/2. -/
def enum : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => [[]]
  | fuel+1,lo,prev,r =>
    [] :: ((List.range (r/3+1)).filter (fun x =>
      decide (lo ≤ x ∧ (prev=0 ∨ 108 ≤ prev*x) ∧ 108 ≤ x*((r-x)/2)))).flatMap
        (fun x => (enum fuel x x (r-x)).map (x::·))

def allTails := enum (108/2) 2 0 108

def profiles : Set (List ℕ) := {s | s.sum = 108 ∧ (∀ x ∈ s, 2 ≤ x) ∧
  s.Pairwise (·≤·) ∧ s.Pairwise (fun x y => 108 ≤ x*y)}

theorem listed (s : List ℕ) (sum : s.sum=108) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 108 ≤ x*y)) : s∈profiles :=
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
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 108 ≤ prev*x))
    (sort : (s ++ [b,a]).Pairwise (·≤·))
    (large : (s ++ [b,a]).Pairwise (fun x y=> 108 ≤ x*y)) :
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
      have prod : 108 ≤ x*((x+xs.sum+b+a-x)/2) := by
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
    (108-s.sum)^2/(4*108) < width (gateData id).cap 0 0)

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
  if 2 ≤ x ∧ 108 ≤ x*((108-x)/2)
  then (enum (108/2-1) x x (108-x)).map (x::·)
  else []

def startAt (x : ℕ) : ℕ := (#[1,1,1,1,2,11,40,123,273,571,1230,2216,3122,3638,3940,4125,4242,4318,4368,4403,4427,4444,4456,4464,4471,4477,4481,4484,4486,4487,4488,4489,4490,4491,4492,4493,4494][x]?).getD 0

def checkSizes (lo len : ℕ) : Bool :=
  (List.range len).all fun i => cover (firstSizes (lo+i)) (startAt (lo+i))

theorem checkAt (lo len x : ℕ) (good : checkSizes lo len = true)
    (h : lo ≤ x) (k : x < lo+len) : cover (firstSizes x) (startAt x) = true := by
  have ok := List.all_eq_true.mp good (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at ok
  exact ok


end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group0 : checkSizes 0 9 = true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group1 : checkSizes 9 1 = true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group2 : checkSizes 10 1 = true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group3 : checkSizes 11 1 = true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group4 : checkSizes 12 2 = true := by decide +kernel

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group5 : checkSizes 14 23 = true := by decide +kernel

theorem allStarts (x : ℕ) (h : x < 37) : cover (firstSizes x) (startAt x) = true := by
  by_cases b0 : x < 9
  · exact checkAt 0 9 x group0 (by omega) (by omega)
  by_cases b1 : x < 10
  · exact checkAt 9 1 x group1 (by omega) (by omega)
  by_cases b2 : x < 11
  · exact checkAt 10 1 x group2 (by omega) (by omega)
  by_cases b3 : x < 12
  · exact checkAt 11 1 x group3 (by omega) (by omega)
  by_cases b4 : x < 14
  · exact checkAt 12 2 x group4 (by omega) (by omega)
  exact checkAt 14 23 x group5 (by omega) (by omega)


theorem launch (s : List ℕ) (mem : s∈allTails) : ∃id,rootOK s id=true := by
  change s∈enum 54 2 0 108 at mem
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

open ToroidalSide108Strong

set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [108,0,0,0,0] := by
  obtain ⟨total,two,sort,large⟩ := mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  have rev : s.reverse.sum = 108 := (List.reverse_perm s).sum_eq.trans total
  generalize h : s.reverse = w at rev ⊢
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · simp at rev
  · have ha : a = 108 := by simpa using rev
    subst a
    exact oneStart
  have split : s = t.reverse ++ [b,a] := by
    simpa using congrArg List.reverse h
  simp only [List.sum_cons] at rev
  have mass : a+b+t.sum=108 := by omega
  have len := mass_length s two
  rw [total,split,List.length_append] at len
  rw [split] at two sort large
  have m := member_enum a b (108/2) t.reverse 2 0 (by omega)
    (fun x hx => ⟨two x (List.mem_append.mpr (Or.inl hx)),Or.inl rfl⟩) sort large
  have size : t.reverse.sum+b+a=108 := by rw [(List.reverse_perm t).sum_eq]; omega
  rw [size] at m
  obtain ⟨id,hid⟩ := launch _ m
  have facts : id < gateCount ∧ (gateData id).order = t.reverse.reverse ∧
      (108-t.reverse.sum)^2/(4*108) < width (gateData id).cap 0 0 := of_decide_eq_true hid
  rw [List.reverse_reverse,(List.reverse_perm t).sum_eq] at facts
  have bal : 4*(b*a) ≤ (108-t.sum)^2 := by
    rw [show 108-t.sum = a+b by omega]
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have cost : b*a/108 ≤ (108-t.sum)^2/(4*108) := by omega
  obtain ⟨inside,rfl,wide⟩ := facts
  apply twoStart a b _ mass
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0
    (lt_of_le_of_lt (bound.trans cost) wide)

end ToroidalSide108Irreducible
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
namespace ToroidalSide108Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 108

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

end ToroidalSide108Strong
end

section
namespace ToroidalSide108Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 108 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [108,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[108,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [108,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide108Strong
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
namespace ToroidalSide108Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide108Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→108 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 108 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [108,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=108)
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
  change c.sum=108 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 108 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=108)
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

end ToroidalSide108Irreducible
end

section
namespace ToroidalSide108Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide108Strong
theorem shape108 (A : K→Finset K) (mass : (∑i,(A i).card)=108)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide108Irreducible
end
end ToroidalR8Vertical108

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical108.ToroidalSide108Irreducible.shape108
