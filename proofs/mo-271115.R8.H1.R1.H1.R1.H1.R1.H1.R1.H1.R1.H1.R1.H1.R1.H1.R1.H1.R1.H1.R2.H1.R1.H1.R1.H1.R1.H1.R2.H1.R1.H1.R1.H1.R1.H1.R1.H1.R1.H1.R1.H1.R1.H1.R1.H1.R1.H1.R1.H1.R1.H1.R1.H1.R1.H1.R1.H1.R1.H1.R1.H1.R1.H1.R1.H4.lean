import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 105 by 105 board to meet the bounds for rows of size two to four.
Start with the two largest columns and bound their overlap using their total size.
A single price can cover an interval of possible numbers of pairs.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical105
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
namespace ToroidalSide105Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (105*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 105+15 ∧ 3*(3*t+4*q) ≤ 105+8 ∧ 3*p+5*t+7*q ≤ 105+1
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

end ToroidalSide105Strong
end

section
namespace ToroidalSide105Irreducible
open ToroidalSide105Strong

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
  let y:=105-r-2*p-3*t-4*q
  [105-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=105-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 105 ∧ (q=0 ∨ bound < 105*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 105*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 105*(b*first+c*g+d*k))))

/-- Check all pair counts in [lo, hi] at once with a common price vector. -/
def spanMove (r a lo hi t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let yL:=105-r-2*lo-3*t-4*q
  let yH:=105-r-2*hi-3*t-4*q
  let (b,c,d,u):=prices
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  decide (r+2*hi+3*t+4*q ≤ 105 ∧ 2*a ≤ 105 ∧ (q=0 ∨ M < 105*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (M < 105*(d*k)) ||
      (List.range (min hi (a-k)+1)).all (fun g =>
        let W:=width nextCap (t-k+g) (q+k)
        decide (M < 105*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
          HH+105*(b*(hi-g)) < 105*(b*W+c*g+d*k))))

private theorem span_diff (a b c e f x z y w : ℕ)
    (le : x ≤ z) (diff : y = w + 2*(z-x)) :
    a*(b*y+c*x+e+f) + a*c*(z-x) = a*(b*w+c*z+e+f) + 2*a*b*(z-x) := by
  calc
    _ = a*(b*w+c*(x+(z-x))+e+f) + 2*a*b*(z-x) := by rw [diff]; ring
    _ = _ := by rw [show x+(z-x) = z by omega]

private theorem span_adjust (g p hi b W e f H HH : ℕ) (gp : g ≤ p) (ph : p ≤ hi)
    (inc : H ≤ HH+105*(b*(hi-p)))
    (less : HH+105*(b*(hi-g)) < 105*(b*W+e+f)) :
    H < 105*(b*(W-(p-g))+e+f) := by
  rw [show hi-g = (hi-p)+(p-g) by omega, Nat.mul_add b] at less
  have w := Nat.mul_le_mul_left b (show W ≤ (W-(p-g))+(p-g) by omega)
  rw [Nat.mul_add] at w
  omega

theorem span_ok (r a lo hi p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ)
    (low : lo ≤ p) (high : p ≤ hi)
    (ok : spanMove r a lo hi t q prices nextCap = true) :
    smallMove r a p t q prices nextCap = true := by
  obtain ⟨b,c,d,u⟩ := prices
  let yL:=105-r-2*lo-3*t-4*q
  let y:=105-r-2*p-3*t-4*q
  let yH:=105-r-2*hi-3*t-4*q
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let H:=a*(b*y+c*p+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  obtain ⟨top,rows⟩ := Bool.and_eq_true_iff.mp ok
  have input : r+2*hi+3*t+4*q ≤ 105 ∧ 2*a ≤ 105 ∧ (q=0 ∨ M < 105*u) :=
    of_decide_eq_true top
  have dl := span_diff a b c (d*t) (u*q) lo p yL y low (by dsimp [yL,y]; omega)
  have dh := span_diff a b c (d*t) (u*q) p hi y yH high (by dsimp [y,yH]; omega)
  have upper : H ≤ M := by
    by_cases slope : a*c ≤ 2*a*b
    · have cmp := Nat.mul_le_mul_right (p-lo) slope
      exact le_trans (show H ≤ HL by omega) (le_max_left _ _)
    · have cmp := Nat.mul_le_mul_right (hi-p) (show 2*a*b ≤ a*c by omega)
      exact le_trans (show H ≤ HH by omega) (le_max_right _ _)
  have inc : H ≤ HH+105*(b*(hi-p)) := by
    have cmp := Nat.mul_le_mul_right (b*(hi-p)) input.2.1
    rw [← Nat.mul_assoc (2*a) b (hi-p)] at cmp
    omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
  · change r+2*p+3*t+4*q ≤ 105 ∧ (q=0 ∨ H < 105*u)
    omega
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows k hk) with skip|all
  · have lt : M < 105*(d*k) := of_decide_eq_true skip
    exact Or.inl (decide_eq_true (lt_of_le_of_lt upper lt))
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro g hg
  have bound := List.mem_range.mp hg
  have ig : g ∈ List.range (min hi (a-k)+1) := List.mem_range.mpr (by omega)
  let W:=width nextCap (t-k+g) (q+k)
  have cert : M < 105*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
      HH+105*(b*(hi-g)) < 105*(b*W+c*g+d*k) :=
    of_decide_eq_true (List.all_eq_true.mp all g ig)
  apply decide_eq_true
  change min (a-k-g) y < W-(p-g) ∨ H < 105*(b*(W-(p-g))+c*g+d*k)
  rcases cert with skip|fits|adj
  · right; omega
  · have yy : y ≤ yL := by dsimp [y,yL]; omega
    left; omega
  · exact Or.inr (span_adjust g p hi b W (c*g) (d*k) H HH (by omega) high inc adj)

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((105*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(105*(e:ℤ)-a*x)+(b:ℤ)*(105*f-a*y)+(c:ℤ)*(105*g-a*p)+(d:ℤ)*(105*k-a*t)+(u:ℤ)*(105*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=105-(a+rest.sum)-2*p-3*t-4*q
  let x:=105-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 105 ∧ (q=0 ∨ bound < 105*u) := of_decide_eq_true ok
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
  have sc : 105*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((105*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 105*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 105*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [105-a,a,0,0,0]) : Wins (a::rest) [105,0,0,0,0] := by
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
  change Wins rest [105-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=105)
    (later : ∀ f : ℕ, f ≤ b*a/105 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [105,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 105-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 105*f ≤ b*a := by
    change score 4 b [105-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((105*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [105-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [105-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [105] [105,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,105,0,0,0] = true)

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
end ToroidalSide105Irreducible

end

section
namespace ToroidalSide105Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,3,0),(1,1,2,0),(1,2,1,0),(1,1,9,0),(1,1,10,0),(1,2,2,0),(1,1,8,0),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,1,1,10),(1,1,1,14),(1,2,9,0),(1,1,11,0),(1,1,1,9),(1,1,1,5),(1,2,10,0),(1,1,1,6),(1,1,1,15),(1,1,1,8),(1,1,1,17),(1,1,1,7),(1,1,1,18),(1,2,8,0),(1,2,1,15),(1,1,1,16),(1,2,1,13),(1,1,7,0),(1,2,1,14),(1,1,12,0),(1,2,7,0),(1,2,1,16),(1,1,1,19),(1,1,1,4),(1,3,2,0),(1,2,11,0),(1,1,2,13),(1,1,2,12),(1,2,6,0),(1,3,7,0),(1,2,1,12),(1,2,2,11),(1,1,2,11),(1,2,2,13),(1,2,2,14),(1,2,2,12),(1,1,2,10),(1,3,0,0),(1,2,2,10),(1,1,2,14),(1,2,2,15),(1,1,1,25),(1,1,2,9),(1,2,1,10),(1,2,1,11),(1,1,1,20),(1,2,1,17),(1,1,2,17),(1,1,1,23),(1,2,1,9),(1,1,13,0),(1,2,1,7),(1,1,1,26),(1,2,1,18),(1,2,3,13),(1,1,1,24),(1,1,1,22),(1,2,2,16),(1,1,1,21),(1,2,3,11),(1,2,1,8),(1,1,2,8),(1,2,3,16),(1,2,3,14),(1,2,3,10),(1,2,1,5),(1,1,1,34),(1,1,1,35),(1,1,1,27),(1,1,2,15),(1,2,1,6),(1,2,3,17),(1,1,0,10),(1,2,1,20),(2,3,22,0),(1,2,5,0),(1,2,12,0),(1,2,2,9),(1,1,1,36),(1,2,3,18),(1,3,2,14),(1,2,3,20),(1,1,1,29),(1,1,1,30),(2,3,16,0),(1,2,3,12),(1,3,2,16),(1,2,2,8),(1,3,2,13),(1,1,1,32),(1,2,3,15),(1,1,6,0),(2,3,18,0),(1,3,2,23),(1,3,8,0),(1,3,2,5),(1,2,2,6),(1,3,2,11),(1,3,2,25),(1,3,2,15),(1,3,2,12),(1,1,14,0),(1,1,0,9),(1,2,1,19),(1,3,2,20),(1,1,2,16),(1,3,2,18),(1,1,1,31),(1,1,1,37),(1,2,2,5),(1,1,1,42),(1,2,2,18),(2,3,20,0),(1,2,1,22),(1,3,3,11),(1,1,2,18),(1,1,2,19),(2,3,15,0),(1,3,2,17),(1,1,5,0),(1,3,2,22),(1,1,1,33),(1,1,1,54),(1,1,1,55),(1,1,1,56),(1,3,2,24),(1,1,0,4),(455,595,1,0),(1,1,1,41),(849,973,4915,0),(177,140,714,0),(1,2,2,7),(1,3,2,8),(1,3,2,10),(1,1,1,40),(630,420,1,0),(1,2,2,17),(1,1,0,8),(1,3,3,12),(90,117,225,0),(2,5,14,0),(1,3,3,13),(125,168,390,0),(25,31,83,0),(797,1019,2510,0),(114,124,347,0),(1,1,0,11),(525,525,2100,0),(1,3,3,0),(1,3,6,0),(56,81,238,0),(12,1,46,0),(363,322,1411,0),(2205,3150,5880,0),(1,3,2,21),(31,1,226,0),(1,1,1,63),(1,1,1,64),(1,1,1,65),(1,1,1,66),(1,1,1,67),(13,26,64,0),(7921,7921,31684,102529),(210,1,1260,0),(29,1,160,0),(1,1,1,109),(1,1,1,111),(1,1,1,113),(1,1,1,57),(1,1,1,53),(1,1,1,38),(1,1,1,28),(1,1,1,44),(1,1,1,45),(1,3,2,27),(65,357,211,0),(147,84,84,0),(9,61,32,0),(1,2,1,4),(700,7900,7900,7201),(285,6840,2280,3706),(450,3510,1980,3061),(595,5780,5270,5186),(1,3,2,6),(2480,17520,5840,15041),(1,2,3,6),(1,3,3,6),(750,6375,2625,4876),(770,2310,6930,4621),(700,2310,4970,4271),(630,4970,4550,4341),(1,65,35,0),(3861,21582,11682,30691),(99,13563,13563,13465),(8649,5766,93,30691),(19251,13299,13299,68263),(28551,18786,16647,99883),(4836,20646,5673,31621),(1953,29667,10323,29017),(8700,5568,5568,32017),(8874,44022,15399,65947),(435,11397,5916,10963),(2673,16605,8100,23977),(81,10287,10287,10207),(1,1,0,5),(3750,4800,1500,18901),(1,3,3,8),(2775,15900,9675,26251),(1275,27225,9075,25951),(6279,6831,69,32983),(1656,2691,552,9661),(2829,8211,13731,21805),(759,4899,4899,8281),(621,9177,4899,8557),(2457,7623,22869,20413),(693,4536,8379,7687),(441,8127,8127,7687),(277,304,157,0),(1520,1932,653,0),(191,704,352,0),(23316,28884,87,309025),(22185,25752,87,291799),(43935,56289,35670,582031),(36888,48720,40629,500599),(12615,18270,14964,172783),(41151,60639,22707,560107),(27927,61857,26274,394111),(1,2,3,25),(633,503,2480,0),(252,212,1084,0),(1733,1874,7343,0),(1022,1154,3798,0),(118,162,418,0),(55,73,297,0),(128,117,568,0),(61,81,239,0),(1157,1359,916,0),(3146,4263,2182,0),(22274,30272,86,323533),(88752,118336,86,1294129),(115068,156262,163400,1663413),(171656,253786,215086,2558845),(74132,112316,80238,1086611),(179138,424926,179654,2701003),(40334,49915,49245,721792),(1747,1767,6057,0),(764,840,2812,0),(274,239,885,0),(132,88,75,0),(249,180,159,0),(129,87,87,0),(96,62,74,0),(372,420,268,0),(87,160,61,0),(135,525,210,0),(1,67,34,0),(7938,5390,5194,31165),(19894,13916,13034,78107),(8722,11564,9996,43023),(1,3,2,7),(2744,23520,11760,32537),(98,6958,6958,6861),(3458,4550,3458,18019),(1820,7007,2366,13287),(546,15015,5096,14743),(3024,2016,84,13609),(8820,5880,4452,39817),(7728,9744,5376,41833),(7056,16464,9576,47125),(4116,24780,9912,40489),(84,6048,3024,5881),(3619,6160,7084,24333),(616,7700,3157,10011),(77,5082,5082,5006),(4200,4900,70,26811),(2940,3990,2940,19321),(1,3,3,9),(1750,12180,8120,22611),(490,12810,4270,12321),(441,2142,3654,5545),(63,1575,1575,2269),(63,2583,1197,2332),(672,3192,9576,8905),(168,1568,3248,3081),(56,3416,3416,3361),(107,96,96,0),(194,219,206,0),(157,172,178,0),(203,310,293,0),(44,63,68,0),(168,384,218,0),(50,157,74,0),(77,303,117,0),(2700,4050,5400,31501),(10620,12420,3330,108271),(9000,12510,6030,96121),(7200,11880,9990,82441),(14040,30420,17280,167671),(9540,21960,14310,114661),(1620,6480,3240,20791),(3750,5250,75,50401),(2925,3975,75,39376),(2775,4200,2775,37276),(2700,4725,2475,36901),(1350,3300,2025,19351),(2175,750,5250,30376),(45,315,1215,1666),(135,540,2205,4396),(11,13,56,0),(106,138,402,0),(11,22,50,0),(237,291,852,0),(480,807,1644,0),(1495,2099,5678,0),(853,702,3083,0),(2886,3549,3147,0),(3555,5310,4915,0),(2740,5251,3885,0),(153,370,226,0),(256,1013,503,0),(393,1,903,0),(75739,88199,89,880033),(58473,66750,13795,646497),(36045,55714,76985,455681),(116857,161624,123621,1375585),(85351,158509,127181,1082241),(216092,429069,230421,2650065),(79210,185743,146939,1042369),(33653,50735,73,502241),(21024,31901,73,316529),(40953,68255,40223,613201),(12921,73,33945,203233),(1,2,2,19),(1025,3690,41,29601),(410,1230,8282,13793),(914,942,3283,0),(60,74,223,0),(631,802,2524,0),(671,520,2448,0),(2436,2900,2407,0),(2418,3610,3400,0),(3954,6699,5552,0),(1707,6228,3114,0),(85184,100672,88,1038225),(44352,63536,88,581945),(114840,145728,79200,1413721),(67144,98912,72336,878153),(53064,88968,117304,730049),(214192,375056,234520,2778073),(38695,64610,71,645746),(3337,6177,2769,55523),(5994,5994,25812,129473),(1,2,3,22),(1312,1375,4538,0),(1371,1149,4651,0),(448,716,2546,0),(420,600,1923,0),(316,247,1179,0),(799,908,2933,0),(141,141,614,0),(308,804,1574,0),(237,188,878,0),(147,147,588,0),(63,85,288,0),(593,659,209,0),(23577,29145,87,311113),(22533,28623,87,303283),(11310,15834,8613,152947),(15051,22185,3306,206713),(26772,39054,36915,453745),(102,612,816,3097),(51,51,204,1279),(722,540,2338,0),(540,480,2310,0),(1222,1452,4482,0),(1079,1079,3709,0),(157,116,507,0),(2230,3291,3542,0),(58480,76024,86,833341),(61748,82732,86,897067),(60888,91332,42656,890531),(87290,131064,94944,1294129),(47838,54672,55744,845273),(65459,77653,63650,1152066),(2784,2784,15600,78471),(1234,1201,4503,0),(150,253,160,0),(268,1769,601,0),(1,529,265,0),(83517,55678,53447,376361),(129204,90501,77406,593641),(138516,94963,92344,625457),(366951,263452,244634,1685473),(165288,219802,156655,925769),(76727,132502,65281,455513),(5238,53835,30167,80705),(97,54417,54417,54321),(47526,31684,89,232113),(35155,25365,24030,174441),(143468,163760,101460,811681),(61499,88644,74226,393025),(48327,89979,57583,331081),(6230,17355,9167,49129),(11303,73959,24653,125313),(801,53667,17355,51265),(39366,26244,81,211249),(6723,6480,1782,40177),(109512,121986,63180,677809),(69903,96066,54513,460729),(1,3,2,9),(15552,137457,44631,213193),(81,40905,20493,40825),(15914,20732,14016,115633),(31317,50808,38982,241777),(8030,32339,39493,95777),(1606,28543,11315,37961),(73,38033,38033,37961),(5915,37635,37635,95161),(4355,49855,31785,91001),(715,90675,30225,89961),(4275,26049,41211,73873),(969,14649,14649,27361),(57,27417,13737,27361),(1421,4851,49,19289),(2891,22001,66003,63113),(147,4263,8673,8233),(49,23569,23569,23521),(300,388,471,0),(138,180,197,0),(105,179,130,0),(163,357,340,0),(137,512,209,0),(16289,17563,14196,151061),(13650,15106,13377,127401),(19383,23296,24297,189463),(13559,20020,15652,139049),(16926,26117,31304,179453),(7280,17472,12103,82629),(1001,1232,77,11551),(3465,4158,77,40195),(2079,2849,2002,24487),(4081,5852,9163,50051),(6699,10010,6468,79619),(15015,27643,30030,192655),(1463,3157,2233,18635),(3465,5775,7700,43891),(1155,77,2464,14477),(49,686,49,1947),(49,245,588,1191),(163,194,396,0),(63,78,191,0),(283,347,849,0),(202,281,600,0),(96,132,294,0),(51,66,144,0),(126,168,392,0),(55,71,169,0),(98,147,308,0),(703,836,2086,0),(447,739,1483,0),(329,446,1176,0),(132,143,132,0),(112,128,139,0),(107,160,179,0),(66,88,91,0),(39,124,69,0),(21,88,44,0),(6930,8370,2520,71191),(13860,19080,14940,148141),(2070,2970,1710,22321),(7470,13320,12960,87841),(8100,16470,13500,96661),(720,1890,1530,9181),(2400,3150,75,30901),(3750,5250,75,49651),(4875,7425,3450,64801),(2400,4050,2400,32251),(1275,2925,3000,18901),(1725,1500,3975,23701),(120,120,900,2446),(45,810,45,2191),(90,45,855,2086),(70,77,231,0),(121,138,362,0),(147,203,490,0),(20,34,71,0),(199,358,655,0),(607,709,1917,0),(1078,1501,3682,0),(1435,2415,2296,0),(2279,3376,3105,0),(200,775,354,0),(62745,87576,84105,747601),(115433,160200,127893,1354225),(33653,51319,73,496401),(20294,29930,73,299009),(40953,68255,35551,606193),(17666,33507,17666,263969),(3648,7695,22629,77553),(513,513,5130,12817),(369,6970,41,19089),(205,1025,3526,6577),(647,949,3166,0),(435,552,1373,0),(1559,1627,4916,0),(33968,39072,88,403921),(21296,25168,88,258809),(4224,5632,88,53857),(81928,101112,79200,988857),(57728,86064,69344,748001),(53064,79728,83864,683673),(152944,244288,152944,1937321),(139392,302016,232320,1898425),(156200,379984,240680,2094401),(10295,17040,71,168981),(122617,165998,208314,1904647),(11218,17324,17324,171395),(1,3,3,23),(810,4104,5994,21149),(162,54,7560,10150),(148,37,3330,5679),(1557,1813,5539,0),(1298,886,5001,0),(677,570,2548,0),(489,420,1846,0),(975,1349,4166,0),(1412,1680,5887,0),(759,819,2514,0),(253,198,1002,0),(306,162,928,0),(884,1090,679,0),(770,1810,960,0),(27753,32799,87,355483),(23838,29406,87,313201),(2871,4959,87,42283),(19401,26100,7134,253693),(7308,11136,3480,100225),(3654,5829,3915,50113),(20619,35322,19401,281359),(23490,51330,38367,336691),(1377,4794,4794,34957),(1071,4488,9129,30331),(279,370,1578,0),(613,485,2008,0),(221,189,720,0),(1120,929,3933,0),(81356,103544,86,1133997),(40678,55470,86,584973),(41280,66048,86,627457),(78862,111198,12728,1106219),(95546,156692,80238,1387267),(133214,229620,133214,1928121),(74648,73444,170452,1120925),(16348,19765,67,291518),(58357,67335,62846,1028585),(6097,5628,9782,108206),(4176,16992,16992,117706),(144,105,70,0),(707,472,471,0),(296,201,190,0),(342,233,230,0),(363,300,242,0),(482,514,337,0),(206,566,193,0),(129,809,340,0),(2,193,95,0),(4224,2688,96,21313),(23040,13824,13824,114913),(17088,12768,7488,91009),(45984,62880,54528,300961),(14016,53568,17856,124417),(4608,59520,32064,89857),(3132,2001,87,17488),(10701,7656,7656,61075),(6438,8091,6438,44371),(56115,66381,24969,370882),(47067,67860,25926,328078),(4524,9744,7221,38107),(2697,13224,6612,31582),(1131,9483,3915,16705),(174,16008,5481,15922),(1326,1092,78,8893),(18252,15912,4212,123553),(12090,13260,12090,88921),(28938,34164,14976,217387),(17862,23166,11154,135253),(10608,15210,4134,82837),(5226,27924,14664,68095),(6786,67470,26988,114661),(78,7566,3822,7489),(5727,6279,69,47611),(3933,5175,5244,34570),(6348,39192,25530,98119),(2070,39468,14766,51337),(138,69,12282,12277),(2820,9060,2820,36100),(480,4140,4140,10981),(660,10680,7560,20701),(180,11340,3900,11161),(1938,7701,1938,30691),(306,3009,4590,8569),(357,9537,9537,18361),(102,9537,4692,9334),(1218,6342,42,25282),(168,2646,7602,7435),(42,7140,14280,14239),(84,7770,7770,7687),(410,475,605,0),(195,260,317,0),(90,205,160,0),(189,666,286,0),(35061,48081,68448,305041),(50313,66123,92163,431149),(10695,16089,21390,95977),(49662,150474,67797,448633),(22194,31428,38151,218053),(4374,8748,10935,47953),(12696,15870,69,139105),(12006,15111,69,133309),(2760,4140,4485,31741),(7176,12213,15870,85285),(21045,29049,25392,230461),(107,123,284,0),(164,205,449,0),(343,454,871,0),(116,179,304,0),(70,79,167,0),(120,150,315,0),(134,198,367,0),(94,153,248,0),(467,568,1237,0),(1789,2471,4573,0),(1314,1936,3597,0),(1680,1470,2205,0),(735,840,1470,0),(976,1180,1602,0),(2850,3940,4493,0),(881,1398,1762,0),(215,452,558,0),(852,3541,1333,0),(128432,148212,151064,1121849),(141864,166428,267352,1284505),(92000,138000,192464,901785),(44068,73416,88320,440129),(46276,108284,143152,535809),(62410,74892,79,655227),(26307,36103,61778,286534),(108151,139356,45267,1136890),(49691,75129,104122,554581),(34365,34365,62568,372802),(37446,79,68651,411828),(30756,43956,66,395539),(2173,8427,53,40717),(53,9063,9063,9647),(345,356,958,0),(333,459,987,0),(31,41,93,0),(60,90,185,0),(228,300,708,0),(193,259,579,0),(157,245,499,0),(52,67,158,0),(112,160,352,0),(1497,1767,4491,0),(1065,1798,3341,0),(237,268,424,0),(175,230,305,0),(154,216,261,0),(66,107,126,0),(113,488,161,0),(15379,17108,15561,144145),(15561,17108,18109,145601),(17017,20930,24479,167805),(10556,16380,19838,111749),(25571,39403,46592,268451),(3696,4312,77,41889),(2541,4235,77,32187),(1848,2387,1386,21253),(4774,7700,10857,59907),(3003,5313,5544,37885),(3003,77,6699,37885),(147,833,49,3389),(49,1666,1666,2255),(120,140,380,0),(146,211,488,0),(55,92,191,0),(66,99,214,0),(36,50,119,0),(147,210,490,0),(34,55,120,0),(36,56,136,0),(518,666,1628,0),(1813,2535,5915,0),(56,49,63,0),(23,26,44,0),(95,138,154,0),(108,171,174,0),(62,149,166,0),(9900,11520,11070,101521),(3870,5490,4680,42481),(3510,6390,6120,41581),(5760,9900,11700,67501),(8460,17460,16920,102151),(3750,4875,75,47926),(3150,4200,75,40951),(2100,3450,3750,28651),(6375,10875,10500,86251),(7650,11325,13875,101476),(60,420,780,1561),(60,60,300,1126),(135,945,45,3601),(45,945,945,1531),(106,119,331,0),(38,61,142,0),(72,96,239,0),(18,23,60,0),(2061,2853,6842,0),(849,1132,2751,0),(841,1000,1146,0),(2092,2598,3301,0),(1966,3197,3695,0),(402,955,984,0),(330,1029,547,0),(53400,61410,22339,582417),(35333,58028,84817,447137),(84105,105376,54913,931297),(32574,61944,52599,414385),(57761,124867,115522,749025),(33069,50735,73,484721),(40953,68255,30879,599185),(50297,73730,89863,724161),(855,5016,9177,21889),(513,5130,9234,16417),(513,57,8379,15553),(1025,7954,41,30209),(1025,41,14842,30193),(454,599,1816,0),(347,456,1343,0),(1534,1808,5258,0),(292,343,1000,0),(344,382,2006,0),(1530,1641,5350,0),(1141,1272,3659,0),(85184,100672,88,1018777),(85184,108416,88,1054681),(65648,87648,97152,813825),(104368,149248,81312,1317977),(109472,150744,109472,1343409),(32384,75416,66352,451793),(55451,75615,95779,858178),(1633,2201,2911,25348),(4320,21978,24840,107458),(2160,3240,23652,56033),(3996,54,12312,84491),(2006,2116,8113,0),(2086,1864,7629,0),(1019,1019,3278,0),(191,179,743,0),(158,173,533,0),(302,293,935,0),(1079,891,4278,0),(23838,29145,87,307459),(22881,28623,87,300673),(17574,23316,6090,227593),(8526,13485,8526,115363),(21924,46893,38976,317899),(7797,10557,13662,130825),(1377,5355,9639,35857),(200,153,661,0),(342,412,1222,0),(239,275,926,0),(34572,52116,86,504907),(81356,118336,86,1184651),(53320,81356,32336,764713),(97180,158326,75336,1392169),(44376,86,96148,658503),(11859,15142,67,212592),(27202,33902,33500,483741),(663,1210,2687,0),(759,1173,3173,0),(126,84,1,0),(181,114,99,0),(82,56,56,0),(430,306,277,0),(277,194,160,0),(353,238,229,0),(915,726,600,0),(169,169,106,0),(244,342,258,0),(100,172,86,0),(115,378,144,0),(58,478,172,0),(1,135,68,0),(18620,12160,11400,105641),(17290,20520,17195,118561),(36100,46265,25840,250041),(10070,16245,15390,79801),(24035,63270,31635,213751),(8550,49115,23655,106971),(1235,20900,10830,30971),(9265,6800,85,61711),(3995,4420,4250,30601),(56355,69360,30345,441151),(19040,26265,11050,150961),(17765,31450,15130,152661),(7990,19975,13260,79391),(1105,9010,5610,20401),(1870,16490,5185,29241),(255,29835,9945,29581),(4875,5850,1950,42901),(4800,6000,2325,43351),(7500,9675,7950,67051),(9075,11925,6975,81751),(11100,18300,8025,105451),(375,2175,1500,6301),(8175,42375,25425,118951),(2400,29100,9600,45001),(75,9675,4875,9601),(845,4875,4875,16121),(1560,11375,8190,30551),(715,14235,7150,21191),(1705,5445,1705,27071),(660,2805,330,11101),(605,7315,7315,20131),(385,10010,6545,19251),(275,19195,6325,18921),(1035,4455,45,22161),(405,2340,405,9271),(315,4815,7515,14401),(45,2745,2745,5401),(45,5535,2790,5491),(175,1750,35,6951),(105,3885,11655,11551),(35,2170,4305,4271),(35,35,4095,4091),(735,525,1,0),(751,584,918,0),(1389,1686,2529,0),(1385,1729,2490,0),(727,1148,1556,0),(123798,142692,256432,923363),(84788,99734,165158,642115),(126618,164876,246186,983335),(147298,177284,265926,1124993),(1,3,3,10),(35690,41334,88644,301291),(46895,60507,94620,407199),(20667,27556,48223,184427),(20736,25920,72,201961),(19440,20736,72,186121),(15552,20736,31104,154441),(22032,72,45360,226513),(406,590,1034,0),(2,3,14,0),(2,5,16,0),(29645,41503,263033,0),(271,336,553,0),(79,96,238,0),(96,121,240,0),(422,636,1073,0),(552,643,1566,0),(128,150,260,0),(287,369,706,0),(77,133,202,0),(197,314,591,0),(85,115,240,0),(605,726,1611,0),(1797,2463,4549,0),(1250,1776,3373,0),(1135,1815,3404,0),(591,582,817,0),(313,316,488,0),(675,734,1275,0),(110,151,216,0),(429,749,1001,0),(147,352,282,0),(231,838,356,0),(34317,43710,72633,290533),(46779,60078,90117,396925),(21576,30225,46407,190465),(26226,55893,78678,270445),(14823,17010,28674,138025),(5508,6885,10935,52813),(3807,5427,8100,37909),(4455,6156,10854,46009),(6561,81,10935,63829),(12420,15732,69,139105),(13800,18699,28497,157321),(45,64,172,0),(164,205,451,0),(110,153,287,0),(130,205,385,0),(276,346,800,0),(799,1116,2099,0),(84,112,223,0),(60,75,165,0),(214,270,619,0),(77,141,267,0),(128,190,381,0),(48,64,141,0),(68,112,215,0),(98,130,293,0),(74,128,242,0),(347,460,1058,0),(1677,2120,4705,0),(483,693,1554,0),(927,1024,1638,0),(974,1124,1686,0),(1651,2339,3106,0),(939,1524,2032,0),(1575,2835,3675,0),(253,566,607,0),(118496,135424,135424,1030953),(130548,165600,265420,1200785),(135884,170568,255852,1247429),(126224,176640,248124,1199589),(29704,42028,79,324533),(61462,73075,135011,641876),(74971,97881,86505,795926),(49928,68651,99856,540203),(21804,24411,39974,237238),(5412,5940,66,66925),(5676,6732,8976,71215),(6534,66,4356,78079),(876,1015,2974,0),(334,476,1094,0),(1050,1680,3675,0),(66,81,198,0),(86,134,267,0),(170,244,499,0),(120,180,395,0),(115,150,350,0),(110,165,346,0),(50,80,165,0),(32,52,116,0),(607,837,1953,0),(1370,2012,4409,0),(357,414,552,0),(177,232,333,0),(212,285,380,0),(91,143,186,0),(133,238,306,0),(27,72,55,0),(13650,15106,13104,127401),(8645,10738,22295,87179),(13104,17563,26208,133225),(21203,32305,42406,222587),(5915,10920,12103,64611),(4235,5082,77,48203),(3927,4928,77,45739),(5621,7392,9702,65605),(7623,11011,15246,92093),(1694,1232,2387,19251),(63,83,234,0),(90,120,315,0),(60,84,207,0),(23,28,76,0),(74,92,239,0),(32,44,102,0),(18,28,64,0),(1845,2244,5851,0),(182,259,686,0),(1219,1663,4424,0),(2244,1854,7878,0),(1107,1154,3679,0),(391,530,1456,0),(2362,2782,8793,0),(1017,1262,3354,0),(326,408,1168,0),(257,278,919,0),(56,63,112,0),(203,231,336,0),(182,221,287,0),(101,148,198,0),(126,231,294,0),(60,146,136,0),(11520,14400,16920,121321),(3780,5670,6750,42121),(7740,12600,14670,88021),(2325,3075,75,29701),(3750,5250,75,49051),(2025,3300,5400,27676),(1800,2475,4725,24076),(120,300,900,2221),(180,240,660,3091),(91,119,336,0),(77,101,272,0),(103,121,341,0),(59,87,214,0),(16,1,52,0),(458,717,1783,0),(522,696,1893,0),(1861,1904,5642,0),(1269,1699,4292,0),(381,594,1491,0),(315,1,1155,0),(1235,1294,4475,0),(757,1283,2439,0),(307,528,1354,0),(324,373,1361,0),(267,282,859,0),(2120,2367,7850,0),(503,797,1870,0),(269,256,920,0),(3087,3402,4095,0),(335,549,662,0),(729,1674,1665,0),(67284,78320,22339,733361),(60609,85440,85529,716273),(115789,161090,242169,1371313),(67017,144269,134034,854401),(86508,112941,144180,999649),(18156,89,30794,210753),(18615,30295,73,274481),(4674,4674,22173,87569),(513,10146,10659,17329),(740,538,2565,0),(374,319,1617,0),(759,1072,4249,0),(2038,1576,7537,0),(435,537,1611,0),(222,200,664,0),(97,93,377,0),(177,187,687,0),(917,865,3518,0),(364,324,1609,0),(2552,3130,3576,0),(1589,2376,3163,0),(1295,2590,2955,0),(70224,77440,88,821305),(42592,54208,88,525097),(111848,144232,100144,1353881),(31737,38269,68231,488836),(22010,29039,44659,342789),(3996,3996,23490,85392),(1183,1718,5383,0),(1107,1131,3967,0),(299,381,1538,0),(119,86,443,0),(56,28,210,0),(513,574,2052,0),(180,220,260,0),(55,124,143,0),(224,587,564,0),(5916,7656,87,77257),(23229,28971,87,303805),(18618,25317,7917,241687),(14283,17457,30153,236395),(6210,8142,12903,104329),(5520,8211,11040,93565),(561,51,4284,13789),(503,409,1919,0),(321,271,1258,0),(122,104,509,0),(883,1307,4912,0),(1461,1461,5948,0),(3170,3787,4010,0),(2547,3627,3654,0),(2308,3598,4039,0),(61748,77916,86,851315),(95202,140954,32336,1338247),(26934,31423,67,474830),(1267,1560,5669,0),(312,377,1520,0),(1227,818,721,0),(923,620,620,0),(1887,1401,1185,0),(1755,2084,1316,0),(171,280,195,0),(737,2632,1003,0),(373,3018,1255,0),(3,323,160,0),(53016,35344,94,335017),(106032,70688,70688,674169),(139402,98700,104152,909921),(110544,78866,78772,709325),(61852,53016,53016,423941),(326932,388784,229736,2476431),(450636,600848,291588,3563165),(194110,295724,133010,1566511),(40796,264516,127840,585245),(11656,242144,121072,351561),(68890,55112,83,533193),(55112,62001,55112,477500),(40338,47974,17264,354245),(144669,186003,96446,1281853),(136701,199864,75447,1269071),(41334,68890,41334,399895),(84577,173470,50713,836309),(415,37682,10126,52042),(20335,156538,57602,304943),(4233,157534,53452,156124),(46656,51840,72,464113),(16848,19152,72,171073),(30528,39816,1728,316801),(39096,60768,36936,425305),(18720,90072,63072,304129),(35784,205776,129600,612217),(19728,235800,94320,404713),(144,19440,9720,19009),(19398,70516,46787,318154),(7503,49776,49776,169093),(7442,75640,65514,209353),(6222,159820,79910,233509),(4200,13800,50,82633),(6450,27550,6450,137622),(5050,28650,5050,114500),(2550,31650,31650,92401),(2350,93300,62200,184251),(1450,98250,32750,96801),(663,4329,39,21561),(156,1755,2652,6953),(1131,25779,38103,75076),(39,25779,25779,51481),(117,13767,6708,13300),(644,8344,28,33331),(196,17724,53172,52977),(84,168,9268,9263),(309,254,557,0),(642,567,1134,0),(1180,1391,2782,0),(871,1380,2167,0),(1416,2260,3374,0),(87890,101238,184616,646251),(106032,132540,185556,806521),(33276,43992,79242,260569),(126336,168448,266114,993675),(73884,114586,221652,628673),(53016,88360,141376,457029),(32900,51512,78208,277113),(32204,41168,83,273901),(34445,48223,89557,304943),(40421,7138,58847,342376),(67824,78192,123984,662113),(171,245,597,0),(420,630,1260,0),(819,1236,2580,0),(20667,34445,142429,0),(1,2,13,0),(67,70,108,0),(123,150,332,0),(101,143,307,0),(93,186,387,0),(70,115,203,0),(461,566,1059,0),(217,287,700,0),(115,164,384,0),(97,152,299,0),(68,107,229,0),(103,169,309,0),(45,64,139,0),(114,171,356,0),(65,99,216,0),(1312,1760,3808,0),(1458,2027,4299,0),(1181,1839,3839,0),(373,569,805,0),(186,241,419,0),(380,658,952,0),(280,511,738,0),(13206,14694,93,102673),(34596,43245,60543,285697),(41013,54684,92256,351913),(11997,18321,35991,111229),(25947,43245,66309,242917),(11904,18321,27156,108625),(6561,8748,81,62857),(6723,9072,16929,65449),(6561,81,10935,64153),(96,127,243,0),(106,137,318,0),(307,439,1026,0),(183,296,619,0),(49,68,141,0),(61,73,190,0),(630,840,1890,0),(172,347,679,0),(363,565,1213,0),(15123,25205,162946,0),(29,39,87,0),(50,93,165,0),(191,275,577,0),(60,91,179,0),(38,49,116,0),(59,114,206,0),(93,143,291,0),(1336,1784,3864,0),(427,1049,1587,0),(413,354,745,0),(840,735,1470,0),(359,424,848,0),(763,972,1752,0),(1735,2655,3724,0),(968,1798,2351,0),(909,1710,2502,0),(126,305,148,0),(59248,67712,92,508301),(48576,52992,92,416209),(73876,90804,184184,669761),(119784,159712,263580,1118261),(37446,49928,79,396423),(20698,33022,79,232103),(31205,43687,81133,338911),(35550,53325,78447,394369),(368,552,1443,0),(813,1188,2726,0),(790,1047,2604,0),(655,1201,2301,0),(157,253,567,0),(51,73,171,0),(138,207,482,0),(80,118,271,0),(23,35,90,0),(85,131,294,0),(21,34,75,0),(25,67,110,0),(14,21,49,0),(1689,2586,5759,0),(231,359,795,0),(507,979,1860,0),(1560,1698,5359,0),(897,1030,2753,0),(281,590,1162,0),(1337,1409,4668,0),(1049,1650,3866,0),(185,216,613,0),(224,321,790,0),(148,178,221,0),(315,405,705,0),(291,388,678,0),(174,238,348,0),(71,123,168,0),(132,285,396,0),(3185,4095,91,30941),(9464,11830,91,92093),(9555,12285,20930,93731),(12376,16107,30667,123761),(16653,22204,35854,168169),(1771,2233,77,20329),(3388,5236,77,41273),(3157,4389,8085,37577),(11627,14476,21406,136137),(132,176,484,0),(36,54,130,0),(75,112,282,0),(10,17,38,0),(16875,28125,148501,0),(96,128,358,0),(65,89,212,0),(56,87,209,0),(40,69,147,0),(5,1,18,0),(525,735,1890,0),(1021,1458,3524,0),(767,1219,2944,0),(687,1085,2455,0),(210,1,840,0),(1203,2037,5071,0),(864,1508,3429,0),(559,801,2131,0),(220,302,905,0),(327,346,1341,0),(422,558,1842,0),(325,866,1448,0),(273,309,960,0),(156,178,244,0),(63,82,167,0),(81,120,199,0),(65,101,142,0),(22,40,53,0),(70,134,188,0),(91,144,143,0),(4320,5400,90,44821),(2700,3870,8460,30241),(5580,8010,11880,61831),(2250,3000,75,28651),(3750,5250,75,48751),(1425,1725,3975,18376),(1050,1575,2700,14101),(78,104,287,0),(56,77,224,0),(71,102,275,0),(21,42,84,0),(1765,1736,5800,0),(959,910,3465,0),(332,363,1199,0),(891,1062,4079,0),(706,888,2803,0),(280,311,1045,0),(216,226,851,0),(1756,2210,7339,0),(458,880,1872,0),(2205,3150,5145,0),(1141,1929,2717,0),(338,576,795,0),(6764,9968,89,79745),(54290,81257,128427,652193),(47526,89,79210,552513),(17666,27010,73,254625),(8687,13213,38617,129649),(5548,8176,16279,81761),(171,2052,57,4609),(1746,1891,5803,0),(1933,1996,6242,0),(465,634,2127,0),(404,515,1721,0),(1196,1206,3811,0),(880,1425,3295,0),(501,763,1917,0),(232,214,681,0),(410,425,1840,0),(110,89,443,0),(1518,2043,6248,0),(2044,3066,4081,0),(2205,3780,5145,0),(559,1104,1345,0),(61952,77440,88,730049),(61952,77440,88,739025),(33792,54560,88,441321),(105160,137632,243584,1286561),(54208,92928,139392,730049),(30246,40328,71,461075),(20377,26767,54741,315028),(1080,9396,54,26657),(429,498,2097,0),(643,1088,3158,0),(349,368,1647,0),(290,315,1125,0),(214,186,921,0),(111,113,509,0),(1319,1848,5901,0),(1212,1737,5636,0),(323,392,435,0),(122,215,254,0),(413,767,1099,0),(5106,7314,69,85285),(561,4284,51,13789),(209,217,826,0),(205,192,848,0),(82,115,455,0),(1318,1394,6246,0),(210,320,975,0),(525,350,210,0),(224,150,150,0),(697,508,417,0),(1470,1120,910,0),(122,103,103,0),(993,1069,576,0),(393,491,232,0),(414,731,519,0),(101,262,131,0),(225,840,402,0),(78,803,270,0),(3,239,119,0),(23994,15531,93,166657),(57660,40362,40362,412921),(22692,17298,13020,166657),(35712,29946,29946,267841),(33666,37107,21297,275281),(79050,103323,42315,687085),(70308,96441,51615,613429),(132153,195858,79608,1180729),(46407,113274,75516,504433),(12927,42594,21297,147685),(13206,92349,41571,204973),(372,11718,7254,17857),(14985,16281,11664,143209),(25677,31104,26649,258877),(20655,25758,3402,209953),(12555,17901,9315,131545),(8505,13041,891,90397),(49329,73872,31185,514189),(32805,77031,24300,376813),(1215,10206,5589,26245),(3483,24543,14013,63181),(3321,32319,10773,57997),(567,24057,8019,22357),(1035,11385,6624,28981),(11937,81075,48645,231289),(1518,21597,8280,35605),(207,17871,9039,17665),(1,3,2,19),(3762,13851,4047,71257),(3534,15105,13053,72373),(513,3534,3876,13453),(855,10260,9633,28501),(570,16644,9804,25993),(1035,4635,45,27673),(135,945,1755,4609),(360,2475,180,9805),(585,11745,11745,33481),(45,3015,1845,5041),(585,32265,10755,31681),(759,7029,33,35077),(165,1848,165,7333),(33,1947,3003,5677),(33,4059,4059,8053),(33,33,1287,2557),(42,1176,21,4681),(63,63,5061,5053),(21,63,1785,1777),(84,84,210,0),(423,456,1053,0),(116,155,309,0),(192,280,515,0),(360,552,910,0),(280,511,746,0),(6138,6975,93,47989),(20181,25947,60543,170749),(17298,23064,51894,151033),(7812,11718,25947,72541),(11178,12312,81,103033),(6075,10125,25839,63829),(4050,5103,11907,40177),(12150,14013,17253,113725),(1782,2592,3321,17497),(175,210,490,0),(69,97,263,0),(77,110,275,0),(234,359,786,0),(1037,1247,3078,0),(643,971,2432,0),(1050,1470,3675,0),(894,1308,3129,0),(135,225,483,0),(210,1,735,0),(33,53,129,0),(51,80,175,0),(95,152,339,0),(27,36,108,0),(27,45,111,0),(42,74,148,0),(80,117,248,0),(1182,1715,3971,0),(446,644,1436,0),(746,1169,2570,0),(366,549,1531,0),(353,498,1184,0),(1349,2123,5301,0),(987,1525,3723,0),(461,594,1593,0),(219,311,741,0),(710,609,1316,0),(982,1147,2455,0),(1057,1359,2741,0),(1046,1482,2833,0),(29624,33856,92,253553),(48576,52256,92,413817),(79948,102304,224572,734345),(47196,62928,135424,447305),(56488,77924,164772,550161),(37446,43687,79,387180),(45820,57275,137144,491934),(24964,31205,74892,274210),(18723,24964,37446,202320),(9638,14457,19750,105782),(525,735,1785,0),(919,1129,3065,0),(345,510,1220,0),(1039,1280,3212,0),(848,1212,2803,0),(36,57,150,0),(34,44,143,0),(81,114,276,0),(82,109,285,0),(75,100,257,0),(100,138,324,0),(25,34,83,0),(21,1,70,0),(1102,1241,3613,0),(1383,1560,4357,0),(612,1093,2360,0),(832,1165,2903,0),(1084,1208,4523,0),(864,917,3426,0),(383,702,1418,0),(182,171,688,0),(284,243,1025,0),(1362,1474,3880,0),(593,771,2698,0),(363,520,1509,0),(298,299,1126,0),(148,176,298,0),(197,257,534,0),(227,310,547,0),(42,72,101,0),(75,135,195,0),(4732,5915,91,45319),(9464,11830,91,91729),(13195,15106,33670,127037),(7098,9464,21294,73165),(8736,12194,26117,92639),(1309,1540,77,14939),(3388,4235,11011,40195),(1386,1771,2618,16325),(189,63,63,2633),(90,120,345,0),(31,46,119,0),(42,56,161,0),(79,119,304,0),(39,45,156,0),(18,23,71,0),(1813,1796,6151,0),(436,624,1639,0),(1074,1602,4389,0),(577,751,2798,0),(127,148,487,0),(469,544,1834,0),(265,301,1050,0),(175,175,700,0),(1604,2020,6131,0),(117,143,312,0),(51,75,137,0),(40,67,121,0),(48,77,117,0),(62,116,144,0),(900,1080,90,9181),(4590,6210,13500,50131),(6210,10080,22230,74881),(2250,2625,75,28126),(75,98,314,0),(75,102,321,0),(24,36,105,0),(12,24,57,0),(949,1144,4522,0),(1180,1552,5035,0),(328,458,1456,0),(99,200,497,0),(1890,2730,7980,0),(760,1209,3550,0),(329,535,1522,0),(489,657,1970,0),(335,288,1336,0),(110,105,435,0),(1089,1055,4183,0),(871,1405,2270,0),(630,1050,1575,0),(36312,45568,89,398721),(22072,24386,89,236385),(57939,69153,131987,643649),(91403,118548,202742,1048065),(128338,178445,385014,1543617),(27145,50374,86152,353153),(36045,50285,90958,437169),(34087,56159,98968,435745),(27302,30952,73,371425),(21316,26645,69277,302513),(24966,17739,53217,346897),(1130,1354,4436,0),(1519,1881,6574,0),(462,601,2064,0),(531,634,3117,0),(1186,1628,4735,0),(349,349,1604,0),(325,361,1442,0),(201,236,873,0),(117,117,530,0),(1024,1771,4256,0),(1155,1680,5145,0),(1780,2046,2920,0),(2248,3091,5338,0),(1005,1675,2836,0),(1179,2022,2785,0),(679,1267,1630,0),(46992,57376,88,547537),(30976,38720,88,368017),(63976,79024,191928,776425),(23004,26341,71,341582),(5964,5112,17679,90526),(3834,3834,11005,60351),(772,1158,3380,0),(948,981,4530,0),(121,187,627,0),(253,291,1082,0),(108,84,468,0),(110,86,558,0),(1103,1093,5421,0),(280,310,1370,0),(105,150,295,0),(236,338,589,0),(13920,16356,87,171217),(24360,29406,87,305893),(11310,15834,29667,149815),(4554,4416,13041,75763),(327,318,1444,0),(156,189,742,0),(516,376,348,0),(1950,1322,1289,0),(2835,2205,1890,0),(2082,2291,1501,0),(3510,4182,2096,0),(2701,4080,1657,0),(1116,2328,1383,0),(1971,5730,2865,0),(581,2466,903,0),(399,3649,1510,0),(1,859,430,0),(130732,142876,98716,1199589),(285568,365424,226412,2700569),(92460,129628,76820,911353),(112056,175628,78660,1108693),(361928,620264,277288,3724345),(171120,440772,293848,2049945),(22540,82984,41492,288237),(39192,303232,147384,684113),(12512,273056,130640,392289),(41475,46057,79,451881),(62410,74892,79,706577),(12403,14773,79,141727),(26544,35392,22041,305020),(58223,78368,6636,670632),(6873,10507,7505,82161),(42107,62173,5372,487826),(14062,29467,11218,176645),(41001,193550,119922,692199),(19987,146308,73154,378964),(19987,203820,67940,367667),(6399,182016,59250,175618),(9240,35244,18612,164841),(44220,249150,199320,952381),(16368,122562,75174,359503),(11352,171930,60192,273703),(66,66,1782,3537),(20670,71020,47223,461774),(11236,46216,46481,268139),(13568,73776,39591,332190),(5035,41658,45686,162605),(9434,117660,78440,310051),(5035,123119,39697,157782),(2200,13560,40,81251),(3840,28120,3840,140505),(1640,14600,1640,58319),(1160,33400,33400,96721),(1160,46080,30720,91001),(2200,40,29680,88986),(594,9504,27,47477),(1161,19683,1161,78690),(81,20763,31104,62128),(135,405,7047,14080),(14,2562,14,10245),(14,14,10752,10752),(14,14,10934,10934),(14,14,11116,11116),(465,527,1302,0),(409,589,1373,0),(1065,1775,3613,0),(24656,31648,92,218869),(67712,84640,92,602785),(65780,89148,216568,615941),(63112,85284,192740,600393),(17572,29716,73416,192557),(13588,16827,79,141727),(263,322,993,0),(777,1008,3003,0),(695,1123,2942,0),(473,603,1892,0),(591,845,2364,0),(250,491,994,0),(25392,42320,171029,0),(45,71,185,0),(105,156,476,0),(44,58,184,0),(23,34,93,0),(33,57,144,0),(38,46,152,0),(23,35,94,0),(1909,1859,6528,0),(533,703,2454,0),(315,315,1260,0),(1057,1450,4438,0),(851,1355,3219,0),(684,845,2736,0),(261,327,1205,0),(271,323,1046,0),(169,223,676,0),(634,1262,3090,0),(103,135,323,0),(36,50,112,0),(118,172,361,0),(50,86,199,0),(2002,2730,91,19657),(7280,7826,91,67341),(8372,11739,29029,85905),(5824,8281,18655,60971),(4914,7826,17836,54601),(1848,2310,77,21253),(120,145,480,0),(54,81,238,0),(119,163,493,0),(46,23,184,0),(32,61,171,0),(48,74,209,0),(27,45,118,0),(11,13,46,0),(1182,1642,5446,0),(267,474,1228,0),(344,612,1637,0),(404,559,2309,0),(1090,1530,4415,0),(312,564,1368,0),(230,264,853,0),(223,265,802,0),(132,127,532,0),(1317,1666,5478,0),(63,73,174,0),(88,108,278,0),(18,27,60,0),(41,67,139,0),(55,96,165,0),(47,80,141,0),(4320,5400,90,44461),(3150,4770,12240,35731),(7740,9810,20160,83701),(4500,7290,18000,54721),(675,825,75,8476),(38,57,153,0),(78,108,340,0),(48,72,216,0),(671,1059,2803,0),(1125,1617,4970,0),(486,727,2184,0),(1445,1820,5565,0),(219,357,1075,0),(182,247,867,0),(351,467,1326,0),(155,205,730,0),(41,61,185,0),(876,1555,4124,0),(840,949,3986,0),(1106,1569,3605,0),(1470,2310,4725,0),(342,531,1080,0),(63368,79210,89,692065),(22428,24564,89,239233),(56070,68886,151300,629409),(11899,15549,73,164689),(918,1096,4734,0),(1157,1342,4867,0),(283,499,1415,0),(1334,1732,5782,0),(318,435,1478,0),(132,252,660,0),(243,319,977,0),(142,126,662,0),(1108,1282,4846,0),(226,291,1130,0),(1814,2258,3812,0),(1772,2467,4743,0),(1061,1812,3619,0),(61952,77440,88,724065),(33616,48048,88,412897),(75416,101728,251856,935001),(4970,7455,17040,78456),(1111,1245,5634,0),(684,1158,3458,0),(232,272,1179,0),(121,173,583,0),(321,409,622,0),(96,139,273,0),(44,76,165,0),(20184,25230,87,251605),(24621,29667,87,307981),(14007,19662,35670,184267),(4698,6786,14007,63685),(8700,9135,28275,122671),(4761,6348,69,78661),(2001,3036,6003,33949),(160,224,825,0),(40,82,223,0),(135,90,1,0),(146,98,26,0),(159,103,100,0),(294,231,196,0),(168,151,117,0),(165,190,130,0),(118,153,102,0),(321,531,207,0),(252,539,357,0),(60,180,90,0),(75,340,138,0),(36,384,126,0),(1,133,67,0),(7007,4914,91,58787),(6734,9828,6097,75713),(16380,18200,17290,161981),(18473,22750,15379,189463),(8736,11830,5551,92639),(20566,29393,16835,218765),(21840,35763,15015,242971),(21294,36673,14196,234053),(3003,6552,2821,35491),(6188,26208,16562,91001),(5460,39949,14651,84085),(1183,17108,6097,22023),(5621,7392,77,72227),(4235,5929,77,56057),(8624,12628,3157,112575),(1925,3311,1232,26027),(12320,24255,7931,169247),(8778,26873,11011,132091),(2772,13167,8932,50821),(77,2541,2310,5545),(1463,15246,5082,27567),(1155,77,8701,25999),(3780,13230,3654,72577),(2394,10584,5292,49365),(315,2646,2457,9451),(4347,35595,21357,105337),(1638,23121,9009,39537),(833,2646,49,20931),(1862,7791,6517,51787),(1470,7938,3234,42253),(1029,6958,6419,33307),(294,3038,3038,11565),(147,2646,1960,6665),(392,49,2842,11257),(210,1890,35,11257),(385,3885,385,19349),(35,490,175,1891),(105,4095,4095,12181),(245,245,4095,12237),(245,35,4165,12447),(63,2331,21,11635),(21,630,42,2493),(21,21,1260,2507),(21,21,1281,2549),(21,21,1302,2591),(1,1,1,121),(1,1,1,123),(1,1,1,125),(1,1,1,127),(119,153,428,0),(123,159,378,0),(50,72,164,0),(119,181,391,0),(131,234,462,0),(7098,9464,91,68797),(8281,11830,33124,85541),(6643,8554,20020,66613),(3731,5733,14378,40223),(5278,6370,12376,52417),(4732,8281,22477,55511),(4277,8008,18473,50051),(2821,4732,10465,32215),(66,115,247,0),(86,135,378,0),(16,26,79,0),(88,126,378,0),(15,1,60,0),(15,25,83,0),(70,112,315,0),(26,48,112,0),(331,486,1873,0),(631,877,2631,0),(238,441,1197,0),(224,442,1530,0),(948,1422,4081,0),(366,646,1636,0),(436,562,1856,0),(163,179,767,0),(917,1317,3858,0),(534,902,2504,0),(26,33,75,0),(75,92,247,0),(98,140,343,0),(53,87,179,0),(33,55,117,0),(1620,2160,90,16921),(3780,5400,15120,42031),(900,1440,10080,11431),(1440,2340,5940,17011),(2520,3060,5760,27001),(1890,3240,8910,23671),(1710,2430,5670,19801),(630,1170,2520,7921),(42,63,189,0),(28,41,130,0),(17,31,106,0),(5,11,24,0),(566,849,2472,0),(1059,1494,4914,0),(162,238,724,0),(490,816,2545,0),(945,1159,4301,0),(287,313,1293,0),(203,222,905,0),(1299,1695,5988,0),(191,291,920,0),(903,1290,3335,0),(789,1095,2352,0),(493,751,1495,0),(305,533,1047,0),(17444,25632,89,199361),(36223,50641,137149,424353),(13973,21360,113742,179425),(23763,38003,85618,294769),(21805,37914,96743,289073),(1394,1385,5469,0),(930,1082,4248,0),(732,1308,3513,0),(738,935,3572,0),(260,312,1170,0),(129,201,618,0),(715,907,2123,0),(840,1155,2940,0),(1374,2061,4338,0),(943,1441,3086,0),(25872,38720,88,317153),(54208,77440,216832,683673),(54208,77440,216832,689657),(20064,34848,85008,273769),(31680,60192,166496,466753),(724,1209,3713,0),(123,183,615,0),(579,684,3197,0),(154,170,801,0),(226,349,816,0),(146,211,476,0),(387,594,1407,0),(167,276,545,0),(7221,11397,87,95527),(13485,18531,48807,178525),(12441,15312,32538,160777),(8091,12093,31929,112753),(6786,8700,15312,88741),(5481,4959,21402,79867),(172,244,921,0),(31,62,178,0),(21,14,1,0),(90,60,57,0),(126,152,76,0),(97,116,83,0),(124,176,90,0),(70,168,105,0),(99,342,159,0),(77,392,147,0),(31,288,119,0),(1,1,28,0),(2700,2160,90,25741),(6570,8550,14130,79471),(12780,14760,8280,138961),(2340,2790,2520,26371),(13410,18540,14580,160201),(10350,13860,10170,118531),(6300,9180,9900,76681),(2880,4500,2880,34291),(9990,16740,9450,121951),(6210,16470,4590,81721),(5670,17910,12060,83161),(1350,7380,3870,22231),(2430,18090,6030,37351),(90,90,450,1591),(2475,3750,75,36751),(4650,16350,5325,77506),(825,6000,3450,19051),(3600,14550,13050,65131),(420,1620,1320,9976),(2640,10140,4320,57286),(1440,7020,2580,31516),(300,1440,2400,8356),(420,840,1860,9091),(315,1260,45,9871),(630,3060,3060,20731),(630,3870,1530,20521),(360,2610,45,10366),(180,180,1395,5461),(90,360,765,2941),(315,45,2700,10696),(150,1710,30,10186),(150,1770,150,8776),(90,90,1830,5446),(90,30,1860,5536),(77,91,238,0),(49,63,196,0),(86,117,344,0),(37,57,144,0),(42,70,168,0),(3780,5400,18900,42391),(3780,5400,18900,42751),(2520,3780,10260,29251),(1800,2880,8100,22051),(47,63,245,0),(29,43,145,0),(15,29,74,0),(816,1102,4376,0),(279,393,1395,0),(789,1072,4018,0),(297,276,1485,0),(54,74,371,0),(70,1,350,0),(378,579,1512,0),(1278,1793,5112,0),(491,704,1835,0),(179,290,671,0),(315,525,1050,0),(16198,24386,89,185121),(8455,12193,43076,101105),(55447,79210,277235,666433),(23051,35867,110093,291921),(27590,36490,84105,327521),(11926,16910,46636,150945),(626,967,3284,0),(162,298,810,0),(700,883,3764,0),(596,772,3029,0),(170,160,835,0),(721,977,2884,0),(670,1005,2475,0),(497,681,1788,0),(562,888,2248,0),(44352,60192,88,525097),(42240,58432,211200,534073),(54208,77440,271040,695641),(12496,18744,58784,167553),(37488,28864,132704,484705),(13816,15928,57728,194481),(491,698,2783,0),(113,202,622,0),(14,1,77,0),(131,193,1,0),(175,225,300,0),(234,355,936,0),(178,239,607,0),(442,675,1768,0),(210,276,676,0),(10440,15747,87,135199),(13746,19053,64641,184267),(12789,16008,48111,168085),(7395,9135,30885,101791),(3132,4350,14529,46459),(696,87,2871,10441),(202,344,1083,0),(186,249,1058,0),(338,439,1352,0),(124,186,353,0),(189,251,579,0),(176,241,635,0),(1178,1398,4233,0),(940,1154,3760,0),(564,634,2256,0),(496,329,307,0),(789,652,131,0),(664,527,641,0),(431,384,377,0),(1160,1327,893,0),(213,267,213,0),(3500,4590,2216,0),(1545,2398,1525,0),(819,2149,1435,0),(187,669,349,0),(342,1837,797,0),(318,2941,1313,0),(32485,29637,89,350305),(127537,137238,112763,1476689),(108224,122197,156195,1301537),(133144,167676,148541,1670353),(110894,150499,87131,1388401),(116590,167676,69331,1492353),(73425,109648,92293,952657),(168032,380030,110894,2301185),(84105,248933,64525,1213249),(35867,122108,81524,569601),(35511,172482,86241,568177),(43076,281863,101193,648065),(48910,157169,42267,880801),(56648,210897,82709,1038449),(8979,61247,35843,209073),(2109,6327,2109,50321),(9006,36993,20463,233601),(15732,75297,18867,402305),(11970,66405,36765,319281),(11685,11685,54777,273681),(2337,11685,11913,59361),(10773,57,53865,269137),(943,4551,41,36225),(9266,55801,43911,372065),(6888,54817,21115,292673),(1025,9512,4100,42049),(1025,1025,9881,39425),(1025,41,10045,40081),(225,3825,25,22897),(1125,22825,1125,114081),(1,1,1,114),(1,1,1,116),(410,559,2057,0),(1109,1611,4327,0),(527,766,1963,0),(356,674,1607,0),(51175,73514,267089,613745),(41741,52955,159844,485585),(43877,43610,228463,514065),(50374,58295,194643,602353),(23140,24742,89445,286225),(719,1228,3909,0),(646,945,3436,0),(202,275,1046,0),(718,1226,3841,0),(262,534,1515,0),(210,1,1155,0),(49,85,225,0),(93,186,539,0),(53,1,249,0),(772,1158,3703,0),(806,1294,3419,0),(497,758,1942,0),(1365,2205,5670,0),(27544,45232,160424,363529),(46464,61952,247808,595409),(18216,23408,75768,234873),(21736,25256,93192,294713),(735,1260,4305,0),(525,840,3045,0),(131,262,809,0),(93,174,516,0),(442,491,1600,0),(79,178,414,0),(148,182,438,0),(172,276,725,0),(1700,2391,8500,0),(1220,2094,6041,0),(851,1084,2815,0),(1184,1843,4931,0),(144,179,585,0),(319,404,1005,0),(295,378,1180,0),(113,162,519,0),(27,50,171,0),(81,113,278,0),(50,67,185,0),(23,43,113,0),(1826,2113,5693,0),(828,1312,4000,0),(864,793,2810,0),(554,435,290,0),(3407,3582,2529,0),(2486,3152,1906,0),(1391,1903,1391,0),(3533,4852,2102,0),(3440,5919,2219,0),(1556,4280,2723,0),(1497,6174,3087,0),(607,3450,1150,0),(301,2859,953,0),(51920,58784,88,659737),(23232,27104,88,302193),(92928,116160,88,1252153),(24464,38016,88,359041),(131384,156112,150568,1693473),(84216,108856,97592,1129481),(177584,245520,218592,2460921),(100936,148280,73832,1383801),(106392,179168,67760,1531905),(101728,169752,128304,1457105),(240856,583000,169048,3569457),(128920,390808,113432,1980705),(13904,95832,63888,308177),(1,3,3,17),(68941,233022,86975,1365237),(24424,107494,17111,470816),(11502,11502,36281,217363),(1917,23004,7313,43555),(21797,71,71284,427398),(16146,49626,54,446336),(15066,51462,15066,411418),(17604,79002,26838,501348),(30294,152442,54486,863941),(9990,9990,55134,275486),(9990,54,56052,280076),(740,4440,37,35361),(2220,11988,35890,107679),(1036,8843,35261,79374),(1,1,1,58),(1,1,1,346),(1,1,1,352),(1,1,1,358),(1,1,1,363),(1011,1275,4647,0),(1890,2730,8085,0),(1456,2087,6034,0),(872,1561,3967,0),(19976,28600,129360,258809),(66968,44088,228888,785401),(16896,19184,67584,213929),(445,686,2574,0),(280,420,1680,0),(70,1,385,0),(321,423,1813,0),(445,637,1753,0),(309,450,1284,0),(247,414,1141,0),(2244,2725,10065,0),(1226,1867,4565,0),(416,658,1797,0),(793,1347,3465,0),(253,277,926,0),(173,270,730,0),(161,219,673,0),(88,151,422,0),(79,96,321,0),(85,120,365,0),(26,31,121,0),(720,893,4213,0),(416,553,1509,0),(742,1043,2919,0),(420,315,1,0),(1148,1340,415,0),(89,109,68,0),(403,530,188,0),(223,320,167,0),(1300,2074,911,0),(706,1621,530,0),(125,484,250,0),(113,639,226,0),(5916,6960,87,81433),(4437,6090,87,65251),(8178,12006,87,124237),(12441,21576,87,202015),(30450,40890,36105,441091),(37149,53418,46632,555409),(22272,36714,22359,341389),(54636,117711,40803,855559),(36975,92742,31494,587773),(20271,66120,16791,325207),(7935,24978,15939,174007),(8694,34500,4968,183925),(1173,1173,4209,24949),(1173,69,4278,25363),(1581,5661,51,50671),(561,2346,2244,18505),(1122,2958,8772,35029),(1,1,1,39),(1,1,1,80),(1,1,1,81),(1,1,1,79),(252,323,1014,0),(511,688,2121,0),(278,417,1121,0),(77,153,373,0),(1605,1990,8025,0),(1305,1980,6255,0),(1108,1662,4973,0),(315,525,1470,0),(227,297,855,0),(189,289,990,0),(152,228,695,0),(57,76,262,0),(61,81,258,0),(30,45,145,0),(1847,2197,2305,0),(4460,5205,2435,0),(3596,5033,2467,0),(1399,1914,923,0),(5070,8014,4020,0),(3932,10040,2965,0),(327,1072,670,0),(593,2345,1162,0),(669,3990,1338,0),(36292,45580,86,544123),(15996,23220,86,254905),(88752,125732,86,1413411),(44376,66564,86,725497),(84710,122722,127194,1341515),(126506,197972,194962,2068645),(159616,291368,113864,2650349),(16082,36808,15738,272879),(158584,493468,125044,2758193),(101910,340904,94256,1717335),(1,3,3,19),(1,2,3,19),(1,3,2,26),(12528,51120,48,459820),(1,1,1,43),(1,1,1,46),(1174,1613,6239,0),(2139,2390,9670,0),(540,713,3349,0),(395,597,1823,0),(210,420,1050,0),(198,281,904,0),(15,22,95,0),(71,109,303,0),(105,130,495,0),(31,42,183,0),(81,145,44,0),(318,383,311,0),(696,902,414,0),(505,742,387,0),(281,722,254,0),(290,967,659,0),(69,318,159,0),(66,408,153,0),(8670,12580,85,146201),(3145,5270,85,56101),(6120,11560,85,114241),(26095,43180,31365,456621),(10625,20230,8670,188701),(6885,14620,6970,123761),(26010,66385,29070,476681),(30600,100980,19125,553861),(230,308,1157,0),(131,188,668,0),(41,62,269,0),(36,55,262,0),(86,93,403,0),(42,37,1,0),(34,40,39,0),(42,49,52,0),(57,74,62,0),(220,304,134,0),(140,224,90,0),(228,506,177,0),(202,591,159,0),(52,200,125,0),(30,131,63,0),(4032,6384,84,74341),(1512,2352,84,27889),(1,2,1,21),(3276,5796,5208,61909),(5544,11424,2520,104749),(5628,12768,7308,108781),(9576,27552,6384,183877),(5460,14196,8400,103321),(756,378,252,15163),(1,1,1,68),(1,1,1,69),(11,18,126,0),(38,48,216,0),(15,19,93,0),(1365,1785,1,0),(669,1026,1,0),(1536,2176,2353,0),(319,375,1,0),(141,229,35,0),(228,299,1,0),(262,393,66,0),(513,915,1,0),(981,1644,1089,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xe00100012001400000000000000000000000000000000000f0011001300140016000000000000000000000000000000100012001300150017001800000000000000000000000e001100120014001600170019001b0000000000000000001000110013001500160018001a001b001d000000000000001000120014001500170019001a001c001e001f0000000f001100130014001600180019001b001d001e00200022001000120013001500170018001a001c001d001f002100220024,0x0,0⟩,
  ⟨[3],0x19,0x0,0⟩,
  ⟨[4],0x34503070289024b020d01cf01910153011500d8009b005e0021,0xbc000140000000003000000000000000000000000000000000000000000000,0⟩,
  ⟨[27,4],0xe,0x140,2⟩,
  ⟨[28,4],0xd,0x0,2⟩,
  ⟨[29,4],0xd,0x0,2⟩,
  ⟨[30,4],0xd,0x0,2⟩,
  ⟨[31,4],0xc,0x0,2⟩,
  ⟨[32,4],0xc,0x0,2⟩,
  ⟨[33,4],0xc,0x0,2⟩,
  ⟨[5],0x180317c51787174900000000000000000000000000000000170416c61688164b15ce0000000000000000000000000000158515471509148c144f13d100000000000000000000138413461308128a120d1190111210950000000000000000104510070fc90f4b0ece0e510dd30d560cd80000000000000c860c480c0a0b8c0b0f0a920a1409970919089c00000843080807ca074c06ce065005d3055504d8045a03dd035f030702ca028c024e021001d201940156011900db009e00600021,0x32c00ca0032400530032000c700318004e0005000120831400c4001e8004e0022cb0120005000120430c006c001e8007a00090901200090b01200090d01200090f0120009110c2001b0004e0013800241c04800242404800242c04800243404800243c048002444304006c00138008b00090501200090701200090901200090b01200090d01200090f0120009110c0001b000bf0004800240404800240c04800241404800241c04800242404800242c04800243404800243c0480024442f800050001400000000000000000000000000000000000000bd000000,0⟩,
  ⟨[21,5],0x243020501c70189014b010d00cf00910013,0x400010000500014000500014000500014000500000f,10⟩,
  ⟨[21,21,5],0x9,0x0,11⟩,
  ⟨[22,21,5],0x8,0x0,11⟩,
  ⟨[23,21,5],0x8,0x0,11⟩,
  ⟨[24,21,5],0x8,0x0,11⟩]
def gateData1 : Array RowGate := #[
  ⟨[25,21,5],0x7,0x0,11⟩,
  ⟨[26,21,5],0x7,0x0,11⟩,
  ⟨[22,5],0x20401c60188014a010c00ce00900012,0x4000140005000140005000140005000010,10⟩,
  ⟨[22,22,5],0x8,0x0,18⟩,
  ⟨[23,22,5],0x8,0x0,18⟩,
  ⟨[24,22,5],0x7,0x0,18⟩,
  ⟨[25,22,5],0x7,0x0,18⟩,
  ⟨[26,22,5],0x7,0x0,18⟩,
  ⟨[23,5],0x1850147010900cb008d004f0011,0x4000140005000140005000140,10⟩,
  ⟨[23,23,5],0x7,0x0,24⟩,
  ⟨[24,23,5],0x7,0x0,24⟩,
  ⟨[25,23,5],0x7,0x0,24⟩,
  ⟨[24,5],0x1c501870149010b00cd008f0011,0x100005000140005000140000002303,10⟩,
  ⟨[24,24,5],0x7,0x0,28⟩,
  ⟨[25,24,5],0x7,0x0,28⟩,
  ⟨[25,5],0x146010800ca008c004e0010,0x5000140005000140,10⟩]
def gateData2 : Array RowGate := #[
  ⟨[25,25,5],0x6,0x0,31⟩,
  ⟨[26,5],0xe,0x140,10⟩,
  ⟨[27,5],0xd,0x0,10⟩,
  ⟨[28,5],0xd,0x0,10⟩,
  ⟨[29,5],0xd,0x0,10⟩,
  ⟨[30,5],0xc,0x0,10⟩,
  ⟨[31,5],0xc,0x0,10⟩,
  ⟨[32,5],0xc,0x0,10⟩,
  ⟨[33,5],0xb,0x0,10⟩,
  ⟨[6],0x1c051bc71b8a1b4d000000000000000000000000000000001b061aca1a8c1a0f199100000000000000000000000000001949190b18cd1850179216d4000000000000000000001687164a160d15cf155114d3141513570000000000000000130912cb128e125011d2115410d610180f590000000000000f0a0ecc0e8e0e500dd30d550c970bd90b5a0a9c00000a460a0b09ce095108d308150756069805da051b045d039f034a030c02ce0252021401d401960159011a00dc009e005f0021,0x39400e40038c00400038800e10038000400037ce0400037900dd0037000db0010000da3c10000d938048f0180005050124436000d7001b4006d0014c001228050001230060001404048e0180005030124035800d5001b4006d0014c00121c05000122405000122c05000123435170180005010123c34c00d200138005300050001210050001218050001220345601400048a0d06005000123005000123833db0ce00334004e00138002438048002440050001204091201400048302450050001214091601400048702460050001224091a01400048b02470050001234091e0cc000940005000140000300000000000000000000000000000000000000000,0⟩,
  ⟨[18,6],0xe820dc40000000000000000000000000000000000000d420d040c460b8700000000000000000000000000000b410b040a86098808c907ca000000000000000007820744070606c8068a064c058e04d004120000000003c103850347030902cb028d020f0191011300930015,0x500013c105b00140104f0c0f40045043c00044000f42045140d80044080f440170005c00190005c2023000641017100f06023000643017180e800230406450172012c004b0018c00ef0006c001b0008800ee303b4d022003b0e0eb3c08800ea403a51004003a000250001400050001400040039c900500398f00500000d00000000a000000006,41⟩,
  ⟨[18,18,6],0x10400c60088004a000c,0xc00f2003c40000000000,42⟩,
  ⟨[18,18,18,6],0x5,0x40,43⟩,
  ⟨[19,18,18,6],0x5,0x40,43⟩,
  ⟨[20,18,18,6],0x5,0x40,43⟩,
  ⟨[21,18,18,6],0x5,0x40,43⟩]
def gateData3 : Array RowGate := #[
  ⟨[19,18,6],0x10400c60088004a000c,0x3d400f4003cc0000000000,42⟩,
  ⟨[19,19,18,6],0x5,0x40,48⟩,
  ⟨[20,19,18,6],0x5,0x40,48⟩,
  ⟨[20,18,6],0x10400c60088004a000c,0x3e000f7003d80000000000,42⟩,
  ⟨[20,20,18,6],0x5,0x40,51⟩,
  ⟨[21,18,6],0x9,0x0,42⟩,
  ⟨[22,18,6],0x9,0x0,42⟩,
  ⟨[23,18,6],0x9,0x0,42⟩,
  ⟨[24,18,6],0x8,0x0,42⟩,
  ⟨[25,18,6],0x8,0x0,42⟩,
  ⟨[26,18,6],0x8,0x0,42⟩,
  ⟨[27,18,6],0x7,0x0,42⟩,
  ⟨[19,6],0xd8300000000000000000000000000000000000000000d020c450b8600000000000000000000000000000b410ac30a4509480889078a00000000000000000741070306c506870649060b058d04cf04110000000003c103830346030802ca028c020f0191011400930015,0x7b002342041000d810510010410360c14400410c0d850190008c00190408c00190c0e800230806451011c0e80023100647047000e82023180649054001500046004000046000880022003fcc03b003f8d0fd380ec00fc3c3ed0004000200025000140005000140000003e86005003e4d00500001000000000c000000009,41⟩,
  ⟨[19,19,6],0x10400c60088004a000c,0x40c0102002380004000000,60⟩,
  ⟨[19,19,19,6],0x5,0x40,61⟩,
  ⟨[20,19,19,6],0x5,0x40,61⟩]
def gateData4 : Array RowGate := #[
  ⟨[20,19,6],0xc500870049000b,0x1040023c0000000000,60⟩,
  ⟨[20,20,19,6],0x4,0x40,64⟩,
  ⟨[21,19,6],0x9,0x0,60⟩,
  ⟨[22,19,6],0x9,0x0,60⟩,
  ⟨[23,19,6],0x8,0x0,60⟩,
  ⟨[24,19,6],0x8,0x0,60⟩,
  ⟨[25,19,6],0x8,0x0,60⟩,
  ⟨[26,19,6],0x7,0x0,60⟩,
  ⟨[20,6],0x2c302850247020901cb018d014f00910013,0x400010000500014000500014000500014000138000f00000000b,41⟩,
  ⟨[20,20,6],0x9,0x0,72⟩,
  ⟨[21,20,6],0x9,0x0,72⟩,
  ⟨[22,20,6],0x8,0x0,72⟩,
  ⟨[23,20,6],0x8,0x0,72⟩,
  ⟨[24,20,6],0x8,0x0,72⟩,
  ⟨[25,20,6],0x7,0x0,72⟩,
  ⟨[26,20,6],0x7,0x0,72⟩]
def gateData5 : Array RowGate := #[
  ⟨[21,6],0x20401c60188014a010c00ce00900012,0x400014000500014000500014000500000e,41⟩,
  ⟨[21,21,6],0x8,0x0,80⟩,
  ⟨[22,21,6],0x8,0x0,80⟩,
  ⟨[23,21,6],0x8,0x0,80⟩,
  ⟨[24,21,6],0x7,0x0,80⟩,
  ⟨[25,21,6],0x7,0x0,80⟩,
  ⟨[26,21,6],0x7,0x0,80⟩,
  ⟨[22,6],0x20401c60188014a010c00ce00900012,0x400014000500014000500014000500000f,41⟩,
  ⟨[22,22,6],0x8,0x0,87⟩,
  ⟨[23,22,6],0x7,0x0,87⟩,
  ⟨[24,22,6],0x7,0x0,87⟩,
  ⟨[25,22,6],0x7,0x0,87⟩,
  ⟨[23,6],0x1850147010900cb008d004f0011,0x4000140005000140005000140,41⟩,
  ⟨[23,23,6],0x7,0x0,92⟩,
  ⟨[24,23,6],0x7,0x0,92⟩,
  ⟨[25,23,6],0x7,0x0,92⟩]
def gateData6 : Array RowGate := #[
  ⟨[24,6],0x1c501870149010b00cd008f0011,0x100005000140005000140000002301,41⟩,
  ⟨[24,24,6],0x7,0x0,96⟩,
  ⟨[25,24,6],0x6,0x0,96⟩,
  ⟨[25,6],0xe,0x140,41⟩,
  ⟨[26,6],0xd,0x0,41⟩,
  ⟨[27,6],0xd,0x0,41⟩,
  ⟨[28,6],0xd,0x0,41⟩,
  ⟨[29,6],0xc,0x0,41⟩,
  ⟨[30,6],0xc,0x0,41⟩,
  ⟨[31,6],0xc,0x0,41⟩,
  ⟨[32,6],0xb,0x0,41⟩,
  ⟨[33,6],0xb,0x0,41⟩,
  ⟨[7],0x1d051cc71c8a1c4c000000000000000000000000000000001c061bc91b8b1b4d1b0f00000000000000000000000000001ac71a8a1a4c1a0e199119120000000000000000000018c41889184b17ce179017121654159600000000000000001548150a14cd148f1411139313151217111900000000000010c9108b104e0fd00f520e950dd60d180c5a0b9b00000b430b0a0acd0a5009d209540856079706d905db051c045e040903cc038f03110293021501970158011a00db009d005f0020,0x4a401280049c006e004980125004900092000f801230048801210012400490048100490047d111e00474009100190011c34100004900050d0160006040143c058001818051111b00468011900240004000461004000050901800050b0160006010143445d60160006030143c45981150045000530024001133c100001240060001414049201800050701250060001424049601800050b01260060001434049a1120044401100014c010f3c14c00122c050001234060001404048f10e5406000140c04910180005050124c06000141c049510d68060001424049701800050b01264430010b00428000500424c0050000080000042120000041ca000004180000000000105000000,0⟩,
  ⟨[15,7],0xe0200000000000000000000000000000000000000000dc30d850d47000000000000000000000000000000000d020cc40c860c480c0a0000000000000000000000000b820b040ac70a880a0b098d08ce000000000000000008840846080807ca074c06ce06500592049400000441040403c70389034b02cd025001d20114009500550016,0x1980140004fc006f000f0007c00170004200108004b004f8100e00030113d0007c001b004f0a01b004ecc022004e8c139344e00065004dc0136000ac01352c07401343407401333c074013240155100e00030200b20028e003004c40130004bc000800014012e204b4012c38000012b180000000204a93000000003000000000,108⟩,
  ⟨[15,15,7],0x1c101830146010800cb008d004d000f,0x30000c01430000c0142005040000000000,109⟩,
  ⟨[15,15,15,7],0xc400460009,0x1c00060c01800090c0040,110⟩]
def gateData7 : Array RowGate := #[
  ⟨[15,15,15,15,7],0x4,0x80,111⟩,
  ⟨[16,15,15,15,7],0x4,0x80,111⟩,
  ⟨[17,15,15,15,7],0x4,0x80,111⟩,
  ⟨[16,15,15,7],0xc400460009,0x40007d040180009140040,110⟩,
  ⟨[16,16,15,15,7],0x4,0x80,115⟩,
  ⟨[17,16,15,15,7],0x3,0x40,115⟩,
  ⟨[17,15,15,7],0xc200450008,0x100001c0006080040,110⟩,
  ⟨[17,17,15,15,7],0x3,0x80,118⟩,
  ⟨[18,15,15,7],0x6,0x40,110⟩,
  ⟨[19,15,15,7],0x6,0x40,110⟩,
  ⟨[20,15,15,7],0x6,0x40,110⟩,
  ⟨[21,15,15,7],0x6,0x40,110⟩,
  ⟨[22,15,15,7],0x6,0x40,110⟩,
  ⟨[16,15,7],0x1830145010800ca008d004d000e,0xc0147005180145005100000000000,109⟩,
  ⟨[16,16,15,7],0xc400460008,0x13000180009100040,125⟩,
  ⟨[16,16,16,15,7],0x3,0x40,126⟩]
def gateData8 : Array RowGate := #[
  ⟨[17,16,16,15,7],0x3,0x40,126⟩,
  ⟨[17,16,15,7],0x6,0x40,125⟩,
  ⟨[18,16,15,7],0x6,0x40,125⟩,
  ⟨[19,16,15,7],0x6,0x40,125⟩,
  ⟨[20,16,15,7],0x6,0x40,125⟩,
  ⟨[21,16,15,7],0x6,0x40,125⟩,
  ⟨[22,16,15,7],0x5,0x40,125⟩,
  ⟨[17,15,7],0x143010500c70089004b000d,0x4000100004000100000000000,109⟩,
  ⟨[17,17,15,7],0x6,0x40,135⟩,
  ⟨[18,17,15,7],0x6,0x40,135⟩,
  ⟨[19,17,15,7],0x6,0x40,135⟩,
  ⟨[20,17,15,7],0x6,0x40,135⟩,
  ⟨[21,17,15,7],0x5,0x40,135⟩,
  ⟨[22,17,15,7],0x5,0x40,135⟩,
  ⟨[18,15,7],0x1830145010700c9004b000d,0x100004000100004000000000140000,109⟩,
  ⟨[18,18,15,7],0x6,0x40,142⟩]
def gateData9 : Array RowGate := #[
  ⟨[19,18,15,7],0x6,0x40,142⟩,
  ⟨[20,18,15,7],0x5,0x40,142⟩,
  ⟨[21,18,15,7],0x5,0x40,142⟩,
  ⟨[19,15,7],0x10400c60088004a000c,0x100004000100000000000,109⟩,
  ⟨[19,19,15,7],0x5,0x40,147⟩,
  ⟨[20,19,15,7],0x5,0x40,147⟩,
  ⟨[21,19,15,7],0x5,0x40,147⟩,
  ⟨[20,15,7],0x10400c60088004a000c,0x100004000100000000000,109⟩,
  ⟨[20,20,15,7],0x5,0x40,151⟩,
  ⟨[21,20,15,7],0x5,0x40,151⟩,
  ⟨[21,15,7],0xa,0x0,109⟩,
  ⟨[22,15,7],0x9,0x0,109⟩,
  ⟨[23,15,7],0x9,0x0,109⟩,
  ⟨[24,15,7],0x9,0x0,109⟩,
  ⟨[25,15,7],0x9,0x0,109⟩,
  ⟨[26,15,7],0x8,0x0,109⟩]
def gateData10 : Array RowGate := #[
  ⟨[27,15,7],0x8,0x0,109⟩,
  ⟨[16,7],0xd8100000000000000000000000000000000000000000d410d040cc6000000000000000000000000000000000c810c430c050bc70b890000000000000000000000000b410ac30a450a0709c9094c088d00000000000000000842080507c7074906cb068d060f0551049300000441040403c60388034b02cd024f01d1015300d400540015,0x24c00360056c015a00178015900178005600158015800054000e04054000e0c06c00220008801572c0ec01562c554c02700174015400074015320074015228074001f00544e01f00540f14f4006c014e40029114d0053000250052c014a0001401492401401483001400003c01400002c0000000180000000080000,108⟩,
  ⟨[16,16,7],0x20101c40188014a00cc004c000d,0xc015f00578015d00000015c1c0000000140000,161⟩,
  ⟨[16,16,16,7],0xc300450007,0x70001800090c0040,162⟩,
  ⟨[16,16,16,16,7],0x3,0x40,163⟩,
  ⟨[17,16,16,7],0x6,0x40,162⟩,
  ⟨[18,16,16,7],0x6,0x40,162⟩,
  ⟨[19,16,16,7],0x6,0x40,162⟩,
  ⟨[20,16,16,7],0x6,0x40,162⟩,
  ⟨[21,16,16,7],0x5,0x40,162⟩,
  ⟨[22,16,16,7],0x5,0x40,162⟩,
  ⟨[17,16,7],0x143010500c70089004b000d,0x30000c0003000100000000000,161⟩,
  ⟨[17,17,16,7],0x6,0x40,171⟩,
  ⟨[18,17,16,7],0x6,0x40,171⟩,
  ⟨[19,17,16,7],0x6,0x40,171⟩,
  ⟨[20,17,16,7],0x5,0x40,171⟩]
def gateData11 : Array RowGate := #[
  ⟨[21,17,16,7],0x5,0x40,171⟩,
  ⟨[18,16,7],0x143010500c70089004b000d,0x30000c00030000c0000000000,161⟩,
  ⟨[18,18,16,7],0x6,0x40,177⟩,
  ⟨[19,18,16,7],0x5,0x40,177⟩,
  ⟨[20,18,16,7],0x5,0x40,177⟩,
  ⟨[21,18,16,7],0x5,0x40,177⟩,
  ⟨[19,16,7],0x10400c60088004a000c,0xc0004000100000000000,161⟩,
  ⟨[19,19,16,7],0x5,0x40,182⟩,
  ⟨[20,19,16,7],0x5,0x40,182⟩,
  ⟨[21,19,16,7],0x5,0x40,182⟩,
  ⟨[20,16,7],0x10400c60088004a000c,0xc00030000c0000000000,161⟩,
  ⟨[20,20,16,7],0x5,0x40,186⟩,
  ⟨[21,16,7],0x9,0x0,161⟩,
  ⟨[22,16,7],0x9,0x0,161⟩,
  ⟨[23,16,7],0x9,0x0,161⟩,
  ⟨[24,16,7],0x9,0x0,161⟩]
def gateData12 : Array RowGate := #[
  ⟨[25,16,7],0x8,0x0,161⟩,
  ⟨[26,16,7],0x8,0x0,161⟩,
  ⟨[27,16,7],0x8,0x0,161⟩,
  ⟨[17,7],0xdc20d440000000000000000000000000000000000000d020c440c060bc800000000000000000000000000000b420ac40a0609c808ca07cb000000000000000007820744070606c8064a060c058e04d004120000000003c103850347030902cc028e02110191011200930015,0x5f00180005f085b40047000e8216c0c1f8007e0007000150407000150c05c001c04054503b00064001704070516b2406400170c070716a280d0002f001c0001d0007c01692407c001b005a0d01b0059ce1663c06c01654059110040058c002500014016200584000500580a00500000e00000000a000000005000000001,108⟩,
  ⟨[17,17,7],0x143010500c70089004b000d,0x171005c0016f005b80000000000,195⟩,
  ⟨[17,17,17,7],0x6,0x40,196⟩,
  ⟨[18,17,17,7],0x6,0x40,196⟩,
  ⟨[19,17,17,7],0x5,0x40,196⟩,
  ⟨[20,17,17,7],0x5,0x40,196⟩,
  ⟨[21,17,17,7],0x5,0x40,196⟩,
  ⟨[18,17,7],0x10400c60088004a000c,0xc0003005c80000000000,195⟩,
  ⟨[18,18,17,7],0x5,0x40,202⟩,
  ⟨[19,18,17,7],0x5,0x40,202⟩,
  ⟨[20,18,17,7],0x5,0x40,202⟩,
  ⟨[21,18,17,7],0x5,0x40,202⟩,
  ⟨[19,17,7],0x10400c60088004a000c,0x5d40174005cc0000000000,195⟩]
def gateData13 : Array RowGate := #[
  ⟨[19,19,17,7],0x5,0x40,207⟩,
  ⟨[20,19,17,7],0x5,0x40,207⟩,
  ⟨[20,17,7],0x10400c60088004a000c,0x5e00177005d80000000000,195⟩,
  ⟨[20,20,17,7],0x5,0x40,210⟩,
  ⟨[21,17,7],0x9,0x0,195⟩,
  ⟨[22,17,7],0x9,0x0,195⟩,
  ⟨[23,17,7],0x9,0x0,195⟩,
  ⟨[24,17,7],0x8,0x0,195⟩,
  ⟨[25,17,7],0x8,0x0,195⟩,
  ⟨[26,17,7],0x8,0x0,195⟩,
  ⟨[27,17,7],0x7,0x0,195⟩,
  ⟨[18,7],0xdc10d430000000000000000000000000000000000000d010cc30c050b0700000000000000000000000000000a820a4309c509080849078a0000000000000000074106c306850647060905cb058d04cf04110000000003c103840346030802ca028c024e0191011400930015,0x4f00140004f08600017f00110003d04114403600110103d0c11460170007010170006400170406400170c5f870230006420171408c00191005c704b0012c0034080d40063000d4001b0006c0022005f4d17c38088017b3c5e9000400094002500014000500020000500014017938001000500000c000000009000000005,108⟩,
  ⟨[18,18,7],0x10400c60088004a000c,0xc0182006040000000000,219⟩,
  ⟨[18,18,18,7],0x5,0x40,220⟩,
  ⟨[19,18,18,7],0x5,0x40,220⟩,
  ⟨[20,18,18,7],0x5,0x40,220⟩]
def gateData14 : Array RowGate := #[
  ⟨[19,18,7],0x10400c60088004a000c,0x6100183002380004000000,219⟩,
  ⟨[19,19,18,7],0x5,0x40,224⟩,
  ⟨[20,19,18,7],0x5,0x40,224⟩,
  ⟨[20,18,7],0xc500870049000b,0x1850023c0000000000,219⟩,
  ⟨[20,20,18,7],0x4,0x40,227⟩,
  ⟨[21,18,7],0x9,0x0,219⟩,
  ⟨[22,18,7],0x9,0x0,219⟩,
  ⟨[23,18,7],0x8,0x0,219⟩,
  ⟨[24,18,7],0x8,0x0,219⟩,
  ⟨[25,18,7],0x8,0x0,219⟩,
  ⟨[26,18,7],0x7,0x0,219⟩,
  ⟨[19,7],0xb420ac40a060000000000000000000000000000000009c2094408470749064a00000000000000000000060205c405860548050a04cc040e0350000000000000030202c502870249020b01cd018f011000920014,0xd8018d041040036081440041080d840190008c0019080e8002304064418c180e800230c064618b2011c003a0408c501920150000e00118001b000880022000ec018a30624d03b00620e1873c010002500014000500014000500618000500000f00000000b000000008,108⟩,
  ⟨[19,19,7],0x10300c500870049000b,0xc0003006380004000000,235⟩,
  ⟨[19,19,19,7],0x5,0x40,236⟩,
  ⟨[20,19,19,7],0x4,0x40,236⟩,
  ⟨[20,19,7],0x9,0x0,235⟩]
def gateData15 : Array RowGate := #[
  ⟨[21,19,7],0x9,0x0,235⟩,
  ⟨[22,19,7],0x8,0x0,235⟩,
  ⟨[23,19,7],0x8,0x0,235⟩,
  ⟨[24,19,7],0x8,0x0,235⟩,
  ⟨[25,19,7],0x7,0x0,235⟩,
  ⟨[26,19,7],0x7,0x0,235⟩,
  ⟨[20,7],0x2c202840246020801ca018c014e00900012,0x400000000400014000500014000500014000134000e00000000a,108⟩,
  ⟨[20,20,7],0x9,0x0,246⟩,
  ⟨[21,20,7],0x8,0x0,246⟩,
  ⟨[22,20,7],0x8,0x0,246⟩,
  ⟨[23,20,7],0x8,0x0,246⟩,
  ⟨[24,20,7],0x7,0x0,246⟩,
  ⟨[25,20,7],0x7,0x0,246⟩,
  ⟨[26,20,7],0x7,0x0,246⟩,
  ⟨[21,7],0x20401c60188014a010c00ce00900012,0x400014000500014000500014000000000d,108⟩,
  ⟨[21,21,7],0x8,0x0,254⟩]
def gateData16 : Array RowGate := #[
  ⟨[22,21,7],0x8,0x0,254⟩,
  ⟨[23,21,7],0x7,0x0,254⟩,
  ⟨[24,21,7],0x7,0x0,254⟩,
  ⟨[25,21,7],0x7,0x0,254⟩,
  ⟨[22,7],0x1c501870149010b00cd008f0011,0x10000500014000500014000500000e,108⟩,
  ⟨[22,22,7],0x7,0x0,260⟩,
  ⟨[23,22,7],0x7,0x0,260⟩,
  ⟨[24,22,7],0x7,0x0,260⟩,
  ⟨[25,22,7],0x7,0x0,260⟩,
  ⟨[23,7],0x1c501870149010b00cd008f0011,0x100005000140005000140005000010,108⟩,
  ⟨[23,23,7],0x7,0x0,265⟩,
  ⟨[24,23,7],0x7,0x0,265⟩,
  ⟨[25,23,7],0x6,0x0,265⟩,
  ⟨[24,7],0x146010800ca008c004e0010,0x5000140005000140,108⟩,
  ⟨[24,24,7],0x6,0x0,269⟩,
  ⟨[25,7],0xd,0x0,108⟩]
def gateData17 : Array RowGate := #[
  ⟨[26,7],0xd,0x0,108⟩,
  ⟨[27,7],0xd,0x0,108⟩,
  ⟨[28,7],0xc,0x0,108⟩,
  ⟨[29,7],0xc,0x0,108⟩,
  ⟨[30,7],0xc,0x0,108⟩,
  ⟨[31,7],0xb,0x0,108⟩,
  ⟨[32,7],0xb,0x0,108⟩,
  ⟨[8],0x1cc41c871c491c0b000000000000000000000000000000001bc61b881b4a1b0c1ace00000000000000000000000000001a871a491a0b19cd198f195000000000000000000000190318c8188a184c17cf175016d31615000000000000000015c71589154b150e149014121394129611980000000000001148110a10cd104f0f920f140e160d570c990b5b00000b020ac90a8c0a0f09910913085507570698059a049c03dd0388034a030e02d0025301d401960158011900db009d005e0020,0x1b7006d801b5006d001b3006c801b1001c40065006c001af006b8006e000e00038006b401ac006ac007f000f801aa380f801a93c0f80018400f800162406121a80069c01a600190004900694f04900691103e00060b0110005830183468d50110005850183c68971a100680019f00190019e38124019d40671104900050f0160006060144466d50160006080144c058001828051501100058101830051719a6866401980024400400065ce04000659004000050901800050b19550058001804050d1945805800180c050f0160006050144464d90160006070144c649b01600060901454644019000014018f000140000400000000140000000000000000000000001002500,0⟩,
  ⟨[14,8],0x100200000000000000000000000000000000000000000f820f440f07000000000000000000000000000000000e820e040dc60d880d4a000000000000000000000d010c830c450c070b8a0b0c0a4e09900000000000000941090308c60888084a07cd074e0691055304540000040103c403860349030b028d025001d10114009600550017,0x41000d810230006411cd00730001500038101500038304b0008800220072c004c00728202e00724002f00720901d0071cb01f00718c1c53407c01c43870cf02d000b00071007080030000c001c1300ac01c0340ac01bf3c6f9000b00028605530034d1bd48030000b08028800d3c01001bc0009401bb006e80005006e481b80000000002000000000c001200000000c000000000,279⟩,
  ⟨[14,14,8],0x20201c50187014900cc008e004e0010,0xc01d20074401d00000001cf087380000000000,280⟩,
  ⟨[14,14,14,8],0x10100c50047000a,0x400006000180009040040,281⟩,
  ⟨[14,14,14,14,8],0x5,0x80,282⟩,
  ⟨[15,14,14,14,8],0x4,0x80,282⟩,
  ⟨[16,14,14,14,8],0x4,0x80,282⟩,
  ⟨[17,14,14,14,8],0x4,0x80,282⟩,
  ⟨[18,14,14,14,8],0x4,0x80,282⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,14,14,8],0x10100c40047000a,0x800007000180009100040,281⟩,
  ⟨[15,15,14,14,8],0x4,0x80,288⟩,
  ⟨[16,15,14,14,8],0x4,0x80,288⟩,
  ⟨[17,15,14,14,8],0x4,0x80,288⟩,
  ⟨[18,15,14,14,8],0x4,0x80,288⟩,
  ⟨[16,14,14,8],0x8400460009,0x100001c2006000040,281⟩,
  ⟨[16,16,14,14,8],0x4,0x80,293⟩,
  ⟨[17,16,14,14,8],0x4,0x80,293⟩,
  ⟨[17,14,14,8],0xc400460008,0x8000570401c00060c0040,281⟩,
  ⟨[17,17,14,14,8],0x3,0x40,296⟩,
  ⟨[18,14,14,8],0x7,0x40,281⟩,
  ⟨[19,14,14,8],0x6,0x40,281⟩,
  ⟨[20,14,14,8],0x6,0x40,281⟩,
  ⟨[21,14,14,8],0x6,0x40,281⟩,
  ⟨[22,14,14,8],0x6,0x40,281⟩,
  ⟨[23,14,14,8],0x6,0x40,281⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,14,8],0x20101c401870149010b00ce004e000f,0xc00030075801d50075001d3000000000100000,280⟩,
  ⟨[15,15,14,8],0xc400460009,0x1c00060c01800090c0040,304⟩,
  ⟨[15,15,15,14,8],0x4,0x80,305⟩,
  ⟨[16,15,15,14,8],0x4,0x80,305⟩,
  ⟨[17,15,15,14,8],0x4,0x80,305⟩,
  ⟨[16,15,14,8],0xc400460009,0x400007040180009140040,304⟩,
  ⟨[16,16,15,14,8],0x4,0x80,309⟩,
  ⟨[17,16,15,14,8],0x3,0x40,309⟩,
  ⟨[17,15,14,8],0xc400460008,0x260001c0006080040,304⟩,
  ⟨[17,17,15,14,8],0x3,0x40,312⟩,
  ⟨[18,15,14,8],0x6,0x40,304⟩,
  ⟨[19,15,14,8],0x6,0x40,304⟩,
  ⟨[20,15,14,8],0x6,0x40,304⟩,
  ⟨[21,15,14,8],0x6,0x40,304⟩,
  ⟨[22,15,14,8],0x6,0x40,304⟩,
  ⟨[16,14,8],0x1c301850148010a00cd004d000e,0x30000c01d90076001d7000000000180000,280⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,16,14,8],0xc400460008,0x13000180009100040,319⟩,
  ⟨[16,16,16,14,8],0x3,0x40,320⟩,
  ⟨[17,16,16,14,8],0x3,0x40,320⟩,
  ⟨[17,16,14,8],0x6,0x40,319⟩,
  ⟨[18,16,14,8],0x6,0x40,319⟩,
  ⟨[19,16,14,8],0x6,0x40,319⟩,
  ⟨[20,16,14,8],0x6,0x40,319⟩,
  ⟨[21,16,14,8],0x6,0x40,319⟩,
  ⟨[22,16,14,8],0x5,0x40,319⟩,
  ⟨[17,14,8],0x143010500c70089004b000d,0x4000100004000000000000000,280⟩,
  ⟨[17,17,14,8],0x6,0x40,329⟩,
  ⟨[18,17,14,8],0x6,0x40,329⟩,
  ⟨[19,17,14,8],0x6,0x40,329⟩,
  ⟨[20,17,14,8],0x6,0x40,329⟩,
  ⟨[21,17,14,8],0x5,0x40,329⟩,
  ⟨[22,17,14,8],0x5,0x40,329⟩]
def gateData21 : Array RowGate := #[
  ⟨[18,14,8],0x143010500c70089004b000d,0x4000100004000100000000000,280⟩,
  ⟨[18,18,14,8],0x6,0x40,336⟩,
  ⟨[19,18,14,8],0x6,0x40,336⟩,
  ⟨[20,18,14,8],0x5,0x40,336⟩,
  ⟨[21,18,14,8],0x5,0x40,336⟩,
  ⟨[19,14,8],0x10400c60088004a000c,0x100004000000000000000,280⟩,
  ⟨[19,19,14,8],0x5,0x40,341⟩,
  ⟨[20,19,14,8],0x5,0x40,341⟩,
  ⟨[21,19,14,8],0x5,0x40,341⟩,
  ⟨[20,14,8],0x10400c60088004a000c,0x100004000000000000000,280⟩,
  ⟨[20,20,14,8],0x5,0x40,345⟩,
  ⟨[21,20,14,8],0x5,0x40,345⟩,
  ⟨[21,14,8],0xa,0x0,280⟩,
  ⟨[22,14,8],0x9,0x0,280⟩,
  ⟨[23,14,8],0x9,0x0,280⟩,
  ⟨[24,14,8],0x9,0x0,280⟩]
def gateData22 : Array RowGate := #[
  ⟨[25,14,8],0x9,0x0,280⟩,
  ⟨[26,14,8],0x8,0x0,280⟩,
  ⟨[27,14,8],0x8,0x0,280⟩,
  ⟨[15,8],0xe4100000000000000000000000000000000000000000e010d830d46000000000000000000000000000000000d010c430c050bc70b890000000000000000000000000b020ac40a860a4809ca094c088f00000000000000000842080507c70789070c064e05cf051204130000000003c303860348030a028d024f01d10153009500540016,0x660011c0045007b821ed000f000170007011ec08170007c001080067007ac101d000d401ea0006c01e92406c01e82c06c01e734798e0280019401e500790002e0078cb01d00788c1e13407401e038074005540035100e00030100b1c028d1df00778002500020000800774b1dc0000001db1000001da2c0000000080010000000000,279⟩,
  ⟨[15,15,8],0x243020601c8014a00cd004d000f,0x3007c801f10000001f01000001ef1c00000000c0000,355⟩,
  ⟨[15,15,15,8],0x10400860009,0x7000182006000242001000044,356⟩,
  ⟨[15,15,15,15,8],0x4,0x80,357⟩,
  ⟨[16,15,15,15,8],0x4,0x80,357⟩,
  ⟨[17,15,15,15,8],0x3,0x40,357⟩,
  ⟨[16,15,15,8],0xc400460008,0x13000180009100040,356⟩,
  ⟨[16,16,15,15,8],0x3,0x40,361⟩,
  ⟨[17,16,15,15,8],0x3,0x40,361⟩,
  ⟨[17,15,15,8],0x6,0x40,356⟩,
  ⟨[18,15,15,8],0x6,0x40,356⟩,
  ⟨[19,15,15,8],0x6,0x40,356⟩,
  ⟨[20,15,15,8],0x6,0x40,356⟩]
def gateData23 : Array RowGate := #[
  ⟨[21,15,15,8],0x6,0x40,356⟩,
  ⟨[22,15,15,8],0x5,0x40,356⟩,
  ⟨[16,15,8],0x20101c40188010a00cc004c000d,0xc0003007d40004007d071f3000000000140000,355⟩,
  ⟨[16,16,15,8],0xc300450007,0x70001800090c0040,370⟩,
  ⟨[16,16,16,15,8],0x3,0x40,371⟩,
  ⟨[17,16,15,8],0x6,0x40,370⟩,
  ⟨[18,16,15,8],0x6,0x40,370⟩,
  ⟨[19,16,15,8],0x6,0x40,370⟩,
  ⟨[20,16,15,8],0x6,0x40,370⟩,
  ⟨[21,16,15,8],0x5,0x40,370⟩,
  ⟨[22,16,15,8],0x5,0x40,370⟩,
  ⟨[17,15,8],0x143010500c70089004b000d,0x30000c0003000100000000000,355⟩,
  ⟨[17,17,15,8],0x6,0x40,379⟩,
  ⟨[18,17,15,8],0x6,0x40,379⟩,
  ⟨[19,17,15,8],0x6,0x40,379⟩,
  ⟨[20,17,15,8],0x5,0x40,379⟩]
def gateData24 : Array RowGate := #[
  ⟨[21,17,15,8],0x5,0x40,379⟩,
  ⟨[18,15,8],0x143010500c70089004b000d,0x30000c0003000100000000000,355⟩,
  ⟨[18,18,15,8],0x6,0x40,385⟩,
  ⟨[19,18,15,8],0x5,0x40,385⟩,
  ⟨[20,18,15,8],0x5,0x40,385⟩,
  ⟨[21,18,15,8],0x5,0x40,385⟩,
  ⟨[19,15,8],0x10400c60088004a000c,0xc0004000100000000000,355⟩,
  ⟨[19,19,15,8],0x5,0x40,390⟩,
  ⟨[20,19,15,8],0x5,0x40,390⟩,
  ⟨[21,19,15,8],0x5,0x40,390⟩,
  ⟨[20,15,8],0x10400c60088004a000c,0xc0003000100000000000,355⟩,
  ⟨[20,20,15,8],0x5,0x40,394⟩,
  ⟨[21,15,8],0x9,0x0,355⟩,
  ⟨[22,15,8],0x9,0x0,355⟩,
  ⟨[23,15,8],0x9,0x0,355⟩,
  ⟨[24,15,8],0x9,0x0,355⟩]
def gateData25 : Array RowGate := #[
  ⟨[25,15,8],0x8,0x0,355⟩,
  ⟨[26,15,8],0x8,0x0,355⟩,
  ⟨[27,15,8],0x8,0x0,355⟩,
  ⟨[16,8],0xb420b050000000000000000000000000000000000000a820a440a0609c800000000000000000000000000000983090508c7084907cb070d000000000000000006c206840646060805ca058c050e049004120000000003c3038503470309028c024e01d0015200d400530015,0x2020080400190080011ff0017800560003800150003820460008801fe2008801fd280ec01fc2c7ecc027000b8005d000b8002f00074001f007e8d01f007e4f01f0002901f8000940025000200005007dc81f6000140000380000000280000000140000000040000,279⟩,
  ⟨[16,16,8],0x1810144010700c9008b004c000d,0xc00030081402040080c0000000000,403⟩,
  ⟨[16,16,16,8],0xc300450007,0x1c0006080180009080040,404⟩,
  ⟨[16,16,16,16,8],0x3,0x40,405⟩,
  ⟨[17,16,16,8],0x6,0x40,404⟩,
  ⟨[18,16,16,8],0x6,0x40,404⟩,
  ⟨[19,16,16,8],0x6,0x40,404⟩,
  ⟨[20,16,16,8],0x5,0x40,404⟩,
  ⟨[21,16,16,8],0x5,0x40,404⟩,
  ⟨[17,16,8],0x183014501070089004b000d,0xc00030000c0000000101000000000,403⟩,
  ⟨[17,17,16,8],0x6,0x40,412⟩,
  ⟨[18,17,16,8],0x6,0x40,412⟩,
  ⟨[19,17,16,8],0x5,0x40,412⟩]
def gateData26 : Array RowGate := #[
  ⟨[20,17,16,8],0x5,0x40,412⟩,
  ⟨[21,17,16,8],0x5,0x40,412⟩,
  ⟨[18,16,8],0x14401060088004a000c,0x30000c0000000103000000000,403⟩,
  ⟨[18,18,16,8],0x5,0x40,418⟩,
  ⟨[19,18,16,8],0x5,0x40,418⟩,
  ⟨[20,18,16,8],0x5,0x40,418⟩,
  ⟨[21,18,16,8],0x5,0x40,418⟩,
  ⟨[19,16,8],0x14401060088004a000c,0x30000c0000000105000000000,403⟩,
  ⟨[19,19,16,8],0x5,0x40,423⟩,
  ⟨[20,19,16,8],0x5,0x40,423⟩,
  ⟨[20,16,8],0x14401060088004a000c,0x30000c0003000107000000000,403⟩,
  ⟨[20,20,16,8],0x5,0x40,426⟩,
  ⟨[21,16,8],0x9,0x0,403⟩,
  ⟨[22,16,8],0x9,0x0,403⟩,
  ⟨[23,16,8],0x9,0x0,403⟩,
  ⟨[24,16,8],0x8,0x0,403⟩]
def gateData27 : Array RowGate := #[
  ⟨[25,16,8],0x8,0x0,403⟩,
  ⟨[26,16,8],0x8,0x0,403⟩,
  ⟨[27,16,8],0x7,0x0,403⟩,
  ⟨[17,8],0xd410cc30000000000000000000000000000000000000c810c430c050bc700000000000000000000000000000b430ac40a86098808c907cb00000000000000000742070406c60688064a05cc054e04900392000000000341030402c70289024a020c01ce015000d300530015,0x21500180005f04850021300848007e00054021108070001508254001700070201518840701700070401520064001708070620f280d00027040bc020e00834002f0007c020c2c07c020b3406c020a38824f01b00820f207408191004000940025000200008000200005000140000340000000240000000100000,279⟩,
  ⟨[17,17,8],0x142010400c60088004a000c,0x30000c0217008580000000000,435⟩,
  ⟨[17,17,17,8],0x6,0x40,436⟩,
  ⟨[18,17,17,8],0x5,0x40,436⟩,
  ⟨[19,17,17,8],0x5,0x40,436⟩,
  ⟨[20,17,17,8],0x5,0x40,436⟩,
  ⟨[21,17,17,8],0x5,0x40,436⟩,
  ⟨[18,17,8],0x10400c60088004a000c,0xc0219008600000000000,435⟩,
  ⟨[18,18,17,8],0x5,0x40,442⟩,
  ⟨[19,18,17,8],0x5,0x40,442⟩,
  ⟨[20,18,17,8],0x5,0x40,442⟩,
  ⟨[19,17,8],0x10400c60088004a000c,0x870021b008680000000000,435⟩,
  ⟨[19,19,17,8],0x5,0x40,446⟩]
def gateData28 : Array RowGate := #[
  ⟨[20,19,17,8],0x5,0x40,446⟩,
  ⟨[20,17,8],0xc500870049000b,0x21e008740000000000,435⟩,
  ⟨[20,20,17,8],0x4,0x40,449⟩,
  ⟨[21,17,8],0x9,0x0,435⟩,
  ⟨[22,17,8],0x9,0x0,435⟩,
  ⟨[23,17,8],0x8,0x0,435⟩,
  ⟨[24,17,8],0x8,0x0,435⟩,
  ⟨[25,17,8],0x8,0x0,435⟩,
  ⟨[26,17,8],0x7,0x0,435⟩,
  ⟨[18,8],0xd0200000000000000000000000000000000000000000cc20c840bc600000000000000000000000000000b810b030a8509c708c9080a000000000000000007c10743070506c70689060b058d04cf03d100000000000003820346030802ca028c020e0190011200920014,0x500013c122a008a40044000f42045140700017000702017000f030190005c201c1808c00190405c401c2008c00190c05c60340012c0034040d40228000d4001b0089ca01b00898c02200894d22438088022338888f2214001000250088000080002000050087cb00500000f00000000b000000008000000004,279⟩,
  ⟨[18,18,8],0x10400c60088004a000c,0x8b4022c008ac0000000000,457⟩,
  ⟨[18,18,18,8],0x5,0x40,458⟩,
  ⟨[19,18,18,8],0x5,0x40,458⟩,
  ⟨[20,18,18,8],0x5,0x40,458⟩,
  ⟨[19,18,8],0x10300c500870049000b,0xc0003008b80000000000,457⟩,
  ⟨[19,19,18,8],0x5,0x40,462⟩]
def gateData29 : Array RowGate := #[
  ⟨[20,19,18,8],0x4,0x40,462⟩,
  ⟨[20,18,8],0x9,0x0,457⟩,
  ⟨[21,18,8],0x9,0x0,457⟩,
  ⟨[22,18,8],0x8,0x0,457⟩,
  ⟨[23,18,8],0x8,0x0,457⟩,
  ⟨[24,18,8],0x8,0x0,457⟩,
  ⟨[25,18,8],0x7,0x0,457⟩,
  ⟨[26,18,8],0x7,0x0,457⟩,
  ⟨[19,8],0xbc30b05000000000000000000000000000000000ac20a0409460848074a0000000000000000000006c20644060605c8054a04cc044e0350000000000000030102c302850247020901cb018e011000910013,0x239001440041040d830810008c0081048e03023000643080140e800230806452371c0e800231006472362415002350403800520411800460008802342408802332c0880232340ec0231348c0e22f3c010000400010000500014000500014000500000e00000000a000000007,279⟩,
  ⟨[19,19,8],0xc400860048000a,0x30000c0000000000,472⟩,
  ⟨[19,19,19,8],0x4,0x40,473⟩,
  ⟨[20,19,8],0x9,0x0,472⟩,
  ⟨[21,19,8],0x8,0x0,472⟩,
  ⟨[22,19,8],0x8,0x0,472⟩,
  ⟨[23,19,8],0x8,0x0,472⟩,
  ⟨[24,19,8],0x7,0x0,472⟩]
def gateData30 : Array RowGate := #[
  ⟨[25,19,8],0x7,0x0,472⟩,
  ⟨[26,19,8],0x7,0x0,472⟩,
  ⟨[20,8],0x244020601c8018a014c010e00900012,0x10000500014000500014000100000d000000009,279⟩,
  ⟨[20,20,8],0x8,0x0,482⟩,
  ⟨[21,20,8],0x8,0x0,482⟩,
  ⟨[22,20,8],0x8,0x0,482⟩,
  ⟨[23,20,8],0x7,0x0,482⟩,
  ⟨[24,20,8],0x7,0x0,482⟩,
  ⟨[25,20,8],0x7,0x0,482⟩,
  ⟨[21,8],0x20301c501870149010b00cd008f0011,0x10000500014000500014000000000c,279⟩,
  ⟨[21,21,8],0x8,0x0,489⟩,
  ⟨[22,21,8],0x7,0x0,489⟩,
  ⟨[23,21,8],0x7,0x0,489⟩,
  ⟨[24,21,8],0x7,0x0,489⟩,
  ⟨[25,21,8],0x7,0x0,489⟩,
  ⟨[22,8],0x1c501870149010b00cd008f0011,0x10000500014000500014000000000d,279⟩]
def gateData31 : Array RowGate := #[
  ⟨[22,22,8],0x7,0x0,495⟩,
  ⟨[23,22,8],0x7,0x0,495⟩,
  ⟨[24,22,8],0x7,0x0,495⟩,
  ⟨[25,22,8],0x6,0x0,495⟩,
  ⟨[23,8],0x1c401860148010a00cc008e0010,0x14000500014000500000f,279⟩,
  ⟨[23,23,8],0x7,0x0,500⟩,
  ⟨[24,23,8],0x6,0x0,500⟩,
  ⟨[24,8],0x146010800ca008c004e0010,0x5000140005000140,279⟩,
  ⟨[24,24,8],0x6,0x0,503⟩,
  ⟨[25,8],0xd,0x0,279⟩,
  ⟨[26,8],0xd,0x0,279⟩,
  ⟨[27,8],0xc,0x0,279⟩,
  ⟨[28,8],0xc,0x0,279⟩,
  ⟨[29,8],0xc,0x0,279⟩,
  ⟨[30,8],0xb,0x0,279⟩,
  ⟨[31,8],0xb,0x0,279⟩]
def gateData32 : Array RowGate := #[
  ⟨[32,8],0xb,0x0,279⟩,
  ⟨[9],0x1cc21c861c481c0a000000000000000000000000000000001bc41b871b491b0b1acc00000000000000000000000000001a851a481a0a19cc198d194f00000000000000000000190118c61889184b180d17ce1751169400000000000000001645160815ca158c154e149113d312d511d700000000000011871149110b10cd10500f930f140e170d580c1a000000000bc80b8b0b4d0ad00a53099408d607d806d905db04dd04860449040c03cf0352029401d60197011900db009c005e001f,0x26b009a80269009a002670099802650099000700098c026200984026000174002b0097c025e009740097001c40038000e4025c400e4025b48059325a009640258001fc003e000e002573c9590038009551254480e0009630058d2535003400111c058f2525894402500093c024e000f8024d3c0f8024c4492d203e00060f0110005870184492960110005890184c034001108058b0185492592480091c00640019002463c124001444124001820051301600060a01454044001604060c0145c04400160c060e2456004400161406102446804400161c061224370908024100900000500014023f440140000348f9300000000323d540000000008f0c23b00000023a000000,0⟩,
  ⟨[12,9],0x1181110300000000000000000000000000000000000010c1108210441007000000000000000000000000000000000f440ec50e480dca0d0d000000000000000000000cc10c830c460c090b8b0b4d0acf09d100000000000009810944090608c9084c07ce0750065205140416000003c103840347030902cc028e025001d20115009600580018,0x5c00190005c100e00038000e0018c000b00028127a0c02c000a0c0b802791c07402782407402772c9d8c02d000b40038009d4002c009d0a02c000e400113802c000a080349011400c40273001fc0033000cc02722c0cc0271340cc02703c03400111c058f04a44028000d04044901644129200a0003430112c0593004009bc026e00020000800020026d00000026c24000000044011400000000b000000000,513⟩,
  ⟨[12,12,9],0x2c1028402070189014b010e00d000520012,0x30000c0004009f83000009f41098009f0027b000000004280000,514⟩,
  ⟨[12,12,12,9],0x14201060089004b000d,0x4000070403c000f00208701a000040,515⟩,
  ⟨[12,12,12,12,9],0x8300460008,0xa80029000080,516⟩,
  ⟨[12,12,12,12,12,9],0x420004,0x58000080,517⟩,
  ⟨[12,12,12,12,12,12,9],0x2,0x40,518⟩,
  ⟨[13,12,12,12,12,9],0x3,0x40,517⟩,
  ⟨[14,12,12,12,12,9],0x3,0x40,517⟩,
  ⟨[15,12,12,12,12,9],0x3,0x40,517⟩,
  ⟨[16,12,12,12,12,9],0x3,0x40,517⟩,
  ⟨[13,12,12,12,9],0x8300450007,0x2640021000080,516⟩,
  ⟨[13,13,12,12,12,9],0x3,0x40,524⟩,
  ⟨[14,13,12,12,12,9],0x3,0x40,524⟩,
  ⟨[15,13,12,12,12,9],0x3,0x40,524⟩]
def gateData33 : Array RowGate := #[
  ⟨[14,12,12,12,9],0x8100440007,0x240021000080,516⟩,
  ⟨[14,14,12,12,12,9],0x3,0x80,528⟩,
  ⟨[15,14,12,12,12,9],0x3,0x80,528⟩,
  ⟨[15,12,12,12,9],0x8100440007,0x24001a000080,516⟩,
  ⟨[15,15,12,12,12,9],0x3,0x80,531⟩,
  ⟨[16,12,12,12,9],0x5,0x80,516⟩,
  ⟨[17,12,12,12,9],0x5,0x80,516⟩,
  ⟨[18,12,12,12,9],0x5,0x80,516⟩,
  ⟨[19,12,12,12,9],0x5,0x80,516⟩,
  ⟨[20,12,12,12,9],0x4,0x40,516⟩,
  ⟨[13,12,12,9],0x10500c8004a000d,0x4c000f00024001e1c0040,515⟩,
  ⟨[13,13,12,12,9],0x8200440007,0x84002a000080,538⟩,
  ⟨[13,13,13,12,12,9],0x3,0x40,539⟩,
  ⟨[14,13,13,12,12,9],0x3,0x80,539⟩,
  ⟨[15,13,13,12,12,9],0x3,0x80,539⟩,
  ⟨[14,13,12,12,9],0x8100440007,0x24002a000080,538⟩]
def gateData34 : Array RowGate := #[
  ⟨[14,14,13,12,12,9],0x3,0x80,543⟩,
  ⟨[15,14,13,12,12,9],0x3,0x80,543⟩,
  ⟨[15,13,12,12,9],0x5,0x80,538⟩,
  ⟨[16,13,12,12,9],0x5,0x80,538⟩,
  ⟨[17,13,12,12,9],0x5,0x80,538⟩,
  ⟨[18,13,12,12,9],0x5,0x80,538⟩,
  ⟨[19,13,12,12,9],0x4,0x40,538⟩,
  ⟨[14,12,12,9],0xc40087004a000c,0x260004c000f000040,515⟩,
  ⟨[14,14,12,12,9],0x8100440007,0x78002a000080,551⟩,
  ⟨[14,14,14,12,12,9],0x3,0x80,552⟩,
  ⟨[15,14,12,12,9],0x5,0x80,551⟩,
  ⟨[16,14,12,12,9],0x5,0x80,551⟩,
  ⟨[17,14,12,12,9],0x5,0x80,551⟩,
  ⟨[18,14,12,12,9],0x4,0x40,551⟩,
  ⟨[19,14,12,12,9],0x4,0x40,551⟩,
  ⟨[15,12,12,9],0x18201050048000b,0x3f0008010100001c20070001810091c0040,515⟩]
def gateData35 : Array RowGate := #[
  ⟨[15,15,12,12,9],0x5,0x80,559⟩,
  ⟨[16,15,12,12,9],0x5,0x80,559⟩,
  ⟨[17,15,12,12,9],0x4,0x80,559⟩,
  ⟨[18,15,12,12,9],0x4,0x80,559⟩,
  ⟨[19,15,12,12,9],0x4,0x80,559⟩,
  ⟨[16,12,12,9],0x10100c50047000a,0x1c800100001c00060c0040,515⟩,
  ⟨[16,16,12,12,9],0x4,0x80,565⟩,
  ⟨[17,16,12,12,9],0x4,0x80,565⟩,
  ⟨[18,16,12,12,9],0x4,0x80,565⟩,
  ⟨[17,12,12,9],0x1050047000a,0x200004040100001c1006180040,515⟩,
  ⟨[17,17,12,12,9],0x4,0xc80,569⟩,
  ⟨[18,17,12,12,9],0x4,0xc80,569⟩,
  ⟨[18,12,12,9],0xc40046000a,0xfc00200c04000070c0040,515⟩,
  ⟨[18,18,12,12,9],0x4,0xc80,572⟩,
  ⟨[19,12,12,9],0x7,0x40,515⟩,
  ⟨[20,12,12,9],0x7,0x40,515⟩]
def gateData36 : Array RowGate := #[
  ⟨[21,12,12,9],0x7,0x40,515⟩,
  ⟨[22,12,12,9],0x6,0x40,515⟩,
  ⟨[23,12,12,9],0x6,0x40,515⟩,
  ⟨[24,12,12,9],0x6,0x40,515⟩,
  ⟨[13,12,9],0x2c102840246020801ca014d00cf00510011,0x30000c00030000c00030000c0004300000004140000000340000,514⟩,
  ⟨[13,13,12,9],0x14400c8004a000c,0x130003c00611c024001e180040,580⟩,
  ⟨[13,13,13,12,9],0x8200440007,0xa80029000080,581⟩,
  ⟨[13,13,13,13,12,9],0x3,0x40,582⟩,
  ⟨[14,13,13,13,12,9],0x3,0x40,582⟩,
  ⟨[15,13,13,13,12,9],0x3,0x80,582⟩,
  ⟨[14,13,13,12,9],0x8100440007,0x78002a000080,581⟩,
  ⟨[14,14,13,13,12,9],0x3,0x80,586⟩,
  ⟨[15,13,13,12,9],0x5,0x80,581⟩,
  ⟨[16,13,13,12,9],0x5,0x80,581⟩,
  ⟨[17,13,13,12,9],0x5,0x80,581⟩,
  ⟨[18,13,13,12,9],0x4,0x40,581⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,13,13,12,9],0x4,0x40,581⟩,
  ⟨[14,13,12,9],0x10300860049000b,0x98000700018200f000040,580⟩,
  ⟨[14,14,13,12,9],0x430006,0x21000080,593⟩,
  ⟨[14,14,14,13,12,9],0x3,0x80,594⟩,
  ⟨[15,14,13,12,9],0x5,0x80,593⟩,
  ⟨[16,14,13,12,9],0x5,0x80,593⟩,
  ⟨[17,14,13,12,9],0x4,0x40,593⟩,
  ⟨[18,14,13,12,9],0x4,0x80,593⟩,
  ⟨[19,14,13,12,9],0x4,0x80,593⟩,
  ⟨[15,13,12,9],0x14100c50047000a,0x20000400007040180009180040,580⟩,
  ⟨[15,15,13,12,9],0x5,0x80,601⟩,
  ⟨[16,15,13,12,9],0x4,0x80,601⟩,
  ⟨[17,15,13,12,9],0x4,0x80,601⟩,
  ⟨[18,15,13,12,9],0x4,0x80,601⟩,
  ⟨[16,13,12,9],0x14100c50047000a,0x3f0004000071001c0006080040,580⟩,
  ⟨[16,16,13,12,9],0x4,0x80,606⟩]
def gateData38 : Array RowGate := #[
  ⟨[17,16,13,12,9],0x4,0x80,606⟩,
  ⟨[18,16,13,12,9],0x4,0x80,606⟩,
  ⟨[17,13,12,9],0xc40046000a,0x8000100c01c0006140040,580⟩,
  ⟨[17,17,13,12,9],0x4,0x80,610⟩,
  ⟨[18,17,13,12,9],0x4,0xc80,610⟩,
  ⟨[18,13,12,9],0x7,0x40,580⟩,
  ⟨[19,13,12,9],0x7,0x40,580⟩,
  ⟨[20,13,12,9],0x7,0x40,580⟩,
  ⟨[21,13,12,9],0x6,0x40,580⟩,
  ⟨[22,13,12,9],0x6,0x40,580⟩,
  ⟨[23,13,12,9],0x6,0x40,580⟩,
  ⟨[14,12,9],0x2830245020801ca014d00cf00500010,0xc000300a08028100000028014000027f080000004080000,514⟩,
  ⟨[14,14,12,9],0x10300c60049000a,0x9800130003c001e200040,619⟩,
  ⟨[14,14,14,12,9],0x430005,0x21000080,620⟩,
  ⟨[14,14,14,14,12,9],0x2,0x40,621⟩,
  ⟨[15,14,14,12,9],0x5,0x80,620⟩]
def gateData39 : Array RowGate := #[
  ⟨[16,14,14,12,9],0x4,0x40,620⟩,
  ⟨[17,14,14,12,9],0x4,0x40,620⟩,
  ⟨[18,14,14,12,9],0x4,0x80,620⟩,
  ⟨[15,14,12,9],0x10100c50047000a,0x800013000180009140040,619⟩,
  ⟨[15,15,14,12,9],0x4,0x80,627⟩,
  ⟨[16,15,14,12,9],0x4,0x80,627⟩,
  ⟨[17,15,14,12,9],0x4,0x80,627⟩,
  ⟨[18,15,14,12,9],0x4,0x80,627⟩,
  ⟨[16,14,12,9],0x14100c40047000a,0x3f0004000070c01c0006040040,619⟩,
  ⟨[16,16,14,12,9],0x4,0x80,632⟩,
  ⟨[17,16,14,12,9],0x4,0x80,632⟩,
  ⟨[18,16,14,12,9],0x4,0x80,632⟩,
  ⟨[17,14,12,9],0xc400460009,0x8000100801c0006100040,619⟩,
  ⟨[17,17,14,12,9],0x4,0x80,636⟩,
  ⟨[18,14,12,9],0x7,0x40,619⟩,
  ⟨[19,14,12,9],0x7,0x40,619⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,14,12,9],0x6,0x40,619⟩,
  ⟨[21,14,12,9],0x6,0x40,619⟩,
  ⟨[22,14,12,9],0x6,0x40,619⟩,
  ⟨[23,14,12,9],0x6,0x40,619⟩,
  ⟨[15,12,9],0x242020401c70189014c008e004e0010,0x30000c00030000c000300000000414010c000000000,514⟩,
  ⟨[15,15,12,9],0x10100c40047000a,0x800007000180009100040,644⟩,
  ⟨[15,15,15,12,9],0x4,0x80,645⟩,
  ⟨[16,15,15,12,9],0x4,0x80,645⟩,
  ⟨[17,15,15,12,9],0x4,0x80,645⟩,
  ⟨[18,15,15,12,9],0x4,0x80,645⟩,
  ⟨[16,15,12,9],0x8400460009,0x100001c2006000040,644⟩,
  ⟨[16,16,15,12,9],0x4,0x80,650⟩,
  ⟨[17,16,15,12,9],0x4,0x80,650⟩,
  ⟨[17,15,12,9],0xc400460008,0x8000570401c00060c0040,644⟩,
  ⟨[17,17,15,12,9],0x3,0x40,653⟩,
  ⟨[18,15,12,9],0x7,0x40,644⟩]
def gateData41 : Array RowGate := #[
  ⟨[19,15,12,9],0x6,0x40,644⟩,
  ⟨[20,15,12,9],0x6,0x40,644⟩,
  ⟨[21,15,12,9],0x6,0x40,644⟩,
  ⟨[22,15,12,9],0x6,0x40,644⟩,
  ⟨[23,15,12,9],0x6,0x40,644⟩,
  ⟨[16,12,9],0x20101c401870149010b00ce004e000f,0xc000300a1402840000c0283000000004080000,514⟩,
  ⟨[16,16,12,9],0xc400460009,0x400007040180009140040,661⟩,
  ⟨[16,16,16,12,9],0x4,0x80,662⟩,
  ⟨[17,16,16,12,9],0x3,0x40,662⟩,
  ⟨[17,16,12,9],0xc400460008,0x260001c0006080040,661⟩,
  ⟨[17,17,16,12,9],0x3,0x40,665⟩,
  ⟨[18,16,12,9],0x6,0x40,661⟩,
  ⟨[19,16,12,9],0x6,0x40,661⟩,
  ⟨[20,16,12,9],0x6,0x40,661⟩,
  ⟨[21,16,12,9],0x6,0x40,661⟩,
  ⟨[22,16,12,9],0x6,0x40,661⟩]
def gateData42 : Array RowGate := #[
  ⟨[17,12,9],0x144010600c8008a004c000e,0x30000c0004000100000000000,514⟩,
  ⟨[17,17,12,9],0x6,0x40,672⟩,
  ⟨[18,17,12,9],0x6,0x40,672⟩,
  ⟨[19,17,12,9],0x6,0x40,672⟩,
  ⟨[20,17,12,9],0x6,0x40,672⟩,
  ⟨[21,17,12,9],0x6,0x40,672⟩,
  ⟨[22,17,12,9],0x5,0x40,672⟩,
  ⟨[18,12,9],0x143010500c70089004b000d,0x3000100004000100000000000,514⟩,
  ⟨[18,18,12,9],0x6,0x40,679⟩,
  ⟨[19,18,12,9],0x6,0x40,679⟩,
  ⟨[20,18,12,9],0x6,0x40,679⟩,
  ⟨[21,18,12,9],0x5,0x40,679⟩,
  ⟨[22,18,12,9],0x5,0x40,679⟩,
  ⟨[19,12,9],0x183014500c70089004b000d,0xc0003000000004080100000000000,514⟩,
  ⟨[19,19,12,9],0x6,0x40,685⟩,
  ⟨[20,19,12,9],0x5,0x40,685⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,19,12,9],0x5,0x40,685⟩,
  ⟨[20,12,9],0x10400c60088004a000c,0x100004000100000000000,514⟩,
  ⟨[20,20,12,9],0x5,0x40,689⟩,
  ⟨[21,20,12,9],0x5,0x40,689⟩,
  ⟨[21,12,9],0x10400c60088004a000c,0x200008000100000000000,514⟩,
  ⟨[21,21,12,9],0x5,0x40,692⟩,
  ⟨[22,12,9],0xa,0x0,514⟩,
  ⟨[23,12,9],0x9,0x0,514⟩,
  ⟨[24,12,9],0x9,0x0,514⟩,
  ⟨[25,12,9],0x9,0x0,514⟩,
  ⟨[26,12,9],0x9,0x0,514⟩,
  ⟨[27,12,9],0x8,0x0,514⟩,
  ⟨[28,12,9],0x8,0x0,514⟩,
  ⟨[13,9],0x1042000000000000000000000000000000000000000010010fc40f86000000000000000000000000000000000f420ec40e060dc80d4b000000000000000000000d010c830c450c070bc90b4c0a8e09d00000000000000000098309450908088b080d078f06910593049500000441040303c60389034b02ce028f01d20154009600560017,0x4700070029a00a64000c0003000270c038000c0809c401f0007c029828a5c002800a582039000c00030000ac02952c074029430a4cd01d00a48e00d3c0b0006e00a44002c00a40a02c00a3cc02c00a38e039001cca01130a35000a000347011380dcf00b00028200d24045000400a30002500a2c000800000028a04a2400000000032883000002872000000003ca195000000000,513⟩,
  ⟨[13,13,9],0x243020501c7018a014d00cf00500011,0x30000c00030000c029c00010029b300000000300000,701⟩,
  ⟨[13,13,13,9],0x10400c70049000c,0x4c000f00024001e140040,702⟩]
def gateData44 : Array RowGate := #[
  ⟨[13,13,13,13,9],0x8100440007,0x780029000080,703⟩,
  ⟨[13,13,13,13,13,9],0x3,0x80,704⟩,
  ⟨[14,13,13,13,13,9],0x3,0x80,704⟩,
  ⟨[14,13,13,13,9],0x430006,0x780068080080,703⟩,
  ⟨[14,14,13,13,13,9],0x3,0x80,707⟩,
  ⟨[15,13,13,13,9],0x5,0x80,703⟩,
  ⟨[16,13,13,13,9],0x5,0x80,703⟩,
  ⟨[17,13,13,13,9],0x4,0x40,703⟩,
  ⟨[18,13,13,13,9],0x4,0x40,703⟩,
  ⟨[19,13,13,13,9],0x4,0x40,703⟩,
  ⟨[14,13,13,9],0x10300c60049000a,0x9800130003c001e200040,702⟩,
  ⟨[14,14,13,13,9],0x430005,0x21000080,714⟩,
  ⟨[14,14,14,13,13,9],0x2,0x40,715⟩,
  ⟨[15,14,13,13,9],0x5,0x80,714⟩,
  ⟨[16,14,13,13,9],0x4,0x40,714⟩,
  ⟨[17,14,13,13,9],0x4,0x40,714⟩]
def gateData45 : Array RowGate := #[
  ⟨[18,14,13,13,9],0x4,0x80,714⟩,
  ⟨[15,13,13,9],0x10100c50047000a,0x800013000180009140040,702⟩,
  ⟨[15,15,13,13,9],0x4,0x80,721⟩,
  ⟨[16,15,13,13,9],0x4,0x80,721⟩,
  ⟨[17,15,13,13,9],0x4,0x80,721⟩,
  ⟨[18,15,13,13,9],0x4,0x80,721⟩,
  ⟨[16,13,13,9],0x14100c40047000a,0x3f0004000070c01c0006040040,702⟩,
  ⟨[16,16,13,13,9],0x4,0x80,726⟩,
  ⟨[17,16,13,13,9],0x4,0x80,726⟩,
  ⟨[18,16,13,13,9],0x4,0x80,726⟩,
  ⟨[17,13,13,9],0xc400460009,0x590001c0006100040,702⟩,
  ⟨[17,17,13,13,9],0x4,0x80,730⟩,
  ⟨[18,13,13,9],0x7,0x40,702⟩,
  ⟨[19,13,13,9],0x7,0x40,702⟩,
  ⟨[20,13,13,9],0x6,0x40,702⟩,
  ⟨[21,13,13,9],0x6,0x40,702⟩]
def gateData46 : Array RowGate := #[
  ⟨[22,13,13,9],0x6,0x40,702⟩,
  ⟨[23,13,13,9],0x6,0x40,702⟩,
  ⟨[14,13,9],0x20201c501870149010c00cf004e0010,0xc02a100a80029f00a78029d000000000200000,701⟩,
  ⟨[14,14,13,9],0x10100c50047000a,0x400006000180009040040,738⟩,
  ⟨[14,14,14,13,9],0x5,0x80,739⟩,
  ⟨[15,14,14,13,9],0x4,0x80,739⟩,
  ⟨[16,14,14,13,9],0x4,0x80,739⟩,
  ⟨[17,14,14,13,9],0x4,0x80,739⟩,
  ⟨[18,14,14,13,9],0x4,0x80,739⟩,
  ⟨[15,14,13,9],0x10100c40047000a,0x800007000180009100040,738⟩,
  ⟨[15,15,14,13,9],0x4,0x80,745⟩,
  ⟨[16,15,14,13,9],0x4,0x80,745⟩,
  ⟨[17,15,14,13,9],0x4,0x80,745⟩,
  ⟨[18,15,14,13,9],0x4,0x80,745⟩,
  ⟨[16,14,13,9],0x8400460009,0x100001c2006000040,738⟩,
  ⟨[16,16,14,13,9],0x4,0x80,750⟩]
def gateData47 : Array RowGate := #[
  ⟨[17,16,14,13,9],0x4,0x80,750⟩,
  ⟨[17,14,13,9],0xc400460008,0x590001c00060c0040,738⟩,
  ⟨[17,17,14,13,9],0x3,0x40,753⟩,
  ⟨[18,14,13,9],0x7,0x40,738⟩,
  ⟨[19,14,13,9],0x6,0x40,738⟩,
  ⟨[20,14,13,9],0x6,0x40,738⟩,
  ⟨[21,14,13,9],0x6,0x40,738⟩,
  ⟨[22,14,13,9],0x6,0x40,738⟩,
  ⟨[23,14,13,9],0x6,0x40,738⟩,
  ⟨[15,13,9],0x20101c401860149010b00ce004e000f,0xc00030000c02a30000c02a20000000002c0000,701⟩,
  ⟨[15,15,13,9],0xc400460009,0x1c00060c01800090c0040,761⟩,
  ⟨[15,15,15,13,9],0x4,0x80,762⟩,
  ⟨[16,15,15,13,9],0x4,0x80,762⟩,
  ⟨[17,15,15,13,9],0x4,0x80,762⟩,
  ⟨[16,15,13,9],0xc400460009,0x26000180009140040,761⟩,
  ⟨[16,16,15,13,9],0x4,0x80,766⟩]
def gateData48 : Array RowGate := #[
  ⟨[17,16,15,13,9],0x3,0x40,766⟩,
  ⟨[17,15,13,9],0xc400460008,0x260001c0006080040,761⟩,
  ⟨[17,17,15,13,9],0x3,0x40,769⟩,
  ⟨[18,15,13,9],0x6,0x40,761⟩,
  ⟨[19,15,13,9],0x6,0x40,761⟩,
  ⟨[20,15,13,9],0x6,0x40,761⟩,
  ⟨[21,15,13,9],0x6,0x40,761⟩,
  ⟨[22,15,13,9],0x6,0x40,761⟩,
  ⟨[16,13,9],0x1c301850148010a008d004d000e,0x30000c02a50000c000000a907004000000,701⟩,
  ⟨[16,16,13,9],0xc400460008,0x13000180009100040,776⟩,
  ⟨[16,16,16,13,9],0x3,0x40,777⟩,
  ⟨[17,16,16,13,9],0x3,0x40,777⟩,
  ⟨[17,16,13,9],0x6,0x40,776⟩,
  ⟨[18,16,13,9],0x6,0x40,776⟩,
  ⟨[19,16,13,9],0x6,0x40,776⟩,
  ⟨[20,16,13,9],0x6,0x40,776⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,16,13,9],0x6,0x40,776⟩,
  ⟨[22,16,13,9],0x5,0x40,776⟩,
  ⟨[17,13,9],0x183010500c70089004b000d,0x200000000101004000000000000000,701⟩,
  ⟨[17,17,13,9],0x6,0x40,786⟩,
  ⟨[18,17,13,9],0x6,0x40,786⟩,
  ⟨[19,17,13,9],0x6,0x40,786⟩,
  ⟨[20,17,13,9],0x6,0x40,786⟩,
  ⟨[21,17,13,9],0x5,0x40,786⟩,
  ⟨[22,17,13,9],0x5,0x40,786⟩,
  ⟨[18,13,9],0x1c30145010700c9004b000d,0x30001000040c0100004000000000140000,701⟩,
  ⟨[18,18,13,9],0x6,0x40,793⟩,
  ⟨[19,18,13,9],0x6,0x40,793⟩,
  ⟨[20,18,13,9],0x5,0x40,793⟩,
  ⟨[21,18,13,9],0x5,0x40,793⟩,
  ⟨[19,13,9],0x10400c60088004a000c,0x200004000000000000000,701⟩,
  ⟨[19,19,13,9],0x5,0x40,798⟩]
def gateData50 : Array RowGate := #[
  ⟨[20,19,13,9],0x5,0x40,798⟩,
  ⟨[21,19,13,9],0x5,0x40,798⟩,
  ⟨[20,13,9],0x10400c60088004a000c,0xc0004000000000000000,701⟩,
  ⟨[20,20,13,9],0x5,0x40,802⟩,
  ⟨[21,20,13,9],0x5,0x40,802⟩,
  ⟨[21,13,9],0xa,0x0,701⟩,
  ⟨[22,13,9],0x9,0x0,701⟩,
  ⟨[23,13,9],0x9,0x0,701⟩,
  ⟨[24,13,9],0x9,0x0,701⟩,
  ⟨[25,13,9],0x9,0x0,701⟩,
  ⟨[26,13,9],0x8,0x0,701⟩,
  ⟨[27,13,9],0x8,0x0,701⟩,
  ⟨[14,9],0xd81000000000000000000000000000000000000000000000d430d05000000000000000000000000000000000cc10c820c450c070bc90000000000000000000000000b810b440b060ac80a4b098d08cf000000000000000008820844080707c9074c06ce0610051204130000000003c303850348030a02cd024f02110153009500550017,0xd802b700ad8000e00148004b00118002200ad4002b000b8002e0007402b42807c02b32cac8c01f00ac4d2b0380b4002c002680030000c002af2c0c002ae340ac02ad38ab0f02b00154b00d30aad100c0002c100a1c034e2aa0009400080002002a90000002a810a9c00000000022a6340000000100013000000000,513⟩,
  ⟨[14,14,9],0x241020401c60189014b008e004e0010,0x300aec02ba00ae4009b00000000014ae09004000000,812⟩,
  ⟨[14,14,14,9],0x14201040087000a,0x400007040180009000786001000042,813⟩,
  ⟨[14,14,14,14,9],0x4,0x40,814⟩]
def gateData51 : Array RowGate := #[
  ⟨[15,14,14,14,9],0x4,0x80,814⟩,
  ⟨[16,14,14,14,9],0x4,0x80,814⟩,
  ⟨[17,14,14,14,9],0x4,0x80,814⟩,
  ⟨[18,14,14,14,9],0x4,0x80,814⟩,
  ⟨[15,14,14,9],0xc400460009,0x1c00060c01800090c0040,813⟩,
  ⟨[15,15,14,14,9],0x4,0x80,820⟩,
  ⟨[16,15,14,14,9],0x4,0x80,820⟩,
  ⟨[17,15,14,14,9],0x4,0x80,820⟩,
  ⟨[16,14,14,9],0xc400460009,0x26000180009140040,813⟩,
  ⟨[16,16,14,14,9],0x4,0x80,824⟩,
  ⟨[17,16,14,14,9],0x3,0x40,824⟩,
  ⟨[17,14,14,9],0xc400460008,0x260001c0006080040,813⟩,
  ⟨[17,17,14,14,9],0x3,0x40,827⟩,
  ⟨[18,14,14,9],0x6,0x40,813⟩,
  ⟨[19,14,14,9],0x6,0x40,813⟩,
  ⟨[20,14,14,9],0x6,0x40,813⟩]
def gateData52 : Array RowGate := #[
  ⟨[21,14,14,9],0x6,0x40,813⟩,
  ⟨[22,14,14,9],0x6,0x40,813⟩,
  ⟨[15,14,9],0x1c301860148010a00cd004d000f,0x2bf00af802bd00af0009c000000000280000,812⟩,
  ⟨[15,15,14,9],0x10400860009,0x7000182006000242001000044,834⟩,
  ⟨[15,15,15,14,9],0x4,0x80,835⟩,
  ⟨[16,15,15,14,9],0x4,0x80,835⟩,
  ⟨[17,15,15,14,9],0x3,0x40,835⟩,
  ⟨[16,15,14,9],0xc400460008,0x13000180009100040,834⟩,
  ⟨[16,16,15,14,9],0x3,0x40,839⟩,
  ⟨[17,16,15,14,9],0x3,0x40,839⟩,
  ⟨[17,15,14,9],0x6,0x40,834⟩,
  ⟨[18,15,14,9],0x6,0x40,834⟩,
  ⟨[19,15,14,9],0x6,0x40,834⟩,
  ⟨[20,15,14,9],0x6,0x40,834⟩,
  ⟨[21,15,14,9],0x6,0x40,834⟩,
  ⟨[22,15,14,9],0x5,0x40,834⟩]
def gateData53 : Array RowGate := #[
  ⟨[16,14,9],0x1810144010800ca008c004c000d,0xc000300b0402c0002740004000000,812⟩,
  ⟨[16,16,14,9],0xc300450007,0x70001800090c0040,848⟩,
  ⟨[16,16,16,14,9],0x3,0x40,849⟩,
  ⟨[17,16,14,9],0x6,0x40,848⟩,
  ⟨[18,16,14,9],0x6,0x40,848⟩,
  ⟨[19,16,14,9],0x6,0x40,848⟩,
  ⟨[20,16,14,9],0x6,0x40,848⟩,
  ⟨[21,16,14,9],0x5,0x40,848⟩,
  ⟨[22,16,14,9],0x5,0x40,848⟩,
  ⟨[17,14,9],0x143010500c70089004b000d,0x30000c0003000100000000000,812⟩,
  ⟨[17,17,14,9],0x6,0x40,857⟩,
  ⟨[18,17,14,9],0x6,0x40,857⟩,
  ⟨[19,17,14,9],0x6,0x40,857⟩,
  ⟨[20,17,14,9],0x5,0x40,857⟩,
  ⟨[21,17,14,9],0x5,0x40,857⟩,
  ⟨[18,14,9],0x183014501070089004b000d,0xc00030000c0000000104000000000,812⟩]
def gateData54 : Array RowGate := #[
  ⟨[18,18,14,9],0x6,0x40,863⟩,
  ⟨[19,18,14,9],0x5,0x40,863⟩,
  ⟨[20,18,14,9],0x5,0x40,863⟩,
  ⟨[21,18,14,9],0x5,0x40,863⟩,
  ⟨[19,14,9],0x10400c60088004a000c,0xc0003000100000000000,812⟩,
  ⟨[19,19,14,9],0x5,0x40,868⟩,
  ⟨[20,19,14,9],0x5,0x40,868⟩,
  ⟨[21,19,14,9],0x5,0x40,868⟩,
  ⟨[20,14,9],0x10400c60088004a000c,0xc0003000200000000000,812⟩,
  ⟨[20,20,14,9],0x5,0x40,872⟩,
  ⟨[21,14,9],0x9,0x0,812⟩,
  ⟨[22,14,9],0x9,0x0,812⟩,
  ⟨[23,14,9],0x9,0x0,812⟩,
  ⟨[24,14,9],0x9,0x0,812⟩,
  ⟨[25,14,9],0x8,0x0,812⟩,
  ⟨[26,14,9],0x8,0x0,812⟩]
def gateData55 : Array RowGate := #[
  ⟨[27,14,9],0x8,0x0,812⟩,
  ⟨[15,9],0xd020cc40000000000000000000000000000000000000c810c440c060bc800000000000000000000000000000b830b450a870a0a098b08ce000000000000000008820844080607c8074b06cd060f05510494000000000442040503c70389034c030e02d001d3011400570017,0xb5002d300b4802d100170004200030002f00038000c0cb40601f00b3c901b00b38a01b00b34c2cc340a000300019402cb000b802ca280ac02c93007402c834b1ce01d00154f00d40074000a3003520080009402c600020000800b1402c400000000018000d2c344000000004011100000000a2c2580000,513⟩,
  ⟨[15,15,9],0x20201850148010a008c004e0010,0xb6000040027812d700b58000000b544003000000,881⟩,
  ⟨[15,15,15,9],0x8400460009,0x7001a4100f000080,882⟩,
  ⟨[15,15,15,15,9],0x4,0x80,883⟩,
  ⟨[16,15,15,15,9],0x3,0x40,883⟩,
  ⟨[17,15,15,15,9],0x3,0x40,883⟩,
  ⟨[16,15,15,9],0xc300450007,0x70001800090c0040,882⟩,
  ⟨[16,16,15,15,9],0x3,0x40,887⟩,
  ⟨[17,15,15,9],0x6,0x40,882⟩,
  ⟨[18,15,15,9],0x6,0x40,882⟩,
  ⟨[19,15,15,9],0x6,0x40,882⟩,
  ⟨[20,15,15,9],0x6,0x40,882⟩,
  ⟨[21,15,15,9],0x5,0x40,882⟩,
  ⟨[22,15,15,9],0x5,0x40,882⟩,
  ⟨[16,15,9],0x1810144010700c9008b004c000d,0xc000300b6802d90000c0000000000,881⟩]
def gateData56 : Array RowGate := #[
  ⟨[16,16,15,9],0xc300450007,0x1c0006080180009080040,895⟩,
  ⟨[16,16,16,15,9],0x3,0x40,896⟩,
  ⟨[17,16,15,9],0x6,0x40,895⟩,
  ⟨[18,16,15,9],0x6,0x40,895⟩,
  ⟨[19,16,15,9],0x6,0x40,895⟩,
  ⟨[20,16,15,9],0x5,0x40,895⟩,
  ⟨[21,16,15,9],0x5,0x40,895⟩,
  ⟨[17,15,9],0x183014501070089004b000d,0xc00030000c0000000101000000000,881⟩,
  ⟨[17,17,15,9],0x6,0x40,903⟩,
  ⟨[18,17,15,9],0x6,0x40,903⟩,
  ⟨[19,17,15,9],0x5,0x40,903⟩,
  ⟨[20,17,15,9],0x5,0x40,903⟩,
  ⟨[21,17,15,9],0x5,0x40,903⟩,
  ⟨[18,15,9],0x14401060088004a000c,0x30000c0000000103000000000,881⟩,
  ⟨[18,18,15,9],0x5,0x40,909⟩,
  ⟨[19,18,15,9],0x5,0x40,909⟩]
def gateData57 : Array RowGate := #[
  ⟨[20,18,15,9],0x5,0x40,909⟩,
  ⟨[21,18,15,9],0x5,0x40,909⟩,
  ⟨[19,15,9],0x14401060088004a000c,0x30000c0000000105000000000,881⟩,
  ⟨[19,19,15,9],0x5,0x40,914⟩,
  ⟨[20,19,15,9],0x5,0x40,914⟩,
  ⟨[20,15,9],0x14401060088004a000c,0x30000c0008000107000000000,881⟩,
  ⟨[20,20,15,9],0x5,0x40,917⟩,
  ⟨[21,15,9],0x9,0x0,881⟩,
  ⟨[22,15,9],0x9,0x0,881⟩,
  ⟨[23,15,9],0x9,0x0,881⟩,
  ⟨[24,15,9],0x8,0x0,881⟩,
  ⟨[25,15,9],0x8,0x0,881⟩,
  ⟨[26,15,9],0x8,0x0,881⟩,
  ⟨[27,15,9],0x7,0x0,881⟩,
  ⟨[16,9],0xb810b430000000000000000000000000000000000000b010ac30a850a4700000000000000000000000000000a0209c4090608c807ca074c0000000000000000070106c306850648060a058c050e045003d10000000003820344030702c9028b024d01d00152009400530015,0xbb002eb00ba802e900ba0005600038003500054000e0cb9c501b0007000150803872e62408802e52c09c0027000ac02e4000b8001d00b8cb01d00b88d01f00b84e2e03c07c000a3c02002df00b7800080002002dd0001402dc3400002db1800000002c0113000000000,513⟩,
  ⟨[16,16,9],0x1810144010600c9008c004c000d,0xc02f000bbc02ee00bb40004000000,926⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,16,16,9],0xc300450007,0x13000180009040040,927⟩,
  ⟨[16,16,16,16,9],0x3,0x40,928⟩,
  ⟨[17,16,16,9],0x6,0x40,927⟩,
  ⟨[18,16,16,9],0x6,0x40,927⟩,
  ⟨[19,16,16,9],0x5,0x40,927⟩,
  ⟨[20,16,16,9],0x5,0x40,927⟩,
  ⟨[21,16,16,9],0x5,0x40,927⟩,
  ⟨[17,16,9],0x142010400c60088004a000c,0x30000c0003000100000000000,926⟩,
  ⟨[17,17,16,9],0x6,0x40,935⟩,
  ⟨[18,17,16,9],0x5,0x40,935⟩,
  ⟨[19,17,16,9],0x5,0x40,935⟩,
  ⟨[20,17,16,9],0x5,0x40,935⟩,
  ⟨[21,17,16,9],0x5,0x40,935⟩,
  ⟨[18,16,9],0x10400c60088004a000c,0xc00030000c0000000000,926⟩,
  ⟨[18,18,16,9],0x5,0x40,941⟩,
  ⟨[19,18,16,9],0x5,0x40,941⟩]
def gateData59 : Array RowGate := #[
  ⟨[20,18,16,9],0x5,0x40,941⟩,
  ⟨[19,16,9],0x10400c60088004a000c,0xbcc02f200bc40004000000,926⟩,
  ⟨[19,19,16,9],0x5,0x40,945⟩,
  ⟨[20,19,16,9],0x5,0x40,945⟩,
  ⟨[20,16,9],0xc500870049000b,0x3000100000000000,926⟩,
  ⟨[20,20,16,9],0x4,0x40,948⟩,
  ⟨[21,16,9],0x9,0x0,926⟩,
  ⟨[22,16,9],0x9,0x0,926⟩,
  ⟨[23,16,9],0x8,0x0,926⟩,
  ⟨[24,16,9],0x8,0x0,926⟩,
  ⟨[25,16,9],0x8,0x0,926⟩,
  ⟨[26,16,9],0x7,0x0,926⟩,
  ⟨[17,9],0xc0200000000000000000000000000000000000000000b820b440b0600000000000000000000000000000ac10a03094509070809070a000000000000000006c10643060505c70589054b04cd040f0351000000000000030302c50288024a020c01cd014f00d100520014,0x17c02fe00bf412fc001a8001500070001504bec201c0005432fa1025400170007030151c14880190005c101c140549027000d00027040bc02f9000bc002f0007c02f83006c02f734bd8e01b00bd4f2f44002000250002000080002000050001400003000000002000000000c0000,513⟩,
  ⟨[17,17,9],0x10400c60088004a000c,0xc04030000bfc0000000000,956⟩,
  ⟨[17,17,17,9],0x5,0x40,957⟩,
  ⟨[18,17,17,9],0x5,0x40,957⟩]
def gateData60 : Array RowGate := #[
  ⟨[19,17,17,9],0x5,0x40,957⟩,
  ⟨[20,17,17,9],0x5,0x40,957⟩,
  ⟨[18,17,9],0x10400c60088004a000c,0xc10030300c080000000000,956⟩,
  ⟨[18,18,17,9],0x5,0x40,962⟩,
  ⟨[19,18,17,9],0x5,0x40,962⟩,
  ⟨[20,18,17,9],0x5,0x40,962⟩,
  ⟨[19,17,9],0x10300c500870049000b,0xc000300c140000000000,956⟩,
  ⟨[19,19,17,9],0x5,0x40,966⟩,
  ⟨[20,19,17,9],0x4,0x40,966⟩,
  ⟨[20,17,9],0x9,0x0,956⟩,
  ⟨[21,17,9],0x9,0x0,956⟩,
  ⟨[22,17,9],0x8,0x0,956⟩,
  ⟨[23,17,9],0x8,0x0,956⟩,
  ⟨[24,17,9],0x8,0x0,956⟩,
  ⟨[25,17,9],0x7,0x0,956⟩,
  ⟨[26,17,9],0x7,0x0,956⟩]
def gateData61 : Array RowGate := #[
  ⟨[18,9],0xa430a0500000000000000000000000000000000098208c4088607c806ca000000000000000000000682060405c60588054a04cc044e03900000000000000341030502c70289024b020d018f011000910013,0x30c001bc0080000f01017000f0230b0c1f000190005c301c1c08c00190805c501c240d0000c000d0103500c2800350006c03092c06c030834088030738c18f00400094000500020000800020000500000e00000000a000000007000000003,513⟩,
  ⟨[18,18,9],0x10300c500870049000b,0xc3c030e00c340000000000,976⟩,
  ⟨[18,18,18,9],0x5,0x40,977⟩,
  ⟨[19,18,18,9],0x5,0x40,977⟩,
  ⟨[20,18,18,9],0x4,0x40,977⟩,
  ⟨[19,18,9],0xc400860048000a,0x30000c0000000000,976⟩,
  ⟨[19,19,18,9],0x4,0x40,981⟩,
  ⟨[20,18,9],0x9,0x0,976⟩,
  ⟨[21,18,9],0x8,0x0,976⟩,
  ⟨[22,18,9],0x8,0x0,976⟩,
  ⟨[23,18,9],0x8,0x0,976⟩,
  ⟨[24,18,9],0x7,0x0,976⟩,
  ⟨[25,18,9],0x7,0x0,976⟩,
  ⟨[26,18,9],0x7,0x0,976⟩,
  ⟨[19,9],0x90400000000000000000000000000000000000008c108440747064900000000000000000000060105c30545050704c9044b03cd030f000000000000000002c202840247020901cc018e011000900012,0x41000d820190008c0081040e80023040644316180e800230c064631520c50000e00038005204118001b000880313280880312300ec031134c40e00400000000500020000500014000500000d000000009000000006,513⟩,
  ⟨[19,19,9],0xc400860048000a,0x31800c5c0000000000,990⟩]
def gateData62 : Array RowGate := #[
  ⟨[19,19,19,9],0x4,0x40,991⟩,
  ⟨[20,19,9],0x8,0x0,990⟩,
  ⟨[21,19,9],0x8,0x0,990⟩,
  ⟨[22,19,9],0x8,0x0,990⟩,
  ⟨[23,19,9],0x7,0x0,990⟩,
  ⟨[24,19,9],0x7,0x0,990⟩,
  ⟨[25,19,9],0x7,0x0,990⟩,
  ⟨[20,9],0x243020501c70189014b010d008f0011,0x400014000500014000400000c000000008,513⟩,
  ⟨[20,20,9],0x8,0x0,999⟩,
  ⟨[21,20,9],0x8,0x0,999⟩,
  ⟨[22,20,9],0x7,0x0,999⟩,
  ⟨[23,20,9],0x7,0x0,999⟩,
  ⟨[24,20,9],0x7,0x0,999⟩,
  ⟨[25,20,9],0x7,0x0,999⟩,
  ⟨[21,9],0x20501c70189014b010d008f0011,0x400014000500014000500000e00000000b,513⟩,
  ⟨[21,21,9],0x7,0x0,1006⟩]
def gateData63 : Array RowGate := #[
  ⟨[22,21,9],0x7,0x0,1006⟩,
  ⟨[23,21,9],0x7,0x0,1006⟩,
  ⟨[24,21,9],0x7,0x0,1006⟩,
  ⟨[25,21,9],0x6,0x0,1006⟩,
  ⟨[22,9],0x1c401860148010a00cc008e0010,0x400014000500014000000000c,513⟩,
  ⟨[22,22,9],0x7,0x0,1012⟩,
  ⟨[23,22,9],0x7,0x0,1012⟩,
  ⟨[24,22,9],0x6,0x0,1012⟩,
  ⟨[23,9],0x1860148010a00cc008e0010,0x400014000500014000500000e,513⟩,
  ⟨[23,23,9],0x6,0x0,1016⟩,
  ⟨[24,23,9],0x6,0x0,1016⟩,
  ⟨[24,9],0x145010700c9008b004d000f,0x140005000140,513⟩,
  ⟨[24,24,9],0x6,0x0,1019⟩,
  ⟨[25,9],0xd,0x0,513⟩,
  ⟨[26,9],0xc,0x0,513⟩,
  ⟨[27,9],0xc,0x0,513⟩]
def gateData64 : Array RowGate := #[
  ⟨[28,9],0xc,0x0,513⟩,
  ⟨[29,9],0xb,0x0,513⟩,
  ⟨[30,9],0xb,0x0,513⟩,
  ⟨[31,9],0xb,0x0,513⟩,
  ⟨[32,9],0xa,0x0,513⟩,
  ⟨[10],0x1bc11b831b471b0a000000000000000000000000000000001ac31a861a481a0a19cc000000000000000000000000000019841947190918cb188d184e000000000000000000000000180517c8178a174c170d16cf169100000000000000001644160615c9158b154c14cf1412135312d500000000000012861248120a11cc114f10d110130f550e570d19000000000cc70c890c4c0bcf0b120a93099508d70799069a059c0545050804cb044f03d10353029501d7015800da009c005d001f,0x34f00d38034d00d30034b00d28034900d20034700d18034500d10034300d08008300d04034000cfc005d000c0002b00074033e00cf4033c00cec0065000e4033a380e4033940ce1103900cdd1336480ac001140cd4033400ccc0332000e00331380e00330400e0032f44cb9203800258e01640028000d04044901648028000d0c044b01650cb5832c00cac032a001680329380f8032840c9d103e00060f011000dc201620061101100058a0184c034001108058c01854c99800d00044401638061700d00044601640061932500c90032300014032234014032128014032040014000028c7d300000000231e54000031d3c000031c2cc6c031a00c640,0⟩,
  ⟨[11,10],0x13410000000000000000000000000000000000000000000013021283000000000000000000000000000000000000124111c311841106000000000000000000000000000010c1108310050fc70f4a0e8c000000000000000000000e410e030dc50d880d0b0c8d0b8f0a910000000000000a410a0309c60989094b090d07d00692055404560000040103c303870349030b02ce02500212019401160098001a,0x1700038001500038100b0002c009f0802c000c0002c2360000e0000a00034102c000b0035f240ac035e28d74b031000c4003e000cc003300d70a03300d6cc00d00044703720d68e00a00034101124059003700168035900134005a00168001100058604a24d60e3573c044001620128a35640d55100d00044201628128b0184c034001110058c0185401000250002000080000c035400000035324d48000000010f00000010600000d45000000d412,1029⟩,
  ⟨[11,11,10],0x2c202840247020901cc014e011000930015,0x30000c00030000c03610000c000434010000000010f000000007,1030⟩,
  ⟨[11,11,11,10],0x243018700ca004c000f,0x1c00060401800090418420090007843621c0780068200080,1031⟩,
  ⟨[11,11,11,11,10],0xc100840047000a,0x1e000a40029000080,1032⟩,
  ⟨[11,11,11,11,11,10],0x430006,0x58000080,1033⟩,
  ⟨[11,11,11,11,11,11,10],0x3,0x80,1034⟩,
  ⟨[12,11,11,11,11,11,10],0x2,0x40,1034⟩,
  ⟨[13,11,11,11,11,11,10],0x2,0x40,1034⟩,
  ⟨[12,11,11,11,11,10],0x430005,0x58000080,1033⟩,
  ⟨[12,12,11,11,11,11,10],0x2,0x40,1038⟩]
def gateData65 : Array RowGate := #[
  ⟨[13,12,11,11,11,11,10],0x2,0x40,1038⟩,
  ⟨[13,11,11,11,11,10],0x4,0x80,1033⟩,
  ⟨[14,11,11,11,11,10],0x4,0x80,1033⟩,
  ⟨[15,11,11,11,11,10],0x4,0x80,1033⟩,
  ⟨[16,11,11,11,11,10],0x3,0x40,1033⟩,
  ⟨[17,11,11,11,11,10],0x3,0x40,1033⟩,
  ⟨[12,11,11,11,10],0x8400460008,0xa80021000080,1032⟩,
  ⟨[12,12,11,11,11,10],0x420004,0x84000080,1046⟩,
  ⟨[12,12,12,11,11,11,10],0x2,0x40,1047⟩,
  ⟨[13,12,11,11,11,10],0x4,0x80,1046⟩,
  ⟨[14,12,11,11,11,10],0x4,0x80,1046⟩,
  ⟨[15,12,11,11,11,10],0x3,0x40,1046⟩,
  ⟨[16,12,11,11,11,10],0x3,0x40,1046⟩,
  ⟨[13,11,11,11,10],0x8300450008,0x1ac0021000080,1032⟩,
  ⟨[13,13,11,11,11,10],0x4,0x80,1053⟩,
  ⟨[14,13,11,11,11,10],0x3,0x40,1053⟩]
def gateData66 : Array RowGate := #[
  ⟨[15,13,11,11,11,10],0x3,0x40,1053⟩,
  ⟨[16,13,11,11,11,10],0x3,0x40,1053⟩,
  ⟨[14,11,11,11,10],0x8300450007,0xd8c0021000080,1032⟩,
  ⟨[14,14,11,11,11,10],0x3,0x40,1058⟩,
  ⟨[15,14,11,11,11,10],0x3,0x40,1058⟩,
  ⟨[16,14,11,11,11,10],0x3,0x40,1058⟩,
  ⟨[15,11,11,11,10],0x8100440007,0x18001a000080,1032⟩,
  ⟨[15,15,11,11,11,10],0x3,0x80,1062⟩,
  ⟨[16,11,11,11,10],0x6,0x80,1032⟩,
  ⟨[17,11,11,11,10],0x5,0x40,1032⟩,
  ⟨[18,11,11,11,10],0x5,0x40,1032⟩,
  ⟨[19,11,11,11,10],0x5,0x80,1032⟩,
  ⟨[20,11,11,11,10],0x5,0x80,1032⟩,
  ⟨[12,11,11,10],0x1c201460089004b000d,0x260001c006904018000908184301a000040,1031⟩,
  ⟨[12,12,11,11,10],0x8300460008,0xa80029000080,1069⟩,
  ⟨[12,12,12,11,11,10],0x420004,0x58000080,1070⟩]
def gateData67 : Array RowGate := #[
  ⟨[12,12,12,12,11,11,10],0x2,0x40,1071⟩,
  ⟨[13,12,12,11,11,10],0x4,0x80,1070⟩,
  ⟨[14,12,12,11,11,10],0x3,0x40,1070⟩,
  ⟨[15,12,12,11,11,10],0x3,0x40,1070⟩,
  ⟨[16,12,12,11,11,10],0x3,0x40,1070⟩,
  ⟨[13,12,11,11,10],0x8100440007,0x780021000080,1069⟩,
  ⟨[13,13,12,11,11,10],0x3,0x80,1077⟩,
  ⟨[14,13,12,11,11,10],0x3,0x80,1077⟩,
  ⟨[15,13,12,11,11,10],0x3,0x80,1077⟩,
  ⟨[16,13,12,11,11,10],0x3,0x80,1077⟩,
  ⟨[14,12,11,11,10],0x8100440007,0x240021000080,1069⟩,
  ⟨[14,14,12,11,11,10],0x3,0x80,1082⟩,
  ⟨[15,14,12,11,11,10],0x3,0x80,1082⟩,
  ⟨[15,12,11,11,10],0x8100440007,0x18001a000080,1069⟩,
  ⟨[15,15,12,11,11,10],0x3,0x80,1085⟩,
  ⟨[16,12,11,11,10],0x5,0x80,1069⟩]
def gateData68 : Array RowGate := #[
  ⟨[17,12,11,11,10],0x5,0x80,1069⟩,
  ⟨[18,12,11,11,10],0x5,0x80,1069⟩,
  ⟨[19,12,11,11,10],0x5,0x80,1069⟩,
  ⟨[20,12,11,11,10],0x5,0x80,1069⟩,
  ⟨[13,11,11,10],0x14100c50088004b000d,0x2000040007d0403c000f000040,1031⟩,
  ⟨[13,13,11,11,10],0x8200440007,0x840021000080,1092⟩,
  ⟨[13,13,13,11,11,10],0x3,0x40,1093⟩,
  ⟨[14,13,13,11,11,10],0x3,0x80,1093⟩,
  ⟨[15,13,13,11,11,10],0x3,0x80,1093⟩,
  ⟨[14,13,11,11,10],0x8100440007,0x240021000080,1092⟩,
  ⟨[14,14,13,11,11,10],0x3,0x80,1097⟩,
  ⟨[15,14,13,11,11,10],0x3,0x80,1097⟩,
  ⟨[15,13,11,11,10],0x8100440007,0x24006b000080,1092⟩,
  ⟨[15,15,13,11,11,10],0x3,0x80,1100⟩,
  ⟨[16,13,11,11,10],0x5,0x80,1092⟩,
  ⟨[17,13,11,11,10],0x5,0x80,1092⟩]
def gateData69 : Array RowGate := #[
  ⟨[18,13,11,11,10],0x5,0x80,1092⟩,
  ⟨[19,13,11,11,10],0x5,0x80,1092⟩,
  ⟨[20,13,11,11,10],0x4,0x40,1092⟩,
  ⟨[14,11,11,10],0x14400c8008a000d,0x200004010570804c03641c03c0001000047,1031⟩,
  ⟨[14,14,11,11,10],0x8100440007,0x24002a000080,1107⟩,
  ⟨[14,14,14,11,11,10],0x3,0x80,1108⟩,
  ⟨[15,14,14,11,11,10],0x3,0x80,1108⟩,
  ⟨[15,14,11,11,10],0x5,0x80,1107⟩,
  ⟨[16,14,11,11,10],0x5,0x80,1107⟩,
  ⟨[17,14,11,11,10],0x5,0x80,1107⟩,
  ⟨[18,14,11,11,10],0x5,0x80,1107⟩,
  ⟨[19,14,11,11,10],0x4,0x40,1107⟩,
  ⟨[15,11,11,10],0x14200c50048000b,0x3f0004000070c01c0006080040,1031⟩,
  ⟨[15,15,11,11,10],0x5,0x80,1116⟩,
  ⟨[16,15,11,11,10],0x5,0x80,1116⟩,
  ⟨[17,15,11,11,10],0x5,0x80,1116⟩]
def gateData70 : Array RowGate := #[
  ⟨[18,15,11,11,10],0x4,0x80,1116⟩,
  ⟨[19,15,11,11,10],0x4,0x80,1116⟩,
  ⟨[16,11,11,10],0x14100c50047000b,0x720008000100401c0006100040,1031⟩,
  ⟨[16,16,11,11,10],0x5,0xc80,1122⟩,
  ⟨[17,16,11,11,10],0x4,0x80,1122⟩,
  ⟨[18,16,11,11,10],0x4,0x80,1122⟩,
  ⟨[19,16,11,11,10],0x4,0x80,1122⟩,
  ⟨[17,11,11,10],0xc50047000b,0x59000400007080040,1031⟩,
  ⟨[17,17,11,11,10],0x4,0xc80,1127⟩,
  ⟨[18,17,11,11,10],0x4,0xc80,1127⟩,
  ⟨[18,11,11,10],0xc30046000a,0x3f000400007100040,1031⟩,
  ⟨[18,18,11,11,10],0x4,0xc80,1130⟩,
  ⟨[19,11,11,10],0x7,0x40,1031⟩,
  ⟨[20,11,11,10],0x7,0x40,1031⟩,
  ⟨[21,11,11,10],0x7,0x40,1031⟩,
  ⟨[22,11,11,10],0x7,0x40,1031⟩]
def gateData71 : Array RowGate := #[
  ⟨[23,11,11,10],0x6,0x40,1031⟩,
  ⟨[24,11,11,10],0x6,0x40,1031⟩,
  ⟨[12,11,10],0x2c10283024601c9014b00ce009000520012,0x30000c00030001003681c00000980c00003671cd980365000000,1030⟩,
  ⟨[12,12,11,10],0x14201060089004b000d,0x4000070403c000f00208701a000040,1138⟩,
  ⟨[12,12,12,11,10],0x8300460008,0xa80029000080,1139⟩,
  ⟨[12,12,12,12,11,10],0x420004,0x58000080,1140⟩,
  ⟨[12,12,12,12,12,11,10],0x2,0x40,1141⟩,
  ⟨[13,12,12,12,11,10],0x3,0x40,1140⟩,
  ⟨[14,12,12,12,11,10],0x3,0x40,1140⟩,
  ⟨[15,12,12,12,11,10],0x3,0x40,1140⟩,
  ⟨[16,12,12,12,11,10],0x3,0x40,1140⟩,
  ⟨[13,12,12,11,10],0x8300450007,0x2640021000080,1139⟩,
  ⟨[13,13,12,12,11,10],0x3,0x40,1147⟩,
  ⟨[14,13,12,12,11,10],0x3,0x40,1147⟩,
  ⟨[15,13,12,12,11,10],0x3,0x40,1147⟩,
  ⟨[14,12,12,11,10],0x8100440007,0x240021000080,1139⟩]
def gateData72 : Array RowGate := #[
  ⟨[14,14,12,12,11,10],0x3,0x80,1151⟩,
  ⟨[15,14,12,12,11,10],0x3,0x80,1151⟩,
  ⟨[15,12,12,11,10],0x8100440007,0x24001a000080,1139⟩,
  ⟨[15,15,12,12,11,10],0x3,0x80,1154⟩,
  ⟨[16,12,12,11,10],0x5,0x80,1139⟩,
  ⟨[17,12,12,11,10],0x5,0x80,1139⟩,
  ⟨[18,12,12,11,10],0x5,0x80,1139⟩,
  ⟨[19,12,12,11,10],0x5,0x80,1139⟩,
  ⟨[20,12,12,11,10],0x4,0x40,1139⟩,
  ⟨[13,12,11,10],0x10500c8008a000d,0x4c000f000680001000043,1138⟩,
  ⟨[13,13,12,11,10],0x8200440007,0x84002a000080,1161⟩,
  ⟨[13,13,13,12,11,10],0x3,0x40,1162⟩,
  ⟨[14,13,13,12,11,10],0x3,0x80,1162⟩,
  ⟨[15,13,13,12,11,10],0x3,0x80,1162⟩,
  ⟨[14,13,12,11,10],0x8100440007,0x24002a000080,1161⟩,
  ⟨[14,14,13,12,11,10],0x3,0x80,1166⟩]
def gateData73 : Array RowGate := #[
  ⟨[15,14,13,12,11,10],0x3,0x80,1166⟩,
  ⟨[15,13,12,11,10],0x5,0x80,1161⟩,
  ⟨[16,13,12,11,10],0x5,0x80,1161⟩,
  ⟨[17,13,12,11,10],0x5,0x80,1161⟩,
  ⟨[18,13,12,11,10],0x5,0x80,1161⟩,
  ⟨[19,13,12,11,10],0x4,0x40,1161⟩,
  ⟨[14,12,11,10],0x10400c7008a000c,0x9800130003c0001000046,1138⟩,
  ⟨[14,14,12,11,10],0x8100440007,0x78002a000080,1174⟩,
  ⟨[14,14,14,12,11,10],0x3,0x80,1175⟩,
  ⟨[15,14,12,11,10],0x5,0x80,1174⟩,
  ⟨[16,14,12,11,10],0x5,0x80,1174⟩,
  ⟨[17,14,12,11,10],0x5,0x80,1174⟩,
  ⟨[18,14,12,11,10],0x4,0x40,1174⟩,
  ⟨[19,14,12,11,10],0x4,0x40,1174⟩,
  ⟨[15,12,11,10],0x18201050048000b,0x3f0008010100001c20070001810091c0040,1138⟩,
  ⟨[15,15,12,11,10],0x5,0x80,1182⟩]
def gateData74 : Array RowGate := #[
  ⟨[16,15,12,11,10],0x5,0x80,1182⟩,
  ⟨[17,15,12,11,10],0x4,0x80,1182⟩,
  ⟨[18,15,12,11,10],0x4,0x80,1182⟩,
  ⟨[19,15,12,11,10],0x4,0x80,1182⟩,
  ⟨[16,12,11,10],0x10100c50047000a,0x1c800260001c00060c0040,1138⟩,
  ⟨[16,16,12,11,10],0x4,0x80,1188⟩,
  ⟨[17,16,12,11,10],0x4,0x80,1188⟩,
  ⟨[18,16,12,11,10],0x4,0x80,1188⟩,
  ⟨[17,12,11,10],0x1050047000a,0x16400100001c1006180040,1138⟩,
  ⟨[17,17,12,11,10],0x4,0xc80,1192⟩,
  ⟨[18,17,12,11,10],0x4,0xc80,1192⟩,
  ⟨[18,12,11,10],0xc40046000a,0xfc00200c04000070c0040,1138⟩,
  ⟨[18,18,12,11,10],0x4,0xc80,1195⟩,
  ⟨[19,12,11,10],0x7,0x40,1138⟩,
  ⟨[20,12,11,10],0x7,0x40,1138⟩,
  ⟨[21,12,11,10],0x7,0x40,1138⟩]
def gateData75 : Array RowGate := #[
  ⟨[22,12,11,10],0x6,0x40,1138⟩,
  ⟨[23,12,11,10],0x6,0x40,1138⟩,
  ⟨[24,12,11,10],0x6,0x40,1138⟩,
  ⟨[13,11,10],0x2810243020601c8018a010d008f00510011,0xc00030000c00030000c000000da46000000105004000000,1030⟩,
  ⟨[13,13,11,10],0x1040088004a000c,0x4c000f00184701a000040,1203⟩,
  ⟨[13,13,13,11,10],0x8200440007,0xa80029000080,1204⟩,
  ⟨[13,13,13,13,11,10],0x3,0x40,1205⟩,
  ⟨[14,13,13,13,11,10],0x3,0x40,1205⟩,
  ⟨[15,13,13,13,11,10],0x3,0x80,1205⟩,
  ⟨[14,13,13,11,10],0x8100440007,0x78002a000080,1204⟩,
  ⟨[14,14,13,13,11,10],0x3,0x80,1209⟩,
  ⟨[15,13,13,11,10],0x5,0x80,1204⟩,
  ⟨[16,13,13,11,10],0x5,0x80,1204⟩,
  ⟨[17,13,13,11,10],0x5,0x80,1204⟩,
  ⟨[18,13,13,11,10],0x4,0x40,1204⟩,
  ⟨[19,13,13,11,10],0x4,0x40,1204⟩]
def gateData76 : Array RowGate := #[
  ⟨[14,13,11,10],0xc300860049000b,0x260004c000f000040,1203⟩,
  ⟨[14,14,13,11,10],0x430006,0x21000080,1216⟩,
  ⟨[14,14,14,13,11,10],0x3,0x80,1217⟩,
  ⟨[15,14,13,11,10],0x5,0x80,1216⟩,
  ⟨[16,14,13,11,10],0x5,0x80,1216⟩,
  ⟨[17,14,13,11,10],0x4,0x40,1216⟩,
  ⟨[18,14,13,11,10],0x4,0x80,1216⟩,
  ⟨[19,14,13,11,10],0x4,0x80,1216⟩,
  ⟨[15,13,11,10],0x14100c50047000a,0x20000400007040180009180040,1203⟩,
  ⟨[15,15,13,11,10],0x5,0x80,1224⟩,
  ⟨[16,15,13,11,10],0x4,0x80,1224⟩,
  ⟨[17,15,13,11,10],0x4,0x80,1224⟩,
  ⟨[18,15,13,11,10],0x4,0x80,1224⟩,
  ⟨[16,13,11,10],0x14100c50047000a,0x3f0004000071001c0006080040,1203⟩,
  ⟨[16,16,13,11,10],0x4,0x80,1229⟩,
  ⟨[17,16,13,11,10],0x4,0x80,1229⟩]
def gateData77 : Array RowGate := #[
  ⟨[18,16,13,11,10],0x4,0x80,1229⟩,
  ⟨[17,13,11,10],0xc40046000a,0x8000100c01c0006140040,1203⟩,
  ⟨[17,17,13,11,10],0x4,0x80,1233⟩,
  ⟨[18,17,13,11,10],0x4,0xc80,1233⟩,
  ⟨[18,13,11,10],0x7,0x40,1203⟩,
  ⟨[19,13,11,10],0x7,0x40,1203⟩,
  ⟨[20,13,11,10],0x7,0x40,1203⟩,
  ⟨[21,13,11,10],0x6,0x40,1203⟩,
  ⟨[22,13,11,10],0x6,0x40,1203⟩,
  ⟨[23,13,11,10],0x6,0x40,1203⟩,
  ⟨[14,11,10],0x242020501c8018a010c008e00510010,0x30000c036d00db0000000dac200000010936a000000,1030⟩,
  ⟨[14,14,11,10],0x10100850049000a,0x40000700018100f000040,1242⟩,
  ⟨[14,14,14,11,10],0x430005,0x2a000080,1243⟩,
  ⟨[14,14,14,14,11,10],0x2,0x40,1244⟩,
  ⟨[15,14,14,11,10],0x5,0x80,1243⟩,
  ⟨[16,14,14,11,10],0x4,0x80,1243⟩]
def gateData78 : Array RowGate := #[
  ⟨[17,14,14,11,10],0x4,0x80,1243⟩,
  ⟨[18,14,14,11,10],0x4,0x80,1243⟩,
  ⟨[15,14,11,10],0x10100c50047000a,0x800013000180009140040,1242⟩,
  ⟨[15,15,14,11,10],0x4,0x80,1250⟩,
  ⟨[16,15,14,11,10],0x4,0x80,1250⟩,
  ⟨[17,15,14,11,10],0x4,0x80,1250⟩,
  ⟨[18,15,14,11,10],0x4,0x80,1250⟩,
  ⟨[16,14,11,10],0xc40046000a,0x4000070c01c0006040040,1242⟩,
  ⟨[16,16,14,11,10],0x4,0x80,1255⟩,
  ⟨[17,16,14,11,10],0x4,0x80,1255⟩,
  ⟨[18,16,14,11,10],0x4,0xc80,1255⟩,
  ⟨[17,14,11,10],0xc400460009,0x8000100801c0006100040,1242⟩,
  ⟨[17,17,14,11,10],0x4,0x80,1259⟩,
  ⟨[18,14,11,10],0x7,0x40,1242⟩,
  ⟨[19,14,11,10],0x7,0x40,1242⟩,
  ⟨[20,14,11,10],0x6,0x40,1242⟩]
def gateData79 : Array RowGate := #[
  ⟨[21,14,11,10],0x6,0x40,1242⟩,
  ⟨[22,14,11,10],0x6,0x40,1242⟩,
  ⟨[23,14,11,10],0x6,0x40,1242⟩,
  ⟨[15,11,10],0x2820244020701c9014c00ce004e0010,0xc00030000c000300000036e100200004300000000140000,1030⟩,
  ⟨[15,15,11,10],0x10100c40047000a,0x800007000180009100040,1267⟩,
  ⟨[15,15,15,11,10],0x4,0x80,1268⟩,
  ⟨[16,15,15,11,10],0x4,0x80,1268⟩,
  ⟨[17,15,15,11,10],0x4,0x80,1268⟩,
  ⟨[18,15,15,11,10],0x4,0x80,1268⟩,
  ⟨[16,15,11,10],0x8400460009,0x100001c2006000040,1267⟩,
  ⟨[16,16,15,11,10],0x4,0x80,1273⟩,
  ⟨[17,16,15,11,10],0x4,0x80,1273⟩,
  ⟨[17,15,11,10],0xc400460008,0x8000570401c00060c0040,1267⟩,
  ⟨[17,17,15,11,10],0x3,0x40,1276⟩,
  ⟨[18,15,11,10],0x7,0x40,1267⟩,
  ⟨[19,15,11,10],0x6,0x40,1267⟩]
def gateData80 : Array RowGate := #[
  ⟨[20,15,11,10],0x6,0x40,1267⟩,
  ⟨[21,15,11,10],0x6,0x40,1267⟩,
  ⟨[22,15,11,10],0x6,0x40,1267⟩,
  ⟨[23,15,11,10],0x6,0x40,1267⟩,
  ⟨[16,11,10],0x241020401c70189014b00ce004e000f,0x30000c037200dc4037000000036f180000004200000,1030⟩,
  ⟨[16,16,11,10],0xc400460009,0x400007040180009140040,1284⟩,
  ⟨[16,16,16,11,10],0x4,0x80,1285⟩,
  ⟨[17,16,16,11,10],0x3,0x40,1285⟩,
  ⟨[17,16,11,10],0xc400460008,0x260001c0006080040,1284⟩,
  ⟨[17,17,16,11,10],0x3,0x40,1288⟩,
  ⟨[18,16,11,10],0x6,0x40,1284⟩,
  ⟨[19,16,11,10],0x6,0x40,1284⟩,
  ⟨[20,16,11,10],0x6,0x40,1284⟩,
  ⟨[21,16,11,10],0x6,0x40,1284⟩,
  ⟨[22,16,11,10],0x6,0x40,1284⟩,
  ⟨[17,11,10],0x144010600c8008a004c000e,0x30000c0004000100000000000,1030⟩]
def gateData81 : Array RowGate := #[
  ⟨[17,17,11,10],0x6,0x40,1295⟩,
  ⟨[18,17,11,10],0x6,0x40,1295⟩,
  ⟨[19,17,11,10],0x6,0x40,1295⟩,
  ⟨[20,17,11,10],0x6,0x40,1295⟩,
  ⟨[21,17,11,10],0x6,0x40,1295⟩,
  ⟨[22,17,11,10],0x5,0x40,1295⟩,
  ⟨[18,11,10],0x143010500c70089004b000d,0x3000100004000100000000000,1030⟩,
  ⟨[18,18,11,10],0x6,0x40,1302⟩,
  ⟨[19,18,11,10],0x6,0x40,1302⟩,
  ⟨[20,18,11,10],0x6,0x40,1302⟩,
  ⟨[21,18,11,10],0x5,0x40,1302⟩,
  ⟨[22,18,11,10],0x5,0x40,1302⟩,
  ⟨[19,11,10],0x143010500c70089004b000d,0x30000c0004000100000000000,1030⟩,
  ⟨[19,19,11,10],0x6,0x40,1308⟩,
  ⟨[20,19,11,10],0x5,0x40,1308⟩,
  ⟨[21,19,11,10],0x5,0x40,1308⟩]
def gateData82 : Array RowGate := #[
  ⟨[20,11,10],0x10400c60088004a000c,0x100004000100000000000,1030⟩,
  ⟨[20,20,11,10],0x5,0x40,1312⟩,
  ⟨[21,20,11,10],0x5,0x40,1312⟩,
  ⟨[21,11,10],0x10400c60088004a000c,0xc0004000100000000000,1030⟩,
  ⟨[21,21,11,10],0x5,0x40,1315⟩,
  ⟨[22,11,10],0xa,0x0,1030⟩,
  ⟨[23,11,10],0x9,0x0,1030⟩,
  ⟨[24,11,10],0x9,0x0,1030⟩,
  ⟨[25,11,10],0x9,0x0,1030⟩,
  ⟨[26,11,10],0x9,0x0,1030⟩,
  ⟨[27,11,10],0x8,0x0,1030⟩,
  ⟨[28,11,10],0x8,0x0,1030⟩,
  ⟨[12,10],0x118200000000000000000000000000000000000000001141110310850000000000000000000000000000000010420fc40f460e480d4a000000000000000000000d010c830bc50b870b0a0a8c0a0e0910000000000000000008c308850848080a078d070f069105930495000000000443040603c8038b034d029001d10114009600570018,0x5c000e00038001500038100a0002c000a0802c000a10030000b0402863841c030000b0c028838324e08002d000c4200d000c43381100b0002c00e00902c00dfcb02c00df8d00b00028100d20044f03300248037d000cc003300df0c03300dece03300de9000d00044801640129100a00034201128059237900de0000800ddc000800000000010dd8a00000dd433744000003732c011300000010c000000000,1029⟩,
  ⟨[12,12,10],0x243020601c8014a010d00cf00510012,0x300e20000300000038708e180385000000004240000,1324⟩,
  ⟨[12,12,12,10],0x10100c50088004a000d,0x1c000f00068001a000040,1325⟩,
  ⟨[12,12,12,12,10],0x8200440007,0x1e001a01029000080,1326⟩]
def gateData83 : Array RowGate := #[
  ⟨[12,12,12,12,12,10],0x3,0x40,1327⟩,
  ⟨[13,12,12,12,12,10],0x3,0x40,1327⟩,
  ⟨[14,12,12,12,12,10],0x3,0x80,1327⟩,
  ⟨[15,12,12,12,12,10],0x3,0x80,1327⟩,
  ⟨[13,12,12,12,10],0x8200440007,0x840021000080,1326⟩,
  ⟨[13,13,12,12,12,10],0x3,0x40,1332⟩,
  ⟨[14,13,12,12,12,10],0x3,0x80,1332⟩,
  ⟨[15,13,12,12,12,10],0x3,0x80,1332⟩,
  ⟨[14,12,12,12,10],0x8100440007,0x240021000080,1326⟩,
  ⟨[14,14,12,12,12,10],0x3,0x80,1336⟩,
  ⟨[15,14,12,12,12,10],0x3,0x80,1336⟩,
  ⟨[15,12,12,12,10],0x5,0x80,1326⟩,
  ⟨[16,12,12,12,10],0x5,0x80,1326⟩,
  ⟨[17,12,12,12,10],0x5,0x80,1326⟩,
  ⟨[18,12,12,12,10],0x5,0x80,1326⟩,
  ⟨[19,12,12,12,10],0x4,0x40,1326⟩]
def gateData84 : Array RowGate := #[
  ⟨[13,12,12,10],0x1040088004a000c,0x4c000f00184701a000040,1325⟩,
  ⟨[13,13,12,12,10],0x8200440007,0xa80029000080,1344⟩,
  ⟨[13,13,13,12,12,10],0x3,0x40,1345⟩,
  ⟨[14,13,13,12,12,10],0x3,0x40,1345⟩,
  ⟨[15,13,13,12,12,10],0x3,0x80,1345⟩,
  ⟨[14,13,12,12,10],0x8100440007,0x78002a000080,1344⟩,
  ⟨[14,14,13,12,12,10],0x3,0x80,1349⟩,
  ⟨[15,13,12,12,10],0x5,0x80,1344⟩,
  ⟨[16,13,12,12,10],0x5,0x80,1344⟩,
  ⟨[17,13,12,12,10],0x5,0x80,1344⟩,
  ⟨[18,13,12,12,10],0x4,0x40,1344⟩,
  ⟨[19,13,12,12,10],0x4,0x40,1344⟩,
  ⟨[14,12,12,10],0xc300860049000b,0x260004c000f000040,1325⟩,
  ⟨[14,14,12,12,10],0x430006,0x21000080,1356⟩,
  ⟨[14,14,14,12,12,10],0x3,0x80,1357⟩,
  ⟨[15,14,12,12,10],0x5,0x80,1356⟩]
def gateData85 : Array RowGate := #[
  ⟨[16,14,12,12,10],0x5,0x80,1356⟩,
  ⟨[17,14,12,12,10],0x4,0x40,1356⟩,
  ⟨[18,14,12,12,10],0x4,0x80,1356⟩,
  ⟨[19,14,12,12,10],0x4,0x80,1356⟩,
  ⟨[15,12,12,10],0x14100c50047000a,0x20000400007040180009180040,1325⟩,
  ⟨[15,15,12,12,10],0x5,0x80,1364⟩,
  ⟨[16,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[17,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[18,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[16,12,12,10],0x18101050087000a,0xfc00100001c4007000182001000043,1325⟩,
  ⟨[16,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[17,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[18,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[17,12,12,10],0x1040086000a,0x20000403007000185001000045,1325⟩,
  ⟨[17,17,12,12,10],0x4,0x80,1373⟩,
  ⟨[18,17,12,12,10],0x4,0xc80,1373⟩]
def gateData86 : Array RowGate := #[
  ⟨[18,12,12,10],0x7,0x40,1325⟩,
  ⟨[19,12,12,10],0x7,0x40,1325⟩,
  ⟨[20,12,12,10],0x7,0x40,1325⟩,
  ⟨[21,12,12,10],0x6,0x40,1325⟩,
  ⟨[22,12,12,10],0x6,0x40,1325⟩,
  ⟨[23,12,12,10],0x6,0x40,1325⟩,
  ⟨[13,12,10],0x20301c50188010a00cc008f00500011,0xc00030000c000300e28900300e240004000000,1324⟩,
  ⟨[13,13,12,10],0x10300c70049000c,0x1c000f00024001e140040,1382⟩,
  ⟨[13,13,13,12,10],0x8100440007,0x780029000080,1383⟩,
  ⟨[13,13,13,13,12,10],0x3,0x80,1384⟩,
  ⟨[14,13,13,13,12,10],0x3,0x80,1384⟩,
  ⟨[14,13,13,12,10],0x430006,0x21000080,1383⟩,
  ⟨[14,14,13,13,12,10],0x3,0x80,1387⟩,
  ⟨[15,13,13,12,10],0x5,0x80,1383⟩,
  ⟨[16,13,13,12,10],0x5,0x80,1383⟩,
  ⟨[17,13,13,12,10],0x4,0x40,1383⟩]
def gateData87 : Array RowGate := #[
  ⟨[18,13,13,12,10],0x4,0x80,1383⟩,
  ⟨[19,13,13,12,10],0x4,0x80,1383⟩,
  ⟨[14,13,12,10],0x14100c50049000a,0x100001c00060403c001e200040,1382⟩,
  ⟨[14,14,13,12,10],0x430005,0x2a000080,1394⟩,
  ⟨[14,14,14,13,12,10],0x2,0x40,1395⟩,
  ⟨[15,14,13,12,10],0x5,0x80,1394⟩,
  ⟨[16,14,13,12,10],0x4,0x80,1394⟩,
  ⟨[17,14,13,12,10],0x4,0x80,1394⟩,
  ⟨[18,14,13,12,10],0x4,0x80,1394⟩,
  ⟨[15,13,12,10],0x10100c50047000a,0x800013000180009140040,1382⟩,
  ⟨[15,15,13,12,10],0x4,0x80,1401⟩,
  ⟨[16,15,13,12,10],0x4,0x80,1401⟩,
  ⟨[17,15,13,12,10],0x4,0x80,1401⟩,
  ⟨[18,15,13,12,10],0x4,0x80,1401⟩,
  ⟨[16,13,12,10],0xc40046000a,0x4000070c01c0006040040,1382⟩,
  ⟨[16,16,13,12,10],0x4,0x80,1406⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,16,13,12,10],0x4,0x80,1406⟩,
  ⟨[18,16,13,12,10],0x4,0xc80,1406⟩,
  ⟨[17,13,12,10],0xc400460009,0x8000100801c0006100040,1382⟩,
  ⟨[17,17,13,12,10],0x4,0x80,1410⟩,
  ⟨[18,13,12,10],0x7,0x40,1382⟩,
  ⟨[19,13,12,10],0x7,0x40,1382⟩,
  ⟨[20,13,12,10],0x6,0x40,1382⟩,
  ⟨[21,13,12,10],0x6,0x40,1382⟩,
  ⟨[22,13,12,10],0x6,0x40,1382⟩,
  ⟨[23,13,12,10],0x6,0x40,1382⟩,
  ⟨[14,12,10],0x282024502070189010c00ce004e0010,0xc038f00e38000400e34400400e30938b000000000200000,1324⟩,
  ⟨[14,14,12,10],0x10100c50047000a,0x400006000180009040040,1418⟩,
  ⟨[14,14,14,12,10],0x5,0x80,1419⟩,
  ⟨[15,14,14,12,10],0x4,0x80,1419⟩,
  ⟨[16,14,14,12,10],0x4,0x80,1419⟩,
  ⟨[17,14,14,12,10],0x4,0x80,1419⟩]
def gateData89 : Array RowGate := #[
  ⟨[18,14,14,12,10],0x4,0x80,1419⟩,
  ⟨[15,14,12,10],0x10100c40047000a,0x800007000180009100040,1418⟩,
  ⟨[15,15,14,12,10],0x4,0x80,1425⟩,
  ⟨[16,15,14,12,10],0x4,0x80,1425⟩,
  ⟨[17,15,14,12,10],0x4,0x80,1425⟩,
  ⟨[18,15,14,12,10],0x4,0x80,1425⟩,
  ⟨[16,14,12,10],0x8400460009,0x100001c2006000040,1418⟩,
  ⟨[16,16,14,12,10],0x4,0x80,1430⟩,
  ⟨[17,16,14,12,10],0x4,0x80,1430⟩,
  ⟨[17,14,12,10],0xc400460008,0x8000570401c00060c0040,1418⟩,
  ⟨[17,17,14,12,10],0x3,0x40,1433⟩,
  ⟨[18,14,12,10],0x7,0x40,1418⟩,
  ⟨[19,14,12,10],0x6,0x40,1418⟩,
  ⟨[20,14,12,10],0x6,0x40,1418⟩,
  ⟨[21,14,12,10],0x6,0x40,1418⟩,
  ⟨[22,14,12,10],0x6,0x40,1418⟩]
def gateData90 : Array RowGate := #[
  ⟨[23,14,12,10],0x6,0x40,1418⟩,
  ⟨[15,12,10],0x241020401c70149010b00ce004e000f,0x30000c039300010039214e4403900000000002c0000,1324⟩,
  ⟨[15,15,12,10],0xc400460009,0x1c00060c01800090c0040,1441⟩,
  ⟨[15,15,15,12,10],0x4,0x80,1442⟩,
  ⟨[16,15,15,12,10],0x4,0x80,1442⟩,
  ⟨[17,15,15,12,10],0x4,0x80,1442⟩,
  ⟨[16,15,12,10],0xc400460009,0x400007040180009140040,1441⟩,
  ⟨[16,16,15,12,10],0x4,0x80,1446⟩,
  ⟨[17,16,15,12,10],0x3,0x40,1446⟩,
  ⟨[17,15,12,10],0xc400460008,0x260001c0006080040,1441⟩,
  ⟨[17,17,15,12,10],0x3,0x40,1449⟩,
  ⟨[18,15,12,10],0x6,0x40,1441⟩,
  ⟨[19,15,12,10],0x6,0x40,1441⟩,
  ⟨[20,15,12,10],0x6,0x40,1441⟩,
  ⟨[21,15,12,10],0x6,0x40,1441⟩,
  ⟨[22,15,12,10],0x6,0x40,1441⟩]
def gateData91 : Array RowGate := #[
  ⟨[16,12,10],0x1c301850148010a00cd004d000e,0x30000c039600e540394000000004040000,1324⟩,
  ⟨[16,16,12,10],0xc400460008,0x13000180009100040,1456⟩,
  ⟨[16,16,16,12,10],0x3,0x40,1457⟩,
  ⟨[17,16,16,12,10],0x3,0x40,1457⟩,
  ⟨[17,16,12,10],0x6,0x40,1456⟩,
  ⟨[18,16,12,10],0x6,0x40,1456⟩,
  ⟨[19,16,12,10],0x6,0x40,1456⟩,
  ⟨[20,16,12,10],0x6,0x40,1456⟩,
  ⟨[21,16,12,10],0x6,0x40,1456⟩,
  ⟨[22,16,12,10],0x5,0x40,1456⟩,
  ⟨[17,12,10],0x143010500c70089004b000d,0x30000c0004000000000000000,1324⟩,
  ⟨[17,17,12,10],0x6,0x40,1466⟩,
  ⟨[18,17,12,10],0x6,0x40,1466⟩,
  ⟨[19,17,12,10],0x6,0x40,1466⟩,
  ⟨[20,17,12,10],0x6,0x40,1466⟩,
  ⟨[21,17,12,10],0x5,0x40,1466⟩]
def gateData92 : Array RowGate := #[
  ⟨[22,17,12,10],0x5,0x40,1466⟩,
  ⟨[18,12,10],0x1830145010700c9004b000d,0xc0003000100004000000000140000,1324⟩,
  ⟨[18,18,12,10],0x6,0x40,1473⟩,
  ⟨[19,18,12,10],0x6,0x40,1473⟩,
  ⟨[20,18,12,10],0x5,0x40,1473⟩,
  ⟨[21,18,12,10],0x5,0x40,1473⟩,
  ⟨[19,12,10],0x10400c60088004a000c,0xc0004000000000000000,1324⟩,
  ⟨[19,19,12,10],0x5,0x40,1478⟩,
  ⟨[20,19,12,10],0x5,0x40,1478⟩,
  ⟨[21,19,12,10],0x5,0x40,1478⟩,
  ⟨[20,12,10],0x10400c60088004a000c,0xc0004000000000000000,1324⟩,
  ⟨[20,20,12,10],0x5,0x40,1482⟩,
  ⟨[21,20,12,10],0x5,0x40,1482⟩,
  ⟨[21,12,10],0xa,0x0,1324⟩,
  ⟨[22,12,10],0x9,0x0,1324⟩,
  ⟨[23,12,10],0x9,0x0,1324⟩]
def gateData93 : Array RowGate := #[
  ⟨[24,12,10],0x9,0x0,1324⟩,
  ⟨[25,12,10],0x9,0x0,1324⟩,
  ⟨[26,12,10],0x8,0x0,1324⟩,
  ⟨[27,12,10],0x8,0x0,1324⟩,
  ⟨[13,10],0xf820f04000000000000000000000000000000000ec10e820e450d870cc90000000000000000000000000c420bc40b860b480acb0a0d094f0000000000000000090208c40887084907cc074e05d004d203d40000000003820345030802ca028d024f01910113009500560017,0x7000170007013a800030004c00038000c0ce9c600e0003053a6200a003a5040a0002d0c0c00030000c003a4280ac03a32ce88c01d00e84d00d380c4002c0025c002c000b003a02c0b0039f34028000d101cc90112c0dcd39e3c028000d18044d39d4402c000a0403480113c010002500e70039b00e68039900000000008e60e00000e5c8000000110000000000,1029⟩,
  ⟨[13,13,10],0x242020401c70189014c00ce00500010,0x30000c03ab0000c03aa0000003a9180000004300000,1492⟩,
  ⟨[13,13,13,10],0xc300860049000b,0x1c00060803c001a000040,1493⟩,
  ⟨[13,13,13,13,10],0x430006,0x29000080,1494⟩,
  ⟨[13,13,13,13,13,10],0x3,0x80,1495⟩,
  ⟨[14,13,13,13,13,10],0x3,0x80,1495⟩,
  ⟨[14,13,13,13,10],0x430005,0x21000080,1494⟩,
  ⟨[14,14,13,13,13,10],0x2,0x40,1498⟩,
  ⟨[15,13,13,13,10],0x5,0x80,1494⟩,
  ⟨[16,13,13,13,10],0x4,0x40,1494⟩,
  ⟨[17,13,13,13,10],0x4,0x40,1494⟩,
  ⟨[18,13,13,13,10],0x4,0x80,1494⟩]
def gateData94 : Array RowGate := #[
  ⟨[14,13,13,10],0x10100c50047000a,0x40000f000180009040040,1493⟩,
  ⟨[14,14,13,13,10],0x5,0x80,1504⟩,
  ⟨[15,14,13,13,10],0x4,0x80,1504⟩,
  ⟨[16,14,13,13,10],0x4,0x80,1504⟩,
  ⟨[17,14,13,13,10],0x4,0x80,1504⟩,
  ⟨[18,14,13,13,10],0x4,0x80,1504⟩,
  ⟨[15,13,13,10],0x10100c40047000a,0x800007000180009100040,1493⟩,
  ⟨[15,15,13,13,10],0x4,0x80,1510⟩,
  ⟨[16,15,13,13,10],0x4,0x80,1510⟩,
  ⟨[17,15,13,13,10],0x4,0x80,1510⟩,
  ⟨[18,15,13,13,10],0x4,0x80,1510⟩,
  ⟨[16,13,13,10],0x8400460009,0x100001c2006000040,1493⟩,
  ⟨[16,16,13,13,10],0x4,0x80,1515⟩,
  ⟨[17,16,13,13,10],0x4,0x80,1515⟩,
  ⟨[17,13,13,10],0xc400460008,0x8000570401c00060c0040,1493⟩,
  ⟨[17,17,13,13,10],0x3,0x40,1518⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,13,13,10],0x7,0x40,1493⟩,
  ⟨[19,13,13,10],0x6,0x40,1493⟩,
  ⟨[20,13,13,10],0x6,0x40,1493⟩,
  ⟨[21,13,13,10],0x6,0x40,1493⟩,
  ⟨[22,13,13,10],0x6,0x40,1493⟩,
  ⟨[23,13,13,10],0x6,0x40,1493⟩,
  ⟨[14,13,10],0x20101c401860149010b008e004e0010,0xc03af00eb803ad0026c000000eb05004000000,1492⟩,
  ⟨[14,14,13,10],0x14201040087000a,0x400007040180009000786001000042,1526⟩,
  ⟨[14,14,14,13,10],0x4,0x40,1527⟩,
  ⟨[15,14,14,13,10],0x4,0x80,1527⟩,
  ⟨[16,14,14,13,10],0x4,0x80,1527⟩,
  ⟨[17,14,14,13,10],0x4,0x80,1527⟩,
  ⟨[18,14,14,13,10],0x4,0x80,1527⟩,
  ⟨[15,14,13,10],0xc400460009,0x1c00060c01800090c0040,1526⟩,
  ⟨[15,15,14,13,10],0x4,0x80,1533⟩,
  ⟨[16,15,14,13,10],0x4,0x80,1533⟩]
def gateData96 : Array RowGate := #[
  ⟨[17,15,14,13,10],0x4,0x80,1533⟩,
  ⟨[16,14,13,10],0xc400460009,0x26000180009140040,1526⟩,
  ⟨[16,16,14,13,10],0x4,0x80,1537⟩,
  ⟨[17,16,14,13,10],0x3,0x40,1537⟩,
  ⟨[17,14,13,10],0xc400460008,0x260001c0006080040,1526⟩,
  ⟨[17,17,14,13,10],0x3,0x40,1540⟩,
  ⟨[18,14,13,10],0x6,0x40,1526⟩,
  ⟨[19,14,13,10],0x6,0x40,1526⟩,
  ⟨[20,14,13,10],0x6,0x40,1526⟩,
  ⟨[21,14,13,10],0x6,0x40,1526⟩,
  ⟨[22,14,13,10],0x6,0x40,1526⟩,
  ⟨[15,13,10],0x1c301860148010a00cd004d000f,0x3b300ec803b100ec0009c000000000280000,1492⟩,
  ⟨[15,15,13,10],0x10400860009,0x7000182006000242001000044,1547⟩,
  ⟨[15,15,15,13,10],0x4,0x80,1548⟩,
  ⟨[16,15,15,13,10],0x4,0x80,1548⟩,
  ⟨[17,15,15,13,10],0x3,0x40,1548⟩]
def gateData97 : Array RowGate := #[
  ⟨[16,15,13,10],0xc400460008,0x13000180009100040,1547⟩,
  ⟨[16,16,15,13,10],0x3,0x40,1552⟩,
  ⟨[17,16,15,13,10],0x3,0x40,1552⟩,
  ⟨[17,15,13,10],0x6,0x40,1547⟩,
  ⟨[18,15,13,10],0x6,0x40,1547⟩,
  ⟨[19,15,13,10],0x6,0x40,1547⟩,
  ⟨[20,15,13,10],0x6,0x40,1547⟩,
  ⟨[21,15,13,10],0x6,0x40,1547⟩,
  ⟨[22,15,13,10],0x5,0x40,1547⟩,
  ⟨[16,13,10],0x1810144010800ca008c004c000d,0xc000300ed403b4002740004000000,1492⟩,
  ⟨[16,16,13,10],0xc300450007,0x70001800090c0040,1561⟩,
  ⟨[16,16,16,13,10],0x3,0x40,1562⟩,
  ⟨[17,16,13,10],0x6,0x40,1561⟩,
  ⟨[18,16,13,10],0x6,0x40,1561⟩,
  ⟨[19,16,13,10],0x6,0x40,1561⟩,
  ⟨[20,16,13,10],0x6,0x40,1561⟩]
def gateData98 : Array RowGate := #[
  ⟨[21,16,13,10],0x5,0x40,1561⟩,
  ⟨[22,16,13,10],0x5,0x40,1561⟩,
  ⟨[17,13,10],0x143010500c70089004b000d,0x30000c0003000100000000000,1492⟩,
  ⟨[17,17,13,10],0x6,0x40,1570⟩,
  ⟨[18,17,13,10],0x6,0x40,1570⟩,
  ⟨[19,17,13,10],0x6,0x40,1570⟩,
  ⟨[20,17,13,10],0x5,0x40,1570⟩,
  ⟨[21,17,13,10],0x5,0x40,1570⟩,
  ⟨[18,13,10],0x143010500c70089004b000d,0x30000c0003000100000000000,1492⟩,
  ⟨[18,18,13,10],0x6,0x40,1576⟩,
  ⟨[19,18,13,10],0x5,0x40,1576⟩,
  ⟨[20,18,13,10],0x5,0x40,1576⟩,
  ⟨[21,18,13,10],0x5,0x40,1576⟩,
  ⟨[19,13,10],0x10400c60088004a000c,0xc0003000100000000000,1492⟩,
  ⟨[19,19,13,10],0x5,0x40,1581⟩,
  ⟨[20,19,13,10],0x5,0x40,1581⟩]
def gateData99 : Array RowGate := #[
  ⟨[21,19,13,10],0x5,0x40,1581⟩,
  ⟨[20,13,10],0x10400c60088004a000c,0xc0003000100000000000,1492⟩,
  ⟨[20,20,13,10],0x5,0x40,1585⟩,
  ⟨[21,13,10],0x9,0x0,1492⟩,
  ⟨[22,13,10],0x9,0x0,1492⟩,
  ⟨[23,13,10],0x9,0x0,1492⟩,
  ⟨[24,13,10],0x9,0x0,1492⟩,
  ⟨[25,13,10],0x8,0x0,1492⟩,
  ⟨[26,13,10],0x8,0x0,1492⟩,
  ⟨[27,13,10],0x8,0x0,1492⟩,
  ⟨[14,10],0xd010cc30000000000000000000000000000000000000c810c430c050bc700000000000000000000000000000b430ac50a870a49098c08ce00000000000000000882084408060789070b068d060f04d104120000000003c203850347030a02cc024e02100192009500540016,0x8c00230014800350012c00220002c03c50802c0028100b8002e0007403c428f0cb01f00f08c3c1340b0002c00268003000f00803000efca03000ef8c03000ef4e00b00028405528034b3bc4002c000a18034d00800eec000800ee803b90000003b81cedc000000ed89000000003000480114000000000,1029⟩,
  ⟨[14,14,10],0x1830146010800ca008d004d000f,0xc03c800f1c000300f180004000000,1594⟩,
  ⟨[14,14,14,10],0x10400860009,0x180009000785001000041,1595⟩,
  ⟨[14,14,14,14,10],0x4,0x80,1596⟩,
  ⟨[15,14,14,14,10],0x4,0x80,1596⟩,
  ⟨[16,14,14,14,10],0x4,0x80,1596⟩]
def gateData100 : Array RowGate := #[
  ⟨[17,14,14,14,10],0x4,0x80,1596⟩,
  ⟨[15,14,14,10],0x10400860009,0x7000182006000242001000044,1595⟩,
  ⟨[15,15,14,14,10],0x4,0x80,1601⟩,
  ⟨[16,15,14,14,10],0x4,0x80,1601⟩,
  ⟨[17,15,14,14,10],0x3,0x40,1601⟩,
  ⟨[16,14,14,10],0xc400460008,0x13000180009100040,1595⟩,
  ⟨[16,16,14,14,10],0x3,0x40,1605⟩,
  ⟨[17,16,14,14,10],0x3,0x40,1605⟩,
  ⟨[17,14,14,10],0x6,0x40,1595⟩,
  ⟨[18,14,14,10],0x6,0x40,1595⟩,
  ⟨[19,14,14,10],0x6,0x40,1595⟩,
  ⟨[20,14,14,10],0x6,0x40,1595⟩,
  ⟨[21,14,14,10],0x6,0x40,1595⟩,
  ⟨[22,14,14,10],0x5,0x40,1595⟩,
  ⟨[15,14,10],0x20301850147010a008d004d000f,0xf3000030027833cb00f28000000f245004000000,1594⟩,
  ⟨[15,15,14,10],0x10400860009,0x4c0006000241001000043,1614⟩]
def gateData101 : Array RowGate := #[
  ⟨[15,15,15,14,10],0x4,0x80,1615⟩,
  ⟨[16,15,15,14,10],0x3,0x40,1615⟩,
  ⟨[17,15,15,14,10],0x3,0x40,1615⟩,
  ⟨[16,15,14,10],0xc300450007,0x130001800090c0040,1614⟩,
  ⟨[16,16,15,14,10],0x3,0x40,1619⟩,
  ⟨[17,15,14,10],0x6,0x40,1614⟩,
  ⟨[18,15,14,10],0x6,0x40,1614⟩,
  ⟨[19,15,14,10],0x6,0x40,1614⟩,
  ⟨[20,15,14,10],0x6,0x40,1614⟩,
  ⟨[21,15,14,10],0x5,0x40,1614⟩,
  ⟨[22,15,14,10],0x5,0x40,1614⟩,
  ⟨[16,14,10],0x1c10184014700c9008b004c000d,0x300f3c03ce0001003cd1000c0000000000,1594⟩,
  ⟨[16,16,14,10],0xc300450007,0x1c0006080180009080040,1627⟩,
  ⟨[16,16,16,14,10],0x3,0x40,1628⟩,
  ⟨[17,16,14,10],0x6,0x40,1627⟩,
  ⟨[18,16,14,10],0x6,0x40,1627⟩]
def gateData102 : Array RowGate := #[
  ⟨[19,16,14,10],0x6,0x40,1627⟩,
  ⟨[20,16,14,10],0x5,0x40,1627⟩,
  ⟨[21,16,14,10],0x5,0x40,1627⟩,
  ⟨[17,14,10],0x183014501070089004b000d,0xf4803d100f400000000101000000000,1594⟩,
  ⟨[17,17,14,10],0x6,0x40,1635⟩,
  ⟨[18,17,14,10],0x6,0x40,1635⟩,
  ⟨[19,17,14,10],0x5,0x40,1635⟩,
  ⟨[20,17,14,10],0x5,0x40,1635⟩,
  ⟨[21,17,14,10],0x5,0x40,1635⟩,
  ⟨[18,14,10],0x14401060088004a000c,0x30000c0000000103000000000,1594⟩,
  ⟨[18,18,14,10],0x5,0x40,1641⟩,
  ⟨[19,18,14,10],0x5,0x40,1641⟩,
  ⟨[20,18,14,10],0x5,0x40,1641⟩,
  ⟨[21,18,14,10],0x5,0x40,1641⟩,
  ⟨[19,14,10],0x14401060088004a000c,0x3d400f4c0000000105000000000,1594⟩,
  ⟨[19,19,14,10],0x5,0x40,1646⟩]
def gateData103 : Array RowGate := #[
  ⟨[20,19,14,10],0x5,0x40,1646⟩,
  ⟨[20,14,10],0x14401060088004a000c,0x3d600f540008000107000000000,1594⟩,
  ⟨[20,20,14,10],0x5,0x40,1649⟩,
  ⟨[21,14,10],0x9,0x0,1594⟩,
  ⟨[22,14,10],0x9,0x0,1594⟩,
  ⟨[23,14,10],0x9,0x0,1594⟩,
  ⟨[24,14,10],0x8,0x0,1594⟩,
  ⟨[25,14,10],0x8,0x0,1594⟩,
  ⟨[26,14,10],0x8,0x0,1594⟩,
  ⟨[27,14,10],0x7,0x0,1594⟩,
  ⟨[15,10],0xcc200000000000000000000000000000000000000000c420c040bc600000000000000000000000000000b810b440a8609c808ca080d000000000000000007c1078307450707068a060c058e04d004110000000003c103840346030902cb024e01cf0112009400530015,0x450005c03e504f90004200030002f00038000c0809c500e0003043e31c054000e0403063e22406c03e12cf80c028000c00030000c0002e00f7c902e00f78b02e00f74d01d00154e00d3c030000b14028b0040009403dc00f6c00080000003da1801003d924000000014f60f00000f5c9000000000,1029⟩,
  ⟨[15,15,10],0x1810144010600c9008c004c000d,0xfa803e900fa003e700f980004000000,1658⟩,
  ⟨[15,15,15,10],0x8300450007,0x3c0009000040,1659⟩,
  ⟨[15,15,15,15,10],0x3,0x40,1660⟩,
  ⟨[16,15,15,15,10],0x3,0x40,1660⟩,
  ⟨[16,15,15,10],0xc300450007,0x13000180009080040,1659⟩]
def gateData104 : Array RowGate := #[
  ⟨[16,16,15,15,10],0x3,0x40,1663⟩,
  ⟨[17,15,15,10],0x6,0x40,1659⟩,
  ⟨[18,15,15,10],0x6,0x40,1659⟩,
  ⟨[19,15,15,10],0x6,0x40,1659⟩,
  ⟨[20,15,15,10],0x5,0x40,1659⟩,
  ⟨[21,15,15,10],0x5,0x40,1659⟩,
  ⟨[16,15,10],0x1c10184010600c9008b004c000d,0x3f000fbc03ee00fb453ec00fac0004000000,1658⟩,
  ⟨[16,16,15,10],0xc300450007,0x7000181069080180009040040,1670⟩,
  ⟨[16,16,16,15,10],0x3,0x40,1671⟩,
  ⟨[17,16,15,10],0x6,0x40,1670⟩,
  ⟨[18,16,15,10],0x6,0x40,1670⟩,
  ⟨[19,16,15,10],0x5,0x40,1670⟩,
  ⟨[20,16,15,10],0x5,0x40,1670⟩,
  ⟨[21,16,15,10],0x5,0x40,1670⟩,
  ⟨[17,15,10],0x182014401060088004a000c,0xfcc03f200fc40004000106000000000,1658⟩,
  ⟨[17,17,15,10],0x6,0x40,1678⟩]
def gateData105 : Array RowGate := #[
  ⟨[18,17,15,10],0x5,0x40,1678⟩,
  ⟨[19,17,15,10],0x5,0x40,1678⟩,
  ⟨[20,17,15,10],0x5,0x40,1678⟩,
  ⟨[21,17,15,10],0x5,0x40,1678⟩,
  ⟨[18,15,10],0x10400c60088004a000c,0xfd403f40000c0000000000,1658⟩,
  ⟨[18,18,15,10],0x5,0x40,1684⟩,
  ⟨[19,18,15,10],0x5,0x40,1684⟩,
  ⟨[20,18,15,10],0x5,0x40,1684⟩,
  ⟨[19,15,10],0x10400c60088004a000c,0xfdc03f60000c0004000000,1658⟩,
  ⟨[19,19,15,10],0x5,0x40,1688⟩,
  ⟨[20,19,15,10],0x5,0x40,1688⟩,
  ⟨[20,15,10],0xc500870049000b,0x3f80000c0000000000,1658⟩,
  ⟨[20,20,15,10],0x4,0x40,1691⟩,
  ⟨[21,15,10],0x9,0x0,1658⟩,
  ⟨[22,15,10],0x9,0x0,1658⟩,
  ⟨[23,15,10],0x8,0x0,1658⟩]
def gateData106 : Array RowGate := #[
  ⟨[24,15,10],0x8,0x0,1658⟩,
  ⟨[25,15,10],0x8,0x0,1658⟩,
  ⟨[26,15,10],0x7,0x0,1658⟩,
  ⟨[16,10],0xb0100000000000000000000000000000000000000000ac20a0309c5000000000000000000000000000000000983094508870789068b0000000000000000064105c305850547050904cb044d038f031100000000000002c302860248020a01cc018e0110009200520014,0xd804040008c00190500c2074000d4003500054000e100d0601c00054100e180d0701c00054300e21008a4010009c04000813003ff000b8002e000bc03fe3007c03fd34ff0e01f00028e00800fec000800020000800fe8000000fe4a00000000a000000000,1029⟩,
  ⟨[16,16,10],0x142010400c60088004a000c,0x30101804050000c0000000000,1699⟩,
  ⟨[16,16,16,10],0x6,0x40,1700⟩,
  ⟨[17,16,16,10],0x6,0x40,1700⟩,
  ⟨[18,16,16,10],0x5,0x40,1700⟩,
  ⟨[19,16,16,10],0x5,0x40,1700⟩,
  ⟨[20,16,16,10],0x5,0x40,1700⟩,
  ⟨[21,16,16,10],0x5,0x40,1700⟩,
  ⟨[17,16,10],0x10400c60088004a000c,0x102404080101c0000000000,1699⟩,
  ⟨[17,17,16,10],0x5,0x40,1707⟩,
  ⟨[18,17,16,10],0x5,0x40,1707⟩,
  ⟨[19,17,16,10],0x5,0x40,1707⟩,
  ⟨[20,17,16,10],0x5,0x40,1707⟩]
def gateData107 : Array RowGate := #[
  ⟨[18,16,10],0x10400c60088004a000c,0x1030040b010280000000000,1699⟩,
  ⟨[18,18,16,10],0x5,0x40,1712⟩,
  ⟨[19,18,16,10],0x5,0x40,1712⟩,
  ⟨[20,18,16,10],0x5,0x40,1712⟩,
  ⟨[19,16,10],0x10300c500870049000b,0x1038040d0000c0000000000,1699⟩,
  ⟨[19,19,16,10],0x5,0x40,1716⟩,
  ⟨[20,19,16,10],0x4,0x40,1716⟩,
  ⟨[20,16,10],0x9,0x0,1699⟩,
  ⟨[21,16,10],0x9,0x0,1699⟩,
  ⟨[22,16,10],0x8,0x0,1699⟩,
  ⟨[23,16,10],0x8,0x0,1699⟩,
  ⟨[24,16,10],0x8,0x0,1699⟩,
  ⟨[25,16,10],0x7,0x0,1699⟩,
  ⟨[26,16,10],0x7,0x0,1699⟩,
  ⟨[17,10],0xa020984000000000000000000000000000000000942088407c606c8060a0000000000000000000005c205840546050804ca048c040e0350000000000000030202c50288024a020c01ce018f00d100520014,0x470105c1047000e8304600070001509058301c0005444151405c001c0805460521c05c001c1005480270019c002f000bc002f000bc001f01050d01b0104ce4123c01000250104400080002004100103c0000000007000340000000080000,1029⟩,
  ⟨[17,17,10],0x10400c60088004a000c,0x2800419010600004000000,1726⟩]
def gateData108 : Array RowGate := #[
  ⟨[17,17,17,10],0x5,0x40,1727⟩,
  ⟨[18,17,17,10],0x5,0x40,1727⟩,
  ⟨[19,17,17,10],0x5,0x40,1727⟩,
  ⟨[20,17,17,10],0x5,0x40,1727⟩,
  ⟨[18,17,10],0x10300c500870049000b,0x1070041b010680000000000,1726⟩,
  ⟨[18,18,17,10],0x5,0x40,1732⟩,
  ⟨[19,18,17,10],0x5,0x40,1732⟩,
  ⟨[20,18,17,10],0x4,0x40,1732⟩,
  ⟨[19,17,10],0xc400860048000a,0x41d0000c0000000000,1726⟩,
  ⟨[19,19,17,10],0x4,0x40,1736⟩,
  ⟨[20,17,10],0x9,0x0,1726⟩,
  ⟨[21,17,10],0x8,0x0,1726⟩,
  ⟨[22,17,10],0x8,0x0,1726⟩,
  ⟨[23,17,10],0x8,0x0,1726⟩,
  ⟨[24,17,10],0x7,0x0,1726⟩,
  ⟨[25,17,10],0x7,0x0,1726⟩]
def gateData109 : Array RowGate := #[
  ⟨[26,17,10],0x7,0x0,1726⟩,
  ⟨[18,10],0xa810a43000000000000000000000000000000000a010943088507870689000000000000000000000641060305c505870549050b048d03cf00000000000003810345030702c9028b020d018e011000910013,0x109c003d000f00017000f014260805c003c0909440190005c203c0d0906023000641017100708034000d00035000d40035000d4001b0108cc02201088d4213801004200107c000800020000501078900800000d000000009000000006000000002,1029⟩,
  ⟨[18,18,10],0x10300c500870049000b,0x10a80429010a00004000000,1745⟩,
  ⟨[18,18,18,10],0x5,0x40,1746⟩,
  ⟨[19,18,18,10],0x4,0x40,1746⟩,
  ⟨[19,18,10],0xc400860048000a,0x42c010ac0000000000,1745⟩,
  ⟨[19,19,18,10],0x4,0x40,1749⟩,
  ⟨[20,18,10],0x8,0x0,1745⟩,
  ⟨[21,18,10],0x8,0x0,1745⟩,
  ⟨[22,18,10],0x8,0x0,1745⟩,
  ⟨[23,18,10],0x7,0x0,1745⟩,
  ⟨[24,18,10],0x7,0x0,1745⟩,
  ⟨[25,18,10],0x7,0x0,1745⟩,
  ⟨[19,10],0x7c20000000000000000000000000000000000000000074206850588000000000000000000000000054205040446040803ca034c02ce000000000000000002820244020801ca018c014e011000900012,0x10400360408c00190408c00190c200403a0008c2019150c870520014800150003810341411800460008804312c0880430340100000000200008010bc042e010b40000000008000000005,1029⟩,
  ⟨[19,19,10],0xc400860048000a,0x434010cc0004000000,1757⟩,
  ⟨[19,19,19,10],0x4,0x40,1758⟩]
def gateData110 : Array RowGate := #[
  ⟨[20,19,10],0x8,0x0,1757⟩,
  ⟨[21,19,10],0x8,0x0,1757⟩,
  ⟨[22,19,10],0x7,0x0,1757⟩,
  ⟨[23,19,10],0x7,0x0,1757⟩,
  ⟨[24,19,10],0x7,0x0,1757⟩,
  ⟨[25,19,10],0x7,0x0,1757⟩,
  ⟨[20,10],0x243020501c70189014b010d008f0011,0x400014000500014000000000b000000007,1029⟩,
  ⟨[20,20,10],0x8,0x0,1766⟩,
  ⟨[21,20,10],0x7,0x0,1766⟩,
  ⟨[22,20,10],0x7,0x0,1766⟩,
  ⟨[23,20,10],0x7,0x0,1766⟩,
  ⟨[24,20,10],0x7,0x0,1766⟩,
  ⟨[25,20,10],0x6,0x0,1766⟩,
  ⟨[21,10],0x20401c60188014a010c008e0010,0x10000500014000500000d00000000a,1029⟩,
  ⟨[21,21,10],0x7,0x0,1773⟩,
  ⟨[22,21,10],0x7,0x0,1773⟩]
def gateData111 : Array RowGate := #[
  ⟨[23,21,10],0x7,0x0,1773⟩,
  ⟨[24,21,10],0x6,0x0,1773⟩,
  ⟨[22,10],0x1c401860148010a00cc008e0010,0x400014000500014000000000b,1029⟩,
  ⟨[22,22,10],0x7,0x0,1778⟩,
  ⟨[23,22,10],0x6,0x0,1778⟩,
  ⟨[24,22,10],0x6,0x0,1778⟩,
  ⟨[23,10],0x1850147010900cb008d000f,0x500014000000000d,1029⟩,
  ⟨[23,23,10],0x6,0x0,1782⟩,
  ⟨[24,23,10],0x6,0x0,1782⟩,
  ⟨[24,10],0xd,0x0,1029⟩,
  ⟨[25,10],0xc,0x0,1029⟩,
  ⟨[26,10],0xc,0x0,1029⟩,
  ⟨[27,10],0xc,0x0,1029⟩,
  ⟨[28,10],0xb,0x0,1029⟩,
  ⟨[29,10],0xb,0x0,1029⟩,
  ⟨[30,10],0xb,0x0,1029⟩]
def gateData112 : Array RowGate := #[
  ⟨[31,10],0xa,0x0,1029⟩,
  ⟨[11],0x1a421a0519c70000000000000000000000000000000019821945190618c9188b00000000000000000000000000001843180617c7178a174c170d00000000000000000000000016c416871648160a15cc158e15500000000000000000150314c514881449140b13cd135012d1121400000000000011c411861149110a10cd10500f920ed40e160d18000000000cc60c880c4a0c0d0b900ad20a15091707d8069a055c050404c7048a044e0390031202940216015800da009b005d001f,0x46a011a404680119c04660119404640118c04620118404600117c045e01174045c0116c045a011640063000bc001b01160045701158045500174002b000ac04543c07404534007404524914534500113c044e001c4044d000e4044c3c0e4044b4112910390112524484c0ac007340045102b00034b0114d11d744601114006e000cc003801110f0380110d0442440e0001639105400d00044801641101600a00034101128059243f5c028000d0c044c016510f9900a00034501138059643d6d0f0043b010e80005000100000090e43005010e0d005000010000000008000000001437440000436480000435002500,0⟩,
  ⟨[11,11],0x100200000000000000000000000000000000000000000f820f430ec5000000000000000000000000000000000e820e440dc60d080cca0000000000000000000000000c420bc40b870b490b0b0a8e0a10000000000000000009c20984094708ca084d07cf0691051304150000000003c303850348030a02cd028f01d2015400d600580019,0x38000b0027c100b00030000b04034000d00028000d08028000d111e87039000c404790404400370c1340033001340033011e0d038011dcf037000dc005a0016804762416804753013404743804400161c12894733d1c9000d00044101624128a471451c1200d0004430162c061402500014000300020046f011b8000000010d46d40000000438000046c30000046b440000,1793⟩,
  ⟨[11,11,11],0x2830246020801cb014e011000920014,0xc00030000c047d00000047c051ec000000010e000000006,1794⟩,
  ⟨[11,11,11,11],0x1430107008a004c000e,0xf00068001a011f89021000080,1795⟩,
  ⟨[11,11,11,11,11],0xc1008400470009,0x1e000a40029000080,1796⟩,
  ⟨[11,11,11,11,11,11],0x430005,0x58000080,1797⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0x40,1798⟩,
  ⟨[12,11,11,11,11,11,11],0x2,0x40,1798⟩,
  ⟨[13,11,11,11,11,11,11],0x2,0x40,1798⟩,
  ⟨[12,11,11,11,11,11],0x420004,0x84000080,1797⟩,
  ⟨[12,12,11,11,11,11,11],0x2,0x40,1802⟩,
  ⟨[13,11,11,11,11,11],0x4,0x80,1797⟩,
  ⟨[14,11,11,11,11,11],0x4,0x80,1797⟩,
  ⟨[15,11,11,11,11,11],0x3,0x40,1797⟩,
  ⟨[16,11,11,11,11,11],0x3,0x40,1797⟩]
def gateData113 : Array RowGate := #[
  ⟨[12,11,11,11,11],0xc1008400460008,0x1e000a80029000080,1796⟩,
  ⟨[12,12,11,11,11,11],0x420004,0x84000040,1808⟩,
  ⟨[12,12,12,11,11,11,11],0x2,0x40,1809⟩,
  ⟨[13,12,11,11,11,11],0x4,0x80,1808⟩,
  ⟨[14,12,11,11,11,11],0x3,0x40,1808⟩,
  ⟨[15,12,11,11,11,11],0x3,0x40,1808⟩,
  ⟨[16,12,11,11,11,11],0x3,0x40,1808⟩,
  ⟨[13,11,11,11,11],0x8300450007,0x840021000080,1796⟩,
  ⟨[13,13,11,11,11,11],0x3,0x40,1815⟩,
  ⟨[14,13,11,11,11,11],0x3,0x40,1815⟩,
  ⟨[15,13,11,11,11,11],0x3,0x40,1815⟩,
  ⟨[16,13,11,11,11,11],0x3,0x40,1815⟩,
  ⟨[14,11,11,11,11],0x8300450007,0x1ac0021000080,1796⟩,
  ⟨[14,14,11,11,11,11],0x3,0x40,1820⟩,
  ⟨[15,14,11,11,11,11],0x3,0x40,1820⟩,
  ⟨[15,11,11,11,11],0x8100440007,0x18001a000080,1796⟩]
def gateData114 : Array RowGate := #[
  ⟨[15,15,11,11,11,11],0x3,0x80,1823⟩,
  ⟨[16,11,11,11,11],0x5,0x40,1796⟩,
  ⟨[17,11,11,11,11],0x5,0x40,1796⟩,
  ⟨[18,11,11,11,11],0x5,0x40,1796⟩,
  ⟨[19,11,11,11,11],0x5,0x40,1796⟩,
  ⟨[20,11,11,11,11],0x5,0x80,1796⟩,
  ⟨[12,11,11,11],0x14101060089004b000d,0x100003c000f00208701a000040,1795⟩,
  ⟨[12,12,11,11,11],0x8300460008,0xa80029000080,1830⟩,
  ⟨[12,12,12,11,11,11],0x420004,0x58000080,1831⟩,
  ⟨[12,12,12,12,11,11,11],0x2,0x40,1832⟩,
  ⟨[13,12,12,11,11,11],0x3,0x40,1831⟩,
  ⟨[14,12,12,11,11,11],0x3,0x40,1831⟩,
  ⟨[15,12,12,11,11,11],0x3,0x40,1831⟩,
  ⟨[16,12,12,11,11,11],0x3,0x40,1831⟩,
  ⟨[13,12,11,11,11],0x8200440007,0x780021000080,1830⟩,
  ⟨[13,13,12,11,11,11],0x3,0x40,1838⟩]
def gateData115 : Array RowGate := #[
  ⟨[14,13,12,11,11,11],0x3,0x80,1838⟩,
  ⟨[15,13,12,11,11,11],0x3,0x80,1838⟩,
  ⟨[14,12,11,11,11],0x8100440007,0x240021000080,1830⟩,
  ⟨[14,14,12,11,11,11],0x3,0x80,1842⟩,
  ⟨[15,14,12,11,11,11],0x3,0x80,1842⟩,
  ⟨[15,12,11,11,11],0x8100440007,0x24006b000080,1830⟩,
  ⟨[15,15,12,11,11,11],0x3,0x80,1845⟩,
  ⟨[16,12,11,11,11],0x5,0x80,1830⟩,
  ⟨[17,12,11,11,11],0x5,0x80,1830⟩,
  ⟨[18,12,11,11,11],0x5,0x80,1830⟩,
  ⟨[19,12,11,11,11],0x5,0x80,1830⟩,
  ⟨[20,12,11,11,11],0x4,0x40,1830⟩,
  ⟨[13,11,11,11],0x10500c8008a000d,0x4c000f000680001000043,1795⟩,
  ⟨[13,13,11,11,11],0x8200440007,0x84002a000080,1852⟩,
  ⟨[13,13,13,11,11,11],0x3,0x40,1853⟩,
  ⟨[14,13,13,11,11,11],0x3,0x80,1853⟩]
def gateData116 : Array RowGate := #[
  ⟨[15,13,13,11,11,11],0x3,0x80,1853⟩,
  ⟨[14,13,11,11,11],0x8100440007,0x24002a000080,1852⟩,
  ⟨[14,14,13,11,11,11],0x3,0x80,1857⟩,
  ⟨[15,14,13,11,11,11],0x3,0x80,1857⟩,
  ⟨[15,13,11,11,11],0x5,0x80,1852⟩,
  ⟨[16,13,11,11,11],0x5,0x80,1852⟩,
  ⟨[17,13,11,11,11],0x5,0x80,1852⟩,
  ⟨[18,13,11,11,11],0x5,0x80,1852⟩,
  ⟨[19,13,11,11,11],0x4,0x40,1852⟩,
  ⟨[14,11,11,11],0x10400c7008a000c,0x9800130003c0001000046,1795⟩,
  ⟨[14,14,11,11,11],0x8100440007,0x78002a000080,1865⟩,
  ⟨[14,14,14,11,11,11],0x3,0x80,1866⟩,
  ⟨[15,14,11,11,11],0x5,0x80,1865⟩,
  ⟨[16,14,11,11,11],0x5,0x80,1865⟩,
  ⟨[17,14,11,11,11],0x5,0x80,1865⟩,
  ⟨[18,14,11,11,11],0x4,0x40,1865⟩]
def gateData117 : Array RowGate := #[
  ⟨[19,14,11,11,11],0x4,0x40,1865⟩,
  ⟨[15,11,11,11],0x14200c50088000b,0xfc00200404000070804c0001000042,1795⟩,
  ⟨[15,15,11,11,11],0x5,0x80,1873⟩,
  ⟨[16,15,11,11,11],0x5,0x80,1873⟩,
  ⟨[17,15,11,11,11],0x4,0x80,1873⟩,
  ⟨[18,15,11,11,11],0x4,0x80,1873⟩,
  ⟨[19,15,11,11,11],0x4,0x80,1873⟩,
  ⟨[16,11,11,11],0x14101050087000a,0x72000980007000183001000044,1795⟩,
  ⟨[16,16,11,11,11],0x4,0x80,1879⟩,
  ⟨[17,16,11,11,11],0x4,0x80,1879⟩,
  ⟨[18,16,11,11,11],0x4,0x80,1879⟩,
  ⟨[17,11,11,11],0x1450087000a,0x59000400007040186001000046,1795⟩,
  ⟨[17,17,11,11,11],0x4,0xc80,1883⟩,
  ⟨[18,17,11,11,11],0x4,0xc80,1883⟩,
  ⟨[18,11,11,11],0x1040086000a,0x11fc00100001c3001000048,1795⟩,
  ⟨[18,18,11,11,11],0x4,0xc80,1886⟩]
def gateData118 : Array RowGate := #[
  ⟨[19,11,11,11],0x7,0x40,1795⟩,
  ⟨[20,11,11,11],0x7,0x40,1795⟩,
  ⟨[21,11,11,11],0x7,0x40,1795⟩,
  ⟨[22,11,11,11],0x6,0x40,1795⟩,
  ⟨[23,11,11,11],0x6,0x40,1795⟩,
  ⟨[24,11,11,11],0x6,0x40,1795⟩,
  ⟨[12,11,11],0x20201c50188014a010d00cf00510012,0xc00030121004830120804810000004802c0000,1794⟩,
  ⟨[12,12,11,11],0x141010500c8008a000d,0x70003c001a000680001000047,1894⟩,
  ⟨[12,12,12,11,11],0x8200440007,0x1e001a01029000080,1895⟩,
  ⟨[12,12,12,12,11,11],0x3,0x40,1896⟩,
  ⟨[13,12,12,12,11,11],0x3,0x40,1896⟩,
  ⟨[14,12,12,12,11,11],0x3,0x80,1896⟩,
  ⟨[15,12,12,12,11,11],0x3,0x80,1896⟩,
  ⟨[13,12,12,11,11],0x8200440007,0x840021000080,1895⟩,
  ⟨[13,13,12,12,11,11],0x3,0x40,1901⟩,
  ⟨[14,13,12,12,11,11],0x3,0x80,1901⟩]
def gateData119 : Array RowGate := #[
  ⟨[15,13,12,12,11,11],0x3,0x80,1901⟩,
  ⟨[14,12,12,11,11],0x8100440007,0x240021000080,1895⟩,
  ⟨[14,14,12,12,11,11],0x3,0x80,1905⟩,
  ⟨[15,14,12,12,11,11],0x3,0x80,1905⟩,
  ⟨[15,12,12,11,11],0x5,0x80,1895⟩,
  ⟨[16,12,12,11,11],0x5,0x80,1895⟩,
  ⟨[17,12,12,11,11],0x5,0x80,1895⟩,
  ⟨[18,12,12,11,11],0x5,0x80,1895⟩,
  ⟨[19,12,12,11,11],0x4,0x40,1895⟩,
  ⟨[13,12,11,11],0x10400c7008a000c,0x4c000f000680001000042,1894⟩,
  ⟨[13,13,12,11,11],0x8100440007,0x780029000080,1913⟩,
  ⟨[13,13,13,12,11,11],0x3,0x80,1914⟩,
  ⟨[14,13,13,12,11,11],0x3,0x80,1914⟩,
  ⟨[15,13,13,12,11,11],0x3,0x80,1914⟩,
  ⟨[14,13,12,11,11],0x8100440007,0x78002a000080,1913⟩,
  ⟨[14,14,13,12,11,11],0x3,0x80,1918⟩]
def gateData120 : Array RowGate := #[
  ⟨[15,13,12,11,11],0x5,0x80,1913⟩,
  ⟨[16,13,12,11,11],0x5,0x80,1913⟩,
  ⟨[17,13,12,11,11],0x5,0x80,1913⟩,
  ⟨[18,13,12,11,11],0x4,0x40,1913⟩,
  ⟨[19,13,12,11,11],0x4,0x40,1913⟩,
  ⟨[14,12,11,11],0x10300c60089000b,0x9800130003c0001000045,1894⟩,
  ⟨[14,14,12,11,11],0x430006,0x21000080,1925⟩,
  ⟨[14,14,14,12,11,11],0x3,0x80,1926⟩,
  ⟨[15,14,12,11,11],0x5,0x80,1925⟩,
  ⟨[16,14,12,11,11],0x5,0x80,1925⟩,
  ⟨[17,14,12,11,11],0x4,0x40,1925⟩,
  ⟨[18,14,12,11,11],0x4,0x80,1925⟩,
  ⟨[19,14,12,11,11],0x4,0x80,1925⟩,
  ⟨[15,12,11,11],0x10100c50047000a,0x800026000180009180040,1894⟩,
  ⟨[15,15,12,11,11],0x5,0x80,1933⟩,
  ⟨[16,15,12,11,11],0x4,0x80,1933⟩]
def gateData121 : Array RowGate := #[
  ⟨[17,15,12,11,11],0x4,0x80,1933⟩,
  ⟨[18,15,12,11,11],0x4,0x80,1933⟩,
  ⟨[16,12,11,11],0xc100850047000a,0x3f000980013000080,1894⟩,
  ⟨[16,16,12,11,11],0x4,0x80,1938⟩,
  ⟨[17,16,12,11,11],0x4,0x80,1938⟩,
  ⟨[18,16,12,11,11],0x4,0x80,1938⟩,
  ⟨[17,12,11,11],0xc40046000a,0x8000100c01c0006140080,1894⟩,
  ⟨[17,17,12,11,11],0x4,0x80,1942⟩,
  ⟨[18,17,12,11,11],0x4,0xc80,1942⟩,
  ⟨[18,12,11,11],0x7,0x40,1894⟩,
  ⟨[19,12,11,11],0x7,0x40,1894⟩,
  ⟨[20,12,11,11],0x7,0x40,1894⟩,
  ⟨[21,12,11,11],0x6,0x40,1894⟩,
  ⟨[22,12,11,11],0x6,0x40,1894⟩,
  ⟨[23,12,11,11],0x6,0x40,1894⟩,
  ⟨[13,11,11],0x1c201850147010900cc008f00510011,0x30000c00030000c0003012180485000000,1794⟩]
def gateData122 : Array RowGate := #[
  ⟨[13,13,11,11],0x10300c70089000c,0x4c000f000680001000041,1951⟩,
  ⟨[13,13,13,11,11],0x8100440007,0x780029000080,1952⟩,
  ⟨[13,13,13,13,11,11],0x3,0x80,1953⟩,
  ⟨[14,13,13,13,11,11],0x3,0x80,1953⟩,
  ⟨[14,13,13,11,11],0x430006,0x21000080,1952⟩,
  ⟨[14,14,13,13,11,11],0x3,0x80,1956⟩,
  ⟨[15,13,13,11,11],0x5,0x80,1952⟩,
  ⟨[16,13,13,11,11],0x5,0x80,1952⟩,
  ⟨[17,13,13,11,11],0x4,0x40,1952⟩,
  ⟨[18,13,13,11,11],0x4,0x80,1952⟩,
  ⟨[19,13,13,11,11],0x4,0x80,1952⟩,
  ⟨[14,13,11,11],0x10100850049000a,0x40000700018100f000040,1951⟩,
  ⟨[14,14,13,11,11],0x430005,0x2a000080,1963⟩,
  ⟨[14,14,14,13,11,11],0x2,0x40,1964⟩,
  ⟨[15,14,13,11,11],0x5,0x80,1963⟩,
  ⟨[16,14,13,11,11],0x4,0x80,1963⟩]
def gateData123 : Array RowGate := #[
  ⟨[17,14,13,11,11],0x4,0x80,1963⟩,
  ⟨[18,14,13,11,11],0x4,0x80,1963⟩,
  ⟨[15,13,11,11],0x10100c50047000a,0x800013000180009140040,1951⟩,
  ⟨[15,15,13,11,11],0x4,0x80,1970⟩,
  ⟨[16,15,13,11,11],0x4,0x80,1970⟩,
  ⟨[17,15,13,11,11],0x4,0x80,1970⟩,
  ⟨[18,15,13,11,11],0x4,0x80,1970⟩,
  ⟨[16,13,11,11],0xc40046000a,0x4000070c01c0006040040,1951⟩,
  ⟨[16,16,13,11,11],0x4,0x80,1975⟩,
  ⟨[17,16,13,11,11],0x4,0x80,1975⟩,
  ⟨[18,16,13,11,11],0x4,0xc80,1975⟩,
  ⟨[17,13,11,11],0xc400460009,0x590001c0006100040,1951⟩,
  ⟨[17,17,13,11,11],0x4,0x80,1979⟩,
  ⟨[18,13,11,11],0x7,0x40,1951⟩,
  ⟨[19,13,11,11],0x7,0x40,1951⟩,
  ⟨[20,13,11,11],0x6,0x40,1951⟩]
def gateData124 : Array RowGate := #[
  ⟨[21,13,11,11],0x6,0x40,1951⟩,
  ⟨[22,13,11,11],0x6,0x40,1951⟩,
  ⟨[23,13,11,11],0x6,0x40,1951⟩,
  ⟨[14,11,11],0x20101c401870149010c00ce004f0010,0xc0003012280489012200487000000004240000,1794⟩,
  ⟨[14,14,11,11],0x10100c50087000a,0x40000f0003c0001000043,1987⟩,
  ⟨[14,14,14,11,11],0x5,0x80,1988⟩,
  ⟨[15,14,14,11,11],0x4,0x80,1988⟩,
  ⟨[16,14,14,11,11],0x4,0x80,1988⟩,
  ⟨[17,14,14,11,11],0x4,0x80,1988⟩,
  ⟨[18,14,14,11,11],0x4,0x80,1988⟩,
  ⟨[15,14,11,11],0x10100c40087000a,0x8000070003c0001000046,1987⟩,
  ⟨[15,15,14,11,11],0x4,0x80,1994⟩,
  ⟨[16,15,14,11,11],0x4,0x80,1994⟩,
  ⟨[17,15,14,11,11],0x4,0x80,1994⟩,
  ⟨[18,15,14,11,11],0x4,0x80,1994⟩,
  ⟨[16,14,11,11],0x8400460009,0x100001c2006000040,1987⟩]
def gateData125 : Array RowGate := #[
  ⟨[16,16,14,11,11],0x4,0x80,1999⟩,
  ⟨[17,16,14,11,11],0x4,0x80,1999⟩,
  ⟨[17,14,11,11],0xc400460008,0x8000570401c00060c0040,1987⟩,
  ⟨[17,17,14,11,11],0x3,0x40,2002⟩,
  ⟨[18,14,11,11],0x7,0x40,1987⟩,
  ⟨[19,14,11,11],0x6,0x40,1987⟩,
  ⟨[20,14,11,11],0x6,0x40,1987⟩,
  ⟨[21,14,11,11],0x6,0x40,1987⟩,
  ⟨[22,14,11,11],0x6,0x40,1987⟩,
  ⟨[23,14,11,11],0x6,0x40,1987⟩,
  ⟨[15,11,11],0x20101c401860149010b00ce004e000f,0xc00030000c048d01230048b000000004140000,1794⟩,
  ⟨[15,15,11,11],0xc400460009,0x1c00060c01800090c0040,2010⟩,
  ⟨[15,15,15,11,11],0x4,0x80,2011⟩,
  ⟨[16,15,15,11,11],0x4,0x80,2011⟩,
  ⟨[17,15,15,11,11],0x4,0x80,2011⟩,
  ⟨[16,15,11,11],0xc400460009,0x26000180009140040,2010⟩]
def gateData126 : Array RowGate := #[
  ⟨[16,16,15,11,11],0x4,0x80,2015⟩,
  ⟨[17,16,15,11,11],0x3,0x40,2015⟩,
  ⟨[17,15,11,11],0xc400460008,0x260001c0006080040,2010⟩,
  ⟨[17,17,15,11,11],0x3,0x40,2018⟩,
  ⟨[18,15,11,11],0x6,0x40,2010⟩,
  ⟨[19,15,11,11],0x6,0x40,2010⟩,
  ⟨[20,15,11,11],0x6,0x40,2010⟩,
  ⟨[21,15,11,11],0x6,0x40,2010⟩,
  ⟨[22,15,11,11],0x6,0x40,2010⟩,
  ⟨[16,11,11],0x1c301850148010a00cd004d000e,0x30000c04900123c048e0000000041c0000,1794⟩,
  ⟨[16,16,11,11],0xc400460008,0x13000180009100040,2025⟩,
  ⟨[16,16,16,11,11],0x3,0x40,2026⟩,
  ⟨[17,16,16,11,11],0x3,0x40,2026⟩,
  ⟨[17,16,11,11],0x6,0x40,2025⟩,
  ⟨[18,16,11,11],0x6,0x40,2025⟩,
  ⟨[19,16,11,11],0x6,0x40,2025⟩]
def gateData127 : Array RowGate := #[
  ⟨[20,16,11,11],0x6,0x40,2025⟩,
  ⟨[21,16,11,11],0x6,0x40,2025⟩,
  ⟨[22,16,11,11],0x5,0x40,2025⟩,
  ⟨[17,11,11],0x143010500c70089004b000d,0x30000c0004000100000000000,1794⟩,
  ⟨[17,17,11,11],0x6,0x40,2035⟩,
  ⟨[18,17,11,11],0x6,0x40,2035⟩,
  ⟨[19,17,11,11],0x6,0x40,2035⟩,
  ⟨[20,17,11,11],0x6,0x40,2035⟩,
  ⟨[21,17,11,11],0x5,0x40,2035⟩,
  ⟨[22,17,11,11],0x5,0x40,2035⟩,
  ⟨[18,11,11],0x143010500c70089004b000d,0x30000c0004000100004000000,1794⟩,
  ⟨[18,18,11,11],0x6,0x40,2042⟩,
  ⟨[19,18,11,11],0x6,0x40,2042⟩,
  ⟨[20,18,11,11],0x5,0x40,2042⟩,
  ⟨[21,18,11,11],0x5,0x40,2042⟩,
  ⟨[19,11,11],0x10400c60088004a000c,0xc0004000100000000000,1794⟩]
def gateData128 : Array RowGate := #[
  ⟨[19,19,11,11],0x5,0x40,2047⟩,
  ⟨[20,19,11,11],0x5,0x40,2047⟩,
  ⟨[21,19,11,11],0x5,0x40,2047⟩,
  ⟨[20,11,11],0x10400c60088004a000c,0xc0004000100000000000,1794⟩,
  ⟨[20,20,11,11],0x5,0x40,2051⟩,
  ⟨[21,20,11,11],0x5,0x40,2051⟩,
  ⟨[21,11,11],0xa,0x0,1794⟩,
  ⟨[22,11,11],0x9,0x0,1794⟩,
  ⟨[23,11,11],0x9,0x0,1794⟩,
  ⟨[24,11,11],0x9,0x0,1794⟩,
  ⟨[25,11,11],0x9,0x0,1794⟩,
  ⟨[26,11,11],0x8,0x0,1794⟩,
  ⟨[27,11,11],0x8,0x0,1794⟩,
  ⟨[12,11],0xec20e84000000000000000000000000000000000e410dc30d450cc70c090000000000000000000000000bc10b430b060ac80a8a0a0d098f000000000000000009020884084607c9074c06ce0650051203d50000000003820344030702ca028c024e01d1015400d500570017,0xe00038000a0002c000a0402c000a0c02c000a14030000b08028749d00034003108120002c00120002c01270c0390126ce031000dc1031000dc2033000cc049a200cc04992c1200498340cc04973c03400111c058f04a41259100a0003410112405914955002000250000c04940124c00080000004921124400044800000042c00000002c0000,1793⟩,
  ⟨[12,12,11],0x20201c401870149010c008f00510011,0x128c00030128804a10128000000127c449e000000,2061⟩,
  ⟨[12,12,12,11],0x10400c8008a000c,0x3c001a000680001000046,2062⟩]
def gateData129 : Array RowGate := #[
  ⟨[12,12,12,12,11],0x8200440007,0xa40029000080,2063⟩,
  ⟨[12,12,12,12,12,11],0x3,0x40,2064⟩,
  ⟨[13,12,12,12,12,11],0x3,0x40,2064⟩,
  ⟨[14,12,12,12,12,11],0x3,0x80,2064⟩,
  ⟨[15,12,12,12,12,11],0x3,0x80,2064⟩,
  ⟨[13,12,12,12,11],0x8200440007,0xa80029000080,2063⟩,
  ⟨[13,13,12,12,12,11],0x3,0x40,2069⟩,
  ⟨[14,13,12,12,12,11],0x3,0x40,2069⟩,
  ⟨[15,13,12,12,12,11],0x3,0x80,2069⟩,
  ⟨[14,12,12,12,11],0x8100440007,0x78002a000080,2063⟩,
  ⟨[14,14,12,12,12,11],0x3,0x80,2073⟩,
  ⟨[15,12,12,12,11],0x5,0x80,2063⟩,
  ⟨[16,12,12,12,11],0x5,0x80,2063⟩,
  ⟨[17,12,12,12,11],0x5,0x80,2063⟩,
  ⟨[18,12,12,12,11],0x4,0x40,2063⟩,
  ⟨[19,12,12,12,11],0x4,0x40,2063⟩]
def gateData130 : Array RowGate := #[
  ⟨[13,12,12,11],0x10300c70089000c,0x4c000f000680001000049,2062⟩,
  ⟨[13,13,12,12,11],0x8100440007,0x780029000080,2080⟩,
  ⟨[13,13,13,12,12,11],0x3,0x80,2081⟩,
  ⟨[14,13,13,12,12,11],0x3,0x80,2081⟩,
  ⟨[14,13,12,12,11],0x430006,0x21000080,2080⟩,
  ⟨[14,14,13,12,12,11],0x3,0x80,2084⟩,
  ⟨[15,13,12,12,11],0x5,0x80,2080⟩,
  ⟨[16,13,12,12,11],0x5,0x80,2080⟩,
  ⟨[17,13,12,12,11],0x4,0x40,2080⟩,
  ⟨[18,13,12,12,11],0x4,0x80,2080⟩,
  ⟨[19,13,12,12,11],0x4,0x80,2080⟩,
  ⟨[14,12,12,11],0xc100850049000a,0x100004c000f000040,2062⟩,
  ⟨[14,14,12,12,11],0x430005,0x2a000080,2091⟩,
  ⟨[14,14,14,12,12,11],0x2,0x40,2092⟩,
  ⟨[15,14,12,12,11],0x5,0x80,2091⟩,
  ⟨[16,14,12,12,11],0x4,0x80,2091⟩]
def gateData131 : Array RowGate := #[
  ⟨[17,14,12,12,11],0x4,0x80,2091⟩,
  ⟨[18,14,12,12,11],0x4,0x80,2091⟩,
  ⟨[15,12,12,11],0x10100c50047000a,0x800013000180009140040,2062⟩,
  ⟨[15,15,12,12,11],0x4,0x80,2098⟩,
  ⟨[16,15,12,12,11],0x4,0x80,2098⟩,
  ⟨[17,15,12,12,11],0x4,0x80,2098⟩,
  ⟨[18,15,12,12,11],0x4,0x80,2098⟩,
  ⟨[16,12,12,11],0xc40046000a,0x4000070c01c0006040040,2062⟩,
  ⟨[16,16,12,12,11],0x4,0x80,2103⟩,
  ⟨[17,16,12,12,11],0x4,0x80,2103⟩,
  ⟨[18,16,12,12,11],0x4,0xc80,2103⟩,
  ⟨[17,12,12,11],0xc400460009,0x590001c0006100040,2062⟩,
  ⟨[17,17,12,12,11],0x4,0x80,2107⟩,
  ⟨[18,12,12,11],0x7,0x40,2062⟩,
  ⟨[19,12,12,11],0x7,0x40,2062⟩,
  ⟨[20,12,12,11],0x6,0x40,2062⟩]
def gateData132 : Array RowGate := #[
  ⟨[21,12,12,11],0x6,0x40,2062⟩,
  ⟨[22,12,12,11],0x6,0x40,2062⟩,
  ⟨[23,12,12,11],0x6,0x40,2062⟩,
  ⟨[13,12,11],0x20101c401860149010c00ce00500010,0xc00030000c04a60129404a4000000004300000,2061⟩,
  ⟨[13,13,12,11],0xc300860049000b,0x130003c001a000040,2115⟩,
  ⟨[13,13,13,12,11],0x430006,0x29000080,2116⟩,
  ⟨[13,13,13,13,12,11],0x3,0x80,2117⟩,
  ⟨[14,13,13,13,12,11],0x3,0x80,2117⟩,
  ⟨[14,13,13,12,11],0x430005,0x21000080,2116⟩,
  ⟨[14,14,13,13,12,11],0x2,0x40,2120⟩,
  ⟨[15,13,13,12,11],0x5,0x80,2116⟩,
  ⟨[16,13,13,12,11],0x4,0x40,2116⟩,
  ⟨[17,13,13,12,11],0x4,0x40,2116⟩,
  ⟨[18,13,13,12,11],0x4,0x80,2116⟩,
  ⟨[14,13,12,11],0x10100c50087000a,0x40000f0003c0001000043,2115⟩,
  ⟨[14,14,13,12,11],0x5,0x80,2126⟩]
def gateData133 : Array RowGate := #[
  ⟨[15,14,13,12,11],0x4,0x80,2126⟩,
  ⟨[16,14,13,12,11],0x4,0x80,2126⟩,
  ⟨[17,14,13,12,11],0x4,0x80,2126⟩,
  ⟨[18,14,13,12,11],0x4,0x80,2126⟩,
  ⟨[15,13,12,11],0x10100c40087000a,0x8000130003c0001000046,2115⟩,
  ⟨[15,15,13,12,11],0x4,0x80,2132⟩,
  ⟨[16,15,13,12,11],0x4,0x80,2132⟩,
  ⟨[17,15,13,12,11],0x4,0x80,2132⟩,
  ⟨[18,15,13,12,11],0x4,0x80,2132⟩,
  ⟨[16,13,12,11],0x8400460009,0x980006000040,2115⟩,
  ⟨[16,16,13,12,11],0x4,0x80,2137⟩,
  ⟨[17,16,13,12,11],0x4,0x80,2137⟩,
  ⟨[17,13,12,11],0xc400460008,0x200004014a70c01c00060c0040,2115⟩,
  ⟨[17,17,13,12,11],0x3,0x40,2140⟩,
  ⟨[18,13,12,11],0x7,0x40,2115⟩,
  ⟨[19,13,12,11],0x6,0x40,2115⟩]
def gateData134 : Array RowGate := #[
  ⟨[20,13,12,11],0x6,0x40,2115⟩,
  ⟨[21,13,12,11],0x6,0x40,2115⟩,
  ⟨[22,13,12,11],0x6,0x40,2115⟩,
  ⟨[23,13,12,11],0x6,0x40,2115⟩,
  ⟨[14,12,11],0x20301c60188014b00ce008f0011,0xc04ab012a804a90000004a8140200000000001,2061⟩,
  ⟨[14,14,12,11],0xc100840047000a,0x1000018001a000080,2148⟩,
  ⟨[14,14,14,12,11],0x4,0x80,2149⟩,
  ⟨[15,14,14,12,11],0x4,0x80,2149⟩,
  ⟨[16,14,14,12,11],0x4,0x80,2149⟩,
  ⟨[17,14,14,12,11],0x4,0x80,2149⟩,
  ⟨[18,14,14,12,11],0x4,0x80,2149⟩,
  ⟨[15,14,12,11],0x10400860009,0x7000183006000243001000045,2148⟩,
  ⟨[15,15,14,12,11],0x4,0x80,2155⟩,
  ⟨[16,15,14,12,11],0x4,0x80,2155⟩,
  ⟨[17,15,14,12,11],0x4,0x80,2155⟩,
  ⟨[16,14,12,11],0x10400860009,0x980006000245001000047,2148⟩]
def gateData135 : Array RowGate := #[
  ⟨[16,16,14,12,11],0x4,0x80,2159⟩,
  ⟨[17,16,14,12,11],0x3,0x40,2159⟩,
  ⟨[17,14,12,11],0x8400460008,0x980013000080,2148⟩,
  ⟨[17,17,14,12,11],0x3,0x40,2162⟩,
  ⟨[18,14,12,11],0x6,0x40,2148⟩,
  ⟨[19,14,12,11],0x6,0x40,2148⟩,
  ⟨[20,14,12,11],0x6,0x40,2148⟩,
  ⟨[21,14,12,11],0x6,0x40,2148⟩,
  ⟨[22,14,12,11],0x6,0x40,2148⟩,
  ⟨[15,12,11],0x1c301850148010a008d004d000f,0x30000c04ae012b40000012b06004000000,2061⟩,
  ⟨[15,15,12,11],0x10400860009,0x4c0006000242001000044,2169⟩,
  ⟨[15,15,15,12,11],0x4,0x80,2170⟩,
  ⟨[16,15,15,12,11],0x4,0x80,2170⟩,
  ⟨[17,15,15,12,11],0x3,0x40,2170⟩,
  ⟨[16,15,12,11],0xc400460008,0x13000180009100040,2169⟩,
  ⟨[16,16,15,12,11],0x3,0x40,2174⟩]
def gateData136 : Array RowGate := #[
  ⟨[17,16,15,12,11],0x3,0x40,2174⟩,
  ⟨[17,15,12,11],0x6,0x40,2169⟩,
  ⟨[18,15,12,11],0x6,0x40,2169⟩,
  ⟨[19,15,12,11],0x6,0x40,2169⟩,
  ⟨[20,15,12,11],0x6,0x40,2169⟩,
  ⟨[21,15,12,11],0x6,0x40,2169⟩,
  ⟨[22,15,12,11],0x5,0x40,2169⟩,
  ⟨[16,12,11],0x1810144010600c9008c004c000d,0xc00030000c04b0012bc0004000000,2061⟩,
  ⟨[16,16,12,11],0xc300450007,0x130001800090c0040,2183⟩,
  ⟨[16,16,16,12,11],0x3,0x40,2184⟩,
  ⟨[17,16,12,11],0x6,0x40,2183⟩,
  ⟨[18,16,12,11],0x6,0x40,2183⟩,
  ⟨[19,16,12,11],0x6,0x40,2183⟩,
  ⟨[20,16,12,11],0x6,0x40,2183⟩,
  ⟨[21,16,12,11],0x5,0x40,2183⟩,
  ⟨[22,16,12,11],0x5,0x40,2183⟩]
def gateData137 : Array RowGate := #[
  ⟨[17,12,11],0x143010500c70089004b000d,0x30000c0003000100000000000,2061⟩,
  ⟨[17,17,12,11],0x6,0x40,2192⟩,
  ⟨[18,17,12,11],0x6,0x40,2192⟩,
  ⟨[19,17,12,11],0x6,0x40,2192⟩,
  ⟨[20,17,12,11],0x5,0x40,2192⟩,
  ⟨[21,17,12,11],0x5,0x40,2192⟩,
  ⟨[18,12,11],0x143010500c70089004b000d,0x30000c0003000200000000000,2061⟩,
  ⟨[18,18,12,11],0x6,0x40,2198⟩,
  ⟨[19,18,12,11],0x5,0x40,2198⟩,
  ⟨[20,18,12,11],0x5,0x40,2198⟩,
  ⟨[21,18,12,11],0x5,0x40,2198⟩,
  ⟨[19,12,11],0x10400c60088004a000c,0xc0004000100000000000,2061⟩,
  ⟨[19,19,12,11],0x5,0x40,2203⟩,
  ⟨[20,19,12,11],0x5,0x40,2203⟩,
  ⟨[21,19,12,11],0x5,0x40,2203⟩,
  ⟨[20,12,11],0x10400c60088004a000c,0xc0003000200000000000,2061⟩]
def gateData138 : Array RowGate := #[
  ⟨[20,20,12,11],0x5,0x40,2207⟩,
  ⟨[21,12,11],0x9,0x0,2061⟩,
  ⟨[22,12,11],0x9,0x0,2061⟩,
  ⟨[23,12,11],0x9,0x0,2061⟩,
  ⟨[24,12,11],0x9,0x0,2061⟩,
  ⟨[25,12,11],0x8,0x0,2061⟩,
  ⟨[26,12,11],0x8,0x0,2061⟩,
  ⟨[27,12,11],0x8,0x0,2061⟩,
  ⟨[13,11],0xec10e830000000000000000000000000000000000000e410e030d850d0700000000000000000000000000000cc20c840c470b490acc0a0e000000000000000009c10983090508c8088b084d06cf0591045400000000040203c403860349030b02ce0250019300d500570017,0x1c00070000c00030000e00030200e00030400a0002800300002c000a0c0b454c0200c004bf2c07404be312f4d031000c4000d000c4104800120004800028000d0c1cc8011280dcc4bc38028000d14044c037352ed000a000347011392e924b94c02004b80028404b7012d804b50000004b4240000004192cd000000010f4b25000004b1400000,1793⟩,
  ⟨[13,13,11],0x20301c60188014b010e008f0011,0x131404c40130c04c201304000000010b000000004,2216⟩,
  ⟨[13,13,13,11],0x10200c50088000b,0x700018100f000680001000047,2217⟩,
  ⟨[13,13,13,13,11],0x430006,0x29000080,2218⟩,
  ⟨[13,13,13,13,13,11],0x3,0x80,2219⟩,
  ⟨[14,13,13,13,13,11],0x2,0x40,2219⟩,
  ⟨[14,13,13,13,11],0x5,0x80,2218⟩,
  ⟨[15,13,13,13,11],0x4,0x80,2218⟩]
def gateData139 : Array RowGate := #[
  ⟨[16,13,13,13,11],0x4,0x80,2218⟩,
  ⟨[17,13,13,13,11],0x4,0x80,2218⟩,
  ⟨[18,13,13,13,11],0x4,0x80,2218⟩,
  ⟨[14,13,13,11],0xc100840047000a,0x1000018001a000080,2217⟩,
  ⟨[14,14,13,13,11],0x4,0x80,2227⟩,
  ⟨[15,14,13,13,11],0x4,0x80,2227⟩,
  ⟨[16,14,13,13,11],0x4,0x80,2227⟩,
  ⟨[17,14,13,13,11],0x4,0x80,2227⟩,
  ⟨[18,14,13,13,11],0x4,0x80,2227⟩,
  ⟨[15,13,13,11],0x10400860009,0x7000183006000243001000045,2217⟩,
  ⟨[15,15,13,13,11],0x4,0x80,2233⟩,
  ⟨[16,15,13,13,11],0x4,0x80,2233⟩,
  ⟨[17,15,13,13,11],0x4,0x80,2233⟩,
  ⟨[16,13,13,11],0x10400860009,0x980006000245001000047,2217⟩,
  ⟨[16,16,13,13,11],0x4,0x80,2237⟩,
  ⟨[17,16,13,13,11],0x3,0x40,2237⟩]
def gateData140 : Array RowGate := #[
  ⟨[17,13,13,11],0x8400460008,0x980013000080,2217⟩,
  ⟨[17,17,13,13,11],0x3,0x40,2240⟩,
  ⟨[18,13,13,11],0x6,0x40,2217⟩,
  ⟨[19,13,13,11],0x6,0x40,2217⟩,
  ⟨[20,13,13,11],0x6,0x40,2217⟩,
  ⟨[21,13,13,11],0x6,0x40,2217⟩,
  ⟨[22,13,13,11],0x6,0x40,2217⟩,
  ⟨[14,13,11],0x1820144010800cb008d004e0010,0xc00030132004c7013180008000000,2216⟩,
  ⟨[14,14,13,11],0x10200c400460009,0x4c000f00024001e140080,2247⟩,
  ⟨[14,14,14,13,11],0x4,0x40,2248⟩,
  ⟨[15,14,14,13,11],0x4,0x80,2248⟩,
  ⟨[16,14,14,13,11],0x4,0x80,2248⟩,
  ⟨[17,14,14,13,11],0x4,0x80,2248⟩,
  ⟨[15,14,13,11],0x8400460009,0x4c000f000080,2247⟩,
  ⟨[15,15,14,13,11],0x4,0x80,2253⟩,
  ⟨[16,15,14,13,11],0x4,0x80,2253⟩]
def gateData141 : Array RowGate := #[
  ⟨[17,15,14,13,11],0x3,0x40,2253⟩,
  ⟨[16,14,13,11],0x8400460008,0x4c000f000040,2247⟩,
  ⟨[16,16,14,13,11],0x3,0x40,2257⟩,
  ⟨[17,16,14,13,11],0x3,0x40,2257⟩,
  ⟨[17,14,13,11],0x6,0x40,2247⟩,
  ⟨[18,14,13,11],0x6,0x40,2247⟩,
  ⟨[19,14,13,11],0x6,0x40,2247⟩,
  ⟨[20,14,13,11],0x6,0x40,2247⟩,
  ⟨[21,14,13,11],0x6,0x40,2247⟩,
  ⟨[22,14,13,11],0x5,0x40,2247⟩,
  ⟨[15,13,11],0x1c201840147010a00cd008e0010,0x4cd0133004cb0132804c90000c000000000b,2216⟩,
  ⟨[15,15,13,11],0x8400460009,0x4c000f000080,2266⟩,
  ⟨[15,15,15,13,11],0x4,0x80,2267⟩,
  ⟨[16,15,15,13,11],0x3,0x40,2267⟩,
  ⟨[17,15,15,13,11],0x3,0x40,2267⟩,
  ⟨[16,15,13,11],0xc300450007,0x130001800090c0040,2266⟩]
def gateData142 : Array RowGate := #[
  ⟨[16,16,15,13,11],0x3,0x40,2271⟩,
  ⟨[17,15,13,11],0x6,0x40,2266⟩,
  ⟨[18,15,13,11],0x6,0x40,2266⟩,
  ⟨[19,15,13,11],0x6,0x40,2266⟩,
  ⟨[20,15,13,11],0x6,0x40,2266⟩,
  ⟨[21,15,13,11],0x5,0x40,2266⟩,
  ⟨[22,15,13,11],0x5,0x40,2266⟩,
  ⟨[16,13,11],0x1810144010700c9008b004c000d,0xc04d00133c04ce0000c0005000000,2216⟩,
  ⟨[16,16,13,11],0xc300450007,0x1c0006080180009080040,2279⟩,
  ⟨[16,16,16,13,11],0x3,0x40,2280⟩,
  ⟨[17,16,13,11],0x6,0x40,2279⟩,
  ⟨[18,16,13,11],0x6,0x40,2279⟩,
  ⟨[19,16,13,11],0x6,0x40,2279⟩,
  ⟨[20,16,13,11],0x5,0x40,2279⟩,
  ⟨[21,16,13,11],0x5,0x40,2279⟩,
  ⟨[17,13,11],0x143010500c70089004b000d,0x4d30134804d10000c0004000000,2216⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,17,13,11],0x6,0x40,2287⟩,
  ⟨[18,17,13,11],0x6,0x40,2287⟩,
  ⟨[19,17,13,11],0x5,0x40,2287⟩,
  ⟨[20,17,13,11],0x5,0x40,2287⟩,
  ⟨[21,17,13,11],0x5,0x40,2287⟩,
  ⟨[18,13,11],0x10400c60088004a000c,0xc0003000200000000000,2216⟩,
  ⟨[18,18,13,11],0x5,0x40,2293⟩,
  ⟨[19,18,13,11],0x5,0x40,2293⟩,
  ⟨[20,18,13,11],0x5,0x40,2293⟩,
  ⟨[21,18,13,11],0x5,0x40,2293⟩,
  ⟨[19,13,11],0x10400c60088004a000c,0x135404d4000200004000000,2216⟩,
  ⟨[19,19,13,11],0x5,0x40,2298⟩,
  ⟨[20,19,13,11],0x5,0x40,2298⟩,
  ⟨[20,13,11],0x10400c60088004a000c,0x135c04d60000c0004000000,2216⟩,
  ⟨[20,20,13,11],0x5,0x40,2301⟩,
  ⟨[21,13,11],0x9,0x0,2216⟩]
def gateData144 : Array RowGate := #[
  ⟨[22,13,11],0x9,0x0,2216⟩,
  ⟨[23,13,11],0x9,0x0,2216⟩,
  ⟨[24,13,11],0x8,0x0,2216⟩,
  ⟨[25,13,11],0x8,0x0,2216⟩,
  ⟨[26,13,11],0x8,0x0,2216⟩,
  ⟨[27,13,11],0x7,0x0,2216⟩,
  ⟨[14,11],0xcc100000000000000000000000000000000000000000c820c430bc500000000000000000000000000000b810b430b060a4809cb090d0000000000000000000008c208850847080a07cc074e05d10493000000000441040303c60388034b02cd0210019200d400560016,0x23000d400150007000150402c000b000b8000c0002c34e61c0b804e52807c04e42d38cc02d000b0002c001880062000c004e23402c000a0c034a0312d384f4e04002c000a14034c4df4537920040002004dd0002004dc0000004db18000000015368b0000136410000136010044c00000004c0000,1793⟩,
  ⟨[14,14,11],0x1c201840147010a00cc004e0010,0x4ea0000c04e9013a004e7000200004340000,2310⟩,
  ⟨[14,14,14,11],0xc400460009,0xf00024001e100040,2311⟩,
  ⟨[14,14,14,14,11],0x4,0x80,2312⟩,
  ⟨[15,14,14,14,11],0x4,0x80,2312⟩,
  ⟨[16,14,14,14,11],0x4,0x80,2312⟩,
  ⟨[17,14,14,14,11],0x3,0x40,2312⟩,
  ⟨[15,14,14,11],0x8400460009,0x1c0006053ac300f000080,2311⟩,
  ⟨[15,15,14,14,11],0x4,0x80,2317⟩,
  ⟨[16,15,14,14,11],0x3,0x40,2317⟩]
def gateData145 : Array RowGate := #[
  ⟨[17,15,14,14,11],0x3,0x40,2317⟩,
  ⟨[16,14,14,11],0xc300450007,0x130001800090c0040,2311⟩,
  ⟨[16,16,14,14,11],0x3,0x40,2321⟩,
  ⟨[17,14,14,11],0x6,0x40,2311⟩,
  ⟨[18,14,14,11],0x6,0x40,2311⟩,
  ⟨[19,14,14,11],0x6,0x40,2311⟩,
  ⟨[20,14,14,11],0x6,0x40,2311⟩,
  ⟨[21,14,14,11],0x5,0x40,2311⟩,
  ⟨[22,14,14,11],0x5,0x40,2311⟩,
  ⟨[15,14,11],0x1c101840147010900cb004c000d,0x4f0013bc04ee013b404ec000000004080000,2310⟩,
  ⟨[15,15,14,11],0x8300450007,0x180009000040,2329⟩,
  ⟨[15,15,15,14,11],0x3,0x40,2330⟩,
  ⟨[16,15,15,14,11],0x3,0x40,2330⟩,
  ⟨[16,15,14,11],0xc300450007,0x1c0006080180009080040,2329⟩,
  ⟨[16,16,15,14,11],0x3,0x40,2333⟩,
  ⟨[17,15,14,11],0x6,0x40,2329⟩]
def gateData146 : Array RowGate := #[
  ⟨[18,15,14,11],0x6,0x40,2329⟩,
  ⟨[19,15,14,11],0x6,0x40,2329⟩,
  ⟨[20,15,14,11],0x5,0x40,2329⟩,
  ⟨[21,15,14,11],0x5,0x40,2329⟩,
  ⟨[16,14,11],0x1c1018301460109008c004d000d,0x4f5013d004f3013c80000013c42003000000,2310⟩,
  ⟨[16,16,14,11],0x8300450007,0x4c000f000040,2340⟩,
  ⟨[16,16,16,14,11],0x3,0x40,2341⟩,
  ⟨[17,16,14,11],0x6,0x40,2340⟩,
  ⟨[18,16,14,11],0x6,0x40,2340⟩,
  ⟨[19,16,14,11],0x5,0x40,2340⟩,
  ⟨[20,16,14,11],0x5,0x40,2340⟩,
  ⟨[21,16,14,11],0x5,0x40,2340⟩,
  ⟨[17,14,11],0x142010400c60088004a000c,0x4f8013dc04f6000200004000000,2310⟩,
  ⟨[17,17,14,11],0x6,0x40,2348⟩,
  ⟨[18,17,14,11],0x5,0x40,2348⟩,
  ⟨[19,17,14,11],0x5,0x40,2348⟩]
def gateData147 : Array RowGate := #[
  ⟨[20,17,14,11],0x5,0x40,2348⟩,
  ⟨[21,17,14,11],0x5,0x40,2348⟩,
  ⟨[18,14,11],0x10400c60088004a000c,0x13e804f90000c0004000000,2310⟩,
  ⟨[18,18,14,11],0x5,0x40,2354⟩,
  ⟨[19,18,14,11],0x5,0x40,2354⟩,
  ⟨[20,18,14,11],0x5,0x40,2354⟩,
  ⟨[19,14,11],0x10400c60088004a000c,0x13f004fb0000c0005000000,2310⟩,
  ⟨[19,19,14,11],0x5,0x40,2358⟩,
  ⟨[20,19,14,11],0x5,0x40,2358⟩,
  ⟨[20,14,11],0xc500870049000b,0x4fd0000c0004000000,2310⟩,
  ⟨[20,20,14,11],0x4,0x40,2361⟩,
  ⟨[21,14,11],0x9,0x0,2310⟩,
  ⟨[22,14,11],0x9,0x0,2310⟩,
  ⟨[23,14,11],0x8,0x0,2310⟩,
  ⟨[24,14,11],0x8,0x0,2310⟩,
  ⟨[25,14,11],0x8,0x0,2310⟩]
def gateData148 : Array RowGate := #[
  ⟨[26,14,11],0x7,0x0,2310⟩,
  ⟨[15,11],0xac10a820a44000000000000000000000000000000000a0209c509070849070c0000000000000000000006c10684060605c9058b050d048f0352000000000000030302c50288024a020d01cf015100d300550015,0x540005c001700030002f00038000c0d42c600e00030550a20054000e08030750929420b028000c0000a000b450300010c002e0141cc02e01418e00c0002c400a2803505054541000a10140c05020140405000000004ff2000004fe2c0000004400000,1793⟩,
  ⟨[15,15,11],0x144010600c9008b004c000e,0x50f01438050d014300003000000,2369⟩,
  ⟨[15,15,15,11],0x8300450007,0x3c0009000080,2370⟩,
  ⟨[15,15,15,15,11],0x3,0x40,2371⟩,
  ⟨[16,15,15,15,11],0x3,0x40,2371⟩,
  ⟨[16,15,15,11],0xc300450007,0x7000181069080180009040080,2370⟩,
  ⟨[16,16,15,15,11],0x3,0x40,2374⟩,
  ⟨[17,15,15,11],0x6,0x40,2370⟩,
  ⟨[18,15,15,11],0x6,0x40,2370⟩,
  ⟨[19,15,15,11],0x5,0x40,2370⟩,
  ⟨[20,15,15,11],0x5,0x40,2370⟩,
  ⟨[21,15,15,11],0x5,0x40,2370⟩,
  ⟨[16,15,11],0x1820144010600c8004a000c,0x14480511014400003000100000240000,2369⟩,
  ⟨[16,16,15,11],0x6,0x40,2381⟩,
  ⟨[17,16,15,11],0x6,0x40,2381⟩]
def gateData149 : Array RowGate := #[
  ⟨[18,16,15,11],0x5,0x40,2381⟩,
  ⟨[19,16,15,11],0x5,0x40,2381⟩,
  ⟨[20,16,15,11],0x5,0x40,2381⟩,
  ⟨[21,16,15,11],0x5,0x40,2381⟩,
  ⟨[17,15,11],0x144010600c8004a000c,0x5140144c0003000000004180000,2369⟩,
  ⟨[17,17,15,11],0x5,0x40,2388⟩,
  ⟨[18,17,15,11],0x5,0x40,2388⟩,
  ⟨[19,17,15,11],0x5,0x40,2388⟩,
  ⟨[20,17,15,11],0x5,0x40,2388⟩,
  ⟨[18,15,11],0x144010600c8004a000c,0x516014540003000000004200000,2369⟩,
  ⟨[18,18,15,11],0x5,0x40,2393⟩,
  ⟨[19,18,15,11],0x5,0x40,2393⟩,
  ⟨[20,18,15,11],0x5,0x40,2393⟩,
  ⟨[19,15,11],0x10300c500870049000b,0x146005170000c0005000000,2369⟩,
  ⟨[19,19,15,11],0x5,0x40,2397⟩,
  ⟨[20,19,15,11],0x4,0x40,2397⟩]
def gateData150 : Array RowGate := #[
  ⟨[20,15,11],0x9,0x0,2369⟩,
  ⟨[21,15,11],0x9,0x0,2369⟩,
  ⟨[22,15,11],0x8,0x0,2369⟩,
  ⟨[23,15,11],0x8,0x0,2369⟩,
  ⟨[24,15,11],0x8,0x0,2369⟩,
  ⟨[25,15,11],0x7,0x0,2369⟩,
  ⟨[26,15,11],0x7,0x0,2369⟩,
  ⟨[16,11],0x9c10984000000000000000000000000000000000941090408460788068a0000000000000000000006410583050504c8048a044c03ce031100000000000002c202840247020a01cc018e014f00d000530014,0x1901488000e000d4001500038352114054000e15480701c00054200e1d47c951e0002c000a040a0200b00028302e00130002e00074051d3407c000a3547100040002000080146c051a014640008000000000080000000100000,1793⟩,
  ⟨[16,16,11],0x142010400c60088004a000c,0x5260149405240148c0004000000,2407⟩,
  ⟨[16,16,16,11],0x6,0x40,2408⟩,
  ⟨[17,16,16,11],0x5,0x40,2408⟩,
  ⟨[18,16,16,11],0x5,0x40,2408⟩,
  ⟨[19,16,16,11],0x5,0x40,2408⟩,
  ⟨[20,16,16,11],0x5,0x40,2408⟩,
  ⟨[17,16,11],0x10400c60088004a000c,0x14a405280149c0008000000,2407⟩,
  ⟨[17,17,16,11],0x5,0x40,2414⟩]
def gateData151 : Array RowGate := #[
  ⟨[18,17,16,11],0x5,0x40,2414⟩,
  ⟨[19,17,16,11],0x5,0x40,2414⟩,
  ⟨[20,17,16,11],0x5,0x40,2414⟩,
  ⟨[18,16,11],0x143010500870049000b,0x52c014ac0004014a84004000000,2407⟩,
  ⟨[18,18,16,11],0x5,0x40,2419⟩,
  ⟨[19,18,16,11],0x5,0x40,2419⟩,
  ⟨[20,18,16,11],0x4,0x40,2419⟩,
  ⟨[19,16,11],0xc400860048000a,0x52d0000c0004000000,2407⟩,
  ⟨[19,19,16,11],0x4,0x40,2423⟩,
  ⟨[20,16,11],0x9,0x0,2407⟩,
  ⟨[21,16,11],0x8,0x0,2407⟩,
  ⟨[22,16,11],0x8,0x0,2407⟩,
  ⟨[23,16,11],0x8,0x0,2407⟩,
  ⟨[24,16,11],0x7,0x0,2407⟩,
  ⟨[25,16,11],0x7,0x0,2407⟩,
  ⟨[26,16,11],0x7,0x0,2407⟩]
def gateData152 : Array RowGate := #[
  ⟨[17,11],0x9830000000000000000000000000000000000000902088407870689000000000000000000000000064305850547050904cb044e0351000000000000030102c302870249020b01cd018f00d000520013,0x14e0001c00054101c000543017000701015154dc60170007030151d4d8802e00030000b054d4402f0019c002f000bc05343406c0533394c8f531400100004014c0052f00020052e000200000000006004380000000200000,1793⟩,
  ⟨[17,17,11],0x143010500c70049000b,0x53b014e80539000000004100000,2432⟩,
  ⟨[17,17,17,11],0x5,0x40,2433⟩,
  ⟨[18,17,17,11],0x5,0x40,2433⟩,
  ⟨[19,17,17,11],0x5,0x40,2433⟩,
  ⟨[20,17,17,11],0x4,0x40,2433⟩,
  ⟨[18,17,11],0x143010500c70049000b,0x53e014f4053c000000004180000,2432⟩,
  ⟨[18,18,17,11],0x5,0x40,2438⟩,
  ⟨[19,18,17,11],0x4,0x40,2438⟩,
  ⟨[19,17,11],0xc400860048000a,0x540014fc0005000000,2432⟩,
  ⟨[19,19,17,11],0x4,0x40,2441⟩,
  ⟨[20,17,11],0x8,0x0,2432⟩,
  ⟨[21,17,11],0x8,0x0,2432⟩,
  ⟨[22,17,11],0x8,0x0,2432⟩,
  ⟨[23,17,11],0x7,0x0,2432⟩,
  ⟨[24,17,11],0x7,0x0,2432⟩]
def gateData153 : Array RowGate := #[
  ⟨[25,17,11],0x7,0x0,2432⟩,
  ⟨[18,11],0x6c2000000000000000000000000000000000000000006430585050800000000000000000000000004c2048404460388034a030c02ce000000000000000002820245020801ca018c014e011000900012,0x5450005c003c040640017040f0204201510702f000bc003500038000c1009c7035000d4001b0001000080150c0008015080008015040000000005000000001,1793⟩,
  ⟨[18,18,11],0xc400860048000a,0x152005470d5180004000000,2449⟩,
  ⟨[18,18,18,11],0x4,0x40,2450⟩,
  ⟨[19,18,18,11],0x4,0x40,2450⟩,
  ⟨[19,18,11],0xc400860048000a,0x54a015240004000000,2449⟩,
  ⟨[19,19,18,11],0x4,0x40,2453⟩,
  ⟨[20,18,11],0x8,0x0,2449⟩,
  ⟨[21,18,11],0x8,0x0,2449⟩,
  ⟨[22,18,11],0x7,0x0,2449⟩,
  ⟨[23,18,11],0x7,0x0,2449⟩,
  ⟨[24,18,11],0x7,0x0,2449⟩,
  ⟨[25,18,11],0x7,0x0,2449⟩,
  ⟨[19,11],0x2830245020701c9018b010d008f0011,0x10000800014000400000b000000007000000004,1793⟩,
  ⟨[19,19,11],0x8,0x0,2461⟩,
  ⟨[20,19,11],0x8,0x0,2461⟩]
def gateData154 : Array RowGate := #[
  ⟨[21,19,11],0x7,0x0,2461⟩,
  ⟨[22,19,11],0x7,0x0,2461⟩,
  ⟨[23,19,11],0x7,0x0,2461⟩,
  ⟨[24,19,11],0x7,0x0,2461⟩,
  ⟨[25,19,11],0x6,0x0,2461⟩,
  ⟨[20,11],0x20401c60188014a010c008e0010,0x10000500014000000000a000000006,1793⟩,
  ⟨[20,20,11],0x7,0x0,2469⟩,
  ⟨[21,20,11],0x7,0x0,2469⟩,
  ⟨[22,20,11],0x7,0x0,2469⟩,
  ⟨[23,20,11],0x7,0x0,2469⟩,
  ⟨[24,20,11],0x6,0x0,2469⟩,
  ⟨[21,11],0x20401c60188014a010c008e0010,0x10000500014000400000c000000009,1793⟩,
  ⟨[21,21,11],0x7,0x0,2475⟩,
  ⟨[22,21,11],0x7,0x0,2475⟩,
  ⟨[23,21,11],0x6,0x0,2475⟩,
  ⟨[24,21,11],0x6,0x0,2475⟩]
def gateData155 : Array RowGate := #[
  ⟨[22,11],0x1850147010900cb008d000f,0x500014000000000a,1793⟩,
  ⟨[22,22,11],0x6,0x0,2480⟩,
  ⟨[23,22,11],0x6,0x0,2480⟩,
  ⟨[24,22,11],0x6,0x0,2480⟩,
  ⟨[23,11],0x1850147010900cb008d000f,0x500014000000000c,1793⟩,
  ⟨[23,23,11],0x6,0x0,2484⟩,
  ⟨[24,11],0xc,0x0,1793⟩,
  ⟨[25,11],0xc,0x0,1793⟩,
  ⟨[26,11],0xc,0x0,1793⟩,
  ⟨[27,11],0xb,0x0,1793⟩,
  ⟨[28,11],0xb,0x0,1793⟩,
  ⟨[29,11],0xb,0x0,1793⟩,
  ⟨[30,11],0xa,0x0,1793⟩,
  ⟨[31,11],0xa,0x0,1793⟩,
  ⟨[12],0x180317c60000000000000000000000000000000017811743170516c7168900000000000000000000000000001642160415c61588154a150c00000000000000000000000014c314851447140913cb138d134f0000000000000000130212c412861248120a11cc118e114f111100000000000010c31085104710090fcc0f8e0f100e520d550cd6000000000c850c470c090bcc0b8f0ad10a1309560857071905db05830546050904cc044f03d10353029601d7015900db005c001d,0x58501610258301608058101600057f015f8057d015f0057b015e80579015e00577015d80575015d00573015c80075015c40570015bc056e001c000630007c001f0006c056d015b0056b015a80569000ac002b015a0f01d0159d056644074056549591356350074000d49588056101580055f000e0003901578f55d400e4055c4556d203900044e55a54028000d2004505595802c000a08034a01149561800b00028400d3004545576955805550155005530002005522001405513c01405503801400003953d500000000754e4c000054d48000054c48000054b400000,0⟩,
  ⟨[12,12],0xec10e830000000000000000000000000000000000000e420dc40d450c8700000000000000000000000000000c020b850b070a09098b08cd00000000000000000881080307c60788074a06cd064f051104140000000003c103830346030902cb024e0210019200d500560017,0xe00038000a0002c000a0802c000a10030000b04028600d000c4100d01650400d0164c600a00034203111648804801644a00a000346590300dc0031000dc104d00134004d00134058f30134058e38034001118058e04a3d635000d0004480164163130000002000030162c058a0000005891962000040161cf0000001015864c0000000280000,2494⟩]
def gateData156 : Array RowGate := #[
  ⟨[12,12,12],0x1c101840146010900cb008e00500012,0x30000c0003016600597016580595000000,2495⟩,
  ⟨[12,12,12,12],0x10300c70049000c,0x3c001a000840068200080,2496⟩,
  ⟨[12,12,12,12,12],0x8200440007,0x2880029000080,2497⟩,
  ⟨[12,12,12,12,12,12],0x3,0x40,2498⟩,
  ⟨[13,12,12,12,12,12],0x3,0x40,2498⟩,
  ⟨[14,12,12,12,12,12],0x3,0x40,2498⟩,
  ⟨[15,12,12,12,12,12],0x3,0x80,2498⟩,
  ⟨[13,12,12,12,12],0x8100440007,0x780029000080,2497⟩,
  ⟨[13,13,12,12,12,12],0x3,0x80,2503⟩,
  ⟨[14,13,12,12,12,12],0x3,0x80,2503⟩,
  ⟨[14,12,12,12,12],0x430006,0x21000080,2497⟩,
  ⟨[14,14,12,12,12,12],0x3,0x80,2506⟩,
  ⟨[15,12,12,12,12],0x5,0x80,2497⟩,
  ⟨[16,12,12,12,12],0x5,0x80,2497⟩,
  ⟨[17,12,12,12,12],0x4,0x40,2497⟩,
  ⟨[18,12,12,12,12],0x4,0x80,2497⟩]
def gateData157 : Array RowGate := #[
  ⟨[19,12,12,12,12],0x4,0x80,2497⟩,
  ⟨[13,12,12,12],0x10200850049000b,0x1c000600024201a000040,2496⟩,
  ⟨[13,13,12,12,12],0x430006,0x29000080,2513⟩,
  ⟨[13,13,13,12,12,12],0x3,0x80,2514⟩,
  ⟨[14,13,13,12,12,12],0x3,0x80,2514⟩,
  ⟨[14,13,12,12,12],0x430005,0x2a000080,2513⟩,
  ⟨[14,14,13,12,12,12],0x2,0x40,2517⟩,
  ⟨[15,13,12,12,12],0x5,0x80,2513⟩,
  ⟨[16,13,12,12,12],0x4,0x80,2513⟩,
  ⟨[17,13,12,12,12],0x4,0x80,2513⟩,
  ⟨[18,13,12,12,12],0x4,0x80,2513⟩,
  ⟨[14,12,12,12],0x10100c50087000a,0x40000f0003c0001000043,2496⟩,
  ⟨[14,14,12,12,12],0x5,0x80,2523⟩,
  ⟨[15,14,12,12,12],0x4,0x80,2523⟩,
  ⟨[16,14,12,12,12],0x4,0x80,2523⟩,
  ⟨[17,14,12,12,12],0x4,0x80,2523⟩]
def gateData158 : Array RowGate := #[
  ⟨[18,14,12,12,12],0x4,0x80,2523⟩,
  ⟨[15,12,12,12],0x1040086000a,0x4c0006000244001000046,2496⟩,
  ⟨[15,15,12,12,12],0x4,0x80,2529⟩,
  ⟨[16,15,12,12,12],0x4,0x80,2529⟩,
  ⟨[17,15,12,12,12],0x4,0x80,2529⟩,
  ⟨[18,15,12,12,12],0x4,0xc80,2529⟩,
  ⟨[16,12,12,12],0x8400460009,0x980006000040,2496⟩,
  ⟨[16,16,12,12,12],0x4,0x80,2534⟩,
  ⟨[17,16,12,12,12],0x4,0x80,2534⟩,
  ⟨[17,12,12,12],0xc200450008,0x8000100401c00060c0040,2496⟩,
  ⟨[17,17,12,12,12],0x3,0x80,2537⟩,
  ⟨[18,12,12,12],0x7,0x40,2496⟩,
  ⟨[19,12,12,12],0x6,0x40,2496⟩,
  ⟨[20,12,12,12],0x6,0x40,2496⟩,
  ⟨[21,12,12,12],0x6,0x40,2496⟩,
  ⟨[22,12,12,12],0x6,0x40,2496⟩]
def gateData159 : Array RowGate := #[
  ⟨[23,12,12,12],0x6,0x40,2496⟩,
  ⟨[13,12,12],0x241020301c60188010b00cd008f0011,0x59e0000c059d0167000000166c359a016640000000004,2495⟩,
  ⟨[13,13,12,12],0x10200c50088000b,0x700018100f000680001000047,2545⟩,
  ⟨[13,13,13,12,12],0x430006,0x29000080,2546⟩,
  ⟨[13,13,13,13,12,12],0x3,0x80,2547⟩,
  ⟨[14,13,13,13,12,12],0x2,0x40,2547⟩,
  ⟨[14,13,13,12,12],0x5,0x80,2546⟩,
  ⟨[15,13,13,12,12],0x4,0x80,2546⟩,
  ⟨[16,13,13,12,12],0x4,0x80,2546⟩,
  ⟨[17,13,13,12,12],0x4,0x80,2546⟩,
  ⟨[18,13,13,12,12],0x4,0x80,2546⟩,
  ⟨[14,13,12,12],0x10100c40047000a,0x40000600024001e180080,2545⟩,
  ⟨[14,14,13,12,12],0x4,0x80,2555⟩,
  ⟨[15,14,13,12,12],0x4,0x80,2555⟩,
  ⟨[16,14,13,12,12],0x4,0x80,2555⟩,
  ⟨[17,14,13,12,12],0x4,0x80,2555⟩]
def gateData160 : Array RowGate := #[
  ⟨[18,14,13,12,12],0x4,0x80,2555⟩,
  ⟨[15,13,12,12],0xc400460009,0x1c00060c01800090c0040,2545⟩,
  ⟨[15,15,13,12,12],0x4,0x80,2561⟩,
  ⟨[16,15,13,12,12],0x4,0x80,2561⟩,
  ⟨[17,15,13,12,12],0x4,0x80,2561⟩,
  ⟨[16,13,12,12],0xc400460009,0x40007d040180009140040,2545⟩,
  ⟨[16,16,13,12,12],0x4,0x80,2565⟩,
  ⟨[17,16,13,12,12],0x3,0x40,2565⟩,
  ⟨[17,13,12,12],0xc200450008,0x100001c0006080040,2545⟩,
  ⟨[17,17,13,12,12],0x3,0x80,2568⟩,
  ⟨[18,13,12,12],0x6,0x40,2545⟩,
  ⟨[19,13,12,12],0x6,0x40,2545⟩,
  ⟨[20,13,12,12],0x6,0x40,2545⟩,
  ⟨[21,13,12,12],0x6,0x40,2545⟩,
  ⟨[22,13,12,12],0x6,0x40,2545⟩,
  ⟨[14,12,12],0x1c301850148010a00cd004d000f,0x30000c05a101680059f0000000041c0000,2495⟩]
def gateData161 : Array RowGate := #[
  ⟨[14,14,12,12],0x10400860009,0x3c0009000785001000041,2575⟩,
  ⟨[14,14,14,12,12],0x4,0x80,2576⟩,
  ⟨[15,14,14,12,12],0x4,0x80,2576⟩,
  ⟨[16,14,14,12,12],0x4,0x80,2576⟩,
  ⟨[17,14,14,12,12],0x4,0x80,2576⟩,
  ⟨[15,14,12,12],0x10400860009,0x4c0006000242001000044,2575⟩,
  ⟨[15,15,14,12,12],0x4,0x80,2581⟩,
  ⟨[16,15,14,12,12],0x4,0x80,2581⟩,
  ⟨[17,15,14,12,12],0x3,0x40,2581⟩,
  ⟨[16,14,12,12],0xc400460008,0x13000180009100040,2575⟩,
  ⟨[16,16,14,12,12],0x3,0x40,2585⟩,
  ⟨[17,16,14,12,12],0x3,0x40,2585⟩,
  ⟨[17,14,12,12],0x6,0x40,2575⟩,
  ⟨[18,14,12,12],0x6,0x40,2575⟩,
  ⟨[19,14,12,12],0x6,0x40,2575⟩,
  ⟨[20,14,12,12],0x6,0x40,2575⟩]
def gateData162 : Array RowGate := #[
  ⟨[21,14,12,12],0x6,0x40,2575⟩,
  ⟨[22,14,12,12],0x5,0x40,2575⟩,
  ⟨[15,12,12],0x20201c40147010900cc008e0010,0xc00030001005a50d69005a301688000000000b,2495⟩,
  ⟨[15,15,12,12],0x8300460009,0x700018100f000080,2594⟩,
  ⟨[15,15,15,12,12],0x4,0x80,2595⟩,
  ⟨[16,15,15,12,12],0x3,0x80,2595⟩,
  ⟨[17,15,15,12,12],0x3,0x80,2595⟩,
  ⟨[16,15,12,12],0xc300450007,0x130001800090c0040,2594⟩,
  ⟨[16,16,15,12,12],0x3,0x40,2599⟩,
  ⟨[17,15,12,12],0x6,0x40,2594⟩,
  ⟨[18,15,12,12],0x6,0x40,2594⟩,
  ⟨[19,15,12,12],0x6,0x40,2594⟩,
  ⟨[20,15,12,12],0x6,0x40,2594⟩,
  ⟨[21,15,12,12],0x5,0x40,2594⟩,
  ⟨[22,15,12,12],0x5,0x40,2594⟩,
  ⟨[16,12,12],0x20101c40187010900cb004c000d,0xc0003016a000040169c55a60001000002c0000,2495⟩]
def gateData163 : Array RowGate := #[
  ⟨[16,16,12,12],0xc300450007,0x1c0006080180009080040,2607⟩,
  ⟨[16,16,16,12,12],0x3,0x40,2608⟩,
  ⟨[17,16,12,12],0x6,0x40,2607⟩,
  ⟨[18,16,12,12],0x6,0x40,2607⟩,
  ⟨[19,16,12,12],0x6,0x40,2607⟩,
  ⟨[20,16,12,12],0x5,0x40,2607⟩,
  ⟨[21,16,12,12],0x5,0x40,2607⟩,
  ⟨[17,12,12],0x183014501070089004b000d,0xc05aa016a40004000107004000000,2495⟩,
  ⟨[17,17,12,12],0x6,0x40,2615⟩,
  ⟨[18,17,12,12],0x6,0x40,2615⟩,
  ⟨[19,17,12,12],0x5,0x40,2615⟩,
  ⟨[20,17,12,12],0x5,0x40,2615⟩,
  ⟨[21,17,12,12],0x5,0x40,2615⟩,
  ⟨[18,12,12],0x10400c60088004a000c,0xc00030000c0000000000,2495⟩,
  ⟨[18,18,12,12],0x5,0x40,2621⟩,
  ⟨[19,18,12,12],0x5,0x40,2621⟩]
def gateData164 : Array RowGate := #[
  ⟨[20,18,12,12],0x5,0x40,2621⟩,
  ⟨[21,18,12,12],0x5,0x40,2621⟩,
  ⟨[19,12,12],0x10400c60088004a000c,0x16b005ab0000c0004000000,2495⟩,
  ⟨[19,19,12,12],0x5,0x40,2626⟩,
  ⟨[20,19,12,12],0x5,0x40,2626⟩,
  ⟨[20,12,12],0x10400c60088004a000c,0x16b805ad0000c0004000000,2495⟩,
  ⟨[20,20,12,12],0x5,0x40,2629⟩,
  ⟨[21,12,12],0x9,0x0,2495⟩,
  ⟨[22,12,12],0x9,0x0,2495⟩,
  ⟨[23,12,12],0x9,0x0,2495⟩,
  ⟨[24,12,12],0x8,0x0,2495⟩,
  ⟨[25,12,12],0x8,0x0,2495⟩,
  ⟨[26,12,12],0x8,0x0,2495⟩,
  ⟨[27,12,12],0x7,0x0,2495⟩,
  ⟨[13,12],0xdc100000000000000000000000000000000000000000d820d030c8500000000000000000000000000000c410bc40b460a48094a08cc0000000000000000000008820845080707c9074c060e04d00393000000000341030302c60288024a020d01cf0191011400560016,0x1c00030000e00030100e00030300a0002805bc0c02805bb1402c000a080b445ba1c02c000a100b455b9240ac05b82c0c400330012000480012005b72c028000d0804490372d6d8d00a0003440112c0dcc5b53c028000d18044d5b4456cd20040002000030000c00030000c05b2016c40000016c0500000000e5af540000,2494⟩,
  ⟨[13,13,12],0x1820145010700ca008c004f0010,0xc05c10170005bf016f805bd000000,2638⟩]
def gateData165 : Array RowGate := #[
  ⟨[13,13,13,12],0x10200c50088000a,0x3c001a000680001000046,2639⟩,
  ⟨[13,13,13,13,12],0x430005,0x29000080,2640⟩,
  ⟨[13,13,13,13,13,12],0x2,0x40,2641⟩,
  ⟨[14,13,13,13,12],0x4,0x40,2640⟩,
  ⟨[15,13,13,13,12],0x4,0x80,2640⟩,
  ⟨[16,13,13,13,12],0x4,0x80,2640⟩,
  ⟨[17,13,13,13,12],0x4,0x80,2640⟩,
  ⟨[18,13,13,13,12],0x4,0x80,2640⟩,
  ⟨[14,13,13,12],0xc400460009,0xf00024001e140080,2639⟩,
  ⟨[14,14,13,13,12],0x4,0x80,2648⟩,
  ⟨[15,14,13,13,12],0x4,0x80,2648⟩,
  ⟨[16,14,13,13,12],0x4,0x80,2648⟩,
  ⟨[17,14,13,13,12],0x4,0x80,2648⟩,
  ⟨[15,13,13,12],0x8400460009,0x1c0006081a4300f000080,2639⟩,
  ⟨[15,15,13,13,12],0x4,0x80,2653⟩,
  ⟨[16,15,13,13,12],0x4,0x80,2653⟩]
def gateData166 : Array RowGate := #[
  ⟨[17,15,13,13,12],0x3,0x40,2653⟩,
  ⟨[16,13,13,12],0xc200450008,0x7000180009100040,2639⟩,
  ⟨[16,16,13,13,12],0x3,0x80,2657⟩,
  ⟨[17,16,13,13,12],0x3,0x80,2657⟩,
  ⟨[17,13,13,12],0x6,0x40,2639⟩,
  ⟨[18,13,13,12],0x6,0x40,2639⟩,
  ⟨[19,13,13,12],0x6,0x40,2639⟩,
  ⟨[20,13,13,12],0x6,0x40,2639⟩,
  ⟨[21,13,13,12],0x6,0x40,2639⟩,
  ⟨[22,13,13,12],0x5,0x40,2639⟩,
  ⟨[14,13,12],0x1820144010700c9008c004e0010,0xc00030171005c3017080003000000,2638⟩,
  ⟨[14,14,13,12],0xc400460009,0xf00024001e100040,2666⟩,
  ⟨[14,14,14,13,12],0x4,0x80,2667⟩,
  ⟨[15,14,14,13,12],0x4,0x80,2667⟩,
  ⟨[16,14,14,13,12],0x4,0x80,2667⟩,
  ⟨[17,14,14,13,12],0x3,0x40,2667⟩]
def gateData167 : Array RowGate := #[
  ⟨[15,14,13,12],0x8300460009,0x700018100f000080,2666⟩,
  ⟨[15,15,14,13,12],0x4,0x80,2672⟩,
  ⟨[16,15,14,13,12],0x3,0x80,2672⟩,
  ⟨[17,15,14,13,12],0x3,0x80,2672⟩,
  ⟨[16,14,13,12],0xc300450007,0x130001800090c0040,2666⟩,
  ⟨[16,16,14,13,12],0x3,0x40,2676⟩,
  ⟨[17,14,13,12],0x6,0x40,2666⟩,
  ⟨[18,14,13,12],0x6,0x40,2666⟩,
  ⟨[19,14,13,12],0x6,0x40,2666⟩,
  ⟨[20,14,13,12],0x6,0x40,2666⟩,
  ⟨[21,14,13,12],0x5,0x40,2666⟩,
  ⟨[22,14,13,12],0x5,0x40,2666⟩,
  ⟨[15,13,12],0x20101c401860149010b008c000f,0x172405c80171c05c6017140000000102000000003,2638⟩,
  ⟨[15,15,13,12],0x8300450007,0x3c0009000040,2684⟩,
  ⟨[15,15,15,13,12],0x3,0x40,2685⟩,
  ⟨[16,15,15,13,12],0x3,0x40,2685⟩]
def gateData168 : Array RowGate := #[
  ⟨[16,15,13,12],0xc200450008,0x7000180009080080,2684⟩,
  ⟨[16,16,15,13,12],0x3,0x80,2688⟩,
  ⟨[17,15,13,12],0x6,0x40,2684⟩,
  ⟨[18,15,13,12],0x6,0x40,2684⟩,
  ⟨[19,15,13,12],0x6,0x40,2684⟩,
  ⟨[20,15,13,12],0x5,0x40,2684⟩,
  ⟨[21,15,13,12],0x5,0x40,2684⟩,
  ⟨[16,13,12],0x1c30185010700ca004b000e,0x5cd0173000040172c35ca000100000280000,2638⟩,
  ⟨[16,16,13,12],0xc100440007,0x7000180009040080,2695⟩,
  ⟨[16,16,16,13,12],0x3,0x80,2696⟩,
  ⟨[17,16,13,12],0x6,0x40,2695⟩,
  ⟨[18,16,13,12],0x6,0x40,2695⟩,
  ⟨[19,16,13,12],0x5,0x40,2695⟩,
  ⟨[20,16,13,12],0x5,0x40,2695⟩,
  ⟨[21,16,13,12],0x5,0x40,2695⟩,
  ⟨[17,13,12],0x182014401060088004a000c,0x174005cf017380004000106004000000,2638⟩]
def gateData169 : Array RowGate := #[
  ⟨[17,17,13,12],0x6,0x40,2703⟩,
  ⟨[18,17,13,12],0x5,0x40,2703⟩,
  ⟨[19,17,13,12],0x5,0x40,2703⟩,
  ⟨[20,17,13,12],0x5,0x40,2703⟩,
  ⟨[21,17,13,12],0x5,0x40,2703⟩,
  ⟨[18,13,12],0x10400c60088004a000c,0x174805d10000c0004000000,2638⟩,
  ⟨[18,18,13,12],0x5,0x40,2709⟩,
  ⟨[19,18,13,12],0x5,0x40,2709⟩,
  ⟨[20,18,13,12],0x5,0x40,2709⟩,
  ⟨[19,13,12],0x10400c60088004a000c,0x175405d40174c0005000000,2638⟩,
  ⟨[19,19,13,12],0x5,0x40,2713⟩,
  ⟨[20,19,13,12],0x5,0x40,2713⟩,
  ⟨[20,13,12],0xc500870049000b,0x5d60000c0004000000,2638⟩,
  ⟨[20,20,13,12],0x4,0x40,2716⟩,
  ⟨[21,13,12],0x9,0x0,2638⟩,
  ⟨[22,13,12],0x9,0x0,2638⟩]
def gateData170 : Array RowGate := #[
  ⟨[23,13,12],0x8,0x0,2638⟩,
  ⟨[24,13,12],0x8,0x0,2638⟩,
  ⟨[25,13,12],0x8,0x0,2638⟩,
  ⟨[26,13,12],0x7,0x0,2638⟩,
  ⟨[14,12],0xb020ac3000000000000000000000000000000000a820a0509460849078b000000000000000000000741070406c60688060b058d044f031200000000000002c202850248020a01cc018e015100d300550015,0x150179010150002c000b0178c400c0002c202810030000b100a055e220030000b19784a02d000b0002c000b0006201780a0620177cc00b00028200d240c4a5de3802c000a10034b5dd4177110040000c05db0176800030176405d80175c0004480000000480000,2494⟩,
  ⟨[14,14,12],0x1810143010600c9008b004d000f,0x29000030028c05e6017940003000000,2724⟩,
  ⟨[14,14,14,12],0x8300460009,0x600024201a000080,2725⟩,
  ⟨[14,14,14,14,12],0x4,0x80,2726⟩,
  ⟨[15,14,14,14,12],0x4,0x80,2726⟩,
  ⟨[16,14,14,14,12],0x3,0x80,2726⟩,
  ⟨[17,14,14,14,12],0x3,0x80,2726⟩,
  ⟨[15,14,14,12],0x8300450007,0x3c001a000040,2725⟩,
  ⟨[15,15,14,14,12],0x3,0x40,2731⟩,
  ⟨[16,15,14,14,12],0x3,0x40,2731⟩,
  ⟨[16,14,14,12],0x8200450008,0x1c000f000080,2725⟩,
  ⟨[16,16,14,14,12],0x3,0x80,2734⟩]
def gateData171 : Array RowGate := #[
  ⟨[17,14,14,12],0x6,0x40,2725⟩,
  ⟨[18,14,14,12],0x6,0x40,2725⟩,
  ⟨[19,14,14,12],0x6,0x40,2725⟩,
  ⟨[20,14,14,12],0x5,0x40,2725⟩,
  ⟨[21,14,14,12],0x5,0x40,2725⟩,
  ⟨[15,14,12],0x1c30185014800cb008c000e,0x5ea017a405e80000005e70400c0000000002,2724⟩,
  ⟨[15,15,14,12],0x8300450007,0x3c001a000080,2741⟩,
  ⟨[15,15,15,14,12],0x3,0x40,2742⟩,
  ⟨[16,15,15,14,12],0x3,0x40,2742⟩,
  ⟨[16,15,14,12],0xc100440007,0x7000180009040080,2741⟩,
  ⟨[16,16,15,14,12],0x3,0x80,2745⟩,
  ⟨[17,15,14,12],0x6,0x40,2741⟩,
  ⟨[18,15,14,12],0x6,0x40,2741⟩,
  ⟨[19,15,14,12],0x5,0x40,2741⟩,
  ⟨[20,15,14,12],0x5,0x40,2741⟩,
  ⟨[21,15,14,12],0x5,0x40,2741⟩]
def gateData172 : Array RowGate := #[
  ⟨[16,14,12],0x1820144010600c8004a000c,0x17b000a0017ac0003000100000240000,2724⟩,
  ⟨[16,16,14,12],0x6,0x40,2752⟩,
  ⟨[17,16,14,12],0x6,0x40,2752⟩,
  ⟨[18,16,14,12],0x5,0x40,2752⟩,
  ⟨[19,16,14,12],0x5,0x40,2752⟩,
  ⟨[20,16,14,12],0x5,0x40,2752⟩,
  ⟨[21,16,14,12],0x5,0x40,2752⟩,
  ⟨[17,14,12],0x144010600c8004a000c,0x5ef017b805ed000000004180000,2724⟩,
  ⟨[17,17,14,12],0x5,0x40,2759⟩,
  ⟨[18,17,14,12],0x5,0x40,2759⟩,
  ⟨[19,17,14,12],0x5,0x40,2759⟩,
  ⟨[20,17,14,12],0x5,0x40,2759⟩,
  ⟨[18,14,12],0x144010600c8004a000c,0x5f2017c405f0000000004200000,2724⟩,
  ⟨[18,18,14,12],0x5,0x40,2764⟩,
  ⟨[19,18,14,12],0x5,0x40,2764⟩,
  ⟨[20,18,14,12],0x5,0x40,2764⟩]
def gateData173 : Array RowGate := #[
  ⟨[19,14,12],0x10300c500870049000b,0x29405f30000c0005000000,2724⟩,
  ⟨[19,19,14,12],0x5,0x40,2768⟩,
  ⟨[20,19,14,12],0x4,0x40,2768⟩,
  ⟨[20,14,12],0x9,0x0,2724⟩,
  ⟨[21,14,12],0x9,0x0,2724⟩,
  ⟨[22,14,12],0x8,0x0,2724⟩,
  ⟨[23,14,12],0x8,0x0,2724⟩,
  ⟨[24,14,12],0x8,0x0,2724⟩,
  ⟨[25,14,12],0x7,0x0,2724⟩,
  ⟨[26,14,12],0x7,0x0,2724⟩,
  ⟨[15,12],0xa82000000000000000000000000000000000a410a0309450887078a000000000000000000000000074306c50607058a054b04ce03910000000000000341030402c70289024c020e015000d100530014,0x5c000c00030000e00030202710038000c1009c501500038100c197f0903000028002d1002c000a040b45043017ec90430010c05fa34030000b0c028900d3d7e500040000c05f8017dc05f6017d400000000035f4300000004380000000380000,2494⟩,
  ⟨[15,15,12],0x1820145010700c9008b000d,0x180005ff017f805fd000200000000001,2778⟩,
  ⟨[15,15,15,12],0x8100440007,0x180009000080,2779⟩,
  ⟨[15,15,15,15,12],0x3,0x80,2780⟩,
  ⟨[16,15,15,15,12],0x3,0x80,2780⟩,
  ⟨[16,15,15,12],0x6,0x40,2779⟩]
def gateData174 : Array RowGate := #[
  ⟨[17,15,15,12],0x6,0x40,2779⟩,
  ⟨[18,15,15,12],0x5,0x40,2779⟩,
  ⟨[19,15,15,12],0x5,0x40,2779⟩,
  ⟨[20,15,15,12],0x5,0x40,2779⟩,
  ⟨[21,15,15,12],0x5,0x40,2779⟩,
  ⟨[16,15,12],0x1820144010600c8004a000c,0x18100603018080601000000004080000,2778⟩,
  ⟨[16,16,15,12],0x6,0x40,2789⟩,
  ⟨[17,16,15,12],0x5,0x40,2789⟩,
  ⟨[18,16,15,12],0x5,0x40,2789⟩,
  ⟨[19,16,15,12],0x5,0x40,2789⟩,
  ⟨[20,16,15,12],0x5,0x40,2789⟩,
  ⟨[17,15,12],0x144010600c8008a000c,0x607018180605000200000000006,2778⟩,
  ⟨[17,17,15,12],0x5,0x40,2795⟩,
  ⟨[18,17,15,12],0x5,0x40,2795⟩,
  ⟨[19,17,15,12],0x5,0x40,2795⟩,
  ⟨[20,17,15,12],0x5,0x40,2795⟩]
def gateData175 : Array RowGate := #[
  ⟨[18,15,12],0x143010500c70049000b,0x60a0182406080000000041c0000,2778⟩,
  ⟨[18,18,15,12],0x5,0x40,2800⟩,
  ⟨[19,18,15,12],0x5,0x40,2800⟩,
  ⟨[20,18,15,12],0x4,0x40,2800⟩,
  ⟨[19,15,12],0xc400860048000a,0x60b0000c0005000000,2778⟩,
  ⟨[19,19,15,12],0x4,0x40,2804⟩,
  ⟨[20,15,12],0x9,0x0,2778⟩,
  ⟨[21,15,12],0x8,0x0,2778⟩,
  ⟨[22,15,12],0x8,0x0,2778⟩,
  ⟨[23,15,12],0x8,0x0,2778⟩,
  ⟨[24,15,12],0x7,0x0,2778⟩,
  ⟨[25,15,12],0x7,0x0,2778⟩,
  ⟨[26,15,12],0x7,0x0,2778⟩,
  ⟨[16,12],0xb410000000000000000000000000000000000000b020a440947084900000000000000000000000007c207050647054904cb040e031100000000000002c102840246020901cb014d010f00d000520013,0x230003800150003826180c054000e100d056171807000150403866162002800280402c000a09854400b00028461418030000b040a04613201300612280b8061131840d01f00028c60f3d83900040000c00080183400030000000a60983000030000000000c0000,2494⟩,
  ⟨[16,16,12],0x144010600c8004a000c,0x61b018680619000000004200000,2813⟩,
  ⟨[16,16,16,12],0x5,0x40,2814⟩]
def gateData176 : Array RowGate := #[
  ⟨[17,16,16,12],0x5,0x40,2814⟩,
  ⟨[18,16,16,12],0x5,0x40,2814⟩,
  ⟨[19,16,16,12],0x5,0x40,2814⟩,
  ⟨[20,16,16,12],0x5,0x40,2814⟩,
  ⟨[17,16,12],0x10300c500870049000b,0x1878061d018700005000000,2813⟩,
  ⟨[17,17,16,12],0x5,0x40,2820⟩,
  ⟨[18,17,16,12],0x5,0x40,2820⟩,
  ⟨[19,17,16,12],0x5,0x40,2820⟩,
  ⟨[20,17,16,12],0x4,0x40,2820⟩,
  ⟨[18,16,12],0x10300c500870049000b,0x188406200187c0005000000,2813⟩,
  ⟨[18,18,16,12],0x5,0x40,2825⟩,
  ⟨[19,18,16,12],0x4,0x40,2825⟩,
  ⟨[19,16,12],0xc400860048000a,0x623018880005000000,2813⟩,
  ⟨[19,19,16,12],0x4,0x40,2828⟩,
  ⟨[20,16,12],0x8,0x0,2813⟩,
  ⟨[21,16,12],0x8,0x0,2813⟩]
def gateData177 : Array RowGate := #[
  ⟨[22,16,12],0x8,0x0,2813⟩,
  ⟨[23,16,12],0x7,0x0,2813⟩,
  ⟨[24,16,12],0x7,0x0,2813⟩,
  ⟨[25,16,12],0x7,0x0,2813⟩,
  ⟨[17,12],0x7c30705060800000000000000000000000005c2058405460488044a03cd0310000000000000000002c202860248020b018d014e00d000520012,0x1d8062e080700076058b44017000702015198b0702e000b8004c000300027080a0704c00130062b3007c062a398a4f004018a006270189800000029886250000006240c0000004380000,2494⟩,
  ⟨[17,17,12],0x10300c500870049000b,0x18c40630018bc0008000000,2836⟩,
  ⟨[17,17,17,12],0x5,0x40,2837⟩,
  ⟨[18,17,17,12],0x5,0x40,2837⟩,
  ⟨[19,17,17,12],0x4,0x40,2837⟩,
  ⟨[18,17,12],0xc400860048000a,0x18d00633098c80004000000,2836⟩,
  ⟨[18,18,17,12],0x4,0x40,2841⟩,
  ⟨[19,18,17,12],0x4,0x40,2841⟩,
  ⟨[19,17,12],0xc400860048000a,0x636018d40004000000,2836⟩,
  ⟨[19,19,17,12],0x4,0x40,2844⟩,
  ⟨[20,17,12],0x8,0x0,2836⟩,
  ⟨[21,17,12],0x8,0x0,2836⟩]
def gateData178 : Array RowGate := #[
  ⟨[22,17,12],0x7,0x0,2836⟩,
  ⟨[23,17,12],0x7,0x0,2836⟩,
  ⟨[24,17,12],0x7,0x0,2836⟩,
  ⟨[25,17,12],0x7,0x0,2836⟩,
  ⟨[18,12],0x684060600000000000000000000000005c105830545048703c9034c028f00000000000000000242020501c70189014c010e00cf00510012,0x5c003c058f030190005c2034000bc002f0003800340409c600e0003050271c19c063b2c06c063a358e4e0040002000080000c0638018dc0003000000000240000,2494⟩,
  ⟨[18,18,12],0xc400860048000a,0x63e018f40008000000,2852⟩,
  ⟨[18,18,18,12],0x4,0x40,2853⟩,
  ⟨[19,18,18,12],0x4,0x40,2853⟩,
  ⟨[19,18,12],0x8,0x0,2852⟩,
  ⟨[20,18,12],0x8,0x0,2852⟩,
  ⟨[21,18,12],0x7,0x0,2852⟩,
  ⟨[22,18,12],0x7,0x0,2852⟩,
  ⟨[23,18,12],0x7,0x0,2852⟩,
  ⟨[24,18,12],0x7,0x0,2852⟩,
  ⟨[25,18,12],0x6,0x0,2852⟩,
  ⟨[19,12],0x242020401c60188014a00cc004e0010,0x8000000000280000000180000,2494⟩]
def gateData179 : Array RowGate := #[
  ⟨[19,19,12],0x8,0x0,2863⟩,
  ⟨[20,19,12],0x7,0x0,2863⟩,
  ⟨[21,19,12],0x7,0x0,2863⟩,
  ⟨[22,19,12],0x7,0x0,2863⟩,
  ⟨[23,19,12],0x7,0x0,2863⟩,
  ⟨[24,19,12],0x6,0x0,2863⟩,
  ⟨[20,12],0x20401c60188014a010c008e0010,0x100008000200000000009000000005,2494⟩,
  ⟨[20,20,12],0x7,0x0,2870⟩,
  ⟨[21,20,12],0x7,0x0,2870⟩,
  ⟨[22,20,12],0x7,0x0,2870⟩,
  ⟨[23,20,12],0x6,0x0,2870⟩,
  ⟨[24,20,12],0x6,0x0,2870⟩,
  ⟨[21,12],0x20401c60188014a010c008e0010,0x10000800020000000000b000000008,2494⟩,
  ⟨[21,21,12],0x7,0x0,2876⟩,
  ⟨[22,21,12],0x6,0x0,2876⟩,
  ⟨[23,21,12],0x6,0x0,2876⟩]
def gateData180 : Array RowGate := #[
  ⟨[24,21,12],0x6,0x0,2876⟩,
  ⟨[22,12],0x1850147010900cb004d000f,0x8000100000300000,2494⟩,
  ⟨[22,22,12],0x6,0x0,2881⟩,
  ⟨[23,22,12],0x6,0x0,2881⟩,
  ⟨[23,12],0x1850147010900cb008d000f,0x400010000800014000000000b,2494⟩,
  ⟨[23,23,12],0x6,0x0,2884⟩,
  ⟨[24,12],0xc,0x0,2494⟩,
  ⟨[25,12],0xc,0x0,2494⟩,
  ⟨[26,12],0xb,0x0,2494⟩,
  ⟨[27,12],0xb,0x0,2494⟩,
  ⟨[28,12],0xb,0x0,2494⟩,
  ⟨[29,12],0xa,0x0,2494⟩,
  ⟨[30,12],0xa,0x0,2494⟩,
  ⟨[31,12],0xa,0x0,2494⟩,
  ⟨[13],0x1743170500000000000000000000000000000000000016c2168416461608000000000000000000000000000015c115831545150714c9148b0000000000000000000000001442140413c61388134a130c12cd000000000000000012811243120511c71189114b110d10ce1090000000000000104210040fc60f880f4a0f0d0ece0e110d530c55000000000c040bc60b880b4b0b0e0a50099208d5081606d8059a0543050504c8048b044e03d00313029501d7011900da005c001d,0x677019d81675099d00673019c80671019c0066f019b8066d019b0066b019a80669019a006670199806650199000850198c06620198406600197c0077001dc002200088065e01974065c0196c007001968001d0007c06593d961001f0195d16564807c065549951365351948065101940064f000e4002b01938e64d3c0ac064c4192d102b0192920114c0ac000d38045500c0002c200a2403500115c030000b10028b00d48045964901920064701918064500014064424014064335909200500001200500000c64158000000019901700000000063f3c0000,0⟩,
  ⟨[13,13],0xc010bc20b44000000000000000000000000000000000b020ac40a060948088b000000000000000000000841080307c6070806ca058d044f031200000000000002c202850247020a01cc018e015100d300550016,0x30000c00038000c08028000a0002c000a040b4300b00028302d1002c000a15a00a031000c40033000340011119fc704800028000d040448037299f8c00a000343011280dcb67d38028000d14044c67c419ed10040000c00030000c067a0000c06790000006781c0000004380000,2894⟩]
def gateData181 : Array RowGate := #[
  ⟨[13,13,13],0x1c201840146010900cc008e0010,0x68601a14068401a0c068201a04000000000a,2895⟩,
  ⟨[13,13,13,13],0xc500480009,0x1a0006806871c0040,2896⟩,
  ⟨[13,13,13,13,13],0x430005,0xa2000080,2897⟩,
  ⟨[13,13,13,13,13,13],0x2,0x40,2898⟩,
  ⟨[14,13,13,13,13],0x4,0x80,2897⟩,
  ⟨[15,13,13,13,13],0x4,0x80,2897⟩,
  ⟨[16,13,13,13,13],0x4,0x80,2897⟩,
  ⟨[17,13,13,13,13],0x4,0x80,2897⟩,
  ⟨[14,13,13,13],0xc400460009,0xf00024001e100040,2896⟩,
  ⟨[14,14,13,13,13],0x4,0x80,2904⟩,
  ⟨[15,14,13,13,13],0x4,0x80,2904⟩,
  ⟨[16,14,13,13,13],0x4,0x80,2904⟩,
  ⟨[17,14,13,13,13],0x3,0x40,2904⟩,
  ⟨[15,13,13,13],0x8300460009,0x4c000f000080,2896⟩,
  ⟨[15,15,13,13,13],0x4,0x80,2909⟩,
  ⟨[16,15,13,13,13],0x3,0x80,2909⟩]
def gateData182 : Array RowGate := #[
  ⟨[17,15,13,13,13],0x3,0x80,2909⟩,
  ⟨[16,13,13,13],0xc300450007,0x130001800090c0040,2896⟩,
  ⟨[16,16,13,13,13],0x3,0x40,2913⟩,
  ⟨[17,13,13,13],0x6,0x40,2896⟩,
  ⟨[18,13,13,13],0x6,0x40,2896⟩,
  ⟨[19,13,13,13],0x6,0x40,2896⟩,
  ⟨[20,13,13,13],0x6,0x40,2896⟩,
  ⟨[21,13,13,13],0x5,0x40,2896⟩,
  ⟨[22,13,13,13],0x5,0x40,2896⟩,
  ⟨[14,13,13],0x1810143010600c8008b004d000f,0x290068a0028c068901a200003000000,2895⟩,
  ⟨[14,14,13,13],0x8300460009,0x600024201a000080,2921⟩,
  ⟨[14,14,14,13,13],0x4,0x80,2922⟩,
  ⟨[15,14,14,13,13],0x4,0x80,2922⟩,
  ⟨[16,14,14,13,13],0x3,0x80,2922⟩,
  ⟨[17,14,14,13,13],0x3,0x80,2922⟩,
  ⟨[15,14,13,13],0x8300450007,0x3c001a000040,2921⟩]
def gateData183 : Array RowGate := #[
  ⟨[15,15,14,13,13],0x3,0x40,2927⟩,
  ⟨[16,15,14,13,13],0x3,0x40,2927⟩,
  ⟨[16,14,13,13],0x8200450008,0x4c000f000080,2921⟩,
  ⟨[16,16,14,13,13],0x3,0x80,2930⟩,
  ⟨[17,14,13,13],0x6,0x40,2921⟩,
  ⟨[18,14,13,13],0x6,0x40,2921⟩,
  ⟨[19,14,13,13],0x6,0x40,2921⟩,
  ⟨[20,14,13,13],0x5,0x40,2921⟩,
  ⟨[21,14,13,13],0x5,0x40,2921⟩,
  ⟨[15,13,13],0x1830145010800cb008c000e,0x1a38068d01a30068b0000c0000000002,2895⟩,
  ⟨[15,15,13,13],0x8300450007,0x3c001a000080,2937⟩,
  ⟨[15,15,15,13,13],0x3,0x40,2938⟩,
  ⟨[16,15,15,13,13],0x3,0x40,2938⟩,
  ⟨[16,15,13,13],0xc100440007,0x7000180009040080,2937⟩,
  ⟨[16,16,15,13,13],0x3,0x80,2941⟩,
  ⟨[17,15,13,13],0x6,0x40,2937⟩]
def gateData184 : Array RowGate := #[
  ⟨[18,15,13,13],0x6,0x40,2937⟩,
  ⟨[19,15,13,13],0x5,0x40,2937⟩,
  ⟨[20,15,13,13],0x5,0x40,2937⟩,
  ⟨[21,15,13,13],0x5,0x40,2937⟩,
  ⟨[16,13,13],0x142010400c60088004a000c,0x69101a40068f0000c0005000000,2895⟩,
  ⟨[16,16,13,13],0x6,0x40,2948⟩,
  ⟨[17,16,13,13],0x6,0x40,2948⟩,
  ⟨[18,16,13,13],0x5,0x40,2948⟩,
  ⟨[19,16,13,13],0x5,0x40,2948⟩,
  ⟨[20,16,13,13],0x5,0x40,2948⟩,
  ⟨[21,16,13,13],0x5,0x40,2948⟩,
  ⟨[17,13,13],0x10400c60088004a000c,0x1a50069301a480005000000,2895⟩,
  ⟨[17,17,13,13],0x5,0x40,2955⟩,
  ⟨[18,17,13,13],0x5,0x40,2955⟩,
  ⟨[19,17,13,13],0x5,0x40,2955⟩,
  ⟨[20,17,13,13],0x5,0x40,2955⟩]
def gateData185 : Array RowGate := #[
  ⟨[18,13,13],0x10400c60088004a000c,0x1a5c069601a540008000000,2895⟩,
  ⟨[18,18,13,13],0x5,0x40,2960⟩,
  ⟨[19,18,13,13],0x5,0x40,2960⟩,
  ⟨[20,18,13,13],0x5,0x40,2960⟩,
  ⟨[19,13,13],0x10300c500870049000b,0x29406980000c0005000000,2895⟩,
  ⟨[19,19,13,13],0x5,0x40,2964⟩,
  ⟨[20,19,13,13],0x4,0x40,2964⟩,
  ⟨[20,13,13],0x9,0x0,2895⟩,
  ⟨[21,13,13],0x9,0x0,2895⟩,
  ⟨[22,13,13],0x8,0x0,2895⟩,
  ⟨[23,13,13],0x8,0x0,2895⟩,
  ⟨[24,13,13],0x8,0x0,2895⟩,
  ⟨[25,13,13],0x7,0x0,2895⟩,
  ⟨[26,13,13],0x7,0x0,2895⟩,
  ⟨[14,13],0xa82000000000000000000000000000000000a410a030945088707ca000000000000000000000000078207450687060a058c044e031100000000000002c102840246020901cb014e011000d200540015,0x54000b0002c000c0002c10280c030000b0c0a0400c0002c56a224034002c00028000d080c4606201a84906201a80b00b00028100d200c4969f3402c000a0c034a69e3da7500040000c00030000c069c00000069b11a680699000000000440000,2894⟩,
  ⟨[14,14,13],0x1c20185014800ca008c000f,0x6a601a9406a40000006a31000c000000000c,2974⟩]
def gateData186 : Array RowGate := #[
  ⟨[14,14,14,13],0x8300450008,0x600184101a000080,2975⟩,
  ⟨[14,14,14,14,13],0x4,0x80,2976⟩,
  ⟨[15,14,14,14,13],0x3,0x40,2976⟩,
  ⟨[16,14,14,14,13],0x3,0x40,2976⟩,
  ⟨[15,14,14,13],0x8200450008,0x18001a000080,2975⟩,
  ⟨[15,15,14,14,13],0x3,0x80,2980⟩,
  ⟨[16,15,14,14,13],0x3,0x80,2980⟩,
  ⟨[16,14,14,13],0xc100440007,0x7000180009040080,2975⟩,
  ⟨[16,16,14,14,13],0x3,0x80,2983⟩,
  ⟨[17,14,14,13],0x6,0x40,2975⟩,
  ⟨[18,14,14,13],0x6,0x80,2975⟩,
  ⟨[19,14,14,13],0x5,0x40,2975⟩,
  ⟨[20,14,14,13],0x5,0x40,2975⟩,
  ⟨[21,14,14,13],0x5,0x40,2975⟩,
  ⟨[15,14,13],0x1820145010700c9008b000d,0x1aa806a901aa006a7000200000000001,2974⟩,
  ⟨[15,15,14,13],0x8100440007,0x180009000080,2990⟩]
def gateData187 : Array RowGate := #[
  ⟨[15,15,15,14,13],0x3,0x80,2991⟩,
  ⟨[16,15,15,14,13],0x3,0x80,2991⟩,
  ⟨[16,15,14,13],0x6,0x40,2990⟩,
  ⟨[17,15,14,13],0x6,0x40,2990⟩,
  ⟨[18,15,14,13],0x5,0x40,2990⟩,
  ⟨[19,15,14,13],0x5,0x40,2990⟩,
  ⟨[20,15,14,13],0x5,0x40,2990⟩,
  ⟨[21,15,14,13],0x5,0x40,2990⟩,
  ⟨[16,14,13],0x18401460108008a000d,0x1ab406ac01aac0005000109000000003,2974⟩,
  ⟨[16,16,14,13],0x6,0x80,3000⟩,
  ⟨[17,16,14,13],0x5,0x40,3000⟩,
  ⟨[18,16,14,13],0x5,0x40,3000⟩,
  ⟨[19,16,14,13],0x5,0x40,3000⟩,
  ⟨[20,16,14,13],0x5,0x40,3000⟩,
  ⟨[17,14,13],0x144010600c8008a000c,0x6b001abc06ae000200000000006,2974⟩,
  ⟨[17,17,14,13],0x5,0x40,3006⟩]
def gateData188 : Array RowGate := #[
  ⟨[18,17,14,13],0x5,0x40,3006⟩,
  ⟨[19,17,14,13],0x5,0x40,3006⟩,
  ⟨[20,17,14,13],0x5,0x40,3006⟩,
  ⟨[18,14,13],0x10300c500870049000b,0x1acc06b201ac40005000000,2974⟩,
  ⟨[18,18,14,13],0x5,0x40,3011⟩,
  ⟨[19,18,14,13],0x5,0x40,3011⟩,
  ⟨[20,18,14,13],0x4,0x40,3011⟩,
  ⟨[19,14,13],0xc400860048000a,0x6b40000c0005000000,2974⟩,
  ⟨[19,19,14,13],0x4,0x40,3015⟩,
  ⟨[20,14,13],0x9,0x0,2974⟩,
  ⟨[21,14,13],0x8,0x0,2974⟩,
  ⟨[22,14,13],0x8,0x0,2974⟩,
  ⟨[23,14,13],0x8,0x0,2974⟩,
  ⟨[24,14,13],0x7,0x0,2974⟩,
  ⟨[25,14,13],0x7,0x0,2974⟩,
  ⟨[26,14,13],0x7,0x0,2974⟩]
def gateData189 : Array RowGate := #[
  ⟨[15,13],0xa810000000000000000000000000000000000000a42098408c6080900000000000000000000000007c1074406c605c9054b04cd039000000000000000000343030602c9028b024d018f011200930014,0x5c000c00038000c0409c300e00030302710038000c15afc800a00028002d0c028002d1002c000a080b456be2010c06bd2810c06bc30030000b08028800d39aecf00401ae806b901ae006b700000000415ad8c00001ad4e00000010e000000001,2894⟩,
  ⟨[15,15,13],0x144010600c9008a000d,0x6c201b0406c0000200000000007,3024⟩,
  ⟨[15,15,15,13],0xc100440007,0x600024001e0c0080,3025⟩,
  ⟨[15,15,15,15,13],0x3,0x80,3026⟩,
  ⟨[16,15,15,13],0x6,0x80,3025⟩,
  ⟨[17,15,15,13],0x5,0x40,3025⟩,
  ⟨[18,15,15,13],0x5,0x40,3025⟩,
  ⟨[19,15,15,13],0x5,0x40,3025⟩,
  ⟨[20,15,15,13],0x5,0x40,3025⟩,
  ⟨[16,15,13],0x144010600c8008a000c,0x6c501b1006c30000c0000000002,3024⟩,
  ⟨[16,16,15,13],0x5,0x40,3033⟩,
  ⟨[17,16,15,13],0x5,0x40,3033⟩,
  ⟨[18,16,15,13],0x5,0x40,3033⟩,
  ⟨[19,16,15,13],0x5,0x40,3033⟩,
  ⟨[20,16,15,13],0x5,0x40,3033⟩,
  ⟨[17,15,13],0x143010500c70089000b,0x6c801b1c06c6000200000000005,3024⟩]
def gateData190 : Array RowGate := #[
  ⟨[17,17,15,13],0x5,0x40,3039⟩,
  ⟨[18,17,15,13],0x5,0x40,3039⟩,
  ⟨[19,17,15,13],0x5,0x40,3039⟩,
  ⟨[20,17,15,13],0x4,0x40,3039⟩,
  ⟨[18,15,13],0x143010500c70089000b,0x6cb01b2806c9000200000000007,3024⟩,
  ⟨[18,18,15,13],0x5,0x40,3044⟩,
  ⟨[19,18,15,13],0x4,0x40,3044⟩,
  ⟨[19,15,13],0xc400860048000a,0x6cd01b300008000000,3024⟩,
  ⟨[19,19,15,13],0x4,0x40,3047⟩,
  ⟨[20,15,13],0x8,0x0,3024⟩,
  ⟨[21,15,13],0x8,0x0,3024⟩,
  ⟨[22,15,13],0x8,0x0,3024⟩,
  ⟨[23,15,13],0x7,0x0,3024⟩,
  ⟨[24,15,13],0x7,0x0,3024⟩,
  ⟨[25,15,13],0x7,0x0,3024⟩,
  ⟨[16,13],0x841080307450688000000000000000000000000064105c30545050804ca044d0310000000000000000002c202850248020a01cd014f00d000520012,0xe0019c001500038303410054000e15b50700a0002c000a0402c000a0c10c00430010c06d330030000b18028b6d239b44f0040000c000301b4006cf0000006ce1000c00043c00000003c0000,2894⟩]
def gateData191 : Array RowGate := #[
  ⟨[16,16,13],0x10300c500870049000b,0x1b5c06d601b540005000000,3055⟩,
  ⟨[16,16,16,13],0x5,0x40,3056⟩,
  ⟨[17,16,16,13],0x5,0x40,3056⟩,
  ⟨[18,16,16,13],0x5,0x40,3056⟩,
  ⟨[19,16,16,13],0x5,0x40,3056⟩,
  ⟨[20,16,16,13],0x4,0x40,3056⟩,
  ⟨[17,16,13],0x10300c500870049000b,0x1b6806d901b600008000000,3055⟩,
  ⟨[17,17,16,13],0x5,0x40,3062⟩,
  ⟨[18,17,16,13],0x5,0x40,3062⟩,
  ⟨[19,17,16,13],0x4,0x40,3062⟩,
  ⟨[18,16,13],0xc400860048000a,0x6dc01b6c0005000000,3055⟩,
  ⟨[18,18,16,13],0x4,0x40,3066⟩,
  ⟨[19,18,16,13],0x4,0x40,3066⟩,
  ⟨[19,16,13],0xc400860048000a,0x6de01b740005000000,3055⟩,
  ⟨[19,19,16,13],0x4,0x40,3069⟩,
  ⟨[20,16,13],0x8,0x0,3055⟩]
def gateData192 : Array RowGate := #[
  ⟨[21,16,13],0x8,0x0,3055⟩,
  ⟨[22,16,13],0x7,0x0,3055⟩,
  ⟨[23,16,13],0x7,0x0,3055⟩,
  ⟨[24,16,13],0x7,0x0,3055⟩,
  ⟨[25,16,13],0x7,0x0,3055⟩,
  ⟨[17,13],0x6c40606000000000000000000000000000005c20544048703c9034c028f00000000000000000242020401c70189014b010e00cf00510012,0x1d806e50c05c001c04054500b00030000b040300027040a0600c0002c50281c13006e42c07c06e335b88e00400010000301b84000301b8006df000000004340000,2894⟩,
  ⟨[17,17,13],0xc400860048000b,0x6e701b980008000000,3077⟩,
  ⟨[17,17,17,13],0x5,0x80,3078⟩,
  ⟨[18,17,17,13],0x4,0x40,3078⟩,
  ⟨[19,17,17,13],0x4,0x40,3078⟩,
  ⟨[18,17,13],0xc400860048000a,0x6e901ba00008000000,3077⟩,
  ⟨[18,18,17,13],0x4,0x40,3082⟩,
  ⟨[19,18,17,13],0x4,0x40,3082⟩,
  ⟨[19,17,13],0x8,0x0,3077⟩,
  ⟨[20,17,13],0x8,0x0,3077⟩,
  ⟨[21,17,13],0x7,0x0,3077⟩]
def gateData193 : Array RowGate := #[
  ⟨[22,17,13],0x7,0x0,3077⟩,
  ⟨[23,17,13],0x7,0x0,3077⟩,
  ⟨[24,17,13],0x7,0x0,3077⟩,
  ⟨[25,17,13],0x6,0x0,3077⟩,
  ⟨[18,13],0x7c30705000000000000000000000000000006c2064405c604c9038b02ce000000000000000002820244020701c9018b014e010f00510012,0xf006f308064001705bc8402f0003006f10c0d0002714038000c1009c66f020054000e0403060271dbbca01b01bb8c6ed3400c00040000c06ec0000c06eb01ba800000000030043c0000,2894⟩,
  ⟨[18,18,13],0xc400860048000a,0x6f501bd00003000000,3092⟩,
  ⟨[18,18,18,13],0x4,0x40,3093⟩,
  ⟨[19,18,13],0x8,0x0,3092⟩,
  ⟨[20,18,13],0x7,0x0,3092⟩,
  ⟨[21,18,13],0x7,0x0,3092⟩,
  ⟨[22,18,13],0x7,0x0,3092⟩,
  ⟨[23,18,13],0x7,0x0,3092⟩,
  ⟨[24,18,13],0x6,0x0,3092⟩,
  ⟨[19,13],0x20401c60188014a00cc004e0010,0x100008000000000240000000140000,2894⟩,
  ⟨[19,19,13],0x7,0x0,3101⟩,
  ⟨[20,19,13],0x7,0x0,3101⟩]
def gateData194 : Array RowGate := #[
  ⟨[21,19,13],0x7,0x0,3101⟩,
  ⟨[22,19,13],0x7,0x0,3101⟩,
  ⟨[23,19,13],0x6,0x0,3101⟩,
  ⟨[24,19,13],0x6,0x0,3101⟩,
  ⟨[20,13],0x20401c60188014a00cc004e0010,0x1000030001000002c0000000200000,2894⟩,
  ⟨[20,20,13],0x7,0x0,3108⟩,
  ⟨[21,20,13],0x7,0x0,3108⟩,
  ⟨[22,20,13],0x6,0x0,3108⟩,
  ⟨[23,20,13],0x6,0x0,3108⟩,
  ⟨[24,20,13],0x6,0x0,3108⟩,
  ⟨[21,13],0x1850147010900cb004d000f,0x4000100004000000000280000,2894⟩,
  ⟨[21,21,13],0x6,0x0,3114⟩,
  ⟨[22,21,13],0x6,0x0,3114⟩,
  ⟨[23,21,13],0x6,0x0,3114⟩,
  ⟨[22,13],0x1850147010900cb004d000f,0x40001000080000000002c0000,2894⟩,
  ⟨[22,22,13],0x6,0x0,3118⟩]
def gateData195 : Array RowGate := #[
  ⟨[23,22,13],0x6,0x0,3118⟩,
  ⟨[23,13],0x144010600c8008a004c000e,0x100004000000004000000,2894⟩,
  ⟨[23,23,13],0x6,0x0,3121⟩,
  ⟨[24,13],0xc,0x0,2894⟩,
  ⟨[25,13],0xb,0x0,2894⟩,
  ⟨[26,13],0xb,0x0,2894⟩,
  ⟨[27,13],0xb,0x0,2894⟩,
  ⟨[28,13],0xa,0x0,2894⟩,
  ⟨[29,13],0xa,0x0,2894⟩,
  ⟨[30,13],0xa,0x0,2894⟩,
  ⟨[14],0x16c40000000000000000000000000000000000000000160315c5158700000000000000000000000000000000150214c414861448140a00000000000000000000000013c113831345130712c9128b124c00000000000000000000120211c411861148110a10cc108d104f00000000000010010fc30f850f470f090ecb0e4d0dcf0d510c93000000000c420c040bc60b890b4d0acf0a11091408550797061a05c205840547050a04cd044f03d20354029601d8011a009b001d,0x1ccc073205cc427300dcbc072e05cb4272c01cac072a01ca4172801c9c072601c94072401c8c072201c84072001c7c071e01c74071c01c6c071a01c6400750029c004201c60071701c58071501c5000830020c07133006c07123806c071140088071045c3d270e01c34070c00174070b000ac070a3807407093dc21001d01c1d170649c15301d01c11200d4c07c000a38035500e00030300b28029000d5dc0d970201c04070001bfc06fe0001406fd2401406fc3c01406fb34014000041be9400500000b6f954000000015be1900001bdd500001bd94,0⟩,
  ⟨[14,14],0xac10000000000000000000000000000000000000a820a04094608c80000000000000000000000000881084307860649050b040d039000000000000000000342030502c8028a020d01cf015200940016,0x150002c000b000a0200c0002c20280c030000b10034000d00028000d05d00500a00034303119cfc773e20028000d140c4773d25cf0a00a00034773b2dce8c02b01ce4f0080000c073801cdc000001cd8573500000073408000000020011100000000a,3130⟩,
  ⟨[14,14,14],0x1810144010700ca008c000d,0x1d14074401d0c074201d040000000004,3131⟩,
  ⟨[14,14,14,14],0x8300450007,0x68001a000080,3132⟩,
  ⟨[14,14,14,14,14],0x3,0x40,3133⟩,
  ⟨[15,14,14,14,14],0x3,0x40,3133⟩]
def gateData196 : Array RowGate := #[
  ⟨[16,14,14,14,14],0x3,0x40,3133⟩,
  ⟨[15,14,14,14],0x8100440007,0x18001a000080,3132⟩,
  ⟨[15,15,14,14,14],0x3,0x80,3137⟩,
  ⟨[16,15,14,14,14],0x3,0x80,3137⟩,
  ⟨[16,14,14,14],0x6,0x80,3132⟩,
  ⟨[17,14,14,14],0x6,0x80,3132⟩,
  ⟨[18,14,14,14],0x5,0x40,3132⟩,
  ⟨[19,14,14,14],0x5,0x40,3132⟩,
  ⟨[20,14,14,14],0x5,0x40,3132⟩,
  ⟨[21,14,14,14],0x5,0x40,3132⟩,
  ⟨[15,14,14],0x10400c60089004a000d,0x1d20074701d180008000140,3131⟩,
  ⟨[15,15,14,14],0xc100440007,0x600024001e0c0080,3146⟩,
  ⟨[15,15,15,14,14],0x3,0x80,3147⟩,
  ⟨[16,15,14,14],0x6,0x80,3146⟩,
  ⟨[17,15,14,14],0x5,0x40,3146⟩,
  ⟨[18,15,14,14],0x5,0x40,3146⟩]
def gateData197 : Array RowGate := #[
  ⟨[19,15,14,14],0x5,0x40,3146⟩,
  ⟨[20,15,14,14],0x5,0x40,3146⟩,
  ⟨[16,14,14],0x143010500c70089000c,0x74b01d280749000140000000009,3131⟩,
  ⟨[16,16,14,14],0x5,0x40,3154⟩,
  ⟨[17,16,14,14],0x5,0x40,3154⟩,
  ⟨[18,16,14,14],0x5,0x40,3154⟩,
  ⟨[19,16,14,14],0x5,0x40,3154⟩,
  ⟨[20,16,14,14],0x5,0x80,3154⟩,
  ⟨[17,14,14],0x10300c500870049000b,0x1d38074d01d300008000140,3131⟩,
  ⟨[17,17,14,14],0x5,0x40,3160⟩,
  ⟨[18,17,14,14],0x5,0x40,3160⟩,
  ⟨[19,17,14,14],0x5,0x40,3160⟩,
  ⟨[20,17,14,14],0x4,0x40,3160⟩,
  ⟨[18,14,14],0xc400860049000c,0x75001d3c0008000140,3131⟩,
  ⟨[18,18,14,14],0x5,0x80,3165⟩,
  ⟨[19,18,14,14],0x4,0x40,3165⟩]
def gateData198 : Array RowGate := #[
  ⟨[19,14,14],0xc400860048000a,0x75201d440008000000,3131⟩,
  ⟨[19,19,14,14],0x4,0x40,3168⟩,
  ⟨[20,14,14],0x8,0x0,3131⟩,
  ⟨[21,14,14],0x8,0x0,3131⟩,
  ⟨[22,14,14],0x8,0x0,3131⟩,
  ⟨[23,14,14],0x7,0x0,3131⟩,
  ⟨[24,14,14],0x7,0x0,3131⟩,
  ⟨[25,14,14],0x7,0x0,3131⟩,
  ⟨[15,14],0x903084507c70000000000000000000000000000074306c50588044a034c02cf000000000000000002820245020701ca018c014f00d100930015,0xc0009c200e0003020270c038000c10028002d08028075f1002c000a040b4475e19d74700b00028302d15d70875b2402c000a15d68a7592c07407583802000030000c075701d5807550000007542dd4c000000000e,3130⟩,
  ⟨[15,15,14],0x10300c50089004b000d,0x1d8c076201d840760000140,3176⟩,
  ⟨[15,15,15,14],0x8100440007,0x18001a000080,3177⟩,
  ⟨[15,15,15,15,14],0x3,0x80,3178⟩,
  ⟨[16,15,15,14],0x5,0x40,3177⟩,
  ⟨[17,15,15,14],0x5,0x40,3177⟩,
  ⟨[18,15,15,14],0x5,0x40,3177⟩,
  ⟨[19,15,15,14],0x5,0x40,3177⟩]
def gateData199 : Array RowGate := #[
  ⟨[20,15,15,14],0x5,0x80,3177⟩,
  ⟨[16,15,14],0x10300c500870049000b,0x1d98076501d900008000000,3176⟩,
  ⟨[16,16,15,14],0x5,0x40,3185⟩,
  ⟨[17,16,15,14],0x5,0x40,3185⟩,
  ⟨[18,16,15,14],0x5,0x40,3185⟩,
  ⟨[19,16,15,14],0x5,0x40,3185⟩,
  ⟨[20,16,15,14],0x4,0x40,3185⟩,
  ⟨[17,15,14],0x10400c60089000c,0x1da007670000c000000000a,3176⟩,
  ⟨[17,17,15,14],0x5,0x80,3191⟩,
  ⟨[18,17,15,14],0x5,0x80,3191⟩,
  ⟨[19,17,15,14],0x4,0x40,3191⟩,
  ⟨[18,15,14],0xc400860048000a,0x76a01da40008000000,3176⟩,
  ⟨[18,18,15,14],0x4,0x40,3195⟩,
  ⟨[19,18,15,14],0x4,0x40,3195⟩,
  ⟨[19,15,14],0xc400860048000a,0x76c01dac0003000000,3176⟩,
  ⟨[19,19,15,14],0x4,0x40,3198⟩]
def gateData200 : Array RowGate := #[
  ⟨[20,15,14],0x8,0x0,3176⟩,
  ⟨[21,15,14],0x8,0x0,3176⟩,
  ⟨[22,15,14],0x7,0x0,3176⟩,
  ⟨[23,15,14],0x7,0x0,3176⟩,
  ⟨[24,15,14],0x7,0x0,3176⟩,
  ⟨[25,15,14],0x7,0x0,3176⟩,
  ⟨[16,14],0x801074406c60000000000000000000000000000068206040587050903cc034f0000000000000000030102c402870249020b018e010f00910014,0x3800150003820340c054000e10028000b00028204301dd4604301dd0800c0002c300a21dcca7722c074077138010000301dc0076f01db8000001db4400300010e00000010900000000a,3130⟩,
  ⟨[16,16,14],0xc400860049000c,0x77701dd80008000140,3206⟩,
  ⟨[16,16,16,14],0x5,0x80,3207⟩,
  ⟨[17,16,16,14],0x5,0x80,3207⟩,
  ⟨[18,16,16,14],0x5,0x80,3207⟩,
  ⟨[19,16,16,14],0x4,0x40,3207⟩,
  ⟨[17,16,14],0x10400c60088000b,0x1de40778000200000000009,3206⟩,
  ⟨[17,17,16,14],0x5,0x80,3212⟩,
  ⟨[18,17,16,14],0x4,0x40,3212⟩,
  ⟨[19,17,16,14],0x4,0x40,3212⟩]
def gateData201 : Array RowGate := #[
  ⟨[18,16,14],0xc400860048000a,0x77b01de80008000140,3206⟩,
  ⟨[18,18,16,14],0x4,0x40,3216⟩,
  ⟨[19,18,16,14],0x4,0x40,3216⟩,
  ⟨[19,16,14],0x8,0x0,3206⟩,
  ⟨[20,16,14],0x8,0x0,3206⟩,
  ⟨[21,16,14],0x7,0x0,3206⟩,
  ⟨[22,16,14],0x7,0x0,3206⟩,
  ⟨[23,16,14],0x7,0x0,3206⟩,
  ⟨[24,16,14],0x7,0x0,3206⟩,
  ⟨[25,16,14],0x6,0x0,3206⟩,
  ⟨[17,14],0x6c206450000000000000000000000000000060105c305460448030b028e00000000000000000241020301c60188014b010d00cf00910013,0x760007000151002c000b0009c078414030000b100a067831c038000c0402c678225e04a01f01e00d0040002000030000c077f01df8077d01df0000000000d,3130⟩,
  ⟨[17,17,14],0xc400860048000a,0x1e1c07860de140003000000,3226⟩,
  ⟨[17,17,17,14],0x4,0x40,3227⟩,
  ⟨[18,17,17,14],0x4,0x40,3227⟩,
  ⟨[19,17,17,14],0x4,0x40,3227⟩,
  ⟨[18,17,14],0xc100850047000a,0xa801e200008000140,3226⟩]
def gateData202 : Array RowGate := #[
  ⟨[18,18,17,14],0x4,0x80,3231⟩,
  ⟨[19,17,14],0x8,0x0,3226⟩,
  ⟨[20,17,14],0x7,0x0,3226⟩,
  ⟨[21,17,14],0x7,0x0,3226⟩,
  ⟨[22,17,14],0x7,0x0,3226⟩,
  ⟨[23,17,14],0x7,0x0,3226⟩,
  ⟨[24,17,14],0x6,0x0,3226⟩,
  ⟨[18,14],0x6420000000000000000000000000000000005c305450408030a028d000000000000000000000242020501c8018a014d010e00900012,0x17000300792080d0002710038000c0c09c579119e40700e00030578f21e38901b01e34c0040000c078c01e2c078a01e24000000010e000000009,3130⟩,
  ⟨[18,18,14],0xc3008500470009,0x79401e4c0003000140,3239⟩,
  ⟨[18,18,18,14],0x4,0x40,3240⟩,
  ⟨[19,18,14],0x7,0x0,3239⟩,
  ⟨[20,18,14],0x7,0x0,3239⟩,
  ⟨[21,18,14],0x7,0x0,3239⟩,
  ⟨[22,18,14],0x7,0x0,3239⟩,
  ⟨[23,18,14],0x6,0x0,3239⟩,
  ⟨[24,18,14],0x6,0x0,3239⟩]
def gateData203 : Array RowGate := #[
  ⟨[19,14],0x1840146010800ca008c004e0010,0x2000030000c0004000100004000000,3130⟩,
  ⟨[19,19,14],0x7,0x0,3248⟩,
  ⟨[20,19,14],0x7,0x0,3248⟩,
  ⟨[21,19,14],0x7,0x0,3248⟩,
  ⟨[22,19,14],0x6,0x0,3248⟩,
  ⟨[23,19,14],0x6,0x0,3248⟩,
  ⟨[24,19,14],0x6,0x0,3248⟩,
  ⟨[20,14],0x1830145010700c9008b004d000f,0x100004000000000000000,3130⟩,
  ⟨[20,20,14],0x7,0x0,3255⟩,
  ⟨[21,20,14],0x6,0x0,3255⟩,
  ⟨[22,20,14],0x6,0x0,3255⟩,
  ⟨[23,20,14],0x6,0x0,3255⟩,
  ⟨[21,14],0x145010700c9008b004d000f,0x30000c0004000100004000000,3130⟩,
  ⟨[21,21,14],0x6,0x0,3260⟩,
  ⟨[22,21,14],0x6,0x0,3260⟩,
  ⟨[23,21,14],0x6,0x0,3260⟩]
def gateData204 : Array RowGate := #[
  ⟨[22,14],0x144010600c8008a004c000e,0x100004000000000000000,3130⟩,
  ⟨[22,22,14],0x6,0x0,3264⟩,
  ⟨[23,22,14],0x6,0x0,3264⟩,
  ⟨[23,14],0xc,0x0,3130⟩,
  ⟨[24,14],0xb,0x0,3130⟩,
  ⟨[25,14],0xb,0x0,3130⟩,
  ⟨[26,14],0xb,0x0,3130⟩,
  ⟨[27,14],0xa,0x0,3130⟩,
  ⟨[28,14],0xa,0x0,3130⟩,
  ⟨[29,14],0xa,0x0,3130⟩,
  ⟨[30,14],0x9,0x0,3130⟩,
  ⟨[15],0x14431305000000000000000000000000000000000000128211c411861148000000000000000000000000000011011083104510070fc90f8b0000000000000000000000000f420f040ec60e880e4a0e0c0dce00000000000000000d810d430d060cc80c8a0c4b0c0d0bcf0b51000000000b010ac30a850a480a0b09cd091008520754069605990541050304c60489044c040e03910313025501d70159009b001d,0xab002a810a9082b400ac042ac20aa0c2a447c001efc104f0021810660def807bd01ef007bb01ee827b901ee007b701ed807b501ed007b301ec807b1001a8006a0015007b001ebc07ae001dc007700088003b000ec07ad41eb007ab01ea807a901ea0001d0007c07a739e98f01f01e9507a44407c07a345e8927a14c06c07a048029301b0002cf00a55e7d879e01e74079c01e6c079a00014000501e64c00501e61000001e5c60005001400003c000000028000000015e59800001e557,0⟩,
  ⟨[15,15],0x7c3074500000000000000000000000000000701068305c604c8038b034e0000000000000000030102c402860248020b018d011000930015,0x38000c04038000c0c0a0000a000b4200a000b437c91402c000a080b447c81c02c000a100b457c725f18a02b0001000030000c07c501f10000001f0c300001f08800001f04b00000000d,3275⟩,
  ⟨[15,15,15],0x10200c40087004b000d,0x1f3007cb01f2800ae000140,3276⟩,
  ⟨[15,15,15,15],0x440007,0x6b000080,3277⟩,
  ⟨[15,15,15,15,15],0x3,0xc80,3278⟩]
def gateData205 : Array RowGate := #[
  ⟨[16,15,15,15],0x5,0x80,3277⟩,
  ⟨[17,15,15,15],0x5,0x80,3277⟩,
  ⟨[18,15,15,15],0x5,0x80,3277⟩,
  ⟨[19,15,15,15],0x5,0x80,3277⟩,
  ⟨[20,15,15,15],0x4,0x80,3277⟩,
  ⟨[16,15,15],0xc400860049000c,0x7ce01f340003000140,3276⟩,
  ⟨[16,16,15,15],0x5,0x80,3285⟩,
  ⟨[17,16,15,15],0x5,0x80,3285⟩,
  ⟨[18,16,15,15],0x5,0x80,3285⟩,
  ⟨[19,16,15,15],0x4,0x40,3285⟩,
  ⟨[17,15,15],0x10200c50088000b,0x1f4007cf0000c0000000009,3276⟩,
  ⟨[17,17,15,15],0x5,0x80,3290⟩,
  ⟨[18,17,15,15],0x4,0x80,3290⟩,
  ⟨[19,17,15,15],0x4,0x80,3290⟩,
  ⟨[18,15,15],0xc100850047000a,0x7d201f440008000140,3276⟩,
  ⟨[18,18,15,15],0x4,0x80,3294⟩]
def gateData206 : Array RowGate := #[
  ⟨[19,18,15,15],0x4,0x80,3294⟩,
  ⟨[19,15,15],0x8,0x0,3276⟩,
  ⟨[20,15,15],0x8,0x0,3276⟩,
  ⟨[21,15,15],0x7,0x0,3276⟩,
  ⟨[22,15,15],0x7,0x0,3276⟩,
  ⟨[23,15,15],0x7,0x0,3276⟩,
  ⟨[24,15,15],0x7,0x0,3276⟩,
  ⟨[25,15,15],0x6,0x0,3276⟩,
  ⟨[16,15],0x802078400000000000000000000000000000741068305c504c8034b02ce0000000000000000000002830246020801ca014d010f00900013,0x150003810150003830280002c000a042bc200b0002837dd1002c000a15f7067db1c030000b08028702d21f6897d92807407d83400c07d701f5807d50000007d419f4c0000000108000000009,3275⟩,
  ⟨[16,16,15],0xc400860048000b,0x7df01f780008000140,3304⟩,
  ⟨[16,16,16,15],0x5,0x80,3305⟩,
  ⟨[17,16,16,15],0x5,0x80,3305⟩,
  ⟨[18,16,16,15],0x4,0x40,3305⟩,
  ⟨[19,16,16,15],0x4,0x40,3305⟩,
  ⟨[17,16,15],0x10300c50087000a,0x1f8407e0000140000000008,3304⟩,
  ⟨[17,17,16,15],0x4,0x40,3310⟩]
def gateData207 : Array RowGate := #[
  ⟨[18,17,16,15],0x4,0x80,3310⟩,
  ⟨[19,17,16,15],0x4,0x80,3310⟩,
  ⟨[18,16,15],0xc100850047000a,0xa801f880008000140,3304⟩,
  ⟨[18,18,16,15],0x4,0x80,3314⟩,
  ⟨[19,16,15],0x8,0x0,3304⟩,
  ⟨[20,16,15],0x7,0x0,3304⟩,
  ⟨[21,16,15],0x7,0x0,3304⟩,
  ⟨[22,16,15],0x7,0x0,3304⟩,
  ⟨[23,16,15],0x7,0x0,3304⟩,
  ⟨[24,16,15],0x6,0x0,3304⟩,
  ⟨[17,15],0x5c20504040702ca024d00000000000000000000020301c501870149010c00cf00900012,0x2c07ec04030000b05fac300c0002c302815fa8600c0002c502819fa487e82407c07e73000c000301f9807e501f9007e300020000000000c,3275⟩,
  ⟨[17,17,15],0x10100c50087000a,0x2c007ed000200000000007,3322⟩,
  ⟨[17,17,17,15],0x4,0x80,3323⟩,
  ⟨[18,17,17,15],0x4,0x80,3323⟩,
  ⟨[18,17,15],0x10100c50087000a,0x1fbc07ee0000c0005000009,3322⟩,
  ⟨[18,18,17,15],0x4,0x80,3326⟩]
def gateData208 : Array RowGate := #[
  ⟨[19,17,15],0x7,0x0,3322⟩,
  ⟨[20,17,15],0x7,0x0,3322⟩,
  ⟨[21,17,15],0x7,0x0,3322⟩,
  ⟨[22,17,15],0x7,0x0,3322⟩,
  ⟨[23,17,15],0x6,0x0,3322⟩,
  ⟨[24,17,15],0x6,0x0,3322⟩,
  ⟨[18,15],0x5810503040602c9024c00000000000000000000020201c401860149010b00cd00500013,0x1fec000c01fe8200e00030202711fe4500e00030402715fe077f72006c07f62c010000301fd407f401fcc07f20000007f109fc00,3275⟩,
  ⟨[18,18,15],0xc100840047000a,0xb101ff407fc000140,3334⟩,
  ⟨[18,18,18,15],0x4,0x80,3335⟩,
  ⟨[19,18,15],0x7,0x0,3334⟩,
  ⟨[20,18,15],0x7,0x0,3334⟩,
  ⟨[21,18,15],0x7,0x0,3334⟩,
  ⟨[22,18,15],0x6,0x0,3334⟩,
  ⟨[23,18,15],0x6,0x0,3334⟩,
  ⟨[24,18,15],0x6,0x0,3334⟩,
  ⟨[19,15],0x1830145010700c9008b004d000f,0x1000030000c0004000100004000000,3275⟩]
def gateData209 : Array RowGate := #[
  ⟨[19,19,15],0x7,0x0,3343⟩,
  ⟨[20,19,15],0x7,0x0,3343⟩,
  ⟨[21,19,15],0x6,0x0,3343⟩,
  ⟨[22,19,15],0x6,0x0,3343⟩,
  ⟨[23,19,15],0x6,0x0,3343⟩,
  ⟨[20,15],0x145010700c9008b004d000f,0x8010200007ff01ff80004000000,3275⟩,
  ⟨[20,20,15],0x6,0x0,3349⟩,
  ⟨[21,20,15],0x6,0x0,3349⟩,
  ⟨[22,20,15],0x6,0x0,3349⟩,
  ⟨[23,20,15],0x6,0x0,3349⟩,
  ⟨[21,15],0x144010600c8008a004c000e,0x30000c0004000100004000000,3275⟩,
  ⟨[21,21,15],0x6,0x0,3354⟩,
  ⟨[22,21,15],0x6,0x0,3354⟩,
  ⟨[23,21,15],0x6,0x0,3354⟩,
  ⟨[22,15],0x144010600c8008a004c000e,0x8040200c0802000100004000000,3275⟩,
  ⟨[22,22,15],0x6,0x0,3358⟩]
def gateData210 : Array RowGate := #[
  ⟨[23,15],0xb,0x0,3275⟩,
  ⟨[24,15],0xb,0x0,3275⟩,
  ⟨[25,15],0xb,0x0,3275⟩,
  ⟨[26,15],0xa,0x0,3275⟩,
  ⟨[27,15],0xa,0x0,3275⟩,
  ⟨[28,15],0xa,0x0,3275⟩,
  ⟨[29,15],0x9,0x0,3275⟩,
  ⟨[30,15],0x9,0x0,3275⟩,
  ⟨[16],0x128311450000000000000000000000000000000000000000108410461007000000000000000000000000000000000f820f450f070ec80e8a0000000000000000000000000e410dc30d860d480d090ccb0c8d000000000000000000000c420c050bc70b890b4a0b0c0ace0a8f0000000000000a420a0409c7098a094c090e089007d206d50618000005c205850548050b04cd04500393031402570199009b001b,0x2d000b3042c82830020bc10b4082cc30b2101ec008d0424c382e020b4082c020ac182a020a408280209c08260209408240a08c0822020840820001bc005c0207c081e020740075001d4004200108081c0206c081a0206408180007c001b0205cf01b0205908154406c08144a04d381250088000b4e04578100203c080e02034000500014080c34014080b36029200502024f0050000128085801400003601d70000000098064a015a000000004,0⟩,
  ⟨[16,16],0x681000000000000000000000000000000000000060205440486030902cc0000000000000000000002820244020701c9018c010f00900013,0x38000a002bc100b0002828390c02c000a120e0500c0002c10280a0dc68361e0d4801d000100003020d00833020c80004020c4900000010d00000000e,3368⟩,
  ⟨[16,16,16],0xc200850048000b,0x83c020ec083a000140,3369⟩,
  ⟨[16,16,16,16],0x5,0x80,3370⟩,
  ⟨[17,16,16,16],0x4,0x80,3370⟩,
  ⟨[18,16,16,16],0x4,0x80,3370⟩,
  ⟨[19,16,16,16],0x4,0x80,3370⟩,
  ⟨[17,16,16],0xc100850047000a,0x83f020f8083d000140,3369⟩]
def gateData211 : Array RowGate := #[
  ⟨[17,17,16,16],0x4,0x80,3375⟩,
  ⟨[18,17,16,16],0x4,0x80,3375⟩,
  ⟨[18,16,16],0xc100850047000a,0x842021040840000140,3369⟩,
  ⟨[18,18,16,16],0x4,0x80,3378⟩,
  ⟨[19,16,16],0x7,0x0,3369⟩,
  ⟨[20,16,16],0x7,0x0,3369⟩,
  ⟨[21,16,16],0x7,0x0,3369⟩,
  ⟨[22,16,16],0x7,0x0,3369⟩,
  ⟨[23,16,16],0x6,0x0,3369⟩,
  ⟨[24,16,16],0x6,0x0,3369⟩,
  ⟨[17,16],0x503040602c8028b000000000000000000000242020401c60189014b010e00d00013,0xb02128200c0002c202812124500c0002c40281612068471c07c00030000c08460211408440210c00030000000002c0011,3368⟩,
  ⟨[17,17,16],0xc100850047000a,0xb002130084b000140,3386⟩,
  ⟨[17,17,17,16],0x4,0x80,3387⟩,
  ⟨[18,17,17,16],0x4,0x80,3387⟩,
  ⟨[18,17,16],0xc100840047000a,0xb102138084d000140,3386⟩,
  ⟨[18,18,17,16],0x4,0x80,3390⟩]
def gateData212 : Array RowGate := #[
  ⟨[19,17,16],0x7,0x0,3386⟩,
  ⟨[20,17,16],0x7,0x0,3386⟩,
  ⟨[21,17,16],0x7,0x0,3386⟩,
  ⟨[22,17,16],0x6,0x0,3386⟩,
  ⟨[23,17,16],0x6,0x0,3386⟩,
  ⟨[24,17,16],0x6,0x0,3386⟩,
  ⟨[18,16],0x1830145010700c9008b004d000f,0x1008520214408500213c0004000000,3368⟩,
  ⟨[18,18,16],0x7,0x0,3398⟩,
  ⟨[19,18,16],0x7,0x0,3398⟩,
  ⟨[20,18,16],0x7,0x0,3398⟩,
  ⟨[21,18,16],0x6,0x0,3398⟩,
  ⟨[22,18,16],0x6,0x0,3398⟩,
  ⟨[23,18,16],0x6,0x0,3398⟩,
  ⟨[19,16],0x1c301850147010900cb008d000f,0x302158085502150085300014000000000a,3368⟩,
  ⟨[19,19,16],0x7,0x0,3405⟩,
  ⟨[20,19,16],0x6,0x0,3405⟩]
def gateData213 : Array RowGate := #[
  ⟨[21,19,16],0x6,0x0,3405⟩,
  ⟨[22,19,16],0x6,0x0,3405⟩,
  ⟨[23,19,16],0x6,0x0,3405⟩,
  ⟨[20,16],0x144010600c8008a004c000e,0x85a0216408580215c0004000000,3368⟩,
  ⟨[20,20,16],0x6,0x0,3411⟩,
  ⟨[21,20,16],0x6,0x0,3411⟩,
  ⟨[22,20,16],0x6,0x0,3411⟩,
  ⟨[23,20,16],0x6,0x0,3411⟩,
  ⟨[21,16],0x144010600c8008a004c000e,0x85e02174085c0216c0005000140,3368⟩,
  ⟨[21,21,16],0x6,0x0,3416⟩,
  ⟨[22,21,16],0x6,0x0,3416⟩,
  ⟨[22,16],0x10500c70089004b000d,0x218408600217c0004000000,3368⟩,
  ⟨[22,22,16],0x5,0x0,3419⟩,
  ⟨[23,16],0xb,0x0,3368⟩,
  ⟨[24,16],0xb,0x0,3368⟩,
  ⟨[25,16],0xa,0x0,3368⟩]
def gateData214 : Array RowGate := #[
  ⟨[26,16],0xa,0x0,3368⟩,
  ⟨[27,16],0xa,0x0,3368⟩,
  ⟨[28,16],0x9,0x0,3368⟩,
  ⟨[29,16],0x9,0x0,3368⟩,
  ⟨[17],0x128400000000000000000000000000000000000000000000114510060000000000000000000000000000000000000f830f460f070ec900000000000000000000000000000e420dc40d870d480d0a0ccc000000000000000000000c810c030bc60b880b490b0b0acd0a8e0000000000000a410a0309c50989094b090d088f07d106d405570000050204c50487044a040d038f02d2025301d50158009a001a,0x88c0222c188a0a22430b50022410880821c30b61222000b50422430881021c50780018018870221808850221008830411400470a208088102200087f021f8087d021f0287b021e800a7002140085001580054021e40878021dc08760006c0022021d4e022021d0f873400880872461c528704c0ec086f4a1b9386d521b1500b5a1ac086a021a408680001400050219c800502198f865440140864300140863480140000440000000321897000000008,0⟩,
  ⟨[17,17],0x5420445030702ca0000000000000000000002810243020501c8018a010d00cf0012,0x4300030000b040a0389310030000b0c0a0489216244601d0000c000302240088f022380000022346003000000000100010,3428⟩,
  ⟨[17,17,17],0xc100840047000a,0x896022540894000140,3429⟩,
  ⟨[17,17,17,17],0x4,0x80,3430⟩,
  ⟨[18,17,17,17],0x4,0x80,3430⟩,
  ⟨[18,17,17],0x7,0x0,3429⟩,
  ⟨[19,17,17],0x7,0x0,3429⟩,
  ⟨[20,17,17],0x7,0x0,3429⟩,
  ⟨[21,17,17],0x6,0x0,3429⟩,
  ⟨[22,17,17],0x6,0x0,3429⟩,
  ⟨[23,17,17],0x6,0x0,3429⟩,
  ⟨[18,17],0x1c201850147010900cb008d0010,0x4022680899022600897000140000000006,3428⟩]
def gateData215 : Array RowGate := #[
  ⟨[18,18,17],0x7,0x0,3439⟩,
  ⟨[19,18,17],0x7,0x140,3439⟩,
  ⟨[20,18,17],0x6,0x0,3439⟩,
  ⟨[21,18,17],0x6,0x0,3439⟩,
  ⟨[22,18,17],0x6,0x0,3439⟩,
  ⟨[23,18,17],0x6,0x0,3439⟩,
  ⟨[19,17],0x144010600c8008a004c000e,0x89e02274089c0226c0005000000,3428⟩,
  ⟨[19,19,17],0x6,0x0,3446⟩,
  ⟨[20,19,17],0x6,0x0,3446⟩,
  ⟨[21,19,17],0x6,0x0,3446⟩,
  ⟨[22,19,17],0x6,0x0,3446⟩,
  ⟨[23,19,17],0x6,0x0,3446⟩,
  ⟨[20,17],0x144010600c8008a004c000e,0x8a20228408a00227c0005000000,3428⟩,
  ⟨[20,20,17],0x6,0x0,3452⟩,
  ⟨[21,20,17],0x6,0x0,3452⟩,
  ⟨[22,20,17],0x6,0x0,3452⟩]
def gateData216 : Array RowGate := #[
  ⟨[21,17],0x145010700c9008c000f,0x8a50229008a300020000000000d,3428⟩,
  ⟨[21,21,17],0x6,0x140,3456⟩,
  ⟨[22,21,17],0x5,0x0,3456⟩,
  ⟨[22,17],0x10500c70089004b000d,0x22a008a7022980005000000,3428⟩,
  ⟨[22,22,17],0x5,0x0,3459⟩,
  ⟨[23,17],0xb,0x0,3428⟩,
  ⟨[24,17],0xa,0x0,3428⟩,
  ⟨[25,17],0xa,0x0,3428⟩,
  ⟨[26,17],0xa,0x0,3428⟩,
  ⟨[27,17],0x9,0x0,3428⟩,
  ⟨[28,17],0x9,0x0,3428⟩,
  ⟨[29,17],0x9,0x0,3428⟩,
  ⟨[18],0x10c1104200000000000000000000000000000000000000000fc30ec60d88000000000000000000000000000000000d420c850c470c090bcb0000000000000000000000000b420ac40a870a480a0a09cc098d00000000000000000942090408c7088a084c080e078f06d2059500000541050404c60489044c040e035102930214019500d8001b,0x8c60231408c4041e4005b082dc00790816c40501630c00b7081e4405b181407044000d80044080f448c20230408c0022fc08be0408c0019062f408bc001a8008a00228005c0017008bb022e808b900088003b022e0e03b022dd08b64410808b5462d128b34e2c94003022c408b00009408af000140000022b868ad4001408ac3e2ad2005022a9100500001300500004f000400000000322a59,0⟩,
  ⟨[18,18],0x1820144010600c8008a004c000e,0xc08ca0232408c80231c0008000000,3468⟩,
  ⟨[18,18,18],0x7,0x0,3469⟩,
  ⟨[19,18,18],0x6,0x0,3469⟩]
def gateData217 : Array RowGate := #[
  ⟨[20,18,18],0x6,0x0,3469⟩,
  ⟨[21,18,18],0x6,0x0,3469⟩,
  ⟨[22,18,18],0x6,0x0,3469⟩,
  ⟨[23,18,18],0x6,0x0,3469⟩,
  ⟨[19,18],0x144010600c8008a004c000e,0x8ce0233408cc0232c0003000000,3468⟩,
  ⟨[19,19,18],0x6,0x0,3476⟩,
  ⟨[20,19,18],0x6,0x0,3476⟩,
  ⟨[21,19,18],0x6,0x0,3476⟩,
  ⟨[22,19,18],0x6,0x0,3476⟩,
  ⟨[20,18],0x10500c70089004c000f,0x234408d00233c0003000140,3468⟩,
  ⟨[20,20,18],0x6,0x140,3481⟩,
  ⟨[21,20,18],0x6,0x140,3481⟩,
  ⟨[22,20,18],0x5,0x0,3481⟩,
  ⟨[21,18],0x10500c70089004b000d,0x235008d3023480003000000,3468⟩,
  ⟨[21,21,18],0x5,0x0,3485⟩,
  ⟨[22,21,18],0x5,0x0,3485⟩]
def gateData218 : Array RowGate := #[
  ⟨[22,18],0xb,0x0,3468⟩,
  ⟨[23,18],0xa,0x0,3468⟩,
  ⟨[24,18],0xa,0x0,3468⟩,
  ⟨[25,18],0xa,0x0,3468⟩,
  ⟨[26,18],0x9,0x0,3468⟩,
  ⟨[27,18],0x9,0x0,3468⟩,
  ⟨[28,18],0x9,0x0,3468⟩,
  ⟨[29,18],0x9,0x0,3468⟩,
  ⟨[19],0xe830d47000000000000000000000000000000000d010cc30c060b080aca00000000000000000000000000000a4309c509870949090b08cc000000000000000008820844080607c8078b074d06ce061104d40000000004840446040803cb038d0310029201d4015500970018,0xba002e418ed002e820b90e3b0507b181440051002e0005108104505f002e020511010478eb000e80023080e80023101a8008a001bc08ea023a408e80239c08e602394003b0010808e43410808e33e38900740238508e04637d28de4e37408dc0236c08da00014000502364d00502360f0000235c48d64801408d534014000144001200500000f,0⟩,
  ⟨[19,19],0x1830145010700c9008c000f,0x23c808f1023c008ef023b80000000007,3496⟩,
  ⟨[19,19,19],0x6,0x0,3497⟩,
  ⟨[20,19,19],0x6,0x140,3497⟩,
  ⟨[21,19,19],0x6,0x140,3497⟩,
  ⟨[22,19,19],0x5,0x0,3497⟩,
  ⟨[20,19],0x145010700c9008b000e,0x8f5023d008f30000c0000000009,3496⟩,
  ⟨[20,20,19],0x6,0x140,3502⟩]
def gateData219 : Array RowGate := #[
  ⟨[21,20,19],0x5,0x0,3502⟩,
  ⟨[22,20,19],0x5,0x0,3502⟩,
  ⟨[21,19],0x141010600c8008a000d,0x4023dc08f600020000000000b,3496⟩,
  ⟨[21,21,19],0x5,0x140,3506⟩,
  ⟨[22,19],0xa,0x0,3496⟩,
  ⟨[23,19],0xa,0x0,3496⟩,
  ⟨[24,19],0xa,0x0,3496⟩,
  ⟨[25,19],0x9,0x0,3496⟩,
  ⟨[26,19],0x9,0x0,3496⟩,
  ⟨[27,19],0x9,0x0,3496⟩,
  ⟨[28,19],0x9,0x0,3496⟩,
  ⟨[20],0xc8400000000000000000000000000000000000000000c040b460a0900000000000000000000000000000000098209060848080a07cb000000000000000007810743070506c70689064c05cd054f045200000000040303c503870349030c02ce025101d3015400960017,0x89002201087082d83078001802066001e02060102180066081e040601817c80450011c10450011c303d001142047142ec00bb00178005e001780907024180905001d00904301d009033815809023e4050900463fc08fe023f408fc0001400050001408fb3401408fa3c01408f93e3e00001500015005000011,0⟩,
  ⟨[20,20],0x144010600c8008a000d,0xae024280909024200000000008,3515⟩,
  ⟨[20,20,20],0x5,0x0,3516⟩,
  ⟨[21,20,20],0x5,0x140,3516⟩,
  ⟨[21,20],0x141010400c7008a000d,0x30000c090c0242c000000000a,3515⟩]
def gateData220 : Array RowGate := #[
  ⟨[21,21,20],0x5,0x140,3519⟩,
  ⟨[22,20],0xa,0x0,3515⟩,
  ⟨[23,20],0xa,0x0,3515⟩,
  ⟨[24,20],0x9,0x0,3515⟩,
  ⟨[25,20],0x9,0x0,3515⟩,
  ⟨[26,20],0x9,0x0,3515⟩,
  ⟨[27,20],0x9,0x0,3515⟩,
  ⟨[28,20],0x8,0x0,3515⟩,
  ⟨[21],0xcc4000000000000000000000000000000000000000000000bc60ac70000000000000000000000000000000000000a4309480889078a000000000000000000000000070406c60688064a060c058e04d00000000004820444040603c9038c034e02d00252019500d70019,0x24840920042b420ac0c16c00500413c3086141e4005b04140304f14110003d080d80044040f4491f1c0d800440c0f46041000d82044140f480190005c191e02474091c0246c005602468d91902460e9173c00c09160245409140244c00050001409122c01409113801409103643d400502438f001580140000524358,0⟩,
  ⟨[21,21],0x10100c50087004a000d,0x1009240248c0922000140,3528⟩,
  ⟨[21,21,21],0x5,0x140,3529⟩,
  ⟨[22,21],0xa,0x0,3528⟩,
  ⟨[23,21],0x9,0x0,3528⟩,
  ⟨[24,21],0x9,0x0,3528⟩,
  ⟨[25,21],0x9,0x0,3528⟩,
  ⟨[26,21],0x9,0x0,3528⟩]
def gateData221 : Array RowGate := #[
  ⟨[27,21],0x8,0x0,3528⟩,
  ⟨[28,21],0x8,0x0,3528⟩,
  ⟨[22],0x244020601c8018a014c010e00d000920014,0x8000940025000140005000140005000140000024943,0⟩,
  ⟨[22,22],0x9,0x0,3538⟩,
  ⟨[23,22],0x9,0x0,3538⟩,
  ⟨[24,22],0x9,0x0,3538⟩,
  ⟨[25,22],0x9,0x0,3538⟩,
  ⟨[26,22],0x8,0x0,3538⟩,
  ⟨[27,22],0x8,0x0,3538⟩,
  ⟨[23],0x244020601c8018a014c010e00d000520014,0x30009400250001400050001400050000009271a4980,0⟩,
  ⟨[23,23],0x9,0x0,3545⟩,
  ⟨[24,23],0x9,0x0,3545⟩,
  ⟨[25,23],0x8,0x0,3545⟩,
  ⟨[26,23],0x8,0x0,3545⟩,
  ⟨[27,23],0x8,0x0,3545⟩,
  ⟨[24],0x20501c70189014b010d00cf00910013,0x200025000940005000140005024a40005024a12,0⟩]
def gateData222 : Array RowGate := #[
  ⟨[24,24],0x8,0x0,3551⟩,
  ⟨[25,24],0x8,0x0,3551⟩,
  ⟨[26,24],0x8,0x0,3551⟩,
  ⟨[27,24],0x7,0x0,3551⟩,
  ⟨[25],0x245020701c9018b014d010f00910013,0x8000940025000140005000140000024ac4000024a8d,0⟩,
  ⟨[25,25],0x8,0x0,3556⟩,
  ⟨[26,25],0x7,0x0,3556⟩,
  ⟨[26],0x1860148010a00cc008e00500012,0x20000300014000500014092d024b00,0⟩,
  ⟨[26,26],0x7,0x0,3559⟩,
  ⟨[27],0xf,0x140,0⟩,
  ⟨[28],0xf,0x140,0⟩,
  ⟨[29],0xe,0x140,0⟩,
  ⟨[30],0xe,0x140,0⟩,
  ⟨[31],0xe,0x140,0⟩,
  ⟨[32],0xd,0x0,0⟩,
  ⟨[33],0xd,0x0,0⟩]
def gateData223 : Array RowGate := #[
  ⟨[34],0xd,0x0,0⟩,
  ⟨[35],0xc,0x0,0⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212,gateData213,gateData214,gateData215,gateData216,gateData217,gateData218,gateData219,gateData220,gateData221,gateData222,gateData223]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 3570

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock40 : gateBlock 40=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock41 : gateBlock 41=true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock77 : gateBlock 77=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock78 : gateBlock 78=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock79 : gateBlock 79=true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock99 : gateBlock 99=true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock290 : gateBlock 290=true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock410 : gateBlock 410=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock411 : gateBlock 411=true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
private theorem gateBlocks_0_15 (b : ℕ) (low : 0 ≤ b) (high : b < 15) : gateBlock b=true := by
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

private theorem gateBlocks_15_31 (b : ℕ) (low : 15 ≤ b) (high : b < 31) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_31 (b : ℕ) (low : 0 ≤ b) (high : b < 31) : gateBlock b=true := by
  by_cases bound : b < 15
  · exact gateBlocks_0_15 b low bound
  · exact gateBlocks_15_31 b (by omega) high

private theorem gateBlocks_31_46 (b : ℕ) (low : 31 ≤ b) (high : b < 46) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_46_62 (b : ℕ) (low : 46 ≤ b) (high : b < 62) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_31_62 (b : ℕ) (low : 31 ≤ b) (high : b < 62) : gateBlock b=true := by
  by_cases bound : b < 46
  · exact gateBlocks_31_46 b low bound
  · exact gateBlocks_46_62 b (by omega) high

private theorem gateBlocks_0_62 (b : ℕ) (low : 0 ≤ b) (high : b < 62) : gateBlock b=true := by
  by_cases bound : b < 31
  · exact gateBlocks_0_31 b low bound
  · exact gateBlocks_31_62 b (by omega) high

private theorem gateBlocks_62_77 (b : ℕ) (low : 62 ≤ b) (high : b < 77) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_77_93 (b : ℕ) (low : 77 ≤ b) (high : b < 93) : gateBlock b=true := by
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
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89
  · exact gateBlock90
  · exact gateBlock91
  · exact gateBlock92

private theorem gateBlocks_62_93 (b : ℕ) (low : 62 ≤ b) (high : b < 93) : gateBlock b=true := by
  by_cases bound : b < 77
  · exact gateBlocks_62_77 b low bound
  · exact gateBlocks_77_93 b (by omega) high

private theorem gateBlocks_93_109 (b : ℕ) (low : 93 ≤ b) (high : b < 109) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock103
  · exact gateBlock104
  · exact gateBlock105
  · exact gateBlock106
  · exact gateBlock107
  · exact gateBlock108

private theorem gateBlocks_109_125 (b : ℕ) (low : 109 ≤ b) (high : b < 125) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114
  · exact gateBlock115
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123
  · exact gateBlock124

private theorem gateBlocks_93_125 (b : ℕ) (low : 93 ≤ b) (high : b < 125) : gateBlock b=true := by
  by_cases bound : b < 109
  · exact gateBlocks_93_109 b low bound
  · exact gateBlocks_109_125 b (by omega) high

private theorem gateBlocks_62_125 (b : ℕ) (low : 62 ≤ b) (high : b < 125) : gateBlock b=true := by
  by_cases bound : b < 93
  · exact gateBlocks_62_93 b low bound
  · exact gateBlocks_93_125 b (by omega) high

private theorem gateBlocks_0_125 (b : ℕ) (low : 0 ≤ b) (high : b < 125) : gateBlock b=true := by
  by_cases bound : b < 62
  · exact gateBlocks_0_62 b low bound
  · exact gateBlocks_62_125 b (by omega) high

private theorem gateBlocks_125_140 (b : ℕ) (low : 125 ≤ b) (high : b < 140) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock125
  · exact gateBlock126
  · exact gateBlock127
  · exact gateBlock128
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

private theorem gateBlocks_140_156 (b : ℕ) (low : 140 ≤ b) (high : b < 156) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock140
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
  · exact gateBlock152
  · exact gateBlock153
  · exact gateBlock154
  · exact gateBlock155

private theorem gateBlocks_125_156 (b : ℕ) (low : 125 ≤ b) (high : b < 156) : gateBlock b=true := by
  by_cases bound : b < 140
  · exact gateBlocks_125_140 b low bound
  · exact gateBlocks_140_156 b (by omega) high

private theorem gateBlocks_156_172 (b : ℕ) (low : 156 ≤ b) (high : b < 172) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock156
  · exact gateBlock157
  · exact gateBlock158
  · exact gateBlock159
  · exact gateBlock160
  · exact gateBlock161
  · exact gateBlock162
  · exact gateBlock163
  · exact gateBlock164
  · exact gateBlock165
  · exact gateBlock166
  · exact gateBlock167
  · exact gateBlock168
  · exact gateBlock169
  · exact gateBlock170
  · exact gateBlock171

private theorem gateBlocks_172_188 (b : ℕ) (low : 172 ≤ b) (high : b < 188) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock182
  · exact gateBlock183
  · exact gateBlock184
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187

private theorem gateBlocks_156_188 (b : ℕ) (low : 156 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 172
  · exact gateBlocks_156_172 b low bound
  · exact gateBlocks_172_188 b (by omega) high

private theorem gateBlocks_125_188 (b : ℕ) (low : 125 ≤ b) (high : b < 188) : gateBlock b=true := by
  by_cases bound : b < 156
  · exact gateBlocks_125_156 b low bound
  · exact gateBlocks_156_188 b (by omega) high

private theorem gateBlocks_188_203 (b : ℕ) (low : 188 ≤ b) (high : b < 203) : gateBlock b=true := by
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
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201
  · exact gateBlock202

private theorem gateBlocks_203_219 (b : ℕ) (low : 203 ≤ b) (high : b < 219) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock215
  · exact gateBlock216
  · exact gateBlock217
  · exact gateBlock218

private theorem gateBlocks_188_219 (b : ℕ) (low : 188 ≤ b) (high : b < 219) : gateBlock b=true := by
  by_cases bound : b < 203
  · exact gateBlocks_188_203 b low bound
  · exact gateBlocks_203_219 b (by omega) high

private theorem gateBlocks_219_235 (b : ℕ) (low : 219 ≤ b) (high : b < 235) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock219
  · exact gateBlock220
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
  · exact gateBlock231
  · exact gateBlock232
  · exact gateBlock233
  · exact gateBlock234

private theorem gateBlocks_235_251 (b : ℕ) (low : 235 ≤ b) (high : b < 251) : gateBlock b=true := by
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
  · exact gateBlock246
  · exact gateBlock247
  · exact gateBlock248
  · exact gateBlock249
  · exact gateBlock250

private theorem gateBlocks_219_251 (b : ℕ) (low : 219 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 235
  · exact gateBlocks_219_235 b low bound
  · exact gateBlocks_235_251 b (by omega) high

private theorem gateBlocks_188_251 (b : ℕ) (low : 188 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 219
  · exact gateBlocks_188_219 b low bound
  · exact gateBlocks_219_251 b (by omega) high

private theorem gateBlocks_125_251 (b : ℕ) (low : 125 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 188
  · exact gateBlocks_125_188 b low bound
  · exact gateBlocks_188_251 b (by omega) high

private theorem gateBlocks_0_251 (b : ℕ) (low : 0 ≤ b) (high : b < 251) : gateBlock b=true := by
  by_cases bound : b < 125
  · exact gateBlocks_0_125 b low bound
  · exact gateBlocks_125_251 b (by omega) high

private theorem gateBlocks_251_266 (b : ℕ) (low : 251 ≤ b) (high : b < 266) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254
  · exact gateBlock255
  · exact gateBlock256
  · exact gateBlock257
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265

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

private theorem gateBlocks_251_282 (b : ℕ) (low : 251 ≤ b) (high : b < 282) : gateBlock b=true := by
  by_cases bound : b < 266
  · exact gateBlocks_251_266 b low bound
  · exact gateBlocks_266_282 b (by omega) high

private theorem gateBlocks_282_298 (b : ℕ) (low : 282 ≤ b) (high : b < 298) : gateBlock b=true := by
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
  · exact gateBlock293
  · exact gateBlock294
  · exact gateBlock295
  · exact gateBlock296
  · exact gateBlock297

private theorem gateBlocks_298_314 (b : ℕ) (low : 298 ≤ b) (high : b < 314) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock298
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

private theorem gateBlocks_282_314 (b : ℕ) (low : 282 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 298
  · exact gateBlocks_282_298 b low bound
  · exact gateBlocks_298_314 b (by omega) high

private theorem gateBlocks_251_314 (b : ℕ) (low : 251 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 282
  · exact gateBlocks_251_282 b low bound
  · exact gateBlocks_282_314 b (by omega) high

private theorem gateBlocks_314_329 (b : ℕ) (low : 314 ≤ b) (high : b < 329) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock314
  · exact gateBlock315
  · exact gateBlock316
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

private theorem gateBlocks_329_345 (b : ℕ) (low : 329 ≤ b) (high : b < 345) : gateBlock b=true := by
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
  · exact gateBlock341
  · exact gateBlock342
  · exact gateBlock343
  · exact gateBlock344

private theorem gateBlocks_314_345 (b : ℕ) (low : 314 ≤ b) (high : b < 345) : gateBlock b=true := by
  by_cases bound : b < 329
  · exact gateBlocks_314_329 b low bound
  · exact gateBlocks_329_345 b (by omega) high

private theorem gateBlocks_345_361 (b : ℕ) (low : 345 ≤ b) (high : b < 361) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock345
  · exact gateBlock346
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349
  · exact gateBlock350
  · exact gateBlock351
  · exact gateBlock352
  · exact gateBlock353
  · exact gateBlock354
  · exact gateBlock355
  · exact gateBlock356
  · exact gateBlock357
  · exact gateBlock358
  · exact gateBlock359
  · exact gateBlock360

private theorem gateBlocks_361_377 (b : ℕ) (low : 361 ≤ b) (high : b < 377) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock361
  · exact gateBlock362
  · exact gateBlock363
  · exact gateBlock364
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

private theorem gateBlocks_345_377 (b : ℕ) (low : 345 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 361
  · exact gateBlocks_345_361 b low bound
  · exact gateBlocks_361_377 b (by omega) high

private theorem gateBlocks_314_377 (b : ℕ) (low : 314 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 345
  · exact gateBlocks_314_345 b low bound
  · exact gateBlocks_345_377 b (by omega) high

private theorem gateBlocks_251_377 (b : ℕ) (low : 251 ≤ b) (high : b < 377) : gateBlock b=true := by
  by_cases bound : b < 314
  · exact gateBlocks_251_314 b low bound
  · exact gateBlocks_314_377 b (by omega) high

private theorem gateBlocks_377_392 (b : ℕ) (low : 377 ≤ b) (high : b < 392) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock377
  · exact gateBlock378
  · exact gateBlock379
  · exact gateBlock380
  · exact gateBlock381
  · exact gateBlock382
  · exact gateBlock383
  · exact gateBlock384
  · exact gateBlock385
  · exact gateBlock386
  · exact gateBlock387
  · exact gateBlock388
  · exact gateBlock389
  · exact gateBlock390
  · exact gateBlock391

private theorem gateBlocks_392_408 (b : ℕ) (low : 392 ≤ b) (high : b < 408) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394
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
  · exact gateBlock405
  · exact gateBlock406
  · exact gateBlock407

private theorem gateBlocks_377_408 (b : ℕ) (low : 377 ≤ b) (high : b < 408) : gateBlock b=true := by
  by_cases bound : b < 392
  · exact gateBlocks_377_392 b low bound
  · exact gateBlocks_392_408 b (by omega) high

private theorem gateBlocks_408_424 (b : ℕ) (low : 408 ≤ b) (high : b < 424) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock408
  · exact gateBlock409
  · exact gateBlock410
  · exact gateBlock411
  · exact gateBlock412
  · exact gateBlock413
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

private theorem gateBlocks_424_440 (b : ℕ) (low : 424 ≤ b) (high : b < 440) : gateBlock b=true := by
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
  · exact gateBlock433
  · exact gateBlock434
  · exact gateBlock435
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439

private theorem gateBlocks_408_440 (b : ℕ) (low : 408 ≤ b) (high : b < 440) : gateBlock b=true := by
  by_cases bound : b < 424
  · exact gateBlocks_408_424 b low bound
  · exact gateBlocks_424_440 b (by omega) high

private theorem gateBlocks_377_440 (b : ℕ) (low : 377 ≤ b) (high : b < 440) : gateBlock b=true := by
  by_cases bound : b < 408
  · exact gateBlocks_377_408 b low bound
  · exact gateBlocks_408_440 b (by omega) high

private theorem gateBlocks_440_455 (b : ℕ) (low : 440 ≤ b) (high : b < 455) : gateBlock b=true := by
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
  · exact gateBlock449
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452
  · exact gateBlock453
  · exact gateBlock454

private theorem gateBlocks_455_471 (b : ℕ) (low : 455 ≤ b) (high : b < 471) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock455
  · exact gateBlock456
  · exact gateBlock457
  · exact gateBlock458
  · exact gateBlock459
  · exact gateBlock460
  · exact gateBlock461
  · exact gateBlock462
  · exact gateBlock463
  · exact gateBlock464
  · exact gateBlock465
  · exact gateBlock466
  · exact gateBlock467
  · exact gateBlock468
  · exact gateBlock469
  · exact gateBlock470

private theorem gateBlocks_440_471 (b : ℕ) (low : 440 ≤ b) (high : b < 471) : gateBlock b=true := by
  by_cases bound : b < 455
  · exact gateBlocks_440_455 b low bound
  · exact gateBlocks_455_471 b (by omega) high

private theorem gateBlocks_471_487 (b : ℕ) (low : 471 ≤ b) (high : b < 487) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock482
  · exact gateBlock483
  · exact gateBlock484
  · exact gateBlock485
  · exact gateBlock486

private theorem gateBlocks_487_503 (b : ℕ) (low : 487 ≤ b) (high : b < 503) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock487
  · exact gateBlock488
  · exact gateBlock489
  · exact gateBlock490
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
  · exact gateBlock501
  · exact gateBlock502

private theorem gateBlocks_471_503 (b : ℕ) (low : 471 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 487
  · exact gateBlocks_471_487 b low bound
  · exact gateBlocks_487_503 b (by omega) high

private theorem gateBlocks_440_503 (b : ℕ) (low : 440 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 471
  · exact gateBlocks_440_471 b low bound
  · exact gateBlocks_471_503 b (by omega) high

private theorem gateBlocks_377_503 (b : ℕ) (low : 377 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 440
  · exact gateBlocks_377_440 b low bound
  · exact gateBlocks_440_503 b (by omega) high

private theorem gateBlocks_251_503 (b : ℕ) (low : 251 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 377
  · exact gateBlocks_251_377 b low bound
  · exact gateBlocks_377_503 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 503) : gateBlock b=true := by
  by_cases bound : b < 251
  · exact gateBlocks_0_251 b low bound
  · exact gateBlocks_251_503 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 3570 := hi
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible

/-- The two largest columns are omitted. List the rest from smallest to largest.
For a new size x, the smaller of the two omitted sizes cannot exceed (r-x)/2. -/
def enum : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => [[]]
  | fuel+1,lo,prev,r =>
    [] :: ((List.range (r/3+1)).filter (fun x =>
      decide (lo ≤ x ∧ (prev=0 ∨ 105 ≤ prev*x) ∧ 105 ≤ x*((r-x)/2)))).flatMap
        (fun x => (enum fuel x x (r-x)).map (x::·))

def allTails := enum (105/2) 2 0 105

def profiles : Set (List ℕ) := {s | s.sum = 105 ∧ (∀ x ∈ s, 2 ≤ x) ∧
  s.Pairwise (·≤·) ∧ s.Pairwise (fun x y => 105 ≤ x*y)}

theorem listed (s : List ℕ) (sum : s.sum=105) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 105 ≤ x*y)) : s∈profiles :=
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
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 105 ≤ prev*x))
    (sort : (s ++ [b,a]).Pairwise (·≤·))
    (large : (s ++ [b,a]).Pairwise (fun x y=> 105 ≤ x*y)) :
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
      have prod : 105 ≤ x*((x+xs.sum+b+a-x)/2) := by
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
    (105-s.sum)^2/(4*105) < width (gateData id).cap 0 0)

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
  if 2 ≤ x ∧ 105 ≤ x*((105-x)/2)
  then (enum (105/2-1) x x (105-x)).map (x::·)
  else []

def startAt (x : ℕ) : ℕ := (#[1,1,1,1,2,10,41,108,279,513,1029,1793,2494,2894,3130,3275,3368,3428,3468,3496,3515,3528,3538,3545,3551,3556,3559,3561,3562,3563,3564,3565,3566,3567,3568,3569][x]?).getD 0

def checkSizes (lo len : ℕ) : Bool :=
  (List.range len).all fun i => cover (firstSizes (lo+i)) (startAt (lo+i))

theorem checkAt (lo len x : ℕ) (good : checkSizes lo len = true)
    (h : lo ≤ x) (k : x < lo+len) : cover (firstSizes x) (startAt x) = true := by
  have ok := List.all_eq_true.mp good (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at ok
  exact ok


end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group0 : checkSizes 0 9 = true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group1 : checkSizes 9 1 = true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group2 : checkSizes 10 1 = true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group3 : checkSizes 11 1 = true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group4 : checkSizes 12 4 = true := by decide +kernel

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group5 : checkSizes 16 20 = true := by decide +kernel

theorem allStarts (x : ℕ) (h : x < 36) : cover (firstSizes x) (startAt x) = true := by
  by_cases b0 : x < 9
  · exact checkAt 0 9 x group0 (by omega) (by omega)
  by_cases b1 : x < 10
  · exact checkAt 9 1 x group1 (by omega) (by omega)
  by_cases b2 : x < 11
  · exact checkAt 10 1 x group2 (by omega) (by omega)
  by_cases b3 : x < 12
  · exact checkAt 11 1 x group3 (by omega) (by omega)
  by_cases b4 : x < 16
  · exact checkAt 12 4 x group4 (by omega) (by omega)
  exact checkAt 16 20 x group5 (by omega) (by omega)


theorem launch (s : List ℕ) (mem : s∈allTails) : ∃id,rootOK s id=true := by
  change s∈enum 52 2 0 105 at mem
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

open ToroidalSide105Strong

set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [105,0,0,0,0] := by
  obtain ⟨total,two,sort,large⟩ := mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  have rev : s.reverse.sum = 105 := (List.reverse_perm s).sum_eq.trans total
  generalize h : s.reverse = w at rev ⊢
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · simp at rev
  · have ha : a = 105 := by simpa using rev
    subst a
    exact oneStart
  have split : s = t.reverse ++ [b,a] := by
    simpa using congrArg List.reverse h
  simp only [List.sum_cons] at rev
  have mass : a+b+t.sum=105 := by omega
  have len := mass_length s two
  rw [total,split,List.length_append] at len
  rw [split] at two sort large
  have m := member_enum a b (105/2) t.reverse 2 0 (by omega)
    (fun x hx => ⟨two x (List.mem_append.mpr (Or.inl hx)),Or.inl rfl⟩) sort large
  have size : t.reverse.sum+b+a=105 := by rw [(List.reverse_perm t).sum_eq]; omega
  rw [size] at m
  obtain ⟨id,hid⟩ := launch _ m
  have facts : id < gateCount ∧ (gateData id).order = t.reverse.reverse ∧
      (105-t.reverse.sum)^2/(4*105) < width (gateData id).cap 0 0 := of_decide_eq_true hid
  rw [List.reverse_reverse,(List.reverse_perm t).sum_eq] at facts
  have bal : 4*(b*a) ≤ (105-t.sum)^2 := by
    rw [show 105-t.sum = a+b by omega]
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have cost : b*a/105 ≤ (105-t.sum)^2/(4*105) := by omega
  obtain ⟨inside,rfl,wide⟩ := facts
  apply twoStart a b _ mass
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0
    (lt_of_le_of_lt (bound.trans cost) wide)

end ToroidalSide105Irreducible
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
namespace ToroidalSide105Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 105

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

end ToroidalSide105Strong
end

section
namespace ToroidalSide105Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 105 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [105,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[105,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [105,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide105Strong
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
namespace ToroidalSide105Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide105Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→105 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 105 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [105,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=105)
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
  change c.sum=105 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 105 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=105)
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

end ToroidalSide105Irreducible
end

section
namespace ToroidalSide105Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide105Strong
theorem shape105 (A : K→Finset K) (mass : (∑i,(A i).card)=105)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide105Irreducible
end
end ToroidalR8Vertical105

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical105.ToroidalSide105Irreducible.shape105
