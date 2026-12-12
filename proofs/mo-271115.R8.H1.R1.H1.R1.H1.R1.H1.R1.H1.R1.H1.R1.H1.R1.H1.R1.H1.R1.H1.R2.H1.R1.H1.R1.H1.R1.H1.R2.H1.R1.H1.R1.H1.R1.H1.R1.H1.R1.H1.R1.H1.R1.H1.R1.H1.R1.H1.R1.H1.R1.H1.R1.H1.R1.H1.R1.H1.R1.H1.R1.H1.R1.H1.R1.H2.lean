import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 102 by 102 board to meet the bounds for rows of size two to four.
Start with the two largest columns and bound their overlap using their total size.
A single price can cover an interval of possible numbers of pairs.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical102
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
namespace ToroidalSide102Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (102*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 102+15 ∧ 3*(3*t+4*q) ≤ 102+8 ∧ 3*p+5*t+7*q ≤ 102+1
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

end ToroidalSide102Strong
end

section
namespace ToroidalSide102Irreducible
open ToroidalSide102Strong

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
  let y:=102-r-2*p-3*t-4*q
  [102-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=102-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 102 ∧ (q=0 ∨ bound < 102*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 102*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 102*(b*first+c*g+d*k))))

/-- Check all pair counts in [lo, hi] at once with a common price vector. -/
def spanMove (r a lo hi t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let yL:=102-r-2*lo-3*t-4*q
  let yH:=102-r-2*hi-3*t-4*q
  let (b,c,d,u):=prices
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  decide (r+2*hi+3*t+4*q ≤ 102 ∧ 2*a ≤ 102 ∧ (q=0 ∨ M < 102*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (M < 102*(d*k)) ||
      (List.range (min hi (a-k)+1)).all (fun g =>
        let W:=width nextCap (t-k+g) (q+k)
        decide (M < 102*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
          HH+102*(b*(hi-g)) < 102*(b*W+c*g+d*k))))

private theorem span_diff (a b c e f x z y w : ℕ)
    (le : x ≤ z) (diff : y = w + 2*(z-x)) :
    a*(b*y+c*x+e+f) + a*c*(z-x) = a*(b*w+c*z+e+f) + 2*a*b*(z-x) := by
  calc
    _ = a*(b*w+c*(x+(z-x))+e+f) + 2*a*b*(z-x) := by rw [diff]; ring
    _ = _ := by rw [show x+(z-x) = z by omega]

private theorem span_adjust (g p hi b W e f H HH : ℕ) (gp : g ≤ p) (ph : p ≤ hi)
    (inc : H ≤ HH+102*(b*(hi-p)))
    (less : HH+102*(b*(hi-g)) < 102*(b*W+e+f)) :
    H < 102*(b*(W-(p-g))+e+f) := by
  rw [show hi-g = (hi-p)+(p-g) by omega, Nat.mul_add b] at less
  have w := Nat.mul_le_mul_left b (show W ≤ (W-(p-g))+(p-g) by omega)
  rw [Nat.mul_add] at w
  omega

theorem span_ok (r a lo hi p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ)
    (low : lo ≤ p) (high : p ≤ hi)
    (ok : spanMove r a lo hi t q prices nextCap = true) :
    smallMove r a p t q prices nextCap = true := by
  obtain ⟨b,c,d,u⟩ := prices
  let yL:=102-r-2*lo-3*t-4*q
  let y:=102-r-2*p-3*t-4*q
  let yH:=102-r-2*hi-3*t-4*q
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let H:=a*(b*y+c*p+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  obtain ⟨top,rows⟩ := Bool.and_eq_true_iff.mp ok
  have input : r+2*hi+3*t+4*q ≤ 102 ∧ 2*a ≤ 102 ∧ (q=0 ∨ M < 102*u) :=
    of_decide_eq_true top
  have dl := span_diff a b c (d*t) (u*q) lo p yL y low (by dsimp [yL,y]; omega)
  have dh := span_diff a b c (d*t) (u*q) p hi y yH high (by dsimp [y,yH]; omega)
  have upper : H ≤ M := by
    by_cases slope : a*c ≤ 2*a*b
    · have cmp := Nat.mul_le_mul_right (p-lo) slope
      exact le_trans (show H ≤ HL by omega) (le_max_left _ _)
    · have cmp := Nat.mul_le_mul_right (hi-p) (show 2*a*b ≤ a*c by omega)
      exact le_trans (show H ≤ HH by omega) (le_max_right _ _)
  have inc : H ≤ HH+102*(b*(hi-p)) := by
    have cmp := Nat.mul_le_mul_right (b*(hi-p)) input.2.1
    rw [← Nat.mul_assoc (2*a) b (hi-p)] at cmp
    omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
  · change r+2*p+3*t+4*q ≤ 102 ∧ (q=0 ∨ H < 102*u)
    omega
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows k hk) with skip|all
  · have lt : M < 102*(d*k) := of_decide_eq_true skip
    exact Or.inl (decide_eq_true (lt_of_le_of_lt upper lt))
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro g hg
  have bound := List.mem_range.mp hg
  have ig : g ∈ List.range (min hi (a-k)+1) := List.mem_range.mpr (by omega)
  let W:=width nextCap (t-k+g) (q+k)
  have cert : M < 102*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
      HH+102*(b*(hi-g)) < 102*(b*W+c*g+d*k) :=
    of_decide_eq_true (List.all_eq_true.mp all g ig)
  apply decide_eq_true
  change min (a-k-g) y < W-(p-g) ∨ H < 102*(b*(W-(p-g))+c*g+d*k)
  rcases cert with skip|fits|adj
  · right; omega
  · have yy : y ≤ yL := by dsimp [y,yL]; omega
    left; omega
  · exact Or.inr (span_adjust g p hi b W (c*g) (d*k) H HH (by omega) high inc adj)

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((102*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(102*(e:ℤ)-a*x)+(b:ℤ)*(102*f-a*y)+(c:ℤ)*(102*g-a*p)+(d:ℤ)*(102*k-a*t)+(u:ℤ)*(102*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=102-(a+rest.sum)-2*p-3*t-4*q
  let x:=102-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 102 ∧ (q=0 ∨ bound < 102*u) := of_decide_eq_true ok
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
  have sc : 102*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((102*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 102*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 102*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [102-a,a,0,0,0]) : Wins (a::rest) [102,0,0,0,0] := by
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
  change Wins rest [102-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=102)
    (later : ∀ f : ℕ, f ≤ b*a/102 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [102,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 102-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 102*f ≤ b*a := by
    change score 4 b [102-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((102*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [102-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [102-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [102] [102,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,102,0,0,0] = true)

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
    decide (lo < count) && test lo (count-1) ((code >>> 6)%2048) &&
      verifyRuns test fuel lo (code >>> 17)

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
    verifyRuns (test (l%13) (l/13)) w w (row.coeff >>> (17*offset)))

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
end ToroidalSide102Irreducible

end

section
namespace ToroidalSide102Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,3,0),(1,1,2,0),(1,2,1,0),(1,1,9,0),(1,1,8,0),(1,2,2,0),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,1,1,10),(1,1,10,0),(1,1,1,14),(1,1,1,9),(1,1,1,5),(1,1,1,17),(1,1,1,6),(1,1,1,8),(1,1,1,16),(1,1,7,0),(1,1,1,7),(1,2,1,14),(1,2,1,13),(1,1,1,15),(1,2,9,0),(1,2,8,0),(1,1,11,0),(1,2,1,15),(1,1,1,18),(1,2,6,0),(1,2,10,0),(1,1,1,4),(1,3,2,0),(1,2,1,16),(1,1,2,11),(1,2,2,12),(1,1,1,19),(1,2,1,12),(1,2,2,14),(1,2,2,13),(1,1,2,13),(1,2,2,11),(1,1,2,14),(1,1,2,12),(1,2,2,10),(1,2,1,11),(1,2,7,0),(1,1,2,10),(1,2,1,10),(1,1,1,21),(1,1,1,22),(1,2,11,0),(1,1,1,23),(1,1,12,0),(1,1,2,9),(1,2,2,15),(1,1,6,0),(1,2,3,12),(1,1,2,16),(1,2,1,9),(1,1,2,17),(1,2,1,8),(1,2,3,11),(1,2,3,13),(1,2,1,7),(1,1,1,20),(1,1,1,24),(1,2,1,18),(1,2,1,6),(1,2,1,17),(1,2,1,5),(1,2,3,14),(1,2,3,10),(1,1,1,31),(1,2,3,16),(1,1,1,25),(1,1,2,8),(1,1,1,32),(1,1,1,26),(1,1,1,27),(1,1,1,28),(1,1,0,10),(1,2,1,20),(1,3,2,12),(1,3,0,0),(1,2,2,9),(1,2,3,18),(2,3,20,0),(1,3,2,17),(1,3,3,0),(1,2,2,16),(1,1,2,15),(1,2,3,17),(1,3,2,10),(1,2,3,20),(1,1,2,18),(1,3,2,14),(2,3,22,0),(1,3,2,23),(1,3,2,18),(1,1,1,47),(1,1,1,33),(306,204,1,0),(1,2,1,4),(1,3,2,6),(1,2,2,6),(1,1,1,37),(1,3,2,15),(1,2,2,8),(188,282,575,0),(819,1115,2380,0),(1,3,7,0),(1,1,0,9),(1,3,6,0),(1,3,2,20),(1,1,1,45),(1,1,1,46),(1,1,1,48),(1,3,2,22),(1,3,2,24),(1,1,1,39),(1,1,1,29),(1,2,2,5),(1,1,0,5),(1,3,2,8),(1,1,1,38),(1,3,3,9),(1,2,2,18),(1,3,2,11),(1,3,2,13),(191,228,570,0),(198,260,485,0),(2,3,16,0),(99,130,219,0),(555,718,1606,0),(612,816,1836,0),(1,1,4,0),(1,1,5,0),(1,2,12,0),(254,318,762,0),(186,254,576,0),(231,315,679,0),(5184,6912,72,66241),(1,2,3,15),(408,612,1632,0),(493,697,1802,0),(1,3,3,18),(1,3,2,21),(1,1,1,74),(1,1,1,76),(1,1,1,77),(12,1,66,0),(1,3,2,26),(1,1,1,49),(1,1,1,44),(1,1,1,158),(1,1,1,161),(1,1,1,34),(1,1,1,64),(1,1,1,40),(1,2,1,19),(1,2,3,19),(1,1,1,30),(3,33,33,0),(292,151,230,0),(1,117,117,0),(16102,102917,31622,86816),(10028,68448,34224,58421),(1,3,2,5),(3219,32364,32364,29146),(1,1,0,4),(11562,83722,25338,72161),(6853,53438,26719,46586),(1,2,3,6),(1,3,3,6),(2664,24984,24984,22321),(6633,23249,46498,39866),(938,7973,8442,7036),(40,240,120,0),(1,69,69,0),(1632,18432,6144,16801),(2610,1890,90,9541),(2520,1890,2430,9271),(7020,4140,4590,24031),(4050,20070,6300,28621),(90,4320,2160,3871),(10332,6888,5964,38557),(2184,17304,7392,21841),(84,5376,5376,5293),(234,4836,2418,5461),(702,13806,4602,13105),(1800,2592,1512,9577),(1,3,3,8),(2664,12528,8352,22393),(216,4176,2088,3529),(1650,1914,66,8911),(462,2442,2970,4555),(858,4818,4818,7921),(198,4158,4158,3961),(660,3660,7320,6661),(180,3720,3720,3541),(130,148,130,0),(63,261,99,0),(4675,5950,85,59246),(765,935,85,9691),(2550,3910,3910,34171),(3910,6205,6120,52531),(10540,23630,8500,138041),(112,86,413,0),(75,81,260,0),(39,44,138,0),(49,96,385,0),(199,231,722,0),(105,100,407,0),(574,472,2238,0),(875,1060,3079,0),(357,317,1244,0),(10416,13272,84,140869),(13020,18732,2016,178165),(924,1512,1596,13357),(11928,26544,11508,172369),(6534,7062,15378,110485),(110,89,517,0),(75779,103335,83,1100747),(75779,110224,83,1133864),(15604,22991,13446,228666),(58100,91715,43326,873659),(71961,119354,70135,1073938),(276888,599509,242443,4161704),(814,544,544,0),(1728,1249,1152,0),(495,333,333,0),(761,594,594,0),(87,947,435,0),(4,415,414,0),(122265,82365,79800,478801),(92625,63365,63365,362426),(32965,39805,35625,157606),(12350,44175,14725,83791),(4465,116850,38950,112386),(52536,65736,44000,262417),(4136,32824,19184,50513),(1320,68464,33792,67145),(5994,4050,81,27217),(57348,38232,29403,260254),(85212,112509,80838,475714),(1,2,2,7),(13284,130572,65286,182575),(324,33210,32967,32887),(1,1,0,6),(42328,49062,21164,242425),(21090,25086,1850,121731),(9990,50320,25604,98421),(2442,89466,29822,87025),(19564,20368,67,121941),(5025,6633,3685,32831),(11926,78658,50451,145391),(1943,55878,27939,53936),(11520,46680,70020,128521),(3420,23400,23400,44521),(240,22320,22320,22261),(4717,17490,53,52382),(2279,21359,42718,40440),(212,21359,21253,21148),(591,628,591,0),(369,429,420,0),(850,1088,1020,0),(790,1040,824,0),(66,106,84,0),(50,110,66,0),(474,1288,711,0),(843,2678,1323,0),(159,777,259,0),(13572,20793,10266,156166),(12528,16878,12354,135721),(49242,66033,49242,521566),(53157,72645,38280,564196),(52809,87522,58116,591601),(20010,44979,42630,254041),(7134,17574,9309,84391),(60204,195663,108228,753421),(576,864,72,7921),(2736,3744,72,37081),(15552,24336,17424,211681),(20808,36288,19872,284401),(29088,58176,38304,405721),(25200,57600,32040,349201),(1302,4914,42,33886),(504,4410,12558,19111),(200,212,642,0),(183,220,524,0),(546,706,1652,0),(26,37,95,0),(313,380,1252,0),(213,277,673,0),(518,719,1764,0),(29154,40248,36034,350193),(15330,23030,70,229601),(3850,6090,70,58801),(1,2,2,19),(418,2052,38,13137),(182,312,184,0),(63,128,84,0),(2465,3145,85,30771),(2125,3145,85,28136),(5270,6460,3400,64091),(5780,8160,3995,74036),(2550,3740,3910,32981),(7565,14365,7735,98771),(2210,6205,3910,32131),(4420,5576,10676,70177),(1,2,1,23),(1,2,2,22),(408,306,1632,8909),(1,2,3,23),(56,78,301,0),(78,54,282,0),(72,60,243,0),(36,80,194,0),(12936,16464,84,172117),(10584,13440,84,142381),(10500,14700,7812,141625),(7056,10416,2016,96769),(5874,6864,5676,96031),(480,480,2256,12133),(214,197,666,0),(236,206,830,0),(75779,103335,83,1094439),(48140,73953,83,726998),(56274,84411,37018,820041),(78352,123919,59096,1168558),(53248,61440,57344,950913),(1122,1356,3648,0),(408,544,1,0),(265,744,282,0),(29,252,171,0),(3,1,233,0),(39198,26132,25098,176721),(60536,42394,36284,278241),(64860,44462,43240,292905),(50196,43898,34310,243649),(80840,84506,57810,413225),(56400,85728,47376,324865),(27918,61946,31114,184241),(2162,14006,6110,23689),(1598,65142,21714,63545),(22188,14792,86,108705),(72842,52030,47816,360857),(38012,44032,28552,216721),(25026,33282,18146,150329),(14878,29498,17458,103545),(10750,28294,14706,81529),(9116,72498,24854,111457),(86,21414,10750,21329),(18252,12168,78,98593),(18252,14898,3198,103897),(54912,66378,37284,351313),(45318,70356,36894,311377),(12168,45162,31122,118249),(1716,21918,13494,33697),(234,20514,20514,20281),(5040,6230,2100,36401),(9170,13790,630,68321),(3710,16170,14910,44801),(980,8330,4900,15681),(210,17010,5810,16801),(2790,12462,13082,36457),(2170,19034,13206,37449),(310,14198,7006,13889),(1,3,3,12),(1998,12042,19062,34129),(486,5778,5778,11233),(54,5346,5346,5185),(506,2990,46,8905),(230,5474,10718,10489),(46,3910,4002,3865),(2000,2354,2531,0),(870,1305,1566,0),(278,387,377,0),(1780,3149,2670,0),(304,760,589,0),(557,1756,812,0),(690,3090,1035,0),(29370,32129,40317,253384),(84817,92560,96743,727754),(142578,166341,182183,1253032),(58740,73425,63457,527593),(113208,157886,211553,1078325),(55803,134123,93005,585443),(57760,69312,76,610585),(47196,59660,76228,500917),(77064,104044,81472,833873),(121296,167504,161728,1304161),(33060,79192,65512,395201),(1850,1850,8400,30564),(1446,1512,3856,0),(820,1148,2173,0),(831,1182,2247,0),(918,1071,2448,0),(361,454,1042,0),(441,504,1093,0),(589,728,1767,0),(50,94,139,0),(807,934,2276,0),(765,1020,1224,0),(446,782,727,0),(698,1349,953,0),(296,1047,582,0),(316,1329,443,0),(61952,69696,61952,582737),(34760,39776,44792,335105),(69520,88176,66704,675753),(34144,60192,60632,372065),(18216,42944,34232,206977),(8658,10730,74,100493),(27380,35594,74,325823),(33226,48470,57276,407149),(9768,13986,21164,122767),(184,368,1518,3879),(152,232,462,0),(491,577,1473,0),(69,119,211,0),(899,1221,2719,0),(214,244,728,0),(574,726,1701,0),(258,341,791,0),(676,798,2007,0),(328,678,1068,0),(607,675,553,0),(728,802,635,0),(184,433,276,0),(297,1016,410,0),(58203,72471,38628,607261),(45414,98397,75690,544186),(5184,6912,72,67321),(6912,10656,72,94321),(29376,46656,38016,398881),(10368,72,24192,144721),(342,342,2052,6301),(456,456,3306,9451),(378,378,4200,9466),(426,526,1441,0),(447,493,1261,0),(29154,40764,39474,346753),(69058,97696,80066,813217),(15330,23310,70,226801),(1960,2940,70,29121),(18690,31150,16590,277201),(26950,44450,46550,400401),(2052,2052,11664,39329),(1188,1188,9342,25953),(54,54,972,1777),(38,38,684,1233),(4675,5525,85,56781),(4675,5950,85,58736),(5780,8245,4420,73186),(204,153,1479,4455),(102,102,1224,2789),(102,51,408,2279),(61,47,231,0),(101,100,391,0),(226,226,792,0),(248,242,869,0),(4116,5460,84,55189),(1512,2520,84,21925),(12012,16884,1260,159517),(5808,6534,66,95239),(9438,10890,10164,154837),(576,2352,4464,15751),(583,390,388,0),(287,195,184,0),(404,275,274,0),(705,604,470,0),(282,333,278,0),(358,1245,415,0),(27,412,206,0),(15624,9858,93,78679),(21669,13020,13020,108253),(31992,23901,14043,170470),(31527,38967,14880,193348),(54498,68448,38874,334243),(14322,25017,15159,99604),(34503,93558,39432,273700),(2697,20274,8556,35155),(279,16554,5766,16462),(7056,4704,84,40069),(10836,12852,10836,73333),(49392,60480,25620,331633),(55860,86520,43512,404461),(8148,17892,11928,68041),(2604,12432,6216,29485),(8316,70980,28392,119449),(84,9744,4872,9325),(4200,3450,75,28351),(3675,3300,4050,25651),(21150,24075,26475,159526),(18300,21300,15525,139051),(5550,7650,5925,43876),(8550,13575,1875,68626),(1,3,3,11),(5250,33150,17175,73801),(2700,50700,25350,73351),(75,75,12900,12898),(7920,10032,66,69697),(2640,17688,11946,45145),(2442,25608,12804,46333),(264,10956,3762,10891),(5415,18981,9348,73108),(57,627,1026,1711),(285,3762,3306,7354),(285,19266,9519,18982),(1152,5952,5232,21394),(576,6048,8496,16417),(528,9024,9024,16993),(48,8688,8688,8641),(195,1950,39,5806),(39,3237,6513,6436),(39,6942,6942,6904),(155,188,258,0),(189,252,323,0),(52,130,121,0),(64,276,103,0),(7650,8730,9810,61021),(19350,24750,35550,163621),(9126,11154,78,87205),(5304,6864,3900,50233),(2886,3666,6162,28081),(6396,9126,12792,63805),(2028,4056,5070,22153),(9594,7878,15366,91885),(1170,78,2028,11545),(2904,4356,66,33793),(71,86,187,0),(80,100,221,0),(84,126,209,0),(213,330,539,0),(301,441,840,0),(299,350,751,0),(781,891,1663,0),(816,714,1071,0),(714,816,1428,0),(951,1093,1604,0),(2253,3004,3727,0),(747,1163,1494,0),(560,1839,1120,0),(110894,126736,126736,964939),(132788,154148,156551,1159315),(56070,80990,115789,540320),(44500,89979,73158,441975),(25992,31768,76,271701),(51984,63536,76,550317),(46208,57760,46208,482145),(46208,63536,83752,500917),(11704,13224,21508,128441),(163,225,517,0),(285,380,845,0),(676,899,2028,0),(827,1237,2481,0),(167,241,501,0),(161,418,533,0),(204,272,612,0),(323,413,1107,0),(462,628,1409,0),(98,254,369,0),(391,493,1088,0),(339,690,1267,0),(1065,1170,1551,0),(97,132,176,0),(411,588,723,0),(306,510,612,0),(176,481,440,0),(162,576,255,0),(54208,61952,61952,512513),(52272,59840,52536,490953),(91344,104016,76208,864249),(91256,121880,170896,924001),(15136,24640,30272,162009),(15688,19832,74,182337),(22718,27158,74,263663),(43438,58830,46176,509195),(19388,29822,33374,238799),(26714,43808,47804,332039),(660,3300,6600,13861),(120,3180,3300,4621),(46,2346,46,2941),(510,714,1785,0),(338,507,1175,0),(320,450,1098,0),(435,480,1225,0),(666,744,738,0),(171,204,254,0),(230,312,388,0),(152,456,341,0),(73,269,146,0),(23229,29406,7395,244471),(50112,62205,45762,518086),(16617,21663,14094,175741),(28623,42456,49677,318421),(21489,36366,41325,247951),(3456,4608,72,44641),(6624,10368,72,90001),(29376,46656,38016,395281),(36648,56016,89568,500761),(1653,3591,8436,29926),(456,2679,5130,10831),(114,57,1140,2611),(84,2016,42,3181),(300,306,978,0),(313,385,1038,0),(204,272,714,0),(91,106,294,0),(52632,66478,40936,599249),(15050,23030,70,221201),(35280,51450,75950,514641),(12460,16030,25620,180321),(594,2916,7560,14689),(1188,1188,10800,26817),(594,54,3672,12561),(38,684,38,1233),(2975,3740,85,36211),(4080,4845,85,49471),(4930,6545,5525,60521),(3995,5015,3570,48706),(7395,10540,5865,90611),(1224,1632,68,18973),(1224,1768,2652,19449),(1020,1292,1904,15913),(204,306,1581,4608),(102,408,408,2279),(12936,16464,84,168589),(3024,4368,84,41329),(7980,11760,8736,107353),(9072,13608,8904,120457),(3564,3960,66,58213),(4884,5742,6336,80389),(4422,5412,8118,74251),(103,174,437,0),(100,156,450,0),(531,360,306,0),(306,204,204,0),(285,196,190,0),(988,698,580,0),(1371,1489,1067,0),(1074,1532,900,0),(774,1671,774,0),(413,1599,533,0),(76,1144,572,0),(49404,32936,31188,282441),(76176,88872,50784,514741),(99636,128800,55660,698281),(34960,53544,23828,254841),(99176,217028,127512,843641),(54924,171304,72312,505081),(11592,69276,23828,135241),(1196,78936,26312,77741),(14268,11070,82,97171),(107584,121032,67240,813441),(54202,62566,50430,424761),(23206,35506,20746,193931),(45018,83394,33456,388681),(13284,32718,21812,130381),(10742,58712,29356,143911),(738,8118,3772,13941),(574,48544,24272,47971),(18936,21024,23256,165961),(28440,34704,18216,257401),(34992,49248,32400,325441),(13896,23544,20448,137881),(9432,34488,34848,128881),(3168,22032,23256,61921),(3312,80928,40464,118081),(15500,59272,19158,222371),(5332,38068,27218,103541),(2418,33976,17794,66341),(186,52266,17422,52081),(780,2548,780,12591),(1040,6812,4108,22971),(572,5772,5772,15601),(2132,43056,28704,83981),(364,30264,15132,29901),(462,2058,42,10181),(2604,20832,12138,72951),(966,12474,18228,35491),(294,12474,12474,24361),(42,42,11802,11801),(288,4192,32,12541),(64,8992,17984,17921),(32,9472,9472,9441),(240,291,492,0),(420,615,1206,0),(510,816,1088,0),(1616,3739,1616,0),(312,1138,397,0),(107653,124215,115934,789790),(49686,66248,99372,386387),(131586,154154,204022,980981),(55601,77259,112658,440441),(24115,48230,59605,215216),(1,3,2,9),(49686,132496,66248,390391),(29760,38400,72960,258721),(40000,52960,82320,350241),(11920,16160,26880,106481),(25600,44800,70400,249041),(8640,80,15360,76561),(38088,47610,69,373429),(10488,13041,69,103984),(232,58,58,2542),(510,714,1275,0),(2,3,14,0),(2,3,15,0),(1,1,13,0),(95,114,251,0),(34,42,87,0),(59,91,152,0),(67,90,170,0),(547,700,1499,0),(467,710,1289,0),(125,174,326,0),(238,306,595,0),(319,454,865,0),(517,627,1267,0),(399,532,1051,0),(304,323,427,0),(358,424,636,0),(255,459,595,0),(16,42,42,0),(11250,13050,11700,89641),(13500,17550,25650,113941),(15570,20970,31140,133921),(6210,9270,12240,54901),(7020,13500,15930,66601),(9126,11154,78,86893),(4368,5460,7644,41497),(7332,9126,14898,70513),(5304,7566,11310,52885),(2418,1950,3900,23245),(858,1320,66,10033),(25,30,86,0),(25,30,69,0),(178,217,421,0),(98,150,254,0),(35,56,103,0),(1530,2142,4080,0),(686,1029,1886,0),(250,298,699,0),(225,315,612,0),(306,459,969,0),(323,439,936,0),(472,679,1387,0),(204,272,578,0),(164,218,510,0),(350,486,1041,0),(345,467,1090,0),(537,924,1673,0),(1338,1590,2372,0),(2040,2550,3570,0),(1885,2706,3608,0),(1326,2142,2856,0),(434,1006,982,0),(46013,49484,89,392224),(49039,54201,70310,423463),(79210,102973,150499,728911),(92293,118014,184408,853867),(73425,103596,137861,693044),(77697,129495,167320,772877),(56070,123354,131275,590071),(20672,27968,76,221313),(51984,63536,76,548341),(22040,29716,51300,238109),(83524,113924,167048,904021),(30704,76,56088,335921),(10584,12285,63,133498),(5859,7560,10962,75349),(695,919,1965,0),(291,483,966,0),(139,278,469,0),(77,124,261,0),(94,139,288,0),(182,388,752,0),(851,1051,1426,0),(229,330,418,0),(544,775,1047,0),(75,186,147,0),(46640,53856,36784,438593),(63888,79024,103928,623393),(79376,102960,154880,797105),(5280,8800,12144,57289),(9250,11544,74,106709),(27380,35594,74,322715),(21534,28712,39664,253303),(46546,65712,79402,558405),(288,376,908,0),(297,401,1095,0),(282,423,960,0),(476,615,1481,0),(447,492,1256,0),(375,443,1085,0),(562,698,1990,0),(208,280,696,0),(38,1,174,0),(115,141,429,0),(69,101,252,0),(104,117,221,0),(886,1015,1235,0),(788,914,1187,0),(174,500,406,0),(189,503,252,0),(16095,24708,10092,179221),(13746,20271,31929,154861),(3024,3888,72,38521),(6336,10080,72,85681),(10368,13536,36864,138241),(798,798,3078,13411),(513,57,1710,8866),(221,289,816,0),(93,111,334,0),(218,207,632,0),(247,380,879,0),(20,1,63,0),(884,708,3053,0),(572,739,2005,0),(90,93,300,0),(26,30,89,0),(225,261,752,0),(102,81,342,0),(447,1023,960,0),(50052,60028,22102,549713),(51428,64414,41280,582049),(44634,63468,103802,533889),(6364,13244,16426,82561),(9288,15910,15652,108017),(22050,26950,70,307441),(2052,2052,9612,39329),(305,205,1016,0),(148,96,517,0),(58,48,260,0),(44,32,165,0),(166,152,574,0),(385,304,1378,0),(122,175,187,0),(24,36,48,0),(4080,4590,85,47941),(2295,3400,85,29496),(5440,6630,5355,64856),(850,1700,2125,11561),(1428,1836,3128,22101),(2176,2720,4352,33729),(884,1224,1768,13873),(51,51,357,1140),(44,56,188,0),(58,82,252,0),(12,12,48,0),(196,264,949,0),(86,175,372,0),(57,131,114,0),(12936,16464,84,167833),(5040,5964,84,65017),(15792,21924,8988,205885),(4356,5082,66,71479),(6534,7986,13794,109099),(2046,2706,4224,34651),(50,71,259,0),(72,61,281,0),(652,451,437,0),(1515,1022,1004,0),(3348,2341,2123,0),(2880,3489,2226,0),(948,1556,924,0),(2186,3619,2186,0),(1796,4809,2061,0),(435,1881,627,0),(68,1332,600,0),(24843,16562,91,157158),(80080,52143,55874,506507),(119028,89999,62426,786787),(77532,89453,79534,598599),(372645,438893,223587,2856855),(29393,41314,20202,234235),(210574,318773,111930,1714714),(47320,83720,44408,408409),(217854,544635,308763,2144143),(95641,336336,144144,1008008),(7553,70616,28574,126127),(2821,171990,57330,169170),(34240,28320,80,269281),(140160,152080,87600,1190641),(137520,166480,82640,1224961),(104800,133680,66240,926641),(120960,167360,102720,1119361),(117920,190160,98800,1117601),(115920,262480,91760,1193281),(21680,126400,63200,314161),(10000,120880,56800,212961),(1360,104320,52160,102961),(31119,35811,69,320299),(13662,18423,18837,147247),(24357,118680,94944,402271),(17595,137655,86457,335479),(5796,170844,85422,250471),(10440,31958,5220,159611),(25636,112346,34684,433291),(5800,49474,36018,139723),(5162,79808,39904,149293),(174,38454,12934,38281),(1081,3666,47,21836),(3196,13489,6392,67310),(12408,80182,31584,294251),(2491,33511,33511,93061),(4465,88830,59220,173196),(799,60254,30127,59456),(3312,20232,36,101069),(3168,31320,23400,114907),(2232,43272,64908,128701),(612,23976,23976,46729),(500,14600,25,43781),(75,8150,16375,16226),(25,25,5250,5248),(240,199,452,0),(489,425,850,0),(447,504,1043,0),(765,918,1785,0),(763,1304,1919,0),(1048,1834,2418,0),(131,329,397,0),(510,1734,612,0),(91091,107653,190463,673674),(73164,86632,152152,548549),(90363,120484,220584,708709),(83083,104832,196196,646647),(62790,96369,180271,531532),(12194,17654,28756,100101),(44499,79170,118755,390391),(19200,25600,80,165441),(10960,15200,34800,97681),(2720,80,4320,23761),(11040,13938,69,109297),(805,1009,2386,0),(764,1063,2394,0),(92,137,320,0),(543,855,1860,0),(19200,32000,130241,0),(2,5,14,0),(75,86,216,0),(44,57,138,0),(90,142,312,0),(39,59,133,0),(684,952,2038,0),(736,1053,2244,0),(261,367,954,0),(477,690,1456,0),(423,666,1362,0),(212,349,636,0),(318,436,931,0),(140,184,406,0),(204,306,714,0),(644,856,1856,0),(826,1299,2407,0),(414,516,929,0),(105,136,240,0),(179,290,389,0),(255,408,595,0),(66,139,156,0),(69,135,170,0),(51,1,68,0),(7740,8730,90,60301),(12060,15570,23130,100621),(10350,13590,25470,88741),(12060,15660,22320,102241),(1350,1890,3690,12061),(13320,16920,26550,113581),(8190,11970,18630,73441),(6750,11250,15570,62281),(2028,2808,78,19657),(2106,2964,6396,20905),(127,167,381,0),(994,1198,2804,0),(1020,1428,3264,0),(877,1398,2783,0),(14700,24500,144481,0),(444,592,1298,0),(112,163,344,0),(244,222,444,0),(668,961,2072,0),(814,1221,1840,0),(1296,2059,3024,0),(306,1,408,0),(55447,63368,89,474371),(63368,79210,89,566931),(19936,25632,40139,179336),(82681,107601,200161,760150),(116323,152457,261393,1079482),(55269,79922,137238,535692),(69954,104931,172660,688416),(8208,11856,76,88921),(12692,17860,39292,139309),(612,816,1632,0),(1044,1617,3583,0),(964,1258,2869,0),(918,1428,2958,0),(2,3,18,0),(109,156,342,0),(134,189,442,0),(272,374,850,0),(358,621,1303,0),(358,450,1055,0),(292,428,942,0),(14,1,48,0),(80,96,262,0),(66,98,231,0),(217,297,504,0),(806,1209,1740,0),(765,1224,1785,0),(486,821,1134,0),(134,368,401,0),(30976,38720,88,296913),(16896,24464,88,172481),(32560,40304,58432,316625),(47168,56848,104544,464465),(7744,13112,20240,85009),(16428,21904,74,191661),(24790,30488,74,287491),(6660,10064,30044,83917),(4440,6660,11914,54909),(6438,10730,20128,82881),(291,415,1135,0),(479,646,1575,0),(431,622,1575,0),(306,510,1122,0),(34,1,136,0),(80,105,313,0),(281,361,956,0),(96,120,351,0),(64,124,216,0),(887,852,3060,0),(486,730,1827,0),(112,113,424,0),(17,16,63,0),(81,100,427,0),(34,31,129,0),(1212,1128,4688,0),(342,391,353,0),(296,432,572,0),(7656,11136,87,83521),(15051,23055,44631,170956),(10368,13824,72,133921),(7200,10080,16704,94681),(5472,8208,15192,74161),(3024,5040,8928,42121),(764,613,2699,0),(356,333,1298,0),(76,75,274,0),(38,55,146,0),(76,114,372,0),(427,576,1776,0),(274,327,390,0),(539,854,1197,0),(911,1427,1996,0),(555,1023,1295,0),(29584,36980,86,324737),(12212,14448,86,133473),(28724,35604,57706,321297),(25972,36722,69574,307537),(39474,57018,115498,479537),(7350,9800,70,102481),(14700,19600,70,207201),(12250,17150,36750,177521),(6440,9660,18270,95201),(400,531,1495,0),(239,325,1004,0),(80,95,332,0),(16,17,71,0),(84,79,326,0),(138,162,288,0),(120,180,243,0),(94,167,233,0),(75,150,164,0),(1870,2040,85,21761),(4590,7565,11475,60436),(3400,5270,8670,44541),(3570,5355,8160,46156),(2975,5100,7650,39866),(1632,2176,68,25025),(1360,1904,4080,21421),(57,97,245,0),(20,28,92,0),(198,236,788,0),(118,102,518,0),(103,122,155,0),(237,312,491,0),(9408,11760,84,117937),(12936,16464,84,165061),(8400,12348,16716,111889),(858,1254,66,14455),(1320,1650,4158,22375),(167,214,756,0),(118,180,536,0),(211,130,98,0),(204,136,136,0),(341,249,210,0),(541,433,393,0),(193,160,151,0),(432,500,307,0),(210,301,140,0),(291,571,335,0),(164,472,205,0),(35,172,62,0),(13,230,115,0),(11250,7290,90,78301),(4410,3870,5670,34381),(7920,6660,3690,59761),(9360,10530,7380,78301),(12150,14760,6840,104581),(22950,28980,19260,198361),(35190,48330,22410,312121),(10350,15840,6930,92881),(40410,64530,19080,364861),(19980,79740,34110,238681),(270,5940,1980,8101),(630,31050,10350,30421),(6942,7566,5616,66769),(11232,13572,11934,113725),(10686,13962,3744,111073),(13260,18564,7956,137905),(8736,12714,3354,92197),(3666,5928,3198,39625),(15210,38142,13962,179401),(702,5382,3588,14509),(1716,11544,6630,29485),(2652,30498,9984,47581),(156,9984,5070,9829),(1,3,2,16),(8910,33594,15774,141337),(2640,13662,11418,49765),(1848,17886,9570,40921),(726,15444,7722,22441),(864,2754,864,16333),(1458,5670,1458,28189),(1242,8478,1512,28273),(594,6804,5400,19225),(378,6696,3348,12637),(54,3402,1134,2917),(462,2142,42,12721),(798,4410,798,21937),(672,6636,1260,22081),(294,5334,5334,15121),(294,7518,4914,14449),(84,42,2352,4681),(330,3150,30,15685),(270,4830,1740,16081),(30,1230,1920,3661),(30,1740,1770,3481),(18,1962,18,5881),(18,18,2106,2101),(18,18,2142,2137),(118,118,290,0),(240,267,614,0),(56,75,149,0),(121,186,251,0),(7020,7830,90,54361),(9450,12150,90,77941),(4680,6660,14670,40861),(2520,3510,8640,22501),(5226,5772,78,48361),(5070,7098,17238,50701),(2886,3588,8580,28705),(1950,2496,3588,18877),(1170,1716,2262,11545),(1,1,0,11),(79,111,220,0),(26,38,103,0),(137,211,459,0),(266,334,866,0),(825,1221,2961,0),(890,1424,2798,0),(394,639,1276,0),(322,465,1158,0),(510,816,1785,0),(186,282,759,0),(97,145,295,0),(378,572,1357,0),(195,231,645,0),(50,75,225,0),(71,91,241,0),(116,106,440,0),(551,493,986,0),(1194,1336,2985,0),(1368,1593,3648,0),(620,986,1690,0),(31595,41207,89,282309),(55447,71289,89,498668),(45479,61143,125045,422306),(65326,88377,195978,622467),(34656,40432,76,359633),(24928,32452,82384,271701),(15352,19988,30704,165985),(5624,8436,10792,61257),(786,1182,2780,0),(703,1013,2302,0),(243,345,894,0),(289,476,1156,0),(176,258,704,0),(159,233,614,0),(196,312,770,0),(42,55,150,0),(90,97,282,0),(804,792,2469,0),(564,478,1815,0),(18,48,112,0),(16,15,64,0),(50,75,305,0),(9,15,36,0),(1110,1108,4504,0),(405,684,1080,0),(638,913,1540,0),(204,357,510,0),(4928,6072,88,46817),(19712,21472,88,182953),(44616,55616,99880,436129),(8584,11026,74,99975),(9176,11470,26714,108781),(3774,5180,7548,45067),(357,612,1428,0),(176,264,693,0),(144,180,450,0),(51,53,194,0),(346,314,1218,0),(306,220,1114,0),(56,63,224,0),(22,21,83,0),(46,84,220,0),(389,491,1543,0),(452,508,902,0),(441,603,1120,0),(352,524,929,0),(272,476,782,0),(524,892,1222,0),(86,212,226,0),(13311,16095,87,135721),(8700,14094,30885,100486),(17574,26361,50460,201841),(11397,18096,31320,132676),(10368,12096,72,130321),(6912,8640,22464,90361),(101,136,461,0),(299,381,1138,0),(250,262,1012,0),(78,144,300,0),(408,501,2016,0),(219,321,1147,0),(126,188,566,0),(48,72,207,0),(72,87,298,0),(7,13,34,0),(221,337,866,0),(63,70,238,0),(135,236,357,0),(1071,1530,2856,0),(527,826,1358,0),(205,375,516,0),(26918,36980,75594,315105),(32508,48074,117648,402481),(11352,17028,30186,138289),(25456,37324,63898,309601),(10320,15308,21328,122465),(12740,14560,70,174721),(8680,6230,20230,123201),(345,549,1500,0),(326,344,1325,0),(39,45,180,0),(57,99,276,0),(15,15,65,0),(193,229,744,0),(127,127,557,0),(82,102,130,0),(32,39,93,0),(79,115,209,0),(114,171,264,0),(18,37,44,0),(12,30,30,0),(2975,3825,85,35106),(2975,3825,85,35531),(3995,5185,10285,48621),(1020,1292,3196,16049),(87,82,377,0),(42,47,191,0),(104,104,483,0),(118,139,543,0),(51,112,263,0),(219,282,530,0),(130,188,321,0),(8232,10584,84,103573),(5712,6888,84,71569),(5880,8232,17640,78121),(1782,1980,5544,30295),(89,95,427,0),(104,91,507,0),(918,612,1,0),(925,585,566,0),(2038,1384,1346,0),(3015,2379,2031,0),(3134,3939,2156,0),(659,1104,598,0),(3514,8404,4989,0),(1809,5852,2508,0),(439,2229,743,0),(85,1578,704,0),(36757,49128,49484,365613),(86419,119883,122731,881635),(136348,191172,111072,1328237),(356445,530707,229709,3535793),(181382,453010,132610,2036321),(19313,61054,35422,242971),(98078,463868,191795,1293527),(6675,67907,28569,118015),(8722,201941,65860,193220),(57760,63536,76,631333),(45904,52744,76,515737),(42256,48640,76,481157),(46056,61408,31312,530557),(27892,37848,5928,324065),(72352,107464,58444,852645),(104880,164388,55252,1255749),(55784,119624,58140,713337),(13224,58140,43168,219337),(19836,137408,68704,352717),(26296,276260,110504,484121),(2660,76,53428,106822),(19404,94059,48510,380108),(19278,113715,97776,425062),(4725,50841,46620,140869),(3843,77364,24507,94186),(3450,11100,50,77494),(850,3950,8500,23531),(7300,33850,3650,169105),(17250,111850,39900,438829),(11800,140950,106450,419901),(4150,80200,40100,152101),(3600,50,35800,107329),(1295,8214,37,49180),(1739,13024,3478,65027),(6882,77478,28564,284337),(407,10027,10027,28861),(1776,28638,29378,85671),(1008,16560,24,82759),(984,25608,17904,93965),(432,17448,34896,69577),(216,24,17496,34984),(1,1,1,70),(1,1,1,71),(1,1,1,73),(811,973,1578,0),(801,956,2038,0),(1095,1394,3189,0),(286,520,960,0),(25899,34265,89,231401),(55447,71289,89,496354),(46102,67462,150588,439661),(73069,107334,210129,703457),(11036,18779,41385,118015),(11400,13680,76,118561),(382,573,1492,0),(1020,1632,4488,0),(460,839,1968,0),(377,565,1434,0),(507,845,1989,0),(190,297,768,0),(95,149,380,0),(346,472,1225,0),(320,514,1350,0),(152,228,643,0),(39,60,148,0),(376,377,1333,0),(49,140,207,0),(62,93,260,0),(32,46,125,0),(50,142,235,0),(210,409,1003,0),(919,1057,2261,0),(344,499,981,0),(416,680,1299,0),(510,918,1734,0),(20944,25872,88,198353),(30976,42592,88,306769),(35024,48928,78848,351121),(14080,22088,41272,149073),(19360,30976,65824,212521),(8360,15224,29568,96097),(8214,10952,74,95831),(146,219,561,0),(137,306,700,0),(380,607,1516,0),(102,1,408,0),(154,219,584,0),(285,458,1235,0),(73,130,309,0),(48,1,180,0),(259,482,971,0),(78,120,329,0),(102,204,459,0),(33,45,123,0),(37,49,153,0),(9,18,39,0),(113,154,418,0),(118,161,465,0),(8439,12528,87,91351),(20184,27753,87,215326),(10005,16443,45066,116581),(4872,9831,20097,62641),(422,592,1779,0),(358,478,1604,0),(204,211,821,0),(686,783,2736,0),(270,238,1094,0),(118,185,530,0),(90,136,383,0),(17,20,72,0),(178,254,718,0),(82,84,331,0),(321,477,729,0),(863,1313,2589,0),(516,860,1631,0),(64,115,227,0),(22876,29584,86,254561),(4550,5950,70,63281),(685,803,2769,0),(93,135,467,0),(145,249,725,0),(87,116,370,0),(27,40,125,0),(158,254,704,0),(37,64,185,0),(68,84,196,0),(66,90,162,0),(31,44,93,0),(11,18,37,0),(42,78,168,0),(52,86,142,0),(3400,4675,85,40716),(1530,2040,85,18361),(3060,4420,9350,38251),(136,204,68,2109),(476,680,1428,7481),(20,30,105,0),(33,49,165,0),(70,94,350,0),(42,68,225,0),(426,273,294,0),(464,368,303,0),(385,350,293,0),(1276,1401,1222,0),(167,224,164,0),(1068,1551,588,0),(1783,3260,1163,0),(637,1514,1030,0),(888,3069,1332,0),(153,852,288,0),(16,554,400,0),(43032,52976,87560,473705),(64152,71280,30008,633249),(18744,22880,16104,195889),(57640,82544,18568,632633),(41624,56144,35816,440441),(121264,165264,54736,1276353),(45320,73568,24200,496497),(48664,126456,44704,599985),(10560,36696,21032,146609),(1760,9416,4664,26489),(264,25080,8360,22177),(2728,88,16720,50037),(27380,35594,74,352759),(3774,5106,74,49729),(26418,38554,3552,344989),(5550,9694,5032,76147),(11618,50468,20128,197975),(18870,86580,62752,338773),(9694,71336,35668,184927),(222,11100,2664,8401),(11820,44160,28860,243293),(5460,27780,12540,116845),(17400,120300,96240,439741),(2400,26280,13140,60901),(4260,60,23160,92499),(46,230,46,1429),(3772,17434,3772,104441),(1518,8740,1518,43569),(8464,68632,17940,257349),(92,4554,2484,8695),(2024,6164,21620,68657),(1504,12128,32,72675),(1216,12128,1216,60565),(1248,18400,6624,67481),(288,3328,6528,18411),(160,32,3168,9465),(90,3420,18,17081),(144,6948,6948,27777),(18,72,1908,3809),(1,1,1,204),(1,1,1,207),(1,1,1,211),(98,131,350,0),(270,444,958,0),(500,750,1837,0),(57,93,228,0),(279,508,1016,0),(6160,8624,88,60369),(30976,42592,88,304921),(35024,48928,115984,354817),(35024,48928,94864,354817),(26048,39072,100144,278433),(6160,9240,22352,65913),(19536,33176,75328,219913),(15576,14432,39336,160777),(5624,6882,74,65269),(5476,8214,10952,65269),(363,520,1412,0),(343,540,1523,0),(366,600,1604,0),(88,142,440,0),(106,238,853,0),(143,209,598,0),(68,127,336,0),(405,453,1812,0),(225,340,1093,0),(145,257,725,0),(37,61,178,0),(10,18,48,0),(110,147,467,0),(97,172,463,0),(402,561,1358,0),(294,413,1037,0),(348,563,1341,0),(441,728,1764,0),(14964,19401,87,154426),(19923,26883,78735,217936),(11745,18183,43587,135286),(5184,6912,72,66601),(339,454,1674,0),(193,256,933,0),(75,132,366,0),(505,698,2514,0),(53,95,285,0),(49,74,245,0),(21,42,113,0),(115,165,534,0),(34,1,187,0),(289,433,964,0),(248,348,892,0),(277,410,963,0),(245,411,959,0),(23392,30100,86,258689),(29756,42140,122980,353633),(8342,14448,33970,105953),(210,402,1119,0),(141,268,712,0),(52,76,276,0),(16,33,92,0),(76,97,411,0),(85,153,459,0),(68,88,262,0),(75,107,268,0),(42,66,156,0),(23,39,100,0),(2210,3060,85,26351),(3400,4675,85,40886),(3740,5100,14110,46411),(3400,4505,13685,42586),(1530,2550,5440,20231),(27,48,153,0),(14,28,84,0),(246,157,155,0),(1320,1744,767,0),(1032,1271,701,0),(672,1008,456,0),(1598,2524,1245,0),(738,1925,1107,0),(598,2289,981,0),(228,1335,467,0),(33,492,164,0),(27753,35322,87,331036),(6438,7221,6786,70471),(10266,11832,2523,113536),(9570,14268,10875,118756),(40107,53505,12528,458491),(33582,48720,17748,401071),(15834,23751,14964,187921),(35061,56115,38628,431086),(55332,121974,41064,705571),(29841,87348,24186,402376),(43239,173391,93786,650326),(33408,176001,71253,494596),(2262,22968,8352,37981),(3456,5184,72,51481),(4968,21600,6480,87571),(21600,81936,79632,398251),(8949,30837,20406,200476),(1083,5358,8208,31171),(11058,63612,18525,257431),(3648,1995,19266,80161),(399,798,1767,8626),(741,57,3306,16336),(42,252,42,1606),(2058,11592,2058,69406),(336,2310,168,11431),(1764,17262,4284,63271),(504,1512,4242,16861),(648,7452,27,44641),(54,783,108,3856),(540,7452,7452,37201),(162,27,3942,11791),(1,1,1,78),(1,1,1,79),(479,614,1916,0),(246,352,946,0),(237,368,1010,0),(157,262,629,0),(14181,19488,87,147901),(12615,17661,55506,139201),(15138,22707,68121,170956),(2871,4437,10788,33061),(5394,10353,26535,68296),(310,354,1637,0),(50,50,276,0),(365,503,2039,0),(90,114,487,0),(54,69,285,0),(12,1,60,0),(98,135,541,0),(28,1,124,0),(122,208,502,0),(35,48,115,0),(253,368,943,0),(41,70,157,0),(20210,26918,86,224289),(14190,23134,65704,173377),(18490,25886,73960,227041),(9288,8256,34142,113521),(224,443,1203,0),(84,1,378,0),(30,43,186,0),(17,32,94,0),(4,1,22,0),(23,29,110,0),(42,63,160,0),(77,114,308,0),(21,36,81,0),(2975,4250,85,35871),(2550,3825,11475,32641),(510,680,1955,6631),(23,35,146,0),(40,66,236,0),(216,237,614,0),(49,82,230,0),(64,106,226,0),(83,113,370,0),(582,612,1562,0),(464,517,1618,0),(199,251,691,0),(746,596,131,0),(1279,986,986,0),(390,348,341,0),(660,760,663,0),(1555,2167,1051,0),(384,639,386,0),(595,1435,414,0),(301,852,497,0),(180,717,333,0),(345,2430,810,0),(29,1,107,0),(5762,6106,86,66737),(40678,48074,86,496737),(34142,41022,86,424497),(40678,55470,86,533889),(13674,17114,13674,169249),(23478,34744,16942,309601),(39474,57018,25198,502241),(44634,67424,20898,577921),(16082,27950,11696,213969),(74992,178106,50482,1034065),(50310,158154,44892,734785),(16254,85054,39646,275201),(23220,94686,75766,381281),(1,3,2,19),(13160,44870,12670,239793),(24150,104510,31570,448081),(7236,25866,3834,183745),(3564,15174,9774,94289),(7128,34614,12474,184561),(14688,93636,27432,378497),(270,5130,1782,8721),(874,5510,38,38433),(114,950,1254,5569),(2090,17062,2090,85201),(228,1558,1558,9217),(1,1,1,163),(1,1,1,166),(53,74,244,0),(554,763,2645,0),(693,972,2674,0),(259,374,959,0),(22188,29584,86,244929),(1634,2150,8428,19265),(17372,20468,74734,201585),(32164,20554,89612,352945),(15738,15738,54868,184385),(5246,7138,20898,66049),(317,462,1695,0),(40,90,244,0),(21,1,127,0),(21,35,126,0),(32,56,175,0),(42,63,195,0),(15,26,80,0),(42,66,168,0),(43,60,172,0),(1190,1530,85,13941),(1275,1700,6375,16066),(1700,1955,6375,20911),(1700,765,6290,20231),(1020,1020,3825,12751),(680,595,2550,8586),(680,680,2550,9011),(42,72,246,0),(30,48,174,0),(225,265,819,0),(166,239,630,0),(223,288,926,0),(73,122,315,0),(641,1197,5261,0),(876,1326,3710,0),(720,1024,2554,0),(600,875,2421,0),(612,763,2304,0),(367,503,1454,0),(233,317,955,0),(44,77,180,0),(594,700,1939,0),(386,554,1402,0),(346,461,1452,0),(107,81,58,0),(185,209,137,0),(97,129,72,0),(68,97,68,0),(182,276,128,0),(189,345,136,0),(196,504,154,0),(136,413,238,0),(103,462,198,0),(61,393,131,0),(12,1,54,0),(3400,3995,85,43861),(4675,5950,85,62816),(3400,4250,85,45901),(4675,6800,85,67066),(3825,5355,3315,52531),(2125,3060,1190,29581),(5950,9180,2975,82281),(5270,8670,1190,74291),(8075,14535,6715,116111),(19125,40375,14025,279821),(7735,19805,5695,115601),(7905,25160,9010,123506),(1,3,3,17),(3128,11016,4216,62187),(408,1224,1428,8263),(867,2754,51,24498),(918,3774,1734,27167),(663,2856,2856,19772),(238,1904,34,13210),(1,1,1,62),(1,1,1,63),(1,1,1,65),(1,1,1,66),(27,51,192,0),(30,42,147,0),(81,114,347,0),(34,47,142,0),(26,46,124,0),(1785,1785,7565,21506),(850,680,3655,10286),(34,62,204,0),(10,20,69,0),(159,230,825,0),(184,293,879,0),(206,285,858,0),(55,110,261,0),(389,484,2460,0),(289,473,1519,0),(523,691,2194,0),(453,563,1657,0),(611,652,2284,0),(156,264,873,0),(89,120,345,0),(312,386,1458,0),(487,652,2097,0),(37,52,136,0),(131,102,1,0),(455,536,253,0),(636,863,303,0),(347,510,173,0),(600,985,601,0),(193,530,215,0),(382,1239,708,0),(162,721,354,0),(119,816,272,0),(12936,18816,84,196057),(6468,9996,84,100801),(11256,17136,5376,169597),(10836,20160,4620,169597),(28392,71064,27048,464437),(9912,28560,9912,161785),(6216,21840,7896,102817),(240,912,48,7939),(384,1632,1632,12817),(1,1,1,41),(216,284,1059,0),(71,92,365,0),(243,300,991,0),(145,167,503,0),(875,1071,3642,0),(698,1205,4551,0),(1836,2074,6868,0),(308,466,1322,0),(680,772,2483,0),(536,546,2321,0),(217,223,818,0),(427,569,1935,0),(248,303,969,0),(23,39,86,0),(2522,3146,3472,0),(1494,2151,1211,0),(1832,2597,1228,0),(5268,7972,3471,0),(896,1531,826,0),(1239,2865,947,0),(1139,3030,1010,0),(2390,8089,4780,0),(1878,8589,3756,0),(1018,6999,2333,0),(36603,53452,83,585068),(63163,95616,83,1029782),(75779,124002,83,1275794),(42330,71961,53867,708074),(52373,99766,29963,875236),(136452,306436,102920,2333961),(195465,493850,190236,3360588),(141764,427035,110224,2400195),(1,3,2,25),(1919,2206,9068,0),(1587,1791,6802,0),(484,586,2639,0),(516,582,2415,0),(561,568,2347,0),(256,278,1086,0),(632,717,259,0),(661,782,907,0),(1234,1798,423,0),(1577,2621,1043,0),(1836,4275,1120,0),(341,955,301,0),(951,3521,2083,0),(732,3611,1611,0),(357,2601,867,0),(26732,42886,82,469861),(36982,63878,82,669121),(6478,11808,6478,116441),(37556,74456,13202,664201),(49118,103156,39442,893801),(63796,151700,50594,1163581),(68798,192782,66830,1266901),(50430,171462,33620,902001),(1,1,1,61),(435,447,2418,0),(149,180,772,0),(210,213,1105,0),(536,726,386,0),(663,867,1,0),(1326,1734,1,0),(1670,2270,3420,0),(221,289,1,0),(233,349,122,0),(497,1324,394,0),(1326,1836,1,0),(1378,2186,622,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xe0010001300000000000000000000000000000000000d000f0012001300150000000000000000000000000000000e00110012001400160017000000000000000000000000001000110013001500160018001a0000000000000000000f001000120014001500170019001a001c000000000000000f001100130014001600180019001b001d001e00000000001000120013001500170018001a001c001d001f0021000f001100120014001600170019001b001c001e002000210023,0x0,0⟩,
  ⟨[3],0x19,0x0,0⟩,
  ⟨[4],0x34403070289024b020d01cf01910153011500d70099005b001d,0x52800140000000008000000000000000000000000000000000000000000,0⟩,
  ⟨[26,4],0xd,0x0,2⟩,
  ⟨[27,4],0xd,0x0,2⟩,
  ⟨[28,4],0xd,0x0,2⟩,
  ⟨[29,4],0xc,0x0,2⟩,
  ⟨[30,4],0xc,0x0,2⟩,
  ⟨[31,4],0xc,0x0,2⟩,
  ⟨[32,4],0xb,0x0,2⟩,
  ⟨[5],0x16c41686164800000000000000000000000000000000160415c61588154a14cd000000000000000000000000000014851447140913cb138e131000000000000000000000000012c61288124a118c110f1091101400000000000000000fc30f870f490ecb0e4d0dd00d520cd50c570000000000000c040bc80b8a0b0c0a8e0a11099309160898081a0000000007c60789074b06cd064f05d2055404d7045903db035e030602c8028b024d020f01d101930155011800da009c005f0021,0x16600b20023002c4016000af002400048002010ae0035001f000900010000900040115a006a003e0012001583821280800084c0200021380800085015600aa0024001200042301000109004000425010001098040004270100010a02a400d200480008000844020002118080008480200021280800084c020002138080008501500069003480040004210100010880400042301000109004000425010001098040004270100010a029c0044000500000000000000000000000000000000000053001a00,0⟩,
  ⟨[21,5],0x20401c60188014a010c00ce00900012,0x10000a0005000280014000a0005000000000d,10⟩,
  ⟨[21,21,5],0x8,0x0,11⟩,
  ⟨[22,21,5],0x8,0x0,11⟩,
  ⟨[23,21,5],0x7,0x0,11⟩,
  ⟨[24,21,5],0x7,0x0,11⟩]
def gateData1 : Array RowGate := #[
  ⟨[25,21,5],0x7,0x0,11⟩,
  ⟨[22,5],0x1c501870149010b00cd008f0011,0x4000280014000a0005000280000f,10⟩,
  ⟨[22,22,5],0x7,0x0,17⟩,
  ⟨[23,22,5],0x7,0x0,17⟩,
  ⟨[24,22,5],0x7,0x0,17⟩,
  ⟨[25,22,5],0x7,0x0,17⟩,
  ⟨[23,5],0x1850147010900cb008d004f0011,0x280014000a00050002800140,10⟩,
  ⟨[23,23,5],0x7,0x0,22⟩,
  ⟨[24,23,5],0x7,0x0,22⟩,
  ⟨[24,5],0x146010800ca008c004e0010,0x10000a00050002800140,10⟩,
  ⟨[24,24,5],0x6,0x0,25⟩,
  ⟨[25,5],0xd,0x0,10⟩,
  ⟨[26,5],0xd,0x0,10⟩,
  ⟨[27,5],0xd,0x0,10⟩,
  ⟨[28,5],0xc,0x0,10⟩,
  ⟨[29,5],0xc,0x0,10⟩]
def gateData2 : Array RowGate := #[
  ⟨[30,5],0xc,0x0,10⟩,
  ⟨[31,5],0xb,0x0,10⟩,
  ⟨[32,5],0xb,0x0,10⟩,
  ⟨[6],0x1ac61a881a4b000000000000000000000000000000001a0519c7198a194d18d000000000000000000000000000001886184a180c178f16d1161300000000000000000000000015c9158b154e15101452139412d600000000000000001286124a120c11cf115110d310550f970ed80000000000000e890e4b0e0d0dcf0d510cd30c160b580ad90a1b0000000009c8098c094f08d208120755069705d9051a045c039e0345030b02cd0250021301d401950157011900db009d005e0020,0x19400c9003f00320018e00c6002100108018a78c4006180308008400c13821001f4e020781600090a041118000bf003580118008c007d28081805800240810380b00048302080be005e801ac00d6004600080e04800204812000816048002068bc580b00048102078bb005d00120008c0012000808048002030120008102e550240010285c2e0480020601200081c2dda16c006a00240012000427812000802085102400100c10a6048002028215409000407042b812000812085902400102c10b604800206821745a802d0000a000500001600000000000000000000000000000000000000,0⟩,
  ⟨[17,6],0xd010c830000000000000000000000000000000000000c410bc30b450a8700000000000000000000000000000a410a03098509070809074a0000000000000000070106c306850647060905cb054d04cf041100000000000003c403860348030a02cc028e0211011400920014,0x12c009e004b0819800d0006608340019860d800681033140a0005000220014080880050403c0011080a0c0f0703c0011100a100b00058002800688005c002e001d006818074019e702300671e33501980022000280014000a000500028032ce000000028009c001000000003000000008,35⟩,
  ⟨[17,17,6],0x10400c60088004a000c,0x35001a600d20000000000,36⟩,
  ⟨[17,17,17,6],0x5,0x40,37⟩,
  ⟨[18,17,17,6],0x5,0x40,37⟩,
  ⟨[19,17,17,6],0x5,0x40,37⟩,
  ⟨[20,17,17,6],0x5,0x40,37⟩,
  ⟨[18,17,6],0x10400c60088004a000c,0x35c01ac00d50000000000,36⟩,
  ⟨[18,18,17,6],0x5,0x40,42⟩,
  ⟨[19,18,17,6],0x5,0x40,42⟩,
  ⟨[20,18,17,6],0x5,0x40,42⟩,
  ⟨[19,17,6],0x10300c500870049000b,0x36801b200d80000000000,36⟩,
  ⟨[19,19,17,6],0x5,0x40,46⟩]
def gateData3 : Array RowGate := #[
  ⟨[20,19,17,6],0x4,0x40,46⟩,
  ⟨[20,17,6],0x9,0x0,36⟩,
  ⟨[21,17,6],0x9,0x0,36⟩,
  ⟨[22,17,6],0x8,0x0,36⟩,
  ⟨[23,17,6],0x8,0x0,36⟩,
  ⟨[24,17,6],0x8,0x0,36⟩,
  ⟨[25,17,6],0x8,0x0,36⟩,
  ⟨[26,17,6],0x7,0x0,36⟩,
  ⟨[18,6],0xc410bc300000000000000000000000000000000000000000b430a8509c6000000000000000000000000000000000982090508470749064a0000000000000000000006020544050604c8048a040c038e031000000000000002c102860247020901cb018d014f011000910013,0x36001fc00d80844001b02134008808360c2680110306c2811000f00044204c001e040888098003c1811186f9010c004c081e140890130001c000b0816060e401bc001d001180374b04600dc34118036cf0080022001100014000a0005000280014000000002400000005,35⟩,
  ⟨[18,18,6],0x10300c500870049000b,0xc000600e00000000000,56⟩,
  ⟨[18,18,18,6],0x5,0x40,57⟩,
  ⟨[19,18,18,6],0x5,0x40,57⟩,
  ⟨[20,18,18,6],0x4,0x40,57⟩,
  ⟨[19,18,6],0xc400860048000a,0x600030000000000,56⟩,
  ⟨[19,19,18,6],0x4,0x40,61⟩,
  ⟨[20,18,6],0x9,0x0,56⟩]
def gateData4 : Array RowGate := #[
  ⟨[21,18,6],0x8,0x0,56⟩,
  ⟨[22,18,6],0x8,0x0,56⟩,
  ⟨[23,18,6],0x8,0x0,56⟩,
  ⟨[24,18,6],0x8,0x0,56⟩,
  ⟨[25,18,6],0x7,0x0,56⟩,
  ⟨[26,18,6],0x7,0x0,56⟩,
  ⟨[19,6],0xa05000000000000000000000000000000000982090408460788068a00000000000000000000064205c405860548050a048c03ce031000000000000002c102830245020701c9018b014e011000910013,0x52002884140404c001e04130007830860026080f0a10c004c201e1c198010c204c301e242f0003800ba105c00730008c004600e52c2380390c1c6684700711c384f0080004000280014000a0005000280014000000002c00000008,35⟩,
  ⟨[19,19,6],0xc400860048000a,0x600030000000000,70⟩,
  ⟨[19,19,19,6],0x4,0x40,71⟩,
  ⟨[20,19,6],0x8,0x0,70⟩,
  ⟨[21,19,6],0x8,0x0,70⟩,
  ⟨[22,19,6],0x8,0x0,70⟩,
  ⟨[23,19,6],0x8,0x0,70⟩,
  ⟨[24,19,6],0x7,0x0,70⟩,
  ⟨[25,19,6],0x7,0x0,70⟩,
  ⟨[20,6],0x244020601c8018a014c010e00900012,0x200010000a0005000280014000a0000340000000a,35⟩]
def gateData5 : Array RowGate := #[
  ⟨[20,20,6],0x8,0x0,79⟩,
  ⟨[21,20,6],0x8,0x0,79⟩,
  ⟨[22,20,6],0x8,0x0,79⟩,
  ⟨[23,20,6],0x7,0x0,79⟩,
  ⟨[24,20,6],0x7,0x0,79⟩,
  ⟨[25,20,6],0x7,0x0,79⟩,
  ⟨[21,6],0x20301c501870149010b00cd008f0011,0x4000280014000a0005000000000c,35⟩,
  ⟨[21,21,6],0x8,0x0,86⟩,
  ⟨[22,21,6],0x7,0x0,86⟩,
  ⟨[23,21,6],0x7,0x0,86⟩,
  ⟨[24,21,6],0x7,0x0,86⟩,
  ⟨[25,21,6],0x7,0x0,86⟩,
  ⟨[22,6],0x1c501870149010b00cd008f0011,0x4000280014000a0005000280000e,35⟩,
  ⟨[22,22,6],0x7,0x0,92⟩,
  ⟨[23,22,6],0x7,0x0,92⟩,
  ⟨[24,22,6],0x7,0x0,92⟩]
def gateData6 : Array RowGate := #[
  ⟨[23,6],0x1840146010800ca008c004e0010,0x10000a00050002800140,35⟩,
  ⟨[23,23,6],0x7,0x0,96⟩,
  ⟨[24,23,6],0x6,0x0,96⟩,
  ⟨[24,6],0x146010800ca008c004e0010,0x10000a00050002800140,35⟩,
  ⟨[24,24,6],0x6,0x0,99⟩,
  ⟨[25,6],0xd,0x0,35⟩,
  ⟨[26,6],0xd,0x0,35⟩,
  ⟨[27,6],0xc,0x0,35⟩,
  ⟨[28,6],0xc,0x0,35⟩,
  ⟨[29,6],0xc,0x0,35⟩,
  ⟨[30,6],0xb,0x0,35⟩,
  ⟨[31,6],0xb,0x0,35⟩,
  ⟨[32,6],0xb,0x0,35⟩,
  ⟨[7],0x1b861b481b0b000000000000000000000000000000001ac51a871a4a1a0c19ce000000000000000000000000000019861949190b18cd185017d10000000000000000000000001788174a170c16cf16111553149500000000000000001444140913cb138e131012921214111610180000000000000fc80f8a0f4d0ed00e510d940cd50c170b590a9a000000000a490a0c09ce095108d2081507560698059a04db041d03c3038a034d030f0292021401960157011900db009c005d001f,0x10900840041c020c010500820017c007a0103008100200007e003f00809e0fc020080ff007f002000084003f007e9e3f1007e00fb34091c04c002c3012407d003e400fc00f80021003dcf0840012200b00048a02600160409183d9502600160c091c3d571e800f300230011801e4784200081e05800242010440b0004860209816000910041502c001228082e058002460106478803c0008c00460077a01180020601200081c3b9402c001208082005800242010480b000486020a0ed640b000488020b01600091404181d800eb000400014000a00001c00003a8a00000e92800003a001ce00000000000000,0⟩,
  ⟨[15,7],0xd410d040cc6000000000000000000000000000000000c810c430c050bc70b890000000000000000000000000b410b030ac60a880a0a098c08cd000000000000000008820845080707c9074b068e060f055104d30000000004830445040803ca034d028f0211015300d400540016,0x1a004880242003e004080160008a004500260002c0240011f000e80478903a011d2c1180470b236602d008d0046402300027008b94060022c6115340c00450e03001133c29a005c00126912008880440021e0008008716014021a610c38028042cc00000001c8516000000048000000080000,109⟩,
  ⟨[15,15,7],0x20301c60188014a00cc004d000f,0xc024c0125009200000024608000000040000,110⟩]
def gateData7 : Array RowGate := #[
  ⟨[15,15,15,7],0x10400860009,0x680018100c00070400800043,111⟩,
  ⟨[15,15,15,15,7],0x4,0x80,112⟩,
  ⟨[16,15,15,15,7],0x3,0x40,112⟩,
  ⟨[16,15,15,7],0xc300450007,0x1a00060003880040,111⟩,
  ⟨[16,16,15,15,7],0x3,0x40,115⟩,
  ⟨[17,15,15,7],0x6,0x40,111⟩,
  ⟨[18,15,15,7],0x6,0x40,111⟩,
  ⟨[19,15,15,7],0x6,0x40,111⟩,
  ⟨[20,15,15,7],0x5,0x40,111⟩,
  ⟨[21,15,15,7],0x5,0x40,111⟩,
  ⟨[16,15,7],0x1c101840148010a00cc004c000d,0x600030094804a0024e000000000a0000,110⟩,
  ⟨[16,16,15,7],0xc300450007,0x1a00060003860040,122⟩,
  ⟨[16,16,16,15,7],0x3,0x40,123⟩,
  ⟨[17,16,15,7],0x6,0x40,122⟩,
  ⟨[18,16,15,7],0x6,0x40,122⟩,
  ⟨[19,16,15,7],0x5,0x40,122⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,16,15,7],0x5,0x40,122⟩,
  ⟨[21,16,15,7],0x5,0x40,122⟩,
  ⟨[17,15,7],0x142010400c60088004a000c,0x200010000800040000000000,110⟩,
  ⟨[17,17,15,7],0x6,0x40,130⟩,
  ⟨[18,17,15,7],0x5,0x40,130⟩,
  ⟨[19,17,15,7],0x5,0x40,130⟩,
  ⟨[20,17,15,7],0x5,0x40,130⟩,
  ⟨[21,17,15,7],0x5,0x40,130⟩,
  ⟨[18,15,7],0x10400c60088004a000c,0x10000800040000000000,110⟩,
  ⟨[18,18,15,7],0x5,0x40,136⟩,
  ⟨[19,18,15,7],0x5,0x40,136⟩,
  ⟨[20,18,15,7],0x5,0x40,136⟩,
  ⟨[19,15,7],0x10400c60088004a000c,0xc000800040000000000,110⟩,
  ⟨[19,19,15,7],0x5,0x40,140⟩,
  ⟨[20,19,15,7],0x5,0x40,140⟩,
  ⟨[20,15,7],0xc500870049000b,0x800040000000000,110⟩]
def gateData9 : Array RowGate := #[
  ⟨[20,20,15,7],0x4,0x40,143⟩,
  ⟨[21,15,7],0x9,0x0,110⟩,
  ⟨[22,15,7],0x9,0x0,110⟩,
  ⟨[23,15,7],0x8,0x0,110⟩,
  ⟨[24,15,7],0x8,0x0,110⟩,
  ⟨[25,15,7],0x8,0x0,110⟩,
  ⟨[26,15,7],0x8,0x0,110⟩,
  ⟨[16,7],0xa820a450000000000000000000000000000000000000a0209c409860948000000000000000000000000000009020884080607c8078a064c0000000000000000060105c305850547050904cb048d040f03910000000000000342030402c60288024b020e01d0011200920014,0x500097004b400c00054002a000380032000e080c80038404600230008800502032312c2895960a80054002900368006000300017000b804a8e02e0009400200010000a0005000280014000a000000000a000c00000001c00000003,109⟩,
  ⟨[16,16,7],0x142010400c60088004a000c,0x200010000800040000000000,151⟩,
  ⟨[16,16,16,7],0x6,0x40,152⟩,
  ⟨[17,16,16,7],0x6,0x40,152⟩,
  ⟨[18,16,16,7],0x5,0x40,152⟩,
  ⟨[19,16,16,7],0x5,0x40,152⟩,
  ⟨[20,16,16,7],0x5,0x40,152⟩,
  ⟨[21,16,16,7],0x5,0x40,152⟩,
  ⟨[17,16,7],0x10400c60088004a000c,0xc000600040000000000,151⟩]
def gateData10 : Array RowGate := #[
  ⟨[17,17,16,7],0x5,0x40,159⟩,
  ⟨[18,17,16,7],0x5,0x40,159⟩,
  ⟨[19,17,16,7],0x5,0x40,159⟩,
  ⟨[20,17,16,7],0x5,0x40,159⟩,
  ⟨[18,16,7],0x10400c60088004a000c,0xc000600030000000000,151⟩,
  ⟨[18,18,16,7],0x5,0x40,164⟩,
  ⟨[19,18,16,7],0x5,0x40,164⟩,
  ⟨[20,18,16,7],0x5,0x40,164⟩,
  ⟨[19,16,7],0x10300c500870049000b,0xc000800040000000000,151⟩,
  ⟨[19,19,16,7],0x5,0x40,168⟩,
  ⟨[20,19,16,7],0x4,0x40,168⟩,
  ⟨[20,16,7],0x9,0x0,151⟩,
  ⟨[21,16,7],0x9,0x0,151⟩,
  ⟨[22,16,7],0x8,0x0,151⟩,
  ⟨[23,16,7],0x8,0x0,151⟩,
  ⟨[24,16,7],0x8,0x0,151⟩]
def gateData11 : Array RowGate := #[
  ⟨[25,16,7],0x8,0x0,151⟩,
  ⟨[26,16,7],0x7,0x0,151⟩,
  ⟨[17,7],0xc410bc30000000000000000000000000000000000000b810b030ac50a8700000000000000000000000000000a410a03098509070809074a00000000000000000000070306c50687060905cb054d048f03d100000000000003820346030802ca028c024d020f011200920014,0x258013c0096093c0019804ec22740139000a0005000220014040880050303c0011040a0a4e0803c00110c0a0e0b000500137000b804d8802e001d009a9807402686933380e804c8f26280040011000140260012f0002800140000000024009a000f00000002c00000007,109⟩,
  ⟨[17,17,7],0x144010600c8004a000c,0x9f804f8027a000000000c0000,178⟩,
  ⟨[17,17,17,7],0x5,0x40,179⟩,
  ⟨[18,17,17,7],0x5,0x40,179⟩,
  ⟨[19,17,17,7],0x5,0x40,179⟩,
  ⟨[20,17,17,7],0x5,0x40,179⟩,
  ⟨[18,17,7],0x10300c500870049000b,0xc000601400000000000,178⟩,
  ⟨[18,18,17,7],0x5,0x40,184⟩,
  ⟨[19,18,17,7],0x5,0x40,184⟩,
  ⟨[20,18,17,7],0x4,0x40,184⟩,
  ⟨[19,17,7],0xc400860048000a,0x800030000000000,178⟩,
  ⟨[19,19,17,7],0x4,0x40,188⟩,
  ⟨[20,17,7],0x9,0x0,178⟩,
  ⟨[21,17,7],0x8,0x0,178⟩]
def gateData12 : Array RowGate := #[
  ⟨[22,17,7],0x8,0x0,178⟩,
  ⟨[23,17,7],0x8,0x0,178⟩,
  ⟨[24,17,7],0x8,0x0,178⟩,
  ⟨[25,17,7],0x7,0x0,178⟩,
  ⟨[26,17,7],0x7,0x0,178⟩,
  ⟨[18,7],0xc0200000000000000000000000000000000000000000b820b040a46000000000000000000000000000000000a02098408c70808074a0000000000000000000006c2060405c60588054a050c044e03900000000000000341030402c70289024b020d01ce015000910013,0x1b0006c01460422000d8209a0044081b08044003c0011040f00044328a3026000f04044504c001e10088e1300058080e0005820b020720017000e800740046014430a19a08c028471413c020002000440005000280014000a000500009e00000004000340000000a,109⟩,
  ⟨[18,18,7],0x10300c500870049000b,0xc029001470000000000,197⟩,
  ⟨[18,18,18,7],0x5,0x40,198⟩,
  ⟨[19,18,18,7],0x4,0x40,198⟩,
  ⟨[19,18,7],0xc400860048000a,0x600030000000000,197⟩,
  ⟨[19,19,18,7],0x4,0x40,201⟩,
  ⟨[20,18,7],0x8,0x0,197⟩,
  ⟨[21,18,7],0x8,0x0,197⟩,
  ⟨[22,18,7],0x8,0x0,197⟩,
  ⟨[23,18,7],0x8,0x0,197⟩,
  ⟨[24,18,7],0x7,0x0,197⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,18,7],0x7,0x0,197⟩,
  ⟨[19,7],0xa8309c50000000000000000000000000000000000000943088507880689000000000000000000000641060305850547050904cb040d034f0000000000000000030202c402870249020b01ce018f00900012,0xa2005004290014410a01826000f0410c004c081e102180098303c314d1c198010c104c281e202f000380032000e040e8008c0046004700a61652cc08e014a34a49c01000080005000280014000a0005000000000a00270003c0000000c,109⟩,
  ⟨[19,19,7],0xc400860048000a,0x6014e0000000000,209⟩,
  ⟨[19,19,19,7],0x4,0x40,210⟩,
  ⟨[20,19,7],0x8,0x0,209⟩,
  ⟨[21,19,7],0x8,0x0,209⟩,
  ⟨[22,19,7],0x8,0x0,209⟩,
  ⟨[23,19,7],0x7,0x0,209⟩,
  ⟨[24,19,7],0x7,0x0,209⟩,
  ⟨[25,19,7],0x7,0x0,209⟩,
  ⟨[20,7],0x20301c501870149010b00cd008f0011,0x4000280014000a0005000000000e,109⟩,
  ⟨[20,20,7],0x8,0x0,218⟩,
  ⟨[21,20,7],0x8,0x0,218⟩,
  ⟨[22,20,7],0x7,0x0,218⟩,
  ⟨[23,20,7],0x7,0x0,218⟩,
  ⟨[24,20,7],0x7,0x0,218⟩]
def gateData14 : Array RowGate := #[
  ⟨[25,20,7],0x7,0x0,218⟩,
  ⟨[21,7],0x1c501870149010b00cd008f0011,0x4000280014000a00050002800010,109⟩,
  ⟨[21,21,7],0x7,0x0,225⟩,
  ⟨[22,21,7],0x7,0x0,225⟩,
  ⟨[23,21,7],0x7,0x0,225⟩,
  ⟨[24,21,7],0x7,0x0,225⟩,
  ⟨[22,7],0x1840146010800ca008c004e0010,0x10000a00050002800140,109⟩,
  ⟨[22,22,7],0x7,0x0,230⟩,
  ⟨[23,22,7],0x7,0x0,230⟩,
  ⟨[24,22,7],0x6,0x0,230⟩,
  ⟨[23,7],0x146010800ca008c004e0010,0x10000a000500028053c0,109⟩,
  ⟨[23,23,7],0x6,0x0,234⟩,
  ⟨[24,23,7],0x6,0x0,234⟩,
  ⟨[24,7],0xd,0x0,109⟩,
  ⟨[25,7],0xd,0x0,109⟩,
  ⟨[26,7],0xc,0x0,109⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,7],0xc,0x0,109⟩,
  ⟨[28,7],0xc,0x0,109⟩,
  ⟨[29,7],0xb,0x0,109⟩,
  ⟨[30,7],0xb,0x0,109⟩,
  ⟨[31,7],0xb,0x0,109⟩,
  ⟨[8],0x1b041ac81a8a000000000000000000000000000000001a431a0719c9198b194d0000000000000000000000000000190518c8188a184c180e17cf00000000000000000000000017871749170b16cd164f15d115540000000000000000150214c8148a144d13cf135112d311d510d700000000000010871049100c0f8e0ed10e530d550c960bd80a9a000000000a480a0a09cd095008d20814075606970599049b03dc03810349030c02cf025201d301950157011800da009c005d001f,0x5e402f0017700bb005d402e801730041805c802e201700041000c80064016f00b7005b400be003d00b61c0f402d6803d000b225a802d201680037000fc02ce703f00b3200f4002c500f000986058c2caa00f00098a058e2c8b16300b10058400dc0160341f8057cf2bc803f00091c04c002c281240aea804c002c38124809800589024a00f000982058b024b15c64ad8056802b2004200ac1e10802ae8842000914559302c001230aaaa04c002c101238098005840248154600980058602491536809800588024a15200a880540000a000500001e00000002000000000000000000000000801a00,0⟩,
  ⟨[13,8],0x10020f440ec6000000000000000000000000000000000e820e040d460d080cca000000000000000000000c810c430c060bc80b8a0b0c0a4e09900000000000000000090208c50888084a07cd070f06510553045400000000040303c60389030b028d024f01d10113009500550017,0x500022001408c6060440028200b00070002c101c000b0c150a05c003a002d00128062c004a0025001380628b030018930c41a060030e700c3c12000c4110401860015800ac030a602f00c21a60ce05e000f30c1200240018380f38c0a40280012100c2407a060002fe017e0002005f4500a017c28bd8000002f4080000000a000d00000001c00000000,245⟩,
  ⟨[13,13,8],0x2c202850208018a010c008e004e0010,0x6000300020063c5006018e200180634b00000041000000000,246⟩,
  ⟨[13,13,13,8],0x14300c50048000b,0x680018000e1807000a8a0040,247⟩,
  ⟨[13,13,13,13,8],0x430006,0xf800080,248⟩,
  ⟨[13,13,13,13,13,8],0x3,0x80,249⟩,
  ⟨[14,13,13,13,13,8],0x2,0x40,249⟩,
  ⟨[14,13,13,13,8],0x5,0x80,248⟩,
  ⟨[15,13,13,13,8],0x4,0x40,248⟩,
  ⟨[16,13,13,13,8],0x4,0x40,248⟩,
  ⟨[17,13,13,13,8],0x4,0x40,248⟩]
def gateData16 : Array RowGate := #[
  ⟨[18,13,13,13,8],0x4,0x80,248⟩,
  ⟨[14,13,13,8],0x14100c50047000a,0xe00034000c08060003820040,247⟩,
  ⟨[14,14,13,13,8],0x4,0x80,257⟩,
  ⟨[15,14,13,13,8],0x4,0x80,257⟩,
  ⟨[16,14,13,13,8],0x4,0x80,257⟩,
  ⟨[17,14,13,13,8],0x4,0x80,257⟩,
  ⟨[18,14,13,13,8],0x4,0x80,257⟩,
  ⟨[15,13,13,8],0x10100c40047000a,0xdc001a00060003880040,247⟩,
  ⟨[15,15,13,13,8],0x4,0x80,263⟩,
  ⟨[16,15,13,13,8],0x4,0x80,263⟩,
  ⟨[17,15,13,13,8],0x4,0x80,263⟩,
  ⟨[16,13,13,8],0xc400460009,0x70001a180d0003020040,247⟩,
  ⟨[16,16,13,13,8],0x4,0x80,267⟩,
  ⟨[17,16,13,13,8],0x4,0x80,267⟩,
  ⟨[17,13,13,8],0xc400460008,0xdc0038100d0003080040,247⟩,
  ⟨[17,17,13,13,8],0x3,0x40,270⟩]
def gateData17 : Array RowGate := #[
  ⟨[18,13,13,8],0x7,0x40,247⟩,
  ⟨[19,13,13,8],0x6,0x40,247⟩,
  ⟨[20,13,13,8],0x6,0x40,247⟩,
  ⟨[21,13,13,8],0x6,0x40,247⟩,
  ⟨[22,13,13,8],0x6,0x40,247⟩,
  ⟨[14,13,8],0x2c20284024701c9014c00cd004e0010,0x600030037800100322200300c8140000008380000000e0000,246⟩,
  ⟨[14,14,13,8],0xc200840047000a,0x6a00060003800040,277⟩,
  ⟨[14,14,14,13,8],0x4,0x40,278⟩,
  ⟨[15,14,14,13,8],0x4,0x80,278⟩,
  ⟨[16,14,14,13,8],0x4,0x80,278⟩,
  ⟨[17,14,14,13,8],0x4,0x80,278⟩,
  ⟨[15,14,13,8],0xc400460009,0x34000c18060003860040,277⟩,
  ⟨[15,15,14,13,8],0x4,0x80,283⟩,
  ⟨[16,15,14,13,8],0x4,0x80,283⟩,
  ⟨[17,15,14,13,8],0x4,0x80,283⟩,
  ⟨[16,14,13,8],0x8400460009,0x38000d0803000040,277⟩]
def gateData18 : Array RowGate := #[
  ⟨[16,16,14,13,8],0x4,0x80,287⟩,
  ⟨[17,16,14,13,8],0x3,0x40,287⟩,
  ⟨[17,14,13,8],0x7,0x40,277⟩,
  ⟨[18,14,13,8],0x6,0x40,277⟩,
  ⟨[19,14,13,8],0x6,0x40,277⟩,
  ⟨[20,14,13,8],0x6,0x40,277⟩,
  ⟨[21,14,13,8],0x6,0x40,277⟩,
  ⟨[22,14,13,8],0x5,0x40,277⟩,
  ⟨[15,13,8],0x20301c60188014b00ce004d000f,0xc0006000300c980000032420000000060000,246⟩,
  ⟨[15,15,13,8],0x10400860009,0x680018200c00070800800044,296⟩,
  ⟨[15,15,15,13,8],0x4,0x80,297⟩,
  ⟨[16,15,15,13,8],0x4,0x80,297⟩,
  ⟨[17,15,15,13,8],0x3,0x40,297⟩,
  ⟨[16,15,13,8],0xc400460008,0x6a000600038a0040,296⟩,
  ⟨[16,16,15,13,8],0x3,0x40,301⟩,
  ⟨[17,15,13,8],0x6,0x40,296⟩]
def gateData19 : Array RowGate := #[
  ⟨[18,15,13,8],0x6,0x40,296⟩,
  ⟨[19,15,13,8],0x6,0x40,296⟩,
  ⟨[20,15,13,8],0x6,0x40,296⟩,
  ⟨[21,15,13,8],0x5,0x40,296⟩,
  ⟨[22,15,13,8],0x5,0x40,296⟩,
  ⟨[16,13,8],0x20101c40188010a00cc004c000d,0x10000800700002006547328000000000c0000,246⟩,
  ⟨[16,16,13,8],0xc300450007,0x1a00060003880040,309⟩,
  ⟨[16,16,16,13,8],0x3,0x40,310⟩,
  ⟨[17,16,13,8],0x6,0x40,309⟩,
  ⟨[18,16,13,8],0x6,0x40,309⟩,
  ⟨[19,16,13,8],0x6,0x40,309⟩,
  ⟨[20,16,13,8],0x5,0x40,309⟩,
  ⟨[21,16,13,8],0x5,0x40,309⟩,
  ⟨[17,13,8],0x143010500c70089004b000d,0x200010000800000000000000,246⟩,
  ⟨[17,17,13,8],0x6,0x40,317⟩,
  ⟨[18,17,13,8],0x6,0x40,317⟩]
def gateData20 : Array RowGate := #[
  ⟨[19,17,13,8],0x5,0x40,317⟩,
  ⟨[20,17,13,8],0x5,0x40,317⟩,
  ⟨[21,17,13,8],0x5,0x40,317⟩,
  ⟨[18,13,8],0x10400c60088004a000c,0x10000800000000000000,246⟩,
  ⟨[18,18,13,8],0x5,0x40,323⟩,
  ⟨[19,18,13,8],0x5,0x40,323⟩,
  ⟨[20,18,13,8],0x5,0x40,323⟩,
  ⟨[21,18,13,8],0x5,0x40,323⟩,
  ⟨[19,13,8],0x10400c60088004a000c,0x10000800000000000000,246⟩,
  ⟨[19,19,13,8],0x5,0x40,328⟩,
  ⟨[20,19,13,8],0x5,0x40,328⟩,
  ⟨[20,13,8],0x10400c60088004a000c,0x10000800000000000000,246⟩,
  ⟨[20,20,13,8],0x5,0x40,331⟩,
  ⟨[21,13,8],0x9,0x0,246⟩,
  ⟨[22,13,8],0x9,0x0,246⟩,
  ⟨[23,13,8],0x9,0x0,246⟩]
def gateData21 : Array RowGate := #[
  ⟨[24,13,8],0x8,0x0,246⟩,
  ⟨[25,13,8],0x8,0x0,246⟩,
  ⟨[26,13,8],0x8,0x0,246⟩,
  ⟨[27,13,8],0x8,0x0,246⟩,
  ⟨[14,8],0xd810d430cc5000000000000000000000000000000000c810c030bc50b870b490000000000000000000000000ac20a840a460a0809ca094c088f00000000000000000842080507c70789070c068d060f051204130000000003c303850348030a02cc024f01d00113009500540016,0x2600d20010c004c105d000c801741098005c001180124034608290014800a00030001700d11605c034269a0381200154033e0025001280678b04e019d301380670e04e00532c061866d1016000a04048e030e3340199001100660032e000500cb1001400007000000012001000000002c00000000,245⟩,
  ⟨[14,14,8],0x1830146010800cb008d004d000f,0x300d40069c034c01a50000000000,340⟩,
  ⟨[14,14,14,8],0xc400860009,0xc00070000800042,341⟩,
  ⟨[14,14,14,14,8],0x4,0x80,342⟩,
  ⟨[15,14,14,14,8],0x4,0x80,342⟩,
  ⟨[16,14,14,14,8],0x4,0x80,342⟩,
  ⟨[17,14,14,14,8],0x4,0x80,342⟩,
  ⟨[15,14,14,8],0x10400860009,0x680018200c00070800800044,341⟩,
  ⟨[15,15,14,14,8],0x4,0x80,347⟩,
  ⟨[16,15,14,14,8],0x4,0x80,347⟩,
  ⟨[17,15,14,14,8],0x3,0x40,347⟩,
  ⟨[16,14,14,8],0xc400460008,0x7000b2080600038a0040,341⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,16,14,14,8],0x3,0x40,351⟩,
  ⟨[17,14,14,8],0x6,0x40,341⟩,
  ⟨[18,14,14,8],0x6,0x40,341⟩,
  ⟨[19,14,14,8],0x6,0x40,341⟩,
  ⟨[20,14,14,8],0x6,0x40,341⟩,
  ⟨[21,14,14,8],0x5,0x40,341⟩,
  ⟨[22,14,14,8],0x5,0x40,341⟩,
  ⟨[15,14,8],0x20301c60188010a00cc004d000f,0xc035601aa0002006a4500600000000040000,340⟩,
  ⟨[15,15,14,8],0x10400860009,0x680018100c00070400800043,359⟩,
  ⟨[15,15,15,14,8],0x4,0x80,360⟩,
  ⟨[16,15,15,14,8],0x3,0x40,360⟩,
  ⟨[16,15,14,8],0xc300450007,0x1a00060003880040,359⟩,
  ⟨[16,16,15,14,8],0x3,0x40,363⟩,
  ⟨[17,15,14,8],0x6,0x40,359⟩,
  ⟨[18,15,14,8],0x6,0x40,359⟩,
  ⟨[19,15,14,8],0x6,0x40,359⟩]
def gateData23 : Array RowGate := #[
  ⟨[20,15,14,8],0x5,0x40,359⟩,
  ⟨[21,15,14,8],0x5,0x40,359⟩,
  ⟨[16,14,8],0x1c101840146010900cc004c000d,0x600030001806b40358000000000a0000,340⟩,
  ⟨[16,16,14,8],0xc300450007,0x4000060003860040,370⟩,
  ⟨[16,16,16,14,8],0x3,0x40,371⟩,
  ⟨[17,16,14,8],0x6,0x40,370⟩,
  ⟨[18,16,14,8],0x6,0x40,370⟩,
  ⟨[19,16,14,8],0x5,0x40,370⟩,
  ⟨[20,16,14,8],0x5,0x40,370⟩,
  ⟨[21,16,14,8],0x5,0x40,370⟩,
  ⟨[17,14,8],0x142010400c60088004a000c,0x200010000800000000000000,340⟩,
  ⟨[17,17,14,8],0x6,0x40,378⟩,
  ⟨[18,17,14,8],0x5,0x40,378⟩,
  ⟨[19,17,14,8],0x5,0x40,378⟩,
  ⟨[20,17,14,8],0x5,0x40,378⟩,
  ⟨[21,17,14,8],0x5,0x40,378⟩]
def gateData24 : Array RowGate := #[
  ⟨[18,14,8],0x10400c60088004a000c,0x10000800040000000000,340⟩,
  ⟨[18,18,14,8],0x5,0x40,384⟩,
  ⟨[19,18,14,8],0x5,0x40,384⟩,
  ⟨[20,18,14,8],0x5,0x40,384⟩,
  ⟨[19,14,8],0x10400c60088004a000c,0xc000800040000000000,340⟩,
  ⟨[19,19,14,8],0x5,0x40,388⟩,
  ⟨[20,19,14,8],0x5,0x40,388⟩,
  ⟨[20,14,8],0xc500870049000b,0x800000000000000,340⟩,
  ⟨[20,20,14,8],0x4,0x40,391⟩,
  ⟨[21,14,8],0x9,0x0,340⟩,
  ⟨[22,14,8],0x9,0x0,340⟩,
  ⟨[23,14,8],0x8,0x0,340⟩,
  ⟨[24,14,8],0x8,0x0,340⟩,
  ⟨[25,14,8],0x8,0x0,340⟩,
  ⟨[26,14,8],0x8,0x0,340⟩,
  ⟨[15,8],0xc020b840000000000000000000000000000000000000b020a440a0609c800000000000000000000000009810943090508c70889080b074e0000000000000000070106c306860648060a05cc054e049104120000000003c203840346030902cb028d020f019200d400530014,0x1a006e8106c00340808806e41022003e04dc06160008a01b70016000a000720017000e806d8a03a01b530da1a0b4005a008300d9800a4004e001800d91a06000a6780c400c00024c04401b10011006c0001000080002806bcc00001ae280000000800070000000060000,245⟩]
def gateData25 : Array RowGate := #[
  ⟨[15,15,8],0x1c101840147010900cc004c000d,0x600030042006f0037600000000100000,399⟩,
  ⟨[15,15,15,8],0x8300450007,0x60003800040,400⟩,
  ⟨[15,15,15,15,8],0x3,0x40,401⟩,
  ⟨[16,15,15,15,8],0x3,0x40,401⟩,
  ⟨[16,15,15,8],0xc300450007,0x4000060003860040,400⟩,
  ⟨[16,16,15,15,8],0x3,0x40,404⟩,
  ⟨[17,15,15,8],0x6,0x40,400⟩,
  ⟨[18,15,15,8],0x6,0x40,400⟩,
  ⟨[19,15,15,8],0x5,0x40,400⟩,
  ⟨[20,15,15,8],0x5,0x40,400⟩,
  ⟨[21,15,15,8],0x5,0x40,400⟩,
  ⟨[16,15,8],0x142010400c60088004a000c,0x200010000800040000000000,399⟩,
  ⟨[16,16,15,8],0x6,0x40,411⟩,
  ⟨[17,16,15,8],0x6,0x40,411⟩,
  ⟨[18,16,15,8],0x5,0x40,411⟩,
  ⟨[19,16,15,8],0x5,0x40,411⟩]
def gateData26 : Array RowGate := #[
  ⟨[20,16,15,8],0x5,0x40,411⟩,
  ⟨[21,16,15,8],0x5,0x40,411⟩,
  ⟨[17,15,8],0x10400c60088004a000c,0xc000600040000000000,399⟩,
  ⟨[17,17,15,8],0x5,0x40,418⟩,
  ⟨[18,17,15,8],0x5,0x40,418⟩,
  ⟨[19,17,15,8],0x5,0x40,418⟩,
  ⟨[20,17,15,8],0x5,0x40,418⟩,
  ⟨[18,15,8],0x10400c60088004a000c,0xc000600040000000000,399⟩,
  ⟨[18,18,15,8],0x5,0x40,423⟩,
  ⟨[19,18,15,8],0x5,0x40,423⟩,
  ⟨[20,18,15,8],0x5,0x40,423⟩,
  ⟨[19,15,8],0x10300c500870049000b,0xc000800040000000000,399⟩,
  ⟨[19,19,15,8],0x5,0x40,427⟩,
  ⟨[20,19,15,8],0x4,0x40,427⟩,
  ⟨[20,15,8],0x9,0x0,399⟩,
  ⟨[21,15,8],0x9,0x0,399⟩]
def gateData27 : Array RowGate := #[
  ⟨[22,15,8],0x8,0x0,399⟩,
  ⟨[23,15,8],0x8,0x0,399⟩,
  ⟨[24,15,8],0x8,0x0,399⟩,
  ⟨[25,15,8],0x8,0x0,399⟩,
  ⟨[26,15,8],0x7,0x0,399⟩,
  ⟨[16,8],0xc410bc30000000000000000000000000000000000000b810b030a850a4700000000000000000000000000000a0209840946084807ca064c00000000000000000000060305c505870549050b048d040f03910000000000000342030402c60288024b020e0190011000920014,0xe30014400a009c5003000710204c01c3102a000380032000e042e000500032080e14e10e08c03824811000a02064501c49c028df960a400520027001400060002e01be300b806f4e02e00093c0200010000a0005000400014000a00003c0000000b00000001800000002,245⟩,
  ⟨[16,16,8],0x1820144010600c8004a000c,0x300018000c000800000000060000,437⟩,
  ⟨[16,16,16,8],0x6,0x40,438⟩,
  ⟨[17,16,16,8],0x5,0x40,438⟩,
  ⟨[18,16,16,8],0x5,0x40,438⟩,
  ⟨[19,16,16,8],0x5,0x40,438⟩,
  ⟨[20,16,16,8],0x5,0x40,438⟩,
  ⟨[17,16,8],0x144010600c8004a000c,0x18000c0008000000000c0000,437⟩,
  ⟨[17,17,16,8],0x5,0x40,444⟩,
  ⟨[18,17,16,8],0x5,0x40,444⟩,
  ⟨[19,17,16,8],0x5,0x40,444⟩]
def gateData28 : Array RowGate := #[
  ⟨[20,17,16,8],0x5,0x40,444⟩,
  ⟨[18,16,8],0x10300c500870049000b,0xc000600040000000000,437⟩,
  ⟨[18,18,16,8],0x5,0x40,449⟩,
  ⟨[19,18,16,8],0x5,0x40,449⟩,
  ⟨[20,18,16,8],0x4,0x40,449⟩,
  ⟨[19,16,8],0xc400860048000a,0x800040000000000,437⟩,
  ⟨[19,19,16,8],0x4,0x40,453⟩,
  ⟨[20,16,8],0x9,0x0,437⟩,
  ⟨[21,16,8],0x8,0x0,437⟩,
  ⟨[22,16,8],0x8,0x0,437⟩,
  ⟨[23,16,8],0x8,0x0,437⟩,
  ⟨[24,16,8],0x8,0x0,437⟩,
  ⟨[25,16,8],0x7,0x0,437⟩,
  ⟨[26,16,8],0x7,0x0,437⟩,
  ⟨[17,8],0xb4200000000000000000000000000000000000000000ac20a04098600000000000000000000000000000000094208c40807078806ca00000000000000000000068205c405860548050a04cc044e03900000000000000341030502c70289024b020d01ce011000910013,0x258073003960834001982728306800330c0a0005000781811000a0406460220014100f000442028302c0005800282054181800140005c002e001d00e49a074039071c73c020008800440005000400014000a0005000098000e00000002800000006,245⟩,
  ⟨[17,17,8],0x10300c500870049000b,0xc039c01cd0000000000,462⟩]
def gateData29 : Array RowGate := #[
  ⟨[17,17,17,8],0x5,0x40,463⟩,
  ⟨[18,17,17,8],0x5,0x40,463⟩,
  ⟨[19,17,17,8],0x5,0x40,463⟩,
  ⟨[20,17,17,8],0x4,0x40,463⟩,
  ⟨[18,17,8],0x10300c500870049000b,0xc03a001cf0000000000,462⟩,
  ⟨[18,18,17,8],0x5,0x40,468⟩,
  ⟨[19,18,17,8],0x4,0x40,468⟩,
  ⟨[19,17,8],0xc400860048000a,0x600030000000000,462⟩,
  ⟨[19,19,17,8],0x4,0x40,471⟩,
  ⟨[20,17,8],0x8,0x0,462⟩,
  ⟨[21,17,8],0x8,0x0,462⟩,
  ⟨[22,17,8],0x8,0x0,462⟩,
  ⟨[23,17,8],0x8,0x0,462⟩,
  ⟨[24,17,8],0x7,0x0,462⟩,
  ⟨[25,17,8],0x7,0x0,462⟩,
  ⟨[18,8],0xa8309c5000000000000000000000000000000000982090408460748064a0000000000000000000006010583050504c70489044b03cd030f000000000000000002c202840246020801cb018e011000900012,0x1d6002680110106c18610030800f8303c0011081f08098003c081110ea8e098003c181118ea120b00016002c0407000b02072001d000e8008c03a6602300e91a744e0080004000200014000a0005000280004e00000003000000009,245⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,18,8],0xc400860048000a,0x600030000000000,479⟩,
  ⟨[18,18,18,8],0x4,0x40,480⟩,
  ⟨[19,18,18,8],0x4,0x40,480⟩,
  ⟨[19,18,8],0xc400860048000a,0x600030000000000,479⟩,
  ⟨[19,19,18,8],0x4,0x40,483⟩,
  ⟨[20,18,8],0x8,0x0,479⟩,
  ⟨[21,18,8],0x8,0x0,479⟩,
  ⟨[22,18,8],0x8,0x0,479⟩,
  ⟨[23,18,8],0x7,0x0,479⟩,
  ⟨[24,18,8],0x7,0x0,479⟩,
  ⟨[25,18,8],0x7,0x0,479⟩,
  ⟨[19,8],0x2830245020701c9018b014d008f0011,0x10000a000500028001400026800380000000b,245⟩,
  ⟨[19,19,8],0x8,0x0,491⟩,
  ⟨[20,19,8],0x8,0x0,491⟩,
  ⟨[21,19,8],0x8,0x0,491⟩,
  ⟨[22,19,8],0x7,0x0,491⟩]
def gateData31 : Array RowGate := #[
  ⟨[23,19,8],0x7,0x0,491⟩,
  ⟨[24,19,8],0x7,0x0,491⟩,
  ⟨[25,19,8],0x7,0x0,491⟩,
  ⟨[20,8],0x20301c501870149010b00cd008f0011,0x4000280014000a0005000000000d,245⟩,
  ⟨[20,20,8],0x8,0x0,499⟩,
  ⟨[21,20,8],0x7,0x0,499⟩,
  ⟨[22,20,8],0x7,0x0,499⟩,
  ⟨[23,20,8],0x7,0x0,499⟩,
  ⟨[24,20,8],0x7,0x0,499⟩,
  ⟨[21,8],0x1c401860148010a00cc008e0010,0x200014000a0005000280000f,245⟩,
  ⟨[21,21,8],0x7,0x0,505⟩,
  ⟨[22,21,8],0x7,0x0,505⟩,
  ⟨[23,21,8],0x7,0x0,505⟩,
  ⟨[24,21,8],0x6,0x0,505⟩,
  ⟨[22,8],0x1840146010800ca008c004e0010,0x10000a00050002800140,245⟩,
  ⟨[22,22,8],0x7,0x0,510⟩]
def gateData32 : Array RowGate := #[
  ⟨[23,22,8],0x6,0x0,510⟩,
  ⟨[24,22,8],0x6,0x0,510⟩,
  ⟨[23,8],0x145010700c9008b004d000f,0x50002800140,245⟩,
  ⟨[23,23,8],0x6,0x0,514⟩,
  ⟨[24,8],0xd,0x140,245⟩,
  ⟨[25,8],0xc,0x0,245⟩,
  ⟨[26,8],0xc,0x0,245⟩,
  ⟨[27,8],0xc,0x0,245⟩,
  ⟨[28,8],0xb,0x0,245⟩,
  ⟨[29,8],0xb,0x0,245⟩,
  ⟨[30,8],0xb,0x0,245⟩,
  ⟨[31,8],0xa,0x0,245⟩,
  ⟨[9],0x1b031ac71a89000000000000000000000000000000001a421a0519c8198a194b0000000000000000000000000000190418c61889184b180c17ce00000000000000000000000017851747170a16cc168d164f15d2000000000000000015811547150914cb148d13d0131212541156000000000000110510c8108a104c0fcf0f120e930dd50d170bd9000000000b870b490b0c0a8f0a110953089507970698059a049c00000448040b03ce0351029301d50196011800da009b005c001e,0x81c040c020501020080c0404020100368080003fe01fe00fe80188004e01fc00fd807e800aa00320017800bc03f289f800fb807d803ea003d0019007d0e3e6783200f9207c51064001334f826030001e38133cf7aa7b803da01ec00f5800f403d4703d00f4a07a1107a001638078004c702c800f0009920592018000f08099605943cec1e600f28079000dc01e3381f80789007e01e14409240fc002c481250078004c102c581258078004c302c69e05c078004c502c79df64078004c702c89de6cee80770000a000500ed9e014000061da48000000023b2a000000000760c3ae00000000000000,0⟩,
  ⟨[12,9],0x100200000000000000000000000000000000000000000fc10f430ec5000000000000000000000000000000000e420dc40d460d080c8b000000000000000000000c410bc30b850b480aca0a4c09ce089000000000000000000843080507c8078a074c06cf05d104930394000000000343030502c8028b024d020f01d10114009500550017,0x78001c0019000702064001c180a0004820280012180a00048a0a400300215290a00090042610320109000ac0422482b0108160bc041e680a000484030941c700f3c2f8017c005c002e0017000b8041a700c00078c04ce418800900060203c8026804e440480030301e50134905800880414000800040082404100000000020011300000002800000000,524⟩,
  ⟨[12,12,9],0x2c3024601c8014a00cd008f004f0011,0x60003010c880100430300400428e000042e3a160000000000,525⟩,
  ⟨[12,12,12,9],0x10500c80049000c,0x6800360007000a840040,526⟩]
def gateData33 : Array RowGate := #[
  ⟨[12,12,12,12,9],0x8200440007,0x2a003a040f800080,527⟩,
  ⟨[12,12,12,12,12,9],0x3,0x40,528⟩,
  ⟨[13,12,12,12,12,9],0x3,0x40,528⟩,
  ⟨[14,12,12,12,12,9],0x3,0x40,528⟩,
  ⟨[15,12,12,12,12,9],0x3,0x80,528⟩,
  ⟨[13,12,12,12,9],0x8200440006,0x30000f800080,527⟩,
  ⟨[13,13,12,12,12,9],0x3,0x40,533⟩,
  ⟨[14,13,12,12,12,9],0x3,0x40,533⟩,
  ⟨[14,12,12,12,9],0x430006,0xa800080,527⟩,
  ⟨[14,14,12,12,12,9],0x3,0x80,536⟩,
  ⟨[15,12,12,12,9],0x5,0x80,527⟩,
  ⟨[16,12,12,12,9],0x5,0x80,527⟩,
  ⟨[17,12,12,12,9],0x4,0x40,527⟩,
  ⟨[18,12,12,12,9],0x4,0x40,527⟩,
  ⟨[19,12,12,12,9],0x4,0x40,527⟩,
  ⟨[13,12,12,9],0x14400c80049000b,0x1000068010c3807000a8c0040,526⟩]
def gateData34 : Array RowGate := #[
  ⟨[13,13,12,12,9],0x8200440006,0x71000f800080,543⟩,
  ⟨[13,13,13,12,12,9],0x3,0x40,544⟩,
  ⟨[14,13,13,12,12,9],0x3,0x40,544⟩,
  ⟨[14,13,12,12,9],0x430005,0x15001d040080,543⟩,
  ⟨[14,14,13,12,12,9],0x2,0x40,547⟩,
  ⟨[15,13,12,12,9],0x5,0x80,543⟩,
  ⟨[16,13,12,12,9],0x4,0x40,543⟩,
  ⟨[17,13,12,12,9],0x4,0x40,543⟩,
  ⟨[18,13,12,12,9],0x4,0x40,543⟩,
  ⟨[14,12,12,9],0x14300c50047000a,0x1a80034000c10060003840040,526⟩,
  ⟨[14,14,12,12,9],0x5,0x80,553⟩,
  ⟨[15,14,12,12,9],0x4,0x40,553⟩,
  ⟨[16,14,12,12,9],0x4,0x40,553⟩,
  ⟨[17,14,12,12,9],0x4,0x40,553⟩,
  ⟨[18,14,12,12,9],0x4,0x80,553⟩,
  ⟨[15,12,12,9],0x14100c50047000a,0x1b80070001a080600038a0040,526⟩]
def gateData35 : Array RowGate := #[
  ⟨[15,15,12,12,9],0x4,0x80,559⟩,
  ⟨[16,15,12,12,9],0x4,0x80,559⟩,
  ⟨[17,15,12,12,9],0x4,0x80,559⟩,
  ⟨[18,15,12,12,9],0x4,0x80,559⟩,
  ⟨[16,12,12,9],0xc40046000a,0x38000d0003040040,526⟩,
  ⟨[16,16,12,12,9],0x4,0x80,564⟩,
  ⟨[17,16,12,12,9],0x4,0x1580,564⟩,
  ⟨[17,12,12,9],0xc400460009,0xdc0038180d00030a0040,526⟩,
  ⟨[17,17,12,12,9],0x4,0x80,567⟩,
  ⟨[18,12,12,9],0x7,0x40,526⟩,
  ⟨[19,12,12,9],0x7,0x40,526⟩,
  ⟨[20,12,12,9],0x6,0x40,526⟩,
  ⟨[21,12,12,9],0x6,0x40,526⟩,
  ⟨[22,12,12,9],0x6,0x40,526⟩,
  ⟨[23,12,12,9],0x6,0x40,526⟩,
  ⟨[13,12,9],0x242020501c70189014c008e004e0010,0x18000c00060003000180000000050043000000000,525⟩]
def gateData36 : Array RowGate := #[
  ⟨[13,13,12,9],0x14300c50048000b,0x1000018000e1807000a8a0040,575⟩,
  ⟨[13,13,13,12,9],0x430006,0xf800080,576⟩,
  ⟨[13,13,13,13,12,9],0x3,0x80,577⟩,
  ⟨[14,13,13,13,12,9],0x2,0x40,577⟩,
  ⟨[14,13,13,12,9],0x5,0x80,576⟩,
  ⟨[15,13,13,12,9],0x4,0x40,576⟩,
  ⟨[16,13,13,12,9],0x4,0x40,576⟩,
  ⟨[17,13,13,12,9],0x4,0x40,576⟩,
  ⟨[18,13,13,12,9],0x4,0x80,576⟩,
  ⟨[14,13,12,9],0x14100c50047000a,0xe00034000c08060003820040,575⟩,
  ⟨[14,14,13,12,9],0x4,0x80,585⟩,
  ⟨[15,14,13,12,9],0x4,0x80,585⟩,
  ⟨[16,14,13,12,9],0x4,0x80,585⟩,
  ⟨[17,14,13,12,9],0x4,0x80,585⟩,
  ⟨[18,14,13,12,9],0x4,0x80,585⟩,
  ⟨[15,13,12,9],0x10100c40047000a,0xdc001a00060003880040,575⟩]
def gateData37 : Array RowGate := #[
  ⟨[15,15,13,12,9],0x4,0x80,591⟩,
  ⟨[16,15,13,12,9],0x4,0x80,591⟩,
  ⟨[17,15,13,12,9],0x4,0x80,591⟩,
  ⟨[16,13,12,9],0xc400460009,0x70001a180d0003020040,575⟩,
  ⟨[16,16,13,12,9],0x4,0x80,595⟩,
  ⟨[17,16,13,12,9],0x4,0x80,595⟩,
  ⟨[17,13,12,9],0xc400460008,0x1b8007020c6180d0003080040,575⟩,
  ⟨[17,17,13,12,9],0x3,0x40,598⟩,
  ⟨[18,13,12,9],0x7,0x40,575⟩,
  ⟨[19,13,12,9],0x6,0x40,575⟩,
  ⟨[20,13,12,9],0x6,0x40,575⟩,
  ⟨[21,13,12,9],0x6,0x40,575⟩,
  ⟨[22,13,12,9],0x6,0x40,575⟩,
  ⟨[14,12,9],0x242020401c70149010c00cd004e0010,0x18000c00de0000004402868010e000000000e0000,525⟩,
  ⟨[14,14,12,9],0xc200840047000a,0x6a00060003800040,605⟩,
  ⟨[14,14,14,12,9],0x4,0x40,606⟩]
def gateData38 : Array RowGate := #[
  ⟨[15,14,14,12,9],0x4,0x80,606⟩,
  ⟨[16,14,14,12,9],0x4,0x80,606⟩,
  ⟨[17,14,14,12,9],0x4,0x80,606⟩,
  ⟨[15,14,12,9],0xc400460009,0x34000c18060003860040,605⟩,
  ⟨[15,15,14,12,9],0x4,0x80,611⟩,
  ⟨[16,15,14,12,9],0x4,0x80,611⟩,
  ⟨[17,15,14,12,9],0x4,0x80,611⟩,
  ⟨[16,14,12,9],0x8400460009,0x38000d0803000040,605⟩,
  ⟨[16,16,14,12,9],0x4,0x80,615⟩,
  ⟨[17,16,14,12,9],0x3,0x40,615⟩,
  ⟨[17,14,12,9],0x7,0x40,605⟩,
  ⟨[18,14,12,9],0x6,0x40,605⟩,
  ⟨[19,14,12,9],0x6,0x40,605⟩,
  ⟨[20,14,12,9],0x6,0x40,605⟩,
  ⟨[21,14,12,9],0x6,0x40,605⟩,
  ⟨[22,14,12,9],0x5,0x40,605⟩]
def gateData39 : Array RowGate := #[
  ⟨[15,12,9],0x20301c60188014b008e004d000f,0xc0006000300018000000081a1b3000000000,525⟩,
  ⟨[15,15,12,9],0x10400860009,0x680018200c00070800800044,624⟩,
  ⟨[15,15,15,12,9],0x4,0x80,625⟩,
  ⟨[16,15,15,12,9],0x4,0x80,625⟩,
  ⟨[17,15,15,12,9],0x3,0x40,625⟩,
  ⟨[16,15,12,9],0xc400460008,0x6a000600038a0040,624⟩,
  ⟨[16,16,15,12,9],0x3,0x40,629⟩,
  ⟨[17,15,12,9],0x6,0x40,624⟩,
  ⟨[18,15,12,9],0x6,0x40,624⟩,
  ⟨[19,15,12,9],0x6,0x40,624⟩,
  ⟨[20,15,12,9],0x6,0x40,624⟩,
  ⟨[21,15,12,9],0x5,0x40,624⟩,
  ⟨[22,15,12,9],0x5,0x40,624⟩,
  ⟨[16,12,9],0x1810144010800ca008c004c000d,0x30001801c00006021c0000000000,525⟩,
  ⟨[16,16,12,9],0xc300450007,0x1a00060003880040,637⟩,
  ⟨[16,16,16,12,9],0x3,0x40,638⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,16,12,9],0x6,0x40,637⟩,
  ⟨[18,16,12,9],0x6,0x40,637⟩,
  ⟨[19,16,12,9],0x6,0x40,637⟩,
  ⟨[20,16,12,9],0x5,0x40,637⟩,
  ⟨[21,16,12,9],0x5,0x40,637⟩,
  ⟨[17,12,9],0x143010500c70089004b000d,0x18000c000800000000000000,525⟩,
  ⟨[17,17,12,9],0x6,0x40,645⟩,
  ⟨[18,17,12,9],0x6,0x40,645⟩,
  ⟨[19,17,12,9],0x5,0x40,645⟩,
  ⟨[20,17,12,9],0x5,0x40,645⟩,
  ⟨[21,17,12,9],0x5,0x40,645⟩,
  ⟨[18,12,9],0x10400c60088004a000c,0x10000800000000000000,525⟩,
  ⟨[18,18,12,9],0x5,0x40,651⟩,
  ⟨[19,18,12,9],0x5,0x40,651⟩,
  ⟨[20,18,12,9],0x5,0x40,651⟩,
  ⟨[21,18,12,9],0x5,0x40,651⟩]
def gateData41 : Array RowGate := #[
  ⟨[19,12,9],0x10400c60088004a000c,0xc000800000000000000,525⟩,
  ⟨[19,19,12,9],0x5,0x40,656⟩,
  ⟨[20,19,12,9],0x5,0x40,656⟩,
  ⟨[20,12,9],0x10400c60088004a000c,0xc000800000000000000,525⟩,
  ⟨[20,20,12,9],0x5,0x40,659⟩,
  ⟨[21,12,9],0x9,0x0,525⟩,
  ⟨[22,12,9],0x9,0x0,525⟩,
  ⟨[23,12,9],0x9,0x0,525⟩,
  ⟨[24,12,9],0x8,0x0,525⟩,
  ⟨[25,12,9],0x8,0x0,525⟩,
  ⟨[26,12,9],0x8,0x0,525⟩,
  ⟨[27,12,9],0x8,0x0,525⟩,
  ⟨[13,9],0xec20e440000000000000000000000000000000000000e020d450c870c490000000000000000000000000bc20b440b060ac80a4b09cd090f000000000000000008c208840847080907cb074e069005920493000000000442040503c7038a030d028e01d10153009500540016,0x4400280811000a0602c001c000b0815080380016202a140e800b40456082d001206094004a002501151409c0452601801141a89ce062002b0113000ac0056002b01129a0bc001e5a243c0480030601e6a234405000241018400f3c04008880044000800000088420000220040280000a43e7000010f0e0000000721d5000000000,524⟩,
  ⟨[13,13,9],0x20201c401860149010c00ce004e0010,0xc000600030001808b0011200000000060000,668⟩,
  ⟨[13,13,13,9],0x14300c50048000a,0x1000018000e1007000a880040,669⟩,
  ⟨[13,13,13,13,9],0x430005,0xf800080,670⟩]
def gateData42 : Array RowGate := #[
  ⟨[13,13,13,13,13,9],0x2,0x40,671⟩,
  ⟨[14,13,13,13,9],0x4,0x40,670⟩,
  ⟨[15,13,13,13,9],0x4,0x40,670⟩,
  ⟨[16,13,13,13,9],0x4,0x40,670⟩,
  ⟨[17,13,13,13,9],0x4,0x40,670⟩,
  ⟨[18,13,13,13,9],0x4,0x40,670⟩,
  ⟨[14,13,13,9],0xc200840047000a,0x6a00060003800040,669⟩,
  ⟨[14,14,13,13,9],0x4,0x40,678⟩,
  ⟨[15,14,13,13,9],0x4,0x80,678⟩,
  ⟨[16,14,13,13,9],0x4,0x80,678⟩,
  ⟨[17,14,13,13,9],0x4,0x80,678⟩,
  ⟨[15,13,13,9],0xc400460009,0x34000c18060003860040,669⟩,
  ⟨[15,15,13,13,9],0x4,0x80,683⟩,
  ⟨[16,15,13,13,9],0x4,0x80,683⟩,
  ⟨[17,15,13,13,9],0x4,0x80,683⟩,
  ⟨[16,13,13,9],0x8400460009,0x350003000040,669⟩]
def gateData43 : Array RowGate := #[
  ⟨[16,16,13,13,9],0x4,0x80,687⟩,
  ⟨[17,16,13,13,9],0x3,0x40,687⟩,
  ⟨[17,13,13,9],0x7,0x40,669⟩,
  ⟨[18,13,13,9],0x6,0x40,669⟩,
  ⟨[19,13,13,9],0x6,0x40,669⟩,
  ⟨[20,13,13,9],0x6,0x40,669⟩,
  ⟨[21,13,13,9],0x6,0x40,669⟩,
  ⟨[22,13,13,9],0x5,0x40,669⟩,
  ⟨[14,13,9],0x20301c60188010b00ce004d000f,0x8c40460022f0000008b8145a000000000c0000,668⟩,
  ⟨[14,14,13,9],0xc400860009,0xc00070000800042,696⟩,
  ⟨[14,14,14,13,9],0x4,0x80,697⟩,
  ⟨[15,14,14,13,9],0x4,0x80,697⟩,
  ⟨[16,14,14,13,9],0x4,0x80,697⟩,
  ⟨[17,14,14,13,9],0x4,0x80,697⟩,
  ⟨[15,14,13,9],0x10400860009,0x680018200c00070800800044,696⟩,
  ⟨[15,15,14,13,9],0x4,0x80,702⟩]
def gateData44 : Array RowGate := #[
  ⟨[16,15,14,13,9],0x4,0x80,702⟩,
  ⟨[17,15,14,13,9],0x3,0x40,702⟩,
  ⟨[16,14,13,9],0xc400460008,0x6a000600038a0040,696⟩,
  ⟨[16,16,14,13,9],0x3,0x40,706⟩,
  ⟨[17,14,13,9],0x6,0x40,696⟩,
  ⟨[18,14,13,9],0x6,0x40,696⟩,
  ⟨[19,14,13,9],0x6,0x40,696⟩,
  ⟨[20,14,13,9],0x6,0x40,696⟩,
  ⟨[21,14,13,9],0x5,0x40,696⟩,
  ⟨[22,14,13,9],0x5,0x40,696⟩,
  ⟨[15,13,9],0x1c301850148010a00cd004d000f,0x46a0003011a008cc046400000000120000,668⟩,
  ⟨[15,15,13,9],0x10400860009,0x80000c00070400800043,714⟩,
  ⟨[15,15,15,13,9],0x4,0x80,715⟩,
  ⟨[16,15,15,13,9],0x3,0x40,715⟩,
  ⟨[16,15,13,9],0xc300450007,0x1a00060003880040,714⟩,
  ⟨[16,16,15,13,9],0x3,0x40,718⟩]
def gateData45 : Array RowGate := #[
  ⟨[17,15,13,9],0x6,0x40,714⟩,
  ⟨[18,15,13,9],0x6,0x40,714⟩,
  ⟨[19,15,13,9],0x6,0x40,714⟩,
  ⟨[20,15,13,9],0x5,0x40,714⟩,
  ⟨[21,15,13,9],0x5,0x40,714⟩,
  ⟨[16,13,9],0x1810144010600c9008c004c000d,0x300018000c046e02360002000000,668⟩,
  ⟨[16,16,13,9],0xc300450007,0x4000060003860040,725⟩,
  ⟨[16,16,16,13,9],0x3,0x40,726⟩,
  ⟨[17,16,13,9],0x6,0x40,725⟩,
  ⟨[18,16,13,9],0x6,0x40,725⟩,
  ⟨[19,16,13,9],0x5,0x40,725⟩,
  ⟨[20,16,13,9],0x5,0x40,725⟩,
  ⟨[21,16,13,9],0x5,0x40,725⟩,
  ⟨[17,13,9],0x142010400c60088004a000c,0x18000c000600000000000000,668⟩,
  ⟨[17,17,13,9],0x6,0x40,733⟩,
  ⟨[18,17,13,9],0x5,0x40,733⟩]
def gateData46 : Array RowGate := #[
  ⟨[19,17,13,9],0x5,0x40,733⟩,
  ⟨[20,17,13,9],0x5,0x40,733⟩,
  ⟨[21,17,13,9],0x5,0x40,733⟩,
  ⟨[18,13,9],0x10400c60088004a000c,0xc000600040000000000,668⟩,
  ⟨[18,18,13,9],0x5,0x40,739⟩,
  ⟨[19,18,13,9],0x5,0x40,739⟩,
  ⟨[20,18,13,9],0x5,0x40,739⟩,
  ⟨[19,13,9],0x10400c60088004a000c,0xc000600040000000000,668⟩,
  ⟨[19,19,13,9],0x5,0x40,743⟩,
  ⟨[20,19,13,9],0x5,0x40,743⟩,
  ⟨[20,13,9],0xc500870049000b,0x600000000000000,668⟩,
  ⟨[20,20,13,9],0x4,0x40,746⟩,
  ⟨[21,13,9],0x9,0x0,668⟩,
  ⟨[22,13,9],0x9,0x0,668⟩,
  ⟨[23,13,9],0x8,0x0,668⟩,
  ⟨[24,13,9],0x8,0x0,668⟩]
def gateData47 : Array RowGate := #[
  ⟨[25,13,9],0x8,0x0,668⟩,
  ⟨[26,13,9],0x8,0x0,668⟩,
  ⟨[14,9],0xd010cc40000000000000000000000000000000000000c820c440c060bc800000000000000000000000000000b830b050ac70a49098c08ce000000000000000008810843080607c8074b06cd060f04d104120000000003c2038403470309028c024e02100152009400540016,0x9804940249012400130004600270005000b44052001801239005c048c52452c0b80910c4866824001200154004a00250121140940482602701201a8fce0140009102994030b47c800a00048c030d044023d011e000200000023b051d008e400000000211c18000000018004400000000,524⟩,
  ⟨[14,14,9],0x1830146010800ca008c004d000f,0x301260092c000600030002000000,754⟩,
  ⟨[14,14,14,9],0xc400460009,0x18000e1807000a8a0040,755⟩,
  ⟨[14,14,14,14,9],0x4,0x80,756⟩,
  ⟨[15,14,14,14,9],0x4,0x80,756⟩,
  ⟨[16,14,14,14,9],0x4,0x80,756⟩,
  ⟨[17,14,14,14,9],0x3,0x40,756⟩,
  ⟨[15,14,14,9],0x10400860009,0x680018100c00070400800043,755⟩,
  ⟨[15,15,14,14,9],0x4,0x80,761⟩,
  ⟨[16,15,14,14,9],0x3,0x40,761⟩,
  ⟨[16,14,14,9],0xc300450007,0x1a00060003880040,755⟩,
  ⟨[16,16,14,14,9],0x3,0x40,764⟩,
  ⟨[17,14,14,9],0x6,0x40,755⟩,
  ⟨[18,14,14,9],0x6,0x40,755⟩]
def gateData48 : Array RowGate := #[
  ⟨[19,14,14,9],0x6,0x40,755⟩,
  ⟨[20,14,14,9],0x5,0x40,755⟩,
  ⟨[21,14,14,9],0x5,0x40,755⟩,
  ⟨[15,14,9],0x1c101840147010900cc004c000d,0x60003004200938049a00000000100000,754⟩,
  ⟨[15,15,14,9],0x8300450007,0x60003800040,771⟩,
  ⟨[15,15,15,14,9],0x3,0x40,772⟩,
  ⟨[16,15,15,14,9],0x3,0x40,772⟩,
  ⟨[16,15,14,9],0xc300450007,0x4000060003860040,771⟩,
  ⟨[16,16,15,14,9],0x3,0x40,775⟩,
  ⟨[17,15,14,9],0x6,0x40,771⟩,
  ⟨[18,15,14,9],0x6,0x40,771⟩,
  ⟨[19,15,14,9],0x5,0x40,771⟩,
  ⟨[20,15,14,9],0x5,0x40,771⟩,
  ⟨[21,15,14,9],0x5,0x40,771⟩,
  ⟨[16,14,9],0x182010400c60088004a000c,0x3000200010200800040000000000,754⟩,
  ⟨[16,16,14,9],0x6,0x40,782⟩]
def gateData49 : Array RowGate := #[
  ⟨[17,16,14,9],0x6,0x40,782⟩,
  ⟨[18,16,14,9],0x5,0x40,782⟩,
  ⟨[19,16,14,9],0x5,0x40,782⟩,
  ⟨[20,16,14,9],0x5,0x40,782⟩,
  ⟨[21,16,14,9],0x5,0x40,782⟩,
  ⟨[17,14,9],0x10400c60088004a000c,0xc000600040000000000,754⟩,
  ⟨[17,17,14,9],0x5,0x40,789⟩,
  ⟨[18,17,14,9],0x5,0x40,789⟩,
  ⟨[19,17,14,9],0x5,0x40,789⟩,
  ⟨[20,17,14,9],0x5,0x40,789⟩,
  ⟨[18,14,9],0x14401060088004a000c,0x18000c000000040c00000000,754⟩,
  ⟨[18,18,14,9],0x5,0x40,794⟩,
  ⟨[19,18,14,9],0x5,0x40,794⟩,
  ⟨[20,18,14,9],0x5,0x40,794⟩,
  ⟨[19,14,9],0x10300c500870049000b,0xc000800040000000000,754⟩,
  ⟨[19,19,14,9],0x5,0x40,798⟩]
def gateData50 : Array RowGate := #[
  ⟨[20,19,14,9],0x4,0x40,798⟩,
  ⟨[20,14,9],0x9,0x0,754⟩,
  ⟨[21,14,9],0x9,0x0,754⟩,
  ⟨[22,14,9],0x8,0x0,754⟩,
  ⟨[23,14,9],0x8,0x0,754⟩,
  ⟨[24,14,9],0x8,0x0,754⟩,
  ⟨[25,14,9],0x8,0x0,754⟩,
  ⟨[26,14,9],0x7,0x0,754⟩,
  ⟨[15,9],0xcc30000000000000000000000000000000000000c810c430c050bc700000000000000000000000000000b820b440a8609c8094a088d00000000000000000841080307c50787070a068c05ce0510045100000000040103c403860348030b028d020f019100d300530014,0x4c0025f012f00974008a000b0014000380016102a14070002c44b8381d012d9207404b45a59301680094005e0025001480960905202572c0c00958c4aa6818012a1c030f016000a14049601004a60252001100020001002512c02809409000024f140000000700878000000040000,524⟩,
  ⟨[15,15,9],0x1c1018401470109008b004c000d,0x60264013180988000802612402000000,808⟩,
  ⟨[15,15,15,9],0x8300450007,0x60003800040,809⟩,
  ⟨[15,15,15,15,9],0x3,0x40,810⟩,
  ⟨[16,15,15,15,9],0x3,0x40,810⟩,
  ⟨[16,15,15,9],0x6,0x40,809⟩,
  ⟨[17,15,15,9],0x6,0x40,809⟩,
  ⟨[18,15,15,9],0x5,0x40,809⟩]
def gateData51 : Array RowGate := #[
  ⟨[19,15,15,9],0x5,0x40,809⟩,
  ⟨[20,15,15,9],0x5,0x40,809⟩,
  ⟨[21,15,15,9],0x5,0x40,809⟩,
  ⟨[16,15,9],0x142010400c60088004a000c,0x18000c000600040000000000,808⟩,
  ⟨[16,16,15,9],0x6,0x40,819⟩,
  ⟨[17,16,15,9],0x5,0x40,819⟩,
  ⟨[18,16,15,9],0x5,0x40,819⟩,
  ⟨[19,16,15,9],0x5,0x40,819⟩,
  ⟨[20,16,15,9],0x5,0x40,819⟩,
  ⟨[17,15,9],0x10400c60088004a000c,0xc000600040000000000,808⟩,
  ⟨[17,17,15,9],0x5,0x40,825⟩,
  ⟨[18,17,15,9],0x5,0x40,825⟩,
  ⟨[19,17,15,9],0x5,0x40,825⟩,
  ⟨[20,17,15,9],0x5,0x40,825⟩,
  ⟨[18,15,9],0x10300c500870049000b,0xc000600040000000000,808⟩,
  ⟨[18,18,15,9],0x5,0x40,830⟩]
def gateData52 : Array RowGate := #[
  ⟨[19,18,15,9],0x5,0x40,830⟩,
  ⟨[20,18,15,9],0x4,0x40,830⟩,
  ⟨[19,15,9],0xc400860048000a,0x800040000000000,808⟩,
  ⟨[19,19,15,9],0x4,0x40,834⟩,
  ⟨[20,15,9],0x9,0x0,808⟩,
  ⟨[21,15,9],0x8,0x0,808⟩,
  ⟨[22,15,9],0x8,0x0,808⟩,
  ⟨[23,15,9],0x8,0x0,808⟩,
  ⟨[24,15,9],0x8,0x0,808⟩,
  ⟨[25,15,9],0x7,0x0,808⟩,
  ⟨[26,15,9],0x7,0x0,808⟩,
  ⟨[16,9],0xb8200000000000000000000000000000000000000000b020ac40a8600000000000000000000000000000a410a03094508870789068b00000000000000000000064205840546050804ca048c040e03900000000000000341030302c50287024a020d018f011100910013,0x26c0135809a814d200540007000e40032000e093408064001c202c180a00064201c3267200a00064401c42662815000280012102d0c14800a400500018000b80994d02e000938020001000080005000400020000a0000380000000a00000001400000001,524⟩,
  ⟨[16,16,9],0x10400c60088004a000c,0xc000600030000000000,843⟩,
  ⟨[16,16,16,9],0x5,0x40,844⟩,
  ⟨[17,16,16,9],0x5,0x40,844⟩,
  ⟨[18,16,16,9],0x5,0x40,844⟩]
def gateData53 : Array RowGate := #[
  ⟨[19,16,16,9],0x5,0x40,844⟩,
  ⟨[20,16,16,9],0x5,0x40,844⟩,
  ⟨[17,16,9],0x10300c500870049000b,0xc000600040000000000,843⟩,
  ⟨[17,17,16,9],0x5,0x40,850⟩,
  ⟨[18,17,16,9],0x5,0x40,850⟩,
  ⟨[19,17,16,9],0x5,0x40,850⟩,
  ⟨[20,17,16,9],0x4,0x40,850⟩,
  ⟨[18,16,9],0x10300c500870049000b,0xc000600030000000000,843⟩,
  ⟨[18,18,16,9],0x5,0x40,855⟩,
  ⟨[19,18,16,9],0x4,0x40,855⟩,
  ⟨[19,16,9],0xc400860048000a,0x600040000000000,843⟩,
  ⟨[19,19,16,9],0x4,0x40,858⟩,
  ⟨[20,16,9],0x8,0x0,843⟩,
  ⟨[21,16,9],0x8,0x0,843⟩,
  ⟨[22,16,9],0x8,0x0,843⟩,
  ⟨[23,16,9],0x8,0x0,843⟩]
def gateData54 : Array RowGate := #[
  ⟨[24,16,9],0x7,0x0,843⟩,
  ⟨[25,16,9],0x7,0x0,843⟩,
  ⟨[17,9],0xb430b05000000000000000000000000000000000a8209c408c60808070a0000000000000000000006820644060605c8058a050c044e03900000000000000341030302c502870249020c01ce011000910013,0x276013a84190007c003c040a000f024e81811000a020f034e62811000a06064703c0011040a0a9c89058002a0414000a000500028000b809c4b03a027031379a07404dc726d3c020001000080005000400020000a0005000096000d00000002400000005,524⟩,
  ⟨[17,17,9],0x10300c500870049000b,0xc000600030000000000,866⟩,
  ⟨[17,17,17,9],0x5,0x40,867⟩,
  ⟨[18,17,17,9],0x5,0x40,867⟩,
  ⟨[19,17,17,9],0x4,0x40,867⟩,
  ⟨[18,17,9],0xc400860048000a,0x600030000000000,866⟩,
  ⟨[18,18,17,9],0x4,0x40,871⟩,
  ⟨[19,18,17,9],0x4,0x40,871⟩,
  ⟨[19,17,9],0xc400860048000a,0x600030000000000,866⟩,
  ⟨[19,19,17,9],0x4,0x40,874⟩,
  ⟨[20,17,9],0x8,0x0,866⟩,
  ⟨[21,17,9],0x8,0x0,866⟩,
  ⟨[22,17,9],0x8,0x0,866⟩,
  ⟨[23,17,9],0x7,0x0,866⟩]
def gateData55 : Array RowGate := #[
  ⟨[24,17,9],0x7,0x0,866⟩,
  ⟨[25,17,9],0x7,0x0,866⟩,
  ⟨[18,9],0x94400000000000000000000000000000000000008c307c5070706090000000000000000000005c105830545050704c9044b03cd030f000000000000000002c202840246020901cc018e011000900012,0x44001b04184007c101e0008820f834fa201e0008869f0604c001e08088a9ec8058002c001c800e40072001d013d1407404f26023013c1a9dce008000400020002000100008000280000f00000002c00000008,524⟩,
  ⟨[18,18,9],0xc400860048000a,0x4fe027e0000000000,882⟩,
  ⟨[18,18,18,9],0x4,0x40,883⟩,
  ⟨[19,18,18,9],0x4,0x40,883⟩,
  ⟨[19,18,9],0x8,0x0,882⟩,
  ⟨[20,18,9],0x8,0x0,882⟩,
  ⟨[21,18,9],0x8,0x0,882⟩,
  ⟨[22,18,9],0x7,0x0,882⟩,
  ⟨[23,18,9],0x7,0x0,882⟩,
  ⟨[24,18,9],0x7,0x0,882⟩,
  ⟨[25,18,9],0x7,0x0,882⟩,
  ⟨[19,9],0x2830245020701c9018b014d008f0011,0x10000a000500028001400026000340000000a,524⟩,
  ⟨[19,19,9],0x8,0x0,893⟩,
  ⟨[20,19,9],0x8,0x0,893⟩]
def gateData56 : Array RowGate := #[
  ⟨[21,19,9],0x7,0x0,893⟩,
  ⟨[22,19,9],0x7,0x0,893⟩,
  ⟨[23,19,9],0x7,0x0,893⟩,
  ⟨[24,19,9],0x7,0x0,893⟩,
  ⟨[20,9],0x1c401860148010a00cc008e0010,0x200014000a0005000000000c,524⟩,
  ⟨[20,20,9],0x7,0x0,900⟩,
  ⟨[21,20,9],0x7,0x0,900⟩,
  ⟨[22,20,9],0x7,0x0,900⟩,
  ⟨[23,20,9],0x7,0x0,900⟩,
  ⟨[24,20,9],0x6,0x0,900⟩,
  ⟨[21,9],0x1c401860148010a00cc008e0010,0x200014000a0005000280000e,524⟩,
  ⟨[21,21,9],0x7,0x0,906⟩,
  ⟨[22,21,9],0x7,0x0,906⟩,
  ⟨[23,21,9],0x6,0x0,906⟩,
  ⟨[24,21,9],0x6,0x0,906⟩,
  ⟨[22,9],0x145010700c9008b004d000f,0x800050002800140,524⟩]
def gateData57 : Array RowGate := #[
  ⟨[22,22,9],0x6,0x0,911⟩,
  ⟨[23,22,9],0x6,0x0,911⟩,
  ⟨[23,9],0x145010700c9008b004d000f,0x800050002800140,524⟩,
  ⟨[23,23,9],0x6,0x0,914⟩,
  ⟨[24,9],0xc,0x0,524⟩,
  ⟨[25,9],0xc,0x0,524⟩,
  ⟨[26,9],0xc,0x0,524⟩,
  ⟨[27,9],0xb,0x0,524⟩,
  ⟨[28,9],0xb,0x0,524⟩,
  ⟨[29,9],0xb,0x0,524⟩,
  ⟨[30,9],0xa,0x0,524⟩,
  ⟨[31,9],0xa,0x0,524⟩,
  ⟨[10],0x1942190518c70000000000000000000000000000000018811845180617c9178b00000000000000000000000000001743170616c7168a164c160d00000000000000000000000015c515871548150b14cc148e145000000000000000000000140613c8138a134b12ce12501192111400000000000010c410871049100b0f8e0f100e520dd40cd60b98000000000b460b080aca0a8d0a10095208d4081606d805d904db00000487044a040d039002d2025401d6015700d9009b005c001e,0x15880ac0055e02ae015680ab0055602aa015480aa0054e02a6015280168054802a3015100a8400c40027000c00a80053e029e002a800bc053a682f014e1e0bc0536829a44138003d05320298014b80a5800640295341900a50f06402934149220c80026780900060203c9026880900060603cb0269a915d4800a3c051c028d001e80a30f07a028b4145220f4002c803d0009920592018000f0809960594512b80c00078804cd02cb00c00078c04cf02cc288014380a18000a0285380280a10f00088050000120000000080001419e000050462810140001a00,0⟩,
  ⟨[11,10],0x100200000000000000000000000000000000000000000f820f430ec5000000000000000000000000000000000e820e040d860d480c8b000000000000000000000c410bc30b050ac70a4a09cc094e08500000000000000000080307c50788074a070c068f05510413035400000000030302c50288024a020d01cf01910113009500560017,0x64001402c504050002c0014100c0004800301012000c0c158009c05884ac32961000c40070100f001c06b04405c002e0160120b8057e582e015f1a0240018080f20099eaf4057802bb002b8015c00ae02ba38078004c709c4ab93d5c20030001e0813255ba20592018000f0c0996ad8056a0008000400ad0056602b2000000010e00000041400000000,924⟩,
  ⟨[11,11,10],0x2810243020601c8018b010d008f00510012,0x300018000c000602c6000180010c00000041002000000,925⟩,
  ⟨[11,11,11,10],0x1c3018600c9004b000d,0x34001b000380054358e2815001d0e0040,926⟩]
def gateData58 : Array RowGate := #[
  ⟨[11,11,11,11,10],0x8400460008,0x1f000f800080,927⟩,
  ⟨[11,11,11,11,11,10],0x420004,0x8b0045020080,928⟩,
  ⟨[11,11,11,11,11,11,10],0x2,0x40,929⟩,
  ⟨[12,11,11,11,11,11,10],0x2,0x40,929⟩,
  ⟨[12,11,11,11,11,10],0x420004,0x45800080,928⟩,
  ⟨[12,12,11,11,11,11,10],0x2,0x40,932⟩,
  ⟨[13,11,11,11,11,10],0x4,0x80,928⟩,
  ⟨[14,11,11,11,11,10],0x3,0x40,928⟩,
  ⟨[15,11,11,11,11,10],0x3,0x40,928⟩,
  ⟨[16,11,11,11,11,10],0x3,0x40,928⟩,
  ⟨[12,11,11,11,10],0x8300450008,0x30000f800080,927⟩,
  ⟨[12,12,11,11,11,10],0x4,0x80,938⟩,
  ⟨[13,12,11,11,11,10],0x3,0x40,938⟩,
  ⟨[14,12,11,11,11,10],0x3,0x40,938⟩,
  ⟨[15,12,11,11,11,10],0x3,0x40,938⟩,
  ⟨[13,11,11,11,10],0x8300450007,0x300018000080,927⟩]
def gateData59 : Array RowGate := #[
  ⟨[13,13,11,11,11,10],0x3,0x40,943⟩,
  ⟨[14,13,11,11,11,10],0x3,0x40,943⟩,
  ⟨[15,13,11,11,11,10],0x3,0x40,943⟩,
  ⟨[14,11,11,11,10],0x8200440007,0x1b0018000080,927⟩,
  ⟨[14,14,11,11,11,10],0x3,0x40,947⟩,
  ⟨[15,14,11,11,11,10],0x3,0x80,947⟩,
  ⟨[15,11,11,11,10],0x5,0x40,927⟩,
  ⟨[16,11,11,11,10],0x5,0x40,927⟩,
  ⟨[17,11,11,11,10],0x5,0x40,927⟩,
  ⟨[18,11,11,11,10],0x5,0x40,927⟩,
  ⟨[19,11,11,11,10],0x4,0x40,927⟩,
  ⟨[12,11,11,10],0x14101050088004a000d,0xe00068003402c81c0d800040,926⟩,
  ⟨[12,12,11,11,10],0x8200440007,0x30000f800080,955⟩,
  ⟨[12,12,12,11,11,10],0x3,0x40,956⟩,
  ⟨[13,12,12,11,11,10],0x3,0x40,956⟩,
  ⟨[14,12,12,11,11,10],0x3,0x80,956⟩]
def gateData60 : Array RowGate := #[
  ⟨[15,12,12,11,11,10],0x3,0x80,956⟩,
  ⟨[13,12,11,11,10],0x8200440007,0x300018000080,955⟩,
  ⟨[13,13,12,11,11,10],0x3,0x40,961⟩,
  ⟨[14,13,12,11,11,10],0x3,0x40,961⟩,
  ⟨[15,13,12,11,11,10],0x3,0x80,961⟩,
  ⟨[14,12,11,11,10],0x8100440007,0x70018000080,955⟩,
  ⟨[14,14,12,11,11,10],0x3,0x80,965⟩,
  ⟨[15,12,11,11,10],0x5,0x80,955⟩,
  ⟨[16,12,11,11,10],0x5,0x80,955⟩,
  ⟨[17,12,11,11,10],0x5,0x80,955⟩,
  ⟨[18,12,11,11,10],0x4,0x40,955⟩,
  ⟨[19,12,11,11,10],0x4,0x40,955⟩,
  ⟨[13,11,11,10],0x10400c70049000c,0x8000340007000a8e0040,926⟩,
  ⟨[13,13,11,11,10],0x8100440007,0x15000f800080,972⟩,
  ⟨[13,13,13,11,11,10],0x3,0x80,973⟩,
  ⟨[14,13,13,11,11,10],0x3,0x80,973⟩]
def gateData61 : Array RowGate := #[
  ⟨[14,13,11,11,10],0x430006,0x18000080,972⟩,
  ⟨[14,14,13,11,11,10],0x3,0x80,976⟩,
  ⟨[15,13,11,11,10],0x5,0x80,972⟩,
  ⟨[16,13,11,11,10],0x5,0x80,972⟩,
  ⟨[17,13,11,11,10],0x4,0x40,972⟩,
  ⟨[18,13,11,11,10],0x4,0x40,972⟩,
  ⟨[19,13,11,11,10],0x4,0x40,972⟩,
  ⟨[14,11,11,10],0xc300860049000b,0x6a0020000d000040,926⟩,
  ⟨[14,14,11,11,10],0x430005,0x18000080,983⟩,
  ⟨[14,14,14,11,11,10],0x2,0x40,984⟩,
  ⟨[15,14,11,11,10],0x5,0x80,983⟩,
  ⟨[16,14,11,11,10],0x4,0x40,983⟩,
  ⟨[17,14,11,11,10],0x4,0x80,983⟩,
  ⟨[18,14,11,11,10],0x4,0x80,983⟩,
  ⟨[15,11,11,10],0x14100c50047000a,0x16480070001a100600038c0040,926⟩,
  ⟨[15,15,11,11,10],0x4,0x80,990⟩]
def gateData62 : Array RowGate := #[
  ⟨[16,15,11,11,10],0x4,0x80,990⟩,
  ⟨[17,15,11,11,10],0x4,0x80,990⟩,
  ⟨[18,15,11,11,10],0x4,0x80,990⟩,
  ⟨[16,11,11,10],0xc50047000a,0x6a000d0003060040,926⟩,
  ⟨[16,16,11,11,10],0x4,0x80,995⟩,
  ⟨[17,16,11,11,10],0x4,0x1580,995⟩,
  ⟨[18,16,11,11,10],0x4,0x1580,995⟩,
  ⟨[17,11,11,10],0xc40046000a,0x118001c0006820040,926⟩,
  ⟨[17,17,11,11,10],0x4,0x1580,999⟩,
  ⟨[18,11,11,10],0x7,0x40,926⟩,
  ⟨[19,11,11,10],0x7,0x40,926⟩,
  ⟨[20,11,11,10],0x7,0x40,926⟩,
  ⟨[21,11,11,10],0x6,0x40,926⟩,
  ⟨[22,11,11,10],0x6,0x40,926⟩,
  ⟨[23,11,11,10],0x6,0x40,926⟩,
  ⟨[12,11,10],0x283024501c8014a00cd008f004f0011,0x2cd0001800100598180400428e00005963aca0000000000,925⟩]
def gateData63 : Array RowGate := #[
  ⟨[12,12,11,10],0x10500c80049000c,0x6800360007000a840040,1007⟩,
  ⟨[12,12,12,11,10],0x8200440007,0x2a003a040f800080,1008⟩,
  ⟨[12,12,12,12,11,10],0x3,0x40,1009⟩,
  ⟨[13,12,12,12,11,10],0x3,0x40,1009⟩,
  ⟨[14,12,12,12,11,10],0x3,0x40,1009⟩,
  ⟨[15,12,12,12,11,10],0x3,0x80,1009⟩,
  ⟨[13,12,12,11,10],0x8200440006,0x30000f800080,1008⟩,
  ⟨[13,13,12,12,11,10],0x3,0x40,1014⟩,
  ⟨[14,13,12,12,11,10],0x3,0x40,1014⟩,
  ⟨[14,12,12,11,10],0x430006,0xa800080,1008⟩,
  ⟨[14,14,12,12,11,10],0x3,0x80,1017⟩,
  ⟨[15,12,12,11,10],0x5,0x80,1008⟩,
  ⟨[16,12,12,11,10],0x5,0x80,1008⟩,
  ⟨[17,12,12,11,10],0x4,0x40,1008⟩,
  ⟨[18,12,12,11,10],0x4,0x40,1008⟩,
  ⟨[19,12,12,11,10],0x4,0x40,1008⟩]
def gateData64 : Array RowGate := #[
  ⟨[13,12,11,10],0x14400c80049000b,0x1000068010c3807000a8c0040,1007⟩,
  ⟨[13,13,12,11,10],0x8200440006,0x71000f800080,1024⟩,
  ⟨[13,13,13,12,11,10],0x3,0x40,1025⟩,
  ⟨[14,13,13,12,11,10],0x3,0x40,1025⟩,
  ⟨[14,13,12,11,10],0x430005,0x15001d040080,1024⟩,
  ⟨[14,14,13,12,11,10],0x2,0x40,1028⟩,
  ⟨[15,13,12,11,10],0x5,0x80,1024⟩,
  ⟨[16,13,12,11,10],0x4,0x40,1024⟩,
  ⟨[17,13,12,11,10],0x4,0x40,1024⟩,
  ⟨[18,13,12,11,10],0x4,0x40,1024⟩,
  ⟨[14,12,11,10],0x14300c50047000a,0x1a80034000c10060003840040,1007⟩,
  ⟨[14,14,12,11,10],0x5,0x80,1034⟩,
  ⟨[15,14,12,11,10],0x4,0x40,1034⟩,
  ⟨[16,14,12,11,10],0x4,0x40,1034⟩,
  ⟨[17,14,12,11,10],0x4,0x40,1034⟩,
  ⟨[18,14,12,11,10],0x4,0x80,1034⟩]
def gateData65 : Array RowGate := #[
  ⟨[15,12,11,10],0x10100c50047000a,0xdc006a000600038a0040,1007⟩,
  ⟨[15,15,12,11,10],0x4,0x80,1040⟩,
  ⟨[16,15,12,11,10],0x4,0x80,1040⟩,
  ⟨[17,15,12,11,10],0x4,0x80,1040⟩,
  ⟨[18,15,12,11,10],0x4,0x80,1040⟩,
  ⟨[16,12,11,10],0xc40046000a,0x38000d0003040040,1007⟩,
  ⟨[16,16,12,11,10],0x4,0x80,1045⟩,
  ⟨[17,16,12,11,10],0x4,0x1580,1045⟩,
  ⟨[17,12,11,10],0xc400460009,0xdc0038180d00030a0040,1007⟩,
  ⟨[17,17,12,11,10],0x4,0x80,1048⟩,
  ⟨[18,12,11,10],0x7,0x40,1007⟩,
  ⟨[19,12,11,10],0x7,0x40,1007⟩,
  ⟨[20,12,11,10],0x6,0x40,1007⟩,
  ⟨[21,12,11,10],0x6,0x40,1007⟩,
  ⟨[22,12,11,10],0x6,0x40,1007⟩,
  ⟨[23,12,11,10],0x6,0x40,1007⟩]
def gateData66 : Array RowGate := #[
  ⟨[13,11,10],0x20201c501870149010c008e004e0010,0xc00060003000180b38000800043000000000,925⟩,
  ⟨[13,13,11,10],0x14300c50048000b,0x1000018000e1807000a8a0040,1056⟩,
  ⟨[13,13,13,11,10],0x430006,0xf800080,1057⟩,
  ⟨[13,13,13,13,11,10],0x3,0x80,1058⟩,
  ⟨[14,13,13,13,11,10],0x2,0x40,1058⟩,
  ⟨[14,13,13,11,10],0x5,0x80,1057⟩,
  ⟨[15,13,13,11,10],0x4,0x40,1057⟩,
  ⟨[16,13,13,11,10],0x4,0x40,1057⟩,
  ⟨[17,13,13,11,10],0x4,0x40,1057⟩,
  ⟨[18,13,13,11,10],0x4,0x80,1057⟩,
  ⟨[14,13,11,10],0x14100c50047000a,0xe00034000c08060003820040,1056⟩,
  ⟨[14,14,13,11,10],0x4,0x80,1066⟩,
  ⟨[15,14,13,11,10],0x4,0x80,1066⟩,
  ⟨[16,14,13,11,10],0x4,0x80,1066⟩,
  ⟨[17,14,13,11,10],0x4,0x80,1066⟩,
  ⟨[18,14,13,11,10],0x4,0x80,1066⟩]
def gateData67 : Array RowGate := #[
  ⟨[15,13,11,10],0x10100c40047000a,0xdc001a00060003880040,1056⟩,
  ⟨[15,15,13,11,10],0x4,0x80,1072⟩,
  ⟨[16,15,13,11,10],0x4,0x80,1072⟩,
  ⟨[17,15,13,11,10],0x4,0x80,1072⟩,
  ⟨[16,13,11,10],0xc400460009,0x70001a180d0003020040,1056⟩,
  ⟨[16,16,13,11,10],0x4,0x80,1076⟩,
  ⟨[17,16,13,11,10],0x4,0x80,1076⟩,
  ⟨[17,13,11,10],0xc400460008,0x1b8007020c6180d0003080040,1056⟩,
  ⟨[17,17,13,11,10],0x3,0x40,1079⟩,
  ⟨[18,13,11,10],0x7,0x40,1056⟩,
  ⟨[19,13,11,10],0x6,0x40,1056⟩,
  ⟨[20,13,11,10],0x6,0x40,1056⟩,
  ⟨[21,13,11,10],0x6,0x40,1056⟩,
  ⟨[22,13,11,10],0x6,0x40,1056⟩,
  ⟨[14,11,10],0x242020401c70149010b00cd004e0010,0x1680000c00de0000004402b3c010e000000000e0000,925⟩,
  ⟨[14,14,11,10],0xc100840047000a,0x3800060003800040,1086⟩]
def gateData68 : Array RowGate := #[
  ⟨[14,14,14,11,10],0x4,0x80,1087⟩,
  ⟨[15,14,14,11,10],0x4,0x80,1087⟩,
  ⟨[16,14,14,11,10],0x4,0x80,1087⟩,
  ⟨[17,14,14,11,10],0x4,0x80,1087⟩,
  ⟨[15,14,11,10],0xc400460009,0x34000c18060003860040,1086⟩,
  ⟨[15,15,14,11,10],0x4,0x80,1092⟩,
  ⟨[16,15,14,11,10],0x4,0x80,1092⟩,
  ⟨[17,15,14,11,10],0x4,0x80,1092⟩,
  ⟨[16,14,11,10],0x8400460009,0x38000d0803000040,1086⟩,
  ⟨[16,16,14,11,10],0x4,0x80,1096⟩,
  ⟨[17,16,14,11,10],0x3,0x40,1096⟩,
  ⟨[17,14,11,10],0x7,0x40,1086⟩,
  ⟨[18,14,11,10],0x6,0x40,1086⟩,
  ⟨[19,14,11,10],0x6,0x40,1086⟩,
  ⟨[20,14,11,10],0x6,0x40,1086⟩,
  ⟨[21,14,11,10],0x6,0x40,1086⟩]
def gateData69 : Array RowGate := #[
  ⟨[22,14,11,10],0x5,0x40,1086⟩,
  ⟨[15,11,10],0x1c30186014800cb008d004d000f,0x6000300018000005a40ad10000000000,925⟩,
  ⟨[15,15,11,10],0x10400860009,0x680018200c00070800800044,1105⟩,
  ⟨[15,15,15,11,10],0x4,0x80,1106⟩,
  ⟨[16,15,15,11,10],0x4,0x80,1106⟩,
  ⟨[17,15,15,11,10],0x3,0x40,1106⟩,
  ⟨[16,15,11,10],0xc400460008,0x7000b2080600038a0040,1105⟩,
  ⟨[16,16,15,11,10],0x3,0x40,1110⟩,
  ⟨[17,15,11,10],0x6,0x40,1105⟩,
  ⟨[18,15,11,10],0x6,0x40,1105⟩,
  ⟨[19,15,11,10],0x6,0x40,1105⟩,
  ⟨[20,15,11,10],0x6,0x40,1105⟩,
  ⟨[21,15,11,10],0x5,0x40,1105⟩,
  ⟨[22,15,11,10],0x5,0x40,1105⟩,
  ⟨[16,11,10],0x1810144010800ca008c004c000d,0x40001801c005a802d30000000000,925⟩,
  ⟨[16,16,11,10],0xc300450007,0x1a00060003880040,1118⟩]
def gateData70 : Array RowGate := #[
  ⟨[16,16,16,11,10],0x3,0x40,1119⟩,
  ⟨[17,16,11,10],0x6,0x40,1118⟩,
  ⟨[18,16,11,10],0x6,0x40,1118⟩,
  ⟨[19,16,11,10],0x6,0x40,1118⟩,
  ⟨[20,16,11,10],0x5,0x40,1118⟩,
  ⟨[21,16,11,10],0x5,0x40,1118⟩,
  ⟨[17,11,10],0x143010500c70089004b000d,0x18000c000800000000000000,925⟩,
  ⟨[17,17,11,10],0x6,0x40,1126⟩,
  ⟨[18,17,11,10],0x6,0x40,1126⟩,
  ⟨[19,17,11,10],0x5,0x40,1126⟩,
  ⟨[20,17,11,10],0x5,0x40,1126⟩,
  ⟨[21,17,11,10],0x5,0x40,1126⟩,
  ⟨[18,11,10],0x10400c60088004a000c,0x10000800000000000000,925⟩,
  ⟨[18,18,11,10],0x5,0x40,1132⟩,
  ⟨[19,18,11,10],0x5,0x40,1132⟩,
  ⟨[20,18,11,10],0x5,0x40,1132⟩]
def gateData71 : Array RowGate := #[
  ⟨[21,18,11,10],0x5,0x40,1132⟩,
  ⟨[19,11,10],0x10400c60088004a000c,0xc000800000000000000,925⟩,
  ⟨[19,19,11,10],0x5,0x40,1137⟩,
  ⟨[20,19,11,10],0x5,0x40,1137⟩,
  ⟨[20,11,10],0x10400c60088004a000c,0xc000800000000000000,925⟩,
  ⟨[20,20,11,10],0x5,0x40,1140⟩,
  ⟨[21,11,10],0x9,0x0,925⟩,
  ⟨[22,11,10],0x9,0x0,925⟩,
  ⟨[23,11,10],0x9,0x0,925⟩,
  ⟨[24,11,10],0x8,0x0,925⟩,
  ⟨[25,11,10],0x8,0x0,925⟩,
  ⟨[26,11,10],0x8,0x0,925⟩,
  ⟨[27,11,10],0x8,0x0,925⟩,
  ⟨[12,10],0x10420fc4000000000000000000000000000000000f810f030e850dc70d090000000000000000000000000c820c040bc60b490acb0a4d090f00000000000000000882084407c70789070c068e0610051204140000000003c203840347030a02cc028e0210015300d500560016,0x700064001c1009000500024201400091005800281012300b000506b8c804802e20412000c43056002b0170900ac05c0502b016f980280012080c216f1a03ce06200380417000b805ba302e001700b70b05c02db341700b68f018000f1c099eb651012000c08079204d10440022016c00b5c00100008000000b58600002d5280224000000858000000040000,924⟩,
  ⟨[12,12,10],0x282024502070189010c00ce00500010,0x3017400b9c000802e61c0200b9485c800000002100000,1149⟩,
  ⟨[12,12,12,10],0xc400870049000b,0x34001b000d800040,1150⟩]
def gateData72 : Array RowGate := #[
  ⟨[12,12,12,12,10],0x8200440006,0x1f000f800080,1151⟩,
  ⟨[12,12,12,12,12,10],0x3,0x40,1152⟩,
  ⟨[13,12,12,12,12,10],0x3,0x40,1152⟩,
  ⟨[14,12,12,12,12,10],0x3,0x40,1152⟩,
  ⟨[13,12,12,12,10],0x430006,0x1d000080,1151⟩,
  ⟨[13,13,12,12,12,10],0x3,0x80,1156⟩,
  ⟨[14,13,12,12,12,10],0x3,0x80,1156⟩,
  ⟨[14,12,12,12,10],0x430005,0x15001d040080,1151⟩,
  ⟨[14,14,12,12,12,10],0x2,0x40,1159⟩,
  ⟨[15,12,12,12,10],0x5,0x80,1151⟩,
  ⟨[16,12,12,12,10],0x4,0x40,1151⟩,
  ⟨[17,12,12,12,10],0x4,0x40,1151⟩,
  ⟨[18,12,12,12,10],0x4,0x40,1151⟩,
  ⟨[13,12,12,10],0x14300c50048000b,0x1000018000e1807000a8a0040,1150⟩,
  ⟨[13,13,12,12,10],0x430006,0xf800080,1165⟩,
  ⟨[13,13,13,12,12,10],0x3,0x80,1166⟩]
def gateData73 : Array RowGate := #[
  ⟨[14,13,13,12,12,10],0x2,0x40,1166⟩,
  ⟨[14,13,12,12,10],0x5,0x80,1165⟩,
  ⟨[15,13,12,12,10],0x4,0x40,1165⟩,
  ⟨[16,13,12,12,10],0x4,0x40,1165⟩,
  ⟨[17,13,12,12,10],0x4,0x40,1165⟩,
  ⟨[18,13,12,12,10],0x4,0x80,1165⟩,
  ⟨[14,12,12,10],0x14100c50047000a,0xe00034000c08060003820040,1150⟩,
  ⟨[14,14,12,12,10],0x4,0x80,1174⟩,
  ⟨[15,14,12,12,10],0x4,0x80,1174⟩,
  ⟨[16,14,12,12,10],0x4,0x80,1174⟩,
  ⟨[17,14,12,12,10],0x4,0x80,1174⟩,
  ⟨[18,14,12,12,10],0x4,0x80,1174⟩,
  ⟨[15,12,12,10],0x10100c40047000a,0xdc001a00060003880040,1150⟩,
  ⟨[15,15,12,12,10],0x4,0x80,1180⟩,
  ⟨[16,15,12,12,10],0x4,0x80,1180⟩,
  ⟨[17,15,12,12,10],0x4,0x80,1180⟩]
def gateData74 : Array RowGate := #[
  ⟨[16,12,12,10],0xc400460009,0x70001a180d0003020040,1150⟩,
  ⟨[16,16,12,12,10],0x4,0x80,1184⟩,
  ⟨[17,16,12,12,10],0x4,0x80,1184⟩,
  ⟨[17,12,12,10],0xc400460008,0x1b8007020c6180d0003080040,1150⟩,
  ⟨[17,17,12,12,10],0x3,0x40,1187⟩,
  ⟨[18,12,12,10],0x7,0x40,1150⟩,
  ⟨[19,12,12,10],0x6,0x40,1150⟩,
  ⟨[20,12,12,10],0x6,0x40,1150⟩,
  ⟨[21,12,12,10],0x6,0x40,1150⟩,
  ⟨[22,12,12,10],0x6,0x40,1150⟩,
  ⟨[13,12,10],0x2c2028402070189014b00cd004e0010,0x60003000200ba8300802e9140180010000858000000060000,1149⟩,
  ⟨[13,13,12,10],0x14300c50048000a,0xd000304018000e1007000a880040,1194⟩,
  ⟨[13,13,13,12,10],0x430005,0xf800080,1195⟩,
  ⟨[13,13,13,13,12,10],0x2,0x40,1196⟩,
  ⟨[14,13,13,12,10],0x4,0x40,1195⟩,
  ⟨[15,13,13,12,10],0x4,0x40,1195⟩]
def gateData75 : Array RowGate := #[
  ⟨[16,13,13,12,10],0x4,0x40,1195⟩,
  ⟨[17,13,13,12,10],0x4,0x40,1195⟩,
  ⟨[18,13,13,12,10],0x4,0x40,1195⟩,
  ⟨[14,13,12,10],0xc100840047000a,0x3800060003800040,1194⟩,
  ⟨[14,14,13,12,10],0x4,0x80,1203⟩,
  ⟨[15,14,13,12,10],0x4,0x80,1203⟩,
  ⟨[16,14,13,12,10],0x4,0x80,1203⟩,
  ⟨[17,14,13,12,10],0x4,0x80,1203⟩,
  ⟨[15,13,12,10],0xc400460009,0x34000c18060003860040,1194⟩,
  ⟨[15,15,13,12,10],0x4,0x80,1208⟩,
  ⟨[16,15,13,12,10],0x4,0x80,1208⟩,
  ⟨[17,15,13,12,10],0x4,0x80,1208⟩,
  ⟨[16,13,12,10],0x8400460009,0x38000d0803000040,1194⟩,
  ⟨[16,16,13,12,10],0x4,0x80,1212⟩,
  ⟨[17,16,13,12,10],0x3,0x40,1212⟩,
  ⟨[17,13,12,10],0x7,0x40,1194⟩]
def gateData76 : Array RowGate := #[
  ⟨[18,13,12,10],0x6,0x40,1194⟩,
  ⟨[19,13,12,10],0x6,0x40,1194⟩,
  ⟨[20,13,12,10],0x6,0x40,1194⟩,
  ⟨[21,13,12,10],0x6,0x40,1194⟩,
  ⟨[22,13,12,10],0x5,0x40,1194⟩,
  ⟨[14,12,10],0x243020601c8014b00cd004d000f,0x180bbc05dc02ed01761400005d6300000000c0000,1149⟩,
  ⟨[14,14,12,10],0xc400860009,0xc00070000800042,1221⟩,
  ⟨[14,14,14,12,10],0x4,0x80,1222⟩,
  ⟨[15,14,14,12,10],0x4,0x80,1222⟩,
  ⟨[16,14,14,12,10],0x4,0x80,1222⟩,
  ⟨[17,14,14,12,10],0x4,0x80,1222⟩,
  ⟨[15,14,12,10],0x10400860009,0x680018200c00070800800044,1221⟩,
  ⟨[15,15,14,12,10],0x4,0x80,1227⟩,
  ⟨[16,15,14,12,10],0x4,0x80,1227⟩,
  ⟨[17,15,14,12,10],0x3,0x40,1227⟩,
  ⟨[16,14,12,10],0xc400460008,0x7000b2080600038a0040,1221⟩]
def gateData77 : Array RowGate := #[
  ⟨[16,16,14,12,10],0x3,0x40,1231⟩,
  ⟨[17,14,12,10],0x6,0x40,1221⟩,
  ⟨[18,14,12,10],0x6,0x40,1221⟩,
  ⟨[19,14,12,10],0x6,0x40,1221⟩,
  ⟨[20,14,12,10],0x6,0x40,1221⟩,
  ⟨[21,14,12,10],0x5,0x40,1221⟩,
  ⟨[22,14,12,10],0x5,0x40,1221⟩,
  ⟨[15,12,10],0x20301c50188014a00cd004d000f,0xc000602f201788000005e010000000120000,1149⟩,
  ⟨[15,15,12,10],0x10400860009,0x80000c00070400800043,1239⟩,
  ⟨[15,15,15,12,10],0x4,0x80,1240⟩,
  ⟨[16,15,15,12,10],0x3,0x40,1240⟩,
  ⟨[16,15,12,10],0xc300450007,0x1a00060003880040,1239⟩,
  ⟨[16,16,15,12,10],0x3,0x40,1243⟩,
  ⟨[17,15,12,10],0x6,0x40,1239⟩,
  ⟨[18,15,12,10],0x6,0x40,1239⟩,
  ⟨[19,15,12,10],0x6,0x40,1239⟩]
def gateData78 : Array RowGate := #[
  ⟨[20,15,12,10],0x5,0x40,1239⟩,
  ⟨[21,15,12,10],0x5,0x40,1239⟩,
  ⟨[16,12,10],0x1810144010600c9008c004c000d,0x300018000c05e802f30002000000,1149⟩,
  ⟨[16,16,12,10],0xc300450007,0x4000060003860040,1250⟩,
  ⟨[16,16,16,12,10],0x3,0x40,1251⟩,
  ⟨[17,16,12,10],0x6,0x40,1250⟩,
  ⟨[18,16,12,10],0x6,0x40,1250⟩,
  ⟨[19,16,12,10],0x5,0x40,1250⟩,
  ⟨[20,16,12,10],0x5,0x40,1250⟩,
  ⟨[21,16,12,10],0x5,0x40,1250⟩,
  ⟨[17,12,10],0x142010400c60088004a000c,0x18000c000800000000000000,1149⟩,
  ⟨[17,17,12,10],0x6,0x40,1258⟩,
  ⟨[18,17,12,10],0x5,0x40,1258⟩,
  ⟨[19,17,12,10],0x5,0x40,1258⟩,
  ⟨[20,17,12,10],0x5,0x40,1258⟩,
  ⟨[21,17,12,10],0x5,0x40,1258⟩]
def gateData79 : Array RowGate := #[
  ⟨[18,12,10],0x10400c60088004a000c,0xc000800040000000000,1149⟩,
  ⟨[18,18,12,10],0x5,0x40,1264⟩,
  ⟨[19,18,12,10],0x5,0x40,1264⟩,
  ⟨[20,18,12,10],0x5,0x40,1264⟩,
  ⟨[19,12,10],0x10400c60088004a000c,0xc000800040000000000,1149⟩,
  ⟨[19,19,12,10],0x5,0x40,1268⟩,
  ⟨[20,19,12,10],0x5,0x40,1268⟩,
  ⟨[20,12,10],0xc500870049000b,0x800000000000000,1149⟩,
  ⟨[20,20,12,10],0x4,0x40,1271⟩,
  ⟨[21,12,10],0x9,0x0,1149⟩,
  ⟨[22,12,10],0x9,0x0,1149⟩,
  ⟨[23,12,10],0x8,0x0,1149⟩,
  ⟨[24,12,10],0x8,0x0,1149⟩,
  ⟨[25,12,10],0x8,0x0,1149⟩,
  ⟨[26,12,10],0x8,0x0,1149⟩,
  ⟨[13,10],0xf010e830000000000000000000000000000000000000e410dc30d060c480000000000000000000000000c010b830b050ac70a4a09cc090e000000000000000008c10883084607c9074b06cd05cf04d103d30000000003810343030602c9028c024e01d0015200d400550016,0x50002200140805800380016080e000586c1c501c000b15830ec1400120024080480090304a002501821209406065818018118c04d06200310180000ac05fe402b017f140ac05fa602f0007940e0c5f8700900060a03cc5f6800900060e03ce5f4900400040008805f202f8017b8000005ec4000017a820000008780000000e0000,924⟩]
def gateData80 : Array RowGate := #[
  ⟨[13,13,10],0x241020401c60188010b00cd004f000f,0x180c2806120003000200c20511a00000002160000,1279⟩,
  ⟨[13,13,13,10],0x10200850048000a,0x680018100c0007040d800040,1280⟩,
  ⟨[13,13,13,13,10],0x430005,0xf800080,1281⟩,
  ⟨[13,13,13,13,13,10],0x2,0x40,1282⟩,
  ⟨[14,13,13,13,10],0x4,0x40,1281⟩,
  ⟨[15,13,13,13,10],0x4,0x80,1281⟩,
  ⟨[16,13,13,13,10],0x4,0x80,1281⟩,
  ⟨[17,13,13,13,10],0x4,0x80,1281⟩,
  ⟨[14,13,13,10],0x8400460009,0x60003800040,1280⟩,
  ⟨[14,14,13,13,10],0x4,0x80,1288⟩,
  ⟨[15,14,13,13,10],0x4,0x80,1288⟩,
  ⟨[16,14,13,13,10],0x4,0x80,1288⟩,
  ⟨[17,14,13,13,10],0x4,0x80,1288⟩,
  ⟨[15,13,13,10],0xc400460009,0x34000c10060003840040,1280⟩,
  ⟨[15,15,13,13,10],0x4,0x80,1293⟩,
  ⟨[16,15,13,13,10],0x4,0x80,1293⟩]
def gateData81 : Array RowGate := #[
  ⟨[17,15,13,13,10],0x3,0x40,1293⟩,
  ⟨[16,13,13,10],0xc400460008,0x7000b2080600038a0040,1280⟩,
  ⟨[16,16,13,13,10],0x3,0x40,1297⟩,
  ⟨[17,13,13,10],0x6,0x40,1280⟩,
  ⟨[18,13,13,10],0x6,0x40,1280⟩,
  ⟨[19,13,13,10],0x6,0x40,1280⟩,
  ⟨[20,13,13,10],0x6,0x40,1280⟩,
  ⟨[21,13,13,10],0x5,0x40,1280⟩,
  ⟨[22,13,13,10],0x5,0x40,1280⟩,
  ⟨[14,13,10],0x1c301850148010a00cd004d000f,0x6000300018000c011c000000020c0000,1279⟩,
  ⟨[14,14,13,10],0xc400460009,0x18000e1807000a8a0040,1305⟩,
  ⟨[14,14,14,13,10],0x4,0x80,1306⟩,
  ⟨[15,14,14,13,10],0x4,0x80,1306⟩,
  ⟨[16,14,14,13,10],0x4,0x80,1306⟩,
  ⟨[17,14,14,13,10],0x3,0x40,1306⟩,
  ⟨[15,14,13,10],0x10400860009,0x80000c00070400800043,1305⟩]
def gateData82 : Array RowGate := #[
  ⟨[15,15,14,13,10],0x4,0x80,1311⟩,
  ⟨[16,15,14,13,10],0x3,0x40,1311⟩,
  ⟨[16,14,13,10],0xc300450007,0x1a00060003880040,1305⟩,
  ⟨[16,16,14,13,10],0x3,0x40,1314⟩,
  ⟨[17,14,13,10],0x6,0x40,1305⟩,
  ⟨[18,14,13,10],0x6,0x40,1305⟩,
  ⟨[19,14,13,10],0x6,0x40,1305⟩,
  ⟨[20,14,13,10],0x5,0x40,1305⟩,
  ⟨[21,14,13,10],0x5,0x40,1305⟩,
  ⟨[15,13,10],0x1c101840147010900cc004c000d,0x6030d01860023c061600000000100000,1279⟩,
  ⟨[15,15,13,10],0x8300450007,0x60003800040,1321⟩,
  ⟨[15,15,15,13,10],0x3,0x40,1322⟩,
  ⟨[16,15,15,13,10],0x3,0x40,1322⟩,
  ⟨[16,15,13,10],0xc300450007,0x4000060003860040,1321⟩,
  ⟨[16,16,15,13,10],0x3,0x40,1325⟩,
  ⟨[17,15,13,10],0x6,0x40,1321⟩]
def gateData83 : Array RowGate := #[
  ⟨[18,15,13,10],0x6,0x40,1321⟩,
  ⟨[19,15,13,10],0x5,0x40,1321⟩,
  ⟨[20,15,13,10],0x5,0x40,1321⟩,
  ⟨[21,15,13,10],0x5,0x40,1321⟩,
  ⟨[16,13,10],0x142010400c60088004a000c,0x18000c000600040000000000,1279⟩,
  ⟨[16,16,13,10],0x6,0x40,1332⟩,
  ⟨[17,16,13,10],0x6,0x40,1332⟩,
  ⟨[18,16,13,10],0x5,0x40,1332⟩,
  ⟨[19,16,13,10],0x5,0x40,1332⟩,
  ⟨[20,16,13,10],0x5,0x40,1332⟩,
  ⟨[21,16,13,10],0x5,0x40,1332⟩,
  ⟨[17,13,10],0x10400c60088004a000c,0xc000600040000000000,1279⟩,
  ⟨[17,17,13,10],0x5,0x40,1339⟩,
  ⟨[18,17,13,10],0x5,0x40,1339⟩,
  ⟨[19,17,13,10],0x5,0x40,1339⟩,
  ⟨[20,17,13,10],0x5,0x40,1339⟩]
def gateData84 : Array RowGate := #[
  ⟨[18,13,10],0x10400c60088004a000c,0xc000600040000000000,1279⟩,
  ⟨[18,18,13,10],0x5,0x40,1344⟩,
  ⟨[19,18,13,10],0x5,0x40,1344⟩,
  ⟨[20,18,13,10],0x5,0x40,1344⟩,
  ⟨[19,13,10],0x10300c500870049000b,0xc000600040000000000,1279⟩,
  ⟨[19,19,13,10],0x5,0x40,1348⟩,
  ⟨[20,19,13,10],0x4,0x40,1348⟩,
  ⟨[20,13,10],0x9,0x0,1279⟩,
  ⟨[21,13,10],0x9,0x0,1279⟩,
  ⟨[22,13,10],0x8,0x0,1279⟩,
  ⟨[23,13,10],0x8,0x0,1279⟩,
  ⟨[24,13,10],0x8,0x0,1279⟩,
  ⟨[25,13,10],0x8,0x0,1279⟩,
  ⟨[26,13,10],0x7,0x0,1279⟩,
  ⟨[14,10],0xb4200000000000000000000000000000000000000000b020ac40a8600000000000000000000000000000a4109c4090608c8080b074d00000000000000000000070306c50687060a058c050e0410035100000000030102c302860248020b01cd018f0151009300530015,0x130017400980023000500028005a180b0005020b440520018018c92c60a02e03172d8b180ac0056002b001280c54904a03142c1280c4cd01400090c0614c48f0140009140618010001003110004000200620030f018700000000010004000000000,924⟩,
  ⟨[14,14,10],0x1820145010700c9008c004c000e,0x3018e00c6c0006031a0002000000,1358⟩]
def gateData85 : Array RowGate := #[
  ⟨[14,14,14,10],0xc400460009,0x18000e1007000a880040,1359⟩,
  ⟨[14,14,14,14,10],0x4,0x80,1360⟩,
  ⟨[15,14,14,14,10],0x4,0x80,1360⟩,
  ⟨[16,14,14,14,10],0x3,0x40,1360⟩,
  ⟨[15,14,14,10],0x8300450007,0x60003800040,1359⟩,
  ⟨[15,15,14,14,10],0x3,0x40,1364⟩,
  ⟨[16,15,14,14,10],0x3,0x40,1364⟩,
  ⟨[16,14,14,10],0xc300450007,0x4000060003860040,1359⟩,
  ⟨[16,16,14,14,10],0x3,0x40,1367⟩,
  ⟨[17,14,14,10],0x6,0x40,1359⟩,
  ⟨[18,14,14,10],0x6,0x40,1359⟩,
  ⟨[19,14,14,10],0x5,0x40,1359⟩,
  ⟨[20,14,14,10],0x5,0x40,1359⟩,
  ⟨[21,14,14,10],0x5,0x40,1359⟩,
  ⟨[15,14,10],0x20101c4014600c8008b004c000d,0xc8806420320018f8a00c063c331d0002000000,1358⟩,
  ⟨[15,15,14,10],0x8300450007,0x1a0003800040,1374⟩]
def gateData86 : Array RowGate := #[
  ⟨[15,15,15,14,10],0x3,0x40,1375⟩,
  ⟨[16,15,15,14,10],0x3,0x40,1375⟩,
  ⟨[16,15,14,10],0x6,0x40,1374⟩,
  ⟨[17,15,14,10],0x6,0x40,1374⟩,
  ⟨[18,15,14,10],0x5,0x40,1374⟩,
  ⟨[19,15,14,10],0x5,0x40,1374⟩,
  ⟨[20,15,14,10],0x5,0x40,1374⟩,
  ⟨[21,15,14,10],0x5,0x40,1374⟩,
  ⟨[16,14,10],0x1c20184014600c8004a000c,0x60003000180000000818000000060000,1358⟩,
  ⟨[16,16,14,10],0x6,0x40,1384⟩,
  ⟨[17,16,14,10],0x5,0x40,1384⟩,
  ⟨[18,16,14,10],0x5,0x40,1384⟩,
  ⟨[19,16,14,10],0x5,0x40,1384⟩,
  ⟨[20,16,14,10],0x5,0x40,1384⟩,
  ⟨[17,14,10],0x184014600c8004a000c,0x3240191800100008300000000c0000,1358⟩,
  ⟨[17,17,14,10],0x5,0x40,1390⟩]
def gateData87 : Array RowGate := #[
  ⟨[18,17,14,10],0x5,0x40,1390⟩,
  ⟨[19,17,14,10],0x5,0x40,1390⟩,
  ⟨[20,17,14,10],0x5,0x40,1390⟩,
  ⟨[18,14,10],0x10300c500870049000b,0xc000600080000000000,1358⟩,
  ⟨[18,18,14,10],0x5,0x40,1395⟩,
  ⟨[19,18,14,10],0x5,0x40,1395⟩,
  ⟨[20,18,14,10],0x4,0x40,1395⟩,
  ⟨[19,14,10],0xc400860048000a,0x600040000000000,1358⟩,
  ⟨[19,19,14,10],0x4,0x40,1399⟩,
  ⟨[20,14,10],0x9,0x0,1358⟩,
  ⟨[21,14,10],0x8,0x0,1358⟩,
  ⟨[22,14,10],0x8,0x0,1358⟩,
  ⟨[23,14,10],0x8,0x0,1358⟩,
  ⟨[24,14,10],0x8,0x0,1358⟩,
  ⟨[25,14,10],0x7,0x0,1358⟩,
  ⟨[26,14,10],0x7,0x0,1358⟩]
def gateData88 : Array RowGate := #[
  ⟨[15,10],0xbc100000000000000000000000000000000000000000b810b030ac5000000000000000000000000000000000a8309c509070849070c0000000000000000000006c206840647060805ca054d048f03d00000000003810343030502c7028a024c01ce015000d300520014,0x680330000880cbc208a002800070002c1054200e0005860a8501c000b159710064001c100b1d9694cb0b04a0025001280094005200290195980600654680c3805800284012500401948008806500008000400014064e5000019306000064a40000000020000,924⟩,
  ⟨[15,15,10],0x1c10183010500c8008b004b000d,0x66a0334000180ccc366403310002000000,1408⟩,
  ⟨[15,15,15,10],0xc300450007,0x340007000a880040,1409⟩,
  ⟨[15,15,15,15,10],0x3,0x40,1410⟩,
  ⟨[16,15,15,10],0x6,0x40,1409⟩,
  ⟨[17,15,15,10],0x5,0x40,1409⟩,
  ⟨[18,15,15,10],0x5,0x40,1409⟩,
  ⟨[19,15,15,10],0x5,0x40,1409⟩,
  ⟨[20,15,15,10],0x5,0x40,1409⟩,
  ⟨[16,15,10],0x10400c60088004a000c,0xcdc066c00030000000000,1408⟩,
  ⟨[16,16,15,10],0x5,0x40,1417⟩,
  ⟨[17,16,15,10],0x5,0x40,1417⟩,
  ⟨[18,16,15,10],0x5,0x40,1417⟩,
  ⟨[19,16,15,10],0x5,0x40,1417⟩,
  ⟨[20,16,15,10],0x5,0x40,1417⟩,
  ⟨[17,15,10],0x143010500870049000b,0x19c80ce0000000041400000000,1408⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,17,15,10],0x5,0x40,1423⟩,
  ⟨[18,17,15,10],0x5,0x40,1423⟩,
  ⟨[19,17,15,10],0x5,0x40,1423⟩,
  ⟨[20,17,15,10],0x4,0x40,1423⟩,
  ⟨[18,15,10],0x10300c500870049000b,0xcec067400030000000000,1408⟩,
  ⟨[18,18,15,10],0x5,0x40,1428⟩,
  ⟨[19,18,15,10],0x4,0x40,1428⟩,
  ⟨[19,15,10],0xc400860048000a,0x600080000000000,1408⟩,
  ⟨[19,19,15,10],0x4,0x40,1431⟩,
  ⟨[20,15,10],0x8,0x0,1408⟩,
  ⟨[21,15,10],0x8,0x0,1408⟩,
  ⟨[22,15,10],0x8,0x0,1408⟩,
  ⟨[23,15,10],0x8,0x0,1408⟩,
  ⟨[24,15,10],0x7,0x0,1408⟩,
  ⟨[25,15,10],0x7,0x0,1408⟩,
  ⟨[16,10],0xa0209c4000000000000000000000000000000000982094408860788068a00000000000000000000060205c405860548050a048c03ce0350000000000000030102c302870249020b01cc014e00d000510013,0x1300d0c104c0039001c80064001c182c140a00064101c282c180a00064301c3b42241500d04168000290014800a40050033f2c0b80cf8c67a681700049a0100008033c0004000200010000500001a000000048000000080000,924⟩]
def gateData90 : Array RowGate := #[
  ⟨[16,16,10],0x10300c500870049000b,0xd14068800030000000000,1439⟩,
  ⟨[16,16,16,10],0x5,0x40,1440⟩,
  ⟨[17,16,16,10],0x5,0x40,1440⟩,
  ⟨[18,16,16,10],0x5,0x40,1440⟩,
  ⟨[19,16,16,10],0x5,0x40,1440⟩,
  ⟨[20,16,16,10],0x4,0x40,1440⟩,
  ⟨[17,16,10],0x10300c500870049000b,0xd1c068c00030000000000,1439⟩,
  ⟨[17,17,16,10],0x5,0x40,1446⟩,
  ⟨[18,17,16,10],0x5,0x40,1446⟩,
  ⟨[19,17,16,10],0x4,0x40,1446⟩,
  ⟨[18,16,10],0xc400860048000a,0x69000030000000000,1439⟩,
  ⟨[18,18,16,10],0x4,0x40,1450⟩,
  ⟨[19,18,16,10],0x4,0x40,1450⟩,
  ⟨[19,16,10],0xc400860048000a,0x69200030000000000,1439⟩,
  ⟨[19,19,16,10],0x4,0x40,1453⟩,
  ⟨[20,16,10],0x8,0x0,1439⟩]
def gateData91 : Array RowGate := #[
  ⟨[21,16,10],0x8,0x0,1439⟩,
  ⟨[22,16,10],0x8,0x0,1439⟩,
  ⟨[23,16,10],0x7,0x0,1439⟩,
  ⟨[24,16,10],0x7,0x0,1439⟩,
  ⟨[25,16,10],0x7,0x0,1439⟩,
  ⟨[17,10],0xa4109c300000000000000000000000000000000098108c308050707064900000000000000000000060105c305850547050904cb044d038f0000000000000341030302c50289024b020d01ce011000910013,0x1a9800d00066083c000a000f016a41014001e04d4440220014081e06d4060220014100c900a8069e00280014000a00050001701a718074069a6b4c38020001000100008000400d2c06940000000094000c00000002000000004,924⟩,
  ⟨[17,17,10],0x10300c500870049000b,0xd5806aa03540002000000,1461⟩,
  ⟨[17,17,17,10],0x5,0x40,1462⟩,
  ⟨[18,17,17,10],0x4,0x40,1462⟩,
  ⟨[19,17,17,10],0x4,0x40,1462⟩,
  ⟨[18,17,10],0xc400860048000a,0x6b003570000000000,1461⟩,
  ⟨[18,18,17,10],0x4,0x40,1466⟩,
  ⟨[19,18,17,10],0x4,0x40,1466⟩,
  ⟨[19,17,10],0x8,0x0,1461⟩,
  ⟨[20,17,10],0x8,0x0,1461⟩,
  ⟨[21,17,10],0x8,0x0,1461⟩]
def gateData92 : Array RowGate := #[
  ⟨[22,17,10],0x7,0x0,1461⟩,
  ⟨[23,17,10],0x7,0x0,1461⟩,
  ⟨[24,17,10],0x7,0x0,1461⟩,
  ⟨[25,17,10],0x7,0x0,1461⟩,
  ⟨[18,10],0x8c200000000000000000000000000000000000008420784068605880000000000000000000000000542050404c60488044a03cc030e000000000000000002c202840248020a01cb018d011000900012,0x110006c0861001f02044007c135f0c0f00044207c1b5e1413000781022235d1c16000a000720039001c8007406b8582301ad98d68d008000401ac8002000100008000280000e00000002800000007,924⟩,
  ⟨[18,18,10],0xc400860048000a,0x6c203600002000000,1476⟩,
  ⟨[18,18,18,10],0x4,0x40,1477⟩,
  ⟨[19,18,10],0x8,0x0,1476⟩,
  ⟨[20,18,10],0x8,0x0,1476⟩,
  ⟨[21,18,10],0x7,0x0,1476⟩,
  ⟨[22,18,10],0x7,0x0,1476⟩,
  ⟨[23,18,10],0x7,0x0,1476⟩,
  ⟨[24,18,10],0x7,0x0,1476⟩,
  ⟨[19,10],0x242020401c60188014a010c008e0010,0x4000280014000200003000000009,924⟩,
  ⟨[19,19,10],0x8,0x0,1485⟩,
  ⟨[20,19,10],0x7,0x0,1485⟩]
def gateData93 : Array RowGate := #[
  ⟨[21,19,10],0x7,0x0,1485⟩,
  ⟨[22,19,10],0x7,0x0,1485⟩,
  ⟨[23,19,10],0x7,0x0,1485⟩,
  ⟨[24,19,10],0x6,0x0,1485⟩,
  ⟨[20,10],0x20401c60188014a010c008e0010,0x4000280014000a0001340000000b,924⟩,
  ⟨[20,20,10],0x7,0x0,1492⟩,
  ⟨[21,20,10],0x7,0x0,1492⟩,
  ⟨[22,20,10],0x7,0x0,1492⟩,
  ⟨[23,20,10],0x6,0x0,1492⟩,
  ⟨[24,20,10],0x6,0x0,1492⟩,
  ⟨[21,10],0x1c401860148010a00cc008e0010,0x200014000a0005000280000d,924⟩,
  ⟨[21,21,10],0x7,0x0,1498⟩,
  ⟨[22,21,10],0x6,0x0,1498⟩,
  ⟨[23,21,10],0x6,0x0,1498⟩,
  ⟨[22,10],0x145010700c9008b004d000f,0x800050002800140,924⟩,
  ⟨[22,22,10],0x6,0x0,1502⟩]
def gateData94 : Array RowGate := #[
  ⟨[23,22,10],0x6,0x0,1502⟩,
  ⟨[23,10],0x145010700c9008b004d000f,0x800050002800140,924⟩,
  ⟨[23,23,10],0x6,0x0,1505⟩,
  ⟨[24,10],0xc,0x0,924⟩,
  ⟨[25,10],0xc,0x0,924⟩,
  ⟨[26,10],0xb,0x0,924⟩,
  ⟨[27,10],0xb,0x0,924⟩,
  ⟨[28,10],0xb,0x0,924⟩,
  ⟨[29,10],0xa,0x0,924⟩,
  ⟨[30,10],0xa,0x0,924⟩,
  ⟨[11],0x180117c317860000000000000000000000000000000000001743170516c7168900000000000000000000000000001642160415c61588154a150c00000000000000000000000014c414851447140913cb138d134f00000000000000000000130512c61288124a120c11ce115010d20000000000001083104610070fc90f8c0f0f0e510d930cd50bd7000000000b850b470b090acc0a4f099108d30855071705d9049b00000446040803cc034f02d1025301d5015700d9009a005c001d,0xe5c072c039501ca00e4c0724039101c800e3c071c038d01c600e2c0714038901c400e1c070c005a002d00e1407080383003100188004e001801c11e06007028b8001bf80df800aa037d001780df0e05e037b3dbd200bc06f28b784813801c8f01e802700061603d26eeb37601ba80dd006e6003201b91c0c806e27b70401900dbd16dc903200099e0240018080f2409a2db56012000c0c079604d36d8c00900060a03cd026ab6b69b500da406d0000801b39ad9806ca800500001e0000000380001b22600006c6880001b1000000,0⟩,
  ⟨[11,11],0xfc20f44000000000000000000000000000000000f010ec30e450dc70d090000000000000000000000000cc10c430c060bc80b8a0b0d0a8f00000000000000000a410a0309c6094908cb07cd06900552045500000000040203c403870349030c02ce0211019300d500570016,0x14000b000502030001800090006040240018200900060cea88752000f001c041280094004a002500ea0c06403a7381c000e000ae005701d31015c074a500f0009881387748600f00098c138874673a23c078004c809c4ba141d022030001e1013280b26e7c0044039e000400e7407380000000204e6ce000039a180000000c732980001cc1e0000,1514⟩,
  ⟨[11,11,11],0x1c201850147010a00cd008f00510011,0x60003000180eb8075a03ac01d5800000,1515⟩,
  ⟨[11,11,11,11],0x14201060089004b000d,0xd0006c003603af2018000040,1516⟩,
  ⟨[11,11,11,11,11],0x8300450008,0x1f000f800080,1517⟩,
  ⟨[11,11,11,11,11,11],0x420004,0x45000080,1518⟩]
def gateData95 : Array RowGate := #[
  ⟨[11,11,11,11,11,11,11],0x2,0x40,1519⟩,
  ⟨[12,11,11,11,11,11,11],0x2,0x40,1519⟩,
  ⟨[12,11,11,11,11,11],0x4,0x80,1518⟩,
  ⟨[13,11,11,11,11,11],0x3,0x40,1518⟩,
  ⟨[14,11,11,11,11,11],0x3,0x40,1518⟩,
  ⟨[15,11,11,11,11,11],0x3,0x40,1518⟩,
  ⟨[12,11,11,11,11],0x8300450007,0x71000f800080,1517⟩,
  ⟨[12,12,11,11,11,11],0x3,0x40,1526⟩,
  ⟨[13,12,11,11,11,11],0x3,0x40,1526⟩,
  ⟨[14,12,11,11,11,11],0x3,0x40,1526⟩,
  ⟨[15,12,11,11,11,11],0x3,0x40,1526⟩,
  ⟨[13,11,11,11,11],0x8300450007,0x3b00018000080,1517⟩,
  ⟨[13,13,11,11,11,11],0x3,0x40,1531⟩,
  ⟨[14,13,11,11,11,11],0x3,0x40,1531⟩,
  ⟨[15,13,11,11,11,11],0x3,0x40,1531⟩,
  ⟨[14,11,11,11,11],0x8200440006,0x1b0018000080,1517⟩]
def gateData96 : Array RowGate := #[
  ⟨[14,14,11,11,11,11],0x3,0x40,1535⟩,
  ⟨[15,11,11,11,11],0x5,0x40,1517⟩,
  ⟨[16,11,11,11,11],0x5,0x40,1517⟩,
  ⟨[17,11,11,11,11],0x5,0x80,1517⟩,
  ⟨[18,11,11,11,11],0x4,0x40,1517⟩,
  ⟨[19,11,11,11,11],0x4,0x40,1517⟩,
  ⟨[12,11,11,11],0xc500880049000c,0x34001b000d800040,1516⟩,
  ⟨[12,12,11,11,11],0x8200440007,0x2a003a040f800080,1542⟩,
  ⟨[12,12,12,11,11,11],0x3,0x40,1543⟩,
  ⟨[13,12,12,11,11,11],0x3,0x40,1543⟩,
  ⟨[14,12,12,11,11,11],0x3,0x40,1543⟩,
  ⟨[15,12,12,11,11,11],0x3,0x80,1543⟩,
  ⟨[13,12,11,11,11],0x8200440006,0x30000f800080,1542⟩,
  ⟨[13,13,12,11,11,11],0x3,0x40,1548⟩,
  ⟨[14,13,12,11,11,11],0x3,0x40,1548⟩,
  ⟨[14,12,11,11,11],0x430006,0xa800080,1542⟩]
def gateData97 : Array RowGate := #[
  ⟨[14,14,12,11,11,11],0x3,0x80,1551⟩,
  ⟨[15,12,11,11,11],0x5,0x80,1542⟩,
  ⟨[16,12,11,11,11],0x5,0x80,1542⟩,
  ⟨[17,12,11,11,11],0x4,0x40,1542⟩,
  ⟨[18,12,11,11,11],0x4,0x40,1542⟩,
  ⟨[19,12,11,11,11],0x4,0x40,1542⟩,
  ⟨[13,11,11,11],0x10400c60048000b,0x8000340007000a8c0040,1516⟩,
  ⟨[13,13,11,11,11],0x430006,0x1d000080,1558⟩,
  ⟨[13,13,13,11,11,11],0x3,0x80,1559⟩,
  ⟨[14,13,13,11,11,11],0x3,0x80,1559⟩,
  ⟨[14,13,11,11,11],0x430005,0x15001d040080,1558⟩,
  ⟨[14,14,13,11,11,11],0x2,0x40,1562⟩,
  ⟨[15,13,11,11,11],0x5,0x80,1558⟩,
  ⟨[16,13,11,11,11],0x4,0x40,1558⟩,
  ⟨[17,13,11,11,11],0x4,0x40,1558⟩,
  ⟨[18,13,11,11,11],0x4,0x40,1558⟩]
def gateData98 : Array RowGate := #[
  ⟨[14,11,11,11],0x14300c50047000a,0x1a80034000c10060003840040,1516⟩,
  ⟨[14,14,11,11,11],0x5,0x80,1568⟩,
  ⟨[15,14,11,11,11],0x4,0x40,1568⟩,
  ⟨[16,14,11,11,11],0x4,0x40,1568⟩,
  ⟨[17,14,11,11,11],0x4,0x40,1568⟩,
  ⟨[18,14,11,11,11],0x4,0x80,1568⟩,
  ⟨[15,11,11,11],0x10100c50047000a,0xdc006a000600038a0040,1516⟩,
  ⟨[15,15,11,11,11],0x4,0x80,1574⟩,
  ⟨[16,15,11,11,11],0x4,0x80,1574⟩,
  ⟨[17,15,11,11,11],0x4,0x80,1574⟩,
  ⟨[18,15,11,11,11],0x4,0x80,1574⟩,
  ⟨[16,11,11,11],0xc40046000a,0x6a000d0003040040,1516⟩,
  ⟨[16,16,11,11,11],0x4,0x80,1579⟩,
  ⟨[17,16,11,11,11],0x4,0x1580,1579⟩,
  ⟨[17,11,11,11],0xc400460009,0x118000d00030a0040,1516⟩,
  ⟨[17,17,11,11,11],0x4,0x80,1582⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,11,11,11],0x7,0x40,1516⟩,
  ⟨[19,11,11,11],0x7,0x40,1516⟩,
  ⟨[20,11,11,11],0x6,0x40,1516⟩,
  ⟨[21,11,11,11],0x6,0x40,1516⟩,
  ⟨[22,11,11,11],0x6,0x40,1516⟩,
  ⟨[23,11,11,11],0x6,0x40,1516⟩,
  ⟨[12,11,11],0x20101c40187014900cc008e00500010,0xc000603b401d980000076423b10004000000,1515⟩,
  ⟨[12,12,11,11],0xc400870049000b,0x34001b000d800040,1590⟩,
  ⟨[12,12,12,11,11],0x8200440006,0x1f000f800080,1591⟩,
  ⟨[12,12,12,12,11,11],0x3,0x40,1592⟩,
  ⟨[13,12,12,12,11,11],0x3,0x40,1592⟩,
  ⟨[14,12,12,12,11,11],0x3,0x40,1592⟩,
  ⟨[13,12,12,11,11],0x430006,0x1d000080,1591⟩,
  ⟨[13,13,12,12,11,11],0x3,0x80,1596⟩,
  ⟨[14,13,12,12,11,11],0x3,0x80,1596⟩,
  ⟨[14,12,12,11,11],0x430005,0x15001d040080,1591⟩]
def gateData100 : Array RowGate := #[
  ⟨[14,14,12,12,11,11],0x2,0x40,1599⟩,
  ⟨[15,12,12,11,11],0x5,0x80,1591⟩,
  ⟨[16,12,12,11,11],0x4,0x40,1591⟩,
  ⟨[17,12,12,11,11],0x4,0x40,1591⟩,
  ⟨[18,12,12,11,11],0x4,0x40,1591⟩,
  ⟨[13,12,11,11],0x14300c50088000b,0x1000018000e181b0000800041,1590⟩,
  ⟨[13,13,12,11,11],0x430006,0xf800080,1605⟩,
  ⟨[13,13,13,12,11,11],0x3,0x80,1606⟩,
  ⟨[14,13,13,12,11,11],0x2,0x40,1606⟩,
  ⟨[14,13,12,11,11],0x5,0x80,1605⟩,
  ⟨[15,13,12,11,11],0x4,0x40,1605⟩,
  ⟨[16,13,12,11,11],0x4,0x40,1605⟩,
  ⟨[17,13,12,11,11],0x4,0x40,1605⟩,
  ⟨[18,13,12,11,11],0x4,0x80,1605⟩,
  ⟨[14,12,11,11],0x10100c50087000a,0x700040001a0000800044,1590⟩,
  ⟨[14,14,12,11,11],0x4,0x80,1614⟩]
def gateData101 : Array RowGate := #[
  ⟨[15,14,12,11,11],0x4,0x80,1614⟩,
  ⟨[16,14,12,11,11],0x4,0x80,1614⟩,
  ⟨[17,14,12,11,11],0x4,0x80,1614⟩,
  ⟨[18,14,12,11,11],0x4,0x80,1614⟩,
  ⟨[15,12,11,11],0x10100c40087000a,0xdc001a001a0000800046,1590⟩,
  ⟨[15,15,12,11,11],0x4,0x80,1620⟩,
  ⟨[16,15,12,11,11],0x4,0x80,1620⟩,
  ⟨[17,15,12,11,11],0x4,0x80,1620⟩,
  ⟨[16,12,11,11],0xc400460009,0x70001a180d0003020040,1590⟩,
  ⟨[16,16,12,11,11],0x4,0x80,1624⟩,
  ⟨[17,16,12,11,11],0x4,0x80,1624⟩,
  ⟨[17,12,11,11],0xc400460008,0x1b8007020c6180d0003080040,1590⟩,
  ⟨[17,17,12,11,11],0x3,0x40,1627⟩,
  ⟨[18,12,11,11],0x7,0x40,1590⟩,
  ⟨[19,12,11,11],0x6,0x40,1590⟩,
  ⟨[20,12,11,11],0x6,0x40,1590⟩]
def gateData102 : Array RowGate := #[
  ⟨[21,12,11,11],0x6,0x40,1590⟩,
  ⟨[22,12,11,11],0x6,0x40,1590⟩,
  ⟨[13,11,11],0x20101c401860149010b00ce004f0010,0xc0006000301db0000c076a00000002080000,1515⟩,
  ⟨[13,13,11,11],0x10200850048000a,0x34000c0007080d800040,1634⟩,
  ⟨[13,13,13,11,11],0x430005,0xf800080,1635⟩,
  ⟨[13,13,13,13,11,11],0x2,0x40,1636⟩,
  ⟨[14,13,13,11,11],0x4,0x80,1635⟩,
  ⟨[15,13,13,11,11],0x4,0x80,1635⟩,
  ⟨[16,13,13,11,11],0x4,0x80,1635⟩,
  ⟨[17,13,13,11,11],0x4,0x80,1635⟩,
  ⟨[18,13,13,11,11],0x4,0x80,1635⟩,
  ⟨[14,13,11,11],0x10100c40087000a,0x70000c001b0000800043,1634⟩,
  ⟨[14,14,13,11,11],0x4,0x80,1643⟩,
  ⟨[15,14,13,11,11],0x4,0x80,1643⟩,
  ⟨[16,14,13,11,11],0x4,0x80,1643⟩,
  ⟨[17,14,13,11,11],0x4,0x80,1643⟩]
def gateData103 : Array RowGate := #[
  ⟨[15,13,11,11],0xc400460009,0x34000c18060003860040,1634⟩,
  ⟨[15,15,13,11,11],0x4,0x80,1648⟩,
  ⟨[16,15,13,11,11],0x4,0x80,1648⟩,
  ⟨[17,15,13,11,11],0x4,0x80,1648⟩,
  ⟨[16,13,11,11],0x8400460009,0x350003000040,1634⟩,
  ⟨[16,16,13,11,11],0x4,0x80,1652⟩,
  ⟨[17,16,13,11,11],0x3,0x40,1652⟩,
  ⟨[17,13,11,11],0x7,0x40,1634⟩,
  ⟨[18,13,11,11],0x6,0x40,1634⟩,
  ⟨[19,13,11,11],0x6,0x40,1634⟩,
  ⟨[20,13,11,11],0x6,0x40,1634⟩,
  ⟨[21,13,11,11],0x6,0x40,1634⟩,
  ⟨[22,13,11,11],0x5,0x40,1634⟩,
  ⟨[14,11,11],0x1830146010800cb008d004d000f,0x301dd00ee4077003b70002000000,1515⟩,
  ⟨[14,14,11,11],0xc400860009,0xc00070000800042,1661⟩,
  ⟨[14,14,14,11,11],0x4,0x80,1662⟩]
def gateData104 : Array RowGate := #[
  ⟨[15,14,14,11,11],0x4,0x80,1662⟩,
  ⟨[16,14,14,11,11],0x4,0x80,1662⟩,
  ⟨[17,14,14,11,11],0x4,0x80,1662⟩,
  ⟨[15,14,11,11],0x10400860009,0x680018200c00070800800044,1661⟩,
  ⟨[15,15,14,11,11],0x4,0x80,1667⟩,
  ⟨[16,15,14,11,11],0x4,0x80,1667⟩,
  ⟨[17,15,14,11,11],0x3,0x40,1667⟩,
  ⟨[16,14,11,11],0xc400460008,0x7000b2080600038a0040,1661⟩,
  ⟨[16,16,14,11,11],0x3,0x40,1671⟩,
  ⟨[17,14,11,11],0x6,0x40,1661⟩,
  ⟨[18,14,11,11],0x6,0x40,1661⟩,
  ⟨[19,14,11,11],0x6,0x40,1661⟩,
  ⟨[20,14,11,11],0x6,0x40,1661⟩,
  ⟨[21,14,11,11],0x5,0x40,1661⟩,
  ⟨[22,14,11,11],0x5,0x40,1661⟩,
  ⟨[15,11,11],0x20301c50188010a00cd004d000f,0xc000603bd000000ef0177600000002060000,1515⟩]
def gateData105 : Array RowGate := #[
  ⟨[15,15,11,11],0x10400860009,0x80000c00070400800043,1679⟩,
  ⟨[15,15,15,11,11],0x4,0x80,1680⟩,
  ⟨[16,15,15,11,11],0x3,0x40,1680⟩,
  ⟨[16,15,11,11],0xc300450007,0x1a00060003880040,1679⟩,
  ⟨[16,16,15,11,11],0x3,0x40,1683⟩,
  ⟨[17,15,11,11],0x6,0x40,1679⟩,
  ⟨[18,15,11,11],0x6,0x40,1679⟩,
  ⟨[19,15,11,11],0x6,0x40,1679⟩,
  ⟨[20,15,11,11],0x5,0x40,1679⟩,
  ⟨[21,15,11,11],0x5,0x40,1679⟩,
  ⟨[16,11,11],0x1c101840146010900cc004c000d,0x60003000180efc077c000000020c0000,1515⟩,
  ⟨[16,16,11,11],0xc300450007,0x4000060003860040,1690⟩,
  ⟨[16,16,16,11,11],0x3,0x40,1691⟩,
  ⟨[17,16,11,11],0x6,0x40,1690⟩,
  ⟨[18,16,11,11],0x6,0x40,1690⟩,
  ⟨[19,16,11,11],0x5,0x40,1690⟩]
def gateData106 : Array RowGate := #[
  ⟨[20,16,11,11],0x5,0x40,1690⟩,
  ⟨[21,16,11,11],0x5,0x40,1690⟩,
  ⟨[17,11,11],0x142010400c60088004a000c,0x18000c000800040000000000,1515⟩,
  ⟨[17,17,11,11],0x6,0x40,1698⟩,
  ⟨[18,17,11,11],0x5,0x40,1698⟩,
  ⟨[19,17,11,11],0x5,0x40,1698⟩,
  ⟨[20,17,11,11],0x5,0x40,1698⟩,
  ⟨[21,17,11,11],0x5,0x40,1698⟩,
  ⟨[18,11,11],0x10400c60088004a000c,0xc000800040002000000,1515⟩,
  ⟨[18,18,11,11],0x5,0x40,1704⟩,
  ⟨[19,18,11,11],0x5,0x40,1704⟩,
  ⟨[20,18,11,11],0x5,0x40,1704⟩,
  ⟨[19,11,11],0x10400c60088004a000c,0xc000800040002000000,1515⟩,
  ⟨[19,19,11,11],0x5,0x40,1708⟩,
  ⟨[20,19,11,11],0x5,0x40,1708⟩,
  ⟨[20,11,11],0xc500870049000b,0x800040000000000,1515⟩]
def gateData107 : Array RowGate := #[
  ⟨[20,20,11,11],0x4,0x40,1711⟩,
  ⟨[21,11,11],0x9,0x0,1515⟩,
  ⟨[22,11,11],0x9,0x0,1515⟩,
  ⟨[23,11,11],0x8,0x0,1515⟩,
  ⟨[24,11,11],0x8,0x0,1515⟩,
  ⟨[25,11,11],0x8,0x0,1515⟩,
  ⟨[26,11,11],0x8,0x0,1515⟩,
  ⟨[12,11],0xf410ec30000000000000000000000000000000000000e420dc40d460c8800000000000000000000000000000c420c050bc70b890b0c0a8e00000000000000000a4109c309850908088a078d064f051103d40000000003810343030602c9028b024d01d0015200d400560016,0x700064001c080a0004820280012180a00048a02c001410091c190010000800040002000f40b05e03cf341c000c40070082e001700f38705c03cd24170004ca7985bcb30060003c402663ca35e49c030001e301338271ef210012000c04079004d078e9bc600040016c078a03c401e180f0807827bc0000222000000850000000140000,1514⟩,
  ⟨[12,12,11],0x1c101840146010800cb008e004f0010,0x6000300018000c000603d10004000000,1719⟩,
  ⟨[12,12,12,11],0x10300c70049000b,0x6800360030001d100040,1720⟩,
  ⟨[12,12,12,12,11],0x8200440006,0x73000f800080,1721⟩,
  ⟨[12,12,12,12,12,11],0x3,0x40,1722⟩,
  ⟨[13,12,12,12,12,11],0x3,0x40,1722⟩,
  ⟨[14,12,12,12,12,11],0x3,0x40,1722⟩,
  ⟨[13,12,12,12,11],0x430006,0xf800080,1721⟩,
  ⟨[13,13,12,12,12,11],0x3,0x80,1726⟩]
def gateData108 : Array RowGate := #[
  ⟨[14,13,12,12,12,11],0x2,0x40,1726⟩,
  ⟨[14,12,12,12,11],0x5,0x80,1721⟩,
  ⟨[15,12,12,12,11],0x4,0x40,1721⟩,
  ⟨[16,12,12,12,11],0x4,0x40,1721⟩,
  ⟨[17,12,12,12,11],0x4,0x40,1721⟩,
  ⟨[18,12,12,12,11],0x4,0x80,1721⟩,
  ⟨[13,12,12,11],0x10200850048000a,0x80000c0007080d800040,1720⟩,
  ⟨[13,13,12,12,11],0x430005,0xf800080,1734⟩,
  ⟨[13,13,13,12,12,11],0x2,0x40,1735⟩,
  ⟨[14,13,12,12,11],0x4,0x80,1734⟩,
  ⟨[15,13,12,12,11],0x4,0x80,1734⟩,
  ⟨[16,13,12,12,11],0x4,0x80,1734⟩,
  ⟨[17,13,12,12,11],0x4,0x80,1734⟩,
  ⟨[18,13,12,12,11],0x4,0x80,1734⟩,
  ⟨[14,12,12,11],0x10100c40087000a,0x70000c001b0000800043,1720⟩,
  ⟨[14,14,12,12,11],0x4,0x80,1742⟩]
def gateData109 : Array RowGate := #[
  ⟨[15,14,12,12,11],0x4,0x80,1742⟩,
  ⟨[16,14,12,12,11],0x4,0x80,1742⟩,
  ⟨[17,14,12,12,11],0x4,0x80,1742⟩,
  ⟨[15,12,12,11],0xc400460009,0x34000c18060003860040,1720⟩,
  ⟨[15,15,12,12,11],0x4,0x80,1747⟩,
  ⟨[16,15,12,12,11],0x4,0x80,1747⟩,
  ⟨[17,15,12,12,11],0x4,0x80,1747⟩,
  ⟨[16,12,12,11],0x8400460009,0x350003000040,1720⟩,
  ⟨[16,16,12,12,11],0x4,0x80,1751⟩,
  ⟨[17,16,12,12,11],0x3,0x40,1751⟩,
  ⟨[17,12,12,11],0x7,0x40,1720⟩,
  ⟨[18,12,12,11],0x6,0x40,1720⟩,
  ⟨[19,12,12,11],0x6,0x40,1720⟩,
  ⟨[20,12,12,11],0x6,0x40,1720⟩,
  ⟨[21,12,12,11],0x6,0x40,1720⟩,
  ⟨[22,12,12,11],0x5,0x40,1720⟩]
def gateData110 : Array RowGate := #[
  ⟨[13,12,11],0x1c30185014800cb008d004f000f,0x6000301ea0000007a6108d01e9000000,1719⟩,
  ⟨[13,13,12,11],0xc200850048000a,0x34000c081a000d800040,1760⟩,
  ⟨[13,13,13,12,11],0x430005,0xf800080,1761⟩,
  ⟨[13,13,13,13,12,11],0x2,0x40,1762⟩,
  ⟨[14,13,13,12,11],0x4,0x40,1761⟩,
  ⟨[15,13,13,12,11],0x4,0x80,1761⟩,
  ⟨[16,13,13,12,11],0x4,0x80,1761⟩,
  ⟨[17,13,13,12,11],0x4,0x80,1761⟩,
  ⟨[14,13,12,11],0xc400860009,0x3400070000800042,1760⟩,
  ⟨[14,14,13,12,11],0x4,0x80,1768⟩,
  ⟨[15,14,13,12,11],0x4,0x80,1768⟩,
  ⟨[16,14,13,12,11],0x4,0x80,1768⟩,
  ⟨[17,14,13,12,11],0x4,0x80,1768⟩,
  ⟨[15,13,12,11],0x10400860009,0x80000c00070800800044,1760⟩,
  ⟨[15,15,13,12,11],0x4,0x80,1773⟩,
  ⟨[16,15,13,12,11],0x4,0x80,1773⟩]
def gateData111 : Array RowGate := #[
  ⟨[17,15,13,12,11],0x3,0x40,1773⟩,
  ⟨[16,13,12,11],0xc400460008,0xe0003417aa180600038a0040,1760⟩,
  ⟨[16,16,13,12,11],0x3,0x40,1777⟩,
  ⟨[17,13,12,11],0x6,0x40,1760⟩,
  ⟨[18,13,12,11],0x6,0x40,1760⟩,
  ⟨[19,13,12,11],0x6,0x40,1760⟩,
  ⟨[20,13,12,11],0x6,0x40,1760⟩,
  ⟨[21,13,12,11],0x5,0x40,1760⟩,
  ⟨[22,13,12,11],0x5,0x40,1760⟩,
  ⟨[14,12,11],0x1c301850147010a00cd004d000f,0x6000300018000c011c000000020c0000,1719⟩,
  ⟨[14,14,12,11],0xc400460009,0x18000e1807000a8a0040,1785⟩,
  ⟨[14,14,14,12,11],0x4,0x80,1786⟩,
  ⟨[15,14,14,12,11],0x4,0x80,1786⟩,
  ⟨[16,14,14,12,11],0x4,0x80,1786⟩,
  ⟨[17,14,14,12,11],0x3,0x40,1786⟩,
  ⟨[15,14,12,11],0x10400860009,0x80000c00070400800043,1785⟩]
def gateData112 : Array RowGate := #[
  ⟨[15,15,14,12,11],0x4,0x80,1791⟩,
  ⟨[16,15,14,12,11],0x3,0x40,1791⟩,
  ⟨[16,14,12,11],0xc300450007,0x4000060003880040,1785⟩,
  ⟨[16,16,14,12,11],0x3,0x40,1794⟩,
  ⟨[17,14,12,11],0x6,0x40,1785⟩,
  ⟨[18,14,12,11],0x6,0x40,1785⟩,
  ⟨[19,14,12,11],0x6,0x40,1785⟩,
  ⟨[20,14,12,11],0x5,0x40,1785⟩,
  ⟨[21,14,12,11],0x5,0x40,1785⟩,
  ⟨[15,12,11],0x1810144010700c9008c004c000d,0x3000180f5c011e03d60002000000,1719⟩,
  ⟨[15,15,12,11],0x8300450007,0x60003800040,1801⟩,
  ⟨[15,15,15,12,11],0x3,0x40,1802⟩,
  ⟨[16,15,15,12,11],0x3,0x40,1802⟩,
  ⟨[16,15,12,11],0xc300450007,0x4000060003860040,1801⟩,
  ⟨[16,16,15,12,11],0x3,0x40,1805⟩,
  ⟨[17,15,12,11],0x6,0x40,1801⟩]
def gateData113 : Array RowGate := #[
  ⟨[18,15,12,11],0x6,0x40,1801⟩,
  ⟨[19,15,12,11],0x5,0x40,1801⟩,
  ⟨[20,15,12,11],0x5,0x40,1801⟩,
  ⟨[21,15,12,11],0x5,0x40,1801⟩,
  ⟨[16,12,11],0x142010400c60088004a000c,0x18000c000800040000000000,1719⟩,
  ⟨[16,16,12,11],0x6,0x40,1812⟩,
  ⟨[17,16,12,11],0x6,0x40,1812⟩,
  ⟨[18,16,12,11],0x5,0x40,1812⟩,
  ⟨[19,16,12,11],0x5,0x40,1812⟩,
  ⟨[20,16,12,11],0x5,0x40,1812⟩,
  ⟨[21,16,12,11],0x5,0x40,1812⟩,
  ⟨[17,12,11],0x10400c60088004a000c,0xc000600040000000000,1719⟩,
  ⟨[17,17,12,11],0x5,0x40,1819⟩,
  ⟨[18,17,12,11],0x5,0x40,1819⟩,
  ⟨[19,17,12,11],0x5,0x40,1819⟩,
  ⟨[20,17,12,11],0x5,0x40,1819⟩]
def gateData114 : Array RowGate := #[
  ⟨[18,12,11],0x10400c60088004a000c,0xc000600080000000000,1719⟩,
  ⟨[18,18,12,11],0x5,0x40,1824⟩,
  ⟨[19,18,12,11],0x5,0x40,1824⟩,
  ⟨[20,18,12,11],0x5,0x40,1824⟩,
  ⟨[19,12,11],0x10300c500870049000b,0xc000800040000000000,1719⟩,
  ⟨[19,19,12,11],0x5,0x40,1828⟩,
  ⟨[20,19,12,11],0x4,0x40,1828⟩,
  ⟨[20,12,11],0x9,0x0,1719⟩,
  ⟨[21,12,11],0x9,0x0,1719⟩,
  ⟨[22,12,11],0x8,0x0,1719⟩,
  ⟨[23,12,11],0x8,0x0,1719⟩,
  ⟨[24,12,11],0x8,0x0,1719⟩,
  ⟨[25,12,11],0x8,0x0,1719⟩,
  ⟨[26,12,11],0x7,0x0,1719⟩,
  ⟨[13,11],0xc4200000000000000000000000000000000000000000c020b840b0600000000000000000000000000000ac10a840a460a08098b090d0000000000000000000008c20885084707ca074c060e0491035300000000030102c302850248020a01cd018f015100d300560016,0x11000a0202c001c000b08070002c4012003b001d800ec007603e5281380f90c062002e00200010007c6484001f1160240018100f241c16f84d012000c1007960e0c7c07bdf400480030601e6bde45eea4f700010005b00018000c07b603da01ec800000008700001ec260000,1514⟩,
  ⟨[13,13,11],0x1c201850147010a00cc008f0010,0x603e901f400f9c011203e60000000003,1838⟩]
def gateData115 : Array RowGate := #[
  ⟨[13,13,13,11],0xc2008500480009,0x34001b000d800040,1839⟩,
  ⟨[13,13,13,13,11],0x430005,0xf800080,1840⟩,
  ⟨[13,13,13,13,13,11],0x2,0x40,1841⟩,
  ⟨[14,13,13,13,11],0x4,0x40,1840⟩,
  ⟨[15,13,13,13,11],0x4,0x80,1840⟩,
  ⟨[16,13,13,13,11],0x4,0x80,1840⟩,
  ⟨[17,13,13,13,11],0x4,0x80,1840⟩,
  ⟨[14,13,13,11],0xc400460009,0x18000e1807000a8a0040,1839⟩,
  ⟨[14,14,13,13,11],0x4,0x80,1847⟩,
  ⟨[15,14,13,13,11],0x4,0x80,1847⟩,
  ⟨[16,14,13,13,11],0x4,0x80,1847⟩,
  ⟨[17,14,13,13,11],0x3,0x40,1847⟩,
  ⟨[15,13,13,11],0x8400460009,0x34000c0bea080d000080,1839⟩,
  ⟨[15,15,13,13,11],0x4,0x80,1852⟩,
  ⟨[16,15,13,13,11],0x3,0x40,1852⟩,
  ⟨[16,13,13,11],0xc300450007,0x4000060003880040,1839⟩]
def gateData116 : Array RowGate := #[
  ⟨[16,16,13,13,11],0x3,0x40,1855⟩,
  ⟨[17,13,13,11],0x6,0x40,1839⟩,
  ⟨[18,13,13,11],0x6,0x40,1839⟩,
  ⟨[19,13,13,11],0x6,0x40,1839⟩,
  ⟨[20,13,13,11],0x5,0x40,1839⟩,
  ⟨[21,13,13,11],0x5,0x40,1839⟩,
  ⟨[14,13,11],0x1820144010700c9008c004c000e,0x3000180fb0000603eb0002000000,1838⟩,
  ⟨[14,14,13,11],0xc400460009,0x340007000a880040,1862⟩,
  ⟨[14,14,14,13,11],0x4,0x80,1863⟩,
  ⟨[15,14,14,13,11],0x4,0x80,1863⟩,
  ⟨[16,14,14,13,11],0x3,0x40,1863⟩,
  ⟨[15,14,13,11],0x8300450007,0x60003800040,1862⟩,
  ⟨[15,15,14,13,11],0x3,0x40,1867⟩,
  ⟨[16,15,14,13,11],0x3,0x40,1867⟩,
  ⟨[16,14,13,11],0xc300450007,0x4000060003860040,1862⟩,
  ⟨[16,16,14,13,11],0x3,0x40,1870⟩]
def gateData117 : Array RowGate := #[
  ⟨[17,14,13,11],0x6,0x40,1862⟩,
  ⟨[18,14,13,11],0x6,0x40,1862⟩,
  ⟨[19,14,13,11],0x5,0x40,1862⟩,
  ⟨[20,14,13,11],0x5,0x40,1862⟩,
  ⟨[21,14,13,11],0x5,0x40,1862⟩,
  ⟨[15,13,11],0x20101c40146010800cb004c000d,0xfc407e0000301f788fb807da00000002020000,1838⟩,
  ⟨[15,15,13,11],0x8300450007,0x1a0003800040,1877⟩,
  ⟨[15,15,15,13,11],0x3,0x40,1878⟩,
  ⟨[16,15,15,13,11],0x3,0x40,1878⟩,
  ⟨[16,15,13,11],0x6,0x40,1877⟩,
  ⟨[17,15,13,11],0x6,0x40,1877⟩,
  ⟨[18,15,13,11],0x5,0x40,1877⟩,
  ⟨[19,15,13,11],0x5,0x40,1877⟩,
  ⟨[20,15,13,11],0x5,0x40,1877⟩,
  ⟨[21,15,13,11],0x5,0x40,1877⟩,
  ⟨[16,13,11],0x182014401060088004a000c,0x300018000c000000040c02000000,1838⟩]
def gateData118 : Array RowGate := #[
  ⟨[16,16,13,11],0x6,0x40,1887⟩,
  ⟨[17,16,13,11],0x5,0x40,1887⟩,
  ⟨[18,16,13,11],0x5,0x40,1887⟩,
  ⟨[19,16,13,11],0x5,0x40,1887⟩,
  ⟨[20,16,13,11],0x5,0x40,1887⟩,
  ⟨[17,13,11],0x14401060088004a000c,0x1f980fc8000800041802000000,1838⟩,
  ⟨[17,17,13,11],0x5,0x40,1893⟩,
  ⟨[18,17,13,11],0x5,0x40,1893⟩,
  ⟨[19,17,13,11],0x5,0x40,1893⟩,
  ⟨[20,17,13,11],0x5,0x40,1893⟩,
  ⟨[18,13,11],0x10300c500870049000b,0xc000600080000000000,1838⟩,
  ⟨[18,18,13,11],0x5,0x40,1898⟩,
  ⟨[19,18,13,11],0x5,0x40,1898⟩,
  ⟨[20,18,13,11],0x4,0x40,1898⟩,
  ⟨[19,13,11],0xc400860048000a,0x600040000000000,1838⟩,
  ⟨[19,19,13,11],0x4,0x40,1902⟩]
def gateData119 : Array RowGate := #[
  ⟨[20,13,11],0x9,0x0,1838⟩,
  ⟨[21,13,11],0x8,0x0,1838⟩,
  ⟨[22,13,11],0x8,0x0,1838⟩,
  ⟨[23,13,11],0x8,0x0,1838⟩,
  ⟨[24,13,11],0x8,0x0,1838⟩,
  ⟨[25,13,11],0x7,0x0,1838⟩,
  ⟨[26,13,11],0x7,0x0,1838⟩,
  ⟨[14,11],0xc420bc4000000000000000000000000000000000b820b050a470989084c00000000000000000000080107c40786070906ca064d050f03d200000000000003820345030702ca028c024e01d100d300540014,0xc800500032080a0005010084016000a0a008c02c0014240020070002c101433ff29ff160900056002b001580ff48076003b01fe180280012100c241894fece0140009100616fe907f2880801fc0002007ee03f601fa8000007e84800000002000f00888000000140000,1514⟩,
  ⟨[14,14,11],0x1810144010600c8008b004c000d,0x407020301014080804030004000000,1911⟩,
  ⟨[14,14,14,11],0xc300450008,0x18000e0807000a860040,1912⟩,
  ⟨[14,14,14,14,11],0x4,0x80,1913⟩,
  ⟨[15,14,14,14,11],0x3,0x40,1913⟩,
  ⟨[16,14,14,14,11],0x3,0x40,1913⟩,
  ⟨[15,14,14,11],0x8300450007,0x1a0003800040,1912⟩,
  ⟨[15,15,14,14,11],0x3,0x40,1917⟩,
  ⟨[16,15,14,14,11],0x3,0x40,1917⟩]
def gateData120 : Array RowGate := #[
  ⟨[16,14,14,11],0x6,0x40,1912⟩,
  ⟨[17,14,14,11],0x6,0x40,1912⟩,
  ⟨[18,14,14,11],0x5,0x40,1912⟩,
  ⟨[19,14,14,11],0x5,0x40,1912⟩,
  ⟨[20,14,14,11],0x5,0x40,1912⟩,
  ⟨[21,14,14,11],0x5,0x40,1912⟩,
  ⟨[15,14,11],0x18301450108008b004b000d,0x40b020501024000004080802000000,1911⟩,
  ⟨[15,15,14,11],0xc300450007,0x340007000a880080,1926⟩,
  ⟨[15,15,15,14,11],0x3,0x40,1927⟩,
  ⟨[16,15,14,11],0x6,0x40,1926⟩,
  ⟨[17,15,14,11],0x5,0x40,1926⟩,
  ⟨[18,15,14,11],0x5,0x40,1926⟩,
  ⟨[19,15,14,11],0x5,0x40,1926⟩,
  ⟨[20,15,14,11],0x5,0x40,1926⟩,
  ⟨[16,14,11],0x144010600c8004a000c,0x20681030000600040000120000,1911⟩,
  ⟨[16,16,14,11],0x5,0x40,1934⟩]
def gateData121 : Array RowGate := #[
  ⟨[17,16,14,11],0x5,0x40,1934⟩,
  ⟨[18,16,14,11],0x5,0x40,1934⟩,
  ⟨[19,16,14,11],0x5,0x40,1934⟩,
  ⟨[20,16,14,11],0x5,0x40,1934⟩,
  ⟨[17,14,11],0x10300c500870049000b,0x103c081c00080002000000,1911⟩,
  ⟨[17,17,14,11],0x5,0x40,1940⟩,
  ⟨[18,17,14,11],0x5,0x40,1940⟩,
  ⟨[19,17,14,11],0x5,0x40,1940⟩,
  ⟨[20,17,14,11],0x4,0x40,1940⟩,
  ⟨[18,14,11],0x10300c500870049000b,0x1044082000030002000000,1911⟩,
  ⟨[18,18,14,11],0x5,0x40,1945⟩,
  ⟨[19,18,14,11],0x4,0x40,1945⟩,
  ⟨[19,14,11],0xc400860048000a,0x82400080002000000,1911⟩,
  ⟨[19,19,14,11],0x4,0x40,1948⟩,
  ⟨[20,14,11],0x8,0x0,1911⟩,
  ⟨[21,14,11],0x8,0x0,1911⟩]
def gateData122 : Array RowGate := #[
  ⟨[22,14,11],0x8,0x0,1911⟩,
  ⟨[23,14,11],0x8,0x0,1911⟩,
  ⟨[24,14,11],0x7,0x0,1911⟩,
  ⟨[25,14,11],0x7,0x0,1911⟩,
  ⟨[15,11],0xa810a43000000000000000000000000000000000a01098408c6080806cb0000000000000000000000000683060505c70589054b04ce03910000000000000341030302c60288024a020d014e009100520013,0x1100088002c0016041a0c070002c2832280e0005890607032000e04058d05c91205025000480090404a00250020800a4082c680b00050602490187c15400200010004400080004010500000000024021800000002c133800000000,1514⟩,
  ⟨[15,15,11],0x142010400c60089004a000c,0x18000c000600030002000000,1956⟩,
  ⟨[15,15,15,11],0xc100440007,0xc0007000a860040,1957⟩,
  ⟨[15,15,15,15,11],0x3,0x80,1958⟩,
  ⟨[16,15,15,11],0x5,0x40,1957⟩,
  ⟨[17,15,15,11],0x5,0x40,1957⟩,
  ⟨[18,15,15,11],0x5,0x40,1957⟩,
  ⟨[19,15,15,11],0x5,0x40,1957⟩,
  ⟨[20,15,15,11],0x5,0x40,1957⟩,
  ⟨[16,15,11],0x143010500c70049000b,0x20e0106c000600040000100000,1956⟩,
  ⟨[16,16,15,11],0x5,0x40,1965⟩,
  ⟨[17,16,15,11],0x5,0x40,1965⟩]
def gateData123 : Array RowGate := #[
  ⟨[18,16,15,11],0x5,0x40,1965⟩,
  ⟨[19,16,15,11],0x5,0x40,1965⟩,
  ⟨[20,16,15,11],0x4,0x40,1965⟩,
  ⟨[17,15,11],0x143010500c70049000b,0x20f010740006000000020a0000,1956⟩,
  ⟨[17,17,15,11],0x5,0x40,1971⟩,
  ⟨[18,17,15,11],0x5,0x40,1971⟩,
  ⟨[19,17,15,11],0x4,0x40,1971⟩,
  ⟨[18,15,11],0xc400860048000a,0x83e00080002000000,1956⟩,
  ⟨[18,18,15,11],0x4,0x40,1975⟩,
  ⟨[19,18,15,11],0x4,0x40,1975⟩,
  ⟨[19,15,11],0xc400860048000a,0x84000030002800000,1956⟩,
  ⟨[19,19,15,11],0x4,0x40,1978⟩,
  ⟨[20,15,11],0x8,0x0,1956⟩,
  ⟨[21,15,11],0x8,0x0,1956⟩,
  ⟨[22,15,11],0x8,0x0,1956⟩,
  ⟨[23,15,11],0x7,0x0,1956⟩]
def gateData124 : Array RowGate := #[
  ⟨[24,15,11],0x7,0x0,1956⟩,
  ⟨[25,15,11],0x7,0x0,1956⟩,
  ⟨[16,11],0xa0200000000000000000000000000000000000009c209050847070a000000000000000000000000068206040586054804cb040e0311000000000000000002c302850209018b014d010e00d000520013,0x98001c00190007050b44032000e12160c0500032100e1a15910a89012002d040500024201400091014800a40852501802141909cd02e000932131f09500100008000001090400004230e110000c084200000000060000,1514⟩,
  ⟨[16,16,11],0x10300c500870049000b,0x10bc085c00030002000000,1986⟩,
  ⟨[16,16,16,11],0x5,0x40,1987⟩,
  ⟨[17,16,16,11],0x5,0x40,1987⟩,
  ⟨[18,16,16,11],0x5,0x40,1987⟩,
  ⟨[19,16,16,11],0x4,0x40,1987⟩,
  ⟨[17,16,11],0x143010500c70089000b,0x218810c0000600050000000005,1986⟩,
  ⟨[17,17,16,11],0x5,0x40,1992⟩,
  ⟨[18,17,16,11],0x4,0x40,1992⟩,
  ⟨[19,17,16,11],0x4,0x40,1992⟩,
  ⟨[18,16,11],0xc400860048000a,0x86400030002000000,1986⟩,
  ⟨[18,18,16,11],0x4,0x40,1996⟩,
  ⟨[19,18,16,11],0x4,0x40,1996⟩,
  ⟨[19,16,11],0x8,0x0,1986⟩]
def gateData125 : Array RowGate := #[
  ⟨[20,16,11],0x8,0x0,1986⟩,
  ⟨[21,16,11],0x8,0x0,1986⟩,
  ⟨[22,16,11],0x7,0x0,1986⟩,
  ⟨[23,16,11],0x7,0x0,1986⟩,
  ⟨[24,16,11],0x7,0x0,1986⟩,
  ⟨[25,16,11],0x7,0x0,1986⟩,
  ⟨[17,11],0x941000000000000000000000000000000000000000008c307c6074800000000000000000000000007020644058604c8044a040c038e00000000000000000342030402c8028a024c01ce010f00900012,0x198005000780811000a020f0287a2847021e0e0a40016000a061d8602c00141c3a14058002858723828021c120a0003a0437340200010086c0435021a0001408665001000016010d00000001c00000003,1514⟩,
  ⟨[17,17,11],0xc400860048000a,0x87e043e0002000000,2006⟩,
  ⟨[17,17,17,11],0x4,0x40,2007⟩,
  ⟨[18,17,17,11],0x4,0x40,2007⟩,
  ⟨[19,17,17,11],0x4,0x40,2007⟩,
  ⟨[18,17,11],0xc400860048000a,0xc08820c400002000000,2006⟩,
  ⟨[18,18,17,11],0x4,0x40,2011⟩,
  ⟨[19,17,11],0x8,0x0,2006⟩,
  ⟨[20,17,11],0x8,0x0,2006⟩,
  ⟨[21,17,11],0x7,0x0,2006⟩]
def gateData126 : Array RowGate := #[
  ⟨[22,17,11],0x7,0x0,2006⟩,
  ⟨[23,17,11],0x7,0x0,2006⟩,
  ⟨[24,17,11],0x7,0x0,2006⟩,
  ⟨[18,11],0x80207050647000000000000000000000000060105c3058504c70489040c034f0000000000000000030202c402860249020b018e010f00910012,0x8800f8103c0011041f05120403c00110e238c0b00050002800070002c30543091001c81118b03a044536221c0100010000400018000c00000443140001108400000002400000006,1514⟩,
  ⟨[18,18,11],0xc400860048000a,0x89404490004000000,2019⟩,
  ⟨[18,18,18,11],0x4,0x40,2020⟩,
  ⟨[19,18,11],0x8,0x0,2019⟩,
  ⟨[20,18,11],0x7,0x0,2019⟩,
  ⟨[21,18,11],0x7,0x0,2019⟩,
  ⟨[22,18,11],0x7,0x0,2019⟩,
  ⟨[23,18,11],0x7,0x0,2019⟩,
  ⟨[24,18,11],0x6,0x0,2019⟩,
  ⟨[19,11],0x20401c60188014a010c008e0010,0x4000400014000000002c00000008,1514⟩,
  ⟨[19,19,11],0x7,0x0,2028⟩,
  ⟨[20,19,11],0x7,0x0,2028⟩,
  ⟨[21,19,11],0x7,0x0,2028⟩]
def gateData127 : Array RowGate := #[
  ⟨[22,19,11],0x7,0x0,2028⟩,
  ⟨[23,19,11],0x6,0x0,2028⟩,
  ⟨[24,19,11],0x6,0x0,2028⟩,
  ⟨[20,11],0x244020601c8018a014c008e0010,0x8000800028001400026000340000000a,1514⟩,
  ⟨[20,20,11],0x7,0x0,2035⟩,
  ⟨[21,20,11],0x7,0x0,2035⟩,
  ⟨[22,20,11],0x6,0x0,2035⟩,
  ⟨[23,20,11],0x6,0x0,2035⟩,
  ⟨[21,11],0x1850147010900cb008d000f,0x10000a0005000000000c,1514⟩,
  ⟨[21,21,11],0x6,0x0,2040⟩,
  ⟨[22,21,11],0x6,0x0,2040⟩,
  ⟨[23,21,11],0x6,0x0,2040⟩,
  ⟨[22,11],0x1850147010900cb008d000f,0x10000a0005000280000e,1514⟩,
  ⟨[22,22,11],0x6,0x0,2044⟩,
  ⟨[23,22,11],0x6,0x0,2044⟩,
  ⟨[23,11],0xc,0x0,1514⟩]
def gateData128 : Array RowGate := #[
  ⟨[24,11],0xc,0x0,1514⟩,
  ⟨[25,11],0xb,0x0,1514⟩,
  ⟨[26,11],0xb,0x0,1514⟩,
  ⟨[27,11],0xb,0x0,1514⟩,
  ⟨[28,11],0xa,0x0,1514⟩,
  ⟨[29,11],0xa,0x0,1514⟩,
  ⟨[30,11],0xa,0x0,1514⟩,
  ⟨[12],0x170216c500000000000000000000000000000000000016821644160615c8000000000000000000000000000015811543150514c71489144b000000000000000000000000140213c413861348130a12cc128e000000000000000000001243120511c71189114b110d10ce1090000000000000104210040fc60f880f4b0f0d0e8f0dd10cd40c55000000000c040bc60b880b4a0b0e0a50099208d407d60698055a0000050504c7048b044e03d00352029501d6015800da005b001c,0x2420120c190404810240011fc08fc047d023e011ec08f40479023c011dc08ec0475023a011cc08e400740238811c008de046e0236800a0002e001d0236011ac08d4046902340009c004e0467380c01198f8ca801802322318d28c4981800062518408c0045f002a800c8005e045e3a2e9e0bc08b8845b44178116928b2982f00391a03cf8b0a80a000484030a01e8c575c05000244018600f4e2b3315408a8045302290001408a2680502281c01400006c4f500000000689c88000226a4000089890000225a60000,0⟩,
  ⟨[12,12],0xe420000000000000000000000000000000000000e010d830d040c8500000000000000000000000000000c410bc40b460a48094a088c00000000000000000000084207c407870749070b068e0550041300000000000003820344030702ca028c020f019100d400550016,0x700024001400090805012483016000a0406000300922180c02480a0240018103112478e024001820311647120240018348d2c1c0003c0070084a0025001280094048c34060003c5026684e3a459e030001e38133e4523225200800000402000200910000300018121cd0000486300000010990a90000000120000,2055⟩,
  ⟨[12,12,12],0x1830145010700ca008d004f000f,0x300018000c092a04940249800000,2056⟩,
  ⟨[12,12,12,12],0x14200c50048000a,0xd0001c002a1830001d0e0040,2057⟩,
  ⟨[12,12,12,12,12],0x430006,0xf800080,2058⟩,
  ⟨[12,12,12,12,12,12],0x3,0x80,2059⟩,
  ⟨[13,12,12,12,12,12],0x3,0x80,2059⟩,
  ⟨[14,12,12,12,12,12],0x2,0x40,2059⟩,
  ⟨[13,12,12,12,12],0x430005,0xf800080,2058⟩]
def gateData129 : Array RowGate := #[
  ⟨[13,13,12,12,12,12],0x2,0x40,2063⟩,
  ⟨[14,12,12,12,12],0x4,0x80,2058⟩,
  ⟨[15,12,12,12,12],0x4,0x80,2058⟩,
  ⟨[16,12,12,12,12],0x4,0x80,2058⟩,
  ⟨[17,12,12,12,12],0x4,0x80,2058⟩,
  ⟨[18,12,12,12,12],0x4,0x80,2058⟩,
  ⟨[13,12,12,12],0xc100850048000a,0x1a001a000d800040,2057⟩,
  ⟨[13,13,12,12,12],0x430005,0x39800080,2070⟩,
  ⟨[13,13,13,12,12,12],0x2,0x40,2071⟩,
  ⟨[14,13,12,12,12],0x4,0x80,2070⟩,
  ⟨[15,13,12,12,12],0x4,0x80,2070⟩,
  ⟨[16,13,12,12,12],0x4,0x80,2070⟩,
  ⟨[17,13,12,12,12],0x4,0x80,2070⟩,
  ⟨[14,12,12,12],0xc400860009,0x3400070000800042,2057⟩,
  ⟨[14,14,12,12,12],0x4,0x80,2077⟩,
  ⟨[15,14,12,12,12],0x4,0x80,2077⟩]
def gateData130 : Array RowGate := #[
  ⟨[16,14,12,12,12],0x4,0x80,2077⟩,
  ⟨[17,14,12,12,12],0x4,0x80,2077⟩,
  ⟨[15,12,12,12],0x10400860009,0x80000c00070800800044,2057⟩,
  ⟨[15,15,12,12,12],0x4,0x80,2082⟩,
  ⟨[16,15,12,12,12],0x4,0x80,2082⟩,
  ⟨[17,15,12,12,12],0x3,0x40,2082⟩,
  ⟨[16,12,12,12],0x8200450008,0x38000d0403000040,2057⟩,
  ⟨[16,16,12,12,12],0x3,0x80,2086⟩,
  ⟨[17,12,12,12],0x6,0x40,2057⟩,
  ⟨[18,12,12,12],0x6,0x40,2057⟩,
  ⟨[19,12,12,12],0x6,0x40,2057⟩,
  ⟨[20,12,12,12],0x6,0x40,2057⟩,
  ⟨[21,12,12,12],0x5,0x40,2057⟩,
  ⟨[22,12,12,12],0x5,0x40,2057⟩,
  ⟨[13,12,12],0x20201c401870149010c008f0010,0xc00060499024c0125c00000496240000000b,2056⟩,
  ⟨[13,13,12,12],0x8500480009,0x1b000d800040,2094⟩]
def gateData131 : Array RowGate := #[
  ⟨[13,13,13,12,12],0x430005,0x39800080,2095⟩,
  ⟨[13,13,13,13,12,12],0x2,0x40,2096⟩,
  ⟨[14,13,13,12,12],0x4,0x80,2095⟩,
  ⟨[15,13,13,12,12],0x4,0x80,2095⟩,
  ⟨[16,13,13,12,12],0x4,0x80,2095⟩,
  ⟨[17,13,13,12,12],0x4,0x80,2095⟩,
  ⟨[14,13,12,12],0xc400460009,0x340007000a8a0040,2094⟩,
  ⟨[14,14,13,12,12],0x4,0x80,2102⟩,
  ⟨[15,14,13,12,12],0x4,0x80,2102⟩,
  ⟨[16,14,13,12,12],0x4,0x80,2102⟩,
  ⟨[17,14,13,12,12],0x3,0x40,2102⟩,
  ⟨[15,13,12,12],0x8300460009,0x1a0006040d000080,2094⟩,
  ⟨[15,15,13,12,12],0x4,0x80,2107⟩,
  ⟨[16,15,13,12,12],0x3,0x80,2107⟩,
  ⟨[16,13,12,12],0xc300450007,0x4000060003880040,2094⟩,
  ⟨[16,16,13,12,12],0x3,0x40,2110⟩]
def gateData132 : Array RowGate := #[
  ⟨[17,13,12,12],0x6,0x40,2094⟩,
  ⟨[18,13,12,12],0x6,0x40,2094⟩,
  ⟨[19,13,12,12],0x6,0x40,2094⟩,
  ⟨[20,13,12,12],0x5,0x40,2094⟩,
  ⟨[21,13,12,12],0x5,0x40,2094⟩,
  ⟨[14,12,12],0x20201c40186014900cc008c000e,0xc00060003024d80000093420050000000006,2056⟩,
  ⟨[14,14,12,12],0xc400460009,0x340007000a880040,2117⟩,
  ⟨[14,14,14,12,12],0x4,0x80,2118⟩,
  ⟨[15,14,14,12,12],0x4,0x80,2118⟩,
  ⟨[16,14,14,12,12],0x3,0x40,2118⟩,
  ⟨[15,14,12,12],0x8300450007,0x1a0003800040,2117⟩,
  ⟨[15,15,14,12,12],0x3,0x40,2122⟩,
  ⟨[16,15,14,12,12],0x3,0x40,2122⟩,
  ⟨[16,14,12,12],0xc300450007,0x4000060003860040,2117⟩,
  ⟨[16,16,14,12,12],0x3,0x40,2125⟩,
  ⟨[17,14,12,12],0x6,0x40,2117⟩]
def gateData133 : Array RowGate := #[
  ⟨[18,14,12,12],0x6,0x40,2117⟩,
  ⟨[19,14,12,12],0x5,0x40,2117⟩,
  ⟨[20,14,12,12],0x5,0x40,2117⟩,
  ⟨[21,14,12,12],0x5,0x40,2117⟩,
  ⟨[15,12,12],0x1c10183014500c8008b004c000d,0x60003024f00010093a1c9c0002800000,2056⟩,
  ⟨[15,15,12,12],0x8300450007,0x1a000d800040,2132⟩,
  ⟨[15,15,15,12,12],0x3,0x40,2133⟩,
  ⟨[16,15,15,12,12],0x3,0x40,2133⟩,
  ⟨[16,15,12,12],0x6,0x40,2132⟩,
  ⟨[17,15,12,12],0x6,0x40,2132⟩,
  ⟨[18,15,12,12],0x5,0x40,2132⟩,
  ⟨[19,15,12,12],0x5,0x40,2132⟩,
  ⟨[20,15,12,12],0x5,0x40,2132⟩,
  ⟨[21,15,12,12],0x5,0x40,2132⟩,
  ⟨[16,12,12],0x182014401060088004a000c,0x300018127c000000040c02000000,2056⟩,
  ⟨[16,16,12,12],0x6,0x40,2142⟩]
def gateData134 : Array RowGate := #[
  ⟨[17,16,12,12],0x5,0x40,2142⟩,
  ⟨[18,16,12,12],0x5,0x40,2142⟩,
  ⟨[19,16,12,12],0x5,0x40,2142⟩,
  ⟨[20,16,12,12],0x5,0x40,2142⟩,
  ⟨[17,12,12],0x14401060088004a000c,0x25081280000800041802000000,2056⟩,
  ⟨[17,17,12,12],0x5,0x40,2148⟩,
  ⟨[18,17,12,12],0x5,0x40,2148⟩,
  ⟨[19,17,12,12],0x5,0x40,2148⟩,
  ⟨[20,17,12,12],0x5,0x40,2148⟩,
  ⟨[18,12,12],0x10300c500870049000b,0xc094400030000000000,2056⟩,
  ⟨[18,18,12,12],0x5,0x40,2153⟩,
  ⟨[19,18,12,12],0x5,0x40,2153⟩,
  ⟨[20,18,12,12],0x4,0x40,2153⟩,
  ⟨[19,12,12],0xc400860048000a,0x600040000000000,2056⟩,
  ⟨[19,19,12,12],0x4,0x40,2157⟩,
  ⟨[20,12,12],0x9,0x0,2056⟩]
def gateData135 : Array RowGate := #[
  ⟨[21,12,12],0x8,0x0,2056⟩,
  ⟨[22,12,12],0x8,0x0,2056⟩,
  ⟨[23,12,12],0x8,0x0,2056⟩,
  ⟨[24,12,12],0x8,0x0,2056⟩,
  ⟨[25,12,12],0x7,0x0,2056⟩,
  ⟨[26,12,12],0x7,0x0,2056⟩,
  ⟨[13,12],0xd010c820c0400000000000000000000000000000bc10b430ac50a060909084b00000000000000000000080107c407860748070a05cd048f0352000000000000030202c402870249020c01ce015100d300550014,0x2c001c000b04070002c30480009025704024095a200a000482090301400090c12092b0801400091655940c4005c002e0020001000012000c0407900e0a954600900060603ca0705ca9380480030501e64a84253a20200010000800018000c094c000302529e000094838000251a40000,2055⟩,
  ⟨[13,13,12],0x1810144010600c9008c004d000e,0x3025800248095e00920001800000,2166⟩,
  ⟨[13,13,13,12],0xc400860009,0x36001b0000800044,2167⟩,
  ⟨[13,13,13,13,12],0x4,0x80,2168⟩,
  ⟨[14,13,13,13,12],0x4,0x80,2168⟩,
  ⟨[15,13,13,13,12],0x4,0x80,2168⟩,
  ⟨[16,13,13,13,12],0x4,0x80,2168⟩,
  ⟨[17,13,13,13,12],0x3,0x40,2168⟩,
  ⟨[14,13,13,12],0xc400860009,0x34001b0000800047,2167⟩,
  ⟨[14,14,13,13,12],0x4,0x80,2174⟩]
def gateData136 : Array RowGate := #[
  ⟨[15,14,13,13,12],0x4,0x80,2174⟩,
  ⟨[16,14,13,13,12],0x3,0x40,2174⟩,
  ⟨[15,13,13,12],0x8300450007,0x1a0003800040,2167⟩,
  ⟨[15,15,13,13,12],0x3,0x40,2178⟩,
  ⟨[16,15,13,13,12],0x3,0x40,2178⟩,
  ⟨[16,13,13,12],0xc300450007,0x4000060003860040,2167⟩,
  ⟨[16,16,13,13,12],0x3,0x40,2181⟩,
  ⟨[17,13,13,12],0x6,0x40,2167⟩,
  ⟨[18,13,13,12],0x6,0x40,2167⟩,
  ⟨[19,13,13,12],0x5,0x40,2167⟩,
  ⟨[20,13,13,12],0x5,0x40,2167⟩,
  ⟨[21,13,13,12],0x5,0x40,2167⟩,
  ⟨[14,13,12],0x1810143010600c8008b004c000d,0x30001812cc096404b10004000000,2166⟩,
  ⟨[14,14,13,12],0xc300450008,0x18000e0807000a860040,2188⟩,
  ⟨[14,14,14,13,12],0x4,0x80,2189⟩,
  ⟨[15,14,14,13,12],0x3,0x40,2189⟩]
def gateData137 : Array RowGate := #[
  ⟨[16,14,14,13,12],0x3,0x40,2189⟩,
  ⟨[15,14,13,12],0x8300450007,0x1a000d800040,2188⟩,
  ⟨[15,15,14,13,12],0x3,0x40,2193⟩,
  ⟨[16,15,14,13,12],0x3,0x40,2193⟩,
  ⟨[16,14,13,12],0x6,0x40,2188⟩,
  ⟨[17,14,13,12],0x6,0x40,2188⟩,
  ⟨[18,14,13,12],0x5,0x40,2188⟩,
  ⟨[19,14,13,12],0x5,0x40,2188⟩,
  ⟨[20,14,13,12],0x5,0x40,2188⟩,
  ⟨[21,14,13,12],0x5,0x40,2188⟩,
  ⟨[15,13,12],0x143010500c8008b004b000d,0x25b812d8096a04b40002000000,2166⟩,
  ⟨[15,15,13,12],0xc300450007,0x340007000a880080,2202⟩,
  ⟨[15,15,15,13,12],0x3,0x40,2203⟩,
  ⟨[16,15,13,12],0x6,0x40,2202⟩,
  ⟨[17,15,13,12],0x5,0x40,2202⟩,
  ⟨[18,15,13,12],0x5,0x40,2202⟩]
def gateData138 : Array RowGate := #[
  ⟨[19,15,13,12],0x5,0x40,2202⟩,
  ⟨[20,15,13,12],0x5,0x40,2202⟩,
  ⟨[16,13,12],0x184010600c8004a000c,0x604b90401812e0300600040000120000,2166⟩,
  ⟨[16,16,13,12],0x5,0x40,2210⟩,
  ⟨[17,16,13,12],0x5,0x40,2210⟩,
  ⟨[18,16,13,12],0x5,0x40,2210⟩,
  ⟨[19,16,13,12],0x5,0x40,2210⟩,
  ⟨[20,16,13,12],0x5,0x40,2210⟩,
  ⟨[17,13,12],0x10300c500870049000b,0x12ec097400030002000000,2166⟩,
  ⟨[17,17,13,12],0x5,0x40,2216⟩,
  ⟨[18,17,13,12],0x5,0x40,2216⟩,
  ⟨[19,17,13,12],0x5,0x40,2216⟩,
  ⟨[20,17,13,12],0x4,0x40,2216⟩,
  ⟨[18,13,12],0x10300c500870049000b,0x12f4097800030002000000,2166⟩,
  ⟨[18,18,13,12],0x5,0x40,2221⟩,
  ⟨[19,18,13,12],0x4,0x40,2221⟩]
def gateData139 : Array RowGate := #[
  ⟨[19,13,12],0xc400860048000a,0x97c00030002000000,2166⟩,
  ⟨[19,19,13,12],0x4,0x40,2224⟩,
  ⟨[20,13,12],0x8,0x0,2166⟩,
  ⟨[21,13,12],0x8,0x0,2166⟩,
  ⟨[22,13,12],0x8,0x0,2166⟩,
  ⟨[23,13,12],0x8,0x0,2166⟩,
  ⟨[24,13,12],0x7,0x0,2166⟩,
  ⟨[25,13,12],0x7,0x0,2166⟩,
  ⟨[14,12],0xac2000000000000000000000000000000000a810a0409450848078a000000000000000000000000074307050647060905cb048e0351000000000000030102c302860249020b01cd018f00d100540013,0x32000a00050131c3016000a04168602c0014182d12630e02c00142cc52415800ac0012000c08188c0ec0076000a00048203080624cc4340500024301854c33e61200100010000802608000c098004bf000000000e00880000000200000,2055⟩,
  ⟨[14,14,12],0x142010500c7008a004c000d,0x181324099000930001800000,2232⟩,
  ⟨[14,14,14,12],0x8300450007,0x1b000d800040,2233⟩,
  ⟨[14,14,14,14,12],0x3,0x40,2234⟩,
  ⟨[15,14,14,14,12],0x3,0x40,2234⟩,
  ⟨[16,14,14,14,12],0x3,0x40,2234⟩,
  ⟨[15,14,14,12],0x8100440007,0x60003800080,2233⟩,
  ⟨[15,15,14,14,12],0x3,0x80,2238⟩]
def gateData140 : Array RowGate := #[
  ⟨[16,14,14,12],0x6,0x40,2233⟩,
  ⟨[17,14,14,12],0x5,0x40,2233⟩,
  ⟨[18,14,14,12],0x5,0x40,2233⟩,
  ⟨[19,14,14,12],0x5,0x40,2233⟩,
  ⟨[20,14,14,12],0x5,0x40,2233⟩,
  ⟨[15,14,12],0x182014401060089004a000c,0x302658000c000004ca0c02000000,2232⟩,
  ⟨[15,15,14,12],0xc100440007,0xc0007000a860040,2245⟩,
  ⟨[15,15,15,14,12],0x3,0x80,2246⟩,
  ⟨[16,15,14,12],0x5,0x40,2245⟩,
  ⟨[17,15,14,12],0x5,0x40,2245⟩,
  ⟨[18,15,14,12],0x5,0x40,2245⟩,
  ⟨[19,15,14,12],0x5,0x40,2245⟩,
  ⟨[20,15,14,12],0x5,0x40,2245⟩,
  ⟨[16,14,12],0x143010500c70049000b,0x26681330000600040000100000,2232⟩,
  ⟨[16,16,14,12],0x5,0x40,2253⟩,
  ⟨[17,16,14,12],0x5,0x40,2253⟩]
def gateData141 : Array RowGate := #[
  ⟨[18,16,14,12],0x5,0x40,2253⟩,
  ⟨[19,16,14,12],0x5,0x40,2253⟩,
  ⟨[20,16,14,12],0x4,0x40,2253⟩,
  ⟨[17,14,12],0x143010500c70049000b,0x267813380006000000020a0000,2232⟩,
  ⟨[17,17,14,12],0x5,0x40,2259⟩,
  ⟨[18,17,14,12],0x5,0x40,2259⟩,
  ⟨[19,17,14,12],0x4,0x40,2259⟩,
  ⟨[18,14,12],0xc400860048000a,0x9a000030002000000,2232⟩,
  ⟨[18,18,14,12],0x4,0x40,2263⟩,
  ⟨[19,18,14,12],0x4,0x40,2263⟩,
  ⟨[19,14,12],0xc400860048000a,0x9a200030002800000,2232⟩,
  ⟨[19,19,14,12],0x4,0x40,2266⟩,
  ⟨[20,14,12],0x8,0x0,2232⟩,
  ⟨[21,14,12],0x8,0x0,2232⟩,
  ⟨[22,14,12],0x8,0x0,2232⟩,
  ⟨[23,14,12],0x7,0x0,2232⟩]
def gateData142 : Array RowGate := #[
  ⟨[24,14,12],0x7,0x0,2232⟩,
  ⟨[25,14,12],0x7,0x0,2232⟩,
  ⟨[15,12],0xac10000000000000000000000000000000000000a430984088707c90000000000000000000000000782070406470549050a048d03500000000000000000030302c60248020b01cd018f00d100520013,0x22000b0015040380016082a0c070002c305424dd18070002c59b8402500048009030120024126d8c02800121024166d10104008204d93005800282012400c3a6c1e02009ae0004026b0d35409a804d300000000049a4700000021a0000,2055⟩,
  ⟨[15,15,12],0x142010400c60089004a000c,0x2708138009be04de0004000000,2274⟩,
  ⟨[15,15,15,12],0xc100440007,0xc0007000a840040,2275⟩,
  ⟨[15,15,15,15,12],0x3,0x80,2276⟩,
  ⟨[16,15,15,12],0x5,0x40,2275⟩,
  ⟨[17,15,15,12],0x5,0x40,2275⟩,
  ⟨[18,15,15,12],0x5,0x40,2275⟩,
  ⟨[19,15,15,12],0x5,0x40,2275⟩,
  ⟨[20,15,15,12],0x4,0x40,2275⟩,
  ⟨[16,15,12],0x10300c500870049000b,0x139009c604e20002000000,2274⟩,
  ⟨[16,16,15,12],0x5,0x40,2283⟩,
  ⟨[17,16,15,12],0x5,0x40,2283⟩,
  ⟨[18,16,15,12],0x5,0x40,2283⟩,
  ⟨[19,16,15,12],0x4,0x40,2283⟩]
def gateData143 : Array RowGate := #[
  ⟨[17,15,12],0x143010500c70089000b,0x2738139809ca00080000000005,2274⟩,
  ⟨[17,17,15,12],0x5,0x40,2288⟩,
  ⟨[18,17,15,12],0x4,0x40,2288⟩,
  ⟨[19,17,15,12],0x4,0x40,2288⟩,
  ⟨[18,15,12],0xc400860048000a,0x9d204e80002000000,2274⟩,
  ⟨[18,18,15,12],0x4,0x40,2292⟩,
  ⟨[19,18,15,12],0x4,0x40,2292⟩,
  ⟨[19,15,12],0x8,0x0,2274⟩,
  ⟨[20,15,12],0x8,0x0,2274⟩,
  ⟨[21,15,12],0x8,0x0,2274⟩,
  ⟨[22,15,12],0x7,0x0,2274⟩,
  ⟨[23,15,12],0x7,0x0,2274⟩,
  ⟨[24,15,12],0x7,0x0,2274⟩,
  ⟨[25,15,12],0x7,0x0,2274⟩,
  ⟨[16,12],0xa41098308c507c8000000000000000000000000078206c406060548044a03cc02ce00000000000000000282024501c8018a014c010e00d000500012,0x700064001c0cf4080c8003830582014000c8203859e6382500050002419e4180a0004873c45014002d0e780e02c0014102d1277920a409dc580e0005820286012580400040002009da38030276013ac09d400000000040000,2055⟩,
  ⟨[16,16,12],0x10300c500870049000b,0x13dc09ec04f50002000000,2302⟩]
def gateData144 : Array RowGate := #[
  ⟨[16,16,16,12],0x5,0x40,2303⟩,
  ⟨[17,16,16,12],0x5,0x40,2303⟩,
  ⟨[18,16,16,12],0x4,0x40,2303⟩,
  ⟨[19,16,16,12],0x4,0x40,2303⟩,
  ⟨[17,16,12],0xc400860048000a,0x9f204f80002000000,2302⟩,
  ⟨[17,17,16,12],0x4,0x40,2308⟩,
  ⟨[18,17,16,12],0x4,0x40,2308⟩,
  ⟨[19,17,16,12],0x4,0x40,2308⟩,
  ⟨[18,16,12],0xc400860048000a,0x9f604fa0002000000,2302⟩,
  ⟨[18,18,16,12],0x4,0x40,2312⟩,
  ⟨[19,16,12],0x8,0x0,2302⟩,
  ⟨[20,16,12],0x8,0x0,2302⟩,
  ⟨[21,16,12],0x7,0x0,2302⟩,
  ⟨[22,16,12],0x7,0x0,2302⟩,
  ⟨[23,16,12],0x7,0x0,2302⟩,
  ⟨[24,16,12],0x7,0x0,2302⟩]
def gateData145 : Array RowGate := #[
  ⟨[17,12],0x64405c600000000000000000000000005810543050504c703c9034c028f00000000000000000242020501c70189014b010e00cf00910012,0x28003c0682860440028102a0014801240092000e0005820a8305a404902821605c0a066d023802014040a000003027f813f809fa04fc0000000002,2055⟩,
  ⟨[17,17,12],0xc400860048000a,0xa0e05060004000000,2320⟩,
  ⟨[17,17,17,12],0x4,0x40,2321⟩,
  ⟨[18,17,17,12],0x4,0x40,2321⟩,
  ⟨[18,17,12],0xc400860048000a,0x14280a1215080004000000,2320⟩,
  ⟨[18,18,17,12],0x4,0x40,2324⟩,
  ⟨[19,17,12],0x8,0x0,2320⟩,
  ⟨[20,17,12],0x7,0x0,2320⟩,
  ⟨[21,17,12],0x7,0x0,2320⟩,
  ⟨[22,17,12],0x7,0x0,2320⟩,
  ⟨[23,17,12],0x7,0x0,2320⟩,
  ⟨[24,17,12],0x6,0x0,2320⟩,
  ⟨[18,12],0x7830705000000000000000000000000000006c2068406060548040b034e0000000000000000030102c30286024901cb014d010e00900011,0x44007c0d10080f00044205800280016000a8501c000b10150c064001c080b18150f43ca03a050e32869a010000800080001800100a18400002858e00c000000002000000005,2055⟩,
  ⟨[18,18,12],0xc3008500470009,0xa2405110004000000,2332⟩,
  ⟨[18,18,18,12],0x4,0x40,2333⟩,
  ⟨[19,18,12],0x7,0x0,2332⟩]
def gateData146 : Array RowGate := #[
  ⟨[20,18,12],0x7,0x0,2332⟩,
  ⟨[21,18,12],0x7,0x0,2332⟩,
  ⟨[22,18,12],0x7,0x0,2332⟩,
  ⟨[23,18,12],0x6,0x0,2332⟩,
  ⟨[24,18,12],0x6,0x0,2332⟩,
  ⟨[19,12],0x20401c60188014a010c008e0010,0x4000400020000000002800000007,2055⟩,
  ⟨[19,19,12],0x7,0x0,2341⟩,
  ⟨[20,19,12],0x7,0x0,2341⟩,
  ⟨[21,19,12],0x7,0x0,2341⟩,
  ⟨[22,19,12],0x6,0x0,2341⟩,
  ⟨[23,19,12],0x6,0x0,2341⟩,
  ⟨[20,12],0x20301c501870149010b008d000f,0x14000200003000000009,2055⟩,
  ⟨[20,20,12],0x7,0x0,2347⟩,
  ⟨[21,20,12],0x6,0x0,2347⟩,
  ⟨[22,20,12],0x6,0x0,2347⟩,
  ⟨[23,20,12],0x6,0x0,2347⟩]
def gateData147 : Array RowGate := #[
  ⟨[21,12],0x1850147010900cb008d000f,0x20001000100005000000000b,2055⟩,
  ⟨[21,21,12],0x6,0x0,2352⟩,
  ⟨[22,21,12],0x6,0x0,2352⟩,
  ⟨[23,21,12],0x6,0x0,2352⟩,
  ⟨[22,12],0x1840146010800ca008c000e,0x5000280000d,2055⟩,
  ⟨[22,22,12],0x6,0x0,2356⟩,
  ⟨[23,12],0xc,0x0,2055⟩,
  ⟨[24,12],0xb,0x0,2055⟩,
  ⟨[25,12],0xb,0x0,2055⟩,
  ⟨[26,12],0xb,0x0,2055⟩,
  ⟨[27,12],0xa,0x0,2055⟩,
  ⟨[28,12],0xa,0x0,2055⟩,
  ⟨[29,12],0xa,0x0,2055⟩,
  ⟨[30,12],0x9,0x0,2055⟩,
  ⟨[13],0x15830000000000000000000000000000000000001541150314c51487000000000000000000000000000000001442140413c61388134a000000000000000000000000130112c312851247120911cb118c000000000000000000001142110410c61088104a100c0fcd0f8f0000000000000f410f030ec50e870e490e0c0dcd0d100c520b54000000000b020ac40a860a490a0c09ce091108530795069705590000050404c6048a044c03cf035102d4021601580119009b001d,0x15200a8e0d460aa2815100a86054202a0815000a7e053e029e814f00a76053a029c814e00a6e0536029a814d00a660532004a0019400b800230298814c00a5e052e0036814b40030001702961d4acf02e052a4294a205c0a508d274a93274940a480523029101484005e002702901f47d004e051e468ea409c00e4900f500c0014ce018780f5805800283012500c4407b14700a36051a028c800100a302805028b9e0140000880500001745950000000168aac0000000051450000144d0,0⟩,
  ⟨[13,13],0x94108c3000000000000000000000000000000000881084307c50707064a000000000000000000000000060205c5050704c9044c03ce0311000000000000000002c302860248020b01cd015000d200940017,0x580038001610090004800240048100a0004840903014000912a9120c4005c000c0007875446080004002a8161000a9e682f02a71f535001000030004015300006000002a5920000a944d49000000000e,2366⟩]
def gateData148 : Array RowGate := #[
  ⟨[13,13,13],0x143010500c8008b004c000f,0x2ab015540aa805530004000140,2367⟩,
  ⟨[13,13,13,13],0x8400460009,0x1b0018000080,2368⟩,
  ⟨[13,13,13,13,13],0x4,0x80,2369⟩,
  ⟨[14,13,13,13,13],0x4,0x80,2369⟩,
  ⟨[15,13,13,13,13],0x4,0x80,2369⟩,
  ⟨[16,13,13,13,13],0x3,0x40,2369⟩,
  ⟨[14,13,13,13],0x10300850008,0x68000e00150c00800046,2368⟩,
  ⟨[14,14,13,13,13],0x4,0x80,2374⟩,
  ⟨[15,14,13,13,13],0x3,0x40,2374⟩,
  ⟨[16,14,13,13,13],0x3,0x40,2374⟩,
  ⟨[15,13,13,13],0x8300450007,0x1a000d800080,2368⟩,
  ⟨[15,15,13,13,13],0x3,0x40,2378⟩,
  ⟨[16,15,13,13,13],0x3,0x40,2378⟩,
  ⟨[16,13,13,13],0x6,0x40,2368⟩,
  ⟨[17,13,13,13],0x6,0x40,2368⟩,
  ⟨[18,13,13,13],0x5,0x40,2368⟩]
def gateData149 : Array RowGate := #[
  ⟨[19,13,13,13],0x5,0x40,2368⟩,
  ⟨[20,13,13,13],0x5,0x40,2368⟩,
  ⟨[21,13,13,13],0x5,0x40,2368⟩,
  ⟨[14,13,13],0x142010500c7008a004c000d,0x2ac815600aae00930001800000,2367⟩,
  ⟨[14,14,13,13],0x8300450007,0x1b000d800040,2387⟩,
  ⟨[14,14,14,13,13],0x3,0x40,2388⟩,
  ⟨[15,14,14,13,13],0x3,0x40,2388⟩,
  ⟨[16,14,14,13,13],0x3,0x40,2388⟩,
  ⟨[15,14,13,13],0x8100440007,0x60003800080,2387⟩,
  ⟨[15,15,14,13,13],0x3,0x80,2392⟩,
  ⟨[16,14,13,13],0x6,0x40,2387⟩,
  ⟨[17,14,13,13],0x5,0x40,2387⟩,
  ⟨[18,14,13,13],0x5,0x40,2387⟩,
  ⟨[19,14,13,13],0x5,0x40,2387⟩,
  ⟨[20,14,13,13],0x5,0x40,2387⟩,
  ⟨[15,13,13],0x1820144010600c9004a000c,0x55d02ae0156c0ab4000000020c0000,2367⟩]
def gateData150 : Array RowGate := #[
  ⟨[15,15,13,13],0xc100440007,0xc0007000a860040,2399⟩,
  ⟨[15,15,15,13,13],0x3,0x80,2400⟩,
  ⟨[16,15,13,13],0x5,0x40,2399⟩,
  ⟨[17,15,13,13],0x5,0x40,2399⟩,
  ⟨[18,15,13,13],0x5,0x40,2399⟩,
  ⟨[19,15,13,13],0x5,0x40,2399⟩,
  ⟨[20,15,13,13],0x5,0x40,2399⟩,
  ⟨[16,13,13],0x10300c500870049000b,0x157c0abc00030002800000,2367⟩,
  ⟨[16,16,13,13],0x5,0x40,2407⟩,
  ⟨[17,16,13,13],0x5,0x40,2407⟩,
  ⟨[18,16,13,13],0x5,0x40,2407⟩,
  ⟨[19,16,13,13],0x5,0x40,2407⟩,
  ⟨[20,16,13,13],0x4,0x40,2407⟩,
  ⟨[17,13,13],0x143010500c70089000b,0x2b081580000600050000000006,2367⟩,
  ⟨[17,17,13,13],0x5,0x40,2413⟩,
  ⟨[18,17,13,13],0x5,0x40,2413⟩]
def gateData151 : Array RowGate := #[
  ⟨[19,17,13,13],0x4,0x40,2413⟩,
  ⟨[18,13,13],0xc400860048000a,0xac400030002000000,2367⟩,
  ⟨[18,18,13,13],0x4,0x40,2417⟩,
  ⟨[19,18,13,13],0x4,0x40,2417⟩,
  ⟨[19,13,13],0xc400860048000a,0xac600030002800000,2367⟩,
  ⟨[19,19,13,13],0x4,0x40,2420⟩,
  ⟨[20,13,13],0x8,0x0,2367⟩,
  ⟨[21,13,13],0x8,0x0,2367⟩,
  ⟨[22,13,13],0x8,0x0,2367⟩,
  ⟨[23,13,13],0x7,0x0,2367⟩,
  ⟨[24,13,13],0x7,0x0,2367⟩,
  ⟨[25,13,13],0x7,0x0,2367⟩,
  ⟨[14,13],0x90100000000000000000000000000000000000008c20844078606c90000000000000000000000000681064405860509048b040d03500000000000000000030202c50287024a020d018f011100920015,0x640014000a00168402c0014102d0c05800284adc402400158002400180d6d141d815b08076056b281d815a8c04e05693ab41e0200006000802b38159800000565080001590900000003c00000003,2366⟩,
  ⟨[14,14,13],0x1810144010600c9008a000d,0x57202b8815c00ade00080000000003,2428⟩,
  ⟨[14,14,14,13],0xc100440007,0xe0007000a820080,2429⟩,
  ⟨[14,14,14,14,13],0x3,0x80,2430⟩]
def gateData152 : Array RowGate := #[
  ⟨[15,14,14,14,13],0x3,0x80,2430⟩,
  ⟨[15,14,14,13],0xc100440007,0xc0007000a860080,2429⟩,
  ⟨[15,15,14,14,13],0x3,0x80,2433⟩,
  ⟨[16,14,14,13],0x5,0x40,2429⟩,
  ⟨[17,14,14,13],0x5,0x40,2429⟩,
  ⟨[18,14,14,13],0x5,0x40,2429⟩,
  ⟨[19,14,14,13],0x5,0x40,2429⟩,
  ⟨[20,14,14,13],0x5,0x40,2429⟩,
  ⟨[15,14,13],0x181014401060089004a000d,0x57602ba815d0000005730404000140,2428⟩,
  ⟨[15,15,14,13],0xc100440007,0xc0007000a840080,2440⟩,
  ⟨[15,15,15,14,13],0x3,0x80,2441⟩,
  ⟨[16,15,14,13],0x5,0x40,2440⟩,
  ⟨[17,15,14,13],0x5,0x40,2440⟩,
  ⟨[18,15,14,13],0x5,0x40,2440⟩,
  ⟨[19,15,14,13],0x5,0x40,2440⟩,
  ⟨[20,15,14,13],0x4,0x40,2440⟩]
def gateData153 : Array RowGate := #[
  ⟨[16,14,13],0x143010500c70049000b,0x2bc815e00aee00050002100000,2428⟩,
  ⟨[16,16,14,13],0x5,0x40,2448⟩,
  ⟨[17,16,14,13],0x5,0x40,2448⟩,
  ⟨[18,16,14,13],0x5,0x40,2448⟩,
  ⟨[19,16,14,13],0x4,0x40,2448⟩,
  ⟨[17,14,13],0x10300c500870049000b,0x15f00af6057a0004000140,2428⟩,
  ⟨[17,17,14,13],0x5,0x40,2453⟩,
  ⟨[18,17,14,13],0x4,0x40,2453⟩,
  ⟨[19,17,14,13],0x4,0x40,2453⟩,
  ⟨[18,14,13],0xc400860048000a,0xafc057d0002800000,2428⟩,
  ⟨[18,18,14,13],0x4,0x40,2457⟩,
  ⟨[19,18,14,13],0x4,0x40,2457⟩,
  ⟨[19,14,13],0x8,0x0,2428⟩,
  ⟨[20,14,13],0x8,0x0,2428⟩,
  ⟨[21,14,13],0x8,0x0,2428⟩,
  ⟨[22,14,13],0x7,0x0,2428⟩]
def gateData154 : Array RowGate := #[
  ⟨[23,14,13],0x7,0x0,2428⟩,
  ⟨[24,14,13],0x7,0x0,2428⟩,
  ⟨[25,14,13],0x7,0x0,2428⟩,
  ⟨[15,13],0x701068305c50508000000000000000000000000000004830445040703c9034c028f00000000000000000242020401c70189014b010d00cf00510012,0x2c0016002a08070002c2054180e000588240701200240ac1001040082002502c0960600b006d7f3804000200006000300018000c000600000002180000,2366⟩,
  ⟨[15,15,13],0x10300c500870049000b,0x16140b0805830004000000,2467⟩,
  ⟨[15,15,15,13],0x5,0x40,2468⟩,
  ⟨[16,15,15,13],0x5,0x40,2468⟩,
  ⟨[17,15,15,13],0x5,0x40,2468⟩,
  ⟨[18,15,15,13],0x5,0x40,2468⟩,
  ⟨[19,15,15,13],0x4,0x40,2468⟩,
  ⟨[16,15,13],0x142010400c60048000b,0x2c40161c0b0c000500020e0000,2467⟩,
  ⟨[16,16,15,13],0x5,0x40,2474⟩,
  ⟨[17,16,15,13],0x5,0x80,2474⟩,
  ⟨[18,16,15,13],0x4,0x40,2474⟩,
  ⟨[19,16,15,13],0x4,0x40,2474⟩,
  ⟨[17,15,13],0xc400860048000a,0xb1405890004000000,2467⟩]
def gateData155 : Array RowGate := #[
  ⟨[17,17,15,13],0x4,0x40,2479⟩,
  ⟨[18,17,15,13],0x4,0x40,2479⟩,
  ⟨[19,17,15,13],0x4,0x40,2479⟩,
  ⟨[18,15,13],0xc400860048000a,0xb18058b0004000000,2467⟩,
  ⟨[18,18,15,13],0x4,0x40,2483⟩,
  ⟨[19,15,13],0x8,0x0,2467⟩,
  ⟨[20,15,13],0x8,0x0,2467⟩,
  ⟨[21,15,13],0x7,0x0,2467⟩,
  ⟨[22,15,13],0x7,0x0,2467⟩,
  ⟨[23,15,13],0x7,0x0,2467⟩,
  ⟨[24,15,13],0x7,0x0,2467⟩,
  ⟨[16,13],0x68205c40507000000000000000000000000000004c20444040703c9038b030e000000000000000002c102830246020901cc018e014f00910013,0x91000c80038205818190007096486012000a00048410400820041000c01644d00800080004016400b1e058e02c680000000008043c0000000a,2366⟩,
  ⟨[16,16,13],0x10200c400860048000a,0x16540b2805930004000000,2491⟩,
  ⟨[16,16,16,13],0x5,0x40,2492⟩,
  ⟨[17,16,16,13],0x4,0x40,2492⟩,
  ⟨[18,16,16,13],0x4,0x40,2492⟩]
def gateData156 : Array RowGate := #[
  ⟨[19,16,16,13],0x4,0x40,2492⟩,
  ⟨[17,16,13],0xc400860048000a,0xb2e05960001800000,2491⟩,
  ⟨[17,17,16,13],0x4,0x40,2497⟩,
  ⟨[18,17,16,13],0x4,0x40,2497⟩,
  ⟨[18,16,13],0xc400860048000a,0xb3205980001800140,2491⟩,
  ⟨[18,18,16,13],0x4,0x40,2500⟩,
  ⟨[19,16,13],0x8,0x0,2491⟩,
  ⟨[20,16,13],0x7,0x0,2491⟩,
  ⟨[21,16,13],0x7,0x0,2491⟩,
  ⟨[22,16,13],0x7,0x0,2491⟩,
  ⟨[23,16,13],0x7,0x0,2491⟩,
  ⟨[24,16,13],0x6,0x0,2491⟩,
  ⟨[17,13],0x5c30505000000000000000000000000000004c10443040603c8034b028e00000000000000000241020301c60188014b010d00cf00910011,0xf00b481011000a0368c4014000b0005021240092004902d11405c0b4265a03402000200b3e059e02ce816700b36059a0000000001,2366⟩,
  ⟨[17,17,13],0xc400860048000a,0xb4c05a50001800000,2508⟩,
  ⟨[17,17,17,13],0x4,0x40,2509⟩,
  ⟨[18,17,17,13],0x4,0x40,2509⟩]
def gateData157 : Array RowGate := #[
  ⟨[18,17,13],0xc3008500470009,0xb5005a70004000000,2508⟩,
  ⟨[18,18,17,13],0x4,0x40,2512⟩,
  ⟨[19,17,13],0x7,0x0,2508⟩,
  ⟨[20,17,13],0x7,0x0,2508⟩,
  ⟨[21,17,13],0x7,0x0,2508⟩,
  ⟨[22,17,13],0x7,0x0,2508⟩,
  ⟨[23,17,13],0x6,0x0,2508⟩,
  ⟨[24,17,13],0x6,0x0,2508⟩,
  ⟨[18,13],0x244020601c8018a010c008e0010,0x80003000280000b00000001c00000004,2366⟩,
  ⟨[18,18,13],0x7,0x0,2520⟩,
  ⟨[19,18,13],0x7,0x0,2520⟩,
  ⟨[20,18,13],0x7,0x0,2520⟩,
  ⟨[21,18,13],0x7,0x0,2520⟩,
  ⟨[22,18,13],0x6,0x0,2520⟩,
  ⟨[23,18,13],0x6,0x0,2520⟩,
  ⟨[19,13],0x20301c501870149010b008d000f,0x4000200020000000002400000006,2366⟩]
def gateData158 : Array RowGate := #[
  ⟨[19,19,13],0x7,0x0,2527⟩,
  ⟨[20,19,13],0x7,0x0,2527⟩,
  ⟨[21,19,13],0x6,0x0,2527⟩,
  ⟨[22,19,13],0x6,0x0,2527⟩,
  ⟨[23,19,13],0x6,0x0,2527⟩,
  ⟨[20,13],0x1c501870149010b008d000f,0x4000200020000000002c00000008,2366⟩,
  ⟨[20,20,13],0x6,0x0,2533⟩,
  ⟨[21,20,13],0x6,0x0,2533⟩,
  ⟨[22,20,13],0x6,0x0,2533⟩,
  ⟨[23,20,13],0x6,0x0,2533⟩,
  ⟨[21,13],0x1840146010800ca008c000e,0x20001000000005000000000a,2366⟩,
  ⟨[21,21,13],0x6,0x0,2538⟩,
  ⟨[22,21,13],0x6,0x0,2538⟩,
  ⟨[22,13],0x10500c70089004b000d,0x0,2366⟩,
  ⟨[22,22,13],0x5,0x0,2541⟩,
  ⟨[23,13],0xb,0x0,2366⟩]
def gateData159 : Array RowGate := #[
  ⟨[24,13],0xb,0x0,2366⟩,
  ⟨[25,13],0xb,0x0,2366⟩,
  ⟨[26,13],0xa,0x0,2366⟩,
  ⟨[27,13],0xa,0x0,2366⟩,
  ⟨[28,13],0xa,0x0,2366⟩,
  ⟨[29,13],0x9,0x0,2366⟩,
  ⟨[14],0x13c300000000000000000000000000000000000000001382134413060000000000000000000000000000000012c112831245120711c8000000000000000000000000000011821144110610c81089104b0000000000000000000010010fc30f850f470f090eca0e8c0e4e00000000000000000e020dc40d860d480d0a0ccb0c4e0bd00b12000000000ac10a830a450a0809cb098d090f085207540656059800000543050604c9048b040e035102d30215015700990059001b,0x2ee817701bb615da02ec817600bae05d602ea817500ba605d202e8817400b9e05ce02e6817300b9605ca02e48172000e8009500228171c0b8c05c502e20016800b4001d02e19a0740b84782302e0a17011b7e05be02de816f00b760027000c016e8e03005b942dc220600b6e8db64adaa605c0b6890534c062805c0012780c5ad9816c80b6205b00000016bc200a05ae2ed6a00140b58880500001f6ad300800002ad52a000000025a96000000000,0⟩,
  ⟨[14,14],0x942088507c7000000000000000000000000000007820704060704ca038c02cf000000000000000002810244020701c9014c010e00d100520013,0x50002c00140dec1005800283bd6300c0006017a83012000c08188b7a46012000c10188d7a08bce480900060c0c47bcc55e52c1381790dbc670040001817880bc2000002f00377c0bbc00000002100000,2550⟩,
  ⟨[14,14,14],0x143010500c9008b000d,0x2f8017bc0bdc05ed000000000a,2551⟩,
  ⟨[14,14,14,14],0x8100440007,0x70018000080,2552⟩,
  ⟨[14,14,14,14,14],0x3,0x80,2553⟩,
  ⟨[15,14,14,14,14],0x3,0x80,2553⟩,
  ⟨[15,14,14,14],0x8100440007,0x6000d800080,2552⟩,
  ⟨[15,15,14,14,14],0x3,0x80,2556⟩,
  ⟨[16,14,14,14],0x5,0x40,2552⟩,
  ⟨[17,14,14,14],0x5,0x40,2552⟩]
def gateData160 : Array RowGate := #[
  ⟨[18,14,14,14],0x5,0x40,2552⟩,
  ⟨[19,14,14,14],0x5,0x40,2552⟩,
  ⟨[20,14,14,14],0x4,0x40,2552⟩,
  ⟨[15,14,14],0x143010500c70089000b,0x2f9817c80be200080000000005,2551⟩,
  ⟨[15,15,14,14],0x5,0x40,2563⟩,
  ⟨[16,15,14,14],0x5,0x40,2563⟩,
  ⟨[17,15,14,14],0x5,0x40,2563⟩,
  ⟨[18,15,14,14],0x5,0x40,2563⟩,
  ⟨[19,15,14,14],0x4,0x40,2563⟩,
  ⟨[16,14,14],0x142010400c60088000b,0x2fb017d40be800050000000008,2551⟩,
  ⟨[16,16,14,14],0x5,0x40,2569⟩,
  ⟨[17,16,14,14],0x5,0x80,2569⟩,
  ⟨[18,16,14,14],0x4,0x40,2569⟩,
  ⟨[19,16,14,14],0x4,0x40,2569⟩,
  ⟨[17,14,14],0xc400860048000a,0xbf005f70004000140,2551⟩,
  ⟨[17,17,14,14],0x4,0x40,2574⟩]
def gateData161 : Array RowGate := #[
  ⟨[18,17,14,14],0x4,0x40,2574⟩,
  ⟨[19,17,14,14],0x4,0x40,2574⟩,
  ⟨[18,14,14],0xc400860048000a,0xbf405f90004000140,2551⟩,
  ⟨[18,18,14,14],0x4,0x40,2578⟩,
  ⟨[19,14,14],0x8,0x0,2551⟩,
  ⟨[20,14,14],0x8,0x0,2551⟩,
  ⟨[21,14,14],0x7,0x0,2551⟩,
  ⟨[22,14,14],0x7,0x0,2551⟩,
  ⟨[23,14,14],0x7,0x0,2551⟩,
  ⟨[24,14,14],0x7,0x0,2551⟩,
  ⟨[15,14],0x6030546000000000000000000000000000005010483044603c9034b02ce000000000000000002810244020601c8018b014e010f00910013,0x70002c101c000b0f010a02400120024081d800ec0c02403b03001409c0bfe680400018000c0bfc05fd02fe017ec000000042c00000006,2550⟩,
  ⟨[15,15,14],0x142010400c60088000b,0x302818100c0600080000000004,2586⟩,
  ⟨[15,15,15,14],0x5,0x40,2587⟩,
  ⟨[16,15,15,14],0x5,0x40,2587⟩,
  ⟨[17,15,15,14],0x5,0x80,2587⟩,
  ⟨[18,15,15,14],0x4,0x40,2587⟩]
def gateData162 : Array RowGate := #[
  ⟨[19,15,15,14],0x4,0x40,2587⟩,
  ⟨[16,15,14],0x10400c60088000b,0x181c0c0c00080000000007,2586⟩,
  ⟨[16,16,15,14],0x5,0x80,2593⟩,
  ⟨[17,16,15,14],0x4,0x40,2593⟩,
  ⟨[18,16,15,14],0x4,0x40,2593⟩,
  ⟨[19,16,15,14],0x4,0x40,2593⟩,
  ⟨[17,15,14],0xc400860048000a,0xc1206080001800000,2586⟩,
  ⟨[17,17,15,14],0x4,0x40,2598⟩,
  ⟨[18,17,15,14],0x4,0x40,2598⟩,
  ⟨[18,15,14],0xc100850047000a,0xc16060a0004000140,2586⟩,
  ⟨[18,18,15,14],0x4,0x80,2601⟩,
  ⟨[19,15,14],0x8,0x0,2586⟩,
  ⟨[20,15,14],0x7,0x0,2586⟩,
  ⟨[21,15,14],0x7,0x0,2586⟩,
  ⟨[22,15,14],0x7,0x0,2586⟩,
  ⟨[23,15,14],0x7,0x0,2586⟩]
def gateData163 : Array RowGate := #[
  ⟨[24,15,14],0x6,0x0,2586⟩,
  ⟨[16,14],0x64205c400000000000000000000000000000000054205050488034a02cd0000000000000000000002830245020801ca014d010f00900012,0x19000702064001c180a000482104008206121c0580028201238242308920600c20600300018183c0c1c0000030689830000000042000000002,2550⟩,
  ⟨[16,16,14],0x10400c60088000a,0x18500c2600030000000006,2609⟩,
  ⟨[16,16,16,14],0x4,0x40,2610⟩,
  ⟨[17,16,16,14],0x4,0x40,2610⟩,
  ⟨[18,16,16,14],0x4,0x40,2610⟩,
  ⟨[17,16,14],0x10300c50087000a,0x18580c2a00030000000008,2609⟩,
  ⟨[17,17,16,14],0x4,0x40,2614⟩,
  ⟨[18,17,16,14],0x4,0x80,2614⟩,
  ⟨[18,16,14],0xc3008500470009,0xc3006170001800140,2609⟩,
  ⟨[18,18,16,14],0x4,0x40,2617⟩,
  ⟨[19,16,14],0x7,0x0,2609⟩,
  ⟨[20,16,14],0x7,0x0,2609⟩,
  ⟨[21,16,14],0x7,0x0,2609⟩,
  ⟨[22,16,14],0x7,0x0,2609⟩,
  ⟨[23,16,14],0x6,0x0,2609⟩]
def gateData164 : Array RowGate := #[
  ⟨[24,16,14],0x6,0x0,2609⟩,
  ⟨[17,14],0x581054404c7034a028d000000000000000000000242020401c7018a010d00ce004f0010,0xa0014801240c42300e000582028605a3e20230f9205c0c3c5e1d3002000200c38061b0000018688c3200000002160000,2550⟩,
  ⟨[17,17,14],0xc3008500470009,0xc4606220004000000,2625⟩,
  ⟨[17,17,17,14],0x4,0x40,2626⟩,
  ⟨[18,17,17,14],0x4,0x40,2626⟩,
  ⟨[18,17,14],0x7,0x0,2625⟩,
  ⟨[19,17,14],0x7,0x0,2625⟩,
  ⟨[20,17,14],0x7,0x0,2625⟩,
  ⟨[21,17,14],0x7,0x0,2625⟩,
  ⟨[22,17,14],0x6,0x0,2625⟩,
  ⟨[23,17,14],0x6,0x0,2625⟩,
  ⟨[18,14],0x1830145010700c9008b004d000f,0x200010000800030000000000,2550⟩,
  ⟨[18,18,14],0x7,0x0,2635⟩,
  ⟨[19,18,14],0x7,0x0,2635⟩,
  ⟨[20,18,14],0x7,0x0,2635⟩,
  ⟨[21,18,14],0x6,0x0,2635⟩]
def gateData165 : Array RowGate := #[
  ⟨[22,18,14],0x6,0x0,2635⟩,
  ⟨[23,18,14],0x6,0x0,2635⟩,
  ⟨[19,14],0x20301c501870149010b008d000f,0x100006000400020000c000000042400000005,2550⟩,
  ⟨[19,19,14],0x7,0x0,2642⟩,
  ⟨[20,19,14],0x6,0x0,2642⟩,
  ⟨[21,19,14],0x6,0x0,2642⟩,
  ⟨[22,19,14],0x6,0x0,2642⟩,
  ⟨[23,19,14],0x6,0x0,2642⟩,
  ⟨[20,14],0x144010600c8008a004c000e,0x200010000800040000000000,2550⟩,
  ⟨[20,20,14],0x6,0x0,2648⟩,
  ⟨[21,20,14],0x6,0x0,2648⟩,
  ⟨[22,20,14],0x6,0x0,2648⟩,
  ⟨[21,14],0x1840146010800ca008c000e,0x3000200010000800050000000009,2550⟩,
  ⟨[21,21,14],0x6,0x0,2652⟩,
  ⟨[22,21,14],0x5,0x0,2652⟩,
  ⟨[22,14],0x10500c70089004b000d,0x10000800040000000000,2550⟩]
def gateData166 : Array RowGate := #[
  ⟨[22,22,14],0x5,0x0,2655⟩,
  ⟨[23,14],0xb,0x0,2550⟩,
  ⟨[24,14],0xb,0x0,2550⟩,
  ⟨[25,14],0xa,0x0,2550⟩,
  ⟨[26,14],0xa,0x0,2550⟩,
  ⟨[27,14],0xa,0x0,2550⟩,
  ⟨[28,14],0x9,0x0,2550⟩,
  ⟨[29,14],0x9,0x0,2550⟩,
  ⟨[15],0x11c31085000000000000000000000000000000000000104110040fc60f87000000000000000000000000000000000f420f050ec70e880e4a0000000000000000000000000e010d830d460d080cc90c8b0c4d000000000000000000000c020bc40b870b490b0a0acc0a8e0a1000000000000009c209840946090a08cc088e07d10712061505570000050204c50488044b040d035002d2021401960118005a001b,0x4c0025c112c164d032602260212e18961325819280c9206480323819180c8a06440321819080c8206400b1f818f80c7a00640032001780c78063b003280194004600470023818e8fc720638031b818d80c6a0018000b818d0fc6680170319218c5102e06304b17a78b9403a062d4c04a98b00c56062a031480014000a06282b139e0140c4c8000031286001200a0000380000000900000001312300000,0⟩,
  ⟨[15,15],0x702068400000000000000000000000000000000060205450447030a028d000000000000000000000243020501c8018a014c010e00900012,0x2c001c000b080480090101200240b2b08028001208240f2a8c02800121824132a1194c904e0652302d8000c0ca20650032781938000000042800000005,2664⟩,
  ⟨[15,15,15],0x10300c50088000b,0x19600cae00030000000003,2665⟩,
  ⟨[15,15,15,15],0x5,0x80,2666⟩,
  ⟨[16,15,15,15],0x5,0x80,2666⟩,
  ⟨[17,15,15,15],0x4,0x80,2666⟩,
  ⟨[18,15,15,15],0x4,0x80,2666⟩,
  ⟨[19,15,15,15],0x4,0x80,2666⟩]
def gateData167 : Array RowGate := #[
  ⟨[16,15,15],0x10300c50087000a,0x19680cb200080000000006,2665⟩,
  ⟨[16,16,15,15],0x4,0x40,2672⟩,
  ⟨[17,16,15,15],0x4,0x80,2672⟩,
  ⟨[18,16,15,15],0x4,0x80,2672⟩,
  ⟨[17,15,15],0x10100c50087000a,0x19700cb600030000000008,2665⟩,
  ⟨[17,17,15,15],0x4,0x80,2676⟩,
  ⟨[18,17,15,15],0x4,0x80,2676⟩,
  ⟨[18,15,15],0x10100c50087000a,0x19780cba00030002800009,2665⟩,
  ⟨[18,18,15,15],0x4,0x80,2679⟩,
  ⟨[19,15,15],0x7,0x0,2665⟩,
  ⟨[20,15,15],0x7,0x0,2665⟩,
  ⟨[21,15,15],0x7,0x0,2665⟩,
  ⟨[22,15,15],0x7,0x0,2665⟩,
  ⟨[23,15,15],0x6,0x0,2665⟩,
  ⟨[24,15,15],0x6,0x0,2665⟩,
  ⟨[16,15],0x68106030000000000000000000000000000000005c1050404460309028c000000000000000000000242020401c70189014b010e00900013,0xe000c800382012000a0004859983014000913328a02c0014080918120f990803006632c2d8000c0cc4066103300197c00000004340000000e,2664⟩]
def gateData168 : Array RowGate := #[
  ⟨[16,16,15],0xc100850047000a,0xcd006670001800140,2687⟩,
  ⟨[16,16,16,15],0x4,0x80,2688⟩,
  ⟨[17,16,16,15],0x4,0x80,2688⟩,
  ⟨[18,16,16,15],0x4,0x80,2688⟩,
  ⟨[17,16,15],0xc100850047000a,0xcd6066a0334800140,2687⟩,
  ⟨[17,17,16,15],0x4,0x80,2692⟩,
  ⟨[18,17,16,15],0x4,0x80,2692⟩,
  ⟨[18,16,15],0x7,0x0,2687⟩,
  ⟨[19,16,15],0x7,0x0,2687⟩,
  ⟨[20,16,15],0x7,0x0,2687⟩,
  ⟨[21,16,15],0x7,0x0,2687⟩,
  ⟨[22,16,15],0x6,0x0,2687⟩,
  ⟨[23,16,15],0x6,0x0,2687⟩,
  ⟨[17,15],0x4c204050308028b000000000000000000000242020401c60188014b00cd008f0012,0x2c0014080b0005079c84016000a14168d9c4702e0670282d8000c0cde066e0336800000cd84003000000000b,2664⟩,
  ⟨[17,17,15],0xc100840047000a,0x13206740339800140,2701⟩,
  ⟨[17,17,17,15],0x4,0x80,2702⟩]
def gateData169 : Array RowGate := #[
  ⟨[18,17,15],0x7,0x0,2701⟩,
  ⟨[19,17,15],0x7,0x0,2701⟩,
  ⟨[20,17,15],0x7,0x0,2701⟩,
  ⟨[21,17,15],0x6,0x0,2701⟩,
  ⟨[22,17,15],0x6,0x0,2701⟩,
  ⟨[23,17,15],0x6,0x0,2701⟩,
  ⟨[18,15],0x1830145010700c9008b004d000f,0x3033c019dc0cec06750002000000,2664⟩,
  ⟨[18,18,15],0x7,0x0,2710⟩,
  ⟨[19,18,15],0x7,0x0,2710⟩,
  ⟨[20,18,15],0x6,0x0,2710⟩,
  ⟨[21,18,15],0x6,0x0,2710⟩,
  ⟨[22,18,15],0x6,0x0,2710⟩,
  ⟨[23,18,15],0x6,0x0,2710⟩,
  ⟨[19,15],0x144010600c8008a004c000e,0x180010000800040002000000,2664⟩,
  ⟨[19,19,15],0x6,0x0,2717⟩,
  ⟨[20,19,15],0x6,0x0,2717⟩]
def gateData170 : Array RowGate := #[
  ⟨[21,19,15],0x6,0x0,2717⟩,
  ⟨[22,19,15],0x6,0x0,2717⟩,
  ⟨[20,15],0x144010600c8008a004c000e,0x33d819e80cf200040002000000,2664⟩,
  ⟨[20,20,15],0x6,0x0,2722⟩,
  ⟨[21,20,15],0x6,0x0,2722⟩,
  ⟨[22,20,15],0x5,0x0,2722⟩,
  ⟨[21,15],0x10500c70089004b000d,0x10000800040002000000,2664⟩,
  ⟨[21,21,15],0x5,0x0,2726⟩,
  ⟨[22,21,15],0x5,0x0,2726⟩,
  ⟨[22,15],0xb,0x0,2664⟩,
  ⟨[23,15],0xb,0x0,2664⟩,
  ⟨[24,15],0xa,0x0,2664⟩,
  ⟨[25,15],0xa,0x0,2664⟩,
  ⟨[26,15],0xa,0x0,2664⟩,
  ⟨[27,15],0x9,0x0,2664⟩,
  ⟨[28,15],0x9,0x0,2664⟩]
def gateData171 : Array RowGate := #[
  ⟨[29,15],0x9,0x0,2664⟩,
  ⟨[16],0x12c211c40000000000000000000000000000000000000000110310050ec60000000000000000000000000000000000000e840e460e070dc900000000000000000000000000000d820d450d070cc80c8a0c4c000000000000000000000c010bc30b860b480b090acb0a8d0a4e0000000000000a0109c309850949090b08cd084f079106d3059600000541050404c7048a044c03cf035102d3021601580099001a,0x278013a0ea1035002278213a1876003a8227020cc0076043a86270413600770433041d830ea2e9f034f01a740d38069b034d01a640d300697004d0016000b00696034a81a5000e800450022801300d260692034881a40002e001d03479c0740d1c7e8d400e81a311d169023034525a253d10a687574301a140d0806830341000140d02600503401a0140cfe80050000239f9500a0000333eae0000000467c5800000004,0⟩,
  ⟨[16,16],0x5430485034802cb0000000000000000000002810243020501c8014b00ce00900012,0x14000907558402800121eaa1005000b41d522ea81b538e0600d4c500400018000c0d4a00000352040000d4636a2000000000d,2737⟩,
  ⟨[16,16,16],0xc100850047000a,0xd5c06ad0356000140,2738⟩,
  ⟨[16,16,16,16],0x4,0x80,2739⟩,
  ⟨[17,16,16,16],0x4,0x80,2739⟩,
  ⟨[18,16,16,16],0x4,0x80,2739⟩,
  ⟨[17,16,16],0xc100840047000a,0x13206b00357800140,2738⟩,
  ⟨[17,17,16,16],0x4,0x80,2743⟩,
  ⟨[18,16,16],0x7,0x0,2738⟩,
  ⟨[19,16,16],0x7,0x0,2738⟩,
  ⟨[20,16,16],0x7,0x0,2738⟩,
  ⟨[21,16,16],0x6,0x0,2738⟩,
  ⟨[22,16,16],0x6,0x0,2738⟩,
  ⟨[23,16,16],0x6,0x0,2738⟩,
  ⟨[17,16],0x4c203c502c7024a00000000000000000000020101c301850148010a00cd008e0011,0x280d76080b000505ae83d72202a035c09adc5d6c3017035a9200c000606b4035981ac80d620003000000000a,2737⟩]
def gateData172 : Array RowGate := #[
  ⟨[17,17,16],0x8400460009,0x6bd035e000140,2751⟩,
  ⟨[17,17,17,16],0x4,0x80,2752⟩,
  ⟨[18,17,16],0x7,0x0,2751⟩,
  ⟨[19,17,16],0x7,0x0,2751⟩,
  ⟨[20,17,16],0x6,0x0,2751⟩,
  ⟨[21,17,16],0x6,0x0,2751⟩,
  ⟨[22,17,16],0x6,0x0,2751⟩,
  ⟨[23,17,16],0x6,0x0,2751⟩,
  ⟨[18,16],0x1820144010600c8008a004c000e,0x4036081b000d7e06be0002000000,2737⟩,
  ⟨[18,18,16],0x7,0x0,2760⟩,
  ⟨[19,18,16],0x6,0x0,2760⟩,
  ⟨[20,18,16],0x6,0x0,2760⟩,
  ⟨[21,18,16],0x6,0x0,2760⟩,
  ⟨[22,18,16],0x6,0x0,2760⟩,
  ⟨[19,16],0x1840146010800ca008c000e,0x6c5036201b0c0d8400080000000008,2737⟩,
  ⟨[19,19,16],0x6,0x0,2766⟩]
def gateData173 : Array RowGate := #[
  ⟨[20,19,16],0x6,0x0,2766⟩,
  ⟨[21,19,16],0x6,0x0,2766⟩,
  ⟨[22,19,16],0x5,0x0,2766⟩,
  ⟨[20,16],0x1840146010800ca008c000e,0x6c9036401b1c0d8c0008000000000a,2737⟩,
  ⟨[20,20,16],0x6,0x0,2771⟩,
  ⟨[21,20,16],0x5,0x0,2771⟩,
  ⟨[22,20,16],0x5,0x0,2771⟩,
  ⟨[21,16],0x10500c70089004b000d,0x1b300d9606ca0002800000,2737⟩,
  ⟨[21,21,16],0x5,0x0,2775⟩,
  ⟨[22,16],0xb,0x0,2737⟩,
  ⟨[23,16],0xa,0x0,2737⟩,
  ⟨[24,16],0xa,0x0,2737⟩,
  ⟨[25,16],0xa,0x0,2737⟩,
  ⟨[26,16],0x9,0x0,2737⟩,
  ⟨[27,16],0x9,0x0,2737⟩,
  ⟨[28,16],0x9,0x0,2737⟩]
def gateData174 : Array RowGate := #[
  ⟨[17],0x10410f0500000000000000000000000000000000000000000e840dc60d88000000000000000000000000000000000d430cc50c870c490c0b0000000000000000000000000bc20b840b470b080aca0a8c0a4d00000000000000000a0209c40988094a090c088e07d0071205d5000005810544050604c9048b040e035102d20215019700990018,0x5001bb80dda08a00b7607bac40ce004f084f8019c209e26ea001a000d8006816e9037401b9c0dcc006003728025400f00078002a001780dc806e3037101b84004606e0341181b7cedbc7823036ea1b71108e06db476d25b653db0a6d7036b01b540da806d3000281b48800a06d13368200140d9e600503671e001400a0000400200000c0028ecd6000000008,0⟩,
  ⟨[17,17],0x3030246020900000000000000000000000001c201840147010a00cd008e0010,0x104008206f5137a0a060000606f3037901bc40de006ef0000000003,2784⟩,
  ⟨[17,17,17],0x8400460008,0x6f7037b000140,2785⟩,
  ⟨[17,17,17,17],0x3,0x40,2786⟩,
  ⟨[18,17,17],0x7,0x0,2785⟩,
  ⟨[19,17,17],0x6,0x0,2785⟩,
  ⟨[20,17,17],0x6,0x0,2785⟩,
  ⟨[21,17,17],0x6,0x0,2785⟩,
  ⟨[22,17,17],0x6,0x0,2785⟩,
  ⟨[18,17],0x144010600c8008a004c000e,0x37d81be80df206f80004000000,2784⟩,
  ⟨[18,18,17],0x6,0x0,2793⟩,
  ⟨[19,18,17],0x6,0x0,2793⟩,
  ⟨[20,18,17],0x6,0x0,2793⟩,
  ⟨[21,18,17],0x6,0x0,2793⟩,
  ⟨[22,18,17],0x5,0x0,2793⟩,
  ⟨[19,17],0x1830145010700c9008c000f,0x6ff037f01bf40df800030000000007,2784⟩]
def gateData175 : Array RowGate := #[
  ⟨[19,19,17],0x6,0x0,2799⟩,
  ⟨[20,19,17],0x6,0x140,2799⟩,
  ⟨[21,19,17],0x5,0x0,2799⟩,
  ⟨[22,19,17],0x5,0x0,2799⟩,
  ⟨[20,17],0x10500c70089004b000d,0x1c080e0207000004000000,2784⟩,
  ⟨[20,20,17],0x5,0x0,2804⟩,
  ⟨[21,20,17],0x5,0x0,2804⟩,
  ⟨[21,17],0x10500c70089004b000d,0x1c140e0807030004000000,2784⟩,
  ⟨[21,21,17],0x5,0x0,2807⟩,
  ⟨[22,17],0xa,0x0,2784⟩,
  ⟨[23,17],0xa,0x0,2784⟩,
  ⟨[24,17],0xa,0x0,2784⟩,
  ⟨[25,17],0x9,0x0,2784⟩,
  ⟨[26,17],0x9,0x0,2784⟩,
  ⟨[27,17],0x9,0x0,2784⟩,
  ⟨[28,17],0x8,0x0,2784⟩]
def gateData176 : Array RowGate := #[
  ⟨[18],0xd410cc30bc7000000000000000000000000000000000b810b430a860a480a0a00000000000000000000000000000983090508c70889084b080c000000000000000007c207840746070806ca068d060e059004d20000000004830445040803ca038c030f025101d3015600d7001a,0x3d0028400f417180050841e840fe284d002680140009a1044178b81c58004c001e04130007830f00064003c801e400b00094038a81c500e260023002381c48d08e07113c2281c410e1e8f0e038681c300e160005000281c28900a07092784200140e0e880500002401400007800000017c196,0⟩,
  ⟨[18,18],0x10500c70089004c000f,0x1c700e36071a038c800140,2816⟩,
  ⟨[18,18,18],0x6,0x140,2817⟩,
  ⟨[19,18,18],0x6,0x140,2817⟩,
  ⟨[20,18,18],0x6,0x140,2817⟩,
  ⟨[21,18,18],0x5,0x0,2817⟩,
  ⟨[22,18,18],0x5,0x0,2817⟩,
  ⟨[19,18],0x145010700c9008b000e,0x39001c7c0e3c071d0000000006,2816⟩,
  ⟨[19,19,18],0x6,0x140,2823⟩,
  ⟨[20,19,18],0x5,0x0,2823⟩,
  ⟨[21,19,18],0x5,0x0,2823⟩,
  ⟨[20,18],0x144010600c8008a000d,0x39181c880e4200040000000008,2816⟩,
  ⟨[20,20,18],0x5,0x0,2827⟩,
  ⟨[21,20,18],0x5,0x140,2827⟩,
  ⟨[21,18],0x10400c60088004a000c,0x1c980e4a07240002000000,2816⟩,
  ⟨[21,21,18],0x5,0x0,2830⟩]
def gateData177 : Array RowGate := #[
  ⟨[22,18],0xa,0x0,2816⟩,
  ⟨[23,18],0xa,0x0,2816⟩,
  ⟨[24,18],0x9,0x0,2816⟩,
  ⟨[25,18],0x9,0x0,2816⟩,
  ⟨[26,18],0x9,0x0,2816⟩,
  ⟨[27,18],0x8,0x0,2816⟩,
  ⟨[28,18],0x8,0x0,2816⟩,
  ⟨[19],0xd420c840000000000000000000000000000000000000c420bc40ac709c900000000000000000000000000000981094408c60888084a080b000000000000000007c107830745070706c9068b060d058f0492000000000443040503c7038a034c02cf02110192011300950017,0x7700330226c00ee10660c29001ec00a408a4003d8214830a230a4003d8614850a240430021800cc00861079039c80268014600a3003281ce00e6e0736002281cd4c08a0734385101cccfe648731479801cbc0e5c072d0396000140e566005039517ca500000728140001c9c900a0000440280000e,0⟩,
  ⟨[19,19],0x10400c60088004a000d,0x1cf00e76073a0001800000,2839⟩,
  ⟨[19,19,19],0x5,0x0,2840⟩,
  ⟨[20,19,19],0x5,0x0,2840⟩,
  ⟨[21,19,19],0x5,0x140,2840⟩,
  ⟨[20,19],0x141010600c8008a000d,0x201cfc0e7c073d0000000007,2839⟩,
  ⟨[20,20,19],0x5,0x140,2844⟩,
  ⟨[21,20,19],0x5,0x140,2844⟩,
  ⟨[21,19],0xa,0x0,2839⟩]
def gateData178 : Array RowGate := #[
  ⟨[22,19],0xa,0x0,2839⟩,
  ⟨[23,19],0x9,0x0,2839⟩,
  ⟨[24,19],0x9,0x0,2839⟩,
  ⟨[25,19],0x9,0x0,2839⟩,
  ⟨[26,19],0x8,0x0,2839⟩,
  ⟨[27,19],0x8,0x0,2839⟩,
  ⟨[20],0xcc1000000000000000000000000000000000000000000000c050b08000000000000000000000000000000000a830a0509470849074a00000000000000000000070206c406860648060a058c050e045000000000040203c403860349030b02cd024f01d1015300940016,0xea2006700278212c313e006704278612c50680033041a000cc306c003408198a110006c083410198e110006c18341819921800102075003a781d380e9a074c2c5101d2cd0a8074a3ba49fd200e8e074603a281d10000a000003a18a0140e84500503a0a00140e8080004c02800010,0⟩,
  ⟨[20,20],0x10100c50087004a000d,0xc0ea8075303a9000000,2854⟩,
  ⟨[20,20,20],0x5,0x140,2855⟩,
  ⟨[21,20],0xa,0x0,2854⟩,
  ⟨[22,20],0x9,0x0,2854⟩,
  ⟨[23,20],0x9,0x0,2854⟩,
  ⟨[24,20],0x9,0x0,2854⟩,
  ⟨[25,20],0x8,0x0,2854⟩,
  ⟨[26,20],0x8,0x0,2854⟩,
  ⟨[27,20],0x8,0x0,2854⟩]
def gateData179 : Array RowGate := #[
  ⟨[21],0x2840246020801ca018c014e011000920014,0x3001100088000a0005000280014000007551402800012,0⟩,
  ⟨[21,21],0x9,0x0,2864⟩,
  ⟨[22,21],0x9,0x0,2864⟩,
  ⟨[23,21],0x9,0x0,2864⟩,
  ⟨[24,21],0x8,0x0,2864⟩,
  ⟨[25,21],0x8,0x0,2864⟩,
  ⟨[26,21],0x8,0x0,2864⟩,
  ⟨[27,21],0x8,0x0,2864⟩,
  ⟨[22],0x243020501c70189014b010d00cf00910013,0x20002000440022000280014000a0005000001d582,0⟩,
  ⟨[22,22],0x9,0x0,2872⟩,
  ⟨[23,22],0x8,0x0,2872⟩,
  ⟨[24,22],0x8,0x0,2872⟩,
  ⟨[25,22],0x8,0x0,2872⟩,
  ⟨[26,22],0x8,0x0,2872⟩,
  ⟨[23],0x245020701c9018b014d010f00910013,0x1800880044000500028001400000758240001d5c6,0⟩,
  ⟨[23,23],0x8,0x0,2878⟩]
def gateData180 : Array RowGate := #[
  ⟨[24,23],0x8,0x0,2878⟩,
  ⟨[25,23],0x8,0x0,2878⟩,
  ⟨[26,23],0x7,0x0,2878⟩,
  ⟨[24],0x245020701c9018b014d010f00910013,0x1800880eb600050002800140000075a1c0001d649,0⟩,
  ⟨[24,24],0x8,0x0,2883⟩,
  ⟨[25,24],0x7,0x0,2883⟩,
  ⟨[26,24],0x7,0x0,2883⟩,
  ⟨[25],0x20601c8018a014c010e00900012,0x20004400050002800140000075d100001d706,0⟩,
  ⟨[25,25],0x7,0x0,2887⟩,
  ⟨[26],0xf,0x140,0⟩,
  ⟨[27],0xe,0x140,0⟩,
  ⟨[28],0xe,0x140,0⟩,
  ⟨[29],0xe,0x140,0⟩,
  ⟨[30],0xd,0x0,0⟩,
  ⟨[31],0xd,0x0,0⟩,
  ⟨[32],0xd,0x0,0⟩]
def gateData181 : Array RowGate := #[
  ⟨[33],0xc,0x0,0⟩,
  ⟨[34],0xc,0x0,0⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2898

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock80 : gateBlock 80=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock81 : gateBlock 81=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock82 : gateBlock 82=true := by decide +kernel

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
private theorem gateBlocks_0_13 (b : ℕ) (low : 0 ≤ b) (high : b < 13) : gateBlock b=true := by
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

private theorem gateBlocks_13_26 (b : ℕ) (low : 13 ≤ b) (high : b < 26) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_26 (b : ℕ) (low : 0 ≤ b) (high : b < 26) : gateBlock b=true := by
  by_cases bound : b < 13
  · exact gateBlocks_0_13 b low bound
  · exact gateBlocks_13_26 b (by omega) high

private theorem gateBlocks_26_39 (b : ℕ) (low : 26 ≤ b) (high : b < 39) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_39_52 (b : ℕ) (low : 39 ≤ b) (high : b < 52) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_26_52 (b : ℕ) (low : 26 ≤ b) (high : b < 52) : gateBlock b=true := by
  by_cases bound : b < 39
  · exact gateBlocks_26_39 b low bound
  · exact gateBlocks_39_52 b (by omega) high

private theorem gateBlocks_0_52 (b : ℕ) (low : 0 ≤ b) (high : b < 52) : gateBlock b=true := by
  by_cases bound : b < 26
  · exact gateBlocks_0_26 b low bound
  · exact gateBlocks_26_52 b (by omega) high

private theorem gateBlocks_52_65 (b : ℕ) (low : 52 ≤ b) (high : b < 65) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_65_78 (b : ℕ) (low : 65 ≤ b) (high : b < 78) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_52_78 (b : ℕ) (low : 52 ≤ b) (high : b < 78) : gateBlock b=true := by
  by_cases bound : b < 65
  · exact gateBlocks_52_65 b low bound
  · exact gateBlocks_65_78 b (by omega) high

private theorem gateBlocks_78_91 (b : ℕ) (low : 78 ≤ b) (high : b < 91) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_91_104 (b : ℕ) (low : 91 ≤ b) (high : b < 104) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock91
  · exact gateBlock92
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

private theorem gateBlocks_78_104 (b : ℕ) (low : 78 ≤ b) (high : b < 104) : gateBlock b=true := by
  by_cases bound : b < 91
  · exact gateBlocks_78_91 b low bound
  · exact gateBlocks_91_104 b (by omega) high

private theorem gateBlocks_52_104 (b : ℕ) (low : 52 ≤ b) (high : b < 104) : gateBlock b=true := by
  by_cases bound : b < 78
  · exact gateBlocks_52_78 b low bound
  · exact gateBlocks_78_104 b (by omega) high

private theorem gateBlocks_0_104 (b : ℕ) (low : 0 ≤ b) (high : b < 104) : gateBlock b=true := by
  by_cases bound : b < 52
  · exact gateBlocks_0_52 b low bound
  · exact gateBlocks_52_104 b (by omega) high

private theorem gateBlocks_104_117 (b : ℕ) (low : 104 ≤ b) (high : b < 117) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock104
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

private theorem gateBlocks_117_130 (b : ℕ) (low : 117 ≤ b) (high : b < 130) : gateBlock b=true := by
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
  · exact gateBlock129

private theorem gateBlocks_104_130 (b : ℕ) (low : 104 ≤ b) (high : b < 130) : gateBlock b=true := by
  by_cases bound : b < 117
  · exact gateBlocks_104_117 b low bound
  · exact gateBlocks_117_130 b (by omega) high

private theorem gateBlocks_130_143 (b : ℕ) (low : 130 ≤ b) (high : b < 143) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock141
  · exact gateBlock142

private theorem gateBlocks_143_156 (b : ℕ) (low : 143 ≤ b) (high : b < 156) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_130_156 (b : ℕ) (low : 130 ≤ b) (high : b < 156) : gateBlock b=true := by
  by_cases bound : b < 143
  · exact gateBlocks_130_143 b low bound
  · exact gateBlocks_143_156 b (by omega) high

private theorem gateBlocks_104_156 (b : ℕ) (low : 104 ≤ b) (high : b < 156) : gateBlock b=true := by
  by_cases bound : b < 130
  · exact gateBlocks_104_130 b low bound
  · exact gateBlocks_130_156 b (by omega) high

private theorem gateBlocks_156_169 (b : ℕ) (low : 156 ≤ b) (high : b < 169) : gateBlock b=true := by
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

private theorem gateBlocks_169_182 (b : ℕ) (low : 169 ≤ b) (high : b < 182) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_156_182 (b : ℕ) (low : 156 ≤ b) (high : b < 182) : gateBlock b=true := by
  by_cases bound : b < 169
  · exact gateBlocks_156_169 b low bound
  · exact gateBlocks_169_182 b (by omega) high

private theorem gateBlocks_182_195 (b : ℕ) (low : 182 ≤ b) (high : b < 195) : gateBlock b=true := by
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
  · exact gateBlock192
  · exact gateBlock193
  · exact gateBlock194

private theorem gateBlocks_195_209 (b : ℕ) (low : 195 ≤ b) (high : b < 209) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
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

private theorem gateBlocks_182_209 (b : ℕ) (low : 182 ≤ b) (high : b < 209) : gateBlock b=true := by
  by_cases bound : b < 195
  · exact gateBlocks_182_195 b low bound
  · exact gateBlocks_195_209 b (by omega) high

private theorem gateBlocks_156_209 (b : ℕ) (low : 156 ≤ b) (high : b < 209) : gateBlock b=true := by
  by_cases bound : b < 182
  · exact gateBlocks_156_182 b low bound
  · exact gateBlocks_182_209 b (by omega) high

private theorem gateBlocks_104_209 (b : ℕ) (low : 104 ≤ b) (high : b < 209) : gateBlock b=true := by
  by_cases bound : b < 156
  · exact gateBlocks_104_156 b low bound
  · exact gateBlocks_156_209 b (by omega) high

private theorem gateBlocks_0_209 (b : ℕ) (low : 0 ≤ b) (high : b < 209) : gateBlock b=true := by
  by_cases bound : b < 104
  · exact gateBlocks_0_104 b low bound
  · exact gateBlocks_104_209 b (by omega) high

private theorem gateBlocks_209_222 (b : ℕ) (low : 209 ≤ b) (high : b < 222) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock219
  · exact gateBlock220
  · exact gateBlock221

private theorem gateBlocks_222_235 (b : ℕ) (low : 222 ≤ b) (high : b < 235) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_209_235 (b : ℕ) (low : 209 ≤ b) (high : b < 235) : gateBlock b=true := by
  by_cases bound : b < 222
  · exact gateBlocks_209_222 b low bound
  · exact gateBlocks_222_235 b (by omega) high

private theorem gateBlocks_235_248 (b : ℕ) (low : 235 ≤ b) (high : b < 248) : gateBlock b=true := by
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

private theorem gateBlocks_248_261 (b : ℕ) (low : 248 ≤ b) (high : b < 261) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock258
  · exact gateBlock259
  · exact gateBlock260

private theorem gateBlocks_235_261 (b : ℕ) (low : 235 ≤ b) (high : b < 261) : gateBlock b=true := by
  by_cases bound : b < 248
  · exact gateBlocks_235_248 b low bound
  · exact gateBlocks_248_261 b (by omega) high

private theorem gateBlocks_209_261 (b : ℕ) (low : 209 ≤ b) (high : b < 261) : gateBlock b=true := by
  by_cases bound : b < 235
  · exact gateBlocks_209_235 b low bound
  · exact gateBlocks_235_261 b (by omega) high

private theorem gateBlocks_261_274 (b : ℕ) (low : 261 ≤ b) (high : b < 274) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269
  · exact gateBlock270
  · exact gateBlock271
  · exact gateBlock272
  · exact gateBlock273

private theorem gateBlocks_274_287 (b : ℕ) (low : 274 ≤ b) (high : b < 287) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock274
  · exact gateBlock275
  · exact gateBlock276
  · exact gateBlock277
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286

private theorem gateBlocks_261_287 (b : ℕ) (low : 261 ≤ b) (high : b < 287) : gateBlock b=true := by
  by_cases bound : b < 274
  · exact gateBlocks_261_274 b low bound
  · exact gateBlocks_274_287 b (by omega) high

private theorem gateBlocks_287_300 (b : ℕ) (low : 287 ≤ b) (high : b < 300) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock298
  · exact gateBlock299

private theorem gateBlocks_300_314 (b : ℕ) (low : 300 ≤ b) (high : b < 314) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_287_314 (b : ℕ) (low : 287 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 300
  · exact gateBlocks_287_300 b low bound
  · exact gateBlocks_300_314 b (by omega) high

private theorem gateBlocks_261_314 (b : ℕ) (low : 261 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 287
  · exact gateBlocks_261_287 b low bound
  · exact gateBlocks_287_314 b (by omega) high

private theorem gateBlocks_209_314 (b : ℕ) (low : 209 ≤ b) (high : b < 314) : gateBlock b=true := by
  by_cases bound : b < 261
  · exact gateBlocks_209_261 b low bound
  · exact gateBlocks_261_314 b (by omega) high

private theorem gateBlocks_314_327 (b : ℕ) (low : 314 ≤ b) (high : b < 327) : gateBlock b=true := by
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

private theorem gateBlocks_327_340 (b : ℕ) (low : 327 ≤ b) (high : b < 340) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock327
  · exact gateBlock328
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

private theorem gateBlocks_314_340 (b : ℕ) (low : 314 ≤ b) (high : b < 340) : gateBlock b=true := by
  by_cases bound : b < 327
  · exact gateBlocks_314_327 b low bound
  · exact gateBlocks_327_340 b (by omega) high

private theorem gateBlocks_340_353 (b : ℕ) (low : 340 ≤ b) (high : b < 353) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock340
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

private theorem gateBlocks_353_366 (b : ℕ) (low : 353 ≤ b) (high : b < 366) : gateBlock b=true := by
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
  · exact gateBlock365

private theorem gateBlocks_340_366 (b : ℕ) (low : 340 ≤ b) (high : b < 366) : gateBlock b=true := by
  by_cases bound : b < 353
  · exact gateBlocks_340_353 b low bound
  · exact gateBlocks_353_366 b (by omega) high

private theorem gateBlocks_314_366 (b : ℕ) (low : 314 ≤ b) (high : b < 366) : gateBlock b=true := by
  by_cases bound : b < 340
  · exact gateBlocks_314_340 b low bound
  · exact gateBlocks_340_366 b (by omega) high

private theorem gateBlocks_366_379 (b : ℕ) (low : 366 ≤ b) (high : b < 379) : gateBlock b=true := by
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
  · exact gateBlock376
  · exact gateBlock377
  · exact gateBlock378

private theorem gateBlocks_379_392 (b : ℕ) (low : 379 ≤ b) (high : b < 392) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_366_392 (b : ℕ) (low : 366 ≤ b) (high : b < 392) : gateBlock b=true := by
  by_cases bound : b < 379
  · exact gateBlocks_366_379 b low bound
  · exact gateBlocks_379_392 b (by omega) high

private theorem gateBlocks_392_405 (b : ℕ) (low : 392 ≤ b) (high : b < 405) : gateBlock b=true := by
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

private theorem gateBlocks_405_419 (b : ℕ) (low : 405 ≤ b) (high : b < 419) : gateBlock b=true := by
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
  · exact gateBlock414
  · exact gateBlock415
  · exact gateBlock416
  · exact gateBlock417
  · exact gateBlock418

private theorem gateBlocks_392_419 (b : ℕ) (low : 392 ≤ b) (high : b < 419) : gateBlock b=true := by
  by_cases bound : b < 405
  · exact gateBlocks_392_405 b low bound
  · exact gateBlocks_405_419 b (by omega) high

private theorem gateBlocks_366_419 (b : ℕ) (low : 366 ≤ b) (high : b < 419) : gateBlock b=true := by
  by_cases bound : b < 392
  · exact gateBlocks_366_392 b low bound
  · exact gateBlocks_392_419 b (by omega) high

private theorem gateBlocks_314_419 (b : ℕ) (low : 314 ≤ b) (high : b < 419) : gateBlock b=true := by
  by_cases bound : b < 366
  · exact gateBlocks_314_366 b low bound
  · exact gateBlocks_366_419 b (by omega) high

private theorem gateBlocks_209_419 (b : ℕ) (low : 209 ≤ b) (high : b < 419) : gateBlock b=true := by
  by_cases bound : b < 314
  · exact gateBlocks_209_314 b low bound
  · exact gateBlocks_314_419 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 419) : gateBlock b=true := by
  by_cases bound : b < 209
  · exact gateBlocks_0_209 b low bound
  · exact gateBlocks_209_419 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2898 := hi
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible

/-- The two largest columns are omitted. List the rest from smallest to largest.
For a new size x, the smaller of the two omitted sizes cannot exceed (r-x)/2. -/
def enum : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => [[]]
  | fuel+1,lo,prev,r =>
    [] :: ((List.range (r/3+1)).filter (fun x =>
      decide (lo ≤ x ∧ (prev=0 ∨ 102 ≤ prev*x) ∧ 102 ≤ x*((r-x)/2)))).flatMap
        (fun x => (enum fuel x x (r-x)).map (x::·))

def allTails := enum (102/2) 2 0 102

def profiles : Set (List ℕ) := {s | s.sum = 102 ∧ (∀ x ∈ s, 2 ≤ x) ∧
  s.Pairwise (·≤·) ∧ s.Pairwise (fun x y => 102 ≤ x*y)}

theorem listed (s : List ℕ) (sum : s.sum=102) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 102 ≤ x*y)) : s∈profiles :=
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
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 102 ≤ prev*x))
    (sort : (s ++ [b,a]).Pairwise (·≤·))
    (large : (s ++ [b,a]).Pairwise (fun x y=> 102 ≤ x*y)) :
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
      have prod : 102 ≤ x*((x+xs.sum+b+a-x)/2) := by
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
    (102-s.sum)^2/(4*102) < width (gateData id).cap 0 0)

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
  if 2 ≤ x ∧ 102 ≤ x*((102-x)/2)
  then (enum (102/2-1) x x (102-x)).map (x::·)
  else []

def startAt (x : ℕ) : ℕ := (#[1,1,1,1,2,10,35,109,245,524,924,1514,2055,2366,2550,2664,2737,2784,2816,2839,2854,2864,2872,2878,2883,2887,2889,2890,2891,2892,2893,2894,2895,2896,2897][x]?).getD 0

def checkSizes (lo len : ℕ) : Bool :=
  (List.range len).all fun i => cover (firstSizes (lo+i)) (startAt (lo+i))

theorem checkAt (lo len x : ℕ) (good : checkSizes lo len = true)
    (h : lo ≤ x) (k : x < lo+len) : cover (firstSizes x) (startAt x) = true := by
  have ok := List.all_eq_true.mp good (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at ok
  exact ok


end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group0 : checkSizes 0 9 = true := by decide +kernel

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group1 : checkSizes 9 1 = true := by decide +kernel

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group2 : checkSizes 10 1 = true := by decide +kernel

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group3 : checkSizes 11 2 = true := by decide +kernel

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group4 : checkSizes 13 22 = true := by decide +kernel

theorem allStarts (x : ℕ) (h : x < 35) : cover (firstSizes x) (startAt x) = true := by
  by_cases b0 : x < 9
  · exact checkAt 0 9 x group0 (by omega) (by omega)
  by_cases b1 : x < 10
  · exact checkAt 9 1 x group1 (by omega) (by omega)
  by_cases b2 : x < 11
  · exact checkAt 10 1 x group2 (by omega) (by omega)
  by_cases b3 : x < 13
  · exact checkAt 11 2 x group3 (by omega) (by omega)
  exact checkAt 13 22 x group4 (by omega) (by omega)


theorem launch (s : List ℕ) (mem : s∈allTails) : ∃id,rootOK s id=true := by
  change s∈enum 51 2 0 102 at mem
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

open ToroidalSide102Strong

set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [102,0,0,0,0] := by
  obtain ⟨total,two,sort,large⟩ := mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  have rev : s.reverse.sum = 102 := (List.reverse_perm s).sum_eq.trans total
  generalize h : s.reverse = w at rev ⊢
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · simp at rev
  · have ha : a = 102 := by simpa using rev
    subst a
    exact oneStart
  have split : s = t.reverse ++ [b,a] := by
    simpa using congrArg List.reverse h
  simp only [List.sum_cons] at rev
  have mass : a+b+t.sum=102 := by omega
  have len := mass_length s two
  rw [total,split,List.length_append] at len
  rw [split] at two sort large
  have m := member_enum a b (102/2) t.reverse 2 0 (by omega)
    (fun x hx => ⟨two x (List.mem_append.mpr (Or.inl hx)),Or.inl rfl⟩) sort large
  have size : t.reverse.sum+b+a=102 := by rw [(List.reverse_perm t).sum_eq]; omega
  rw [size] at m
  obtain ⟨id,hid⟩ := launch _ m
  have facts : id < gateCount ∧ (gateData id).order = t.reverse.reverse ∧
      (102-t.reverse.sum)^2/(4*102) < width (gateData id).cap 0 0 := of_decide_eq_true hid
  rw [List.reverse_reverse,(List.reverse_perm t).sum_eq] at facts
  have bal : 4*(b*a) ≤ (102-t.sum)^2 := by
    rw [show 102-t.sum = a+b by omega]
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have cost : b*a/102 ≤ (102-t.sum)^2/(4*102) := by omega
  obtain ⟨inside,rfl,wide⟩ := facts
  apply twoStart a b _ mass
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0
    (lt_of_le_of_lt (bound.trans cost) wide)

end ToroidalSide102Irreducible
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
namespace ToroidalSide102Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 102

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

end ToroidalSide102Strong
end

section
namespace ToroidalSide102Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 102 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [102,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[102,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [102,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide102Strong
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
namespace ToroidalSide102Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide102Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→102 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 102 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [102,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=102)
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
  change c.sum=102 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 102 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=102)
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

end ToroidalSide102Irreducible
end

section
namespace ToroidalSide102Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide102Strong
theorem shape102 (A : K→Finset K) (mass : (∑i,(A i).card)=102)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide102Irreducible
end
end ToroidalR8Vertical102

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical102.ToroidalSide102Irreducible.shape102
