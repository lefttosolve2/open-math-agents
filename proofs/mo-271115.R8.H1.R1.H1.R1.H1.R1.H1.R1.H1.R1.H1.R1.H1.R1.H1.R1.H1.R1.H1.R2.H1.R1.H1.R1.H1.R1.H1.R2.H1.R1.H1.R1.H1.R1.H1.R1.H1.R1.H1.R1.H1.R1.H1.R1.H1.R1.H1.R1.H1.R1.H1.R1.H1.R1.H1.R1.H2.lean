import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 99 by 99 board to meet the bounds for rows of size two to four.
Orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves. The last five columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical99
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
namespace ToroidalSide99Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (99*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 99+15 ∧ 3*(3*t+4*q) ≤ 99+8 ∧ 3*p+2*(3*t+4*q) ≤ 99+1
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

end ToroidalSide99Strong
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong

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
  let y:=99-r-2*p-3*t-4*q
  [99-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=99-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 99 ∧ (q=0 ∨ bound < 99*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 99*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 99*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((99*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(99*(e:ℤ)-a*x)+(b:ℤ)*(99*f-a*y)+(c:ℤ)*(99*g-a*p)+(d:ℤ)*(99*k-a*t)+(u:ℤ)*(99*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=99-(a+rest.sum)-2*p-3*t-4*q
  let x:=99-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 99 ∧ (q=0 ∨ bound < 99*u) := of_decide_eq_true ok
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
  have sc : 99*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((99*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 99*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 99*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [99-a,a,0,0,0]) : Wins (a::rest) [99,0,0,0,0] := by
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
  change Wins rest [99-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=99)
    (later : ∀ f : ℕ, f ≤ b*a/99 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [99,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 99-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 99*f ≤ b*a := by
    change score 4 b [99-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((99*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [99-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [99-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [99] [99,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,99,0,0,0] = true)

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
end ToroidalSide99Irreducible

end

section
namespace ToroidalSide99Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,2,1,0),(1,1,2,0),(1,2,3,0),(1,1,1,10),(1,1,1,9),(1,2,2,0),(1,1,1,11),(1,1,1,12),(1,1,1,8),(1,1,1,13),(1,1,1,5),(1,1,1,7),(1,1,1,14),(1,1,1,6),(1,1,0,0),(1,1,1,15),(1,1,1,16),(1,1,1,4),(1,1,1,17),(1,2,1,10),(1,2,1,13),(1,2,1,9),(1,1,1,18),(1,2,1,11),(1,2,0,0),(1,2,1,8),(1,2,1,12),(1,2,1,14),(1,2,1,7),(1,2,3,10),(1,1,1,19),(1,2,1,6),(1,2,1,15),(1,2,3,9),(1,1,2,9),(1,2,3,11),(1,2,2,10),(1,3,2,0),(1,1,1,20),(1,1,2,10),(1,1,2,8),(1,2,2,9),(1,2,1,5),(1,1,1,21),(1,1,2,12),(1,1,1,22),(1,1,2,11),(1,2,2,11),(1,1,2,13),(1,2,2,8),(1,1,2,14),(1,2,1,16),(1,2,2,12),(1,1,2,7),(1,3,2,8),(1,2,3,8),(1,2,3,12),(1,3,2,12),(1,1,1,25),(1,1,1,24),(1,3,2,10),(1,3,2,14),(1,2,2,14),(1,2,1,17),(1,2,3,14),(1,2,3,13),(1,2,2,13),(1,3,2,9),(1,1,1,23),(1,2,2,6),(1,3,2,16),(1,1,2,6),(1,3,2,5),(1,1,2,15),(1,1,1,30),(1,3,2,13),(1,2,3,7),(1,3,2,11),(1,1,1,26),(1,2,3,16),(1,1,1,29),(1,2,1,4),(1,2,1,18),(1,3,2,18),(1,1,2,5),(1,1,1,27),(1,3,2,6),(1,1,5,0),(1,1,2,16),(1,2,2,5),(1,2,2,15),(1,3,2,19),(1,3,2,15),(66,1,264,0),(1,2,2,7),(1,2,2,16),(1,1,1,31),(1,3,2,17),(1,3,2,7),(2,3,0,0),(19,1,89,0),(594,792,1,0),(1,2,3,17),(1,2,3,15),(1,1,1,28),(1,3,2,20),(1,3,3,9),(1,3,3,6),(17,1,122,0),(94,141,376,0),(300,408,1,0),(1,1,0,9),(1,1,1,39),(1,1,1,38),(1,3,3,7),(56,98,224,0),(99,132,1,0),(4,1,17,0),(198,1,990,0),(174,1,797,0),(495,693,1,0),(198,264,1,0),(1,1,2,17),(1,2,2,18),(1,3,2,23),(1,3,2,21),(1,1,0,4),(1,2,3,6),(1,1,4,0),(112,261,485,0),(112,149,485,0),(31,82,168,0),(198,297,693,0),(18,27,1,0),(396,594,1,0),(142,192,476,0),(43,74,160,0),(22,47,89,0),(344,436,1370,0),(99,1,396,0),(288,408,1,0),(165,264,594,0),(66,1,297,0),(198,1,1188,0),(261,1,861,0),(84,104,1,0),(297,396,1,0),(297,396,891,0),(1,2,2,17),(1,2,1,19),(1,1,0,10),(1,1,1,37),(1,1,1,36),(1,1,1,35),(1,3,3,12),(1,1,0,6),(1,1,0,5),(1,2,3,5),(1,2,5,0),(1,3,0,0),(66,132,264,0),(40,62,1,0),(75,1,246,0),(284,568,1075,0),(198,396,792,0),(198,297,792,0),(45,68,1,0),(157,252,687,0),(184,236,762,0),(12,1,57,0),(24,1,114,0),(113,1,604,0),(145,136,695,0),(609,627,1845,0),(623,924,2029,0),(618,835,1992,0),(387,507,1,0),(71,131,273,0),(198,1,792,0),(297,495,1188,0),(628,611,1867,0),(198,297,594,0),(495,693,1485,0),(43,65,1,0),(25,50,98,0),(1408,88,4928,9505),(1188,1584,3267,0),(36,39,1,0),(125,134,382,0),(29,1,109,0),(13,15,1,0),(33,1,132,0),(33,44,1,0),(33,66,110,0),(57,81,168,0),(198,1,891,0),(297,1,1287,0),(710,904,2646,0),(120,210,420,0),(242,253,1155,0),(131,168,1,0),(522,828,1665,0),(99,1,495,0),(346,474,1285,0),(1614,1746,4974,0),(66,1,330,0),(99,1,429,0),(744,1170,2448,0),(423,614,1408,0),(305,65,1140,0),(1550,1662,4662,0),(297,594,1089,0),(90,170,311,0),(426,602,1099,0),(5040,5376,84,46201),(269,268,793,0),(507,486,1490,0),(134,219,475,0),(1176,1680,84,11341),(72,87,219,0),(4704,84,18816,49561),(55,66,1,0),(173,189,521,0),(231,297,1,0),(14450,85,57800,140421),(194,270,1,0),(11475,85,39950,114241),(267,447,1,0),(192,245,1,0),(5329,73,21316,55043),(404,531,1,0),(22188,29584,86,183353),(14792,86,51772,137515),(165,231,495,0),(63,95,1,0),(6264,7917,87,46981),(3567,4350,12267,30277),(109,152,294,0),(3219,87,11484,28537),(1575,75,6075,15301),(1,1,2,18),(792,990,1,0),(2079,3267,4851,0),(495,594,1,0),(1386,1782,2772,0),(1,1,1,43),(1,2,1,20),(1,3,2,22),(1,3,3,0),(1,2,3,18),(1,1,1,57),(1,3,3,15),(2,3,8,0),(54,105,1,0),(92,1,330,0),(184,337,705,0),(255,332,927,0),(163,240,569,0),(217,331,638,0),(89,1,284,0),(81,129,1,0),(112,205,541,0),(159,228,1,0),(211,199,844,0),(142,260,592,0),(99,198,396,0),(198,198,792,0),(185,370,718,0),(13,30,56,0),(33,66,132,0),(97,111,310,0),(93,140,359,0),(120,126,372,0),(60,53,233,0),(93,108,297,0),(27,48,99,0),(27,49,103,0),(25,41,100,0),(8,13,1,0),(17,34,60,0),(18,27,63,0),(3,11,14,0),(18,27,54,0),(27,36,81,0),(3,1,12,0),(58,1,370,0),(133,112,644,0),(116,254,602,0),(198,316,952,0),(103,17,429,0),(115,175,575,0),(354,447,1608,0),(292,328,1054,0),(158,149,611,0),(142,213,554,0),(308,455,1217,0),(429,584,1502,0),(237,306,780,0),(278,403,895,0),(474,765,1713,0),(530,703,1922,0),(199,263,725,0),(249,309,1,0),(243,303,1,0),(369,476,1,0),(35,59,187,0),(16,1,68,0),(39,134,179,0),(89,159,356,0),(9,1,87,0),(18,36,108,0),(19,54,148,0),(38,57,201,0),(99,129,501,0),(84,134,336,0),(189,274,887,0),(89,117,356,0),(84,126,357,0),(56,105,217,0),(122,129,462,0),(24,81,153,0),(94,188,459,0),(79,157,348,0),(99,165,429,0),(33,1,165,0),(67,110,234,0),(99,99,396,0),(109,178,436,0),(85,133,281,0),(104,137,493,0),(53,89,267,0),(48,78,1,0),(231,330,792,0),(122,155,535,0),(56,77,281,0),(100,174,422,0),(65,129,253,0),(88,132,374,0),(70,118,266,0),(65,95,1,0),(132,198,1,0),(92,162,337,0),(99,132,363,0),(41,81,159,0),(114,196,378,0),(52,106,206,0),(264,396,924,0),(272,353,755,0),(88,88,264,0),(251,331,730,0),(93,141,283,0),(148,230,597,0),(181,102,824,0),(255,422,1,0),(138,276,579,0),(320,598,1460,0),(75,1,357,0),(262,392,1010,0),(184,262,736,0),(150,294,594,0),(363,473,1595,0),(107,165,504,0),(75,1,270,0),(96,136,396,0),(78,1,321,0),(311,503,1125,0),(174,99,678,0),(235,350,927,0),(524,825,1930,0),(514,473,1622,0),(637,913,2049,0),(276,257,1196,0),(221,335,1015,0),(399,507,1,0),(219,401,881,0),(415,558,1438,0),(356,504,1345,0),(138,207,552,0),(117,233,505,0),(552,867,1872,0),(207,275,897,0),(170,304,668,0),(453,768,1773,0),(507,696,1737,0),(399,519,1,0),(320,487,1197,0),(474,665,1539,0),(248,290,870,0),(163,283,549,0),(510,726,1746,0),(341,568,1260,0),(382,573,1337,0),(118,100,466,0),(294,435,1161,0),(361,598,1419,0),(288,476,1041,0),(722,1012,2456,0),(189,222,1,0),(310,409,1533,0),(297,495,1485,0),(413,685,1680,0),(142,170,540,0),(165,231,759,0),(258,415,1088,0),(344,466,1178,0),(198,1,693,0),(253,389,1017,0),(58,76,205,0),(217,383,914,0),(94,271,462,0),(172,329,673,0),(297,458,1175,0),(228,427,854,0),(271,542,1067,0),(284,491,1136,0),(273,422,956,0),(254,438,917,0),(54,1,219,0),(594,990,2178,0),(86,170,303,0),(7396,86,29584,54783),(396,594,1188,0),(370,555,1278,0),(693,990,2079,0),(426,568,1276,0),(138,210,1,0),(495,693,1386,0),(265,401,791,0),(21,36,1,0),(72,124,281,0),(30,48,1,0),(42,85,171,0),(30,1,109,0),(2523,87,10092,17053),(50,57,205,0),(5046,10092,20184,34801),(46,68,1,0),(198,297,726,0),(37,59,148,0),(66,66,264,0),(1653,3045,87,11485),(124,186,415,0),(79,103,1,0),(10092,15138,87,68209),(7221,7221,21402,49765),(8700,12702,87,59161),(2349,87,9135,17749),(36,54,1,0),(39,54,138,0),(34,51,110,0),(32,48,111,0),(12,24,50,0),(440,1056,1936,2905),(22,27,1,0),(20,29,63,0),(17,21,51,0),(34,46,90,0),(27,36,72,0),(704,88,2816,4929),(1320,2640,4576,9065),(14062,20826,34621,82771),(7921,89,31684,50731),(4717,13172,21182,31151),(845,1234,3303,0),(175,250,600,0),(175,349,666,0),(951,1000,3090,0),(358,364,1068,0),(1630,1988,4044,0),(1295,1813,3370,0),(19,25,99,0),(25,37,118,0),(52,68,221,0),(28,24,132,0),(44,60,199,0),(23,22,111,0),(103,98,390,0),(72,74,246,0),(77,79,273,0),(49,73,291,0),(44,66,209,0),(41,32,173,0),(53,52,218,0),(22,28,87,0),(53,59,232,0),(37,52,144,0),(112,122,381,0),(72,67,236,0),(79,78,276,0),(57,56,215,0),(155,144,502,0),(48,83,286,0),(67,79,293,0),(107,114,340,0),(38,43,146,0),(36,65,162,0),(54,79,187,0),(3,1,20,0),(113,128,439,0),(72,80,274,0),(81,113,278,0),(36,70,131,0),(56,58,180,0),(116,126,377,0),(17,27,61,0),(26,35,103,0),(62,93,204,0),(61,71,279,0),(56,96,239,0),(45,73,180,0),(30,1,112,0),(61,64,214,0),(56,72,200,0),(45,56,185,0),(75,115,306,0),(65,60,252,0),(13,17,62,0),(15,27,60,0),(13,24,50,0),(62,63,211,0),(23,43,86,0),(11,25,52,0),(31,61,108,0),(20,28,1,0),(242,298,596,0),(75,123,230,0),(321,466,1429,0),(291,510,1446,0),(198,297,990,0),(413,468,2065,0),(502,665,2257,0),(179,346,1049,0),(369,446,1,0),(744,971,3005,0),(315,402,1359,0),(461,456,1859,0),(939,1229,3954,0),(692,810,3099,0),(1038,1246,4251,0),(1035,1173,4179,0),(400,527,1636,0),(264,264,924,0),(977,1055,3134,0),(807,807,2778,0),(280,282,978,0),(1485,1820,4954,0),(861,1065,3756,0),(1751,2004,5649,0),(533,605,1665,0),(141,406,775,0),(150,475,769,0),(526,816,2394,0),(216,381,1,0),(340,674,2137,0),(552,868,2625,0),(379,550,1543,0),(396,594,1782,0),(854,914,3496,0),(552,769,2370,0),(1004,1212,3927,0),(461,705,1844,0),(366,504,1587,0),(149,269,582,0),(1414,1310,4406,0),(1751,2004,5550,0),(543,662,1727,0),(167,294,769,0),(92,270,613,0),(379,640,1994,0),(451,883,2179,0),(324,544,1,0),(403,647,1990,0),(232,721,1102,0),(625,932,2807,0),(483,875,2151,0),(583,865,1971,0),(232,466,1162,0),(478,619,1953,0),(475,748,2072,0),(765,978,3003,0),(843,1328,2887,0),(363,297,1452,0),(775,1234,2919,0),(195,325,772,0),(1649,2001,4936,0),(854,812,2541,0),(1315,1841,3941,0),(673,652,1998,0),(44,66,1,0),(597,1010,2436,0),(297,713,1168,0),(176,408,840,0),(117,248,530,0),(24,1,135,0),(850,1487,3502,0),(1103,1707,4615,0),(506,946,1771,0),(297,1,1188,0),(397,489,1439,0),(543,762,1939,0),(13448,26896,53792,147765),(659,481,2356,0),(167,248,582,0),(1383,1539,4873,0),(1581,1680,4732,0),(509,508,1526,0),(399,532,1570,0),(543,623,1709,0),(344,474,1185,0),(112,143,376,0),(268,357,804,0),(399,665,1536,0),(645,892,2419,0),(225,405,864,0),(1260,1344,3908,0),(478,486,1427,0),(284,490,1,0),(340,609,1487,0),(380,760,1857,0),(115,1,729,0),(122,178,654,0),(297,594,1485,0),(171,278,1,0),(431,708,2025,0),(91,1,481,0),(162,277,1000,0),(364,436,1820,0),(200,371,866,0),(230,423,1197,0),(298,399,1411,0),(247,421,1136,0),(720,1005,2916,0),(182,200,746,0),(910,1065,3795,0),(348,566,1610,0),(41,1,210,0),(367,441,1,0),(409,620,1291,0),(741,1153,3022,0),(231,279,859,0),(746,886,2787,0),(281,73,914,0),(452,988,1622,0),(165,211,581,0),(902,1104,3411,0),(1413,1710,4767,0),(450,614,1439,0),(1454,1381,4251,0),(1369,1424,4228,0),(142,202,486,0),(265,480,1108,0),(111,85,628,0),(305,533,1671,0),(383,662,1798,0),(463,697,2086,0),(371,555,1623,0),(460,690,2242,0),(154,265,768,0),(305,473,1441,0),(158,297,692,0),(396,495,1,0),(431,660,1737,0),(1044,1310,3869,0),(273,363,1092,0),(293,465,949,0),(313,77,1214,0),(460,1004,1725,0),(132,211,482,0),(190,373,760,0),(661,949,2779,0),(383,613,1565,0),(123,1,622,0),(249,351,1,0),(629,922,2279,0),(657,688,2928,0),(482,846,1947,0),(152,285,760,0),(399,567,1625,0),(87,1,291,0),(369,579,1376,0),(418,738,1521,0),(996,1029,3010,0),(1317,1367,4463,0),(396,693,1287,0),(449,634,1263,0),(854,1353,2920,0),(340,311,1151,0),(382,635,1399,0),(63,121,251,0),(933,1206,2475,0),(317,83,1024,0),(1068,915,3419,0),(249,1,861,0),(58,119,208,0),(205,347,757,0),(201,196,667,0),(530,469,1393,0),(393,655,1600,0),(707,1104,2226,0),(341,889,1418,0),(242,567,837,0),(1103,1345,3119,0),(162,155,491,0),(410,573,1034,0),(1293,1556,3280,0),(407,542,1039,0),(313,496,817,0),(95,171,483,0),(66,1,396,0),(39,116,233,0),(93,165,528,0),(138,224,594,0),(122,244,603,0),(18,1,82,0),(73,124,1,0),(112,221,500,0),(211,288,921,0),(143,199,554,0),(196,324,878,0),(78,111,370,0),(161,248,565,0),(180,329,744,0),(300,348,1122,0),(98,273,441,0),(89,134,351,0),(230,339,856,0),(107,124,372,0),(61,90,244,0),(32,63,119,0),(66,88,1,0),(313,352,993,0),(220,298,695,0),(510,489,1509,0),(171,174,507,0),(9912,13104,26376,94921),(44,55,143,0),(543,522,1571,0),(2016,2520,84,18901),(1596,2268,4536,15541),(347,442,911,0),(483,649,1449,0),(99,129,369,0),(7056,7728,84,65101),(9072,12432,28224,89041),(1764,4116,7644,19321),(66,99,1,0),(297,462,1188,0),(159,320,708,0),(120,164,452,0),(122,244,547,0),(60,75,241,0),(2016,84,9408,19321),(235,373,1115,0),(45,90,288,0),(106,122,421,0),(57,95,229,0),(168,224,569,0),(44,55,1,0),(198,264,594,0),(161,205,559,0),(53,84,167,0),(3528,4704,84,32761),(14112,21168,47040,138181),(2352,84,9408,24361),(54,77,190,0),(208,261,690,0),(2688,3360,84,25201),(24,30,1,0),(150,202,520,0),(147,256,549,0),(144,243,531,0),(4116,7896,16548,40321),(219,281,666,0),(55,77,1,0),(146,195,438,0),(463,619,1394,0),(139,146,629,0),(133,159,442,0),(84,1,279,0),(190,197,567,0),(2520,2688,84,23101),(9576,12768,29064,92401),(40,46,144,0),(7392,8064,84,68041),(9576,12768,25872,92401),(88,99,1,0),(63,23,194,0),(411,529,924,0),(272,272,725,0),(13776,16800,84,129781),(32,47,1,0),(214,277,513,0),(310,465,901,0),(116,189,403,0),(235,311,727,0),(106,24,326,0),(85,128,255,0),(7560,10752,21672,73081),(75,110,226,0),(130,205,559,0),(12096,15120,84,113401),(7392,10752,21504,72241),(11760,14784,84,110881),(4704,9408,16464,49561),(334,409,804,0),(95,133,271,0),(19,35,63,0),(20160,25872,48720,197401),(160,217,568,0),(14112,19488,84,135241),(9408,9408,32928,97441),(281,376,564,0),(429,561,1023,0),(306,377,805,0),(11424,14448,84,108361),(361,481,962,0),(297,396,792,0),(4032,4872,84,38641),(9324,12348,21420,91981),(225,321,598,0),(13440,18816,84,131041),(74,142,1,0),(439,738,2024,0),(60,103,262,0),(807,803,3309,0),(574,722,2154,0),(361,640,1543,0),(40,1,218,0),(50,187,227,0),(33,78,157,0),(418,549,1,0),(693,1089,2673,0),(397,627,1547,0),(502,900,2105,0),(438,763,2111,0),(282,526,1296,0),(321,330,1235,0),(525,872,1998,0),(170,1,718,0),(13260,16490,56270,119001),(417,508,1362,0),(226,325,866,0),(78,96,1,0),(90,128,340,0),(283,489,994,0),(141,230,512,0),(78,1,288,0),(28900,36635,99620,258231),(489,625,1304,0),(28900,43350,85,254661),(35530,53805,130050,326061),(13855,12240,55420,132091),(396,495,1287,0),(11390,17170,85,102341),(478,686,1627,0),(142,208,553,0),(599,853,2239,0),(588,877,2148,0),(85,1,313,0),(108,219,438,0),(16830,22610,85,145181),(13855,24905,58225,127331),(116,147,1,0),(612,895,2034,0),(173,235,519,0),(297,571,1051,0),(17425,23205,85,151131),(99,192,351,0),(13260,16150,85,114241),(8415,85,41905,84491),(14365,20145,85,127331),(22865,24905,91460,222531),(5610,8755,22780,54741),(348,378,1,0),(181,233,727,0),(1460,1826,4100,0),(821,821,2143,0),(297,1,792,0),(16915,21250,85,146371),(43350,57800,85,380801),(27710,32895,103615,267751),(6035,11645,24140,59501),(552,736,1269,0),(43350,57800,85,383181),(23545,46240,81770,232051),(201,277,1,0),(396,495,1188,0),(1380,1737,3342,0),(613,940,1936,0),(796,1110,2283,0),(722,785,2197,0),(25925,24310,88315,246331),(249,279,1,0),(1188,1485,3267,0),(1047,1371,2655,0),(694,671,2059,0),(324,494,966,0),(960,1177,2026,0),(636,1227,1499,0),(1556,2019,4039,0),(237,422,651,0),(183,384,494,0),(26520,31450,85,238001),(11390,14620,85,102341),(48705,68510,138125,467671),(17085,16235,50575,165411),(1047,1429,1971,0),(1485,2079,3960,0),(282,519,750,0),(205,393,554,0),(11050,17850,85,104721),(16320,19635,46835,154701),(33235,47515,98855,327251),(4544,71,16756,51689),(370,555,1365,0),(594,990,2079,0),(456,696,1578,0),(185,311,740,0),(19608,34486,84366,167701),(7396,86,33282,65963),(1063,1360,3353,0),(168,224,583,0),(594,792,1782,0),(938,1308,2970,0),(344,616,1168,0),(29584,36980,86,234781),(14792,86,66564,134161),(13674,13674,61232,121863),(826,979,2744,0),(396,594,1287,0),(647,865,2060,0),(29584,36980,86,235899),(7396,86,33282,68199),(24424,30788,109908,222483),(665,916,1779,0),(158,222,446,0),(411,689,1105,0),(29584,36980,110940,263849),(26230,39302,104920,235899),(589,756,1805,0),(486,630,1458,0),(129,171,387,0),(46182,57964,147060,405835),(270,327,1,0),(504,565,1344,0),(51772,66564,86,427077),(47128,46870,141126,405835),(19780,19780,59856,176645),(232,279,1,0),(372,522,1260,0),(357,530,1071,0),(27348,33024,98556,241489),(227,274,1,0),(792,1089,2277,0),(292,410,876,0),(31820,40334,119368,283973),(555,740,1212,0),(581,887,1573,0),(46612,70520,162282,419251),(252,402,1,0),(516,688,1447,0),(36980,44376,86,300743),(68370,85398,173720,579125),(29584,36980,96148,261613),(3139,5256,73,31318),(600,834,1668,0),(22188,22188,77658,197887),(39216,40936,136396,344345),(516,688,1150,0),(408,549,1140,0),(44376,59168,86,368941),(44376,59168,140524,393537),(594,792,1584,0),(451,521,1027,0),(401,538,1071,0),(44376,51772,86,365587),(29842,41108,77830,258259),(81356,103544,236672,715521),(792,1089,1584,0),(1355,1897,3582,0),(18490,25886,86,156521),(68370,95116,205110,609311),(10658,10658,42632,110085),(5742,6699,87,42109),(8265,12006,24012,64033),(783,3132,4959,7309),(1566,4437,7656,13921),(94,126,1,0),(6525,8265,87,48721),(7743,11310,22707,60553),(1653,4089,10092,15313),(1914,4785,8700,17053),(2349,87,8004,19837),(99,131,236,0),(7743,11310,19140,60553),(21663,32103,76386,179221),(675,75,2925,6301),(24,26,1,0),(114,129,342,0),(146,165,281,0),(409,521,974,0),(196,282,489,0),(11832,13833,26709,90481),(5625,7500,75,49801),(8004,8004,29058,65425),(1725,2550,75,15301),(375,75,2250,3601),(32,42,1,0),(99,132,231,0),(420,534,998,0),(303,333,747,0),(104,141,273,0),(2001,2697,87,15313),(1350,1575,5625,12601),(84,104,208,0),(104,136,260,0),(101,139,265,0),(117,153,300,0),(29,57,77,0),(11832,12702,87,87697),(11832,13833,24708,90481),(82,116,161,0),(357,444,880,0),(46,75,119,0),(84,135,222,0),(2175,3132,87,17053),(3000,3975,10425,27901),(10,15,1,0),(34,54,101,0),(68,94,188,0),(54,81,135,0),(1760,2376,6512,13377),(2200,2552,7656,16985),(308,77,1925,2696),(539,1078,2695,4621),(14,23,37,0),(50,64,118,0),(54,72,135,0),(1232,2002,5236,10473),(462,77,1771,4005),(84,95,196,0),(31,40,77,0),(34,49,78,0),(4224,4928,88,28953),(4664,6688,12408,34937),(4400,5632,13200,33617),(2024,2992,6072,15929),(770,847,3003,6700),(111,149,259,0),(82,120,189,0),(2640,3168,88,18217),(3080,4048,9240,23057),(2552,3696,7656,19713),(1078,1617,4312,9164),(539,1078,2156,4775),(212,274,1,0),(937,1223,1943,0),(9345,13617,89,61411),(19580,28213,58740,134391),(9322,12087,34760,69521),(4661,9243,18565,37131),(1188,1584,1,0),(99,135,1,0),(99,126,1,0),(14,16,1,0),(457,573,1402,0),(192,300,699,0),(160,201,481,0),(240,249,1,0),(672,819,1239,0),(369,440,671,0),(60,69,1,0),(500,614,83,0),(144,166,1,0),(592,727,333,0),(280,396,93,0),(987,1345,938,0),(291,300,1,0),(398,508,790,0),(43,69,1,0),(1151,1300,4272,0),(563,786,3002,0),(638,608,3019,0),(609,704,2860,0),(366,360,1385,0),(153,213,1,0),(741,1053,2925,0),(731,1042,3556,0),(815,889,3596,0),(320,553,1361,0),(486,490,1958,0),(731,1043,2816,0),(450,611,1434,0),(602,660,1937,0),(938,1132,2799,0),(634,869,2222,0),(336,504,1125,0),(642,897,2270,0),(316,474,1099,0),(651,720,1,0),(616,748,1,0),(563,729,1575,0),(563,846,1494,0),(939,1093,1,0),(939,1103,1,0),(527,976,3838,0),(290,651,2610,0),(674,1051,3973,0),(457,683,2365,0),(518,732,2705,0),(510,609,2296,0),(891,1386,4356,0),(613,970,2612,0),(533,594,2268,0),(853,1329,3594,0),(356,817,1617,0),(1074,1691,4106,0),(1165,1325,4097,0),(190,287,860,0),(792,1089,1,0),(1396,1751,4294,0),(520,843,1817,0),(704,832,2368,0),(529,787,1,0),(678,1017,2145,0),(1200,1524,3904,0),(520,684,1584,0),(758,955,1,0),(447,717,1,0),(1058,1805,2396,0),(471,991,1104,0),(840,1393,2077,0),(2052,2703,2895,0),(57,84,1,0),(57,106,370,0),(70,104,318,0),(68,110,285,0),(79,136,394,0),(63,77,222,0),(83,130,379,0),(45,90,180,0),(46,72,191,0),(58,84,1,0),(137,177,422,0),(38,57,113,0),(92,104,293,0),(36,57,123,0),(32,46,112,0),(85,105,1,0),(51,76,170,0),(60,78,180,0),(43,73,109,0),(18,29,1,0),(85,98,99,0),(88,110,121,0),(106,148,139,0),(91,143,172,0),(4455,6318,81,61561),(6399,8100,81,85213),(11178,15714,11178,150661),(5751,7452,7209,76141),(12150,14580,20250,162001),(2016,2142,4851,34903),(146,172,83,0),(123,157,77,0),(159,196,197,0),(383,500,347,0),(24,36,35,0),(270,424,271,0),(170,293,228,0),(240,291,330,0),(8019,10935,81,110485),(1944,2430,81,25921),(8910,12312,2106,118909),(6642,9072,9558,89749),(2916,4050,3564,38881),(10125,12960,13365,133651),(486,81,729,6481),(3024,3654,5544,52417),(151,188,141,0),(110,141,58,0),(241,302,243,0),(29,43,28,0),(51,99,55,0),(8019,10935,81,111133),(6237,7938,81,83917),(1,1,0,13),(4617,7371,891,64801),(4050,5670,1053,54595),(5346,8181,5346,73387),(11907,20169,11340,163297),(7371,10368,10044,98335),(2646,3276,63,45865),(2520,2898,5418,43849),(112,136,74,0),(417,534,321,0),(76,112,68,0),(74,157,84,0),(8019,10935,81,112915),(6966,8748,81,94933),(4212,6804,2592,60265),(210,336,1,0),(398,658,2345,0),(857,1335,3802,0),(1044,1690,3859,0),(611,1016,2352,0),(820,1033,2766,0),(821,876,2789,0),(515,766,1,0),(1411,1754,4116,0),(410,516,1332,0),(629,817,1899,0),(416,417,1249,0),(588,721,1,0),(622,806,2107,0),(1063,1537,3527,0),(568,759,1893,0),(47068,67240,82,574329),(489,546,1,0),(390,519,1,0),(362,470,1345,0),(1363,1919,3537,0),(20172,26896,82,246739),(878,1049,2057,0),(1242,1758,2331,0),(1764,2429,3465,0),(1841,2630,4155,0),(1123,1771,2635,0),(1980,2970,4356,0),(18614,25994,82,231405),(29766,43624,74210,377775),(28044,38048,70110,355471),(45428,68142,112996,588269),(10465,17160,65,165751),(2210,2405,6825,35361),(973,1206,1517,0),(1342,1829,2582,0),(1594,2151,2986,0),(2079,3564,4851,0),(1782,3267,4059,0),(537,783,1044,0),(60516,80688,82,748579),(9425,14170,65,149176),(3380,3575,10595,54146),(35,40,1,0),(996,1288,1632,0),(1725,2165,1967,0),(1964,2866,3570,0),(1235,1958,2229,0),(67240,94136,82,855917),(10086,13448,82,125461),(32718,58056,87084,447475),(5785,7605,65,90611),(1635,2199,1887,0),(2183,3033,2471,0),(32636,48216,82,427959),(67240,87412,82,844765),(81016,108076,60680,1009257),(133988,193274,179826,1700681),(36162,48216,57892,455839),(4745,5265,65,74036),(15015,21580,65,239786),(1717,2311,847,0),(1966,2412,2107,0),(2379,3304,2550,0),(3948,5724,3786,0),(807,1144,1289,0),(3088,4796,3548,0),(1182,2200,1474,0),(1448,2481,2172,0),(467,802,802,0),(4592,7052,82,61337),(67240,87412,82,848947),(119392,161294,57728,1509703),(109880,150388,57892,1380061),(133332,189912,129970,1679771),(184254,268468,268058,2351679),(99056,148584,141860,1257389),(50676,88560,70192,642635),(20172,33620,33620,257891),(1235,1690,65,19891),(12740,17550,65,203321),(11830,13975,25610,188956),(2183,2712,1456,0),(1561,1937,1959,0),(2609,3451,2696,0),(2945,4103,3031,0),(2735,4328,2955,0),(2445,4545,2915,0),(1470,3234,1815,0),(67240,87412,82,862887),(67240,87412,82,853129),(74210,103894,42722,953497),(20090,26732,12300,252315),(107092,152930,107092,1360545),(30176,49774,32144,390321),(72324,131610,72324,928405),(148830,252232,180892,1877719),(54940,94874,76670,692819),(8580,10790,65,137021),(5785,7540,8840,92821),(1411,1726,712,0),(1508,1798,1712,0),(2720,3572,1963,0),(4338,6006,4239,0),(3224,4878,3130,0),(942,1722,1109,0),(2989,6689,3416,0),(73964,94136,82,959073),(17712,22140,82,225829),(76998,102172,42722,981377),(75358,113242,80852,986953),(136284,221236,136284,1768987),(8840,10140,65,141441),(30030,38740,30940,479571),(32370,35620,43160,510511),(12740,17615,16900,202216),(739,1056,2641,0),(683,769,2051,0),(90,143,410,0),(838,1072,2797,0),(11288,16351,83,127489),(18094,27556,64906,215137),(3486,5146,13529,41169),(15770,23489,54614,191233),(659,930,2098,0),(111,185,407,0),(530,795,2006,0),(537,762,1920,0),(169,270,607,0),(4897,7885,83,57105),(40338,45733,152803,470113),(25647,41915,117611,313409),(28220,33781,93956,338641),(6889,13778,27556,88977),(195,273,1,0),(659,839,1723,0),(920,1380,3052,0),(43,69,148,0),(646,869,1923,0),(316,474,931,0),(383,574,1148,0),(38263,51709,83,431601),(557,684,1,0),(720,1011,1425,0),(907,1249,2779,0),(245,351,637,0),(1893,2832,5015,0),(729,1181,1861,0),(155,1,400,0),(49385,62167,83,557761),(201,273,1,0),(693,792,1,0),(916,1098,1390,0),(619,956,929,0),(1341,1788,2571,0),(853,1188,2347,0),(51045,65487,83,581665),(77522,108896,110888,897729),(13467,22445,67,197249),(2546,3685,7169,37521),(23,31,1,0),(1277,1786,1659,0),(546,728,1063,0),(2079,2970,4851,0),(62001,82668,83,725089),(50049,64491,83,573697),(49551,65736,144503,602913),(42496,53369,89557,504641),(36188,57851,91549,452849),(16683,25996,67,244417),(15075,13534,46029,218689),(1474,1943,4891,22513),(1480,1809,2270,0),(1228,1601,1000,0),(747,1332,1290,0),(1671,2124,2983,0),(1902,2874,3480,0),(62001,82668,83,729073),(49053,63495,83,565729),(28635,47725,75115,365201),(5478,11786,13529,70385),(24991,34036,67,361265),(27135,38190,85894,403073),(1683,1980,2673,0),(1226,1423,1060,0),(735,1082,1104,0),(309,396,603,0),(1044,1627,2147,0),(714,1190,1321,0),(42413,59013,83,512609),(49053,57602,83,560417),(114706,151724,77024,1346593),(83000,110141,27307,958817),(51294,70301,57353,598929),(9313,14740,67,139361),(23517,35711,45292,348401),(1785,5508,51,35937),(1475,1618,1287,0),(2363,2856,2401,0),(1394,1609,993,0),(564,808,422,0),(3378,4412,4087,0),(492,703,622,0),(3314,4883,4010,0),(1168,1749,1455,0),(241,463,353,0),(43077,59677,83,523233),(44073,51128,83,503313),(113378,150396,74368,1338625),(88893,116034,14608,1025217),(155127,229827,260869,1896385),(21663,32619,28635,258961),(27403,32361,67,395569),(40401,58357,67,598177),(42478,60367,84085,628193),(48709,70216,106396,727889),(3570,3570,20910,72641),(1467,1610,1287,0),(2083,2414,2209,0),(1178,1649,845,0),(400,516,378,0),(741,1055,810,0),(1736,2596,1937,0),(915,1605,1169,0),(1190,2565,1620,0),(43741,60341,83,533857),(43741,51128,83,501985),(84245,109643,32453,990689),(129065,182600,141681,1551105),(17181,25730,16434,203185),(26867,32294,67,390209),(33634,42210,36180,488833),(134,148,1,0),(181,241,539,0),(118,221,450,0),(301,416,1062,0),(122,179,474,0),(322,413,1007,0),(119,181,431,0),(158,237,507,0),(9408,14112,84,100801),(8904,15204,42168,103321),(14112,21168,61152,158341),(11592,13524,38388,128941),(96,102,1,0),(165,198,1,0),(181,212,434,0),(137,177,394,0),(309,417,888,0),(244,364,787,0),(107,211,376,0),(5208,7392,84,55441),(90,105,1,0),(186,236,1,0),(144,162,315,0),(434,602,1022,0),(368,542,982,0),(16464,21168,84,173881),(196,218,1,0),(57,62,1,0),(176,195,243,0),(203,272,343,0),(477,654,1049,0),(374,547,840,0),(21168,28224,84,229321),(4116,5292,84,43681),(15876,25032,41748,182281),(25704,36204,56868,287701),(192,214,1,0),(198,231,1,0),(203,228,254,0),(484,628,719,0),(317,558,985,0),(441,604,977,0),(693,1089,1617,0),(113,169,259,0),(594,1089,1353,0),(7056,9408,84,76861),(16464,21168,84,175561),(3192,4956,8652,36961),(5124,8064,12432,59221),(12432,20076,31080,145321),(4284,9072,10920,51241),(9522,14283,69,127306),(4002,4623,9798,53131),(6555,10488,25668,91081),(4209,3933,12834,57616),(264,297,1,0),(429,495,462,0),(127,149,146,0),(504,596,826,0),(161,222,279,0),(6888,11424,84,80641),(1176,1512,84,12601),(38220,53592,44940,420421),(38220,55776,67116,427561),(8694,11523,69,114541),(9039,13317,25668,123166),(214,236,1,0),(415,481,444,0),(588,699,890,0),(15,30,24,0),(21168,25872,84,230161),(21168,25872,84,227221),(11256,17136,8736,127681),(8820,11340,9744,95341),(7728,10752,9912,84841),(65856,96432,115248,746761),(14283,22218,69,195616),(12006,18009,22701,162841),(13110,20976,32223,182161),(702,54,2646,12436),(432,3294,3726,8911),(368,421,365,0),(629,830,578,0),(253,294,311,0),(550,749,605,0),(772,1106,874,0),(650,1082,802,0),(94,187,139,0),(79,155,127,0),(10584,12936,84,115501),(11256,14112,84,122221),(18144,23016,8064,196561),(24948,33348,8400,270481),(27216,37044,29652,300301),(32508,45360,33768,356581),(24696,40572,31752,282241),(16632,27384,22176,187741),(12558,17802,69,169741),(14628,21942,29739,200446),(11730,17112,22011,159391),(8142,13317,16284,112471),(1404,1404,6642,24856),(216,54,1080,4081),(415,465,448,0),(983,1160,752,0),(564,658,621,0),(768,1035,771,0),(611,863,626,0),(40,67,53,0),(144,292,174,0),(7056,12936,84,89041),(21168,25872,84,231841),(21168,25872,84,228901),(26460,34860,10164,290641),(4200,5376,4704,45781),(31836,43932,39312,356161),(13608,18732,13692,149521),(49392,70560,54096,543061),(34860,61908,47964,396901),(2553,3519,69,34846),(6210,9246,69,85561),(4347,6762,9798,60721),(457,678,976,0),(151,283,404,0),(594,792,1881,0),(831,1191,2414,0),(227,473,826,0),(108,177,354,0),(192,315,566,0),(50575,72250,85,505751),(10880,15725,37145,111861),(30175,42245,98515,317731),(14450,18615,46410,155891),(14450,14450,43350,157081),(35,51,1,0),(552,736,1559,0),(429,711,1005,0),(822,1139,2149,0),(1638,2397,4102,0),(200,323,564,0),(300,581,741,0),(121,172,274,0),(25585,38165,85,262991),(38675,48450,85,376041),(39695,61795,110075,414121),(19720,30600,55590,211821),(726,933,1143,0),(1235,1676,1854,0),(1401,1868,2719,0),(315,564,749,0),(1313,1867,2722,0),(489,815,1169,0),(50575,65025,85,503371),(42840,54485,85,420071),(74630,111180,100895,765171),(39780,53040,79390,397461),(44625,63750,101575,462911),(269,383,564,0),(1452,2025,1830,0),(370,478,671,0),(288,417,633,0),(1250,1783,2564,0),(387,701,916,0),(50575,65025,85,505751),(42245,53890,85,416501),(51085,75565,77860,528361),(44625,63750,102850,466481),(11645,19720,29240,127331),(28815,48025,72845,315351),(19099,30601,71,236573),(3763,5254,11218,46719),(11715,18744,51262,150095),(10366,12780,33654,131209),(10082,10082,30246,129221),(417,493,524,0),(1158,1510,1140,0),(174,238,275,0),(567,789,1000,0),(103,165,188,0),(1614,2152,3031,0),(27965,40545,85,291551),(35700,45475,85,353431),(82450,119000,73950,844901),(31110,41650,30430,309401),(59075,85425,111350,615231),(27710,46750,59755,301071),(39405,54315,71,477121),(16614,27264,47144,210729),(23217,37062,79023,301183),(13490,12993,40896,172957),(597,737,897,0),(2211,2700,2897,0),(239,315,472,0),(651,1116,1134,0),(859,1333,1420,0),(65025,79475,85,654501),(48875,53890,85,471241),(95285,121550,62475,956761),(23545,29325,29665,234431),(49300,72590,56525,511701),(62475,97240,96135,659261),(45369,65533,71,558629),(18034,30743,39902,230609),(16685,26696,47215,214705),(855,7296,8151,17557),(1174,1383,693,0),(1592,2217,1336,0),(1713,2073,1608,0),(1427,2118,1432,0),(801,1081,996,0),(1382,1951,1414,0),(1444,2166,1794,0),(1416,2478,1702,0),(53125,60605,85,525981),(17680,19720,85,171361),(81345,102595,57885,818721),(64600,81260,7310,635461),(124100,172295,114665,1269731),(31790,48110,37740,330821),(78285,131070,95285,819911),(164050,272595,223210,1705271),(21675,36125,36125,228481),(45369,65533,71,562605),(58575,85342,80088,721645),(68089,106358,124676,853847),(31027,50623,60563,391637),(576,686,1,0),(731,897,1826,0),(470,700,1280,0),(1017,1509,2679,0),(315,473,788,0),(51772,66564,86,472915),(56932,85398,164862,545585),(45752,68628,136568,456145),(15622,23214,73,170821),(470,558,1,0),(869,1048,1712,0),(801,971,1673,0),(1407,1876,2585,0),(1173,1545,2737,0),(956,1477,2159,0),(51772,66564,86,475151),(85398,121260,133558,802725),(95718,136740,230308,921233),(44376,67854,107930,436021),(9709,19418,38471,115779),(427,515,1,0),(1287,1584,2079,0),(792,1093,1158,0),(1355,1897,3017,0),(1574,2361,3584,0),(365,649,722,0),(38356,44376,86,343227),(34486,53062,49880,333165),(83420,115412,208550,804961),(49966,75680,124184,495275),(26645,42632,106580,309375),(912,1035,1086,0),(2673,3564,4752,0),(1888,2629,3364,0),(594,891,1188,0),(51772,66564,86,479623),(66564,88752,66564,617137),(113004,160820,223858,1086697),(75336,113004,165464,741235),(32558,44092,73,356825),(37303,53290,73,409969),(34383,48764,88695,385295),(19053,29784,63145,223965),(3869,5475,13213,46502),(7154,7446,21462,85411),(409,480,906,0),(408,477,822,0),(920,1214,1868,0),(912,1128,1524,0),(863,1251,1416,0),(1577,2822,2739,0),(607,1223,950,0),(59168,66564,86,527697),(58222,81786,28638,552293),(45064,51170,53492,402481),(57276,83076,73788,550057),(67424,96320,124356,656267),(9632,16168,19264,96149),(37303,53290,73,416612),(49494,74241,84242,557064),(33434,59568,91469,398581),(480,4860,5340,10141),(653,785,720,0),(1521,1982,2289,0),(1335,1587,1713,0),(2908,4362,3412,0),(1903,2987,2588,0),(1720,2999,2580,0),(516,1165,856,0),(59168,66564,86,528815),(85226,96922,29842,763595),(45064,51170,47386,402481),(51944,72240,62006,495275),(221880,310632,281048,2106313),(55470,85570,69230,531051),(138546,238306,191178,1344955),(44376,77658,73960,436021),(36938,48472,73,406173),(43143,64094,65116,486838),(13359,20659,33726,155637),(87,121,168,0),(194,269,443,0),(323,445,739,0),(325,529,703,0),(433,643,982,0),(17661,22707,87,148597),(18879,26709,29580,162865),(14355,20097,36975,127021),(9657,14181,19053,85609),(3450,6900,13575,37501),(266,326,357,0),(660,891,1485,0),(125,174,291,0),(211,285,441,0),(455,732,980,0),(14181,17313,87,117973),(26709,36453,27666,227593),(14355,20097,36627,127717),(9375,15000,37500,98701),(411,465,754,0),(229,301,421,0),(2697,5220,87,26797),(17661,22707,87,149989),(22707,30276,22707,193141),(19401,27666,41325,172261),(11832,19053,27579,110317),(7395,13137,16791,69601),(17661,87,22707,148597),(13125,18750,75,131701),(11325,16125,75,112501),(9825,15375,25650,101701),(13125,20625,43125,139801),(3975,6000,11850,42601),(2175,3375,6525,23701),(1701,2457,63,20161),(786,957,1182,0),(109,114,158,0),(44,58,81,0),(453,624,780,0),(5655,8178,87,50809),(17661,23055,15312,151381),(34800,44196,51591,298585),(23142,32190,39237,204277),(13125,18750,75,132601),(10275,16125,17700,105901),(15225,23925,39525,160201),(2205,3276,63,26209),(45,54,90,0),(124,156,177,0),(36,45,72,0),(135,189,315,0),(96,144,213,0),(4928,6336,88,38369),(4224,4928,88,31505),(1848,2464,2640,14345),(8360,9944,17688,65121),(2376,4400,6688,21121),(4224,7040,10032,35993),(1672,3520,4224,14873),(1001,1540,4928,9549),(128,155,143,0),(45,54,75,0),(91,125,159,0),(95,123,170,0),(97,146,186,0),(2464,3168,88,19273),(4224,4928,88,31593),(5016,6160,4312,38281),(3960,5280,3432,30625),(3960,5104,8272,31505),(2816,4312,6688,23849),(2376,4752,5896,21209),(1144,1760,1672,8977),(2926,3696,77,25565),(3234,4312,77,28337),(2849,3927,7392,25796),(1925,2926,6237,18327),(2156,3773,8085,21869),(1155,1925,3619,11474),(132,198,66,1387),(23,27,47,0),(92,135,173,0),(207,288,360,0),(171,279,306,0),(33,81,66,0),(4664,5720,4840,35817),(3784,4488,7040,29393),(6248,9680,11088,52185),(6424,8624,10736,51217),(1309,2310,77,12706),(1078,1463,77,9549),(3388,4697,5929,30493),(2002,3080,5929,19097),(1078,1925,3234,10704),(1584,2376,66,16633),(765,861,1137,0),(1272,1635,2364,0),(341,485,682,0),(798,1181,1568,0),(21271,26522,89,146851),(34176,43699,16109,236741),(67729,82859,68174,461021),(71022,93183,128783,508191),(29014,43521,61766,218051),(9167,14685,22250,71201),(18723,24964,79,146151),(131,211,1,0),(201,315,1,0),(294,473,555,0),(310,532,305,0),(947,2208,371,0),(570,1223,348,0),(1153,2767,989,0),(537,1512,567,0),(1188,1683,1,0),(1411,2170,2114,0),(4041,9525,3189,0),(3292,10266,2531,0),(71,110,1,0),(54,72,1,0),(126,180,90,0),(59,93,47,0),(313,743,293,0),(362,817,244,0),(141,394,102,0),(266,953,199,0),(52,62,1,0),(412,565,733,0),(729,1670,316,0),(181,526,149,0),(206,212,1,0),(389,578,467,0),(247,400,55,0),(1780,4639,1088,0),(1891,6536,1217,0),(1184,1397,1946,0),(987,1278,1674,0),(600,954,558,0),(1693,2171,1394,0),(2790,4086,2487,0),(2715,3735,1541,0),(1680,2681,1441,0),(1833,5223,1468,0),(1667,4001,1256,0),(2648,7679,2411,0),(70400,115200,80,1191681),(26080,39040,80,427121),(67040,111760,33120,1106561),(74640,142880,66000,1257041),(236800,518400,198400,3994561),(57600,150400,38400,962161),(77,109,30,0),(99,136,76,0),(101,119,45,0),(391,561,169,0),(236,305,118,0),(299,470,200,0),(161,398,113,0),(114,251,83,0),(224,630,201,0),(254,659,227,0),(8019,12393,81,125875),(5832,8019,81,87643),(8019,10935,81,119071),(1620,2835,1296,25759),(4941,7452,81,73711),(10773,19359,7938,168157),(7371,21060,3240,117775),(9234,22194,7452,145801),(13203,38151,11016,207199),(1701,81,4617,28351),(3969,3402,8991,62371),(1,3,2,24),(1,1,1,44),(1619,2169,2262,0),(3363,4566,1600,0),(2519,3017,1227,0),(1775,2148,1416,0),(2282,3314,1268,0),(3962,6434,2579,0),(928,2703,819,0),(4005,8733,2478,0),(2003,5131,1984,0),(188,706,353,0),(1448,5925,2534,0),(191,1,472,0),(73964,107584,82,1070593),(27224,34358,82,373593),(73964,94136,82,1006469),(70028,105042,12136,989741),(37146,53710,10660,515781),(67568,113898,51742,977195),(126280,290936,68142,1840081),(89462,197210,72488,1314543),(80278,256988,83558,1235085),(102172,268796,110536,1529219),(99220,352436,85198,1467883),(36736,70028,91348,565965),(45674,97990,97826,684455),(7380,82,15744,108733),(5952,22080,48,176393),(1,1,1,34),(2227,2967,683,0),(5049,5841,2673,0),(945,1024,597,0),(1369,2221,750,0),(242,344,239,0),(1152,1791,1071,0),(3508,9408,2955,0),(922,2372,706,0),(163,601,331,0),(153,503,283,0),(135,621,231,0),(353,2264,775,0),(75779,103335,83,1005297),(53867,60839,83,666657),(75779,89557,83,938897),(56855,61503,83,674625),(31125,41085,18675,398401),(51709,68973,17513,654705),(108481,169652,71463,1435569),(51709,75198,42745,667985),(128484,233811,62997,1721089),(204180,571206,138195,2840593),(58515,144752,54033,811409),(43575,131140,42745,604241),(357,1173,51,9105),(1683,5457,51,43393),(12495,44931,12495,314273),(1,1,1,54),(1683,1947,891,0),(248,250,105,0),(1716,2211,1056,0),(300,388,200,0),(1023,1581,747,0),(581,801,385,0),(266,651,209,0),(409,919,300,0),(76,297,133,0),(447,1682,841,0),(71,212,108,0),(264,1144,429,0),(156,627,236,0),(198,1287,429,0),(25872,32928,84,312481),(9576,9912,84,107101),(8232,13524,5880,105841),(10836,14280,1596,126841),(11592,13020,672,126841),(33936,49728,25032,412021),(43596,59640,18900,509041),(70224,112560,42672,853441),(60816,92652,40236,725341),(68712,164304,64008,888301),(79800,185808,62328,1019341),(36960,116256,31248,480481),(12684,35028,11760,163381),(40992,132720,81984,561541),(19572,33768,47124,262081),(4914,15174,4914,105946),(4644,14634,4644,102181),(702,2754,2106,16291),(4914,14904,14904,104056),(702,54,3132,15466),(1092,5304,39,36961),(1,1,1,41),(1,1,1,40),(1860,2301,936,0),(1037,1143,822,0),(886,1366,593,0),(330,554,223,0),(1639,3584,1481,0),(3473,7497,2641,0),(1220,2367,830,0),(858,2382,1191,0),(1125,4875,1742,0),(108,495,170,0),(346,2023,825,0),(269,1588,538,0),(51595,74290,72165,598571),(26095,33830,25160,287981),(74970,100810,49725,821101),(109395,134640,85850,1157871),(178585,268005,83725,1968261),(204170,283390,126395,2195551),(71230,129880,37740,811581),(131325,392445,134980,1624351),(15640,42075,12240,186831),(26265,86190,50830,340341),(14535,66725,28815,186831),(36125,85,93925,460531),(18105,23927,71,238561),(17821,23288,71,231603),(65391,102879,75828,897583),(59853,214775,107423,912619),(7353,22800,7353,136543),(6954,21603,3477,129375),(1,3,3,19),(8322,38361,17043,170045),(8664,43947,8835,158103),(12255,57,46341,231491),(12255,12255,45543,227501),(1247,4773,43,33209),(1161,4601,43,32019),(1247,5762,3741,34399),(3741,16598,16598,99415),(2494,43,17200,68685),(1,1,1,32),(1,1,1,56),(3752,4323,1326,0),(1141,1305,1433,0),(2196,2633,1695,0),(316,483,289,0),(773,2136,1314,0),(318,794,397,0),(1740,5776,2117,0),(1830,6471,2462,0),(1086,4344,1629,0),(271,1530,542,0),(86946,106382,79894,859743),(164002,191608,67510,1554021),(72842,72842,36120,649559),(273652,377196,184900,2743573),(136568,164174,88838,1300235),(100448,156090,62866,1019617),(154198,223944,101738,1527189),(145684,390784,119884,1623337),(141900,338668,116788,1545077),(183610,550830,310116,2159977),(38356,157810,63124,437139),(97954,420712,167012,1162721),(20221,23798,73,233455),(53290,63948,73,611157),(37595,50662,49713,449827),(84899,114975,93002,1004043),(56283,93513,43873,696567),(21535,94243,54823,316018),(42060,139680,57000,689586),(47340,166200,45780,789439),(1,3,3,17),(19200,85080,23880,319073),(14100,60,46080,230166),(14100,14100,45300,226266),(2520,18000,14100,53106),(6660,60,21900,109279),(799,2491,47,17200),(1175,3713,47,25767),(2491,7990,47,55719),(9588,34263,9588,205375),(8977,33041,8977,198056),(1598,4324,8601,34295),(9306,44650,20492,212083),(4841,33652,658,102116),(3196,47,17766,70929),(799,6392,4935,19605),(238,1360,34,8035),(3570,24344,24344,121616),(714,34,8432,25234),(1,1,1,95),(885,1057,681,0),(419,480,293,0),(503,727,298,0),(412,530,282,0),(74,185,98,0),(49,175,84,0),(156,519,199,0),(279,1023,474,0),(67,219,87,0),(73,361,125,0),(137,783,261,0),(66,1,261,0),(50634,60030,14355,437437),(59856,68034,31233,509821),(40368,58029,27753,369925),(52548,68208,36540,463537),(91785,158775,50112,857821),(18879,52374,29667,202189),(19575,78300,31755,210541),(22533,89088,35409,246733),(8961,61857,20097,100225),(9000,13275,3750,98701),(21375,26250,32625,222901),(11925,13350,12825,118501),(12075,17550,8100,129901),(25200,35700,23100,268801),(6900,14925,5175,78901),(23550,64125,21600,277501),(12000,42825,41475,165973),(12300,48600,28950,163201),(1275,11400,4050,19201),(1275,75,4200,16597),(14238,41769,17955,206977),(5922,24570,4536,84217),(5481,23499,3591,80449),(4095,29295,17577,75601),(7056,32823,28035,112213),(1887,5661,1887,33745),(1785,5457,1785,32533),(1,3,3,18),(3723,14484,8925,69421),(3468,13974,8517,66985),(2550,11475,5763,45769),(2958,16728,3417,55741),(663,51,3060,12085),(663,663,3009,11881),(510,918,6018,12697),(153,51,765,2917),(1053,4329,39,25813),(975,4173,39,24889),(702,2223,8775,17533),(1755,9672,10179,47173),(1092,8619,1755,27517),(1053,39,9087,27181),(1053,1053,8931,26713),(27,324,27,1237),(135,27,3105,6181),(1,1,1,48),(1,1,1,47),(123,168,82,0),(69,105,48,0),(105,282,141,0),(3,32,12,0),(157,496,186,0),(184,564,253,0),(168,521,184,0),(198,594,217,0),(19,108,36,0),(73,438,146,0),(23,115,37,0),(16,1,56,0),(9504,12496,6424,77353),(9416,11088,6336,73393),(14960,23320,10032,125401),(17688,23584,11704,140713),(10912,20152,8184,94073),(2112,5544,3608,20945),(1760,7744,4664,19449),(3256,12584,5104,32561),(7128,25168,10120,70401),(3080,17248,9856,34420),(3080,19888,6776,33001),(5775,6930,6930,53131),(8547,9702,8624,75923),(6468,9548,6237,61986),(4543,8162,4543,45277),(9009,22176,7315,93633),(3465,11396,6853,39117),(7700,27258,18172,92247),(924,6930,1925,11166),(5082,27720,13860,64219),(1309,14091,4697,17480),(132,594,396,1893),(4356,14586,4818,54572),(1848,6204,2310,23761),(792,5346,2574,12079),(3630,19470,11682,54781),(924,5280,2904,12409),(1254,9900,3960,18547),(66,66,396,1068),(1870,6270,2090,28051),(495,1980,1210,8207),(990,3190,1925,15533),(605,1100,3190,9472),(1650,6545,3905,25730),(2035,8855,3190,32341),(220,55,880,3345),(440,880,1705,6645),(220,660,1870,4225),(110,1595,825,2806),(275,55,1100,4236),(770,6875,3740,13586),(396,1276,44,7459),(748,2420,44,14334),(176,616,44,3521),(220,880,880,4236),(660,2728,3080,13256),(1012,4752,2948,21275),(440,2508,1276,8680),(396,2464,1452,8537),(396,44,2640,7822),(132,396,924,2674),(352,2816,4972,9978),(44,44,352,969),(33,264,33,969),(231,1815,33,7184),(198,1881,198,5578),(66,33,990,1937),(33,132,528,1013),(22,22,1276,1266),(1293,1377,757,0),(620,835,443,0),(908,2321,908,0),(217,1122,374,0),(202,1067,322,0),(22,117,39,0),(272,1211,408,0),(157,1917,639,0),(186010,239766,97010,1324321),(89979,105821,59986,624781),(30883,54557,22161,238521),(99057,246708,131898,859741),(56070,220542,94518,517981),(45835,146049,58117,396941),(94340,303668,125134,836601),(6764,36223,16465,63281),(15308,87220,41029,153971),(5251,30883,10413,51621),(3471,89,24564,49051),(107519,136986,120001,887171),(51824,59250,57907,410011),(62173,97091,59329,531671),(37762,103885,62410,373671),(14694,63279,66834,179401),(36814,170798,102858,407641),(16037,80264,67703,206191),(8137,74576,27571,94011),(9243,91561,47716,133511),(13662,15732,69,125581),(19803,26979,11109,188371),(1449,13041,15939,28981),(9453,44781,34431,124891),(8763,43401,33051,121441),(3243,24978,11937,43471),(2898,19941,8073,37951),(9453,69,38709,115991),(7383,126063,42021,118681),(18762,67024,22302,234861),(8614,35754,3599,110971),(10030,33984,20532,133401),(5782,59,18054,72021),(5782,5782,17759,70841),(5959,19706,22774,79691),(13806,73042,58233,205321),(12626,67791,55578,197061),(5487,59,17169,68491),(5900,38527,25134,83831),(4307,38822,19411,69031),(1711,59,16284,32511),(5390,19355,7399,82861),(3381,12054,7105,53471),(4704,17983,6811,77001),(3332,9359,27979,55911),(8575,40719,15386,135771),(7840,39494,16562,131861),(1911,49,9849,29431),(5733,5733,28959,86761),(5684,33173,55909,112731),(1421,11221,11221,29401),(5243,49,27979,83831),(4704,59143,54439,109311),(2262,11154,39,44501),(2067,10764,39,42951),(1872,10374,39,41401),(3393,22269,3393,66721),(3003,21489,3003,64391),(1131,39,11544,23031),(1131,1131,11349,22641),(741,12246,12246,23011),(117,39,1404,2761),(1653,15979,29,47881),(551,29,16849,16831),(551,551,16559,16541),(126,146,103,0),(201,452,201,0),(50,121,47,0),(25,113,31,0),(47,228,76,0),(11,58,23,0),(71,308,118,0),(33,132,44,0),(19,198,66,0),(16,181,63,0),(18180,18180,12060,108451),(33300,37800,19800,206011),(18000,18000,11880,106741),(12600,16650,8550,80551),(19350,33570,19350,134191),(14400,41040,16290,110881),(3060,16650,6300,25831),(5130,28350,11340,45901),(6120,30510,12060,54271),(450,90,2610,5131),(360,6660,3330,5941),(16200,21303,11178,114940),(6156,7371,6156,42931),(7776,12636,9963,59860),(2430,5589,4455,20899),(2430,11502,7938,24121),(7776,31104,15552,69985),(7290,30132,15066,68041),(2268,12636,6318,24787),(2106,15876,9234,23077),(1215,9963,4617,13609),(2106,19764,9882,27541),(5616,7128,4968,45577),(1584,1800,2160,12385),(4680,6768,1872,38377),(8712,14904,6048,73945),(2160,9720,5832,22681),(1224,6552,2952,13537),(5760,19944,12888,58681),(1800,9000,5400,21601),(2088,11520,4608,20953),(3816,22320,8928,40825),(864,5976,2160,10225),(1224,72,4176,12376),(1008,13176,4104,12169),(792,13176,4392,12385),(1,3,3,11),(945,4158,3276,11215),(1764,7434,6237,21421),(63,1827,756,2206),(630,3843,2520,7480),(1197,8694,4347,14995),(1071,8442,4221,14743),(63,63,504,937),(63,1701,693,1324),(918,3186,1620,11008),(540,1836,2052,6949),(1620,5994,3942,20890),(378,1512,1188,5185),(810,54,3348,9910),(810,810,3294,9748),(756,3888,4266,10612),(648,3294,3294,9235),(594,3834,3834,9721),(378,54,1620,4735),(216,2268,2376,3979),(324,3888,2268,5725),(54,54,3024,3016),(360,1350,45,5257),(675,2565,45,10126),(315,1260,45,4915),(45,225,45,784),(180,945,540,2728),(45,315,495,847),(450,2475,450,7336),(90,45,720,1369),(180,360,1395,2719),(135,1485,1485,2701),(225,2880,2880,5311),(315,45,2610,5158),(45,1440,720,1216),(324,2052,36,6076),(144,1008,36,2953),(108,36,2160,2134),(36,108,756,730),(144,2124,4248,4105),(36,36,1044,1027),(1286,1581,1002,0),(157,242,142,0),(233,981,327,0),(221,957,319,0),(209,933,311,0),(197,909,303,0),(199,663,221,0),(421,1515,505,0),(185,1641,547,0),(161,1593,531,0),(137,1545,515,0),(110019,125853,73346,598417),(69433,106379,58877,407681),(76986,178451,87633,505233),(36400,180817,59969,258441),(33852,175721,58513,253345),(31304,168441,52507,243881),(31304,140595,49777,238785),(1547,91,7007,13913),(3913,51961,27937,48049),(3185,44681,21385,41497),(143009,197457,134543,899721),(17181,32702,22161,118857),(12865,41002,16434,98273),(5146,33947,11703,40569),(3652,26975,24983,43825),(7304,52207,32785,77689),(6474,50547,31623,75697),(913,83,37267,37257),(83,14857,14691,14609),(1,1,0,7),(21375,26325,1350,142201),(12975,14325,12975,85201),(28125,39375,28125,195601),(21525,111825,40425,180601),(20025,91275,35175,169201),(18525,105825,38625,174601),(17025,102825,37725,171601),(10875,117675,39225,106801),(9075,114075,38025,105001),(7275,110475,36825,103201),(24388,25594,67,176881),(11055,14003,737,82545),(16817,26532,13266,132393),(3417,16281,19899,38593),(1943,11993,16281,26265),(9179,34505,32763,94337),(2881,15209,17889,36985),(6700,19363,23517,62753),(469,7303,5293,8041),(335,3149,1675,4289),(2747,19095,10921,32697),(2881,67,15343,30601),(469,11993,7169,9649),(1809,32361,15879,30553),(9027,59,29323,87817),(3009,9027,9971,29761),(10148,36403,55755,112361),(7611,29913,29913,82129),(7139,35931,35931,86377),(6667,34987,34987,84961),(8555,59,27907,83577),(3068,26491,18467,37321),(7080,64015,32509,87793),(7552,72039,41713,106201),(1121,59,26491,26473),(649,28969,28969,28321),(6579,24123,6579,72241),(6171,23307,6171,69801),(5763,22491,5763,67361),(5355,21675,5355,64921),(2193,51,12495,24905),(2193,2193,12291,24497),(1785,14229,14229,24889),(1581,13821,13821,24481),(1377,13413,13413,24073),(1989,51,11883,23689),(1581,26061,13821,24481),(1173,25245,13209,24073),(1505,6579,43,19633),(4171,18963,43,56793),(3827,18275,43,54737),(301,43,4171,4137),(1505,1505,20339,20305),(1161,11309,21457,20297),(989,10965,20941,19953),(387,43,6579,6553),(817,20769,20769,19953),(367,495,474,0),(297,495,297,0),(461,1770,590,0),(220,705,213,0),(419,1686,562,0),(199,822,274,0),(439,1314,438,0),(241,689,241,0),(199,1494,498,0),(178,1342,477,0),(157,1410,470,0),(8,195,99,0),(43516,53084,37076,210589),(58144,225860,90344,348405),(54924,219420,87768,340033),(51704,209116,75624,323933),(48484,206540,82616,323289),(48300,170568,69092,305257),(5244,92,18768,37423),(2300,29808,11224,20609),(3956,43240,21620,39285),(1656,26680,15548,24473),(122060,146540,121210,639031),(73185,187170,93585,460531),(22440,127670,36380,141667),(12410,71570,28900,88061),(21420,136000,57290,166601),(7905,47090,29835,69021),(21930,147900,73950,199921),(1870,85,34000,33979),(255,10200,9350,8926),(680,37825,38165,37486),(85,37570,37570,37486),(87438,97734,57018,475567),(3900,5772,3666,22933),(59904,131976,79092,394759),(24414,94380,37752,164347),(46098,163020,65208,310675),(21684,82134,35022,153427),(40638,172380,68952,304123),(18954,73320,29328,140323),(12792,111618,37206,98827),(1014,26442,8814,15289),(9516,105066,35022,95551),(7878,101790,33930,93913),(27406,37062,14342,170969),(25205,30246,15123,151089),(15691,76822,38411,122263),(14697,63048,36423,116299),(13703,72846,36423,118287),(12709,70858,35429,116299),(3550,71,14484,28869),(3053,36423,16685,30318),(284,7526,3337,4971),(2059,34435,16188,30318),(1280,1536,64,8513),(15104,20800,20992,103937),(5952,36480,26496,53341),(3840,24960,19776,37633),(8960,60672,44480,92289),(2880,20544,13696,31361),(1856,64,25600,25572),(128,6336,6336,4929),(960,26048,25280,25089),(6954,20805,6954,62294),(6555,20007,6555,59907),(2850,57,12426,24753),(285,5700,1653,3207),(2451,14820,14820,24739),(4503,28842,28842,48679),(228,3021,4047,3991),(285,3534,6498,5587),(5301,57,23598,47104),(4503,51984,25992,47482),(741,15276,7638,11572),(2907,44460,22230,43492),(6450,20350,50,60922),(3050,9850,50,29429),(5750,18950,50,56736),(1350,4600,50,13693),(5050,17550,50,52550),(2150,50,21400,21358),(2150,2150,21050,21008),(1200,9150,18300,14701),(650,6350,12700,9451),(2900,21050,42100,39201),(900,50,10200,10165),(1450,22100,22100,20651),(550,10700,10700,10151),(127,326,102,0),(71,447,149,0),(65,435,145,0),(59,423,141,0),(53,411,137,0),(47,399,133,0),(16833,16833,8184,66217),(21018,20832,13671,82399),(24552,24552,15903,95977),(14880,15252,9579,58219),(5487,6045,3627,21577),(93,4371,3069,2605),(1581,14043,7812,12463),(1395,10881,5487,10417),(1209,13299,7254,12091),(26709,34017,22707,116755),(3915,18009,7656,22099),(5133,23838,10962,30451),(4785,21315,11571,29755),(4437,18705,9222,27145),(4089,19923,10788,28015),(957,87,10179,10147),(783,10875,10179,10093),(609,11919,11919,11311),(435,11571,11571,11137),(261,10179,10005,9919),(9639,11907,8586,44713),(25677,42687,25677,127981),(2511,10368,3645,15715),(7128,30051,9882,45847),(8586,25191,9963,49249),(4941,34749,11583,29809),(4455,33777,11259,29323),(3969,31833,9477,27865),(3483,31833,10611,28351),(2997,30861,10287,27865),(10350,12825,6900,50401),(2925,9900,5925,17851),(2775,11850,5925,18151),(2625,8550,4275,16051),(2475,9000,5325,16351),(1425,75,4500,8887),(1275,10875,6075,9601),(225,3375,1500,2251),(975,10275,5625,9301),(825,9975,5400,9151),(13041,15387,11730,68311),(1,3,3,8),(4968,20493,16491,33007),(4830,24150,13524,32845),(4485,23253,12144,31741),(4140,22770,12834,31465),(3795,21942,11868,30499),(897,69,8073,8035),(759,9315,9315,8557),(69,2415,2415,1795),(483,8763,8763,8281),(1197,63,4032,7951),(1197,1197,3969,7825),(1071,5040,5040,7939),(1008,4851,4347,7687),(189,2016,2016,2143),(882,4599,4158,7435),(819,4536,4536,7435),(189,63,693,1279),(504,5166,3087,4159),(63,1449,1386,1009),(126,1638,945,1387),(315,4221,2583,3907),(969,57,7125,7075),(969,969,7011,6961),(855,4332,7809,6955),(57,1254,1710,913),(741,4104,7467,6727),(171,1767,2850,2167),(855,57,6783,6739),(741,7581,7581,6841),(57,1653,1653,1027),(227,1182,394,0),(212,1031,379,0),(197,1122,374,0),(182,971,354,0),(167,1062,354,0),(6016,44932,22466,32901),(5546,35156,17578,29611),(188,9964,8366,6581),(3916,89,26344,26301),(1157,13706,11392,10236),(3026,30438,31951,28926),(16968,95508,31836,78541),(15708,92988,30996,77281),(14448,90468,30156,76021),(13188,87948,29316,74761),(4661,34207,14773,24886),(2133,16906,7742,12641),(3871,32627,14378,24886),(3626,74,21904,21856),(3256,26566,26566,23311),(2886,25826,25826,22941),(7797,50232,25116,42436),(7107,48852,24426,41746),(6417,41124,20562,38986),(3776,64,20224,20166),(3776,3776,19904,19846),(6912,22976,45952,39041),(6592,22336,44672,38081),(6272,21696,43392,37121),(576,64,3264,3211),(3136,22656,22656,19521),(704,6528,6528,5121),(241,1017,339,0),(229,993,331,0),(31,393,131,0),(205,945,315,0),(193,921,307,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xb0340f000000000000000000000300e0401200000000000000002c0d03c1104c1500000000000000b0340f044130541700000000000300e04012050160601a0000002c0d03c1104c1505c1906c1d0000b0340f04413054170641b0741f0300e04012050160601a0701e08022,0x0,0⟩,
  ⟨[3],0x18,0x0,0⟩,
  ⟨[4],0x18080280c0381004814058190701f,0xa78a77a76a75a74000001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x30140700000000000000000000010060200a00000000000000000c0501c090300f000000000000004018080280d040120000000000014070240b0381104c160000000c060200a0300f0481405c19000040200a0300e04013054180681c0180a0300e04012050160641b0741f,0xa73a72a71a70a6fa6ea6da6c02002002002000e00e00ea6ba6aa6908006c06c06c06c08008002b02b02b02b02b00b00b00b02002002002002002000b00b00e00ea68a67a6606c04904904905505a05a05a05a05a05505502b02b02b02b02b05500b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00ea65a64a6309e04904904904905505505a05a05a05a05a05505505501202b02b02b02b02b00b00b00b00b01201200b00b00b00b00b00b00b00b00b00b00b01201201200b00b00b00b00b00b00b00b00b00b00b00b00b01201201200b00b00b00b00b00b00b00b00b00b00b00b00b00b00ba62a61a60a5f05504904904904904905500b02b02b02b02b02b02b00b00b00b01201201201207f07f07f00b00b00b00b01201201201201200b00b00b00b00b00b00b00b00b01201201201201201200b00b00b00b00b00b00b00b00b00b00b01201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b01201201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b00b00ba5ea5da5c04904904904909e01202b02b02b02b02b02b01200b01201201201201201201200b00b00b01201201201201201201200b00b00b00b00b01201201201201201201201200b00b00b00b00b00b00b01201201201201201201201201200b00b00b00b00b00b00b00b00b01201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b01201201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b01201201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b00b00ba5ba5aa5909e05205205205205205205501205205205205205205205201201201201201201201201201201201201201201200b01201201201201201201201201201201200b00b00b01201201201201201201201201201201200b00b00b00b00b01201201201201201201201201201201201200b00b00b00b00b00b00b01201201201201201201201201201201201200b00b00b00b00b00b00b00b00b01201201201201201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b01201201201201201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b01201201201201201201201201201201201201200b00b00b00b00b00b00b00b00b00b00b00b00b00b00ba58a57a56a55a54002001001001001001001001001000000001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x30180900000000000000000000014070280c000000000000000010060240b0381000000000000000501c0a0340f044130000000000018090300e0401205016000000140702c0d03c1104c1505c19000050200a0380f04814058180681b0180a0300f04413054170641b0741f,0xa53a52a51a50a4fa4ea4da4ca4b03703703703703703700c00c00ca4aa49a48a47a46a45a44a43a42a41a40a3f03703703703706306306300c00c00c01d01d01d01d01d01d01d01d00c00c00c00ca3ea3da3ca3ba3aa39a38a37a3604da3507307307307307304d04d04d01d01d01d01d01d01d01d01d00e00e00ca3401d01d01d01d01d01d01d01d04800e00c00c00c00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00ca33a32a31a30a2fa2ea2da2ca2b057046048046046046046046046046048048048a2a02002002002002002002002004800e00e00e00b00b00b00b02002002002002002000e00e00e00e00e00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00c00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00ca29a28a27a26a25048a24a23a22057057057057048048a21046046046046046046046046048048048a2002002002002002002002002002000e00e00e00e00b00b00b00b00b00b00b00b09d09d09d00e00e00e00e00e00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00ca1fa1ea1da1ca1ba1aa19a18a17a1606c04802b02b02b02b02b02b02b02b02b00b00ba1502002002002002002002002002000b00b00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00ea14a13a12a1108005705705705705705704600b02b02b02b02b02b02b02b04800b00ba1002b02b02b02b02b02b02b02b02b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00ba0f00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00ea0e00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00ea0d00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00ea0c00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e07f00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00b00b00b00b00b00b00b00b00b00b00b00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00ea0ba0aa09a08a07002a06026026026026026026026002000001001001001001001001001001000000000000000000001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x30140800000000000000000000010060240b00000000000000000c0501c0a0340f0000000000000040180802c0e040120000000000014070280d03c1104c1500000010060240c03c1104c1505c190000401c0a0340f04413054170641b014090300e04012050160601a0701e,0xa05a04a03a02a01a009ff9fe9fd9fc9fb9fa9f90050050059f89f79f69f59f49f39f29f19f09ef9ee9ed04404404404400900900503d03d03d03d03d0440440090050050059ec9eb9ea9e99e89e79e603806b06b06b06b06b0380380320320320320320320320090090099e501a01a01a01a01a01a01a01a0090090090099e401a01a01a01a01a01a01a01a0090090090090090099e39e29e19e09df9de9dd9dc03802903703703703703703202902901d01d01d01d01d01d01d03600c00c00c9db9da01a01a01a01a01a01a01a03600c00c00900900e00e09c01a01a01a01a01a01a01a00c00c00900900900900e00e00c00c00c00c00c00c00c00c00c00c0090090090090090099d99d89d79d60389d59d49d39d29d10360369d00370370370370370370360360369cf01d01d01d01d01d01d01d01d03600c00c00c9ce01d01d01d01d01d01d01d01d01d00c00c00c00c00c00e00e00e00e00e00e00e09c09c01d01d00c00c00c00c00c00c00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00900e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c0090090099cd9cc9cb9ca9c99c89c79c69c50369c406306306306306304d03600e02002002002002002002002002000e00e00e00b9c301d01d01d01d01d01d01d01d01d00e00e00c00c00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00b00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00c9c29c19c09bf9be9bd9bc9bb9ba04d03602002002002002002002004800e00e9b902002002002002002002002004800e00e00e00b00b00b00b02002002002002002000e00e00e00e00e00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00b00b00b00b00e00e00e00e00e00e00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c9b89b79b69b50029b49b39b29b19b09af0260020009ae0010010010010010010010010020000009ad001001001001001001001001001000000000000000000000000000000000000001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x2010060000000000000000000000c0501c0a000000000000000008040180802c0d000000000000003014070240c038100000000000010060200b038100481400000008050200b03410048140581800003018090300e04012050160601a0100802c0d03c1104c1505c1906c1d,0x9ac9ab9aa9a99a89a79a69a59a40080080089a39a29a19a099f99e99d99c99b99a99999800400700703a03a03a03a03a03a00700700700799799699599499399299199098f98e98d98c04e04e04e03d03d00500500402502502502502502502500500400400401401401401401401401400500400400400400498b98a98998898798698502298498398298102202202203d03d03d03d03d02a00500500598001601601601601601601600500500500597f01601601601601601601600500500500500500597e01601601601601601601601600500500500500500500597d97c97b02297a97997897703202904404404404404402902902901a01a01a01a01a01a01a02900900900997601a01a01a01a01a01a01a01a02900900900900997597401601601601601601601601600900900900900900500c00c00c00c00c00c97301601601601600900900900900500500500c00c00c00c00c00c00900900900900900900900900900500500500500597297197096f96e96d02996c03703703703703702902996b03203203203203203203202902902996a01a01a01a01a01a01a01a01a00c00c00c00900e00e00e01a01a01a01a01a01a01a01a00c00c00900900900e00e00e00c00c00c00c00c00c00c00c00c00c00900900900900900e00e00e00c00c00c00c00c00c00c00c00c00c00900900900900900900900e00e00e00c00c00c00c00c00c00c00c00c00c00900900900900900900900900900e00e00e00c00c00c00c00c00c00c00c00c00c00900900900900900900900900900900596996896796696596496303803696203703703703703705f03600c96101d01d01d01d01d01d01d03600c00c00c96001d01d01d01d01d01d01d01d03600c00c00c00c00e00e00e00e00e00e00e01d01d01d00c00c00c00c00c00c00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00900900e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00900900900900e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00900900900900900900e00e00e00e00e00e00e00c00c00c00c00c00c00c00c00c00c00c00900900900900900900900995f95e95d00395c95b95a959958957002000001001001001001001001001002000000956001001001001001001001001000000000000955001001001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x100c0500000000000000000000008040180800000000000000000403014070240b000000000000002010060200a0300e000000000000c0501c090300e044130000000004018090300f0441305417000020140802c0d0401204c1505c1900c070280c03c1104c1505c1906c1d,0x95495395295195094f01101101194e94d94c94b94a94994894794600a00a00a94594494394200a00a00d00d94194093f93e93d93c93b93a93993893793693500700700804c04c04c04c04c00700800800801b01b01b01b01b00700800800800800893493393293193002492f92e92d92c02402403a03a04e04e02400400400403a03a03a03a03a03000400400400701801801801801801800400400400700700701801801801801801801800400400700700700700792b92a92992892792601e02892592492392202502802804e04e04e03d03d02300500500592101401401401401401402300500500500492001401401401401401401400500500500400400491f91e01401401401401401401401400500500400400400400400900900900901401401401401401401400500400400400400400400491d91c91b01e91a91991891702302391603d03d03d04404402302302391501601601601601601601602300900900591491301601601601601601601601600900900500500500c00c00c01601601601601601601601600900500500500500500c00c00c00900900900900900900900900900500500500500500500500c00c00c00900900900900900900900900900500500500500500500500500500c00c00c00900900900900900900900900900500500500500500500500500500400491291191090f90e06b02990d04404404404403202902990c03203203203203203203202902902990b01a01a01a01a01a01a01a02900900900900990a90901a01a01a01a01a01a01a01a02900900900900900990800c00c00c00c00c00c00c00c01a01a00900900900900900900900c00c00c00c00c00c00c00c00900900900900900900900900900900500c00c00c00c00c00c00c00c00900900900900900900900900900900500500500c00c00c00c00c00c00c00c00900900900900900900900900900900500500500500500c00c00c00c00c00c00c00c0090090090090090090090090090090050050050050050050059079060039059049039029010060029008ff0260260260260260020000000010010010010010010010010020000000008fe001001001001001001001001001000000000000000000000000000001001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x80400000000000000000000004030140700000000000000000002010060200a00000000000000100c0501c0902c0d000000000000804018080280c03c1100000000030140802c0d040120501600001010070240c03c1104c1505c19008060240b0381004814058180681c,0x8fd8fc8fb02c02c02e8fa8f98f88f78f68f50110110138f48f38f20110130130138f18f08ef8ee8ed8ec8eb8ea8e900a00d00d8e88e78e60fc00d00d00d00d04704704704700d00d00d00d00d0108e58e48e38e28e18e08df8de8dd8dc8db8da04c00800800803e03e03e04c04200800800800803e03e03e03e03e00800800800800800a01501501501501501500800800800800a00a00a8d98d88d78d609b0398d58d48d303903903903a03a03a03a03000400400704c03a03a03a03a0180040070070070180180180180180180040070070070070078d20180180180180180180180070070070070070070078d101b01b01b01b01b01b01b01b0070070070070070070080088d08cf0248ce8cd8cc0250288cb04e04e04e03d0280280280160160160160160160160280050050058ca0140140140140140140140280050050040048c98c80140140140140140140140140050050040040040040090090090090140140140140140140140050040040040040040040090090090090050050050050050050050050040040040040040040040070090090090090050050050050050050050050040040040040040040040070070078c78c68c58c40238c38c28c104401e0230238c003d03d03d03d02a0230230238bf0160160160160160160160090090050058be8bd01601601601601601601602300900500500500500c00c01601601601601601601601600900500500500500500500c00c00900900900900900900900900900500500500500500500500500c00c00900900900900900900900900900500500500500500500500500500400c00c00900900900900900900900900900500500500500500500500500500400400400c00c0090090090090090090090090090050050050050050050050050050040040040040048bc0038bb8ba8b98b80060028b70260260260260260020020000010010010010010010010020000000008b60010010010010010010010010020000000000008b5001001001001001001001001001000000000000000000000000000000000000000000001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x4030000000000000000000000002010060000000000000000000100c0501c0900000000000000000804018080280c000000000000403014070240b0340f0000000002010060240c0381104c150000000c060200b038100481405818004050200a0340f04814058180681c,0x8b404b04b0618b38b28b102c02c02c8b08af02c02c02e02e8ae8ad8ac8ab8aa8a90110110138a88a78a60110130130138a58a48a30110130130130130178a28a18a089f89e89d89c89b89a00a00d00d89989889705d00d00d00d00d06204704704700d00d00d00d00d01006206206206204700d00d00d00d01001001089689589404289389204204204289189088f04200800800803e03e03e03e04300800800800805d03e03e03e03e00800800800800800a01501501501501501500800800800800a00a00a01501501501501501501500800800800a00a00a00a00a88e03988d88c03902f88b88a09b03002f02f88903a03a03a03a02f00400400788801801801801801801802f00400700700788701801801801801801801800400700700700700788688501801801801801801801801800700700700700700700700500500501b01b01b01b01b01b01b01b00700700700700700700800800500500500400400400400400400401b00700700700700700700800800800888488302888288188003d02802887f04e04e04e02502802802887e01401401401401401402800500500487d87c01401401401401401401400500500400400487b87a01401401401401401401402800500400400400400400900900901401401401401401401400500400400400400400400400900900900500500500500500500500500400400400400400400400400700900900900500500500500500500500500400400400400400400400400700700700900900900500500500500500500500500400400400400400400400400700700700700787987887787600300287587487387287100600200087002602602602602600200000000286f00100100100100100100100200000000000086e001001001001001001001001000000000000000000000000001001001001001001001001001000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x2000000000000000000000000100c0500000000000000000000008040180800000000000000000403014070240b000000000000002010060200a0300e000000000100c050200a0300f04814000000080501c0a0300f04413054170040401c090300f04413054170641b,0x86d86c86b05605606986a05606906905186986886701f02702786686502702702702c86486302702702702c02c02c86286186085f85e85d01001101185c85b85a01101101101185985805401101101101101301306a05c05c05c0110110110130130130138570688560fc06806885585406800a00a00a85305d05d03f00a00a00a00d04704704704700a00a00a00d00d00d01c01c01c01c01c00a00a00d00d00d00d00d02102102102102102100a00d00d00d00d00d01001085285104202d85084f03502d02d84e04c04c04c03500700700884d03e03e04c04202d00700800800801b01b01b01b01b01b00700800800800800884c84b01501501501501501500800800800800800800a84a84984801501501501501501501500800800800800800a00a00a00400400401501501501501501501500800800800800800a00a00a00a00a84703984684509b02f02f84403a03a03902f02f02f01401401401401401402f00400400484301801801801801801802f00400400400784284101801801801801801801800400400400700700784083f01801801801801801801802f00400400700700700700700500500500500501801801801801800400400700700700700700700700500500500500500400400400400400400400700700700700700700700800800500500500500500400400400400400400400700700700700700700700800800800883e83d83c00300283b83a839838006002002837026026026026006002002002001001001001001001001002000000000000836835001001001001001001001002000000000000000834833001001001001001001001001000000000000000000000000000000000000001001001001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x100000000000000000000000000080400000000000000000000004030140700000000000000000002010060200a00000000000000100c0501c0902c0d0000000000008040180802c0d0401200000004040180902c0e0401305416000030180902c0e04013054170641b,0x83209807209807207207183104503c03c83003c03c03b03b82f03c03c03b03b03b04f82e82d82c01701701782b82a01701701701f82982801701701701f01f01f82782682501701701f01f01f02702782482382282182081f00d01001081e81d06701001001001005405406201001001001001001105405405405401001001001001101101105c05c05c05405401001001001101101101101304104181c04104104103e03e03f00800800a05d05d05d03f00800a00a00a01501501501501500800a00a00a00a00a81b01c01c01c01c01c00a00a00a00a00a00d00d81a81901c01c01c01c01c01c00a00a00a00a00d00d00d00d81881701c01c01c01c01c01c00a00a00a00a00d00d00d00d00d00d04281681503502d81403a03a02d02d02d81381204c04c03502d00700700701801801801801801802d00700700700781181001b01b01b01b01b01b00700700700700800880f80e01b01b01b01b01b01b02f00700700700800800800880d80c80b01b01b01b01b01b01b01b02f00700700800800800800800807000400400400400400409701501501500700700800800800800800800800a00400400400400400400700700700700700700800800800800800800800a00a00a80a0f9002809808807003002002806805026026026006002002002001001001001001001002002000000000804001001001001001001001002000000000000000803001001001001001001001001002000000000000000000000802801001001001001001001001001000000000000000000000000000000000000000000000000000001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x30000000000000000000000002010060000000000000000000100c0501c0900000000000000000804018080280c000000000000403014070240b038110000000403014080280c03c1105016000030140802c0d03c12050160601a,0x8000fb0fb05104b05104b04b06105104b04b0610617ff7fe02702c02c7fd02c02c02c02e7fc02c02c02c02e02e02e7fb7fa02c02c02e02e02e0450457f97f87f70110110117f67f50110110130137f47f301101101301301301306a06a06a01101301301301301701707e07e07e06a0130130130130170170170170500500500507f205000a00d00d04704705b00d00d00d00d06204704700d00d00d00d00d01002102102102100d00d00d00d0100100107f102102102102102100d00d00d0100100100100107f07ef03403403403403400d00d00d0100100100100100100117ee7ed0410317ec04c02d0310317eb7ea03e04102d00800800801b01b01b01b01b02d0080080080087e901501501501501500800800800800800a7e87e701501501501501501500800800800800a00a00a7e67e501501501501501501502d00800800800a00a00a00a00a0040977e47e301c01c01c01c01c01c00800800800a00a00a00a00a00a00d00400700700700700700701c01c01c01c00800800a00a00a00a00a00a00d00d00d7e27e10027e07df0030020027de0260260260060020020027dd7dc7db0260260260010020000000007da0010010010010010010020000000000000007d90010010010010010010010020000000000000000007d87d700100100100100100100100100000000000000000000000000000000000000100100100100100100100000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0xc0500000000000000000000008040180800000000000000000403014070240b000000000000002010060200a0300e0000000002010070240b0381004c1500002014070280c03c11050160601a,0x720710710720710717d67d503c03c03c03c03b03b03c03c03b03b04f04f7d403c03b03b04f04f04f0567d30170170177d201701701f01f7d101701701f01f01f01f7d07cf01701f01f01f01f02702707d07d07d01f01f01f01f02702702702c06706706700d01001006206001001001001005405401001001001001101105c0540670100100100110110110110400400400400100100110110110110110130400400400400100100110110110110110130130137ce0317cd03f0310337cc7cb03e03100800800a7ca7c905d03f03100800a00a00a01501501501501500800a00a00a00a00a7c87c701c01c01c01c01c00a00a00a00a00a00d00d7c67c501c01c01c01c01c01c00a00a00a00a00d00d00d00d7c47c37c201c01c01c01c01c01c00a00a00a00a00d00d00d00d00d00d0070077c17c002102102102102102100a00a00a00d00d00d00d00d00d0100107bf0027be7bd0030020027bc7bb7ba0060020020027b97b80260260260010020000000000010010010010010010010020000000000007b77b60010010010010010010020000000000000000007b57b40010010010010010010010020000000000000000000000007b37b200100100100100100100100100000000000000000000000000000000000000000000000000f00f001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x100000000000000000000000010140700000000000000000001010060200a00000000000000100c0501c0902c0d000000000100c060200a0300f0441400002010060240b0381004c1505c19,0x7b105106905105104b04b06905105104b04b06106102702702702c02c02702702c02c02c02e7b002702c02c02c02e02e02e7af7ae02c02c02c02e02e02e02e0450fa0110110110fa01101101101305c01101101101301301306a06a01101101301301301301307c07c07c01101301301301301301701705305305301101301301301301301701701701703303f0330337ad05d05b00a00a00a7ac7ab05003300a00a00d00d01c01c01c01c00a00a00d00d00d00d7aa02102102102100a00d00d00d00d00d0107a97a802102102102102100d00d00d00d00d0100100107a77a602102102102102100d00d00d00d00d0100100100100107a57a47a37a203403403403403400d00d00d00d0100100100100100110117a10027a00f900200279f79e00300200200279d79c02602600600200000000000100100100100100100200000000000079b00100100100100100100200000000000000000079a79900100100100100100100200000000000000000000079879779600100100100100100100100200000000000000000000000000000000000f00f00100100100100100100000000000000000000000000000000000000000000000000000000000000f001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x806000000000000000000000080501c0900000000000000000804018080280c000000000100c0501c0902c0d040120000100c050200a0340f0481405819,0x9a09979509a09a09909909804504502e04504503c03c02e04504503c03c03c03b79404504503c03c03c03b03b03b01301301301301701701301301701701701707e01301701701701701f01f0f80f801701701701701f01f01f01f0f70f701701701701701f01f01f01f02702779379279106779005b00d00d00d78f78e06000d00d00d01078d78c06000d00d00d01001001002102102102100d00d01001001001001078b03403403403400d01001001001001001101178a78903403403403400d01001001001001001101101101178878778604004004004001001001001001001101101101101101378578400200278300300200200278202602600600200000000078178002602600100200000000000077f00100100100100100100000000000000000077e00100100100100100100200000000000000000000077d77c77b00100100100100100100200000000000000000000000000f00f77a00100100100100100100100000000000000000000000000000000000000000000000000f001001001001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x300000000000000000000000030140800000000000000000003014070240b000000000000804018080280c03c1100000008040200a0300e0441305418,0xf60f677904f04f05604f04f05605605603b04f04f05605605606906901f01f01f01f01f01f01f02701f01f01f01f02702702707d01f01f01f02702702702c02c77801f01f01f02702702702c02c02c02c77777606001001001077509501001001001077477301001001001001101103403403401001001001101101101177204004004001001001101101101101301377177004004004001001001101101101101301301301376f76e76d05305305301001101101101101301301301301301700200200300200200276c76b02600600200000000076a76902602600100200000000000000100100100100100100000000000000000076800100100100100100200000000000000000000076776600100100100100100100200000000000000000000000076576476300100100100100100100000000000000000000000000000000000000f001001001001001001001000000000000000000000000000000000000000000000000000000000001001001001000000000000000000000000000000000000,0⟩,
  ⟨[19],0x100600000000000000000000010060200a000000000000003014070240b0340f000000080401c0902c0e0401205818,0x5105104b04b05105104b04b06106102702702c02c02702702c02c02c02e02702702c02c02c02e02e02e02702702c02c02c02e02e02e04504501001001109501001101101176201001101101101101376107c01101101101101301301376005305301101101101301301301301775f05305301101101101301301301301701701775e75d09609601101101301301301301701701701701f00600202600200200275c02600300200000000075b75a02600600200000000000000100100100100100000000000000000075900100100100100100100000000000000000000075875700100100100100100200000000000000000000000075675500100100100100100100000000000000000000000000000000000f754753001001001001001001001000000000000000000000000000000000000000000000000000001001001001001001000000000000000000000000000000000000,0⟩,
  ⟨[20],0x3018080280c0381004814,0x200200275200300200000000075102600600200000000000000100100100100000000000000000000100100100100100000000000000000000000100100100100100200000000000000000000000075000100100100100100000000000000000000000000000074f00100100100100100100000000000000000000000000000000074e001001001001001001001000000000000000000000000000000000000,0⟩,
  ⟨[21],0x3014070240b0340f04413,0x600200202600200000000074d00600200000000000074c02600100000000000000000000100100100100000000000000000000000100100100100100000000000000000000000000100100100100100000000000000000000000000000074b00100100100100100000000000000000000000000000000074a001001001001001001000000000000000000000000000000000000,0⟩,
  ⟨[22],0x14070240b0340f04413,0x749002000000000748006002000000000000747746001000000000000000000001001001001000000000000000000000001001001001001000000000000000000000000745001001001001000000000000000000000000000000744001001001001001000000000000000000000000000000000743742001001001001001000000000000000000000000000000000000,0⟩,
  ⟨[23],0x10060200a0300e04012,0x600000000074100200000000000074000600000000000000000000100100100000000000000000000000100100100100000000000000000000000000100100100100000000000000000000000000000073f00100100100100000000000000000000000000000000073e001001001001001000000000000000000000000000000000000,0⟩,
  ⟨[24],0x60200a0300e04012,0x73d00200000000000073c00600000000000000000073b73a001000000000000000000000001001001001000000000000000000000000739001001001000000000000000000000000000000738001001001001000000000000000000000000000000000737736001001001001000000000000000000000000000000000000,0⟩,
  ⟨[25],0xe,0x1001000000000000000000000000000000000000,0⟩,
  ⟨[26],0xe,0x1001000000000000000000000000000000000000,0⟩,
  ⟨[27],0xe,0x1001000000000000000000000000000000000000,0⟩,
  ⟨[28],0xd,0x1000000000000000000000000000000000000,0⟩,
  ⟨[29],0xd,0x1000000000000000000000000000000000000,0⟩,
  ⟨[30],0xd,0x1000000000000000000000000000000000000,0⟩,
  ⟨[31],0xc,0x0,0⟩,
  ⟨[32],0xc,0x0,0⟩,
  ⟨[33],0xc,0x0,0⟩]
def gateData2 : Array RowGate := #[
  ⟨[10,10],0x40300000000000000000000008040180800000000000000000c0501c0a0300f00000000000080501c0a0300e04413000000080401c0a0300e0401305417,0x700700700700500500500500500400500500500400400400500500500400400400400402200900902200900900900902200900900900900500502202a02a00900900900500500500502202a00900900900900500500500500500573501601600900900900900500500500500500500500500c00c03200c00c00c00903203200c00c00900900973403203200c00c00900900900900973302a00c00c00c00900900900900900900973203600c00c00c00900900900900900900900900973173000c00c00c00c00900900900900900900900900900500572f00c00c00c00c00c00900900900900900900900900900500500500500200000600000000000600600100000000000072e00600600100000000000000000072d00600600100000000000000000000000072c00600200000000000000000000000000000000072b002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,9],0x403000000000000000000000080401809000000000000000008050200a0300f000000000000c050200a0300e040120000000c0501c0a0300e0401305417,0xa00a00a00a03000703000700700703900700700700700772a01b00700700700700700800800500502500500500500472902500500500500400400472802502500500500400400400400472701401401400500400400400400400400472672501800500500500400400400400400400400700702a02302302a00900900900902a02a02a00900900900500502a02a02a01600900900500500500572472302500900900900500500500500500572201600900900900900500500500500500500500572100900900900900900500500500500500500500500400400900900900900900900500500500500500500500500400400400472000000000600600000000000600600100000000000071f00600600100000000000000000071e00600600000000000000000000000000071d00600000000000000000000000000000000000000200000000000000000000000000000000000000000000071c000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x2000000000000000000000000201407000000000000000004040180902c0e00000000000080401c0902c0d04012000000080401c0902c0d0401205016,0xa00a00700703000700700700771b00700700700700700800571a00500500571900500500500400471802500500500500400400400471702501400500500400400400400400471671501800500500500400400400400400400400771402302a00900900971302a00900900900900571202a02a00900900900500500502a02a02a00900900900500500500500571102500900900900900500500500500500500571070f00900900900900900500500500500500500500500470e70d00900900900900900500500500500500500500500400400400600000600000000000600600600000000000070c00600600000000000000000070b00600600000000000000000000000070a006000000000000000000000000000000000709002002000000000000000000000000000000000000000708000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,11],0x1000000000000000000000000100c0500000000000000000003014070280c000000000000003018080280c03c110000000403018080280d03c1205016,0xa00700700700700700700700700701e00500501e00500500500401e00500500500400400470701e00500500500400400400400401401400500500500400400400400400400402a00900970602a00900900900970502a00900900900900500570402a02a00900900900500500500570302a0090090090090050050050050050057020160290090090090090050050050050050050050057017000090090090090090050050050050050050050050040040020060000000060060000000000000060060060000000000000000030060060000000000000000000006ff0030060000000000000000000000000000006fe0020020000000000000000000000000000000000006fd6fc0000000000000000000000000000000000000000000000006fb0000000000000000000000000000000000000000000000000000000000bc000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,9],0x2000000000000000000000000201408000000000000000004040180902c0d00000000000080401c0902c0d03c12000000080401c090300e0401205417,0x1001000800804200800800a00a6fa01500800800a00a00a00a0040300040040040300040040040070076f90300040040040070070070076f80180180040040070070070070070076f701b01b01b0040070070070070070070080080250280250050050050250250050050050050050250250250050050050050050046f60250250230050050050050040040046f50140140050050050050050040040040040046f40140050050050050050050040040040040040040040096f30050050050050050050050040040040040040040040070070060000060000000000060060010000000000000060060060010000000000000006f20060060060010000000000000000000006f10060060060000000000000000000000000000006f06ef002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x1000000000000000000000000100c0600000000000000000003014080280d000000000000403018080280d03c110000000403018080280d03c1105016,0x1000800800800a6ee00800800a00a00a6ed0040046ec0040040040076eb0300040040040070070076ea0300040040040070070070070076e96e801b01b0040040070070070070070070086e70230050056e60250050050050056e50250050050050050050050250250250050050050050050040046e40250250140050050050050050040040040046e30140140050050050050050050040040040040040046e26e10050050050050050050050040040040040040040040070020060000000060060000000000000060060010000000000000000060060060000000000000000000006e00060060060000000000000000000000000006df006002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x80400000000000000000002010060240b000000000000002014070240c038100000000002014070280c03c1104c15,0x800800800800a00a0240040240040040040240040040040070076de02400400400400700700700701801800400400400700700700700700702300501e02300500500501e02500500500500500501e0250050050050050050050046dd01e0250250050050050050050040040046dc0140140050050050050050050040040040040046db0140050050050050050050050040040040040040040040020000060060000000000060060000000000000006da0060060060000000000000000006d90060060060000000000000000000000006d86d70060020000000000000000000000000000000006d6000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x4030000000000000000000000c050200a000000000000002010060200b0340f0000000001010060240b0381004815,0x800800800a0280040040240040040040076d502400400400400700700701801800400400400700700700700702a0236d402300500501e02300500500500501e0250050050050050050056d301e0250050050050050050050040046d20140140050050050050050050040040040046d10140050050050050050050050040040040040040040020060020000000060020000000000006d00060060000000000000000006cf0060060000000000000000000000006ce6cd0060020000000000000000000000000000006cc006002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,8],0x4030000000000000000000000403014070000000000000000080501c0902c0d00000000000080501c0902c0d04012000000080501c0902c0e0401205016,0x1301301301703303f00d00d06803300d00d00d02102100d00d00d0100100350070350350070070080350350070070080080086cb0430070070080080080080086ca04301500700800800800800800800a6c901501500700800800800800800800a00a00a02802f6c80300040040046c70140280040040040046c60140140040040040040040046c50300180280040040040040040070076c40180180180040040040040040070070070076c36c20050700040040040040040040070070070070070076c10050050040040040040040040040070070070070070070080080020006c00060000020026bf0060010000000000006be0010010020000000000000006bd0010010010000000000000000000006bc6bb0060000010010000000000000000000000006ba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x100000000000000000000000010100600000000000000000003014080280c000000000000804018080280c03c1100000008040180902c0d03c1205015,0x130336b903300d00d02102100d00d00d0100350070070350070070080086b80350070070080080080086b701b0070070080080080080080086b601501500700800800800800800800a00a0250286b50050040040300050040040040040300300040040040040040046b40300300040040040040040040076b30180180280040040040040040070070076b26b10050700040040040040040040070070070070076b00050050040040040040040040040070070070070070070080060006af0000000020060060000000000006ae0060060010000000000000006ad0060060010020000000000000000006ac0060060000010000000000000000000000006ab0060000000000000000000000000000000000000006aa0000000000000000000000000000000000000000000000000006a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x80400000000000000000002010070240c000000000000003014070280c038100000000403014070280c0381004c15,0x3f00d01c00d00d00d6a80076a70070070086a60350070070080080086a50350070070080080080080086a46a301500700700800800800800800800a0250050040240050040040040240050040040040040046a20300300040040040040040040046a10300300180040040040040040040070076a001800507000400400400400400400700700700769f00500500400400400400400400400700700700700700700200600000000600000000000000600600000000000000069e00600600000000000000000000069d00600600000000000000000000000000069c00600000000000000000000000000000000000000200000000000000000000000000000000000000000000069b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x20000000000000000000100c050200a000000000000002010060240b0340f0000000002014070240c0381004815,0xd00d03903900700703900700700800869a03900700700800800800801b01b007007008008008008008008025005025005004004024005004004004004699024005004004004004004004698024030004004004004004004004007697018005070004004004004004004007007007696005005004004004004004004004007007007007007002000006006000000000695006000000000000000003006006000000000000000000694003006006000000000000000000000000693003006000000000000000000000000000000000692002000000000000000000000000000000000000000000691000000000000000000000000000000000000000000000000000690000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x1000000000000000000000040401c0900000000000000100c050200a0300e0000000001010060200b0340f04814,0xd00702f00700700868f03900700700800800801b01b00700700800800800800802802500500402500500400400468e02400500400400400400468d02400500400400400400400400468c01800500400400400400400400400700768b00500500400400400400400400400700700700700200600200000000600600000000000000300600000000000000000068a003006000000000000000000000000689003006000000000000000000000000000000688002000000000000000000000000000000000000000687686000000000000000000000000000000000000000000000000685000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x2014080000000000000000040401c090300d000000000000c0501c0a0340f04414,0x700703900700700800868401b00700700800800800800502500500400468302500500400400400402402400500400400400400400468202403000500400400400400400400400768100500500400400400400400400400700700768000200000300200000000000600600000000000000000300300600000000000000000000067f00300300600000000000000000000000000067e00300200200000000000000000000000000000000067d0020000000000000000000000000000000000000000000000f467c000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,8],0x200000000000000000000000020100600000000000000000404018080280c000000000000804018080280c03c1100000008040180802c0d03c1205016,0x2702705001005001001101103401001101101101103104304300800a67b03f00800a00a00a67a03f00800a00a00a00a00a67903f00800a00a00a00a00a00d00d67801c01c00a00a00a00a00a00d00d00d00d03002f67700400400767601800400700700767501800400700700700700767403501b00700700700700700700867301b01b02f00700700700700700800800867267101b00409700700700700700700800800800800867066f00400400700700700700700700800800800800800800a00600200600200200200600100000000000066e00100100000000000000066d66c00100100000000000000000000066b66a001001001000000000000000000000000669668001000000000000000000000000000000000000000667000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0xc0500000000000000000002010070240b000000000000403014070240b038100000000403018080280c03c1104c16,0x66605001103401001101101104300804300800a00a66504100800a00a00a00a66403f00800a00a00a00a00a00d66301c00800a00a00a00a00a00d00d00d02f03000400403500400400700703500400400700700700766203500400700700700700700766101b01b00700700700700700700800866065f01b00402f00700700700700700800800800865e65d00400400700700700700700700800800800800800800200600200200600600000000000000600600600000000000000065c00600600100000000000000000065b00600600100000000000000000000000065a659001001000000000000000000000000000000000000658000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x4030000000000000000000000c060200a000000000000002010060240b038100000000002014070240c0381004815,0x5003401101165700800a65604300800a00a00a65504100800a00a00a00a00a65401c00800a00a00a00a00a00d00d03000403000400400703900400400700700765303500400400700700700700765203503500400700700700700700700865165001b01b00400700700700700700700800800864f64e01b00400400700700700700700700800800800800800200200600600000000000600600000000000000000600600600000000000000000064d64c00600600000000000000000000000064b64a006001000000000000000000000000000000649648000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x1000000000000000000000080401c0900000000000000100c060200a0300f0000000001010060240b0341004814,0x1164700864600800a00a64564400800a00a00a00a64301c00800a00a00a00a00a00d02f03000400464203000400400700764103900400400700700700764003900400400700700700700700763f01b01b00400700700700700700700800863e63d01b00400400700700700700700700800800800800200600200000000600600000000000063c00600600000000000000000063b00600600600000000000000000000063a003006006000000000000000000000000000639638001002000000000000000000000000000000000000637000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x30140800000000000000000804018090300e000000000000c050200a0300f04413,0x4200800a02d00800a00a00a01501500800a00a00a00a00a02f00403000400400703000400400700700763603900400400700700700700763563401b00400400700700700700700700863363201b00400400700700700700700700800800800600200000600200000000063100600200000000000000063000600600000000000000000000062f00600600000000000000000000000000062e62d00100200000000000000000000000000000000062c000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x101006000000000000000000030180802c0d00000000000080401c0a0300f04413,0x804200800a00a01500800a00a00a00a03000400462b03000400400700703902800400400700700700762a03901800400400700700700700700762962801b004004007007007007007007008008627002002002000000626006002000000000000625003006002000000000000000000624003006006000000000000000000000000623622006006002000000000000000000000000000000621002000002000000000000000000000000000000000000000620000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x80500000000000000000002010070280c0000000000004040180802c0e04012,0x800a01500800a00a00a61f00461e00400400761d02800400400700700761c03002800400400700700700700761b01b00400400400700700700700700700800361a002002000619002002000000000618002002000000000000000617003006002000000000000000000000616615006002002000000000000000000000000000614002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,7],0x200000000000000000000000020100600000000000000000403014070280c0000000000008040180802c0d03c11000000080401c0902c0d0401205015,0x3c03c01301305301301701709601301701701701f00a03300d00d01c03300d00d00d05b03300d00d00d00d01061305b02100d00d00d00d01001001061261103400d00d00d00d01001001001001103502d01800700700761001b00700700800801b01b00700700800800800860f01b01b01b00700800800800800800860e60d01501502d00800800800800800800a00a60c60b01501501500800800800800800800a00a00a00a60a60960800700701c00800800800800800a00a00a00a00a00d006002006002002002607001001002000000000606001001001000000000000000605001001001002000000000000000000604001001001001000000000000000000000000603602001000001001001000000000000000000000000000601000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x1000000000000000000000000100c0500000000000000000003014070240b000000000000403014070240c038100000000404018080280c03c1104c14,0x3c6005ff01301705301301701701703f03300d5fe05b03300d00d5fd05b03300d00d00d00d5fc05b03300d00d00d00d0100105fb02102100d00d00d00d01001001001002d0350070070350070070070085fa0070070070080080085f901b0070070080080080080085f85f701501500700800800800800800800a5f65f501501500700800800800800800800a00a00a5f45f301500700700800800800800800800a00a00a00a00a0025f20060020025f10060000000000005f00010010000000000000005ef0060010020000000000000000005ee0060010010000000000000000000000005ed5ec0010000010010000000000000000000000000005eb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x8040000000000000000000100c060200a000000000000002010060200b0340f0000000003014070240b0381004815,0x5ea5e905c01301701703303f03300d5e806803300d00d00d5e705b03300d00d00d00d0105e602102100d00d00d00d01001001002d0070350070070070350070070070080085e50070070070080080080085e401b01b0070070080080080080080085e35e201502f00700800800800800800800a00a5e15e001500700700800800800800800800a00a00a00a5df0020020060000000000000060060000000000000000060060010000000000000000000060060060020000000000000000000005de0060010000010000000000000000000000000005dd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005dc000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x2000000000000000000000000401c0900000000000000100c0501c0a0300f0000000002010060200b0340f04814,0x1301703f03300d00d5db06803300d00d00d00d5da02100d00d00d00d00d01001002d0350070070350070070070080350070070070080080085d90430070070070080080080080085d801501500700700800800800800800800a5d75d601501500700700800800800800800800a00a00a0020020060000000000060000000000000000060060000000000000000005d50060060000000000000000000000005d40060060000000000000000000000000000005d30000000000000000000000000000000000000000005d20020000000000000000000000000000000000000000000000005d1000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x30180800000000000000000c0501c0902c0e000000000100c050200b0340f04414,0x5d003300d5cf5ce03300d00d00d5cd02100d00d00d00d00d0105cc02d0075cb0350070070075ca02f0070070070080085c903500700700700800800800801b01b0070070070080080080080080085c85c701501500700700800800800800800800a00a0020020000000060000000000005c60060000000000000000005c55c40060060000000000000000000005c35c20060060000000000000000000000000005c10060020000000000000000000000000000000000005c00020000000000000000000000000000000000000000000005bf5be000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x20100700000000000000000403018080280d000000000000c0501c0a0300e04013,0x4103304103300d00d01c00a00d00d00d00d00d02d02d0070075bd02f0070070070085bc02f00700700700800800801b01b0070070070080080080080085bb5ba01500700700700800800800800800800a0060020000030020000000000030060000000000000005b90030060000000000000000000005b80030060000000000000000000000000005b70060020000000000000000000000000000000005b60020000000000000000000000000000000000000000005b55b4000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0xc0500000000000000000003014080280c000000000000404018090300e04013,0x4103300d01c00d00d00d00d03903500703902f00700700703903902f00700700700800803903502f0070070070080080080085b301b01b0070070070080080080080080080020030020000000030020000000000000030030060000000000000000005b20030030060000000000000000000000005b10030060020000000000000000000000000000005b00030020000000000000000000000000000000000000005af5ae000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x4040000000000000000000100c060240c0000000000004030140802c0d04012,0x3301c01c00d00d03902f00700703902f00700700700803903502f0070070070080080085ad01b01b0070070070070080080080080080030030020000030020000000005ac0030020000000000000005ab0030030020000000000000000000005aa0030020020000000000000000000000000005a95a80060020000000000000000000000000000000000005a75a6000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x8050200b000000000000002010070280d03c12,0x2f0075a502f0070070075a45a302f0070070070080085a201b01b0070070070070080080080080030020030020000005a10030020000000000005a059f00200200000000000000000059e59d59c00200200000000000000000000000059b00300200200000000000000000000000000000000007a59a001000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,7],0x100c0500000000000000000002010060200a000000000000403014070280b0341000000008040180802c0d03c1004c13,0x1f01f02702701f02702702702c05901004a01001001006004a01001001101159904a01001001101101101159804001001001101101101101301303101b00800801b00800800800801500800800800800a00a59701501500800800800a00a00a00a59601c02d00800800a00a00a00a00a00d59501c01c00800800a00a00a00a00a00d00d00d59459301c01c01c00800a00a00a00a00a00d00d00d00d00d00600200600200200259200100200000000059100100100000000000000059000100100100200000000000000000058f00100100100100000000000000000000000058e58d00100100100100000000000000000000000000058c00100000000000f00000000000000000000000000000058b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x8040000000000000000000100c060200a000000000000002010060240a0340f0000000003014070280c0341004815,0x58a02701f02702702705904a01001058906004a01001001158806004a01001001101101158758601001001001101101101101303100801b00800800804300800800800800a58558400800800800800a00a00a01501500800800800a00a00a00a00a58358201c00800800800a00a00a00a00a00d00d58158001c01c00800800a00a00a00a00a00d00d00d00d00600200200600200000000057f00100000000000000057e57d00100100000000000000000057c57b00100100000000000000000000000057a001001001000000000000000000000000000579578001000000000000000000000000000000000000000577000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,9],0x3000000000000000000000080401c0900000000000000100c0501c0a0300e0000000002014070240b0380f04414,0x57602702704a05905004a01001057506004a01001001101157403401001001001101101101103103100800802d00800800800804300800800800800a00a57301500800800800800a00a00a00a57257101c00800800800a00a00a00a00a00d57056f01c00800800800a00a00a00a00a00d00d00d00200200600600000000000600600000000000000056e00600600000000000000000056d00600600100000000000000000000056c56b00100100100000000000000000000000000056a006001000000000000000000000000000000000000569000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x100000000000000000000000030180800000000000000000c0501c0902c0e0000000001010060200a0340e04013,0x2705004a01056805004a01001001156703401001001001101101156603100856502d00800800804302d00800800800800a04304300800800800800a00a00a01501500800800800800a00a00a00a00a56456301c01c00800800800a00a00a00a00a00d00d00200600200000000600600000000000000600600000000000000000056200600600000000000000000000056156000600100000000000000000000000000055f00100100000000000000000000000000000000055e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x20100700000000000000000804018080280d000000000000c0501c090300f04013,0x55d04a55c04a01001055b03401001001001101102d03155a02d00800855902d00800800800855802d00800800800800a00a01501500800800800800a00a00a00a55755601c00800800800800a00a00a00a00a00d0060020000060020000000000060060000000000000000060060000000000000000000005550030060060000000000000000000000005545530010010010000000000000000000000000000000f5006000000000000000000000000000000000000000000552000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0xc0600000000000000000403014070280c0000000000008040180902c0e04013,0x55104a01055003401001001001102d02d02d00804202d00800800804202d00800800800800a54f01502d00800800800800a00a00a54e01501500800800800800a00a00a00a00a0060020060020000000060020000000000000f300600200000000000000000054d00600600000000000000000000000054c54b00100100000000000000000000000000000054a0f5006000000000000000000000000000000000000000549548000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x40400000000000000000002010060240b0000000000004030180802c0e03c12,0x4a02101001001003502d04202d00800804202d00800800800804204302d00800800800800a00a54701500800800800800800a00a00a00a546003002000545002002000000000003006002000000000000000544003006002000000000000000000000543542006006001000000000000000000000000000541003001000000000000000000000000000000000000540000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x300000000000000000000008050200b000000000000003014070280c03c12,0x2101001002d00804202d00800800804204302d00800800800800a53f01500700800800800800800a00a00a53e00300253d00200200000053c00200200000000000053b00300200200000000000000000053a0060060020000000000000000000000005390060010020000000000000000000000000000000000f4538000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x80401c0a000000000000002010070240c03c11,0x53702d53602d00800853553402d00800800800853301500700800800800800800a00a00300300300200200053200300200200000000053100300200200000000000000053052f00300200200000000000000000000052e003002001002000000000000000000000000000000093001000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,16],0x30180900000000000000000c050200b03810,0x52d02d00852c52b02d00800800852a01500700800800800800800a003002002003002002000000529003002002000000000000528527003002002000000000000000000526003002001002000000000000000000000000000093001000000000000000000000000000000000000000000,14⟩,
  ⟨[17,6],0xc05000000000000000000020100602009000000000000403014070280b0340f00000004040180902c0d0381104413,0x2e02e02e02e02e02e04504552501152401101101305901101101301301352301101101301301301701752201101301301301701701701703301500a00a01500a00a00a00a01c00a00a00a00a00d00d52101c01c00a00a00a00d00d00d00d52002102100a00a00d00d00d00d00d01051f02102100a00a00d00d00d00d00d01001001051e51d02102100a00d00d00d00d00d01001001001001000200600200200251c00100200000000051b00100100100200000000000051a00100100100200000000000000000051900100100100100200000000000000000000051800100100100100000000000000000000000000051751600000f00f001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x8040000000000000000000100c0501c09000000000000003014070240b0340f0000000403018080280c0381004413,0x2e02e02e02e02e04507b07b01101105901101101301351501101101301301301751401101101301301301701701751303300a51201500a00a00a51101c00a00a00a00a00d51001c00a00a00a00a00d00d00d50f01c01c00a00a00a00d00d00d00d00d50e50d02100a00a00a00d00d00d00d00d01001050c50b02102100a00a00d00d00d00d00d01001001001000200600200250a00100200000000050900100100200000000000050800100100200000000000000000050700100100100200000000000000000000050600100100100100000000000000000000000000050550400000f00f001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x3000000000000000000000080401809000000000000002010060200a0300e0000000003014070240b0340f04413,0x2e02e02e07b0110590110110135030110110130130135025010110110130130130170175000334ff03300a00a4fe03100a00a00a00a4fd03f00a00a00a00a00d00d4fc01c00a00a00a00a00d00d00d00d4fb4fa02100a00a00a00d00d00d00d00d0104f94f802100a00a00a00d00d00d00d00d0100100104f70020024f60020000000004f50010000000000000004f40010010000000000000000004f34f20010020000000000000000000004f10010010010000000000000000000000000004f04ef00000100f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0x200000000000000000000000030140800000000000000000c0501c0902c0d0000000002010060200a0300e04012,0x2e02e05907b0110950110110130134ee4ed01101101301301301703103300a03f03100a00a00a4ec03100a00a00a00a00d4eb01c00a00a00a00a00d00d00d4ea01c00a00a00a00a00d00d00d00d00d4e94e802100a00a00a00d00d00d00d00d0100100020020060000000000060000000000000000060060000000000000000000060060060000000000000000000004e70010010020000000000000000000000004e6001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[17,10],0x100700000000000000000804018080280d000000000100c0501c0a0300e04013,0x670590110134e50110110110130130130310334e403100a00a03f03100a00a00a00a03f03100a00a00a00a00d00d01c01c00a00a00a00a00d00d00d00d4e34e202100a00a00a00a00d00d00d00d00d0100020020000000060000000000000060000000000000000004e10060060000000000000000000004e00060060000000000000000000000000004df0010010000000000000000000000000000000004de0000000000000000000000000000000000000000000004dd000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[17,11],0xc0600000000000000000403014070240c000000000000c0501c0902c0e03c11,0x4dc0590114db01101101101301303103103100a04103100a00a00a04103100a00a00a00a00d01c03100a00a00a00a00d00d00d4da01c01c00a00a00a00a00d00d00d00d00d0060020004d90020000000004d80060000000000000004d70060000000000000000000004d60060060000000000000000000000004d50060010010000000000000000000000000000004d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[17,12],0x80500000000000000000002014070240b0000000000008040180902c0d03c11,0x4d30594d20400110110130310314d103103100a00a4d004103100a00a00a00a4cf01c03100a00a00a00a00d00d4ce01c00a00a00a00a00a00d00d00d00d0060020060020000004cd0020000000000004cc0f30060000000000000000004cb4ca0060000000000000000000000004c90060010000000000000000000000000000004c80060000000000000000000000000000000000000000f2000000000000000000000000000000000000000000000000,10⟩,
  ⟨[17,13],0x30000000000000000000000c060200a000000000000003014080280d03c12,0x3401101104303100a04104103100a00a00a04103f03100a00a00a00a00d4c700800a00a00a00a00a00d00d00d0030020000060020000000000030030020000000000000000030030060000000000000000000004c60030060060000000000000000000000000004c50030060000000000000000000000000000000000004c44c3001000000000000000000000000000000000000000000000,11⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,14],0x2000000000000000000000040401c0a000000000000002010060200b03410,0x3401103104303100a00a04101503100a00a00a00a4c201c00800a00a00a00a00a00d00d0030020030020000000030020000000000000020020000000000000000000030060020000000000000000000000000060020000000000000000000000000000000000f2001000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0xc060200a03410,0x30020004c10030020000000004c00020020000000000000004bf0020020000000000000000000000030060020000000000000000000000000000004be001000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0xc0501c090300f,0x4bd0030024bc0030020000004bb0020020000000000004ba0020020000000000000000000030010020000000000000000000000000004b9001000000000000000000000000000000000000000,14⟩,
  ⟨[17,17],0x4018090300f,0x4b80030020004b70020020000000004b64b50020020000000000000004b44b30020000000000000000000000000004b2001001000000000000000000000000000000000000,15⟩,
  ⟨[18,6],0x4000000000000000000000080401808000000000000002010060200a0300e0000000002010080280c0381004012,0x3b03b03b04f01701701701701701f01701701701f01f01f01701701701f01f01f01f02700a00d00a00d00d00d00a00d00d00d00d01002100d00d00d00d01001001002102100d00d00d0100100100100104b103400d00d00d0100100100100100110114b04af03400d00d0100100100100100110110110110020020020000000004ae0010010020000000000000010010010020000000000000000004ad0010010010020000000000000000000004ac0010010010010020000000000000000000000004ab00100100100100100000000000000000000000000000000000000000f001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[18,7],0x3000000000000000000000080401808000000000000002010060200a0300e0000000002014070240b0340f04012,0x3b03b03b0130170f10170170174aa01701701701f01f4a901701701701f01f01f01f01500a4a800a00d00d01c00a00d00d00d00d4a700a00d00d00d00d0100104a602100d00d00d00d0100100100104a54a44a300d00d00d0100100100100100114a24a103400d00d00d0100100100100100110110110020020010020000000004a000100200000000000000100100100000000000000000049f00100100200000000000000000000049e00100100100000000000000000000000000049d00100100100100000000000000000000000000000049c00000000000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[18,8],0x200000000000000000000000010140700000000000000100c0501c0902c0d0000000002010060200a0300f04012,0x3b03b01749b01701701701f01301701701701f01f01f49a03300a00d49900a00d00d00d49800a00d00d00d00d01049700a00d00d00d00d01001001049602100d00d00d00d01001001001001049549403400d00d00d01001001001001001101100200249300000000049200200000000000049100100000000000000000049000100100000000000000000000048f00100100000000000000000000000000048e48d00100100100000000000000000000000000000048c001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[18,9],0x100000000000000000000000000100600000000000000000804018080280c000000000100c0501c0a0300e04013,0x3b48b0f101701701301701701701f01f03300a03300a00d00d48a00a00d00d00d00d48900a00d00d00d00d01001048800a00d00d00d00d01001001001048748600d00d00d00d010010010010010011002002000000006000000000000006000000000000000000485006006000000000000000000000484006001001000000000000000000000000483006001001000000000000000000000000000000482006001000000000000000000000000000000000000000000481000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[18,10],0x804018080280c03810,0x2000002000000000006000000000000000006000000000000000000000006001000000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[18,11],0x4018080280c03810,0x6002000000006002000000000000003002000000000000000000003006000000000000000000000000006001001000000000000000000000000000006001001000000000000000000000000000000000001000000000000000000000000000000000000000000000,9⟩,
  ⟨[18,12],0x3014070240b0340f,0x6002000002002000000000006002000000000000000003002000000000000000000000001001000000000000000000000000000006001000000000000000000000000000000000001000000000000000000000000000000000000000000,10⟩,
  ⟨[18,13],0x14070240b03410,0x480002002000000003002002000000000000003006002000000000000000000003006002000000000000000000000000003006001000000000000000000000000000000092000001000000000000000000000000000000000000000,11⟩,
  ⟨[18,14],0x10060200a0300f,0x47f00200200047e00200200000000000300200200000000000000000600200200000000000000000000000100100000000000000000000000000000047d000000000000000000000000000000000000000000,12⟩,
  ⟨[18,15],0xc0501c090300f,0x47c00200247b00200200000047a0020020000000000004790020020000000000000000000060010020000000000000000000000000000bf000000000000000000000000000000000000000000,13⟩,
  ⟨[18,16],0x4018090300f,0x3002002000003002002000000000478003002002000000000000000003006001002000000000000000000000000477001000000000000000000000000000000000000000,14⟩,
  ⟨[18,17],0x20180802c0e,0x2002476003002002000000475003002002000000000000474002000000000000000000000000000001001000000000000000000000000000000000000,15⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,18],0x20140802c0e,0x300247300300200200047247100300200200000000047046f00200000000000000000000000046e001001000000000000000000000000000000000,16⟩,
  ⟨[19,6],0xc0501c0902c0d03c11,0x200000000000000100000000000000000000100200000000000000000000000100100200000000000000000000000000100100100000000000000000000000000000000f001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0xc0501c0902c0d03c11,0x200000000000000100000000000000000000100200000000000000000000000100100200000000000000000000000000100100100000000000000000000000000000000000f001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[19,8],0x804018080280c03810,0x100000000000000000000000100200000000000000000000000000100100000000000000000000000000000000000f001000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[19,9],0x4018080280c03810,0x600000000000000000000000100100000000000000000000000000100100200000000000000000000000000000600000f000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[19,10],0x4018080280c03810,0x200000000000600000000000000000600000000000000000000000600600000000000000000000000000100100000000000000000000000000000046d001000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[19,11],0x3014070240b0340f,0x2000000002000000000000006000000000000000000006000000000000000000000000001001000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[19,12],0x3014070240b0340f,0x600200046c00200000000046b00200000000000000046a006000000000000000000000006001000000000000000000000000000006001000000000000000000000000000000000469000000000000000000000000000000000000000000,10⟩,
  ⟨[19,13],0x10060200a0300e,0x6002000000003002000000000000003002000000000000000000006002000000000000000000000000006001000000000000000000000000000000001000000000000000000000000000000000000000,11⟩,
  ⟨[19,14],0x501c090300f,0x3002000000000002002000000000000000002002000000000000000000000006001000000000000000000000000000000468001000000000000000000000000000000000000000,12⟩,
  ⟨[19,15],0x501c090300f,0x467003002000000466002002000000000000465002002000000000000000000003006002000000000000000000000000000464000001000000000000000000000000000000000000,13⟩,
  ⟨[19,16],0x40180802c0e,0x463003002000462002002000000000461002002000000000000000003001002000000000000000000000000460000000000000000000000000000000000000000,14⟩,
  ⟨[19,17],0x1018080280d,0x245f45e00200200000045d45c00200200000000000045b002000000000000000000000000001000000000000000000000000000000000000,15⟩,
  ⟨[19,18],0x1014070280d,0x345a003002002000459003002002000000000458003002000000000000000000000001001000000000000000000000000000000000,16⟩,
  ⟨[19,19],0x1010070280d,0x3457003002002456455003002002000000454453452002000000000000000000001001000000000000000000000000000000000,17⟩,
  ⟨[20,5],0xc0501c0902c0d03c11,0x2000000000000001000000000000000000001002000000000000000000000001001002000000000000000000000000001001001000000000000000000000000000000001001001001000000000000000000000000000000000000000001001001000000000000000000000000000000000000,3⟩]
def gateData7 : Array RowGate := #[
  ⟨[20,6],0xc0501c0902c0d03c11,0x2000000000000001000000000000000000001002000000000000000000000001001002000000000000000000000000001001001000000000000000000000000000000006001001001000000000000000000000000000000000000000000001001000000000000000000000000000000000000,4⟩,
  ⟨[20,7],0x4018080280c03810,0x1000000000000000000000001002000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000000000000001000000000000000000000000000000000000,5⟩,
  ⟨[20,8],0x4018080280c03810,0x1000000000000000000000001001000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000451000000000000000000000000000000000000000000000,6⟩,
  ⟨[20,9],0x4018080280c03810,0x2000000000006000000000000000006000000000000000000000001001000000000000000000000000006001002000000000000000000000000000006001001000000000000000000000000000000000450001000000000000000000000000000000000000000000,7⟩,
  ⟨[20,10],0x3014070240b0340f,0x2000000002000000000000002000000000000000000006000000000000000000000000001001000000000000000000000000000001001000000000000000000000000000000000001001000000000000000000000000000000000000000,8⟩,
  ⟨[20,11],0x14070240b0340f,0x2002000000000006002000000000000000003002000000000000000000000001001000000000000000000000000000006001001000000000000000000000000000000000001001000000000000000000000000000000000000,9⟩,
  ⟨[20,12],0x10060200a0300e,0x2002000000002002000000000000006002000000000000000000001002000000000000000000000000006001000000000000000000000000000000000001000000000000000000000000000000000000,10⟩,
  ⟨[20,13],0x10060200a0300e,0x44f002002000003002002000000000003002002000000000000000006006002000000000000000000000003001002000000000000000000000000000001000001000000000000000000000000000000000,11⟩,
  ⟨[20,14],0x501c090300f,0x44e00200200000000300200200000000000000600200200000000000000000000600100000000000000000000000000000044d44c000000000000000000000000000000000000000,12⟩,
  ⟨[20,15],0x501c0902c0d,0x44b00300200200044a003002002000000000449003002002000000000000000006002000000000000000000000000000001000000000000000000000000000000000000,13⟩,
  ⟨[20,16],0x1018080280d,0x2448003002002000000447003002002000000000000006002000000000000000000000000001000000000000000000000000000000000000,14⟩,
  ⟨[20,17],0x1014070280d,0x2446003002002000445003002002000000000444002000000000000000000000000001001000000000000000000000000000000000,15⟩,
  ⟨[20,18],0x1010070280d,0x344300300200244244100300200200000044043f00200000000000000000000043e001001000000000000000000000000000000,16⟩,
  ⟨[20,19],0xc060240d,0x43d00300243c43b00300200200043a439002000000000000000000438001001000000000000000000000000000000,17⟩,
  ⟨[20,20],0x9,0x0,18⟩,
  ⟨[21,5],0x501c0902c0d03c11,0x2000000000000001000000000000000000001001000000000000000000000001001002000000000000000000000000001001001000000000000000000000000000000437001001001000000000000000000000000000000000436001001001001000000000000000000000000000000000000,3⟩]
def gateData8 : Array RowGate := #[
  ⟨[21,6],0x4018080280c03810,0x2000000000000000000000001002000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000001001001001000000000000000000000000000000000000,4⟩,
  ⟨[21,7],0x4018080280c03810,0x1000000000000000000000001002000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000000001001001000000000000000000000000000000000000,5⟩,
  ⟨[21,8],0x4018080280c03810,0x435000000000000000000000001001000000000000000000000000434001000000000000000000000000000000433001001000000000000000000000000000000000432000001001000000000000000000000000000000000000,6⟩,
  ⟨[21,9],0x14070240b0340f,0x1000000000000000000000000001001000000000000000000000000000006001000000000000000000000000000000000001000001000000000000000000000000000000000000,7⟩,
  ⟨[21,10],0x14070240b0340f,0x2000000000000006000000000000000000006000000000000000000000000001001000000000000000000000000000431001000000000000000000000000000000000430001000000000000000000000000000000000000000,8⟩,
  ⟨[21,11],0x10060200a0300e,0x2000000000002000000000000000006000000000000000000000001000000000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000,9⟩,
  ⟨[21,12],0x10060200a0300e,0x600200000042f00200000000000042e00200000000000000000000600200000000000000000000000000600100000000000000000000000000000042d001000000000000000000000000000000000000,10⟩,
  ⟨[21,13],0x501c0902c0d,0x6002000000000002002000000000000000006002000000000000000000000006002000000000000000000000000000001001000000000000000000000000000000000,11⟩,
  ⟨[21,14],0x501c0902c0d,0x42c003002000000003002002000000000000003002002000000000000000000006002000000000000000000000000000001001000000000000000000000000000000000,12⟩,
  ⟨[21,15],0x1018080280d,0x42b00200200000000042a002002000000000000000001002000000000000000000000000001001000000000000000000000000000000000,13⟩,
  ⟨[21,16],0xa,0x0,14⟩,
  ⟨[21,17],0xa,0x0,15⟩,
  ⟨[21,18],0xa,0x0,16⟩,
  ⟨[21,19],0x9,0x0,17⟩,
  ⟨[21,20],0x9,0x0,18⟩,
  ⟨[21,21],0x9,0x0,19⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,5],0x4018080280c03810,0x1000000000000000000000001002000000000000000000000000001001000000000000000000000000000000001001001000000000000000000000000000000000429001001001000000000000000000000000000000000000,3⟩,
  ⟨[22,6],0x4018080280c03810,0x1000000000000000000000001002000000000000000000000000001001000000000000000000000000000000006001001000000000000000000000000000000000001001001001000000000000000000000000000000000000,4⟩,
  ⟨[22,7],0x14070240b0340f,0x1000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000001001001000000000000000000000000000000000000,5⟩,
  ⟨[22,8],0x14070240b0340f,0x1000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000428001001000000000000000000000000000000000000,6⟩,
  ⟨[22,9],0x14070240b0340f,0x2000000000000002000000000000000000001000000000000000000000000006001000000000000000000000000000006001000000000000000000000000000000000427001001000000000000000000000000000000000000,7⟩,
  ⟨[22,10],0x10060200a0300e,0x2000000000002000000000000000002000000000000000000000001000000000000000000000000000001001000000000000000000000000000000001001000000000000000000000000000000000000,8⟩,
  ⟨[22,11],0x501c0902c0d,0x2000000000000002000000000000000000002000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000,9⟩,
  ⟨[22,12],0xb,0x0,10⟩,
  ⟨[22,13],0xb,0x0,11⟩,
  ⟨[22,14],0xb,0x0,12⟩,
  ⟨[22,15],0xa,0x0,13⟩,
  ⟨[22,16],0xa,0x0,14⟩,
  ⟨[22,17],0xa,0x0,15⟩,
  ⟨[22,18],0x9,0x0,16⟩,
  ⟨[22,19],0x9,0x0,17⟩,
  ⟨[22,20],0x9,0x0,18⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,21],0x8,0x0,19⟩,
  ⟨[22,22],0x8,0x0,20⟩,
  ⟨[23,5],0x14070240b0340f,0x2000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000001001001000000000000000000000000000000000000,3⟩,
  ⟨[23,6],0x14070240b0340f,0x2000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000001001001000000000000000000000000000000000000,4⟩,
  ⟨[23,7],0x14070240b0340f,0x1000000000000000000000000001000000000000000000000000000000001001000000000000000000000000000000000426001001000000000000000000000000000000000000,5⟩,
  ⟨[23,8],0xc,0x0,6⟩,
  ⟨[23,9],0xc,0x0,7⟩,
  ⟨[23,10],0xc,0x0,8⟩,
  ⟨[23,11],0xb,0x0,9⟩,
  ⟨[23,12],0xb,0x0,10⟩,
  ⟨[23,13],0xb,0x0,11⟩,
  ⟨[23,14],0xa,0x0,12⟩,
  ⟨[23,15],0xa,0x0,13⟩,
  ⟨[23,16],0xa,0x0,14⟩,
  ⟨[23,17],0x9,0x0,15⟩,
  ⟨[23,18],0x9,0x0,16⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,19],0x9,0x0,17⟩,
  ⟨[23,20],0x8,0x0,18⟩,
  ⟨[23,21],0x8,0x0,19⟩,
  ⟨[23,22],0x8,0x0,20⟩,
  ⟨[23,23],0x8,0x0,21⟩,
  ⟨[24,5],0xd,0x1000000000000000000000000000000000000,3⟩,
  ⟨[24,6],0xd,0x1000000000000000000000000000000000000,4⟩,
  ⟨[24,7],0xc,0x0,5⟩,
  ⟨[24,8],0xc,0x0,6⟩,
  ⟨[24,9],0xc,0x0,7⟩,
  ⟨[24,10],0xb,0x0,8⟩,
  ⟨[24,11],0xb,0x0,9⟩,
  ⟨[24,12],0xb,0x0,10⟩,
  ⟨[24,13],0xa,0x0,11⟩,
  ⟨[24,14],0xa,0x0,12⟩,
  ⟨[24,15],0xa,0x0,13⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,16],0x9,0x0,14⟩,
  ⟨[24,17],0x9,0x0,15⟩,
  ⟨[24,18],0x9,0x0,16⟩,
  ⟨[24,19],0x8,0x0,17⟩,
  ⟨[24,20],0x8,0x0,18⟩,
  ⟨[24,21],0x8,0x0,19⟩,
  ⟨[24,22],0x8,0x0,20⟩,
  ⟨[24,23],0x7,0x0,21⟩,
  ⟨[24,24],0x7,0x0,22⟩,
  ⟨[25,4],0xd,0x1000000000000000000000000000000000000,2⟩,
  ⟨[25,5],0xd,0x1000000000000000000000000000000000000,3⟩,
  ⟨[25,6],0xc,0x0,4⟩,
  ⟨[25,7],0xc,0x0,5⟩,
  ⟨[25,8],0xc,0x0,6⟩,
  ⟨[25,9],0xb,0x0,7⟩,
  ⟨[25,10],0xb,0x0,8⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,11],0xb,0x0,9⟩,
  ⟨[25,12],0xa,0x0,10⟩,
  ⟨[25,13],0xa,0x0,11⟩,
  ⟨[25,14],0xa,0x0,12⟩,
  ⟨[25,15],0x9,0x0,13⟩,
  ⟨[25,16],0x9,0x0,14⟩,
  ⟨[25,17],0x9,0x0,15⟩,
  ⟨[25,18],0x8,0x0,16⟩,
  ⟨[25,19],0x8,0x0,17⟩,
  ⟨[25,20],0x8,0x0,18⟩,
  ⟨[25,21],0x8,0x0,19⟩,
  ⟨[25,22],0x7,0x0,20⟩,
  ⟨[25,23],0x7,0x0,21⟩,
  ⟨[25,24],0x7,0x0,22⟩,
  ⟨[26,4],0xd,0x1000000000000000000000000000000000000,2⟩,
  ⟨[26,5],0xc,0x0,3⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,6],0xc,0x0,4⟩,
  ⟨[26,7],0xc,0x0,5⟩,
  ⟨[26,8],0xb,0x0,6⟩,
  ⟨[26,9],0xb,0x0,7⟩,
  ⟨[26,10],0xb,0x0,8⟩,
  ⟨[26,11],0xa,0x0,9⟩,
  ⟨[26,12],0xa,0x0,10⟩,
  ⟨[26,13],0xa,0x0,11⟩,
  ⟨[26,14],0x9,0x0,12⟩,
  ⟨[26,15],0x9,0x0,13⟩,
  ⟨[26,16],0x9,0x0,14⟩,
  ⟨[26,17],0x8,0x0,15⟩,
  ⟨[26,18],0x8,0x0,16⟩,
  ⟨[26,19],0x8,0x0,17⟩,
  ⟨[26,20],0x8,0x0,18⟩,
  ⟨[26,21],0x7,0x0,19⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,4],0xc,0x0,2⟩,
  ⟨[27,5],0xc,0x0,3⟩,
  ⟨[27,6],0xc,0x0,4⟩,
  ⟨[27,7],0xb,0x0,5⟩,
  ⟨[27,8],0xb,0x0,6⟩,
  ⟨[27,9],0xb,0x0,7⟩,
  ⟨[27,10],0xa,0x0,8⟩,
  ⟨[27,11],0xa,0x0,9⟩,
  ⟨[27,12],0xa,0x0,10⟩,
  ⟨[27,13],0x9,0x0,11⟩,
  ⟨[27,14],0x9,0x0,12⟩,
  ⟨[27,15],0x9,0x0,13⟩,
  ⟨[27,16],0x8,0x0,14⟩,
  ⟨[27,17],0x8,0x0,15⟩,
  ⟨[27,18],0x8,0x0,16⟩,
  ⟨[28,4],0xc,0x0,2⟩]
def gateData16 : Array RowGate := #[
  ⟨[28,5],0xc,0x0,3⟩,
  ⟨[28,6],0xb,0x0,4⟩,
  ⟨[28,7],0xb,0x0,5⟩,
  ⟨[28,8],0xb,0x0,6⟩,
  ⟨[28,9],0xa,0x0,7⟩,
  ⟨[28,10],0xa,0x0,8⟩,
  ⟨[28,11],0xa,0x0,9⟩,
  ⟨[28,12],0x9,0x0,10⟩,
  ⟨[28,13],0x9,0x0,11⟩,
  ⟨[28,14],0x9,0x0,12⟩,
  ⟨[28,15],0x8,0x0,13⟩,
  ⟨[29,4],0xc,0x0,2⟩,
  ⟨[29,5],0xb,0x0,3⟩,
  ⟨[29,6],0xb,0x0,4⟩,
  ⟨[29,7],0xb,0x0,5⟩,
  ⟨[29,8],0xa,0x0,6⟩]
def gateData17 : Array RowGate := #[
  ⟨[29,9],0xa,0x0,7⟩,
  ⟨[29,10],0xa,0x0,8⟩,
  ⟨[29,11],0x9,0x0,9⟩,
  ⟨[29,12],0x9,0x0,10⟩,
  ⟨[30,4],0xb,0x0,2⟩,
  ⟨[30,5],0xb,0x0,3⟩,
  ⟨[30,6],0xb,0x0,4⟩,
  ⟨[30,7],0xa,0x0,5⟩,
  ⟨[30,8],0xa,0x0,6⟩,
  ⟨[30,9],0xa,0x0,7⟩,
  ⟨[31,4],0xb,0x0,2⟩,
  ⟨[31,5],0xb,0x0,3⟩,
  ⟨[31,6],0xa,0x0,4⟩,
  ⟨[10,10,10],0x30140800000000000000000003014080280d0000000000004040180802c0d03c12,0x42503803842403802900900901a01a00900900900900900903803803603803803603603642303803603600c00c00c00c03201a00c00c00c00c00c00c00c00942201a00c00c00c00c00c00c00c00c009009009003003003002002003003002002002002003002002002002002002000421003002002002000000000000000000006002002000000000000000000000000000000002000000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[11,10,10],0x20100700000000000000000002014070280c000000000000003014080280c03c11,0x41f02241e02202300501600900500500500500502202241d02202202902941c02202902900900900903201a00c02900900900900900900941b00c00c00900900900900900900900900500300200200300200200200241a003002002002002002000419003002002002000000000000000006006002000000000000000000000000000002000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[11,11,9],0x20100700000000000000000003014070240c000000000000003018080280c03c11,0x41802202202a02300501601600500500500500541702202241602202202902941503202902900900900903601a02900900900900900900941400c00c009009009009009009009009005003002002413003002002002002412003002002002002002000411002002002002000000000000000003002002000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩]
def gateData18 : Array RowGate := #[
  ⟨[11,11,10],0x100c0600000000000000000001010060240b000000000000002014070240c03810,0x41040f02202301600900500500500503803803803802903803803202900900903203601a02900900900900900901a00c00c00900900900900900900900900300340e00300300200240d00300200200200200200300300200200200200000000040c006002002000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[11,11,11],0x8040000000000000000000000c050200a000000000000001010060240b03810,0x40b40a00900500500540903803840803803802902903803201a00900900900900901a00c00c009009009009009009009003407003003002003003003002002002406003003003002002002000000003003002002000000000000000000000405002000000000000000000000000000000000000404000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,10,10],0x100c0600000000000000000002010060240c000000000000002014070240c03811,0xf040301e02801400500500400400402202202202202202302202902300900500502a0160290090090050050050054020160160090090090050050050050050050030024010030020020024000030020020020020023ff0020020020000000000000000060060020000000000000000000000000003fe002000000000000000000000000000000000000075000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,11,9],0x100c0600000000000000000002010060240b000000000000003014070240c03811,0xf001e0250040140050050040040040220220220220220230220290230090050053fd0160290090090050050050053fc0090090090090050050050050050053fb0030023fa0030020020023f90030020020020020020020020020020000000000000003f80020020000000000000000000000000003f7000000000000000000000000000000000000000075000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,11,10],0x8050000000000000000000100c050200b000000000000002010060240b03810,0x3f601e0140050050040040ef02202202202202202a00900502a0160290090090050050053f50160090090090090050050050050050ee0033f40030030023f30030060020020023f20030020020020020020000000060020020000000000000000000000003f10020000000000000000000000000000000000003f0000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,11,11],0x404000000000000000000000080401c0a00000000000000100c060200b03410,0x3ef3ee0050050040ed0223ed02202202302202a0090090090050050ec0160160090090090050050050050030030030030030030030030020020030030030030020020020000030030020020000000000000000000000030020000000000000000000000000000000000eb001000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,9],0x8050000000000000000000100c050200a000000000000002010070240b03810,0x1e0053ec0050050040040ef02202202202202a02a0090053eb02a0290090090050050050160090090090090050050050050050ee0030030030030023ea0030030060020020023e90020020020020020020000003e80020020000000000000000000000003e70020000000000000000000000000000000000003e6000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,10],0x40400000000000000000000008050200a00000000000000100c060200b03410,0x3e50140050050040ed0223e402202202a0093e302a0160090090090050050ec0160090090090090050050050050030030030030030030030030020020030030020060020020020003e20060020020000000000000000000000030020000000000000000000000000000000000eb001000000000000000000000000000000000000000000,37⟩,
  ⟨[12,12,11],0x3000000000000000000000040401c0900000000000000000c050200a0340f,0x160050053e13e03df0220223de0220290090090090053dd0160090090090090050050050030030030030030030030020030030030030030020020020030030020020000000000000000000ea0030020000000000000000000000000000003dc001000000000000000000000000000000000000000,38⟩,
  ⟨[12,12,12],0x20000000000000000000000003018080000000000000000080401c090300e,0x50053db3da0223d90220290090090093d80090090090090090050050030030030030030030030030030030030020020030030020020020000000000000ea003002000000000000000000000000000001001000000000000000000000000000000000000,39⟩,
  ⟨[13,10,10],0x8050000000000000000000100c060200b000000000000002010060240b03810,0x3d702401800400400700701e01e01e0233d601e0230230050050250140050050050050050043d50140140050050050050050040040040030020030020020020030020020020020023d40030020020020000000000000060060020000000000000000000000003d3002000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,11,9],0x8050000000000000000000100c060200a000000000000002010070240b03810,0x2400401800400400700701e01e01e0233d201e0230230050053d10140230050050050050043d00140050050050050050040040040030020030020020023cf0030020020020020023ce0030020020020000000000000030020020020000000000000000000003cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,11,10],0x404000000000000000000000080501c0a00000000000000100c060200b0340f,0xe601800400400701e01e3cc01e02a0230050160160050050050050053cb0140050050050050050050040040030030030023ca0030030020020020030030020020020020000003c9006002002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,11,11],0x3000000000000000000000040401809000000000000000008050200a0300f,0x140040040e93c83c701e02302a0230050050050050e80140050050050050050050040030030030030030020023c60030030030020020020000030030020020020000000000000000020000000000000000000000000000000000e7000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,9],0x404000000000000000000000080501c0a000000000000001010060240b03410,0x283c500400400701e01e3c402a02a0230053c30160050050050050053c20140050050050050050050040040030030030030020030030030020020020b70030030020020020020000003c10030020020020000000000000000000020000000000000000000000000000000000003c0000000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,10],0x4000000000000000000000040401c09000000000000000008050200a0300f,0x140040040040e93bf01e02a02302a0160230050050050050e80140050050050050050050040030030030030030020023be0030030030020020020003bd0060020020020000000000000000020000000000000000000000000000000000e7000000000000000000000000000000000000000000,37⟩]
def gateData19 : Array RowGate := #[
  ⟨[13,12,11],0x20000000000000000000000003018080000000000000000080401c0a0300f,0x40043bc02202202202a0230050050050160160050050050050050050030030030030030020030030030030020020023bb0030030020020000000000000003ba0020000000000000000000000000000003b9066000000000000000000000000000000000000000,38⟩,
  ⟨[13,12,12],0x1000000000000000000000000201407000000000000000004040180902c0e,0x43b802202202a0230050050090050050050050050050033b70030030030030030030030020020b60030060020020000000000003b60020000000000000000000000000003b5001000000000000000000000000000000000000,39⟩,
  ⟨[13,13,8],0x4040000000000000000000000c0501c0a000000000000001010060200b03410,0xe60040040040073b401e0233b301e02302300501e0230050050050050053b20140050050050050050050040040033b10030020020030030020020020020030030020020020000000000020030000020000000000000000000000020000000000000000000000000000000000003b0000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,9],0x300000000000000000000004040180900000000000000100c060200a0340f,0x400400401e3af01e02302302a0230050050050050090050050050050050050050040030030030033ae0030030060020023ad0030030020020020000000020030020020020000000000000003ac002000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,10],0x30000000000000000000000004018080000000000000000080501c090300e,0x140040043ab3aa02202202a0160230050050050160050050050050050050050030033a90030030030023a80030030030020020020020060020020000000000000003a7002000000000000000000000000000000066000000000000000000000000000000000000000,42⟩,
  ⟨[13,13,11],0x10000000000000000000000002014080000000000000000040401c0902c0e,0x43a63a502202a0230050053a40090050050050050050050033a30030030033a20030030030030030020940030060020020000000000003a1002000000000000000000000000000079000000000000000000000000000000000000000,43⟩,
  ⟨[13,13,12],0x201007000000000000000000030180802c0d,0x3a039f02202a00500539e00900500500500500539d00300339c00300300300300339b00300600600200000000039a399002000000000000000000000000079000000000000000000000000000000000000,44⟩,
  ⟨[13,13,13],0x10100500000000000000000002014080280d,0x39839702202a005009005005005005396003395003003003003394003003006006002000000393003002002000000000000000000001001000000000000000000000000000000000,45⟩,
  ⟨[14,10,10],0x4040000000000000000000000c050200a000000000000001010060200b03410,0x39201b00700800839102402439002402802800402501400500400400400400438f01800500400400400400400400700338e00300300238d00300300200200238c00200200200000000000000600600200000000000000000000000038b0010000000000000000000000000000000000e50e4000000000000000000000000000000000000000000,32⟩,
  ⟨[14,11,9],0x4040000000000000000000000c0501c0a000000000000002010060200b03410,0x3900700700800838a0240243890250280280040140140040040040040043883870050040040040040040040073860033850030030023840030030020020023830020020020000000000003820020020020000000000000000000003810020000000000000000000000000000000000e50e4000000000000000000000000000000000000000000,33⟩,
  ⟨[14,11,10],0x3000000000000000000000080401c0900000000000000000c050200a0300f,0x700700801e01e01e01e02802802501400500400400400401400500500400400400400400438000300337f00300300200237e00300200600200200000000600200200200000000000000000000600200000000000000000000000000000037d000000000000000000000000000000000000000000,34⟩,
  ⟨[14,11,11],0x20000000000000000000000403018080000000000000000080501c0a0300e,0x70070e337c01e01e01e023005004004004014005005004004004004004003003003003003003002003003003003002002002003003002002002000000000000000003006002000000000000000000000000000001000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,9],0x300000000000000000000008040180900000000000000000c060200a03410,0x700700801e01e01e02502800402500500400400400401400500500400400400400400437b00300337a003003003002002379003002006002002000000378002002002000000000000000000377006002000000000000000000000000000000376066000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,10],0x30000000000000000000000404018090000000000000000080501c0a0300e,0x180070070e337501e01e028025023005004004004374014005005004004004004004003003003003003003002003003003006002002000373006002002002000000000000000003006002000000000000000000000000000001000000000000000000000000000000000000000,37⟩,
  ⟨[14,12,11],0x10000000000000000000000003014080000000000000000080401c0902c0e,0x737237101e01e0230050040043700140050050040040040040030030030030030030030030030030030020020030030020020000000000000000030060020000000000000000000000000e2001000000000000000000000000000000000000,38⟩,
  ⟨[14,12,12],0x10100700000000000000000403014080280d,0xe101e02300500436f005005005004004004003003003003003003003003002003003002002000000000000003006000000000000000000000000001001000000000000000000000000000000000,39⟩]
def gateData20 : Array RowGate := #[
  ⟨[14,13,8],0x3000000000000000000000080401c0900000000000000100c050200a0300f,0x700700801e01e01e01e02802801e02300500400400400401400500500400400400400400436e36d00300200300300200200236c00300200200200000000036b00200200000000000000000000000200000000000000000000000000000000036a000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,9],0x200000000000000000000004030180800000000000000100c0501c0a0300d,0x700701e01e01e02801e023005004004004005005005004004004004004003003003003003003003003002003003002006002000000003003002002002000000000000000003002000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,10],0x2000000000000000000000000301408000000000000000008040180802c0e,0x1800736936801e0250230050040043670050050050040040040040030030030030030030030030030030020020060020020000000000000000030020000000000000000000000000000e2001000000000000000000000000000000000000,42⟩,
  ⟨[14,13,11],0x10100700000000000000000404018090280d,0x36601e023005004365005005005004004004003364003003003003003003003003003094003003002002000000000000003002000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[14,13,12],0xc0600000000000000000003014080280d,0x1e00500536300500500500400436200300300300300300300336100300300600200000000036000300200000000000000000000035f000000000000000000000000000000000000,44⟩,
  ⟨[14,13,13],0xc0500000000000000000002014070280d,0x35e02a00535d00500500500435c35b0a535a003003003359003003006002000000358357003006002000000000000000087001000000000000000000000000000000000,45⟩,
  ⟨[14,14,8],0x200000000000000000000004030180800000000000000000c0501c0a0300e,0x700701e01e01e02801e005005004004004005005005004004004004004003003003003003003002002003003002002002000000003002002002000000000000000000003002000000000000000000000000000000001000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,9],0x10000000000000000000000002014080000000000000000080401c0902c0e,0x701e01e01e023005004004356005005005004004004004003003003003003003355003003002006002000003003002002000000000000000003002000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,10],0x201408000000000000000004040180902c0d,0x3540e135301e005005004352014005005005004004004003003003003003003003003003003002094003003002002000000000000351006002000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,11],0x1006000000000000000004030140802c0d,0x35001e00500501400500500500400434f34e00300300300300300300334d00300300200200000000034c00300600200000000000000000000034b000000000000000000000000000000000000,49⟩,
  ⟨[14,14,12],0x2010060240c,0x34a003349003003003003003006002000000003006002000000000000000000093000000000000000000000000000000000,50⟩,
  ⟨[14,14,13],0x80500000000000000000001010070280c,0x34802201600500500500534734634500300334434334200300600200034134000300100100000000000000033f001000000000000000000000000000000,51⟩,
  ⟨[14,14,14],0x40000000000000000000000c060240b,0x1600500500533e33d33c33b33a339003006002338337006001002000000000000336000000000000000000000000000000,52⟩,
  ⟨[15,10,10],0x3000000000000000000000080401c0a00000000000000100c050200a0300f,0x800800a02402402402402f02f0300280040040070070073350180180040040070070070070070030030030020030030020020023340030020020020000000000060060020020000000000000000000060000020000000000000000000000000000e0000000000000000000000000000000000000000000,32⟩,
  ⟨[15,11,9],0x3000000000000000000000080401c0900000000000000100c060200a0300f,0x800800a02402402403002f0073330180040040070070073320040040040070070070070070030030030023310030030020020023300030020020020000000000030060020020000000000000000000020000000000000000000000000000000000e0000000000000000000000000000000000000000000,33⟩,
  ⟨[15,11,10],0x30000000000000000000000003018090000000000000000080501c0a0300e,0x1b00800802402402f03002800400400700732f01800400400400700700700700300332e00300300200200300300300200200000032d00600200200200000000000000032c002000000000000000000000000000000000000000000000000000000000000000000000000,34⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,11,11],0x201408000000000000000000040180802c0e,0x32b02402402800400400732a0180040040040070070070df0030030023290030030020020020030060020000000000000000030020000020000000000000000000000de000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,9],0x200000000000000000000004030180800000000000000000c050200a0300e,0x8008024024030004328028004004007007018004004004007007007007327003003003003003002002326003003006002002000000325003002002002000000000000000003002000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,10],0x2000000000000000000000000301408000000000000000000040180802c0e,0x1b0083240240240300280040040073230180040040040070070070df0030030020030030060020020000060020020000000000000000030020000000000000000000000000000de000000000000000000000000000000000000000,37⟩,
  ⟨[15,12,11],0x10140700000000000000000003014090280d,0xdd3220240280040043210040040040040070070dc00300332000300300200231f003006002002000000000000003002000000000000000000000000092000000000000000000000000000000000000,38⟩,
  ⟨[15,12,12],0x100600000000000000000003014080280d,0x31e0250040040d700400400400400731d31c00331b31a003003002319003006006002000000000318006000000000000000000000000317001000000000000000000000000000000000,39⟩,
  ⟨[15,13,8],0x200000000000000000000004030180900000000000000000c0501c0a0300e,0x800802402402402f024004004004007007316018004004004007007007007315003002003003002002002003003002002002000000314003002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,9],0x201408000000000000000008040180802c0e,0x240240240280040040070db004004004004007007007313003003003003002003003006002002000003002002000000000000000002000000000000000000000000000000312000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,10],0x100000000000000000000000010140700000000000000000003014070280d,0x80dd3110140040040043100040040040040070070dc00300330f003003002002006002002000000000000002000000000000000000000000000092000000000000000000000000000000000000,42⟩,
  ⟨[15,13,11],0x100600000000000000000003014080280d,0x30e02500400430d00400400400400730c0da30b0d930a309003003308003006002002000000000307002000000000000000000000000306000000000000000000000000000000000000,43⟩,
  ⟨[15,13,12],0xc0500000000000000000002014070280c,0x1e028004014004004004004003003003003003003003003003006006002000000305003002000000000000000000000001000000000000000000000000000000000,44⟩,
  ⟨[15,13,13],0xc0400000000000000000000010070240c,0x30401e028004004004004303003003003302003003006006002000301003006002000000000000000001001000000000000000000000000000000,45⟩,
  ⟨[15,14,8],0x201408000000000000000008040180802c0e,0x240240280040040040070db004004004004007007007003003003003002002003003002002002000002002002000000000000000002000000000000000000000000000000300000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,9],0x10100700000000000000000004018090280d,0x240240040040042ff0040040040040070070d80030030032fe0030030060020022fd003006002002000000000000002000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,10],0x10100700000000000000000003014080280d,0x2fc2fb0280040042fa0180040040040040072f90da0030d92f80030030022f70030060060020000000000060020000000000000000000000002f6000000000000000000000000000000000000,48⟩,
  ⟨[15,14,11],0x14070240c,0x3003003003003003003006002002000000006002000000000000000000000001000000000000000000000000000000000,49⟩,
  ⟨[15,14,12],0x10060240c,0x2f500300300300300300600200200000300600200000000000000000007a001000000000000000000000000000000,50⟩]
def gateData22 : Array RowGate := #[
  ⟨[15,14,13],0x10060200b,0x2f42f30030032f22f1003003002002003006001000000000000000001001000000000000000000000000000,51⟩,
  ⟨[15,14,14],0x40300000000000000000000008060200b,0x2f00050040042ef08f2ee2ed2ec0030030022eb0030060020000000000002ea001001000000000000000000000000,52⟩,
  ⟨[15,15,7],0x3018080000000000000000080401c0a0300e,0x2e90240242e80240280040040072e70040040040040070070070030030030030020022e60030030020020020002e50030030020020000000000000002e4002000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[15,15,8],0x10140700000000000000000004018090280d,0x242e30280040040042e20040040040040070070d80030030022e10030030020020022e0002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,9],0x100600000000000000000003014080280d,0x2df0280040040d70040040040040072de0030032dd0030030020022dc0030060020020000000002db0020000000000000000000000002da000000000000000000000000000000000000,55⟩,
  ⟨[15,15,10],0x14070240c,0x3003003003003003003006006002000000006002000000000000000000000001000000000000000000000000000000000,56⟩,
  ⟨[15,15,11],0x2010060240c,0x2d9003003003003003003003006002000000003002002000000000000000000001001000000000000000000000000000000,57⟩,
  ⟨[15,15,12],0x10060200b,0x2d82d70030032d6003003006002000003006002000000000000000001000000000000000000000000000000,58⟩,
  ⟨[15,15,13],0xc050200b,0x2d52d40032d32d20030030022d1003006000000000000000001001001000000000000000000000000,59⟩,
  ⟨[15,15,14],0x8050200b,0x2d00ce2cf2ce2cd0030032cc0030060010020000000002cb001001000000000000000000000000,60⟩,
  ⟨[15,15,15],0x40501c0a,0x2ca2c92c82c72c62c52c4003001001000000000001001001000000000000000000000,61⟩,
  ⟨[16,10,10],0xc0501c0902c0d,0xd60030032c30030030020022c2002002002000000000006002002000000000000000000001002000000000000000000000000000001000000000000000000000000000000000000,32⟩,
  ⟨[16,11,9],0xc0501c0902c0d,0xd60030032c10030030020022c0002002002000000000006002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[16,11,10],0x804018080280c,0x2bf0032be003003002003003006002000000002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[16,11,11],0x3014070280d,0x3003003003003003002002006002000000000000000006002002000000000000000000000000001000000000000000000000000000000000,35⟩,
  ⟨[16,12,9],0x804018080280c,0x2bd003003003003002003006006002000000002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,36⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,12,10],0x3014070280d,0x3003003003003006002000002002000000000000000006002000000000000000000000000000001000000000000000000000000000000000,37⟩,
  ⟨[16,12,11],0x3014070280d,0xd50030032bc00300300300200300200200000000000000300600200000000000000000000007a000001000000000000000000000000000000,38⟩,
  ⟨[16,12,12],0x14070240c,0x2bb2ba003003003003003006002000000000003006000000000000000000000001000001000000000000000000000000000,39⟩,
  ⟨[16,13,8],0x804018080280c,0x2b9003003003002002003002002002000000002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[16,13,9],0x804018080280c,0x2b8003003003003003003003003006002000003002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[16,13,10],0x3014070280d,0xd50030032b700300300300200600200200000000000000300200200000000000000000000007a000000000000000000000000000000000000,42⟩,
  ⟨[16,13,11],0x3014070240b,0x2b60d42b50d32b42b3003003003003002002000000000003002000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[16,13,12],0x10060240c,0xd10d00d20030030030060020000002b2003002000000000000000000079000000000000000000000000000000000,44⟩,
  ⟨[16,13,13],0x10060200b,0x2b12b02af0cf2ae0030060060020002ad003001000000000000000001000000000000000000000000000000,45⟩,
  ⟨[16,14,8],0x804018080280c,0x3003003003003002003003002002002000002002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,9],0x3014070280d,0x3003003003003003002002003002002000000000000003002000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[16,14,10],0x3014070240b,0x2ac0d40030d32ab003003003003003006002000000000006002000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[16,14,11],0x10060240c,0x2aa2a90d2003003003002002000000003006002000000000000000000066000000000000000000000000000000000,49⟩,
  ⟨[16,14,12],0x8050200b,0x2a82a7003006002002000003001002000000000000000066000000000000000000000000000000,50⟩,
  ⟨[16,14,13],0xc050200b,0x2a62a50912a42a30030020022a20060010020000000000002a1001000000000000000000000000000,51⟩,
  ⟨[16,14,14],0x40501c0a,0x2a029f29e003003002003006001002000000000001001000000000000000000000000,52⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,15,7],0x804018080280c,0x3003003003003002003003002002002000003002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[16,15,8],0x3014070280d,0x3003003003003002002002002002000000000000000003002000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[16,15,9],0x14070240c,0xcd003003002002003003002002000000000003002000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[16,15,10],0x10060240c,0xd10d0003003003003006002000000003006002000000000000000000079000000000000000000000000000000000,56⟩,
  ⟨[16,15,11],0x2010060200b,0x29d0b329c29b29a0cf299003006002000000002001000000000000000000001000000000000000000000000000000,57⟩,
  ⟨[16,15,12],0xc050200b,0x2980cc091297003006002000296006001002000000000000295000000000000000000000000000000,58⟩,
  ⟨[16,15,13],0xc0501c0a,0x294293003292291003003002003006000000000000000001001000000000000000000000000,59⟩,
  ⟨[16,15,14],0x40401c0a,0xce29028f003003003006001001000000000001001000000000000000000000000,60⟩,
  ⟨[16,15,15],0x40401c0a,0xcb28e28d28c09028b003006001000000000001001001000000000000000000000,61⟩,
  ⟨[16,16,7],0x4018080280c,0x28a003003003289003003002002002288003002002000000000000003002000000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[16,16,8],0x3014070240b,0x2870030030cd003003002002003003002002000000000003002000000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[16,16,9],0x10060240c,0x286003003002003003002002000000285003002000000000000000000000000000000000000000000000000000000,64⟩,
  ⟨[16,16,10],0x10060200b,0x284283282003281003006002000000002001000000000000000000000000000000000000000000000000000,65⟩,
  ⟨[16,16,11],0xc050200b,0x2800cc09127f00300600200027e00200000000000000000027d000000000000000000000000000000,66⟩,
  ⟨[16,16,12],0x40501c0a,0x30b4003003006002003002000000000000000001000000000000000000000000000,67⟩,
  ⟨[16,16,13],0x40501c0a,0x27c27b27a279003003278003002000000000000001001000000000000000000000000,68⟩]
def gateData25 : Array RowGate := #[
  ⟨[16,16,14],0x40401c0a,0xcb277276275003274003006001000000000001001001000000000000000000000,69⟩,
  ⟨[16,16,15],0x30180a,0x27327227127000300600200000026f001001000000000000000000000,70⟩,
  ⟨[16,16,16],0x301809,0x26e26d26c26b26a003001000000269001001000000000000000000,71⟩,
  ⟨[17,10,10],0x804018080280c,0x3003003003002002003002002002000000001002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[17,11,9],0x804018080280c,0x3003003003002002003002002002000000001002002000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[17,11,10],0x4018080280c,0x268003003002003003006002002000002001002000000000000000002000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[17,11,11],0x3014070280d,0xca0030032670030030020020060060000000000000000030020020000000000000000000000c9001000000000000000000000000000000000,35⟩,
  ⟨[17,12,9],0x4018080280c,0x3003003002003006006002002000002006002000000000000000002000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[17,12,10],0x3014070280d,0xca0030030030030060020020020010000000000000000030020000000000000000000000000c9001000000000000000000000000000000000,37⟩,
  ⟨[17,12,11],0x14070240c,0x266265003003002003002002000000000000006002000000000000000000000066001000000000000000000000000000000,38⟩,
  ⟨[17,12,12],0x10060240c,0x264003003003003006002000000000003006000000000000000000000001001001000000000000000000000000000,39⟩,
  ⟨[17,13,8],0x4018080280c,0x3003002002003003002002002000002002000000000000000000002000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[17,13,9],0x4018080280c,0x263003003003262003003006002002003002006000000000000000002000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[17,13,10],0x14070240c,0x261260003003002006002002000000000000002002000000000000000000000066000000000000000000000000000000000,42⟩,
  ⟨[17,13,11],0x10060240c,0x25f0a6003003003002002000000000003002000000000000000000000001001000000000000000000000000000000,43⟩,
  ⟨[17,13,12],0x10060200b,0xc70c60c8003003003006002000000003002000000000000000000001001000000000000000000000000000,44⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,13,13],0x40501c0a,0xc5003003006002000003006000000000000000001001000000000000000000000000,45⟩,
  ⟨[17,14,8],0x3014070280d,0x3003002003003002002002002002000000000000000002000000000000000000000000000075000000000000000000000000000000000000,46⟩,
  ⟨[17,14,9],0x3014070240b,0x25e00300325d003003002002003002002000000000000002000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[17,14,10],0x10060240c,0x25c003003003003006002000000000006002000000000000000000000001001000000000000000000000000000000,48⟩,
  ⟨[17,14,11],0x10060200b,0x25b25a0c8003003003002002000000006002000000000000000000001001000000000000000000000000000,49⟩,
  ⟨[17,14,12],0x8040000000000000000000000c060200a,0x259024018007007007258257256255003003002002000003006002000000000000000001001000000000000000000000000,50⟩,
  ⟨[17,14,13],0x40501c0a,0x78254253003002002003006002000000000000001001000000000000000000000000,51⟩,
  ⟨[17,14,14],0x40501c0a,0x25225125024f00300224e00300100200000000024d001001000000000000000000000,52⟩,
  ⟨[17,15,7],0x4018080280c,0x24c00300300224b003003002002002003002002000000000000000002000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[17,15,8],0x3014070240b,0x24a003003249003003002002002002000000000000000002000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[17,15,9],0x10060240c,0x3003003002003002002000000000003002000000000000000000000001000000000000000000000000000000000,55⟩,
  ⟨[17,15,10],0x10060200b,0xc70c6003003003003006002000000006002000000000000000000001000000000000000000000000000000,56⟩,
  ⟨[17,15,11],0x10060200a,0x2482472460c5245003003002000000003006000000000000000000001000000000000000000000000000,57⟩,
  ⟨[17,15,12],0x40501c0a,0x78244003003002000003006002000000000000000001000000000000000000000000,58⟩,
  ⟨[17,15,13],0x40501c0a,0x8f243242241003002240003002000000000000001001001000000000000000000000,59⟩,
  ⟨[17,15,14],0x40401c0a,0x7723f23e23d00323c00600100100000000023b001000000000000000000000000,60⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,15,15],0x40401c0a,0x7723a239238090237003006001002000000001001001000000000000000000000,61⟩,
  ⟨[17,16,7],0x3014070240b,0x236003003235003003002002234002002000000000000002000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[17,16,8],0x10060240c,0x3003003002003002002000000000003002000000000000000000000001000000000000000000000000000000000,63⟩,
  ⟨[17,16,9],0x10060200b,0x233003003003003003002002000000003002000000000000000000001000000000000000000000000000000,64⟩,
  ⟨[17,16,10],0x40501c0a,0x3003003002000000006000000000000000000001000000000000000000000000000,65⟩,
  ⟨[17,16,11],0x40501c0a,0x78232003003002000003002000000000000000000001000000000000000000000000,66⟩,
  ⟨[17,16,12],0x40501c0a,0x5e23123000300600222f003002000000000000001000000000000000000000000000,67⟩,
  ⟨[17,16,13],0x40401c0a,0xc422e22d22c00322b22a006002000000000229001000000000000000000000000,68⟩,
  ⟨[17,16,14],0x30180a,0x228227003003006001002000000001001001000000000000000000000,69⟩,
  ⟨[17,16,15],0x201408,0x226090003006001000000001000000000000000000000,70⟩,
  ⟨[17,16,16],0x7,0x1000000000000000000,71⟩,
  ⟨[17,17,6],0x3014070240b,0x225003003224003003002002223222003002002000000002000000000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[17,17,7],0x3014070240b,0x22100300322000300300300221f003002002000000000002002000000000000000000000000000000000000000000000000000000,73⟩,
  ⟨[17,17,8],0x10060200b,0x21e003003003003003002002000000002000000000000000000000000000000000000000000000000000000,74⟩,
  ⟨[17,17,9],0x40501c0a,0x3003003002002000003000000000000000000000000000000000000000000000000,75⟩,
  ⟨[17,17,10],0x40501c0a,0x7821d003003002000003002000000000000000000000000000000000000000000000,76⟩]
def gateData28 : Array RowGate := #[
  ⟨[17,17,11],0x40501c0a,0x8f21c21b00300600221a003002000000000000000000000000000000000000000000,77⟩,
  ⟨[17,17,12],0x40401c0a,0xc4219218003002217216006000000000000215000000000000000000000000000,78⟩,
  ⟨[17,17,13],0x40401c0a,0x77214213212003211210003006000000000001001001000000000000000000000,79⟩,
  ⟨[17,17,14],0x201408,0x20f077003006001000000001000000000000000000000,80⟩,
  ⟨[17,17,15],0x7,0x1000000000000000000,81⟩,
  ⟨[17,17,16],0x7,0x1000000000000000000,82⟩,
  ⟨[17,17,17],0x6,0x1000000000000000,83⟩,
  ⟨[18,10,10],0x4018080280c,0xc300300300220e002002002000000006002000000000000000000001002000000000000000000000000001000000000000000000000000000000000,32⟩,
  ⟨[18,11,9],0x4018080280c,0xc300300300220d002002002000000006002002000000000000000006002000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[18,11,10],0x3014070280d,0x300300300300300600200000600200000000000000000600200000000000000000000000020c000000000000000000000000000000000000,34⟩,
  ⟨[18,11,11],0x3014070240b,0xc200300320b003003003002003006002000000000000006001000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[18,12,9],0x4018080280c,0x3003003003003003006006002000003006002000000000000000006002000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[18,12,10],0x3014070240b,0xc2003003003003003006002006006002000000000000006002000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[18,12,11],0x10060240c,0x20a0030030030030020020000000000030060020000000000000000000c1001000000000000000000000000000000,38⟩,
  ⟨[18,12,12],0x10060200a,0x209208003003003003002002000000003000000000000000000000001000000000000000000000000000,39⟩,
  ⟨[18,13,8],0x4018080280c,0x3003003002003003002002002000003002002000000000000000006002000000000000000000000000000000000000000000000000000000000000,40⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,13,9],0x3014070240b,0x3003003003003003002002003006002000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[18,13,10],0x10060240c,0x2070030030030060020020000000000020060000000000000000000000c1000000000000000000000000000000000,42⟩,
  ⟨[18,13,11],0x10060200a,0x206205204003003003002002000000002000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[18,13,12],0x40501c0a,0xc0003006002000000002000000000000000000001000000000000000000000000000,44⟩,
  ⟨[18,13,13],0x40501c0a,0xbe203003006002000202006000000000000000001001000000000000000000000000,45⟩,
  ⟨[18,14,8],0x3014070240b,0x3003003003003002002002003002000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[18,14,9],0x10060240c,0x3003002002003002002000000000002000000000000000000000000001000000000000000000000000000000000,47⟩,
  ⟨[18,14,10],0x10060200a,0x201200003003003003002000000000002000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[18,14,11],0x40501c0a,0xc0003006002000000002000000000000000000001000000000000000000000000000,49⟩,
  ⟨[18,14,12],0x40501c0a,0x1ff1fe0030060020000060020000000000000000bf001000000000000000000000000,50⟩,
  ⟨[18,14,13],0x40501c0a,0x761fd1fc003003002003006002000000000000001001000000000000000000000000,51⟩,
  ⟨[18,14,14],0x8,0x1000000000000000000000,52⟩,
  ⟨[18,15,7],0x3014070240b,0x3003003003003002002002003002002000000000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[18,15,8],0x10060240c,0x3003002002003002000000000000002000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[18,15,9],0x10060200a,0xbd003003002003003002000000000002000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[18,15,10],0x40501c0a,0x3003006002000000002000000000000000000000000000000000000000000000000,56⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,15,11],0x40501c0a,0xbe1fb003006002000006000000000000000000001000000000000000000000000000,57⟩,
  ⟨[18,15,12],0x40501c0a,0x761fa003003006002003006002000000000000001001000000000000000000000000,58⟩,
  ⟨[18,15,13],0x8,0x1000000000000000000000,59⟩,
  ⟨[18,15,14],0x7,0x0,60⟩,
  ⟨[18,15,15],0x7,0x1000000000000000000,61⟩,
  ⟨[18,16,7],0x3014070240b,0x1f90030031f80030030020021f7003002002000000000002000000000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[18,16,8],0x10060200a,0xbd003003002003003002000000000002000000000000000000000000000000000000000000000000000,63⟩,
  ⟨[18,16,9],0x10060200a,0x1f61f50030031f40030060020000001f3002000000000000000000000000000000000000000000000000,64⟩,
  ⟨[18,16,10],0x40501c0a,0x1f21f10030060020000060000000000000000000bc000000000000000000000000000,65⟩,
  ⟨[18,16,11],0x40501c0a,0x761f0003003006002003002000000000000000001001000000000000000000000000,66⟩,
  ⟨[18,16,12],0x8,0x0,67⟩,
  ⟨[18,16,13],0x7,0x0,68⟩,
  ⟨[18,16,14],0x7,0x0,69⟩,
  ⟨[18,16,15],0x7,0x1000000000000000000,70⟩,
  ⟨[18,16,16],0x7,0x1001000000000000000,71⟩,
  ⟨[18,17,6],0x3014070240b,0x1ef0030031ee0030030020021ed1ec003002002000000002000000000000000000000000000000000000000000000000000000000,72⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,17,7],0x10060200a,0x1eb0030030021ea003002002000000002000000000000000000000000000000000000000000000000000,73⟩,
  ⟨[18,17,8],0x10060200a,0x1e91e80030031e7003006002002000002000000000000000000000000000000000000000000000000000,74⟩,
  ⟨[18,17,9],0x40501c0a,0x31e60030060020001e5000000000000000000000000000000000000000000000000,75⟩,
  ⟨[18,17,10],0x40501c0a,0x761e4003003006002003002000000000000000001000000000000000000000000000,76⟩,
  ⟨[18,17,11],0x8,0x0,77⟩,
  ⟨[18,17,12],0x7,0x0,78⟩,
  ⟨[18,17,13],0x7,0x0,79⟩,
  ⟨[18,17,14],0x7,0x1000000000000000000,80⟩,
  ⟨[18,17,15],0x7,0x1001000000000000000,81⟩,
  ⟨[18,17,16],0x6,0x0,82⟩,
  ⟨[18,17,17],0x6,0x1000000000000000,83⟩,
  ⟨[18,18,6],0x10060200a,0x1e31e20030021e11e0003002002000002000000000000000000000000000000000000000000000000000,84⟩,
  ⟨[18,18,7],0x10060200a,0x1df1de0030031dd1dc003002002000002000000000000000000000000000000000000000000000000000,85⟩,
  ⟨[18,18,8],0x40501c0a,0x31db1da003002002002000000000000000000000000000000000000000000000000,86⟩,
  ⟨[18,18,9],0x40501c0a,0x31d91d80030030021d7002000000000000000001000000000000000000000000000,87⟩,
  ⟨[18,18,10],0x8,0x0,88⟩]
def gateData32 : Array RowGate := #[
  ⟨[18,18,11],0x7,0x0,89⟩,
  ⟨[18,18,12],0x7,0x0,90⟩,
  ⟨[18,18,13],0x7,0x1000000000000000000,91⟩,
  ⟨[18,18,14],0x7,0x1000000000000000000,92⟩,
  ⟨[18,18,15],0x6,0x0,93⟩,
  ⟨[18,18,16],0x6,0x1000000000000000,94⟩,
  ⟨[18,18,17],0x6,0x1001000000000000,95⟩,
  ⟨[18,18,18],0x6,0x1001000000000000,96⟩,
  ⟨[19,10,10],0x4018080280c,0xbb0030030021d6003002002002000006002000000000000000000006002000000000000000000000000001000000000000000000000000000000000,32⟩,
  ⟨[19,11,9],0x4018080280c,0xbb0030030021d5006002002002000003002002000000000000000003002000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[19,11,10],0x3014070240b,0x1d4003003003003006002002006002000000000000000002000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[19,11,11],0x10060200a,0x1d3003003002006002000000000000001000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[19,12,9],0x3014070240b,0x3003003003006006002000006002000000000000000002000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[19,12,10],0x10060200a,0x3003006002006002000000000000002000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[19,12,11],0x10060200a,0x1d2003003003003002002000000000006002000000000000000000001000000000000000000000000000,38⟩,
  ⟨[19,12,12],0x8,0x0,39⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,13,8],0x3014070240b,0x3003002003003002002002002002000000000000000002000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[19,13,9],0x10060200a,0x3003002002006002000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[19,13,10],0x10060200a,0x1d1003003003006002002000000000006000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[19,13,11],0x8,0x0,43⟩,
  ⟨[19,13,12],0x8,0x0,44⟩,
  ⟨[19,13,13],0x8,0x0,45⟩,
  ⟨[19,14,8],0x10060200a,0x3003002002002000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[19,14,9],0x10060200a,0x3003003002003002002000000000002000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[19,14,10],0x8,0x0,48⟩,
  ⟨[19,14,11],0x8,0x0,49⟩,
  ⟨[19,14,12],0x8,0x0,50⟩,
  ⟨[19,14,13],0x8,0x0,51⟩,
  ⟨[19,14,14],0x7,0x0,52⟩,
  ⟨[19,15,7],0x10060200a,0x3003002002002002000000000000000000000000000000000000000000000000000000000000000000,53⟩,
  ⟨[19,15,8],0x10060200a,0x3003003002003002000000000000002000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[19,15,9],0x8,0x0,55⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,15,10],0x8,0x0,56⟩,
  ⟨[19,15,11],0x8,0x0,57⟩,
  ⟨[19,15,12],0x8,0x0,58⟩,
  ⟨[19,15,13],0x7,0x0,59⟩,
  ⟨[19,15,14],0x7,0x0,60⟩,
  ⟨[19,15,15],0x7,0x1000000000000000000,61⟩,
  ⟨[19,16,7],0x10060200a,0x3003003002003002002000000000002000000000000000000000000000000000000000000000000000,62⟩,
  ⟨[19,16,8],0x8,0x0,63⟩,
  ⟨[19,16,9],0x8,0x0,64⟩,
  ⟨[19,16,10],0x8,0x0,65⟩,
  ⟨[19,16,11],0x8,0x0,66⟩,
  ⟨[19,16,12],0x7,0x0,67⟩,
  ⟨[19,16,13],0x7,0x0,68⟩,
  ⟨[19,16,14],0x7,0x0,69⟩,
  ⟨[19,16,15],0x7,0x1000000000000000000,70⟩,
  ⟨[19,16,16],0x6,0x1000000000000000,71⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,17,6],0x10060200a,0x30030030021d0003002002000000002000000000000000000000000000000000000000000000000000,72⟩,
  ⟨[19,17,7],0x8,0x0,73⟩,
  ⟨[19,17,8],0x8,0x0,74⟩,
  ⟨[19,17,9],0x8,0x0,75⟩,
  ⟨[19,17,10],0x8,0x0,76⟩,
  ⟨[19,17,11],0x7,0x0,77⟩,
  ⟨[19,17,12],0x7,0x0,78⟩,
  ⟨[19,17,13],0x7,0x0,79⟩,
  ⟨[19,17,14],0x7,0x1000000000000000000,80⟩,
  ⟨[19,17,15],0x6,0x1000000000000000,81⟩,
  ⟨[19,17,16],0x6,0x1000000000000000,82⟩,
  ⟨[19,17,17],0x6,0x1001000000000000,83⟩,
  ⟨[19,18,6],0x8,0x0,84⟩,
  ⟨[19,18,7],0x8,0x0,85⟩,
  ⟨[19,18,8],0x8,0x0,86⟩,
  ⟨[19,18,9],0x8,0x0,87⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,18,10],0x7,0x0,88⟩,
  ⟨[19,18,11],0x7,0x0,89⟩,
  ⟨[19,18,12],0x7,0x0,90⟩,
  ⟨[19,18,13],0x7,0x1000000000000000000,91⟩,
  ⟨[19,18,14],0x6,0x0,92⟩,
  ⟨[19,18,15],0x6,0x1000000000000000,93⟩,
  ⟨[19,18,16],0x6,0x1001000000000000,94⟩,
  ⟨[19,18,17],0x6,0x1001000000000000,95⟩,
  ⟨[19,18,18],0x5,0x1000000000000,96⟩,
  ⟨[19,19,6],0x8,0x0,97⟩,
  ⟨[19,19,7],0x8,0x0,98⟩,
  ⟨[19,19,8],0x8,0x0,99⟩,
  ⟨[19,19,9],0x7,0x0,100⟩,
  ⟨[19,19,10],0x7,0x0,101⟩,
  ⟨[19,19,11],0x7,0x0,102⟩,
  ⟨[19,19,12],0x7,0x0,103⟩]
def gateData37 : Array RowGate := #[
  ⟨[19,19,13],0x6,0x0,104⟩,
  ⟨[19,19,14],0x6,0x1000000000000000,105⟩,
  ⟨[19,19,15],0x6,0x1000000000000000,106⟩,
  ⟨[19,19,16],0x6,0x1000000000000000,107⟩,
  ⟨[19,19,17],0x5,0x1000000000000,108⟩,
  ⟨[19,19,18],0x5,0x1000000000000,109⟩,
  ⟨[19,19,19],0x5,0x1001000000000,110⟩,
  ⟨[20,10,10],0x9,0x0,32⟩,
  ⟨[20,11,9],0x9,0x0,33⟩,
  ⟨[20,11,10],0x9,0x0,34⟩,
  ⟨[20,11,11],0x9,0x0,35⟩,
  ⟨[20,12,9],0x9,0x0,36⟩,
  ⟨[20,12,10],0x9,0x0,37⟩,
  ⟨[20,12,11],0x8,0x0,38⟩,
  ⟨[20,12,12],0x8,0x0,39⟩,
  ⟨[20,13,8],0x9,0x0,40⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,13,9],0x9,0x0,41⟩,
  ⟨[20,13,10],0x8,0x0,42⟩,
  ⟨[20,13,11],0x8,0x0,43⟩,
  ⟨[20,13,12],0x8,0x0,44⟩,
  ⟨[20,13,13],0x8,0x0,45⟩,
  ⟨[20,14,8],0x9,0x0,46⟩,
  ⟨[20,14,9],0x8,0x0,47⟩,
  ⟨[20,14,10],0x8,0x0,48⟩,
  ⟨[20,14,11],0x8,0x0,49⟩,
  ⟨[20,14,12],0x8,0x0,50⟩,
  ⟨[20,14,13],0x7,0x0,51⟩,
  ⟨[20,14,14],0x7,0x0,52⟩,
  ⟨[20,15,7],0x9,0x0,53⟩,
  ⟨[20,15,8],0x8,0x0,54⟩,
  ⟨[20,15,9],0x8,0x0,55⟩,
  ⟨[20,15,10],0x8,0x0,56⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,15,11],0x8,0x0,57⟩,
  ⟨[20,15,12],0x7,0x0,58⟩,
  ⟨[20,15,13],0x7,0x0,59⟩,
  ⟨[20,15,14],0x7,0x0,60⟩,
  ⟨[20,15,15],0x7,0x1000000000000000000,61⟩,
  ⟨[20,16,7],0x8,0x0,62⟩,
  ⟨[20,16,8],0x8,0x0,63⟩,
  ⟨[20,16,9],0x8,0x0,64⟩,
  ⟨[20,16,10],0x8,0x0,65⟩,
  ⟨[20,16,11],0x7,0x0,66⟩,
  ⟨[20,16,12],0x7,0x0,67⟩,
  ⟨[20,16,13],0x7,0x0,68⟩,
  ⟨[20,16,14],0x7,0x0,69⟩,
  ⟨[20,16,15],0x6,0x0,70⟩,
  ⟨[20,16,16],0x6,0x1000000000000000,71⟩,
  ⟨[20,17,6],0x8,0x0,72⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,17,7],0x8,0x0,73⟩,
  ⟨[20,17,8],0x8,0x0,74⟩,
  ⟨[20,17,9],0x8,0x0,75⟩,
  ⟨[20,17,10],0x7,0x0,76⟩,
  ⟨[20,17,11],0x7,0x0,77⟩,
  ⟨[20,17,12],0x7,0x0,78⟩,
  ⟨[20,17,13],0x7,0x0,79⟩,
  ⟨[20,17,14],0x6,0x0,80⟩,
  ⟨[20,17,15],0x6,0x1000000000000000,81⟩,
  ⟨[20,17,16],0x6,0x1000000000000000,82⟩,
  ⟨[20,17,17],0x6,0x1001000000000000,83⟩,
  ⟨[20,18,6],0x8,0x0,84⟩,
  ⟨[20,18,7],0x8,0x0,85⟩,
  ⟨[20,18,8],0x8,0x0,86⟩,
  ⟨[20,18,9],0x7,0x0,87⟩,
  ⟨[20,18,10],0x7,0x0,88⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,18,11],0x7,0x0,89⟩,
  ⟨[20,18,12],0x7,0x0,90⟩,
  ⟨[20,18,13],0x6,0x0,91⟩,
  ⟨[20,18,14],0x6,0x0,92⟩,
  ⟨[20,18,15],0x6,0x1000000000000000,93⟩,
  ⟨[20,18,16],0x6,0x1001000000000000,94⟩,
  ⟨[20,18,17],0x5,0x1000000000000,95⟩,
  ⟨[20,18,18],0x5,0x1001000000000,96⟩,
  ⟨[20,19,6],0x8,0x0,97⟩,
  ⟨[20,19,7],0x8,0x0,98⟩,
  ⟨[20,19,8],0x7,0x0,99⟩,
  ⟨[20,19,9],0x7,0x0,100⟩,
  ⟨[20,19,10],0x7,0x0,101⟩,
  ⟨[20,19,11],0x7,0x0,102⟩,
  ⟨[20,19,12],0x6,0x0,103⟩,
  ⟨[20,19,13],0x6,0x0,104⟩]
def gateData42 : Array RowGate := #[
  ⟨[20,19,14],0x6,0x1000000000000000,105⟩,
  ⟨[20,19,15],0x6,0x1000000000000000,106⟩,
  ⟨[20,19,16],0x5,0x1000000000000,107⟩,
  ⟨[20,19,17],0x5,0x1000000000000,108⟩,
  ⟨[20,19,18],0x5,0x1000000000000,109⟩,
  ⟨[20,19,19],0x5,0x1001000000000,110⟩,
  ⟨[20,20,5],0x8,0x0,111⟩,
  ⟨[20,20,6],0x8,0x0,112⟩,
  ⟨[20,20,7],0x7,0x0,113⟩,
  ⟨[20,20,8],0x7,0x0,114⟩,
  ⟨[20,20,9],0x7,0x0,115⟩,
  ⟨[20,20,10],0x7,0x0,116⟩,
  ⟨[20,20,11],0x6,0x0,117⟩,
  ⟨[20,20,12],0x6,0x0,118⟩,
  ⟨[20,20,13],0x6,0x0,119⟩,
  ⟨[20,20,14],0x6,0x1000000000000000,120⟩]
def gateData43 : Array RowGate := #[
  ⟨[20,20,15],0x5,0x0,121⟩,
  ⟨[20,20,16],0x5,0x1000000000000,122⟩,
  ⟨[20,20,17],0x5,0x1000000000000,123⟩,
  ⟨[20,20,18],0x5,0x1001000000000,124⟩,
  ⟨[20,20,19],0x5,0x26001000000000,125⟩,
  ⟨[21,10,10],0x9,0x0,32⟩,
  ⟨[21,11,9],0x9,0x0,33⟩,
  ⟨[21,11,10],0x9,0x0,34⟩,
  ⟨[21,11,11],0x8,0x0,35⟩,
  ⟨[21,12,9],0x9,0x0,36⟩,
  ⟨[21,12,10],0x8,0x0,37⟩,
  ⟨[21,12,11],0x8,0x0,38⟩,
  ⟨[21,12,12],0x8,0x0,39⟩,
  ⟨[21,13,8],0x9,0x0,40⟩,
  ⟨[21,13,9],0x8,0x0,41⟩,
  ⟨[21,13,10],0x8,0x0,42⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,13,11],0x8,0x0,43⟩,
  ⟨[21,13,12],0x8,0x0,44⟩,
  ⟨[21,13,13],0x7,0x0,45⟩,
  ⟨[21,14,8],0x8,0x0,46⟩,
  ⟨[21,14,9],0x8,0x0,47⟩,
  ⟨[21,14,10],0x8,0x0,48⟩,
  ⟨[21,14,11],0x8,0x0,49⟩,
  ⟨[21,14,12],0x7,0x0,50⟩,
  ⟨[21,14,13],0x7,0x0,51⟩,
  ⟨[21,14,14],0x7,0x0,52⟩,
  ⟨[21,15,7],0x8,0x0,53⟩,
  ⟨[21,15,8],0x8,0x0,54⟩,
  ⟨[21,15,9],0x8,0x0,55⟩,
  ⟨[21,15,10],0x8,0x0,56⟩,
  ⟨[21,15,11],0x7,0x0,57⟩,
  ⟨[21,15,12],0x7,0x0,58⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,15,13],0x7,0x0,59⟩,
  ⟨[21,15,14],0x7,0x1000000000000000000,60⟩,
  ⟨[21,15,15],0x6,0x1000000000000000,61⟩,
  ⟨[21,16,7],0x8,0x0,62⟩,
  ⟨[21,16,8],0x8,0x0,63⟩,
  ⟨[21,16,9],0x8,0x0,64⟩,
  ⟨[21,16,10],0x7,0x0,65⟩,
  ⟨[21,16,11],0x7,0x0,66⟩,
  ⟨[21,16,12],0x7,0x0,67⟩,
  ⟨[21,16,13],0x7,0x1000000000000000000,68⟩,
  ⟨[21,16,14],0x6,0x0,69⟩,
  ⟨[21,16,15],0x6,0x0,70⟩,
  ⟨[21,16,16],0x6,0x1000000000000000,71⟩,
  ⟨[21,17,6],0x8,0x0,72⟩,
  ⟨[21,17,7],0x8,0x0,73⟩,
  ⟨[21,17,8],0x8,0x0,74⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,17,9],0x7,0x0,75⟩,
  ⟨[21,17,10],0x7,0x0,76⟩,
  ⟨[21,17,11],0x7,0x0,77⟩,
  ⟨[21,17,12],0x7,0x0,78⟩,
  ⟨[21,17,13],0x6,0x0,79⟩,
  ⟨[21,17,14],0x6,0x0,80⟩,
  ⟨[21,17,15],0x6,0x1000000000000000,81⟩,
  ⟨[21,17,16],0x6,0x1000000000000000,82⟩,
  ⟨[21,17,17],0x5,0x1000000000000,83⟩,
  ⟨[21,18,6],0x8,0x0,84⟩,
  ⟨[21,18,7],0x8,0x0,85⟩,
  ⟨[21,18,8],0x7,0x0,86⟩,
  ⟨[21,18,9],0x7,0x0,87⟩,
  ⟨[21,18,10],0x7,0x0,88⟩,
  ⟨[21,18,11],0x7,0x0,89⟩,
  ⟨[21,18,12],0x6,0x0,90⟩]
def gateData47 : Array RowGate := #[
  ⟨[21,18,13],0x6,0x0,91⟩,
  ⟨[21,18,14],0x6,0x0,92⟩,
  ⟨[21,18,15],0x6,0x1000000000000000,93⟩,
  ⟨[21,18,16],0x5,0x1000000000000,94⟩,
  ⟨[21,18,17],0x5,0x1000000000000,95⟩,
  ⟨[21,18,18],0x5,0x1001000000000,96⟩,
  ⟨[21,19,6],0x8,0x0,97⟩,
  ⟨[21,19,7],0x7,0x0,98⟩,
  ⟨[21,19,8],0x7,0x0,99⟩,
  ⟨[21,19,9],0x7,0x0,100⟩,
  ⟨[21,19,10],0x7,0x0,101⟩,
  ⟨[21,19,11],0x6,0x0,102⟩,
  ⟨[21,19,12],0x6,0x0,103⟩,
  ⟨[21,19,13],0x6,0x0,104⟩,
  ⟨[21,19,14],0x6,0x1000000000000000,105⟩,
  ⟨[21,19,15],0x5,0x0,106⟩]
def gateData48 : Array RowGate := #[
  ⟨[21,19,16],0x5,0x1000000000000,107⟩,
  ⟨[21,19,17],0x5,0x1000000000000,108⟩,
  ⟨[21,20,5],0x8,0x0,111⟩,
  ⟨[21,20,6],0x7,0x0,112⟩,
  ⟨[21,20,7],0x7,0x0,113⟩,
  ⟨[21,20,8],0x7,0x0,114⟩,
  ⟨[21,20,9],0x7,0x0,115⟩,
  ⟨[21,20,10],0x6,0x0,116⟩,
  ⟨[21,20,11],0x6,0x0,117⟩,
  ⟨[21,20,12],0x6,0x0,118⟩,
  ⟨[21,20,13],0x6,0x0,119⟩,
  ⟨[21,20,14],0x5,0x0,120⟩,
  ⟨[21,20,15],0x5,0x0,121⟩,
  ⟨[21,20,16],0x5,0x1000000000000,122⟩,
  ⟨[21,21,5],0x7,0x0,127⟩,
  ⟨[21,21,6],0x7,0x0,128⟩]
def gateData49 : Array RowGate := #[
  ⟨[21,21,7],0x7,0x0,129⟩,
  ⟨[21,21,8],0x7,0x0,130⟩,
  ⟨[21,21,9],0x6,0x0,131⟩,
  ⟨[21,21,10],0x6,0x0,132⟩,
  ⟨[21,21,11],0x6,0x0,133⟩,
  ⟨[21,21,12],0x6,0x0,134⟩,
  ⟨[21,21,13],0x5,0x0,135⟩,
  ⟨[21,21,14],0x5,0x0,136⟩,
  ⟨[21,21,15],0x5,0x1000000000000,137⟩,
  ⟨[22,10,10],0x9,0x0,32⟩,
  ⟨[22,11,9],0x9,0x0,33⟩,
  ⟨[22,11,10],0x8,0x0,34⟩,
  ⟨[22,11,11],0x8,0x0,35⟩,
  ⟨[22,12,9],0x8,0x0,36⟩,
  ⟨[22,12,10],0x8,0x0,37⟩,
  ⟨[22,12,11],0x8,0x0,38⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,12,12],0x8,0x0,39⟩,
  ⟨[22,13,8],0x8,0x0,40⟩,
  ⟨[22,13,9],0x8,0x0,41⟩,
  ⟨[22,13,10],0x8,0x0,42⟩,
  ⟨[22,13,11],0x8,0x0,43⟩,
  ⟨[22,13,12],0x7,0x0,44⟩,
  ⟨[22,13,13],0x7,0x0,45⟩,
  ⟨[22,14,8],0x8,0x0,46⟩,
  ⟨[22,14,9],0x8,0x0,47⟩,
  ⟨[22,14,10],0x8,0x0,48⟩,
  ⟨[22,14,11],0x7,0x0,49⟩,
  ⟨[22,14,12],0x7,0x0,50⟩,
  ⟨[22,14,13],0x7,0x0,51⟩,
  ⟨[22,14,14],0x7,0x0,52⟩,
  ⟨[22,15,7],0x8,0x0,53⟩,
  ⟨[22,15,8],0x8,0x0,54⟩]
def gateData51 : Array RowGate := #[
  ⟨[22,15,9],0x8,0x0,55⟩,
  ⟨[22,15,10],0x7,0x0,56⟩,
  ⟨[22,15,11],0x7,0x0,57⟩,
  ⟨[22,15,12],0x7,0x0,58⟩,
  ⟨[22,15,13],0x7,0x0,59⟩,
  ⟨[22,15,14],0x6,0x0,60⟩,
  ⟨[22,15,15],0x6,0x1000000000000000,61⟩,
  ⟨[22,16,7],0x8,0x0,62⟩,
  ⟨[22,16,8],0x8,0x0,63⟩,
  ⟨[22,16,9],0x7,0x0,64⟩,
  ⟨[22,16,10],0x7,0x0,65⟩,
  ⟨[22,16,11],0x7,0x0,66⟩,
  ⟨[22,16,12],0x7,0x0,67⟩,
  ⟨[22,16,13],0x6,0x0,68⟩,
  ⟨[22,16,14],0x6,0x0,69⟩,
  ⟨[22,16,15],0x6,0x1000000000000000,70⟩]
def gateData52 : Array RowGate := #[
  ⟨[22,16,16],0x6,0x1001000000000000,71⟩,
  ⟨[22,17,6],0x8,0x0,72⟩,
  ⟨[22,17,7],0x8,0x0,73⟩,
  ⟨[22,17,8],0x7,0x0,74⟩,
  ⟨[22,17,9],0x7,0x0,75⟩,
  ⟨[22,17,10],0x7,0x0,76⟩,
  ⟨[22,17,11],0x7,0x0,77⟩,
  ⟨[22,17,12],0x6,0x0,78⟩,
  ⟨[22,17,13],0x6,0x0,79⟩,
  ⟨[22,17,14],0x6,0x1000000000000000,80⟩,
  ⟨[22,17,15],0x6,0x1000000000000000,81⟩,
  ⟨[22,17,16],0x5,0x0,82⟩,
  ⟨[22,18,6],0x8,0x0,84⟩,
  ⟨[22,18,7],0x7,0x0,85⟩,
  ⟨[22,18,8],0x7,0x0,86⟩,
  ⟨[22,18,9],0x7,0x0,87⟩]
def gateData53 : Array RowGate := #[
  ⟨[22,18,10],0x7,0x0,88⟩,
  ⟨[22,18,11],0x6,0x0,89⟩,
  ⟨[22,18,12],0x6,0x0,90⟩,
  ⟨[22,18,13],0x6,0x0,91⟩,
  ⟨[22,18,14],0x6,0x0,92⟩,
  ⟨[22,18,15],0x5,0x0,93⟩,
  ⟨[22,19,6],0x7,0x0,97⟩,
  ⟨[22,19,7],0x7,0x0,98⟩,
  ⟨[22,19,8],0x7,0x0,99⟩,
  ⟨[22,19,9],0x7,0x0,100⟩,
  ⟨[22,19,10],0x6,0x0,101⟩,
  ⟨[22,19,11],0x6,0x0,102⟩,
  ⟨[22,19,12],0x6,0x0,103⟩,
  ⟨[22,19,13],0x6,0x0,104⟩,
  ⟨[22,19,14],0x5,0x0,105⟩,
  ⟨[22,20,5],0x7,0x0,111⟩]
def gateData54 : Array RowGate := #[
  ⟨[22,20,6],0x7,0x0,112⟩,
  ⟨[22,20,7],0x7,0x0,113⟩,
  ⟨[22,20,8],0x7,0x0,114⟩,
  ⟨[22,20,9],0x6,0x0,115⟩,
  ⟨[22,20,10],0x6,0x0,116⟩,
  ⟨[22,20,11],0x6,0x0,117⟩,
  ⟨[22,20,12],0x6,0x0,118⟩,
  ⟨[22,20,13],0x5,0x0,119⟩,
  ⟨[22,21,5],0x7,0x0,127⟩,
  ⟨[22,21,6],0x7,0x0,128⟩,
  ⟨[22,21,7],0x7,0x0,129⟩,
  ⟨[22,21,8],0x6,0x0,130⟩,
  ⟨[22,21,9],0x6,0x0,131⟩,
  ⟨[22,21,10],0x6,0x0,132⟩,
  ⟨[22,21,11],0x6,0x0,133⟩,
  ⟨[22,21,12],0x5,0x0,134⟩]
def gateData55 : Array RowGate := #[
  ⟨[22,22,5],0x7,0x0,144⟩,
  ⟨[22,22,6],0x7,0x0,145⟩,
  ⟨[22,22,7],0x6,0x0,146⟩,
  ⟨[22,22,8],0x6,0x0,147⟩,
  ⟨[22,22,9],0x6,0x0,148⟩,
  ⟨[22,22,10],0x6,0x0,149⟩,
  ⟨[22,22,11],0x5,0x0,150⟩,
  ⟨[23,10,10],0x8,0x0,32⟩,
  ⟨[23,11,9],0x8,0x0,33⟩,
  ⟨[23,11,10],0x8,0x0,34⟩,
  ⟨[23,11,11],0x8,0x0,35⟩,
  ⟨[23,12,9],0x8,0x0,36⟩,
  ⟨[23,12,10],0x8,0x0,37⟩,
  ⟨[23,12,11],0x8,0x0,38⟩,
  ⟨[23,12,12],0x7,0x0,39⟩,
  ⟨[23,13,8],0x8,0x0,40⟩]
def gateData56 : Array RowGate := #[
  ⟨[23,13,9],0x8,0x0,41⟩,
  ⟨[23,13,10],0x8,0x0,42⟩,
  ⟨[23,13,11],0x7,0x0,43⟩,
  ⟨[23,13,12],0x7,0x0,44⟩,
  ⟨[23,13,13],0x7,0x0,45⟩,
  ⟨[23,14,8],0x8,0x0,46⟩,
  ⟨[23,14,9],0x8,0x0,47⟩,
  ⟨[23,14,10],0x7,0x0,48⟩,
  ⟨[23,14,11],0x7,0x0,49⟩,
  ⟨[23,14,12],0x7,0x0,50⟩,
  ⟨[23,14,13],0x7,0x0,51⟩,
  ⟨[23,14,14],0x6,0x0,52⟩,
  ⟨[23,15,7],0x8,0x0,53⟩,
  ⟨[23,15,8],0x8,0x0,54⟩,
  ⟨[23,15,9],0x7,0x0,55⟩,
  ⟨[23,15,10],0x7,0x0,56⟩]
def gateData57 : Array RowGate := #[
  ⟨[23,15,11],0x7,0x0,57⟩,
  ⟨[23,15,12],0x7,0x0,58⟩,
  ⟨[23,15,13],0x6,0x0,59⟩,
  ⟨[23,15,14],0x6,0x0,60⟩,
  ⟨[23,15,15],0x6,0x1000000000000000,61⟩,
  ⟨[23,16,7],0x8,0x0,62⟩,
  ⟨[23,16,8],0x7,0x0,63⟩,
  ⟨[23,16,9],0x7,0x0,64⟩,
  ⟨[23,16,10],0x7,0x0,65⟩,
  ⟨[23,16,11],0x7,0x0,66⟩,
  ⟨[23,16,12],0x6,0x0,67⟩,
  ⟨[23,16,13],0x6,0x0,68⟩,
  ⟨[23,16,14],0x6,0x0,69⟩,
  ⟨[23,17,6],0x8,0x0,72⟩,
  ⟨[23,17,7],0x7,0x0,73⟩,
  ⟨[23,17,8],0x7,0x0,74⟩]
def gateData58 : Array RowGate := #[
  ⟨[23,17,9],0x7,0x0,75⟩,
  ⟨[23,17,10],0x7,0x0,76⟩,
  ⟨[23,17,11],0x6,0x0,77⟩,
  ⟨[23,17,12],0x6,0x0,78⟩,
  ⟨[23,17,13],0x6,0x0,79⟩,
  ⟨[23,18,6],0x7,0x0,84⟩,
  ⟨[23,18,7],0x7,0x0,85⟩,
  ⟨[23,18,8],0x7,0x0,86⟩,
  ⟨[23,18,9],0x7,0x0,87⟩,
  ⟨[23,18,10],0x6,0x0,88⟩,
  ⟨[23,18,11],0x6,0x0,89⟩,
  ⟨[23,18,12],0x6,0x0,90⟩,
  ⟨[23,19,6],0x7,0x0,97⟩,
  ⟨[23,19,7],0x7,0x0,98⟩,
  ⟨[23,19,8],0x7,0x0,99⟩,
  ⟨[23,19,9],0x6,0x0,100⟩]
def gateData59 : Array RowGate := #[
  ⟨[23,19,10],0x6,0x0,101⟩,
  ⟨[23,19,11],0x6,0x0,102⟩,
  ⟨[23,20,5],0x7,0x0,111⟩,
  ⟨[23,20,6],0x7,0x0,112⟩,
  ⟨[23,20,7],0x7,0x0,113⟩,
  ⟨[23,20,8],0x6,0x0,114⟩,
  ⟨[23,20,9],0x6,0x0,115⟩,
  ⟨[23,20,10],0x6,0x0,116⟩,
  ⟨[23,21,5],0x7,0x0,127⟩,
  ⟨[23,21,6],0x7,0x0,128⟩,
  ⟨[23,21,7],0x6,0x0,129⟩,
  ⟨[23,21,8],0x6,0x0,130⟩,
  ⟨[23,21,9],0x6,0x0,131⟩,
  ⟨[23,22,5],0x7,0x0,144⟩,
  ⟨[23,22,6],0x6,0x0,145⟩,
  ⟨[23,22,7],0x6,0x0,146⟩]
def gateData60 : Array RowGate := #[
  ⟨[23,22,8],0x6,0x0,147⟩,
  ⟨[23,23,5],0x6,0x0,162⟩,
  ⟨[23,23,6],0x6,0x0,163⟩,
  ⟨[23,23,7],0x6,0x0,164⟩,
  ⟨[24,10,10],0x8,0x0,32⟩,
  ⟨[24,11,9],0x8,0x0,33⟩,
  ⟨[24,11,10],0x8,0x0,34⟩,
  ⟨[24,11,11],0x8,0x0,35⟩,
  ⟨[24,12,9],0x8,0x0,36⟩,
  ⟨[24,12,10],0x8,0x0,37⟩,
  ⟨[24,12,11],0x7,0x0,38⟩,
  ⟨[24,12,12],0x7,0x0,39⟩,
  ⟨[24,13,8],0x8,0x0,40⟩,
  ⟨[24,13,9],0x8,0x0,41⟩,
  ⟨[24,13,10],0x7,0x0,42⟩,
  ⟨[24,13,11],0x7,0x0,43⟩]
def gateData61 : Array RowGate := #[
  ⟨[24,13,12],0x7,0x0,44⟩,
  ⟨[24,13,13],0x7,0x0,45⟩,
  ⟨[24,14,8],0x8,0x0,46⟩,
  ⟨[24,14,9],0x7,0x0,47⟩,
  ⟨[24,14,10],0x7,0x0,48⟩,
  ⟨[24,14,11],0x7,0x0,49⟩,
  ⟨[24,14,12],0x7,0x0,50⟩,
  ⟨[24,14,13],0x6,0x0,51⟩,
  ⟨[24,15,7],0x8,0x0,53⟩,
  ⟨[24,15,8],0x7,0x0,54⟩,
  ⟨[24,15,9],0x7,0x0,55⟩,
  ⟨[24,15,10],0x7,0x0,56⟩,
  ⟨[24,15,11],0x7,0x0,57⟩,
  ⟨[24,15,12],0x6,0x0,58⟩,
  ⟨[24,16,7],0x7,0x0,62⟩,
  ⟨[24,16,8],0x7,0x0,63⟩]
def gateData62 : Array RowGate := #[
  ⟨[24,16,9],0x7,0x0,64⟩,
  ⟨[24,16,10],0x7,0x0,65⟩,
  ⟨[24,16,11],0x6,0x0,66⟩,
  ⟨[24,17,6],0x7,0x0,72⟩,
  ⟨[24,17,7],0x7,0x0,73⟩,
  ⟨[24,17,8],0x7,0x0,74⟩,
  ⟨[24,17,9],0x7,0x0,75⟩,
  ⟨[24,17,10],0x6,0x0,76⟩,
  ⟨[24,18,6],0x7,0x0,84⟩,
  ⟨[24,18,7],0x7,0x0,85⟩,
  ⟨[24,18,8],0x7,0x0,86⟩,
  ⟨[24,18,9],0x6,0x0,87⟩,
  ⟨[24,19,6],0x7,0x0,97⟩,
  ⟨[24,19,7],0x7,0x0,98⟩,
  ⟨[24,19,8],0x6,0x0,99⟩,
  ⟨[24,20,5],0x7,0x0,111⟩]
def gateData63 : Array RowGate := #[
  ⟨[24,20,6],0x7,0x0,112⟩,
  ⟨[24,20,7],0x6,0x0,113⟩,
  ⟨[24,21,5],0x7,0x0,127⟩,
  ⟨[24,21,6],0x6,0x0,128⟩,
  ⟨[24,22,5],0x6,0x0,144⟩,
  ⟨[25,10,10],0x8,0x0,32⟩,
  ⟨[25,11,9],0x8,0x0,33⟩,
  ⟨[25,11,10],0x8,0x0,34⟩,
  ⟨[25,11,11],0x7,0x0,35⟩,
  ⟨[25,12,9],0x8,0x0,36⟩,
  ⟨[25,12,10],0x7,0x0,37⟩,
  ⟨[25,12,11],0x7,0x0,38⟩,
  ⟨[25,12,12],0x7,0x0,39⟩,
  ⟨[25,13,8],0x8,0x0,40⟩,
  ⟨[25,13,9],0x7,0x0,41⟩,
  ⟨[25,13,10],0x7,0x0,42⟩]
def gateData64 : Array RowGate := #[
  ⟨[25,13,11],0x7,0x0,43⟩,
  ⟨[25,14,8],0x7,0x0,46⟩,
  ⟨[25,14,9],0x7,0x0,47⟩,
  ⟨[25,14,10],0x7,0x0,48⟩,
  ⟨[25,15,7],0x7,0x0,53⟩,
  ⟨[25,15,8],0x7,0x0,54⟩,
  ⟨[25,15,9],0x7,0x0,55⟩,
  ⟨[25,16,7],0x7,0x0,62⟩,
  ⟨[25,16,8],0x7,0x0,63⟩,
  ⟨[25,17,6],0x7,0x0,72⟩,
  ⟨[25,17,7],0x7,0x0,73⟩,
  ⟨[25,18,6],0x7,0x0,84⟩,
  ⟨[26,10,10],0x8,0x0,32⟩,
  ⟨[26,11,9],0x8,0x0,33⟩,
  ⟨[26,11,10],0x7,0x0,34⟩,
  ⟨[26,12,9],0x7,0x0,36⟩]
def gateData65 : Array RowGate := #[
  ⟨[26,13,8],0x7,0x0,40⟩,
  ⟨[10,10,10,10],0x200000000000000000000000020140700000000000000000403018080280d,0x1d00c1cf1ce1cd02000e00e00e01d01d00e00e00e00c00c003003006002003003006002002002003006002002002000000000002001002000000000000000000000001000000000000000000000000000000000000,285⟩,
  ⟨[11,10,10,10],0x100000000000000000000000020100700000000000000000002014070280c,0x91cc1cb05f03600c00c01d01d00c00c00c00c00c0030030030030020030030030020020020000000001ca006002000000000000000000000001000000000000000000000000000000000,285⟩,
  ⟨[11,11,10,10],0x10100600000000000000000002010070240c,0xba04d05f03600c01d01d00c00c00c00c0030020030020020031c9003002002000000000003002002000000000000000000086001000000000000000000000000000000,286⟩,
  ⟨[11,11,11,9],0x100c0600000000000000000002010070240c,0xba05f03600c01d00c00c00c00c00c0030020030020020031c8003002002000000000003002000000000000000000000086000000000000000000000000000000000,287⟩,
  ⟨[11,11,11,10],0xc050000000000000000000100c060240b,0x4d05f00c01d00c00c00c00c0030030020020030030020020000001c70030020020000000000000001c6000000000000000000000000000000,288⟩,
  ⟨[11,11,11,11],0x8040000000000000000000000c060200b,0x1c504d01d00c00c00c1c40030021c31c20030020020001c10030020020000000000001c0001000000000000000000000000000,289⟩,
  ⟨[12,10,10,10],0x100c0600000000000000000002014070240c,0x1bf03600c00901a00c00c009009009003003003003003003003003006006002000000000006002000002000000000000000001000000000000000000000000000000000,285⟩,
  ⟨[12,11,10,10],0xc0600000000000000000002010060240b,0x3803600c1be01a00c00c009009003003003003003003003006002002000000003002002000000000000000000001000000000000000000000000000000,286⟩,
  ⟨[12,11,11,9],0xc0500000000000000000002010060240b,0x1bd03600c00c00c00c009009003003003003003003003006002002000000003002000000000000000000000000000000000000000000000000000000,287⟩,
  ⟨[12,11,11,10],0x8050000000000000000000100c050200b,0x5f00c1bc00c00c00c0090030030030030030060020020000030020020000000000000001bb000000000000000000000000000000,288⟩,
  ⟨[12,11,11,11],0x4040000000000000000000000c050200b,0x4d01d00c00c00c0b90030031ba00300300200208e0030020020000000000000b8001000000000000000000000000000,289⟩,
  ⟨[12,12,10,10],0x8050000000000000000000100c050200b,0x5f00c01a00c00c00c009003003003003003006002002000006002000000000000000000001000000000000000000000000000000,290⟩,
  ⟨[12,12,11,9],0x8050000000000000000000100c050200b,0x5f00c1b900c00c00c009003003003003003006002002000003002000000000000000000001000000000000000000000000000000,291⟩,
  ⟨[12,12,11,10],0x8050000000000000000000000c050200b,0x4d03601d01d00c00c00c0b90030030030030060020000030060020000000000000000b8001000000000000000000000000000,292⟩,
  ⟨[12,12,11,11],0x404000000000000000000000080401c0a,0x4d01d01d00c00c1b8003003003006000003006002000000000000001001000000000000000000000000,293⟩]
def gateData66 : Array RowGate := #[
  ⟨[12,12,12,9],0x8040000000000000000000000c050200b,0x4d03601d00c00c00c1b70030030030030060020001b60030020000000000000001b5001000000000000000000000000000,294⟩,
  ⟨[12,12,12,10],0x804000000000000000000000080401c0a,0x1b404d01d00c00c00c1b3003003003006000003006002000000000000001001000000000000000000000000,295⟩,
  ⟨[12,12,12,11],0x403000000000000000000000080401c0a,0x1b201d00c00c0a11b11b000300300208e0030060020000000001af001000000000000000000000000,296⟩,
  ⟨[12,12,12,12],0x2000000000000000000000000301809,0xc00c1ae00300208e0030010000000001ad001000000000000000000000,297⟩,
  ⟨[13,10,10,10],0xc0600000000000000000000010070240b,0x3202900901a01a0090090090090030030030031ac0030060020000000001ab006002002000000000000000001000000000000000000000000000000,285⟩,
  ⟨[13,11,10,10],0xc050000000000000000000100c050200b,0x3803200901a0090090090090030030030030060020020000000030010020000000000000001aa001000000000000000000000000000,286⟩,
  ⟨[13,11,11,9],0x80500000000000000000001010060200b,0x3200901a0090090090090031a90030030030b7006002002000000003001002000000000000000000001000000000000000000000000000,287⟩,
  ⟨[13,11,11,10],0x4040000000000000000000000c050200a,0x2901a0090090090b60030030030060020020001a8006001002000000000000000001000000000000000000000000,288⟩,
  ⟨[13,11,11,11],0x3000000000000000000000080501c0a,0x1a0090090030031a7003003002002003006001000000000000001000001000000000000000000000,289⟩,
  ⟨[13,12,10,10],0x8050000000000000000000000c050200a,0x3802901a01a0090090090b5003003003006002002000006001002000000000000000000001000000000000000000000000,290⟩,
  ⟨[13,12,11,9],0x4040000000000000000000000c050200a,0x2901a0090090090b50030030030060020020001a6006002000000000000000000000000000000000000000000000,291⟩,
  ⟨[13,12,11,10],0x40400000000000000000000008050200a,0x3801a01a009009003003003003006002000003006001002000000000000001000000000000000000000000000,292⟩,
  ⟨[13,12,11,11],0x3000000000000000000000040401c0a,0x1a009009003003003006002003006001002000000000001001000000000000000000000000,293⟩,
  ⟨[13,12,12,9],0x3000000000000000000000080501c0a,0x1a009009003003003003006002000003006002000000000000001000000000000000000000000000,294⟩,
  ⟨[13,12,12,10],0x403000000000000000000000080501c0a,0x1a500c0090090850031a4003003006002003006001002000000000001001000000000000000000000000,295⟩,
  ⟨[13,12,12,11],0x401809,0x1a3003003002003006001000000000001000000000000000000000000,296⟩]
def gateData67 : Array RowGate := #[
  ⟨[13,12,12,12],0x40301808,0x1a21a10030031a0003006002000000001000000000000000000000,297⟩,
  ⟨[13,13,10,10],0x40400000000000000000000008050200a,0x3801a009009009003003003003006002000003006001002000000000000001000000000000000000000000000,298⟩,
  ⟨[13,13,11,9],0x3000000000000000000000080501c0a,0x9009009003003003003006002000003006002000000000000001000000000000000000000000000,299⟩,
  ⟨[13,13,11,10],0x3000000000000000000000080401c09,0xc009009085003003003006002003006001002000000000001000000000000000000000000,300⟩,
  ⟨[13,13,11,11],0x401809,0xb4003003002003006001000000000001001000000000000000000000,301⟩,
  ⟨[13,13,12,9],0x3000000000000000000000080401c0a,0xc00900919f003003003006002003006001002000000000001000000000000000000000000000,302⟩,
  ⟨[13,13,12,10],0x401809,0x3003003002003006001000000000001001000000000000000000000,303⟩,
  ⟨[13,13,12,11],0x401809,0x19e19d00300319c003006002000000001001000000000000000000000,304⟩,
  ⟨[13,13,12,12],0x301408,0x19b19a003199003006000000001001000000000000000000,305⟩,
  ⟨[13,13,13,8],0x3000000000000000000000080401c0a,0xc009009198003003003006002003006001000000000000001000000000000000000000000000,306⟩,
  ⟨[13,13,13,9],0x401809,0x197003003002003006001000000000001000000000000000000000000,307⟩,
  ⟨[13,13,13,10],0x40301808,0x196003003002195003006000000000001000000000000000000000,308⟩,
  ⟨[13,13,13,11],0x301408,0x194193003003006001000000001001000000000000000000,309⟩,
  ⟨[13,13,13,12],0x201408,0x19208c191003002000000087001001000000000000000,310⟩,
  ⟨[13,13,13,13],0x101007,0xb319018f002000001001000000000000000,311⟩,
  ⟨[14,10,10,10],0x10060200b,0x3003003003003006006000000000006002002000000000000000001000000000000000000000000000000,285⟩]
def gateData68 : Array RowGate := #[
  ⟨[14,11,10,10],0xc0501c0a,0x3003003003002002000000006002000000000000000001000000000000000000000000000,286⟩,
  ⟨[14,11,11,9],0xc0501c0a,0x3003003003002002000000006002000000000000000001000000000000000000000000000,287⟩,
  ⟨[14,11,11,10],0x40401c0a,0x300300200200000300600200000000000018e001000000000000000000000000,288⟩,
  ⟨[14,11,11,11],0x80401c0a,0xb200318d00300200218c00300600000000000008d001001000000000000000000000,289⟩,
  ⟨[14,12,10,10],0x40401c0a,0x3003002002000006002000000000000000001001000000000000000000000000,290⟩,
  ⟨[14,12,11,9],0x40401c0a,0x3003002002000003002000000000000000001000000000000000000000000000,291⟩,
  ⟨[14,12,11,10],0x80401c0a,0xb200300300300200000300600200000000000008d001000000000000000000000000,292⟩,
  ⟨[14,12,11,11],0x3000000000000000000000000401c09,0x1a00900918b00300600218a003001002000000000001001000000000000000000000,293⟩,
  ⟨[14,12,12,9],0x80401c0a,0x1890030030030020001880030020000000000000b1001000000000000000000000000,294⟩,
  ⟨[14,12,12,10],0x401809,0x187003006002003001002000000000001001000000000000000000000,295⟩,
  ⟨[14,12,12,11],0x2000000000000000000000000301809,0x90091860030020af00600100000000006f001001000000000000000000,296⟩,
  ⟨[14,12,12,12],0x201408,0x3003003006002000000001001000000000000000000,297⟩,
  ⟨[14,13,10,10],0x80401c0a,0x18500300300300200000300600200000000000008d001000000000000000000000000,298⟩,
  ⟨[14,13,11,9],0x80401c0a,0x1840030030030020001830030020000000000000b1001000000000000000000000000,299⟩,
  ⟨[14,13,11,10],0x401809,0x182003006002003001002000000000181001000000000000000000000,300⟩,
  ⟨[14,13,11,11],0x301809,0x18000300217f00600100000000006f001001000000000000000000,301⟩]
def gateData69 : Array RowGate := #[
  ⟨[14,13,12,9],0x80401809,0x17e05e17d003006002003001002000000000001001000000000000000000000,302⟩,
  ⟨[14,13,12,10],0x301809,0x300300217c00600100000000006f001001000000000000000000,303⟩,
  ⟨[14,13,12,11],0x301408,0x17b003003003006002000000001001000000000000000000,304⟩,
  ⟨[14,13,12,12],0x201408,0x17a003179003006000000001001001000000000000000,305⟩,
  ⟨[14,13,13,8],0x401809,0xb0003006002003001000000000000001001000000000000000000000,306⟩,
  ⟨[14,13,13,9],0x301809,0x178003002177006001000000000176001000000000000000000000,307⟩,
  ⟨[14,13,13,10],0x301408,0x3003002003006000000000001001000000000000000000,308⟩,
  ⟨[14,13,13,11],0x201408,0xad003003006001000000001001001000000000000000,309⟩,
  ⟨[14,13,13,12],0x101007,0x8c003006002000001001000000000000000,310⟩,
  ⟨[14,13,13,13],0x101007,0xab175174003002001001000000000000000,311⟩,
  ⟨[14,14,10,10],0x401809,0x173003006002003001000000000000001001000000000000000000000,312⟩,
  ⟨[14,14,11,9],0x401809,0xb0003006002003001000000000000001000000000000000000000000,313⟩,
  ⟨[14,14,11,10],0x301809,0xae0030020af00600200000000006f001001000000000000000000,314⟩,
  ⟨[14,14,11,11],0x301408,0x8b003003003006002000000001001000000000000000000,315⟩,
  ⟨[14,14,12,9],0x301809,0x172003002171006002000000000001001001000000000000000000,316⟩,
  ⟨[14,14,12,10],0x301408,0x3003002006001000000000001001000000000000000000,317⟩]
def gateData70 : Array RowGate := #[
  ⟨[14,14,12,11],0x301407,0x17016f003003006002000000000000000000000000000,318⟩,
  ⟨[14,14,12,12],0x101007,0x8c003006002000001000000000000000000,319⟩,
  ⟨[14,14,13,8],0x301809,0xae00300216e00600200000000006f001000000000000000000000,320⟩,
  ⟨[14,14,13,9],0x301408,0x8b003003003006002000000000000000000000000000000,321⟩,
  ⟨[14,14,13,10],0x201408,0x3003003006002000000001000000000000000000000,322⟩,
  ⟨[14,14,13,11],0x101007,0xac003006002000001000000000000000000,323⟩,
  ⟨[14,14,13,12],0x101007,0x16d16c003006000001001000000000000000,324⟩,
  ⟨[14,14,13,13],0x101007,0x16b16a169003002001001000000000000000,325⟩,
  ⟨[14,14,14,8],0x301408,0x8b003003003006002000000000001000000000000000000,326⟩,
  ⟨[14,14,14,9],0x201408,0xad003003006001000000001000000000000000000000,327⟩,
  ⟨[14,14,14,10],0x301407,0x1681670ac003006001000000001000000000000000000,328⟩,
  ⟨[14,14,14,11],0x101007,0xab166003002000001000000000000000000,329⟩,
  ⟨[14,14,14,12],0x6,0x1000000000000000,330⟩,
  ⟨[14,14,14,13],0x101007,0x165164163003000162001001000000000000,331⟩,
  ⟨[14,14,14,14],0x5,0x1000000000000,332⟩,
  ⟨[14,15,14,14],0x805,0x161003001001000000000,353⟩]
def gateData71 : Array RowGate := #[
  ⟨[14,17,14,12],0xc05,0x160003002001000000000000,421⟩,
  ⟨[15,10,10,10],0xc0501c0a,0x3003003006006002000000001001000000000000000000000000000000000000000000000,285⟩,
  ⟨[15,11,10,10],0xc0501c09,0x15f00300315e006002002000006001002000000000000000000000000000000000000000,286⟩,
  ⟨[15,11,11,9],0xc0501c09,0x15d00300315c006002002000006001000000000000000000000000000000000000000000,287⟩,
  ⟨[15,11,11,10],0x40401c0a,0x3003006002000003006001000000000000075001000000000000000000000000,288⟩,
  ⟨[15,11,11,11],0x401809,0x15b003003002003006000000000000001001000000000000000000000,289⟩,
  ⟨[15,12,10,10],0x40401c0a,0x3003006002000006002000000000000000001001000000000000000000000000,290⟩,
  ⟨[15,12,11,9],0x40401c0a,0x3003006002000003002000000000000000001000000000000000000000000000,291⟩,
  ⟨[15,12,11,10],0x401809,0x3003006002006002000000000000001000000000000000000000000,292⟩,
  ⟨[15,12,11,11],0x401809,0x15a003003002003006002000000000001001000000000000000000000,293⟩,
  ⟨[15,12,12,9],0x401809,0x3003006002003002000000000000001000000000000000000000000,294⟩,
  ⟨[15,12,12,10],0x401809,0x159003003002003006002000000000001001000000000000000000000,295⟩,
  ⟨[15,12,12,11],0x301408,0x158003003003006000000000001001000000000000000000,296⟩,
  ⟨[15,12,12,12],0x201408,0x157003156003002000000155001000000000000000000,297⟩,
  ⟨[15,13,10,10],0x401809,0x3003006002006002000000000000001000000000000000000000000,298⟩,
  ⟨[15,13,11,9],0x401809,0x3003006002003002000000000000001000000000000000000000000,299⟩]
def gateData72 : Array RowGate := #[
  ⟨[15,13,11,10],0x401809,0x8a003003002003006002000000000154001000000000000000000000,300⟩,
  ⟨[15,13,11,11],0x301408,0x153003003003006000000000001001000000000000000000,301⟩,
  ⟨[15,13,12,9],0x401809,0x152003003002003006002000000000001001000000000000000000000,302⟩,
  ⟨[15,13,12,10],0x301408,0x3003002003006000000000001001000000000000000000,303⟩,
  ⟨[15,13,12,11],0x301407,0x15106e003150003002000000001000000000000000000,304⟩,
  ⟨[15,13,12,12],0x101007,0x6514f006000000001001000000000000000,305⟩,
  ⟨[15,13,13,8],0x401809,0x8a003003002003006000000000000001001000000000000000000000,306⟩,
  ⟨[15,13,13,9],0x301408,0x14e003003003006000000000001000000000000000000000,307⟩,
  ⟨[15,13,13,10],0x201408,0x300214d00300000000014c001000000000000000000,308⟩,
  ⟨[15,13,13,11],0x101007,0x65006001000000001001000000000000000,309⟩,
  ⟨[15,13,13,12],0x101007,0xaa003006002000001001000000000000000,310⟩,
  ⟨[15,13,13,13],0x101007,0x5e14b14a003002001001001000000000000,311⟩,
  ⟨[15,14,10,10],0x401809,0x149003003002003006000000000000001001000000000000000000000,312⟩,
  ⟨[15,14,11,9],0x401809,0x8a003003002003006000000000000001000000000000000000000000,313⟩,
  ⟨[15,14,11,10],0x301408,0x89003003003002000000000001001000000000000000000,314⟩,
  ⟨[15,14,11,11],0x301407,0x7406e003148003002000000001000000000000000000,315⟩]
def gateData73 : Array RowGate := #[
  ⟨[15,14,12,9],0x301408,0x147003003003002000000000001001000000000000000000,316⟩,
  ⟨[15,14,12,10],0x301407,0x146003002003001000000000001000000000000000000,317⟩,
  ⟨[15,14,12,11],0x101007,0x65006002000000001000000000000000000,318⟩,
  ⟨[15,14,12,12],0x101007,0xaa003006002000001001000000000000000,319⟩,
  ⟨[15,14,13,8],0x301408,0x89003003003002000000000001000000000000000000000,320⟩,
  ⟨[15,14,13,9],0x301407,0x7406e0030a9003002000000000000000000000000000,321⟩,
  ⟨[15,14,13,10],0x101007,0x3006002000000001000000000000000000,322⟩,
  ⟨[15,14,13,11],0x101007,0x6d003006002000001001000000000000000,323⟩,
  ⟨[15,14,13,12],0x101007,0x145144003006000001001000000000000000,324⟩,
  ⟨[15,14,13,13],0x5,0x1000000000000,325⟩,
  ⟨[15,14,14,8],0x301407,0x7406e0030a9003002000000001000000000000000000,326⟩,
  ⟨[15,14,14,9],0x101007,0x65006001000000001000000000000000000,327⟩,
  ⟨[15,14,14,10],0x101007,0x6d006001000000001001000000000000000,328⟩,
  ⟨[15,14,14,11],0x101007,0x5e143003002000001001000000000000000,329⟩,
  ⟨[15,14,14,12],0x5,0x1000000000000,330⟩,
  ⟨[15,14,14,13],0x5,0x1000000000000,331⟩]
def gateData74 : Array RowGate := #[
  ⟨[15,14,14,14],0xc05,0x142141003001000000000000,332⟩,
  ⟨[15,15,10,10],0x301408,0x89003003006002000000000001000000000000000000000,333⟩,
  ⟨[15,15,11,9],0x301408,0x140003003003002000000000001000000000000000000000,334⟩,
  ⟨[15,15,11,10],0x301407,0x13f003002003001002000000001000000000000000000,335⟩,
  ⟨[15,15,11,11],0x101007,0x65006001000000001001000000000000000,336⟩,
  ⟨[15,15,12,9],0x301407,0x13e13d00313c003002000000001000000000000000000,337⟩,
  ⟨[15,15,12,10],0x101007,0x3006002000000001001000000000000000,338⟩,
  ⟨[15,15,12,11],0x101007,0x6d003006000000001001000000000000000,339⟩,
  ⟨[15,15,12,12],0x101007,0x5e13b003002000001001000000000000000,340⟩,
  ⟨[15,15,13,8],0x301407,0x7406e003003001002000000001000000000000000000,341⟩,
  ⟨[15,15,13,9],0x101007,0x65006001000000001000000000000000000,342⟩,
  ⟨[15,15,13,10],0x101007,0x3003006000000001001000000000000000,343⟩,
  ⟨[15,15,13,11],0x101007,0x5e0a8003002000001001000000000000000,344⟩,
  ⟨[15,15,13,12],0xc06,0x13a003002001001000000000000,345⟩,
  ⟨[15,15,13,13],0xc06,0x139138003001001000000000000,346⟩,
  ⟨[15,15,14,8],0x101007,0x65006001000000001000000000000000000,347⟩]
def gateData75 : Array RowGate := #[
  ⟨[15,15,14,9],0x101007,0x6d003006002000001001000000000000000,348⟩,
  ⟨[15,15,14,10],0x101007,0x5e003006002000001001000000000000000,349⟩,
  ⟨[15,15,14,11],0x5,0x1000000000000,350⟩,
  ⟨[15,15,14,12],0x5,0x1000000000000,351⟩,
  ⟨[15,15,14,13],0x5,0x1000000000000,352⟩,
  ⟨[15,15,14,14],0x805,0x137136001001000000000,353⟩,
  ⟨[15,15,15,7],0x301407,0x135134133132006002000000001000000000000000000,354⟩,
  ⟨[15,15,15,8],0x101007,0x6d003006000000001001000000000000000,355⟩,
  ⟨[15,15,15,9],0x101007,0x5e0a8003002000001001000000000000000,356⟩,
  ⟨[15,15,15,10],0x5,0x1000000000000,357⟩,
  ⟨[15,15,15,11],0x5,0x0,358⟩,
  ⟨[15,15,15,12],0x5,0x1000000000000,359⟩,
  ⟨[15,15,15,13],0x5,0x1000000000000,360⟩,
  ⟨[15,15,15,14],0x5,0x1001000000000,361⟩,
  ⟨[15,15,15,15],0x4,0x1000000000,362⟩,
  ⟨[16,10,10,10],0xc0501c09,0x3003003003006002000000006001000000000000000001000000000000000000000000,285⟩]
def gateData76 : Array RowGate := #[
  ⟨[16,11,10,10],0x40401c0a,0x3003002002000003006002000000000000131001001000000000000000000000,286⟩,
  ⟨[16,11,11,9],0x40401c0a,0x3003002002000003006000000000000000130001001000000000000000000000,287⟩,
  ⟨[16,11,11,10],0x401809,0x300600200000300100000000000012f001000000000000000000000,288⟩,
  ⟨[16,11,11,11],0x201408,0x3002006002000000000001001000000000000000000,289⟩,
  ⟨[16,12,10,10],0x401809,0x3006002000001002000000000000001001000000000000000000000,290⟩,
  ⟨[16,12,11,9],0x401809,0x3006002000003002000000000000000001000000000000000000000,291⟩,
  ⟨[16,12,11,10],0x201408,0x6002001002000000000000000000000000000000000,292⟩,
  ⟨[16,12,11,11],0x201408,0x3002006001002000000001000000000000000000000,293⟩,
  ⟨[16,12,12,9],0x401808,0x12e00300600212d006002000000000000000000000000000000000,294⟩,
  ⟨[16,12,12,10],0x201408,0x3002006001000000000001000000000000000000000,295⟩,
  ⟨[16,12,12,11],0x301407,0x12c003003003006002000000001000000000000000000,296⟩,
  ⟨[16,12,12,12],0x6,0x0,297⟩,
  ⟨[16,13,10,10],0x401808,0x12b003006002006001002000000000000000000000000000000000,298⟩,
  ⟨[16,13,11,9],0x401808,0x12a003006002129006002000000000000000000000000000000000,299⟩,
  ⟨[16,13,11,10],0x201408,0x3002006001000000000001000000000000000000000,300⟩,
  ⟨[16,13,11,11],0x301407,0x128003003003006002000000001000000000000000000,301⟩]
def gateData77 : Array RowGate := #[
  ⟨[16,13,12,9],0x201408,0x3002006001000000000001000000000000000000000,302⟩,
  ⟨[16,13,12,10],0x301407,0x3003002003006002000000001000000000000000000,303⟩,
  ⟨[16,13,12,11],0x6,0x0,304⟩,
  ⟨[16,13,12,12],0x6,0x1000000000000000,305⟩,
  ⟨[16,13,13,8],0x201408,0x3002006002000000000001000000000000000000000,306⟩,
  ⟨[16,13,13,9],0x301407,0x127003003003006002000000000000000000000000000,307⟩,
  ⟨[16,13,13,10],0x6,0x0,308⟩,
  ⟨[16,13,13,11],0x6,0x1000000000000000,309⟩,
  ⟨[16,13,13,12],0x6,0x1000000000000000,310⟩,
  ⟨[16,13,13,13],0x5,0x1000000000000,311⟩,
  ⟨[16,14,10,10],0x201408,0x3002006002000000000001000000000000000000000,312⟩,
  ⟨[16,14,11,9],0x201408,0x3002006002000000000000000000000000000000000,313⟩,
  ⟨[16,14,11,10],0x301407,0x88003003003006002000000001000000000000000000,314⟩,
  ⟨[16,14,11,11],0x6,0x0,315⟩,
  ⟨[16,14,12,9],0x301407,0x126003003003006002000000001000000000000000000,316⟩,
  ⟨[16,14,12,10],0x6,0x0,317⟩]
def gateData78 : Array RowGate := #[
  ⟨[16,14,12,11],0x6,0x0,318⟩,
  ⟨[16,14,12,12],0x6,0x1000000000000000,319⟩,
  ⟨[16,14,13,8],0x301407,0x88003003003006002000000000000000000000000000,320⟩,
  ⟨[16,14,13,9],0x6,0x0,321⟩,
  ⟨[16,14,13,10],0x6,0x0,322⟩,
  ⟨[16,14,13,11],0x6,0x1000000000000000,323⟩,
  ⟨[16,14,13,12],0x5,0x0,324⟩,
  ⟨[16,14,13,13],0x5,0x1000000000000,325⟩,
  ⟨[16,14,14,8],0x6,0x0,326⟩,
  ⟨[16,14,14,9],0x6,0x0,327⟩,
  ⟨[16,14,14,10],0x6,0x1000000000000000,328⟩,
  ⟨[16,14,14,11],0x5,0x0,329⟩,
  ⟨[16,14,14,12],0x5,0x1000000000000,330⟩,
  ⟨[16,14,14,13],0x5,0x1000000000000,331⟩,
  ⟨[16,14,14,14],0x5,0x1001000000000,332⟩,
  ⟨[16,15,10,10],0x301407,0x88003003006001002000000000000000000000000000,333⟩]
def gateData79 : Array RowGate := #[
  ⟨[16,15,11,9],0x301407,0x125003003003006002000000000000000000000000000,334⟩,
  ⟨[16,15,11,10],0x6,0x0,335⟩,
  ⟨[16,15,11,11],0x6,0x1000000000000000,336⟩,
  ⟨[16,15,12,9],0x6,0x0,337⟩,
  ⟨[16,15,12,10],0x6,0x1000000000000000,338⟩,
  ⟨[16,15,12,11],0x6,0x1000000000000000,339⟩,
  ⟨[16,15,12,12],0x5,0x0,340⟩,
  ⟨[16,15,13,8],0x6,0x0,341⟩,
  ⟨[16,15,13,9],0x6,0x0,342⟩,
  ⟨[16,15,13,10],0x6,0x1000000000000000,343⟩,
  ⟨[16,15,13,11],0x5,0x0,344⟩,
  ⟨[16,15,13,12],0xc06,0x124003002001001000000000000,345⟩,
  ⟨[16,15,13,13],0xc05,0x123122003001000000000000,346⟩,
  ⟨[16,15,14,8],0x6,0x0,347⟩,
  ⟨[16,15,14,9],0x6,0x1000000000000000,348⟩,
  ⟨[16,15,14,10],0x5,0x0,349⟩]
def gateData80 : Array RowGate := #[
  ⟨[16,15,14,11],0x5,0x1000000000000,350⟩,
  ⟨[16,15,14,12],0x5,0x1000000000000,351⟩,
  ⟨[16,15,14,13],0x5,0x1000000000000,352⟩,
  ⟨[16,15,14,14],0x5,0x1001000000000,353⟩,
  ⟨[16,15,15,7],0x6,0x0,354⟩,
  ⟨[16,15,15,8],0x6,0x1000000000000000,355⟩,
  ⟨[16,15,15,9],0x5,0x0,356⟩,
  ⟨[16,15,15,10],0x5,0x1000000000000,357⟩,
  ⟨[16,15,15,11],0x5,0x1000000000000,358⟩,
  ⟨[16,15,15,12],0x5,0x1000000000000,359⟩,
  ⟨[16,15,15,13],0x5,0x1000000000000,360⟩,
  ⟨[16,15,15,14],0x4,0x1000000000,361⟩,
  ⟨[16,15,15,15],0x4,0x1000000000,362⟩,
  ⟨[16,16,10,10],0x6,0x0,363⟩,
  ⟨[16,16,11,9],0x6,0x0,364⟩,
  ⟨[16,16,11,10],0x6,0x0,365⟩]
def gateData81 : Array RowGate := #[
  ⟨[16,16,11,11],0x6,0x1000000000000000,366⟩,
  ⟨[16,16,12,9],0x6,0x0,367⟩,
  ⟨[16,16,12,10],0x6,0x1000000000000000,368⟩,
  ⟨[16,16,12,11],0x5,0x0,369⟩,
  ⟨[16,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[16,16,13,8],0x6,0x0,371⟩,
  ⟨[16,16,13,9],0x6,0x0,372⟩,
  ⟨[16,16,13,10],0x5,0x0,373⟩,
  ⟨[16,16,13,11],0x5,0x0,374⟩,
  ⟨[16,16,13,12],0x5,0x1000000000000,375⟩,
  ⟨[16,16,13,13],0x5,0x1000000000000,376⟩,
  ⟨[16,16,14,8],0x6,0x0,377⟩,
  ⟨[16,16,14,9],0x5,0x0,378⟩,
  ⟨[16,16,14,10],0x5,0x0,379⟩,
  ⟨[16,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[16,16,14,12],0x5,0x1001000000000,381⟩]
def gateData82 : Array RowGate := #[
  ⟨[16,16,14,13],0x5,0x1000000000000,382⟩,
  ⟨[16,16,14,14],0x4,0x1000000000,383⟩,
  ⟨[16,16,15,7],0x6,0x0,384⟩,
  ⟨[16,16,15,8],0x5,0x0,385⟩,
  ⟨[16,16,15,9],0x5,0x1000000000000,386⟩,
  ⟨[16,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[16,16,15,11],0x5,0x0,388⟩,
  ⟨[16,16,15,12],0x5,0x1000000000000,389⟩,
  ⟨[16,16,15,13],0x4,0x0,390⟩,
  ⟨[16,16,15,14],0x4,0x1000000000,391⟩,
  ⟨[16,16,15,15],0x4,0x1000000000,392⟩,
  ⟨[16,16,16,7],0x5,0x0,393⟩,
  ⟨[16,16,16,8],0x5,0x0,394⟩,
  ⟨[16,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[16,16,16,10],0x5,0x1000000000000,396⟩,
  ⟨[16,16,16,11],0x5,0x1000000000000,397⟩]
def gateData83 : Array RowGate := #[
  ⟨[16,16,16,12],0x4,0x1000000000,398⟩,
  ⟨[16,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[16,16,16,14],0x4,0x1000000000,400⟩,
  ⟨[16,16,16,15],0x4,0x1001000000,401⟩,
  ⟨[16,16,16,16],0x4,0x1001000000,402⟩,
  ⟨[17,10,10,10],0xc0501c09,0x3003003003006002002000006001000000000000000001000000000000000000000000,285⟩,
  ⟨[17,11,10,10],0x401808,0x3006002000006002000000000000001000000000000000000000,286⟩,
  ⟨[17,11,11,9],0x401808,0x3006002000006000000000000000001000000000000000000000,287⟩,
  ⟨[17,11,11,10],0x7,0x0,288⟩,
  ⟨[17,11,11,11],0x7,0x1000000000000000000,289⟩,
  ⟨[17,12,10,10],0x7,0x0,290⟩,
  ⟨[17,12,11,9],0x7,0x0,291⟩,
  ⟨[17,12,11,10],0x7,0x0,292⟩,
  ⟨[17,12,11,11],0x6,0x0,293⟩,
  ⟨[17,12,12,9],0x7,0x0,294⟩,
  ⟨[17,12,12,10],0x6,0x0,295⟩]
def gateData84 : Array RowGate := #[
  ⟨[17,12,12,11],0x6,0x0,296⟩,
  ⟨[17,12,12,12],0x6,0x1000000000000000,297⟩,
  ⟨[17,13,10,10],0x7,0x0,298⟩,
  ⟨[17,13,11,9],0x7,0x0,299⟩,
  ⟨[17,13,11,10],0x6,0x0,300⟩,
  ⟨[17,13,11,11],0x6,0x1000000000000000,301⟩,
  ⟨[17,13,12,9],0x6,0x0,302⟩,
  ⟨[17,13,12,10],0x6,0x1000000000000000,303⟩,
  ⟨[17,13,12,11],0x6,0x1000000000000000,304⟩,
  ⟨[17,13,12,12],0x6,0x1000000000000000,305⟩,
  ⟨[17,13,13,8],0x6,0x0,306⟩,
  ⟨[17,13,13,9],0x6,0x0,307⟩,
  ⟨[17,13,13,10],0x6,0x1000000000000000,308⟩,
  ⟨[17,13,13,11],0x6,0x1000000000000000,309⟩,
  ⟨[17,13,13,12],0x5,0x0,310⟩,
  ⟨[17,13,13,13],0x5,0x1000000000000,311⟩]
def gateData85 : Array RowGate := #[
  ⟨[17,14,10,10],0x6,0x0,312⟩,
  ⟨[17,14,11,9],0x6,0x0,313⟩,
  ⟨[17,14,11,10],0x6,0x0,314⟩,
  ⟨[17,14,11,11],0x6,0x1000000000000000,315⟩,
  ⟨[17,14,12,9],0x6,0x0,316⟩,
  ⟨[17,14,12,10],0x6,0x1000000000000000,317⟩,
  ⟨[17,14,12,11],0x6,0x0,318⟩,
  ⟨[17,14,12,12],0x5,0x0,319⟩,
  ⟨[17,14,13,8],0x6,0x0,320⟩,
  ⟨[17,14,13,9],0x6,0x0,321⟩,
  ⟨[17,14,13,10],0x6,0x0,322⟩,
  ⟨[17,14,13,11],0x5,0x0,323⟩,
  ⟨[17,14,13,12],0x5,0x0,324⟩,
  ⟨[17,14,13,13],0x5,0x1000000000000,325⟩,
  ⟨[17,14,14,8],0x6,0x0,326⟩,
  ⟨[17,14,14,9],0x6,0x0,327⟩]
def gateData86 : Array RowGate := #[
  ⟨[17,14,14,10],0x5,0x0,328⟩,
  ⟨[17,14,14,11],0x5,0x0,329⟩,
  ⟨[17,14,14,12],0x5,0x1000000000000,330⟩,
  ⟨[17,14,14,13],0x5,0x1000000000000,331⟩,
  ⟨[17,14,14,14],0x5,0x1001000000000,332⟩,
  ⟨[17,15,10,10],0x6,0x0,333⟩,
  ⟨[17,15,11,9],0x6,0x0,334⟩,
  ⟨[17,15,11,10],0x6,0x1000000000000000,335⟩,
  ⟨[17,15,11,11],0x6,0x1000000000000000,336⟩,
  ⟨[17,15,12,9],0x6,0x0,337⟩,
  ⟨[17,15,12,10],0x6,0x1000000000000000,338⟩,
  ⟨[17,15,12,11],0x5,0x0,339⟩,
  ⟨[17,15,12,12],0x5,0x0,340⟩,
  ⟨[17,15,13,8],0x6,0x0,341⟩,
  ⟨[17,15,13,9],0x6,0x0,342⟩,
  ⟨[17,15,13,10],0x5,0x0,343⟩]
def gateData87 : Array RowGate := #[
  ⟨[17,15,13,11],0x5,0x0,344⟩,
  ⟨[17,15,13,12],0xc06,0x121120003087001000000000000,345⟩,
  ⟨[17,15,13,13],0x805,0x11f11e001000000000000,346⟩,
  ⟨[17,15,14,8],0x6,0x0,347⟩,
  ⟨[17,15,14,9],0x5,0x0,348⟩,
  ⟨[17,15,14,10],0x5,0x0,349⟩,
  ⟨[17,15,14,11],0x5,0x1000000000000,350⟩,
  ⟨[17,15,14,12],0x5,0x1000000000000,351⟩,
  ⟨[17,15,14,13],0x5,0x1000000000000,352⟩,
  ⟨[17,15,14,14],0x4,0x1000000000,353⟩,
  ⟨[17,15,15,7],0x6,0x0,354⟩,
  ⟨[17,15,15,8],0x5,0x0,355⟩,
  ⟨[17,15,15,9],0x5,0x0,356⟩,
  ⟨[17,15,15,10],0x5,0x1000000000000,357⟩,
  ⟨[17,15,15,11],0x5,0x1000000000000,358⟩,
  ⟨[17,15,15,12],0x5,0x1000000000000,359⟩]
def gateData88 : Array RowGate := #[
  ⟨[17,15,15,13],0x4,0x1000000000,360⟩,
  ⟨[17,15,15,14],0x4,0x1000000000,361⟩,
  ⟨[17,15,15,15],0x4,0x1000000000,362⟩,
  ⟨[17,16,10,10],0x6,0x0,363⟩,
  ⟨[17,16,11,9],0x6,0x0,364⟩,
  ⟨[17,16,11,10],0x6,0x0,365⟩,
  ⟨[17,16,11,11],0x5,0x0,366⟩,
  ⟨[17,16,12,9],0x6,0x0,367⟩,
  ⟨[17,16,12,10],0x5,0x0,368⟩,
  ⟨[17,16,12,11],0x5,0x0,369⟩,
  ⟨[17,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[17,16,13,8],0x6,0x0,371⟩,
  ⟨[17,16,13,9],0x5,0x0,372⟩,
  ⟨[17,16,13,10],0x5,0x0,373⟩,
  ⟨[17,16,13,11],0x5,0x0,374⟩,
  ⟨[17,16,13,12],0x5,0x1000000000000,375⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,16,13,13],0x5,0x1000000000000,376⟩,
  ⟨[17,16,14,8],0x5,0x0,377⟩,
  ⟨[17,16,14,9],0x5,0x0,378⟩,
  ⟨[17,16,14,10],0x5,0x0,379⟩,
  ⟨[17,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[17,16,14,12],0x5,0x1001000000000,381⟩,
  ⟨[17,16,14,13],0x4,0x1000000000,382⟩,
  ⟨[17,16,14,14],0x4,0x1000000000,383⟩,
  ⟨[17,16,15,7],0x5,0x0,384⟩,
  ⟨[17,16,15,8],0x5,0x0,385⟩,
  ⟨[17,16,15,9],0x5,0x1000000000000,386⟩,
  ⟨[17,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[17,16,15,11],0x5,0x1000000000000,388⟩,
  ⟨[17,16,15,12],0x4,0x1000000000,389⟩,
  ⟨[17,16,15,13],0x4,0x1000000000,390⟩,
  ⟨[17,16,15,14],0x4,0x1001000000,391⟩]
def gateData90 : Array RowGate := #[
  ⟨[17,16,15,15],0x4,0x1000000000,392⟩,
  ⟨[17,16,16,7],0x5,0x0,393⟩,
  ⟨[17,16,16,8],0x5,0x0,394⟩,
  ⟨[17,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[17,16,16,10],0x5,0x1000000000000,396⟩,
  ⟨[17,16,16,11],0x4,0x1000000000,397⟩,
  ⟨[17,16,16,12],0x4,0x1000000000,398⟩,
  ⟨[17,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[17,16,16,14],0x4,0x1000000000,400⟩,
  ⟨[17,16,16,15],0x4,0x26001000000,401⟩,
  ⟨[17,16,16,16],0x3,0x1000000,402⟩,
  ⟨[17,17,10,10],0x6,0x0,403⟩,
  ⟨[17,17,11,9],0x6,0x0,404⟩,
  ⟨[17,17,11,10],0x5,0x0,405⟩,
  ⟨[17,17,11,11],0x5,0x0,406⟩,
  ⟨[17,17,12,9],0x5,0x0,407⟩]
def gateData91 : Array RowGate := #[
  ⟨[17,17,12,10],0x5,0x0,408⟩,
  ⟨[17,17,12,11],0x5,0x1000000000000,409⟩,
  ⟨[17,17,12,12],0x5,0x1000000000000,410⟩,
  ⟨[17,17,13,8],0x5,0x0,411⟩,
  ⟨[17,17,13,9],0x5,0x0,412⟩,
  ⟨[17,17,13,10],0x5,0x1000000000000,413⟩,
  ⟨[17,17,13,11],0x5,0x1000000000000,414⟩,
  ⟨[17,17,13,12],0x5,0x1000000000000,415⟩,
  ⟨[17,17,13,13],0x4,0x1000000000,416⟩,
  ⟨[17,17,14,8],0x5,0x0,417⟩,
  ⟨[17,17,14,9],0x5,0x0,418⟩,
  ⟨[17,17,14,10],0x5,0x1000000000000,419⟩,
  ⟨[17,17,14,11],0x5,0x1000000000000,420⟩,
  ⟨[17,17,14,12],0x4,0x1000000000,421⟩,
  ⟨[17,17,14,13],0x4,0x1000000000,422⟩,
  ⟨[17,17,14,14],0x4,0x1000000000,423⟩]
def gateData92 : Array RowGate := #[
  ⟨[17,17,15,7],0x5,0x0,424⟩,
  ⟨[17,17,15,8],0x5,0x0,425⟩,
  ⟨[17,17,15,9],0x5,0x1000000000000,426⟩,
  ⟨[17,17,15,10],0x5,0x1000000000000,427⟩,
  ⟨[17,17,15,11],0x4,0x0,428⟩,
  ⟨[17,17,15,12],0x4,0x1000000000,429⟩,
  ⟨[17,17,15,13],0x4,0x1000000000,430⟩,
  ⟨[17,17,15,14],0x4,0x1000000000,431⟩,
  ⟨[17,17,15,15],0x4,0x1000000000,432⟩,
  ⟨[17,17,16,7],0x5,0x0,433⟩,
  ⟨[17,17,16,8],0x5,0x1000000000000,434⟩,
  ⟨[17,17,16,9],0x5,0x1000000000000,435⟩,
  ⟨[17,17,16,10],0x4,0x1000000000,436⟩,
  ⟨[17,17,16,11],0x4,0x1000000000,437⟩,
  ⟨[17,17,16,12],0x4,0x1000000000,438⟩,
  ⟨[17,17,16,13],0x4,0x1000000000,439⟩]
def gateData93 : Array RowGate := #[
  ⟨[17,17,16,14],0x4,0x26001000000,440⟩,
  ⟨[17,17,16,15],0x3,0x1000000,441⟩,
  ⟨[17,17,17,6],0x5,0x0,443⟩,
  ⟨[17,17,17,7],0x5,0x0,444⟩,
  ⟨[17,17,17,8],0x5,0x1000000000000,445⟩,
  ⟨[17,17,17,9],0x4,0x1000000000,446⟩,
  ⟨[17,17,17,10],0x4,0x1000000000,447⟩,
  ⟨[17,17,17,11],0x4,0x1000000000,448⟩,
  ⟨[17,17,17,12],0x4,0x1000000000,449⟩,
  ⟨[17,17,17,13],0x4,0x1000000000,450⟩,
  ⟨[17,17,17,14],0x3,0x1000000,451⟩,
  ⟨[18,10,10,10],0x7,0x0,285⟩,
  ⟨[18,11,10,10],0x7,0x0,286⟩,
  ⟨[18,11,11,9],0x7,0x0,287⟩,
  ⟨[18,11,11,10],0x7,0x0,288⟩,
  ⟨[18,11,11,11],0x6,0x0,289⟩]
def gateData94 : Array RowGate := #[
  ⟨[18,12,10,10],0x7,0x0,290⟩,
  ⟨[18,12,11,9],0x7,0x0,291⟩,
  ⟨[18,12,11,10],0x6,0x0,292⟩,
  ⟨[18,12,11,11],0x6,0x0,293⟩,
  ⟨[18,12,12,9],0x6,0x0,294⟩,
  ⟨[18,12,12,10],0x6,0x0,295⟩,
  ⟨[18,12,12,11],0x6,0x0,296⟩,
  ⟨[18,12,12,12],0x6,0x1000000000000000,297⟩,
  ⟨[18,13,10,10],0x6,0x0,298⟩,
  ⟨[18,13,11,9],0x6,0x0,299⟩,
  ⟨[18,13,11,10],0x6,0x0,300⟩,
  ⟨[18,13,11,11],0x6,0x1000000000000000,301⟩,
  ⟨[18,13,12,9],0x6,0x0,302⟩,
  ⟨[18,13,12,10],0x6,0x1000000000000000,303⟩,
  ⟨[18,13,12,11],0x6,0x1000000000000000,304⟩,
  ⟨[18,13,12,12],0x5,0x0,305⟩]
def gateData95 : Array RowGate := #[
  ⟨[18,13,13,8],0x6,0x0,306⟩,
  ⟨[18,13,13,9],0x6,0x0,307⟩,
  ⟨[18,13,13,10],0x6,0x1000000000000000,308⟩,
  ⟨[18,13,13,11],0x5,0x0,309⟩,
  ⟨[18,13,13,12],0x5,0x1000000000000,310⟩,
  ⟨[18,13,13,13],0x5,0x1000000000000,311⟩,
  ⟨[18,14,10,10],0x6,0x0,312⟩,
  ⟨[18,14,11,9],0x6,0x0,313⟩,
  ⟨[18,14,11,10],0x6,0x0,314⟩,
  ⟨[18,14,11,11],0x6,0x1000000000000000,315⟩,
  ⟨[18,14,12,9],0x6,0x0,316⟩,
  ⟨[18,14,12,10],0x6,0x1000000000000000,317⟩,
  ⟨[18,14,12,11],0x5,0x0,318⟩,
  ⟨[18,14,12,12],0x5,0x1000000000000,319⟩,
  ⟨[18,14,13,8],0x6,0x0,320⟩,
  ⟨[18,14,13,9],0x6,0x0,321⟩]
def gateData96 : Array RowGate := #[
  ⟨[18,14,13,10],0x5,0x0,322⟩,
  ⟨[18,14,13,11],0x5,0x0,323⟩,
  ⟨[18,14,13,12],0x5,0x0,324⟩,
  ⟨[18,14,13,13],0x5,0x1000000000000,325⟩,
  ⟨[18,14,14,8],0x6,0x0,326⟩,
  ⟨[18,14,14,9],0x5,0x0,327⟩,
  ⟨[18,14,14,10],0x5,0x0,328⟩,
  ⟨[18,14,14,11],0x5,0x0,329⟩,
  ⟨[18,14,14,12],0x5,0x1000000000000,330⟩,
  ⟨[18,14,14,13],0x5,0x1000000000000,331⟩,
  ⟨[18,14,14,14],0x4,0x1000000000,332⟩,
  ⟨[18,15,10,10],0x6,0x0,333⟩,
  ⟨[18,15,11,9],0x6,0x0,334⟩,
  ⟨[18,15,11,10],0x6,0x1000000000000000,335⟩,
  ⟨[18,15,11,11],0x5,0x0,336⟩,
  ⟨[18,15,12,9],0x6,0x0,337⟩]
def gateData97 : Array RowGate := #[
  ⟨[18,15,12,10],0x5,0x0,338⟩,
  ⟨[18,15,12,11],0x5,0x1000000000000,339⟩,
  ⟨[18,15,12,12],0x5,0x0,340⟩,
  ⟨[18,15,13,8],0x6,0x0,341⟩,
  ⟨[18,15,13,9],0x5,0x0,342⟩,
  ⟨[18,15,13,10],0x5,0x1000000000000,343⟩,
  ⟨[18,15,13,11],0x5,0x0,344⟩,
  ⟨[18,15,13,12],0x5,0x1000000000000,345⟩,
  ⟨[18,15,13,13],0x5,0x1000000000000,346⟩,
  ⟨[18,15,14,8],0x5,0x0,347⟩,
  ⟨[18,15,14,9],0x5,0x0,348⟩,
  ⟨[18,15,14,10],0x5,0x0,349⟩,
  ⟨[18,15,14,11],0x5,0x1000000000000,350⟩,
  ⟨[18,15,14,12],0x5,0x1000000000000,351⟩,
  ⟨[18,15,14,13],0x4,0x0,352⟩,
  ⟨[18,15,14,14],0x4,0x1000000000,353⟩]
def gateData98 : Array RowGate := #[
  ⟨[18,15,15,7],0x5,0x0,354⟩,
  ⟨[18,15,15,8],0x5,0x0,355⟩,
  ⟨[18,15,15,9],0x5,0x0,356⟩,
  ⟨[18,15,15,10],0x5,0x1000000000000,357⟩,
  ⟨[18,15,15,11],0x5,0x1000000000000,358⟩,
  ⟨[18,15,15,12],0x4,0x0,359⟩,
  ⟨[18,15,15,13],0x4,0x1000000000,360⟩,
  ⟨[18,15,15,14],0x4,0x1000000000,361⟩,
  ⟨[18,15,15,15],0x4,0x1000000000,362⟩,
  ⟨[18,16,10,10],0x6,0x0,363⟩,
  ⟨[18,16,11,9],0x6,0x0,364⟩,
  ⟨[18,16,11,10],0x5,0x0,365⟩,
  ⟨[18,16,11,11],0x5,0x1000000000000,366⟩,
  ⟨[18,16,12,9],0x5,0x0,367⟩,
  ⟨[18,16,12,10],0x5,0x1000000000000,368⟩,
  ⟨[18,16,12,11],0x5,0x0,369⟩]
def gateData99 : Array RowGate := #[
  ⟨[18,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[18,16,13,8],0x5,0x0,371⟩,
  ⟨[18,16,13,9],0x5,0x0,372⟩,
  ⟨[18,16,13,10],0x5,0x0,373⟩,
  ⟨[18,16,13,11],0x5,0x0,374⟩,
  ⟨[18,16,13,12],0x5,0x1000000000000,375⟩,
  ⟨[18,16,13,13],0x4,0x0,376⟩,
  ⟨[18,16,14,8],0x5,0x0,377⟩,
  ⟨[18,16,14,9],0x5,0x0,378⟩,
  ⟨[18,16,14,10],0x5,0x0,379⟩,
  ⟨[18,16,14,11],0x5,0x1000000000000,380⟩,
  ⟨[18,16,14,12],0x4,0x1000000000,381⟩,
  ⟨[18,16,14,13],0x4,0x1000000000,382⟩,
  ⟨[18,16,14,14],0x4,0x1000000000,383⟩,
  ⟨[18,16,15,7],0x5,0x0,384⟩,
  ⟨[18,16,15,8],0x5,0x0,385⟩]
def gateData100 : Array RowGate := #[
  ⟨[18,16,15,9],0x5,0x1000000000000,386⟩,
  ⟨[18,16,15,10],0x5,0x1000000000000,387⟩,
  ⟨[18,16,15,11],0x4,0x0,388⟩,
  ⟨[18,16,15,12],0x4,0x1000000000,389⟩,
  ⟨[18,16,15,13],0x4,0x1000000000,390⟩,
  ⟨[18,16,15,14],0x4,0x1001000000,391⟩,
  ⟨[18,16,16,7],0x5,0x0,393⟩,
  ⟨[18,16,16,8],0x5,0x0,394⟩,
  ⟨[18,16,16,9],0x5,0x1000000000000,395⟩,
  ⟨[18,16,16,10],0x4,0x0,396⟩,
  ⟨[18,16,16,11],0x4,0x1000000000,397⟩,
  ⟨[18,16,16,12],0x4,0x1000000000,398⟩,
  ⟨[18,16,16,13],0x4,0x1000000000,399⟩,
  ⟨[18,17,10,10],0x5,0x0,403⟩,
  ⟨[18,17,11,9],0x5,0x0,404⟩,
  ⟨[18,17,11,10],0x5,0x0,405⟩]
def gateData101 : Array RowGate := #[
  ⟨[18,17,11,11],0x5,0x0,406⟩,
  ⟨[18,17,12,9],0x5,0x0,407⟩,
  ⟨[18,17,12,10],0x5,0x0,408⟩,
  ⟨[18,17,12,11],0x5,0x1000000000000,409⟩,
  ⟨[18,17,12,12],0x5,0x1000000000000,410⟩,
  ⟨[18,17,13,8],0x5,0x0,411⟩,
  ⟨[18,17,13,9],0x5,0x0,412⟩,
  ⟨[18,17,13,10],0x5,0x1000000000000,413⟩,
  ⟨[18,17,13,11],0x5,0x1000000000000,414⟩,
  ⟨[18,17,13,12],0x4,0x0,415⟩,
  ⟨[18,17,13,13],0x4,0x1000000000,416⟩,
  ⟨[18,17,14,8],0x5,0x0,417⟩,
  ⟨[18,17,14,9],0x5,0x0,418⟩,
  ⟨[18,17,14,10],0x5,0x1000000000000,419⟩,
  ⟨[18,17,14,11],0x4,0x0,420⟩,
  ⟨[18,17,14,12],0x4,0x1000000000,421⟩]
def gateData102 : Array RowGate := #[
  ⟨[18,17,14,13],0x4,0x1000000000,422⟩,
  ⟨[18,17,14,14],0x4,0x1000000000,423⟩,
  ⟨[18,17,15,7],0x5,0x0,424⟩,
  ⟨[18,17,15,8],0x5,0x0,425⟩,
  ⟨[18,17,15,9],0x5,0x1000000000000,426⟩,
  ⟨[18,17,15,10],0x4,0x0,427⟩,
  ⟨[18,17,15,11],0x4,0x0,428⟩,
  ⟨[18,17,15,12],0x4,0x1000000000,429⟩,
  ⟨[18,17,15,13],0x4,0x1000000000,430⟩,
  ⟨[18,17,16,7],0x5,0x0,433⟩,
  ⟨[18,17,16,8],0x5,0x1000000000000,434⟩,
  ⟨[18,17,16,9],0x4,0x0,435⟩,
  ⟨[18,17,16,10],0x4,0x1000000000,436⟩,
  ⟨[18,17,16,11],0x4,0x1000000000,437⟩,
  ⟨[18,17,16,12],0x4,0x1000000000,438⟩,
  ⟨[18,17,17,6],0x5,0x0,443⟩]
def gateData103 : Array RowGate := #[
  ⟨[18,17,17,7],0x5,0x0,444⟩,
  ⟨[18,17,17,8],0x4,0x0,445⟩,
  ⟨[18,17,17,9],0x4,0x1000000000,446⟩,
  ⟨[18,17,17,10],0x4,0x1000000000,447⟩,
  ⟨[18,17,17,11],0x4,0x1000000000,448⟩,
  ⟨[18,18,10,10],0x5,0x0,455⟩,
  ⟨[18,18,11,9],0x5,0x0,456⟩,
  ⟨[18,18,11,10],0x5,0x0,457⟩,
  ⟨[18,18,11,11],0x5,0x0,458⟩,
  ⟨[18,18,12,9],0x5,0x0,459⟩,
  ⟨[18,18,12,10],0x5,0x0,460⟩,
  ⟨[18,18,12,11],0x5,0x1000000000000,461⟩,
  ⟨[18,18,12,12],0x4,0x0,462⟩,
  ⟨[18,18,13,8],0x5,0x0,463⟩,
  ⟨[18,18,13,9],0x5,0x0,464⟩,
  ⟨[18,18,13,10],0x5,0x1000000000000,465⟩]
def gateData104 : Array RowGate := #[
  ⟨[18,18,13,11],0x4,0x0,466⟩,
  ⟨[18,18,13,12],0x4,0x1000000000,467⟩,
  ⟨[18,18,13,13],0x4,0x1000000000,468⟩,
  ⟨[18,18,14,8],0x5,0x0,469⟩,
  ⟨[18,18,14,9],0x5,0x1000000000000,470⟩,
  ⟨[18,18,14,10],0x4,0x0,471⟩,
  ⟨[18,18,14,11],0x4,0x1000000000,472⟩,
  ⟨[18,18,14,12],0x4,0x1000000000,473⟩,
  ⟨[18,18,14,13],0x4,0x1000000000,474⟩,
  ⟨[18,18,15,7],0x5,0x0,476⟩,
  ⟨[18,18,15,8],0x5,0x1000000000000,477⟩,
  ⟨[18,18,15,9],0x4,0x0,478⟩,
  ⟨[18,18,15,10],0x4,0x1000000000,479⟩,
  ⟨[18,18,15,11],0x4,0x1000000000,480⟩,
  ⟨[18,18,15,12],0x4,0x1000000000,481⟩,
  ⟨[18,18,16,7],0x5,0x0,485⟩]
def gateData105 : Array RowGate := #[
  ⟨[18,18,16,8],0x4,0x0,486⟩,
  ⟨[18,18,16,9],0x4,0x0,487⟩,
  ⟨[18,18,16,10],0x4,0x1000000000,488⟩,
  ⟨[18,18,16,11],0x4,0x1000000000,489⟩,
  ⟨[18,18,17,6],0x5,0x0,495⟩,
  ⟨[18,18,17,7],0x4,0x0,496⟩,
  ⟨[18,18,17,8],0x4,0x0,497⟩,
  ⟨[18,18,17,9],0x4,0x1000000000,498⟩,
  ⟨[18,18,17,10],0x4,0x1000000000,499⟩,
  ⟨[18,18,18,6],0x4,0x0,507⟩,
  ⟨[18,18,18,7],0x4,0x0,508⟩,
  ⟨[18,18,18,8],0x4,0x1000000000,509⟩,
  ⟨[18,18,18,9],0x4,0x1000000000,510⟩,
  ⟨[19,10,10,10],0x7,0x0,285⟩,
  ⟨[19,11,10,10],0x7,0x0,286⟩,
  ⟨[19,11,11,9],0x7,0x0,287⟩]
def gateData106 : Array RowGate := #[
  ⟨[19,11,11,10],0x6,0x0,288⟩,
  ⟨[19,11,11,11],0x6,0x0,289⟩,
  ⟨[19,12,10,10],0x6,0x0,290⟩,
  ⟨[19,12,11,9],0x6,0x0,291⟩,
  ⟨[19,12,11,10],0x6,0x0,292⟩,
  ⟨[19,12,11,11],0x6,0x0,293⟩,
  ⟨[19,12,12,9],0x6,0x0,294⟩,
  ⟨[19,12,12,10],0x6,0x0,295⟩,
  ⟨[19,12,12,11],0x6,0x0,296⟩,
  ⟨[19,12,12,12],0x5,0x0,297⟩,
  ⟨[19,13,10,10],0x6,0x0,298⟩,
  ⟨[19,13,11,9],0x6,0x0,299⟩,
  ⟨[19,13,11,10],0x6,0x0,300⟩,
  ⟨[19,13,11,11],0x6,0x1000000000000000,301⟩,
  ⟨[19,13,12,9],0x6,0x0,302⟩,
  ⟨[19,13,12,10],0x6,0x1000000000000000,303⟩]
def gateData107 : Array RowGate := #[
  ⟨[19,13,12,11],0x5,0x0,304⟩,
  ⟨[19,13,12,12],0x5,0x0,305⟩,
  ⟨[19,13,13,8],0x6,0x0,306⟩,
  ⟨[19,13,13,9],0x6,0x0,307⟩,
  ⟨[19,13,13,10],0x5,0x0,308⟩,
  ⟨[19,13,13,11],0x5,0x0,309⟩,
  ⟨[19,13,13,12],0x5,0x1000000000000,310⟩,
  ⟨[19,13,13,13],0x5,0x1000000000000,311⟩,
  ⟨[19,14,10,10],0x6,0x0,312⟩,
  ⟨[19,14,11,9],0x6,0x0,313⟩,
  ⟨[19,14,11,10],0x6,0x0,314⟩,
  ⟨[19,14,11,11],0x5,0x0,315⟩,
  ⟨[19,14,12,9],0x6,0x0,316⟩,
  ⟨[19,14,12,10],0x5,0x0,317⟩,
  ⟨[19,14,12,11],0x5,0x0,318⟩,
  ⟨[19,14,12,12],0x5,0x1000000000000,319⟩]
def gateData108 : Array RowGate := #[
  ⟨[19,14,13,8],0x6,0x0,320⟩,
  ⟨[19,14,13,9],0x5,0x0,321⟩,
  ⟨[19,14,13,10],0x5,0x0,322⟩,
  ⟨[19,14,13,11],0x5,0x0,323⟩,
  ⟨[19,14,13,12],0x5,0x1000000000000,324⟩,
  ⟨[19,14,13,13],0x5,0x1000000000000,325⟩,
  ⟨[19,14,14,8],0x5,0x0,326⟩,
  ⟨[19,14,14,9],0x5,0x0,327⟩,
  ⟨[19,14,14,10],0x5,0x0,328⟩,
  ⟨[19,14,14,11],0x5,0x1000000000000,329⟩,
  ⟨[19,14,14,12],0x5,0x1001000000000,330⟩,
  ⟨[19,14,14,13],0x4,0x0,331⟩,
  ⟨[19,14,14,14],0x4,0x1000000000,332⟩,
  ⟨[19,15,10,10],0x6,0x0,333⟩,
  ⟨[19,15,11,9],0x6,0x0,334⟩,
  ⟨[19,15,11,10],0x5,0x0,335⟩]
def gateData109 : Array RowGate := #[
  ⟨[19,15,11,11],0x5,0x0,336⟩,
  ⟨[19,15,12,9],0x5,0x0,337⟩,
  ⟨[19,15,12,10],0x5,0x0,338⟩,
  ⟨[19,15,12,11],0x5,0x1000000000000,339⟩,
  ⟨[19,15,12,12],0x5,0x1000000000000,340⟩,
  ⟨[19,15,13,8],0x5,0x0,341⟩,
  ⟨[19,15,13,9],0x5,0x0,342⟩,
  ⟨[19,15,13,10],0x5,0x1000000000000,343⟩,
  ⟨[19,15,13,11],0x5,0x1000000000000,344⟩,
  ⟨[19,15,13,12],0x5,0x1000000000000,345⟩,
  ⟨[19,15,13,13],0x4,0x0,346⟩,
  ⟨[19,15,14,8],0x5,0x0,347⟩,
  ⟨[19,15,14,9],0x5,0x0,348⟩,
  ⟨[19,15,14,10],0x5,0x1000000000000,349⟩,
  ⟨[19,15,14,11],0x5,0x1000000000000,350⟩,
  ⟨[19,15,14,12],0x4,0x0,351⟩]
def gateData110 : Array RowGate := #[
  ⟨[19,15,14,13],0x4,0x0,352⟩,
  ⟨[19,15,15,7],0x5,0x0,354⟩,
  ⟨[19,15,15,8],0x5,0x0,355⟩,
  ⟨[19,15,15,9],0x5,0x1000000000000,356⟩,
  ⟨[19,15,15,10],0x5,0x1000000000000,357⟩,
  ⟨[19,15,15,11],0x4,0x0,358⟩,
  ⟨[19,15,15,12],0x4,0x0,359⟩,
  ⟨[19,16,10,10],0x5,0x0,363⟩,
  ⟨[19,16,11,9],0x5,0x0,364⟩,
  ⟨[19,16,11,10],0x5,0x0,365⟩,
  ⟨[19,16,11,11],0x5,0x1000000000000,366⟩,
  ⟨[19,16,12,9],0x5,0x0,367⟩,
  ⟨[19,16,12,10],0x5,0x1000000000000,368⟩,
  ⟨[19,16,12,11],0x5,0x1000000000000,369⟩,
  ⟨[19,16,12,12],0x5,0x1000000000000,370⟩,
  ⟨[19,16,13,8],0x5,0x0,371⟩]
def gateData111 : Array RowGate := #[
  ⟨[19,16,13,9],0x5,0x0,372⟩,
  ⟨[19,16,13,10],0x5,0x1000000000000,373⟩,
  ⟨[19,16,13,11],0x5,0x0,374⟩,
  ⟨[19,16,13,12],0x4,0x0,375⟩,
  ⟨[19,16,13,13],0x4,0x0,376⟩,
  ⟨[19,16,14,8],0x5,0x0,377⟩,
  ⟨[19,16,14,9],0x5,0x1000000000000,378⟩,
  ⟨[19,16,14,10],0x5,0x0,379⟩,
  ⟨[19,16,14,11],0x4,0x0,380⟩,
  ⟨[19,16,14,12],0x4,0x1000000000,381⟩,
  ⟨[19,16,15,7],0x5,0x0,384⟩,
  ⟨[19,16,15,8],0x5,0x1000000000000,385⟩,
  ⟨[19,16,15,9],0x5,0x1000000000000,386⟩,
  ⟨[19,16,15,10],0x4,0x0,387⟩,
  ⟨[19,16,15,11],0x4,0x0,388⟩,
  ⟨[19,16,16,7],0x5,0x0,393⟩]
def gateData112 : Array RowGate := #[
  ⟨[19,16,16,8],0x5,0x0,394⟩,
  ⟨[19,16,16,9],0x4,0x0,395⟩,
  ⟨[19,16,16,10],0x4,0x0,396⟩,
  ⟨[19,17,10,10],0x5,0x0,403⟩,
  ⟨[19,17,11,9],0x5,0x0,404⟩,
  ⟨[19,17,11,10],0x5,0x0,405⟩,
  ⟨[19,17,11,11],0x5,0x1000000000000,406⟩,
  ⟨[19,17,12,9],0x5,0x0,407⟩,
  ⟨[19,17,12,10],0x5,0x1000000000000,408⟩,
  ⟨[19,17,12,11],0x5,0x1000000000000,409⟩,
  ⟨[19,17,12,12],0x4,0x0,410⟩,
  ⟨[19,17,13,8],0x5,0x0,411⟩,
  ⟨[19,17,13,9],0x5,0x0,412⟩,
  ⟨[19,17,13,10],0x5,0x1000000000000,413⟩,
  ⟨[19,17,13,11],0x4,0x0,414⟩,
  ⟨[19,17,13,12],0x4,0x0,415⟩]
def gateData113 : Array RowGate := #[
  ⟨[19,17,14,8],0x5,0x1000000000000,417⟩,
  ⟨[19,17,14,9],0x5,0x0,418⟩,
  ⟨[19,17,14,10],0x4,0x0,419⟩,
  ⟨[19,17,14,11],0x4,0x0,420⟩,
  ⟨[19,17,15,7],0x5,0x0,424⟩,
  ⟨[19,17,15,8],0x5,0x0,425⟩,
  ⟨[19,17,15,9],0x4,0x0,426⟩,
  ⟨[19,17,15,10],0x4,0x0,427⟩,
  ⟨[19,17,16,7],0x5,0x0,433⟩,
  ⟨[19,17,16,8],0x4,0x0,434⟩,
  ⟨[19,17,16,9],0x4,0x0,435⟩,
  ⟨[19,17,17,6],0x5,0x0,443⟩,
  ⟨[19,17,17,7],0x4,0x0,444⟩,
  ⟨[19,17,17,8],0x4,0x0,445⟩,
  ⟨[19,18,10,10],0x5,0x0,455⟩,
  ⟨[19,18,11,9],0x5,0x0,456⟩]
def gateData114 : Array RowGate := #[
  ⟨[19,18,11,10],0x5,0x1000000000000,457⟩,
  ⟨[19,18,11,11],0x5,0x0,458⟩,
  ⟨[19,18,12,9],0x5,0x0,459⟩,
  ⟨[19,18,12,10],0x5,0x0,460⟩,
  ⟨[19,18,12,11],0x4,0x0,461⟩,
  ⟨[19,18,12,12],0x4,0x0,462⟩,
  ⟨[19,18,13,8],0x5,0x0,463⟩,
  ⟨[19,18,13,9],0x5,0x0,464⟩,
  ⟨[19,18,13,10],0x4,0x0,465⟩,
  ⟨[19,18,13,11],0x4,0x0,466⟩,
  ⟨[19,18,14,8],0x5,0x0,469⟩,
  ⟨[19,18,14,9],0x4,0x0,470⟩,
  ⟨[19,18,14,10],0x4,0x0,471⟩,
  ⟨[19,18,15,7],0x5,0x0,476⟩,
  ⟨[19,18,15,8],0x4,0x0,477⟩,
  ⟨[19,18,15,9],0x4,0x0,478⟩]
def gateData115 : Array RowGate := #[
  ⟨[19,18,16,7],0x4,0x0,485⟩,
  ⟨[19,18,16,8],0x4,0x0,486⟩,
  ⟨[19,18,17,6],0x4,0x0,495⟩,
  ⟨[19,18,17,7],0x4,0x0,496⟩,
  ⟨[19,18,18,6],0x4,0x0,507⟩,
  ⟨[19,19,10,10],0x5,0x0,520⟩,
  ⟨[19,19,11,9],0x5,0x0,521⟩,
  ⟨[19,19,11,10],0x5,0x0,522⟩,
  ⟨[19,19,11,11],0x4,0x0,523⟩,
  ⟨[19,19,12,9],0x5,0x0,524⟩,
  ⟨[19,19,12,10],0x4,0x0,525⟩,
  ⟨[19,19,12,11],0x4,0x0,526⟩,
  ⟨[19,19,13,8],0x5,0x0,528⟩,
  ⟨[19,19,13,9],0x4,0x0,529⟩,
  ⟨[19,19,13,10],0x4,0x0,530⟩,
  ⟨[19,19,14,8],0x4,0x0,534⟩]
def gateData116 : Array RowGate := #[
  ⟨[19,19,14,9],0x4,0x0,535⟩,
  ⟨[19,19,15,7],0x4,0x0,541⟩,
  ⟨[19,19,15,8],0x4,0x0,542⟩,
  ⟨[19,19,16,7],0x4,0x0,550⟩,
  ⟨[19,19,17,6],0x4,0x0,560⟩,
  ⟨[20,10,10,10],0x7,0x0,285⟩,
  ⟨[20,11,10,10],0x6,0x0,286⟩,
  ⟨[20,11,11,9],0x6,0x0,287⟩,
  ⟨[20,11,11,10],0x6,0x0,288⟩,
  ⟨[20,11,11,11],0x6,0x0,289⟩,
  ⟨[20,12,10,10],0x6,0x0,290⟩,
  ⟨[20,12,11,9],0x6,0x0,291⟩,
  ⟨[20,12,11,10],0x6,0x0,292⟩,
  ⟨[20,12,11,11],0x6,0x1000000000000000,293⟩,
  ⟨[20,12,12,9],0x6,0x0,294⟩,
  ⟨[20,12,12,10],0x6,0x1000000000000000,295⟩]
def gateData117 : Array RowGate := #[
  ⟨[20,12,12,11],0x5,0x0,296⟩,
  ⟨[20,12,12,12],0x5,0x0,297⟩,
  ⟨[20,13,10,10],0x6,0x0,298⟩,
  ⟨[20,13,11,9],0x6,0x0,299⟩,
  ⟨[20,13,11,10],0x6,0x1000000000000000,300⟩,
  ⟨[20,13,11,11],0x5,0x0,301⟩,
  ⟨[20,13,12,9],0x6,0x0,302⟩,
  ⟨[20,13,12,10],0x5,0x0,303⟩,
  ⟨[20,13,12,11],0x5,0x0,304⟩,
  ⟨[20,13,12,12],0x5,0x0,305⟩,
  ⟨[20,13,13,8],0x6,0x0,306⟩,
  ⟨[20,13,13,9],0x5,0x0,307⟩,
  ⟨[20,13,13,10],0x5,0x0,308⟩,
  ⟨[20,13,13,11],0x5,0x0,309⟩,
  ⟨[20,13,13,12],0x5,0x1000000000000,310⟩,
  ⟨[20,13,13,13],0x5,0x1000000000000,311⟩]
def gateData118 : Array RowGate := #[
  ⟨[20,14,10,10],0x6,0x0,312⟩,
  ⟨[20,14,11,9],0x6,0x0,313⟩,
  ⟨[20,14,11,10],0x5,0x0,314⟩,
  ⟨[20,14,11,11],0x5,0x0,315⟩,
  ⟨[20,14,12,9],0x5,0x0,316⟩,
  ⟨[20,14,12,10],0x5,0x0,317⟩,
  ⟨[20,14,12,11],0x5,0x0,318⟩,
  ⟨[20,14,12,12],0x5,0x1000000000000,319⟩,
  ⟨[20,14,13,8],0x5,0x0,320⟩,
  ⟨[20,14,13,9],0x5,0x0,321⟩,
  ⟨[20,14,13,10],0x5,0x0,322⟩,
  ⟨[20,14,13,11],0x5,0x0,323⟩,
  ⟨[20,14,13,12],0x5,0x1000000000000,324⟩,
  ⟨[20,14,14,8],0x5,0x0,326⟩,
  ⟨[20,14,14,9],0x5,0x0,327⟩,
  ⟨[20,14,14,10],0x5,0x0,328⟩]
def gateData119 : Array RowGate := #[
  ⟨[20,14,14,11],0x5,0x1000000000000,329⟩,
  ⟨[20,15,10,10],0x5,0x0,333⟩,
  ⟨[20,15,11,9],0x5,0x0,334⟩,
  ⟨[20,15,11,10],0x5,0x0,335⟩,
  ⟨[20,15,11,11],0x5,0x0,336⟩,
  ⟨[20,15,12,9],0x5,0x0,337⟩,
  ⟨[20,15,12,10],0x5,0x0,338⟩,
  ⟨[20,15,12,11],0x5,0x1000000000000,339⟩,
  ⟨[20,15,12,12],0x5,0x1000000000000,340⟩,
  ⟨[20,15,13,8],0x5,0x0,341⟩,
  ⟨[20,15,13,9],0x5,0x0,342⟩,
  ⟨[20,15,13,10],0x5,0x1000000000000,343⟩,
  ⟨[20,15,13,11],0x5,0x1000000000000,344⟩,
  ⟨[20,15,14,8],0x5,0x0,347⟩,
  ⟨[20,15,14,9],0x5,0x0,348⟩,
  ⟨[20,15,14,10],0x5,0x1000000000000,349⟩]
def gateData120 : Array RowGate := #[
  ⟨[20,15,15,7],0x5,0x0,354⟩,
  ⟨[20,15,15,8],0x5,0x0,355⟩,
  ⟨[20,15,15,9],0x5,0x1000000000000,356⟩,
  ⟨[20,16,10,10],0x5,0x0,363⟩,
  ⟨[20,16,11,9],0x5,0x0,364⟩,
  ⟨[20,16,11,10],0x5,0x0,365⟩,
  ⟨[20,16,11,11],0x5,0x1000000000000,366⟩,
  ⟨[20,16,12,9],0x5,0x0,367⟩,
  ⟨[20,16,12,10],0x5,0x1000000000000,368⟩,
  ⟨[20,16,12,11],0x5,0x1000000000000,369⟩,
  ⟨[20,16,13,8],0x5,0x0,371⟩,
  ⟨[20,16,13,9],0x5,0x0,372⟩,
  ⟨[20,16,13,10],0x5,0x1000000000000,373⟩,
  ⟨[20,16,14,8],0x5,0x0,377⟩,
  ⟨[20,16,14,9],0x5,0x1000000000000,378⟩,
  ⟨[20,16,15,7],0x5,0x0,384⟩]
def gateData121 : Array RowGate := #[
  ⟨[20,16,15,8],0x5,0x1000000000000,385⟩,
  ⟨[20,16,16,7],0x5,0x0,393⟩,
  ⟨[20,17,10,10],0x5,0x0,403⟩,
  ⟨[20,17,11,9],0x5,0x0,404⟩,
  ⟨[20,17,11,10],0x5,0x0,405⟩,
  ⟨[20,17,11,11],0x5,0x1000000000000,406⟩,
  ⟨[20,17,12,9],0x5,0x0,407⟩,
  ⟨[20,17,12,10],0x5,0x1000000000000,408⟩,
  ⟨[20,17,13,8],0x5,0x0,411⟩,
  ⟨[20,17,13,9],0x5,0x0,412⟩,
  ⟨[20,17,14,8],0x5,0x1000000000000,417⟩,
  ⟨[20,17,15,7],0x5,0x0,424⟩,
  ⟨[20,18,10,10],0x5,0x0,455⟩,
  ⟨[20,18,11,9],0x5,0x0,456⟩,
  ⟨[20,18,11,10],0x5,0x1000000000000,457⟩,
  ⟨[20,18,12,9],0x5,0x0,459⟩]
def gateData122 : Array RowGate := #[
  ⟨[20,18,13,8],0x5,0x0,463⟩,
  ⟨[20,19,10,10],0x5,0x0,520⟩,
  ⟨[20,19,11,9],0x5,0x0,521⟩,
  ⟨[21,10,10,10],0x6,0x0,285⟩,
  ⟨[21,11,10,10],0x6,0x0,286⟩,
  ⟨[21,11,11,9],0x6,0x0,287⟩,
  ⟨[21,11,11,10],0x6,0x0,288⟩,
  ⟨[21,11,11,11],0x6,0x0,289⟩,
  ⟨[21,12,10,10],0x6,0x0,290⟩,
  ⟨[21,12,11,9],0x6,0x0,291⟩,
  ⟨[21,12,11,10],0x6,0x0,292⟩,
  ⟨[21,12,11,11],0x5,0x0,293⟩,
  ⟨[21,12,12,9],0x6,0x0,294⟩,
  ⟨[21,12,12,10],0x5,0x0,295⟩,
  ⟨[21,12,12,11],0x5,0x0,296⟩,
  ⟨[21,12,12,12],0x5,0x1000000000000,297⟩]
def gateData123 : Array RowGate := #[
  ⟨[21,13,10,10],0x6,0x0,298⟩,
  ⟨[21,13,11,9],0x6,0x0,299⟩,
  ⟨[21,13,11,10],0x5,0x0,300⟩,
  ⟨[21,13,11,11],0x5,0x0,301⟩,
  ⟨[21,13,12,9],0x5,0x0,302⟩,
  ⟨[21,13,12,10],0x5,0x0,303⟩,
  ⟨[21,13,12,11],0x5,0x1000000000000,304⟩,
  ⟨[21,13,13,8],0x5,0x0,306⟩,
  ⟨[21,13,13,9],0x5,0x0,307⟩,
  ⟨[21,13,13,10],0x5,0x0,308⟩,
  ⟨[21,14,10,10],0x5,0x0,312⟩,
  ⟨[21,14,11,9],0x5,0x0,313⟩,
  ⟨[21,14,11,10],0x5,0x0,314⟩,
  ⟨[21,14,11,11],0x5,0x0,315⟩,
  ⟨[21,14,12,9],0x5,0x0,316⟩,
  ⟨[21,14,12,10],0x5,0x0,317⟩]
def gateData124 : Array RowGate := #[
  ⟨[21,14,13,8],0x5,0x0,320⟩,
  ⟨[21,14,13,9],0x5,0x0,321⟩,
  ⟨[21,14,14,8],0x5,0x0,326⟩,
  ⟨[21,15,10,10],0x5,0x0,333⟩,
  ⟨[21,15,11,9],0x5,0x0,334⟩,
  ⟨[21,15,11,10],0x5,0x0,335⟩,
  ⟨[21,15,12,9],0x5,0x0,337⟩,
  ⟨[21,15,13,8],0x5,0x0,341⟩,
  ⟨[21,16,10,10],0x5,0x0,363⟩,
  ⟨[21,16,11,9],0x5,0x0,364⟩,
  ⟨[22,10,10,10],0x6,0x0,285⟩,
  ⟨[22,11,10,10],0x6,0x0,286⟩,
  ⟨[22,11,11,9],0x6,0x0,287⟩,
  ⟨[22,11,11,10],0x6,0x0,288⟩,
  ⟨[22,11,11,11],0x5,0x0,289⟩,
  ⟨[22,12,10,10],0x6,0x0,290⟩]
def gateData125 : Array RowGate := #[
  ⟨[22,12,11,9],0x6,0x0,291⟩,
  ⟨[22,12,11,10],0x5,0x0,292⟩,
  ⟨[22,12,12,9],0x5,0x0,294⟩,
  ⟨[22,13,10,10],0x5,0x0,298⟩,
  ⟨[22,13,11,9],0x5,0x0,299⟩,
  ⟨[23,10,10,10],0x6,0x0,285⟩,
  ⟨[10,10,10,10,10],0x40401809,0x3003003002002003006002000000000001001000000000000000000000,1041⟩,
  ⟨[11,10,10,10,10],0x40301808,0x11d00300300211c003002000000000001000000000000000000000,1041⟩,
  ⟨[11,11,10,10,10],0x201408,0x3003003002000000000086001000000000000000000,1042⟩,
  ⟨[11,11,11,10,10],0x201407,0x300311b003002000000001000000000000000000,1043⟩,
  ⟨[11,11,11,11,9],0x201407,0x11a003119003002000000001000000000000000000,1044⟩,
  ⟨[11,11,11,11,10],0x101007,0x3118006000000117001000000000000000,1045⟩,
  ⟨[11,11,11,11,11],0x101007,0x3116003002000001001001000000000000,1046⟩,
  ⟨[12,10,10,10,10],0x301408,0x3003002003006002000000001000000000000000000000,1041⟩,
  ⟨[12,11,10,10,10],0x201007,0x3003006002000000001000000000000000000,1042⟩,
  ⟨[12,11,11,10,10],0x201007,0x3003003006000000001000000000000000000,1043⟩]
def gateData126 : Array RowGate := #[
  ⟨[12,11,11,11,9],0x201007,0x115003003006002000001000000000000000000,1044⟩,
  ⟨[12,11,11,11,10],0x101006,0x3114003000000001000000000000000,1045⟩,
  ⟨[12,11,11,11,11],0xc06,0x113002000001001000000000000,1046⟩,
  ⟨[12,12,10,10,10],0x201007,0x112003003006002000001000000000000000000,1047⟩,
  ⟨[12,12,11,10,10],0x101007,0x30030060000000a7000000000000000000,1048⟩,
  ⟨[12,12,11,11,9],0x101007,0x31110030000000a7000000000000000000,1049⟩,
  ⟨[12,12,11,11,10],0xc06,0x3002000001000000000000000,1050⟩,
  ⟨[12,12,11,11,11],0xc06,0x110006000001001000000000000,1051⟩,
  ⟨[12,12,12,10,10],0xc06,0x3002000001000000000000000,1052⟩,
  ⟨[12,12,12,11,9],0xc06,0x3002000001000000000000000,1053⟩,
  ⟨[12,12,12,11,10],0xc06,0x6002000001001000000000000,1054⟩,
  ⟨[12,12,12,11,11],0xc06,0x3006000001001000000000000,1055⟩,
  ⟨[12,12,12,12,9],0xc06,0x10f002000001001000000000000,1056⟩,
  ⟨[12,12,12,12,10],0xc06,0x3002000001001000000000000,1057⟩,
  ⟨[12,12,12,12,11],0xc05,0x10e003002001000000000000,1058⟩,
  ⟨[12,12,12,12,12],0x805,0x10d003001001000000000,1059⟩]
def gateData127 : Array RowGate := #[
  ⟨[12,15,15,13,12],0x3,0x1000000,1197⟩,
  ⟨[12,16,15,13,12],0x3,0x1000000,1275⟩,
  ⟨[12,17,15,13,12],0x3,0x1000000,1393⟩,
  ⟨[13,10,10,10,10],0x101007,0x2006002000000001000000000000000000,1041⟩,
  ⟨[13,11,10,10,10],0x201007,0x3003006002000000001001000000000000000,1042⟩,
  ⟨[13,11,11,10,10],0x201006,0x3003003006000000001000000000000000,1043⟩,
  ⟨[13,11,11,11,9],0x101007,0x3003006002000001001000000000000000,1044⟩,
  ⟨[13,11,11,11,10],0x101006,0x310c003002000001001000000000000,1045⟩,
  ⟨[13,11,11,11,11],0xc06,0xa6003002001001000000000000,1046⟩,
  ⟨[13,12,10,10,10],0x201006,0x10b003003006002000001000000000000000,1047⟩,
  ⟨[13,12,11,10,10],0x101006,0x3003006002000000000000000000000,1048⟩,
  ⟨[13,12,11,11,9],0x101006,0x310a003002000000000000000000000,1049⟩,
  ⟨[13,12,11,11,10],0xc06,0x3006000001000000000000000,1050⟩,
  ⟨[13,12,11,11,11],0xc05,0x109003002001000000000000,1051⟩,
  ⟨[13,12,12,10,10],0xc06,0x3006000001000000000000000,1052⟩,
  ⟨[13,12,12,11,9],0xc06,0x3006000001000000000000000,1053⟩]
def gateData128 : Array RowGate := #[
  ⟨[13,12,12,11,10],0xc05,0x3006000001000000000000,1054⟩,
  ⟨[13,12,12,11,11],0x805,0x3000001000000000000,1055⟩,
  ⟨[13,12,12,12,9],0xc05,0x84003002001000000000000,1056⟩,
  ⟨[13,12,12,12,10],0x805,0x2000001000000000000,1057⟩,
  ⟨[13,12,12,12,11],0x805,0x85002001000000000000,1058⟩,
  ⟨[13,12,12,12,12],0x4,0x1000000000,1059⟩,
  ⟨[13,13,10,10,10],0x201006,0xa5003003006002000001001000000000000,1060⟩,
  ⟨[13,13,11,10,10],0xc06,0x3002000001000000000000000,1061⟩,
  ⟨[13,13,11,11,9],0xc06,0x3006000001000000000000000,1062⟩,
  ⟨[13,13,11,11,10],0xc05,0x84003002001000000000000,1063⟩,
  ⟨[13,13,11,11,11],0x805,0x83003001000000000000,1064⟩,
  ⟨[13,13,12,10,10],0xc05,0x3006000001000000000000,1065⟩,
  ⟨[13,13,12,11,9],0xc05,0x84003002001000000000000,1066⟩,
  ⟨[13,13,12,11,10],0xc05,0xa4003000001000000000000,1067⟩,
  ⟨[13,13,12,11,11],0x805,0x82002001001000000000,1068⟩,
  ⟨[13,13,12,12,9],0x805,0x83003001000000000000,1069⟩]
def gateData129 : Array RowGate := #[
  ⟨[13,13,12,12,10],0x805,0x108002001000000000000,1070⟩,
  ⟨[13,13,12,12,11],0x4,0x1000000000,1071⟩,
  ⟨[13,13,12,12,12],0x4,0x1000000000,1072⟩,
  ⟨[13,13,13,10,10],0xc05,0xa4003000001000000000000,1073⟩,
  ⟨[13,13,13,11,9],0x805,0x83003001000000000000,1074⟩,
  ⟨[13,13,13,11,10],0x805,0x82002107000000000000,1075⟩,
  ⟨[13,13,13,11,11],0x4,0x1000000000,1076⟩,
  ⟨[13,13,13,12,9],0x805,0x106002001000000000000,1077⟩,
  ⟨[13,13,13,12,10],0x4,0x1000000000,1078⟩,
  ⟨[13,13,13,12,11],0x4,0x1000000000,1079⟩,
  ⟨[13,13,13,12,12],0x4,0x1000000000,1080⟩,
  ⟨[13,13,13,13,8],0x805,0x82002001000000000000,1081⟩,
  ⟨[13,13,13,13,9],0x4,0x1000000000,1082⟩,
  ⟨[13,13,13,13,10],0x4,0x1000000000,1083⟩,
  ⟨[13,13,13,13,11],0x4,0x1000000000,1084⟩,
  ⟨[13,13,13,13,12],0x4,0x1001000000,1085⟩]
def gateData130 : Array RowGate := #[
  ⟨[13,13,13,13,13],0x3,0x1000000,1086⟩,
  ⟨[13,15,15,13,13],0x3,0x1000000,1198⟩,
  ⟨[13,16,15,13,13],0x2,0x0,1276⟩,
  ⟨[13,17,15,13,13],0x2,0x1000,1394⟩,
  ⟨[14,10,10,10,10],0x101007,0x3003002000000001000000000000000000,1041⟩,
  ⟨[14,11,10,10,10],0x101007,0x3003002000000105001000000000000000,1042⟩,
  ⟨[14,11,11,10,10],0x101006,0x104103006000000001000000000000000,1043⟩,
  ⟨[14,11,11,11,9],0x101006,0xa3102006002000001000000000000000,1044⟩,
  ⟨[14,11,11,11,10],0xc05,0x3002000001000000000000,1045⟩,
  ⟨[14,11,11,11,11],0x5,0x1000000000000,1046⟩,
  ⟨[14,12,10,10,10],0x101006,0xa3101006002000001000000000000000,1047⟩,
  ⟨[14,12,11,10,10],0xc05,0x6002000000000000000000,1048⟩,
  ⟨[14,12,11,11,9],0xc05,0x3002000000000000000000,1049⟩,
  ⟨[14,12,11,11,10],0x5,0x1000000000000,1050⟩,
  ⟨[14,12,11,11,11],0x5,0x1000000000000,1051⟩,
  ⟨[14,12,12,10,10],0x5,0x1000000000000,1052⟩]
def gateData131 : Array RowGate := #[
  ⟨[14,12,12,11,9],0x5,0x1000000000000,1053⟩,
  ⟨[14,12,12,11,10],0x5,0x1000000000000,1054⟩,
  ⟨[14,12,12,11,11],0x4,0x1000000000,1055⟩,
  ⟨[14,12,12,12,9],0x5,0x1000000000000,1056⟩,
  ⟨[14,12,12,12,10],0x4,0x1000000000,1057⟩,
  ⟨[14,12,12,12,11],0x4,0x0,1058⟩,
  ⟨[14,12,12,12,12],0x4,0x1000000000,1059⟩,
  ⟨[14,13,10,10,10],0xc05,0x6002000001000000000000,1060⟩,
  ⟨[14,13,11,10,10],0x5,0x1000000000000,1061⟩,
  ⟨[14,13,11,11,9],0x5,0x1000000000000,1062⟩,
  ⟨[14,13,11,11,10],0x5,0x1000000000000,1063⟩,
  ⟨[14,13,11,11,11],0x4,0x1000000000,1064⟩,
  ⟨[14,13,12,10,10],0x5,0x1000000000000,1065⟩,
  ⟨[14,13,12,11,9],0x5,0x1000000000000,1066⟩,
  ⟨[14,13,12,11,10],0x4,0x1000000000,1067⟩,
  ⟨[14,13,12,11,11],0x4,0x1000000000,1068⟩]
def gateData132 : Array RowGate := #[
  ⟨[14,13,12,12,9],0x4,0x1000000000,1069⟩,
  ⟨[14,13,12,12,10],0x4,0x0,1070⟩,
  ⟨[14,13,12,12,11],0x4,0x1000000000,1071⟩,
  ⟨[14,13,12,12,12],0x4,0xa2000000000,1072⟩,
  ⟨[14,13,13,10,10],0x4,0x1000000000,1073⟩,
  ⟨[14,13,13,11,9],0x4,0x1000000000,1074⟩,
  ⟨[14,13,13,11,10],0x4,0x0,1075⟩,
  ⟨[14,13,13,11,11],0x4,0x1000000000,1076⟩,
  ⟨[14,13,13,12,9],0x4,0x0,1077⟩,
  ⟨[14,13,13,12,10],0x4,0x1000000000,1078⟩,
  ⟨[14,13,13,12,11],0x4,0x1000000000,1079⟩,
  ⟨[14,13,13,12,12],0x4,0x1000000000,1080⟩,
  ⟨[14,13,13,13,8],0x4,0x0,1081⟩,
  ⟨[14,13,13,13,9],0x4,0x1000000000,1082⟩,
  ⟨[14,13,13,13,10],0x4,0xa2000000000,1083⟩,
  ⟨[14,13,13,13,11],0x4,0x1000000000,1084⟩]
def gateData133 : Array RowGate := #[
  ⟨[14,13,13,13,12],0x3,0x1000000,1085⟩,
  ⟨[14,13,13,13,13],0x3,0x1000000,1086⟩,
  ⟨[14,14,10,10,10],0x5,0x1000000000000,1087⟩,
  ⟨[14,14,11,10,10],0x5,0x1000000000000,1088⟩,
  ⟨[14,14,11,11,9],0x5,0x1000000000000,1089⟩,
  ⟨[14,14,11,11,10],0x4,0x1000000000,1090⟩,
  ⟨[14,14,11,11,11],0x4,0x0,1091⟩,
  ⟨[14,14,12,10,10],0x4,0x1000000000,1092⟩,
  ⟨[14,14,12,11,9],0x4,0x1000000000,1093⟩,
  ⟨[14,14,12,11,10],0x4,0x0,1094⟩,
  ⟨[14,14,12,11,11],0x804,0x100003001000000000,1095⟩,
  ⟨[14,14,12,12,9],0x4,0x0,1096⟩,
  ⟨[14,14,12,12,10],0x4,0x1000000000,1097⟩,
  ⟨[14,14,12,12,11],0x404,0xff001000000000,1098⟩,
  ⟨[14,14,12,12,12],0x4,0x1001000000,1099⟩,
  ⟨[14,14,13,10,10],0x4,0x0,1100⟩]
def gateData134 : Array RowGate := #[
  ⟨[14,14,13,11,9],0x4,0x0,1101⟩,
  ⟨[14,14,13,11,10],0x4,0x1000000000,1102⟩,
  ⟨[14,14,13,11,11],0x4,0x1000000000,1103⟩,
  ⟨[14,14,13,12,9],0x4,0x0,1104⟩,
  ⟨[14,14,13,12,10],0x4,0x1000000000,1105⟩,
  ⟨[14,14,13,12,11],0x4,0x1000000000,1106⟩,
  ⟨[14,14,13,12,12],0x3,0x1000000,1107⟩,
  ⟨[14,14,13,13,8],0x4,0x1000000000,1108⟩,
  ⟨[14,14,13,13,9],0x4,0x1000000000,1109⟩,
  ⟨[14,14,13,13,10],0x4,0x1000000000,1110⟩,
  ⟨[14,14,13,13,11],0x3,0x1000000,1111⟩,
  ⟨[14,14,13,13,12],0x3,0x1000000,1112⟩,
  ⟨[14,14,13,13,13],0x3,0x1000000,1113⟩,
  ⟨[14,14,14,10,10],0x4,0x1000000000,1114⟩,
  ⟨[14,14,14,11,9],0x4,0x1000000000,1115⟩,
  ⟨[14,14,14,11,10],0x4,0x1000000000,1116⟩]
def gateData135 : Array RowGate := #[
  ⟨[14,14,14,11,11],0x4,0x1000000000,1117⟩,
  ⟨[14,14,14,12,9],0x4,0x1000000000,1118⟩,
  ⟨[14,14,14,12,10],0x4,0x1000000000,1119⟩,
  ⟨[14,14,14,12,11],0x3,0x0,1120⟩,
  ⟨[14,14,14,12,12],0x3,0x1000000,1121⟩,
  ⟨[14,14,14,13,8],0x4,0x1000000000,1122⟩,
  ⟨[14,14,14,13,9],0x4,0x1000000000,1123⟩,
  ⟨[14,14,14,13,10],0x3,0x1000000,1124⟩,
  ⟨[14,14,14,13,11],0x3,0x1000000,1125⟩,
  ⟨[14,14,14,13,12],0x3,0x1000000,1126⟩,
  ⟨[14,14,14,13,13],0x3,0x1000000,1127⟩,
  ⟨[14,14,14,14,8],0x4,0x1000000000,1128⟩,
  ⟨[14,14,14,14,9],0x3,0x1000000,1129⟩,
  ⟨[14,14,14,14,10],0x3,0x0,1130⟩,
  ⟨[14,14,14,14,11],0x3,0x1000000,1131⟩,
  ⟨[14,14,14,14,13],0x3,0x1000000,1133⟩]
def gateData136 : Array RowGate := #[
  ⟨[14,14,15,14,14],0x2,0x1000,1135⟩,
  ⟨[14,14,17,14,12],0x2,0x0,1136⟩,
  ⟨[14,15,14,14,14],0x2,0x0,1184⟩,
  ⟨[14,15,15,14,14],0x2,0x1000,1205⟩,
  ⟨[15,10,10,10,10],0x5,0x0,1041⟩,
  ⟨[15,11,10,10,10],0x5,0x0,1042⟩,
  ⟨[15,11,11,10,10],0x5,0x0,1043⟩,
  ⟨[15,11,11,11,9],0x5,0x0,1044⟩,
  ⟨[15,11,11,11,10],0x5,0x1000000000000,1045⟩,
  ⟨[15,11,11,11,11],0x5,0x1000000000000,1046⟩,
  ⟨[15,12,10,10,10],0x5,0x0,1047⟩,
  ⟨[15,12,11,10,10],0x5,0x0,1048⟩,
  ⟨[15,12,11,11,9],0x5,0x0,1049⟩,
  ⟨[15,12,11,11,10],0x5,0x1000000000000,1050⟩,
  ⟨[15,12,11,11,11],0x4,0x0,1051⟩,
  ⟨[15,12,12,10,10],0x5,0x1000000000000,1052⟩]
def gateData137 : Array RowGate := #[
  ⟨[15,12,12,11,9],0x5,0x1000000000000,1053⟩,
  ⟨[15,12,12,11,10],0x4,0x0,1054⟩,
  ⟨[15,12,12,11,11],0x4,0x1000000000,1055⟩,
  ⟨[15,12,12,12,9],0x4,0x0,1056⟩,
  ⟨[15,12,12,12,10],0x4,0x1000000000,1057⟩,
  ⟨[15,12,12,12,11],0x4,0x1000000000,1058⟩,
  ⟨[15,12,12,12,12],0x4,0x1001000000,1059⟩,
  ⟨[15,13,10,10,10],0x5,0x1000000000000,1060⟩,
  ⟨[15,13,11,10,10],0x5,0x1000000000000,1061⟩,
  ⟨[15,13,11,11,9],0x5,0x1000000000000,1062⟩,
  ⟨[15,13,11,11,10],0x4,0x0,1063⟩,
  ⟨[15,13,11,11,11],0x4,0x1000000000,1064⟩,
  ⟨[15,13,12,10,10],0x4,0x0,1065⟩,
  ⟨[15,13,12,11,9],0x4,0x0,1066⟩,
  ⟨[15,13,12,11,10],0x4,0x1000000000,1067⟩,
  ⟨[15,13,12,11,11],0x4,0x1000000000,1068⟩]
def gateData138 : Array RowGate := #[
  ⟨[15,13,12,12,9],0x4,0x1000000000,1069⟩,
  ⟨[15,13,12,12,10],0x4,0x1000000000,1070⟩,
  ⟨[15,13,12,12,11],0x4,0x1000000000,1071⟩,
  ⟨[15,13,13,10,10],0x4,0x1000000000,1073⟩,
  ⟨[15,13,13,11,9],0x4,0x1000000000,1074⟩,
  ⟨[15,13,13,11,10],0x4,0x1000000000,1075⟩,
  ⟨[15,13,13,11,11],0x4,0x1000000000,1076⟩,
  ⟨[15,13,13,12,9],0x4,0x1000000000,1077⟩,
  ⟨[15,13,13,12,10],0x4,0x1000000000,1078⟩,
  ⟨[15,13,13,12,11],0x4,0x1000000000,1079⟩,
  ⟨[15,13,13,12,12],0x3,0x0,1080⟩,
  ⟨[15,13,13,13,8],0x4,0x1000000000,1081⟩,
  ⟨[15,13,13,13,9],0x4,0x1000000000,1082⟩,
  ⟨[15,13,13,13,11],0x3,0x0,1084⟩,
  ⟨[15,13,13,13,12],0x3,0x1000000,1085⟩,
  ⟨[15,13,13,13,13],0x3,0x1000000,1086⟩]
def gateData139 : Array RowGate := #[
  ⟨[15,14,10,10,10],0x5,0x1000000000000,1087⟩,
  ⟨[15,14,11,10,10],0x4,0x0,1088⟩,
  ⟨[15,14,11,11,9],0x4,0x0,1089⟩,
  ⟨[15,14,11,11,10],0x4,0x1000000000,1090⟩,
  ⟨[15,14,11,11,11],0x4,0x1000000000,1091⟩,
  ⟨[15,14,12,10,10],0x4,0x1000000000,1092⟩,
  ⟨[15,14,12,11,9],0x4,0x1000000000,1093⟩,
  ⟨[15,14,12,11,10],0x4,0x1000000000,1094⟩,
  ⟨[15,14,12,11,11],0x804,0xa1003001000000000,1095⟩,
  ⟨[15,14,12,12,9],0x4,0x1000000000,1096⟩,
  ⟨[15,14,12,12,10],0x4,0x1000000000,1097⟩,
  ⟨[15,14,12,12,11],0x4,0x1001000000,1098⟩,
  ⟨[15,14,12,12,12],0x3,0x1000000,1099⟩,
  ⟨[15,14,13,10,10],0x4,0x1000000000,1100⟩,
  ⟨[15,14,13,11,9],0x4,0x1000000000,1101⟩,
  ⟨[15,14,13,11,10],0x4,0x1000000000,1102⟩]
def gateData140 : Array RowGate := #[
  ⟨[15,14,13,11,11],0x4,0x1001000000,1103⟩,
  ⟨[15,14,13,12,9],0x4,0x1000000000,1104⟩,
  ⟨[15,14,13,12,10],0x4,0x1001000000,1105⟩,
  ⟨[15,14,13,12,11],0x3,0x0,1106⟩,
  ⟨[15,14,13,12,12],0x3,0x1000000,1107⟩,
  ⟨[15,14,13,13,8],0x4,0x1000000000,1108⟩,
  ⟨[15,14,13,13,9],0x4,0x1001000000,1109⟩,
  ⟨[15,14,13,13,10],0x3,0x0,1110⟩,
  ⟨[15,14,13,13,11],0x3,0x1000000,1111⟩,
  ⟨[15,14,13,13,12],0x3,0x1000000,1112⟩,
  ⟨[15,14,13,13,13],0x3,0x1000000,1113⟩,
  ⟨[15,14,14,10,10],0x4,0x1000000000,1114⟩,
  ⟨[15,14,14,11,9],0x4,0x1000000000,1115⟩,
  ⟨[15,14,14,11,10],0x4,0x1001000000,1116⟩,
  ⟨[15,14,14,11,11],0x3,0x0,1117⟩,
  ⟨[15,14,14,12,9],0x4,0x1001000000,1118⟩]
def gateData141 : Array RowGate := #[
  ⟨[15,14,14,12,10],0x3,0x0,1119⟩,
  ⟨[15,14,14,12,11],0x3,0x0,1120⟩,
  ⟨[15,14,14,12,12],0x3,0x1000000,1121⟩,
  ⟨[15,14,14,13,8],0x4,0x1001000000,1122⟩,
  ⟨[15,14,14,13,9],0x3,0x0,1123⟩,
  ⟨[15,14,14,13,10],0x3,0x1000000,1124⟩,
  ⟨[15,14,14,13,11],0x3,0x1000000,1125⟩,
  ⟨[15,14,14,13,12],0x3,0x1000000,1126⟩,
  ⟨[15,14,14,13,13],0x3,0x1000000,1127⟩,
  ⟨[15,14,14,14,8],0x3,0x0,1128⟩,
  ⟨[15,14,14,14,9],0x3,0x1000000,1129⟩,
  ⟨[15,14,14,14,10],0x3,0x0,1130⟩,
  ⟨[15,14,14,14,11],0x3,0x1000000,1131⟩,
  ⟨[15,15,10,10,10],0x4,0x0,1137⟩,
  ⟨[15,15,11,10,10],0x4,0x0,1138⟩,
  ⟨[15,15,11,11,9],0x4,0x0,1139⟩]
def gateData142 : Array RowGate := #[
  ⟨[15,15,11,11,10],0x4,0x1000000000,1140⟩,
  ⟨[15,15,11,11,11],0x4,0x1000000000,1141⟩,
  ⟨[15,15,12,10,10],0x4,0x1000000000,1142⟩,
  ⟨[15,15,12,11,9],0x4,0x1000000000,1143⟩,
  ⟨[15,15,12,11,10],0x4,0x1000000000,1144⟩,
  ⟨[15,15,12,11,11],0x4,0x1000000000,1145⟩,
  ⟨[15,15,12,12,9],0x4,0x1000000000,1146⟩,
  ⟨[15,15,12,12,10],0x4,0x1000000000,1147⟩,
  ⟨[15,15,12,12,11],0x3,0x0,1148⟩,
  ⟨[15,15,12,12,12],0x3,0x1000000,1149⟩,
  ⟨[15,15,13,10,10],0x4,0x1000000000,1150⟩,
  ⟨[15,15,13,11,9],0x4,0x1000000000,1151⟩,
  ⟨[15,15,13,11,10],0x4,0x1000000000,1152⟩,
  ⟨[15,15,13,11,11],0x3,0x0,1153⟩,
  ⟨[15,15,13,12,9],0x4,0x1000000000,1154⟩,
  ⟨[15,15,13,12,10],0x3,0x0,1155⟩]
def gateData143 : Array RowGate := #[
  ⟨[15,15,13,12,11],0x3,0x0,1156⟩,
  ⟨[15,15,13,12,12],0x3,0x1000000,1157⟩,
  ⟨[15,15,13,13,8],0x4,0x1000000000,1158⟩,
  ⟨[15,15,13,13,9],0x3,0x0,1159⟩,
  ⟨[15,15,13,13,10],0x3,0x1000000,1160⟩,
  ⟨[15,15,13,13,11],0x3,0x1000000,1161⟩,
  ⟨[15,15,13,13,12],0x3,0x1000000,1162⟩,
  ⟨[15,15,13,13,13],0x3,0x1000000,1163⟩,
  ⟨[15,15,14,10,10],0x4,0x1000000000,1164⟩,
  ⟨[15,15,14,11,9],0x4,0x1000000000,1165⟩,
  ⟨[15,15,14,11,10],0x3,0x0,1166⟩,
  ⟨[15,15,14,11,11],0x3,0x0,1167⟩,
  ⟨[15,15,14,12,9],0x3,0x0,1168⟩,
  ⟨[15,15,14,12,10],0x3,0x0,1169⟩,
  ⟨[15,15,14,12,11],0x3,0x1000000,1170⟩,
  ⟨[15,15,14,12,12],0x3,0x1000000,1171⟩]
def gateData144 : Array RowGate := #[
  ⟨[15,15,14,13,8],0x3,0x0,1172⟩,
  ⟨[15,15,14,13,9],0x3,0x0,1173⟩,
  ⟨[15,15,14,13,10],0x3,0x1000000,1174⟩,
  ⟨[15,15,14,13,11],0x3,0x1000000,1175⟩,
  ⟨[15,15,14,13,12],0x3,0x1000000,1176⟩,
  ⟨[15,15,14,14,8],0x3,0x0,1178⟩,
  ⟨[15,15,14,14,9],0x3,0x1000000,1179⟩,
  ⟨[15,15,14,14,10],0x3,0x1000000,1180⟩,
  ⟨[15,15,14,14,11],0x3,0x1000000,1181⟩,
  ⟨[15,15,15,10,10],0x3,0x0,1185⟩,
  ⟨[15,15,15,11,9],0x3,0x0,1186⟩,
  ⟨[15,15,15,11,10],0x3,0x0,1187⟩,
  ⟨[15,15,15,11,11],0x3,0x1000000,1188⟩,
  ⟨[15,15,15,12,9],0x3,0x0,1189⟩,
  ⟨[15,15,15,12,10],0x3,0x1000000,1190⟩,
  ⟨[15,15,15,12,11],0x3,0x1000000,1191⟩]
def gateData145 : Array RowGate := #[
  ⟨[15,15,15,12,12],0x3,0x1000000,1192⟩,
  ⟨[15,15,15,13,8],0x3,0x0,1193⟩,
  ⟨[15,15,15,13,9],0x3,0x1000000,1194⟩,
  ⟨[15,15,15,13,10],0x3,0x1000000,1195⟩,
  ⟨[15,15,15,13,11],0x3,0x1000000,1196⟩,
  ⟨[15,15,15,14,8],0x3,0x1000000,1199⟩,
  ⟨[15,15,15,14,9],0x3,0x1000000,1200⟩,
  ⟨[15,15,15,14,10],0x3,0x1000000,1201⟩,
  ⟨[15,15,15,15,7],0x3,0x0,1206⟩,
  ⟨[15,15,15,15,8],0x3,0x1000000,1207⟩,
  ⟨[15,15,15,15,9],0x3,0x1000000,1208⟩,
  ⟨[16,10,10,10,10],0x5,0x0,1041⟩,
  ⟨[16,11,10,10,10],0x5,0x1000000000000,1042⟩,
  ⟨[16,11,11,10,10],0x5,0x0,1043⟩,
  ⟨[16,11,11,11,9],0x5,0x0,1044⟩,
  ⟨[16,11,11,11,10],0x5,0x1000000000000,1045⟩]
def gateData146 : Array RowGate := #[
  ⟨[16,11,11,11,11],0x4,0x0,1046⟩,
  ⟨[16,12,10,10,10],0x5,0x0,1047⟩,
  ⟨[16,12,11,10,10],0x5,0x0,1048⟩,
  ⟨[16,12,11,11,9],0x5,0x0,1049⟩,
  ⟨[16,12,11,11,10],0x4,0x0,1050⟩,
  ⟨[16,12,11,11,11],0x4,0x0,1051⟩,
  ⟨[16,12,12,10,10],0x4,0x0,1052⟩,
  ⟨[16,12,12,11,9],0x4,0x0,1053⟩,
  ⟨[16,12,12,11,10],0x4,0x0,1054⟩,
  ⟨[16,12,12,11,11],0x4,0x1000000000,1055⟩,
  ⟨[16,12,12,12,9],0x4,0x0,1056⟩,
  ⟨[16,12,12,12,10],0x4,0x1000000000,1057⟩,
  ⟨[16,12,12,12,11],0x4,0x1000000000,1058⟩,
  ⟨[16,12,12,12,12],0x4,0x1001000000,1059⟩,
  ⟨[16,13,10,10,10],0x5,0x1000000000000,1060⟩,
  ⟨[16,13,11,10,10],0x4,0x0,1061⟩]
def gateData147 : Array RowGate := #[
  ⟨[16,13,11,11,9],0x4,0x0,1062⟩,
  ⟨[16,13,11,11,10],0x4,0x0,1063⟩,
  ⟨[16,13,11,11,11],0x4,0x1000000000,1064⟩,
  ⟨[16,13,12,10,10],0x4,0x0,1065⟩,
  ⟨[16,13,12,11,9],0x4,0x0,1066⟩,
  ⟨[16,13,12,11,10],0x4,0x1000000000,1067⟩,
  ⟨[16,13,12,11,11],0x4,0x1000000000,1068⟩,
  ⟨[16,13,12,12,9],0x4,0x1000000000,1069⟩,
  ⟨[16,13,12,12,10],0x4,0x1000000000,1070⟩,
  ⟨[16,13,12,12,11],0x4,0x1000000000,1071⟩,
  ⟨[16,13,12,12,12],0x3,0x1000000,1072⟩,
  ⟨[16,13,13,10,10],0x4,0x1000000000,1073⟩,
  ⟨[16,13,13,11,9],0x4,0x1000000000,1074⟩,
  ⟨[16,13,13,11,10],0x4,0x1000000000,1075⟩,
  ⟨[16,13,13,11,11],0x4,0x1000000000,1076⟩,
  ⟨[16,13,13,12,9],0x4,0x1000000000,1077⟩]
def gateData148 : Array RowGate := #[
  ⟨[16,13,13,12,10],0x4,0x1000000000,1078⟩,
  ⟨[16,13,13,12,11],0x3,0x0,1079⟩,
  ⟨[16,13,13,12,12],0x3,0x1000000,1080⟩,
  ⟨[16,13,13,13,8],0x4,0x1000000000,1081⟩,
  ⟨[16,13,13,13,9],0x4,0x1000000000,1082⟩,
  ⟨[16,13,13,13,10],0x3,0x1000000,1083⟩,
  ⟨[16,13,13,13,11],0x3,0x1000000,1084⟩,
  ⟨[16,13,13,13,12],0x3,0x1000000,1085⟩,
  ⟨[16,14,10,10,10],0x4,0x0,1087⟩,
  ⟨[16,14,11,10,10],0x4,0x0,1088⟩,
  ⟨[16,14,11,11,9],0x4,0x0,1089⟩,
  ⟨[16,14,11,11,10],0x4,0x1000000000,1090⟩,
  ⟨[16,14,11,11,11],0x4,0x1000000000,1091⟩,
  ⟨[16,14,12,10,10],0x4,0x1000000000,1092⟩,
  ⟨[16,14,12,11,9],0x4,0x1000000000,1093⟩,
  ⟨[16,14,12,11,10],0x4,0x1000000000,1094⟩]
def gateData149 : Array RowGate := #[
  ⟨[16,14,12,11,11],0x4,0x1000000000,1095⟩,
  ⟨[16,14,12,12,9],0x4,0x1000000000,1096⟩,
  ⟨[16,14,12,12,10],0x4,0x1000000000,1097⟩,
  ⟨[16,14,12,12,11],0x3,0x1000000,1098⟩,
  ⟨[16,14,12,12,12],0x3,0x1000000,1099⟩,
  ⟨[16,14,13,10,10],0x4,0x1000000000,1100⟩,
  ⟨[16,14,13,11,9],0x4,0x1000000000,1101⟩,
  ⟨[16,14,13,11,10],0x4,0x1000000000,1102⟩,
  ⟨[16,14,13,11,11],0x3,0x1000000,1103⟩,
  ⟨[16,14,13,12,9],0x4,0x1000000000,1104⟩,
  ⟨[16,14,13,12,10],0x3,0x1000000,1105⟩,
  ⟨[16,14,13,12,11],0x3,0x1000000,1106⟩,
  ⟨[16,14,13,12,12],0x3,0x1000000,1107⟩,
  ⟨[16,14,13,13,8],0x4,0x1000000000,1108⟩,
  ⟨[16,14,13,13,9],0x3,0x1000000,1109⟩,
  ⟨[16,14,13,13,10],0x3,0x1000000,1110⟩]
def gateData150 : Array RowGate := #[
  ⟨[16,14,13,13,11],0x3,0x1000000,1111⟩,
  ⟨[16,14,14,10,10],0x4,0x1000000000,1114⟩,
  ⟨[16,14,14,11,9],0x4,0x1000000000,1115⟩,
  ⟨[16,14,14,11,10],0x3,0x1000000,1116⟩,
  ⟨[16,14,14,11,11],0x3,0x1000000,1117⟩,
  ⟨[16,14,14,12,9],0x3,0x1000000,1118⟩,
  ⟨[16,14,14,12,10],0x3,0x1000000,1119⟩,
  ⟨[16,14,14,12,11],0x3,0x0,1120⟩,
  ⟨[16,14,14,13,8],0x3,0x1000000,1122⟩,
  ⟨[16,14,14,13,9],0x3,0x1000000,1123⟩,
  ⟨[16,14,14,13,10],0x3,0x1000000,1124⟩,
  ⟨[16,14,14,14,8],0x3,0x1000000,1128⟩,
  ⟨[16,14,14,14,9],0x3,0x1000000,1129⟩,
  ⟨[16,15,10,10,10],0x4,0x0,1137⟩,
  ⟨[16,15,11,10,10],0x4,0x0,1138⟩,
  ⟨[16,15,11,11,9],0x4,0x0,1139⟩]
def gateData151 : Array RowGate := #[
  ⟨[16,15,11,11,10],0x4,0x1000000000,1140⟩,
  ⟨[16,15,11,11,11],0x4,0x1000000000,1141⟩,
  ⟨[16,15,12,10,10],0x4,0x1000000000,1142⟩,
  ⟨[16,15,12,11,9],0x4,0x1000000000,1143⟩,
  ⟨[16,15,12,11,10],0x4,0x1000000000,1144⟩,
  ⟨[16,15,12,11,11],0x3,0x0,1145⟩,
  ⟨[16,15,12,12,9],0x4,0x1000000000,1146⟩,
  ⟨[16,15,12,12,10],0x3,0x0,1147⟩,
  ⟨[16,15,12,12,11],0x3,0x1000000,1148⟩,
  ⟨[16,15,12,12,12],0x3,0x1000000,1149⟩,
  ⟨[16,15,13,10,10],0x4,0x1000000000,1150⟩,
  ⟨[16,15,13,11,9],0x4,0x1000000000,1151⟩,
  ⟨[16,15,13,11,10],0x3,0x0,1152⟩,
  ⟨[16,15,13,11,11],0x3,0x1000000,1153⟩,
  ⟨[16,15,13,12,9],0x3,0x0,1154⟩,
  ⟨[16,15,13,12,10],0x3,0x1000000,1155⟩]
def gateData152 : Array RowGate := #[
  ⟨[16,15,13,12,11],0x3,0x0,1156⟩,
  ⟨[16,15,13,13,8],0x3,0x0,1158⟩,
  ⟨[16,15,13,13,9],0x3,0x1000000,1159⟩,
  ⟨[16,15,13,13,10],0x3,0x1000000,1160⟩,
  ⟨[16,15,14,10,10],0x3,0x0,1164⟩,
  ⟨[16,15,14,11,9],0x3,0x0,1165⟩,
  ⟨[16,15,14,11,10],0x3,0x1000000,1166⟩,
  ⟨[16,15,14,11,11],0x3,0x0,1167⟩,
  ⟨[16,15,14,12,9],0x3,0x1000000,1168⟩,
  ⟨[16,15,14,12,10],0x3,0x0,1169⟩,
  ⟨[16,15,14,13,8],0x3,0x1000000,1172⟩,
  ⟨[16,15,14,13,9],0x3,0x0,1173⟩,
  ⟨[16,15,14,14,8],0x3,0x0,1178⟩,
  ⟨[16,15,15,10,10],0x3,0x1000000,1185⟩,
  ⟨[16,15,15,11,9],0x3,0x1000000,1186⟩,
  ⟨[16,15,15,11,10],0x3,0x0,1187⟩]
def gateData153 : Array RowGate := #[
  ⟨[16,15,15,12,9],0x3,0x0,1189⟩,
  ⟨[16,15,15,13,8],0x3,0x0,1193⟩,
  ⟨[16,16,10,10,10],0x4,0x0,1215⟩,
  ⟨[16,16,11,10,10],0x4,0x1000000000,1216⟩,
  ⟨[16,16,11,11,9],0x4,0x1000000000,1217⟩,
  ⟨[16,16,11,11,10],0x4,0x1000000000,1218⟩,
  ⟨[16,16,11,11,11],0x3,0x1000000,1219⟩,
  ⟨[16,16,12,10,10],0x4,0x1000000000,1220⟩,
  ⟨[16,16,12,11,9],0x4,0x1000000000,1221⟩,
  ⟨[16,16,12,11,10],0x3,0x1000000,1222⟩,
  ⟨[16,16,12,11,11],0x3,0x1000000,1223⟩,
  ⟨[16,16,12,12,9],0x3,0x0,1224⟩,
  ⟨[16,16,12,12,10],0x3,0x1000000,1225⟩,
  ⟨[16,16,12,12,11],0x3,0x0,1226⟩,
  ⟨[16,16,13,10,10],0x3,0x0,1228⟩,
  ⟨[16,16,13,11,9],0x3,0x0,1229⟩]
def gateData154 : Array RowGate := #[
  ⟨[16,16,13,11,10],0x3,0x1000000,1230⟩,
  ⟨[16,16,13,11,11],0x3,0x0,1231⟩,
  ⟨[16,16,13,12,9],0x3,0x1000000,1232⟩,
  ⟨[16,16,13,12,10],0x3,0x0,1233⟩,
  ⟨[16,16,13,13,8],0x3,0x1000000,1236⟩,
  ⟨[16,16,13,13,9],0x3,0x0,1237⟩,
  ⟨[16,16,14,10,10],0x3,0x1000000,1242⟩,
  ⟨[16,16,14,11,9],0x3,0x1000000,1243⟩,
  ⟨[16,16,14,11,10],0x3,0x0,1244⟩,
  ⟨[16,16,14,12,9],0x3,0x0,1246⟩,
  ⟨[16,16,14,13,8],0x3,0x0,1250⟩,
  ⟨[16,16,15,10,10],0x3,0x0,1263⟩,
  ⟨[16,16,15,11,9],0x3,0x0,1264⟩,
  ⟨[17,10,10,10,10],0x5,0x0,1041⟩,
  ⟨[17,11,10,10,10],0x5,0x1000000000000,1042⟩,
  ⟨[17,11,11,10,10],0x5,0x1000000000000,1043⟩]
def gateData155 : Array RowGate := #[
  ⟨[17,11,11,11,9],0x5,0x1000000000000,1044⟩,
  ⟨[17,11,11,11,10],0x4,0x1000000000,1045⟩,
  ⟨[17,11,11,11,11],0x4,0x1000000000,1046⟩,
  ⟨[17,12,10,10,10],0x5,0x1000000000000,1047⟩,
  ⟨[17,12,11,10,10],0x4,0x0,1048⟩,
  ⟨[17,12,11,11,9],0x4,0x0,1049⟩,
  ⟨[17,12,11,11,10],0x4,0x1000000000,1050⟩,
  ⟨[17,12,11,11,11],0x4,0x0,1051⟩,
  ⟨[17,12,12,10,10],0x4,0x1000000000,1052⟩,
  ⟨[17,12,12,11,9],0x4,0x1000000000,1053⟩,
  ⟨[17,12,12,11,10],0x4,0x0,1054⟩,
  ⟨[17,12,12,11,11],0x4,0x1000000000,1055⟩,
  ⟨[17,12,12,12,9],0x4,0x0,1056⟩,
  ⟨[17,12,12,12,10],0x4,0x1000000000,1057⟩,
  ⟨[17,12,12,12,11],0x4,0x1000000000,1058⟩,
  ⟨[17,12,12,12,12],0x3,0x1000000,1059⟩]
def gateData156 : Array RowGate := #[
  ⟨[17,13,10,10,10],0x4,0x0,1060⟩,
  ⟨[17,13,11,10,10],0x4,0x1000000000,1061⟩,
  ⟨[17,13,11,11,9],0x4,0x0,1062⟩,
  ⟨[17,13,11,11,10],0x4,0x0,1063⟩,
  ⟨[17,13,11,11,11],0x4,0x1000000000,1064⟩,
  ⟨[17,13,12,10,10],0x4,0x0,1065⟩,
  ⟨[17,13,12,11,9],0x4,0x0,1066⟩,
  ⟨[17,13,12,11,10],0x4,0x1000000000,1067⟩,
  ⟨[17,13,12,11,11],0x4,0x1000000000,1068⟩,
  ⟨[17,13,12,12,9],0x4,0x1000000000,1069⟩,
  ⟨[17,13,12,12,10],0x4,0x1000000000,1070⟩,
  ⟨[17,13,12,12,11],0x3,0x0,1071⟩,
  ⟨[17,13,13,10,10],0x4,0x1000000000,1073⟩,
  ⟨[17,13,13,11,9],0x4,0x1000000000,1074⟩,
  ⟨[17,13,13,11,10],0x4,0xfe000000000,1075⟩,
  ⟨[17,13,13,11,11],0x3,0x0,1076⟩]
def gateData157 : Array RowGate := #[
  ⟨[17,13,13,12,9],0x4,0x1000000000,1077⟩,
  ⟨[17,13,13,12,10],0x3,0x0,1078⟩,
  ⟨[17,13,13,13,8],0x4,0x1000000000,1081⟩,
  ⟨[17,13,13,13,9],0x3,0x0,1082⟩,
  ⟨[17,14,10,10,10],0x4,0x0,1087⟩,
  ⟨[17,14,11,10,10],0x4,0x0,1088⟩,
  ⟨[17,14,11,11,9],0x4,0x0,1089⟩,
  ⟨[17,14,11,11,10],0x4,0x1000000000,1090⟩,
  ⟨[17,14,11,11,11],0x4,0x1000000000,1091⟩,
  ⟨[17,14,12,10,10],0x4,0x1000000000,1092⟩,
  ⟨[17,14,12,11,9],0x4,0x1000000000,1093⟩,
  ⟨[17,14,12,11,10],0x4,0x1000000000,1094⟩,
  ⟨[17,14,12,11,11],0x3,0x0,1095⟩,
  ⟨[17,14,12,12,9],0x4,0x1000000000,1096⟩,
  ⟨[17,14,12,12,10],0x3,0x0,1097⟩,
  ⟨[17,14,13,10,10],0x4,0x1000000000,1100⟩]
def gateData158 : Array RowGate := #[
  ⟨[17,14,13,11,9],0x4,0x1000000000,1101⟩,
  ⟨[17,14,13,11,10],0x3,0x0,1102⟩,
  ⟨[17,14,13,12,9],0x3,0x0,1104⟩,
  ⟨[17,14,13,13,8],0x3,0x0,1108⟩,
  ⟨[17,14,14,10,10],0x3,0x0,1114⟩,
  ⟨[17,14,14,11,9],0x3,0x0,1115⟩,
  ⟨[17,15,10,10,10],0x4,0x0,1137⟩,
  ⟨[17,15,11,10,10],0x4,0x0,1138⟩,
  ⟨[17,15,11,11,9],0x4,0x0,1139⟩,
  ⟨[17,15,11,11,10],0x4,0x1000000000,1140⟩,
  ⟨[17,15,11,11,11],0x3,0x0,1141⟩,
  ⟨[17,15,12,10,10],0x4,0x1000000000,1142⟩,
  ⟨[17,15,12,11,9],0x4,0x1000000000,1143⟩,
  ⟨[17,15,12,11,10],0x3,0x0,1144⟩,
  ⟨[17,15,12,12,9],0x3,0x0,1146⟩,
  ⟨[17,15,13,10,10],0x3,0x0,1150⟩]
def gateData159 : Array RowGate := #[
  ⟨[17,15,13,11,9],0x3,0x0,1151⟩,
  ⟨[17,16,10,10,10],0x4,0x0,1215⟩,
  ⟨[17,16,11,10,10],0x4,0x1000000000,1216⟩,
  ⟨[17,16,11,11,9],0x4,0x1000000000,1217⟩,
  ⟨[17,16,11,11,10],0x3,0x0,1218⟩,
  ⟨[17,16,12,10,10],0x3,0x0,1220⟩,
  ⟨[17,16,12,11,9],0x3,0x0,1221⟩,
  ⟨[17,17,10,10,10],0x4,0x0,1333⟩,
  ⟨[17,17,11,10,10],0x3,0x0,1334⟩,
  ⟨[17,17,11,11,9],0x3,0x0,1335⟩,
  ⟨[18,10,10,10,10],0x5,0x0,1041⟩,
  ⟨[18,11,10,10,10],0x5,0x1000000000000,1042⟩,
  ⟨[18,11,11,10,10],0x4,0x0,1043⟩,
  ⟨[18,11,11,11,9],0x4,0x0,1044⟩,
  ⟨[18,11,11,11,10],0x4,0x1000000000,1045⟩,
  ⟨[18,11,11,11,11],0x4,0x1000000000,1046⟩]
def gateData160 : Array RowGate := #[
  ⟨[18,12,10,10,10],0x4,0x0,1047⟩,
  ⟨[18,12,11,10,10],0x4,0x0,1048⟩,
  ⟨[18,12,11,11,9],0x4,0x0,1049⟩,
  ⟨[18,12,11,11,10],0x4,0x1000000000,1050⟩,
  ⟨[18,12,11,11,11],0x4,0x1000000000,1051⟩,
  ⟨[18,12,12,10,10],0x4,0x1000000000,1052⟩,
  ⟨[18,12,12,11,9],0x4,0x1000000000,1053⟩,
  ⟨[18,12,12,11,10],0x4,0x1000000000,1054⟩,
  ⟨[18,12,12,12,9],0x4,0x1000000000,1056⟩,
  ⟨[18,13,10,10,10],0x4,0x0,1060⟩,
  ⟨[18,13,11,10,10],0x4,0x1000000000,1061⟩,
  ⟨[18,13,11,11,9],0x4,0x0,1062⟩,
  ⟨[18,13,11,11,10],0x4,0x1000000000,1063⟩,
  ⟨[18,13,12,10,10],0x4,0x1000000000,1065⟩,
  ⟨[18,13,12,11,9],0x4,0x1000000000,1066⟩,
  ⟨[18,14,10,10,10],0x4,0x0,1087⟩]
def gateData161 : Array RowGate := #[
  ⟨[18,14,11,10,10],0x4,0x1000000000,1088⟩,
  ⟨[18,14,11,11,9],0x4,0x1000000000,1089⟩,
  ⟨[18,15,10,10,10],0x4,0x1000000000,1137⟩,
  ⟨[19,10,10,10,10],0x5,0x0,1041⟩,
  ⟨[19,11,10,10,10],0x4,0x0,1042⟩,
  ⟨[19,11,11,10,10],0x4,0x0,1043⟩,
  ⟨[19,11,11,11,9],0x4,0x0,1044⟩,
  ⟨[19,12,10,10,10],0x4,0x0,1047⟩,
  ⟨[10,10,10,10,10,10],0xc05,0xfd08105801900f00f00f00f,2006⟩,
  ⟨[10,14,14,12,12,12],0x2,0xa000f,2142⟩,
  ⟨[11,10,10,10,10,10],0x805,0x5805801900f00f00f00f,2006⟩,
  ⟨[11,11,10,10,10,10],0x804,0x9f05800f00f00f00f,2007⟩,
  ⟨[11,11,11,10,10,10],0x404,0x5801900f00f00f,2008⟩,
  ⟨[11,11,11,11,10,10],0x404,0x5801900f00f00f,2009⟩,
  ⟨[11,11,11,11,11,9],0x404,0x5801900f00f00f,2010⟩,
  ⟨[11,11,11,11,11,10],0x404,0x8101901900f00f,2011⟩]
def gateData162 : Array RowGate := #[
  ⟨[11,11,11,11,11,11],0x404,0x8101901900f00f,2012⟩,
  ⟨[11,14,14,12,11,11],0x2,0xf00f,2138⟩,
  ⟨[11,14,14,12,12,11],0x2,0x1900f,2141⟩,
  ⟨[11,14,14,12,12,12],0x2,0xa000f,2142⟩,
  ⟨[11,15,14,12,11,11],0x2,0xf00f,2232⟩,
  ⟨[12,10,10,10,10,10],0x804,0x5805801900f00f00f,2006⟩,
  ⟨[12,11,10,10,10,10],0x804,0x9f05801900f00f00f,2007⟩,
  ⟨[12,11,11,10,10,10],0x4,0x1901900f00f,2008⟩,
  ⟨[12,11,11,11,10,10],0x3,0xf00f00f,2009⟩,
  ⟨[12,11,11,11,11,9],0x3,0xf00f00f,2010⟩,
  ⟨[12,11,11,11,11,10],0x3,0x1900f00f,2011⟩,
  ⟨[12,11,11,11,11,11],0x3,0x1900f00f,2012⟩,
  ⟨[12,12,10,10,10,10],0x4,0x1900f00f00f,2013⟩,
  ⟨[12,12,11,10,10,10],0x3,0xf00f00f,2014⟩,
  ⟨[12,12,11,11,10,10],0x3,0xf00f00f,2015⟩,
  ⟨[12,12,11,11,11,9],0x3,0xf00f00f,2016⟩]
def gateData163 : Array RowGate := #[
  ⟨[12,12,11,11,11,10],0x3,0x1900f00f,2017⟩,
  ⟨[12,12,11,11,11,11],0x3,0x1900f00f,2018⟩,
  ⟨[12,12,12,10,10,10],0x3,0xf00f00f,2019⟩,
  ⟨[12,12,12,11,10,10],0x3,0x1900f00f,2020⟩,
  ⟨[12,12,12,11,11,9],0x3,0x1900f00f,2021⟩,
  ⟨[12,12,12,11,11,10],0x3,0x1900f00f,2022⟩,
  ⟨[12,12,12,11,11,11],0x3,0x1900f00f,2023⟩,
  ⟨[12,12,12,12,10,10],0x3,0x1900f00f,2024⟩,
  ⟨[12,12,12,12,11,9],0x3,0x1900f00f,2025⟩,
  ⟨[12,12,12,12,11,10],0x3,0x1900f00f,2026⟩,
  ⟨[12,12,12,12,11,11],0x3,0x1900f00f,2027⟩,
  ⟨[12,12,12,12,12,9],0x3,0x1900f00f,2028⟩,
  ⟨[12,12,12,12,12,10],0x3,0x1900f00f,2029⟩,
  ⟨[12,12,12,12,12,11],0x2,0xf00f,2030⟩,
  ⟨[12,12,12,12,12,12],0x2,0x1900f,2031⟩,
  ⟨[13,10,10,10,10,10],0x4,0x1900f00f00f,2006⟩]
def gateData164 : Array RowGate := #[
  ⟨[13,11,10,10,10,10],0x4,0x1900f00f00f,2007⟩,
  ⟨[13,11,11,10,10,10],0x3,0x1900f00f,2008⟩,
  ⟨[13,11,11,11,10,10],0x3,0x1900f00f,2009⟩,
  ⟨[13,11,11,11,11,9],0x3,0x1900f00f,2010⟩,
  ⟨[13,11,11,11,11,10],0x3,0x1900f00f,2011⟩,
  ⟨[13,11,11,11,11,11],0x3,0x1900f00f,2012⟩,
  ⟨[13,12,10,10,10,10],0x3,0xf00f00f,2013⟩,
  ⟨[13,12,11,10,10,10],0x3,0x1900f00f,2014⟩,
  ⟨[13,12,11,11,10,10],0x3,0xf00f00f,2015⟩,
  ⟨[13,12,11,11,11,9],0x3,0xf00f00f,2016⟩,
  ⟨[13,12,11,11,11,10],0x3,0x6400f00f,2017⟩,
  ⟨[13,12,11,11,11,11],0x3,0x1900f00f,2018⟩,
  ⟨[13,12,12,10,10,10],0x3,0xf00f00f,2019⟩,
  ⟨[13,12,12,11,10,10],0x3,0x1900f00f,2020⟩,
  ⟨[13,12,12,11,11,9],0x3,0x1900f00f,2021⟩,
  ⟨[13,12,12,11,11,10],0x3,0x1900f00f,2022⟩]
def gateData165 : Array RowGate := #[
  ⟨[13,12,12,11,11,11],0x3,0x1900f00f,2023⟩,
  ⟨[13,12,12,12,10,10],0x3,0x1900f00f,2024⟩,
  ⟨[13,12,12,12,11,9],0x3,0x1900f00f,2025⟩,
  ⟨[13,12,12,12,11,10],0x3,0x1900f00f,2026⟩,
  ⟨[13,12,12,12,11,11],0x2,0xf00f,2027⟩,
  ⟨[13,12,12,12,12,9],0x3,0x1900f00f,2028⟩,
  ⟨[13,12,12,12,12,10],0x2,0xf00f,2029⟩,
  ⟨[13,12,12,12,12,11],0x2,0xf00f,2030⟩,
  ⟨[13,12,12,12,12,12],0x2,0x1900f,2031⟩,
  ⟨[13,13,10,10,10,10],0x3,0x1900f00f,2035⟩,
  ⟨[13,13,11,10,10,10],0x3,0xf00f00f,2036⟩,
  ⟨[13,13,11,11,10,10],0x3,0xf00f00f,2037⟩,
  ⟨[13,13,11,11,11,9],0x3,0x1900f00f,2038⟩,
  ⟨[13,13,11,11,11,10],0x3,0x1900f00f,2039⟩,
  ⟨[13,13,11,11,11,11],0x3,0x1900f00f,2040⟩,
  ⟨[13,13,12,10,10,10],0x3,0xf00f00f,2041⟩]
def gateData166 : Array RowGate := #[
  ⟨[13,13,12,11,10,10],0x3,0x1900f00f,2042⟩,
  ⟨[13,13,12,11,11,9],0x3,0x1900f00f,2043⟩,
  ⟨[13,13,12,11,11,10],0x3,0x1900f00f,2044⟩,
  ⟨[13,13,12,11,11,11],0x2,0xf00f,2045⟩,
  ⟨[13,13,12,12,10,10],0x3,0x1900f00f,2046⟩,
  ⟨[13,13,12,12,11,9],0x3,0x1900f00f,2047⟩,
  ⟨[13,13,12,12,11,10],0x2,0xf00f,2048⟩,
  ⟨[13,13,12,12,11,11],0x2,0x1900f,2049⟩,
  ⟨[13,13,12,12,12,9],0x2,0xf00f,2050⟩,
  ⟨[13,13,12,12,12,10],0x2,0x1900f,2051⟩,
  ⟨[13,13,12,12,12,11],0x2,0x1900f,2052⟩,
  ⟨[13,13,13,10,10,10],0x3,0xf00f00f,2054⟩,
  ⟨[13,13,13,11,10,10],0x3,0x1900f00f,2055⟩,
  ⟨[13,13,13,11,11,9],0x3,0x1900f00f,2056⟩,
  ⟨[13,13,13,11,11,10],0x2,0xf00f,2057⟩,
  ⟨[13,13,13,11,11,11],0x2,0x1900f,2058⟩]
def gateData167 : Array RowGate := #[
  ⟨[13,13,13,12,10,10],0x2,0xf00f,2059⟩,
  ⟨[13,13,13,12,11,9],0x2,0xf00f,2060⟩,
  ⟨[13,13,13,12,11,10],0x2,0xf00f,2061⟩,
  ⟨[13,13,13,12,11,11],0x2,0x1900f,2062⟩,
  ⟨[13,13,13,12,12,9],0x2,0x1900f,2063⟩,
  ⟨[13,13,13,12,12,10],0x2,0x1900f,2064⟩,
  ⟨[13,13,13,13,10,10],0x2,0xf00f,2067⟩,
  ⟨[13,13,13,13,11,9],0x2,0x1900f,2068⟩,
  ⟨[13,13,13,13,11,10],0x2,0x1900f,2069⟩,
  ⟨[13,13,13,13,12,9],0x2,0x1900f,2071⟩,
  ⟨[13,13,13,13,13,8],0x2,0x1900f,2075⟩,
  ⟨[14,10,10,10,10,10],0x4,0x1900f00f00f,2006⟩,
  ⟨[14,11,10,10,10,10],0x3,0xf00f00f,2007⟩,
  ⟨[14,11,11,10,10,10],0x3,0x1900f00f,2008⟩,
  ⟨[14,11,11,11,10,10],0x3,0x1900f00f,2009⟩,
  ⟨[14,11,11,11,11,9],0x3,0x1900f00f,2010⟩]
def gateData168 : Array RowGate := #[
  ⟨[14,11,11,11,11,10],0x3,0x1900f00f,2011⟩,
  ⟨[14,11,11,11,11,11],0x3,0x1900f00f,2012⟩,
  ⟨[14,12,10,10,10,10],0x3,0xf00f00f,2013⟩,
  ⟨[14,12,11,10,10,10],0x3,0x1900f00f,2014⟩,
  ⟨[14,12,11,11,10,10],0x3,0x1900f00f,2015⟩,
  ⟨[14,12,11,11,11,9],0x3,0x1900f00f,2016⟩,
  ⟨[14,12,12,10,10,10],0x3,0x1900f00f,2019⟩,
  ⟨[14,12,12,11,10,10],0x3,0x1900f00f,2020⟩,
  ⟨[14,12,12,11,11,9],0x3,0x1900f00f,2021⟩,
  ⟨[14,12,12,11,11,11],0x2,0xf00f,2023⟩,
  ⟨[14,12,12,12,11,10],0x2,0xf00f,2026⟩,
  ⟨[14,12,12,12,12,9],0x2,0xf00f,2028⟩,
  ⟨[14,13,10,10,10,10],0x3,0x1900f00f,2035⟩,
  ⟨[14,13,11,10,10,10],0x3,0x1900f00f,2036⟩,
  ⟨[14,13,11,11,10,10],0x3,0xf00f00f,2037⟩,
  ⟨[14,13,11,11,11,9],0x3,0x1900f00f,2038⟩]
def gateData169 : Array RowGate := #[
  ⟨[14,13,11,11,11,10],0x3,0x6400f00f,2039⟩,
  ⟨[14,13,11,11,11,11],0x2,0xf00f,2040⟩,
  ⟨[14,13,12,10,10,10],0x3,0xf00f00f,2041⟩,
  ⟨[14,13,12,11,10,10],0x3,0x6400f00f,2042⟩,
  ⟨[14,13,12,11,11,9],0x3,0x6400f00f,2043⟩,
  ⟨[14,13,12,11,11,10],0x2,0xf00f,2044⟩,
  ⟨[14,13,12,12,10,10],0x2,0xf00f,2046⟩,
  ⟨[14,13,12,12,11,9],0x2,0xf00f,2047⟩,
  ⟨[14,13,13,10,10,10],0x3,0xf00f00f,2054⟩,
  ⟨[14,13,13,11,10,10],0x2,0xf00f,2055⟩,
  ⟨[14,13,13,11,11,9],0x2,0xf00f,2056⟩,
  ⟨[14,14,10,10,10,10],0x3,0x1900f00f,2084⟩,
  ⟨[14,14,11,10,10,10],0x3,0x1900f00f,2085⟩,
  ⟨[14,14,11,11,10,10],0x3,0x6400f00f,2086⟩,
  ⟨[14,14,11,11,11,9],0x3,0x6400f00f,2087⟩,
  ⟨[14,14,11,11,11,10],0x2,0xf00f,2088⟩]
def gateData170 : Array RowGate := #[
  ⟨[14,14,12,10,10,10],0x3,0x6400f00f,2090⟩,
  ⟨[14,14,12,11,10,10],0x2,0xf00f,2091⟩,
  ⟨[14,14,12,11,11,9],0x2,0xf00f,2092⟩,
  ⟨[14,14,13,10,10,10],0x2,0xf00f,2103⟩,
  ⟨[15,10,10,10,10,10],0x3,0xf00f00f,2006⟩,
  ⟨[15,11,10,10,10,10],0x3,0xf00f00f,2007⟩,
  ⟨[15,11,11,10,10,10],0x3,0x1900f00f,2008⟩,
  ⟨[15,11,11,11,10,10],0x3,0x1900f00f,2009⟩,
  ⟨[15,11,11,11,11,9],0x3,0x1900f00f,2010⟩,
  ⟨[15,11,11,11,11,10],0x3,0x1900f00f,2011⟩,
  ⟨[15,12,10,10,10,10],0x3,0xf00f00f,2013⟩,
  ⟨[15,12,11,10,10,10],0x3,0x1900f00f,2014⟩,
  ⟨[15,12,11,11,10,10],0x3,0x1900f00f,2015⟩,
  ⟨[15,12,11,11,11,9],0x3,0x1900f00f,2016⟩,
  ⟨[15,12,12,10,10,10],0x3,0x1900f00f,2019⟩,
  ⟨[15,13,10,10,10,10],0x3,0x1900f00f,2035⟩]
def gateData171 : Array RowGate := #[
  ⟨[15,13,11,10,10,10],0x3,0x1900f00f,2036⟩,
  ⟨[15,14,10,10,10,10],0x3,0x1900f00f,2084⟩,
  ⟨[16,10,10,10,10,10],0x3,0xf00f00f,2006⟩,
  ⟨[16,11,10,10,10,10],0x3,0xf00f00f,2007⟩,
  ⟨[10,10,10,10,10,10,10],0x3,0x1900f00f,2584⟩,
  ⟨[11,10,10,10,10,10,10],0x2,0xf00f,2584⟩,
  ⟨[11,11,10,10,10,10,10],0x2,0xf00f,2586⟩,
  ⟨[11,11,11,10,10,10,10],0x2,0xf00f,2587⟩,
  ⟨[11,11,11,11,10,10,10],0x2,0x1900f,2588⟩,
  ⟨[11,11,11,11,11,10,10],0x2,0x1900f,2589⟩,
  ⟨[11,11,11,11,11,11,9],0x2,0x1900f,2590⟩,
  ⟨[11,11,11,11,11,11,10],0x2,0x1900f,2591⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0x1900f,2592⟩,
  ⟨[12,10,10,10,10,10,10],0x2,0xf00f,2584⟩,
  ⟨[12,11,10,10,10,10,10],0x2,0x1900f,2586⟩,
  ⟨[12,11,11,10,10,10,10],0x2,0xf00f,2587⟩]
def gateData172 : Array RowGate := #[
  ⟨[12,11,11,11,10,10,10],0x2,0x1900f,2588⟩,
  ⟨[12,12,10,10,10,10,10],0x2,0xf00f,2597⟩,
  ⟨[12,12,11,10,10,10,10],0x2,0xf00f,2598⟩,
  ⟨[13,10,10,10,10,10,10],0x2,0xf00f,2584⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 2756
def originRuns : ℕ → List ℕ
  | 2 => [0]
  | 3 => [31,0]
  | 4 => [3226,32,3560,32,3847,32,4085,32,4276,32,4418,32,4513,47,32,0]
  | 5 => [10855,1776,12325,1776,13812,1776,15138,1776,16113,1789,48,12517,2032,13955,2032,15234,2032,16160,2044,48,14083,2304,15313,2304,16192,2316,48,15377,2604,48,2907,48,3241,48,3576,48,3862,48,4101,48,4291,48,4434,48,4528,63,48,0]
  | 6 => [23844,7088,26354,7088,29105,7098,1152,26946,7920,29472,7930,1152,29760,8969,1152,10232,1152,11734,1152,13333,1152,14803,1152,15922,1152,16528,1165,64,27025,8112,29504,8121,1344,9161,1344,10423,1344,11926,1344,13508,1344,14931,1344,16001,1344,16560,1356,64,9368,1552,10631,1552,12133,1552,13668,1552,15042,1552,16065,1565,64,10870,1792,12341,1792,13827,1792,15154,1792,16128,1804,64,12532,2048,13971,2048,15249,2048,16176,2060,64,14098,2320,15329,2332,64,15392,2620,64,2922,64,3257,64,3591,64,3878,64,4116,64,4307,64,4449,64,4544,79,0]
  | 7 => [37249,19304,5664,20551,5664,22437,5664,25092,5664,28178,5664,30721,5675,848,21030,6144,22917,6144,25571,6144,28578,6144,30960,6154,848,23556,6784,26147,6784,28993,6784,31152,6794,848,26770,7616,29393,7626,848,29712,8666,848,9928,848,11431,848,13029,848,14532,848,15746,848,16449,861,80,21174,6288,23060,6288,25699,6288,28657,6288,30992,6298,992,23700,6928,26258,6928,29057,6938,992,26866,7760,29440,7770,992,29744,8809,992,10072,992,11574,992,13173,992,14675,992,15842,992,16496,1005,80,23859,7104,26370,7104,29120,7114,1168,26961,7936,29488,7945,1168,8985,1168,10247,1168,11750,1168,13348,1168,14819,1168,15937,1168,16544,1180,80,27041,8138,1360,9176,1360,10439,1360,11941,1360,13524,1360,14946,1360,16017,1373,80,9384,1568,10646,1568,12149,1568,13683,1568,15058,1568,16080,1580,80,10886,1808,12356,1808,13843,1808,15169,1808,16144,1820,80,12548,2064,13986,2064,15265,2076,80,14114,2336,15344,2348,80,15408,2635,80,2938,80,3272,80,3607,80,3893,80,4132,80,4322,80,4465,95,80,0]
  | 8 => [42912,33206,17296,33989,17296,35507,17296,37938,17296,40224,17305,4896,34420,17728,35923,17728,38353,17728,40496,17736,4896,36642,18528,38929,18537,4896,39488,19784,4896,21671,4896,24325,4896,27428,4896,30114,4896,31601,4907,640,34644,17952,36146,17952,38529,17961,5120,36866,18752,39072,18760,5120,39584,20008,5120,21894,5120,24549,5120,27651,5120,30338,5120,31744,5131,640,37137,19088,39184,19096,5456,20343,5456,22230,5456,24884,5456,27987,5456,30609,5456,31856,5466,640,20823,5936,22709,5936,25364,5936,28402,5936,30881,5947,640,23349,6576,25939,6576,28850,6576,31104,6586,640,26579,7408,29281,7408,31232,7418,640,29633,8458,640,9721,640,11223,640,12822,640,14324,640,15555,640,16337,640,16640,653,96,34739,18048,36242,18048,38576,18056,5216,36945,18848,39104,18856,5216,20103,5216,21990,5216,24644,5216,27747,5216,30417,5216,31776,5226,736,37201,19192,5552,20439,5552,22325,5552,24980,5552,28082,5552,30673,5563,736,20918,6032,22805,6032,25459,6032,28498,6032,30928,6042,736,23444,6672,26035,6672,28929,6672,31136,6682,736,26674,7504,29345,7514,736,29680,8554,736,9816,736,11319,736,12917,736,14420,736,15650,736,16401,749,96,37264,19320,5680,20566,5680,22453,5680,25107,5680,28194,5680,30736,5690,864,21046,6160,22932,6160,25587,6160,28593,6160,30976,6170,864,23572,6800,26162,6800,29009,6810,864,26786,7632,29408,7642,864,29728,8681,864,9944,864,11446,864,13045,864,14547,864,15762,864,16464,877,96,21189,6304,23076,6304,25714,6304,28673,6314,1008,23715,6944,26274,6944,29072,6954,1008,26881,7776,29456,7785,1008,8825,1008,10087,1008,11590,1008,13188,1008,14691,1008,15857,1008,16512,1020,96,23875,7120,26385,7120,29136,7129,1184,26977,7962,1184,9000,1184,10263,1184,11765,1184,13364,1184,14834,1184,15953,1197,96,27056,8153,1376,9192,1376,10454,1376,11957,1376,13539,1376,14962,1376,16032,1388,96,9399,1584,10662,1584,12164,1584,13699,1584,15073,1584,16096,1596,96,10901,1824,12372,1824,13858,1824,15185,1836,96,12563,2080,14002,2080,15280,2092,96,14129,2352,15360,2363,96,2651,96,2953,96,3288,96,3622,96,3909,96,4147,96,4338,96,4480,111,0]
  | 9 => [43937,41446,32160,41621,32160,42035,32160,42994,32160,43648,32168,16704,41716,32256,42131,32256,43089,32256,43728,32263,16704,42434,32608,43249,32616,16704,43488,33399,16704,34934,16704,37348,16704,39683,16704,40913,16704,41312,16713,4592,41796,32336,42210,32336,43137,32344,16784,42514,32688,43328,32695,16784,43552,33479,16784,35013,16784,37428,16784,39762,16784,40993,16794,4592,42705,32896,43424,32903,16992,33686,16992,35221,16992,37635,16992,39970,16992,41136,17001,4592,34118,17424,35620,17424,38051,17424,40289,17424,41232,17433,4592,36340,18224,38642,18224,40577,18233,4592,39234,19472,40752,19481,4592,40848,21368,4592,24023,4592,27125,4592,29812,4592,31314,4592,31937,4604,528,41859,32400,42274,32400,41520,32407,16848,42577,32752,43376,32759,16848,33542,16848,35077,16848,37491,16848,39826,16848,41056,16857,4656,42769,32967,17056,33750,17056,35284,17056,37699,17056,40033,17056,41184,17065,4656,34181,17488,35684,17488,38114,17488,40353,17497,4656,36403,18288,38706,18288,40640,18297,4656,39297,19536,40800,19544,4656,21432,4656,24086,4656,27189,4656,29875,4656,31378,4656,32000,4667,528,42864,33095,17184,33877,17184,35396,17184,37826,17184,40145,17193,4784,34309,17616,35811,17616,38242,17616,40448,17625,4784,36531,18416,38833,18416,40704,18424,4784,39409,19673,4784,21559,4784,24214,4784,27316,4784,30003,4784,31505,4784,32064,4795,528,34532,17840,36035,17840,38433,17840,40528,17848,5008,36754,18640,38993,18649,5008,39536,19896,5008,21783,5008,24437,5008,27540,5008,30226,5008,31665,5019,528,37026,18976,39136,18984,5344,39616,20232,5344,22118,5344,24773,5344,27875,5344,30498,5344,31808,5355,528,20711,5824,22598,5824,25252,5824,28291,5824,30785,5824,31888,5834,528,23237,6464,25828,6464,28738,6464,31025,6475,528,26467,7296,29170,7296,31184,7306,528,29537,8336,31264,8346,528,9609,528,11112,528,12710,528,14213,528,15443,528,16226,528,16592,541,112,41907,32448,42321,32448,43184,32455,16896,42625,32807,16896,33590,16896,35124,16896,37539,16896,39873,16896,41088,16905,4704,42816,33015,17104,33797,17104,35332,17104,37746,17104,40081,17113,4704,34229,17536,35731,17536,38162,17536,40400,17545,4704,36451,18336,38753,18336,40672,18344,4704,39345,19593,4704,21479,4704,24134,4704,27236,4704,29923,4704,31425,4704,32032,4715,576,42896,33142,17232,33925,17232,35443,17232,37874,17232,40192,17241,4832,34356,17664,35859,17664,38289,17664,40480,17672,4832,36578,18464,38881,18473,4832,39456,19720,4832,21607,4832,24261,4832,27364,4832,30050,4832,31553,4843,576,34580,17888,36082,17888,38481,17897,5056,36802,18688,39040,18696,5056,39568,19944,5056,21830,5056,24485,5056,27587,5056,30274,5056,31712,5067,576,37073,19024,39168,19032,5392,20279,5392,22166,5392,24820,5392,27923,5392,30545,5392,31840,5402,576,20759,5872,22645,5872,25300,5872,28338,5872,30833,5883,576,23285,6512,25875,6512,28786,6512,31072,6522,576,26515,7344,29217,7344,31216,7354,576,29585,8394,576,9657,576,11159,576,12758,576,14260,576,15491,576,16273,576,16624,589,112,33222,17312,34004,17312,35523,17312,37953,17312,40240,17320,4912,34436,17744,35938,17744,38369,17753,4912,36658,18544,38944,18552,4912,39504,19800,4912,21686,4912,24341,4912,27443,4912,30130,4912,31616,4923,656,34659,17968,36162,17968,38544,17976,5136,36881,18768,39088,18776,5136,20023,5136,21910,5136,24564,5136,27667,5136,30353,5136,31760,5146,656,37153,19112,5472,20359,5472,22245,5472,24900,5472,28002,5472,30625,5483,656,20838,5952,22725,5952,25379,5952,28418,5952,30896,5962,656,23364,6592,25955,6592,28865,6592,31120,6602,656,26594,7424,29297,7434,656,29648,8474,656,9736,656,11239,656,12837,656,14340,656,15570,656,16353,669,112,34755,18064,36257,18064,38592,18072,5232,36961,18872,5232,20119,5232,22005,5232,24660,5232,27762,5232,30433,5243,752,37216,19208,5568,20454,5568,22341,5568,24995,5568,28098,5568,30688,5578,752,20934,6048,22820,6048,25475,6048,28513,6048,30944,6058,752,23460,6688,26050,6688,28945,6698,752,26690,7520,29360,7530,752,29696,8569,752,9832,752,11334,752,12933,752,14435,752,15666,752,16416,765,112,37280,19335,5696,20582,5696,22468,5696,25123,5696,28209,5696,30752,5706,880,21061,6176,22948,6176,25602,6176,28609,6186,880,23587,6816,26178,6816,29024,6826,880,26801,7648,29424,7657,880,8697,880,9959,880,11462,880,13060,880,14563,880,15777,880,16480,892,112,21205,6320,23091,6320,25730,6320,28688,6330,1024,23731,6960,26289,6960,29088,6969,1024,26897,7802,1024,8840,1024,10103,1024,11605,1024,13204,1024,14706,1024,15873,1037,112,23890,7136,26401,7146,1200,26992,7977,1200,9016,1200,10278,1200,11781,1200,13379,1200,14850,1200,15968,1212,112,27072,8169,1392,9207,1392,10470,1392,11972,1392,13555,1392,14977,1392,16048,1404,112,9415,1600,10677,1600,12180,1600,13714,1600,15089,1612,112,10917,1840,12387,1840,13874,1840,15200,1852,112,12579,2096,14017,2096,15296,2107,112,14145,2380,112,2666,112,2969,112,3303,112,3638,112,3924,112,4163,112,4353,112,4496,127,0]
  | 10 => [43844,41344,43859,41344,43985,41344,44080,41350,32096,43874,41376,44001,41383,32096,44048,41558,32096,41973,32096,42931,32096,43586,32096,43808,32104,16656,43890,41392,44016,41398,32112,44064,41574,32112,41988,32112,42947,32112,43601,32112,43824,32120,16656,41669,32208,42084,32208,43042,32208,43681,32216,16656,42387,32560,43202,32560,43760,32568,16656,43441,33344,43792,33351,16656,34887,16656,37301,16656,39636,16656,40866,16656,41265,16666,4560,43905,41408,44032,41414,32128,41589,32128,42004,32128,42962,32128,43617,32136,16672,41685,32224,42099,32224,43058,32224,43696,32232,16672,42403,32576,43217,32576,43776,32583,16672,43457,33368,16672,34902,16672,37317,16672,39651,16672,40882,16672,41280,16682,4560,41764,32304,42179,32304,43105,32304,43744,32311,16752,42482,32656,43297,32664,16752,43520,33447,16752,34982,16752,37396,16752,39731,16752,40961,16752,41328,16761,4560,42674,32864,43392,32871,16960,43568,33655,16960,35189,16960,37604,16960,39938,16960,41105,16970,4560,34086,17392,35589,17392,38019,17392,40258,17392,41200,17401,4560,36308,18192,38611,18192,40545,18192,41248,18201,4560,39202,19440,40721,19449,4560,40816,21337,4560,23991,4560,27094,4560,29780,4560,31283,4560,31905,4560,32080,4571,512,43921,41430,32144,41605,32144,42019,32144,42978,32144,43632,32152,16688,41700,32240,42115,32240,43073,32240,43712,32247,16688,42418,32592,43233,32600,16688,43472,33383,16688,34918,16688,37332,16688,39667,16688,40897,16688,41296,16697,4576,41780,32320,42194,32320,43121,32328,16768,42498,32672,43312,32679,16768,43536,33463,16768,34997,16768,37412,16768,39746,16768,40977,16778,4576,42689,32880,43408,32887,16976,33670,16976,35205,16976,37619,16976,39954,16976,41120,16985,4576,34102,17408,35604,17408,38035,17408,40273,17408,41216,17417,4576,36324,18208,38626,18208,40561,18217,4576,39218,19456,40736,19465,4576,40832,21352,4576,24007,4576,27109,4576,29796,4576,31298,4576,31921,4588,512,41843,32384,42258,32384,41360,32391,16832,42561,32736,43360,32743,16832,33526,16832,35061,16832,37475,16832,39810,16832,41040,16841,4640,42753,32951,17040,33734,17040,35268,17040,37683,17040,40017,17040,41168,17049,4640,34165,17472,35668,17472,38098,17472,40337,17481,4640,36387,18272,38690,18272,40624,18281,4640,39281,19520,40784,19528,4640,21416,4640,24070,4640,27173,4640,29859,4640,31362,4640,31984,4651,512,42848,33079,17168,33861,17168,35380,17168,37810,17168,40129,17177,4768,34293,17600,35795,17600,38226,17600,40432,17609,4768,36515,18400,38817,18400,40688,18408,4768,39393,19657,4768,21543,4768,24198,4768,27300,4768,29987,4768,31489,4768,32048,4779,512,34516,17824,36019,17824,38417,17824,40512,17832,4992,36738,18624,38977,18633,4992,39520,19880,4992,21767,4992,24421,4992,27524,4992,30210,4992,31649,5003,512,37010,18960,39120,18968,5328,39600,20216,5328,22102,5328,24757,5328,27859,5328,30482,5328,31792,5339,512,20695,5808,22582,5808,25236,5808,28275,5808,30769,5808,31872,5818,512,23221,6448,25812,6448,28722,6448,31009,6459,512,26451,7280,29154,7280,31168,7290,512,29521,8320,31248,8330,512,9593,512,11096,512,12694,512,14197,512,15427,512,16210,512,16576,525,128,43952,41462,32176,41636,32176,42051,32176,43009,32176,43664,32183,16720,41732,32272,42146,32272,41488,41536,32280,16720,42450,32624,43264,32631,16720,43504,33415,16720,34949,16720,37364,16720,39698,16720,40929,16730,4608,41811,32352,42226,32352,41504,32359,16800,42529,32704,43344,32711,16800,33494,16800,35029,16800,37443,16800,39778,16800,41008,16809,4608,42721,32919,17008,33702,17008,35236,17008,37651,17008,39985,17008,41152,17017,4608,34133,17440,35636,17440,38066,17440,40305,17449,4608,36355,18240,38658,18240,40592,18249,4608,39249,19488,40768,19496,4608,21384,4608,24038,4608,27141,4608,29827,4608,31330,4608,31952,4619,544,41875,32416,42289,32416,43168,32423,16864,42593,32775,16864,33558,16864,35092,16864,37507,16864,39841,16864,41072,16873,4672,42784,32983,17072,33765,17072,35300,17072,37714,17072,40049,17081,4672,34197,17504,35699,17504,38130,17504,40368,17513,4672,36419,18304,38721,18304,40656,18312,4672,39313,19561,4672,21447,4672,24102,4672,27204,4672,29891,4672,31393,4672,32016,4683,544,42880,33110,17200,33893,17200,35411,17200,37842,17200,40160,17209,4800,34324,17632,35827,17632,38257,17632,40464,17640,4800,36546,18432,38849,18441,4800,39424,19688,4800,21575,4800,24229,4800,27332,4800,30018,4800,31521,4811,544,34548,17856,36050,17856,38449,17865,5024,36770,18656,39008,18664,5024,39552,19912,5024,21798,5024,24453,5024,27555,5024,30242,5024,31680,5035,544,37041,18992,39152,19000,5360,20247,5360,22134,5360,24788,5360,27891,5360,30513,5360,31824,5370,544,20727,5840,22613,5840,25268,5840,28306,5840,30801,5851,544,23253,6480,25843,6480,28754,6480,31040,6490,544,26483,7312,29185,7312,31200,7322,544,29553,8362,544,9625,544,11127,544,12726,544,14228,544,15459,544,16241,544,16608,557,128,41922,32464,42337,32471,16912,42640,32823,16912,33605,16912,35140,16912,37554,16912,39889,16921,4720,42832,33030,17120,33813,17120,35347,17120,37762,17120,40096,17129,4720,34244,17552,35747,17552,38177,17552,40416,17560,4720,36466,18352,38769,18361,4720,39360,19608,4720,21495,4720,24149,4720,27252,4720,29938,4720,31441,4731,592,33158,17248,33940,17248,35459,17248,37889,17248,40208,17256,4848,34372,17680,35874,17680,38305,17689,4848,36594,18480,38896,18488,4848,39472,19736,4848,21622,4848,24277,4848,27379,4848,30066,4848,31568,4859,592,34595,17904,36098,17904,38496,17912,5072,36817,18704,39056,18712,5072,19959,5072,21846,5072,24500,5072,27603,5072,30289,5072,31728,5082,592,37089,19048,5408,20295,5408,22181,5408,24836,5408,27938,5408,30561,5419,592,20774,5888,22661,5888,25315,5888,28354,5888,30848,5898,592,23300,6528,25891,6528,28801,6528,31088,6538,592,26530,7360,29233,7370,592,29600,8410,592,9672,592,11175,592,12773,592,14276,592,15506,592,16289,605,128,33237,17328,34020,17328,33296,33312,33328,17328,37969,17337,4928,34451,17760,35954,17760,38384,17768,4928,36673,18560,38960,18568,4928,19815,4928,21702,4928,24356,4928,27459,4928,30145,4928,31632,4938,672,34675,17984,36177,17984,38560,17992,5152,36897,18792,5152,20039,5152,21925,5152,24580,5152,27682,5152,30369,5163,672,37168,19128,5488,20374,5488,22261,5488,24915,5488,28018,5488,30640,5498,672,20854,5968,22740,5968,25395,5968,28433,5968,30912,5978,672,23380,6608,25970,6608,28881,6618,672,26610,7440,29312,7450,672,29664,8489,672,9752,672,11254,672,12853,672,14355,672,15586,672,16368,685,128,34770,18080,36273,18088,5248,36976,18888,5248,20134,5248,22021,5248,24675,5248,27778,5248,30448,5258,768,37232,19223,5584,20470,5584,22356,5584,25011,5584,28113,5584,30704,5594,768,20949,6064,22836,6064,25490,6064,28529,6074,768,23475,6704,26066,6704,28960,6714,768,26705,7536,29376,7545,768,8585,768,9847,768,11350,768,12948,768,14451,768,15681,768,16432,780,128,19351,5712,20597,5712,22484,5712,25138,5712,28225,5722,896,21077,6192,22963,6192,25618,6192,28624,6202,896,23603,6832,26193,6832,29040,6841,896,26817,7674,896,8712,896,9975,896,11477,896,13076,896,14578,896,15793,909,128,21220,6336,23107,6336,25745,6336,28704,6345,1040,23746,6976,26305,6986,1040,26912,7817,1040,8856,1040,10118,1040,11621,1040,13219,1040,14722,1040,15888,1052,128,23906,7152,26416,7161,1216,27008,7993,1216,9031,1216,10294,1216,11796,1216,13395,1216,14865,1216,15984,1228,128,8184,1408,9223,1408,10485,1408,11988,1408,13570,1408,14993,1420,128,9430,1616,10693,1616,12195,1616,13730,1616,15104,1628,128,10932,1856,12403,1856,13889,1856,15216,1867,128,12594,2112,14033,2124,128,14160,2395,128,2682,128,2984,128,3319,128,3653,128,3940,128,4178,128,4369,143,0]
  | 11 => [43968,41477,32192,41652,32192,42066,32192,43025,32200,16736,41747,32288,42162,32288,41488,32295,16736,42465,32640,43280,32647,16736,33430,16736,34965,16736,37379,16736,39714,16736,40944,16745,4624,41827,32368,42241,32368,43152,32375,16816,42545,32727,16816,33510,16816,35044,16816,37459,16816,39793,16816,41024,16825,4624,42736,32935,17024,33717,17024,35252,17024,37666,17024,40001,17033,4624,34149,17456,35651,17456,38082,17456,40320,17465,4624,36371,18256,38673,18256,40608,18264,4624,39265,19513,4624,21399,4624,24054,4624,27156,4624,29843,4624,31345,4624,31968,4635,560,41890,32432,42305,32439,16880,42608,32791,16880,33573,16880,35108,16880,37522,16880,39857,16889,4688,42800,32998,17088,33781,17088,35315,17088,37730,17088,40064,17097,4688,34212,17520,35715,17520,38145,17520,40384,17528,4688,36434,18320,38737,18329,4688,39328,19576,4688,21463,4688,24117,4688,27220,4688,29906,4688,31409,4699,560,33126,17216,33908,17216,35427,17216,37857,17216,40176,17224,4816,34340,17648,35842,17648,38273,17657,4816,36562,18448,38864,18456,4816,39440,19704,4816,21590,4816,24245,4816,27347,4816,30034,4816,31536,4827,560,34563,17872,36066,17872,38464,17880,5040,36785,18672,39024,18680,5040,19927,5040,21814,5040,24468,5040,27571,5040,30257,5040,31696,5050,560,37057,19016,5376,20263,5376,22149,5376,24804,5376,27906,5376,30529,5387,560,20742,5856,22629,5856,25283,5856,28322,5856,30816,5866,560,23268,6496,25859,6496,28769,6496,31056,6506,560,26498,7328,29201,7338,560,29568,8378,560,9640,560,11143,560,12741,560,14244,560,15474,560,16257,573,144,41938,32480,42352,32487,16928,42656,32838,16928,33621,16928,35155,16928,37570,16928,39904,16937,4736,33046,17136,33828,17136,35363,17136,37777,17136,40112,17144,4736,34260,17568,35762,17568,38193,17577,4736,36482,18368,38784,18376,4736,39376,19624,4736,21510,4736,24165,4736,27267,4736,29954,4736,31456,4747,608,33173,17264,33956,17264,35474,17264,37905,17273,4864,34387,17696,35890,17696,38320,17704,4864,36609,18496,38912,18504,4864,19751,4864,21638,4864,24292,4864,27395,4864,30081,4864,31584,4874,608,34611,17920,36113,17920,38512,17928,5088,36833,18728,5088,19975,5088,21861,5088,24516,5088,27618,5088,30305,5099,608,37104,19064,5424,20310,5424,22197,5424,24851,5424,27954,5424,30576,5434,608,20790,5904,22676,5904,25331,5904,28369,5904,30864,5914,608,23316,6544,25906,6544,28817,6554,608,26546,7376,29248,7386,608,29616,8425,608,9688,608,11190,608,12789,608,14291,608,15522,608,16304,621,144,33253,17344,34035,17344,35538,17344,37984,17352,4944,34467,17776,35969,17776,38400,17784,4944,36689,18584,4944,19831,4944,21717,4944,24372,4944,27474,4944,30161,4955,688,34690,18000,36193,18008,5168,36912,18808,5168,20054,5168,21941,5168,24595,5168,27698,5168,30384,5178,688,37184,19143,5504,20390,5504,22276,5504,24931,5504,28033,5504,30656,5514,688,20869,5984,22756,5984,25410,5984,28449,5994,688,23395,6624,25986,6624,28896,6634,688,26625,7456,29328,7465,688,8505,688,9767,688,11270,688,12868,688,14371,688,15601,688,16384,700,144,34786,18096,36288,18104,5264,36992,18903,5264,20150,5264,22036,5264,24691,5264,27793,5264,30464,5274,784,19239,5600,20485,5600,22372,5600,25026,5600,28129,5610,784,20965,6080,22851,6080,25506,6080,28544,6090,784,23491,6720,26081,6720,28976,6729,784,26721,7562,784,8600,784,9863,784,11365,784,12964,784,14466,784,15697,797,144,19366,5728,20613,5728,22499,5728,25154,5728,28240,5738,912,21092,6208,22979,6208,25633,6208,28640,6217,912,23618,6848,26209,6858,912,26832,7689,912,8728,912,9990,912,11493,912,13091,912,14594,912,15808,924,144,21236,6352,23122,6352,25761,6362,1056,23762,6992,26320,7001,1056,26928,7833,1056,8871,1056,10134,1056,11636,1056,13235,1056,14737,1056,15904,1068,144,23921,7168,26432,7177,1232,8008,1232,9047,1232,10309,1232,11812,1232,13410,1232,14881,1244,144,8200,1424,9238,1424,10501,1424,12003,1424,13586,1424,15008,1436,144,9446,1632,10708,1632,12211,1632,13745,1632,15120,1643,144,10948,1872,12418,1872,13905,1884,144,12610,2128,14048,2139,144,14176,2411,144,2697,144,3000,144,3334,144,3669,144,3955,144,4194,144,4384,159,0]
  | 12 => [41953,32496,42368,32502,16944,32854,16944,33636,16944,35171,16944,37585,16944,39920,16952,4752,33061,17152,33844,17152,32512,32528,32544,17152,37793,17161,4752,34275,17584,35778,17584,38208,17592,4752,36497,18384,38800,18392,4752,19639,4752,21526,4752,24180,4752,27283,4752,29969,4752,31472,4762,624,33189,17280,33971,17280,35490,17280,37920,17288,4880,34403,17712,35905,17712,38336,17720,4880,36625,18520,4880,19767,4880,21653,4880,24308,4880,27410,4880,30097,4891,624,34626,17936,36129,17944,5104,36848,18744,5104,19990,5104,21877,5104,24531,5104,27634,5104,30320,5114,624,37120,19079,5440,20326,5440,22212,5440,24867,5440,27969,5440,30592,5450,624,20805,5920,22692,5920,25346,5920,28385,5930,624,23331,6560,25922,6560,28832,6570,624,26561,7392,29264,7401,624,8441,624,9703,624,11206,624,12804,624,14307,624,15537,624,16320,636,160,33268,17360,34051,17360,35553,17360,38000,17368,4960,34482,17792,35985,17800,4960,36704,18600,4960,19846,4960,21733,4960,24387,4960,27490,4960,30176,4970,704,34706,18016,36208,18024,5184,36928,18823,5184,20070,5184,21956,5184,24611,5184,27713,5184,30400,5194,704,19159,5520,20405,5520,22292,5520,24946,5520,28049,5530,704,20885,6000,22771,6000,25426,6000,28464,6010,704,23411,6640,26001,6640,28912,6649,704,26641,7482,704,8520,704,9783,704,11285,704,12884,704,14386,704,15617,717,160,34832,34848,18112,34864,18119,5280,18919,5280,20165,5280,22052,5280,24706,5280,27809,5290,800,19254,5616,20501,5616,22387,5616,25042,5616,28144,5626,800,20980,6096,22867,6096,25521,6096,28560,6105,800,23506,6736,26097,6746,800,26736,7577,800,8616,800,9878,800,11381,800,12979,800,14482,800,15712,812,160,19382,5744,20628,5744,22515,5744,25169,5744,28256,5753,928,21108,6224,22994,6224,25649,6234,928,23634,6864,26224,6873,928,26848,7705,928,8743,928,10006,928,11508,928,13107,928,14609,928,15824,940,160,21251,6368,23138,6368,25776,6377,1072,23777,7008,26336,7017,1072,7848,1072,8887,1072,10149,1072,11652,1072,13250,1072,14753,1084,160,23937,7193,1248,8024,1248,9062,1248,10325,1248,11827,1248,13426,1248,14896,1260,160,8215,1440,9254,1440,10516,1440,12019,1440,13601,1440,15024,1451,160,9461,1648,10724,1648,12226,1648,13761,1660,160,10963,1888,12434,1888,13920,1899,160,12625,2144,14064,2155,160,2426,160,2713,160,3015,160,3350,160,3684,160,3971,160,4209,160,4400,174,0]
  | 13 => [33284,17376,34066,17376,35569,17384,4976,34498,17808,36000,17816,4976,36720,18615,4976,19862,4976,21748,4976,24403,4976,27505,4976,30192,4986,720,34721,18032,36224,18039,5200,18839,5200,20085,5200,21972,5200,24626,5200,27729,5210,720,19174,5536,20421,5536,22307,5536,24962,5536,28064,5546,720,20900,6016,22787,6016,25441,6016,28480,6025,720,23426,6656,26017,6666,720,26656,7497,720,8536,720,9798,720,11301,720,12899,720,14402,720,15632,732,176,34801,18136,5296,18934,5296,20181,5296,22067,5296,24722,5296,27824,5306,816,19270,5632,20516,5632,22403,5632,25057,5632,28160,5641,816,20996,6112,22882,6112,25537,6122,816,23522,6752,26112,6761,816,26752,7593,816,8631,816,9894,816,11396,816,12995,816,14497,816,15728,828,176,19397,5760,20644,5760,22530,5760,25185,5770,944,21123,6240,23010,6240,25664,6249,944,23649,6880,26240,6889,944,7720,944,8759,944,10021,944,11524,944,13122,944,14625,956,176,21267,6384,23153,6384,25792,6393,1088,23793,7033,1088,7864,1088,8902,1088,10165,1088,11667,1088,13266,1088,14768,1100,176,23952,7209,1264,8039,1264,9078,1264,10340,1264,11843,1264,13441,1264,14912,1275,176,8231,1456,9269,1456,10532,1456,12034,1456,13617,1468,176,9477,1664,10739,1664,12242,1664,13776,1675,176,10979,1904,12449,1904,13936,1915,176,12641,2171,176,2442,176,2728,176,3031,176,3365,176,3700,176,3986,176,4225,191,0]
  | 14 => [34816,18151,5312,18950,5312,20196,5312,22083,5312,24737,5312,27840,5321,832,19285,5648,20532,5648,22418,5648,25073,5658,832,21011,6128,22898,6128,25552,6137,832,23537,6768,26128,6777,832,7608,832,8647,832,9909,832,11412,832,13010,832,14513,844,192,19413,5776,20659,5776,22546,5776,25200,5785,960,21139,6256,23025,6256,25680,6265,960,23665,6905,960,7736,960,8774,960,10037,960,11539,960,13138,960,14640,972,192,21282,6400,23169,6409,1104,23808,7049,1104,7879,1104,8918,1104,10180,1104,11683,1104,13281,1104,14784,1115,192,23968,7224,1280,8055,1280,9093,1280,10356,1280,11858,1280,13457,1292,192,8246,1472,9285,1472,10547,1472,12050,1472,13632,1483,192,9492,1680,10755,1680,12257,1680,13792,1691,192,10994,1920,12465,1931,192,12656,2187,192,2457,192,2744,192,3046,192,3381,192,3715,192,4002,192,4240,206,0]
  | 15 => [19428,5792,20675,5792,22561,5792,25216,5801,976,21154,6272,23041,6281,976,23680,6921,976,7751,976,8790,976,10052,976,11555,976,13153,976,14656,987,208,21298,6416,23184,6425,1120,23824,7064,1120,7895,1120,8933,1120,10196,1120,11698,1120,13297,1132,208,7240,1296,8070,1296,9109,1296,10371,1296,11874,1296,13472,1307,208,8262,1488,9300,1488,10563,1488,12065,1488,13648,1499,208,9508,1696,10770,1696,12273,1707,208,11010,1936,12480,1947,208,12672,2202,208,2473,208,2759,208,3062,208,3396,208,3731,208,4017,208,4256,222,0]
  | 16 => [21313,6432,23200,6440,1136,7080,1136,7910,1136,8949,1136,10211,1136,11714,1136,13312,1147,224,7255,1312,8086,1312,9124,1312,10387,1312,11889,1312,13488,1323,224,8277,1504,9316,1504,10578,1504,12081,1515,224,9523,1712,10786,1712,12288,1723,224,11025,1952,12496,1962,224,2218,224,2488,224,2775,224,3077,224,3412,224,3746,224,4033,238,0]
  | 17 => [7271,1328,8101,1328,9140,1328,10402,1328,11905,1339,240,8293,1520,9331,1520,10594,1520,12096,1531,240,9539,1728,10801,1728,12304,1738,240,11041,1979,240,2233,240,2504,240,2790,240,3093,240,3427,240,3762,240,4048,254,0]
  | 18 => [8308,1536,9347,1536,10609,1536,12112,1546,256,9554,1744,10817,1755,256,11056,1994,256,2249,256,2519,256,2806,256,3108,256,3443,256,3777,256,4064,269,0]
  | 19 => [9570,1760,10832,1770,272,11072,2010,272,2264,272,2535,272,2821,272,3124,272,3458,272,3793,286,0]
  | 20 => [2025,288,2280,288,2550,288,2837,288,3139,288,3474,288,3808,301,0]
  | 21 => [2295,304,2566,304,2852,304,3155,304,3489,304,3824,317,0]
  | 22 => [2581,320,2868,320,3170,320,3505,333,0]
  | 23 => [2883,336,3186,336,3520,349,0]
  | 24 => [3201,352,3536,364,0]
  | 25 => [380,0]
  | 26 => [394,0]
  | 27 => [409,0]
  | 28 => [423,0]
  | 29 => [438,0]
  | 30 => [452,0]
  | 31 => [467,0]
  | 32 => [481,0]
  | 33 => [496,0]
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
  | 98 => []
  | 99 => [0]
  | _ => []

def origins (b : ℕ) : List ℕ :=
  (originRuns b).flatMap (fun z => List.replicate (z%16+1) (z/16))


end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock68 : gateBlock 68=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock88 : gateBlock 88=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock89 : gateBlock 89=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock90 : gateBlock 90=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock91 : gateBlock 91=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock92 : gateBlock 92=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock93 : gateBlock 93=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock94 : gateBlock 94=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock95 : gateBlock 95=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock96 : gateBlock 96=true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
private theorem gateBlocks_0_12 (b : ℕ) (low : 0 ≤ b) (high : b < 12) : gateBlock b=true := by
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

private theorem gateBlocks_12_25 (b : ℕ) (low : 12 ≤ b) (high : b < 25) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_25 (b : ℕ) (low : 0 ≤ b) (high : b < 25) : gateBlock b=true := by
  by_cases bound : b < 12
  · exact gateBlocks_0_12 b low bound
  · exact gateBlocks_12_25 b (by omega) high

private theorem gateBlocks_25_37 (b : ℕ) (low : 25 ≤ b) (high : b < 37) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_37_50 (b : ℕ) (low : 37 ≤ b) (high : b < 50) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_25_50 (b : ℕ) (low : 25 ≤ b) (high : b < 50) : gateBlock b=true := by
  by_cases bound : b < 37
  · exact gateBlocks_25_37 b low bound
  · exact gateBlocks_37_50 b (by omega) high

private theorem gateBlocks_0_50 (b : ℕ) (low : 0 ≤ b) (high : b < 50) : gateBlock b=true := by
  by_cases bound : b < 25
  · exact gateBlocks_0_25 b low bound
  · exact gateBlocks_25_50 b (by omega) high

private theorem gateBlocks_50_62 (b : ℕ) (low : 50 ≤ b) (high : b < 62) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_62_75 (b : ℕ) (low : 62 ≤ b) (high : b < 75) : gateBlock b=true := by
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

private theorem gateBlocks_50_75 (b : ℕ) (low : 50 ≤ b) (high : b < 75) : gateBlock b=true := by
  by_cases bound : b < 62
  · exact gateBlocks_50_62 b low bound
  · exact gateBlocks_62_75 b (by omega) high

private theorem gateBlocks_75_87 (b : ℕ) (low : 75 ≤ b) (high : b < 87) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock75
  · exact gateBlock76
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

private theorem gateBlocks_87_100 (b : ℕ) (low : 87 ≤ b) (high : b < 100) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89
  · exact gateBlock90
  · exact gateBlock91
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99

private theorem gateBlocks_75_100 (b : ℕ) (low : 75 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 87
  · exact gateBlocks_75_87 b low bound
  · exact gateBlocks_87_100 b (by omega) high

private theorem gateBlocks_50_100 (b : ℕ) (low : 50 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 75
  · exact gateBlocks_50_75 b low bound
  · exact gateBlocks_75_100 b (by omega) high

private theorem gateBlocks_0_100 (b : ℕ) (low : 0 ≤ b) (high : b < 100) : gateBlock b=true := by
  by_cases bound : b < 50
  · exact gateBlocks_0_50 b low bound
  · exact gateBlocks_50_100 b (by omega) high

private theorem gateBlocks_100_112 (b : ℕ) (low : 100 ≤ b) (high : b < 112) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104
  · exact gateBlock105
  · exact gateBlock106
  · exact gateBlock107
  · exact gateBlock108
  · exact gateBlock109
  · exact gateBlock110
  · exact gateBlock111

private theorem gateBlocks_112_125 (b : ℕ) (low : 112 ≤ b) (high : b < 125) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_100_125 (b : ℕ) (low : 100 ≤ b) (high : b < 125) : gateBlock b=true := by
  by_cases bound : b < 112
  · exact gateBlocks_100_112 b low bound
  · exact gateBlocks_112_125 b (by omega) high

private theorem gateBlocks_125_137 (b : ℕ) (low : 125 ≤ b) (high : b < 137) : gateBlock b=true := by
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

private theorem gateBlocks_137_150 (b : ℕ) (low : 137 ≤ b) (high : b < 150) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock149

private theorem gateBlocks_125_150 (b : ℕ) (low : 125 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 137
  · exact gateBlocks_125_137 b low bound
  · exact gateBlocks_137_150 b (by omega) high

private theorem gateBlocks_100_150 (b : ℕ) (low : 100 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 125
  · exact gateBlocks_100_125 b low bound
  · exact gateBlocks_125_150 b (by omega) high

private theorem gateBlocks_150_162 (b : ℕ) (low : 150 ≤ b) (high : b < 162) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock150
  · exact gateBlock151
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

private theorem gateBlocks_162_175 (b : ℕ) (low : 162 ≤ b) (high : b < 175) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock172
  · exact gateBlock173
  · exact gateBlock174

private theorem gateBlocks_150_175 (b : ℕ) (low : 150 ≤ b) (high : b < 175) : gateBlock b=true := by
  by_cases bound : b < 162
  · exact gateBlocks_150_162 b low bound
  · exact gateBlocks_162_175 b (by omega) high

private theorem gateBlocks_175_187 (b : ℕ) (low : 175 ≤ b) (high : b < 187) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_187_200 (b : ℕ) (low : 187 ≤ b) (high : b < 200) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock187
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

private theorem gateBlocks_175_200 (b : ℕ) (low : 175 ≤ b) (high : b < 200) : gateBlock b=true := by
  by_cases bound : b < 187
  · exact gateBlocks_175_187 b low bound
  · exact gateBlocks_187_200 b (by omega) high

private theorem gateBlocks_150_200 (b : ℕ) (low : 150 ≤ b) (high : b < 200) : gateBlock b=true := by
  by_cases bound : b < 175
  · exact gateBlocks_150_175 b low bound
  · exact gateBlocks_175_200 b (by omega) high

private theorem gateBlocks_100_200 (b : ℕ) (low : 100 ≤ b) (high : b < 200) : gateBlock b=true := by
  by_cases bound : b < 150
  · exact gateBlocks_100_150 b low bound
  · exact gateBlocks_150_200 b (by omega) high

private theorem gateBlocks_0_200 (b : ℕ) (low : 0 ≤ b) (high : b < 200) : gateBlock b=true := by
  by_cases bound : b < 100
  · exact gateBlocks_0_100 b low bound
  · exact gateBlocks_100_200 b (by omega) high

private theorem gateBlocks_200_212 (b : ℕ) (low : 200 ≤ b) (high : b < 212) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_212_225 (b : ℕ) (low : 212 ≤ b) (high : b < 225) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock223
  · exact gateBlock224

private theorem gateBlocks_200_225 (b : ℕ) (low : 200 ≤ b) (high : b < 225) : gateBlock b=true := by
  by_cases bound : b < 212
  · exact gateBlocks_200_212 b low bound
  · exact gateBlocks_212_225 b (by omega) high

private theorem gateBlocks_225_237 (b : ℕ) (low : 225 ≤ b) (high : b < 237) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock235
  · exact gateBlock236

private theorem gateBlocks_237_250 (b : ℕ) (low : 237 ≤ b) (high : b < 250) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_225_250 (b : ℕ) (low : 225 ≤ b) (high : b < 250) : gateBlock b=true := by
  by_cases bound : b < 237
  · exact gateBlocks_225_237 b low bound
  · exact gateBlocks_237_250 b (by omega) high

private theorem gateBlocks_200_250 (b : ℕ) (low : 200 ≤ b) (high : b < 250) : gateBlock b=true := by
  by_cases bound : b < 225
  · exact gateBlocks_200_225 b low bound
  · exact gateBlocks_225_250 b (by omega) high

private theorem gateBlocks_250_262 (b : ℕ) (low : 250 ≤ b) (high : b < 262) : gateBlock b=true := by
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
  · exact gateBlock260
  · exact gateBlock261

private theorem gateBlocks_262_275 (b : ℕ) (low : 262 ≤ b) (high : b < 275) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock274

private theorem gateBlocks_250_275 (b : ℕ) (low : 250 ≤ b) (high : b < 275) : gateBlock b=true := by
  by_cases bound : b < 262
  · exact gateBlocks_250_262 b low bound
  · exact gateBlocks_262_275 b (by omega) high

private theorem gateBlocks_275_287 (b : ℕ) (low : 275 ≤ b) (high : b < 287) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_275_300 (b : ℕ) (low : 275 ≤ b) (high : b < 300) : gateBlock b=true := by
  by_cases bound : b < 287
  · exact gateBlocks_275_287 b low bound
  · exact gateBlocks_287_300 b (by omega) high

private theorem gateBlocks_250_300 (b : ℕ) (low : 250 ≤ b) (high : b < 300) : gateBlock b=true := by
  by_cases bound : b < 275
  · exact gateBlocks_250_275 b low bound
  · exact gateBlocks_275_300 b (by omega) high

private theorem gateBlocks_200_300 (b : ℕ) (low : 200 ≤ b) (high : b < 300) : gateBlock b=true := by
  by_cases bound : b < 250
  · exact gateBlocks_200_250 b low bound
  · exact gateBlocks_250_300 b (by omega) high

private theorem gateBlocks_300_312 (b : ℕ) (low : 300 ≤ b) (high : b < 312) : gateBlock b=true := by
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

private theorem gateBlocks_312_325 (b : ℕ) (low : 312 ≤ b) (high : b < 325) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock312
  · exact gateBlock313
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

private theorem gateBlocks_300_325 (b : ℕ) (low : 300 ≤ b) (high : b < 325) : gateBlock b=true := by
  by_cases bound : b < 312
  · exact gateBlocks_300_312 b low bound
  · exact gateBlocks_312_325 b (by omega) high

private theorem gateBlocks_325_337 (b : ℕ) (low : 325 ≤ b) (high : b < 337) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock325
  · exact gateBlock326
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

private theorem gateBlocks_337_350 (b : ℕ) (low : 337 ≤ b) (high : b < 350) : gateBlock b=true := by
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
  · exact gateBlock347
  · exact gateBlock348
  · exact gateBlock349

private theorem gateBlocks_325_350 (b : ℕ) (low : 325 ≤ b) (high : b < 350) : gateBlock b=true := by
  by_cases bound : b < 337
  · exact gateBlocks_325_337 b low bound
  · exact gateBlocks_337_350 b (by omega) high

private theorem gateBlocks_300_350 (b : ℕ) (low : 300 ≤ b) (high : b < 350) : gateBlock b=true := by
  by_cases bound : b < 325
  · exact gateBlocks_300_325 b low bound
  · exact gateBlocks_325_350 b (by omega) high

private theorem gateBlocks_350_362 (b : ℕ) (low : 350 ≤ b) (high : b < 362) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock361

private theorem gateBlocks_362_375 (b : ℕ) (low : 362 ≤ b) (high : b < 375) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_350_375 (b : ℕ) (low : 350 ≤ b) (high : b < 375) : gateBlock b=true := by
  by_cases bound : b < 362
  · exact gateBlocks_350_362 b low bound
  · exact gateBlocks_362_375 b (by omega) high

private theorem gateBlocks_375_388 (b : ℕ) (low : 375 ≤ b) (high : b < 388) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock375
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
  · exact gateBlock386
  · exact gateBlock387

private theorem gateBlocks_388_401 (b : ℕ) (low : 388 ≤ b) (high : b < 401) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock388
  · exact gateBlock389
  · exact gateBlock390
  · exact gateBlock391
  · exact gateBlock392
  · exact gateBlock393
  · exact gateBlock394
  · exact gateBlock395
  · exact gateBlock396
  · exact gateBlock397
  · exact gateBlock398
  · exact gateBlock399
  · exact gateBlock400

private theorem gateBlocks_375_401 (b : ℕ) (low : 375 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 388
  · exact gateBlocks_375_388 b low bound
  · exact gateBlocks_388_401 b (by omega) high

private theorem gateBlocks_350_401 (b : ℕ) (low : 350 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 375
  · exact gateBlocks_350_375 b low bound
  · exact gateBlocks_375_401 b (by omega) high

private theorem gateBlocks_300_401 (b : ℕ) (low : 300 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 350
  · exact gateBlocks_300_350 b low bound
  · exact gateBlocks_350_401 b (by omega) high

private theorem gateBlocks_200_401 (b : ℕ) (low : 200 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 300
  · exact gateBlocks_200_300 b low bound
  · exact gateBlocks_300_401 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 401) : gateBlock b=true := by
  by_cases bound : b < 200
  · exact gateBlocks_0_200 b low bound
  · exact gateBlocks_200_401 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 2756 := hi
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 99 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 49 2 0 99

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 99 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 99 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=99) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 99 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 49 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 99)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=99 ∧ b*a/99 < width (gateData id).cap 0 0)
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
  (enum 48 b b (99-b)).map (b::·)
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first8 : cover (initial 8) (origins 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first9 : cover (initial 9) (origins 9) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first10Left : cover ((initial 10).take 2400) ((origins 10).take 2400) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first10Right : cover ((initial 10).drop 2400) ((origins 10).drop 2400) = true := by decide +kernel

theorem cover_append (xs ys : List (List ℕ)) (is js : List ℕ)
    (a : cover xs is = true) (b : cover ys js = true) : cover (xs ++ ys) (is ++ js) = true := by
  induction xs generalizing is with
  | nil =>
    cases is with
    | nil => exact b
    | cons i is => simp [cover] at a
  | cons x xs ih =>
    cases is with
    | nil => simp [cover] at a
    | cons i is =>
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp a
      exact Bool.and_eq_true_iff.mpr ⟨hx,ih is ht⟩

theorem first10 : cover (initial 10) (origins 10) = true := by
  have h := cover_append _ _ _ _ first10Left first10Right
  rw [List.take_append_drop, List.take_append_drop] at h
  exact h

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first11 : cover (initial 11) (origins 11) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first12 : cover (initial 12) (origins 12) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first13 : cover (initial 13) (origins 13) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first14 : cover (initial 14) (origins 14) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first15 : cover (initial 15) (origins 15) = true := by decide +kernel

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open ToroidalSide99Strong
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem first99 : cover (initial 99) (origins 99) = true := by decide +kernel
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

private theorem byFirst_38_51 (b : ℕ) (low : 38 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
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
  · exact first50

private theorem byFirst_26_51 (b : ℕ) (low : 26 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 38
  · exact byFirst_26_38 b low bound
  · exact byFirst_38_51 b (by omega) high

private theorem byFirst_2_51 (b : ℕ) (low : 2 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 26
  · exact byFirst_2_26 b low bound
  · exact byFirst_26_51 b (by omega) high

private theorem byFirst_51_63 (b : ℕ) (low : 51 ≤ b) (high : b < 63) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first62

private theorem byFirst_63_75 (b : ℕ) (low : 63 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first74

private theorem byFirst_51_75 (b : ℕ) (low : 51 ≤ b) (high : b < 75) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 63
  · exact byFirst_51_63 b low bound
  · exact byFirst_63_75 b (by omega) high

private theorem byFirst_75_87 (b : ℕ) (low : 75 ≤ b) (high : b < 87) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first86

private theorem byFirst_87_100 (b : ℕ) (low : 87 ≤ b) (high : b < 100) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first99

private theorem byFirst_75_100 (b : ℕ) (low : 75 ≤ b) (high : b < 100) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 87
  · exact byFirst_75_87 b low bound
  · exact byFirst_87_100 b (by omega) high

private theorem byFirst_51_100 (b : ℕ) (low : 51 ≤ b) (high : b < 100) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 75
  · exact byFirst_51_75 b low bound
  · exact byFirst_75_100 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 100) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 51
  · exact byFirst_2_51 b low bound
  · exact byFirst_51_100 b (by omega) high

private theorem launch (s : List ℕ) (mem : s∈profiles) : ∃id,rootOK s id=true := by
  unfold profiles at mem
  rw [enum, if_neg (by decide)] at mem
  obtain ⟨b,hb,here⟩ := List.mem_flatMap.mp mem
  obtain ⟨less,ok⟩ := List.mem_filter.mp hb
  have lo : 2 ≤ b := (of_decide_eq_true ok).1
  exact cover_mem (initial b) (origins b) (byFirst b lo (List.mem_range.mp less)) s here

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [99,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  unfold rootOK at h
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
  · have eq : a = 99 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=99 ∧
      b*a/99 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide99Irreducible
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
namespace ToroidalSide99Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 99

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

end ToroidalSide99Strong
end

section
namespace ToroidalSide99Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 99 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [99,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[99,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [99,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide99Strong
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
namespace ToroidalSide99Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide99Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→99 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 99 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [99,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=99)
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
  change c.sum=99 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 99 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=99)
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

end ToroidalSide99Irreducible
end

section
namespace ToroidalSide99Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide99Strong
theorem shape99 (A : K→Finset K) (mass : (∑i,(A i).card)=99)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide99Irreducible
end
end ToroidalR8Vertical99

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical99.ToroidalSide99Irreducible.shape99
