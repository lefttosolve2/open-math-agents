import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 104 by 104 board to meet the bounds for rows of size two to four.
Start with the two largest columns and bound their overlap using their total size.
A single price can cover an interval of possible numbers of pairs.
The table checks all later moves. The last three columns may hit triple rows.
All offsets satisfying the chosen cost bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical104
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
namespace ToroidalSide104Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (104*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 104+15 ∧ 3*(3*t+4*q) ≤ 104+8 ∧ 3*p+5*t+7*q ≤ 104+1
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

end ToroidalSide104Strong
end

section
namespace ToroidalSide104Irreducible
open ToroidalSide104Strong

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
  let y:=104-r-2*p-3*t-4*q
  [104-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=104-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 104 ∧ (q=0 ∨ bound < 104*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 104*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 104*(b*first+c*g+d*k))))

/-- Check all pair counts in [lo, hi] at once with a common price vector. -/
def spanMove (r a lo hi t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let yL:=104-r-2*lo-3*t-4*q
  let yH:=104-r-2*hi-3*t-4*q
  let (b,c,d,u):=prices
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  decide (r+2*hi+3*t+4*q ≤ 104 ∧ 2*a ≤ 104 ∧ (q=0 ∨ M < 104*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (M < 104*(d*k)) ||
      (List.range (min hi (a-k)+1)).all (fun g =>
        let W:=width nextCap (t-k+g) (q+k)
        decide (M < 104*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
          HH+104*(b*(hi-g)) < 104*(b*W+c*g+d*k))))

private theorem span_diff (a b c e f x z y w : ℕ)
    (le : x ≤ z) (diff : y = w + 2*(z-x)) :
    a*(b*y+c*x+e+f) + a*c*(z-x) = a*(b*w+c*z+e+f) + 2*a*b*(z-x) := by
  calc
    _ = a*(b*w+c*(x+(z-x))+e+f) + 2*a*b*(z-x) := by rw [diff]; ring
    _ = _ := by rw [show x+(z-x) = z by omega]

private theorem span_adjust (g p hi b W e f H HH : ℕ) (gp : g ≤ p) (ph : p ≤ hi)
    (inc : H ≤ HH+104*(b*(hi-p)))
    (less : HH+104*(b*(hi-g)) < 104*(b*W+e+f)) :
    H < 104*(b*(W-(p-g))+e+f) := by
  rw [show hi-g = (hi-p)+(p-g) by omega, Nat.mul_add b] at less
  have w := Nat.mul_le_mul_left b (show W ≤ (W-(p-g))+(p-g) by omega)
  rw [Nat.mul_add] at w
  omega

theorem span_ok (r a lo hi p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ)
    (low : lo ≤ p) (high : p ≤ hi)
    (ok : spanMove r a lo hi t q prices nextCap = true) :
    smallMove r a p t q prices nextCap = true := by
  obtain ⟨b,c,d,u⟩ := prices
  let yL:=104-r-2*lo-3*t-4*q
  let y:=104-r-2*p-3*t-4*q
  let yH:=104-r-2*hi-3*t-4*q
  let HL:=a*(b*yL+c*lo+d*t+u*q)
  let H:=a*(b*y+c*p+d*t+u*q)
  let HH:=a*(b*yH+c*hi+d*t+u*q)
  let M:=max HL HH
  obtain ⟨top,rows⟩ := Bool.and_eq_true_iff.mp ok
  have input : r+2*hi+3*t+4*q ≤ 104 ∧ 2*a ≤ 104 ∧ (q=0 ∨ M < 104*u) :=
    of_decide_eq_true top
  have dl := span_diff a b c (d*t) (u*q) lo p yL y low (by dsimp [yL,y]; omega)
  have dh := span_diff a b c (d*t) (u*q) p hi y yH high (by dsimp [y,yH]; omega)
  have upper : H ≤ M := by
    by_cases slope : a*c ≤ 2*a*b
    · have cmp := Nat.mul_le_mul_right (p-lo) slope
      exact le_trans (show H ≤ HL by omega) (le_max_left _ _)
    · have cmp := Nat.mul_le_mul_right (hi-p) (show 2*a*b ≤ a*c by omega)
      exact le_trans (show H ≤ HH by omega) (le_max_right _ _)
  have inc : H ≤ HH+104*(b*(hi-p)) := by
    have cmp := Nat.mul_le_mul_right (b*(hi-p)) input.2.1
    rw [← Nat.mul_assoc (2*a) b (hi-p)] at cmp
    omega
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, List.all_eq_true.mpr ?_⟩
  · change r+2*p+3*t+4*q ≤ 104 ∧ (q=0 ∨ H < 104*u)
    omega
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp rows k hk) with skip|all
  · have lt : M < 104*(d*k) := of_decide_eq_true skip
    exact Or.inl (decide_eq_true (lt_of_le_of_lt upper lt))
  refine Or.inr (List.all_eq_true.mpr ?_)
  intro g hg
  have bound := List.mem_range.mp hg
  have ig : g ∈ List.range (min hi (a-k)+1) := List.mem_range.mpr (by omega)
  let W:=width nextCap (t-k+g) (q+k)
  have cert : M < 104*(c*g+d*k) ∨ min (a-k-g) yL < W-(hi-g) ∨
      HH+104*(b*(hi-g)) < 104*(b*W+c*g+d*k) :=
    of_decide_eq_true (List.all_eq_true.mp all g ig)
  apply decide_eq_true
  change min (a-k-g) y < W-(p-g) ∨ H < 104*(b*(W-(p-g))+c*g+d*k)
  rcases cert with skip|fits|adj
  · right; omega
  · have yy : y ≤ yL := by dsimp [y,yL]; omega
    left; omega
  · exact Or.inr (span_adjust g p hi b W (c*g) (d*k) H HH (by omega) high inc adj)

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((104*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(104*(e:ℤ)-a*x)+(b:ℤ)*(104*f-a*y)+(c:ℤ)*(104*g-a*p)+(d:ℤ)*(104*k-a*t)+(u:ℤ)*(104*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=104-(a+rest.sum)-2*p-3*t-4*q
  let x:=104-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 104 ∧ (q=0 ∨ bound < 104*u) := of_decide_eq_true ok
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
  have sc : 104*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((104*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 104*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 104*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [104-a,a,0,0,0]) : Wins (a::rest) [104,0,0,0,0] := by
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
  change Wins rest [104-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=104)
    (later : ∀ f : ℕ, f ≤ b*a/104 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [104,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 104-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 104*f ≤ b*a := by
    change score 4 b [104-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((104*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [104-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [104-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [104] [104,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,104,0,0,0] = true)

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
end ToroidalSide104Irreducible

end

section
namespace ToroidalSide104Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,3,0),(1,1,2,0),(1,2,1,0),(1,1,9,0),(1,1,8,0),(1,2,2,0),(1,1,10,0),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,1,1,10),(1,1,1,14),(1,1,11,0),(1,1,1,5),(1,1,1,9),(1,1,1,6),(1,1,1,17),(1,1,1,8),(1,1,1,15),(1,1,1,7),(1,1,1,16),(1,2,10,0),(1,1,1,18),(1,2,1,15),(1,2,9,0),(1,2,1,13),(1,2,8,0),(1,2,7,0),(1,1,1,19),(1,1,7,0),(1,2,1,14),(1,1,1,4),(1,2,2,13),(1,2,2,12),(1,2,1,16),(1,2,2,14),(1,1,12,0),(1,2,2,11),(1,2,6,0),(1,3,2,0),(1,1,2,11),(1,2,1,12),(1,1,2,12),(1,1,2,13),(1,2,11,0),(1,2,2,10),(1,3,7,0),(1,1,2,10),(1,2,2,15),(1,1,1,20),(1,3,0,0),(1,2,1,11),(1,2,1,10),(1,1,1,21),(1,1,1,22),(1,1,2,17),(1,2,1,17),(1,1,2,14),(1,2,3,11),(1,1,1,23),(1,2,1,9),(1,2,2,9),(1,2,3,12),(1,2,1,7),(1,2,3,13),(1,2,3,16),(1,1,1,24),(1,1,1,26),(1,2,1,8),(1,2,1,18),(1,1,6,0),(1,2,2,16),(1,1,1,27),(1,1,0,10),(1,2,3,15),(1,1,2,9),(1,2,1,5),(1,2,1,6),(1,2,3,14),(1,1,1,25),(1,2,3,17),(1,3,2,13),(1,3,2,14),(1,1,1,30),(2,3,20,0),(1,2,3,10),(1,2,3,20),(1,1,13,0),(1,1,2,8),(1,1,1,35),(1,1,1,28),(1,2,2,8),(1,2,3,18),(1,1,1,29),(1,1,1,31),(1,3,2,12),(2,3,16,0),(1,1,2,16),(1,2,2,6),(1,1,1,36),(1,1,1,37),(1,3,2,11),(1,1,1,32),(1,3,2,15),(1,1,0,9),(1,1,2,15),(1,1,5,0),(2,3,18,0),(1,2,1,19),(1,3,2,20),(1,3,2,18),(1,1,1,45),(1,3,2,24),(1,3,2,5),(1,2,2,5),(1,3,2,25),(1,1,1,33),(1,2,1,20),(1,3,3,11),(1,1,2,18),(1,2,12,0),(1,3,2,17),(1,2,5,0),(2,3,22,0),(1,3,2,22),(104,208,572,0),(1,3,2,21),(1,3,2,23),(1,1,1,43),(1,1,1,56),(1,1,1,57),(1,1,1,38),(1,2,1,4),(1,3,2,8),(1,3,2,10),(611,816,1848,0),(1,1,2,19),(1,1,0,8),(1,3,8,0),(40,48,112,0),(178,103,687,0),(2,3,14,0),(26,41,87,0),(63,92,184,0),(1,3,3,0),(1,3,2,16),(94,92,314,0),(865,1114,3945,0),(230,272,920,0),(416,416,1872,0),(1,3,2,19),(1,1,1,66),(1,1,1,67),(1,1,1,68),(1936,1936,7744,24993),(86,1,478,0),(1,1,1,42),(1,1,1,44),(1,1,1,58),(1,1,1,59),(1,1,1,39),(1,1,1,46),(4,30,19,0),(98,738,369,0),(1683,21978,23661,20296),(16638,105468,35156,88831),(3204,22784,12193,19581),(3276,31416,31416,28141),(1,1,0,4),(1,3,2,6),(1501,14457,7821,11456),(1,2,3,6),(1,3,3,6),(7252,53132,26566,45881),(5589,12213,42228,31051),(6762,24081,44781,41401),(1518,12903,14421,11386),(133,152,1,0),(10,164,82,0),(12348,73304,36652,97609),(98,19796,19796,19699),(10120,6256,92,34777),(24564,17664,8004,88597),(30728,21896,21896,109849),(20792,15548,12512,75073),(4692,22080,10488,34777),(184,8372,3404,7453),(13416,9116,8084,50053),(16770,66650,25198,111457),(602,16598,8600,15997),(4960,3360,80,19681),(7680,56960,28480,77761),(320,15440,15440,15121),(1,1,0,5),(1,3,3,8),(1332,7770,4958,12877),(592,11840,4514,11767),(4692,5168,68,24685),(1360,7480,8500,14281),(2176,14212,14212,24073),(476,11152,5984,11017),(1116,3844,10974,9859),(806,6200,11594,10789),(620,11098,11408,10789),(515,549,569,0),(645,800,292,0),(26918,31820,86,349849),(34486,39216,86,448921),(14792,18490,86,200467),(73960,96148,73960,982981),(69402,91418,56846,933445),(57362,81012,71552,778645),(60028,88236,31390,812701),(45408,73444,41882,623071),(24252,54008,25542,344431),(75336,197026,80582,1064251),(354,376,1520,0),(651,750,2835,0),(1115,1073,5575,0),(1795,1649,6511,0),(812,548,2586,0),(50,90,448,0),(119,55,405,0),(79475,93925,85,1099816),(5780,7225,85,82366),(86700,115600,85,1272621),(61030,81940,112370,881791),(167875,248200,213775,2495176),(103360,156060,119340,1511641),(49725,86530,49725,738056),(147730,354110,117725,2191556),(416,372,1796,0),(169,221,1,0),(1416,975,882,0),(779,523,523,0),(1210,965,785,0),(433,287,296,0),(2742,2137,1828,0),(1548,1670,1080,0),(826,1339,728,0),(504,1840,736,0),(4,248,123,0),(56454,37636,97,221355),(25511,17169,17557,99814),(51992,38218,38218,207775),(57230,72168,67900,278391),(4559,11349,4365,26482),(10088,78182,55484,123579),(291,27451,27742,27161),(24660,109350,36450,194041),(3510,111240,37080,107731),(13280,8964,7719,59844),(35524,26809,17430,165005),(103418,117777,84328,544979),(68890,103335,82668,400891),(1,2,2,7),(60756,132053,78933,393919),(27722,147823,63744,257384),(996,66068,32785,65073),(34656,23104,76,169177),(43776,56316,35492,256957),(15580,25612,26524,102145),(4256,37088,28880,61713),(76,9196,9500,9045),(21528,22563,69,132826),(4692,6141,1380,30430),(1,3,3,9),(11661,82386,54924,153112),(1587,44574,15387,42988),(11780,41912,65224,124559),(1674,17670,15438,28645),(1612,51956,25978,50345),(2420,10340,35255,30416),(2200,22275,43450,42351),(165,11330,11275,11166),(2632,2904,2450,0),(649,752,783,0),(380,492,462,0),(495,683,638,0),(1424,3254,1958,0),(786,3144,1078,0),(236,1,556,0),(28391,38181,32307,308386),(15308,17711,6586,157531),(97455,129228,47170,1013266),(41563,80812,47615,477931),(107690,244216,133055,1257571),(22496,34040,74,308581),(4218,5698,74,56611),(8954,13764,12210,122101),(21904,38332,21904,299701),(8288,1184,20128,115441),(1,2,2,18),(3124,15620,40612,93721),(616,616,13156,21151),(1524,1583,5260,0),(1046,1146,3488,0),(1172,1561,3859,0),(123,180,464,0),(159,189,613,0),(71,92,244,0),(227,299,798,0),(405,672,544,0),(166,408,249,0),(39,155,77,0),(7920,8096,88,88353),(5808,7040,3520,65473),(5720,8712,9680,71281),(5368,6776,4136,60721),(15136,20856,15136,178641),(26928,50864,28072,324721),(9856,22176,14520,124257),(4104,6192,72,61201),(936,1728,72,14833),(1944,72,5184,30673),(120,480,40,3601),(240,240,3880,7217),(105,110,449,0),(60,79,298,0),(89,88,373,0),(80,64,282,0),(1982,1562,6774,0),(1738,1240,5886,0),(460,448,1584,0),(1846,3306,2004,0),(929,3880,1627,0),(54201,67338,87,668509),(71427,85521,87,881485),(112665,143376,81780,1382866),(83085,111795,62466,1048612),(68121,98397,68121,862258),(53331,76821,53331,680341),(18900,31570,70,315351),(1,2,1,22),(1,2,3,22),(5830,5830,23108,130697),(1857,1719,6058,0),(1001,1402,3054,0),(918,584,2910,0),(645,481,2260,0),(1843,1701,6289,0),(1237,936,4314,0),(1232,704,4740,0),(64,140,277,0),(171,198,613,0),(302,348,404,0),(1864,4720,3029,0),(875,3032,1516,0),(40678,51772,86,539479),(29842,36206,86,394741),(33110,46354,24252,445825),(40850,58910,6536,554959),(11180,18318,12040,156349),(25456,59856,29928,362233),(39032,51952,71332,660961),(3550,8550,14750,89623),(865,561,3340,0),(691,623,2565,0),(879,565,3818,0),(51850,72845,85,754206),(68170,94945,85,998071),(59330,88995,38590,864026),(123505,176800,78965,1789421),(85510,129795,111860,1248396),(101,62,62,0),(201,154,114,0),(57,90,45,0),(41,164,81,0),(1,67,34,0),(1728,1152,96,7873),(10080,6912,6336,45697),(21408,15360,13728,98881),(24288,17088,16416,110209),(8928,7296,6240,42337),(25536,31104,24768,138913),(1728,2880,1728,10273),(960,11136,5568,15745),(96,96,5760,5753),(6160,4048,4048,29921),(8184,9680,8184,47697),(12144,15840,11968,73745),(2024,3520,2464,13553),(8008,21736,11440,61777),(2728,17952,5984,30449),(264,15312,5104,15049),(1760,1440,2720,10161),(1120,960,1280,6561),(10800,11680,9680,67041),(8640,11680,7280,56721),(1,3,2,9),(2880,22800,9120,38161),(80,5600,2800,5441),(6480,8856,5832,47737),(5760,10152,5472,45289),(3456,16128,12096,40897),(576,9504,5904,14401),(72,4752,4752,4681),(704,4544,4544,11521),(64,960,640,1665),(256,11328,3776,11073),(168,1176,1848,3193),(224,3528,3528,6609),(56,3416,1736,3361),(336,1200,48,4689),(48,624,1872,1537),(48,1344,2688,2641),(48,2928,2928,2881),(210,166,222,0),(160,188,209,0),(54,64,84,0),(148,204,216,0),(84,137,139,0),(93,171,159,0),(23,59,42,0),(48,192,64,0),(3822,5369,5096,35855),(6552,9009,11466,62245),(3094,7007,4823,32033),(4550,12467,9100,49687),(5460,17017,8190,54874),(468,624,78,5071),(4680,5616,78,49765),(3666,4368,7332,38299),(1872,2886,4134,21295),(2964,3978,4446,31669),(4992,6708,4914,53041),(3276,5616,5460,37363),(2808,2808,5148,30811),(104,208,676,1834),(104,52,572,1795),(58,58,171,0),(108,124,284,0),(1053,1197,2405,0),(149,223,467,0),(684,840,1971,0),(312,468,936,0),(550,618,1475,0),(566,638,1782,0),(170,211,360,0),(208,255,645,0),(187,253,534,0),(59,87,175,0),(647,667,846,0),(435,595,609,0),(197,276,284,0),(545,948,921,0),(154,655,331,0),(38430,42030,45360,357841),(28260,30510,42390,269011),(58860,88290,98100,618031),(16740,30420,25830,182701),(27450,72720,50310,322561),(14440,17328,76,167049),(28880,37544,76,345269),(16112,24776,45752,202693),(16340,27436,28044,205353),(10032,18924,16720,127681),(25992,56316,43320,333565),(5016,11704,10868,64373),(1632,1632,11568,31935),(240,480,2640,5741),(130,164,390,0),(269,616,915,0),(103,130,309,0),(675,902,2025,0),(1492,1495,3884,0),(632,800,2016,0),(52,65,156,0),(101,146,368,0),(91,114,262,0),(1411,1496,1652,0),(2176,2404,2009,0),(1286,1527,1529,0),(1878,2653,2767,0),(287,693,490,0),(624,2496,832,0),(90424,102706,61766,918481),(31506,42631,32752,336421),(147918,238609,202831,1660741),(73959,174796,136170,923821),(22496,29452,74,291931),(14504,23828,74,202021),(8954,13764,21164,122101),(78736,137788,112258,1078921),(33892,67784,56388,473971),(14282,28490,33374,199801),(2537,5605,17346,47791),(2552,2552,26972,61396),(909,978,2518,0),(656,786,2322,0),(366,456,1098,0),(174,270,714,0),(151,180,487,0),(86,168,325,0),(192,240,227,0),(123,165,169,0),(481,754,767,0),(148,365,261,0),(35,115,70,0),(5808,6864,3520,64769),(7128,9856,9768,85185),(10296,14872,19976,124785),(8712,16192,11616,110001),(10736,19448,18392,134993),(8976,19800,14520,115105),(2808,4320,72,41761),(2592,3888,72,38593),(3528,5688,6624,51985),(56,224,896,1457),(616,2072,3360,13553),(112,112,1680,3297),(80,160,1360,2497),(31,42,124,0),(52,65,221,0),(21,28,86,0),(2401,2113,8592,0),(1308,1297,5769,0),(548,372,1812,0),(2442,3614,3004,0),(3442,5332,4160,0),(61074,65772,87,718795),(14181,20532,87,184876),(49242,64293,74385,613786),(102312,145203,74298,1303000),(48111,72384,121887,640408),(56898,105705,92220,772039),(73080,104580,151830,1156681),(1007,4187,16748,28833),(4028,11130,31429,100947),(684,36,16020,26946),(385,916,2541,0),(901,1350,3313,0),(91,169,637,0),(748,812,2908,0),(898,775,3205,0),(26144,34744,86,349849),(30358,36550,86,399385),(50912,69660,24338,674155),(40592,58652,6536,547993),(7912,15050,10750,115327),(1600,1600,15300,40069),(352,366,1208,0),(331,302,1353,0),(20570,26775,85,290701),(79475,115600,85,1170876),(15215,24310,19890,226101),(738,886,3243,0),(576,769,2415,0),(1419,977,822,0),(2112,1417,1410,0),(538,343,358,0),(2816,3025,1958,0),(214,500,249,0),(220,1546,694,0),(10,1010,509,0),(14155,11020,95,77806),(144970,201685,170525,949051),(39235,145920,48640,336871),(13110,196840,98420,282151),(14448,9976,86,82045),(28208,19522,10062,160219),(44376,51772,29584,294895),(57620,77228,27606,400159),(51772,82904,39732,378487),(4988,10664,7826,41797),(8342,39560,19780,93655),(6536,41108,14792,78949),(602,31390,11266,30187),(5929,4312,77,38116),(19943,17094,16555,135136),(154154,177870,83006,1147609),(68222,73612,34265,504505),(50589,70686,19250,390853),(16247,83468,43582,201664),(19404,170555,68222,304228),(770,79387,39886,79003),(27744,29104,68,230725),(35564,45152,38624,307837),(1,3,3,12),(4692,39916,24820,84457),(8160,143344,71672,206857),(340,68,35564,35560),(8614,26609,4307,106291),(767,6431,7198,16993),(2360,30385,20060,58411),(118,10207,3835,10090),(5950,23000,5950,91882),(2000,19700,27550,53101),(350,10850,10850,18901),(500,52700,26350,52201),(3772,18860,41,75349),(287,3977,11644,11071),(410,20869,41533,41329),(205,22345,22345,22141),(624,572,936,0),(780,858,1352,0),(165,212,268,0),(175,446,412,0),(53,183,73,0),(104,1,182,0),(29624,33856,40204,236257),(14076,16008,28704,117577),(11200,14400,80,106801),(800,1440,80,8641),(16400,22400,17600,157921),(13120,18160,26240,129121),(2960,6400,5920,31441),(2560,80,4480,25441),(3468,4624,68,38965),(5032,6800,13872,59161),(161,207,414,0),(44,66,132,0),(146,192,404,0),(164,230,453,0),(58,95,163,0),(45,60,117,0),(208,260,520,0),(487,736,1342,0),(624,884,1716,0),(940,1200,2320,0),(144,187,379,0),(60,90,175,0),(56,48,72,0),(68,92,134,0),(191,277,293,0),(80,128,140,0),(39,69,73,0),(22,94,54,0),(4550,5278,6552,39859),(4459,5096,9555,39859),(13559,17108,20930,124034),(1365,3276,2912,14743),(9373,17836,14833,88999),(3276,4212,78,34555),(624,1092,78,7333),(4914,6708,5694,52339),(5616,7098,3744,58813),(3822,5304,7644,41575),(468,702,1170,5305),(975,1365,2795,12806),(1625,2275,2600,20866),(73,104,198,0),(312,352,780,0),(248,321,802,0),(94,137,307,0),(291,430,873,0),(156,260,520,0),(156,312,520,0),(832,1040,2288,0),(479,618,1406,0),(36,48,103,0),(220,316,666,0),(685,685,982,0),(592,764,1036,0),(1301,1938,1942,0),(185,285,354,0),(312,884,780,0),(60,240,86,0),(38250,46620,66960,371701),(54360,68040,80370,530461),(79560,96210,94590,771121),(58860,75060,99450,582751),(46710,60120,90990,474391),(11704,15808,76,137789),(28880,37544,76,339949),(28500,39444,32224,334629),(43092,61484,39292,512849),(15732,25460,41496,199501),(17328,76,37544,217057),(221,287,663,0),(568,762,1740,0),(294,562,969,0),(491,616,1510,0),(478,582,1577,0),(688,859,2014,0),(740,858,2678,0),(852,873,2624,0),(26,33,93,0),(140,151,434,0),(95,183,321,0),(147,197,533,0),(144,180,450,0),(1942,2540,1802,0),(2297,3150,3676,0),(1602,2247,2379,0),(430,940,804,0),(92115,118370,120239,971881),(89178,123443,51620,949186),(84728,116501,146672,923821),(131364,184497,172927,1425781),(22496,30340,74,289711),(3848,6512,74,53281),(18204,26418,20202,236431),(32708,50690,20572,431791),(12136,21682,26048,168721),(767,2596,59,15151),(6844,11033,28733,117706),(1,2,2,17),(826,59,3540,15091),(1422,1786,4118,0),(228,252,656,0),(610,739,1947,0),(765,808,2788,0),(87,102,274,0),(92,121,309,0),(151,207,548,0),(950,1170,3262,0),(11616,15224,11440,133761),(8536,15928,16720,109473),(4032,6192,72,59041),(1224,2088,1656,18145),(8496,11592,19800,123121),(4680,6408,7128,65953),(56,392,56,1553),(560,560,3136,10657),(1,3,3,20),(1180,1392,3916,0),(128,128,452,0),(52722,65859,87,646324),(72906,87000,87,893317),(102312,146682,81693,1288210),(43190,56350,46410,655691),(1113,8374,53,33423),(424,1166,3604,9929),(2065,2343,7343,0),(1458,1278,5520,0),(506,572,1958,0),(190,164,701,0),(1144,1896,1888,0),(40678,48074,86,517033),(40678,51772,86,534835),(33970,42742,86,450469),(50912,70434,28208,666415),(26058,41538,20984,349849),(32680,57190,54610,456661),(28294,58480,50568,406351),(16184,20808,68,268057),(11832,12648,68,192781),(14892,21420,14348,248473),(4760,6664,9792,80785),(10200,13600,20128,172585),(700,5700,50,22573),(800,800,6250,19819),(284,449,1827,0),(669,635,2042,0),(68170,86105,85,939931),(50235,71230,85,723521),(64940,87040,85,930241),(94860,140080,32640,1337221),(94520,153595,70890,1346911),(173400,325125,289000,2596921),(13600,85,28900,200261),(11484,14652,66,205657),(22176,24948,66,395011),(35442,47256,46530,635779),(1739,14288,47,58103),(1560,1976,7228,0),(605,951,2643,0),(322,230,230,0),(363,271,213,0),(747,501,474,0),(969,720,646,0),(1442,1089,917,0),(1725,1751,1254,0),(272,440,259,0),(127,222,127,0),(360,1227,439,0),(116,733,374,0),(2,276,138,0),(4982,3666,94,29611),(98794,68432,64578,569641),(115902,144102,80088,789601),(97196,127276,52922,671161),(47846,79242,55460,368011),(59126,155852,77926,525461),(22560,123046,59314,266021),(7708,111672,55836,159801),(5796,4200,84,38221),(31752,24696,14112,213781),(58212,62496,39564,432181),(137592,165816,74088,1066381),(18144,24696,12348,143641),(109704,159264,51744,883681),(10500,18732,9660,90721),(26544,65856,43848,262921),(11508,62328,31164,152461),(5124,42084,14028,73921),(588,32004,10668,30241),(21904,24642,21904,190181),(23458,27084,3552,205351),(16650,21534,11766,148741),(25752,36852,10212,237541),(44400,70300,33596,416621),(6142,22348,22792,83251),(2146,12654,8880,33671),(1924,17168,8140,32561),(74,13616,6734,13321),(2176,10048,10048,35841),(10048,73472,55104,192001),(1664,37376,18688,54401),(864,2754,864,13611),(1566,6804,1566,27101),(1674,18144,18144,49411),(2538,46494,30996,90451),(594,47304,15768,46711),(264,1144,44,5601),(1892,11044,1892,44091),(924,12408,18612,36301),(396,13156,12892,25521),(88,12628,6292,12541),(476,4284,34,17081),(374,9588,28764,28391),(34,2788,5508,5441),(68,34,9724,9721),(1061,867,1449,0),(1754,2098,3147,0),(1244,1434,2114,0),(740,1184,1690,0),(115878,125364,210924,849091),(134106,184884,218922,1061875),(48825,65100,113274,386695),(70680,106020,150381,580042),(1,3,3,10),(51894,93,60543,383626),(47068,60516,82,401391),(36244,39196,82,297661),(58220,74292,96432,496101),(51004,71012,127510,456413),(37146,60598,98236,349977),(22386,33538,44772,201147),(40344,82,60516,349075),(20164,25205,71,196032),(37630,39973,71,359261),(7597,9514,17821,75758),(360,180,60,3928),(1,1,0,11),(479,730,1346,0),(2,3,24,0),(1,1,14,0),(130,156,364,0),(70,111,212,0),(106,162,362,0),(196,308,560,0),(59,75,151,0),(253,423,604,0),(487,684,1342,0),(270,394,810,0),(682,1082,2046,0),(307,424,870,0),(91,117,247,0),(132,194,381,0),(292,332,586,0),(120,133,226,0),(155,203,261,0),(91,180,209,0),(26128,32016,32200,214177),(12696,19044,29624,115093),(9200,18860,22080,89701),(11200,14400,80,106321),(1760,3360,80,19201),(14800,19200,23600,140881),(8720,12320,22080,87121),(8560,12560,23760,87601),(6400,9600,12800,63841),(2040,2856,68,23257),(4488,5508,14892,51409),(72,78,184,0),(38,47,105,0),(104,130,338,0),(176,244,538,0),(194,306,560,0),(90,148,278,0),(59,76,158,0),(312,364,884,0),(381,589,1473,0),(675,1058,2025,0),(104,208,364,0),(966,1097,2067,0),(750,1045,2582,0),(76,83,186,0),(214,304,622,0),(120,105,154,0),(73,81,134,0),(80,93,160,0),(65,111,113,0),(75,150,164,0),(8918,10192,10192,77169),(5460,7371,5642,50415),(10556,12922,16380,95369),(1274,2093,3094,12923),(3185,6734,7280,33398),(2340,2808,78,24103),(1092,2028,78,12949),(4836,5772,4836,50077),(5304,7332,11154,58033),(910,1040,65,11311),(19,28,68,0),(68,84,204,0),(17,27,58,0),(16,32,56,0),(282,403,945,0),(537,669,1732,0),(866,1254,2631,0),(162,246,494,0),(388,536,1210,0),(187,234,586,0),(763,990,2815,0),(782,1092,2593,0),(832,843,2508,0),(80,106,262,0),(30,34,90,0),(217,266,644,0),(122,165,377,0),(153,202,498,0),(1486,1624,2214,0),(253,330,506,0),(299,479,569,0),(23580,31320,90,236881),(38700,47880,44820,372961),(33660,47790,34920,342091),(40770,51840,56700,396901),(36720,51480,48240,370441),(24300,36450,56700,257041),(17100,42390,40500,198451),(20216,25992,76,233549),(6004,9196,76,73417),(22800,30400,40888,266533),(10944,18392,45144,140981),(10944,18924,31920,140449),(2728,3968,11222,41231),(114,147,342,0),(1441,1811,4201,0),(758,971,2800,0),(498,711,1785,0),(669,540,2296,0),(89,111,290,0),(80,107,265,0),(195,273,676,0),(104,114,345,0),(1568,1424,5696,0),(702,1290,2536,0),(1610,2115,2300,0),(1778,2407,3360,0),(837,1209,1364,0),(693,1328,1530,0),(113475,143824,110538,1185481),(174262,221788,253472,1834291),(50908,61677,52866,528661),(131364,187167,270293,1457821),(21608,29452,74,277501),(20720,33152,74,279721),(18204,31154,41514,249751),(77552,97088,171458,1008991),(1711,5782,12213,32746),(3422,3422,12272,58441),(475,506,1497,0),(1069,1333,3695,0),(379,500,1310,0),(452,636,1472,0),(82,1,342,0),(1466,1806,5652,0),(1093,1596,3602,0),(873,839,3349,0),(391,397,1245,0),(95,153,161,0),(6952,10384,11000,83425),(20064,26928,26400,231265),(792,1224,72,11521),(6048,7848,9144,84529),(3384,4536,9216,49249),(840,560,4256,15697),(280,280,1120,5281),(56,56,336,1153),(214,173,722,0),(146,189,511,0),(41,50,154,0),(1365,1189,4527,0),(897,1275,3051,0),(776,839,2648,0),(172,100,580,0),(50373,55419,87,585685),(83259,105966,87,1021990),(139026,179829,128325,1677187),(136242,196794,204363,1700851),(137286,231681,303195,1819171),(27666,55332,64293,372709),(34300,44100,70,521221),(45430,58940,71960,691391),(26250,38150,66500,416501),(18550,26460,36540,289171),(212,1908,2279,5424),(1443,1198,5037,0),(302,278,1115,0),(146,147,518,0),(181,130,690,0),(773,723,2792,0),(363,470,289,0),(974,1307,1380,0),(35260,42914,86,450469),(18662,24424,86,246133),(38528,50912,22016,495361),(12642,21070,18060,173377),(59856,106726,128656,848305),(8092,10404,68,133417),(2448,2584,68,39781),(12580,16796,20876,208693),(7072,8908,17816,119953),(4012,6052,7956,67933),(195,502,890,0),(182,95,763,0),(1248,1456,5096,0),(633,303,2587,0),(936,624,624,0),(1802,1235,1134,0),(2631,1773,1754,0),(1300,988,884,0),(3807,4216,2746,0),(3082,4605,3082,0),(863,3137,1218,0),(154,1565,593,0),(10,1330,665,0),(64542,40548,93,407155),(77841,51894,51894,491041),(166470,113739,105462,1062898),(224037,171306,140523,1482328),(268119,311364,224874,2027587),(264771,333126,190278,2058277),(170469,247287,111042,1344223),(225525,344937,151962,1826056),(21762,113925,58776,272119),(15066,225990,112995,331453),(29520,23616,82,227305),(42886,38458,11890,340055),(90446,99302,90446,774819),(25912,37474,33538,248953),(23780,30750,24026,213775),(209838,286508,132512,1906829),(147436,247640,85198,1400807),(113488,230994,67732,1117579),(21402,130544,65272,327427),(19598,178350,59450,317505),(984,47314,16646,46003),(15549,17608,71,155420),(4118,4828,71,42175),(6106,8023,4118,64043),(48209,75118,37559,525614),(5396,28755,31098,101531),(12709,88466,47996,227272),(13632,152792,63474,273351),(710,90951,45653,90597),(13500,50220,20520,217900),(420,6300,12420,21121),(14400,123000,87960,330661),(5760,144720,72360,215161),(7938,26460,49,158599),(1323,5978,6615,29756),(1764,9751,2646,38897),(588,8477,8869,24256),(3626,91826,60613,180027),(637,48608,16415,47972),(3458,21356,38,106690),(2850,22192,2850,88694),(1976,47196,70794,139613),(190,14174,14174,27589),(76,12084,6042,11705),(1134,15768,27,63031),(54,8424,25353,25246),(135,135,17253,17249),(135,27,17550,17546),(438,676,1091,0),(1537,2084,3621,0),(520,832,1300,0),(1,1,2,7),(48825,65100,111414,380557),(143406,206460,307644,1155991),(46314,82584,136989,413293),(12090,20925,35154,107416),(22468,31816,82,196637),(33620,47068,87412,296759),(12956,19434,25748,116359),(61202,64539,145763,595123),(180,60,60,1959),(557,829,1658,0),(350,525,1047,0),(30420,42588,242347,0),(156,204,324,0),(117,143,299,0),(160,225,501,0),(104,156,312,0),(61,104,181,0),(91,131,233,0),(57,82,164,0),(291,388,768,0),(605,762,1815,0),(276,456,840,0),(602,775,1477,0),(360,490,1052,0),(34,40,96,0),(207,275,592,0),(334,417,721,0),(144,192,331,0),(187,271,389,0),(121,205,275,0),(147,292,362,0),(30,59,73,0),(18860,23000,28980,153181),(11684,14812,26036,98257),(17112,27600,40664,157321),(11132,16560,31740,103501),(9200,14996,21712,85009),(2852,3864,4876,24565),(2024,3864,2484,16561),(9600,12800,80,91681),(8000,11200,20800,78481),(10960,14800,18560,106081),(4160,80,7200,40801),(46,62,152,0),(46,62,137,0),(16,23,50,0),(228,302,755,0),(488,706,1484,0),(473,785,1721,0),(570,886,1658,0),(587,755,1700,0),(444,584,1316,0),(139,232,492,0),(128,159,352,0),(273,429,910,0),(66,75,137,0),(85,122,199,0),(124,186,282,0),(36,68,96,0),(53,106,119,0),(41,82,83,0),(3367,3913,91,29303),(6643,8645,16107,60971),(4459,6370,10192,42407),(1547,2366,3822,15198),(2808,3744,78,29641),(156,234,78,1717),(780,1092,2340,8503),(2886,3978,6006,31357),(1404,1794,2652,15055),(61,79,194,0),(16,22,60,0),(38,56,124,0),(57,97,214,0),(63,102,220,0),(12,18,40,0),(156,208,468,0),(415,664,1409,0),(1239,1603,3570,0),(444,567,1304,0),(926,1325,2925,0),(400,719,1519,0),(159,216,490,0),(92,143,315,0),(63,110,232,0),(917,1125,3903,0),(744,1376,2878,0),(542,610,1044,0),(1008,1344,2341,0),(431,755,980,0),(450,808,1125,0),(31410,35820,90,299251),(17100,22050,36450,166951),(46440,63270,97470,466201),(10710,14580,21240,107731),(23490,37800,59580,253261),(14850,25380,38070,163171),(10032,14136,76,118105),(28880,37544,76,336757),(14440,20216,37544,171837),(44916,56164,90516,527745),(2128,3116,5092,26069),(366,600,1161,0),(354,597,1404,0),(97,171,388,0),(700,932,2268,0),(700,934,2172,0),(308,494,1171,0),(358,619,1209,0),(104,1,416,0),(195,260,767,0),(59,22,225,0),(1072,1676,4423,0),(504,596,2078,0),(1862,1608,7186,0),(435,694,1732,0),(908,1028,1444,0),(1075,1224,1745,0),(1510,2268,3763,0),(549,915,1202,0),(1092,1872,2340,0),(725,1450,1733,0),(386,807,965,0),(71556,91047,107957,751606),(39427,51442,75472,421861),(77252,110271,160823,853066),(21756,27528,74,273061),(9916,16132,74,133201),(19684,26788,45806,258631),(5180,7844,13024,69931),(918,1136,3233,0),(1195,1504,4512,0),(1268,1733,5020,0),(370,513,1302,0),(136,1,540,0),(152,173,601,0),(117,107,417,0),(44,91,163,0),(1672,1750,5950,0),(633,935,2374,0),(404,341,1780,0),(104,122,433,0),(917,982,3838,0),(195,288,359,0),(273,429,637,0),(5632,88,9328,65121),(1296,1728,72,18145),(3240,4536,8424,46369),(1584,2376,4248,23185),(56,784,56,1617),(280,56,1120,5281),(216,233,717,0),(37,46,168,0),(63,96,242,0),(1139,1255,4777,0),(149,270,748,0),(744,807,2347,0),(470,422,1784,0),(200,220,769,0),(973,1101,3534,0),(1068,1660,1602,0),(728,1118,1638,0),(581,1055,1529,0),(396,712,924,0),(68121,83259,87,813451),(20619,39411,87,285448),(51939,99180,142941,715837),(137895,182787,254736,1706767),(43587,72297,119016,590122),(7350,9800,70,111861),(12530,19670,41090,199921),(1007,9169,53,25263),(1456,1767,6555,0),(993,964,4018,0),(651,924,2427,0),(215,199,862,0),(1654,1966,6626,0),(370,339,1553,0),(239,368,540,0),(40678,51772,86,523999),(7480,10744,68,124849),(9724,13328,25568,163405),(200,1600,50,4969),(557,613,2285,0),(148,280,612,0),(312,208,208,0),(261,164,129,0),(548,371,354,0),(163,133,109,0),(998,840,622,0),(428,456,337,0),(194,274,150,0),(448,792,495,0),(301,782,391,0),(165,691,230,0),(108,895,358,0),(1,95,47,0),(19044,12696,92,132481),(7544,4784,92,52993),(25392,16928,16928,177745),(47380,37260,27232,348865),(17756,16284,13984,138277),(31832,34408,21988,258337),(98900,116472,57776,830209),(36708,48668,32476,319057),(87400,123372,67436,775561),(42596,102396,68264,459265),(9844,32568,16284,112609),(8464,56212,17204,113161),(3864,65872,32936,94945),(8560,9920,1840,83761),(6160,8880,4560,66241),(5040,6720,2480,53041),(6400,8000,6400,63841),(10640,15200,16720,114001),(6640,8400,880,66241),(21120,32640,17600,223921),(17600,32000,11200,190561),(18480,43040,14800,212401),(1760,8080,6560,28801),(560,3680,1680,9361),(400,4240,1680,7681),(400,15760,5520,15361),(6324,20876,7072,93949),(11900,53720,45016,213181),(1428,13464,6460,31825),(4488,59840,23936,103225),(340,68,5780,11521),(672,2352,1904,13057),(3864,17696,11144,79729),(56,1904,1904,4705),(2856,32032,21560,82993),(672,19712,9856,28897),(484,2244,44,13333),(1232,6908,1232,34429),(1012,7172,1012,28597),(132,2728,2640,7789),(220,7964,5456,15709),(132,8184,2816,8053),(128,1280,32,6337),(448,5216,448,20809),(32,1920,2848,5665),(32,5792,5792,11521),(32,32,1376,2737),(100,3260,20,13021),(40,20,3500,3493),(40,40,3620,3613),(40,20,3680,3673),(160,192,466,0),(80,108,213,0),(91,145,237,0),(26,48,63,0),(32,64,75,0),(12696,14812,92,99637),(10580,12788,26036,86665),(7912,9936,22448,67345),(800,1200,80,7921),(6800,7840,20400,64801),(3840,5040,12640,38641),(800,1200,1600,7921),(130,182,455,0),(190,285,636,0),(178,267,615,0),(61,84,156,0),(62,82,217,0),(58,87,202,0),(40,68,147,0),(22,41,84,0),(15552,25920,152065,0),(372,566,1415,0),(59,90,211,0),(114,175,398,0),(675,885,2145,0),(1003,1344,3080,0),(504,772,1710,0),(264,295,807,0),(75,105,263,0),(92,138,308,0),(179,275,614,0),(803,954,2872,0),(737,1239,2770,0),(144,177,384,0),(80,114,217,0),(97,144,256,0),(2457,2639,91,20476),(5096,6370,91,45319),(3003,3640,10374,27301),(7735,10829,23205,74257),(5551,8281,16471,54965),(936,1404,78,10219),(1872,2418,6786,20359),(1404,1872,4680,15679),(936,1404,1872,10219),(87,116,285,0),(80,112,280,0),(48,76,166,0),(44,71,168,0),(582,776,2021,0),(520,728,1820,0),(470,705,1691,0),(139,210,554,0),(449,558,1419,0),(1304,1694,4122,0),(569,734,1922,0),(67,125,264,0),(46,1,150,0),(172,124,611,0),(36,14,121,0),(970,824,3818,0),(420,368,1527,0),(1862,1608,7082,0),(430,412,1668,0),(441,539,1036,0),(376,628,985,0),(831,1385,2182,0),(428,778,1089,0),(86,171,213,0),(22320,26100,90,207901),(32400,40500,90,312481),(32400,44550,97200,328861),(41580,57150,111240,425881),(5016,6688,76,58521),(5624,7068,20520,67033),(4332,5776,14440,53201),(2888,4332,5776,34581),(225,291,874,0),(491,661,1610,0),(398,604,1540,0),(94,177,456,0),(740,946,2796,0),(1023,1332,3740,0),(764,997,2594,0),(239,292,900,0),(32,1,124,0),(170,184,550,0),(117,169,442,0),(27,26,108,0),(1297,1387,4733,0),(936,1352,3536,0),(185,248,1091,0),(69,36,276,0),(869,637,3431,0),(967,1262,3300,0),(888,1338,2770,0),(231,401,648,0),(924,1473,1866,0),(520,936,1144,0),(26344,31506,89,267001),(19313,23318,89,198916),(92204,111250,152368,953191),(17612,22496,74,223111),(22940,27528,65564,294151),(421,416,1252,0),(618,872,2480,0),(154,89,593,0),(119,158,485,0),(159,183,628,0),(71,76,288,0),(1107,1231,4297,0),(135,294,630,0),(762,834,2625,0),(356,341,1408,0),(310,295,1239,0),(1087,1010,4591,0),(189,212,441,0),(41,60,149,0),(273,429,728,0),(204,340,541,0),(95,171,238,0),(7744,9680,88,84481),(2464,3168,88,27457),(8712,11616,88,99265),(5896,7920,16192,67761),(5280,7920,15840,63361),(15664,21736,46992,187617),(3312,3744,72,44929),(1584,1656,4680,22897),(648,648,1944,9649),(115,165,470,0),(56,55,255,0),(37,37,179,0),(890,1289,3680,0),(564,791,2420,0),(657,592,2455,0),(226,321,1085,0),(1522,1716,6681,0),(454,632,2164,0),(2190,3285,5237,0),(1827,2871,4474,0),(1617,2695,4155,0),(29400,34300,70,436731),(22120,22120,59500,336771),(5180,5180,16240,82111),(1067,1478,4942,0),(781,778,3593,0),(502,558,2042,0),(89,113,461,0),(317,382,372,0),(738,1039,1781,0),(33282,44376,86,422605),(12384,20382,86,169507),(33110,46354,85828,436537),(4556,5236,13600,76501),(516,528,2244,0),(389,452,1841,0),(60,40,40,0),(101,73,64,0),(264,346,182,0),(54,61,52,0),(252,300,156,0),(206,298,142,0),(196,369,233,0),(127,374,176,0),(81,343,136,0),(20,183,81,0),(2,122,61,0),(7644,5096,91,58605),(1911,1274,91,15016),(4186,4823,3549,39040),(21021,26754,17199,204478),(11011,13741,10920,104105),(22022,29029,13741,209483),(3094,4641,3276,30850),(20930,33670,17108,211121),(6461,16653,11102,77351),(8463,31850,15925,109292),(819,6461,4004,14925),(1274,20566,10283,30213),(4680,5148,78,50701),(4680,5616,78,52885),(4680,6084,78,54913),(4446,5928,780,51013),(2808,4056,4836,34087),(3276,4914,3042,38689),(6318,9906,6318,76363),(9750,21606,6240,123397),(1014,6786,4524,21061),(1482,10920,5460,28315),(1482,15210,5070,27457),(78,3510,1170,3043),(910,3640,2210,16875),(3575,17875,14300,70786),(2730,19175,11050,54796),(1170,12090,7410,25897),(1248,4160,3640,27535),(1248,5460,3432,29914),(728,4264,2028,18448),(416,3068,3068,11857),(104,1716,1144,3745),(520,52,3016,11935),(351,2106,39,12520),(273,2106,273,10440),(234,2145,117,8503),(117,2301,2301,6787),(195,195,2301,6839),(195,39,2340,6956),(78,1404,26,6982),(26,520,78,2042),(52,26,1534,3043),(52,52,1586,3147),(52,26,1612,3199),(26,26,1534,3056),(1,1,1,61),(1,1,1,62),(1,1,1,63),(1,1,1,64),(28,36,84,0),(48,56,140,0),(73,86,197,0),(35,52,95,0),(3822,4459,91,32670),(2184,2548,91,18929),(4459,5733,16562,41224),(2912,4095,11375,28575),(8918,11466,26754,84267),(3458,5551,13923,37220),(37,58,122,0),(52,78,224,0),(63,80,222,0),(40,60,155,0),(41,51,140,0),(8,1,32,0),(160,231,667,0),(471,631,1832,0),(48,75,177,0),(104,156,364,0),(936,1103,3180,0),(797,911,2932,0),(440,584,1654,0),(241,230,836,0),(147,188,610,0),(198,221,633,0),(84,106,316,0),(20,29,69,0),(1778,2402,6832,0),(853,1094,3152,0),(435,597,1636,0),(419,567,1512,0),(377,357,1487,0),(101,106,396,0),(1058,820,3908,0),(644,658,1811,0),(490,579,1130,0),(284,520,794,0),(312,520,936,0),(94,183,313,0),(87,177,222,0),(32400,40500,90,307441),(32400,40500,90,311221),(16830,22320,74970,171991),(44100,50940,90000,429661),(37980,53640,116460,412021),(220,308,1084,0),(417,694,1926,0),(240,345,988,0),(118,162,546,0),(608,760,2584,0),(857,1355,4074,0),(286,360,1004,0),(133,231,504,0),(89,127,383,0),(79,110,327,0),(37,49,157,0),(548,628,2676,0),(960,1396,3584,0),(261,320,1103,0),(678,723,2782,0),(324,430,1460,0),(190,271,760,0),(1355,1838,5326,0),(1191,1711,5034,0),(544,613,1296,0),(805,940,2135,0),(220,308,594,0),(63368,79210,89,648811),(20648,25632,89,213601),(46458,58473,130563,492616),(43788,69954,131364,504631),(29548,42809,88288,336421),(26522,41830,79566,312391),(504,654,2272,0),(848,1016,3560,0),(558,594,2240,0),(136,1,496,0),(93,105,475,0),(52,55,204,0),(30,50,139,0),(716,876,3546,0),(697,977,3014,0),(368,508,1562,0),(692,728,2992,0),(269,287,1144,0),(1295,1423,5723,0),(539,588,2266,0),(104,143,312,0),(5984,7392,88,64769),(7480,9592,88,82897),(2552,3608,9944,30097),(7656,10648,30624,93985),(120,103,536,0),(39,57,177,0),(334,650,2021,0),(564,847,2509,0),(629,593,2627,0),(297,407,1311,0),(734,906,1650,0),(1443,1960,4329,0),(973,1529,2445,0),(556,909,1668,0),(57768,76473,87,683299),(68121,90828,87,816409),(37932,54897,156687,482155),(33147,45501,119973,428911),(1144,1380,5442,0),(486,713,2571,0),(448,570,2121,0),(254,367,692,0),(684,1028,1742,0),(21672,29584,86,275545),(33282,44376,86,424927),(11438,18490,50740,159445),(12040,16684,34916,162541),(534,536,2723,0),(149,242,838,0),(624,416,416,0),(770,548,468,0),(289,221,238,0),(1334,1136,906,0),(1003,1003,664,0),(1686,1888,1154,0),(189,248,189,0),(1086,1802,866,0),(632,1368,935,0),(290,836,418,0),(407,1948,762,0),(244,2115,846,0),(10,1,190,0),(31860,24480,90,279721),(44820,52110,30600,446041),(133650,170100,109350,1394821),(91350,132030,70740,1001071),(54000,75960,52560,574561),(133110,196740,92340,1427581),(107100,242640,78660,1254961),(10440,50490,50940,187111),(7020,50670,41670,139861),(8010,114210,38070,144271),(14440,18772,76,184605),(7904,10640,76,103209),(30780,44460,2204,397937),(19076,27816,2508,249509),(2736,4712,2432,37241),(30324,93176,37316,456569),(9348,45448,32376,175561),(9348,73720,36860,193117),(4940,51756,17252,93633),(20956,70370,31062,398959),(7502,34782,8928,151131),(18910,118668,97960,470891),(806,13950,5952,27343),(1860,20894,29140,73879),(5520,17520,48,139931),(4560,20448,3264,125119),(3552,19536,5232,98883),(5328,36000,19056,162037),(960,10224,10224,38977),(768,14544,9696,34945),(1296,48,9456,37717),(782,6460,34,38669),(1462,13362,1462,66725),(374,4794,1122,19111),(306,13668,13668,40699),(782,782,13600,40755),(782,34,13838,41469),(300,7860,20,39271),(240,7860,240,31417),(60,60,4080,8149),(60,120,4220,8429),(1,1,1,138),(1,1,1,141),(1,1,1,143),(1,1,1,145),(340,347,956,0),(205,266,821,0),(444,704,1516,0),(128,192,471,0),(561,1013,2244,0),(155,285,520,0),(9450,12150,90,90091),(20610,30690,90,207901),(25920,34200,83700,258301),(19080,32400,59040,204121),(27360,41040,90180,289801),(22860,37620,100440,262081),(10170,13320,36720,116551),(8664,11552,76,101081),(3952,6232,8512,47349),(177,286,776,0),(468,780,2132,0),(32,68,169,0),(52,1,260,0),(66,98,297,0),(529,797,2255,0),(124,244,616,0),(43,76,182,0),(52,81,269,0),(14,34,76,0),(208,312,936,0),(639,1213,3026,0),(208,416,1040,0),(568,646,2187,0),(155,298,635,0),(1139,1737,4860,0),(444,767,1961,0),(632,744,1192,0),(1667,1985,4606,0),(1872,2704,6656,0),(623,979,2232,0),(713,1174,2580,0),(470,885,1726,0),(54023,72268,89,562036),(35600,48505,125935,387151),(15486,22962,55536,176221),(9916,14060,74,127651),(7622,11322,15244,98791),(578,855,2200,0),(614,814,2863,0),(479,633,2517,0),(102,186,501,0),(80,73,379,0),(62,90,279,0),(711,990,4122,0),(437,860,2167,0),(442,488,1939,0),(206,355,973,0),(230,278,604,0),(64,96,234,0),(129,214,418,0),(54,99,184,0),(64,119,214,0),(6600,8712,88,73393),(9680,13552,36784,114049),(3432,5456,12936,42593),(1584,2088,72,22033),(92,136,406,0),(60,85,329,0),(887,1285,4344,0),(455,859,2443,0),(439,656,2190,0),(1846,2278,5257,0),(1286,1837,4593,0),(1102,1901,4050,0),(241,484,1008,0),(159,325,634,0),(60552,83259,87,720274),(17226,22446,87,204103),(75690,105966,287622,943603),(42369,65163,210627,553147),(33234,53940,124758,440743),(30015,48024,133719,418558),(15138,15138,60552,210019),(592,632,3064,0),(242,487,1331,0),(609,1029,3128,0),(534,628,2877,0),(71,102,394,0),(204,284,522,0),(331,491,1117,0),(655,1138,2288,0),(226,429,904,0),(19436,27348,86,247681),(12728,21070,86,171055),(36980,51772,140524,490717),(23048,26918,67940,295669),(18748,27864,73788,260065),(7310,11868,22016,100621),(7482,11008,30702,108361),(3612,5246,15566,54955),(176,288,896,0),(181,362,977,0),(1248,832,832,0),(1654,1229,1183,0),(2838,3669,1824,0),(1421,1568,882,0),(4564,5394,2078,0),(2400,3221,1672,0),(4036,6034,2801,0),(562,1307,821,0),(1957,6676,3338,0),(1015,5229,1876,0),(62,548,184,0),(28,1,796,0),(27590,22784,89,269671),(88199,99057,78676,953191),(47170,58206,22428,525991),(62567,90869,61499,755611),(25721,36846,22962,301711),(157797,231044,60965,1838296),(65949,102795,62033,779641),(120595,294056,95319,1547266),(65415,204344,136348,953191),(49751,258367,150143,821026),(17711,131898,43966,272341),(18334,89,73514,293851),(8584,12728,74,126541),(6364,10508,148,94351),(15022,61790,4884,250966),(11914,74222,57424,273061),(3404,10582,23014,75586),(35341,110389,55106,756811),(10030,37583,20827,220471),(13983,68381,10384,293011),(2832,4012,51566,108931),(1298,1298,5369,26626),(649,2596,2891,14236),(2419,2419,10325,51421),(2419,59,10502,52306),(8888,35024,44,279991),(7964,38324,43912,266101),(3256,19624,13376,110311),(1276,9328,5104,42301),(5104,2552,38324,153181),(5104,5104,39644,158461),(5104,44,40304,161101),(4444,44,38324,153196),(667,8004,29,47956),(29,464,406,2251),(1,1,1,34),(203,406,4379,13096),(1,1,1,69),(1,1,1,70),(727,932,2908,0),(1276,1731,5104,0),(364,572,1456,0),(83,142,427,0),(750,1212,2704,0),(21538,33731,89,233626),(17978,25009,108936,202921),(55447,79210,269314,623446),(47526,71289,213867,556696),(5251,7565,19580,61411),(1116,1616,5454,0),(471,553,2211,0),(123,213,617,0),(74,111,411,0),(30,44,150,0),(1216,1326,5836,0),(208,1,1040,0),(139,187,763,0),(104,1,520,0),(22,30,102,0),(114,155,434,0),(68,102,255,0),(33,53,132,0),(64,108,224,0),(5984,7568,88,65473),(6160,8800,26840,73041),(2728,3872,12056,33617),(4752,6072,20328,58081),(3256,4048,12056,40305),(26,39,130,0),(72,114,360,0),(503,742,2565,0),(237,440,1267,0),(516,647,2584,0),(531,848,3108,0),(352,585,1503,0),(212,343,986,0),(624,1040,2496,0),(435,701,1571,0),(47241,63945,87,556105),(60552,83259,87,723232),(52983,75690,257346,669988),(28710,38715,168171,368272),(21141,31407,103878,283969),(24273,24273,94395,320944),(15138,22707,68121,217414),(834,1049,4309,0),(92,183,462,0),(408,416,2170,0),(37,48,118,0),(244,268,662,0),(143,174,516,0),(117,78,1,0),(128,94,73,0),(326,267,194,0),(305,318,207,0),(247,301,277,0),(197,241,114,0),(625,865,349,0),(253,385,187,0),(178,460,305,0),(63,228,109,0),(44,250,96,0),(51,471,157,0),(4840,4488,88,53153),(1144,2112,88,16897),(16280,17512,15136,187793),(17248,20504,22616,209793),(16280,20504,18304,203633),(3696,4840,3872,45937),(14256,20416,9240,181985),(18568,28160,12408,235489),(10120,15224,15312,133585),(35112,76560,24816,475729),(7216,18920,6336,100849),(4488,15400,10384,71633),(4312,24816,12408,73921),(5808,34232,14784,88497),(4248,13752,2304,74417),(7272,27504,10008,133441),(360,3672,2088,10369),(1008,3080,1008,24353),(2464,9352,4872,62177),(2800,12432,3360,68193),(448,1624,3192,12673),(1400,1400,6664,33121),(1400,1400,6776,33681),(1400,56,6888,34241),(440,2200,40,17425),(1080,6720,5240,44673),(640,4520,4520,26993),(120,240,1240,4865),(72,1368,24,8161),(1,1,1,123),(1,1,1,125),(1,1,1,127),(1,1,1,129),(35,47,1,0),(73,105,347,0),(86,129,348,0),(65,94,241,0),(23,41,100,0),(54,93,217,0),(2904,4136,88,32561),(6248,8976,32472,74625),(5280,6688,21736,61425),(9680,10648,41624,112465),(4840,5808,24200,59841),(3784,2992,11880,43649),(1760,2288,6952,22001),(21,34,102,0),(13,1,78,0),(290,504,1471,0),(208,1,1248,0),(264,405,1262,0),(468,572,2444,0),(730,945,3285,0),(1290,1935,5442,0),(189,297,916,0),(820,1110,2890,0),(679,1107,2465,0),(53157,68817,87,622660),(12006,17574,78996,156775),(47763,62901,257346,609349),(44109,36540,169650,551668),(27318,30363,100137,350524),(324,561,1990,0),(525,808,2999,0),(208,1,1144,0),(126,292,578,0),(670,1005,2454,0),(317,405,1012,0),(256,381,752,0),(120,166,406,0),(1682,2236,7569,0),(1322,1983,5136,0),(692,852,2221,0),(748,1108,3048,0),(208,416,832,0),(108,150,459,0),(354,374,1132,0),(83,98,327,0),(113,117,360,0),(1221,1417,4032,0),(840,1010,2830,0),(1001,1195,3391,0),(725,816,2346,0),(382,556,1878,0),(621,895,3091,0),(2897,3223,1905,0),(3502,4111,2684,0),(3524,4833,1936,0),(3666,6079,3058,0),(3208,8715,5614,0),(951,3616,1808,0),(832,4680,1560,0),(379,3666,1222,0),(62727,65337,87,782392),(90828,105966,87,1192075),(77517,91524,87,1033822),(90828,121104,87,1271941),(83172,105966,124932,1112209),(173739,240207,216543,2401897),(96309,139287,98310,1320748),(146769,225417,113187,2052853),(64641,107967,44022,902191),(169911,285012,136155,2397460),(90828,211932,75690,1339975),(157818,515214,131370,2431477),(33756,141462,85869,584206),(1,3,3,17),(79380,264250,76580,1519733),(1,3,3,21),(7420,11130,23870,142903),(22260,22260,71470,428503),(22260,70,72660,435643),(21070,70,69090,414240),(16271,49608,53,446166),(14363,49608,14363,396594),(15529,70331,16589,442511),(5300,12667,50509,164119),(159,53,954,4591),(5472,33696,36,269417),(2736,17172,34308,137208),(1,1,1,60),(729,930,3789,0),(454,635,2086,0),(798,1089,3703,0),(307,504,1305,0),(868,1347,3472,0),(152,294,558,0),(17661,22707,87,205582),(21054,31581,137025,273616),(40194,55332,219501,513214),(39498,31929,161037,498424),(229,572,1812,0),(312,520,1976,0),(180,358,996,0),(422,633,1916,0),(444,620,1615,0),(170,276,680,0),(240,479,959,0),(2002,2134,7037,0),(1185,1339,4858,0),(1001,1366,3733,0),(700,1064,2932,0),(115,145,580,0),(210,250,904,0),(247,349,945,0),(177,292,708,0),(1007,1148,3778,0),(1453,1701,6003,0),(400,490,1358,0),(922,1183,971,0),(1236,1473,1414,0),(1616,2120,895,0),(1972,2917,1089,0),(2583,4113,1817,0),(2044,5032,1400,0),(131,571,310,0),(139,810,310,0),(24596,29068,86,342109),(9718,12556,86,140869),(23564,34400,86,359137),(17716,30616,86,287929),(63468,89698,89698,943507),(23048,36464,31046,351397),(35518,74820,35518,558829),(144222,391988,118336,2319679),(38442,124700,48762,636229),(14484,46784,23120,315919),(340,68,1292,7453),(100,400,50,3313),(6400,25250,6400,201745),(400,1100,3200,12745),(1,1,1,40),(1,1,1,84),(1,1,1,85),(738,942,2847,0),(611,797,2426,0),(344,464,1483,0),(226,372,918,0),(1123,1727,5909,0),(1804,2074,6494,0),(1129,1529,4764,0),(748,1030,2557,0),(576,595,2282,0),(98,99,360,0),(287,322,1161,0),(38,54,172,0),(32,61,122,0),(1578,1860,6085,0),(864,1242,4130,0),(3499,4161,1945,0),(3610,4457,2882,0),(3280,4559,2796,0),(5502,8995,3706,0),(2846,6778,2692,0),(3286,10023,6572,0),(1193,5860,2462,0),(366,2754,765,0),(86700,115600,85,1350141),(73780,100980,85,1169261),(28900,43350,85,474811),(109650,171105,189975,1792651),(137275,238425,187850,2280381),(138125,326315,196010,2406351),(61285,175865,93245,1091741),(202300,722500,187850,3456101),(1,3,3,19),(1,2,3,19),(1,3,2,26),(1,1,1,47),(410,514,3542,0),(1899,1980,6645,0),(989,1219,4834,0),(734,676,3113,0),(406,364,1304,0),(50,84,220,0),(126,132,442,0),(367,464,1482,0),(264,390,1422,0),(324,324,1621,0),(398,514,367,0),(413,516,271,0),(866,1318,531,0),(1574,2821,995,0),(764,1989,647,0),(304,1192,657,0),(188,787,423,0),(10332,14868,84,174721),(21168,31752,84,365401),(6468,12516,84,121801),(27384,44940,43512,479641),(12432,23520,10248,220081),(25368,55692,15792,451921),(30156,76020,34524,551041),(68796,211680,59976,1241941),(1,3,2,27),(1,1,1,55),(238,316,1326,0),(242,284,1014,0),(40,70,228,0),(670,706,2322,0),(610,789,2316,0),(692,594,2880,0),(607,1007,614,0),(676,884,1,0),(938,1030,1,0),(1915,2788,2816,0),(2427,3581,2203,0),(124,149,1,0),(31,53,19,0),(651,1508,661,0),(1352,1872,1,0),(762,1264,744,0),(2834,4590,3217,0),(5691,13897,5416,0),(52,76,1,0),(29,45,88,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xd000f0011001300000000000000000000000000000000000e00100012001400160000000000000000000000000000000f0011001300150016001800000000000000000000000f001000120014001500170019001a0000000000000000000f001100130014001600180019001b001d000000000000001000120013001500170018001a001c001d001f0000000f001100120014001600170019001b001c001e00200021001000110013001500160018001a001b001d001f002000220024,0x0,0⟩,
  ⟨[3],0x19,0x0,0⟩,
  ⟨[4],0x34503070289024b020d01cf01910153011500d7009a005d0020,0xa5000140000000003000000000000000000000000000000000000000000000,0⟩,
  ⟨[26,4],0xe,0x140,2⟩,
  ⟨[27,4],0xd,0x0,2⟩,
  ⟨[28,4],0xd,0x0,2⟩,
  ⟨[29,4],0xd,0x0,2⟩,
  ⟨[30,4],0xc,0x0,2⟩,
  ⟨[31,4],0xc,0x0,2⟩,
  ⟨[32,4],0xc,0x0,2⟩,
  ⟨[33,4],0xb,0x0,2⟩,
  ⟨[5],0x180317c51787174900000000000000000000000000000000170416c61688164a15cc0000000000000000000000000000158515471509148b144e1391000000000000000000001343130612c8124a11cc114f10d21054000000000000000010040fc70f890f0b0e8d0e100d930d150c980000000000000c450c080bca0b4c0ace0a5109d4095608d9085b0000080307c70789074b06cd064f05d2055504d7045a03dc035e030602c9028b024d020f01d101930156011800db009d005f0021,0x2cc00b2002c40050002c000af002b8004f000480010082b400ac001d4004f002aca0100004800100408900aa001d00075001d40022200400022280400022300400022380400022402a400740013c004f00088601000088801000088a01000088c01000088e0100008900a80021c004f0004000221004000221804000222004000222804000223004000223804000224029c00740021c0022000400022080400022100400022180400022200400022280400022300400022380400022402980005000140000000000000000000000000000000000000000000000,0⟩,
  ⟨[21,5],0x20401c60188014a010c00ce00900012,0x400014000500014000500014000500000e,11⟩,
  ⟨[21,21,5],0x8,0x0,12⟩,
  ⟨[22,21,5],0x8,0x0,12⟩,
  ⟨[23,21,5],0x8,0x0,12⟩]
def gateData1 : Array RowGate := #[
  ⟨[24,21,5],0x8,0x0,12⟩,
  ⟨[25,21,5],0x7,0x0,12⟩,
  ⟨[26,21,5],0x7,0x0,12⟩,
  ⟨[22,5],0x20401c60188014a010c00ce00900012,0x4000140005000140005000140005000010,11⟩,
  ⟨[22,22,5],0x8,0x0,19⟩,
  ⟨[23,22,5],0x8,0x0,19⟩,
  ⟨[24,22,5],0x7,0x0,19⟩,
  ⟨[25,22,5],0x7,0x0,19⟩,
  ⟨[23,5],0x1850147010900cb008d004f0011,0x4000140005000140005000140,11⟩,
  ⟨[23,23,5],0x7,0x0,24⟩,
  ⟨[24,23,5],0x7,0x0,24⟩,
  ⟨[25,23,5],0x7,0x0,24⟩,
  ⟨[24,5],0x1c501870149010b00cd008f0011,0x100005000140005000140000002d0d,11⟩,
  ⟨[24,24,5],0x7,0x0,28⟩,
  ⟨[25,24,5],0x7,0x0,28⟩,
  ⟨[25,5],0xe,0x140,11⟩]
def gateData2 : Array RowGate := #[
  ⟨[26,5],0xd,0x0,11⟩,
  ⟨[27,5],0xd,0x0,11⟩,
  ⟨[28,5],0xd,0x0,11⟩,
  ⟨[29,5],0xc,0x0,11⟩,
  ⟨[30,5],0xc,0x0,11⟩,
  ⟨[31,5],0xc,0x0,11⟩,
  ⟨[32,5],0xb,0x0,11⟩,
  ⟨[33,5],0xb,0x0,11⟩,
  ⟨[6],0x1c051bc91b8b1b4d000000000000000000000000000000001b081aca1a8c1a4e19d100000000000000000000000000001989194b190d18cf1812175400000000000000000000170616ca168c164e15d015531495139700000000000000001349130b12cd128f1211119410d610570f990000000000000f4a0f0c0ece0e900e130d550c970c180b5a0a9c00000a460a0a09ce095108d308140756069805d9051b045d039e0349030b02cd0250021301d401960158011a00dc009d005f0021,0x33800cd0033000420032c00ca0032400420010800c84031c00c60031400420010800c438040f0160004850104430c00c200194006500140001028048001030058001204040e0160004830104030560c0002fc006500194005000040701200040901200040b0be54048001034058001204040f0bd002f0004f0014000120004040120004060bb500480010202e9601200040a01200040c0b9640480010382e1b0b7002d8004f0013c00223404000223c04800100408910120004030224c04800101408950120004070225c048001024089901200040b0226c048001034089d0b5000a800050001400002c0000000000000000000000000000000000000000,0⟩,
  ⟨[18,6],0xf410e830000000000000000000000000000000000000e410dc30d450c8700000000000000000000000000000c030b850b060a080949084a0000000000000000080207c407860748070a068c05ce051004120000000003c103840346030902cb028c020f0191011400930015,0x5c0019c006604170203e00114003e04114003e0c1480045080f850130005c20130005c40190004c201f000641013100e8601f000643013180d0001f0406450132011000440036800d900068001a00360b0250035cc0d63409400d538350f0250034cf0d2403451004000a8002a00014000500014000500340d0050033ce00500000d000000009000000005,40⟩,
  ⟨[18,18,6],0x10400c60088004a000c,0xc00dc0036c0000000000,41⟩,
  ⟨[18,18,18,6],0x5,0x40,42⟩,
  ⟨[19,18,18,6],0x5,0x40,42⟩,
  ⟨[20,18,18,6],0x5,0x40,42⟩,
  ⟨[19,18,6],0x10400c60088004a000c,0x37c00de003740000000000,41⟩,
  ⟨[19,19,18,6],0x5,0x40,46⟩]
def gateData3 : Array RowGate := #[
  ⟨[20,19,18,6],0x5,0x40,46⟩,
  ⟨[20,18,6],0xc500870049000b,0xe1003800000000000,41⟩,
  ⟨[20,20,18,6],0x4,0x40,49⟩,
  ⟨[21,18,6],0x9,0x0,41⟩,
  ⟨[22,18,6],0x9,0x0,41⟩,
  ⟨[23,18,6],0x8,0x0,41⟩,
  ⟨[24,18,6],0x8,0x0,41⟩,
  ⟨[25,18,6],0x8,0x0,41⟩,
  ⟨[26,18,6],0x8,0x0,41⟩,
  ⟨[19,6],0xb840ac6000000000000000000000000000000000a4209c409070849074a0000000000000000070106c3068506470609058b050d044f0351000000000000030202c502870249020b01cd018f011100920014,0x4b00118105d0012c10460c07c00190407c00190c0d0001f0806450340007c40191c0e000340807c60192414c00530012800e9000680025003a0a0250039cc03b00398d0e5380ec00e43838cf0e240010002a00014000500014000500014000500000f00000000c000000008,40⟩,
  ⟨[19,19,6],0x10300c500870049000b,0xc0003003a80000000000,57⟩,
  ⟨[19,19,19,6],0x5,0x40,58⟩,
  ⟨[20,19,19,6],0x4,0x40,58⟩,
  ⟨[20,19,6],0x9,0x0,57⟩,
  ⟨[21,19,6],0x9,0x0,57⟩,
  ⟨[22,19,6],0x8,0x0,57⟩]
def gateData4 : Array RowGate := #[
  ⟨[23,19,6],0x8,0x0,57⟩,
  ⟨[24,19,6],0x8,0x0,57⟩,
  ⟨[25,19,6],0x8,0x0,57⟩,
  ⟨[26,19,6],0x7,0x0,57⟩,
  ⟨[20,6],0x2c202840246020801ca018c014e00900012,0x400000000400014000500014000500014000134000e00000000b,40⟩,
  ⟨[20,20,6],0x9,0x0,68⟩,
  ⟨[21,20,6],0x8,0x0,68⟩,
  ⟨[22,20,6],0x8,0x0,68⟩,
  ⟨[23,20,6],0x8,0x0,68⟩,
  ⟨[24,20,6],0x8,0x0,68⟩,
  ⟨[25,20,6],0x7,0x0,68⟩,
  ⟨[26,20,6],0x7,0x0,68⟩,
  ⟨[21,6],0x244020601c8018a014c010e00900012,0x10000500014000500014000500004f00000000d,40⟩,
  ⟨[21,21,6],0x8,0x0,76⟩,
  ⟨[22,21,6],0x8,0x0,76⟩,
  ⟨[23,21,6],0x8,0x0,76⟩]
def gateData5 : Array RowGate := #[
  ⟨[24,21,6],0x7,0x0,76⟩,
  ⟨[25,21,6],0x7,0x0,76⟩,
  ⟨[22,6],0x20301c501870149010b00cd008f0011,0x10000500014000500014000500000f,40⟩,
  ⟨[22,22,6],0x8,0x0,82⟩,
  ⟨[23,22,6],0x7,0x0,82⟩,
  ⟨[24,22,6],0x7,0x0,82⟩,
  ⟨[25,22,6],0x7,0x0,82⟩,
  ⟨[23,6],0x1850147010900cb008d004f0011,0x4000140005000140005000140,40⟩,
  ⟨[23,23,6],0x7,0x0,87⟩,
  ⟨[24,23,6],0x7,0x0,87⟩,
  ⟨[25,23,6],0x7,0x0,87⟩,
  ⟨[24,6],0x1c501870149010b00cd008f0011,0x100005000140005000140000003ac1,40⟩,
  ⟨[24,24,6],0x7,0x0,91⟩,
  ⟨[25,6],0xd,0x0,40⟩,
  ⟨[26,6],0xd,0x0,40⟩,
  ⟨[27,6],0xd,0x0,40⟩]
def gateData6 : Array RowGate := #[
  ⟨[28,6],0xc,0x0,40⟩,
  ⟨[29,6],0xc,0x0,40⟩,
  ⟨[30,6],0xc,0x0,40⟩,
  ⟨[31,6],0xb,0x0,40⟩,
  ⟨[32,6],0xb,0x0,40⟩,
  ⟨[7],0x1e051dc71d891d4c000000000000000000000000000000001d061cc81c8b1c4d1c0f00000000000000000000000000001bc71b8a1b4c1b0e1a9019d30000000000000000000019841949190b188e1810179216d415d600000000000000001588154a150d148f1411139312d511d7111800000000000010c9108b104e10100f920ed40e160d580c990bdb00000b830b4a0b0d0a900a12095408d508170719065a059c049e0449040b038f0311025301d501960158011a00db009d005e0020,0x45401140044c0068004480111004400089000fc010f00438010d0011c004700430f0470042d101248428010900220005e00420d0420041cf04700048c0140005840123805000161804901065441401040040c010200404e04200401004200048801600048a0ff50050001604048c0fe5805000160c048e0fd003f0005000140004200040f01600048401044058001218041301600048801054058001228041701600048c010643ec00fa003e40050003e0f05000040a01200040c0f74c0480010380580012080410016000484010483d9801600048601050058001220041601600048a010603d5d0f4003cc0005003c8a005003c4e0050000070f04400000ef4400000ee003b40000003b00000000000,0⟩,
  ⟨[15,7],0xec200000000000000000000000000000000000000000e030dc50d87000000000000000000000000000000000d420d040cc60c880bc90000000000000000000000000b420b040ac60a890a0b098c08ce0000000000000000088308450808078a074c06ce06100591049300000441040403c60389034b028e021001920113009500540016,0x1dc0069040e40038044a42128001d8003a0017c01270012000190004c401720110012604030003300084001a00494a01a00490b0250048cc12234090005400484002c00480902c00070011f34070011e38474f01c00131000e00030100b1c028d11c0046c002a00468000800014011924460d0050045cb00500458b000000007000000002000000000,101⟩,
  ⟨[15,15,7],0x20301c70189010b008d004d000f,0xc012d004b00003004ac8000004a84000000000,102⟩,
  ⟨[15,15,15,7],0x10400860009,0x90001820060001c2001000044,103⟩,
  ⟨[15,15,15,15,7],0x4,0x80,104⟩,
  ⟨[16,15,15,15,7],0x4,0x80,104⟩,
  ⟨[17,15,15,15,7],0x3,0x40,104⟩,
  ⟨[16,15,15,7],0xc400460008,0x3c0009040180007140040,103⟩,
  ⟨[16,16,15,15,7],0x3,0x40,108⟩,
  ⟨[17,16,15,15,7],0x3,0x40,108⟩,
  ⟨[17,15,15,7],0x7,0x40,103⟩]
def gateData7 : Array RowGate := #[
  ⟨[18,15,15,7],0x6,0x40,103⟩,
  ⟨[19,15,15,7],0x6,0x40,103⟩,
  ⟨[20,15,15,7],0x6,0x40,103⟩,
  ⟨[21,15,15,7],0x6,0x40,103⟩,
  ⟨[22,15,15,7],0x5,0x40,103⟩,
  ⟨[16,15,7],0x1810144010800ca008c004c000d,0x100004004c0012f004b80000000000,102⟩,
  ⟨[16,16,15,7],0xc300450007,0x9000180007100040,117⟩,
  ⟨[16,16,16,15,7],0x3,0x40,118⟩,
  ⟨[17,16,15,7],0x6,0x40,117⟩,
  ⟨[18,16,15,7],0x6,0x40,117⟩,
  ⟨[19,16,15,7],0x6,0x40,117⟩,
  ⟨[20,16,15,7],0x6,0x40,117⟩,
  ⟨[21,16,15,7],0x5,0x40,117⟩,
  ⟨[22,16,15,7],0x5,0x40,117⟩,
  ⟨[17,15,7],0x143010500c70089004b000d,0x4000100003000100000000000,102⟩,
  ⟨[17,17,15,7],0x6,0x40,126⟩]
def gateData8 : Array RowGate := #[
  ⟨[18,17,15,7],0x6,0x40,126⟩,
  ⟨[19,17,15,7],0x6,0x40,126⟩,
  ⟨[20,17,15,7],0x5,0x40,126⟩,
  ⟨[21,17,15,7],0x5,0x40,126⟩,
  ⟨[18,15,7],0x1830145010700c9004b000d,0x1000040000c0004000000000140000,102⟩,
  ⟨[18,18,15,7],0x6,0x40,132⟩,
  ⟨[19,18,15,7],0x5,0x40,132⟩,
  ⟨[20,18,15,7],0x5,0x40,132⟩,
  ⟨[21,18,15,7],0x5,0x40,132⟩,
  ⟨[19,15,7],0x10400c60088004a000c,0x100003000100000000000,102⟩,
  ⟨[19,19,15,7],0x5,0x40,137⟩,
  ⟨[20,19,15,7],0x5,0x40,137⟩,
  ⟨[21,19,15,7],0x5,0x40,137⟩,
  ⟨[20,15,7],0x10400c60088004a000c,0x100003000100000000000,102⟩,
  ⟨[20,20,15,7],0x5,0x40,141⟩,
  ⟨[21,15,7],0x9,0x0,102⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,15,7],0x9,0x0,102⟩,
  ⟨[23,15,7],0x9,0x0,102⟩,
  ⟨[24,15,7],0x9,0x0,102⟩,
  ⟨[25,15,7],0x8,0x0,102⟩,
  ⟨[26,15,7],0x8,0x0,102⟩,
  ⟨[27,15,7],0x8,0x0,102⟩,
  ⟨[16,7],0xd410c840c46000000000000000000000000000000000c010bc30b850b470a880000000000000000000000000a4109c30945090708c9088a07cd00000000000000000782074507070689064b060d054f049103d30000000003840346030802ca028c024e01d0015300d400540015,0x52001180052044fc313e001640059001640078000d0001f0c064713d00054000e04054000e0c068002500094003b004f0b13b300b80055004e8001c004e4801c000700021004e0d1373808401363c4d5001a004d1000a444cc002a004c80008004c400050001400003c01400002c0000000180000000080000,101⟩,
  ⟨[16,16,7],0x20101c40186014900cc004c000d,0xc01430050801410001001401c0000000140000,150⟩,
  ⟨[16,16,16,7],0xc300450007,0x180001800070c0040,151⟩,
  ⟨[16,16,16,16,7],0x3,0x40,152⟩,
  ⟨[17,16,16,7],0x6,0x40,151⟩,
  ⟨[18,16,16,7],0x6,0x40,151⟩,
  ⟨[19,16,16,7],0x6,0x40,151⟩,
  ⟨[20,16,16,7],0x5,0x40,151⟩,
  ⟨[21,16,16,7],0x5,0x40,151⟩,
  ⟨[17,16,7],0x143010500c70089004b000d,0x30000c01440000c0000000000,150⟩]
def gateData10 : Array RowGate := #[
  ⟨[17,17,16,7],0x6,0x40,159⟩,
  ⟨[18,17,16,7],0x6,0x40,159⟩,
  ⟨[19,17,16,7],0x5,0x40,159⟩,
  ⟨[20,17,16,7],0x5,0x40,159⟩,
  ⟨[21,17,16,7],0x5,0x40,159⟩,
  ⟨[18,16,7],0x10400c60088004a000c,0x1000030000c0000000000,150⟩,
  ⟨[18,18,16,7],0x5,0x40,165⟩,
  ⟨[19,18,16,7],0x5,0x40,165⟩,
  ⟨[20,18,16,7],0x5,0x40,165⟩,
  ⟨[21,18,16,7],0x5,0x40,165⟩,
  ⟨[19,16,7],0x10400c60088004a000c,0xc01450000c0000000000,150⟩,
  ⟨[19,19,16,7],0x5,0x40,170⟩,
  ⟨[20,19,16,7],0x5,0x40,170⟩,
  ⟨[20,16,7],0x10400c60088004a000c,0xc01460000c0000000000,150⟩,
  ⟨[20,20,16,7],0x5,0x40,173⟩,
  ⟨[21,16,7],0x9,0x0,150⟩]
def gateData11 : Array RowGate := #[
  ⟨[22,16,7],0x9,0x0,150⟩,
  ⟨[23,16,7],0x9,0x0,150⟩,
  ⟨[24,16,7],0x8,0x0,150⟩,
  ⟨[25,16,7],0x8,0x0,150⟩,
  ⟨[26,16,7],0x8,0x0,150⟩,
  ⟨[27,16,7],0x8,0x0,150⟩,
  ⟨[17,7],0xdc20d050000000000000000000000000000000000000c820c440c060b4700000000000000000000000000000ac20a44098609480889078b00000000000000000742070406c60688064a060c054e049003d20000000003810345030702ca028b024d020e0190011300930015,0x1580060041840056041803034005481151005400039000e030341805c00150405c00150c04c001704054503b0006400130405c50190004c30171c53ca03c00098006a00070002100084001a00538c14d34068014c3852cf01a005290149440100148000a800080051c000500014000500000d000000009000000005000000001,101⟩,
  ⟨[17,17,7],0x142010400c60088004a000c,0x30000c01540054c0000000000,182⟩,
  ⟨[17,17,17,7],0x6,0x40,183⟩,
  ⟨[18,17,17,7],0x5,0x40,183⟩,
  ⟨[19,17,17,7],0x5,0x40,183⟩,
  ⟨[20,17,17,7],0x5,0x40,183⟩,
  ⟨[21,17,17,7],0x5,0x40,183⟩,
  ⟨[18,17,7],0x10400c60088004a000c,0xc0156005540000000000,182⟩,
  ⟨[18,18,17,7],0x5,0x40,189⟩,
  ⟨[19,18,17,7],0x5,0x40,189⟩]
def gateData12 : Array RowGate := #[
  ⟨[20,18,17,7],0x5,0x40,189⟩,
  ⟨[19,17,7],0x10400c60088004a000c,0x56401580055c0000000000,182⟩,
  ⟨[19,19,17,7],0x5,0x40,193⟩,
  ⟨[20,19,17,7],0x5,0x40,193⟩,
  ⟨[20,17,7],0xc500870049000b,0x15b005680000000000,182⟩,
  ⟨[20,20,17,7],0x4,0x40,196⟩,
  ⟨[21,17,7],0x9,0x0,182⟩,
  ⟨[22,17,7],0x9,0x0,182⟩,
  ⟨[23,17,7],0x8,0x0,182⟩,
  ⟨[24,17,7],0x8,0x0,182⟩,
  ⟨[25,17,7],0x8,0x0,182⟩,
  ⟨[26,17,7],0x8,0x0,182⟩,
  ⟨[18,7],0xc810c0300000000000000000000000000000000000000000bc30b050a46000000000000000000000000000000000a02098508c80809074a0000000000000000070106830645060705c9058b050d044f03910000000000000345030702c8028a024c020e0190011400920014,0x170006600170116600114003e080e4405200114103e1004c00190004c10190004c31651c07c00190804c501f0006440131c1100044000f0203300590001a00068001a0058cc02500588d1613809401603c57d015e00574000500014000500014000000570900500000c000000008000000004,101⟩,
  ⟨[18,18,7],0x10400c60088004a000c,0xc01680059c0000000000,204⟩,
  ⟨[18,18,18,7],0x5,0x40,205⟩,
  ⟨[19,18,18,7],0x5,0x40,205⟩]
def gateData13 : Array RowGate := #[
  ⟨[20,18,18,7],0x5,0x40,205⟩,
  ⟨[19,18,7],0x10300c500870049000b,0xc0003005a40000000000,204⟩,
  ⟨[19,19,18,7],0x5,0x40,209⟩,
  ⟨[20,19,18,7],0x4,0x40,209⟩,
  ⟨[20,18,7],0x9,0x0,204⟩,
  ⟨[21,18,7],0x9,0x0,204⟩,
  ⟨[22,18,7],0x8,0x0,204⟩,
  ⟨[23,18,7],0x8,0x0,204⟩,
  ⟨[24,18,7],0x8,0x0,204⟩,
  ⟨[25,18,7],0x8,0x0,204⟩,
  ⟨[26,18,7],0x7,0x0,204⟩,
  ⟨[19,7],0x9c5000000000000000000000000000000000982090408460788068a000000000000000000000642060405c60588054a04cc040e0350000000000000030102c302850247020901cb018e011000910013,0x12c004608064001f0006420340007c1019100d0001f0c0646038000d0101f14064805300038004a00068002500094016e2c0ec016d305b0d03b005ace16a3c010000400010000500014000500014000500000e00000000b000000007,101⟩,
  ⟨[19,19,7],0xc400860048000a,0x30000c0000000000,219⟩,
  ⟨[19,19,19,7],0x4,0x40,220⟩,
  ⟨[20,19,7],0x9,0x0,219⟩,
  ⟨[21,19,7],0x8,0x0,219⟩]
def gateData14 : Array RowGate := #[
  ⟨[22,19,7],0x8,0x0,219⟩,
  ⟨[23,19,7],0x8,0x0,219⟩,
  ⟨[24,19,7],0x8,0x0,219⟩,
  ⟨[25,19,7],0x7,0x0,219⟩,
  ⟨[26,19,7],0x7,0x0,219⟩,
  ⟨[20,7],0x244020601c8018a014c010e00900012,0x10000500014000500014000100000d00000000a,101⟩,
  ⟨[20,20,7],0x8,0x0,229⟩,
  ⟨[21,20,7],0x8,0x0,229⟩,
  ⟨[22,20,7],0x8,0x0,229⟩,
  ⟨[23,20,7],0x8,0x0,229⟩,
  ⟨[24,20,7],0x7,0x0,229⟩,
  ⟨[25,20,7],0x7,0x0,229⟩,
  ⟨[21,7],0x20301c501870149010b00cd008f0011,0x10000500014000500014000000000c,101⟩,
  ⟨[21,21,7],0x8,0x0,236⟩,
  ⟨[22,21,7],0x8,0x0,236⟩,
  ⟨[23,21,7],0x7,0x0,236⟩]
def gateData15 : Array RowGate := #[
  ⟨[24,21,7],0x7,0x0,236⟩,
  ⟨[25,21,7],0x7,0x0,236⟩,
  ⟨[22,7],0x1c501870149010b00cd008f0011,0x10000500014000500014000500000e,101⟩,
  ⟨[22,22,7],0x7,0x0,242⟩,
  ⟨[23,22,7],0x7,0x0,242⟩,
  ⟨[24,22,7],0x7,0x0,242⟩,
  ⟨[25,22,7],0x7,0x0,242⟩,
  ⟨[23,7],0x1c501870149010b00cd008f0011,0x100005000140005000140005000010,101⟩,
  ⟨[23,23,7],0x7,0x0,247⟩,
  ⟨[24,23,7],0x7,0x0,247⟩,
  ⟨[24,7],0x146010800ca008c004e0010,0x5000140005000140,101⟩,
  ⟨[24,24,7],0x6,0x0,250⟩,
  ⟨[25,7],0xd,0x0,101⟩,
  ⟨[26,7],0xd,0x0,101⟩,
  ⟨[27,7],0xc,0x0,101⟩,
  ⟨[28,7],0xc,0x0,101⟩]
def gateData16 : Array RowGate := #[
  ⟨[29,7],0xc,0x0,101⟩,
  ⟨[30,7],0xb,0x0,101⟩,
  ⟨[31,7],0xb,0x0,101⟩,
  ⟨[32,7],0xb,0x0,101⟩,
  ⟨[8],0x1cc31c871c491c0b000000000000000000000000000000001bc51b881b4a1b0c1acd00000000000000000000000000001a861a491a0b19cd198e195000000000000000000000190218c8188a184c17ce175016d31614000000000000000015c61589154b150d149014121354125611970000000000001148110a10cc104f0f920f130e550d970c990b9a00000b410b090acb0a4f09d10913085507960698059a04db03dd0387034a030e02d0025201d401960157011900db009c005e001f,0x199006600197006580195006500193001880054006480191006400068000dc00370063c018e006340079000fc018c340fc018b3c0fc0016400fc001424059218a0062401880017800470061cf04700619103f00058b1854c04400140c058d18454044001414058f1830060801810017801803811c017f405f9104700048f01400058601244050001620049301400058a012545f5801100050101630049717c005ec008800108017a381080179401080012245e1201600048b17750050001604048d0140005830123c5d97014000585012445d590140005870124c0500016240495174705cc0172000140171000140000400000000140000000000000000005c0016f000000,0⟩,
  ⟨[13,8],0x110300000000000000000000000000000000000010c1104310050f87000000000000000000000000000000000f430e850e470e090dca000000000000000000000d420d040cc60c880c0a0b4d0a8f09910000000000000941090408c70889084b07cd074f06910593049500000441040403c7034a030c02ce021001920114009600560017,0x39000e010170005c01b0086bc00130005c400c00038000c040b8402600134001a000b401ae040900054000900023006b4902c006b0b1ab3008c01aa346a4e01c006a0e1a73c035002b0069801a5006900028000a001a3300a001a2380d8006b2c044d00b00028100d20044f00b00028300d2804510040068401a000010019f08678019d00014000028670c0000066c2000000111000006693000000000,260⟩,
  ⟨[13,13,8],0x2820244020601c8018a010d009000500010,0xc00030000c00030000c0004006c87004006c4e000000000,261⟩,
  ⟨[13,13,13,8],0x10400c80049000b,0x60001b0001c0020180040,262⟩,
  ⟨[13,13,13,13,8],0x8200440006,0xc40029000080,263⟩,
  ⟨[13,13,13,13,13,8],0x3,0x40,264⟩,
  ⟨[14,13,13,13,13,8],0x3,0x40,264⟩,
  ⟨[14,13,13,13,8],0x430006,0x800049080080,263⟩,
  ⟨[14,14,13,13,13,8],0x3,0x80,267⟩,
  ⟨[15,13,13,13,8],0x5,0x80,263⟩,
  ⟨[16,13,13,13,8],0x5,0x80,263⟩,
  ⟨[17,13,13,13,8],0x4,0x40,263⟩]
def gateData17 : Array RowGate := #[
  ⟨[18,13,13,13,8],0x4,0x40,263⟩,
  ⟨[19,13,13,13,8],0x4,0x40,263⟩,
  ⟨[14,13,13,8],0x14300c60049000a,0x2f000240006080180007080040,262⟩,
  ⟨[14,14,13,13,8],0x430005,0x1e000080,274⟩,
  ⟨[14,14,14,13,13,8],0x2,0x40,275⟩,
  ⟨[15,14,13,13,8],0x5,0x80,274⟩,
  ⟨[16,14,13,13,8],0x4,0x40,274⟩,
  ⟨[17,14,13,13,8],0x4,0x40,274⟩,
  ⟨[18,14,13,13,8],0x4,0x80,274⟩,
  ⟨[15,13,13,8],0x10100c50047000a,0x9c0009000180007140040,262⟩,
  ⟨[15,15,13,13,8],0x4,0x80,281⟩,
  ⟨[16,15,13,13,8],0x4,0x80,281⟩,
  ⟨[17,15,13,13,8],0x4,0x80,281⟩,
  ⟨[18,15,13,13,8],0x4,0x80,281⟩,
  ⟨[16,13,13,8],0x10100c40047000a,0x168000f000240006080040,262⟩,
  ⟨[16,16,13,13,8],0x4,0x80,286⟩]
def gateData18 : Array RowGate := #[
  ⟨[17,16,13,13,8],0x4,0x80,286⟩,
  ⟨[18,16,13,13,8],0x4,0x80,286⟩,
  ⟨[17,13,13,8],0xc400460009,0x9c000f080240006100040,262⟩,
  ⟨[17,17,13,13,8],0x4,0x80,290⟩,
  ⟨[18,13,13,8],0x7,0x40,262⟩,
  ⟨[19,13,13,8],0x7,0x40,262⟩,
  ⟨[20,13,13,8],0x7,0x40,262⟩,
  ⟨[21,13,13,8],0x6,0x40,262⟩,
  ⟨[22,13,13,8],0x6,0x40,262⟩,
  ⟨[23,13,13,8],0x6,0x40,262⟩,
  ⟨[14,13,8],0x20201c50188010a00cc008e004e0010,0xc0003006d80004006d471b4006cc0000000000,261⟩,
  ⟨[14,14,13,8],0x14300c50047000a,0x3c0009080240006040180007040040,298⟩,
  ⟨[14,14,14,13,8],0x5,0x80,299⟩,
  ⟨[15,14,14,13,8],0x4,0x40,299⟩,
  ⟨[16,14,14,13,8],0x4,0x40,299⟩,
  ⟨[17,14,14,13,8],0x4,0x40,299⟩]
def gateData19 : Array RowGate := #[
  ⟨[18,14,14,13,8],0x4,0x40,299⟩,
  ⟨[15,14,13,8],0x10100c40047000a,0x9c0009000180007100040,298⟩,
  ⟨[15,15,14,13,8],0x4,0x80,305⟩,
  ⟨[16,15,14,13,8],0x4,0x80,305⟩,
  ⟨[17,15,14,13,8],0x4,0x80,305⟩,
  ⟨[18,15,14,13,8],0x4,0x80,305⟩,
  ⟨[16,14,13,8],0xc400460009,0x3c00090c0240006040040,298⟩,
  ⟨[16,16,14,13,8],0x4,0x80,310⟩,
  ⟨[17,16,14,13,8],0x4,0x80,310⟩,
  ⟨[17,14,13,8],0xc400460008,0x9c000f0402400060c0040,298⟩,
  ⟨[17,17,14,13,8],0x3,0x40,313⟩,
  ⟨[18,14,13,8],0x7,0x40,298⟩,
  ⟨[19,14,13,8],0x7,0x40,298⟩,
  ⟨[20,14,13,8],0x6,0x40,298⟩,
  ⟨[21,14,13,8],0x6,0x40,298⟩,
  ⟨[22,14,13,8],0x6,0x40,298⟩]
def gateData20 : Array RowGate := #[
  ⟨[23,14,13,8],0x6,0x40,298⟩,
  ⟨[15,13,8],0x241020401c70189010b008e004e000f,0x40000c00030000c0004006e07000006dc6000000000,261⟩,
  ⟨[15,15,13,8],0xc400460009,0x2400060c01800070c0040,321⟩,
  ⟨[15,15,15,13,8],0x4,0x80,322⟩,
  ⟨[16,15,15,13,8],0x4,0x80,322⟩,
  ⟨[17,15,15,13,8],0x4,0x80,322⟩,
  ⟨[16,15,13,8],0x8400460009,0xf000242006000040,321⟩,
  ⟨[16,16,15,13,8],0x4,0x80,326⟩,
  ⟨[17,16,15,13,8],0x3,0x40,326⟩,
  ⟨[17,15,13,8],0xc400460008,0x2f000240006080040,321⟩,
  ⟨[17,17,15,13,8],0x3,0x40,329⟩,
  ⟨[18,15,13,8],0x7,0x40,321⟩,
  ⟨[19,15,13,8],0x6,0x40,321⟩,
  ⟨[20,15,13,8],0x6,0x40,321⟩,
  ⟨[21,15,13,8],0x6,0x40,321⟩,
  ⟨[22,15,13,8],0x6,0x40,321⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,13,8],0x20301c70189010b00cd004d000e,0xc01bc006ec0000006e851b9000000000040000,261⟩,
  ⟨[16,16,13,8],0xc400460008,0x3c0009040180007140040,336⟩,
  ⟨[16,16,16,13,8],0x3,0x40,337⟩,
  ⟨[17,16,16,13,8],0x3,0x40,337⟩,
  ⟨[17,16,13,8],0x7,0x40,336⟩,
  ⟨[18,16,13,8],0x6,0x40,336⟩,
  ⟨[19,16,13,8],0x6,0x40,336⟩,
  ⟨[20,16,13,8],0x6,0x40,336⟩,
  ⟨[21,16,13,8],0x6,0x40,336⟩,
  ⟨[22,16,13,8],0x5,0x40,336⟩,
  ⟨[17,13,8],0x143010500c70089004b000d,0x4000100004000000000000000,261⟩,
  ⟨[17,17,13,8],0x6,0x40,346⟩,
  ⟨[18,17,13,8],0x6,0x40,346⟩,
  ⟨[19,17,13,8],0x6,0x40,346⟩,
  ⟨[20,17,13,8],0x6,0x40,346⟩,
  ⟨[21,17,13,8],0x5,0x40,346⟩]
def gateData22 : Array RowGate := #[
  ⟨[22,17,13,8],0x5,0x40,346⟩,
  ⟨[18,13,8],0x143010500c70089004b000d,0x4000100004000000000000000,261⟩,
  ⟨[18,18,13,8],0x6,0x40,353⟩,
  ⟨[19,18,13,8],0x6,0x40,353⟩,
  ⟨[20,18,13,8],0x5,0x40,353⟩,
  ⟨[21,18,13,8],0x5,0x40,353⟩,
  ⟨[19,13,8],0x10400c60088004a000c,0x100004000000000000000,261⟩,
  ⟨[19,19,13,8],0x5,0x40,358⟩,
  ⟨[20,19,13,8],0x5,0x40,358⟩,
  ⟨[21,19,13,8],0x5,0x40,358⟩,
  ⟨[20,13,8],0x10400c60088004a000c,0x100004000000000000000,261⟩,
  ⟨[20,20,13,8],0x5,0x40,362⟩,
  ⟨[21,20,13,8],0x5,0x40,362⟩,
  ⟨[21,13,8],0xa,0x0,261⟩,
  ⟨[22,13,8],0x9,0x0,261⟩,
  ⟨[23,13,8],0x9,0x0,261⟩]
def gateData23 : Array RowGate := #[
  ⟨[24,13,8],0x9,0x0,261⟩,
  ⟨[25,13,8],0x9,0x0,261⟩,
  ⟨[26,13,8],0x8,0x0,261⟩,
  ⟨[27,13,8],0x8,0x0,261⟩,
  ⟨[14,8],0xf0200000000000000000000000000000000000000000ec20e440d86000000000000000000000000000000000d020cc40c860c480c090000000000000000000000000bc30b850b470ac90a4b09cd090f000000000000000008c308850848080a078c070e0651055204540000040103c303860348030b02cd028f01d10114009500550017,0x11801cf0007c01ce0c0d0001f0406450150003810440011000440009401cd0008c01cc0009801cb2007001ca2809801c93008401c83471ce0280018801c600090002400714b02400710d0240070cf1c24002c000a18130b00d30030000b04028800d3801001c1000a800080070001bf006f800000000080003c0000000086f51000000004000000000,260⟩,
  ⟨[14,14,8],0x20201c401870149010b00ce004e0010,0xc00030074c01d20074401d00000000001c0000,372⟩,
  ⟨[14,14,14,8],0xc200840047000a,0x3c0009040180007000040,373⟩,
  ⟨[14,14,14,14,8],0x4,0x40,374⟩,
  ⟨[15,14,14,14,8],0x4,0x80,374⟩,
  ⟨[16,14,14,14,8],0x4,0x80,374⟩,
  ⟨[17,14,14,14,8],0x4,0x80,374⟩,
  ⟨[18,14,14,14,8],0x4,0x80,374⟩,
  ⟨[15,14,14,8],0xc400460009,0x2400060c01800070c0040,373⟩,
  ⟨[15,15,14,14,8],0x4,0x80,380⟩,
  ⟨[16,15,14,14,8],0x4,0x80,380⟩,
  ⟨[17,15,14,14,8],0x4,0x80,380⟩]
def gateData24 : Array RowGate := #[
  ⟨[16,14,14,8],0x8400460009,0xf000242006000040,373⟩,
  ⟨[16,16,14,14,8],0x4,0x80,384⟩,
  ⟨[17,16,14,14,8],0x3,0x40,384⟩,
  ⟨[17,14,14,8],0xc400460008,0x2f000240006080040,373⟩,
  ⟨[17,17,14,14,8],0x3,0x40,387⟩,
  ⟨[18,14,14,8],0x7,0x40,373⟩,
  ⟨[19,14,14,8],0x6,0x40,373⟩,
  ⟨[20,14,14,8],0x6,0x40,373⟩,
  ⟨[21,14,14,8],0x6,0x40,373⟩,
  ⟨[22,14,14,8],0x6,0x40,373⟩,
  ⟨[15,14,8],0x20301c60188010b008d004d000f,0xc00030000c000000754200400750b000000000,372⟩,
  ⟨[15,15,14,8],0x10400860009,0x90001820060001c2001000044,394⟩,
  ⟨[15,15,15,14,8],0x4,0x80,395⟩,
  ⟨[16,15,15,14,8],0x4,0x80,395⟩,
  ⟨[17,15,15,14,8],0x3,0x40,395⟩,
  ⟨[16,15,14,8],0xc400460008,0x3c0057040180007140040,394⟩]
def gateData25 : Array RowGate := #[
  ⟨[16,16,15,14,8],0x3,0x40,399⟩,
  ⟨[17,16,15,14,8],0x3,0x40,399⟩,
  ⟨[17,15,14,8],0x7,0x40,394⟩,
  ⟨[18,15,14,8],0x6,0x40,394⟩,
  ⟨[19,15,14,8],0x6,0x40,394⟩,
  ⟨[20,15,14,8],0x6,0x40,394⟩,
  ⟨[21,15,14,8],0x6,0x40,394⟩,
  ⟨[22,15,14,8],0x5,0x40,394⟩,
  ⟨[16,14,8],0x1810144010800ca008c004c000d,0x1000040076001d7007580000000000,372⟩,
  ⟨[16,16,14,8],0xc300450007,0x9000180007100040,408⟩,
  ⟨[16,16,16,14,8],0x3,0x40,409⟩,
  ⟨[17,16,14,8],0x6,0x40,408⟩,
  ⟨[18,16,14,8],0x6,0x40,408⟩,
  ⟨[19,16,14,8],0x6,0x40,408⟩,
  ⟨[20,16,14,8],0x6,0x40,408⟩,
  ⟨[21,16,14,8],0x5,0x40,408⟩]
def gateData26 : Array RowGate := #[
  ⟨[22,16,14,8],0x5,0x40,408⟩,
  ⟨[17,14,8],0x183014501070089004b000d,0x1000040000c0000000006000000000,372⟩,
  ⟨[17,17,14,8],0x6,0x40,417⟩,
  ⟨[18,17,14,8],0x6,0x40,417⟩,
  ⟨[19,17,14,8],0x6,0x40,417⟩,
  ⟨[20,17,14,8],0x5,0x40,417⟩,
  ⟨[21,17,14,8],0x5,0x40,417⟩,
  ⟨[18,14,8],0x1830145010700c9004b000d,0x1000040000c0004000000000140000,372⟩,
  ⟨[18,18,14,8],0x6,0x40,423⟩,
  ⟨[19,18,14,8],0x5,0x40,423⟩,
  ⟨[20,18,14,8],0x5,0x40,423⟩,
  ⟨[21,18,14,8],0x5,0x40,423⟩,
  ⟨[19,14,8],0x10400c60088004a000c,0x100003000100000000000,372⟩,
  ⟨[19,19,14,8],0x5,0x40,428⟩,
  ⟨[20,19,14,8],0x5,0x40,428⟩,
  ⟨[21,19,14,8],0x5,0x40,428⟩]
def gateData27 : Array RowGate := #[
  ⟨[20,14,8],0x10400c60088004a000c,0x100003000100000000000,372⟩,
  ⟨[20,20,14,8],0x5,0x40,432⟩,
  ⟨[21,14,8],0x9,0x0,372⟩,
  ⟨[22,14,8],0x9,0x0,372⟩,
  ⟨[23,14,8],0x9,0x0,372⟩,
  ⟨[24,14,8],0x9,0x0,372⟩,
  ⟨[25,14,8],0x8,0x0,372⟩,
  ⟨[26,14,8],0x8,0x0,372⟩,
  ⟨[27,14,8],0x8,0x0,372⟩,
  ⟨[15,8],0xd830cc50000000000000000000000000000000000000c820c450c070b480000000000000000000000000ac20a840a460a08098a090c084e0000000000000000080207c50787074906cb064d05cf051104130000000003c303850348030a028d020e01900113009400540016,0x39007a8203e000e41038100e8005f007a400190004c30171c13401e80407000260079c002100798903300794b01a00790c1e3340b400540015001e20008c01e1280b001e03008c01df38070004c3c035000c0002c600a3003521de000a801dd0002000000077060040076c800000768600000764a000000008000000000,260⟩,
  ⟨[15,15,8],0x20301c60188010a00cc004d000f,0x7b801ed002280000007b021eb000000000080000,441⟩,
  ⟨[15,15,15,8],0x10400860009,0x90001810060001c1001000043,442⟩,
  ⟨[15,15,15,15,8],0x4,0x80,443⟩,
  ⟨[16,15,15,15,8],0x3,0x40,443⟩,
  ⟨[17,15,15,15,8],0x3,0x40,443⟩,
  ⟨[16,15,15,8],0xc300450007,0x9000180007100040,442⟩]
def gateData28 : Array RowGate := #[
  ⟨[16,16,15,15,8],0x3,0x40,447⟩,
  ⟨[17,15,15,8],0x6,0x40,442⟩,
  ⟨[18,15,15,8],0x6,0x40,442⟩,
  ⟨[19,15,15,8],0x6,0x40,442⟩,
  ⟨[20,15,15,8],0x6,0x40,442⟩,
  ⟨[21,15,15,8],0x5,0x40,442⟩,
  ⟨[22,15,15,8],0x5,0x40,442⟩,
  ⟨[16,15,8],0x1c101840146010900cc004c000d,0x30000c0003007c001ef000000000140000,441⟩,
  ⟨[16,16,15,8],0xc300450007,0x180001800070c0040,455⟩,
  ⟨[16,16,16,15,8],0x3,0x40,456⟩,
  ⟨[17,16,15,8],0x6,0x40,455⟩,
  ⟨[18,16,15,8],0x6,0x40,455⟩,
  ⟨[19,16,15,8],0x6,0x40,455⟩,
  ⟨[20,16,15,8],0x5,0x40,455⟩,
  ⟨[21,16,15,8],0x5,0x40,455⟩,
  ⟨[17,15,8],0x143010500c70089004b000d,0x30000c0003000100000000000,441⟩]
def gateData29 : Array RowGate := #[
  ⟨[17,17,15,8],0x6,0x40,463⟩,
  ⟨[18,17,15,8],0x6,0x40,463⟩,
  ⟨[19,17,15,8],0x5,0x40,463⟩,
  ⟨[20,17,15,8],0x5,0x40,463⟩,
  ⟨[21,17,15,8],0x5,0x40,463⟩,
  ⟨[18,15,8],0x10400c60088004a000c,0xc0003000100000000000,441⟩,
  ⟨[18,18,15,8],0x5,0x40,469⟩,
  ⟨[19,18,15,8],0x5,0x40,469⟩,
  ⟨[20,18,15,8],0x5,0x40,469⟩,
  ⟨[21,18,15,8],0x5,0x40,469⟩,
  ⟨[19,15,8],0x10400c60088004a000c,0xc0003000100000000000,441⟩,
  ⟨[19,19,15,8],0x5,0x40,474⟩,
  ⟨[20,19,15,8],0x5,0x40,474⟩,
  ⟨[20,15,8],0x10400c60088004a000c,0xc0003000100000000000,441⟩,
  ⟨[20,20,15,8],0x5,0x40,477⟩,
  ⟨[21,15,8],0x9,0x0,441⟩]
def gateData30 : Array RowGate := #[
  ⟨[22,15,8],0x9,0x0,441⟩,
  ⟨[23,15,8],0x9,0x0,441⟩,
  ⟨[24,15,8],0x8,0x0,441⟩,
  ⟨[25,15,8],0x8,0x0,441⟩,
  ⟨[26,15,8],0x8,0x0,441⟩,
  ⟨[27,15,8],0x8,0x0,441⟩,
  ⟨[16,8],0xdc20d440000000000000000000000000000000000000cc20c840c460b8700000000000000000000000000000b420ac40a0709c8098a084c0000000000000000080207c40786074806ca064c05ce05100492000000000442040503c70389030c028e0210015200d400530015,0x2020011800520816402010480001ff000d0001f08064600e00054000e08054000e107f8604a0012800130005c1015147f4a1fc2c08c00230015401fb0009801fa2407001f92c09801f83408401f7387d8f021000290004007d401f4000200000007cc1000007c84000007c4100000000a000400000000300000000040000,260⟩,
  ⟨[16,16,8],0x1810144010700c9008b004c000d,0xc00030081402040080c0000000000,486⟩,
  ⟨[16,16,16,8],0xc300450007,0x240006080180007080040,487⟩,
  ⟨[16,16,16,16,8],0x3,0x40,488⟩,
  ⟨[17,16,16,8],0x6,0x40,487⟩,
  ⟨[18,16,16,8],0x6,0x40,487⟩,
  ⟨[19,16,16,8],0x5,0x40,487⟩,
  ⟨[20,16,16,8],0x5,0x40,487⟩,
  ⟨[21,16,16,8],0x5,0x40,487⟩,
  ⟨[17,16,8],0x142010400c60088004a000c,0x30000c0003000100000000000,486⟩]
def gateData31 : Array RowGate := #[
  ⟨[17,17,16,8],0x6,0x40,495⟩,
  ⟨[18,17,16,8],0x5,0x40,495⟩,
  ⟨[19,17,16,8],0x5,0x40,495⟩,
  ⟨[20,17,16,8],0x5,0x40,495⟩,
  ⟨[21,17,16,8],0x5,0x40,495⟩,
  ⟨[18,16,8],0x10400c60088004a000c,0xc00030000c0000000000,486⟩,
  ⟨[18,18,16,8],0x5,0x40,501⟩,
  ⟨[19,18,16,8],0x5,0x40,501⟩,
  ⟨[20,18,16,8],0x5,0x40,501⟩,
  ⟨[19,16,8],0x10400c60088004a000c,0x8200207008180000000000,486⟩,
  ⟨[19,19,16,8],0x5,0x40,505⟩,
  ⟨[20,19,16,8],0x5,0x40,505⟩,
  ⟨[20,16,8],0xc500870049000b,0x30000c0000000000,486⟩,
  ⟨[20,20,16,8],0x4,0x40,508⟩,
  ⟨[21,16,8],0x9,0x0,486⟩,
  ⟨[22,16,8],0x9,0x0,486⟩]
def gateData32 : Array RowGate := #[
  ⟨[23,16,8],0x8,0x0,486⟩,
  ⟨[24,16,8],0x8,0x0,486⟩,
  ⟨[25,16,8],0x8,0x0,486⟩,
  ⟨[26,16,8],0x8,0x0,486⟩,
  ⟨[17,8],0xc810c0300000000000000000000000000000000000000000bc30b850ac6000000000000000000000000000000000a820a0509080849078a0000000000000000074106c3068506470609058b050d044f03910000000000000342030502c70289024c020e019000d300520014,0x8500056001802213008480039000e020341405c00170005440130005c20151884470130005c40152006400130805c603c000f0002e08098006a00098002100840a0210083cc01a00838d20d38068020c3c82d0004000a8000500014020a00824000500000c000000008000380000000100000,260⟩,
  ⟨[17,17,8],0x10400c60088004a000c,0xc0216008540000000000,516⟩,
  ⟨[17,17,17,8],0x5,0x40,517⟩,
  ⟨[18,17,17,8],0x5,0x40,517⟩,
  ⟨[19,17,17,8],0x5,0x40,517⟩,
  ⟨[20,17,17,8],0x5,0x40,517⟩,
  ⟨[18,17,8],0x10400c60088004a000c,0xc02180085c0000000000,516⟩,
  ⟨[18,18,17,8],0x5,0x40,522⟩,
  ⟨[19,18,17,8],0x5,0x40,522⟩,
  ⟨[20,18,17,8],0x5,0x40,522⟩,
  ⟨[19,17,8],0x10300c500870049000b,0xc0003008640000000000,516⟩,
  ⟨[19,19,17,8],0x5,0x40,526⟩]
def gateData33 : Array RowGate := #[
  ⟨[20,19,17,8],0x4,0x40,526⟩,
  ⟨[20,17,8],0x9,0x0,516⟩,
  ⟨[21,17,8],0x9,0x0,516⟩,
  ⟨[22,17,8],0x8,0x0,516⟩,
  ⟨[23,17,8],0x8,0x0,516⟩,
  ⟨[24,17,8],0x8,0x0,516⟩,
  ⟨[25,17,8],0x8,0x0,516⟩,
  ⟨[26,17,8],0x7,0x0,516⟩,
  ⟨[18,8],0xb42000000000000000000000000000000000000000000000a840a050000000000000000000000000000000009c20944088707c8070a000000000000000000000682060405c60588054a04cc040e0350000000000000030102c402870249020b01cd018f011000910013,0x5c00114003e0487c3045000f8307a0004c003a0c06400130805c601f0006410131007c00190c04c6044000f0100c000f02033000cc003300068021e2c094021d30870d0250086ce21a3c0100004000a8000800020000800020000000000b000000007000000003,260⟩,
  ⟨[18,18,8],0x10300c500870049000b,0xc0221008800000000000,536⟩,
  ⟨[18,18,18,8],0x5,0x40,537⟩,
  ⟨[19,18,18,8],0x5,0x40,537⟩,
  ⟨[20,18,18,8],0x4,0x40,537⟩,
  ⟨[19,18,8],0xc400860048000a,0x30000c0000000000,536⟩,
  ⟨[19,19,18,8],0x4,0x40,541⟩,
  ⟨[20,18,8],0x9,0x0,536⟩]
def gateData34 : Array RowGate := #[
  ⟨[21,18,8],0x8,0x0,536⟩,
  ⟨[22,18,8],0x8,0x0,536⟩,
  ⟨[23,18,8],0x8,0x0,536⟩,
  ⟨[24,18,8],0x8,0x0,536⟩,
  ⟨[25,18,8],0x7,0x0,536⟩,
  ⟨[26,18,8],0x7,0x0,536⟩,
  ⟨[19,8],0x8840000000000000000000000000000000000000803078506c706090000000000000000000005c10583050504c70489044b03cd030f000000000000000002c202850247020a01cc018e011000900012,0x4b00118101f0022c101f0006430340007c2019140d0001f10064705300038001500038104a00068004a000940224300ec022334888e00400010000500020000500014000500000d00000000a000000006,260⟩,
  ⟨[19,19,8],0xc400860048000a,0x226008940000000000,550⟩,
  ⟨[19,19,19,8],0x4,0x40,551⟩,
  ⟨[20,19,8],0x8,0x0,550⟩,
  ⟨[21,19,8],0x8,0x0,550⟩,
  ⟨[22,19,8],0x8,0x0,550⟩,
  ⟨[23,19,8],0x8,0x0,550⟩,
  ⟨[24,19,8],0x7,0x0,550⟩,
  ⟨[25,19,8],0x7,0x0,550⟩,
  ⟨[20,8],0x243020501c70189014b010d008f0011,0x400014000500014000000000c000000009,260⟩]
def gateData35 : Array RowGate := #[
  ⟨[20,20,8],0x8,0x0,559⟩,
  ⟨[21,20,8],0x8,0x0,559⟩,
  ⟨[22,20,8],0x8,0x0,559⟩,
  ⟨[23,20,8],0x7,0x0,559⟩,
  ⟨[24,20,8],0x7,0x0,559⟩,
  ⟨[25,20,8],0x7,0x0,559⟩,
  ⟨[21,8],0x243020501c70189014b010d008f0011,0x400014000500014000500000e00000000b,260⟩,
  ⟨[21,21,8],0x8,0x0,566⟩,
  ⟨[22,21,8],0x7,0x0,566⟩,
  ⟨[23,21,8],0x7,0x0,566⟩,
  ⟨[24,21,8],0x7,0x0,566⟩,
  ⟨[25,21,8],0x7,0x0,566⟩,
  ⟨[22,8],0x1c501870149010b00cd008f0011,0x10000500014000500014000000000d,260⟩,
  ⟨[22,22,8],0x7,0x0,572⟩,
  ⟨[23,22,8],0x7,0x0,572⟩,
  ⟨[24,22,8],0x7,0x0,572⟩]
def gateData36 : Array RowGate := #[
  ⟨[23,8],0x1c401860148010a00cc008e0010,0x14000500014000500000f,260⟩,
  ⟨[23,23,8],0x7,0x0,576⟩,
  ⟨[24,23,8],0x6,0x0,576⟩,
  ⟨[24,8],0x145010700c9008b004d000f,0x140005000140,260⟩,
  ⟨[24,24,8],0x6,0x0,579⟩,
  ⟨[25,8],0xd,0x0,260⟩,
  ⟨[26,8],0xc,0x0,260⟩,
  ⟨[27,8],0xc,0x0,260⟩,
  ⟨[28,8],0xc,0x0,260⟩,
  ⟨[29,8],0xb,0x0,260⟩,
  ⟨[30,8],0xb,0x0,260⟩,
  ⟨[31,8],0xb,0x0,260⟩,
  ⟨[32,8],0xa,0x0,260⟩,
  ⟨[9],0x1c021bc51b871b49000000000000000000000000000000001b041ac61a881a4a1a0c000000000000000000000000000019c519871949190b18cd188f000000000000000000001841180617c8178a174c170e16911612000000000000000015c515881549150b14ce14501392129511970000000000001146110910ca108d10100f520ed40e160d180bda000000000b880b4a0b0d0a900a120954089607970699059b049c0446040803cd038f0311029302150197011900da009c005d001e,0x950025300948025100940024f00938024d001a8024c0092c024a009240055000b002480091c0246009140062000dc00360091100360090d1242009040240001e4003f000dc023f3c0dc023e408f5103700230c014348f1400d0004470143c8ed623a008e40238008dc003f008d8f03f008d50234440fc00163c04400141c05910110005090164c8cd700d0004420142c0595232648c4023000178005e008bcf04700049004700058801248050001628049401100050101630049601100050301638049801100050501640049a011000507016488b9b22d008b0022b000140005008a9000500000c000000003000008a52000008a0c0000089c0000000000,0⟩,
  ⟨[12,9],0x11811103000000000000000000000000000000000000000010c210841006000000000000000000000000000000000f830f050e470e090d8c000000000000000000000d410d030cc60c880c4a0bcd0b4f0a1100000000000009c109830946090908cb088d07cf0692055404550000040103c403860349030b02cd021001920114009600570018,0x4c00190004c100e00038001500038200b00028100b00028300b0002852641810c001c0098cb262000a00261000a00028000a00260300d8025f3802c000a08034925e3c9750032000c00079000c00030000c0003700050c25c3803400111c050e05b4096d100a00034101124051005b44028000d0c044b0144896802590096000080002000080000000001095ce00000958d00000954e00000000a000000000,589⟩,
  ⟨[12,12,9],0x241020401c60188014b010d00d000510012,0x3009a402680000c0267009980265000000004040000,590⟩]
def gateData37 : Array RowGate := #[
  ⟨[12,12,12,9],0x141010500c9004a000d,0xf0006c001d0001c00200c0040,591⟩,
  ⟨[12,12,12,12,9],0x8300450007,0xc40029000080,592⟩,
  ⟨[12,12,12,12,12,9],0x3,0x40,593⟩,
  ⟨[13,12,12,12,12,9],0x3,0x40,593⟩,
  ⟨[14,12,12,12,12,9],0x3,0x40,593⟩,
  ⟨[15,12,12,12,12,9],0x3,0x40,593⟩,
  ⟨[13,12,12,12,9],0x8200440007,0x78001e000080,592⟩,
  ⟨[13,13,12,12,12,9],0x3,0x40,598⟩,
  ⟨[14,13,12,12,12,9],0x3,0x80,598⟩,
  ⟨[15,13,12,12,12,9],0x3,0x80,598⟩,
  ⟨[14,12,12,12,9],0x8200440007,0x234001e000080,592⟩,
  ⟨[14,14,12,12,12,9],0x3,0x40,602⟩,
  ⟨[15,14,12,12,12,9],0x3,0x80,602⟩,
  ⟨[15,12,12,12,9],0x5,0x80,592⟩,
  ⟨[16,12,12,12,9],0x5,0x80,592⟩,
  ⟨[17,12,12,12,9],0x5,0x80,592⟩]
def gateData38 : Array RowGate := #[
  ⟨[18,12,12,12,9],0x5,0x80,592⟩,
  ⟨[19,12,12,12,9],0x4,0x40,592⟩,
  ⟨[13,12,12,9],0x10400c8004a000c,0x60001b0001c00201c0040,591⟩,
  ⟨[13,13,12,12,9],0x8200440007,0xc40031000080,610⟩,
  ⟨[13,13,13,12,12,9],0x3,0x40,611⟩,
  ⟨[14,13,13,12,12,9],0x3,0x40,611⟩,
  ⟨[15,13,13,12,12,9],0x3,0x80,611⟩,
  ⟨[14,13,12,12,9],0x8100440007,0x1c0031000080,610⟩,
  ⟨[14,14,13,12,12,9],0x3,0x80,615⟩,
  ⟨[15,13,12,12,9],0x5,0x80,610⟩,
  ⟨[16,13,12,12,9],0x5,0x80,610⟩,
  ⟨[17,13,12,12,9],0x5,0x80,610⟩,
  ⟨[18,13,12,12,9],0x4,0x40,610⟩,
  ⟨[19,13,12,12,9],0x4,0x40,610⟩,
  ⟨[14,12,12,9],0x10300860049000b,0xbc000900018301b000040,591⟩,
  ⟨[14,14,12,12,9],0x430006,0x1e000080,622⟩]
def gateData39 : Array RowGate := #[
  ⟨[14,14,14,12,12,9],0x3,0x80,623⟩,
  ⟨[15,14,12,12,9],0x5,0x80,622⟩,
  ⟨[16,14,12,12,9],0x5,0x80,622⟩,
  ⟨[17,14,12,12,9],0x4,0x80,622⟩,
  ⟨[18,14,12,12,9],0x4,0x80,622⟩,
  ⟨[19,14,12,12,9],0x4,0x80,622⟩,
  ⟨[15,12,12,9],0x14100c50047000a,0x270003c0009040180007180040,591⟩,
  ⟨[15,15,12,12,9],0x5,0x80,630⟩,
  ⟨[16,15,12,12,9],0x4,0x80,630⟩,
  ⟨[17,15,12,12,9],0x4,0x80,630⟩,
  ⟨[18,15,12,12,9],0x4,0x80,630⟩,
  ⟨[16,12,12,9],0xc50047000a,0x2f0002400060c0040,591⟩,
  ⟨[16,16,12,12,9],0x4,0xd40,635⟩,
  ⟨[17,16,12,12,9],0x4,0xd40,635⟩,
  ⟨[18,16,12,12,9],0x4,0xd40,635⟩,
  ⟨[17,12,12,9],0xc40046000a,0x9c000f0c0240006140040,591⟩]
def gateData40 : Array RowGate := #[
  ⟨[17,17,12,12,9],0x4,0xd40,639⟩,
  ⟨[18,17,12,12,9],0x4,0xd40,639⟩,
  ⟨[18,12,12,9],0x7,0x40,591⟩,
  ⟨[19,12,12,9],0x7,0x40,591⟩,
  ⟨[20,12,12,9],0x7,0x40,591⟩,
  ⟨[21,12,12,9],0x7,0x40,591⟩,
  ⟨[22,12,12,9],0x6,0x40,591⟩,
  ⟨[23,12,12,9],0x6,0x40,591⟩,
  ⟨[13,12,9],0x2810243020501c8018a014d00cf00510010,0xc00030000c00030000c026a000100004340000004180000,590⟩,
  ⟨[13,13,12,9],0x14400c80049000b,0x180006c00631c01c0020180040,648⟩,
  ⟨[13,13,13,12,9],0x8200440006,0xc40029000080,649⟩,
  ⟨[13,13,13,13,12,9],0x3,0x40,650⟩,
  ⟨[14,13,13,13,12,9],0x3,0x40,650⟩,
  ⟨[14,13,13,12,9],0x430006,0x800049080080,649⟩,
  ⟨[14,14,13,13,12,9],0x3,0x80,653⟩,
  ⟨[15,13,13,12,9],0x5,0x80,649⟩]
def gateData41 : Array RowGate := #[
  ⟨[16,13,13,12,9],0x5,0x80,649⟩,
  ⟨[17,13,13,12,9],0x4,0x40,649⟩,
  ⟨[18,13,13,12,9],0x4,0x40,649⟩,
  ⟨[19,13,13,12,9],0x4,0x40,649⟩,
  ⟨[14,13,12,9],0xc300860049000a,0x2f00060001b000040,648⟩,
  ⟨[14,14,13,12,9],0x430005,0x1e000080,660⟩,
  ⟨[14,14,14,13,12,9],0x2,0x40,661⟩,
  ⟨[15,14,13,12,9],0x5,0x80,660⟩,
  ⟨[16,14,13,12,9],0x4,0x40,660⟩,
  ⟨[17,14,13,12,9],0x4,0x40,660⟩,
  ⟨[18,14,13,12,9],0x4,0x80,660⟩,
  ⟨[15,13,12,9],0x10100c50047000a,0x9c0018000180007140040,648⟩,
  ⟨[15,15,13,12,9],0x4,0x80,667⟩,
  ⟨[16,15,13,12,9],0x4,0x80,667⟩,
  ⟨[17,15,13,12,9],0x4,0x80,667⟩,
  ⟨[18,15,13,12,9],0x4,0x80,667⟩]
def gateData42 : Array RowGate := #[
  ⟨[16,13,12,9],0x10100c40047000a,0x168000f000240006080040,648⟩,
  ⟨[16,16,13,12,9],0x4,0x80,672⟩,
  ⟨[17,16,13,12,9],0x4,0x80,672⟩,
  ⟨[18,16,13,12,9],0x4,0x80,672⟩,
  ⟨[17,13,12,9],0xc400460009,0x9c000f080240006100040,648⟩,
  ⟨[17,17,13,12,9],0x4,0x80,676⟩,
  ⟨[18,13,12,9],0x7,0x40,648⟩,
  ⟨[19,13,12,9],0x7,0x40,648⟩,
  ⟨[20,13,12,9],0x7,0x40,648⟩,
  ⟨[21,13,12,9],0x6,0x40,648⟩,
  ⟨[22,13,12,9],0x6,0x40,648⟩,
  ⟨[23,13,12,9],0x6,0x40,648⟩,
  ⟨[14,12,9],0x20201c501870149010c00cf004e0010,0xc026d0000c0003009b0026b000000000040000,590⟩,
  ⟨[14,14,12,9],0x14100c50047000a,0xf000240006040180007040040,684⟩,
  ⟨[14,14,14,12,9],0x5,0x80,685⟩,
  ⟨[15,14,14,12,9],0x4,0x80,685⟩]
def gateData43 : Array RowGate := #[
  ⟨[16,14,14,12,9],0x4,0x80,685⟩,
  ⟨[17,14,14,12,9],0x4,0x80,685⟩,
  ⟨[18,14,14,12,9],0x4,0x80,685⟩,
  ⟨[15,14,12,9],0x10100c40047000a,0x9c0009000180007100040,684⟩,
  ⟨[15,15,14,12,9],0x4,0x80,691⟩,
  ⟨[16,15,14,12,9],0x4,0x80,691⟩,
  ⟨[17,15,14,12,9],0x4,0x80,691⟩,
  ⟨[18,15,14,12,9],0x4,0x80,691⟩,
  ⟨[16,14,12,9],0xc400460009,0x3c00090c0240006040040,684⟩,
  ⟨[16,16,14,12,9],0x4,0x80,696⟩,
  ⟨[17,16,14,12,9],0x4,0x80,696⟩,
  ⟨[17,14,12,9],0xc400460008,0x7b0002400060c0040,684⟩,
  ⟨[17,17,14,12,9],0x3,0x40,699⟩,
  ⟨[18,14,12,9],0x7,0x40,684⟩,
  ⟨[19,14,12,9],0x7,0x40,684⟩,
  ⟨[20,14,12,9],0x6,0x40,684⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,14,12,9],0x6,0x40,684⟩,
  ⟨[22,14,12,9],0x6,0x40,684⟩,
  ⟨[23,14,12,9],0x6,0x40,684⟩,
  ⟨[15,12,9],0x20101c401870149010b00ce004e000f,0xc00030000c00030000c026e000000000100000,590⟩,
  ⟨[15,15,12,9],0xc400460009,0x2400060c01800070c0040,707⟩,
  ⟨[15,15,15,12,9],0x4,0x80,708⟩,
  ⟨[16,15,15,12,9],0x4,0x80,708⟩,
  ⟨[17,15,15,12,9],0x4,0x80,708⟩,
  ⟨[16,15,12,9],0x8400460009,0xf000242006000040,707⟩,
  ⟨[16,16,15,12,9],0x4,0x80,712⟩,
  ⟨[17,16,15,12,9],0x3,0x40,712⟩,
  ⟨[17,15,12,9],0xc400460008,0x2f000240006080040,707⟩,
  ⟨[17,17,15,12,9],0x3,0x40,715⟩,
  ⟨[18,15,12,9],0x7,0x40,707⟩,
  ⟨[19,15,12,9],0x6,0x40,707⟩,
  ⟨[20,15,12,9],0x6,0x40,707⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,15,12,9],0x6,0x40,707⟩,
  ⟨[22,15,12,9],0x6,0x40,707⟩,
  ⟨[16,12,9],0x1c301850148010b00ce004d000e,0x30000c0003009c0026f0000000001c0000,590⟩,
  ⟨[16,16,12,9],0xc400460008,0x2f000180007140040,722⟩,
  ⟨[16,16,16,12,9],0x3,0x40,723⟩,
  ⟨[17,16,16,12,9],0x3,0x40,723⟩,
  ⟨[17,16,12,9],0x7,0x40,722⟩,
  ⟨[18,16,12,9],0x6,0x40,722⟩,
  ⟨[19,16,12,9],0x6,0x40,722⟩,
  ⟨[20,16,12,9],0x6,0x40,722⟩,
  ⟨[21,16,12,9],0x6,0x40,722⟩,
  ⟨[22,16,12,9],0x5,0x40,722⟩,
  ⟨[17,12,9],0x143010500c70089004b000d,0x4000100004000000000000000,590⟩,
  ⟨[17,17,12,9],0x6,0x40,732⟩,
  ⟨[18,17,12,9],0x6,0x40,732⟩,
  ⟨[19,17,12,9],0x6,0x40,732⟩]
def gateData46 : Array RowGate := #[
  ⟨[20,17,12,9],0x6,0x40,732⟩,
  ⟨[21,17,12,9],0x5,0x40,732⟩,
  ⟨[22,17,12,9],0x5,0x40,732⟩,
  ⟨[18,12,9],0x143010500c70089004b000d,0x3000100004000100000000000,590⟩,
  ⟨[18,18,12,9],0x6,0x40,739⟩,
  ⟨[19,18,12,9],0x6,0x40,739⟩,
  ⟨[20,18,12,9],0x5,0x40,739⟩,
  ⟨[21,18,12,9],0x5,0x40,739⟩,
  ⟨[19,12,9],0x10400c60088004a000c,0x100004000000000000000,590⟩,
  ⟨[19,19,12,9],0x5,0x40,744⟩,
  ⟨[20,19,12,9],0x5,0x40,744⟩,
  ⟨[21,19,12,9],0x5,0x40,744⟩,
  ⟨[20,12,9],0x10400c60088004a000c,0x100004000100000000000,590⟩,
  ⟨[20,20,12,9],0x5,0x40,748⟩,
  ⟨[21,20,12,9],0x5,0x40,748⟩,
  ⟨[21,12,9],0xa,0x0,590⟩]
def gateData47 : Array RowGate := #[
  ⟨[22,12,9],0x9,0x0,590⟩,
  ⟨[23,12,9],0x9,0x0,590⟩,
  ⟨[24,12,9],0x9,0x0,590⟩,
  ⟨[25,12,9],0x9,0x0,590⟩,
  ⟨[26,12,9],0x8,0x0,590⟩,
  ⟨[27,12,9],0x8,0x0,590⟩,
  ⟨[13,9],0xfc100000000000000000000000000000000000000000f810f030e85000000000000000000000000000000000e410e030d460c880c4a0000000000000000000000000c020bc50b870b490a8c09ce091000000000000000000843080507c8078a074c06ce05910453035400000000030302c50288024b020d01cf01910113009600550017,0x380005c00130005c10130005c300c00030000e00030228314038000c10a08701a0009000240009000240008c028128a00b01c009fcc27e34070027d389f0f02b000c8127b081a0027a000a00028000a00279340d8006b28044c04e389e1000a00034701138138f2774802c000a080349011409d8002a000200275009d00273009c80000000110000009c52000000000,589⟩,
  ⟨[13,13,9],0x2830245020701c9014c00cf004f0010,0xc00030000c000300010028418000008e080000000100000,758⟩,
  ⟨[13,13,13,9],0x14300c60049000b,0x180001800070c01c0020140040,759⟩,
  ⟨[13,13,13,13,9],0x430006,0x29000080,760⟩,
  ⟨[13,13,13,13,13,9],0x3,0x80,761⟩,
  ⟨[14,13,13,13,13,9],0x3,0x80,761⟩,
  ⟨[14,13,13,13,9],0x430005,0x1e000080,760⟩,
  ⟨[14,14,13,13,13,9],0x2,0x40,764⟩,
  ⟨[15,13,13,13,9],0x5,0x80,760⟩,
  ⟨[16,13,13,13,9],0x4,0x40,760⟩]
def gateData48 : Array RowGate := #[
  ⟨[17,13,13,13,9],0x4,0x40,760⟩,
  ⟨[18,13,13,13,9],0x4,0x80,760⟩,
  ⟨[14,13,13,9],0x14100c50047000a,0xf000240006040180007040040,759⟩,
  ⟨[14,14,13,13,9],0x5,0x80,770⟩,
  ⟨[15,14,13,13,9],0x4,0x80,770⟩,
  ⟨[16,14,13,13,9],0x4,0x80,770⟩,
  ⟨[17,14,13,13,9],0x4,0x80,770⟩,
  ⟨[18,14,13,13,9],0x4,0x80,770⟩,
  ⟨[15,13,13,9],0x10100c40047000a,0x9c0009000180007100040,759⟩,
  ⟨[15,15,13,13,9],0x4,0x80,776⟩,
  ⟨[16,15,13,13,9],0x4,0x80,776⟩,
  ⟨[17,15,13,13,9],0x4,0x80,776⟩,
  ⟨[18,15,13,13,9],0x4,0x80,776⟩,
  ⟨[16,13,13,9],0xc400460009,0x3c00090c0240006040040,759⟩,
  ⟨[16,16,13,13,9],0x4,0x80,781⟩,
  ⟨[17,16,13,13,9],0x4,0x80,781⟩]
def gateData49 : Array RowGate := #[
  ⟨[17,13,13,9],0xc400460008,0x7b0002400060c0040,759⟩,
  ⟨[17,17,13,13,9],0x3,0x40,784⟩,
  ⟨[18,13,13,9],0x7,0x40,759⟩,
  ⟨[19,13,13,9],0x7,0x40,759⟩,
  ⟨[20,13,13,9],0x6,0x40,759⟩,
  ⟨[21,13,13,9],0x6,0x40,759⟩,
  ⟨[22,13,13,9],0x6,0x40,759⟩,
  ⟨[23,13,13,9],0x6,0x40,759⟩,
  ⟨[14,13,9],0x2820244020701c9018b00ce004e0010,0xa28028900a20028700a1800000000052852800000001c0000,758⟩,
  ⟨[14,14,13,9],0xc200840047000a,0x3c0009040180007000040,792⟩,
  ⟨[14,14,14,13,9],0x4,0x40,793⟩,
  ⟨[15,14,14,13,9],0x4,0x80,793⟩,
  ⟨[16,14,14,13,9],0x4,0x80,793⟩,
  ⟨[17,14,14,13,9],0x4,0x80,793⟩,
  ⟨[18,14,14,13,9],0x4,0x80,793⟩,
  ⟨[15,14,13,9],0xc400460009,0x2400060c01800070c0040,792⟩]
def gateData50 : Array RowGate := #[
  ⟨[15,15,14,13,9],0x4,0x80,799⟩,
  ⟨[16,15,14,13,9],0x4,0x80,799⟩,
  ⟨[17,15,14,13,9],0x4,0x80,799⟩,
  ⟨[16,14,13,9],0x8400460009,0xf000242006000040,792⟩,
  ⟨[16,16,14,13,9],0x4,0x80,803⟩,
  ⟨[17,16,14,13,9],0x3,0x40,803⟩,
  ⟨[17,14,13,9],0xc400460008,0x2f000240006080040,792⟩,
  ⟨[17,17,14,13,9],0x3,0x40,806⟩,
  ⟨[18,14,13,9],0x7,0x40,792⟩,
  ⟨[19,14,13,9],0x6,0x40,792⟩,
  ⟨[20,14,13,9],0x6,0x40,792⟩,
  ⟨[21,14,13,9],0x6,0x40,792⟩,
  ⟨[22,14,13,9],0x6,0x40,792⟩,
  ⟨[15,13,9],0x1c301860148010b008e004d000f,0x30000c000300a30000000a2c8000000000,758⟩,
  ⟨[15,15,13,9],0x10400860009,0x90001820060001c2001000044,813⟩,
  ⟨[15,15,15,13,9],0x4,0x80,814⟩]
def gateData51 : Array RowGate := #[
  ⟨[16,15,15,13,9],0x4,0x80,814⟩,
  ⟨[17,15,15,13,9],0x3,0x40,814⟩,
  ⟨[16,15,13,9],0xc400460008,0x2f000180007140040,813⟩,
  ⟨[16,16,15,13,9],0x3,0x40,818⟩,
  ⟨[17,16,15,13,9],0x3,0x40,818⟩,
  ⟨[17,15,13,9],0x7,0x40,813⟩,
  ⟨[18,15,13,9],0x6,0x40,813⟩,
  ⟨[19,15,13,9],0x6,0x40,813⟩,
  ⟨[20,15,13,9],0x6,0x40,813⟩,
  ⟨[21,15,13,9],0x6,0x40,813⟩,
  ⟨[22,15,13,9],0x5,0x40,813⟩,
  ⟨[16,13,9],0x1810144010800ca008c004c000d,0xc000300a38028d0000c0000000000,758⟩,
  ⟨[16,16,13,9],0xc300450007,0x9000180007100040,827⟩,
  ⟨[16,16,16,13,9],0x3,0x40,828⟩,
  ⟨[17,16,13,9],0x6,0x40,827⟩,
  ⟨[18,16,13,9],0x6,0x40,827⟩]
def gateData52 : Array RowGate := #[
  ⟨[19,16,13,9],0x6,0x40,827⟩,
  ⟨[20,16,13,9],0x6,0x40,827⟩,
  ⟨[21,16,13,9],0x5,0x40,827⟩,
  ⟨[22,16,13,9],0x5,0x40,827⟩,
  ⟨[17,13,9],0x143010500c70089004b000d,0x30000c0003000100000000000,758⟩,
  ⟨[17,17,13,9],0x6,0x40,836⟩,
  ⟨[18,17,13,9],0x6,0x40,836⟩,
  ⟨[19,17,13,9],0x6,0x40,836⟩,
  ⟨[20,17,13,9],0x5,0x40,836⟩,
  ⟨[21,17,13,9],0x5,0x40,836⟩,
  ⟨[18,13,9],0x1830145010700c9004b000d,0xc00030000c0004000000000140000,758⟩,
  ⟨[18,18,13,9],0x6,0x40,842⟩,
  ⟨[19,18,13,9],0x5,0x40,842⟩,
  ⟨[20,18,13,9],0x5,0x40,842⟩,
  ⟨[21,18,13,9],0x5,0x40,842⟩,
  ⟨[19,13,9],0x10400c60088004a000c,0xc0008000100000000000,758⟩]
def gateData53 : Array RowGate := #[
  ⟨[19,19,13,9],0x5,0x40,847⟩,
  ⟨[20,19,13,9],0x5,0x40,847⟩,
  ⟨[21,19,13,9],0x5,0x40,847⟩,
  ⟨[20,13,9],0x10400c60088004a000c,0xc0003000100000000000,758⟩,
  ⟨[20,20,13,9],0x5,0x40,851⟩,
  ⟨[21,13,9],0x9,0x0,758⟩,
  ⟨[22,13,9],0x9,0x0,758⟩,
  ⟨[23,13,9],0x9,0x0,758⟩,
  ⟨[24,13,9],0x9,0x0,758⟩,
  ⟨[25,13,9],0x8,0x0,758⟩,
  ⟨[26,13,9],0x8,0x0,758⟩,
  ⟨[27,13,9],0x8,0x0,758⟩,
  ⟨[14,9],0xd420d040000000000000000000000000000000000000cc20c840c460c090000000000000000000000000bc10b840b460b080a8a09cd090f000000000000000008c208840847080907cb070e065004d204130000000003c303850348030a02cc028e01d10113009500540016,0x1f0007c006c00128004400094029f0008c00230008c002600a78902100a74b29c30084029b34a68e02b000a0006200090002400090029930a60d02c00a5ce2963c02c000a14130a00d2c0c8c2954402c000a1c034d29400a4c000800020029200a44000000000729034000000004a3d1000000012000000000,589⟩,
  ⟨[14,14,9],0x20301c60188014b00ce004d000f,0xa9002a300a8802a10000002a0140000000180000,860⟩,
  ⟨[14,14,14,9],0x10200c400860009,0x6000060001c0001000042,861⟩,
  ⟨[14,14,14,14,9],0x4,0x40,862⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,14,14,14,9],0x4,0x80,862⟩,
  ⟨[16,14,14,14,9],0x4,0x80,862⟩,
  ⟨[17,14,14,14,9],0x4,0x80,862⟩,
  ⟨[15,14,14,9],0x10400860009,0x90001820060001c2001000044,861⟩,
  ⟨[15,15,14,14,9],0x4,0x80,867⟩,
  ⟨[16,15,14,14,9],0x4,0x80,867⟩,
  ⟨[17,15,14,14,9],0x3,0x40,867⟩,
  ⟨[16,14,14,9],0xc400460008,0x2f000180007140040,861⟩,
  ⟨[16,16,14,14,9],0x3,0x40,871⟩,
  ⟨[17,16,14,14,9],0x3,0x40,871⟩,
  ⟨[17,14,14,9],0x7,0x40,861⟩,
  ⟨[18,14,14,9],0x6,0x40,861⟩,
  ⟨[19,14,14,9],0x6,0x40,861⟩,
  ⟨[20,14,14,9],0x6,0x40,861⟩,
  ⟨[21,14,14,9],0x6,0x40,861⟩,
  ⟨[22,14,14,9],0x5,0x40,861⟩]
def gateData55 : Array RowGate := #[
  ⟨[15,14,9],0x24302050188010a00cd004d000f,0x2a800a9c000300228500400a9852a5000000000240000,860⟩,
  ⟨[15,15,14,9],0x10400860009,0x6000060001c1001000043,880⟩,
  ⟨[15,15,15,14,9],0x4,0x80,881⟩,
  ⟨[16,15,15,14,9],0x3,0x40,881⟩,
  ⟨[17,15,15,14,9],0x3,0x40,881⟩,
  ⟨[16,15,14,9],0xc300450007,0x9000180007100040,880⟩,
  ⟨[16,16,15,14,9],0x3,0x40,885⟩,
  ⟨[17,15,14,9],0x6,0x40,880⟩,
  ⟨[18,15,14,9],0x6,0x40,880⟩,
  ⟨[19,15,14,9],0x6,0x40,880⟩,
  ⟨[20,15,14,9],0x6,0x40,880⟩,
  ⟨[21,15,14,9],0x5,0x40,880⟩,
  ⟨[22,15,14,9],0x5,0x40,880⟩,
  ⟨[16,14,9],0x1c1018401460109008c004c000d,0x300ab002ab00aa8000000aa43004000000,860⟩,
  ⟨[16,16,14,9],0xc300450007,0x180001800070c0040,893⟩,
  ⟨[16,16,16,14,9],0x3,0x40,894⟩]
def gateData56 : Array RowGate := #[
  ⟨[17,16,14,9],0x6,0x40,893⟩,
  ⟨[18,16,14,9],0x6,0x40,893⟩,
  ⟨[19,16,14,9],0x6,0x40,893⟩,
  ⟨[20,16,14,9],0x5,0x40,893⟩,
  ⟨[21,16,14,9],0x5,0x40,893⟩,
  ⟨[17,14,9],0x143010500c70089004b000d,0x30000c0003000100000000000,860⟩,
  ⟨[17,17,14,9],0x6,0x40,901⟩,
  ⟨[18,17,14,9],0x6,0x40,901⟩,
  ⟨[19,17,14,9],0x5,0x40,901⟩,
  ⟨[20,17,14,9],0x5,0x40,901⟩,
  ⟨[21,17,14,9],0x5,0x40,901⟩,
  ⟨[18,14,9],0x10400c60088004a000c,0xc0003000100000000000,860⟩,
  ⟨[18,18,14,9],0x5,0x40,907⟩,
  ⟨[19,18,14,9],0x5,0x40,907⟩,
  ⟨[20,18,14,9],0x5,0x40,907⟩,
  ⟨[21,18,14,9],0x5,0x40,907⟩]
def gateData57 : Array RowGate := #[
  ⟨[19,14,9],0x10400c60088004a000c,0xc0003000100000000000,860⟩,
  ⟨[19,19,14,9],0x5,0x40,912⟩,
  ⟨[20,19,14,9],0x5,0x40,912⟩,
  ⟨[20,14,9],0x10400c60088004a000c,0xc0003000200000000000,860⟩,
  ⟨[20,20,14,9],0x5,0x40,915⟩,
  ⟨[21,14,9],0x9,0x0,860⟩,
  ⟨[22,14,9],0x9,0x0,860⟩,
  ⟨[23,14,9],0x9,0x0,860⟩,
  ⟨[24,14,9],0x8,0x0,860⟩,
  ⟨[25,14,9],0x8,0x0,860⟩,
  ⟨[26,14,9],0x8,0x0,860⟩,
  ⟨[27,14,9],0x8,0x0,860⟩,
  ⟨[15,9],0xc010bc30000000000000000000000000000000000000b810b430ac50a8800000000000000000000000000000a430a0509c70949088c07ce000000000000000007810744070606c8068a05cd050f041103120000000002c202840247020901cb018e01500111009400530015,0xe4003900af402bc0004c02bb10ae80026000980026000cc02b92006802b828adcb01a00ad8c2b5340b400240015000240008c002300ad0b2b33007002b234ac4e01c00130e00d3c0c9000c0002c500a2c035102a000a802b000020000800abc02ae00ab40000000110000000000,589⟩,
  ⟨[15,15,9],0x1c101840147010900cc004c000d,0x300b0402c000afc02be000000000040000,924⟩,
  ⟨[15,15,15,9],0x8300450007,0x180007000040,925⟩,
  ⟨[15,15,15,15,9],0x3,0x40,926⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,15,15,15,9],0x3,0x40,926⟩,
  ⟨[16,15,15,9],0xc300450007,0x180001800070c0040,925⟩,
  ⟨[16,16,15,15,9],0x3,0x40,929⟩,
  ⟨[17,15,15,9],0x6,0x40,925⟩,
  ⟨[18,15,15,9],0x6,0x40,925⟩,
  ⟨[19,15,15,9],0x6,0x40,925⟩,
  ⟨[20,15,15,9],0x5,0x40,925⟩,
  ⟨[21,15,15,9],0x5,0x40,925⟩,
  ⟨[16,15,9],0x1c101840147010900cb004c000d,0x300b1002c300b080003000000000100000,924⟩,
  ⟨[16,16,15,9],0xc300450007,0x240006080180007080040,936⟩,
  ⟨[16,16,16,15,9],0x3,0x40,937⟩,
  ⟨[17,16,15,9],0x6,0x40,936⟩,
  ⟨[18,16,15,9],0x6,0x40,936⟩,
  ⟨[19,16,15,9],0x5,0x40,936⟩,
  ⟨[20,16,15,9],0x5,0x40,936⟩,
  ⟨[21,16,15,9],0x5,0x40,936⟩]
def gateData59 : Array RowGate := #[
  ⟨[17,15,9],0x142010400c60088004a000c,0x30000c0003000100000000000,924⟩,
  ⟨[17,17,15,9],0x6,0x40,944⟩,
  ⟨[18,17,15,9],0x5,0x40,944⟩,
  ⟨[19,17,15,9],0x5,0x40,944⟩,
  ⟨[20,17,15,9],0x5,0x40,944⟩,
  ⟨[21,17,15,9],0x5,0x40,944⟩,
  ⟨[18,15,9],0x14401060088004a000c,0x30000c0000000103000000000,924⟩,
  ⟨[18,18,15,9],0x5,0x40,950⟩,
  ⟨[19,18,15,9],0x5,0x40,950⟩,
  ⟨[20,18,15,9],0x5,0x40,950⟩,
  ⟨[19,15,9],0x14401060088004a000c,0x2c50000c0000000105004000000,924⟩,
  ⟨[19,19,15,9],0x5,0x40,954⟩,
  ⟨[20,19,15,9],0x5,0x40,954⟩,
  ⟨[20,15,9],0xc500870049000b,0x3000200000000000,924⟩,
  ⟨[20,20,15,9],0x4,0x40,957⟩,
  ⟨[21,15,9],0x9,0x0,924⟩]
def gateData60 : Array RowGate := #[
  ⟨[22,15,9],0x9,0x0,924⟩,
  ⟨[23,15,9],0x8,0x0,924⟩,
  ⟨[24,15,9],0x8,0x0,924⟩,
  ⟨[25,15,9],0x8,0x0,924⟩,
  ⟨[26,15,9],0x8,0x0,924⟩,
  ⟨[16,9],0xa8200000000000000000000000000000000000000000a4209c4098700000000000000000000000000000942090408460788068a060c0000000000000000000005c3058505470509048b044d03cf0351000000000000030202c40288024a020c018e0110009200520014,0x460014812ce0007c02cd0cb300033000cc00150003832cb14054000e14b28701700054200e1cb24902500b20b0230008c00550008c002600b1ca01c0008402c638084000a3c010000400020000800020000800000d000000009000000004000000000,589⟩,
  ⟨[16,16,9],0x1820144010600c8004a000c,0xc00030000c00040000000000c0000,965⟩,
  ⟨[16,16,16,9],0x6,0x40,966⟩,
  ⟨[17,16,16,9],0x6,0x40,966⟩,
  ⟨[18,16,16,9],0x5,0x40,966⟩,
  ⟨[19,16,16,9],0x5,0x40,966⟩,
  ⟨[20,16,16,9],0x5,0x40,966⟩,
  ⟨[21,16,16,9],0x5,0x40,966⟩,
  ⟨[17,16,9],0x144010600c8004a000c,0x2cf0000c0004000000000140000,965⟩,
  ⟨[17,17,16,9],0x5,0x40,973⟩,
  ⟨[18,17,16,9],0x5,0x40,973⟩]
def gateData61 : Array RowGate := #[
  ⟨[19,17,16,9],0x5,0x40,973⟩,
  ⟨[20,17,16,9],0x5,0x40,973⟩,
  ⟨[18,16,9],0x144010600c8004a000c,0x2d00000c0003000000000200000,965⟩,
  ⟨[18,18,16,9],0x5,0x40,978⟩,
  ⟨[19,18,16,9],0x5,0x40,978⟩,
  ⟨[20,18,16,9],0x5,0x40,978⟩,
  ⟨[19,16,9],0x10300c500870049000b,0xc0003000100004000000,965⟩,
  ⟨[19,19,16,9],0x5,0x40,982⟩,
  ⟨[20,19,16,9],0x4,0x40,982⟩,
  ⟨[20,16,9],0x9,0x0,965⟩,
  ⟨[21,16,9],0x9,0x0,965⟩,
  ⟨[22,16,9],0x8,0x0,965⟩,
  ⟨[23,16,9],0x8,0x0,965⟩,
  ⟨[24,16,9],0x8,0x0,965⟩,
  ⟨[25,16,9],0x8,0x0,965⟩,
  ⟨[26,16,9],0x7,0x0,965⟩]
def gateData62 : Array RowGate := #[
  ⟨[17,9],0xac30a86000000000000000000000000000000000a02098408c607c906ca00000000000000000000064205840546050804ca048c040e0350000000000000030202c40288024a020c01cd014f00d100520014,0x2d600b5400170005410170005430130005c10151404c00170c05472d42006400130405c5015240f0002e04030000b040b8202600098002600084001a00b4cd01a00b48e2d13c01000040002000080002000080001400002c00000001c00000000c0000,589⟩,
  ⟨[17,17,9],0x10400c60088004a000c,0xb60000300b5c0004000000,992⟩,
  ⟨[17,17,17,9],0x5,0x40,993⟩,
  ⟨[18,17,17,9],0x5,0x40,993⟩,
  ⟨[19,17,17,9],0x5,0x40,993⟩,
  ⟨[20,17,17,9],0x5,0x40,993⟩,
  ⟨[18,17,9],0x10300c500870049000b,0xb68000300b640000000000,992⟩,
  ⟨[18,18,17,9],0x5,0x40,998⟩,
  ⟨[19,18,17,9],0x5,0x40,998⟩,
  ⟨[20,18,17,9],0x4,0x40,998⟩,
  ⟨[19,17,9],0xc400860048000a,0x30000c0000000000,992⟩,
  ⟨[19,19,17,9],0x4,0x40,1002⟩,
  ⟨[20,17,9],0x9,0x0,992⟩,
  ⟨[21,17,9],0x8,0x0,992⟩,
  ⟨[22,17,9],0x8,0x0,992⟩,
  ⟨[23,17,9],0x8,0x0,992⟩]
def gateData63 : Array RowGate := #[
  ⟨[24,17,9],0x8,0x0,992⟩,
  ⟨[25,17,9],0x7,0x0,992⟩,
  ⟨[26,17,9],0x7,0x0,992⟩,
  ⟨[18,9],0xb820b45000000000000000000000000000000000ac20a0409060888074a00000000000000000000070206c40686064805ca054c04ce03d0000000000000038103430306028a024b020d018f011100910013,0x3e00ba412e8001e8003a0404c003a08b9c30190004c103a0cb98504800b94701f00064201314b9082e3240980033000cc02e2000cc02e12406802e02c06802df3409402de34b74e2dc3c010000400014000400b6c600800020000500000e00000000a000000006000000002,589⟩,
  ⟨[18,18,9],0x14300c500870049000b,0x8f0001002eb04ba80000000000,1011⟩,
  ⟨[18,18,18,9],0x5,0x40,1012⟩,
  ⟨[19,18,18,9],0x4,0x40,1012⟩,
  ⟨[19,18,9],0xc400860048000a,0x30000c0000000000,1011⟩,
  ⟨[19,19,18,9],0x4,0x40,1015⟩,
  ⟨[20,18,9],0x8,0x0,1011⟩,
  ⟨[21,18,9],0x8,0x0,1011⟩,
  ⟨[22,18,9],0x8,0x0,1011⟩,
  ⟨[23,18,9],0x8,0x0,1011⟩,
  ⟨[24,18,9],0x7,0x0,1011⟩,
  ⟨[25,18,9],0x7,0x0,1011⟩,
  ⟨[19,9],0xac40000000000000000000000000000000000000a810a0408c7078900000000000000000000074106c3064506070509048b040d030f000000000000000002c202850247020901cc018e011000900012,0x2f600064001f0022c10340007c1019101e852f5180d0001f0c06462f41cbcc82f200038000c08038000c10128001500038403c1cbc4802500bc0a02500bbcc03b00bb8c2ed34bb0e00400010000500020000800014000500000c000000009000000005,589⟩]
def gateData64 : Array RowGate := #[
  ⟨[19,19,9],0xc400860048000a,0x2f800bdc0000000000,1023⟩,
  ⟨[19,19,19,9],0x4,0x40,1024⟩,
  ⟨[20,19,9],0x8,0x0,1023⟩,
  ⟨[21,19,9],0x8,0x0,1023⟩,
  ⟨[22,19,9],0x8,0x0,1023⟩,
  ⟨[23,19,9],0x7,0x0,1023⟩,
  ⟨[24,19,9],0x7,0x0,1023⟩,
  ⟨[25,19,9],0x7,0x0,1023⟩,
  ⟨[20,9],0x243020501c70189014b010d008f0011,0x400014000500014000000000b000000008,589⟩,
  ⟨[20,20,9],0x8,0x0,1032⟩,
  ⟨[21,20,9],0x8,0x0,1032⟩,
  ⟨[22,20,9],0x7,0x0,1032⟩,
  ⟨[23,20,9],0x7,0x0,1032⟩,
  ⟨[24,20,9],0x7,0x0,1032⟩,
  ⟨[25,20,9],0x7,0x0,1032⟩,
  ⟨[21,9],0x20501c70189014b010d008f0011,0x400014000500014000500000d00000000a,589⟩]
def gateData65 : Array RowGate := #[
  ⟨[21,21,9],0x7,0x0,1039⟩,
  ⟨[22,21,9],0x7,0x0,1039⟩,
  ⟨[23,21,9],0x7,0x0,1039⟩,
  ⟨[24,21,9],0x7,0x0,1039⟩,
  ⟨[22,9],0x1c401860148010a00cc008e0010,0x400014000500014000000000c,589⟩,
  ⟨[22,22,9],0x7,0x0,1044⟩,
  ⟨[23,22,9],0x7,0x0,1044⟩,
  ⟨[24,22,9],0x6,0x0,1044⟩,
  ⟨[23,9],0x1850147010900cb008d000f,0x500014000500000e,589⟩,
  ⟨[23,23,9],0x6,0x0,1048⟩,
  ⟨[24,23,9],0x6,0x0,1048⟩,
  ⟨[24,9],0xd,0x0,589⟩,
  ⟨[25,9],0xc,0x0,589⟩,
  ⟨[26,9],0xc,0x0,589⟩,
  ⟨[27,9],0xc,0x0,589⟩,
  ⟨[28,9],0xb,0x0,589⟩]
def gateData66 : Array RowGate := #[
  ⟨[29,9],0xb,0x0,589⟩,
  ⟨[30,9],0xb,0x0,589⟩,
  ⟨[31,9],0xa,0x0,589⟩,
  ⟨[10],0x1c011bc31b861b49000000000000000000000000000000001b031ac51a871a4a1a0b000000000000000000000000000019c419861948190b18cc188e0000000000000000000000001845180717c9178b174d170f16d0000000000000000016841646160815ca158c150f14511393131500000000000012c512871249120c118f10d110130f550e170cd9000000000c860c480c0c0b8f0ad10a53099508970798069a055c050504c7048b040f03d00313029501d6015800da009b005d001e,0xcc0032f00cb8032d00cb0032b00ca8032900ca0032700c98032500c900323001f0032200c840320001540024000b0001c00c7c031e00c74031c00150003600c6ce03600c68f319400d8031844c5d202c00045031600c54031400c4c003700c48e03700c44f310400dc030f44c39203700230d0143c028000d04044901444c35600a0003430112c051330c60c2c030a00c24004000c20e03f00c1cf306400fc00163c04400141c05910110005090164cc15600d0004420142c059500d00044401434059700d0004460143c05993046cc0c030200c04000500c00e2ff0001402fe3c001200500000a0000000012fd4000002fc3400002fb34be802f9000000,0⟩,
  ⟨[11,10],0x120111830000000000000000000000000000000000001141110210c41006000000000000000000000000000000000fc30f450f070e890dcc000000000000000000000d810d030cc50c880c0b0b4d0acf09910000000000000941090308c60888084b080d075006510554045500000000040303c60389034b028e021001920114009600570018,0x3800150003813460002c000b00030000b08d14503700028000d040a0002800d10802c00d0ca3422cd04003200138203f000c0003000d00a03000cfcb33e300c0033d38028000d04044833c3cced033a00100033900100004000100004000ce0e3373c044001420cd8f33540034001104050a0164803400110c050c016500a8000800020000300000000014cd0800800ccce00000cc8d00000010e00000cc50000000000,1059⟩,
  ⟨[11,11,10],0x2820244020701c9018c010e009000520013,0xc00030000c000300d1c000300010d000000104004000000,1060⟩,
  ⟨[11,11,11,10],0x204018700ca004c000e,0x6c00060018c1007000803090180800049200040,1061⟩,
  ⟨[11,11,11,11,10],0xc1008400470009,0x20000a40029000080,1062⟩,
  ⟨[11,11,11,11,11,10],0x430005,0x7d000080,1063⟩,
  ⟨[11,11,11,11,11,11,10],0x2,0x40,1064⟩,
  ⟨[12,11,11,11,11,11,10],0x2,0x40,1064⟩,
  ⟨[13,11,11,11,11,11,10],0x2,0x40,1064⟩,
  ⟨[12,11,11,11,11,10],0x420004,0x6d000080,1063⟩,
  ⟨[12,12,11,11,11,11,10],0x2,0x40,1068⟩,
  ⟨[13,11,11,11,11,10],0x4,0x80,1063⟩,
  ⟨[14,11,11,11,11,10],0x4,0x80,1063⟩]
def gateData67 : Array RowGate := #[
  ⟨[15,11,11,11,11,10],0x3,0x40,1063⟩,
  ⟨[16,11,11,11,11,10],0x3,0x40,1063⟩,
  ⟨[12,11,11,11,10],0xc400860008,0x31000780002000046,1062⟩,
  ⟨[12,12,11,11,11,10],0x420004,0x6d000080,1074⟩,
  ⟨[12,12,12,11,11,11,10],0x2,0x40,1075⟩,
  ⟨[13,12,11,11,11,10],0x4,0x80,1074⟩,
  ⟨[14,12,11,11,11,10],0x3,0x40,1074⟩,
  ⟨[15,12,11,11,11,10],0x3,0x40,1074⟩,
  ⟨[16,12,11,11,11,10],0x3,0x40,1074⟩,
  ⟨[13,11,11,11,10],0x8300450007,0x74001e000080,1062⟩,
  ⟨[13,13,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[14,13,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[15,13,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[16,13,11,11,11,10],0x3,0x40,1081⟩,
  ⟨[14,11,11,11,10],0x8300450007,0x74001e000080,1062⟩,
  ⟨[14,14,11,11,11,10],0x3,0x40,1086⟩]
def gateData68 : Array RowGate := #[
  ⟨[15,14,11,11,11,10],0x3,0x40,1086⟩,
  ⟨[15,11,11,11,10],0xc100440007,0x60001c0020080080,1062⟩,
  ⟨[15,15,11,11,11,10],0x3,0x80,1089⟩,
  ⟨[16,11,11,11,10],0x5,0x40,1062⟩,
  ⟨[17,11,11,11,10],0x5,0x40,1062⟩,
  ⟨[18,11,11,11,10],0x5,0x40,1062⟩,
  ⟨[19,11,11,11,10],0x5,0x40,1062⟩,
  ⟨[20,11,11,11,10],0x5,0x40,1062⟩,
  ⟨[12,11,11,10],0x1c201460089004b000d,0x2f00024006e0401800070418c201d000040,1061⟩,
  ⟨[12,12,11,11,10],0x8300460008,0xc40029000080,1096⟩,
  ⟨[12,12,12,11,11,10],0x420004,0x7d000080,1097⟩,
  ⟨[12,12,12,12,11,11,10],0x2,0x40,1098⟩,
  ⟨[13,12,12,11,11,10],0x3,0x40,1097⟩,
  ⟨[14,12,12,11,11,10],0x3,0x40,1097⟩,
  ⟨[15,12,12,11,11,10],0x3,0x40,1097⟩,
  ⟨[16,12,12,11,11,10],0x3,0x40,1097⟩]
def gateData69 : Array RowGate := #[
  ⟨[13,12,11,11,10],0x8100440007,0x80001e000080,1096⟩,
  ⟨[13,13,12,11,11,10],0x3,0x80,1104⟩,
  ⟨[14,13,12,11,11,10],0x3,0x80,1104⟩,
  ⟨[15,13,12,11,11,10],0x3,0x80,1104⟩,
  ⟨[14,12,11,11,10],0x8100440007,0x1c001e000080,1096⟩,
  ⟨[14,14,12,11,11,10],0x3,0x80,1108⟩,
  ⟨[15,14,12,11,11,10],0x3,0x80,1108⟩,
  ⟨[15,12,11,11,10],0x8100440007,0x1c001d000080,1096⟩,
  ⟨[15,15,12,11,11,10],0x3,0x80,1111⟩,
  ⟨[16,12,11,11,10],0x5,0x80,1096⟩,
  ⟨[17,12,11,11,10],0x5,0x80,1096⟩,
  ⟨[18,12,11,11,10],0x5,0x80,1096⟩,
  ⟨[19,12,11,11,10],0x5,0x80,1096⟩,
  ⟨[20,12,11,11,10],0x4,0x40,1096⟩,
  ⟨[13,11,11,10],0x1c101450108004a000d,0x270003c00570406c00060001c1020200040,1061⟩,
  ⟨[13,13,11,11,10],0x8200440007,0x78001e000080,1118⟩]
def gateData70 : Array RowGate := #[
  ⟨[13,13,13,11,11,10],0x3,0x40,1119⟩,
  ⟨[14,13,13,11,11,10],0x3,0x80,1119⟩,
  ⟨[15,13,13,11,11,10],0x3,0x80,1119⟩,
  ⟨[14,13,11,11,10],0x8100440007,0x1c001e000080,1118⟩,
  ⟨[14,14,13,11,11,10],0x3,0x80,1123⟩,
  ⟨[15,14,13,11,11,10],0x3,0x80,1123⟩,
  ⟨[15,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[16,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[17,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[18,13,11,11,10],0x5,0x80,1118⟩,
  ⟨[19,13,11,11,10],0x4,0x40,1118⟩,
  ⟨[14,11,11,10],0x1040088004a000c,0x27001f81018001b8701b000040,1061⟩,
  ⟨[14,14,11,11,10],0x8100440007,0x1c0031000080,1131⟩,
  ⟨[14,14,14,11,11,10],0x3,0x80,1132⟩,
  ⟨[15,14,11,11,10],0x5,0x80,1131⟩,
  ⟨[16,14,11,11,10],0x5,0x80,1131⟩]
def gateData71 : Array RowGate := #[
  ⟨[17,14,11,11,10],0x5,0x80,1131⟩,
  ⟨[18,14,11,11,10],0x4,0x40,1131⟩,
  ⟨[19,14,11,11,10],0x4,0x40,1131⟩,
  ⟨[15,11,11,10],0x18301050048000b,0x168002704d20200f0002420090001810071c0040,1061⟩,
  ⟨[15,15,11,11,10],0x5,0x80,1139⟩,
  ⟨[16,15,11,11,10],0x5,0x80,1139⟩,
  ⟨[17,15,11,11,10],0x4,0x80,1139⟩,
  ⟨[18,15,11,11,10],0x4,0x80,1139⟩,
  ⟨[19,15,11,11,10],0x4,0x80,1139⟩,
  ⟨[16,11,11,10],0x14100c50047000a,0x3490009c000f040240006100040,1061⟩,
  ⟨[16,16,11,11,10],0x4,0x80,1145⟩,
  ⟨[17,16,11,11,10],0x4,0x80,1145⟩,
  ⟨[18,16,11,11,10],0x4,0x80,1145⟩,
  ⟨[17,11,11,10],0x1050047000a,0x270003c400f000241006180040,1061⟩,
  ⟨[17,17,11,11,10],0x4,0xd40,1149⟩,
  ⟨[18,17,11,11,10],0x4,0xd40,1149⟩]
def gateData72 : Array RowGate := #[
  ⟨[18,11,11,10],0xc40046000a,0x16800270c03c0009100040,1061⟩,
  ⟨[18,18,11,11,10],0x4,0xd40,1152⟩,
  ⟨[19,11,11,10],0x7,0x40,1061⟩,
  ⟨[20,11,11,10],0x7,0x40,1061⟩,
  ⟨[21,11,11,10],0x7,0x40,1061⟩,
  ⟨[22,11,11,10],0x7,0x40,1061⟩,
  ⟨[23,11,11,10],0x6,0x40,1061⟩,
  ⟨[24,11,11,10],0x6,0x40,1061⟩,
  ⟨[12,11,10],0x241020301c60189014b010d00d000510012,0x30000c000300d34034c00d2c034a000000004040000,1060⟩,
  ⟨[12,12,11,10],0x10200c50089004a000d,0xf00024101b00074001d000040,1160⟩,
  ⟨[12,12,12,11,10],0x8300450007,0xc40029000080,1161⟩,
  ⟨[12,12,12,12,11,10],0x3,0x40,1162⟩,
  ⟨[13,12,12,12,11,10],0x3,0x40,1162⟩,
  ⟨[14,12,12,12,11,10],0x3,0x40,1162⟩,
  ⟨[15,12,12,12,11,10],0x3,0x40,1162⟩,
  ⟨[13,12,12,11,10],0x8200440007,0x78001e000080,1161⟩]
def gateData73 : Array RowGate := #[
  ⟨[13,13,12,12,11,10],0x3,0x40,1167⟩,
  ⟨[14,13,12,12,11,10],0x3,0x80,1167⟩,
  ⟨[15,13,12,12,11,10],0x3,0x80,1167⟩,
  ⟨[14,12,12,11,10],0x8200440007,0x234001e000080,1161⟩,
  ⟨[14,14,12,12,11,10],0x3,0x40,1171⟩,
  ⟨[15,14,12,12,11,10],0x3,0x80,1171⟩,
  ⟨[15,12,12,11,10],0x5,0x40,1161⟩,
  ⟨[16,12,12,11,10],0x5,0x80,1161⟩,
  ⟨[17,12,12,11,10],0x5,0x80,1161⟩,
  ⟨[18,12,12,11,10],0x5,0x80,1161⟩,
  ⟨[19,12,12,11,10],0x4,0x40,1161⟩,
  ⟨[13,12,11,10],0xc40088004a000c,0x180006c001d000040,1160⟩,
  ⟨[13,13,12,11,10],0x8200440007,0xc40031000080,1179⟩,
  ⟨[13,13,13,12,11,10],0x3,0x40,1180⟩,
  ⟨[14,13,13,12,11,10],0x3,0x40,1180⟩,
  ⟨[15,13,13,12,11,10],0x3,0x80,1180⟩]
def gateData74 : Array RowGate := #[
  ⟨[14,13,12,11,10],0x8100440007,0x1c0031000080,1179⟩,
  ⟨[14,14,13,12,11,10],0x3,0x80,1184⟩,
  ⟨[15,13,12,11,10],0x5,0x80,1179⟩,
  ⟨[16,13,12,11,10],0x5,0x80,1179⟩,
  ⟨[17,13,12,11,10],0x5,0x80,1179⟩,
  ⟨[18,13,12,11,10],0x4,0x40,1179⟩,
  ⟨[19,13,12,11,10],0x4,0x40,1179⟩,
  ⟨[14,12,11,10],0xc300860049000b,0xf00060001b000040,1160⟩,
  ⟨[14,14,12,11,10],0x430006,0x1e000080,1191⟩,
  ⟨[14,14,14,12,11,10],0x3,0x80,1192⟩,
  ⟨[15,14,12,11,10],0x5,0x80,1191⟩,
  ⟨[16,14,12,11,10],0x5,0x80,1191⟩,
  ⟨[17,14,12,11,10],0x4,0x80,1191⟩,
  ⟨[18,14,12,11,10],0x4,0x80,1191⟩,
  ⟨[19,14,12,11,10],0x4,0x80,1191⟩,
  ⟨[15,12,11,10],0x14100c50047000a,0x270003c0009040180007180040,1160⟩]
def gateData75 : Array RowGate := #[
  ⟨[15,15,12,11,10],0x5,0x80,1199⟩,
  ⟨[16,15,12,11,10],0x4,0x80,1199⟩,
  ⟨[17,15,12,11,10],0x4,0x80,1199⟩,
  ⟨[18,15,12,11,10],0x4,0x80,1199⟩,
  ⟨[16,12,11,10],0xc50047000a,0x2f0002400060c0040,1160⟩,
  ⟨[16,16,12,11,10],0x4,0xd40,1204⟩,
  ⟨[17,16,12,11,10],0x4,0xd40,1204⟩,
  ⟨[18,16,12,11,10],0x4,0xd40,1204⟩,
  ⟨[17,12,11,10],0xc40046000a,0x9c000f0c0240006140040,1160⟩,
  ⟨[17,17,12,11,10],0x4,0xd40,1208⟩,
  ⟨[18,17,12,11,10],0x4,0xd40,1208⟩,
  ⟨[18,12,11,10],0x7,0x40,1160⟩,
  ⟨[19,12,11,10],0x7,0x40,1160⟩,
  ⟨[20,12,11,10],0x7,0x40,1160⟩,
  ⟨[21,12,11,10],0x7,0x40,1160⟩,
  ⟨[22,12,11,10],0x6,0x40,1160⟩]
def gateData76 : Array RowGate := #[
  ⟨[23,12,11,10],0x6,0x40,1160⟩,
  ⟨[13,11,10],0x2c102830246020801ca018d00cf00510010,0x30000c00030000c000300d380000000105004340000004180000,1060⟩,
  ⟨[13,13,11,10],0x14400c80049000b,0x180006c00631c01c0020180040,1217⟩,
  ⟨[13,13,13,11,10],0x8200440006,0xc40029000080,1218⟩,
  ⟨[13,13,13,13,11,10],0x3,0x40,1219⟩,
  ⟨[14,13,13,13,11,10],0x3,0x40,1219⟩,
  ⟨[14,13,13,11,10],0x430006,0x800049080080,1218⟩,
  ⟨[14,14,13,13,11,10],0x3,0x80,1222⟩,
  ⟨[15,13,13,11,10],0x5,0x80,1218⟩,
  ⟨[16,13,13,11,10],0x5,0x80,1218⟩,
  ⟨[17,13,13,11,10],0x4,0x40,1218⟩,
  ⟨[18,13,13,11,10],0x4,0x40,1218⟩,
  ⟨[19,13,13,11,10],0x4,0x40,1218⟩,
  ⟨[14,13,11,10],0xc300860049000a,0x2f00060001b000040,1217⟩,
  ⟨[14,14,13,11,10],0x430005,0x1e000080,1229⟩,
  ⟨[14,14,14,13,11,10],0x2,0x40,1230⟩]
def gateData77 : Array RowGate := #[
  ⟨[15,14,13,11,10],0x5,0x80,1229⟩,
  ⟨[16,14,13,11,10],0x4,0x40,1229⟩,
  ⟨[17,14,13,11,10],0x4,0x40,1229⟩,
  ⟨[18,14,13,11,10],0x4,0x80,1229⟩,
  ⟨[15,13,11,10],0x10100c50047000a,0x9c0009000180007140040,1217⟩,
  ⟨[15,15,13,11,10],0x4,0x80,1236⟩,
  ⟨[16,15,13,11,10],0x4,0x80,1236⟩,
  ⟨[17,15,13,11,10],0x4,0x80,1236⟩,
  ⟨[18,15,13,11,10],0x4,0x80,1236⟩,
  ⟨[16,13,11,10],0x10100c40047000a,0x168000f000240006080040,1217⟩,
  ⟨[16,16,13,11,10],0x4,0x80,1241⟩,
  ⟨[17,16,13,11,10],0x4,0x80,1241⟩,
  ⟨[18,16,13,11,10],0x4,0x80,1241⟩,
  ⟨[17,13,11,10],0xc400460009,0x9c000f080240006100040,1217⟩,
  ⟨[17,17,13,11,10],0x4,0x80,1245⟩,
  ⟨[18,13,11,10],0x7,0x40,1217⟩]
def gateData78 : Array RowGate := #[
  ⟨[19,13,11,10],0x7,0x40,1217⟩,
  ⟨[20,13,11,10],0x7,0x40,1217⟩,
  ⟨[21,13,11,10],0x6,0x40,1217⟩,
  ⟨[22,13,11,10],0x6,0x40,1217⟩,
  ⟨[23,13,11,10],0x6,0x40,1217⟩,
  ⟨[14,11,10],0x20201c50188014a010c00ce004e0010,0xc000300d48035100d40034f000000000040000,1060⟩,
  ⟨[14,14,11,10],0x14300c50047000a,0x3c0009080240006040180007040040,1253⟩,
  ⟨[14,14,14,11,10],0x5,0x80,1254⟩,
  ⟨[15,14,14,11,10],0x4,0x40,1254⟩,
  ⟨[16,14,14,11,10],0x4,0x40,1254⟩,
  ⟨[17,14,14,11,10],0x4,0x40,1254⟩,
  ⟨[18,14,14,11,10],0x4,0x40,1254⟩,
  ⟨[15,14,11,10],0x10100c40047000a,0x9c0009000180007100040,1253⟩,
  ⟨[15,15,14,11,10],0x4,0x80,1260⟩,
  ⟨[16,15,14,11,10],0x4,0x80,1260⟩,
  ⟨[17,15,14,11,10],0x4,0x80,1260⟩]
def gateData79 : Array RowGate := #[
  ⟨[18,15,14,11,10],0x4,0x80,1260⟩,
  ⟨[16,14,11,10],0xc400460009,0x3c00090c0240006040040,1253⟩,
  ⟨[16,16,14,11,10],0x4,0x80,1265⟩,
  ⟨[17,16,14,11,10],0x4,0x80,1265⟩,
  ⟨[17,14,11,10],0xc400460008,0x9c000f0402400060c0040,1253⟩,
  ⟨[17,17,14,11,10],0x3,0x40,1268⟩,
  ⟨[18,14,11,10],0x7,0x40,1253⟩,
  ⟨[19,14,11,10],0x7,0x40,1253⟩,
  ⟨[20,14,11,10],0x6,0x40,1253⟩,
  ⟨[21,14,11,10],0x6,0x40,1253⟩,
  ⟨[22,14,11,10],0x6,0x40,1253⟩,
  ⟨[23,14,11,10],0x6,0x40,1253⟩,
  ⟨[15,11,10],0x20101c401870149010b00ce004e000f,0x1000030000c00030000c0353000000000100000,1060⟩,
  ⟨[15,15,11,10],0xc400460009,0x2400060c01800070c0040,1276⟩,
  ⟨[15,15,15,11,10],0x4,0x80,1277⟩,
  ⟨[16,15,15,11,10],0x4,0x80,1277⟩]
def gateData80 : Array RowGate := #[
  ⟨[17,15,15,11,10],0x4,0x80,1277⟩,
  ⟨[16,15,11,10],0x8400460009,0xf000242006000040,1276⟩,
  ⟨[16,16,15,11,10],0x4,0x80,1281⟩,
  ⟨[17,16,15,11,10],0x3,0x40,1281⟩,
  ⟨[17,15,11,10],0xc400460008,0x2f000240006080040,1276⟩,
  ⟨[17,17,15,11,10],0x3,0x40,1284⟩,
  ⟨[18,15,11,10],0x7,0x40,1276⟩,
  ⟨[19,15,11,10],0x6,0x40,1276⟩,
  ⟨[20,15,11,10],0x6,0x40,1276⟩,
  ⟨[21,15,11,10],0x6,0x40,1276⟩,
  ⟨[22,15,11,10],0x6,0x40,1276⟩,
  ⟨[16,11,10],0x1c301850148010b00ce004d000e,0x30000c000300d5403540000000001c0000,1060⟩,
  ⟨[16,16,11,10],0xc400460008,0x2f000180007140040,1291⟩,
  ⟨[16,16,16,11,10],0x3,0x40,1292⟩,
  ⟨[17,16,16,11,10],0x3,0x40,1292⟩,
  ⟨[17,16,11,10],0x7,0x40,1291⟩]
def gateData81 : Array RowGate := #[
  ⟨[18,16,11,10],0x6,0x40,1291⟩,
  ⟨[19,16,11,10],0x6,0x40,1291⟩,
  ⟨[20,16,11,10],0x6,0x40,1291⟩,
  ⟨[21,16,11,10],0x6,0x40,1291⟩,
  ⟨[22,16,11,10],0x5,0x40,1291⟩,
  ⟨[17,11,10],0x143010500c70089004b000d,0x4000100004000000000000000,1060⟩,
  ⟨[17,17,11,10],0x6,0x40,1301⟩,
  ⟨[18,17,11,10],0x6,0x40,1301⟩,
  ⟨[19,17,11,10],0x6,0x40,1301⟩,
  ⟨[20,17,11,10],0x6,0x40,1301⟩,
  ⟨[21,17,11,10],0x5,0x40,1301⟩,
  ⟨[22,17,11,10],0x5,0x40,1301⟩,
  ⟨[18,11,10],0x143010500c70089004b000d,0x3000100004000100000000000,1060⟩,
  ⟨[18,18,11,10],0x6,0x40,1308⟩,
  ⟨[19,18,11,10],0x6,0x40,1308⟩,
  ⟨[20,18,11,10],0x5,0x40,1308⟩]
def gateData82 : Array RowGate := #[
  ⟨[21,18,11,10],0x5,0x40,1308⟩,
  ⟨[19,11,10],0x10400c60088004a000c,0x100004000000000000000,1060⟩,
  ⟨[19,19,11,10],0x5,0x40,1313⟩,
  ⟨[20,19,11,10],0x5,0x40,1313⟩,
  ⟨[21,19,11,10],0x5,0x40,1313⟩,
  ⟨[20,11,10],0x10400c60088004a000c,0x100004000100000000000,1060⟩,
  ⟨[20,20,11,10],0x5,0x40,1317⟩,
  ⟨[21,20,11,10],0x5,0x40,1317⟩,
  ⟨[21,11,10],0xa,0x0,1060⟩,
  ⟨[22,11,10],0x9,0x0,1060⟩,
  ⟨[23,11,10],0x9,0x0,1060⟩,
  ⟨[24,11,10],0x9,0x0,1060⟩,
  ⟨[25,11,10],0x9,0x0,1060⟩,
  ⟨[26,11,10],0x8,0x0,1060⟩,
  ⟨[27,11,10],0x8,0x0,1060⟩,
  ⟨[12,10],0x11420000000000000000000000000000000000000000110110c310440000000000000000000000000000000010020f840f060e080d0a0000000000000000000000000cc20c440c070b8a0acc0a4e0910000000000000000008c208850848080a07cc074e06500553045400000000040203c50388034b030d024f01d10114009500570017,0x1300038000e00054000e04028000b00028200b00028400c0002c100a18d90700c0002c300a20d8c90280003400320c0a0002800d88902800d84a3602c0a0035f3402c000a04034835e38d74f03000224035c000c00030000c0035b34034001118050d35a3c034001120050f05b40028000d08044a01444020002a0002003590002000000000033582c0000357300000356040113000000009000000000,1059⟩]
def gateData83 : Array RowGate := #[
  ⟨[12,12,10],0x20301c50188014a00cd008f00510011,0xda8000300da4036800010036720d980365000000,1327⟩,
  ⟨[12,12,12,10],0x10100c50088004a000c,0x24001b00074001d000040,1328⟩,
  ⟨[12,12,12,12,10],0x8200440007,0x20001241029000080,1329⟩,
  ⟨[12,12,12,12,12,10],0x3,0x40,1330⟩,
  ⟨[13,12,12,12,12,10],0x3,0x40,1330⟩,
  ⟨[14,12,12,12,12,10],0x3,0x80,1330⟩,
  ⟨[15,12,12,12,12,10],0x3,0x80,1330⟩,
  ⟨[13,12,12,12,10],0x8200440007,0x78001e000080,1329⟩,
  ⟨[13,13,12,12,12,10],0x3,0x40,1335⟩,
  ⟨[14,13,12,12,12,10],0x3,0x40,1335⟩,
  ⟨[15,13,12,12,12,10],0x3,0x80,1335⟩,
  ⟨[14,12,12,12,10],0x8100440007,0x1c001e000080,1329⟩,
  ⟨[14,14,12,12,12,10],0x3,0x80,1339⟩,
  ⟨[15,12,12,12,10],0x5,0x80,1329⟩,
  ⟨[16,12,12,12,10],0x5,0x80,1329⟩,
  ⟨[17,12,12,12,10],0x5,0x80,1329⟩]
def gateData84 : Array RowGate := #[
  ⟨[18,12,12,12,10],0x4,0x40,1329⟩,
  ⟨[19,12,12,12,10],0x4,0x40,1329⟩,
  ⟨[13,12,12,10],0x14400c80049000b,0x180006c00631c01c0020180040,1328⟩,
  ⟨[13,13,12,12,10],0x8200440006,0xc40029000080,1346⟩,
  ⟨[13,13,13,12,12,10],0x3,0x40,1347⟩,
  ⟨[14,13,13,12,12,10],0x3,0x40,1347⟩,
  ⟨[14,13,12,12,10],0x430006,0x800049080080,1346⟩,
  ⟨[14,14,13,12,12,10],0x3,0x80,1350⟩,
  ⟨[15,13,12,12,10],0x5,0x80,1346⟩,
  ⟨[16,13,12,12,10],0x5,0x80,1346⟩,
  ⟨[17,13,12,12,10],0x4,0x40,1346⟩,
  ⟨[18,13,12,12,10],0x4,0x40,1346⟩,
  ⟨[19,13,12,12,10],0x4,0x40,1346⟩,
  ⟨[14,12,12,10],0xc300860049000a,0x2f00060001b000040,1328⟩,
  ⟨[14,14,12,12,10],0x430005,0x1e000080,1357⟩,
  ⟨[14,14,14,12,12,10],0x2,0x40,1358⟩]
def gateData85 : Array RowGate := #[
  ⟨[15,14,12,12,10],0x5,0x80,1357⟩,
  ⟨[16,14,12,12,10],0x4,0x40,1357⟩,
  ⟨[17,14,12,12,10],0x4,0x40,1357⟩,
  ⟨[18,14,12,12,10],0x4,0x80,1357⟩,
  ⟨[15,12,12,10],0x10100c50047000a,0x9c0018000180007140040,1328⟩,
  ⟨[15,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[16,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[17,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[18,15,12,12,10],0x4,0x80,1364⟩,
  ⟨[16,12,12,10],0x10100c40047000a,0x168000f000240006080040,1328⟩,
  ⟨[16,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[17,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[18,16,12,12,10],0x4,0x80,1369⟩,
  ⟨[17,12,12,10],0xc400460009,0x9c000f080240006100040,1328⟩,
  ⟨[17,17,12,12,10],0x4,0x80,1373⟩,
  ⟨[18,12,12,10],0x7,0x40,1328⟩]
def gateData86 : Array RowGate := #[
  ⟨[19,12,12,10],0x7,0x40,1328⟩,
  ⟨[20,12,12,10],0x7,0x40,1328⟩,
  ⟨[21,12,12,10],0x6,0x40,1328⟩,
  ⟨[22,12,12,10],0x6,0x40,1328⟩,
  ⟨[23,12,12,10],0x6,0x40,1328⟩,
  ⟨[13,12,10],0x2c2028502470209018c00ce00500010,0x30000c00030000c000000dac6000000104004300000004140000,1327⟩,
  ⟨[13,13,12,10],0xc300860049000b,0x180006c001d000040,1381⟩,
  ⟨[13,13,13,12,10],0x430006,0x29000080,1382⟩,
  ⟨[13,13,13,13,12,10],0x3,0x80,1383⟩,
  ⟨[14,13,13,13,12,10],0x3,0x80,1383⟩,
  ⟨[14,13,13,12,10],0x430005,0x1e000080,1382⟩,
  ⟨[14,14,13,13,12,10],0x2,0x40,1386⟩,
  ⟨[15,13,13,12,10],0x5,0x80,1382⟩,
  ⟨[16,13,13,12,10],0x4,0x40,1382⟩,
  ⟨[17,13,13,12,10],0x4,0x40,1382⟩,
  ⟨[18,13,13,12,10],0x4,0x80,1382⟩]
def gateData87 : Array RowGate := #[
  ⟨[14,13,12,10],0x14100c50047000a,0xf000240006040180007040040,1381⟩,
  ⟨[14,14,13,12,10],0x5,0x80,1392⟩,
  ⟨[15,14,13,12,10],0x4,0x80,1392⟩,
  ⟨[16,14,13,12,10],0x4,0x80,1392⟩,
  ⟨[17,14,13,12,10],0x4,0x80,1392⟩,
  ⟨[18,14,13,12,10],0x4,0x80,1392⟩,
  ⟨[15,13,12,10],0x10100c40047000a,0x9c0009000180007100040,1381⟩,
  ⟨[15,15,13,12,10],0x4,0x80,1398⟩,
  ⟨[16,15,13,12,10],0x4,0x80,1398⟩,
  ⟨[17,15,13,12,10],0x4,0x80,1398⟩,
  ⟨[18,15,13,12,10],0x4,0x80,1398⟩,
  ⟨[16,13,12,10],0xc400460009,0x3c00090c0240006040040,1381⟩,
  ⟨[16,16,13,12,10],0x4,0x80,1403⟩,
  ⟨[17,16,13,12,10],0x4,0x80,1403⟩,
  ⟨[17,13,12,10],0xc400460008,0x270003c107e0802400060c0040,1381⟩,
  ⟨[17,17,13,12,10],0x3,0x40,1406⟩]
def gateData88 : Array RowGate := #[
  ⟨[18,13,12,10],0x7,0x40,1381⟩,
  ⟨[19,13,12,10],0x7,0x40,1381⟩,
  ⟨[20,13,12,10],0x6,0x40,1381⟩,
  ⟨[21,13,12,10],0x6,0x40,1381⟩,
  ⟨[22,13,12,10],0x6,0x40,1381⟩,
  ⟨[23,13,12,10],0x6,0x40,1381⟩,
  ⟨[14,12,10],0x242020401c70189014b00ce004e0010,0x36f0000c036e00244036d00000036c2400000001c0000,1327⟩,
  ⟨[14,14,12,10],0xc200840047000a,0x3c0009040180007000040,1414⟩,
  ⟨[14,14,14,12,10],0x4,0x40,1415⟩,
  ⟨[15,14,14,12,10],0x4,0x80,1415⟩,
  ⟨[16,14,14,12,10],0x4,0x80,1415⟩,
  ⟨[17,14,14,12,10],0x4,0x80,1415⟩,
  ⟨[18,14,14,12,10],0x4,0x80,1415⟩,
  ⟨[15,14,12,10],0xc400460009,0x2400060c01800070c0040,1414⟩,
  ⟨[15,15,14,12,10],0x4,0x80,1421⟩,
  ⟨[16,15,14,12,10],0x4,0x80,1421⟩]
def gateData89 : Array RowGate := #[
  ⟨[17,15,14,12,10],0x4,0x80,1421⟩,
  ⟨[16,14,12,10],0x8400460009,0xf000242006000040,1414⟩,
  ⟨[16,16,14,12,10],0x4,0x80,1425⟩,
  ⟨[17,16,14,12,10],0x3,0x40,1425⟩,
  ⟨[17,14,12,10],0xc400460008,0x2f000240006080040,1414⟩,
  ⟨[17,17,14,12,10],0x3,0x40,1428⟩,
  ⟨[18,14,12,10],0x7,0x40,1414⟩,
  ⟨[19,14,12,10],0x6,0x40,1414⟩,
  ⟨[20,14,12,10],0x6,0x40,1414⟩,
  ⟨[21,14,12,10],0x6,0x40,1414⟩,
  ⟨[22,14,12,10],0x6,0x40,1414⟩,
  ⟨[15,12,10],0x243020601c8014b00cd004d000f,0x30000c00030000003710800003701400000000c0000,1327⟩,
  ⟨[15,15,12,10],0x10400860009,0x90001820060001c2001000044,1435⟩,
  ⟨[15,15,15,12,10],0x4,0x80,1436⟩,
  ⟨[16,15,15,12,10],0x4,0x80,1436⟩,
  ⟨[17,15,15,12,10],0x3,0x40,1436⟩]
def gateData90 : Array RowGate := #[
  ⟨[16,15,12,10],0xc400460008,0x3c0057040180007140040,1435⟩,
  ⟨[16,16,15,12,10],0x3,0x40,1440⟩,
  ⟨[17,16,15,12,10],0x3,0x40,1440⟩,
  ⟨[17,15,12,10],0x7,0x40,1435⟩,
  ⟨[18,15,12,10],0x6,0x40,1435⟩,
  ⟨[19,15,12,10],0x6,0x40,1435⟩,
  ⟨[20,15,12,10],0x6,0x40,1435⟩,
  ⟨[21,15,12,10],0x6,0x40,1435⟩,
  ⟨[22,15,12,10],0x5,0x40,1435⟩,
  ⟨[16,12,10],0x20101c40188014a00cc004c000d,0xc0003002480373000100372240000000180000,1327⟩,
  ⟨[16,16,12,10],0xc300450007,0x9000180007100040,1449⟩,
  ⟨[16,16,16,12,10],0x3,0x40,1450⟩,
  ⟨[17,16,12,10],0x6,0x40,1449⟩,
  ⟨[18,16,12,10],0x6,0x40,1449⟩,
  ⟨[19,16,12,10],0x6,0x40,1449⟩,
  ⟨[20,16,12,10],0x6,0x40,1449⟩]
def gateData91 : Array RowGate := #[
  ⟨[21,16,12,10],0x5,0x40,1449⟩,
  ⟨[22,16,12,10],0x5,0x40,1449⟩,
  ⟨[17,12,10],0x143010500c70089004b000d,0x30000c0004000100000000000,1327⟩,
  ⟨[17,17,12,10],0x6,0x40,1458⟩,
  ⟨[18,17,12,10],0x6,0x40,1458⟩,
  ⟨[19,17,12,10],0x6,0x40,1458⟩,
  ⟨[20,17,12,10],0x5,0x40,1458⟩,
  ⟨[21,17,12,10],0x5,0x40,1458⟩,
  ⟨[18,12,10],0x143010500c70089004b000d,0x30000c0004000100004000000,1327⟩,
  ⟨[18,18,12,10],0x6,0x40,1464⟩,
  ⟨[19,18,12,10],0x5,0x40,1464⟩,
  ⟨[20,18,12,10],0x5,0x40,1464⟩,
  ⟨[21,18,12,10],0x5,0x40,1464⟩,
  ⟨[19,12,10],0x10400c60088004a000c,0xc0004000100000000000,1327⟩,
  ⟨[19,19,12,10],0x5,0x40,1469⟩,
  ⟨[20,19,12,10],0x5,0x40,1469⟩]
def gateData92 : Array RowGate := #[
  ⟨[21,19,12,10],0x5,0x40,1469⟩,
  ⟨[20,12,10],0x10400c60088004a000c,0xc0004000100000000000,1327⟩,
  ⟨[20,20,12,10],0x5,0x40,1473⟩,
  ⟨[21,12,10],0x9,0x0,1327⟩,
  ⟨[22,12,10],0x9,0x0,1327⟩,
  ⟨[23,12,10],0x9,0x0,1327⟩,
  ⟨[24,12,10],0x9,0x0,1327⟩,
  ⟨[25,12,10],0x8,0x0,1327⟩,
  ⟨[26,12,10],0x8,0x0,1327⟩,
  ⟨[27,12,10],0x8,0x0,1327⟩,
  ⟨[13,10],0xe820e030000000000000000000000000000000000000dc20d440c860bc90000000000000000000000000b810b430b060ac80a4a09cc090f000000000000000008c208840847080907cb074d060f04d203d30000000003820345030702ca028c024e01d10153009500540016,0x5c00130005c200c00038000c04038000c0c0b8400e000305382200b40036000900024000900381240b003802c070037f34df8e030000a0037d000a00028000a0037c30028000d101ac90112cdece00a00034601134de903794402c000a0403480113c02000930002003780002003770002003763c000037520000000038dd14000000000,1059⟩,
  ⟨[13,13,10],0x20201c401860149010b00ce004e0010,0xe1800030000c038500e1003830000000000c0000,1482⟩,
  ⟨[13,13,13,10],0x14200c50048000b,0x90001800070801c0020100040,1483⟩,
  ⟨[13,13,13,13,10],0x430006,0x29000080,1484⟩,
  ⟨[13,13,13,13,13,10],0x3,0x80,1485⟩,
  ⟨[14,13,13,13,13,10],0x2,0x40,1485⟩]
def gateData93 : Array RowGate := #[
  ⟨[14,13,13,13,10],0x5,0x80,1484⟩,
  ⟨[15,13,13,13,10],0x4,0x80,1484⟩,
  ⟨[16,13,13,13,10],0x4,0x80,1484⟩,
  ⟨[17,13,13,13,10],0x4,0x80,1484⟩,
  ⟨[18,13,13,13,10],0x4,0x80,1484⟩,
  ⟨[14,13,13,10],0xc200840047000a,0x3c0009040180007000040,1483⟩,
  ⟨[14,14,13,13,10],0x4,0x40,1493⟩,
  ⟨[15,14,13,13,10],0x4,0x80,1493⟩,
  ⟨[16,14,13,13,10],0x4,0x80,1493⟩,
  ⟨[17,14,13,13,10],0x4,0x80,1493⟩,
  ⟨[18,14,13,13,10],0x4,0x80,1493⟩,
  ⟨[15,13,13,10],0xc400460009,0x2400060c01800070c0040,1483⟩,
  ⟨[15,15,13,13,10],0x4,0x80,1499⟩,
  ⟨[16,15,13,13,10],0x4,0x80,1499⟩,
  ⟨[17,15,13,13,10],0x4,0x80,1499⟩,
  ⟨[16,13,13,10],0x8400460009,0xbc0006000040,1483⟩]
def gateData94 : Array RowGate := #[
  ⟨[16,16,13,13,10],0x4,0x80,1503⟩,
  ⟨[17,16,13,13,10],0x3,0x40,1503⟩,
  ⟨[17,13,13,10],0xc400460008,0x2f000240006080040,1483⟩,
  ⟨[17,17,13,13,10],0x3,0x40,1506⟩,
  ⟨[18,13,13,10],0x7,0x40,1483⟩,
  ⟨[19,13,13,10],0x6,0x40,1483⟩,
  ⟨[20,13,13,10],0x6,0x40,1483⟩,
  ⟨[21,13,13,10],0x6,0x40,1483⟩,
  ⟨[22,13,13,10],0x6,0x40,1483⟩,
  ⟨[14,13,10],0x20301c60188010b00cd004d000f,0xe2c038a00e24000000e204387000000000180000,1482⟩,
  ⟨[14,14,13,10],0x10200c400860009,0x6000060001c0001000042,1513⟩,
  ⟨[14,14,14,13,10],0x4,0x40,1514⟩,
  ⟨[15,14,14,13,10],0x4,0x80,1514⟩,
  ⟨[16,14,14,13,10],0x4,0x80,1514⟩,
  ⟨[17,14,14,13,10],0x4,0x80,1514⟩,
  ⟨[15,14,13,10],0x10400860009,0x90001820060001c2001000044,1513⟩]
def gateData95 : Array RowGate := #[
  ⟨[15,15,14,13,10],0x4,0x80,1519⟩,
  ⟨[16,15,14,13,10],0x4,0x80,1519⟩,
  ⟨[17,15,14,13,10],0x3,0x40,1519⟩,
  ⟨[16,14,13,10],0xc400460008,0x3c0057040180007140040,1513⟩,
  ⟨[16,16,14,13,10],0x3,0x40,1523⟩,
  ⟨[17,16,14,13,10],0x3,0x40,1523⟩,
  ⟨[17,14,13,10],0x7,0x40,1513⟩,
  ⟨[18,14,13,10],0x6,0x40,1513⟩,
  ⟨[19,14,13,10],0x6,0x40,1513⟩,
  ⟨[20,14,13,10],0x6,0x40,1513⟩,
  ⟨[21,14,13,10],0x6,0x40,1513⟩,
  ⟨[22,14,13,10],0x5,0x40,1513⟩,
  ⟨[15,13,10],0x1c301850148010a00cd004d000f,0x39000e3c038e00e34038c000000000240000,1482⟩,
  ⟨[15,15,13,10],0x10400860009,0x6000060001c1001000043,1532⟩,
  ⟨[15,15,15,13,10],0x4,0x80,1533⟩,
  ⟨[16,15,15,13,10],0x3,0x40,1533⟩]
def gateData96 : Array RowGate := #[
  ⟨[17,15,15,13,10],0x3,0x40,1533⟩,
  ⟨[16,15,13,10],0xc300450007,0x9000180007100040,1532⟩,
  ⟨[16,16,15,13,10],0x3,0x40,1537⟩,
  ⟨[17,15,13,10],0x6,0x40,1532⟩,
  ⟨[18,15,13,10],0x6,0x40,1532⟩,
  ⟨[19,15,13,10],0x6,0x40,1532⟩,
  ⟨[20,15,13,10],0x6,0x40,1532⟩,
  ⟨[21,15,13,10],0x5,0x40,1532⟩,
  ⟨[22,15,13,10],0x5,0x40,1532⟩,
  ⟨[16,13,10],0x1c1018401460109008c004c000d,0x300e50039300e48000400e448004000000,1482⟩,
  ⟨[16,16,13,10],0xc300450007,0x180001800070c0040,1545⟩,
  ⟨[16,16,16,13,10],0x3,0x40,1546⟩,
  ⟨[17,16,13,10],0x6,0x40,1545⟩,
  ⟨[18,16,13,10],0x6,0x40,1545⟩,
  ⟨[19,16,13,10],0x6,0x40,1545⟩,
  ⟨[20,16,13,10],0x5,0x40,1545⟩]
def gateData97 : Array RowGate := #[
  ⟨[21,16,13,10],0x5,0x40,1545⟩,
  ⟨[17,13,10],0x143010500c70089004b000d,0x30000c0003000100000000000,1482⟩,
  ⟨[17,17,13,10],0x6,0x40,1553⟩,
  ⟨[18,17,13,10],0x6,0x40,1553⟩,
  ⟨[19,17,13,10],0x5,0x40,1553⟩,
  ⟨[20,17,13,10],0x5,0x40,1553⟩,
  ⟨[21,17,13,10],0x5,0x40,1553⟩,
  ⟨[18,13,10],0x10400c60088004a000c,0xc0003000100000000000,1482⟩,
  ⟨[18,18,13,10],0x5,0x40,1559⟩,
  ⟨[19,18,13,10],0x5,0x40,1559⟩,
  ⟨[20,18,13,10],0x5,0x40,1559⟩,
  ⟨[21,18,13,10],0x5,0x40,1559⟩,
  ⟨[19,13,10],0x10400c60088004a000c,0xc0003000100000000000,1482⟩,
  ⟨[19,19,13,10],0x5,0x40,1564⟩,
  ⟨[20,19,13,10],0x5,0x40,1564⟩,
  ⟨[20,13,10],0x10400c60088004a000c,0xc0003000200000000000,1482⟩]
def gateData98 : Array RowGate := #[
  ⟨[20,20,13,10],0x5,0x40,1567⟩,
  ⟨[21,13,10],0x9,0x0,1482⟩,
  ⟨[22,13,10],0x9,0x0,1482⟩,
  ⟨[23,13,10],0x9,0x0,1482⟩,
  ⟨[24,13,10],0x8,0x0,1482⟩,
  ⟨[25,13,10],0x8,0x0,1482⟩,
  ⟨[26,13,10],0x8,0x0,1482⟩,
  ⟨[27,13,10],0x8,0x0,1482⟩,
  ⟨[14,10],0xd010cc20000000000000000000000000000000000000c810c430b850b4700000000000000000000000000000b020ac50a870a09094c088e00000000000000000841080407c60788074a06cd060f04d103d20000000003810344030702c9028b024d01900112009400540016,0x7c001f001b0003300054006c04e9040250002c00230008c002300e8c801c00e88a3a12c08403a030e7cd02b000a0039e00090002400104039d30090039c34e6ce00b00028400d28e68f3994002c000a18034c39844010002a00020000800020039700000000018e58c00000e54c000000011000000000,1059⟩,
  ⟨[14,14,10],0x1c301850147010a008d004d000f,0x30000c00030000c000000e944004000000,1576⟩,
  ⟨[14,14,14,10],0xc400460009,0x1800070c01c0020140040,1577⟩,
  ⟨[14,14,14,14,10],0x4,0x80,1578⟩,
  ⟨[15,14,14,14,10],0x4,0x80,1578⟩,
  ⟨[16,14,14,14,10],0x4,0x80,1578⟩,
  ⟨[17,14,14,14,10],0x3,0x40,1578⟩,
  ⟨[15,14,14,10],0x10400860009,0x6000060001c1001000043,1577⟩]
def gateData99 : Array RowGate := #[
  ⟨[15,15,14,14,10],0x4,0x80,1583⟩,
  ⟨[16,15,14,14,10],0x3,0x40,1583⟩,
  ⟨[17,15,14,14,10],0x3,0x40,1583⟩,
  ⟨[16,14,14,10],0xc300450007,0x18000180007100040,1577⟩,
  ⟨[16,16,14,14,10],0x3,0x40,1587⟩,
  ⟨[17,14,14,10],0x6,0x40,1577⟩,
  ⟨[18,14,14,10],0x6,0x40,1577⟩,
  ⟨[19,14,14,10],0x6,0x40,1577⟩,
  ⟨[20,14,14,10],0x6,0x40,1577⟩,
  ⟨[21,14,14,10],0x5,0x40,1577⟩,
  ⟨[22,14,14,10],0x5,0x40,1577⟩,
  ⟨[15,14,10],0x1c101840147010900cc004c000d,0x300ea403a800e9c03a6000000000040000,1576⟩,
  ⟨[15,15,14,10],0x8300450007,0x180007000040,1595⟩,
  ⟨[15,15,15,14,10],0x3,0x40,1596⟩,
  ⟨[16,15,15,14,10],0x3,0x40,1596⟩,
  ⟨[16,15,14,10],0xc300450007,0x180001800070c0040,1595⟩]
def gateData100 : Array RowGate := #[
  ⟨[16,16,15,14,10],0x3,0x40,1599⟩,
  ⟨[17,15,14,10],0x6,0x40,1595⟩,
  ⟨[18,15,14,10],0x6,0x40,1595⟩,
  ⟨[19,15,14,10],0x6,0x40,1595⟩,
  ⟨[20,15,14,10],0x5,0x40,1595⟩,
  ⟨[21,15,14,10],0x5,0x40,1595⟩,
  ⟨[16,14,10],0x20101c40186010900cc004c000d,0xc03ad00eb0000000eac13aa000000000100000,1576⟩,
  ⟨[16,16,14,10],0xc300450007,0x18000180007080040,1606⟩,
  ⟨[16,16,16,14,10],0x3,0x40,1607⟩,
  ⟨[17,16,14,10],0x6,0x40,1606⟩,
  ⟨[18,16,14,10],0x6,0x40,1606⟩,
  ⟨[19,16,14,10],0x5,0x40,1606⟩,
  ⟨[20,16,14,10],0x5,0x40,1606⟩,
  ⟨[21,16,14,10],0x5,0x40,1606⟩,
  ⟨[17,14,10],0x142010400c60088004a000c,0x30000c0003000100000000000,1576⟩,
  ⟨[17,17,14,10],0x6,0x40,1614⟩]
def gateData101 : Array RowGate := #[
  ⟨[18,17,14,10],0x5,0x40,1614⟩,
  ⟨[19,17,14,10],0x5,0x40,1614⟩,
  ⟨[20,17,14,10],0x5,0x40,1614⟩,
  ⟨[21,17,14,10],0x5,0x40,1614⟩,
  ⟨[18,14,10],0x10400c60088004a000c,0xc0003000200000000000,1576⟩,
  ⟨[18,18,14,10],0x5,0x40,1620⟩,
  ⟨[19,18,14,10],0x5,0x40,1620⟩,
  ⟨[20,18,14,10],0x5,0x40,1620⟩,
  ⟨[19,14,10],0x10400c60088004a000c,0xebc03ae000200004000000,1576⟩,
  ⟨[19,19,14,10],0x5,0x40,1624⟩,
  ⟨[20,19,14,10],0x5,0x40,1624⟩,
  ⟨[20,14,10],0xc500870049000b,0x3000200000000000,1576⟩,
  ⟨[20,20,14,10],0x4,0x40,1627⟩,
  ⟨[21,14,10],0x9,0x0,1576⟩,
  ⟨[22,14,10],0x9,0x0,1576⟩,
  ⟨[23,14,10],0x8,0x0,1576⟩]
def gateData102 : Array RowGate := #[
  ⟨[24,14,10],0x8,0x0,1576⟩,
  ⟨[25,14,10],0x8,0x0,1576⟩,
  ⟨[26,14,10],0x8,0x0,1576⟩,
  ⟨[15,10],0xb8100000000000000000000000000000000000000000b020ac40a8600000000000000000000000000000a410a0409c608c8080a074d00000000000000000000070306c50687064a05cc050e041003110000000002c102840246020901cb018d014f0111009300530014,0xe4001300ef413bc00120000c00098002600038000c0c0b853bb1c038000c14ee8901a00ee4b3b83009000240009000240010c03b72c0b003b630ed4d01c00130d00d38ed0f00c0002c400a2803500040024c002a00ecc000800ec803b100ec0000000010f000000000,1059⟩,
  ⟨[15,15,10],0x1c1018401470109008b004c000d,0x3c200f0403c000efc000000ef86004000000,1635⟩,
  ⟨[15,15,15,10],0x8300450007,0x180007000040,1636⟩,
  ⟨[15,15,15,15,10],0x3,0x40,1637⟩,
  ⟨[16,15,15,15,10],0x3,0x40,1637⟩,
  ⟨[16,15,15,10],0xc300450007,0x240006080180007080040,1636⟩,
  ⟨[16,16,15,15,10],0x3,0x40,1640⟩,
  ⟨[17,15,15,10],0x6,0x40,1636⟩,
  ⟨[18,15,15,10],0x6,0x40,1636⟩,
  ⟨[19,15,15,10],0x5,0x40,1636⟩,
  ⟨[20,15,15,10],0x5,0x40,1636⟩,
  ⟨[21,15,15,10],0x5,0x40,1636⟩,
  ⟨[16,15,10],0x1c20184014600c8004a000c,0x30000c00030000000040c00000000c0000,1635⟩]
def gateData103 : Array RowGate := #[
  ⟨[16,16,15,10],0x6,0x40,1647⟩,
  ⟨[17,16,15,10],0x6,0x40,1647⟩,
  ⟨[18,16,15,10],0x5,0x40,1647⟩,
  ⟨[19,16,15,10],0x5,0x40,1647⟩,
  ⟨[20,16,15,10],0x5,0x40,1647⟩,
  ⟨[21,16,15,10],0x5,0x40,1647⟩,
  ⟨[17,15,10],0x184014600c8004a000c,0xf1003c3000000004140000000140000,1635⟩,
  ⟨[17,17,15,10],0x5,0x40,1654⟩,
  ⟨[18,17,15,10],0x5,0x40,1654⟩,
  ⟨[19,17,15,10],0x5,0x40,1654⟩,
  ⟨[20,17,15,10],0x5,0x40,1654⟩,
  ⟨[18,15,10],0x144010600c8004a000c,0x3c600f140003000000000200000,1635⟩,
  ⟨[18,18,15,10],0x5,0x40,1659⟩,
  ⟨[19,18,15,10],0x5,0x40,1659⟩,
  ⟨[20,18,15,10],0x5,0x40,1659⟩,
  ⟨[19,15,10],0x10300c500870049000b,0xc0003000200004000000,1635⟩]
def gateData104 : Array RowGate := #[
  ⟨[19,19,15,10],0x5,0x40,1663⟩,
  ⟨[20,19,15,10],0x4,0x40,1663⟩,
  ⟨[20,15,10],0x9,0x0,1635⟩,
  ⟨[21,15,10],0x9,0x0,1635⟩,
  ⟨[22,15,10],0x8,0x0,1635⟩,
  ⟨[23,15,10],0x8,0x0,1635⟩,
  ⟨[24,15,10],0x8,0x0,1635⟩,
  ⟨[25,15,10],0x8,0x0,1635⟩,
  ⟨[26,15,10],0x7,0x0,1635⟩,
  ⟨[16,10],0x9c1090308c5000000000000000000000000000000000883084507c706c905cb0000000000000000000005820544050604c8048a040c038e031000000000000002c202850247020901cc018d010f009100520014,0x3cf0007c03ce04f34206f000cc00330011003cc1805c00150403863cb2005c00150c03883ca2808c00230008c00230008c001c00f24b02100f20d02100028e004000a800080002003c7000200000000008000000003000000000,1059⟩,
  ⟨[16,16,10],0x142010400c60088004a000c,0x3d200f4403d00000c0000000000,1673⟩,
  ⟨[16,16,16,10],0x6,0x40,1674⟩,
  ⟨[17,16,16,10],0x5,0x40,1674⟩,
  ⟨[18,16,16,10],0x5,0x40,1674⟩,
  ⟨[19,16,16,10],0x5,0x40,1674⟩,
  ⟨[20,16,16,10],0x5,0x40,1674⟩]
def gateData105 : Array RowGate := #[
  ⟨[17,16,10],0x14400c60088004a000c,0x3d40001003d30400c0004000000,1673⟩,
  ⟨[17,17,16,10],0x5,0x40,1680⟩,
  ⟨[18,17,16,10],0x5,0x40,1680⟩,
  ⟨[19,17,16,10],0x5,0x40,1680⟩,
  ⟨[20,17,16,10],0x5,0x40,1680⟩,
  ⟨[18,16,10],0x10300c500870049000b,0xf5803d50000c0000000000,1673⟩,
  ⟨[18,18,16,10],0x5,0x40,1685⟩,
  ⟨[19,18,16,10],0x5,0x40,1685⟩,
  ⟨[20,18,16,10],0x4,0x40,1685⟩,
  ⟨[19,16,10],0xc400860048000a,0x30000c0000000000,1673⟩,
  ⟨[19,19,16,10],0x4,0x40,1689⟩,
  ⟨[20,16,10],0x9,0x0,1673⟩,
  ⟨[21,16,10],0x8,0x0,1673⟩,
  ⟨[22,16,10],0x8,0x0,1673⟩,
  ⟨[23,16,10],0x8,0x0,1673⟩,
  ⟨[24,16,10],0x8,0x0,1673⟩]
def gateData106 : Array RowGate := #[
  ⟨[25,16,10],0x7,0x0,1673⟩,
  ⟨[26,16,10],0x7,0x0,1673⟩,
  ⟨[17,10],0xac20a44000000000000000000000000000000000a02094408860788068a000000000000000000000642060405c60588050a048c040e0350000000000000030102c40287024a020b01cd014e00d000510013,0x3e1000e000340c12800170005423e00c05c006408f7c50130005c201518f7870130005c401520f74902300f70002600098002600f6c902600f68b02100f64d01a00f60e3d73c0100008000200008000200008000100000280000000180000000080000,1059⟩,
  ⟨[17,17,10],0x10300c500870049000b,0xf8c03e20000c0000000000,1698⟩,
  ⟨[17,17,17,10],0x5,0x40,1699⟩,
  ⟨[18,17,17,10],0x5,0x40,1699⟩,
  ⟨[19,17,17,10],0x5,0x40,1699⟩,
  ⟨[20,17,17,10],0x4,0x40,1699⟩,
  ⟨[18,17,10],0x10300c500870049000b,0x23c03e500f900000000000,1698⟩,
  ⟨[18,18,17,10],0x5,0x40,1704⟩,
  ⟨[19,18,17,10],0x4,0x40,1704⟩,
  ⟨[19,17,10],0xc400860048000a,0x3e60000c0000000000,1698⟩,
  ⟨[19,19,17,10],0x4,0x40,1707⟩,
  ⟨[20,17,10],0x8,0x0,1698⟩,
  ⟨[21,17,10],0x8,0x0,1698⟩,
  ⟨[22,17,10],0x8,0x0,1698⟩]
def gateData107 : Array RowGate := #[
  ⟨[23,17,10],0x8,0x0,1698⟩,
  ⟨[24,17,10],0x7,0x0,1698⟩,
  ⟨[25,17,10],0x7,0x0,1698⟩,
  ⟨[18,10],0xb03000000000000000000000000000000000ac10a030945084707090000000000000000000006c10683064506070509048b040d034f0000000000000000030202c50289020b01cc014e011100900012,0x45000f8103a0004c003a04fc82013000e823f1100640013080e833f01807c00190404c43ef1cfb8803c000980033000cc000e00030402e1cfb4803300fb0a01a00facc02500fa8d3e938010000500020000800fa0a00800020000034f9c0000000005000000001,1059⟩,
  ⟨[18,18,10],0xc400860048000a,0x3f400fcc0000000000,1715⟩,
  ⟨[18,18,18,10],0x4,0x40,1716⟩,
  ⟨[19,18,18,10],0x4,0x40,1716⟩,
  ⟨[19,18,10],0xc400860048000a,0x3f600fd40000000000,1715⟩,
  ⟨[19,19,18,10],0x4,0x40,1719⟩,
  ⟨[20,18,10],0x8,0x0,1715⟩,
  ⟨[21,18,10],0x8,0x0,1715⟩,
  ⟨[22,18,10],0x8,0x0,1715⟩,
  ⟨[23,18,10],0x7,0x0,1715⟩,
  ⟨[24,18,10],0x7,0x0,1715⟩,
  ⟨[25,18,10],0x7,0x0,1715⟩,
  ⟨[19,10],0x2830245020701c9018b010d008f0011,0x10000800014000400000b000000008000000004,1059⟩]
def gateData108 : Array RowGate := #[
  ⟨[19,19,10],0x8,0x0,1727⟩,
  ⟨[20,19,10],0x8,0x0,1727⟩,
  ⟨[21,19,10],0x8,0x0,1727⟩,
  ⟨[22,19,10],0x7,0x0,1727⟩,
  ⟨[23,19,10],0x7,0x0,1727⟩,
  ⟨[24,19,10],0x7,0x0,1727⟩,
  ⟨[25,19,10],0x7,0x0,1727⟩,
  ⟨[20,10],0x243020501c70189014b010d008f0011,0x400020000500014000000000a000000007,1059⟩,
  ⟨[20,20,10],0x8,0x0,1735⟩,
  ⟨[21,20,10],0x7,0x0,1735⟩,
  ⟨[22,20,10],0x7,0x0,1735⟩,
  ⟨[23,20,10],0x7,0x0,1735⟩,
  ⟨[24,20,10],0x7,0x0,1735⟩,
  ⟨[21,10],0x20401c60188014a010c008e0010,0x10000500014000400000c000000009,1059⟩,
  ⟨[21,21,10],0x7,0x0,1741⟩,
  ⟨[22,21,10],0x7,0x0,1741⟩]
def gateData109 : Array RowGate := #[
  ⟨[23,21,10],0x7,0x0,1741⟩,
  ⟨[24,21,10],0x6,0x0,1741⟩,
  ⟨[22,10],0x1c401860148010a00cc008e0010,0x400014000500014000000000b,1059⟩,
  ⟨[22,22,10],0x7,0x0,1746⟩,
  ⟨[23,22,10],0x6,0x0,1746⟩,
  ⟨[24,22,10],0x6,0x0,1746⟩,
  ⟨[23,10],0x1850147010900cb008d000f,0x500014000000000d,1059⟩,
  ⟨[23,23,10],0x6,0x0,1750⟩,
  ⟨[24,10],0xc,0x0,1059⟩,
  ⟨[25,10],0xc,0x0,1059⟩,
  ⟨[26,10],0xc,0x0,1059⟩,
  ⟨[27,10],0xb,0x0,1059⟩,
  ⟨[28,10],0xb,0x0,1059⟩,
  ⟨[29,10],0xb,0x0,1059⟩,
  ⟨[30,10],0xa,0x0,1059⟩,
  ⟨[31,10],0xa,0x0,1059⟩]
def gateData110 : Array RowGate := #[
  ⟨[11],0x1a421a0519c70000000000000000000000000000000019821944190618c8188a00000000000000000000000000001843180517c71789174b170d00000000000000000000000016c416861648160a15cc158e154f0000000000000000150314c514871449140b13cd134f12d1121400000000000011c411861148110a10cd104f0f920ed40dd60cd8000000000c850c470c0a0bcd0b100a5209d408d60798065a051b04c40486044a040d038f0312029401d601580119009b005d001d,0x10bc042e050b4042c010ac042a010a404280109c04260109404240108c04220108404200107c041e01074009400098001a01070041b01068041900154002c000b004183807004174007004164905534140104c0412001880411000d80410380d8040f41039103601035240c4c0b0006b3c045040b540b0000d2c045240a5d0240408001a00030000dc040739018f037010150404440dc00143803400111c051040354028000d04044901449009700a0003430112c051440164028000d14044d01459001a3ff00ff803fd00014000800ff0d00500fed000500000f0000000083fa5000003f950000000000fe0d3f7000000,0⟩,
  ⟨[11,11],0xf8200000000000000000000000000000000000000000f410f030e45000000000000000000000000000000000e020dc40d460c880c4a0000000000000000000000000bc20b440a870a490a0b098e0910000000000000000008c20884084707ca074c06ce0651051304150000000003c203850347030a024d01cf01910113009500570017,0x38000b0002c000c0002c143c10034000d00028000d08028000d110ec7036000c8004e04044004e08044004e0d0e86058001600030010e4d037010e0f0400010000400010004372410004362c10004353410004344004400142416ca016450cd200d0004420142c05930080002000080002000000000044322400004310d0c0000000010d000000105004000000,1760⟩,
  ⟨[11,11,11],0x243020601c8018b014d00cf00510012,0x30000c0003010f8043d000100004340000004100000,1761⟩,
  ⟨[11,11,11,11],0x1c3018600c9004b000d,0x1b0007400070008020901008000491c0040,1762⟩,
  ⟨[11,11,11,11,11],0x8400460008,0xa40029000080,1763⟩,
  ⟨[11,11,11,11,11,11],0x420004,0x6d000080,1764⟩,
  ⟨[11,11,11,11,11,11,11],0x2,0x40,1765⟩,
  ⟨[12,11,11,11,11,11,11],0x2,0x40,1765⟩,
  ⟨[12,11,11,11,11,11],0x420004,0x6d000080,1764⟩,
  ⟨[12,12,11,11,11,11,11],0x2,0x40,1768⟩,
  ⟨[13,11,11,11,11,11],0x4,0x80,1764⟩,
  ⟨[14,11,11,11,11,11],0x3,0x40,1764⟩,
  ⟨[15,11,11,11,11,11],0x3,0x40,1764⟩,
  ⟨[16,11,11,11,11,11],0x3,0x40,1764⟩,
  ⟨[12,11,11,11,11],0x8300460008,0x780029000080,1763⟩,
  ⟨[12,12,11,11,11,11],0x420004,0x7d000080,1774⟩]
def gateData111 : Array RowGate := #[
  ⟨[12,12,12,11,11,11,11],0x2,0x40,1775⟩,
  ⟨[13,12,11,11,11,11],0x3,0x40,1774⟩,
  ⟨[14,12,11,11,11,11],0x3,0x40,1774⟩,
  ⟨[15,12,11,11,11,11],0x3,0x40,1774⟩,
  ⟨[16,12,11,11,11,11],0x3,0x40,1774⟩,
  ⟨[13,11,11,11,11],0x8300450007,0x78001e000080,1763⟩,
  ⟨[13,13,11,11,11,11],0x3,0x40,1781⟩,
  ⟨[14,13,11,11,11,11],0x3,0x40,1781⟩,
  ⟨[15,13,11,11,11,11],0x3,0x40,1781⟩,
  ⟨[14,11,11,11,11],0x8100440007,0x1c001e000080,1763⟩,
  ⟨[14,14,11,11,11,11],0x3,0x80,1785⟩,
  ⟨[15,14,11,11,11,11],0x3,0x80,1785⟩,
  ⟨[15,11,11,11,11],0x8100440007,0x1c001d000080,1763⟩,
  ⟨[15,15,11,11,11,11],0x3,0x80,1788⟩,
  ⟨[16,11,11,11,11],0x5,0x40,1763⟩,
  ⟨[17,11,11,11,11],0x5,0x40,1763⟩]
def gateData112 : Array RowGate := #[
  ⟨[18,11,11,11,11],0x5,0x40,1763⟩,
  ⟨[19,11,11,11,11],0x5,0x40,1763⟩,
  ⟨[20,11,11,11,11],0x4,0x40,1763⟩,
  ⟨[12,11,11,11],0x10100c50088004a000d,0x3c001b00074001d000040,1762⟩,
  ⟨[12,12,11,11,11],0x8200440007,0x780029000080,1795⟩,
  ⟨[12,12,12,11,11,11],0x3,0x40,1796⟩,
  ⟨[13,12,12,11,11,11],0x3,0x80,1796⟩,
  ⟨[14,12,12,11,11,11],0x3,0x80,1796⟩,
  ⟨[15,12,12,11,11,11],0x3,0x80,1796⟩,
  ⟨[13,12,11,11,11],0x8200440007,0x78001e000080,1795⟩,
  ⟨[13,13,12,11,11,11],0x3,0x40,1801⟩,
  ⟨[14,13,12,11,11,11],0x3,0x80,1801⟩,
  ⟨[15,13,12,11,11,11],0x3,0x80,1801⟩,
  ⟨[14,12,11,11,11],0x8100440007,0x1c001e000080,1795⟩,
  ⟨[14,14,12,11,11,11],0x3,0x80,1805⟩,
  ⟨[15,14,12,11,11,11],0x3,0x80,1805⟩]
def gateData113 : Array RowGate := #[
  ⟨[15,12,11,11,11],0x5,0x80,1795⟩,
  ⟨[16,12,11,11,11],0x5,0x80,1795⟩,
  ⟨[17,12,11,11,11],0x5,0x80,1795⟩,
  ⟨[18,12,11,11,11],0x5,0x80,1795⟩,
  ⟨[19,12,11,11,11],0x4,0x40,1795⟩,
  ⟨[13,11,11,11],0x1040088004a000c,0x60001b010fc701d000040,1762⟩,
  ⟨[13,13,11,11,11],0x8200440007,0xc40031000080,1813⟩,
  ⟨[13,13,13,11,11,11],0x3,0x40,1814⟩,
  ⟨[14,13,13,11,11,11],0x3,0x40,1814⟩,
  ⟨[15,13,13,11,11,11],0x3,0x80,1814⟩,
  ⟨[14,13,11,11,11],0x8100440007,0x1c0031000080,1813⟩,
  ⟨[14,14,13,11,11,11],0x3,0x80,1818⟩,
  ⟨[15,13,11,11,11],0x5,0x80,1813⟩,
  ⟨[16,13,11,11,11],0x5,0x80,1813⟩,
  ⟨[17,13,11,11,11],0x5,0x80,1813⟩,
  ⟨[18,13,11,11,11],0x4,0x40,1813⟩]
def gateData114 : Array RowGate := #[
  ⟨[19,13,11,11,11],0x4,0x40,1813⟩,
  ⟨[14,11,11,11],0xc300860049000b,0x2f00060001b000040,1762⟩,
  ⟨[14,14,11,11,11],0x430006,0x1e000080,1825⟩,
  ⟨[14,14,14,11,11,11],0x3,0x80,1826⟩,
  ⟨[15,14,11,11,11],0x5,0x80,1825⟩,
  ⟨[16,14,11,11,11],0x5,0x80,1825⟩,
  ⟨[17,14,11,11,11],0x4,0x80,1825⟩,
  ⟨[18,14,11,11,11],0x4,0x80,1825⟩,
  ⟨[19,14,11,11,11],0x4,0x80,1825⟩,
  ⟨[15,11,11,11],0x14100c50047000a,0x270003c0009040180007180040,1762⟩,
  ⟨[15,15,11,11,11],0x5,0x80,1833⟩,
  ⟨[16,15,11,11,11],0x4,0x80,1833⟩,
  ⟨[17,15,11,11,11],0x4,0x80,1833⟩,
  ⟨[18,15,11,11,11],0x4,0x80,1833⟩,
  ⟨[16,11,11,11],0x1050087000a,0xbc0009000183001000044,1762⟩,
  ⟨[16,16,11,11,11],0x4,0xd40,1838⟩]
def gateData115 : Array RowGate := #[
  ⟨[17,16,11,11,11],0x4,0xd40,1838⟩,
  ⟨[18,16,11,11,11],0x4,0xd40,1838⟩,
  ⟨[17,11,11,11],0x1040086000a,0x270003c3009000185001000046,1762⟩,
  ⟨[17,17,11,11,11],0x4,0xd40,1842⟩,
  ⟨[18,17,11,11,11],0x4,0xd40,1842⟩,
  ⟨[18,11,11,11],0x7,0x40,1762⟩,
  ⟨[19,11,11,11],0x7,0x40,1762⟩,
  ⟨[20,11,11,11],0x7,0x40,1762⟩,
  ⟨[21,11,11,11],0x7,0x40,1762⟩,
  ⟨[22,11,11,11],0x6,0x40,1762⟩,
  ⟨[23,11,11,11],0x6,0x40,1762⟩,
  ⟨[12,11,11],0x20201c50188014a010c008f00510011,0xc0003011100443011080000011048440000000,1761⟩,
  ⟨[12,12,11,11],0x10100c40088004a000c,0x24001b00074001d000040,1851⟩,
  ⟨[12,12,12,11,11],0x8200440007,0xc40029000080,1852⟩,
  ⟨[12,12,12,12,11,11],0x3,0x40,1853⟩,
  ⟨[13,12,12,12,11,11],0x3,0x40,1853⟩]
def gateData116 : Array RowGate := #[
  ⟨[14,12,12,12,11,11],0x3,0x80,1853⟩,
  ⟨[15,12,12,12,11,11],0x3,0x80,1853⟩,
  ⟨[13,12,12,11,11],0x8200440007,0xc4001e000080,1852⟩,
  ⟨[13,13,12,12,11,11],0x3,0x40,1858⟩,
  ⟨[14,13,12,12,11,11],0x3,0x40,1858⟩,
  ⟨[15,13,12,12,11,11],0x3,0x80,1858⟩,
  ⟨[14,12,12,11,11],0x8100440007,0x1c001e000080,1852⟩,
  ⟨[14,14,12,12,11,11],0x3,0x80,1862⟩,
  ⟨[15,12,12,11,11],0x5,0x80,1852⟩,
  ⟨[16,12,12,11,11],0x5,0x80,1852⟩,
  ⟨[17,12,12,11,11],0x5,0x80,1852⟩,
  ⟨[18,12,12,11,11],0x4,0x40,1852⟩,
  ⟨[19,12,12,11,11],0x4,0x40,1852⟩,
  ⟨[13,12,11,11],0x10300c70089000c,0x24001b000740001000042,1851⟩,
  ⟨[13,13,12,11,11],0x8100440007,0x800029000080,1869⟩,
  ⟨[13,13,13,12,11,11],0x3,0x80,1870⟩]
def gateData117 : Array RowGate := #[
  ⟨[14,13,13,12,11,11],0x3,0x80,1870⟩,
  ⟨[14,13,12,11,11],0x430006,0x1e000080,1869⟩,
  ⟨[14,14,13,12,11,11],0x3,0x80,1873⟩,
  ⟨[15,13,12,11,11],0x5,0x80,1869⟩,
  ⟨[16,13,12,11,11],0x5,0x80,1869⟩,
  ⟨[17,13,12,11,11],0x4,0x80,1869⟩,
  ⟨[18,13,12,11,11],0x4,0x80,1869⟩,
  ⟨[19,13,12,11,11],0x4,0x80,1869⟩,
  ⟨[14,12,11,11],0x10100850049000a,0x3c000900018201b000040,1851⟩,
  ⟨[14,14,12,11,11],0x430005,0x31000080,1880⟩,
  ⟨[14,14,14,12,11,11],0x2,0x40,1881⟩,
  ⟨[15,14,12,11,11],0x5,0x80,1880⟩,
  ⟨[16,14,12,11,11],0x4,0x80,1880⟩,
  ⟨[17,14,12,11,11],0x4,0x80,1880⟩,
  ⟨[18,14,12,11,11],0x4,0x80,1880⟩,
  ⟨[15,12,11,11],0x10100c50047000a,0x9c0018000180007140040,1851⟩]
def gateData118 : Array RowGate := #[
  ⟨[15,15,12,11,11],0x4,0x80,1887⟩,
  ⟨[16,15,12,11,11],0x4,0x80,1887⟩,
  ⟨[17,15,12,11,11],0x4,0x80,1887⟩,
  ⟨[18,15,12,11,11],0x4,0x80,1887⟩,
  ⟨[16,12,11,11],0xc40046000a,0xf000240006080040,1851⟩,
  ⟨[16,16,12,11,11],0x4,0x80,1892⟩,
  ⟨[17,16,12,11,11],0x4,0xd40,1892⟩,
  ⟨[18,16,12,11,11],0x4,0xd40,1892⟩,
  ⟨[17,12,11,11],0xc400460009,0x9c000f080240006100040,1851⟩,
  ⟨[17,17,12,11,11],0x4,0x80,1896⟩,
  ⟨[18,12,11,11],0x7,0x40,1851⟩,
  ⟨[19,12,11,11],0x7,0x40,1851⟩,
  ⟨[20,12,11,11],0x7,0x40,1851⟩,
  ⟨[21,12,11,11],0x6,0x40,1851⟩,
  ⟨[22,12,11,11],0x6,0x40,1851⟩,
  ⟨[23,12,11,11],0x6,0x40,1851⟩]
def gateData119 : Array RowGate := #[
  ⟨[13,11,11],0x20201c501870149010c00ce00500010,0xc00030000c0003011180445000000004340000,1761⟩,
  ⟨[13,13,11,11],0xc300860049000b,0x180006c001d000040,1904⟩,
  ⟨[13,13,13,11,11],0x430006,0x29000080,1905⟩,
  ⟨[13,13,13,13,11,11],0x3,0x80,1906⟩,
  ⟨[14,13,13,13,11,11],0x3,0x80,1906⟩,
  ⟨[14,13,13,11,11],0x430005,0x1e000080,1905⟩,
  ⟨[14,14,13,13,11,11],0x2,0x40,1909⟩,
  ⟨[15,13,13,11,11],0x5,0x80,1905⟩,
  ⟨[16,13,13,11,11],0x4,0x40,1905⟩,
  ⟨[17,13,13,11,11],0x4,0x40,1905⟩,
  ⟨[18,13,13,11,11],0x4,0x80,1905⟩,
  ⟨[14,13,11,11],0x14100c50047000a,0xf000240006040180007040040,1904⟩,
  ⟨[14,14,13,11,11],0x5,0x80,1915⟩,
  ⟨[15,14,13,11,11],0x4,0x80,1915⟩,
  ⟨[16,14,13,11,11],0x4,0x80,1915⟩,
  ⟨[17,14,13,11,11],0x4,0x80,1915⟩]
def gateData120 : Array RowGate := #[
  ⟨[18,14,13,11,11],0x4,0x80,1915⟩,
  ⟨[15,13,11,11],0x10100c40047000a,0x9c0009000180007100040,1904⟩,
  ⟨[15,15,13,11,11],0x4,0x80,1921⟩,
  ⟨[16,15,13,11,11],0x4,0x80,1921⟩,
  ⟨[17,15,13,11,11],0x4,0x80,1921⟩,
  ⟨[18,15,13,11,11],0x4,0x80,1921⟩,
  ⟨[16,13,11,11],0xc400460009,0x3c00090c0240006040040,1904⟩,
  ⟨[16,16,13,11,11],0x4,0x80,1926⟩,
  ⟨[17,16,13,11,11],0x4,0x80,1926⟩,
  ⟨[17,13,11,11],0xc400460008,0x270003c107e0802400060c0040,1904⟩,
  ⟨[17,17,13,11,11],0x3,0x40,1929⟩,
  ⟨[18,13,11,11],0x7,0x40,1904⟩,
  ⟨[19,13,11,11],0x7,0x40,1904⟩,
  ⟨[20,13,11,11],0x6,0x40,1904⟩,
  ⟨[21,13,11,11],0x6,0x40,1904⟩,
  ⟨[22,13,11,11],0x6,0x40,1904⟩]
def gateData121 : Array RowGate := #[
  ⟨[23,13,11,11],0x6,0x40,1904⟩,
  ⟨[14,11,11],0x241020401c70189010b00ce004e0010,0x30000c0449002440000011204447000000004040000,1761⟩,
  ⟨[14,14,11,11],0x10200c40087000a,0xf000241006000740001000043,1937⟩,
  ⟨[14,14,14,11,11],0x4,0x40,1938⟩,
  ⟨[15,14,14,11,11],0x4,0x80,1938⟩,
  ⟨[16,14,14,11,11],0x4,0x80,1938⟩,
  ⟨[17,14,14,11,11],0x4,0x80,1938⟩,
  ⟨[18,14,14,11,11],0x4,0x80,1938⟩,
  ⟨[15,14,11,11],0xc400460009,0x2400060c01800070c0040,1937⟩,
  ⟨[15,15,14,11,11],0x4,0x80,1944⟩,
  ⟨[16,15,14,11,11],0x4,0x80,1944⟩,
  ⟨[17,15,14,11,11],0x4,0x80,1944⟩,
  ⟨[16,14,11,11],0x8400460009,0xf000242006000040,1937⟩,
  ⟨[16,16,14,11,11],0x4,0x80,1948⟩,
  ⟨[17,16,14,11,11],0x3,0x40,1948⟩,
  ⟨[17,14,11,11],0xc400460008,0x2f000240006080040,1937⟩]
def gateData122 : Array RowGate := #[
  ⟨[17,17,14,11,11],0x3,0x40,1951⟩,
  ⟨[18,14,11,11],0x7,0x40,1937⟩,
  ⟨[19,14,11,11],0x6,0x40,1937⟩,
  ⟨[20,14,11,11],0x6,0x40,1937⟩,
  ⟨[21,14,11,11],0x6,0x40,1937⟩,
  ⟨[22,14,11,11],0x6,0x40,1937⟩,
  ⟨[15,11,11],0x20301c60188010b00cd004d000f,0xc00030000c00000112c244a000000000280000,1761⟩,
  ⟨[15,15,11,11],0x10400860009,0x90001820060001c2001000044,1958⟩,
  ⟨[15,15,15,11,11],0x4,0x80,1959⟩,
  ⟨[16,15,15,11,11],0x4,0x80,1959⟩,
  ⟨[17,15,15,11,11],0x3,0x40,1959⟩,
  ⟨[16,15,11,11],0xc400460008,0x3c0057040180007140040,1958⟩,
  ⟨[16,16,15,11,11],0x3,0x40,1963⟩,
  ⟨[17,16,15,11,11],0x3,0x40,1963⟩,
  ⟨[17,15,11,11],0x7,0x40,1958⟩,
  ⟨[18,15,11,11],0x6,0x40,1958⟩]
def gateData123 : Array RowGate := #[
  ⟨[19,15,11,11],0x6,0x40,1958⟩,
  ⟨[20,15,11,11],0x6,0x40,1958⟩,
  ⟨[21,15,11,11],0x6,0x40,1958⟩,
  ⟨[22,15,11,11],0x5,0x40,1958⟩,
  ⟨[16,11,11],0x1c101840148010a008c004c000d,0x30000c0092011340000011306004000000,1761⟩,
  ⟨[16,16,11,11],0xc300450007,0x9000180007100040,1972⟩,
  ⟨[16,16,16,11,11],0x3,0x40,1973⟩,
  ⟨[17,16,11,11],0x6,0x40,1972⟩,
  ⟨[18,16,11,11],0x6,0x40,1972⟩,
  ⟨[19,16,11,11],0x6,0x40,1972⟩,
  ⟨[20,16,11,11],0x6,0x40,1972⟩,
  ⟨[21,16,11,11],0x5,0x40,1972⟩,
  ⟨[22,16,11,11],0x5,0x40,1972⟩,
  ⟨[17,11,11],0x143010500c70089004b000d,0x30000c0004000100000000000,1761⟩,
  ⟨[17,17,11,11],0x6,0x40,1981⟩,
  ⟨[18,17,11,11],0x6,0x40,1981⟩]
def gateData124 : Array RowGate := #[
  ⟨[19,17,11,11],0x6,0x40,1981⟩,
  ⟨[20,17,11,11],0x5,0x40,1981⟩,
  ⟨[21,17,11,11],0x5,0x40,1981⟩,
  ⟨[18,11,11],0x143010500c70089004b000d,0x30000c0004000100004000000,1761⟩,
  ⟨[18,18,11,11],0x6,0x40,1987⟩,
  ⟨[19,18,11,11],0x5,0x40,1987⟩,
  ⟨[20,18,11,11],0x5,0x40,1987⟩,
  ⟨[21,18,11,11],0x5,0x40,1987⟩,
  ⟨[19,11,11],0x10400c60088004a000c,0xc0004000100000000000,1761⟩,
  ⟨[19,19,11,11],0x5,0x40,1992⟩,
  ⟨[20,19,11,11],0x5,0x40,1992⟩,
  ⟨[21,19,11,11],0x5,0x40,1992⟩,
  ⟨[20,11,11],0x10400c60088004a000c,0xc0004000100000000000,1761⟩,
  ⟨[20,20,11,11],0x5,0x40,1996⟩,
  ⟨[21,11,11],0x9,0x0,1761⟩,
  ⟨[22,11,11],0x9,0x0,1761⟩]
def gateData125 : Array RowGate := #[
  ⟨[23,11,11],0x9,0x0,1761⟩,
  ⟨[24,11,11],0x9,0x0,1761⟩,
  ⟨[25,11,11],0x8,0x0,1761⟩,
  ⟨[26,11,11],0x8,0x0,1761⟩,
  ⟨[27,11,11],0x8,0x0,1761⟩,
  ⟨[12,11],0xf420f03000000000000000000000000000000000ec10e430dc50d070c490000000000000000000000000c010b830b060ac80a8a0a0d098f00000000000000000902084408060789070b068d061004d203d40000000003810344030702ca028c020e01d1015300d500570017,0xe00038000a0002c000a0402c000a0c02c000a140ac600c0002c200a1d178000d000c8200d01174503d000f4002801170c0360116ce0320116810320013824590c0c000300116080300115ca03001158c03001154f00d0004470143816cf45444028000d04044901440010002a0114c045201144000001140244f0113800044800000042800000040c0000,1760⟩,
  ⟨[12,12,11],0x1c201850147010900cc008f00500011,0x30000c00030000c00030117c0003000000,2005⟩,
  ⟨[12,12,12,11],0xc400880049000c,0x1800070c074001d000040,2006⟩,
  ⟨[12,12,12,12,11],0x8200440007,0xa40029000080,2007⟩,
  ⟨[12,12,12,12,12,11],0x3,0x40,2008⟩,
  ⟨[13,12,12,12,12,11],0x3,0x40,2008⟩,
  ⟨[14,12,12,12,12,11],0x3,0x40,2008⟩,
  ⟨[15,12,12,12,12,11],0x3,0x80,2008⟩,
  ⟨[13,12,12,12,11],0x8200440006,0xc40029000080,2007⟩,
  ⟨[13,13,12,12,12,11],0x3,0x40,2013⟩,
  ⟨[14,13,12,12,12,11],0x3,0x40,2013⟩]
def gateData126 : Array RowGate := #[
  ⟨[14,12,12,12,11],0x430006,0x800049080080,2007⟩,
  ⟨[14,14,12,12,12,11],0x3,0x80,2016⟩,
  ⟨[15,12,12,12,11],0x5,0x80,2007⟩,
  ⟨[16,12,12,12,11],0x5,0x80,2007⟩,
  ⟨[17,12,12,12,11],0x4,0x40,2007⟩,
  ⟨[18,12,12,12,11],0x4,0x40,2007⟩,
  ⟨[19,12,12,12,11],0x4,0x40,2007⟩,
  ⟨[13,12,12,11],0xc300860049000b,0x180006c001d000040,2006⟩,
  ⟨[13,13,12,12,11],0x430006,0x29000080,2023⟩,
  ⟨[13,13,13,12,12,11],0x3,0x80,2024⟩,
  ⟨[14,13,13,12,12,11],0x3,0x80,2024⟩,
  ⟨[14,13,12,12,11],0x430005,0x1e000080,2023⟩,
  ⟨[14,14,13,12,12,11],0x2,0x40,2027⟩,
  ⟨[15,13,12,12,11],0x5,0x80,2023⟩,
  ⟨[16,13,12,12,11],0x4,0x40,2023⟩,
  ⟨[17,13,12,12,11],0x4,0x40,2023⟩]
def gateData127 : Array RowGate := #[
  ⟨[18,13,12,12,11],0x4,0x80,2023⟩,
  ⟨[14,12,12,11],0x14100c50047000a,0xf000240006040180007040040,2006⟩,
  ⟨[14,14,12,12,11],0x5,0x80,2033⟩,
  ⟨[15,14,12,12,11],0x4,0x80,2033⟩,
  ⟨[16,14,12,12,11],0x4,0x80,2033⟩,
  ⟨[17,14,12,12,11],0x4,0x80,2033⟩,
  ⟨[18,14,12,12,11],0x4,0x80,2033⟩,
  ⟨[15,12,12,11],0x10100c40047000a,0x9c0009000180007100040,2006⟩,
  ⟨[15,15,12,12,11],0x4,0x80,2039⟩,
  ⟨[16,15,12,12,11],0x4,0x80,2039⟩,
  ⟨[17,15,12,12,11],0x4,0x80,2039⟩,
  ⟨[18,15,12,12,11],0x4,0x80,2039⟩,
  ⟨[16,12,12,11],0xc400460009,0x3c00090c0240006040040,2006⟩,
  ⟨[16,16,12,12,11],0x4,0x80,2044⟩,
  ⟨[17,16,12,12,11],0x4,0x80,2044⟩,
  ⟨[17,12,12,11],0xc400460008,0x7b0002400060c0040,2006⟩]
def gateData128 : Array RowGate := #[
  ⟨[17,17,12,12,11],0x3,0x40,2047⟩,
  ⟨[18,12,12,11],0x7,0x40,2006⟩,
  ⟨[19,12,12,11],0x7,0x40,2006⟩,
  ⟨[20,12,12,11],0x6,0x40,2006⟩,
  ⟨[21,12,12,11],0x6,0x40,2006⟩,
  ⟨[22,12,12,11],0x6,0x40,2006⟩,
  ⟨[23,12,12,11],0x6,0x40,2006⟩,
  ⟨[13,12,11],0x20101c401860149010b00ce004f0010,0xc00030000c04610000c0460000000004100000,2005⟩,
  ⟨[13,13,12,11],0x10200850048000b,0x2400060001c201d000040,2055⟩,
  ⟨[13,13,13,12,11],0x430006,0x29000080,2056⟩,
  ⟨[13,13,13,13,12,11],0x3,0x80,2057⟩,
  ⟨[14,13,13,13,12,11],0x2,0x40,2057⟩,
  ⟨[14,13,13,12,11],0x5,0x80,2056⟩,
  ⟨[15,13,13,12,11],0x4,0x80,2056⟩,
  ⟨[16,13,13,12,11],0x4,0x80,2056⟩,
  ⟨[17,13,13,12,11],0x4,0x80,2056⟩]
def gateData129 : Array RowGate := #[
  ⟨[18,13,13,12,11],0x4,0x80,2056⟩,
  ⟨[14,13,12,11],0x10200c40087000a,0xf000241006000740001000043,2055⟩,
  ⟨[14,14,13,12,11],0x4,0x40,2065⟩,
  ⟨[15,14,13,12,11],0x4,0x80,2065⟩,
  ⟨[16,14,13,12,11],0x4,0x80,2065⟩,
  ⟨[17,14,13,12,11],0x4,0x80,2065⟩,
  ⟨[18,14,13,12,11],0x4,0x80,2065⟩,
  ⟨[15,13,12,11],0xc400460009,0x2400060c01800070c0040,2055⟩,
  ⟨[15,15,13,12,11],0x4,0x80,2071⟩,
  ⟨[16,15,13,12,11],0x4,0x80,2071⟩,
  ⟨[17,15,13,12,11],0x4,0x80,2071⟩,
  ⟨[16,13,12,11],0x8400460009,0xbc0006000040,2055⟩,
  ⟨[16,16,13,12,11],0x4,0x80,2075⟩,
  ⟨[17,16,13,12,11],0x3,0x40,2075⟩,
  ⟨[17,13,12,11],0xc400460008,0x2f000240006080040,2055⟩,
  ⟨[17,17,13,12,11],0x3,0x40,2078⟩]
def gateData130 : Array RowGate := #[
  ⟨[18,13,12,11],0x7,0x40,2055⟩,
  ⟨[19,13,12,11],0x6,0x40,2055⟩,
  ⟨[20,13,12,11],0x6,0x40,2055⟩,
  ⟨[21,13,12,11],0x6,0x40,2055⟩,
  ⟨[22,13,12,11],0x6,0x40,2055⟩,
  ⟨[14,12,11],0x1830146010800cb008e004d000f,0xc0465011900463011880004000000,2005⟩,
  ⟨[14,14,12,11],0x10200c400860009,0x6000060001c0001000042,2085⟩,
  ⟨[14,14,14,12,11],0x4,0x40,2086⟩,
  ⟨[15,14,14,12,11],0x4,0x80,2086⟩,
  ⟨[16,14,14,12,11],0x4,0x80,2086⟩,
  ⟨[17,14,14,12,11],0x4,0x80,2086⟩,
  ⟨[15,14,12,11],0x10400860009,0x90001820060001c2001000044,2085⟩,
  ⟨[15,15,14,12,11],0x4,0x80,2091⟩,
  ⟨[16,15,14,12,11],0x4,0x80,2091⟩,
  ⟨[17,15,14,12,11],0x3,0x40,2091⟩,
  ⟨[16,14,12,11],0xc400460008,0x2f000180007140040,2085⟩]
def gateData131 : Array RowGate := #[
  ⟨[16,16,14,12,11],0x3,0x40,2095⟩,
  ⟨[17,16,14,12,11],0x3,0x40,2095⟩,
  ⟨[17,14,12,11],0x7,0x40,2085⟩,
  ⟨[18,14,12,11],0x6,0x40,2085⟩,
  ⟨[19,14,12,11],0x6,0x40,2085⟩,
  ⟨[20,14,12,11],0x6,0x40,2085⟩,
  ⟨[21,14,12,11],0x6,0x40,2085⟩,
  ⟨[22,14,12,11],0x5,0x40,2085⟩,
  ⟨[15,12,11],0x243020501c8014a00cd004d000f,0x30000c04680000004671000004661400000040c0000,2005⟩,
  ⟨[15,15,12,11],0x10400860009,0x6000060001c1001000043,2104⟩,
  ⟨[15,15,15,12,11],0x4,0x80,2105⟩,
  ⟨[16,15,15,12,11],0x3,0x40,2105⟩,
  ⟨[17,15,15,12,11],0x3,0x40,2105⟩,
  ⟨[16,15,12,11],0xc300450007,0x9000180007100040,2104⟩,
  ⟨[16,16,15,12,11],0x3,0x40,2109⟩,
  ⟨[17,15,12,11],0x6,0x40,2104⟩]
def gateData132 : Array RowGate := #[
  ⟨[18,15,12,11],0x6,0x40,2104⟩,
  ⟨[19,15,12,11],0x6,0x40,2104⟩,
  ⟨[20,15,12,11],0x6,0x40,2104⟩,
  ⟨[21,15,12,11],0x5,0x40,2104⟩,
  ⟨[22,15,12,11],0x5,0x40,2104⟩,
  ⟨[16,12,11],0x1c101840146010900cc004c000d,0x30000c0003011a80469000000004180000,2005⟩,
  ⟨[16,16,12,11],0xc300450007,0x180001800070c0040,2117⟩,
  ⟨[16,16,16,12,11],0x3,0x40,2118⟩,
  ⟨[17,16,12,11],0x6,0x40,2117⟩,
  ⟨[18,16,12,11],0x6,0x40,2117⟩,
  ⟨[19,16,12,11],0x6,0x40,2117⟩,
  ⟨[20,16,12,11],0x5,0x40,2117⟩,
  ⟨[21,16,12,11],0x5,0x40,2117⟩,
  ⟨[17,12,11],0x143010500c70089004b000d,0x30000c0004000100000000000,2005⟩,
  ⟨[17,17,12,11],0x6,0x40,2125⟩,
  ⟨[18,17,12,11],0x6,0x40,2125⟩]
def gateData133 : Array RowGate := #[
  ⟨[19,17,12,11],0x5,0x40,2125⟩,
  ⟨[20,17,12,11],0x5,0x40,2125⟩,
  ⟨[21,17,12,11],0x5,0x40,2125⟩,
  ⟨[18,12,11],0x10400c60088004a000c,0xc0004000100000000000,2005⟩,
  ⟨[18,18,12,11],0x5,0x40,2131⟩,
  ⟨[19,18,12,11],0x5,0x40,2131⟩,
  ⟨[20,18,12,11],0x5,0x40,2131⟩,
  ⟨[21,18,12,11],0x5,0x40,2131⟩,
  ⟨[19,12,11],0x10400c60088004a000c,0xc0004000100000000000,2005⟩,
  ⟨[19,19,12,11],0x5,0x40,2136⟩,
  ⟨[20,19,12,11],0x5,0x40,2136⟩,
  ⟨[20,12,11],0x10400c60088004a000c,0xc0003000200000000000,2005⟩,
  ⟨[20,20,12,11],0x5,0x40,2139⟩,
  ⟨[21,12,11],0x9,0x0,2005⟩,
  ⟨[22,12,11],0x9,0x0,2005⟩,
  ⟨[23,12,11],0x9,0x0,2005⟩]
def gateData134 : Array RowGate := #[
  ⟨[24,12,11],0x8,0x0,2005⟩,
  ⟨[25,12,11],0x8,0x0,2005⟩,
  ⟨[26,12,11],0x8,0x0,2005⟩,
  ⟨[27,12,11],0x8,0x0,2005⟩,
  ⟨[13,11],0xd810d020000000000000000000000000000000000000cc10c830bc50b4700000000000000000000000000000b020ac40a070909088c07ce000000000000000007810743070506c8068a060d058f051104130000000003c103830346030902cb020e01d0015200d400560016,0x5c00130005c100c00030000e00030202e0c038000c10028000a0002c000a051e4600b00028302b151e08024011dcb01c011d8c475340c80030000a0003d000f4003d011d0c028011cce028011c9000a000347011391c52004000200470011bc046e0000000001d1b4946c00000046b1800000043c0000004200000,1760⟩,
  ⟨[13,13,11],0x1830146010800cb008d004f000f,0x11fc047e011f4047c011ec047a000000,2148⟩,
  ⟨[13,13,13,11],0xc200850048000a,0x2400060406c001d000040,2149⟩,
  ⟨[13,13,13,13,11],0x430005,0x29000080,2150⟩,
  ⟨[13,13,13,13,13,11],0x2,0x40,2151⟩,
  ⟨[14,13,13,13,11],0x4,0x40,2150⟩,
  ⟨[15,13,13,13,11],0x4,0x80,2150⟩,
  ⟨[16,13,13,13,11],0x4,0x80,2150⟩,
  ⟨[17,13,13,13,11],0x4,0x80,2150⟩,
  ⟨[18,13,13,13,11],0x4,0x80,2150⟩,
  ⟨[14,13,13,11],0x10200c400860009,0x6000060001c0001000042,2149⟩,
  ⟨[14,14,13,13,11],0x4,0x40,2158⟩]
def gateData135 : Array RowGate := #[
  ⟨[15,14,13,13,11],0x4,0x80,2158⟩,
  ⟨[16,14,13,13,11],0x4,0x80,2158⟩,
  ⟨[17,14,13,13,11],0x4,0x80,2158⟩,
  ⟨[15,13,13,11],0x10400860009,0x90001820060001c2001000044,2149⟩,
  ⟨[15,15,13,13,11],0x4,0x80,2163⟩,
  ⟨[16,15,13,13,11],0x4,0x80,2163⟩,
  ⟨[17,15,13,13,11],0x3,0x40,2163⟩,
  ⟨[16,13,13,11],0xc400460008,0x3c0057040180007140040,2149⟩,
  ⟨[16,16,13,13,11],0x3,0x40,2167⟩,
  ⟨[17,16,13,13,11],0x3,0x40,2167⟩,
  ⟨[17,13,13,11],0x7,0x40,2149⟩,
  ⟨[18,13,13,11],0x6,0x40,2149⟩,
  ⟨[19,13,13,11],0x6,0x40,2149⟩,
  ⟨[20,13,13,11],0x6,0x40,2149⟩,
  ⟨[21,13,13,11],0x6,0x40,2149⟩,
  ⟨[22,13,13,11],0x5,0x40,2149⟩]
def gateData136 : Array RowGate := #[
  ⟨[14,13,11],0x1c201850148010a008d004e0010,0x30000c04810000c0000012003003000000,2148⟩,
  ⟨[14,14,13,11],0xc400460009,0x1800070c01c0020140040,2176⟩,
  ⟨[14,14,14,13,11],0x4,0x80,2177⟩,
  ⟨[15,14,14,13,11],0x4,0x80,2177⟩,
  ⟨[16,14,14,13,11],0x4,0x80,2177⟩,
  ⟨[17,14,14,13,11],0x3,0x40,2177⟩,
  ⟨[15,14,13,11],0x8400460009,0x60001b000080,2176⟩,
  ⟨[15,15,14,13,11],0x4,0x80,2182⟩,
  ⟨[16,15,14,13,11],0x3,0x40,2182⟩,
  ⟨[17,15,14,13,11],0x3,0x40,2182⟩,
  ⟨[16,14,13,11],0xc300450007,0x9000180007100040,2176⟩,
  ⟨[16,16,14,13,11],0x3,0x40,2186⟩,
  ⟨[17,14,13,11],0x6,0x40,2176⟩,
  ⟨[18,14,13,11],0x6,0x40,2176⟩,
  ⟨[19,14,13,11],0x6,0x40,2176⟩,
  ⟨[20,14,13,11],0x6,0x40,2176⟩]
def gateData137 : Array RowGate := #[
  ⟨[21,14,13,11],0x5,0x40,2176⟩,
  ⟨[22,14,13,11],0x5,0x40,2176⟩,
  ⟨[15,13,11],0x20101c401870109008c004c000d,0xc04850121000030120c6000012083004000000,2148⟩,
  ⟨[15,15,13,11],0x8300450007,0x180007000040,2194⟩,
  ⟨[15,15,15,13,11],0x3,0x40,2195⟩,
  ⟨[16,15,15,13,11],0x3,0x40,2195⟩,
  ⟨[16,15,13,11],0xc300450007,0x180001800070c0040,2194⟩,
  ⟨[16,16,15,13,11],0x3,0x40,2198⟩,
  ⟨[17,15,13,11],0x6,0x40,2194⟩,
  ⟨[18,15,13,11],0x6,0x40,2194⟩,
  ⟨[19,15,13,11],0x6,0x40,2194⟩,
  ⟨[20,15,13,11],0x5,0x40,2194⟩,
  ⟨[21,15,13,11],0x5,0x40,2194⟩,
  ⟨[16,13,11],0x1c10184014700c9008b004c000d,0x30122004870000c04861c00c0008000000,2148⟩,
  ⟨[16,16,13,11],0xc300450007,0x240006080180007080040,2205⟩,
  ⟨[16,16,16,13,11],0x3,0x40,2206⟩]
def gateData138 : Array RowGate := #[
  ⟨[17,16,13,11],0x6,0x40,2205⟩,
  ⟨[18,16,13,11],0x6,0x40,2205⟩,
  ⟨[19,16,13,11],0x5,0x40,2205⟩,
  ⟨[20,16,13,11],0x5,0x40,2205⟩,
  ⟨[21,16,13,11],0x5,0x40,2205⟩,
  ⟨[17,13,11],0x142010400c60088004a000c,0x30000c0003000100000000000,2148⟩,
  ⟨[17,17,13,11],0x6,0x40,2213⟩,
  ⟨[18,17,13,11],0x5,0x40,2213⟩,
  ⟨[19,17,13,11],0x5,0x40,2213⟩,
  ⟨[20,17,13,11],0x5,0x40,2213⟩,
  ⟨[21,17,13,11],0x5,0x40,2213⟩,
  ⟨[18,13,11],0x10400c60088004a000c,0xc0003000200000000000,2148⟩,
  ⟨[18,18,13,11],0x5,0x40,2219⟩,
  ⟨[19,18,13,11],0x5,0x40,2219⟩,
  ⟨[20,18,13,11],0x5,0x40,2219⟩,
  ⟨[19,13,11],0x10400c60088004a000c,0x12280489000200004000000,2148⟩]
def gateData139 : Array RowGate := #[
  ⟨[19,19,13,11],0x5,0x40,2223⟩,
  ⟨[20,19,13,11],0x5,0x40,2223⟩,
  ⟨[20,13,11],0xc500870049000b,0x3000200000000000,2148⟩,
  ⟨[20,20,13,11],0x4,0x40,2226⟩,
  ⟨[21,13,11],0x9,0x0,2148⟩,
  ⟨[22,13,11],0x9,0x0,2148⟩,
  ⟨[23,13,11],0x8,0x0,2148⟩,
  ⟨[24,13,11],0x8,0x0,2148⟩,
  ⟨[25,13,11],0x8,0x0,2148⟩,
  ⟨[26,13,11],0x8,0x0,2148⟩,
  ⟨[14,11],0xc0100000000000000000000000000000000000000000bc10b830b0500000000000000000000000000000ac10a830a060908088b07cd00000000000000000000078207450707068a060c058e04d103d100000000000003830345030802cb028d01d00151009400530015,0x7c0015001b0001700054100b0002c000b01264500c0002c202d1126070230125ca02101258b495300ac0028000a000410125090410124cb02401248d02401244f4904002c000a14034b48f40020000800020048e01234000000000548c2c000048b2c0000000400112000000000,1760⟩,
  ⟨[14,14,11],0x1820144010700c9008c004c000e,0x127000030126c0003012680004000000,2234⟩,
  ⟨[14,14,14,11],0xc400460009,0x1b0001c0020100040,2235⟩,
  ⟨[14,14,14,14,11],0x4,0x80,2236⟩,
  ⟨[15,14,14,14,11],0x4,0x80,2236⟩,
  ⟨[16,14,14,14,11],0x3,0x40,2236⟩]
def gateData140 : Array RowGate := #[
  ⟨[17,14,14,14,11],0x3,0x40,2236⟩,
  ⟨[15,14,14,11],0x8300450007,0x180007000040,2235⟩,
  ⟨[15,15,14,14,11],0x3,0x40,2241⟩,
  ⟨[16,15,14,14,11],0x3,0x40,2241⟩,
  ⟨[16,14,14,11],0xc300450007,0x180001800070c0040,2235⟩,
  ⟨[16,16,14,14,11],0x3,0x40,2244⟩,
  ⟨[17,14,14,11],0x6,0x40,2235⟩,
  ⟨[18,14,14,11],0x6,0x40,2235⟩,
  ⟨[19,14,14,11],0x6,0x40,2235⟩,
  ⟨[20,14,14,11],0x5,0x40,2235⟩,
  ⟨[21,14,14,11],0x5,0x40,2235⟩,
  ⟨[15,14,11],0x1c101840147010900cb004c000d,0x4a101280049f01278049d000000004040000,2234⟩,
  ⟨[15,15,14,11],0x8300450007,0x180007000040,2251⟩,
  ⟨[15,15,15,14,11],0x3,0x40,2252⟩,
  ⟨[16,15,15,14,11],0x3,0x40,2252⟩,
  ⟨[16,15,14,11],0xc300450007,0x240006080180007080040,2251⟩]
def gateData141 : Array RowGate := #[
  ⟨[16,16,15,14,11],0x3,0x40,2255⟩,
  ⟨[17,15,14,11],0x6,0x40,2251⟩,
  ⟨[18,15,14,11],0x6,0x40,2251⟩,
  ⟨[19,15,14,11],0x5,0x40,2251⟩,
  ⟨[20,15,14,11],0x5,0x40,2251⟩,
  ⟨[21,15,14,11],0x5,0x40,2251⟩,
  ⟨[16,14,11],0x142010400c60088004a000c,0x4a3012880095000200004000000,2234⟩,
  ⟨[16,16,14,11],0x6,0x40,2262⟩,
  ⟨[17,16,14,11],0x6,0x40,2262⟩,
  ⟨[18,16,14,11],0x5,0x40,2262⟩,
  ⟨[19,16,14,11],0x5,0x40,2262⟩,
  ⟨[20,16,14,11],0x5,0x40,2262⟩,
  ⟨[21,16,14,11],0x5,0x40,2262⟩,
  ⟨[17,14,11],0x10400c60088004a000c,0x12900096000200004000000,2234⟩,
  ⟨[17,17,14,11],0x5,0x40,2269⟩,
  ⟨[18,17,14,11],0x5,0x40,2269⟩]
def gateData142 : Array RowGate := #[
  ⟨[19,17,14,11],0x5,0x40,2269⟩,
  ⟨[20,17,14,11],0x5,0x40,2269⟩,
  ⟨[18,14,11],0x10400c60088004a000c,0x129400970000c0004000000,2234⟩,
  ⟨[18,18,14,11],0x5,0x40,2274⟩,
  ⟨[19,18,14,11],0x5,0x40,2274⟩,
  ⟨[20,18,14,11],0x5,0x40,2274⟩,
  ⟨[19,14,11],0x10300c500870049000b,0x129c04a6000200004000000,2234⟩,
  ⟨[19,19,14,11],0x5,0x40,2278⟩,
  ⟨[20,19,14,11],0x4,0x40,2278⟩,
  ⟨[20,14,11],0x9,0x0,2234⟩,
  ⟨[21,14,11],0x9,0x0,2234⟩,
  ⟨[22,14,11],0x8,0x0,2234⟩,
  ⟨[23,14,11],0x8,0x0,2234⟩,
  ⟨[24,14,11],0x8,0x0,2234⟩,
  ⟨[25,14,11],0x8,0x0,2234⟩,
  ⟨[26,14,11],0x7,0x0,2234⟩]
def gateData143 : Array RowGate := #[
  ⟨[15,11],0xac20a84000000000000000000000000000000000a4209c508c70889074c00000000000000000000070106c40686064805cb054d044f0350000000000000030302c50288024a020c01ce0110009300520014,0x530004c000c0003004b510038000c080b844b418098001500038100c192cca4b22c0b400240009000240009004b12808c04b030070004c30034d4af38030000b0c028900d3c02004ae012b404ac012ac04aa0000000000d2a4d000012a0b000000000,1760⟩,
  ⟨[15,15,11],0x1810143010500c8008b004b000d,0x12e804b9012e004b7012d80004000000,2288⟩,
  ⟨[15,15,15,11],0xc300450007,0x1b0001c0020100040,2289⟩,
  ⟨[15,15,15,15,11],0x3,0x40,2290⟩,
  ⟨[16,15,15,15,11],0x3,0x40,2290⟩,
  ⟨[16,15,15,11],0x6,0x40,2289⟩,
  ⟨[17,15,15,11],0x6,0x40,2289⟩,
  ⟨[18,15,15,11],0x5,0x40,2289⟩,
  ⟨[19,15,15,11],0x5,0x40,2289⟩,
  ⟨[20,15,15,11],0x5,0x40,2289⟩,
  ⟨[21,15,15,11],0x5,0x40,2289⟩,
  ⟨[16,15,11],0x1820144010600c8004a000c,0x12f404bc012ec0003000100000240000,2288⟩,
  ⟨[16,16,15,11],0x6,0x40,2299⟩,
  ⟨[17,16,15,11],0x5,0x40,2299⟩,
  ⟨[18,16,15,11],0x5,0x40,2299⟩,
  ⟨[19,16,15,11],0x5,0x40,2299⟩]
def gateData144 : Array RowGate := #[
  ⟨[20,16,15,11],0x5,0x40,2299⟩,
  ⟨[17,15,11],0x144010600c8004a000c,0x4bf012f80003000000004140000,2288⟩,
  ⟨[17,17,15,11],0x5,0x40,2305⟩,
  ⟨[18,17,15,11],0x5,0x40,2305⟩,
  ⟨[19,17,15,11],0x5,0x40,2305⟩,
  ⟨[20,17,15,11],0x5,0x40,2305⟩,
  ⟨[18,15,11],0x10300c500870049000b,0x130404c00000c0004000000,2288⟩,
  ⟨[18,18,15,11],0x5,0x40,2310⟩,
  ⟨[19,18,15,11],0x5,0x40,2310⟩,
  ⟨[20,18,15,11],0x4,0x40,2310⟩,
  ⟨[19,15,11],0xc400860048000a,0x4c2000200004000000,2288⟩,
  ⟨[19,19,15,11],0x4,0x40,2314⟩,
  ⟨[20,15,11],0x9,0x0,2288⟩,
  ⟨[21,15,11],0x8,0x0,2288⟩,
  ⟨[22,15,11],0x8,0x0,2288⟩,
  ⟨[23,15,11],0x8,0x0,2288⟩]
def gateData145 : Array RowGate := #[
  ⟨[24,15,11],0x8,0x0,2288⟩,
  ⟨[25,15,11],0x7,0x0,2288⟩,
  ⟨[26,15,11],0x7,0x0,2288⟩,
  ⟨[16,11],0x90108c40000000000000000000000000000000008810803078606c805ca00000000000000000000058104c30445040703c9038b034d02cf00000000000002810244020701c9018b014e010f009000510013,0x132804c90003800150003810330132050150003854c71c05c00150803874c625314000b00028102d0802c000a0c08c00230008c001c00084000a3401000080002000080000c04c40130c0000000002000000000,1760⟩,
  ⟨[16,16,11],0x10400c60088004a000c,0x133404cc0132c0004000000,2323⟩,
  ⟨[16,16,16,11],0x5,0x40,2324⟩,
  ⟨[17,16,16,11],0x5,0x40,2324⟩,
  ⟨[18,16,16,11],0x5,0x40,2324⟩,
  ⟨[19,16,16,11],0x5,0x40,2324⟩,
  ⟨[20,16,16,11],0x5,0x40,2324⟩,
  ⟨[17,16,11],0x10300c500870049000b,0x133c04ce0000c0004000000,2323⟩,
  ⟨[17,17,16,11],0x5,0x40,2330⟩,
  ⟨[18,17,16,11],0x5,0x40,2330⟩,
  ⟨[19,17,16,11],0x5,0x40,2330⟩,
  ⟨[20,17,16,11],0x4,0x40,2330⟩,
  ⟨[18,16,11],0x10300c500870049000b,0x134804d1013400004000000,2323⟩]
def gateData146 : Array RowGate := #[
  ⟨[18,18,16,11],0x5,0x40,2335⟩,
  ⟨[19,18,16,11],0x4,0x40,2335⟩,
  ⟨[19,16,11],0xc400860048000a,0x4d30000c0000000000,2323⟩,
  ⟨[19,19,16,11],0x4,0x40,2338⟩,
  ⟨[20,16,11],0x8,0x0,2323⟩,
  ⟨[21,16,11],0x8,0x0,2323⟩,
  ⟨[22,16,11],0x8,0x0,2323⟩,
  ⟨[23,16,11],0x8,0x0,2323⟩,
  ⟨[24,16,11],0x7,0x0,2323⟩,
  ⟨[25,16,11],0x7,0x0,2323⟩,
  ⟨[17,11],0x94300000000000000000000000000000000000008c2084407470649000000000000000000000000060305450487040903cb038d02cf00000000000002810243020601c9018b014d010e00d000510013,0x4df0005c00150405c00640404c00170405454de1804c00170c05474dd2008c000c0002c14dc10030000b0d36c602601368802600098001a01364d4d83801000040002004d70135804d50002004d4000000000040000,1760⟩,
  ⟨[17,17,11],0x143010500c70049000b,0x980138404e00000000040c0000,2346⟩,
  ⟨[17,17,17,11],0x5,0x40,2347⟩,
  ⟨[18,17,17,11],0x5,0x40,2347⟩,
  ⟨[19,17,17,11],0x4,0x40,2347⟩,
  ⟨[18,17,11],0xc400860048000a,0x4e3013880004000000,2346⟩]
def gateData147 : Array RowGate := #[
  ⟨[18,18,17,11],0x4,0x40,2351⟩,
  ⟨[19,18,17,11],0x4,0x40,2351⟩,
  ⟨[19,17,11],0xc400860048000a,0x4e5013900004000000,2346⟩,
  ⟨[19,19,17,11],0x4,0x40,2354⟩,
  ⟨[20,17,11],0x8,0x0,2346⟩,
  ⟨[21,17,11],0x8,0x0,2346⟩,
  ⟨[22,17,11],0x8,0x0,2346⟩,
  ⟨[23,17,11],0x7,0x0,2346⟩,
  ⟨[24,17,11],0x7,0x0,2346⟩,
  ⟨[25,17,11],0x7,0x0,2346⟩,
  ⟨[18,11],0x6c200000000000000000000000000000000000000000643054604c800000000000000000000000004820444040603c8038a034c02ce000000000000000002820244020701c9018b014e00cf00500012,0x4ea0004c003a040640013040e824e91412004e81c098002600134004d000cc00330006804e73401000040002000080002004e6000000000200000000100000,1760⟩,
  ⟨[18,18,11],0xc400860048000a,0x4ec013ac0004000000,2362⟩,
  ⟨[18,18,18,11],0x4,0x40,2363⟩,
  ⟨[19,18,18,11],0x4,0x40,2363⟩,
  ⟨[19,18,11],0x8,0x0,2362⟩,
  ⟨[20,18,11],0x8,0x0,2362⟩]
def gateData148 : Array RowGate := #[
  ⟨[21,18,11],0x8,0x0,2362⟩,
  ⟨[22,18,11],0x7,0x0,2362⟩,
  ⟨[23,18,11],0x7,0x0,2362⟩,
  ⟨[24,18,11],0x7,0x0,2362⟩,
  ⟨[25,18,11],0x7,0x0,2362⟩,
  ⟨[19,11],0x2830245020701c9018b010d008f0011,0x10000800014000000000a000000007000000003,1760⟩,
  ⟨[19,19,11],0x8,0x0,2373⟩,
  ⟨[20,19,11],0x8,0x0,2373⟩,
  ⟨[21,19,11],0x7,0x0,2373⟩,
  ⟨[22,19,11],0x7,0x0,2373⟩,
  ⟨[23,19,11],0x7,0x0,2373⟩,
  ⟨[24,19,11],0x7,0x0,2373⟩,
  ⟨[20,11],0x20401c60188014a010c008e0010,0x100005000140000000009000000006,1760⟩,
  ⟨[20,20,11],0x7,0x0,2380⟩,
  ⟨[21,20,11],0x7,0x0,2380⟩,
  ⟨[22,20,11],0x7,0x0,2380⟩]
def gateData149 : Array RowGate := #[
  ⟨[23,20,11],0x7,0x0,2380⟩,
  ⟨[24,20,11],0x6,0x0,2380⟩,
  ⟨[21,11],0x20401c60188014a010c008e0010,0x10000500014000000000b000000008,1760⟩,
  ⟨[21,21,11],0x7,0x0,2386⟩,
  ⟨[22,21,11],0x7,0x0,2386⟩,
  ⟨[23,21,11],0x6,0x0,2386⟩,
  ⟨[24,21,11],0x6,0x0,2386⟩,
  ⟨[22,11],0x1850147010900cb008d000f,0x500014000000000a,1760⟩,
  ⟨[22,22,11],0x6,0x0,2391⟩,
  ⟨[23,22,11],0x6,0x0,2391⟩,
  ⟨[23,11],0x1850147010900cb008d000f,0x500014000000000c,1760⟩,
  ⟨[23,23,11],0x6,0x0,2394⟩,
  ⟨[24,11],0xc,0x0,1760⟩,
  ⟨[25,11],0xc,0x0,1760⟩,
  ⟨[26,11],0xb,0x0,1760⟩,
  ⟨[27,11],0xb,0x0,1760⟩]
def gateData150 : Array RowGate := #[
  ⟨[28,11],0xb,0x0,1760⟩,
  ⟨[29,11],0xa,0x0,1760⟩,
  ⟨[30,11],0xa,0x0,1760⟩,
  ⟨[31,11],0xa,0x0,1760⟩,
  ⟨[12],0x18c31886000000000000000000000000000000001841180317c5178717490000000000000000000000000000170216c416861648160a15cc00000000000000000000000015831545150714c9148b144d140e000000000000000013c113841346130812ca128c124d120f11d100000000000011831145110710c9108c100e0f900e930d940d16000000000cc40c860c490c0c0bce0b110a5309950897075905db05830545050904cc044e03d10353029501d7015900da005c001d,0x52b014a81529094a0052701498052501490052301488052101480051f01478051d01470051b014680519014600099001c0051701458051501450051300250002100084001a01448051101440050f01438002c01434d02c01430f01c0142d050a45425201c01421150749419301c000352505014100503014080037000d805013d4010036013fd14fe480d80011393f5400a000348011413f1600b00028200d2804524fb6002c000a10034c011513e994f9693e004f7013d804f50001004f40801404f31801404f2400140000353c530000000074f04400004ef5000004ee5000004ed400000,0⟩,
  ⟨[12,12],0xdc10d820000000000000000000000000000000000000d420cc30c450b8700000000000000000000000000000b020a850a060909088b07cd000000000000000007810743070506c8068a064c05cf04910394000000000341030302c60288024b020d01d0015200d400560017,0xe00038000a0002c000a0802c000a10030000b04028600d000c8100d014dc400d000c8300a000342032114d8803d014d4a00a000346534301380058000c0005800160005800160053338034001118050d05b394c9000d0004480143d4c5300000020053000020052f014b8052d00000052c240000004240000000480000,2404⟩,
  ⟨[12,12,12],0x20101c401860148010b00cd008f0012,0xc0003014e80003014e40538000200000000008,2405⟩,
  ⟨[12,12,12,12],0x10300c60049000c,0x60001c201d000780049200080,2406⟩,
  ⟨[12,12,12,12,12],0x8100440007,0x1240029000080,2407⟩,
  ⟨[12,12,12,12,12,12],0x3,0x80,2408⟩,
  ⟨[13,12,12,12,12,12],0x3,0x80,2408⟩,
  ⟨[14,12,12,12,12,12],0x3,0x80,2408⟩,
  ⟨[13,12,12,12,12],0x430006,0x29000080,2407⟩,
  ⟨[13,13,12,12,12,12],0x3,0x80,2412⟩,
  ⟨[14,13,12,12,12,12],0x3,0x80,2412⟩,
  ⟨[14,12,12,12,12],0x430005,0x1e000080,2407⟩]
def gateData151 : Array RowGate := #[
  ⟨[14,14,12,12,12,12],0x2,0x40,2415⟩,
  ⟨[15,12,12,12,12],0x5,0x80,2407⟩,
  ⟨[16,12,12,12,12],0x4,0x40,2407⟩,
  ⟨[17,12,12,12,12],0x4,0x40,2407⟩,
  ⟨[18,12,12,12,12],0x4,0x80,2407⟩,
  ⟨[13,12,12,12],0x10200850048000b,0x6000060001c201d000040,2406⟩,
  ⟨[13,13,12,12,12],0x430006,0x29000080,2421⟩,
  ⟨[13,13,13,12,12,12],0x3,0x80,2422⟩,
  ⟨[14,13,13,12,12,12],0x2,0x40,2422⟩,
  ⟨[14,13,12,12,12],0x5,0x80,2421⟩,
  ⟨[15,13,12,12,12],0x4,0x80,2421⟩,
  ⟨[16,13,12,12,12],0x4,0x80,2421⟩,
  ⟨[17,13,12,12,12],0x4,0x80,2421⟩,
  ⟨[18,13,12,12,12],0x4,0x80,2421⟩,
  ⟨[14,12,12,12],0x10100c40087000a,0x3c0006000740001000043,2406⟩,
  ⟨[14,14,12,12,12],0x4,0x80,2430⟩]
def gateData152 : Array RowGate := #[
  ⟨[15,14,12,12,12],0x4,0x80,2430⟩,
  ⟨[16,14,12,12,12],0x4,0x80,2430⟩,
  ⟨[17,14,12,12,12],0x4,0x80,2430⟩,
  ⟨[18,14,12,12,12],0x4,0x80,2430⟩,
  ⟨[15,12,12,12],0xc400460009,0x2400060c01800070c0040,2406⟩,
  ⟨[15,15,12,12,12],0x4,0x80,2436⟩,
  ⟨[16,15,12,12,12],0x4,0x80,2436⟩,
  ⟨[17,15,12,12,12],0x4,0x80,2436⟩,
  ⟨[16,12,12,12],0x8400460009,0x3c00090815c3006000040,2406⟩,
  ⟨[16,16,12,12,12],0x4,0x80,2440⟩,
  ⟨[17,16,12,12,12],0x3,0x40,2440⟩,
  ⟨[17,12,12,12],0xc200450008,0xf000240006080040,2406⟩,
  ⟨[17,17,12,12,12],0x3,0x80,2443⟩,
  ⟨[18,12,12,12],0x7,0x40,2406⟩,
  ⟨[19,12,12,12],0x6,0x40,2406⟩,
  ⟨[20,12,12,12],0x6,0x40,2406⟩]
def gateData153 : Array RowGate := #[
  ⟨[21,12,12,12],0x6,0x40,2406⟩,
  ⟨[22,12,12,12],0x6,0x40,2406⟩,
  ⟨[13,12,12],0x1830145010800cb008d004f000f,0xc053f014f8053d014f0053b000000,2405⟩,
  ⟨[13,13,12,12],0xc200850048000a,0x2400060406c001d000040,2450⟩,
  ⟨[13,13,13,12,12],0x430005,0x29000080,2451⟩,
  ⟨[13,13,13,13,12,12],0x2,0x40,2452⟩,
  ⟨[14,13,13,12,12],0x4,0x40,2451⟩,
  ⟨[15,13,13,12,12],0x4,0x80,2451⟩,
  ⟨[16,13,13,12,12],0x4,0x80,2451⟩,
  ⟨[17,13,13,12,12],0x4,0x80,2451⟩,
  ⟨[18,13,13,12,12],0x4,0x80,2451⟩,
  ⟨[14,13,12,12],0x10200c400860009,0x60001b0001c0001000042,2450⟩,
  ⟨[14,14,13,12,12],0x4,0x40,2459⟩,
  ⟨[15,14,13,12,12],0x4,0x80,2459⟩,
  ⟨[16,14,13,12,12],0x4,0x80,2459⟩,
  ⟨[17,14,13,12,12],0x4,0x80,2459⟩]
def gateData154 : Array RowGate := #[
  ⟨[15,13,12,12],0x10400860009,0x6000060001c2001000044,2450⟩,
  ⟨[15,15,13,12,12],0x4,0x80,2464⟩,
  ⟨[16,15,13,12,12],0x4,0x80,2464⟩,
  ⟨[17,15,13,12,12],0x3,0x40,2464⟩,
  ⟨[16,13,12,12],0xc400460008,0xf0002415400c0180007140040,2450⟩,
  ⟨[16,16,13,12,12],0x3,0x40,2468⟩,
  ⟨[17,16,13,12,12],0x3,0x40,2468⟩,
  ⟨[17,13,12,12],0x7,0x40,2450⟩,
  ⟨[18,13,12,12],0x6,0x40,2450⟩,
  ⟨[19,13,12,12],0x6,0x40,2450⟩,
  ⟨[20,13,12,12],0x6,0x40,2450⟩,
  ⟨[21,13,12,12],0x6,0x40,2450⟩,
  ⟨[22,13,12,12],0x5,0x40,2450⟩,
  ⟨[14,12,12],0x1c301850147010a00cc004d000f,0x30150c0003015080541000000004180000,2405⟩,
  ⟨[14,14,12,12],0xc400460009,0x1800070c01c0020140040,2477⟩,
  ⟨[14,14,14,12,12],0x4,0x80,2478⟩]
def gateData155 : Array RowGate := #[
  ⟨[15,14,14,12,12],0x4,0x80,2478⟩,
  ⟨[16,14,14,12,12],0x4,0x80,2478⟩,
  ⟨[17,14,14,12,12],0x3,0x40,2478⟩,
  ⟨[15,14,12,12],0x10400860009,0x240006041b820060001c1001000043,2477⟩,
  ⟨[15,15,14,12,12],0x4,0x80,2483⟩,
  ⟨[16,15,14,12,12],0x3,0x40,2483⟩,
  ⟨[17,15,14,12,12],0x3,0x40,2483⟩,
  ⟨[16,14,12,12],0xc300450007,0x18000180007100040,2477⟩,
  ⟨[16,16,14,12,12],0x3,0x40,2487⟩,
  ⟨[17,14,12,12],0x6,0x40,2477⟩,
  ⟨[18,14,12,12],0x6,0x40,2477⟩,
  ⟨[19,14,12,12],0x6,0x40,2477⟩,
  ⟨[20,14,12,12],0x6,0x40,2477⟩,
  ⟨[21,14,12,12],0x5,0x40,2477⟩,
  ⟨[22,14,12,12],0x5,0x40,2477⟩,
  ⟨[15,12,12],0x20101c401870109008c004c000d,0xc0547015180004015143000015103004000000,2405⟩]
def gateData156 : Array RowGate := #[
  ⟨[15,15,12,12],0x8300450007,0x180007000040,2495⟩,
  ⟨[15,15,15,12,12],0x3,0x40,2496⟩,
  ⟨[16,15,15,12,12],0x3,0x40,2496⟩,
  ⟨[16,15,12,12],0xc300450007,0x180001800070c0040,2495⟩,
  ⟨[16,16,15,12,12],0x3,0x40,2499⟩,
  ⟨[17,15,12,12],0x6,0x40,2495⟩,
  ⟨[18,15,12,12],0x6,0x40,2495⟩,
  ⟨[19,15,12,12],0x6,0x40,2495⟩,
  ⟨[20,15,12,12],0x5,0x40,2495⟩,
  ⟨[21,15,12,12],0x5,0x40,2495⟩,
  ⟨[16,12,12],0x20101c30186014900cc004d000d,0xc00030152805490000005480c0140004300000,2405⟩,
  ⟨[16,16,12,12],0x8300450007,0x60001b000040,2506⟩,
  ⟨[16,16,16,12,12],0x3,0x40,2507⟩,
  ⟨[17,16,12,12],0x6,0x40,2506⟩,
  ⟨[18,16,12,12],0x6,0x40,2506⟩,
  ⟨[19,16,12,12],0x5,0x40,2506⟩]
def gateData157 : Array RowGate := #[
  ⟨[20,16,12,12],0x5,0x40,2506⟩,
  ⟨[21,16,12,12],0x5,0x40,2506⟩,
  ⟨[17,12,12],0x142010400c60088004a000c,0x30000c0003000100000000000,2405⟩,
  ⟨[17,17,12,12],0x6,0x40,2514⟩,
  ⟨[18,17,12,12],0x5,0x40,2514⟩,
  ⟨[19,17,12,12],0x5,0x40,2514⟩,
  ⟨[20,17,12,12],0x5,0x40,2514⟩,
  ⟨[21,17,12,12],0x5,0x40,2514⟩,
  ⟨[18,12,12],0x10400c60088004a000c,0xc00030000c0000000000,2405⟩,
  ⟨[18,18,12,12],0x5,0x40,2520⟩,
  ⟨[19,18,12,12],0x5,0x40,2520⟩,
  ⟨[20,18,12,12],0x5,0x40,2520⟩,
  ⟨[19,12,12],0x10400c60088004a000c,0x1530054b0000c0004000000,2405⟩,
  ⟨[19,19,12,12],0x5,0x40,2524⟩,
  ⟨[20,19,12,12],0x5,0x40,2524⟩,
  ⟨[20,12,12],0xc500870049000b,0x30000c0000000000,2405⟩]
def gateData158 : Array RowGate := #[
  ⟨[20,20,12,12],0x4,0x40,2527⟩,
  ⟨[21,12,12],0x9,0x0,2405⟩,
  ⟨[22,12,12],0x9,0x0,2405⟩,
  ⟨[23,12,12],0x8,0x0,2405⟩,
  ⟨[24,12,12],0x8,0x0,2405⟩,
  ⟨[25,12,12],0x8,0x0,2405⟩,
  ⟨[26,12,12],0x8,0x0,2405⟩,
  ⟨[13,12],0xc0100000000000000000000000000000000000000000bc10b430ac500000000000000000000000000000a810a0409850888078a070c0000000000000000000006c2068506470609058c050e04900353000000000000030302c50288024a01cd018f015100d300550016,0x5c000c00038000c04038000c0c028000a01560300a000ac300b00028202b1155c700b00028402b15558902c01554b032000c0003d000f4003d01550b03d0154cd03d01548f00a0003460113554515504802000080000c00030000c054f31538054d0000000043800000041c0000,2404⟩,
  ⟨[13,13,12],0x20201c50187014a010c008f0010,0xc055c0156c055a015640000002387000000003,2535⟩,
  ⟨[13,13,13,12],0x10200c50088000a,0x6c001d000740001000046,2536⟩,
  ⟨[13,13,13,13,12],0x430005,0x29000080,2537⟩,
  ⟨[13,13,13,13,13,12],0x2,0x40,2538⟩,
  ⟨[14,13,13,13,12],0x4,0x40,2537⟩,
  ⟨[15,13,13,13,12],0x4,0x80,2537⟩,
  ⟨[16,13,13,13,12],0x4,0x80,2537⟩,
  ⟨[17,13,13,13,12],0x4,0x80,2537⟩]
def gateData159 : Array RowGate := #[
  ⟨[14,13,13,12],0xc400460009,0x1800070c01c0020140040,2536⟩,
  ⟨[14,14,13,13,12],0x4,0x80,2544⟩,
  ⟨[15,14,13,13,12],0x4,0x80,2544⟩,
  ⟨[16,14,13,13,12],0x4,0x80,2544⟩,
  ⟨[17,14,13,13,12],0x3,0x40,2544⟩,
  ⟨[15,13,13,12],0x8400460009,0x240006041b8201b000080,2536⟩,
  ⟨[15,15,13,13,12],0x4,0x80,2549⟩,
  ⟨[16,15,13,13,12],0x3,0x40,2549⟩,
  ⟨[17,15,13,13,12],0x3,0x40,2549⟩,
  ⟨[16,13,13,12],0xc300450007,0x18000180007100040,2536⟩,
  ⟨[16,16,13,13,12],0x3,0x40,2553⟩,
  ⟨[17,13,13,12],0x6,0x40,2536⟩,
  ⟨[18,13,13,12],0x6,0x40,2536⟩,
  ⟨[19,13,13,12],0x6,0x40,2536⟩,
  ⟨[20,13,13,12],0x6,0x40,2536⟩,
  ⟨[21,13,13,12],0x5,0x40,2536⟩]
def gateData160 : Array RowGate := #[
  ⟨[22,13,13,12],0x5,0x40,2536⟩,
  ⟨[14,13,12],0x1820144010700c9008c004c000e,0xc05600157c055e015740004000000,2535⟩,
  ⟨[14,14,13,12],0xc400460009,0x1b0001c0020100040,2561⟩,
  ⟨[14,14,14,13,12],0x4,0x80,2562⟩,
  ⟨[15,14,14,13,12],0x4,0x80,2562⟩,
  ⟨[16,14,14,13,12],0x3,0x40,2562⟩,
  ⟨[17,14,14,13,12],0x3,0x40,2562⟩,
  ⟨[15,14,13,12],0x8300450007,0x180007000040,2561⟩,
  ⟨[15,15,14,13,12],0x3,0x40,2567⟩,
  ⟨[16,15,14,13,12],0x3,0x40,2567⟩,
  ⟨[16,14,13,12],0xc300450007,0x180001800070c0040,2561⟩,
  ⟨[16,16,14,13,12],0x3,0x40,2570⟩,
  ⟨[17,14,13,12],0x6,0x40,2561⟩,
  ⟨[18,14,13,12],0x6,0x40,2561⟩,
  ⟨[19,14,13,12],0x6,0x40,2561⟩,
  ⟨[20,14,13,12],0x5,0x40,2561⟩]
def gateData161 : Array RowGate := #[
  ⟨[21,14,13,12],0x5,0x40,2561⟩,
  ⟨[15,13,12],0x1c101840146010800cb004c000d,0x565015900563015880561000000004040000,2535⟩,
  ⟨[15,15,13,12],0x8300450007,0x6c0007000040,2577⟩,
  ⟨[15,15,15,13,12],0x3,0x40,2578⟩,
  ⟨[16,15,15,13,12],0x3,0x40,2578⟩,
  ⟨[16,15,13,12],0xc100440007,0x9000180007080040,2577⟩,
  ⟨[16,16,15,13,12],0x3,0x80,2581⟩,
  ⟨[17,15,13,12],0x6,0x40,2577⟩,
  ⟨[18,15,13,12],0x6,0x40,2577⟩,
  ⟨[19,15,13,12],0x5,0x40,2577⟩,
  ⟨[20,15,13,12],0x5,0x40,2577⟩,
  ⟨[21,15,13,12],0x5,0x40,2577⟩,
  ⟨[16,13,12],0x142010400c60088004a000c,0x5670159800950000c0004000000,2535⟩,
  ⟨[16,16,13,12],0x6,0x40,2588⟩,
  ⟨[17,16,13,12],0x6,0x40,2588⟩,
  ⟨[18,16,13,12],0x5,0x40,2588⟩]
def gateData162 : Array RowGate := #[
  ⟨[19,16,13,12],0x5,0x40,2588⟩,
  ⟨[20,16,13,12],0x5,0x40,2588⟩,
  ⟨[21,16,13,12],0x5,0x40,2588⟩,
  ⟨[17,13,12],0x10400c60088004a000c,0x15a000960000c0004000000,2535⟩,
  ⟨[17,17,13,12],0x5,0x40,2595⟩,
  ⟨[18,17,13,12],0x5,0x40,2595⟩,
  ⟨[19,17,13,12],0x5,0x40,2595⟩,
  ⟨[20,17,13,12],0x5,0x40,2595⟩,
  ⟨[18,13,12],0x10400c60088004a000c,0x15a400970000c0004000000,2535⟩,
  ⟨[18,18,13,12],0x5,0x40,2600⟩,
  ⟨[19,18,13,12],0x5,0x40,2600⟩,
  ⟨[20,18,13,12],0x5,0x40,2600⟩,
  ⟨[19,13,12],0x10300c500870049000b,0x15ac056a0000c0004000000,2535⟩,
  ⟨[19,19,13,12],0x5,0x40,2604⟩,
  ⟨[20,19,13,12],0x4,0x40,2604⟩,
  ⟨[20,13,12],0x9,0x0,2535⟩]
def gateData163 : Array RowGate := #[
  ⟨[21,13,12],0x9,0x0,2535⟩,
  ⟨[22,13,12],0x8,0x0,2535⟩,
  ⟨[23,13,12],0x8,0x0,2535⟩,
  ⟨[24,13,12],0x8,0x0,2535⟩,
  ⟨[25,13,12],0x8,0x0,2535⟩,
  ⟨[26,13,12],0x7,0x0,2535⟩,
  ⟨[14,12],0xa810a430000000000000000000000000000000009c3094408470749068b000000000000000000000641060405c60588054a04cd044f03920000000000000342030502c7028a024c020e019000d300540014,0x5400150002c05780802c002d08030000b040b4357718030000b0c0b4457620030000b155d4a02b000a00028001040041001040574301040573380b00572415c51008015c00008015bc056e015b40000015b0500000000f004440000000280000,2404⟩,
  ⟨[14,14,12],0x1810143010600c8008b004c000d,0xc057c015ec057a015e40008000000,2614⟩,
  ⟨[14,14,14,12],0xc300450008,0x1800070401c00200c0040,2615⟩,
  ⟨[14,14,14,14,12],0x4,0x80,2616⟩,
  ⟨[15,14,14,14,12],0x3,0x40,2616⟩,
  ⟨[16,14,14,14,12],0x3,0x40,2616⟩,
  ⟨[15,14,14,12],0x8300450007,0x6c001d000040,2615⟩,
  ⟨[15,15,14,14,12],0x3,0x40,2620⟩,
  ⟨[16,15,14,14,12],0x3,0x40,2620⟩,
  ⟨[16,14,14,12],0xc100440007,0x9000180007080040,2615⟩]
def gateData164 : Array RowGate := #[
  ⟨[16,16,14,14,12],0x3,0x80,2623⟩,
  ⟨[17,14,14,12],0x6,0x40,2615⟩,
  ⟨[18,14,14,12],0x6,0x40,2615⟩,
  ⟨[19,14,14,12],0x5,0x40,2615⟩,
  ⟨[20,14,14,12],0x5,0x40,2615⟩,
  ⟨[21,14,14,12],0x5,0x40,2615⟩,
  ⟨[15,14,12],0x1c1018301450108008b004b000d,0x58101600057f015f80000015f44004000000,2614⟩,
  ⟨[15,15,14,12],0xc300450007,0x1b0001c0020100040,2630⟩,
  ⟨[15,15,15,14,12],0x3,0x40,2631⟩,
  ⟨[16,15,15,14,12],0x3,0x40,2631⟩,
  ⟨[16,15,14,12],0x6,0x40,2630⟩,
  ⟨[17,15,14,12],0x6,0x40,2630⟩,
  ⟨[18,15,14,12],0x5,0x40,2630⟩,
  ⟨[19,15,14,12],0x5,0x40,2630⟩,
  ⟨[20,15,14,12],0x5,0x40,2630⟩,
  ⟨[21,15,14,12],0x5,0x40,2630⟩]
def gateData165 : Array RowGate := #[
  ⟨[16,14,12],0x1820144010600c8004a000c,0x16100583016080003000100000240000,2614⟩,
  ⟨[16,16,14,12],0x6,0x40,2640⟩,
  ⟨[17,16,14,12],0x5,0x40,2640⟩,
  ⟨[18,16,14,12],0x5,0x40,2640⟩,
  ⟨[19,16,14,12],0x5,0x40,2640⟩,
  ⟨[20,16,14,12],0x5,0x40,2640⟩,
  ⟨[17,14,12],0x144010600c8004a000c,0x586016140003000000004140000,2614⟩,
  ⟨[17,17,14,12],0x5,0x40,2646⟩,
  ⟨[18,17,14,12],0x5,0x40,2646⟩,
  ⟨[19,17,14,12],0x5,0x40,2646⟩,
  ⟨[20,17,14,12],0x5,0x40,2646⟩,
  ⟨[18,14,12],0x10300c500870049000b,0x162005870000c0004000000,2614⟩,
  ⟨[18,18,14,12],0x5,0x40,2651⟩,
  ⟨[19,18,14,12],0x5,0x40,2651⟩,
  ⟨[20,18,14,12],0x4,0x40,2651⟩,
  ⟨[19,14,12],0xc400860048000a,0x5890000c0004000000,2614⟩]
def gateData166 : Array RowGate := #[
  ⟨[19,19,14,12],0x4,0x40,2655⟩,
  ⟨[20,14,12],0x9,0x0,2614⟩,
  ⟨[21,14,12],0x8,0x0,2614⟩,
  ⟨[22,14,12],0x8,0x0,2614⟩,
  ⟨[23,14,12],0x8,0x0,2614⟩,
  ⟨[24,14,12],0x8,0x0,2614⟩,
  ⟨[25,14,12],0x7,0x0,2614⟩,
  ⟨[26,14,12],0x7,0x0,2614⟩,
  ⟨[15,12],0xb02000000000000000000000000000000000a820a0309450848078a000000000000000000000000070306850647060905cb04ce0351000000000000030202c402870249020b01cd014f00d000520013,0x4c000c000b8100c000b8200e00030102e0c038000c0c0b845931c038000c15648902d000ac200a0003440430010c0043000b0004c2c034c59134030000b08028800d39640f58f40020000801638058d01630058b00000058a240000004340000000180000,2404⟩,
  ⟨[15,15,12],0x182014401060089004a000c,0x165805950000c0003016507004000000,2664⟩,
  ⟨[15,15,15,12],0xc100440007,0x60001c00200c0040,2665⟩,
  ⟨[15,15,15,15,12],0x3,0x80,2666⟩,
  ⟨[16,15,15,12],0x6,0x40,2665⟩,
  ⟨[17,15,15,12],0x5,0x40,2665⟩,
  ⟨[18,15,15,12],0x5,0x40,2665⟩,
  ⟨[19,15,15,12],0x5,0x40,2665⟩]
def gateData167 : Array RowGate := #[
  ⟨[20,15,15,12],0x5,0x40,2665⟩,
  ⟨[16,15,12],0x144010600c8004a000c,0x599016600597000000004080000,2664⟩,
  ⟨[16,16,15,12],0x5,0x40,2673⟩,
  ⟨[17,16,15,12],0x5,0x40,2673⟩,
  ⟨[18,16,15,12],0x5,0x40,2673⟩,
  ⟨[19,16,15,12],0x5,0x40,2673⟩,
  ⟨[20,16,15,12],0x5,0x40,2673⟩,
  ⟨[17,15,12],0x143010500c70049000b,0x59b016680003000000004100000,2664⟩,
  ⟨[17,17,15,12],0x5,0x40,2679⟩,
  ⟨[18,17,15,12],0x5,0x40,2679⟩,
  ⟨[19,17,15,12],0x5,0x40,2679⟩,
  ⟨[20,17,15,12],0x4,0x40,2679⟩,
  ⟨[18,15,12],0x143010500c70049000b,0x59e01674059c0000000041c0000,2664⟩,
  ⟨[18,18,15,12],0x5,0x40,2684⟩,
  ⟨[19,18,15,12],0x4,0x40,2684⟩,
  ⟨[19,15,12],0xc400860048000a,0x59f0000c0005000000,2664⟩]
def gateData168 : Array RowGate := #[
  ⟨[19,19,15,12],0x4,0x40,2687⟩,
  ⟨[20,15,12],0x8,0x0,2664⟩,
  ⟨[21,15,12],0x8,0x0,2664⟩,
  ⟨[22,15,12],0x8,0x0,2664⟩,
  ⟨[23,15,12],0x8,0x0,2664⟩,
  ⟨[24,15,12],0x7,0x0,2664⟩,
  ⟨[25,15,12],0x7,0x0,2664⟩,
  ⟨[16,12],0xa01000000000000000000000000000000000000098208c4080607090000000000000000000000000682060405c60588050b044e0311000000000000000002c302860249020b01cd014f00d000520013,0x7c000e016b410150003825ac0c054000e100f0501700054100e196ac800a000b4100b000282051001440051016a8a023016a4c5a834084000a3169ce5a63d69500080002005a40168c05a20000005a11000005a02c0000000280000,2404⟩,
  ⟨[16,16,12],0x10300c500870049000b,0x16c005af016b80004000000,2695⟩,
  ⟨[16,16,16,12],0x5,0x40,2696⟩,
  ⟨[17,16,16,12],0x5,0x40,2696⟩,
  ⟨[18,16,16,12],0x5,0x40,2696⟩,
  ⟨[19,16,16,12],0x5,0x40,2696⟩,
  ⟨[20,16,16,12],0x4,0x40,2696⟩,
  ⟨[17,16,12],0x143010500c70089000b,0x98016c805b1000140000000004,2695⟩,
  ⟨[17,17,16,12],0x5,0x40,2702⟩]
def gateData169 : Array RowGate := #[
  ⟨[18,17,16,12],0x5,0x40,2702⟩,
  ⟨[19,17,16,12],0x4,0x40,2702⟩,
  ⟨[18,16,12],0xc400860048000a,0x5b4016cc0004000000,2695⟩,
  ⟨[18,18,16,12],0x4,0x40,2706⟩,
  ⟨[19,18,16,12],0x4,0x40,2706⟩,
  ⟨[19,16,12],0xc400860048000a,0x5b6016d40004000000,2695⟩,
  ⟨[19,19,16,12],0x4,0x40,2709⟩,
  ⟨[20,16,12],0x8,0x0,2695⟩,
  ⟨[21,16,12],0x8,0x0,2695⟩,
  ⟨[22,16,12],0x8,0x0,2695⟩,
  ⟨[23,16,12],0x7,0x0,2695⟩,
  ⟨[24,16,12],0x7,0x0,2695⟩,
  ⟨[25,16,12],0x7,0x0,2695⟩,
  ⟨[17,12],0x5c30505040800000000000000000000000003c203840346030802ca028c024e0000000000000000020201c40187014a010c00ce008f00500012,0x19005bc0805c0064056ec40130005c2015196e870230008c00510014400510014400210001000040002005b9016e005b7000200000000000,2404⟩,
  ⟨[17,17,12],0xc400860048000b,0x5be016f40004000000,2717⟩,
  ⟨[17,17,17,12],0x5,0x80,2718⟩]
def gateData170 : Array RowGate := #[
  ⟨[18,17,17,12],0x4,0x40,2718⟩,
  ⟨[19,17,17,12],0x4,0x40,2718⟩,
  ⟨[18,17,12],0xc400860048000a,0x5c0016fc0004000000,2717⟩,
  ⟨[18,18,17,12],0x4,0x40,2722⟩,
  ⟨[19,18,17,12],0x4,0x40,2722⟩,
  ⟨[19,17,12],0x8,0x0,2717⟩,
  ⟨[20,17,12],0x8,0x0,2717⟩,
  ⟨[21,17,12],0x8,0x0,2717⟩,
  ⟨[22,17,12],0x7,0x0,2717⟩,
  ⟨[23,17,12],0x7,0x0,2717⟩,
  ⟨[24,17,12],0x7,0x0,2717⟩,
  ⟨[25,17,12],0x7,0x0,2717⟩,
  ⟨[18,12],0x604058600000000000000000000000005410503048504470409038c02cf000000000000000002820245020701c9018b014e010f00510012,0x4c003a0571830190004c203c00098003c000b8404d00134004d01714b01a01710d5c33801000080002000030000c05c20170400000000030003c0000,2404⟩,
  ⟨[18,18,12],0xc400860048000a,0x5c80171c0008000000,2732⟩,
  ⟨[18,18,18,12],0x4,0x40,2733⟩,
  ⟨[19,18,12],0x8,0x0,2732⟩]
def gateData171 : Array RowGate := #[
  ⟨[20,18,12],0x8,0x0,2732⟩,
  ⟨[21,18,12],0x7,0x0,2732⟩,
  ⟨[22,18,12],0x7,0x0,2732⟩,
  ⟨[23,18,12],0x7,0x0,2732⟩,
  ⟨[24,18,12],0x7,0x0,2732⟩,
  ⟨[19,12],0x242020401c60188014a00cc004e0010,0x8000000000240000000180000,2404⟩,
  ⟨[19,19,12],0x8,0x0,2741⟩,
  ⟨[20,19,12],0x7,0x0,2741⟩,
  ⟨[21,19,12],0x7,0x0,2741⟩,
  ⟨[22,19,12],0x7,0x0,2741⟩,
  ⟨[23,19,12],0x7,0x0,2741⟩,
  ⟨[24,19,12],0x6,0x0,2741⟩,
  ⟨[20,12],0x20401c60188014a00cc004e0010,0x80001000002c0000000200000,2404⟩,
  ⟨[20,20,12],0x7,0x0,2748⟩,
  ⟨[21,20,12],0x7,0x0,2748⟩,
  ⟨[22,20,12],0x7,0x0,2748⟩]
def gateData172 : Array RowGate := #[
  ⟨[23,20,12],0x6,0x0,2748⟩,
  ⟨[24,20,12],0x6,0x0,2748⟩,
  ⟨[21,12],0x1c301850147010900cb004d000f,0x4000000000280000,2404⟩,
  ⟨[21,21,12],0x7,0x0,2754⟩,
  ⟨[22,21,12],0x6,0x0,2754⟩,
  ⟨[23,21,12],0x6,0x0,2754⟩,
  ⟨[22,12],0x1850147010900cb004d000f,0x5000100000300000,2404⟩,
  ⟨[22,22,12],0x6,0x0,2758⟩,
  ⟨[23,22,12],0x6,0x0,2758⟩,
  ⟨[23,12],0x1850147010900cb008d000f,0x10000400010000800014000000000b,2404⟩,
  ⟨[23,23,12],0x6,0x0,2761⟩,
  ⟨[24,12],0xc,0x0,2404⟩,
  ⟨[25,12],0xb,0x0,2404⟩,
  ⟨[26,12],0xb,0x0,2404⟩,
  ⟨[27,12],0xb,0x0,2404⟩,
  ⟨[28,12],0xa,0x0,2404⟩]
def gateData173 : Array RowGate := #[
  ⟨[29,12],0xa,0x0,2404⟩,
  ⟨[30,12],0xa,0x0,2404⟩,
  ⟨[13],0x17c4000000000000000000000000000000000000178116c3168616480000000000000000000000000000000015c215841547150914ca00000000000000000000000014811443140513c8138a134b130d0000000000000000000012c212841246120911cb118c114e111000000000000010c21084104610080fca0f8c0f4e0e910dd20cd5000000000c830c450c080bcb0b8d0ad00a12091408560718059a0542050404c8048b040d039002d3025401d6015800da005c001c,0x181406040580c26020d8040600017fc15fe097f405fc017ec05fa057e405f8017dc05f6017d405f4017cc05f2017c405f0001fc05ef017b805ed017b00071001c400250009405eb017a805e9017a0006a0179c001c0008405e63d79500210179105e34408405e24978535e05177c05de0177405dc000d8002c0176ce5da3c0b005d941761102c0175d15d648045302c00034e01154030000b08028900d40045700c0002c400a2c03525d56175195d30174805d101740002a0173cb00501738b00501734d5cc4972c00004801400003000000001800005ca4800005c94c0000,0⟩,
  ⟨[13,13],0xb020a84000000000000000000000000000000000a4209c40906084807ca000000000000000000000781074307050688064a04cd044f031200000000000002c202840247020901cb018e0110009300550015,0x30000e00030200a00028002b0802c000a040ac300b00028302b1002c000a140c80032000c0003d0183c703d00028000d04044804e29838b60d300f4060c38028000d14044c60b4182910080002000030000c00030182400000182030000181c4606000000,2770⟩,
  ⟨[13,13,13],0x1c101830146010800cb008e000f,0x615018500613018480611018400000000002,2771⟩,
  ⟨[13,13,13,13],0x8400470009,0x74001d000080,2772⟩,
  ⟨[13,13,13,13,13],0x420005,0x29000080,2773⟩,
  ⟨[13,13,13,13,13,13],0x2,0x80,2774⟩,
  ⟨[14,13,13,13,13],0x4,0x80,2773⟩,
  ⟨[15,13,13,13,13],0x4,0x80,2773⟩,
  ⟨[16,13,13,13,13],0x4,0x80,2773⟩,
  ⟨[17,13,13,13,13],0x3,0x40,2773⟩,
  ⟨[14,13,13,13],0x8300460009,0x60001c201d000080,2772⟩,
  ⟨[14,14,13,13,13],0x4,0x80,2780⟩,
  ⟨[15,14,13,13,13],0x4,0x80,2780⟩,
  ⟨[16,14,13,13,13],0x3,0x80,2780⟩]
def gateData174 : Array RowGate := #[
  ⟨[17,14,13,13,13],0x3,0x80,2780⟩,
  ⟨[15,13,13,13],0x8300450007,0x6c001d000040,2772⟩,
  ⟨[15,15,13,13,13],0x3,0x40,2785⟩,
  ⟨[16,15,13,13,13],0x3,0x40,2785⟩,
  ⟨[16,13,13,13],0x8200450008,0x60001b000080,2772⟩,
  ⟨[16,16,13,13,13],0x3,0x80,2788⟩,
  ⟨[17,13,13,13],0x6,0x40,2772⟩,
  ⟨[18,13,13,13],0x6,0x40,2772⟩,
  ⟨[19,13,13,13],0x6,0x40,2772⟩,
  ⟨[20,13,13,13],0x5,0x40,2772⟩,
  ⟨[21,13,13,13],0x5,0x40,2772⟩,
  ⟨[14,13,13],0x143010500c8008b004c000e,0x619018600617018580008000000,2771⟩,
  ⟨[14,14,13,13],0x10300850008,0x6c0007000803001000046,2795⟩,
  ⟨[14,14,14,13,13],0x4,0x80,2796⟩,
  ⟨[15,14,14,13,13],0x3,0x40,2796⟩,
  ⟨[16,14,14,13,13],0x3,0x40,2796⟩]
def gateData175 : Array RowGate := #[
  ⟨[15,14,13,13],0x8300450007,0x6c001d000080,2795⟩,
  ⟨[15,15,14,13,13],0x3,0x40,2800⟩,
  ⟨[16,15,14,13,13],0x3,0x40,2800⟩,
  ⟨[16,14,13,13],0xc100440007,0x9000180007080080,2795⟩,
  ⟨[16,16,14,13,13],0x3,0x80,2803⟩,
  ⟨[17,14,13,13],0x6,0x40,2795⟩,
  ⟨[18,14,13,13],0x6,0x40,2795⟩,
  ⟨[19,14,13,13],0x5,0x40,2795⟩,
  ⟨[20,14,13,13],0x5,0x40,2795⟩,
  ⟨[21,14,13,13],0x5,0x40,2795⟩,
  ⟨[15,13,13],0x142010500c70089004b000d,0x61d01870061b018680005000000,2771⟩,
  ⟨[15,15,13,13],0x8100440007,0x180007000080,2810⟩,
  ⟨[15,15,15,13,13],0x3,0x80,2811⟩,
  ⟨[16,15,15,13,13],0x3,0x80,2811⟩,
  ⟨[16,15,13,13],0x6,0x40,2810⟩,
  ⟨[17,15,13,13],0x6,0x40,2810⟩]
def gateData176 : Array RowGate := #[
  ⟨[18,15,13,13],0x5,0x40,2810⟩,
  ⟨[19,15,13,13],0x5,0x40,2810⟩,
  ⟨[20,15,13,13],0x5,0x40,2810⟩,
  ⟨[21,15,13,13],0x5,0x40,2810⟩,
  ⟨[16,13,13],0x182014400c60088004a000c,0x1884062000010061f058780005000000,2771⟩,
  ⟨[16,16,13,13],0x6,0x40,2820⟩,
  ⟨[17,16,13,13],0x5,0x40,2820⟩,
  ⟨[18,16,13,13],0x5,0x40,2820⟩,
  ⟨[19,16,13,13],0x5,0x40,2820⟩,
  ⟨[20,16,13,13],0x5,0x40,2820⟩,
  ⟨[17,13,13],0x10400c60088004a000c,0x18900623018880005000000,2771⟩,
  ⟨[17,17,13,13],0x5,0x40,2826⟩,
  ⟨[18,17,13,13],0x5,0x40,2826⟩,
  ⟨[19,17,13,13],0x5,0x40,2826⟩,
  ⟨[20,17,13,13],0x5,0x40,2826⟩,
  ⟨[18,13,13],0x10300c500870049000b,0x189c0626018940004000000,2771⟩]
def gateData177 : Array RowGate := #[
  ⟨[18,18,13,13],0x5,0x40,2831⟩,
  ⟨[19,18,13,13],0x5,0x40,2831⟩,
  ⟨[20,18,13,13],0x4,0x40,2831⟩,
  ⟨[19,13,13],0xc400860048000a,0x6280000c0004000000,2771⟩,
  ⟨[19,19,13,13],0x4,0x40,2835⟩,
  ⟨[20,13,13],0x9,0x0,2771⟩,
  ⟨[21,13,13],0x8,0x0,2771⟩,
  ⟨[22,13,13],0x8,0x0,2771⟩,
  ⟨[23,13,13],0x8,0x0,2771⟩,
  ⟨[24,13,13],0x8,0x0,2771⟩,
  ⟨[25,13,13],0x7,0x0,2771⟩,
  ⟨[26,13,13],0x7,0x0,2771⟩,
  ⟨[14,13],0x94200000000000000000000000000000000090108830805074706c90000000000000000000000000682064405470509048b040e03510000000000000000030402c60289024b020d018f00d200540013,0x150002c000b000b4100b000b4200c0002c202d0c030000b100ac002b00028000d040c85633181040041018c8a041018c4d02c018c0f62f418b80003018b4062c018ac0000018a86000000109629440000004280000,2770⟩,
  ⟨[14,14,13],0x142010500c7008a004c000d,0x637018d80635018d00003000000,2844⟩,
  ⟨[14,14,14,13],0x8300450007,0x74001d000040,2845⟩,
  ⟨[14,14,14,14,13],0x3,0x40,2846⟩]
def gateData178 : Array RowGate := #[
  ⟨[15,14,14,14,13],0x3,0x40,2846⟩,
  ⟨[16,14,14,14,13],0x3,0x40,2846⟩,
  ⟨[15,14,14,13],0x8100440007,0x180007000080,2845⟩,
  ⟨[15,15,14,14,13],0x3,0x80,2850⟩,
  ⟨[16,15,14,14,13],0x3,0x80,2850⟩,
  ⟨[16,14,14,13],0x6,0x40,2845⟩,
  ⟨[17,14,14,13],0x6,0x40,2845⟩,
  ⟨[18,14,14,13],0x5,0x40,2845⟩,
  ⟨[19,14,14,13],0x5,0x40,2845⟩,
  ⟨[20,14,14,13],0x5,0x40,2845⟩,
  ⟨[21,14,14,13],0x5,0x40,2845⟩,
  ⟨[15,14,13],0x182014401060089004a000c,0x18ec063a018e40004018e06005000000,2844⟩,
  ⟨[15,15,14,13],0xc100440007,0x60001c00200c0040,2859⟩,
  ⟨[15,15,15,14,13],0x3,0x80,2860⟩,
  ⟨[16,15,14,13],0x6,0x40,2859⟩,
  ⟨[17,15,14,13],0x5,0x40,2859⟩]
def gateData179 : Array RowGate := #[
  ⟨[18,15,14,13],0x5,0x40,2859⟩,
  ⟨[19,15,14,13],0x5,0x40,2859⟩,
  ⟨[20,15,14,13],0x5,0x40,2859⟩,
  ⟨[16,14,13],0x144010600c8008a000c,0x63e018f4063c000200000000003,2844⟩,
  ⟨[16,16,14,13],0x5,0x40,2867⟩,
  ⟨[17,16,14,13],0x5,0x40,2867⟩,
  ⟨[18,16,14,13],0x5,0x40,2867⟩,
  ⟨[19,16,14,13],0x5,0x40,2867⟩,
  ⟨[20,16,14,13],0x5,0x40,2867⟩,
  ⟨[17,14,13],0x143010500c70089000b,0x64101900063f000140000000005,2844⟩,
  ⟨[17,17,14,13],0x5,0x40,2873⟩,
  ⟨[18,17,14,13],0x5,0x40,2873⟩,
  ⟨[19,17,14,13],0x5,0x40,2873⟩,
  ⟨[20,17,14,13],0x4,0x40,2873⟩,
  ⟨[18,14,13],0x143010500c70089000b,0x6440190c0642000140000000008,2844⟩,
  ⟨[18,18,14,13],0x5,0x40,2878⟩]
def gateData180 : Array RowGate := #[
  ⟨[19,18,14,13],0x4,0x40,2878⟩,
  ⟨[19,14,13],0xc400860048000a,0x646019140005000000,2844⟩,
  ⟨[19,19,14,13],0x4,0x40,2881⟩,
  ⟨[20,14,13],0x8,0x0,2844⟩,
  ⟨[21,14,13],0x8,0x0,2844⟩,
  ⟨[22,14,13],0x8,0x0,2844⟩,
  ⟨[23,14,13],0x8,0x0,2844⟩,
  ⟨[24,14,13],0x7,0x0,2844⟩,
  ⟨[25,14,13],0x7,0x0,2844⟩,
  ⟨[15,13],0xb810000000000000000000000000000000000000b020a8409c6094800000000000000000000000008c2084407860709060a04cd03500000000000000000030302c60288024a01cd014f00d100520014,0x4c000c000b8100c000b8200e00030202e0c038000c100b4002b04028002b08028002b0d93c504301938800b00028302b15934900b00028504c28034b64c30030000b04028700d3592ce64a3c02000030000c00030000c06493000c0648340000647180000000300000,2770⟩,
  ⟨[15,15,13],0x1c10184014600c9008a000d,0x653019480651000000650080200000000006,2889⟩,
  ⟨[15,15,15,13],0xc100440007,0x60001c0020080080,2890⟩,
  ⟨[15,15,15,15,13],0x3,0x80,2891⟩,
  ⟨[16,15,15,13],0x5,0x40,2890⟩,
  ⟨[17,15,15,13],0x5,0x40,2890⟩,
  ⟨[18,15,15,13],0x5,0x40,2890⟩]
def gateData181 : Array RowGate := #[
  ⟨[19,15,15,13],0x5,0x40,2890⟩,
  ⟨[20,15,15,13],0x5,0x40,2890⟩,
  ⟨[16,15,13],0x10300c500870049000b,0x19580655019500004000000,2889⟩,
  ⟨[16,16,15,13],0x5,0x40,2898⟩,
  ⟨[17,16,15,13],0x5,0x40,2898⟩,
  ⟨[18,16,15,13],0x5,0x40,2898⟩,
  ⟨[19,16,15,13],0x5,0x40,2898⟩,
  ⟨[20,16,15,13],0x4,0x40,2898⟩,
  ⟨[17,15,13],0x143010500c70089000b,0x659019600657000200000000004,2889⟩,
  ⟨[17,17,15,13],0x5,0x40,2904⟩,
  ⟨[18,17,15,13],0x5,0x40,2904⟩,
  ⟨[19,17,15,13],0x4,0x40,2904⟩,
  ⟨[18,15,13],0xc400860048000a,0x65b019680004000000,2889⟩,
  ⟨[18,18,15,13],0x4,0x40,2908⟩,
  ⟨[19,18,15,13],0x4,0x40,2908⟩,
  ⟨[19,15,13],0xc400860048000a,0x65d019700004000000,2889⟩]
def gateData182 : Array RowGate := #[
  ⟨[19,19,15,13],0x4,0x40,2911⟩,
  ⟨[20,15,13],0x8,0x0,2889⟩,
  ⟨[21,15,13],0x8,0x0,2889⟩,
  ⟨[22,15,13],0x8,0x0,2889⟩,
  ⟨[23,15,13],0x7,0x0,2889⟩,
  ⟨[24,15,13],0x7,0x0,2889⟩,
  ⟨[25,15,13],0x7,0x0,2889⟩,
  ⟨[16,13],0x7c307050687000000000000000000000000064105c305450507048a040d03500000000000000000030202c502870249020b018e011000910013,0x4d00054000e0c0f0401500038502d0002c002d0402c002d0810c004301988904301984c01c01980e65f3c01000030000c00030000c000001978600300010f000000009000000004,2770⟩,
  ⟨[16,16,13],0x10400c60089000c,0x19900663000140000000008,2919⟩,
  ⟨[16,16,16,13],0x5,0x80,2920⟩,
  ⟨[17,16,16,13],0x5,0x80,2920⟩,
  ⟨[18,16,16,13],0x5,0x80,2920⟩,
  ⟨[19,16,16,13],0x4,0x40,2920⟩,
  ⟨[17,16,13],0xc400860048000b,0x666019940005000000,2919⟩,
  ⟨[17,17,16,13],0x5,0x80,2925⟩,
  ⟨[18,17,16,13],0x4,0x40,2925⟩]
def gateData183 : Array RowGate := #[
  ⟨[19,17,16,13],0x4,0x40,2925⟩,
  ⟨[18,16,13],0xc400860048000a,0x6680199c0005000000,2919⟩,
  ⟨[18,18,16,13],0x4,0x40,2929⟩,
  ⟨[19,18,16,13],0x4,0x40,2929⟩,
  ⟨[19,16,13],0x8,0x0,2919⟩,
  ⟨[20,16,13],0x8,0x0,2919⟩,
  ⟨[21,16,13],0x8,0x0,2919⟩,
  ⟨[22,16,13],0x7,0x0,2919⟩,
  ⟨[23,16,13],0x7,0x0,2919⟩,
  ⟨[24,16,13],0x7,0x0,2919⟩,
  ⟨[25,16,13],0x7,0x0,2919⟩,
  ⟨[17,13],0x70306460000000000000000000000000000060205c40546044903cc030f000000000000000002c202840246020901cb014e010f00910012,0x19000130005c10151402c002e00030002e04030000b140b4767020144066f2c084066e359b4e004000200003019b0066b0000c066a319a4000000010c000000007,2770⟩,
  ⟨[17,17,13],0xc400860048000a,0x672019c40005000000,2939⟩,
  ⟨[17,17,17,13],0x4,0x40,2940⟩,
  ⟨[18,17,17,13],0x4,0x40,2940⟩,
  ⟨[19,17,17,13],0x4,0x40,2940⟩]
def gateData184 : Array RowGate := #[
  ⟨[18,17,13],0xc400860048000a,0x80019cc0008000000,2939⟩,
  ⟨[18,18,17,13],0x4,0x40,2944⟩,
  ⟨[19,17,13],0x8,0x0,2939⟩,
  ⟨[20,17,13],0x8,0x0,2939⟩,
  ⟨[21,17,13],0x7,0x0,2939⟩,
  ⟨[22,17,13],0x7,0x0,2939⟩,
  ⟨[23,17,13],0x7,0x0,2939⟩,
  ⟨[24,17,13],0x7,0x0,2939⟩,
  ⟨[18,13],0x6840000000000000000000000000000064105c405060408038b02ce000000000000000002810243020601c8018b014d010e00500011,0x190004c100c000f0002e0c038000c040b8400e00030302e159e4704d019e0a01a019dcc6763401000040000c0003019d406740000c0000000002000380000,2770⟩,
  ⟨[18,18,13],0xc3008500470009,0x67b019e80008000000,2952⟩,
  ⟨[18,18,18,13],0x4,0x40,2953⟩,
  ⟨[19,18,13],0x8,0x0,2952⟩,
  ⟨[20,18,13],0x7,0x0,2952⟩,
  ⟨[21,18,13],0x7,0x0,2952⟩,
  ⟨[22,18,13],0x7,0x0,2952⟩,
  ⟨[23,18,13],0x7,0x0,2952⟩]
def gateData185 : Array RowGate := #[
  ⟨[24,18,13],0x6,0x0,2952⟩,
  ⟨[19,13],0x20401c60188014a00cc004e0010,0x100004000200004000000000200000000140000,2770⟩,
  ⟨[19,19,13],0x7,0x0,2961⟩,
  ⟨[20,19,13],0x7,0x0,2961⟩,
  ⟨[21,19,13],0x7,0x0,2961⟩,
  ⟨[22,19,13],0x7,0x0,2961⟩,
  ⟨[23,19,13],0x6,0x0,2961⟩,
  ⟨[24,19,13],0x6,0x0,2961⟩,
  ⟨[20,13],0x1830145010700c9008b004d000f,0x0,2770⟩,
  ⟨[20,20,13],0x7,0x0,2968⟩,
  ⟨[21,20,13],0x7,0x0,2968⟩,
  ⟨[22,20,13],0x6,0x0,2968⟩,
  ⟨[23,20,13],0x6,0x0,2968⟩,
  ⟨[21,13],0x1850147010900cb004d000f,0x100004000100004000000000240000,2770⟩,
  ⟨[21,21,13],0x6,0x0,2973⟩,
  ⟨[22,21,13],0x6,0x0,2973⟩]
def gateData186 : Array RowGate := #[
  ⟨[23,21,13],0x6,0x0,2973⟩,
  ⟨[22,13],0x1850147010900cb004d000f,0x1000040002000080000000002c0000,2770⟩,
  ⟨[22,22,13],0x6,0x0,2977⟩,
  ⟨[23,22,13],0x6,0x0,2977⟩,
  ⟨[23,13],0xc,0x0,2770⟩,
  ⟨[24,13],0xb,0x0,2770⟩,
  ⟨[25,13],0xb,0x0,2770⟩,
  ⟨[26,13],0xb,0x0,2770⟩,
  ⟨[27,13],0xa,0x0,2770⟩,
  ⟨[28,13],0xa,0x0,2770⟩,
  ⟨[29,13],0xa,0x0,2770⟩,
  ⟨[30,13],0x9,0x0,2770⟩,
  ⟨[14],0x15c400000000000000000000000000000000000000001543150514c6000000000000000000000000000000001442140413c613871349000000000000000000000000130112c312851247120811ca118c000000000000000000001142110410c610881049100b0fcd0f8f00000000000000000f430f050ec70e890e4a0e0c0d8f0cd10c13000000000bc20b840b460b090acc0a8e09d108d308550797061905c105830547050a04cc044f03d203140256019800d9005b001c,0x1ad406b405acc26b20dac406b009abc06ae01ab406ac05aac06aa01aa406a801a9c06a601a9406a401a8c06a201a8406a001a7c069e01a74069c001c0008100120069b01a68069901a60007c001f0001a01a5ce01a01a58f69540094069445a4d269201a44069000154068f000b0001c01a38f68d40070068c41a2d168a48070000d48084000a38035400e00030300b24029000d59a25868801a1c068601a1406840000006831001406823c014068139a01300500001067f540000000299f9600000000567d58000067c580000,0⟩,
  ⟨[14,14],0xa810000000000000000000000000000000000000a410a0309460888000000000000000000000000084107c307450648054a040d03500000000000000000030202c50287024a01cd018f011100920015,0x54000b0002c000c0002c16c414030000b0db0c700d0003406c208034003210028000d080c856c11c028000d100c866c024028000d180c876bf2daf8c02c01af4e6bc3c020000301aec06ba0000006b909ae006b701ad9000000000f000000002,2988⟩,
  ⟨[14,14,14],0x1810144010600c9008a000d,0x1b2006c701b1806c5000200000000003,2989⟩,
  ⟨[14,14,14,14],0xc100440007,0x70001c0020040080,2990⟩]
def gateData187 : Array RowGate := #[
  ⟨[14,14,14,14,14],0x3,0x80,2991⟩,
  ⟨[15,14,14,14,14],0x3,0x80,2991⟩,
  ⟨[16,14,14,14,14],0x3,0x80,2991⟩,
  ⟨[15,14,14,14],0xc100440007,0x60001c00200c0080,2990⟩,
  ⟨[15,15,14,14,14],0x3,0x80,2995⟩,
  ⟨[16,14,14,14],0x6,0x80,2990⟩,
  ⟨[17,14,14,14],0x5,0x40,2990⟩,
  ⟨[18,14,14,14],0x5,0x40,2990⟩,
  ⟨[19,14,14,14],0x5,0x40,2990⟩,
  ⟨[20,14,14,14],0x5,0x40,2990⟩,
  ⟨[15,14,14],0x10400c60089004a000d,0x1b2c06ca01b240008000140,2989⟩,
  ⟨[15,15,14,14],0xc100440007,0x60001c0020080080,3002⟩,
  ⟨[15,15,15,14,14],0x3,0x80,3003⟩,
  ⟨[16,15,14,14],0x5,0x40,3002⟩,
  ⟨[17,15,14,14],0x5,0x40,3002⟩,
  ⟨[18,15,14,14],0x5,0x40,3002⟩]
def gateData188 : Array RowGate := #[
  ⟨[19,15,14,14],0x5,0x40,3002⟩,
  ⟨[20,15,14,14],0x5,0x40,3002⟩,
  ⟨[16,14,14],0x10300c500870049000b,0x1b3806cd01b300005000000,2989⟩,
  ⟨[16,16,14,14],0x5,0x40,3010⟩,
  ⟨[17,16,14,14],0x5,0x40,3010⟩,
  ⟨[18,16,14,14],0x5,0x40,3010⟩,
  ⟨[19,16,14,14],0x5,0x40,3010⟩,
  ⟨[20,16,14,14],0x4,0x40,3010⟩,
  ⟨[17,14,14],0x10300c500870049000b,0x1b4406d001b3c0008000140,2989⟩,
  ⟨[17,17,14,14],0x5,0x40,3016⟩,
  ⟨[18,17,14,14],0x5,0x40,3016⟩,
  ⟨[19,17,14,14],0x4,0x40,3016⟩,
  ⟨[18,14,14],0xc400860048000a,0x6d301b480005000000,2989⟩,
  ⟨[18,18,14,14],0x4,0x40,3020⟩,
  ⟨[19,18,14,14],0x4,0x40,3020⟩,
  ⟨[19,14,14],0xc400860048000a,0x6d501b500008000000,2989⟩]
def gateData189 : Array RowGate := #[
  ⟨[19,19,14,14],0x4,0x40,3023⟩,
  ⟨[20,14,14],0x8,0x0,2989⟩,
  ⟨[21,14,14],0x8,0x0,2989⟩,
  ⟨[22,14,14],0x8,0x0,2989⟩,
  ⟨[23,14,14],0x7,0x0,2989⟩,
  ⟨[24,14,14],0x7,0x0,2989⟩,
  ⟨[25,14,14],0x7,0x0,2989⟩,
  ⟨[15,14],0x742068505c70000000000000000000000000000054204c40487040a038c030f000000000000000002c2028502470209018c014e00d000530013,0xc00038000c05b80400e0003036df18028002b04028002b08104004101b78904101b74b02c01b70e0080000c06db01b68000001b6436d80000006d70400006d6140000,2988⟩,
  ⟨[15,15,14],0x143010500c8008b000d,0x6e401b8c06e201b840000000005,3031⟩,
  ⟨[15,15,15,14],0x8100440007,0x1c001d000080,3032⟩,
  ⟨[15,15,15,15,14],0x3,0x80,3033⟩,
  ⟨[16,15,15,14],0x5,0x40,3032⟩,
  ⟨[17,15,15,14],0x5,0x40,3032⟩,
  ⟨[18,15,15,14],0x5,0x40,3032⟩,
  ⟨[19,15,15,14],0x5,0x40,3032⟩,
  ⟨[20,15,15,14],0x4,0x40,3032⟩]
def gateData190 : Array RowGate := #[
  ⟨[16,15,14],0x10400c60089000c,0x1b9806e5000200000000008,3031⟩,
  ⟨[16,16,15,14],0x5,0x80,3040⟩,
  ⟨[17,16,15,14],0x5,0x80,3040⟩,
  ⟨[18,16,15,14],0x5,0x80,3040⟩,
  ⟨[19,16,15,14],0x4,0x40,3040⟩,
  ⟨[17,15,14],0xc400860048000b,0x6e801b9c0008000000,3031⟩,
  ⟨[17,17,15,14],0x5,0x80,3045⟩,
  ⟨[18,17,15,14],0x4,0x40,3045⟩,
  ⟨[19,17,15,14],0x4,0x40,3045⟩,
  ⟨[18,15,14],0xc400860048000a,0x6ea01ba40008000000,3031⟩,
  ⟨[18,18,15,14],0x4,0x40,3049⟩,
  ⟨[19,18,15,14],0x4,0x40,3049⟩,
  ⟨[19,15,14],0x8,0x0,3031⟩,
  ⟨[20,15,14],0x8,0x0,3031⟩,
  ⟨[21,15,14],0x8,0x0,3031⟩,
  ⟨[22,15,14],0x7,0x0,3031⟩]
def gateData191 : Array RowGate := #[
  ⟨[23,15,14],0x7,0x0,3031⟩,
  ⟨[24,15,14],0x7,0x0,3031⟩,
  ⟨[25,15,14],0x7,0x0,3031⟩,
  ⟨[16,14],0x7030646000000000000000000000000000006010583054604c9038b030e000000000000000002c102840246020801cb018e010f00910013,0x150003820150003846f314028000b0002820430010c06f220030000b0c028802b25bc4a01c01bc0d0040000c06ef01bb806ed01bb0000001bac4000000109000000003,2988⟩,
  ⟨[16,16,14],0x10400c60088000b,0x1bd406f4000200000000007,3059⟩,
  ⟨[16,16,16,14],0x5,0x80,3060⟩,
  ⟨[17,16,16,14],0x5,0x80,3060⟩,
  ⟨[18,16,16,14],0x4,0x40,3060⟩,
  ⟨[19,16,16,14],0x4,0x40,3060⟩,
  ⟨[17,16,14],0xc400860048000a,0x6f701bd80003000000,3059⟩,
  ⟨[17,17,16,14],0x4,0x40,3065⟩,
  ⟨[18,17,16,14],0x4,0x40,3065⟩,
  ⟨[19,17,16,14],0x4,0x40,3065⟩,
  ⟨[18,16,14],0xc400860048000a,0x8001be00003000140,3059⟩,
  ⟨[18,18,16,14],0x4,0x40,3069⟩,
  ⟨[19,16,14],0x8,0x0,3059⟩]
def gateData192 : Array RowGate := #[
  ⟨[20,16,14],0x8,0x0,3059⟩,
  ⟨[21,16,14],0x7,0x0,3059⟩,
  ⟨[22,16,14],0x7,0x0,3059⟩,
  ⟨[23,16,14],0x7,0x0,3059⟩,
  ⟨[24,16,14],0x7,0x0,3059⟩,
  ⟨[17,14],0x7c1078400000000000000000000000000000000070306860588040b034e0000000000000000030102c402860248020b018e010f00900011,0x1700094000b01c10202301c0c500c0002c402d19c08700e00030100b180b4770125c00a02101bfcc6fe34010000301bf406fc01bec000001be8900001be4700000010b000000006,2988⟩,
  ⟨[17,17,14],0x10400860048000a,0x1c1c070601c143008000000,3077⟩,
  ⟨[17,17,17,14],0x4,0x40,3078⟩,
  ⟨[18,17,17,14],0x4,0x40,3078⟩,
  ⟨[18,17,14],0xc3008500470009,0x70901c200008000000,3077⟩,
  ⟨[18,18,17,14],0x4,0x40,3081⟩,
  ⟨[19,17,14],0x8,0x0,3077⟩,
  ⟨[20,17,14],0x7,0x0,3077⟩,
  ⟨[21,17,14],0x7,0x0,3077⟩,
  ⟨[22,17,14],0x7,0x0,3077⟩,
  ⟨[23,17,14],0x7,0x0,3077⟩]
def gateData193 : Array RowGate := #[
  ⟨[24,17,14],0x6,0x0,3077⟩,
  ⟨[18,14],0x70200000000000000000000000000000000068205c50488034a028d000000000000000000000242020401c7018a010d00ce00500010,0x4c000c01c54100c000b8371410038000c080b8471319c48700e00030402e15c44871024068070f2dc38c00400010070d01c30000401c2c970a000000004380000,2988⟩,
  ⟨[18,18,14],0xc3008500470009,0x71701c580003000000,3089⟩,
  ⟨[18,18,18,14],0x4,0x40,3090⟩,
  ⟨[19,18,14],0x7,0x0,3089⟩,
  ⟨[20,18,14],0x7,0x0,3089⟩,
  ⟨[21,18,14],0x7,0x0,3089⟩,
  ⟨[22,18,14],0x7,0x0,3089⟩,
  ⟨[23,18,14],0x6,0x0,3089⟩,
  ⟨[24,18,14],0x6,0x0,3089⟩,
  ⟨[19,14],0x1830145010700c9008b004d000f,0x100004000100004000100000000000,2988⟩,
  ⟨[19,19,14],0x7,0x0,3098⟩,
  ⟨[20,19,14],0x7,0x0,3098⟩,
  ⟨[21,19,14],0x7,0x0,3098⟩,
  ⟨[22,19,14],0x6,0x0,3098⟩,
  ⟨[23,19,14],0x6,0x0,3098⟩]
def gateData194 : Array RowGate := #[
  ⟨[20,14],0x1830145010700c9008b004d000f,0x1000040001000080000c0000000000,2988⟩,
  ⟨[20,20,14],0x7,0x0,3104⟩,
  ⟨[21,20,14],0x6,0x0,3104⟩,
  ⟨[22,20,14],0x6,0x0,3104⟩,
  ⟨[23,20,14],0x6,0x0,3104⟩,
  ⟨[21,14],0x145010700c9008b004d000f,0x30001000030000c0005000140,2988⟩,
  ⟨[21,21,14],0x6,0x0,3109⟩,
  ⟨[22,21,14],0x6,0x0,3109⟩,
  ⟨[23,21,14],0x6,0x0,3109⟩,
  ⟨[22,14],0x144010600c8008a004c000e,0x4000100004000200000000000,2988⟩,
  ⟨[22,22,14],0x6,0x0,3113⟩,
  ⟨[23,14],0xb,0x0,2988⟩,
  ⟨[24,14],0xb,0x0,2988⟩,
  ⟨[25,14],0xb,0x0,2988⟩,
  ⟨[26,14],0xa,0x0,2988⟩,
  ⟨[27,14],0xa,0x0,2988⟩]
def gateData195 : Array RowGate := #[
  ⟨[28,14],0xa,0x0,2988⟩,
  ⟨[29,14],0x9,0x0,2988⟩,
  ⟨[30,14],0x9,0x0,2988⟩,
  ⟨[15],0x14c31385000000000000000000000000000000000000134212c412861248000000000000000000000000000012011143110510c71089104b0000000000000000000000000fc20f040ec60e880e4a0e0c0dce00000000000000000d810d430d060cc80c890c4b0c0d0b8f0b11000000000ac10a830a450a0809cb098d09100851075406d605d805810543050604c9048b044e039102d3025501d70119005b001b,0x9c0026c109a09d28074904270209b0c268474801d1c007709d18074501d10074301d08174109d00073f01cf8073d01cf0073b05ce8073909ce0373701cd807350020800820014c073401ccc0732001c4007100094003b01cc4e03b01cc1072f01cb8072d01cb0072b00070001c01ca8f02101ca4f72840084072745c9927254c084000a48068000b3802947245dc8c072201c84072001c7c000500014071e1dc75000501c71071b49c6800004c014000038000000025c657000000004718600000,0⟩,
  ⟨[15,15],0x7c3074500000000000000000000000000000701068305c604c8038b030e000000000000000002c102840246020801cb014d010f00910013,0xc00038000c080ac000a000ac100a000ac27541402c000a040ac37531c02c000a0c0ac475225d44a02c01d40d0040000c074f01d38074d00000074c0dd2c000000010b000000005,3123⟩,
  ⟨[15,15,15],0x142010400c60089000c,0x75701d5807550000c0000000004,3124⟩,
  ⟨[15,15,15,15],0x5,0x40,3125⟩,
  ⟨[16,15,15,15],0x5,0x80,3125⟩,
  ⟨[17,15,15,15],0x5,0x80,3125⟩,
  ⟨[18,15,15,15],0x5,0x80,3125⟩,
  ⟨[19,15,15,15],0x4,0x40,3125⟩,
  ⟨[16,15,15],0x10400c60088000b,0x1d640758000200000000007,3124⟩,
  ⟨[16,16,15,15],0x5,0x80,3131⟩,
  ⟨[17,16,15,15],0x5,0x80,3131⟩,
  ⟨[18,16,15,15],0x4,0x40,3131⟩,
  ⟨[19,16,15,15],0x4,0x40,3131⟩]
def gateData196 : Array RowGate := #[
  ⟨[17,15,15],0xc100850047000a,0x75b01d680005000000,3124⟩,
  ⟨[17,17,15,15],0x4,0x80,3136⟩,
  ⟨[18,17,15,15],0x4,0x80,3136⟩,
  ⟨[19,17,15,15],0x4,0x80,3136⟩,
  ⟨[18,15,15],0xc100850047000a,0x75d01d700008000140,3124⟩,
  ⟨[18,18,15,15],0x4,0x80,3140⟩,
  ⟨[19,15,15],0x8,0x0,3124⟩,
  ⟨[20,15,15],0x8,0x0,3124⟩,
  ⟨[21,15,15],0x7,0x0,3124⟩,
  ⟨[22,15,15],0x7,0x0,3124⟩,
  ⟨[23,15,15],0x7,0x0,3124⟩,
  ⟨[24,15,15],0x7,0x0,3124⟩,
  ⟨[16,15],0x782070400000000000000000000000000000000064305850488034a02cd0000000000000000000002830245020801ca014d010f00900013,0x1500038101500038300b00028109d0802c000a0dd9c400b00028576619d94700c0002c200a1c0ac87642407007633000c076201d84076000000075f21d780000000108000000009,3123⟩,
  ⟨[16,16,15],0xc400860048000b,0x76901da00003000140,3148⟩,
  ⟨[16,16,16,15],0x5,0x80,3149⟩,
  ⟨[17,16,16,15],0x4,0x40,3149⟩]
def gateData197 : Array RowGate := #[
  ⟨[18,16,16,15],0x4,0x40,3149⟩,
  ⟨[19,16,16,15],0x4,0x40,3149⟩,
  ⟨[17,16,15],0x10300c50087000a,0x1dac076a000200000000008,3148⟩,
  ⟨[17,17,16,15],0x4,0x40,3154⟩,
  ⟨[18,17,16,15],0x4,0x80,3154⟩,
  ⟨[18,16,15],0xc3008500470009,0x8001db00003000140,3148⟩,
  ⟨[18,18,16,15],0x4,0x40,3157⟩,
  ⟨[19,16,15],0x8,0x0,3148⟩,
  ⟨[20,16,15],0x7,0x0,3148⟩,
  ⟨[21,16,15],0x7,0x0,3148⟩,
  ⟨[22,16,15],0x7,0x0,3148⟩,
  ⟨[23,16,15],0x7,0x0,3148⟩,
  ⟨[24,16,15],0x6,0x0,3148⟩,
  ⟨[17,15],0x68100000000000000000000000000000000060205440447030a024d00000000000000000000020301c501870149010c00ce00900011,0x5c000b01de0100c0002c17770c030000b0c0b4577618030000b140b4677521dd0902101dccb7723000c077101dc0076f01db8076d0000c0000000005,3123⟩,
  ⟨[17,17,15],0xc3008500470009,0x77a01de40008000000,3165⟩,
  ⟨[17,17,17,15],0x4,0x40,3166⟩]
def gateData198 : Array RowGate := #[
  ⟨[18,17,17,15],0x4,0x40,3166⟩,
  ⟨[18,17,15],0x10100c40087000a,0x278077b0000c0000000008,3165⟩,
  ⟨[18,18,17,15],0x4,0x80,3169⟩,
  ⟨[19,17,15],0x7,0x0,3165⟩,
  ⟨[20,17,15],0x7,0x0,3165⟩,
  ⟨[21,17,15],0x7,0x0,3165⟩,
  ⟨[22,17,15],0x7,0x0,3165⟩,
  ⟨[23,17,15],0x6,0x0,3165⟩,
  ⟨[24,17,15],0x6,0x0,3165⟩,
  ⟨[18,15],0x1830145010700c9008b004d000f,0x100004000100004000100000000000,3123⟩,
  ⟨[18,18,15],0x7,0x0,3177⟩,
  ⟨[19,18,15],0x7,0x0,3177⟩,
  ⟨[20,18,15],0x7,0x0,3177⟩,
  ⟨[21,18,15],0x7,0x0,3177⟩,
  ⟨[22,18,15],0x6,0x0,3177⟩,
  ⟨[23,18,15],0x6,0x0,3177⟩]
def gateData199 : Array RowGate := #[
  ⟨[19,15],0x1830145010700c9008b004d000f,0xc0003000100004000100004000000,3123⟩,
  ⟨[19,19,15],0x7,0x0,3184⟩,
  ⟨[20,19,15],0x7,0x0,3184⟩,
  ⟨[21,19,15],0x6,0x0,3184⟩,
  ⟨[22,19,15],0x6,0x0,3184⟩,
  ⟨[23,19,15],0x6,0x0,3184⟩,
  ⟨[20,15],0x145010700c9008b004d000f,0x77e01df4077c000100004000000,3123⟩,
  ⟨[20,20,15],0x6,0x0,3190⟩,
  ⟨[21,20,15],0x6,0x0,3190⟩,
  ⟨[22,20,15],0x6,0x0,3190⟩,
  ⟨[23,20,15],0x6,0x0,3190⟩,
  ⟨[21,15],0x144010600c8008a004c000e,0x3000100004000100004000000,3123⟩,
  ⟨[21,21,15],0x6,0x0,3195⟩,
  ⟨[22,21,15],0x6,0x0,3195⟩,
  ⟨[22,15],0x10500c70089004b000d,0x100004000100000000000,3123⟩,
  ⟨[22,22,15],0x5,0x0,3198⟩]
def gateData200 : Array RowGate := #[
  ⟨[23,15],0xb,0x0,3123⟩,
  ⟨[24,15],0xb,0x0,3123⟩,
  ⟨[25,15],0xa,0x0,3123⟩,
  ⟨[26,15],0xa,0x0,3123⟩,
  ⟨[27,15],0xa,0x0,3123⟩,
  ⟨[28,15],0x9,0x0,3123⟩,
  ⟨[29,15],0x9,0x0,3123⟩,
  ⟨[16],0x1244000000000000000000000000000000000000000011c310c510870000000000000000000000000000000010420fc40f860f480f0a00000000000000000000000000000e430e050dc70d890d4b0d0c000000000000000000000cc20c850c470c080bca0b8c0b4d0b0f0000000000000ac20a840a470a0a09cc098e08d0081207150617000005c205850548050a04cd0450039202d40256019800da001c,0x1eac07aa05ea427a80c20c009f081c800a00420c209f11e9c07a60012c004609e9407a401e8c07a201e8417a009e7c079e01e74079c001d8005f01e6c079a01e640070001c0004800120079801e5c079601e54079400084001a01e4ce7923c068079141e41101a01e3d278e4de35402501e31200b4de2d678a01e24078801e1c000500014078630014078529e11100501e0cc7824c014000048014000035e0550000000097805c000000011dfd8,0⟩,
  ⟨[16,16],0x6020544044602c9024c00000000000000000000020201c401870149010b00ce00500013,0xa00274100b0002827b80c02c002d05edc47b614030000b040b427b519ed077b32007007b22c01007b101ec007af01eb807ad00000000435eb00,3207⟩,
  ⟨[16,16,16],0xc100850047000a,0x7ba01ee40003000140,3208⟩,
  ⟨[16,16,16,16],0x4,0x80,3209⟩,
  ⟨[17,16,16,16],0x4,0x80,3209⟩,
  ⟨[18,16,16,16],0x4,0x80,3209⟩,
  ⟨[17,16,16],0xc100850047000a,0x7bc01eec0003000140,3208⟩,
  ⟨[17,17,16,16],0x4,0x80,3213⟩,
  ⟨[18,17,16,16],0x4,0x80,3213⟩]
def gateData201 : Array RowGate := #[
  ⟨[18,16,16],0xc100840047000a,0x9e01ef807bd000140,3208⟩,
  ⟨[18,18,16,16],0x4,0x80,3216⟩,
  ⟨[19,16,16],0x7,0x0,3208⟩,
  ⟨[20,16,16],0x7,0x0,3208⟩,
  ⟨[21,16,16],0x7,0x0,3208⟩,
  ⟨[22,16,16],0x7,0x0,3208⟩,
  ⟨[23,16,16],0x6,0x0,3208⟩,
  ⟨[24,16,16],0x6,0x0,3208⟩,
  ⟨[17,16],0x5820485034802cb0000000000000000000002820244020601c8018b010d00900012,0x2c000c0002c27c80df1c400c0002c402d15f1867c51c08407c42800c07c301f0807c101f00000001efc400300010f00000000a,3207⟩,
  ⟨[17,17,16],0xc100840047000a,0x7cb01f2807c9000140,3224⟩,
  ⟨[17,17,17,16],0x4,0x80,3225⟩,
  ⟨[18,17,17,16],0x4,0x80,3225⟩,
  ⟨[18,17,16],0x7,0x0,3224⟩,
  ⟨[19,17,16],0x7,0x0,3224⟩,
  ⟨[20,17,16],0x7,0x0,3224⟩,
  ⟨[21,17,16],0x7,0x0,3224⟩]
def gateData202 : Array RowGate := #[
  ⟨[22,17,16],0x6,0x0,3224⟩,
  ⟨[23,17,16],0x6,0x0,3224⟩,
  ⟨[18,16],0x1830145010700c9008b004d000f,0x1f4007cf01f3807cd01f300004000000,3207⟩,
  ⟨[18,18,16],0x7,0x0,3234⟩,
  ⟨[19,18,16],0x7,0x0,3234⟩,
  ⟨[20,18,16],0x7,0x0,3234⟩,
  ⟨[21,18,16],0x6,0x0,3234⟩,
  ⟨[22,18,16],0x6,0x0,3234⟩,
  ⟨[23,18,16],0x6,0x0,3234⟩,
  ⟨[19,16],0x1c301850147010900cb008d000f,0x7d501f5007d301f4807d1000200000000009,3207⟩,
  ⟨[19,19,16],0x7,0x0,3241⟩,
  ⟨[20,19,16],0x6,0x0,3241⟩,
  ⟨[21,19,16],0x6,0x0,3241⟩,
  ⟨[22,19,16],0x6,0x0,3241⟩,
  ⟨[23,19,16],0x6,0x0,3241⟩,
  ⟨[20,16],0x144010600c8008a004c000e,0x7d901f6007d701f580004000000,3207⟩]
def gateData203 : Array RowGate := #[
  ⟨[20,20,16],0x6,0x0,3247⟩,
  ⟨[21,20,16],0x6,0x0,3247⟩,
  ⟨[22,20,16],0x6,0x0,3247⟩,
  ⟨[21,16],0x144010600c8008a004c000e,0x7dd01f7007db01f680008000000,3207⟩,
  ⟨[21,21,16],0x6,0x0,3251⟩,
  ⟨[22,21,16],0x5,0x0,3251⟩,
  ⟨[22,16],0x10500c70089004b000d,0xc07df01f780004000000,3207⟩,
  ⟨[22,22,16],0x5,0x0,3254⟩,
  ⟨[23,16],0xb,0x0,3207⟩,
  ⟨[24,16],0xa,0x0,3207⟩,
  ⟨[25,16],0xa,0x0,3207⟩,
  ⟨[26,16],0xa,0x0,3207⟩,
  ⟨[27,16],0x9,0x0,3207⟩,
  ⟨[28,16],0x9,0x0,3207⟩,
  ⟨[29,16],0x9,0x0,3207⟩,
  ⟨[17],0x114410060000000000000000000000000000000000000f830ec50e870e4900000000000000000000000000000e010d840d460d080cca0c8b000000000000000000000c410b830b450b070ac90a8b0a4c0a0e00000000000009c109830945090808cb088d07cf071106530515000004c204850447040903cc034f02d102530195011700990019,0x28800a10421420840e00c00a2082843085102105061001582069001842056120080801020000039000e027ff01ff807fd01ff007fb01fe807f905fe027f701fd80081001fc007f001e0005301fd407f401fcc07f200068002501fc4d7f03809407ef3dfb9002501fb517ec480ec07eb45fa927e94dfa147e701f9807e501f9000050001407e32401407e23c01407e14401407e038001400500001000000000c000000008,0⟩]
def gateData204 : Array RowGate := #[
  ⟨[17,17],0x44103c40287020a00000000000000000000000001c301850148010a00cd008f0011,0xb0010c080d0c030000b0c0b4480c1602c601c020289809020200807020180805020100000000003,3263⟩,
  ⟨[17,17,17],0x8400460009,0x203c080e000140,3264⟩,
  ⟨[17,17,17,17],0x4,0x80,3265⟩,
  ⟨[18,17,17],0x7,0x0,3264⟩,
  ⟨[19,17,17],0x7,0x0,3264⟩,
  ⟨[20,17,17],0x7,0x0,3264⟩,
  ⟨[21,17,17],0x6,0x0,3264⟩,
  ⟨[22,17,17],0x6,0x0,3264⟩,
  ⟨[23,17,17],0x6,0x0,3264⟩,
  ⟨[18,17],0x1830145010700c9008b004d000f,0x20500813020480811020400003000000,3263⟩,
  ⟨[18,18,17],0x7,0x0,3273⟩,
  ⟨[19,18,17],0x7,0x0,3273⟩,
  ⟨[20,18,17],0x6,0x0,3273⟩,
  ⟨[21,18,17],0x6,0x0,3273⟩,
  ⟨[22,18,17],0x6,0x0,3273⟩,
  ⟨[23,18,17],0x6,0x0,3273⟩]
def gateData205 : Array RowGate := #[
  ⟨[19,17],0x144010600c8008a004c000e,0x8180205c0816020540003000000,3263⟩,
  ⟨[19,19,17],0x6,0x0,3280⟩,
  ⟨[20,19,17],0x6,0x0,3280⟩,
  ⟨[21,19,17],0x6,0x0,3280⟩,
  ⟨[22,19,17],0x6,0x0,3280⟩,
  ⟨[20,17],0x144010600c8008a004c000e,0x81c0206c081a020640003000000,3263⟩,
  ⟨[20,20,17],0x6,0x0,3285⟩,
  ⟨[21,20,17],0x6,0x0,3285⟩,
  ⟨[22,20,17],0x5,0x0,3285⟩,
  ⟨[21,17],0x10500c70089004b000d,0x207c081e020740003000000,3263⟩,
  ⟨[21,21,17],0x5,0x0,3289⟩,
  ⟨[22,21,17],0x5,0x0,3289⟩,
  ⟨[22,17],0xb,0x0,3263⟩,
  ⟨[23,17],0xa,0x0,3263⟩,
  ⟨[24,17],0xa,0x0,3263⟩,
  ⟨[25,17],0xa,0x0,3263⟩]
def gateData206 : Array RowGate := #[
  ⟨[26,17],0x9,0x0,3263⟩,
  ⟨[27,17],0x9,0x0,3263⟩,
  ⟨[28,17],0x9,0x0,3263⟩,
  ⟨[29,17],0x9,0x0,3263⟩,
  ⟨[18],0xf0200000000000000000000000000000000000000000e820d860c48000000000000000000000000000000000c020b840b470b090aca0000000000000000000000000a810a0409c60988094a090b08cd000000000000000008820844080707c9078c074d06cf065105140000000004c404860448040b03cd031002920213015500970018,0x838020dc10860019c10a30021810670c19858360028c10860c19c50661c1140052001142835020d00833020c8001f000641081020c40082001cc00730017c005f020c0082f020b80025000ec082d380ec082c40120082b420a918294a0a1382702098002a0209400050000008241608cf00502088e00502084f0000208010004c014000138000f00000000b,0⟩,
  ⟨[18,18],0x1840146010800ca008c000f,0x20f0083b020e808390000c0000000005,3300⟩,
  ⟨[18,18,18],0x7,0x140,3301⟩,
  ⟨[19,18,18],0x6,0x0,3301⟩,
  ⟨[20,18,18],0x6,0x0,3301⟩,
  ⟨[21,18,18],0x6,0x0,3301⟩,
  ⟨[22,18,18],0x6,0x0,3301⟩,
  ⟨[19,18],0x1830145010700c9008c000f,0x21040840020fc083e020f40000000007,3300⟩,
  ⟨[19,19,18],0x6,0x0,3307⟩,
  ⟨[20,19,18],0x6,0x140,3307⟩,
  ⟨[21,19,18],0x6,0x140,3307⟩,
  ⟨[22,19,18],0x5,0x0,3307⟩]
def gateData207 : Array RowGate := #[
  ⟨[20,18],0x1830145010700c9008b000d,0x211408440210c08420000c0000000009,3300⟩,
  ⟨[20,20,18],0x6,0x0,3312⟩,
  ⟨[21,20,18],0x5,0x0,3312⟩,
  ⟨[22,20,18],0x5,0x0,3312⟩,
  ⟨[21,18],0x141010600c8008a000d,0x211c084600020000000000b,3300⟩,
  ⟨[21,21,18],0x5,0x140,3316⟩,
  ⟨[22,18],0xa,0x0,3300⟩,
  ⟨[23,18],0xa,0x0,3300⟩,
  ⟨[24,18],0xa,0x0,3300⟩,
  ⟨[25,18],0x9,0x0,3300⟩,
  ⟨[26,18],0x9,0x0,3300⟩,
  ⟨[27,18],0x9,0x0,3300⟩,
  ⟨[28,18],0x9,0x0,3300⟩,
  ⟨[19],0xec10e430d070000000000000000000000000000000000000c830c050b080a0900000000000000000000000000000983090508c70889084a080c000000000000000007c207840746070806ca068c060e05900492000000000443040503c7038b034d02cf025101d3015400960017,0x720029000720616c00a4081c830a01420c605d0012c105d0012c306000174204b14118705600180205d1012c70340007c20340007c4073001cc0076021680859021600857021580855000ec004802150d0480214cf06f02148f85142141184f02138084d02130000500014084b28014084a3801408493c014084830014000144001200500000e,0⟩,
  ⟨[19,19],0x144010600c8008b000e,0x85f02178085d021700000000006,3325⟩,
  ⟨[19,19,19],0x6,0x140,3326⟩]
def gateData208 : Array RowGate := #[
  ⟨[20,19,19],0x6,0x140,3326⟩,
  ⟨[21,19,19],0x5,0x140,3326⟩,
  ⟨[22,19,19],0x5,0x140,3326⟩,
  ⟨[20,19],0x184014600c8008a000d,0x21880861000100860100100000000008,3325⟩,
  ⟨[20,20,19],0x5,0x0,3331⟩,
  ⟨[21,20,19],0x5,0x140,3331⟩,
  ⟨[21,19],0x10400c60088004a000c,0x219408640218c0004000000,3325⟩,
  ⟨[21,21,19],0x5,0x0,3334⟩,
  ⟨[22,19],0xa,0x0,3325⟩,
  ⟨[23,19],0xa,0x0,3325⟩,
  ⟨[24,19],0x9,0x0,3325⟩,
  ⟨[25,19],0x9,0x0,3325⟩,
  ⟨[26,19],0x9,0x0,3325⟩,
  ⟨[27,19],0x9,0x0,3325⟩,
  ⟨[28,19],0x8,0x0,3325⟩,
  ⟨[20],0xcc4000000000000000000000000000000000000000000000c060b4700000000000000000000000000000b010a830a0509480849080b000000000000000007c107830745070706c9068b060d058f0491000000000442040403c6038a034b02ce025001d3015300960019,0x850021018760c1a40061081585077001a42061100e00039000e01039000e0303e000e4203814114003e040e440381e1d40059001640099021d00873021c8006f021c4c06f021c0e078021bce86e3e1b50003021b0086b021a800050000008690801408682801408674000008662401400014c0014005000011,0⟩]
def gateData209 : Array RowGate := #[
  ⟨[20,20],0x10100c60088004a000d,0x100879021e00877000140,3343⟩,
  ⟨[20,20,20],0x5,0x140,3344⟩,
  ⟨[21,20,20],0x5,0x140,3344⟩,
  ⟨[21,20],0x10100c50087004a000d,0x10087c021ec087a000140,3343⟩,
  ⟨[21,21,20],0x5,0x140,3347⟩,
  ⟨[22,20],0xa,0x0,3343⟩,
  ⟨[23,20],0x9,0x0,3343⟩,
  ⟨[24,20],0x9,0x0,3343⟩,
  ⟨[25,20],0x9,0x0,3343⟩,
  ⟨[26,20],0x9,0x0,3343⟩,
  ⟨[27,20],0x8,0x0,3343⟩,
  ⟨[28,20],0x8,0x0,3343⟩,
  ⟨[21],0x2820245020701c9018b014d010f00d100930015,0x10002a000a8002a000140005000140005021f40005000013,0⟩,
  ⟨[21,21],0xa,0x0,3356⟩,
  ⟨[22,21],0x9,0x0,3356⟩,
  ⟨[23,21],0x9,0x0,3356⟩]
def gateData210 : Array RowGate := #[
  ⟨[24,21],0x9,0x0,3356⟩,
  ⟨[25,21],0x9,0x0,3356⟩,
  ⟨[26,21],0x8,0x0,3356⟩,
  ⟨[27,21],0x8,0x0,3356⟩,
  ⟨[22],0x244020601c8018a014c010e00d000920014,0x8000a8002a000140005000140005000140000021f83,0⟩,
  ⟨[22,22],0x9,0x0,3364⟩,
  ⟨[23,22],0x9,0x0,3364⟩,
  ⟨[24,22],0x9,0x0,3364⟩,
  ⟨[25,22],0x8,0x0,3364⟩,
  ⟨[26,22],0x8,0x0,3364⟩,
  ⟨[27,22],0x8,0x0,3364⟩,
  ⟨[23],0x2c402860248020a01cc018e011000920014,0x3000a8002a000140005000140000022047000022001005021fd3,0⟩,
  ⟨[23,23],0x9,0x0,3371⟩,
  ⟨[24,23],0x8,0x0,3371⟩,
  ⟨[25,23],0x8,0x0,3371⟩,
  ⟨[26,23],0x8,0x0,3371⟩]
def gateData211 : Array RowGate := #[
  ⟨[27,23],0x8,0x0,3371⟩,
  ⟨[24],0x20501c70189014b010d00cf00910013,0x20002a0221000050001400050220c0005022090,0⟩,
  ⟨[24,24],0x8,0x0,3377⟩,
  ⟨[25,24],0x8,0x0,3377⟩,
  ⟨[26,24],0x8,0x0,3377⟩,
  ⟨[25],0x245020701c9018b014d00cf00910013,0x8000a80888000140005000000887122180000022147,0⟩,
  ⟨[25,25],0x8,0x0,3381⟩,
  ⟨[26,25],0x7,0x0,3381⟩,
  ⟨[26],0x20601c8018a014c010e00900012,0x200003000140005000140000022288000022244,0⟩,
  ⟨[26,26],0x7,0x0,3384⟩,
  ⟨[27],0xf,0x140,0⟩,
  ⟨[28],0xe,0x140,0⟩,
  ⟨[29],0xe,0x140,0⟩,
  ⟨[30],0xe,0x140,0⟩,
  ⟨[31],0xd,0x0,0⟩,
  ⟨[32],0xd,0x0,0⟩]
def gateData212 : Array RowGate := #[
  ⟨[33],0xd,0x0,0⟩,
  ⟨[34],0xc,0x0,0⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120,gateData121,gateData122,gateData123,gateData124,gateData125,gateData126,gateData127,gateData128,gateData129,gateData130,gateData131,gateData132,gateData133,gateData134,gateData135,gateData136,gateData137,gateData138,gateData139,gateData140,gateData141,gateData142,gateData143,gateData144,gateData145,gateData146,gateData147,gateData148,gateData149,gateData150,gateData151,gateData152,gateData153,gateData154,gateData155,gateData156,gateData157,gateData158,gateData159,gateData160,gateData161,gateData162,gateData163,gateData164,gateData165,gateData166,gateData167,gateData168,gateData169,gateData170,gateData171,gateData172,gateData173,gateData174,gateData175,gateData176,gateData177,gateData178,gateData179,gateData180,gateData181,gateData182,gateData183,gateData184,gateData185,gateData186,gateData187,gateData188,gateData189,gateData190,gateData191,gateData192,gateData193,gateData194,gateData195,gateData196,gateData197,gateData198,gateData199,gateData200,gateData201,gateData202,gateData203,gateData204,gateData205,gateData206,gateData207,gateData208,gateData209,gateData210,gateData211,gateData212]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 3394

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock227 : gateBlock 227=true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock412 : gateBlock 412=true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock444 : gateBlock 444=true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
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

private theorem gateBlocks_15_30 (b : ℕ) (low : 15 ≤ b) (high : b < 30) : gateBlock b=true := by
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

private theorem gateBlocks_0_30 (b : ℕ) (low : 0 ≤ b) (high : b < 30) : gateBlock b=true := by
  by_cases bound : b < 15
  · exact gateBlocks_0_15 b low bound
  · exact gateBlocks_15_30 b (by omega) high

private theorem gateBlocks_30_45 (b : ℕ) (low : 30 ≤ b) (high : b < 45) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_45_60 (b : ℕ) (low : 45 ≤ b) (high : b < 60) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_30_60 (b : ℕ) (low : 30 ≤ b) (high : b < 60) : gateBlock b=true := by
  by_cases bound : b < 45
  · exact gateBlocks_30_45 b low bound
  · exact gateBlocks_45_60 b (by omega) high

private theorem gateBlocks_0_60 (b : ℕ) (low : 0 ≤ b) (high : b < 60) : gateBlock b=true := by
  by_cases bound : b < 30
  · exact gateBlocks_0_30 b low bound
  · exact gateBlocks_30_60 b (by omega) high

private theorem gateBlocks_60_75 (b : ℕ) (low : 60 ≤ b) (high : b < 75) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_75_90 (b : ℕ) (low : 75 ≤ b) (high : b < 90) : gateBlock b=true := by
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
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89

private theorem gateBlocks_60_90 (b : ℕ) (low : 60 ≤ b) (high : b < 90) : gateBlock b=true := by
  by_cases bound : b < 75
  · exact gateBlocks_60_75 b low bound
  · exact gateBlocks_75_90 b (by omega) high

private theorem gateBlocks_90_105 (b : ℕ) (low : 90 ≤ b) (high : b < 105) : gateBlock b=true := by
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
  · exact gateBlock99
  · exact gateBlock100
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104

private theorem gateBlocks_105_120 (b : ℕ) (low : 105 ≤ b) (high : b < 120) : gateBlock b=true := by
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
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119

private theorem gateBlocks_90_120 (b : ℕ) (low : 90 ≤ b) (high : b < 120) : gateBlock b=true := by
  by_cases bound : b < 105
  · exact gateBlocks_90_105 b low bound
  · exact gateBlocks_105_120 b (by omega) high

private theorem gateBlocks_60_120 (b : ℕ) (low : 60 ≤ b) (high : b < 120) : gateBlock b=true := by
  by_cases bound : b < 90
  · exact gateBlocks_60_90 b low bound
  · exact gateBlocks_90_120 b (by omega) high

private theorem gateBlocks_0_120 (b : ℕ) (low : 0 ≤ b) (high : b < 120) : gateBlock b=true := by
  by_cases bound : b < 60
  · exact gateBlocks_0_60 b low bound
  · exact gateBlocks_60_120 b (by omega) high

private theorem gateBlocks_120_135 (b : ℕ) (low : 120 ≤ b) (high : b < 135) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock130
  · exact gateBlock131
  · exact gateBlock132
  · exact gateBlock133
  · exact gateBlock134

private theorem gateBlocks_135_150 (b : ℕ) (low : 135 ≤ b) (high : b < 150) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock149

private theorem gateBlocks_120_150 (b : ℕ) (low : 120 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 135
  · exact gateBlocks_120_135 b low bound
  · exact gateBlocks_135_150 b (by omega) high

private theorem gateBlocks_150_165 (b : ℕ) (low : 150 ≤ b) (high : b < 165) : gateBlock b=true := by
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
  · exact gateBlock162
  · exact gateBlock163
  · exact gateBlock164

private theorem gateBlocks_165_180 (b : ℕ) (low : 165 ≤ b) (high : b < 180) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock176
  · exact gateBlock177
  · exact gateBlock178
  · exact gateBlock179

private theorem gateBlocks_150_180 (b : ℕ) (low : 150 ≤ b) (high : b < 180) : gateBlock b=true := by
  by_cases bound : b < 165
  · exact gateBlocks_150_165 b low bound
  · exact gateBlocks_165_180 b (by omega) high

private theorem gateBlocks_120_180 (b : ℕ) (low : 120 ≤ b) (high : b < 180) : gateBlock b=true := by
  by_cases bound : b < 150
  · exact gateBlocks_120_150 b low bound
  · exact gateBlocks_150_180 b (by omega) high

private theorem gateBlocks_180_195 (b : ℕ) (low : 180 ≤ b) (high : b < 195) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock180
  · exact gateBlock181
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

private theorem gateBlocks_195_210 (b : ℕ) (low : 195 ≤ b) (high : b < 210) : gateBlock b=true := by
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
  · exact gateBlock209

private theorem gateBlocks_180_210 (b : ℕ) (low : 180 ≤ b) (high : b < 210) : gateBlock b=true := by
  by_cases bound : b < 195
  · exact gateBlocks_180_195 b low bound
  · exact gateBlocks_195_210 b (by omega) high

private theorem gateBlocks_210_225 (b : ℕ) (low : 210 ≤ b) (high : b < 225) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock222
  · exact gateBlock223
  · exact gateBlock224

private theorem gateBlocks_225_240 (b : ℕ) (low : 225 ≤ b) (high : b < 240) : gateBlock b=true := by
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
  · exact gateBlock237
  · exact gateBlock238
  · exact gateBlock239

private theorem gateBlocks_210_240 (b : ℕ) (low : 210 ≤ b) (high : b < 240) : gateBlock b=true := by
  by_cases bound : b < 225
  · exact gateBlocks_210_225 b low bound
  · exact gateBlocks_225_240 b (by omega) high

private theorem gateBlocks_180_240 (b : ℕ) (low : 180 ≤ b) (high : b < 240) : gateBlock b=true := by
  by_cases bound : b < 210
  · exact gateBlocks_180_210 b low bound
  · exact gateBlocks_210_240 b (by omega) high

private theorem gateBlocks_120_240 (b : ℕ) (low : 120 ≤ b) (high : b < 240) : gateBlock b=true := by
  by_cases bound : b < 180
  · exact gateBlocks_120_180 b low bound
  · exact gateBlocks_180_240 b (by omega) high

private theorem gateBlocks_0_240 (b : ℕ) (low : 0 ≤ b) (high : b < 240) : gateBlock b=true := by
  by_cases bound : b < 120
  · exact gateBlocks_0_120 b low bound
  · exact gateBlocks_120_240 b (by omega) high

private theorem gateBlocks_240_255 (b : ℕ) (low : 240 ≤ b) (high : b < 255) : gateBlock b=true := by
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
  · exact gateBlock250
  · exact gateBlock251
  · exact gateBlock252
  · exact gateBlock253
  · exact gateBlock254

private theorem gateBlocks_255_270 (b : ℕ) (low : 255 ≤ b) (high : b < 270) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock266
  · exact gateBlock267
  · exact gateBlock268
  · exact gateBlock269

private theorem gateBlocks_240_270 (b : ℕ) (low : 240 ≤ b) (high : b < 270) : gateBlock b=true := by
  by_cases bound : b < 255
  · exact gateBlocks_240_255 b low bound
  · exact gateBlocks_255_270 b (by omega) high

private theorem gateBlocks_270_285 (b : ℕ) (low : 270 ≤ b) (high : b < 285) : gateBlock b=true := by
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
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284

private theorem gateBlocks_285_300 (b : ℕ) (low : 285 ≤ b) (high : b < 300) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock298
  · exact gateBlock299

private theorem gateBlocks_270_300 (b : ℕ) (low : 270 ≤ b) (high : b < 300) : gateBlock b=true := by
  by_cases bound : b < 285
  · exact gateBlocks_270_285 b low bound
  · exact gateBlocks_285_300 b (by omega) high

private theorem gateBlocks_240_300 (b : ℕ) (low : 240 ≤ b) (high : b < 300) : gateBlock b=true := by
  by_cases bound : b < 270
  · exact gateBlocks_240_270 b low bound
  · exact gateBlocks_270_300 b (by omega) high

private theorem gateBlocks_300_315 (b : ℕ) (low : 300 ≤ b) (high : b < 315) : gateBlock b=true := by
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
  · exact gateBlock314

private theorem gateBlocks_315_330 (b : ℕ) (low : 315 ≤ b) (high : b < 330) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock329

private theorem gateBlocks_300_330 (b : ℕ) (low : 300 ≤ b) (high : b < 330) : gateBlock b=true := by
  by_cases bound : b < 315
  · exact gateBlocks_300_315 b low bound
  · exact gateBlocks_315_330 b (by omega) high

private theorem gateBlocks_330_345 (b : ℕ) (low : 330 ≤ b) (high : b < 345) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_345_360 (b : ℕ) (low : 345 ≤ b) (high : b < 360) : gateBlock b=true := by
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

private theorem gateBlocks_330_360 (b : ℕ) (low : 330 ≤ b) (high : b < 360) : gateBlock b=true := by
  by_cases bound : b < 345
  · exact gateBlocks_330_345 b low bound
  · exact gateBlocks_345_360 b (by omega) high

private theorem gateBlocks_300_360 (b : ℕ) (low : 300 ≤ b) (high : b < 360) : gateBlock b=true := by
  by_cases bound : b < 330
  · exact gateBlocks_300_330 b low bound
  · exact gateBlocks_330_360 b (by omega) high

private theorem gateBlocks_240_360 (b : ℕ) (low : 240 ≤ b) (high : b < 360) : gateBlock b=true := by
  by_cases bound : b < 300
  · exact gateBlocks_240_300 b low bound
  · exact gateBlocks_300_360 b (by omega) high

private theorem gateBlocks_360_375 (b : ℕ) (low : 360 ≤ b) (high : b < 375) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock360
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

private theorem gateBlocks_375_390 (b : ℕ) (low : 375 ≤ b) (high : b < 390) : gateBlock b=true := by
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
  · exact gateBlock388
  · exact gateBlock389

private theorem gateBlocks_360_390 (b : ℕ) (low : 360 ≤ b) (high : b < 390) : gateBlock b=true := by
  by_cases bound : b < 375
  · exact gateBlocks_360_375 b low bound
  · exact gateBlocks_375_390 b (by omega) high

private theorem gateBlocks_390_405 (b : ℕ) (low : 390 ≤ b) (high : b < 405) : gateBlock b=true := by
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
  · exact gateBlock399
  · exact gateBlock400
  · exact gateBlock401
  · exact gateBlock402
  · exact gateBlock403
  · exact gateBlock404

private theorem gateBlocks_405_420 (b : ℕ) (low : 405 ≤ b) (high : b < 420) : gateBlock b=true := by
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
  · exact gateBlock419

private theorem gateBlocks_390_420 (b : ℕ) (low : 390 ≤ b) (high : b < 420) : gateBlock b=true := by
  by_cases bound : b < 405
  · exact gateBlocks_390_405 b low bound
  · exact gateBlocks_405_420 b (by omega) high

private theorem gateBlocks_360_420 (b : ℕ) (low : 360 ≤ b) (high : b < 420) : gateBlock b=true := by
  by_cases bound : b < 390
  · exact gateBlocks_360_390 b low bound
  · exact gateBlocks_390_420 b (by omega) high

private theorem gateBlocks_420_435 (b : ℕ) (low : 420 ≤ b) (high : b < 435) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock420
  · exact gateBlock421
  · exact gateBlock422
  · exact gateBlock423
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

private theorem gateBlocks_435_450 (b : ℕ) (low : 435 ≤ b) (high : b < 450) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock435
  · exact gateBlock436
  · exact gateBlock437
  · exact gateBlock438
  · exact gateBlock439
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

private theorem gateBlocks_420_450 (b : ℕ) (low : 420 ≤ b) (high : b < 450) : gateBlock b=true := by
  by_cases bound : b < 435
  · exact gateBlocks_420_435 b low bound
  · exact gateBlocks_435_450 b (by omega) high

private theorem gateBlocks_450_465 (b : ℕ) (low : 450 ≤ b) (high : b < 465) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock450
  · exact gateBlock451
  · exact gateBlock452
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
  · exact gateBlock463
  · exact gateBlock464

private theorem gateBlocks_465_481 (b : ℕ) (low : 465 ≤ b) (high : b < 481) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock465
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

private theorem gateBlocks_450_481 (b : ℕ) (low : 450 ≤ b) (high : b < 481) : gateBlock b=true := by
  by_cases bound : b < 465
  · exact gateBlocks_450_465 b low bound
  · exact gateBlocks_465_481 b (by omega) high

private theorem gateBlocks_420_481 (b : ℕ) (low : 420 ≤ b) (high : b < 481) : gateBlock b=true := by
  by_cases bound : b < 450
  · exact gateBlocks_420_450 b low bound
  · exact gateBlocks_450_481 b (by omega) high

private theorem gateBlocks_360_481 (b : ℕ) (low : 360 ≤ b) (high : b < 481) : gateBlock b=true := by
  by_cases bound : b < 420
  · exact gateBlocks_360_420 b low bound
  · exact gateBlocks_420_481 b (by omega) high

private theorem gateBlocks_240_481 (b : ℕ) (low : 240 ≤ b) (high : b < 481) : gateBlock b=true := by
  by_cases bound : b < 360
  · exact gateBlocks_240_360 b low bound
  · exact gateBlocks_360_481 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 481) : gateBlock b=true := by
  by_cases bound : b < 240
  · exact gateBlocks_0_240 b low bound
  · exact gateBlocks_240_481 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 3394 := hi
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible

/-- The two largest columns are omitted. List the rest from smallest to largest.
For a new size x, the smaller of the two omitted sizes cannot exceed (r-x)/2. -/
def enum : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,_,_ => [[]]
  | fuel+1,lo,prev,r =>
    [] :: ((List.range (r/3+1)).filter (fun x =>
      decide (lo ≤ x ∧ (prev=0 ∨ 104 ≤ prev*x) ∧ 104 ≤ x*((r-x)/2)))).flatMap
        (fun x => (enum fuel x x (r-x)).map (x::·))

def allTails := enum (104/2) 2 0 104

def profiles : Set (List ℕ) := {s | s.sum = 104 ∧ (∀ x ∈ s, 2 ≤ x) ∧
  s.Pairwise (·≤·) ∧ s.Pairwise (fun x y => 104 ≤ x*y)}

theorem listed (s : List ℕ) (sum : s.sum=104) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 104 ≤ x*y)) : s∈profiles :=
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
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 104 ≤ prev*x))
    (sort : (s ++ [b,a]).Pairwise (·≤·))
    (large : (s ++ [b,a]).Pairwise (fun x y=> 104 ≤ x*y)) :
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
      have prod : 104 ≤ x*((x+xs.sum+b+a-x)/2) := by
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
    (104-s.sum)^2/(4*104) < width (gateData id).cap 0 0)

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
  if 2 ≤ x ∧ 104 ≤ x*((104-x)/2)
  then (enum (104/2-1) x x (104-x)).map (x::·)
  else []

def startAt (x : ℕ) : ℕ := (#[1,1,1,1,2,11,40,101,260,589,1059,1760,2404,2770,2988,3123,3207,3263,3300,3325,3343,3356,3364,3371,3377,3381,3384,3386,3387,3388,3389,3390,3391,3392,3393][x]?).getD 0

def checkSizes (lo len : ℕ) : Bool :=
  (List.range len).all fun i => cover (firstSizes (lo+i)) (startAt (lo+i))

theorem checkAt (lo len x : ℕ) (good : checkSizes lo len = true)
    (h : lo ≤ x) (k : x < lo+len) : cover (firstSizes x) (startAt x) = true := by
  have ok := List.all_eq_true.mp good (x-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le h] at ok
  exact ok


end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group0 : checkSizes 0 9 = true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group1 : checkSizes 9 1 = true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group2 : checkSizes 10 1 = true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group3 : checkSizes 11 1 = true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group4 : checkSizes 12 6 = true := by decide +kernel

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem group5 : checkSizes 18 17 = true := by decide +kernel

theorem allStarts (x : ℕ) (h : x < 35) : cover (firstSizes x) (startAt x) = true := by
  by_cases b0 : x < 9
  · exact checkAt 0 9 x group0 (by omega) (by omega)
  by_cases b1 : x < 10
  · exact checkAt 9 1 x group1 (by omega) (by omega)
  by_cases b2 : x < 11
  · exact checkAt 10 1 x group2 (by omega) (by omega)
  by_cases b3 : x < 12
  · exact checkAt 11 1 x group3 (by omega) (by omega)
  by_cases b4 : x < 18
  · exact checkAt 12 6 x group4 (by omega) (by omega)
  exact checkAt 18 17 x group5 (by omega) (by omega)


theorem launch (s : List ℕ) (mem : s∈allTails) : ∃id,rootOK s id=true := by
  change s∈enum 52 2 0 104 at mem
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

open ToroidalSide104Strong

set_option maxRecDepth 16000 in
theorem winner (s : List ℕ) (mem : s∈profiles) :
    ∃w,w.Perm s ∧ Wins w [104,0,0,0,0] := by
  obtain ⟨total,two,sort,large⟩ := mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  have rev : s.reverse.sum = 104 := (List.reverse_perm s).sum_eq.trans total
  generalize h : s.reverse = w at rev ⊢
  rcases w with _|⟨a,_|⟨b,t⟩⟩
  · simp at rev
  · have ha : a = 104 := by simpa using rev
    subst a
    exact oneStart
  have split : s = t.reverse ++ [b,a] := by
    simpa using congrArg List.reverse h
  simp only [List.sum_cons] at rev
  have mass : a+b+t.sum=104 := by omega
  have len := mass_length s two
  rw [total,split,List.length_append] at len
  rw [split] at two sort large
  have m := member_enum a b (104/2) t.reverse 2 0 (by omega)
    (fun x hx => ⟨two x (List.mem_append.mpr (Or.inl hx)),Or.inl rfl⟩) sort large
  have size : t.reverse.sum+b+a=104 := by rw [(List.reverse_perm t).sum_eq]; omega
  rw [size] at m
  obtain ⟨id,hid⟩ := launch _ m
  have facts : id < gateCount ∧ (gateData id).order = t.reverse.reverse ∧
      (104-t.reverse.sum)^2/(4*104) < width (gateData id).cap 0 0 := of_decide_eq_true hid
  rw [List.reverse_reverse,(List.reverse_perm t).sum_eq] at facts
  have bal : 4*(b*a) ≤ (104-t.sum)^2 := by
    rw [show 104-t.sum = a+b by omega]
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have cost : b*a/104 ≤ (104-t.sum)^2/(4*104) := by omega
  obtain ⟨inside,rfl,wide⟩ := facts
  apply twoStart a b _ mass
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0
    (lt_of_le_of_lt (bound.trans cost) wide)

end ToroidalSide104Irreducible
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
namespace ToroidalSide104Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 104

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

end ToroidalSide104Strong
end

section
namespace ToroidalSide104Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 104 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [104,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[104,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [104,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide104Strong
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
namespace ToroidalSide104Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide104Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→104 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 104 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [104,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=104)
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
  change c.sum=104 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 104 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=104)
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

end ToroidalSide104Irreducible
end

section
namespace ToroidalSide104Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide104Strong
theorem shape104 (A : K→Finset K) (mass : (∑i,(A i).card)=104)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide104Irreducible
end
end ToroidalR8Vertical104

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalR8Vertical104.ToroidalSide104Irreducible.shape104
