import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 88 by 88 board to meet the bounds for rows of size two to four.
The ordinary orders begin with two columns meeting in at most their mean overlap.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical88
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
namespace ToroidalSide88Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (88*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 88+15 ∧ 3*(3*t+4*q) ≤ 88+8 ∧ 3*p+2*(3*t+4*q) ≤ 88+1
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

end ToroidalSide88Strong
end

section
namespace ToroidalSide88Irreducible
open ToroidalSide88Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  /-- Each nonempty slice starts at a bit offset stored in a 16-bit field. -/
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 73786976294838206464 then 11 else 77

def width (word t q : ℕ) : ℕ :=
  if t < 11 ∧ t+11*q < spanCells word then (word >>> (6*(t+11*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=88-r-2*p-3*t-4*q
  [88-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=88-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 88 ∧ (q=0 ∨ bound < 88*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 88*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 88*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((88*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(88*(e:ℤ)-a*x)+(b:ℤ)*(88*f-a*y)+(c:ℤ)*(88*g-a*p)+(d:ℤ)*(88*k-a*t)+(u:ℤ)*(88*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=88-(a+rest.sum)-2*p-3*t-4*q
  let x:=88-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 88 ∧ (q=0 ∨ bound < 88*u) := of_decide_eq_true ok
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
  have sc : 88*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((88*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 88*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 88*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [88-a,a,0,0,0]) : Wins (a::rest) [88,0,0,0,0] := by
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
  change Wins rest [88-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=88)
    (later : ∀ f : ℕ, f ≤ b*a/88 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [88,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 88-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 88*f ≤ b*a := by
    change score 4 b [88-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((88*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [88-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [88-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [88] [88,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,88,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%11) (l/11))).all (fun p => test p (l%11) (l/11)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 11 ∧ t+11*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+11*q) (List.mem_range.mpr ht.2)
  have rem : (t+11*q)%11=t := by omega
  have div : (t+11*q)/11=q := by omega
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (11*p+((row.coeff >>> (16*(t+11*q)))%65536)))%2048)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (11*p+(((get i).coeff >>> (16*(t+11*q)))%65536)))%2048)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide88Irreducible

end

section
namespace ToroidalSide88Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,0,0),(1,1,1,8),(1,1,1,9),(1,1,1,10),(1,1,1,11),(1,1,1,5),(1,1,1,12),(1,2,2,0),(1,1,1,7),(1,1,1,6),(1,1,1,13),(1,1,1,14),(1,1,1,4),(1,1,1,15),(1,2,1,9),(1,2,1,10),(1,2,1,12),(1,2,1,11),(1,2,1,8),(1,1,1,16),(1,2,0,0),(1,1,2,10),(1,2,1,13),(1,2,1,7),(1,1,1,17),(1,2,3,9),(1,1,2,8),(1,2,2,8),(1,1,2,9),(1,2,1,6),(1,1,2,11),(1,2,1,5),(1,2,2,9),(1,1,2,7),(1,2,3,8),(1,2,1,14),(1,1,1,18),(1,2,3,10),(1,3,2,0),(1,2,2,11),(1,2,2,10),(1,1,2,12),(1,2,3,12),(1,1,1,19),(1,2,2,12),(1,1,5,0),(1,1,1,20),(1,2,3,11),(1,2,2,6),(1,3,2,12),(1,3,2,8),(1,1,2,6),(1,2,1,15),(1,1,2,5),(1,1,2,13),(1,2,2,13),(1,1,1,21),(1,3,2,11),(1,3,2,10),(1,3,2,5),(1,2,2,7),(1,2,1,16),(1,3,2,14),(1,3,2,15),(1,2,1,4),(1,2,2,5),(1,2,3,13),(1,3,2,6),(1,2,3,6),(1,2,5,0),(1,2,2,14),(1,1,2,14),(1,1,1,24),(1,1,1,23),(1,1,6,0),(1,2,3,7),(1,2,3,15),(1,1,1,25),(1,3,2,17),(1,2,3,14),(1,3,2,13),(1,3,2,9),(1,3,3,9),(56,1,252,0),(1,1,1,27),(1,3,2,7),(1,3,3,6),(163,326,542,0),(15,19,48,0),(264,1,704,0),(1,1,1,22),(1,1,0,9),(1,2,1,17),(1,1,1,31),(1,1,0,5),(1,2,3,5),(1,1,0,4),(26,46,88,0),(214,340,768,0),(238,230,710,0),(264,352,704,0),(62,61,181,0),(35,34,106,0),(152,1,644,0),(88,1,440,0),(176,1,792,0),(440,616,1,0),(290,226,768,0),(132,176,1,0),(187,246,557,0),(115,230,414,0),(22500,33750,75,177451),(5625,75,22500,50701),(6600,7050,26625,58501),(198,242,418,0),(2888,76,11552,24169),(3876,3116,14744,31465),(19,30,1,0),(40,62,1,0),(220,286,1,0),(242,308,1,0),(1,2,2,16),(1,2,2,15),(1,1,1,26),(1,3,2,19),(1,3,3,12),(1,3,3,11),(2,3,0,0),(1,2,6,0),(28,34,1,0),(63,120,214,0),(128,115,371,0),(63,88,183,0),(56,1,340,0),(264,352,880,0),(38,1,196,0),(140,192,516,0),(414,696,1405,0),(20,32,1,0),(150,256,525,0),(264,440,1,0),(114,250,421,0),(1,3,3,0),(64,86,201,0),(63,115,200,0),(57,83,169,0),(56,51,163,0),(30,40,1,0),(112,107,331,0),(15,22,45,0),(102,133,236,0),(53,53,182,0),(34,33,120,0),(36,57,129,0),(26,26,108,0),(30,17,110,0),(94,85,283,0),(69,82,209,0),(61,67,182,0),(14,19,1,0),(39,52,144,0),(36,56,98,0),(29,1,95,0),(31,46,93,0),(191,73,786,0),(249,190,938,0),(234,227,929,0),(428,434,1504,0),(207,297,728,0),(192,334,663,0),(224,264,916,0),(94,38,395,0),(157,259,655,0),(308,330,1133,0),(207,354,759,0),(223,332,370,0),(644,805,2168,0),(219,356,774,0),(238,140,965,0),(219,249,782,0),(528,616,1848,0),(629,669,1968,0),(106,186,358,0),(260,228,672,0),(204,254,594,0),(194,274,506,0),(44,1,220,0),(125,206,514,0),(92,180,364,0),(109,125,540,0),(250,366,1125,0),(185,355,740,0),(125,139,478,0),(155,220,620,0),(243,243,845,0),(146,282,657,0),(132,176,572,0),(123,208,510,0),(361,405,1272,0),(88,1,352,0),(162,162,480,0),(311,344,895,0),(183,266,570,0),(232,306,691,0),(86,134,1,0),(290,548,1305,0),(476,497,1925,0),(264,440,1056,0),(158,309,653,0),(708,796,2470,0),(176,1,704,0),(80,96,1,0),(13575,20100,61350,114076),(16875,18750,58125,146251),(336,386,1,0),(381,485,1183,0),(16875,22500,67500,144301),(706,766,2347,0),(176,352,616,0),(7950,14475,33225,67276),(22500,39375,90000,192076),(16875,22500,75,134551),(64,84,1,0),(815,1141,1896,0),(16650,20475,75,131626),(11250,16875,39375,99451),(22500,33750,75,179401),(22125,39075,89025,189151),(3300,75,13425,29251),(248,298,1,0),(880,1232,2112,0),(538,743,1423,0),(753,1004,1279,0),(714,952,1875,0),(109,140,301,0),(23100,32100,75,191101),(48,64,1,0),(645,860,1830,0),(450,675,1171,0),(10275,15975,41100,93601),(106,128,1,0),(12150,20025,75,104326),(22500,22500,67500,195001),(20,35,1,0),(137,157,416,0),(135,181,449,0),(7,1,29,0),(456,1064,2432,3649),(836,1672,4256,6613),(82,123,242,0),(62,126,218,0),(1900,3876,7676,15049),(76,90,221,0),(760,76,3496,6385),(121,159,318,0),(3800,5624,76,28729),(3952,5776,12312,30553),(110,154,275,0),(5776,7220,76,42637),(4788,6612,14136,36937),(2736,3192,8664,21889),(2432,76,7980,20293),(154,220,308,0),(2584,76,9576,20977),(4,6,1,0),(160,207,309,0),(205,287,501,0),(1748,3344,76,13909),(4484,7220,17024,35569),(102,142,186,0),(37,56,93,0),(3952,5776,76,30097),(6916,9728,19532,53353),(2964,3496,9348,23713),(4332,5776,76,32605),(182,248,399,0),(31,43,74,0),(1900,3040,7220,15961),(1824,2508,6840,15049),(228,278,442,0),(7220,10108,76,54949),(16,22,1,0),(1078,1694,77,7393),(770,1386,3542,5699),(539,77,2156,4082),(1232,1078,4774,9087),(40,48,64,0),(52,78,143,0),(74,119,193,0),(23,38,71,0),(2156,3234,77,14785),(2156,3773,8085,15863),(924,1386,3773,7085),(1001,1386,4004,7547),(1078,77,4312,8471),(32,40,1,0),(28,37,74,0),(64,96,144,0),(38,58,96,0),(14,30,34,0),(1155,1463,77,7778),(3773,5929,12397,28183),(26,34,65,0),(20,30,50,0),(17,28,45,0),(8,1,20,0),(1001,1386,77,6931),(40,62,102,0),(64,96,160,0),(32,64,80,0),(1078,1232,4158,8163),(847,1617,3388,6623),(48,64,80,0),(14,17,36,0),(21,26,49,0),(22,33,50,0),(16,32,40,0),(396,66,1584,3367),(28,36,1,0),(141,164,282,0),(147,200,339,0),(6240,11466,23634,44071),(2312,68,11560,17681),(88,132,1,0),(129,157,292,0),(458,596,916,0),(5850,9750,78,39001),(8346,10686,25038,55771),(9438,13806,28002,65131),(4624,4624,18496,34681),(38,62,1,0),(1324,1796,2852,0),(1056,1408,2640,0),(728,850,1,0),(458,688,1,0),(918,1097,1446,0),(240,201,782,0),(160,228,570,0),(183,220,623,0),(174,174,600,0),(359,501,1229,0),(127,153,383,0),(154,184,460,0),(214,283,654,0),(17,30,57,0),(352,484,1,0),(362,392,1,0),(1056,1408,3872,0),(423,382,1644,0),(30,46,1,0),(795,1151,3180,0),(565,584,1856,0),(355,516,1255,0),(290,477,1050,0),(616,792,1,0),(1266,1446,4063,0),(931,1232,2752,0),(348,470,1170,0),(241,408,870,0),(704,880,1,0),(982,1280,1568,0),(1692,2274,3470,0),(1351,1820,3242,0),(480,695,1093,0),(548,822,1412,0),(45,62,155,0),(98,147,392,0),(41,41,132,0),(37,65,140,0),(22,22,66,0),(59,77,1,0),(49,69,185,0),(14,21,53,0),(13,24,50,0),(57,64,1,0),(65,91,256,0),(38,57,126,0),(45,75,151,0),(64,77,1,0),(5832,7776,72,69121),(1064,1344,56,15905),(228,301,149,0),(54,63,41,0),(200,279,179,0),(190,274,175,0),(66,114,81,0),(53,89,60,0),(5832,7776,72,69553),(4968,6840,9936,60049),(11088,15120,21096,133921),(61,80,61,0),(114,135,83,0),(43,62,40,0),(47,78,49,0),(5832,7776,72,69985),(4680,6408,9360,56881),(1872,3240,4032,24193),(3024,4752,6192,38017),(2376,72,5256,30241),(472,508,1,0),(486,594,1,0),(1235,1533,3288,0),(1061,1368,3080,0),(276,564,972,0),(192,184,568,0),(460,496,1,0),(238,292,1,0),(709,912,881,0),(323,509,1018,0),(133,246,470,0),(16498,24090,73,175201),(12191,19418,44822,136876),(5621,11169,22119,66796),(581,741,325,0),(690,800,1235,0),(812,1084,1764,0),(415,575,911,0),(42632,58619,73,450046),(3358,5329,13067,39421),(507,638,119,0),(448,584,720,0),(182,248,438,0),(65,107,146,0),(26791,37814,73,286891),(355,378,108,0),(1020,1522,1020,0),(243,307,351,0),(138,191,324,0),(19491,25769,73,209146),(42632,58619,73,456616),(8760,10804,21316,100741),(13456,20184,58,184441),(5104,5220,15428,71341),(928,1016,160,0),(662,760,514,0),(1226,1590,999,0),(1572,2052,2264,0),(582,852,856,0),(1014,1588,1626,0),(14162,17958,73,153301),(42632,53290,73,453331),(7008,73,16863,82126),(16820,23548,58,230551),(1358,1607,1265,0),(645,877,894,0),(15987,21316,73,176296),(42340,60663,19929,464281),(79862,109500,116508,878191),(10208,14268,58,140941),(14210,19836,33988,198361),(962,1082,480,0),(1609,2206,1285,0),(685,1105,723,0),(469,723,498,0),(12337,15111,73,133591),(66795,85848,85629,729271),(82782,115267,84169,904471),(39712,57597,49056,435811),(10092,11774,58,138331),(10092,58,13456,138331),(2037,2253,924,0),(2102,2686,1418,0),(15987,21316,73,178486),(66065,85118,86359,725986),(62634,87235,67379,690946),(16863,28616,31682,199291),(24747,38617,49786,289081),(8584,11136,58,120061),(122,192,1,0),(110,132,1,0),(268,339,443,0),(220,308,770,0),(257,370,925,0),(310,465,1024,0),(66,110,220,0),(3700,6438,26788,41441),(13690,19166,65712,141933),(4070,5920,18204,44549),(108,176,1,0),(122,138,1,0),(192,248,352,0),(324,486,964,0),(16428,21904,74,158509),(12432,18648,53206,130019),(134,160,1,0),(156,204,100,0),(201,256,448,0),(440,616,1100,0),(3996,5624,74,39369),(36,44,1,0),(264,308,1,0),(396,528,396,0),(511,715,919,0),(272,505,620,0),(19314,25160,74,190107),(7844,10952,74,77701),(5476,5476,16428,60089),(251,384,256,0),(243,324,475,0),(390,704,937,0),(535,968,1151,0),(21904,30118,74,220151),(8214,10952,74,80809),(10656,15392,26344,109817),(3034,5476,7696,33153),(9000,14400,60,113401),(3360,3360,10440,42421),(474,680,407,0),(1125,1500,1828,0),(94,161,161,0),(21904,27380,74,218597),(17760,21904,74,174049),(12580,17612,33744,131573),(11544,17168,20868,120177),(3600,5400,60,45361),(6360,9540,18480,81481),(408,540,312,0),(470,839,544,0),(993,1368,1351,0),(398,592,597,0),(17760,20424,74,174049),(19906,29230,34780,208755),(18796,26196,28564,192697),(21830,33744,33004,226367),(12600,18000,60,158761),(10200,15000,24000,130201),(7200,10800,18000,93241),(930,1053,545,0),(534,694,434,0),(874,1282,845,0),(21904,27380,74,220669),(25456,34928,50320,265217),(18500,26344,27232,191661),(17316,26418,25086,180265),(38184,59422,56610,395235),(12600,16200,60,158761),(18000,23400,27000,226801),(230,246,1,0),(603,804,1103,0),(753,1004,1435,0),(314,471,925,0),(320,545,1024,0),(495,924,1749,0),(9450,18000,75,93601),(33750,45000,75,300301),(31800,41250,134475,303226),(23625,36450,98100,229126),(28125,45000,112500,284701),(6900,6900,28350,72151),(460,484,1,0),(466,682,1176,0),(880,1056,1056,0),(978,1304,2051,0),(570,843,1356,0),(398,597,900,0),(732,1186,1784,0),(224,452,548,0),(33750,45000,75,306151),(33750,45000,75,302251),(17325,27000,75375,170626),(41100,56025,132225,400726),(26550,41025,92700,272026),(460,512,1,0),(53,59,1,0),(1095,1460,863,0),(264,352,264,0),(1232,1760,2288,0),(744,1027,1647,0),(33750,45000,75,308101),(344,418,1,0),(688,810,644,0),(768,1020,1126,0),(776,911,1282,0),(1683,2028,2870,0),(33750,45000,75,310051),(47100,67125,132075,449476),(761,1025,920,0),(494,652,564,0),(2064,2643,3222,0),(820,1230,1256,0),(1054,1779,1964,0),(19575,23325,75,177451),(33750,39375,75,299326),(41100,50850,104850,384151),(23064,34596,62,263563),(7626,12152,26598,90273),(732,964,812,0),(682,856,795,0),(1635,2208,2204,0),(1480,2220,2105,0),(959,1765,1663,0),(45000,56250,75,415351),(32550,36750,75,286651),(59175,77025,82200,550876),(93450,131700,155700,891151),(89475,136875,148875,863851),(7812,13268,62,92691),(26722,39184,49848,306281),(231,274,315,0),(1967,2450,2045,0),(683,771,769,0),(846,1128,830,0),(2200,3520,2640,0),(1710,3182,2155,0),(1015,2166,1273,0),(22500,28125,75,208651),(39375,45000,75,349051),(38025,46350,73125,352951),(27675,38850,50550,267151),(11842,14632,62,133797),(37448,49910,37324,423957),(43,52,53,0),(37,48,82,0),(220,308,550,0),(152,228,379,0),(6992,8664,76,57001),(5244,7068,17784,45145),(5700,8056,17860,51073),(4332,7220,15884,41497),(78,92,1,0),(128,178,64,0),(79,95,95,0),(168,254,332,0),(186,275,430,0),(3192,3876,76,25993),(7524,10336,19380,64525),(66,78,18,0),(183,217,277,0),(51,74,107,0),(27,42,72,0),(256,421,534,0),(6688,8360,76,55177),(8132,11324,17860,69997),(45,68,76,0),(243,323,408,0),(330,528,594,0),(116,172,204,0),(14592,19000,16264,123121),(8512,11248,18772,74329),(7296,10944,14364,64981),(6144,9216,64,63361),(5120,8192,15360,54337),(173,259,231,0),(91,125,150,0),(139,221,237,0),(11552,14440,76,98953),(12236,15428,13376,102829),(9576,12920,16264,82993),(6840,10336,11552,60649),(1216,3420,3268,12085),(2816,4608,64,29953),(7808,11712,14400,81025),(48,56,1,0),(56,61,34,0),(72,88,80,0),(64,96,116,0),(57,80,103,0),(32,42,68,0),(36,60,84,0),(27,54,67,0),(3234,4312,77,24641),(1386,1925,4081,10935),(69,79,29,0),(56,70,77,0),(34,41,78,0),(74,92,148,0),(111,177,245,0),(43,86,100,0),(2310,2464,77,16787),(462,616,77,3543),(1386,1925,3542,10935),(3619,5005,10395,29569),(2233,3542,6160,18943),(2156,3388,5236,18173),(1188,1980,4356,11419),(40,45,40,0),(45,57,52,0),(43,52,79,0),(55,66,89,0),(136,192,244,0),(2695,3003,77,19867),(2695,3157,5775,20483),(4235,5621,8393,33419),(1617,2849,4004,14015),(264,396,66,2443),(990,1518,3432,9439),(1188,1980,3168,11419),(385,550,55,4181),(56,48,1,0),(48,56,48,0),(95,115,102,0),(80,108,96,0),(96,120,144,0),(110,139,173,0),(114,188,196,0),(3003,3234,77,21946),(3311,4004,6699,25796),(5390,6468,6468,40657),(1925,3003,3773,16094),(3234,4312,5390,25411),(847,1694,2079,7470),(2772,3960,66,25543),(2376,3168,66,21253),(2574,3630,4620,23629),(1100,1650,55,11991),(418,474,836,0),(5928,8658,78,42901),(12168,15210,78,82291),(14742,19344,31590,103741),(6084,9126,18252,46021),(12636,22464,30888,98281),(5576,10200,21760,48961),(288,345,532,0),(252,400,420,0),(478,717,852,0),(191,355,355,0),(18252,21294,78,122851),(10608,13962,11544,73711),(24180,34242,47814,177061),(22,32,1,0),(45,72,29,0),(758,958,1,0),(712,993,75,0),(395,687,135,0),(577,1321,222,0),(182,218,1,0),(14,18,1,0),(46,69,15,0),(105,167,25,0),(179,286,141,0),(410,743,238,0),(831,1963,519,0),(77,231,88,0),(968,1232,1,0),(535,749,688,0),(872,1418,1284,0),(3328,7755,1934,0),(943,2205,297,0),(880,1033,1665,0),(305,366,588,0),(1132,1514,448,0),(2099,2895,1022,0),(2844,4828,1913,0),(1312,3260,1022,0),(1950,4742,1601,0),(40754,61486,71,596259),(50410,75615,71,730236),(38127,63545,28613,557635),(97341,180340,97554,1437538),(82147,175228,90170,1223899),(34719,90738,31595,512976),(1,1,1,28),(116,152,21,0),(104,134,126,0),(120,125,40,0),(234,337,43,0),(365,494,163,0),(99,123,64,0),(289,450,197,0),(352,642,193,0),(74,178,52,0),(335,761,232,0),(3024,5184,72,43201),(3240,4536,72,42913),(3240,4320,72,41761),(6768,9936,2448,88705),(6336,10944,5328,85825),(2808,6120,5256,40177),(4176,9864,4392,57889),(4608,13680,4608,63361),(1,2,3,16),(1656,1512,4536,24049),(4536,4752,10728,62785),(1,1,1,38),(1,1,1,37),(1079,1535,1241,0),(2069,2368,788,0),(942,1462,765,0),(984,1324,500,0),(144,236,88,0),(562,1486,309,0),(430,1026,294,0),(22922,38690,73,304411),(23798,35113,73,298936),(12994,15914,73,151111),(27886,43143,28981,350401),(147825,233600,131838,1827556),(38106,93805,38106,499321),(67306,47961,161987,869431),(10366,73,27886,142351),(1,2,3,17),(1840,2201,666,0),(464,522,410,0),(198,326,133,0),(314,428,216,0),(1047,1721,641,0),(344,946,574,0),(276,1012,462,0),(67,435,130,0),(6512,9102,74,75111),(13690,16428,74,148149),(27380,30118,74,283347),(26196,33300,12580,283865),(11322,13838,16946,121731),(6142,9028,6438,69413),(19684,33374,15836,224813),(21016,64158,20498,259001),(33966,81770,40182,407149),(20498,59126,43734,261591),(6900,60,21480,107171),(46,184,46,1065),(2186,2479,1310,0),(3159,3873,1356,0),(1848,2112,1232,0),(2979,4325,1531,0),(569,1013,370,0),(310,784,460,0),(733,3045,1104,0),(342,2007,669,0),(46275,56400,67425,463126),(50625,56250,50625,480676),(156075,203100,127950,1557076),(41100,51375,38775,401701),(58725,92700,69600,620101),(141975,337725,154350,1567801),(94425,208950,100050,1027651),(28875,112500,57750,339301),(28125,75,67500,322726),(25668,35836,62,321595),(22568,36580,36580,292579),(441,1960,10584,11545),(2352,49,10878,43369),(1,1,1,32),(1,1,1,30),(286,352,154,0),(45,57,50,0),(612,868,238,0),(140,186,84,0),(243,383,162,0),(574,1435,788,0),(420,940,538,0),(196,874,308,0),(75,258,102,0),(59,290,105,0),(17784,19912,10792,154129),(14972,16036,12388,126997),(26144,34656,24016,238033),(12084,15428,11780,107845),(7296,12008,5320,68401),(11476,31768,21736,125401),(3344,12616,6308,36709),(1152,1792,64,13441),(1280,1536,64,13633),(12544,18880,11712,142273),(9408,16384,11648,109633),(3200,7040,2816,37825),(14336,39424,13184,170497),(1,3,2,16),(1300,3952,1300,19561),(520,52,2080,8161),(208,2080,988,3793),(280,1000,40,5833),(280,40,2080,6157),(274,319,104,0),(144,168,96,0),(50,93,40,0),(42,98,74,0),(156,572,219,0),(168,560,240,0),(148,444,181,0),(42,210,64,0),(39,176,60,0),(13013,15554,10318,103951),(6468,7315,6468,50667),(9779,13860,7084,80312),(5929,10318,6006,51437),(4774,11627,7700,45893),(5236,21406,10703,54286),(4620,15477,7854,45739),(2695,17787,5929,27413),(3564,4356,66,34519),(396,528,66,3895),(2112,3300,5148,22243),(4554,5874,4422,43825),(4092,5940,5412,40657),(6336,15840,5544,67057),(1452,5874,6600,20054),(1430,5500,1760,19185),(880,55,2970,11705),(880,880,2915,11485),(2255,3135,8195,29910),(165,55,605,2256),(1,3,2,18),(220,792,660,3796),(660,2200,2200,10836),(396,44,2332,6898),(396,396,2288,6766),(132,33,1716,3389),(442,442,294,0),(859,1051,626,0),(238,238,158,0),(219,366,164,0),(1127,2254,1207,0),(264,742,318,0),(201,789,271,0),(78,339,113,0),(29328,35412,19734,207481),(16302,25194,13494,122461),(16458,38376,25584,142741),(6006,18408,10842,53821),(18252,54756,27378,160291),(2028,5226,10452,23871),(6084,30888,13572,57721),(30260,35224,16932,252281),(4352,5576,8976,38081),(19652,30260,23596,173401),(136,1224,4352,5161),(1102,6786,4814,15951),(1,3,3,14),(4032,14688,7584,55721),(2736,48,12768,38191),(912,2736,4368,12991),(6576,14496,35808,95551),(1248,48,6048,18041),(266,950,38,4611),(304,1368,1368,5361),(266,38,2508,4961),(532,1064,4978,9901),(84,28,2408,2391),(372,431,276,0),(424,928,403,0),(131,662,308,0),(69,253,91,0),(203,770,308,0),(55,479,160,0),(50007,56248,39579,312130),(126874,165189,102779,814807),(15089,39895,21488,116605),(37683,194024,71021,310708),(24569,122213,43766,207613),(6083,79,34207,68338),(33600,48720,25060,251371),(102900,176400,98000,796951),(31360,71260,59920,270901),(19320,72100,62440,188425),(19950,91070,45640,190891),(7140,60550,46060,93304),(19703,23729,61,164701),(6222,9028,305,53254),(14335,24827,549,124075),(10492,48739,29341,114742),(9760,38308,29341,107605),(9943,67588,33794,115291),(2623,61,9028,26956),(2236,52,8476,25300),(2236,2236,8320,24832),(4420,3016,25324,52444),(884,6448,6448,14041),(2080,52,8008,23905),(5460,9724,30784,69301),(1462,3268,9718,19387),(6794,25198,24424,94465),(2924,43,20554,41041),(172,2924,1591,3115),(6149,20425,57319,95608),(2537,43,19393,38728),(850,5032,34,15022),(850,34,15946,15922),(34,850,952,928),(96,97,47,0),(122,124,80,0),(134,136,87,0),(60,60,38,0),(73,77,62,0),(89,94,58,0),(154,259,136,0),(51,213,71,0),(48,169,67,0),(14,100,20,0),(78,291,89,0),(5,60,14,0),(16320,17680,12960,88081),(8560,14400,9600,52961),(4000,5920,4000,23521),(8160,20480,10240,54961),(800,4880,2080,6481),(3680,16480,6960,27441),(2240,10000,3680,16801),(880,80,4000,7913),(720,8480,3920,7761),(2088,2592,2232,13249),(5976,8856,7848,39889),(9720,18144,13608,67969),(2016,12672,7200,17985),(2304,16128,8064,21889),(72,72,3528,3521),(3264,4352,1344,23425),(3456,4032,704,23489),(960,1664,960,7361),(1088,3584,2688,9665),(2048,7936,5952,19713),(1472,8320,4160,13697),(1344,6912,3904,12929),(320,4608,1536,3649),(1008,56,3136,9265),(1008,1008,3080,9097),(728,672,3304,6913),(840,3136,3136,8569),(784,3304,3696,8737),(952,56,2968,8769),(504,2352,1792,4961),(392,3024,1624,4481),(504,56,2800,5529),(240,48,1344,2609),(240,480,1344,2609),(528,1440,3696,6113),(48,768,1152,1153),(144,48,864,1657),(528,2784,4800,7177),(240,1040,40,3025),(440,1960,40,5793),(200,960,40,2801),(160,40,2160,2129),(160,160,2120,2089),(240,2080,4280,4041),(120,40,2040,2017),(286,398,374,0),(206,358,177,0),(381,1494,498,0),(138,495,165,0),(134,372,124,0),(173,1293,431,0),(152,1119,373,0),(46251,57186,46251,226234),(44307,168318,59697,257986),(41472,166050,66420,257419),(21465,96876,38313,143452),(39123,137295,54918,242677),(8019,81,28431,56764),(6885,67554,33777,60670),(5751,65286,32643,59536),(49728,64380,62308,274023),(91538,146150,110778,523181),(8436,57128,14578,54958),(21460,121360,60680,160581),(3182,35372,23384,39369),(1332,74,25456,25439),(814,29822,29822,29009),(1,1,0,6),(21976,25661,14539,124755),(26934,40401,17956,160399),(37788,87100,65325,260765),(2747,25460,7236,23451),(12797,62980,31490,100367),(11859,61104,30552,98491),(9246,80065,24120,70820),(7839,79596,26532,71758),(16920,17640,60,103741),(6600,8700,3900,42421),(18900,32100,17100,128101),(1,3,3,8),(15720,67140,44760,126421),(14460,70020,46680,125581),(2640,14040,9360,24781),(1020,60,4260,8436),(4260,47520,23760,43261),(4876,53,20458,40825),(4876,4876,20087,40083),(1219,3551,8957,11516),(12402,41605,59307,112414),(11660,36835,59625,107591),(10918,38637,55226,104994),(4505,53,19345,38606),(2915,13780,18974,28589),(3763,23426,23426,39327),(1325,53,18232,18208),(1794,5520,46,16444),(5060,15824,46,47363),(4738,15180,46,45438),(1472,4876,46,14533),(598,46,5842,5804),(138,1794,1656,1618),(1472,10166,20332,17389),(874,6072,13892,11271),(1150,9522,19044,16745),(1472,46,16468,16437),(1150,17894,17894,16745),(57,77,40,0),(154,407,165,0),(31,214,92,0),(7,68,32,0),(25,178,56,0),(82,7216,3608,3199),(3526,29848,14924,26323),(3034,28864,14432,25831),(17252,20748,23788,78889),(8664,43928,12616,47425),(11400,54416,27208,70225),(4712,27968,18088,35569),(532,76,5776,5749),(836,13832,13832,12997),(304,6004,5776,5701),(11480,14350,9660,54391),(1330,5740,2870,8821),(6860,20020,10080,39901),(910,7910,2940,6091),(1610,13370,5530,11761),(700,7490,2730,6091),(64,1472,2048,1345),(3008,11776,9856,20545),(1408,5056,3840,9409),(2624,11008,9088,19393),(3136,64,9856,19615),(2752,22912,11456,20161),(2368,22144,11072,19777),(1450,1914,58,8179),(10150,15776,12064,58987),(754,58,2494,4885),(1508,3016,4930,9757),(4176,6032,18328,27505),(1334,5974,5626,9919),(638,2262,3712,4873),(1218,5742,5568,9919),(580,2900,3770,5221),(2842,58,9280,18463),(3828,11716,17980,26989),(2494,11890,11890,18793),(2320,11542,11542,18445),(2146,11194,11194,18097),(986,58,8758,8725),(406,5510,5104,4699),(1196,52,8632,8587),(1196,1196,8476,8431),(2080,9308,18616,16537),(1924,8996,17992,16069),(1768,8684,17368,15601),(1612,8372,16744,15133),(260,52,2080,2041),(884,9152,9152,8269),(364,4420,4420,4057),(572,8528,8528,7957),(199,1029,343,0),(184,867,289,0),(169,969,323,0),(154,807,269,0),(143,667,222,0),(9213,52788,23323,43576),(8383,53618,26809,45236),(7553,51958,25979,44406),(2964,78,19968,19931),(2574,25194,25194,22621),(4234,33507,9052,20806),(11607,68182,20148,56576),(10512,57159,19637,53656),(6868,43248,21624,36381),(6188,41888,20944,35701),(2709,63,16128,16086),(2394,18774,17577,16381),(3074,58,16298,16246),(3074,3074,16008,15956),(1392,7134,14268,8701),(5278,17864,35728,30451),(2494,10324,20648,15661),(2784,58,15428,15381),(2494,18154,18154,15661),(2204,15892,15892,14791),(53,222,74,0),(1,32,4,0),(47,210,70,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0xa30e00000000024b34f44000000024c39049400000028c3904945800092cd3d14d55d900a30e41251661a70a30e41251661a71e,0x0,0⟩,
  ⟨[3],0x15,0x10,0⟩,
  ⟨[4],0x418828c390494598,0x24a4939240000100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072206e00688061a059604fc044c038602aa01b800b0,0⟩,
  ⟨[5],0x31470000000000841882800000000c51c92cd00000010620a30f48000214724b3504d500418828c39151660620a30e41255765b,0x248c9091f23a46c8c917228108210420840480d01b2264405a0b4168240480901202404809008c118230460e404809012024048090120240480901202406c8790c18c1f83f07e0e41c84508a114228390720e41182304608c1180901202404809012024048090120240480901202404809012024048090120240480901202404c8590920c1c83f07e0fc1f8390721142284508a1141c839072040080100c8190320090120240481002004004809012024048090120240481002004008009012024048090120240480901202408010020040080090120240480901202404809012024048099052041f83f07e18c0802304608c118230200240801002004008010012024048100200400801002002404809012024080100200400801001202404809012024048100200400801002004004809012024048090120240481002004008010020040080090120240480901202404809012024080100200400801002004004809012024048090120240480901202404c808ff1f8318440881102203902011022044088110080100200400801002004008010020040048100200400801002004008010012024048100200400801002004008010012024048090120400801002004008010020040080090120240480901202408010020040080100200400801002002404809012024048090120240801002004008010020040080100200240480901202404809012024048090200400801002004008010020040080090120240480901202404809012024048098fb1f23dc7a8f200401002004008010020000000100200400801002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5d1d261cd90000000000000000000000001cc31c971c551bfd1b8f000000000000000000001b6e1b371aea1a871a0e197f00000000000000001953191118b9184b17c71722165c000000001646160f15c2155f14e6145713a712d611ef000011c31181112910bb10370f9d0ee20e060d140c0c0bca0b720b040a8009e6093608700789068c05790450,0⟩,
  ⟨[6],0x41880000000000851ca3000000000c620b34f00000010724c3904800031492cd3d14d50041ca34f45355764420b30f45355765b,0x11e23bc768eb1d239c728e31c23783606c0d81b0360180300646e8db1b235c6a8d31a233c668cb19231c628c31800d81b03606c0d81b0180300645f03606c0d81b03606c0600c0180300645e8bb1722dc5a8b31601a0370680d01a0340680dc1b837042084108210420841083701a034068090121880d81b03606c0d80d01a0340680c0120240680d01a0340680d01a0340680d018030064578ad1541bc548a611c2384706e0dc1a0340680d01a03406e0dc1bc52042084108210420841080d01a03406809012024048090121883102101a0340680d01a024048090120240480d01a0340680d01a0340680d01a024048090120240480d01a0340680d01a0340680d01a034064518a113e2744d8981681b82304608c1182304608c048098960d01a0340680d01a0340120241b80901202404809012024048090120340680d01202404809012024048090120240680d01a0340680901202404809012024048090120340680d01a0340680d01202404809012024048090120240680d01a0340680d01a0340680901202404809012024048090120340680d01a0340680d01a0340680d8951262404808e11c2384708e0d00482304608c1182304608c1b8090120401182304608c1182304608c04809012024080090120240480901202404809012024048090120400480901202404809012024048090120240480901a034080090120240480901202404809012024048090120340680d01a0400480901202404809012024048090120240480901a0340680d01a034080090120240480901202404809012024048090120340680d01a0340680d01a0400480901202404809012024048090120240480901a0340680d01a0340680d01a03623c4688a0062202a0540a81502a002002218020040080100200400800000000000000020040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f991f571eff0000000000000000000000001ee91eb21e651df71d73000000000000000000001d521d101cb81c3f1bb01b0b00000000000000001adf1a921a2f19ab19111861179b00000000177a174316e0166715d81533147813a712c000001294124711d9114a10a50fea0f190e320d350c220bf60b9e0b250aa109fc094108700789068c05790450,0⟩,
  ⟨[7],0x21470000000000431882800000000851ca30e0000000c520b34f44000210728c39049400318930e4125166031ca30e41251661a,0x110a20c4087f0fa1ec3c8770ea1cc3800c0180343786d0d61a4338650c61842f85c07c0f81f03e07c0280500a048090120240480280500a0140342d8590ae1542904c0982b0560ad0a01302604d09c0b01602c0580b01601801402c2602c0580b01602c0580600500a01402c2502c0580b01602c0580b00500a0140280500b092118268450861002504b07c1b03606c0d81282504b0780d81b03606c0d81b04a0300600c83a06c0d81b03606c0d81b0180300600c0180340680d01a0360e01602c0580600c0180300600501a0340680d01a0300600c0180300600c0180300280500b06e0d41983105c128590b21642c84f04a0960b040080100200400800941282582a06c0d81b03606c0d81b01a0340600c01a0340680d01a0340680d01a0340600c0180300680d01a0340680d01a0340680d0180300600c0180300680d01a0340680d01a0340680d0180300600c0180300600c01a0340680d01a0340680d01a0340600c0180300600c0180300600c82904e0941182103e0703406e084108210420841083701a03606821042084108210420841b80d01a03404809012024108210420841080d01a0340680d0120240480901a0340680d01a0340680d01a0340680d0120240480901a0340680d01a0340680d01a0340680d018030048090120240680d01a0340680d01a0340680d01a0340600c018030048090120240680d01a0340680d01a0340680d01a0340600c0180300600c0120240480901a0340680d01a0340680d01a0340680d0180300600c0180300600c81902c00c0a8130201502a00200203802004008010020040040000080c00801002004008010020000000000000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d471d101cc30000000000000000000000001cb81c971c551bfd1b8f000000000000000000001b791b421af51a871a03196900000000000000001948191118b9184017b1170c165100000000163b160f15c2155414d01436138612c011e4000011c31181111e109a10000f500e8a0dae0cbc0bb40b930b460ad80a5409ba090a084407680676056e0450,0⟩,
  ⟨[8],0x10c600000000000210724000000004314828c0000000841892ce4000010c624b3904940021482cd3d14d55c21892ce412516619,0x80b01201c02803001ff808014029ff3fd7f8fedfd3f907a0f41e83d00e01c0383506a0d41e80700e01c038087f0fddfb3f57e8fcdf93f17e00f81f03e07c0900300600c048090120240480300600c0180301302604c098130260180300600c01c03bef03afb9f681f03cfb1f585603c0780e81602c0580b01603c014028057d4048090120240480280500a014033e97d0048090120240480900500a0140300600c0300600c024048090120240480280500c0180300600cf9df33e503c0d81b03606c0780f3e403e07c0f81f03e0780f01e7c60580b01602c0580b00c0180140280d7c40580b01602c0580b0160180140280500a0340600c0180300600c0180300600500a0140280500a0340600c0180300600c0180300600500a0140280500a0140280d0180300600c0180300600c0180140280500a0140280500a014033e17c0f7def3dd04c095ee03606c0d81b04004a095edbda03e07c0f81f03e0941282503cf640d81b03606c0d81b0360940600c0180300680d01a0340680d03606c0d80c0180300600c0180340680d01a0340680c0180300600c0180300600c0180140680d01a0340680d0180300600c0180300600c0180300280500a0340680d01a0340680c0180300600c0180300600c0180140280500a0140680d01a0340680d0180300600c0180300600c0180300280500a0140280500af6001bd77acf55ea0010000080100200400801001000001e98020040080100200400000000000f49e88020040080100200400800000000000003d0000000000000000000000000000000000000000003cf00000000000000000000000000000000000000000000000f380000000000000000000000000000000000000000000000000000f340000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b211b001abe00000000000000000000000000001aa81a7c1a2f19cc0000000000000000000019c119a01969191118a3181f0000000000000000180917dd179b173816bf1625157500000000156a1549150714a4142b139112e1121b113f0000112910f2109a10210f920eed0e320d610c7a0b7d0b670b250ac20a4909af08ff0839075d066b05630450,0⟩,
  ⟨[9],0x840000000000010c520000000000210724b00000004314728c3800000841ca30f45300110724c39049458214828d3d14d55d9,0xf31e5bca02204408bc9790f1de33c57880280500a0841082100a0140280700e786f09e0bc077eef81a83506a0cc038080101501a83506a01c040080100200a81502a0540a80801002004008010ef5de029052eeddd0290520a41e83d07a0b00300600eee40981302604c0300600e01c03bb802604c098130260180380700e01c03bb702604c0981302604c0380700e01c0380700eed814bb5768080103b307c0f82a820040081d90120240480901204001402806762048090120240480900500a0180300601803009012024048090120240140300600c0180300c0180140280500a0140280500a0180300600c018030060180300280500a0140280500a0140300600c0180300600c01c03bb075eeb82b01e75a1542a85503e0780f01f03e07c0f81f03e0780f01e7580580b01602c0580b01e00a014028057560580b01602c0580b01603c0140280500a0140600c0180300600c0180300b00500a0140280500a0140600c0180300600c0180300280500a0140280500a014028060180300600c0180300600c00a0140280500a0140280500a018030060180300600c0180300600c00a0140280500a0140280500a0180300600c019d5003752ea1d380b002e981502a0540a8008000000080100200400801001000000003a5004008010020040080100000000000000000000000000040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189318670000000000000000000000000000185c183b180417ac0000000000000000000000001796176a171d16ba164100000000000000001636161515de15911523149f140500000000000013ef13c313761308128411df1124105300001048101c0fcf0f6c0ee80e4e0d9e0cd80bfc0b0a0af40abd0a6509f7096808c308080737065005530440,0⟩,
  ⟨[10],0x430000000000000841800000000010c520a00000000210620a3000000431482cd4120000c620b35049458110724c3d1494598,0x1d202f05e0c9d1ba2742044088117400440881102e05dcfb9e73ae71cdb9a014028070430841080500a01c0380704308610c2180a01c0380700e01c2041739905c0b81703506a0ac040080101502a035010020040080100500a01402802004008010020050140280500a01401002004008014028050337300b00c8821040640c8190580b01602c0320180300772e04c0981302604c0300600e01c03b9602604c0981302604c0300700e01c0380700a015ca81502a0540a81502a01c0380700e01c0380800a0140300600c0180300600c01c0380700e01c03808010021ca393040e49c88550520801039007c0f81f0240400801038f024048090120240480280500c019c7012024048090120240800280600c0180300c018048090120240480901200a0180300600c0180300c0180140280500a0140280500a0180300600c0180300600c0300600500a0140280500a0140280600c0180300600c0180300700e0300600500a0140280500a0140280600c0180300600c0180300700e01c0380371ae30058017160a81502a00200000b8a0540a81502a00200400801712008010020040080100100000000000710e1c01002004008010020040000000000000000386000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001683166200000000000000000000000000000000164c162015de00000000000000000000000015d315b2157b152314b500000000000000000000149f1473143113d9136b12e700000000000012dc12bb1284122c11b3112410740fae000000000f8d0f4b0ef30e7a0deb0d3b0c750b990aa70a9c0a700a2309c0093c089707dc0716063a05480440,0⟩,
  ⟨[11],0x20000000000000431400000000000841880000000010c51c92c000000210724c3910000851ca30f45354010620b390494598,0x1602c3850500bc1782805e0bc17832708e0dc100f022045c080f02204408811700148088110220440b8176fedf9beb7c6f614c0500a0141082100a0140280700e08610c2180a0140380700e01c09c1382704e0280700e01c0380700f05c0b9bd02e05c0b9bc83506a088038080100540a81502a01c04008010021bc01502a0540a81501002004008010021bbb760280500a014028020040080100200500a00cdd5ba0140280500a014010020040080100280500a014dcc0cb726e20f80c8196e00f41e82c0320640cb6f02604c098130260640300600edb80981302604c0981300c0180380700edb5b601302604c098130260640300700e01c0380700a0140281302604c098130260180380700e01c0380700e0140280500c0180300600c0180300700e01c0380700e01c0400800a0140280600c0180300600c0180380700e01c0380700e02004008010dadb5003002da5b436701600400b660540a81500100200400b650040080100200400400000000001b236300400801002004008000000000000000000000001002004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148f0000000000000000000000000000000014841463142c0000000000000000000000000000141613ea13a81350000000000000000000001345132412ed12a0123d11c4000000000000000011ae1182113510d2104e0fb40ef9000000000ee30eac0e5f0df10d6d0cc80c0d0b3c0a5500000a2909e7098f0916087c07cc0706062a05380430,0⟩,
  ⟨[12],0x21000000000000431470000000000841882800000010c620a30f0000441892ce4125000c520b34f453557,0x4d0981342604c0a2d880e01c0380700e01c0500a1b081c0380a01402805ed81af85001c03c07b5e01c03c0780f01e149ae80f01e03c078110221482905201e03c078110220440884608c1182335c0a80ec0400a014d6c210460100280500a014d680d01a0340280500a014028073590340680d01a0140280500a01c038073586ae0680d01a0340280500a0140380700e01c038173561020881135506a0b81102204404c0981302604c1100700e01daa01502a0540a81500e01c03807010d4da901502a0540a81503201c03807010020043516a00540a81502a0540a81900e01c040080100200400600c0180305f0280500a01400e01c04008010020040080140180300600c01c0380700e01c03807010020040080100200500a014d3c0180169cd3405801002d31a582a05402c00801002d28010020040080100100000000000692d20010020040080100100000000000000d1da30020040080100200400000000000000000000000000000000000801002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000122111f5000000000000000000000000000011ea11c911921145000000000000000000000000112f110310c110690ffb00000000000000000ff00fcf0f8d0f350ec70e430d9e000000000d930d670d250cc20c490baf0aff0a39095d0000093c090508ad083407a5070006450574048d0390,0⟩,
  ⟨[13],0xc00000000000021060000000000431472400000000841882cd00004314828c3d14c00841ca30f453557,0x68a185a20320640c81903c0780c81903c0780f02f3430220440b81102205c0b8176840440b81702e05c0e08010005c0b81702e0700e01c0a01402500a01c0382180a01c0380700e0941280700e01c0380780f68209c1382701c0380700f01e03c07b400700e01c00e01c0380780f01e03c0781167ecf81102d06a0d41102d05acf59e054060088040080100540a81502a054040080100200433b0280500a014028020040080100280533a6720500a014028050110080100200500a0140299c3370280500a014028050040080100280500a0140280500700e01c038070340680d01a0100200500a0140280500a01c0399b00166a02c008016680a81500b00200400b330040080100200200000000000cc8010020040080100100000000000000cc5980020040080100200400400000000000000000000019780200400801002004000000000000000000000000000000000000000000000100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106f000000000000000000000000000000001059102d0feb0000000000000000000000000fe00fbf0f880f3b0ed8000000000000000000000ec20e960e540dfc0d830cf4000000000ce90cc80c910c390bcb0b470aa209e709160000090008d408870819079506f006350564047d0380,0⟩,
  ⟨[14],0x4500000000000110620000000004314724b00000210724b3504c00841892ce412516,0xa2130288510a21fc1401c0500a01401c0500a01402805ecb8140280500a01782f05ecb40780f01e03c0780f01e0442900f01e03c088110220e01c00f01e044088110220442084101e03c088110220440881702e0c016b2c05a0b429b2b65414c168080140280a0140280500400a014028053290340680d01a0140280500a0140399401a0340680d01a0140280500a01c0380732764c0680d01a0340680500a0140280700e01c0380700764ac919182704e09c138270140280500e01c0380700e01e03d9100164200c008016400a80580100200401002004008010010000000031f00400801002002000000000000018f31d004008010020040040000000000000000638c6c010020040080100200000000000000000000000000000000000801001002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2d0df600000000000000000000000000000deb0dbf0d7d0d25000000000000000000000d1a0cf90cc20c750c120b990000000000000b830b570b0a0aa70a2e099f08ef081e0000080807dc079a073706be0624057404ae03d202e0,0⟩,
  ⟨[15],0x20000000000000851c000000000210620a0000010c51ca30e4400431482cd3d1516,0x308610640c8190320640f01e0320640c81e03c078178088110220440b8170220440b81702e05d8d01102e05c0b8170380703001102e05c0b8170380700e01c632c60280500840e80500a01cc5c2500a0140380700e0340680d01a0140380700e01c0398b02704e09c1380e01c0380700e01e03d8a82704e09c1380e01c0380700e01e03c0780f628c4d890380700e01c00e01c0380700f01e03c0780f022004150010020a80580100200588b1005400800800000001878020040080100100000000000000c398680200400801001000000000000000018630b0040080100200400400000000000000000000100200200400801002004000000000000000000000000000000000000000000000100100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9c000000000000000000000000000000000c860c4f0c020000000000000000000000000bec0bc00b7e0b260ab80000000000000aad0a8c0a550a08099a0916087c07c1000007b60795075e0706068d05fe0559049e03c202d0,0⟩,
  ⟨[16],0x20000000000000041400000000021061c90000000c51c92cd40000210828c3d14d5,0xc298484d09a1342604d09a1302605102e0700b81c0380700b81c0380700e0280380700e01c0500a01401c0380700e0280500a01782f610c1d833050fc0380700e608c0c0700e01c03c0782704e09c0700e01e03c0780f6040e01c03801c03c0780f01e04408b010700e01c00e01e03c0780f02204408811600bfd7f0410821040780f01e03c0881102204408817002004058010020057eafc054008008000000017d80200400801000000000000005f40080100200400400000000000000005f2be17b8020040080100100000000000000000002f65eabd001002004008010000000000000000000000000000000000040040080100200400000000000000000000000000000000000000000000000000000040000000000000000000000000000000bcb0000000000000000000000000000000000000b9f0b680000000000000000000000000b520b260ae40a970a3400000000000000000a1309dc098f092c08b30824077400000000075e073206da066c05e80543048803b702d0,0⟩,
  ⟨[17],0x10000000000000418800000000418828c38000210724b34f495,0xfe1602c2f30500a01782f0500a01782f05e0c81402805e0bc178320640c83f00f01e03d7900f01e03c078115e21f40780f01e044088115e01042080f01e0440881102205d7784108203c078110220440881702e05d772ed0c0180078110220440881702e05c0b81c00200415001002005762eb016004000000000080100200400000000000001750020040080080000000000000000ba40100200400800800000000000000000017400200400801002000000000000000000000000001173ae60040080100200400000000000000000000000000000000000000000000008010020040000000000000000000000000000000984000000000000000000000000000000000958091608be000000000000000000000892085007f8078a0706066c000000000656062a05dd057a0501047203cd03070220,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0xc51c92cd3d1,0x20040080b002000000005ca008000000000000000200400800000000000000000040080100100000000000000000000020040080100000000000000000000000000040080100200400000000000000000000000000007c0040080100200400000000000000000000000000000003cf0398034b02e8026f01e0013b0080,0⟩,
  ⟨[19],0xc51c92cd3d1,0x20040080b002000000005c8008000000000000000200400800000000000000000040080100100000000000000000002e30040080100000000000000000000000005c4008010020040000000000000000000000000002e10040080100200400000000000000000000000000000003cf0398034b02e8026f01e0013b0080,0⟩,
  ⟨[20],0x51c92cd3d1,0x2e0002000000005be02c000000000000000200400800000000000000005bc0080100200000000000000000002dd0040080100000000000000000000000005b8b6c010020040000000000000000000000000002da5b2008010020040000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[21],0x418828c390,0x80000000005800000000000005b0008000000000000000000400801000000000000000000016b80200400000000000000000000000016b0020040080000000000000000000000000005aa008010020040000000000000000000000000000000346030402ac023e01ba01200070,0⟩,
  ⟨[22],0x14724b34f,0x8000000000000000000400800000000000000000000080100000000000000000000000005a8008010000000000000000000000000000b4c0100200400000000000000000000000000000002bd0270020d019401050060,0⟩,
  ⟨[23],0xd,0x20040000000000000000000000000000000010,0⟩,
  ⟨[24],0xc,0x40000000000000000000000000000000010,0⟩,
  ⟨[25],0xc,0x40000000000000000000000000000000010,0⟩,
  ⟨[26],0xb,0x10,0⟩,
  ⟨[27],0xb,0x10,0⟩,
  ⟨[28],0xb,0x10,0⟩,
  ⟨[29],0xa,0x10,0⟩,
  ⟨[10,9],0x100000000000004314000000000210724b0000000841c92ce40000210624b34f494,0x1401c2f80700e04c0380700e01c0e8050480140280603a0900280500c0180301d0480140280600c018030060240480280500c0180300600c0180301f03c07c0600c00a07c0f80c0180140280503e07c0600c00a0140280500ab481280c0180140280500a014028055a20940600c0180140280500a0140280500a0196800c0180300600500a0140280500a0140280600c0180580159e0040000001602c000000000016700b00400000000000000002cd016008000000000000000000000166000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b89000000000000000000000000000000000b7e0b5d0b260000000000000000000000000b100ae40a970a3409bb000000000000000009a50979092c08c9085007b607060000000006f006c40682061f05a60517047203ac02d0,7⟩,
  ⟨[10,10],0x20c00000000000c520a0000000031882cd4000010c520a30e453,0x5f00e01c0380703a0140281d00a014030065960740280500c018030060240480280500c0180300600c0180f80c018b280f80c0180140281d03e0300600500a01402ac903a0940600c00a0140280500a0156402504a0300600500a0140280500a01402ac758c0300600c0180140280500a0140280500a018030010160040000b0020000000000602c058000000000000000602c05800000000000000000016280b00200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b5099400000000000000000000000000000973093c08e40876000000000000000000000855081307bb074206b306030000000005f805d705a0054804da045603bc03010230,8⟩,
  ⟨[11,8],0x100000000000004318000000000210724c0000000c51c930e40000210724b390494,0x1e02004008014b100a0080140280501200c0b00300700e0b01600600e01c0380758604c0300700e01c0380700eb096081500c01c0380700e01c03808010b00100200480580280500a0901200500a014030060480900280500a0180300600cafd5f01200a0140280600c0180300600caf55e00500a0140280600c0180300600c01803abb00a0140280500a0180300600c0180300600e01c0380b00002c0000000002c058020000000000057402c0100000000000000000ae4058020000000000000000000000570adc0000000000000000000000000000000015b0000000000000000000000000000000000000000015a8000000000000000000000000000000000000000000000056800000000000000000000000000000000000000000000000000000be1000000000000000000000000000000000bd60bb50b730000000000000000000000000b5d0b310ae40a8109fd000000000000000009dc09a5095808f5087107d7072700000000071106e50698063505bc0522047203ac02d0,6⟩,
  ⟨[11,9],0x21000000000000c620a0000000441882cd3c00010c620a34f453,0x20042b30100280502c00c01d5902c00c01c038075620b00300700e01c038075600540300700e01c0380700e020102af048014028240480140280500c0901200500a0140300600cab81202400a0140280600c0180300655a0480f00500a0140300600c0180300600cab00280500a0140280600c0180300600c0180380700202c0000001602c000000000000580b000000000000000015580b0000000000000000000000554aa4008000000000000000000000000000aa00000000000000000000000000000000000000054e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f709cb000000000000000000000000000009aa0968091008a200000000000000000897086b082907d1075806c9062400000000061905f805b6055e04f0046103bc03010230,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0x800000000000841c900000000214828d3c000008520a30e412,0x400a0520181480600e01d5302900c01c0380700e04c0980600e01c0380700e01c1200554a0900280500aa901481e00a0140280600ca8c1482400a0140280600c018032a20480480f00500a0140300600c01803006542a800280500a0140280600c0180300600c0180380100002c058000000014f80b016000000000000014f00b016000000000000000000053aa700080000000000000000000000005360040000000000000000000000000000000014d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000008ea08be0871080e0000000000000000000007f807c1076906fb066c05c700000000000005b1057a052204b40430039602e60220,8⟩,
  ⟨[11,11],0x4000000000000314800000000210724c3800000441c92ce412,0x80520180382900c01c0380702604c0300700e01c0380703a0800e82400a0140e81d03c0140280500c0740e81e00a0140280600c0194c8240240780280500a0180300600c0194c01200a0140280500a0180300600c0180300600202c00800000a5c058010000000000052c02c0580000000000000000a54008010000000000000000000000528a4c008000000000000000000000000000001492910000000000000000000000000000000000000014800000000000000000000000000000000000000000000000085000000000000000000000000000000000082f07f807a000000000000000000000078a075e071106ae062a059000000000000005850559050c04a90430039602e60220,9⟩,
  ⟨[12,8],0x21000000000010c620a0000000841892cd3c00010c624b34f453,0x760380d00e01c0380382b00e0201582b00e0200400851e054038080100200400851c050038080100200400801402946819058064030060580800300600c0194602c0580180300600c01c03a8b05804c0300600c0180380700e01d450130260180300600c01c0380700e01c038055120180300600c0180380700e01c0380700e0200080b002004058020000000000051002c0100200000000000000a1c0580b004000000000000000000050c000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2e0a0200000000000000000000000009f709d60994093c08ce000000000000000008b8088c084a07e7076e06df063a00000000062f060e05cc056904f0046103bc03010230,6⟩,
  ⟨[12,9],0x800000000000841c900000000314828c3800000c520a30e413,0x380701300e0ac03808010a14158070100200400850805003808010020040080140a40c8060580800300600ca0c1602000c0180300600ea081602c00c0180300600e01c03a8102604c0300600c0180380700e01c038050260180300600c0180380700e01c0380700ea0000801016004000000009fc05802000000000000009f80580b000000000000000000027d01602c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090b000000000000000000000000000008f508c9087c08190000000000000000000007f807c1076906fb067705dd00000000000005bc0585052d04bf043b03a102f10220,7⟩,
  ⟨[12,10],0x4314800000000210724c3800000841c92cd412,0x3306601c0403300e0200400802a05403808010020040080520641482000c018148290400180300600c0a41482000c0180300600e01d3e02c02604c0300600c0180380700e01d3d8050260180300600c0180380700e01c03807002004058010000013d00b002000000000009e40580b000000000000000013c00b01600000000000000000000009dc0000100000000000000000000000000013b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007d007af0778072000000000000000000000070a06de0691062e05aa051000000000000004fa04ce0481041e03a50316026601a0,8⟩,
  ⟨[12,11],0x21070000000010c620b3400000431882cd412,0xcc0381900e0200401502a01c040080100201002904001814829040018030060520a41000600c018030074ea0b00982000c0180300600e01c03a7400a04c0300600c0180300700e01c0380700200400800006004008000000000180b002000000000000013980301602c00000000000000000009c805800002000000000000000000000000138a700000000000000000000000000000000000000013780000000000000000000000000000000000000000000000071b06ef06a20000000000000000000006970676063405dc056304d400000000000004c904a80466040e0395030602560190,9⟩,
  ⟨[12,12],0xc50000000000851ca30000000314828c3d1,0xc80701001c03808010020100204dc0a41000600c9b41482000c018030064d80a41602000c0180300600e01d358050260180300600c0180380700e01c0580100200c0080100000135003002004000000000013480301600400000000000000004d002c0000100000000000000000000004ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000645060e00000000000000000000000005f805c105740506048200000000000000000461042a03d2036402e0023b0180,10⟩,
  ⟨[13,7],0x21000000000010c51c90000000841882cd40000210620b34f453,0x8811022044088110100200500a0280280500a0149981680a0140280500e4ca0680500a0140280700e01c0641102b03201c0382b03201c0380700e0ac0a80700e01c038070109901581503201c0380700e020040084c60ac0a81500e01c03807010020040080109893080602801c0380700e01c040080100200400801402c00a6000200400a5f0040000000000097801000000000000000009740100200400000000000000000004b896c010000000000000000000000000000968000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1809ec00000000000000000000000009e109c00989093c08d9000000000000000008c30897085507fd078406f5064500000000062f060305c1056904f0046103bc03010230,5⟩,
  ⟨[13,8],0x10c00000000000851c900000004314828c3c00010c520a30f3d1,0x1401c011022020050300600280500a4b20501680a014028052580340280500a0140280700e0320640c8070560640380700e95c1581900e01c0380700e9581581500e01c0380700e0200425502a0540380700e01c03808010020042544a60180a80700e01c03807010020040080100200080b00200405800000000002520160080000000000000251016008000000000000000000094005802000000000000000000000000093d270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095209310000000000000000000000000000091b08e40897083400000000000000000829080807d10779070b068705e20000000005d705b6057f052704b90435039002eb0230,6⟩,
  ⟨[13,9],0x4000000000004318800000000210620b3800000851c92ce3d1,0x220201800a0149341802d0140280524c0340280500a014028070190320ac0c80700e0ac0c80700e01c0382b03201c0380700e01c0424b02a0540380700e01c038080100212524900c0540380700e01c03808010020040080020040580b00000000248016000000000000012380b0000000000000000000246016000000000000000000000000122a44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008450000000000000000000000000000083a081907d7077f000000000000000000000769073d06fb06a3062a0590000000000000057a054304f60493041a038002db0220,7⟩,
  ⟨[13,10],0x21070000000010c620b34000004418828d3d1,0x2e05a0b81680a0140500a00a0140280500a0320b00c8070660cc0c80700e01c1983303201c0380700e01d2182b02a0640380700e01c038080109080a80602a01c0380700e01c040080100200080b0020000000b0160000000000000c058000000000000000090405800000000000000000000024047e00400000000000000000000000000047c0000000000000000000000000000000000000023d00000000000000000000000000000000000000000000070506d9068c0000000000000000000006810660061e05c6054d04be00000000000004b30487044503ed037f02f0024b0190,8⟩,
  ⟨[13,11],0x10c60000000000841c930000000314728c3d1,0x2e05c0b4050140100280500a0140640c82c03201c038330660640380700e01c1581503201c0380700e01c0423c02a0180380700e01c038070100200400b002000058010000000000b002000000000000011d80301600000000000000000004740040080000000000000000000000004728e00000000000000000000000000000000000023746c000000000000000000000000000000000000000000660063f05fd00000000000000000000000005e705bb056e050b048700000000000000000466042f03e2037402f0024b0190,9⟩,
  ⟨[13,12],0x4400000000004418930000000314724b391,0xb40400a0140280ca3503206403a340580640380700e8cc1981303201c0380700e01d1923102a0180380700e01c038070100211800b0028bc0580100000117001002000000000008b405801000000000000000011600100200000000000000000000008ad150000000000000000000000000000000000004520000000000000000000000000000000000000000005e205b600000000000000000000000005ab057f053d04da04560000000000000000043503fe03b1034e02d5023b0180,10⟩,
  ⟨[13,13],0x20000000000021482c00000010c624b390,0x140291401944e0b00c80700e8991282c03201c0380700e8911180600c01c0380700e01c0380800600c008004440040080000000110803002004000000000000022000600400800000000000000000010fa1e0040000000000000000000000000000000008740000000000000000000000000000000000000005220000000000000000000000000000050c04d5047d0404000000000000000003f903d80396033302ba02200170,11⟩,
  ⟨[14,7],0x10c000000000008418800000008418828c3800010c51ca30e3d1,0x380700e01c0740381d00e01c0390e00e01c0380780f4360380700e01e03c0780f0560881582200e0210d03000e0200400843205403808010020040084300c00a008010020040080100290b830028020040080100200400a0140290b01400e050040080100200400a0140280500a00202c008010040000000000002c010000000000000042a00801000000000000000000010a002004008000000000000000000000000213004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009310910000000000000000000000000000008fa08ce088c08340000000000000000081e07f207b0075806ea066605cc0000000005c105a00569051c04ae042a039002eb0230,5⟩,
  ⟨[14,8],0x8000000000004418800000000314724b3400000841ca30e390,0x380701d212074038072110940380700e01e8401380e01c0380780f01e0ac110070560880380801083c180070100200400841c05403808010020040080108340a007010020040080100200500a41805003808010020040080100280500a014004008020000000000b004000000000000010580b0160080000000000000000414824010020000000000000000000000410000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008660000000000000000000000000000085b082f07ed0795000000000000000000000774073d06f0068d06140585000000000000056f054304f604880404036a02d00220,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,9],0x21470000000010c520a3400000841882cd3d0,0x3a01c81c2980e01c0390302701c0380700f01e088110070100ac038080100210283000e020040080100210201400e020040080100200400a4068080a007010020040080100200500a0148040080b0020000000b0020000000000002c05800000000000000008000580b00000000000000000000003fe0000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070506ce06810000000000000000000006760655061e05c6055804c900000000000004b30487044503ed037402e502400190,7⟩,
  ⟨[14,10],0xc60000000000c51ca34000000318828c390,0x3fc0e8071fd04e0380700e01e7f01100705c0ac038080100b815807010020040083f60540c80701002004008010020fd1f9028050038080100200400801002805001002000fc00b002000000003ee02c00800000000000003ec02c0580000000000000000000fa80200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065b061900000000000000000000000005f805c105740506047700000000000000000456041403bc034e02ca02300180,8⟩,
  ⟨[14,11],0x8500000000008418930000000210624c391,0x8c0e80d01a01c038071f40440b8110070100b8158070100200402b02a06403808010020040083e67c80a00700e020040080100200400a0020040080100000000801000000000003e202c00800000000000000007c00580200400000000000000000000007bc000000000000000000000000000000000001ee3da0000000000000000000000000000000000000000005e205ab00000000000000000000000005950569052704c404400000000000000000042a03fe03bc035902d5023b0180,9⟩,
  ⟨[14,12],0x30000000000431482c000000210624b350,0x34038070330660880383304401c040080660ac0c807010020040083d80540a80700e020040080100200400b00200c0080100000c00801000000001eb00600400800000000000003d402c0580100000000000000000001e90000000000000000000000000000000003d00000000000000000000000000000000000000000005430000000000000000000000000538051704e00488040f000000000000000003f903cd038b032802af02200170,10⟩,
  ⟨[14,13],0x11072800000010c520b350,0xcc1982b00e020f383303201c040080107980a80700e01c0400801002004003006004008030020040000000600c00801000000000003ca00c0180100200000000000000001e40160000000000000000000000000000003c678800000000000000000000000000000000000000044a041e03d10363000000000000000003580337030002a8022f01a000f0,11⟩,
  ⟨[14,14],0xc62400000000851ca30f,0x1e106601cf01df03201c0400802a0540380700e0200400801000c009de006004008003ba00c00801000000001dc3b600c0080100000000000000768008000000000000000000000000000764ec00000000000000000000000000000000000003b6037403110000000000000000000002fb02c402770209018500e0,12⟩,
  ⟨[15,6],0xc000000000008418800000008418828c3800010c51c930e3d1,0x1782f06403c0784b01e03c0884b01e03c0881102275c0780f0220440881702e0c016830010020041d60280200400a0147540a0080100280500a0147501d81a0100280500a014028071d30760680400a0140280500a01c038071d20340680d00a0140280500a01c0380700e01c004008010020080000000000001002000000000000000080100100000000000000000e88020040080000000000000000000000e8002000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f5000000000000000000000000000008df08b3087108190000000000000000080307d70795073d06cf064b05b10000000005a60585054e0501049e041a038002db0220,4⟩,
  ⟨[15,7],0x8000000000004314700000004314724b3400000851c92cd390,0x5e0bce780f01e03c2580f01e044089ce01e03c0881102205c168300100201802d010020051cd0280200400a014028e60140100200500a014028051cb0760200400a0140280500a01c038e501a0340200500a0140280500e01c0380700100272400000000000e4002000000000000000080100000000000000000000e380200400000000000000000000007180100000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a0000000000000000000000000000082f080e07d7078a0000000000000000077f075e072706da067705fe056f0000000000000559052204d5047203f9036a02d00220,5⟩,
  ⟨[15,8],0x214700000000210620a3000000841882cd390,0x2580f38a12c0780f0227100780f01e044088110600201802d0100201802d0100200500a386088040080140280500a384068040080140280500a014038e081a0100200500a0140280500e01c0380080101600000000016000000000000000580200000000000000000e000b00400000000000000000000006fc0100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071006d9068c000000000000000000000676064a060805b0054204be00000000000004a8047c043a03e2036902da02400190,6⟩,
  ⟨[15,9],0xc60000000010c51c930000004418828c3d0,0x2580f01e6f80780f01e044089bd0600b40403005a0200400a06008804008014028050140440200400a0140280500a3786ec0d0080100280500a0140280700e00202c008000006e805800000000001b901600000000000000001b801600000000000000000000006dc0100000000000000000000000000006d8da800000000000000000000000000000000000000000000000000000000000000000000000000000000671062f000000000000000000000624060305cc057f051c0498000000000000048d0461041f03c7035902d502300180,7⟩,
  ⟨[15,10],0x8500000000008418930000000314724c34f,0x36812cd980f01e03c089b205a118168080101181100801002805030028088040080140280500a3626c00d0080100200500a0140280500e0160040000b0020000000000602c00000000000001af016000000000000000000035c6b40100000000000000000000000003580000000000000000000000000000000000000000000000000000000000000000000000000005e205ab00000000000000000000000005950569052704c404400000000000000000041f03e8039b033802b402250180,8⟩,
  ⟨[15,11],0x440000000000441882c000000210724b34e,0x14c1380f01e03c1702e0440b40402e05c088040080140c00a0220100200500a0146ac0a0140100200400a0140280500a01600405801000000d500b002000000000006a40180100000000000000000d4002004000000000000000000000069c00000000000000000000000000000000000000000000000000000000000000000000000058a055e0000000000000000000000000553052704e5048d0414000000000000000003fe03d20385032202a9021a0180,9⟩,
  ⟨[15,12],0x20000000000021472800000010c620a30d,0x9c0782205a69811022010020170300100200400a0146940a0080100200400a01402805001016004001a40160040000000068c00801000000000000006880580100000000000000000001a100000000000000000000000000000000000000000000000000000000000000000004bf000000000000000000000000000004a90472042503b7000000000000000003ac038b034902f1028301ff0170,10⟩,
  ⟨[15,13],0x10624000000008520930f,0xd002e044020cf82e0440200400a33c050040080100200500a01400c0099d0060040000033800c0080100000000000006004008000000000000000066c010000000000000000000000000000668cc80200000000000000000000000000000000003b6037403110000000000000000000002fb02c4026c0209018500e0,11⟩,
  ⟨[15,14],0x841882ce,0x19800665c01801000658008010000000019500200400000000000000020020000000000000000000000000ca1930000000000000000000000000000000000239020d01cb017300fa0060,12⟩,
  ⟨[15,15],0x314728d,0x180300200c00801000000018010020000000000002c00800000000000000000000000200400000000000000000000000000000001d1019a014d00df0050,13⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,6],0x4000000000004310700000004314724b34000008420a2ce390,0xbc0440881702e05c0b8170380440b81702e0700e01c3240ec0500a0760280500a01c6440d00a0140380700e3200680500a01c0380700e01c63c2500a0140380700e01c0380780f31c09c1380a01c0380700e01c03c0780f01e004008010000000018d004008000000000000018c0040080100000000000000000008010020000000000000000000000316628010020040000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000008450000000000000000000000000000083a081907ed07a0000000000000000007950774073d06f0068d06140585000000000000056f054304eb047d0404036a02d00220,4⟩,
  ⟨[16,7],0x210600000000210620a3000000851c92cd390,0x440b81102e05c0b81102e05c0b81c0380e80503b0140280503b0740280500e01c6241680a0140380700e01c6202500a0140380700e01c0380798704e0280500e01c0380700e01e03c0780100261801000000000c280b000000000000006100100200000000000000000c18020040000000000000000000000608c080200400000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000071b06ef06ad000000000000000000000697066b062905d1056304df00000000000004c90492044503e2036902da02400190,5⟩,
  ⟨[16,8],0xc60000000010c51c92c000004314724c34f,0x3e81702e6000881702e05c0e03a0760280502d0740280500e0760b40500a01c0380701a05a0280500e01c0380700e2fe09c0500a01c0380700e01c03c0780100200000002000000000000160000000000000000002004000000000000000000000400801000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000000000000061905d70000000000000000000005cc05ab0574052704c4044b0000000000000440041f03e8039b033802b402250180,6⟩,
  ⟨[16,9],0x210620a30e,0x2000008000000000080000000000000016000000000000000000000400000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,7⟩,
  ⟨[16,10],0x210620a30e,0x16004008010000000580100000000000016004000000000000000000400800000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,8⟩,
  ⟨[16,11],0xc51c92cd,0x2004000010020000000000200400000000000000020020000000000000000000000010000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[16,12],0xc51c92cd,0x60040080300200400000006004008000000000000b0020040000000000000000000000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[16,13],0x841882ce,0x300200c0080100000c0080100000000003002004000000000000000b0000000000000000000000000000bf0020000000000000000000000000000000000239020d01cb017300fa0060,11⟩,
  ⟨[16,14],0x418828d,0x17d0060040097c006004008000005ec018010020000000000000400000000000000000000000017a00000000000000000000000000000000001e701a5014d00df0050,12⟩,
  ⟨[16,15],0x314728d,0xbc8030025e001801002000bb8030020040000000000c00800000000000000000000017600400000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[16,16],0x314724b,0x5d4018012e85cc018010025c8b880300200400000006004000000000000000000000800000000000000000000000000001b00179012c00c90050,14⟩,
  ⟨[17,6],0x314724b34f,0x80000000000000000004004000000000000000000000801000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[17,7],0x314724b34f,0x80000000000000000004000000000000000000000000801000000000000000000000000000400002000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[17,8],0x210620a30e,0x4000000000000000000000400000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,6⟩,
  ⟨[17,9],0x10620a30e,0x800000000058000000000000001600000000000000000000040000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[17,10],0xc51c92cd,0x2000000010000000000001600000000000000000020000000000000000000000004000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,8⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,11],0xc51c92cd,0x160040000b0020000000000200400000000000000020020000000000000000000004008000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,9⟩,
  ⟨[17,12],0xc51c92cd,0x2e00040096f016004000002dc004008000000000016d00200400000000000000002d800800000000000000000000000016b000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[17,13],0x418828c,0x2d400c0080000600400800000000018010020000000000000001000000000000000000000000000400000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[17,14],0x314728d,0xb48030025a000801000000b38010020000000000000800800000000000000000000016600000000000000000000000000000000001d1019a014d00df0050,12⟩,
  ⟨[17,15],0x14724c,0x165006004008002c800c008010000000000b00200000000000000000000040000000000000000000000000000000174012700c40040,13⟩,
  ⟨[17,16],0x10624c,0x58c01801002588018010020000000301600000000000000000002c20080000000000000000000000000000169012700c40040,14⟩,
  ⟨[17,17],0x8520b,0x18012c000c0080100057c01800000000000000000080000000000000000000000000000148011100b90040,15⟩,
  ⟨[18,5],0x314724b34f,0x40000000000000000004004000000000000000000000801000000000000000000000000000400801000000000000000000000000000000000000004000000000000000000000000000000030402cd0280021d01a401150070,3⟩,
  ⟨[18,6],0x314724b34f,0x8000000000000000000400800000000000000000000080100000000000000000000000000040080100000000000000000000000000001ec00000000000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[18,7],0x10620a30e,0x400000000000000000000040000000000000000000000000010020000000000000000000000000000010000000000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[18,8],0x10620a30e,0x800000000008000000000000000400000000000000000000040080000000000000000000000010020000000000000000000000000000af0020000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[18,9],0xc51c92cd,0x2000000010000000000000200000000000000000020000000000000000000000004000000000000000000000000000002000000000000000000000000000000000024f021801cb016800ef0060,7⟩,
  ⟨[18,10],0xc51c92cd,0x2004000010020000000001600400000000000000020020000000000000000000004008000000000000000000000000000004000000000000000000000000000000024f021801cb016800ef0060,8⟩,
  ⟨[18,11],0x418828c,0x20040000000200400000000000008010000000000000000001000000000000000000000000000000800000000000000000000000000001dc019a014200d40050,9⟩,
  ⟨[18,12],0x418828c,0x60040080000600400800000000058010020000000000000001000000000000000000000000000000000000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[18,13],0x114728d,0x200c00801000000018010020000000000002c00000000000000000000000015d00400000000000000000000000000000001d1019a014d00df0050,11⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,14],0x314724b,0x570018012b600c008010005680180100200000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,12⟩,
  ⟨[18,15],0x10620a,0x2b200c008012b000c0080100000000800000000000000000000000000000000000000000000000148010600ae0040,13⟩,
  ⟨[18,16],0x10620a,0x2ae558018012aa5500180100200005800000000000000000000100000000000000000000000000148010600ae0040,14⟩,
  ⟨[18,17],0x8,0x10,15⟩,
  ⟨[18,18],0x8,0x10,16⟩,
  ⟨[19,5],0x14724b34f,0x4000000000000000000400400000000000000000000080100000000000000000000000002a60080100000000000000000000000000000000100200400000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[19,6],0x10620a30e,0x400000000000000000000040000000000000000000000000010020000000000000000000000000000000020040000000000000000000000000000000286024401ec017e00fa0060,4⟩,
  ⟨[19,7],0x10620a30e,0x400000000000000000000040000000000000000000000000010020000000000000000000000000000a90000040000000000000000000000000000000286024401ec017e00fa0060,5⟩,
  ⟨[19,8],0xc51c92cd,0x20000000000000000000000004000000000000000000000000000151000000000000000000000000000000000024f021801cb016800ef0060,6⟩,
  ⟨[19,9],0x51c92cd,0x10000000000001600000000000000000020000000000000000000000004000000000000000000000000000002000000000000000000000000000000000020801bb015800df0050,7⟩,
  ⟨[19,10],0x418828c,0x20000000000200000000000000008000000000000000000001000000000000000000000000000400000000000000000000000000000001dc019a014200d40050,8⟩,
  ⟨[19,11],0x418828c,0x160040000000200400000000000008010000000000000000001000000000000000000000000000400800000000000000000000000000001dc019a014200d40050,9⟩,
  ⟨[19,12],0x418828c,0x2a00040080029e00400800000000058010020000000000000001001000000000000000000000000000800000000000000000000000000001dc019a014200d40050,10⟩,
  ⟨[19,13],0x9,0x10,11⟩,
  ⟨[19,14],0x9,0x10,12⟩,
  ⟨[19,15],0x9,0x10,13⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,16],0x8,0x10,14⟩,
  ⟨[19,17],0x8,0x10,15⟩,
  ⟨[19,18],0x8,0x10,16⟩,
  ⟨[19,19],0x8,0x10,17⟩,
  ⟨[20,5],0x10620a30e,0x2000000000000000000000400000000000000000000000000100200000000000000000000000000003e0020040000000000000000000000000000000286024401ec017e00fa0060,3⟩,
  ⟨[20,6],0x10620a30e,0x4000000000000000000000400000000000000000000000000100200000000000000000000000000003d8020040000000000000000000000000000000286024401ec017e00fa0060,4⟩,
  ⟨[20,7],0x51c92cd,0x20000000000000000000000004000000000000000000000000000002004000000000000000000000000000000020801bb015800df0050,5⟩,
  ⟨[20,8],0x51c92cd,0x2000000000000000000000000401000000000000000000000000014e004000000000000000000000000000000020801bb015800df0050,6⟩,
  ⟨[20,9],0xa,0x10,7⟩,
  ⟨[20,10],0xa,0x10,8⟩,
  ⟨[20,11],0xa,0x10,9⟩,
  ⟨[20,12],0x9,0x10,10⟩,
  ⟨[20,13],0x9,0x10,11⟩,
  ⟨[20,14],0x9,0x10,12⟩,
  ⟨[20,15],0x8,0x10,13⟩,
  ⟨[20,16],0x8,0x10,14⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,17],0x8,0x10,15⟩,
  ⟨[20,18],0x8,0x10,16⟩,
  ⟨[20,19],0x7,0x10,17⟩,
  ⟨[20,20],0x7,0x10,18⟩,
  ⟨[21,5],0xb,0x10,3⟩,
  ⟨[21,6],0xb,0x10,4⟩,
  ⟨[21,7],0xb,0x10,5⟩,
  ⟨[21,8],0xa,0x10,6⟩,
  ⟨[21,9],0xa,0x10,7⟩,
  ⟨[21,10],0xa,0x10,8⟩,
  ⟨[21,11],0x9,0x10,9⟩,
  ⟨[21,12],0x9,0x10,10⟩,
  ⟨[21,13],0x9,0x10,11⟩,
  ⟨[21,14],0x8,0x10,12⟩,
  ⟨[21,15],0x8,0x10,13⟩,
  ⟨[21,16],0x8,0x10,14⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,17],0x8,0x10,15⟩,
  ⟨[21,18],0x7,0x10,16⟩,
  ⟨[21,19],0x7,0x10,17⟩,
  ⟨[21,20],0x7,0x10,18⟩,
  ⟨[21,21],0x7,0x10,19⟩,
  ⟨[22,4],0xb,0x10,2⟩,
  ⟨[22,5],0xb,0x10,3⟩,
  ⟨[22,6],0xb,0x10,4⟩,
  ⟨[22,7],0xa,0x10,5⟩,
  ⟨[22,8],0xa,0x10,6⟩,
  ⟨[22,9],0xa,0x10,7⟩,
  ⟨[22,10],0x9,0x10,8⟩,
  ⟨[22,11],0x9,0x10,9⟩,
  ⟨[22,12],0x9,0x10,10⟩,
  ⟨[22,13],0x8,0x10,11⟩,
  ⟨[22,14],0x8,0x10,12⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,15],0x8,0x10,13⟩,
  ⟨[22,16],0x8,0x10,14⟩,
  ⟨[22,17],0x7,0x10,15⟩,
  ⟨[22,18],0x7,0x10,16⟩,
  ⟨[22,19],0x7,0x10,17⟩,
  ⟨[22,20],0x7,0x10,18⟩,
  ⟨[22,21],0x6,0x10,19⟩,
  ⟨[22,22],0x6,0x10,20⟩,
  ⟨[23,4],0xb,0x10,2⟩,
  ⟨[23,5],0xb,0x10,3⟩,
  ⟨[23,6],0xa,0x10,4⟩,
  ⟨[23,7],0xa,0x10,5⟩,
  ⟨[23,8],0xa,0x10,6⟩,
  ⟨[23,9],0x9,0x10,7⟩,
  ⟨[23,10],0x9,0x10,8⟩,
  ⟨[23,11],0x9,0x10,9⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,12],0x8,0x10,10⟩,
  ⟨[23,13],0x8,0x10,11⟩,
  ⟨[23,14],0x8,0x10,12⟩,
  ⟨[23,15],0x8,0x10,13⟩,
  ⟨[23,16],0x7,0x10,14⟩,
  ⟨[23,17],0x7,0x10,15⟩,
  ⟨[23,18],0x7,0x10,16⟩,
  ⟨[23,19],0x7,0x10,17⟩,
  ⟨[24,4],0xb,0x10,2⟩,
  ⟨[24,5],0xa,0x10,3⟩,
  ⟨[24,6],0xa,0x10,4⟩,
  ⟨[24,7],0xa,0x10,5⟩,
  ⟨[24,8],0x9,0x10,6⟩,
  ⟨[24,9],0x9,0x10,7⟩,
  ⟨[24,10],0x9,0x10,8⟩,
  ⟨[24,11],0x8,0x10,9⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,12],0x8,0x10,10⟩,
  ⟨[24,13],0x8,0x10,11⟩,
  ⟨[24,14],0x8,0x10,12⟩,
  ⟨[24,15],0x7,0x10,13⟩,
  ⟨[24,16],0x7,0x10,14⟩,
  ⟨[25,4],0xa,0x10,2⟩,
  ⟨[25,5],0xa,0x10,3⟩,
  ⟨[25,6],0xa,0x10,4⟩,
  ⟨[25,7],0x9,0x10,5⟩,
  ⟨[25,8],0x9,0x10,6⟩,
  ⟨[25,9],0x9,0x10,7⟩,
  ⟨[25,10],0x8,0x10,8⟩,
  ⟨[25,11],0x8,0x10,9⟩,
  ⟨[25,12],0x8,0x10,10⟩,
  ⟨[25,13],0x8,0x10,11⟩,
  ⟨[26,4],0xa,0x10,2⟩]
def gateData13 : Array RowGate := #[
  ⟨[26,5],0xa,0x10,3⟩,
  ⟨[26,6],0x9,0x10,4⟩,
  ⟨[26,7],0x9,0x10,5⟩,
  ⟨[26,8],0x9,0x10,6⟩,
  ⟨[26,9],0x8,0x10,7⟩,
  ⟨[26,10],0x8,0x10,8⟩,
  ⟨[27,4],0xa,0x10,2⟩,
  ⟨[27,5],0x9,0x10,3⟩,
  ⟨[27,6],0x9,0x10,4⟩,
  ⟨[27,7],0x9,0x10,5⟩,
  ⟨[28,4],0x9,0x10,2⟩,
  ⟨[10,10,9],0x840000000000031472800000000c520a30f,0x29a0980b00500a014a602604a52c1302504a030200250180300600c0185280b00c0180300600c0180300280100600400801002004009490020040080100000000148002004000000000000000000002c00000000000000000000000000000051c00000000000000000000000000000000000000050604da000000000000000000000000000004b90482043503c70000000000000000000003a6036f031702a902250180,28⟩,
  ⟨[10,10,10],0x430000000000021072800000000841c92ce,0xa301600a0142784f28a13c2782509e1000d80c0180300601b03606c0d80c0180300600c01800c018030020040094400200400801002000a180100200000000000000000020000000000000000000000000000a100000000000000000000000000000000000004a304820000000000000000000000000000046c044003f3038500000000000000000000036f034302f60293021a0180,29⟩,
  ⟨[11,10,9],0x430000000000021062400000000c51c930e,0x5040300600c0981302604c0780f0250180140280500a0580600c00a0140280500a014a00030024fc018010020049f003002004008000004f400801000000000000000009e00000000000000000000000000000000000000000000000000000000000000000000004ae048d00000000000000000000000000000477044b040903a6000000000000000000000385034e0301029e021a0180,28⟩,
  ⟨[11,10,10],0x20000000000011062400000000841882cd,0x300604c4ec9d02604c0980f80c00a0140281602c0580600500a0140280527200c9c0030020049b80300600400801016004008010000000000000400000000000000000000000000000000000000000000000000000000000000004300000000000000000000000000000042503f903b7035400000000000000000000033e031202d0027801ff0170,29⟩,
  ⟨[11,11,8],0x440000000000021072800000010c51ca30d,0x740900600c0181302604c07c0f00503e0940600500a014029360180300600500a0140280500a4d49a0030024cc0180100200401801002004008000004c805801002000000000000000000100000000000000000000000000000000000000000000000000000000000000000004da04ae00000000000000000000000000000498046c041f03b1000000000000000003a60385034e03010293020f0180,30⟩]
def gateData14 : Array RowGate := #[
  ⟨[11,11,9],0x30000000000011062400000000841c92ce,0x280600c0989882604c0781301f018014028052600580600c00a0140280500a4bc0192e0060040092d00600c008010020009600b0020040080000000000001000000000000000000000000000095800000000000000000000000000000000000045100000000000000000000000000000446041a03d8037500000000000000000000035f033302e60283020a0170,31⟩,
  ⟨[11,11,10],0x20000000000010c62400000000441882cd,0xa018951292500989382604a0300280524c0580b00c0180140280500a00c9280300600c9200300600c0080124602c0080100000000000244004000000000000000000000000000000000000000000000000000000000000041a0000000000000000000000000000040f03ee03ac034900000000000000000000033e031202d0027801ff0170,32⟩,
  ⟨[11,11,11],0x100000000000008520000000000314828d,0x149092023e0981280c00a4780b00c0180300280500a00c0180300600c0180300200c0180b0020040000000002c00800000000000000000000011d00000000000000000000000000000000003c20000000000000000000000000000000003ac0375031d00000000000000000000000002fc02c5026d01ff0170,33⟩,
  ⟨[12,10,9],0x30000000000010c62400000000841892ce,0xc01c0381d03a0781001d03c0140280500c4700900500a0140280600c0180180300600400801006004008010000008d801002000000000000000000b00200000000000000000000000003d002000000000000000000000000000000000043b00000000000000000000000000000430040f03cd036a000000000000000000000354032802e60283020a0170,28⟩,
  ⟨[12,10,10],0x20000000000000c520000000004318828d,0x180391a2320740e81e00a014028120240140280500a018030030060040091800600c0080100245c008010020000000000000800800000000000000000000007900400000000000000000000000000000003e30000000000000000000000000000000003c2038b0333000000000000000000000328030702c5026d01ff0170,29⟩,
  ⟨[12,11,8],0x30000000000011062400000000841892ce,0x600e01c0e81d03a0780282403c0140280500c4580900500a0140280600c01801803006004008010020040080100000005801002000000000000000000b00000000000000000000000000003d00000000000000000000000000000000000004460000000000000000000000000000043b040f03cd036a000000000000000000000354032802e60283020a0170,30⟩,
  ⟨[12,11,9],0x20000000000000c62000000000431892cd,0x300722a0740f11403a0780280500a44c0900500a0140280600c00c0180100200c0180100200400112006004008010000000000022202c00000000000000000000000007900000000000000000000000000000000004040000000000000000000000000000000003e303a1034900000000000000000000033e031d02db027801ff0170,31⟩,
  ⟨[12,11,10],0x100000000000008520000000004314828d,0xc1e03b91003e0780280521e0480900500a0140280600600c0180300600c01801002438018010020000000000043401001000000000000000000000021800000000000000000000000000000003cd0000000000000000000000000000000003b70380032800000000000000000000031d02fc02c5026d01ff0170,32⟩,
  ⟨[12,11,11],0x441c000000000210728c,0x42c1301f03c0140b01600a0140280500a00c0180300600c00803006004008000000008500b004000000000000000000000000800000000000000000000000000002da02ae0261000000000000000000000000024b021f01d2016400e0,33⟩,
  ⟨[12,12,8],0x20000000000010c62000000000841892cc,0xc01c8490803a0788381d03c0140280520c0140280500a0140300600600c01803002004018030020040080020a00c00801000000000000001d8058000000000000000000000000000000000000000000000000000000000041a0000000000000000000000000000040f03ee03ac035400000000000000000000033e031202d0026d01f40170,34⟩,
  ⟨[12,12,9],0x10000000000000851c000000004314828d,0x183c07720807c0f00500a40c0280500a0140280600600c0180300600c0180100240801801002000000000001d800800000000000000000000000000400000000000000000000000000000003c20000000000000000000000000000000003ac0375032800000000000000000000031d02fc02c5026d01ff0170,35⟩,
  ⟨[12,12,10],0x441c000000000210724c,0x8082603e0780281602c0140280500a0140180300600c0180320000c008010000000000b002000000000000000000000000800000000000000000000000000002cf02a302560000000000000000000000000240021401c7016400e0,36⟩,
  ⟨[12,12,11],0x418000000000010724b,0xff04c07c0281602c0140280500a3f8018030063f40180b00200400000006008008000000000000000000001000000000000000000000000002670225000000000000000000000000000001f901ac014900d0,37⟩,
  ⟨[12,12,12],0x31400000000010c520b,0x1f83ec1301600a014028051f43e4018031f000c0580100002c01001000000000000003dc000000000000000000000000000023b020400000000000000000000000001f901d801a1014900d0,38⟩,
  ⟨[13,10,9],0x10000000000000c520000000004314728d,0x103d8148200480800300600c3d40280600c0180300600e00c0180100200c0080100200000800000000000000000040000000000000000000000000f400000000000000000000000000000000003cd0000000000000000000000000000000003ac0375031d00000000000000000000031202f102ba026d01ff0170,28⟩,
  ⟨[13,10,10],0x100000000000008520000000004314728c,0x38f303a0741202000c0180901200a0180300600c0182e8f20060047880300600400801016004000000000000100100000000000000000000001e000000000000000000000000000000003b70000000000000000000000000000000003a1036a031200000000000000000000030702e602af026201f40170,29⟩]
def gateData15 : Array RowGate := #[
  ⟨[13,11,8],0x20000000000000c62000000000841892cc,0x1c0402904808012012040018030061de0140300600c018030071dc00c768030020040180b0020040080001600400800000000000000003b0000000000000000000000000000000000000000000000000000000000000040f0000000000000000000000000000000003ee03ac035400000000000000000000033e031202d0026d01f40170,30⟩,
  ⟨[13,11,9],0x10000000000000841c000000004314828d,0x381d03a0900300600c0480280600c018030060ba3ac0180100600c008010023a8008010020000000000002c0000000000000000000000000e900000000000000000000000000000000003b70000000000000000000000000000000003a10375032800000000000000000000031d02fc02c5026d01ff0170,31⟩,
  ⟨[13,11,10],0x841c000000004314724b,0x750e80741200600c0480900500c0180300600600c0180300600c0180300200c0080100000000000004004000000000000000000000000000000000000000000000000002e502b9026c0000000000000000000002610240020901bc015900e0,32⟩,
  ⟨[13,11,11],0x441c000000000210724b,0xe81ce074120061cc0480280500c0180300300600c0180300600c0180101600000000016008000000000000000000000800000000000000000000000000002c40298024b0000000000000000000000000235020901bc015900e0,33⟩,
  ⟨[13,12,8],0x10000000000000c520000000004314828d,0x71ca0740e81d048018030061c80140280600c0180300600600c0180100600c0080100238c008010000000000000002c0000000000000000000000000e200000000000000000000000000000000003d80000000000000000000000000000000003b70380032800000000000000000000031d02fc02c5026d01ff0170,34⟩,
  ⟨[13,12,9],0x841c000000004314724b,0x750e80741200600c3840280500c0180300600600c0180300600c0180300200c0080100000000000002000000000000000000000000000000000000000000000000000002e502b9026c0000000000000000000002610240020901bc015900e0,35⟩,
  ⟨[13,12,10],0x418000000000210620b,0xe003a0900301200a0140300600c00c0180300600c0180300200400000000004000000000000000000000800000000000000000000000000002670225000000000000000000000000020f01e301a1014900d0,36⟩,
  ⟨[13,12,11],0x318000000000010620b,0x6f81d00a1cc0900500a018030de00600c018030060040080000002c00800000000000000000080100000000000000000000000000251020f000000000000000000000000000001e301a1014900d0,37⟩,
  ⟨[13,12,12],0xc51ca,0x7200600c6e8030060040000b00200000000000000010000000000000000000000000013200fb00ae0040,38⟩,
  ⟨[13,13,7],0x8520000000004314828d,0x740e8dc03a080030060240140280600c018030060ba00c0180100600c0080100236c00801000000000000000040000000000000000000000000da000000000000000000000000000000000032702f0029800000000000000000000028d026c023501dd016f00e0,39⟩,
  ⟨[13,13,8],0x841c000000004314824b,0x6c81d03a014030060240140280600c0180300300600c0180300600c008010060040080100000000000002000000000000000000000000000000000000000000000000000002f002c4027700000000000000000000026c024b021401bc015900e0,40⟩,
  ⟨[13,13,9],0x318000000000210620b,0x3a0140301200a0140300600c00c0180300600c0180300200400000000004000000000000000000000000000000000000000000000000002670225000000000000000000000000020f01e301a1014900d0,41⟩,
  ⟨[13,13,10],0x31800000000000c520b,0x1b0074028730240140280600c00c018030060040080000002c008000000000000000035c000000000000000000000000000023b01f9000000000000000000000000000001d801a1014900d0,42⟩,
  ⟨[13,13,11],0xc51ca,0x7200600c018030020040000b00200000000000000010000000000000000000000000013200fb00ae0040,43⟩,
  ⟨[13,13,12],0x441ca,0x6b0d500600c0080b00400400000000000010000000000000000000000000012700fb00ae0040,44⟩,
  ⟨[13,13,13],0x841ca,0x350368d31a43440180300400800800000000680020040000000000000000000012700fb00ae0040,45⟩]
def gateData16 : Array RowGate := #[
  ⟨[14,10,9],0x314724b,0xc00801006004008010000040080000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,28⟩,
  ⟨[14,10,10],0x210620b,0xc008030060040080b002000000000000040080000000000000000008000000000000000000000000000018f0163012100c90050,29⟩,
  ⟨[14,11,8],0x314724b,0xc00801006004008010000040080000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[14,11,9],0x210620b,0xc0080300200400801002000000000000040000000000000000000008000000000000000000000000000018f0163012100c90050,31⟩,
  ⟨[14,11,10],0x210620a,0x180300600c0180100600400800000000010010000000000000000001000000000000000000000000001840158011600be0050,32⟩,
  ⟨[14,11,11],0x10620b,0x7100600c0180301602c0080000000801000000000000000001c00000200000000000000000000000153011100b90040,33⟩,
  ⟨[14,12,8],0x314724b,0xc0180100600c0080100200c0080100000000000016000000000000000000000000800000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[14,12,9],0x210620a,0x180300600c0180100600400800000000058010000000000000000000000000000000000000000000001840158011600be0050,35⟩,
  ⟨[14,12,10],0x10620b,0x7100600c018cf0160040080000000800800000000000000001c00000000000000000000000000000153011100b90040,36⟩,
  ⟨[14,12,11],0xc51c9,0x19c00c018030160040080000400400000000000000000000000000000000000000012700f000a30040,37⟩,
  ⟨[14,12,12],0x441ca,0x18030060040080b00400400000000000010000000000000000000000000012700fb00ae0040,38⟩,
  ⟨[14,13,7],0x314724b,0xc0180100600c0080100200c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[14,13,8],0x210620a,0x180300600c0080100600400800000000008000000000000000000000000000000000000000000000001840158011600be0050,40⟩,
  ⟨[14,13,9],0x10620b,0xcd00600c018030160040080000000800800000000000000000000000000000000000000000000000153011100b90040,41⟩,
  ⟨[14,13,10],0xc51c9,0x19800c018030160040080000400400000000000000000000000000000000000000012700f000a30040,42⟩,
  ⟨[14,13,11],0x441ca,0x18030160040000b00400400000000000010000000000000000000000000012700fb00ae0040,43⟩]
def gateData17 : Array RowGate := #[
  ⟨[14,13,12],0x441ca,0x658ca00600c0080b00400800000000000010000000000000000000000000012700fb00ae0040,44⟩,
  ⟨[14,13,13],0x4189,0x324640c700602c0100200000000002004000000000000000000000d500930030,45⟩,
  ⟨[14,14,7],0x210620a,0x180300600c0080100600400800000000000000000000000000000000000000000000000000000000001840158011600be0050,46⟩,
  ⟨[14,14,8],0x210620a,0x180300600c0180100602c00800000000000010000000000000000000000000000000000000000000001840158011600be0050,47⟩,
  ⟨[14,14,9],0xc51c9,0x600c018030160040000000400400000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[14,14,10],0xc51c9,0x18c00c0180300602c0080000400800000000000000000000000000000000000000012700f000a30040,49⟩,
  ⟨[14,14,11],0x441ca,0x180300602c0080b00200000000000000010020000000000000000000000012700fb00ae0040,50⟩,
  ⟨[14,14,12],0x4189,0x3146200300602c0080000000000002000000000000000000000000d500930030,51⟩,
  ⟨[14,14,13],0x4189,0x30c610c10d800c0580200000000002004000000000000000000000d500930030,52⟩,
  ⟨[14,14,14],0x3147,0x3005f8be00602c00800000008000000000000000000b4007d0030,53⟩,
  ⟨[15,10,9],0x314724b,0x2f4018010d000c008010020040080000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,28⟩,
  ⟨[15,10,10],0x210620a,0x3780317800c0180101602c00000000000008010000000000000000000000000000000000000000000001840158011600be0050,29⟩,
  ⟨[15,11,8],0x314724b,0x2ec0180100602c008010000040080000000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[15,11,9],0x210620a,0x3780300600c0080100202c00000000000008000000000000000000000000000000000000000000000001840158011600be0050,31⟩,
  ⟨[15,11,10],0x10620a,0x600c018030060040080000000001001000000000000000000100000000000000000000000000148010600ae0040,32⟩,
  ⟨[15,11,11],0xc51c9,0x600c018030160040000000400000000000000000020000000000000000000000012700f000a30040,33⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,12,8],0x210620a,0x180300600c0080100200400000000000000000000000000000000000000000000000000000000000001840158011600be0050,34⟩,
  ⟨[15,12,9],0x10620a,0x600c018030060040080000000005801000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[15,12,10],0xc51c9,0x600c018030020040000000200000000000000000000000000000000000000000012700f000a30040,36⟩,
  ⟨[15,12,11],0xc51c9,0x17400c018030060040080001600400000000000000020000000000000000000000012700f000a30040,37⟩,
  ⟨[15,12,12],0x441ca,0x18b90060040080301600400000000000370000040000000000000000000012700fb00ae0040,38⟩,
  ⟨[15,13,7],0x210620a,0x180300600c0080100200400000000000000000000000000000000000000000000000000000000000001840158011600be0050,39⟩,
  ⟨[15,13,8],0x10620a,0x600c018010060040080000000000800000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[15,13,9],0xc51c9,0x600c018030020040000000200000000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[15,13,10],0x441ca,0x18030020040000b00200000000000000000020000000000000000000000012700fb00ae0040,42⟩,
  ⟨[15,13,11],0x441ca,0x18030060040000301600400000000000370000040000000000000000000012700fb00ae0040,43⟩,
  ⟨[15,13,12],0x4189,0x2e05b8030020080100000000000000000000000000000000000000d500930030,44⟩,
  ⟨[15,13,13],0x2148,0x2d83680200400000000004000000000000000000000bf00880030,45⟩,
  ⟨[15,14,7],0x10620a,0x600c018010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[15,14,8],0xc51c9,0x600c018030020000000000200000000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[15,14,9],0xc51c9,0x600c018030060040000001600400000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[15,14,10],0x851c9,0x2d4018b400600c0080016600800000000000000000040000000000000000000012700f000a30040,49⟩]
def gateData19 : Array RowGate := #[
  ⟨[15,14,11],0x4189,0x2c80180b0020080080000000000002000000000000000000000000d500930030,50⟩,
  ⟨[15,14,12],0x2148,0x2c40180200200000000000000000000000000000000bf00880030,51⟩,
  ⟨[15,14,13],0x3147,0x2c05786c01600800800000000000000000000000000b4007d0030,52⟩,
  ⟨[15,14,14],0x2148,0x2b83580301600800000004008000000000000000000bf00880030,53⟩,
  ⟨[15,15,6],0x10620a,0x600c018010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[15,15,7],0xc51c9,0x600c018030020040000000000000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[15,15,8],0xc51c9,0x600c018030060040000000200000000000000000000000000000000000000000012700f000a30040,56⟩,
  ⟨[15,15,9],0x441ca,0x18030060040000300200000000000000000000000000000000000000000012700fb00ae0040,57⟩,
  ⟨[15,15,10],0x4189,0x2b40180b0020080080000000000000000000000000000000000000d500930030,58⟩,
  ⟨[15,15,11],0x4188,0x560ab0060040580200000000000000000000000000000000000ca00880030,59⟩,
  ⟨[15,15,12],0x3147,0x2a85480301600800000000000000000000000000000b4007d0030,60⟩,
  ⟨[15,15,13],0x2148,0x2a03580301600000000004008000000000000000000bf00880030,61⟩,
  ⟨[15,15,14],0x6,0x10,62⟩,
  ⟨[15,15,15],0x6,0x1000000000000000010,63⟩,
  ⟨[16,10,9],0x10620a,0x6004008010020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,28⟩,
  ⟨[16,10,10],0x451ca,0x4058010000000000200000000000000000000000000000000000000000000013200fb00ae0040,29⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,11,8],0x10620a,0x6004008000020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[16,11,9],0x10620a,0x600c0080100602c0080000000005801000000000000000000000000000000000000000000000148010600ae0040,31⟩,
  ⟨[16,11,10],0xc51c9,0xd400c0180b0020040000000400400000000000000000000000000000000000000012700f000a30040,32⟩,
  ⟨[16,11,11],0xc51c9,0x14e170018030160040080000400000000000000000020000000000000000000000012700f000a30040,33⟩,
  ⟨[16,12,8],0x10620a,0x600c008010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[16,12,9],0xc51c9,0xd400c0180b0020040000000400000000000000000000000000000000000000000012700f000a30040,35⟩,
  ⟨[16,12,10],0xc51c9,0xd2170530a50160040080000200000000000000000000000000000000000000000012700f000a30040,36⟩,
  ⟨[16,12,11],0x441ca,0x18030160040000b00200000000000000010020000000000000000000000012700fb00ae0040,37⟩,
  ⟨[16,12,12],0x4188,0x520030060040580100000000000004000000000000000000000ca00880030,38⟩,
  ⟨[16,13,7],0x10620a,0x600c008010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[16,13,8],0xc51c9,0x600c0080b0020000000000000000000000000000000000000000000000000000012700f000a30040,40⟩,
  ⟨[16,13,9],0xc51c9,0xd2170018030160040000000200000000000000000000000000000000000000000012700f000a30040,41⟩,
  ⟨[16,13,10],0x441ca,0x18030160040000b00200000000000000518020000000000000000000000012700fb00ae0040,42⟩,
  ⟨[16,13,11],0x4188,0x18030160040580100000000000004000000000000000000000ca00880030,43⟩,
  ⟨[16,13,12],0x7,0x10,44⟩,
  ⟨[16,13,13],0x7,0x800000000000000000010,45⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,14,7],0xc51c9,0x600c008030020040000000000000000000000000000000000000000000000000012700f000a30040,46⟩,
  ⟨[16,14,8],0xc51c9,0x14400c018030160040000000200000000000000000000000000000000000000000012700f000a30040,47⟩,
  ⟨[16,14,9],0xc51c9,0x600c0180300602c0080001600400000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[16,14,10],0x4188,0x18030160040100000000000000004000000000000000000000ca00880030,49⟩,
  ⟨[16,14,11],0x7,0x10,50⟩,
  ⟨[16,14,12],0x7,0x10,51⟩,
  ⟨[16,14,13],0x6,0x10,52⟩,
  ⟨[16,14,14],0x6,0x1000000000000000010,53⟩,
  ⟨[16,15,6],0xc51c9,0x600c008030020040000000000000000000000000000000000000000000000000012700f000a30040,54⟩,
  ⟨[16,15,7],0xc51c9,0x14200c018a00060040080000000000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[16,15,8],0xc51c9,0x600c0180300602c0080000200000000000000000000000000000000000000000012700f000a30040,56⟩,
  ⟨[16,15,9],0x4188,0x18030160040080000000000000000000000000000000000000ca00880030,57⟩,
  ⟨[16,15,10],0x7,0x10,58⟩,
  ⟨[16,15,11],0x7,0x10,59⟩,
  ⟨[16,15,12],0x6,0x10,60⟩,
  ⟨[16,15,13],0x6,0x1000000000000000010,61⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,15,14],0x6,0x10,62⟩,
  ⟨[16,15,15],0x6,0x1000000000000000010,63⟩,
  ⟨[16,16,6],0xc51c9,0x13e2780189d00602c0080000000000000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[16,16,7],0xc51c9,0x13800c0189b00600c0080100200000000000000000000000000000000000000000012700f000a30040,65⟩,
  ⟨[16,16,8],0x4188,0x18030160040080000000000000000000000000000000000000ca00880030,66⟩,
  ⟨[16,16,9],0x7,0x10,67⟩,
  ⟨[16,16,10],0x7,0x10,68⟩,
  ⟨[16,16,11],0x6,0x10,69⟩,
  ⟨[16,16,12],0x6,0x10,70⟩,
  ⟨[16,16,13],0x6,0x10,71⟩,
  ⟨[16,16,14],0x6,0x1000000000000000010,72⟩,
  ⟨[16,16,15],0x5,0x10,73⟩,
  ⟨[16,16,16],0x5,0x10,74⟩,
  ⟨[17,10,9],0x10620a,0xd000c008010020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,28⟩,
  ⟨[17,10,10],0xc51c9,0x600c0180b0020000000000400000000000000000000000000000000000000000012700f000a30040,29⟩,
  ⟨[17,11,8],0x10620a,0x602c008000020040000000000000800000000000000000000000000000000000000000000000148010600ae0040,30⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,11,9],0xc51c9,0x600c0080b0020000000000200000000000000000000000000000000000000000012700f000a30040,31⟩,
  ⟨[17,11,10],0x8,0x10,32⟩,
  ⟨[17,11,11],0x7,0x10,33⟩,
  ⟨[17,12,8],0xc51c9,0x600c008010020000000000000000000000000000000000000000000000000000012700f000a30040,34⟩,
  ⟨[17,12,9],0x8,0x10,35⟩,
  ⟨[17,12,10],0x7,0x10,36⟩,
  ⟨[17,12,11],0x7,0x10,37⟩,
  ⟨[17,12,12],0x7,0x10,38⟩,
  ⟨[17,13,7],0xc51c9,0x600c008010020000000000000000000000000000000000000000000000000000012700f000a30040,39⟩,
  ⟨[17,13,8],0x8,0x10,40⟩,
  ⟨[17,13,9],0x7,0x10,41⟩,
  ⟨[17,13,10],0x7,0x10,42⟩,
  ⟨[17,13,11],0x7,0x10,43⟩,
  ⟨[17,13,12],0x7,0x10,44⟩,
  ⟨[17,13,13],0x6,0x10,45⟩,
  ⟨[17,14,7],0x8,0x10,46⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,14,8],0x7,0x10,47⟩,
  ⟨[17,14,9],0x7,0x10,48⟩,
  ⟨[17,14,10],0x7,0x10,49⟩,
  ⟨[17,14,11],0x7,0x10,50⟩,
  ⟨[17,14,12],0x6,0x10,51⟩,
  ⟨[17,14,13],0x6,0x10,52⟩,
  ⟨[17,14,14],0x6,0x1000000000000000010,53⟩,
  ⟨[17,15,6],0x8,0x10,54⟩,
  ⟨[17,15,7],0x7,0x10,55⟩,
  ⟨[17,15,8],0x7,0x10,56⟩,
  ⟨[17,15,9],0x7,0x10,57⟩,
  ⟨[17,15,10],0x7,0x10,58⟩,
  ⟨[17,15,11],0x6,0x10,59⟩,
  ⟨[17,15,12],0x6,0x10,60⟩,
  ⟨[17,15,13],0x6,0x1000000000000000010,61⟩,
  ⟨[17,15,14],0x6,0x1000000000000000010,62⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,15,15],0x5,0x2000000000000010,63⟩,
  ⟨[17,16,6],0x7,0x10,64⟩,
  ⟨[17,16,7],0x7,0x10,65⟩,
  ⟨[17,16,8],0x7,0x10,66⟩,
  ⟨[17,16,9],0x7,0x10,67⟩,
  ⟨[17,16,10],0x6,0x10,68⟩,
  ⟨[17,16,11],0x6,0x10,69⟩,
  ⟨[17,16,12],0x6,0x10,70⟩,
  ⟨[17,16,13],0x6,0x1000000000000000010,71⟩,
  ⟨[17,16,14],0x5,0x10,72⟩,
  ⟨[17,16,15],0x5,0x10,73⟩,
  ⟨[17,16,16],0x5,0x10,74⟩,
  ⟨[17,17,6],0x7,0x10,75⟩,
  ⟨[17,17,7],0x7,0x10,76⟩,
  ⟨[17,17,8],0x7,0x10,77⟩,
  ⟨[17,17,9],0x6,0x10,78⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,17,10],0x6,0x10,79⟩,
  ⟨[17,17,11],0x6,0x10,80⟩,
  ⟨[17,17,12],0x6,0x10,81⟩,
  ⟨[17,17,13],0x5,0x10,82⟩,
  ⟨[17,17,14],0x5,0x10,83⟩,
  ⟨[17,17,15],0x5,0x2000000000000010,84⟩,
  ⟨[17,17,16],0x5,0x2000000000000010,85⟩,
  ⟨[17,17,17],0x4,0x4000000000010,86⟩,
  ⟨[18,10,9],0x8,0x10,28⟩,
  ⟨[18,10,10],0x8,0x10,29⟩,
  ⟨[18,11,8],0x8,0x10,30⟩,
  ⟨[18,11,9],0x8,0x10,31⟩,
  ⟨[18,11,10],0x7,0x10,32⟩,
  ⟨[18,11,11],0x7,0x10,33⟩,
  ⟨[18,12,8],0x8,0x10,34⟩,
  ⟨[18,12,9],0x7,0x10,35⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,12,10],0x7,0x10,36⟩,
  ⟨[18,12,11],0x7,0x10,37⟩,
  ⟨[18,12,12],0x7,0x10,38⟩,
  ⟨[18,13,7],0x8,0x10,39⟩,
  ⟨[18,13,8],0x7,0x10,40⟩,
  ⟨[18,13,9],0x7,0x10,41⟩,
  ⟨[18,13,10],0x7,0x10,42⟩,
  ⟨[18,13,11],0x7,0x10,43⟩,
  ⟨[18,13,12],0x6,0x10,44⟩,
  ⟨[18,13,13],0x6,0x10,45⟩,
  ⟨[18,14,7],0x7,0x10,46⟩,
  ⟨[18,14,8],0x7,0x10,47⟩,
  ⟨[18,14,9],0x7,0x10,48⟩,
  ⟨[18,14,10],0x7,0x10,49⟩,
  ⟨[18,14,11],0x6,0x10,50⟩,
  ⟨[18,14,12],0x6,0x10,51⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,14,13],0x6,0x10,52⟩,
  ⟨[18,14,14],0x6,0x1000000000000000010,53⟩,
  ⟨[18,15,6],0x7,0x10,54⟩,
  ⟨[18,15,7],0x7,0x10,55⟩,
  ⟨[18,15,8],0x7,0x10,56⟩,
  ⟨[18,15,9],0x7,0x10,57⟩,
  ⟨[18,15,10],0x6,0x10,58⟩,
  ⟨[18,15,11],0x6,0x10,59⟩,
  ⟨[18,15,12],0x6,0x10,60⟩,
  ⟨[18,15,13],0x6,0x1000000000000000010,61⟩,
  ⟨[18,15,14],0x5,0x10,62⟩,
  ⟨[18,15,15],0x5,0x2000000000000010,63⟩,
  ⟨[18,16,6],0x7,0x10,64⟩,
  ⟨[18,16,7],0x7,0x10,65⟩,
  ⟨[18,16,8],0x7,0x10,66⟩,
  ⟨[18,16,9],0x6,0x10,67⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,16,10],0x6,0x10,68⟩,
  ⟨[18,16,11],0x6,0x10,69⟩,
  ⟨[18,16,12],0x6,0x10,70⟩,
  ⟨[18,16,13],0x5,0x10,71⟩,
  ⟨[18,16,14],0x5,0x10,72⟩,
  ⟨[18,16,15],0x5,0x2000000000000010,73⟩,
  ⟨[18,16,16],0x5,0x10,74⟩,
  ⟨[18,17,6],0x7,0x10,75⟩,
  ⟨[18,17,7],0x7,0x10,76⟩,
  ⟨[18,17,8],0x6,0x10,77⟩,
  ⟨[18,17,9],0x6,0x10,78⟩,
  ⟨[18,17,10],0x6,0x10,79⟩,
  ⟨[18,17,11],0x6,0x10,80⟩,
  ⟨[18,17,12],0x5,0x10,81⟩,
  ⟨[18,17,13],0x5,0x10,82⟩,
  ⟨[18,17,14],0x5,0x2000000000000010,83⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,17,15],0x5,0x2000000000000010,84⟩,
  ⟨[18,17,16],0x4,0x10,85⟩,
  ⟨[18,17,17],0x4,0x4000000000010,86⟩,
  ⟨[18,18,5],0x7,0x10,87⟩,
  ⟨[18,18,6],0x7,0x10,88⟩,
  ⟨[18,18,7],0x6,0x10,89⟩,
  ⟨[18,18,8],0x6,0x10,90⟩,
  ⟨[18,18,9],0x6,0x10,91⟩,
  ⟨[18,18,10],0x6,0x10,92⟩,
  ⟨[18,18,11],0x5,0x10,93⟩,
  ⟨[18,18,12],0x5,0x10,94⟩,
  ⟨[18,18,13],0x5,0x2000000000000010,95⟩,
  ⟨[18,18,14],0x5,0x10,96⟩,
  ⟨[18,18,15],0x4,0x10,97⟩,
  ⟨[18,18,16],0x4,0x10,98⟩,
  ⟨[19,10,9],0x8,0x10,28⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,10,10],0x7,0x10,29⟩,
  ⟨[19,11,8],0x8,0x10,30⟩,
  ⟨[19,11,9],0x7,0x10,31⟩,
  ⟨[19,11,10],0x7,0x10,32⟩,
  ⟨[19,11,11],0x7,0x10,33⟩,
  ⟨[19,12,8],0x7,0x10,34⟩,
  ⟨[19,12,9],0x7,0x10,35⟩,
  ⟨[19,12,10],0x7,0x10,36⟩,
  ⟨[19,12,11],0x7,0x10,37⟩,
  ⟨[19,12,12],0x6,0x10,38⟩,
  ⟨[19,13,7],0x7,0x10,39⟩,
  ⟨[19,13,8],0x7,0x10,40⟩,
  ⟨[19,13,9],0x7,0x10,41⟩,
  ⟨[19,13,10],0x7,0x10,42⟩,
  ⟨[19,13,11],0x6,0x10,43⟩,
  ⟨[19,13,12],0x6,0x10,44⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,13,13],0x6,0x1000000000000000010,45⟩,
  ⟨[19,14,7],0x7,0x10,46⟩,
  ⟨[19,14,8],0x7,0x10,47⟩,
  ⟨[19,14,9],0x7,0x10,48⟩,
  ⟨[19,14,10],0x6,0x10,49⟩,
  ⟨[19,14,11],0x6,0x10,50⟩,
  ⟨[19,14,12],0x6,0x10,51⟩,
  ⟨[19,14,13],0x6,0x10,52⟩,
  ⟨[19,14,14],0x5,0x10,53⟩,
  ⟨[19,15,6],0x7,0x10,54⟩,
  ⟨[19,15,7],0x7,0x10,55⟩,
  ⟨[19,15,8],0x7,0x10,56⟩,
  ⟨[19,15,9],0x6,0x10,57⟩,
  ⟨[19,15,10],0x6,0x10,58⟩,
  ⟨[19,15,11],0x6,0x10,59⟩,
  ⟨[19,15,12],0x6,0x10,60⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,15,13],0x5,0x10,61⟩,
  ⟨[19,15,14],0x5,0x10,62⟩,
  ⟨[19,15,15],0x5,0x2000000000000010,63⟩,
  ⟨[19,16,6],0x7,0x10,64⟩,
  ⟨[19,16,7],0x7,0x10,65⟩,
  ⟨[19,16,8],0x6,0x10,66⟩,
  ⟨[19,16,9],0x6,0x10,67⟩,
  ⟨[19,16,10],0x6,0x10,68⟩,
  ⟨[19,16,11],0x6,0x10,69⟩,
  ⟨[19,16,12],0x5,0x10,70⟩,
  ⟨[19,16,13],0x5,0x10,71⟩,
  ⟨[19,16,14],0x5,0x10,72⟩,
  ⟨[19,16,15],0x5,0x2000000000000010,73⟩,
  ⟨[19,17,6],0x7,0x10,75⟩,
  ⟨[19,17,7],0x6,0x10,76⟩,
  ⟨[19,17,8],0x6,0x10,77⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,17,9],0x6,0x10,78⟩,
  ⟨[19,17,10],0x6,0x10,79⟩,
  ⟨[19,17,11],0x5,0x10,80⟩,
  ⟨[19,17,12],0x5,0x10,81⟩,
  ⟨[19,17,13],0x5,0x10,82⟩,
  ⟨[19,17,14],0x5,0x2000000000000010,83⟩,
  ⟨[19,18,5],0x7,0x10,87⟩,
  ⟨[19,18,6],0x6,0x10,88⟩,
  ⟨[19,18,7],0x6,0x10,89⟩,
  ⟨[19,18,8],0x6,0x10,90⟩,
  ⟨[19,18,9],0x6,0x10,91⟩,
  ⟨[19,18,10],0x5,0x10,92⟩,
  ⟨[19,18,11],0x5,0x10,93⟩,
  ⟨[19,18,12],0x5,0x10,94⟩,
  ⟨[19,18,13],0x5,0x2000000000000010,95⟩,
  ⟨[19,19,5],0x6,0x10,101⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,19,6],0x6,0x10,102⟩,
  ⟨[19,19,7],0x6,0x10,103⟩,
  ⟨[19,19,8],0x6,0x10,104⟩,
  ⟨[19,19,9],0x5,0x10,105⟩,
  ⟨[19,19,10],0x5,0x10,106⟩,
  ⟨[19,19,11],0x5,0x10,107⟩,
  ⟨[19,19,12],0x5,0x10,108⟩,
  ⟨[20,10,9],0x7,0x10,28⟩,
  ⟨[20,10,10],0x7,0x10,29⟩,
  ⟨[20,11,8],0x7,0x10,30⟩,
  ⟨[20,11,9],0x7,0x10,31⟩,
  ⟨[20,11,10],0x7,0x10,32⟩,
  ⟨[20,11,11],0x7,0x10,33⟩,
  ⟨[20,12,8],0x7,0x10,34⟩,
  ⟨[20,12,9],0x7,0x10,35⟩,
  ⟨[20,12,10],0x7,0x10,36⟩]
def gateData36 : Array RowGate := #[
  ⟨[20,12,11],0x6,0x10,37⟩,
  ⟨[20,12,12],0x6,0x10,38⟩,
  ⟨[20,13,7],0x7,0x10,39⟩,
  ⟨[20,13,8],0x7,0x10,40⟩,
  ⟨[20,13,9],0x7,0x10,41⟩,
  ⟨[20,13,10],0x6,0x10,42⟩,
  ⟨[20,13,11],0x6,0x10,43⟩,
  ⟨[20,13,12],0x6,0x10,44⟩,
  ⟨[20,13,13],0x6,0x1000000000000000010,45⟩,
  ⟨[20,14,7],0x7,0x10,46⟩,
  ⟨[20,14,8],0x7,0x10,47⟩,
  ⟨[20,14,9],0x6,0x10,48⟩,
  ⟨[20,14,10],0x6,0x10,49⟩,
  ⟨[20,14,11],0x6,0x10,50⟩,
  ⟨[20,14,12],0x6,0x10,51⟩,
  ⟨[20,14,13],0x5,0x10,52⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,14,14],0x5,0x10,53⟩,
  ⟨[20,15,6],0x7,0x10,54⟩,
  ⟨[20,15,7],0x7,0x10,55⟩,
  ⟨[20,15,8],0x6,0x10,56⟩,
  ⟨[20,15,9],0x6,0x10,57⟩,
  ⟨[20,15,10],0x6,0x10,58⟩,
  ⟨[20,15,11],0x6,0x10,59⟩,
  ⟨[20,15,12],0x5,0x10,60⟩,
  ⟨[20,15,13],0x5,0x10,61⟩,
  ⟨[20,16,6],0x7,0x10,64⟩,
  ⟨[20,16,7],0x6,0x10,65⟩,
  ⟨[20,16,8],0x6,0x10,66⟩,
  ⟨[20,16,9],0x6,0x10,67⟩,
  ⟨[20,16,10],0x6,0x10,68⟩,
  ⟨[20,16,11],0x5,0x10,69⟩,
  ⟨[20,16,12],0x5,0x10,70⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,17,6],0x6,0x10,75⟩,
  ⟨[20,17,7],0x6,0x10,76⟩,
  ⟨[20,17,8],0x6,0x10,77⟩,
  ⟨[20,17,9],0x6,0x10,78⟩,
  ⟨[20,17,10],0x5,0x10,79⟩,
  ⟨[20,17,11],0x5,0x10,80⟩,
  ⟨[20,18,5],0x6,0x10,87⟩,
  ⟨[20,18,6],0x6,0x10,88⟩,
  ⟨[20,18,7],0x6,0x10,89⟩,
  ⟨[20,18,8],0x6,0x10,90⟩,
  ⟨[20,18,9],0x5,0x10,91⟩,
  ⟨[20,18,10],0x5,0x10,92⟩,
  ⟨[20,19,5],0x6,0x10,101⟩,
  ⟨[20,19,6],0x6,0x10,102⟩,
  ⟨[20,19,7],0x6,0x10,103⟩,
  ⟨[20,19,8],0x5,0x10,104⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,19,9],0x5,0x10,105⟩,
  ⟨[20,20,5],0x6,0x10,116⟩,
  ⟨[20,20,6],0x6,0x10,117⟩,
  ⟨[20,20,7],0x5,0x10,118⟩,
  ⟨[20,20,8],0x5,0x10,119⟩,
  ⟨[21,10,9],0x7,0x10,28⟩,
  ⟨[21,10,10],0x7,0x10,29⟩,
  ⟨[21,11,8],0x7,0x10,30⟩,
  ⟨[21,11,9],0x7,0x10,31⟩,
  ⟨[21,11,10],0x7,0x10,32⟩,
  ⟨[21,11,11],0x6,0x10,33⟩,
  ⟨[21,12,8],0x7,0x10,34⟩,
  ⟨[21,12,9],0x7,0x10,35⟩,
  ⟨[21,12,10],0x6,0x10,36⟩,
  ⟨[21,12,11],0x6,0x10,37⟩,
  ⟨[21,12,12],0x6,0x10,38⟩]
def gateData40 : Array RowGate := #[
  ⟨[21,13,7],0x7,0x10,39⟩,
  ⟨[21,13,8],0x7,0x10,40⟩,
  ⟨[21,13,9],0x6,0x10,41⟩,
  ⟨[21,13,10],0x6,0x10,42⟩,
  ⟨[21,13,11],0x6,0x10,43⟩,
  ⟨[21,13,12],0x6,0x10,44⟩,
  ⟨[21,14,7],0x7,0x10,46⟩,
  ⟨[21,14,8],0x6,0x10,47⟩,
  ⟨[21,14,9],0x6,0x10,48⟩,
  ⟨[21,14,10],0x6,0x10,49⟩,
  ⟨[21,14,11],0x6,0x10,50⟩,
  ⟨[21,15,6],0x7,0x10,54⟩,
  ⟨[21,15,7],0x6,0x10,55⟩,
  ⟨[21,15,8],0x6,0x10,56⟩,
  ⟨[21,15,9],0x6,0x10,57⟩,
  ⟨[21,15,10],0x6,0x10,58⟩]
def gateData41 : Array RowGate := #[
  ⟨[21,16,6],0x6,0x10,64⟩,
  ⟨[21,16,7],0x6,0x10,65⟩,
  ⟨[21,16,8],0x6,0x10,66⟩,
  ⟨[21,16,9],0x6,0x10,67⟩,
  ⟨[21,17,6],0x6,0x10,75⟩,
  ⟨[21,17,7],0x6,0x10,76⟩,
  ⟨[21,17,8],0x6,0x10,77⟩,
  ⟨[21,18,5],0x6,0x10,87⟩,
  ⟨[21,18,6],0x6,0x10,88⟩,
  ⟨[21,18,7],0x6,0x10,89⟩,
  ⟨[21,19,5],0x6,0x10,101⟩,
  ⟨[21,19,6],0x6,0x10,102⟩,
  ⟨[21,20,5],0x6,0x10,116⟩,
  ⟨[22,10,9],0x7,0x10,28⟩,
  ⟨[22,10,10],0x7,0x10,29⟩,
  ⟨[22,11,8],0x7,0x10,30⟩]
def gateData42 : Array RowGate := #[
  ⟨[22,11,9],0x7,0x10,31⟩,
  ⟨[22,11,10],0x6,0x10,32⟩,
  ⟨[22,11,11],0x6,0x10,33⟩,
  ⟨[22,12,8],0x7,0x10,34⟩,
  ⟨[22,12,9],0x6,0x10,35⟩,
  ⟨[22,12,10],0x6,0x10,36⟩,
  ⟨[22,13,7],0x7,0x10,39⟩,
  ⟨[22,13,8],0x6,0x10,40⟩,
  ⟨[22,13,9],0x6,0x10,41⟩,
  ⟨[22,14,7],0x6,0x10,46⟩,
  ⟨[22,14,8],0x6,0x10,47⟩,
  ⟨[22,15,6],0x6,0x10,54⟩,
  ⟨[22,15,7],0x6,0x10,55⟩,
  ⟨[22,16,6],0x6,0x10,64⟩,
  ⟨[23,10,9],0x7,0x10,28⟩,
  ⟨[23,11,8],0x7,0x10,30⟩]
def gateData43 : Array RowGate := #[
  ⟨[10,10,10,9],0xc51ca,0x3006004018030020040000100000000000000000010000000000000000000000000013200fb00ae0040,219⟩,
  ⟨[10,10,10,10],0x841c9,0x180300600c0080113400400000000000000020000000000000000000000011c00f000a30040,220⟩,
  ⟨[11,10,10,9],0x851c9,0xc008990060040080001600800800000000000020000000000000000000000012700f000a30040,219⟩,
  ⟨[11,10,10,10],0x84189,0x300600c0180100200800800000000000020040000000000000000000011100e500a30040,220⟩,
  ⟨[11,11,10,9],0x841c9,0x180300600c0080100602c00800000000000000000000000000000000000011c00f000a30040,221⟩,
  ⟨[11,11,10,10],0x3188,0x30060040580200200000000000000000000000000000000ca00880030,222⟩,
  ⟨[11,11,11,8],0x841c9,0x180300602c0080001600800800000000000000000000000000000000000011c00f000a30040,223⟩,
  ⟨[11,11,11,9],0x84188,0x600c0180301600405802002000000000000000000000000000000010600da00980040,224⟩,
  ⟨[11,11,11,10],0x43188,0x18030060040580200200000000000000000000000000000000fb00da00980040,225⟩,
  ⟨[11,11,11,11],0x3148,0x600c0180b00400400000004000000000000000000000bf00880030,226⟩,
  ⟨[12,10,10,9],0x84188,0x600c0180100200005801000000000000000000000000000000000010600da00980040,219⟩,
  ⟨[12,10,10,10],0x3148,0x60040080100000000000004000000000000000000000bf00880030,220⟩,
  ⟨[12,11,10,9],0x3148,0x60040080100000000000000000000000000000000000bf00880030,221⟩,
  ⟨[12,11,10,10],0x3148,0x13000c008020020000000012e000000000000000000000bf00880030,222⟩,
  ⟨[12,11,11,8],0x3148,0x60040000100000000000000000000000000000000000bf00880030,223⟩,
  ⟨[12,11,11,9],0x3148,0x602c0080200200000000004000000000000000000000bf00880030,224⟩]
def gateData44 : Array RowGate := #[
  ⟨[12,11,11,10],0x3147,0x2580180100400400000000008000000000000000000b4007d0030,225⟩,
  ⟨[12,11,11,11],0x3147,0xc0180301600800800000008010000000000000000b4007d0030,226⟩,
  ⟨[12,12,10,9],0x3148,0x602c0080200200000000004000000000000000000000bf00880030,227⟩,
  ⟨[12,12,10,10],0x3147,0x2540180101600800000000008000000000000000000b4007d0030,228⟩,
  ⟨[12,12,11,8],0x3148,0x602c0080200200000000004000000000000000000000bf00880030,229⟩,
  ⟨[12,12,11,9],0x3147,0x2500180101600800000000008000000000000000000b4007d0030,230⟩,
  ⟨[12,12,11,10],0x3147,0xc0180301600800800000008000000000000000000b4007d0030,231⟩,
  ⟨[12,12,11,11],0x2107,0x300602c01000000008010000000000000000a9007d0030,232⟩,
  ⟨[12,12,12,8],0x3147,0x24c0180101600400000000000000000000000000000b4007d0030,233⟩,
  ⟨[12,12,12,9],0x3147,0xc0180300602c00800000008000000000000000000b4007d0030,234⟩,
  ⟨[12,12,12,10],0x2107,0x300602c01000000008010000000000000000a9007d0030,235⟩,
  ⟨[12,12,12,11],0x2106,0x12400c0180b0000000100200000000000009e00720030,236⟩,
  ⟨[12,12,12,12],0xc6,0x3002000010000000000000000620020,237⟩,
  ⟨[13,10,10,9],0x84188,0x600c0180300200405802000000000000000000000000000000000010600da00980040,219⟩,
  ⟨[13,10,10,10],0x3147,0xc0180100200000000000000000000000000000000b4007d0030,220⟩,
  ⟨[13,11,10,9],0x3147,0xc0180100200000000000000000000000000000000b4007d0030,221⟩]
def gateData45 : Array RowGate := #[
  ⟨[13,11,10,10],0x1107,0x600400000000000000000000000000000a9007d0030,222⟩,
  ⟨[13,11,11,8],0x3147,0xc0580100200000000000000000000000000000000b4007d0030,223⟩,
  ⟨[13,11,11,9],0x3147,0xc0180101600400000000000000000000000000000b4007d0030,224⟩,
  ⟨[13,11,11,10],0x1107,0x600400000000008000000000000000000a9007d0030,225⟩,
  ⟨[13,11,11,11],0x2107,0x5b00600800800000008010000000000000000a9007d0030,226⟩,
  ⟨[13,12,10,9],0x3147,0xc0180101600400000000000000000000000000000b4007d0030,227⟩,
  ⟨[13,12,10,10],0x1107,0x602c00000000008000000000000000000a9007d0030,228⟩,
  ⟨[13,12,11,8],0x3147,0xc0180101600400000000000000000000000000000b4007d0030,229⟩,
  ⟨[13,12,11,9],0x3147,0x2440180300602c00000000008000000000000000000b4007d0030,230⟩,
  ⟨[13,12,11,10],0x2107,0x5b00600800800000008000000000000000000a9007d0030,231⟩,
  ⟨[13,12,11,11],0x1107,0xae02c01000000240010000000000000000a9007d0030,232⟩,
  ⟨[13,12,12,8],0x3147,0x23c0180300600400000000000000000000000000000b4007d0030,233⟩,
  ⟨[13,12,12,9],0x2107,0x5b00600c00800000008000000000000000000a9007d0030,234⟩,
  ⟨[13,12,12,10],0x1106,0x15c058020000000100000000000000009e00720030,235⟩,
  ⟨[13,12,12,11],0xc6,0xb000000010020000000000000620020,236⟩,
  ⟨[13,12,12,12],0xc5,0x6004000020000000000000570020,237⟩]
def gateData46 : Array RowGate := #[
  ⟨[13,13,10,9],0x1107,0x602c00000000008000000000000000000a9007d0030,238⟩,
  ⟨[13,13,10,10],0x1107,0x600800800000238000000000000000000a9007d0030,239⟩,
  ⟨[13,13,11,8],0x3147,0x2340180300602c00000000000000000000000000000b4007d0030,240⟩,
  ⟨[13,13,11,9],0x2107,0x6600600c00800000008000000000000000000a9007d0030,241⟩,
  ⟨[13,13,11,10],0x2106,0xce15c058010000000000000000000000009e00720030,242⟩,
  ⟨[13,13,11,11],0x2106,0x600c058020000000100000000000000009e00720030,243⟩,
  ⟨[13,13,12,8],0x2107,0x8c00600800000000008000000000000000000a9007d0030,244⟩,
  ⟨[13,13,12,9],0x2106,0xce15c058010000000000000000000000009e00720030,245⟩,
  ⟨[13,13,12,10],0xc6,0xb000000010000000000000000620020,246⟩,
  ⟨[13,13,12,11],0xc5,0x16004000020000000000000570020,247⟩,
  ⟨[13,13,12,12],0x5,0x2000000000000010,248⟩,
  ⟨[13,13,13,7],0x2107,0x6611600800800000008000000000000000000a9007d0030,249⟩,
  ⟨[13,13,13,8],0x2106,0x114224058010000000000000000000000009e00720030,250⟩,
  ⟨[13,13,13,9],0xc6,0xb002000010000000000000000620020,251⟩,
  ⟨[13,13,13,10],0xc5,0x16004000020000000000000570020,252⟩,
  ⟨[13,13,13,11],0x5,0x2000000000000010,253⟩]
def gateData47 : Array RowGate := #[
  ⟨[13,13,13,12],0x4,0x4000000000010,254⟩,
  ⟨[13,13,13,13],0x4,0x10,255⟩,
  ⟨[14,10,10,9],0x3147,0xc0080100400000000000008000000000000000000b4007d0030,219⟩,
  ⟨[14,10,10,10],0x3147,0x2200180100400400000000008000000000000000000b4007d0030,220⟩,
  ⟨[14,11,10,9],0x3147,0x21c0180101600400000000008000000000000000000b4007d0030,221⟩,
  ⟨[14,11,10,10],0x1107,0x600800000000000000000000000000000a9007d0030,222⟩,
  ⟨[14,11,11,8],0x3147,0xc0580100400400000000000000000000000000000b4007d0030,223⟩,
  ⟨[14,11,11,9],0x3147,0xc0180101600800000000000000000000000000000b4007d0030,224⟩,
  ⟨[14,11,11,10],0x1107,0x600800800000008000000000000000000a9007d0030,225⟩,
  ⟨[14,11,11,11],0x5,0x10,226⟩,
  ⟨[14,12,10,9],0x3147,0xc0180101600800800000000000000000000000000b4007d0030,227⟩,
  ⟨[14,12,10,10],0x1107,0x602c00800000008000000000000000000a9007d0030,228⟩,
  ⟨[14,12,11,8],0x3147,0xc0180101600800000000000000000000000000000b4007d0030,229⟩,
  ⟨[14,12,11,9],0x3147,0x2180180300602c00800000008000000000000000000b4007d0030,230⟩,
  ⟨[14,12,11,10],0x5,0x10,231⟩,
  ⟨[14,12,11,11],0x5,0x10,232⟩]
def gateData48 : Array RowGate := #[
  ⟨[14,12,12,8],0x3147,0x1940180300602c00800000000000000000000000000b4007d0030,233⟩,
  ⟨[14,12,12,9],0x5,0x10,234⟩,
  ⟨[14,12,12,10],0x5,0x10,235⟩,
  ⟨[14,12,12,11],0x5,0x2000000000000010,236⟩,
  ⟨[14,12,12,12],0x5,0x2000000000000010,237⟩,
  ⟨[14,13,10,9],0x1107,0x602c00800000008000000000000000000a9007d0030,238⟩,
  ⟨[14,13,10,10],0x5,0x10,239⟩,
  ⟨[14,13,11,8],0x3147,0x1940180300602c00800000000000000000000000000b4007d0030,240⟩,
  ⟨[14,13,11,9],0x5,0x10,241⟩,
  ⟨[14,13,11,10],0x5,0x10,242⟩,
  ⟨[14,13,11,11],0x5,0x10,243⟩,
  ⟨[14,13,12,8],0x5,0x10,244⟩,
  ⟨[14,13,12,9],0x5,0x10,245⟩,
  ⟨[14,13,12,10],0x5,0x10,246⟩,
  ⟨[14,13,12,11],0x5,0x2000000000000010,247⟩,
  ⟨[14,13,12,12],0x4,0x10,248⟩]
def gateData49 : Array RowGate := #[
  ⟨[14,13,13,7],0x5,0x10,249⟩,
  ⟨[14,13,13,8],0x5,0x10,250⟩,
  ⟨[14,13,13,9],0x5,0x10,251⟩,
  ⟨[14,13,13,10],0x5,0x2000000000000010,252⟩,
  ⟨[14,13,13,11],0x4,0x10,253⟩,
  ⟨[14,13,13,12],0x4,0x4000000000010,254⟩,
  ⟨[14,13,13,13],0x4,0x4000000000010,255⟩,
  ⟨[14,14,10,9],0x5,0x10,256⟩,
  ⟨[14,14,10,10],0x5,0x10,257⟩,
  ⟨[14,14,11,8],0x5,0x10,258⟩,
  ⟨[14,14,11,9],0x5,0x10,259⟩,
  ⟨[14,14,11,10],0x5,0x10,260⟩,
  ⟨[14,14,11,11],0x5,0x2000000000000010,261⟩,
  ⟨[14,14,12,8],0x5,0x10,262⟩,
  ⟨[14,14,12,9],0x5,0x10,263⟩,
  ⟨[14,14,12,10],0x5,0x2000000000000010,264⟩]
def gateData50 : Array RowGate := #[
  ⟨[14,14,12,11],0x4,0x10,265⟩,
  ⟨[14,14,12,12],0x4,0x4000000000010,266⟩,
  ⟨[14,14,13,7],0x5,0x10,267⟩,
  ⟨[14,14,13,8],0x5,0x10,268⟩,
  ⟨[14,14,13,9],0x5,0x2000000000000010,269⟩,
  ⟨[14,14,13,10],0x4,0x10,270⟩,
  ⟨[14,14,13,11],0x4,0x4000000000010,271⟩,
  ⟨[14,14,13,12],0x4,0x4000000000010,272⟩,
  ⟨[14,14,13,13],0x4,0x4000000000010,273⟩,
  ⟨[14,14,14,7],0x5,0x10,274⟩,
  ⟨[14,14,14,8],0x5,0x10,275⟩,
  ⟨[14,14,14,9],0x4,0x10,276⟩,
  ⟨[14,14,14,10],0x4,0x10,277⟩,
  ⟨[14,14,14,11],0x4,0x4000000000010,278⟩,
  ⟨[14,14,14,12],0x4,0x4000000000010,279⟩,
  ⟨[14,14,14,13],0x4,0x4000000000010,280⟩]
def gateData51 : Array RowGate := #[
  ⟨[14,14,14,14],0x3,0x10,281⟩,
  ⟨[15,10,10,9],0x6,0x10,219⟩,
  ⟨[15,10,10,10],0x6,0x10,220⟩,
  ⟨[15,11,10,9],0x6,0x10,221⟩,
  ⟨[15,11,10,10],0x6,0x10,222⟩,
  ⟨[15,11,11,8],0x6,0x10,223⟩,
  ⟨[15,11,11,9],0x6,0x10,224⟩,
  ⟨[15,11,11,10],0x5,0x10,225⟩,
  ⟨[15,11,11,11],0x5,0x10,226⟩,
  ⟨[15,12,10,9],0x6,0x10,227⟩,
  ⟨[15,12,10,10],0x5,0x10,228⟩,
  ⟨[15,12,11,8],0x6,0x10,229⟩,
  ⟨[15,12,11,9],0x5,0x10,230⟩,
  ⟨[15,12,11,10],0x5,0x10,231⟩,
  ⟨[15,12,11,11],0x5,0x10,232⟩,
  ⟨[15,12,12,8],0x5,0x10,233⟩]
def gateData52 : Array RowGate := #[
  ⟨[15,12,12,9],0x5,0x10,234⟩,
  ⟨[15,12,12,10],0x5,0x10,235⟩,
  ⟨[15,12,12,11],0x5,0x2000000000000010,236⟩,
  ⟨[15,12,12,12],0x4,0x10,237⟩,
  ⟨[15,13,10,9],0x5,0x10,238⟩,
  ⟨[15,13,10,10],0x5,0x10,239⟩,
  ⟨[15,13,11,8],0x5,0x10,240⟩,
  ⟨[15,13,11,9],0x5,0x10,241⟩,
  ⟨[15,13,11,10],0x5,0x10,242⟩,
  ⟨[15,13,11,11],0x5,0x10,243⟩,
  ⟨[15,13,12,8],0x5,0x10,244⟩,
  ⟨[15,13,12,9],0x5,0x10,245⟩,
  ⟨[15,13,12,10],0x5,0x10,246⟩,
  ⟨[15,13,12,11],0x4,0x10,247⟩,
  ⟨[15,13,12,12],0x4,0x10,248⟩,
  ⟨[15,13,13,7],0x5,0x10,249⟩]
def gateData53 : Array RowGate := #[
  ⟨[15,13,13,8],0x5,0x10,250⟩,
  ⟨[15,13,13,9],0x5,0x10,251⟩,
  ⟨[15,13,13,10],0x4,0x10,252⟩,
  ⟨[15,13,13,11],0x4,0x10,253⟩,
  ⟨[15,13,13,12],0x4,0x4000000000010,254⟩,
  ⟨[15,13,13,13],0x4,0x4000000000010,255⟩,
  ⟨[15,14,10,9],0x5,0x10,256⟩,
  ⟨[15,14,10,10],0x5,0x10,257⟩,
  ⟨[15,14,11,8],0x5,0x10,258⟩,
  ⟨[15,14,11,9],0x5,0x10,259⟩,
  ⟨[15,14,11,10],0x5,0x10,260⟩,
  ⟨[15,14,11,11],0x4,0x10,261⟩,
  ⟨[15,14,12,8],0x5,0x10,262⟩,
  ⟨[15,14,12,9],0x5,0x10,263⟩,
  ⟨[15,14,12,10],0x4,0x10,264⟩,
  ⟨[15,14,12,11],0x4,0x10,265⟩]
def gateData54 : Array RowGate := #[
  ⟨[15,14,12,12],0x4,0x4000000000010,266⟩,
  ⟨[15,14,13,7],0x5,0x10,267⟩,
  ⟨[15,14,13,8],0x5,0x10,268⟩,
  ⟨[15,14,13,9],0x4,0x10,269⟩,
  ⟨[15,14,13,10],0x4,0x10,270⟩,
  ⟨[15,14,13,11],0x4,0x4000000000010,271⟩,
  ⟨[15,14,13,12],0x4,0x4000000000010,272⟩,
  ⟨[15,14,13,13],0x4,0x4000000000010,273⟩,
  ⟨[15,14,14,7],0x5,0x10,274⟩,
  ⟨[15,14,14,8],0x4,0x10,275⟩,
  ⟨[15,14,14,9],0x4,0x10,276⟩,
  ⟨[15,14,14,10],0x4,0x10,277⟩,
  ⟨[15,14,14,11],0x4,0x4000000000010,278⟩,
  ⟨[15,14,14,12],0x4,0x4000000000010,279⟩,
  ⟨[15,14,14,13],0x3,0x10,280⟩,
  ⟨[15,14,14,14],0x3,0x10,281⟩]
def gateData55 : Array RowGate := #[
  ⟨[15,15,10,9],0x5,0x10,282⟩,
  ⟨[15,15,10,10],0x5,0x10,283⟩,
  ⟨[15,15,11,8],0x5,0x10,284⟩,
  ⟨[15,15,11,9],0x5,0x10,285⟩,
  ⟨[15,15,11,10],0x4,0x10,286⟩,
  ⟨[15,15,11,11],0x4,0x10,287⟩,
  ⟨[15,15,12,8],0x5,0x10,288⟩,
  ⟨[15,15,12,9],0x4,0x10,289⟩,
  ⟨[15,15,12,10],0x4,0x10,290⟩,
  ⟨[15,15,12,11],0x4,0x10,291⟩,
  ⟨[15,15,12,12],0x4,0x4000000000010,292⟩,
  ⟨[15,15,13,7],0x5,0x10,293⟩,
  ⟨[15,15,13,8],0x4,0x10,294⟩,
  ⟨[15,15,13,9],0x4,0x10,295⟩,
  ⟨[15,15,13,10],0x4,0x4000000000010,296⟩,
  ⟨[15,15,13,11],0x4,0x4000000000010,297⟩]
def gateData56 : Array RowGate := #[
  ⟨[15,15,13,12],0x4,0x4000000000010,298⟩,
  ⟨[15,15,13,13],0x3,0x8000000010,299⟩,
  ⟨[15,15,14,7],0x4,0x10,300⟩,
  ⟨[15,15,14,8],0x4,0x10,301⟩,
  ⟨[15,15,14,9],0x4,0x10,302⟩,
  ⟨[15,15,14,10],0x4,0x4000000000010,303⟩,
  ⟨[15,15,14,11],0x4,0x4000000000010,304⟩,
  ⟨[15,15,14,12],0x3,0x8000000010,305⟩,
  ⟨[15,15,14,13],0x3,0x10,306⟩,
  ⟨[15,15,14,14],0x3,0x8000000010,307⟩,
  ⟨[15,15,15,6],0x4,0x10,308⟩,
  ⟨[15,15,15,7],0x4,0x10,309⟩,
  ⟨[15,15,15,8],0x4,0x10,310⟩,
  ⟨[15,15,15,9],0x4,0x4000000000010,311⟩,
  ⟨[15,15,15,10],0x4,0x4000000000010,312⟩,
  ⟨[15,15,15,11],0x3,0x10,313⟩]
def gateData57 : Array RowGate := #[
  ⟨[15,15,15,12],0x3,0x10,314⟩,
  ⟨[15,15,15,13],0x3,0x8000000010,315⟩,
  ⟨[16,10,10,9],0x6,0x10,219⟩,
  ⟨[16,10,10,10],0x6,0x10,220⟩,
  ⟨[16,11,10,9],0x6,0x10,221⟩,
  ⟨[16,11,10,10],0x5,0x10,222⟩,
  ⟨[16,11,11,8],0x6,0x10,223⟩,
  ⟨[16,11,11,9],0x5,0x10,224⟩,
  ⟨[16,11,11,10],0x5,0x10,225⟩,
  ⟨[16,11,11,11],0x5,0x10,226⟩,
  ⟨[16,12,10,9],0x5,0x10,227⟩,
  ⟨[16,12,10,10],0x5,0x10,228⟩,
  ⟨[16,12,11,8],0x5,0x10,229⟩,
  ⟨[16,12,11,9],0x5,0x10,230⟩,
  ⟨[16,12,11,10],0x5,0x10,231⟩,
  ⟨[16,12,11,11],0x5,0x2000000000000010,232⟩]
def gateData58 : Array RowGate := #[
  ⟨[16,12,12,8],0x5,0x10,233⟩,
  ⟨[16,12,12,9],0x5,0x10,234⟩,
  ⟨[16,12,12,10],0x5,0x2000000000000010,235⟩,
  ⟨[16,12,12,11],0x4,0x10,236⟩,
  ⟨[16,12,12,12],0x4,0x4000000000010,237⟩,
  ⟨[16,13,10,9],0x5,0x10,238⟩,
  ⟨[16,13,10,10],0x5,0x10,239⟩,
  ⟨[16,13,11,8],0x5,0x10,240⟩,
  ⟨[16,13,11,9],0x5,0x10,241⟩,
  ⟨[16,13,11,10],0x5,0x10,242⟩,
  ⟨[16,13,11,11],0x4,0x10,243⟩,
  ⟨[16,13,12,8],0x5,0x10,244⟩,
  ⟨[16,13,12,9],0x5,0x10,245⟩,
  ⟨[16,13,12,10],0x4,0x10,246⟩,
  ⟨[16,13,12,11],0x4,0x10,247⟩,
  ⟨[16,13,12,12],0x4,0x10,248⟩]
def gateData59 : Array RowGate := #[
  ⟨[16,13,13,7],0x5,0x10,249⟩,
  ⟨[16,13,13,8],0x5,0x10,250⟩,
  ⟨[16,13,13,9],0x4,0x10,251⟩,
  ⟨[16,13,13,10],0x4,0x4000000000010,252⟩,
  ⟨[16,13,13,11],0x4,0x10,253⟩,
  ⟨[16,13,13,12],0x4,0x4000000000010,254⟩,
  ⟨[16,13,13,13],0x4,0x4000000000010,255⟩,
  ⟨[16,14,10,9],0x5,0x10,256⟩,
  ⟨[16,14,10,10],0x5,0x2000000000000010,257⟩,
  ⟨[16,14,11,8],0x5,0x10,258⟩,
  ⟨[16,14,11,9],0x5,0x2000000000000010,259⟩,
  ⟨[16,14,11,10],0x4,0x10,260⟩,
  ⟨[16,14,11,11],0x4,0x10,261⟩,
  ⟨[16,14,12,8],0x5,0x10,262⟩,
  ⟨[16,14,12,9],0x4,0x10,263⟩,
  ⟨[16,14,12,10],0x4,0x10,264⟩]
def gateData60 : Array RowGate := #[
  ⟨[16,14,12,11],0x4,0x10,265⟩,
  ⟨[16,14,12,12],0x4,0x4000000000010,266⟩,
  ⟨[16,14,13,7],0x5,0x10,267⟩,
  ⟨[16,14,13,8],0x4,0x10,268⟩,
  ⟨[16,14,13,9],0x4,0x10,269⟩,
  ⟨[16,14,13,10],0x4,0x10,270⟩,
  ⟨[16,14,13,11],0x4,0x4000000000010,271⟩,
  ⟨[16,14,13,12],0x4,0x4000000000010,272⟩,
  ⟨[16,14,13,13],0x3,0x10,273⟩,
  ⟨[16,14,14,7],0x4,0x10,274⟩,
  ⟨[16,14,14,8],0x4,0x10,275⟩,
  ⟨[16,14,14,9],0x4,0x10,276⟩,
  ⟨[16,14,14,10],0x4,0x10,277⟩,
  ⟨[16,14,14,11],0x4,0x4000000000010,278⟩,
  ⟨[16,14,14,12],0x3,0x10,279⟩,
  ⟨[16,15,10,9],0x5,0x10,282⟩]
def gateData61 : Array RowGate := #[
  ⟨[16,15,10,10],0x4,0x10,283⟩,
  ⟨[16,15,11,8],0x5,0x10,284⟩,
  ⟨[16,15,11,9],0x4,0x10,285⟩,
  ⟨[16,15,11,10],0x4,0x10,286⟩,
  ⟨[16,15,11,11],0x4,0x10,287⟩,
  ⟨[16,15,12,8],0x4,0x10,288⟩,
  ⟨[16,15,12,9],0x4,0x10,289⟩,
  ⟨[16,15,12,10],0x4,0x10,290⟩,
  ⟨[16,15,12,11],0x4,0x10,291⟩,
  ⟨[16,15,12,12],0x4,0x4000000000010,292⟩,
  ⟨[16,15,13,7],0x4,0x10,293⟩,
  ⟨[16,15,13,8],0x4,0x10,294⟩,
  ⟨[16,15,13,9],0x4,0x10,295⟩,
  ⟨[16,15,13,10],0x4,0x4000000000010,296⟩,
  ⟨[16,15,13,11],0x4,0x4000000000010,297⟩,
  ⟨[16,15,13,12],0x3,0x10,298⟩]
def gateData62 : Array RowGate := #[
  ⟨[16,15,14,7],0x4,0x10,300⟩,
  ⟨[16,15,14,8],0x4,0x10,301⟩,
  ⟨[16,15,14,9],0x4,0x10,302⟩,
  ⟨[16,15,14,10],0x4,0x10a000000000010,303⟩,
  ⟨[16,15,14,11],0x3,0x10,304⟩,
  ⟨[16,15,15,6],0x4,0x10,308⟩,
  ⟨[16,15,15,7],0x4,0x10,309⟩,
  ⟨[16,15,15,8],0x4,0x10,310⟩,
  ⟨[16,15,15,9],0x4,0x4000000000010,311⟩,
  ⟨[16,15,15,10],0x3,0x10,312⟩,
  ⟨[16,16,10,9],0x4,0x10,318⟩,
  ⟨[16,16,10,10],0x4,0x4000000000010,319⟩,
  ⟨[16,16,11,8],0x4,0x10,320⟩,
  ⟨[16,16,11,9],0x4,0x10,321⟩,
  ⟨[16,16,11,10],0x4,0x10,322⟩,
  ⟨[16,16,11,11],0x4,0x10,323⟩]
def gateData63 : Array RowGate := #[
  ⟨[16,16,12,8],0x4,0x10,324⟩,
  ⟨[16,16,12,9],0x4,0x10,325⟩,
  ⟨[16,16,12,10],0x4,0x10,326⟩,
  ⟨[16,16,12,11],0x4,0x4000000000010,327⟩,
  ⟨[16,16,12,12],0x3,0x10,328⟩,
  ⟨[16,16,13,7],0x4,0x10,329⟩,
  ⟨[16,16,13,8],0x4,0x10,330⟩,
  ⟨[16,16,13,9],0x4,0x10,331⟩,
  ⟨[16,16,13,10],0x4,0x4000000000010,332⟩,
  ⟨[16,16,13,11],0x3,0x10,333⟩,
  ⟨[16,16,14,7],0x4,0x10,336⟩,
  ⟨[16,16,14,8],0x4,0x10,337⟩,
  ⟨[16,16,14,9],0x4,0x10,338⟩,
  ⟨[16,16,14,10],0x3,0x10,339⟩,
  ⟨[16,16,15,6],0x4,0x10,344⟩,
  ⟨[16,16,15,7],0x4,0x10,345⟩]
def gateData64 : Array RowGate := #[
  ⟨[16,16,15,8],0x4,0x10,346⟩,
  ⟨[16,16,15,9],0x3,0x10,347⟩,
  ⟨[16,16,16,6],0x4,0x10,354⟩,
  ⟨[16,16,16,7],0x4,0x10,355⟩,
  ⟨[16,16,16,8],0x3,0x10,356⟩,
  ⟨[17,10,10,9],0x6,0x10,219⟩,
  ⟨[17,10,10,10],0x5,0x10,220⟩,
  ⟨[17,11,10,9],0x5,0x10,221⟩,
  ⟨[17,11,10,10],0x5,0x10,222⟩,
  ⟨[17,11,11,8],0x5,0x10,223⟩,
  ⟨[17,11,11,9],0x5,0x10,224⟩,
  ⟨[17,11,11,10],0x5,0x10,225⟩,
  ⟨[17,11,11,11],0x5,0x10,226⟩,
  ⟨[17,12,10,9],0x5,0x10,227⟩,
  ⟨[17,12,10,10],0x5,0x10,228⟩,
  ⟨[17,12,11,8],0x5,0x10,229⟩]
def gateData65 : Array RowGate := #[
  ⟨[17,12,11,9],0x5,0x10,230⟩,
  ⟨[17,12,11,10],0x5,0x10,231⟩,
  ⟨[17,12,11,11],0x4,0x10,232⟩,
  ⟨[17,12,12,8],0x5,0x10,233⟩,
  ⟨[17,12,12,9],0x5,0x10,234⟩,
  ⟨[17,12,12,10],0x4,0x10,235⟩,
  ⟨[17,12,12,11],0x4,0x10,236⟩,
  ⟨[17,12,12,12],0x4,0x4000000000010,237⟩,
  ⟨[17,13,10,9],0x5,0x10,238⟩,
  ⟨[17,13,10,10],0x5,0x10,239⟩,
  ⟨[17,13,11,8],0x5,0x10,240⟩,
  ⟨[17,13,11,9],0x5,0x10,241⟩,
  ⟨[17,13,11,10],0x4,0x10,242⟩,
  ⟨[17,13,11,11],0x4,0x10,243⟩,
  ⟨[17,13,12,8],0x5,0x10,244⟩,
  ⟨[17,13,12,9],0x4,0x10,245⟩]
def gateData66 : Array RowGate := #[
  ⟨[17,13,12,10],0x4,0x10,246⟩,
  ⟨[17,13,12,11],0x4,0x10,247⟩,
  ⟨[17,13,12,12],0x4,0x10,248⟩,
  ⟨[17,13,13,7],0x5,0x10,249⟩,
  ⟨[17,13,13,8],0x4,0x10,250⟩,
  ⟨[17,13,13,9],0x4,0x10,251⟩,
  ⟨[17,13,13,10],0x4,0x4000000000010,252⟩,
  ⟨[17,13,13,11],0x4,0x10,253⟩,
  ⟨[17,14,10,9],0x5,0x10,256⟩,
  ⟨[17,14,10,10],0x4,0x10,257⟩,
  ⟨[17,14,11,8],0x5,0x10,258⟩,
  ⟨[17,14,11,9],0x4,0x10,259⟩,
  ⟨[17,14,11,10],0x4,0x10,260⟩,
  ⟨[17,14,11,11],0x4,0x10,261⟩,
  ⟨[17,14,12,8],0x4,0x10,262⟩,
  ⟨[17,14,12,9],0x4,0x10,263⟩]
def gateData67 : Array RowGate := #[
  ⟨[17,14,12,10],0x4,0x10,264⟩,
  ⟨[17,14,12,11],0x4,0x10,265⟩,
  ⟨[17,14,13,7],0x4,0x10,267⟩,
  ⟨[17,14,13,8],0x4,0x10,268⟩,
  ⟨[17,14,13,9],0x4,0x10,269⟩,
  ⟨[17,14,13,10],0x4,0x10,270⟩,
  ⟨[17,14,14,7],0x4,0x10,274⟩,
  ⟨[17,14,14,8],0x4,0x10,275⟩,
  ⟨[17,14,14,9],0x4,0x10,276⟩,
  ⟨[17,15,10,9],0x4,0x10,282⟩,
  ⟨[17,15,10,10],0x4,0x10,283⟩,
  ⟨[17,15,11,8],0x4,0x10,284⟩,
  ⟨[17,15,11,9],0x4,0x10,285⟩,
  ⟨[17,15,11,10],0x4,0x10,286⟩,
  ⟨[17,15,11,11],0x4,0x10,287⟩,
  ⟨[17,15,12,8],0x4,0x10,288⟩]
def gateData68 : Array RowGate := #[
  ⟨[17,15,12,9],0x4,0x10,289⟩,
  ⟨[17,15,12,10],0x4,0x10,290⟩,
  ⟨[17,15,13,7],0x4,0x10,293⟩,
  ⟨[17,15,13,8],0x4,0x10,294⟩,
  ⟨[17,15,13,9],0x4,0x10,295⟩,
  ⟨[17,15,14,7],0x4,0x10,300⟩,
  ⟨[17,15,14,8],0x4,0x10,301⟩,
  ⟨[17,15,15,6],0x4,0x10,308⟩,
  ⟨[17,15,15,7],0x4,0x10,309⟩,
  ⟨[17,16,10,9],0x4,0x10,318⟩,
  ⟨[17,16,10,10],0x4,0x4000000000010,319⟩,
  ⟨[17,16,11,8],0x4,0x10,320⟩,
  ⟨[17,16,11,9],0x4,0x10,321⟩,
  ⟨[17,16,11,10],0x4,0x10,322⟩,
  ⟨[17,16,12,8],0x4,0x10,324⟩,
  ⟨[17,16,12,9],0x4,0x10,325⟩]
def gateData69 : Array RowGate := #[
  ⟨[17,16,13,7],0x4,0x10,329⟩,
  ⟨[17,16,13,8],0x4,0x10,330⟩,
  ⟨[17,16,14,7],0x4,0x10,336⟩,
  ⟨[17,16,15,6],0x4,0x10,344⟩,
  ⟨[17,17,10,9],0x4,0x10,365⟩,
  ⟨[17,17,10,10],0x4,0x10,366⟩,
  ⟨[17,17,11,8],0x4,0x10,367⟩,
  ⟨[17,17,11,9],0x4,0x10,368⟩,
  ⟨[17,17,12,8],0x4,0x10,371⟩,
  ⟨[17,17,13,7],0x4,0x10,376⟩,
  ⟨[18,10,10,9],0x5,0x10,219⟩,
  ⟨[18,10,10,10],0x5,0x10,220⟩,
  ⟨[18,11,10,9],0x5,0x10,221⟩,
  ⟨[18,11,10,10],0x5,0x10,222⟩,
  ⟨[18,11,11,8],0x5,0x10,223⟩,
  ⟨[18,11,11,9],0x5,0x10,224⟩]
def gateData70 : Array RowGate := #[
  ⟨[18,11,11,10],0x5,0x10,225⟩,
  ⟨[18,11,11,11],0x4,0x10,226⟩,
  ⟨[18,12,10,9],0x5,0x10,227⟩,
  ⟨[18,12,10,10],0x5,0x10,228⟩,
  ⟨[18,12,11,8],0x5,0x10,229⟩,
  ⟨[18,12,11,9],0x5,0x10,230⟩,
  ⟨[18,12,11,10],0x4,0x10,231⟩,
  ⟨[18,12,11,11],0x4,0x10,232⟩,
  ⟨[18,12,12,8],0x5,0x10,233⟩,
  ⟨[18,12,12,9],0x4,0x10,234⟩,
  ⟨[18,12,12,10],0x4,0x10,235⟩,
  ⟨[18,13,10,9],0x5,0x10,238⟩,
  ⟨[18,13,10,10],0x4,0x10,239⟩,
  ⟨[18,13,11,8],0x5,0x10,240⟩,
  ⟨[18,13,11,9],0x4,0x10,241⟩,
  ⟨[18,13,11,10],0x4,0x10,242⟩]
def gateData71 : Array RowGate := #[
  ⟨[18,13,12,8],0x4,0x10,244⟩,
  ⟨[18,13,12,9],0x4,0x10,245⟩,
  ⟨[18,13,13,7],0x4,0x10,249⟩,
  ⟨[18,13,13,8],0x4,0x10,250⟩,
  ⟨[18,14,10,9],0x4,0x10,256⟩,
  ⟨[18,14,10,10],0x4,0x10,257⟩,
  ⟨[18,14,11,8],0x4,0x10,258⟩,
  ⟨[18,14,11,9],0x4,0x10,259⟩,
  ⟨[18,14,12,8],0x4,0x10,262⟩,
  ⟨[18,14,13,7],0x4,0x10,267⟩,
  ⟨[18,15,10,9],0x4,0x10,282⟩,
  ⟨[18,15,11,8],0x4,0x10,284⟩,
  ⟨[19,10,10,9],0x5,0x10,219⟩,
  ⟨[19,10,10,10],0x5,0x10,220⟩,
  ⟨[19,11,10,9],0x5,0x10,221⟩,
  ⟨[19,11,10,10],0x5,0x10,222⟩]
def gateData72 : Array RowGate := #[
  ⟨[19,11,11,8],0x5,0x10,223⟩,
  ⟨[19,11,11,9],0x5,0x10,224⟩,
  ⟨[19,12,10,9],0x5,0x10,227⟩,
  ⟨[19,12,11,8],0x5,0x10,229⟩,
  ⟨[10,10,10,10,9],0xc6,0x310620c4020040080100200400620020,688⟩,
  ⟨[10,10,10,10,10],0xc5,0x920c4188040080100200400570020,689⟩,
  ⟨[11,10,10,10,9],0xc6,0x310621380c0180080100200400620020,688⟩,
  ⟨[11,10,10,10,10],0xc5,0x920c4188180080100200400570020,689⟩,
  ⟨[11,11,10,10,9],0xc5,0x920c4188180080100200400570020,690⟩,
  ⟨[11,11,10,10,10],0x85,0xc4188180080100200400570020,691⟩,
  ⟨[11,11,11,10,9],0xc5,0x920c4188180080100200400570020,692⟩,
  ⟨[11,11,11,10,10],0x84,0x2483103001002004004c0020,693⟩,
  ⟨[11,11,11,11,8],0xc5,0x920c4188180080100200400570020,694⟩,
  ⟨[11,11,11,11,9],0x84,0x1883100801002004004c0020,695⟩,
  ⟨[11,11,11,11,10],0x84,0x2483100801002004004c0020,696⟩,
  ⟨[11,11,11,11,11],0x44,0x3103001002004004c0020,697⟩]
def gateData73 : Array RowGate := #[
  ⟨[12,10,10,10,9],0x85,0x138270180080100200400570020,688⟩,
  ⟨[12,10,10,10,10],0x85,0x210270180080100200400570020,689⟩,
  ⟨[12,11,10,10,9],0x85,0x138270180080100200400570020,690⟩,
  ⟨[12,11,10,10,10],0x4,0x8010020040010,691⟩,
  ⟨[12,11,11,10,9],0x4,0x8010020040010,692⟩,
  ⟨[12,11,11,10,10],0x4,0x30010020040010,693⟩,
  ⟨[12,11,11,11,8],0x4,0x8010020040010,694⟩,
  ⟨[12,11,11,11,9],0x4,0x8010020040010,695⟩,
  ⟨[12,11,11,11,10],0x4,0x30010020040010,696⟩,
  ⟨[12,11,11,11,11],0x3,0x10020040010,697⟩,
  ⟨[12,12,10,10,9],0x4,0x8010020040010,698⟩,
  ⟨[12,12,10,10,10],0x4,0x30010020040010,699⟩,
  ⟨[12,12,11,10,9],0x4,0x30010020040010,700⟩,
  ⟨[12,12,11,10,10],0x4,0x30010020040010,701⟩,
  ⟨[12,12,11,11,8],0x4,0x30010020040010,702⟩,
  ⟨[12,12,11,11,9],0x4,0x30010020040010,703⟩]
def gateData74 : Array RowGate := #[
  ⟨[12,12,11,11,10],0x3,0x10020040010,704⟩,
  ⟨[12,12,11,11,11],0x3,0x10020040010,705⟩,
  ⟨[12,12,12,10,9],0x4,0x30010020040010,706⟩,
  ⟨[12,12,12,10,10],0x3,0x10020040010,707⟩,
  ⟨[12,12,12,11,8],0x4,0x30010020040010,708⟩,
  ⟨[12,12,12,11,9],0x3,0x10020040010,709⟩,
  ⟨[12,12,12,11,10],0x3,0x10020040010,710⟩,
  ⟨[12,12,12,11,11],0x3,0x10020040010,711⟩,
  ⟨[12,12,12,12,8],0x3,0x10020040010,712⟩,
  ⟨[12,12,12,12,9],0x3,0x10020040010,713⟩,
  ⟨[12,12,12,12,10],0x3,0x10020040010,714⟩,
  ⟨[12,12,12,12,11],0x3,0x10020040010,715⟩,
  ⟨[12,12,12,12,12],0x3,0x60020040010,716⟩,
  ⟨[13,10,10,10,9],0x4,0x8010020040010,688⟩,
  ⟨[13,10,10,10,10],0x4,0x8010020040010,689⟩,
  ⟨[13,11,10,10,9],0x4,0x8010020040010,690⟩]
def gateData75 : Array RowGate := #[
  ⟨[13,11,10,10,10],0x4,0x8010020040010,691⟩,
  ⟨[13,11,11,10,9],0x4,0x8010020040010,692⟩,
  ⟨[13,11,11,10,10],0x4,0x30010020040010,693⟩,
  ⟨[13,11,11,11,8],0x4,0x8010020040010,694⟩,
  ⟨[13,11,11,11,9],0x4,0x8010020040010,695⟩,
  ⟨[13,11,11,11,10],0x3,0x10020040010,696⟩,
  ⟨[13,11,11,11,11],0x3,0x10020040010,697⟩,
  ⟨[13,12,10,10,9],0x4,0x8010020040010,698⟩,
  ⟨[13,12,10,10,10],0x4,0x30010020040010,699⟩,
  ⟨[13,12,11,10,9],0x4,0x30010020040010,700⟩,
  ⟨[13,12,11,10,10],0x3,0x10020040010,701⟩,
  ⟨[13,12,11,11,8],0x4,0x30010020040010,702⟩,
  ⟨[13,12,11,11,9],0x3,0x10020040010,703⟩,
  ⟨[13,12,11,11,10],0x3,0x10020040010,704⟩,
  ⟨[13,12,11,11,11],0x3,0x10020040010,705⟩,
  ⟨[13,12,12,10,9],0x3,0x10020040010,706⟩]
def gateData76 : Array RowGate := #[
  ⟨[13,12,12,10,10],0x3,0x10020040010,707⟩,
  ⟨[13,12,12,11,8],0x3,0x10020040010,708⟩,
  ⟨[13,12,12,11,9],0x3,0x10020040010,709⟩,
  ⟨[13,12,12,11,10],0x3,0x10020040010,710⟩,
  ⟨[13,12,12,11,11],0x3,0x10020040010,711⟩,
  ⟨[13,12,12,12,8],0x3,0x10020040010,712⟩,
  ⟨[13,12,12,12,9],0x3,0x10020040010,713⟩,
  ⟨[13,12,12,12,10],0x3,0x10020040010,714⟩,
  ⟨[13,12,12,12,11],0x3,0x10020040010,715⟩,
  ⟨[13,12,12,12,12],0x3,0x60020040010,716⟩,
  ⟨[13,13,10,10,9],0x4,0x8010020040010,717⟩,
  ⟨[13,13,10,10,10],0x3,0x10020040010,718⟩,
  ⟨[13,13,11,10,9],0x3,0x10020040010,719⟩,
  ⟨[13,13,11,10,10],0x3,0x60020040010,720⟩,
  ⟨[13,13,11,11,8],0x3,0x10020040010,721⟩,
  ⟨[13,13,11,11,9],0x3,0x10020040010,722⟩]
def gateData77 : Array RowGate := #[
  ⟨[13,13,11,11,10],0x3,0x60020040010,723⟩,
  ⟨[13,13,11,11,11],0x3,0x10020040010,724⟩,
  ⟨[13,13,12,10,9],0x3,0x10020040010,725⟩,
  ⟨[13,13,12,10,10],0x3,0x60020040010,726⟩,
  ⟨[13,13,12,11,8],0x3,0x10020040010,727⟩,
  ⟨[13,13,12,11,9],0x3,0x10020040010,728⟩,
  ⟨[13,13,12,11,10],0x3,0x10020040010,729⟩,
  ⟨[13,13,12,11,11],0x3,0x60020040010,730⟩,
  ⟨[13,13,12,12,8],0x3,0x10020040010,731⟩,
  ⟨[13,13,12,12,9],0x3,0x10020040010,732⟩,
  ⟨[13,13,12,12,10],0x3,0x20c020040010,733⟩,
  ⟨[13,13,12,12,11],0x3,0x60020040010,734⟩,
  ⟨[13,13,12,12,12],0x2,0x20040010,735⟩,
  ⟨[13,13,13,10,9],0x3,0x60020040010,736⟩,
  ⟨[13,13,13,10,10],0x3,0x60020040010,737⟩,
  ⟨[13,13,13,11,8],0x3,0x10020040010,738⟩]
def gateData78 : Array RowGate := #[
  ⟨[13,13,13,11,9],0x3,0x10020040010,739⟩,
  ⟨[13,13,13,11,10],0x3,0x10020040010,740⟩,
  ⟨[13,13,13,11,11],0x3,0x10020040010,741⟩,
  ⟨[13,13,13,12,8],0x3,0x10020040010,742⟩,
  ⟨[13,13,13,12,9],0x3,0x10020040010,743⟩,
  ⟨[13,13,13,12,10],0x3,0x60020040010,744⟩,
  ⟨[13,13,13,12,11],0x2,0x20040010,745⟩,
  ⟨[13,13,13,13,7],0x3,0x10020040010,747⟩,
  ⟨[13,13,13,13,8],0x3,0x10020040010,748⟩,
  ⟨[13,13,13,13,9],0x3,0x60020040010,749⟩,
  ⟨[13,13,13,13,10],0x2,0x20040010,750⟩,
  ⟨[14,10,10,10,9],0x4,0x8010020040010,688⟩,
  ⟨[14,10,10,10,10],0x4,0x8010020040010,689⟩,
  ⟨[14,11,10,10,9],0x4,0x8010020040010,690⟩,
  ⟨[14,11,10,10,10],0x4,0x8010020040010,691⟩,
  ⟨[14,11,11,10,9],0x4,0x8010020040010,692⟩]
def gateData79 : Array RowGate := #[
  ⟨[14,11,11,10,10],0x3,0x10020040010,693⟩,
  ⟨[14,11,11,11,8],0x4,0x8010020040010,694⟩,
  ⟨[14,11,11,11,9],0x3,0x10020040010,695⟩,
  ⟨[14,11,11,11,10],0x3,0x10020040010,696⟩,
  ⟨[14,11,11,11,11],0x3,0x10020040010,697⟩,
  ⟨[14,12,10,10,9],0x4,0x8010020040010,698⟩,
  ⟨[14,12,10,10,10],0x3,0x10020040010,699⟩,
  ⟨[14,12,11,10,9],0x3,0x10020040010,700⟩,
  ⟨[14,12,11,10,10],0x3,0x10020040010,701⟩,
  ⟨[14,12,11,11,8],0x3,0x10020040010,702⟩,
  ⟨[14,12,11,11,9],0x3,0x10020040010,703⟩,
  ⟨[14,12,11,11,10],0x3,0x10020040010,704⟩,
  ⟨[14,12,11,11,11],0x3,0x10020040010,705⟩,
  ⟨[14,12,12,10,9],0x3,0x10020040010,706⟩,
  ⟨[14,12,12,10,10],0x3,0x10020040010,707⟩,
  ⟨[14,12,12,11,8],0x3,0x10020040010,708⟩]
def gateData80 : Array RowGate := #[
  ⟨[14,12,12,11,9],0x3,0x10020040010,709⟩,
  ⟨[14,12,12,11,10],0x3,0x10020040010,710⟩,
  ⟨[14,12,12,11,11],0x3,0x60020040010,711⟩,
  ⟨[14,12,12,12,8],0x3,0x10020040010,712⟩,
  ⟨[14,12,12,12,9],0x3,0x10020040010,713⟩,
  ⟨[14,12,12,12,10],0x3,0x60020040010,714⟩,
  ⟨[14,13,10,10,9],0x3,0x10020040010,717⟩,
  ⟨[14,13,10,10,10],0x3,0x10020040010,718⟩,
  ⟨[14,13,11,10,9],0x3,0x10020040010,719⟩,
  ⟨[14,13,11,10,10],0x3,0x60020040010,720⟩,
  ⟨[14,13,11,11,8],0x3,0x10020040010,721⟩,
  ⟨[14,13,11,11,9],0x3,0x10020040010,722⟩,
  ⟨[14,13,11,11,10],0x3,0x60020040010,723⟩,
  ⟨[14,13,11,11,11],0x3,0x60020040010,724⟩,
  ⟨[14,13,12,10,9],0x3,0x10020040010,725⟩,
  ⟨[14,13,12,10,10],0x3,0x60020040010,726⟩]
def gateData81 : Array RowGate := #[
  ⟨[14,13,12,11,8],0x3,0x10020040010,727⟩,
  ⟨[14,13,12,11,9],0x3,0x10020040010,728⟩,
  ⟨[14,13,12,11,10],0x3,0x60020040010,729⟩,
  ⟨[14,13,12,12,8],0x3,0x10020040010,731⟩,
  ⟨[14,13,12,12,9],0x3,0x60020040010,732⟩,
  ⟨[14,13,13,10,9],0x3,0x60020040010,736⟩,
  ⟨[14,13,13,10,10],0x3,0x60020040010,737⟩,
  ⟨[14,13,13,11,8],0x3,0x10020040010,738⟩,
  ⟨[14,13,13,11,9],0x3,0x60020040010,739⟩,
  ⟨[14,13,13,12,8],0x3,0x60020040010,742⟩,
  ⟨[14,13,13,13,7],0x3,0x60020040010,747⟩,
  ⟨[14,14,10,10,9],0x3,0x10020040010,754⟩,
  ⟨[14,14,10,10,10],0x3,0x10020040010,755⟩,
  ⟨[14,14,11,10,9],0x3,0x10020040010,756⟩,
  ⟨[14,14,11,10,10],0x3,0x60020040010,757⟩,
  ⟨[14,14,11,11,8],0x3,0x10020040010,758⟩]
def gateData82 : Array RowGate := #[
  ⟨[14,14,11,11,9],0x3,0x10020040010,759⟩,
  ⟨[14,14,11,11,10],0x3,0x60020040010,760⟩,
  ⟨[14,14,12,10,9],0x3,0x10020040010,762⟩,
  ⟨[14,14,12,10,10],0x3,0x60020040010,763⟩,
  ⟨[14,14,12,11,8],0x3,0x10020040010,764⟩,
  ⟨[14,14,12,11,9],0x3,0x10020040010,765⟩,
  ⟨[14,14,12,12,8],0x3,0x10020040010,768⟩,
  ⟨[14,14,13,10,9],0x3,0x60020040010,773⟩,
  ⟨[14,14,13,11,8],0x3,0x10020040010,775⟩,
  ⟨[15,10,10,10,9],0x4,0x8010020040010,688⟩,
  ⟨[15,10,10,10,10],0x4,0x30010020040010,689⟩,
  ⟨[15,11,10,10,9],0x4,0x30010020040010,690⟩,
  ⟨[15,11,10,10,10],0x3,0x10020040010,691⟩,
  ⟨[15,11,11,10,9],0x3,0x10020040010,692⟩,
  ⟨[15,11,11,10,10],0x3,0x10020040010,693⟩,
  ⟨[15,11,11,11,8],0x3,0x10020040010,694⟩]
def gateData83 : Array RowGate := #[
  ⟨[15,11,11,11,9],0x3,0x10020040010,695⟩,
  ⟨[15,11,11,11,10],0x3,0x10020040010,696⟩,
  ⟨[15,12,10,10,9],0x3,0x10020040010,698⟩,
  ⟨[15,12,10,10,10],0x3,0x10020040010,699⟩,
  ⟨[15,12,11,10,9],0x3,0x10020040010,700⟩,
  ⟨[15,12,11,10,10],0x3,0x10020040010,701⟩,
  ⟨[15,12,11,11,8],0x3,0x10020040010,702⟩,
  ⟨[15,12,11,11,9],0x3,0x10020040010,703⟩,
  ⟨[15,12,12,10,9],0x3,0x10020040010,706⟩,
  ⟨[15,12,12,11,8],0x3,0x10020040010,708⟩,
  ⟨[15,13,10,10,9],0x3,0x10020040010,717⟩,
  ⟨[15,13,10,10,10],0x3,0x10020040010,718⟩,
  ⟨[15,13,11,10,9],0x3,0x10020040010,719⟩,
  ⟨[15,13,11,11,8],0x3,0x10020040010,721⟩,
  ⟨[15,14,10,10,9],0x3,0x10020040010,754⟩,
  ⟨[16,10,10,10,9],0x4,0x8010020040010,688⟩]
def gateData84 : Array RowGate := #[
  ⟨[16,10,10,10,10],0x3,0x10020040010,689⟩,
  ⟨[16,11,10,10,9],0x3,0x10020040010,690⟩,
  ⟨[10,10,10,10,10,9],0x3,0x60020040010,1156⟩,
  ⟨[11,10,10,10,10,9],0x3,0x60020040010,1156⟩,
  ⟨[11,11,10,10,10,9],0x3,0x60020040010,1158⟩,
  ⟨[11,11,10,10,10,10],0x2,0x20040010,1159⟩,
  ⟨[11,11,11,10,10,9],0x2,0x20040010,1160⟩,
  ⟨[11,11,11,10,10,10],0x2,0xc0040010,1161⟩,
  ⟨[11,11,11,11,10,9],0x2,0x20040010,1162⟩,
  ⟨[11,11,11,11,10,10],0x2,0x20040010,1163⟩,
  ⟨[11,11,11,11,11,8],0x2,0x20040010,1164⟩,
  ⟨[11,11,11,11,11,9],0x2,0x20040010,1165⟩,
  ⟨[11,11,11,11,11,10],0x2,0x20040010,1166⟩,
  ⟨[11,11,11,11,11,11],0x2,0xc0040010,1167⟩,
  ⟨[12,10,10,10,10,9],0x3,0x60020040010,1156⟩,
  ⟨[12,10,10,10,10,10],0x2,0x20040010,1157⟩]
def gateData85 : Array RowGate := #[
  ⟨[12,11,10,10,10,9],0x2,0x20040010,1158⟩,
  ⟨[12,11,10,10,10,10],0x2,0x20040010,1159⟩,
  ⟨[12,11,11,10,10,9],0x2,0x20040010,1160⟩,
  ⟨[12,11,11,10,10,10],0x2,0xc0040010,1161⟩,
  ⟨[12,11,11,11,10,9],0x2,0x20040010,1162⟩,
  ⟨[12,11,11,11,11,8],0x2,0x20040010,1164⟩,
  ⟨[12,12,10,10,10,9],0x2,0xc0040010,1168⟩,
  ⟨[12,12,10,10,10,10],0x2,0xc0040010,1169⟩,
  ⟨[12,12,11,10,10,9],0x2,0xc0040010,1170⟩,
  ⟨[13,10,10,10,10,9],0x2,0x20040010,1156⟩,
  ⟨[14,10,10,10,10,10],0x2,0x20040010,1157⟩,
  ⟨[15,10,10,10,10,10],0x2,0x20040010,1157⟩,
  ⟨[16,10,10,10,10,10],0x2,0x20040010,1157⟩,
  ⟨[17,10,10,10,10,10],0x2,0x20040010,1157⟩,
  ⟨[18,10,10,10,10,10],0x2,0x20040010,1157⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1375
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [149,149,149,149,149,149,149,149,149,149,2,168,168,168,168,168,168,168,168,2,184,184,184,184,184,184,184,2,197,197,197,197,197,2,207,207,207,207,2,214,214,2,218,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [483,483,483,483,483,483,87,550,550,550,550,550,87,614,614,614,87,663,663,87,87,87,87,87,87,87,87,87,87,87,87,3,559,559,559,559,101,620,620,620,101,666,101,101,101,101,101,101,101,101,101,101,101,101,3,625,625,116,668,116,116,116,116,116,116,116,116,116,116,116,3,132,132,132,132,132,132,132,132,132,132,132,3,150,150,150,150,150,150,150,150,150,3,169,169,169,169,169,169,169,169,3,185,185,185,185,185,185,3,198,198,198,198,198,3,208,208,208,3,215,215,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [906,906,906,906,308,997,997,997,308,1095,308,308,308,308,308,308,308,308,308,308,54,1022,1022,344,1107,344,344,344,344,344,344,344,344,344,54,391,391,391,391,391,391,391,391,391,54,450,450,450,450,450,450,450,54,521,521,521,521,521,521,54,593,593,593,593,54,651,651,651,54,683,54,54,54,54,54,54,54,54,54,54,54,54,4,1026,1026,354,354,354,354,354,354,354,354,354,354,64,401,401,401,401,401,401,401,401,64,460,460,460,460,460,460,460,64,531,531,531,531,531,64,601,601,601,601,64,656,656,64,685,64,64,64,64,64,64,64,64,64,64,64,64,4,412,412,412,412,412,412,412,412,75,471,471,471,471,471,471,75,541,541,541,541,541,75,608,608,608,75,660,660,75,75,75,75,75,75,75,75,75,75,75,75,4,484,484,484,484,484,484,88,551,551,551,551,88,615,615,615,88,664,88,88,88,88,88,88,88,88,88,88,88,88,4,560,560,560,560,102,621,621,102,667,102,102,102,102,102,102,102,102,102,102,102,4,626,626,117,117,117,117,117,117,117,117,117,117,117,117,4,133,133,133,133,133,133,133,133,133,133,4,151,151,151,151,151,151,151,151,151,4,170,170,170,170,170,170,170,4,186,186,186,186,186,186,4,199,199,199,199,4,209,209,209,4,216,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1255,1255,747,1306,747,747,747,747,747,747,747,747,249,784,784,784,784,784,784,784,249,847,847,847,847,847,847,249,944,944,944,944,249,1059,1059,1059,249,1138,249,249,249,249,249,249,249,249,249,249,39,802,802,802,802,802,802,802,267,865,865,865,865,865,267,962,962,962,962,267,1074,1074,267,1145,267,267,267,267,267,267,267,267,267,267,39,891,891,891,891,891,293,986,986,986,293,1090,1090,293,293,293,293,293,293,293,293,293,293,39,1013,1013,1013,329,1104,329,329,329,329,329,329,329,329,329,329,39,1113,376,376,376,376,376,376,376,376,376,39,435,435,435,435,435,435,435,435,39,506,506,506,506,506,506,39,578,578,578,578,578,39,640,640,640,39,678,678,39,39,39,39,39,39,39,39,39,39,39,39,39,5,809,809,809,809,809,809,274,872,872,872,872,872,274,969,969,969,274,1078,1078,274,274,274,274,274,274,274,274,274,274,46,898,898,898,898,300,992,992,992,300,1093,300,300,300,300,300,300,300,300,300,300,46,1018,1018,336,1106,336,336,336,336,336,336,336,336,336,46,383,383,383,383,383,383,383,383,383,46,442,442,442,442,442,442,442,46,513,513,513,513,513,513,46,585,585,585,585,46,646,646,646,46,681,46,46,46,46,46,46,46,46,46,46,46,46,5,907,907,907,907,309,998,998,309,1096,309,309,309,309,309,309,309,309,309,55,1023,1023,345,345,345,345,345,345,345,345,345,345,55,392,392,392,392,392,392,392,392,55,451,451,451,451,451,451,451,55,522,522,522,522,522,55,594,594,594,594,55,652,652,55,684,55,55,55,55,55,55,55,55,55,55,55,55,5,1027,355,355,355,355,355,355,355,355,355,65,402,402,402,402,402,402,402,402,65,461,461,461,461,461,461,65,532,532,532,532,532,65,602,602,602,65,657,657,65,65,65,65,65,65,65,65,65,65,65,65,5,413,413,413,413,413,413,413,76,472,472,472,472,472,472,76,542,542,542,542,76,609,609,609,76,661,76,76,76,76,76,76,76,76,76,76,76,76,5,485,485,485,485,485,89,552,552,552,552,89,616,616,89,665,89,89,89,89,89,89,89,89,89,89,89,5,561,561,561,103,622,622,103,103,103,103,103,103,103,103,103,103,103,103,5,627,118,118,118,118,118,118,118,118,118,118,118,5,134,134,134,134,134,134,134,134,134,134,5,152,152,152,152,152,152,152,152,5,171,171,171,171,171,171,171,5,187,187,187,187,187,5,200,200,200,200,5,210,210,5,217,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1354,1354,1164,1365,1164,1164,1164,1164,1164,1164,1164,694,1174,1174,1174,1174,1174,1174,694,1203,1203,1203,1203,1203,694,1265,1265,1265,694,1327,1327,694,694,694,694,694,694,694,694,694,223,1182,1182,1182,1182,1182,1182,702,1211,1211,1211,1211,702,1273,1273,1273,702,1334,702,702,702,702,702,702,702,702,702,223,1230,1230,1230,1230,721,1290,1290,721,1341,721,721,721,721,721,721,721,721,223,1311,1311,758,758,758,758,758,758,758,758,758,223,821,821,821,821,821,821,821,223,918,918,918,918,918,918,223,1033,1033,1033,1033,223,1118,1118,1118,223,1152,223,223,223,223,223,223,223,223,223,223,223,30,1188,1188,1188,1188,1188,708,1217,1217,1217,1217,708,1279,1279,708,1337,708,708,708,708,708,708,708,708,229,1236,1236,1236,727,1296,1296,727,727,727,727,727,727,727,727,727,229,1316,764,764,764,764,764,764,764,764,229,827,827,827,827,827,827,827,229,924,924,924,924,924,229,1039,1039,1039,1039,229,1124,1124,229,1155,229,229,229,229,229,229,229,229,229,229,30,1247,1247,1247,738,1303,738,738,738,738,738,738,738,738,240,1320,775,775,775,775,775,775,775,775,240,838,838,838,838,838,838,240,935,935,935,935,935,240,1050,1050,1050,240,1133,1133,240,240,240,240,240,240,240,240,240,240,240,30,793,793,793,793,793,793,793,258,856,856,856,856,856,856,258,953,953,953,953,258,1066,1066,1066,258,1142,258,258,258,258,258,258,258,258,258,258,30,882,882,882,882,882,284,977,977,977,977,284,1083,1083,284,1147,284,284,284,284,284,284,284,284,284,284,30,1004,1004,1004,320,1099,1099,320,320,320,320,320,320,320,320,320,320,30,1110,367,367,367,367,367,367,367,367,367,367,30,426,426,426,426,426,426,426,426,30,497,497,497,497,497,497,497,30,569,569,569,569,569,30,631,631,631,631,30,671,671,30,687,30,30,30,30,30,30,30,30,30,30,30,30,6,1192,1192,1192,1192,1192,712,1221,1221,1221,712,1283,1283,712,712,712,712,712,712,712,712,712,233,1240,1240,1240,731,1299,731,731,731,731,731,731,731,731,233,1318,768,768,768,768,768,768,768,768,233,831,831,831,831,831,831,233,928,928,928,928,928,233,1043,1043,1043,233,1128,1128,233,233,233,233,233,233,233,233,233,233,233,34,1251,1251,742,1305,742,742,742,742,742,742,742,742,244,779,779,779,779,779,779,779,244,842,842,842,842,842,842,244,939,939,939,939,244,1054,1054,1054,244,1136,244,244,244,244,244,244,244,244,244,244,34,797,797,797,797,797,797,797,262,860,860,860,860,860,262,957,957,957,957,262,1070,1070,262,1144,262,262,262,262,262,262,262,262,262,262,34,886,886,886,886,886,288,981,981,981,288,1087,1087,288,288,288,288,288,288,288,288,288,288,34,1008,1008,1008,324,1102,324,324,324,324,324,324,324,324,324,324,34,1112,371,371,371,371,371,371,371,371,371,34,430,430,430,430,430,430,430,430,34,501,501,501,501,501,501,34,573,573,573,573,573,34,635,635,635,34,675,675,34,34,34,34,34,34,34,34,34,34,34,34,34,6,1256,1256,748,748,748,748,748,748,748,748,250,785,785,785,785,785,785,785,250,848,848,848,848,848,250,945,945,945,945,250,1060,1060,250,1139,250,250,250,250,250,250,250,250,250,250,40,803,803,803,803,803,803,268,866,866,866,866,866,268,963,963,963,268,1075,1075,268,268,268,268,268,268,268,268,268,268,40,892,892,892,892,294,987,987,987,294,1091,294,294,294,294,294,294,294,294,294,294,40,1014,1014,330,1105,330,330,330,330,330,330,330,330,330,40,377,377,377,377,377,377,377,377,377,40,436,436,436,436,436,436,436,40,507,507,507,507,507,507,40,579,579,579,579,40,641,641,641,40,679,40,40,40,40,40,40,40,40,40,40,40,40,6,810,810,810,810,810,810,275,873,873,873,873,275,970,970,970,275,1079,275,275,275,275,275,275,275,275,275,275,47,899,899,899,899,301,993,993,301,1094,301,301,301,301,301,301,301,301,301,47,1019,1019,337,337,337,337,337,337,337,337,337,337,47,384,384,384,384,384,384,384,384,47,443,443,443,443,443,443,443,47,514,514,514,514,514,47,586,586,586,586,47,647,647,47,682,47,47,47,47,47,47,47,47,47,47,47,47,6,908,908,908,310,999,999,310,310,310,310,310,310,310,310,310,310,56,1024,346,346,346,346,346,346,346,346,346,56,393,393,393,393,393,393,393,393,56,452,452,452,452,452,452,56,523,523,523,523,523,56,595,595,595,56,653,653,56,56,56,56,56,56,56,56,56,56,56,56,6,1028,356,356,356,356,356,356,356,356,356,66,403,403,403,403,403,403,403,66,462,462,462,462,462,462,66,533,533,533,533,66,603,603,603,66,658,66,66,66,66,66,66,66,66,66,66,66,66,6,414,414,414,414,414,414,414,77,473,473,473,473,473,77,543,543,543,543,77,610,610,77,662,77,77,77,77,77,77,77,77,77,77,77,6,486,486,486,486,486,90,553,553,553,90,617,617,90,90,90,90,90,90,90,90,90,90,90,90,6,562,562,562,104,623,104,104,104,104,104,104,104,104,104,104,104,6,628,119,119,119,119,119,119,119,119,119,119,119,6,135,135,135,135,135,135,135,135,135,6,153,153,153,153,153,153,153,153,6,172,172,172,172,172,172,6,188,188,188,188,188,6,201,201,201,6,211,211,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1346,1346,1346,1346,1346,1156,1347,1347,1347,1347,1156,1358,1358,1156,1369,1156,1156,1156,1156,1156,1156,1156,688,1348,1348,1348,1158,1360,1360,1158,1158,1158,1158,1158,1158,1158,1158,688,1366,1168,1168,1168,1168,1168,1168,1168,688,1197,1197,1197,1197,1197,1197,688,1259,1259,1259,1259,688,1321,1321,1321,688,1343,688,688,688,688,688,688,688,688,688,219,1350,1350,1350,1160,1362,1160,1160,1160,1160,1160,1160,1160,690,1368,1170,1170,1170,1170,1170,1170,1170,690,1199,1199,1199,1199,1199,690,1261,1261,1261,1261,690,1323,1323,690,1345,690,690,690,690,690,690,690,690,690,219,1178,1178,1178,1178,1178,1178,698,1207,1207,1207,1207,1207,698,1269,1269,1269,698,1330,1330,698,698,698,698,698,698,698,698,698,219,1226,1226,1226,1226,717,1286,1286,1286,717,1338,717,717,717,717,717,717,717,717,717,219,1307,1307,754,1342,754,754,754,754,754,754,754,754,219,817,817,817,817,817,817,817,817,219,914,914,914,914,914,914,219,1029,1029,1029,1029,1029,219,1114,1114,1114,219,1148,1148,219,219,219,219,219,219,219,219,219,219,219,28,1352,1352,1162,1364,1162,1162,1162,1162,1162,1162,1162,692,1172,1172,1172,1172,1172,1172,692,1201,1201,1201,1201,1201,692,1263,1263,1263,692,1325,1325,692,692,692,692,692,692,692,692,692,221,1180,1180,1180,1180,1180,1180,700,1209,1209,1209,1209,700,1271,1271,1271,700,1332,700,700,700,700,700,700,700,700,700,221,1228,1228,1228,1228,719,1288,1288,719,1340,719,719,719,719,719,719,719,719,221,1309,1309,756,756,756,756,756,756,756,756,756,221,819,819,819,819,819,819,819,221,916,916,916,916,916,916,221,1031,1031,1031,1031,221,1116,1116,1116,221,1150,221,221,221,221,221,221,221,221,221,221,221,28,1186,1186,1186,1186,1186,706,1215,1215,1215,1215,706,1277,1277,706,1336,706,706,706,706,706,706,706,706,227,1234,1234,1234,725,1294,1294,725,725,725,725,725,725,725,725,725,227,1314,762,762,762,762,762,762,762,762,227,825,825,825,825,825,825,825,227,922,922,922,922,922,227,1037,1037,1037,1037,227,1122,1122,227,1154,227,227,227,227,227,227,227,227,227,227,28,1245,1245,1245,736,1301,736,736,736,736,736,736,736,736,238,1319,773,773,773,773,773,773,773,773,238,836,836,836,836,836,836,238,933,933,933,933,933,238,1048,1048,1048,238,1131,1131,238,238,238,238,238,238,238,238,238,238,238,28,791,791,791,791,791,791,791,256,854,854,854,854,854,854,256,951,951,951,951,256,1064,1064,1064,256,1140,256,256,256,256,256,256,256,256,256,256,28,880,880,880,880,880,282,975,975,975,975,282,1081,1081,282,1146,282,282,282,282,282,282,282,282,282,282,28,1002,1002,1002,318,1097,1097,318,318,318,318,318,318,318,318,318,318,28,1108,365,365,365,365,365,365,365,365,365,365,28,424,424,424,424,424,424,424,424,28,495,495,495,495,495,495,495,28,567,567,567,567,567,28,629,629,629,629,28,669,669,28,686,28,28,28,28,28,28,28,28,28,28,28,28,7,1355,1355,1165,1165,1165,1165,1165,1165,1165,695,1175,1175,1175,1175,1175,1175,695,1204,1204,1204,1204,695,1266,1266,1266,695,1328,695,695,695,695,695,695,695,695,695,224,1183,1183,1183,1183,1183,703,1212,1212,1212,1212,703,1274,1274,703,1335,703,703,703,703,703,703,703,703,224,1231,1231,1231,722,1291,1291,722,722,722,722,722,722,722,722,722,224,1312,759,759,759,759,759,759,759,759,224,822,822,822,822,822,822,822,224,919,919,919,919,919,224,1034,1034,1034,1034,224,1119,1119,224,1153,224,224,224,224,224,224,224,224,224,224,31,1189,1189,1189,1189,1189,709,1218,1218,1218,709,1280,1280,709,709,709,709,709,709,709,709,709,230,1237,1237,1237,728,1297,728,728,728,728,728,728,728,728,230,1317,765,765,765,765,765,765,765,765,230,828,828,828,828,828,828,230,925,925,925,925,925,230,1040,1040,1040,230,1125,1125,230,230,230,230,230,230,230,230,230,230,230,31,1248,1248,739,1304,739,739,739,739,739,739,739,739,241,776,776,776,776,776,776,776,241,839,839,839,839,839,839,241,936,936,936,936,241,1051,1051,1051,241,1134,241,241,241,241,241,241,241,241,241,241,31,794,794,794,794,794,794,794,259,857,857,857,857,857,259,954,954,954,954,259,1067,1067,259,1143,259,259,259,259,259,259,259,259,259,259,31,883,883,883,883,883,285,978,978,978,285,1084,1084,285,285,285,285,285,285,285,285,285,285,31,1005,1005,1005,321,1100,321,321,321,321,321,321,321,321,321,321,31,1111,368,368,368,368,368,368,368,368,368,31,427,427,427,427,427,427,427,427,31,498,498,498,498,498,498,31,570,570,570,570,570,31,632,632,632,31,672,672,31,31,31,31,31,31,31,31,31,31,31,31,31,7,1193,1193,1193,1193,713,1222,1222,1222,713,1284,713,713,713,713,713,713,713,713,234,1241,1241,732,1300,732,732,732,732,732,732,732,732,234,769,769,769,769,769,769,769,234,832,832,832,832,832,832,234,929,929,929,929,234,1044,1044,1044,234,1129,234,234,234,234,234,234,234,234,234,234,35,1252,1252,743,743,743,743,743,743,743,743,245,780,780,780,780,780,780,780,245,843,843,843,843,843,245,940,940,940,940,245,1055,1055,245,1137,245,245,245,245,245,245,245,245,245,245,35,798,798,798,798,798,798,263,861,861,861,861,861,263,958,958,958,263,1071,1071,263,263,263,263,263,263,263,263,263,263,35,887,887,887,887,289,982,982,982,289,1088,289,289,289,289,289,289,289,289,289,289,35,1009,1009,325,1103,325,325,325,325,325,325,325,325,325,35,372,372,372,372,372,372,372,372,372,35,431,431,431,431,431,431,431,35,502,502,502,502,502,502,35,574,574,574,574,35,636,636,636,35,676,35,35,35,35,35,35,35,35,35,35,35,35,7,1257,749,749,749,749,749,749,749,749,251,786,786,786,786,786,786,251,849,849,849,849,849,251,946,946,946,251,1061,1061,251,251,251,251,251,251,251,251,251,251,41,804,804,804,804,804,804,269,867,867,867,867,269,964,964,964,269,1076,269,269,269,269,269,269,269,269,269,269,41,893,893,893,893,295,988,988,295,1092,295,295,295,295,295,295,295,295,295,41,1015,1015,331,331,331,331,331,331,331,331,331,331,41,378,378,378,378,378,378,378,378,41,437,437,437,437,437,437,437,41,508,508,508,508,508,41,580,580,580,580,41,642,642,41,680,41,41,41,41,41,41,41,41,41,41,41,41,7,811,811,811,811,811,276,874,874,874,874,276,971,971,276,1080,276,276,276,276,276,276,276,276,276,48,900,900,900,302,994,994,302,302,302,302,302,302,302,302,302,302,48,1020,338,338,338,338,338,338,338,338,338,48,385,385,385,385,385,385,385,385,48,444,444,444,444,444,444,48,515,515,515,515,515,48,587,587,587,48,648,648,48,48,48,48,48,48,48,48,48,48,48,48,7,909,909,909,311,1000,311,311,311,311,311,311,311,311,311,57,1025,347,347,347,347,347,347,347,347,347,57,394,394,394,394,394,394,394,57,453,453,453,453,453,453,57,524,524,524,524,57,596,596,596,57,654,57,57,57,57,57,57,57,57,57,57,57,57,7,357,357,357,357,357,357,357,357,67,404,404,404,404,404,404,404,67,463,463,463,463,463,67,534,534,534,534,67,604,604,67,659,67,67,67,67,67,67,67,67,67,67,67,7,415,415,415,415,415,415,78,474,474,474,474,474,78,544,544,544,78,611,611,78,78,78,78,78,78,78,78,78,78,78,78,7,487,487,487,487,91,554,554,554,91,618,91,91,91,91,91,91,91,91,91,91,91,7,563,563,105,624,105,105,105,105,105,105,105,105,105,105,105,7,120,120,120,120,120,120,120,120,120,120,7,136,136,136,136,136,136,136,136,136,7,154,154,154,154,154,154,154,7,173,173,173,173,173,173,7,189,189,189,189,7,202,202,202,7,212,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1374,1373,1372,1371,1370,1157,1372,1371,1370,1157,1359,1359,1157,1157,1157,1157,1157,1157,1157,1157,689,1349,1349,1349,1159,1361,1159,1159,1159,1159,1159,1159,1159,689,1367,1169,1169,1169,1169,1169,1169,1169,689,1198,1198,1198,1198,1198,689,1260,1260,1260,1260,689,1322,1322,689,1344,689,689,689,689,689,689,689,689,689,220,1351,1351,1161,1363,1161,1161,1161,1161,1161,1161,1161,691,1171,1171,1171,1171,1171,1171,691,1200,1200,1200,1200,1200,691,1262,1262,1262,691,1324,1324,691,691,691,691,691,691,691,691,691,220,1179,1179,1179,1179,1179,1179,699,1208,1208,1208,1208,699,1270,1270,1270,699,1331,699,699,699,699,699,699,699,699,699,220,1227,1227,1227,1227,718,1287,1287,718,1339,718,718,718,718,718,718,718,718,220,1308,1308,755,755,755,755,755,755,755,755,755,220,818,818,818,818,818,818,818,220,915,915,915,915,915,915,220,1030,1030,1030,1030,220,1115,1115,1115,220,1149,220,220,220,220,220,220,220,220,220,220,220,29,1353,1353,1163,1163,1163,1163,1163,1163,1163,693,1173,1173,1173,1173,1173,1173,693,1202,1202,1202,1202,693,1264,1264,1264,693,1326,693,693,693,693,693,693,693,693,693,222,1181,1181,1181,1181,1181,701,1210,1210,1210,1210,701,1272,1272,701,1333,701,701,701,701,701,701,701,701,222,1229,1229,1229,720,1289,1289,720,720,720,720,720,720,720,720,720,222,1310,757,757,757,757,757,757,757,757,222,820,820,820,820,820,820,820,222,917,917,917,917,917,222,1032,1032,1032,1032,222,1117,1117,222,1151,222,222,222,222,222,222,222,222,222,222,29,1187,1187,1187,1187,1187,707,1216,1216,1216,707,1278,1278,707,707,707,707,707,707,707,707,707,228,1235,1235,1235,726,1295,726,726,726,726,726,726,726,726,228,1315,763,763,763,763,763,763,763,763,228,826,826,826,826,826,826,228,923,923,923,923,923,228,1038,1038,1038,228,1123,1123,228,228,228,228,228,228,228,228,228,228,228,29,1246,1246,737,1302,737,737,737,737,737,737,737,737,239,774,774,774,774,774,774,774,239,837,837,837,837,837,837,239,934,934,934,934,239,1049,1049,1049,239,1132,239,239,239,239,239,239,239,239,239,239,29,792,792,792,792,792,792,792,257,855,855,855,855,855,257,952,952,952,952,257,1065,1065,257,1141,257,257,257,257,257,257,257,257,257,257,29,881,881,881,881,881,283,976,976,976,283,1082,1082,283,283,283,283,283,283,283,283,283,283,29,1003,1003,1003,319,1098,319,319,319,319,319,319,319,319,319,319,29,1109,366,366,366,366,366,366,366,366,366,29,425,425,425,425,425,425,425,425,29,496,496,496,496,496,496,29,568,568,568,568,568,29,630,630,630,29,670,670,29,29,29,29,29,29,29,29,29,29,29,29,29,8,1356,1166,1166,1166,1166,1166,1166,1166,696,1176,1176,1176,1176,1176,696,1205,1205,1205,1205,696,1267,1267,696,1329,696,696,696,696,696,696,696,696,225,1184,1184,1184,1184,1184,704,1213,1213,1213,704,1275,1275,704,704,704,704,704,704,704,704,704,225,1232,1232,1232,723,1292,723,723,723,723,723,723,723,723,225,1313,760,760,760,760,760,760,760,760,225,823,823,823,823,823,823,225,920,920,920,920,920,225,1035,1035,1035,225,1120,1120,225,225,225,225,225,225,225,225,225,225,225,32,1190,1190,1190,1190,710,1219,1219,1219,710,1281,710,710,710,710,710,710,710,710,231,1238,1238,729,1298,729,729,729,729,729,729,729,729,231,766,766,766,766,766,766,766,231,829,829,829,829,829,829,231,926,926,926,926,231,1041,1041,1041,231,1126,231,231,231,231,231,231,231,231,231,231,32,1249,1249,740,740,740,740,740,740,740,740,242,777,777,777,777,777,777,777,242,840,840,840,840,840,242,937,937,937,937,242,1052,1052,242,1135,242,242,242,242,242,242,242,242,242,242,32,795,795,795,795,795,795,260,858,858,858,858,858,260,955,955,955,260,1068,1068,260,260,260,260,260,260,260,260,260,260,32,884,884,884,884,286,979,979,979,286,1085,286,286,286,286,286,286,286,286,286,286,32,1006,1006,322,1101,322,322,322,322,322,322,322,322,322,32,369,369,369,369,369,369,369,369,369,32,428,428,428,428,428,428,428,32,499,499,499,499,499,499,32,571,571,571,571,32,633,633,633,32,673,32,32,32,32,32,32,32,32,32,32,32,32,8,1194,1194,1194,1194,714,1223,1223,714,1285,714,714,714,714,714,714,714,714,235,1242,1242,733,733,733,733,733,733,733,733,235,770,770,770,770,770,770,770,235,833,833,833,833,833,235,930,930,930,930,235,1045,1045,235,1130,235,235,235,235,235,235,235,235,235,235,36,1253,744,744,744,744,744,744,744,744,246,781,781,781,781,781,781,246,844,844,844,844,844,246,941,941,941,246,1056,1056,246,246,246,246,246,246,246,246,246,246,36,799,799,799,799,799,799,264,862,862,862,862,264,959,959,959,264,1072,264,264,264,264,264,264,264,264,264,264,36,888,888,888,888,290,983,983,290,1089,290,290,290,290,290,290,290,290,290,36,1010,1010,326,326,326,326,326,326,326,326,326,326,36,373,373,373,373,373,373,373,373,36,432,432,432,432,432,432,432,36,503,503,503,503,503,36,575,575,575,575,36,637,637,36,677,36,36,36,36,36,36,36,36,36,36,36,36,8,1258,750,750,750,750,750,750,750,252,787,787,787,787,787,787,252,850,850,850,850,252,947,947,947,252,1062,252,252,252,252,252,252,252,252,252,252,42,805,805,805,805,805,270,868,868,868,868,270,965,965,270,1077,270,270,270,270,270,270,270,270,270,42,894,894,894,296,989,989,296,296,296,296,296,296,296,296,296,296,42,1016,332,332,332,332,332,332,332,332,332,42,379,379,379,379,379,379,379,379,42,438,438,438,438,438,438,42,509,509,509,509,509,42,581,581,581,42,643,643,42,42,42,42,42,42,42,42,42,42,42,42,8,812,812,812,812,812,277,875,875,875,277,972,972,277,277,277,277,277,277,277,277,277,277,49,901,901,901,303,995,303,303,303,303,303,303,303,303,303,49,1021,339,339,339,339,339,339,339,339,339,49,386,386,386,386,386,386,386,49,445,445,445,445,445,445,49,516,516,516,516,49,588,588,588,49,649,49,49,49,49,49,49,49,49,49,49,49,49,8,910,910,312,1001,312,312,312,312,312,312,312,312,312,58,348,348,348,348,348,348,348,348,58,395,395,395,395,395,395,395,58,454,454,454,454,454,58,525,525,525,525,58,597,597,58,655,58,58,58,58,58,58,58,58,58,58,58,8,358,358,358,358,358,358,358,358,68,405,405,405,405,405,405,68,464,464,464,464,464,68,535,535,535,68,605,605,68,68,68,68,68,68,68,68,68,68,68,68,8,416,416,416,416,416,416,79,475,475,475,475,79,545,545,545,79,612,79,79,79,79,79,79,79,79,79,79,79,8,488,488,488,488,92,555,555,92,619,92,92,92,92,92,92,92,92,92,92,92,8,564,564,106,106,106,106,106,106,106,106,106,106,106,8,121,121,121,121,121,121,121,121,121,121,8,137,137,137,137,137,137,137,137,8,155,155,155,155,155,155,155,8,174,174,174,174,174,8,190,190,190,190,8,203,203,8,213,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1357,1167,1167,1167,1167,1167,1167,697,1177,1177,1177,1177,1177,697,1206,1206,1206,697,1268,1268,697,697,697,697,697,697,697,697,697,226,1185,1185,1185,1185,705,1214,1214,1214,705,1276,705,705,705,705,705,705,705,705,226,1233,1233,724,1293,724,724,724,724,724,724,724,724,226,761,761,761,761,761,761,761,226,824,824,824,824,824,824,226,921,921,921,921,226,1036,1036,1036,226,1121,226,226,226,226,226,226,226,226,226,226,33,1191,1191,1191,1191,711,1220,1220,711,1282,711,711,711,711,711,711,711,711,232,1239,1239,730,730,730,730,730,730,730,730,232,767,767,767,767,767,767,767,232,830,830,830,830,830,232,927,927,927,927,232,1042,1042,232,1127,232,232,232,232,232,232,232,232,232,232,33,1250,741,741,741,741,741,741,741,741,243,778,778,778,778,778,778,243,841,841,841,841,841,243,938,938,938,243,1053,1053,243,243,243,243,243,243,243,243,243,243,33,796,796,796,796,796,796,261,859,859,859,859,261,956,956,956,261,1069,261,261,261,261,261,261,261,261,261,261,33,885,885,885,885,287,980,980,287,1086,287,287,287,287,287,287,287,287,287,33,1007,1007,323,323,323,323,323,323,323,323,323,323,33,370,370,370,370,370,370,370,370,33,429,429,429,429,429,429,429,33,500,500,500,500,500,33,572,572,572,572,33,634,634,33,674,33,33,33,33,33,33,33,33,33,33,33,33,9,1195,1195,1195,715,1224,1224,715,715,715,715,715,715,715,715,236,1243,734,734,734,734,734,734,734,734,236,771,771,771,771,771,771,236,834,834,834,834,834,236,931,931,931,236,1046,1046,236,236,236,236,236,236,236,236,236,236,37,1254,745,745,745,745,745,745,745,247,782,782,782,782,782,782,247,845,845,845,845,247,942,942,942,247,1057,247,247,247,247,247,247,247,247,247,247,37,800,800,800,800,800,265,863,863,863,863,265,960,960,265,1073,265,265,265,265,265,265,265,265,265,37,889,889,889,291,984,984,291,291,291,291,291,291,291,291,291,291,37,1011,327,327,327,327,327,327,327,327,327,37,374,374,374,374,374,374,374,374,37,433,433,433,433,433,433,37,504,504,504,504,504,37,576,576,576,37,638,638,37,37,37,37,37,37,37,37,37,37,37,37,9,751,751,751,751,751,751,751,253,788,788,788,788,788,253,851,851,851,851,253,948,948,253,1063,253,253,253,253,253,253,253,253,253,43,806,806,806,806,806,271,869,869,869,271,966,966,271,271,271,271,271,271,271,271,271,271,43,895,895,895,297,990,297,297,297,297,297,297,297,297,297,43,1017,333,333,333,333,333,333,333,333,333,43,380,380,380,380,380,380,380,43,439,439,439,439,439,439,43,510,510,510,510,43,582,582,582,43,644,43,43,43,43,43,43,43,43,43,43,43,43,9,813,813,813,813,278,876,876,876,278,973,278,278,278,278,278,278,278,278,278,50,902,902,304,996,304,304,304,304,304,304,304,304,304,50,340,340,340,340,340,340,340,340,50,387,387,387,387,387,387,387,50,446,446,446,446,446,50,517,517,517,517,50,589,589,50,650,50,50,50,50,50,50,50,50,50,50,50,9,911,911,313,313,313,313,313,313,313,313,313,59,349,349,349,349,349,349,349,349,59,396,396,396,396,396,396,59,455,455,455,455,455,59,526,526,526,59,598,598,59,59,59,59,59,59,59,59,59,59,59,59,9,359,359,359,359,359,359,359,69,406,406,406,406,406,406,69,465,465,465,465,69,536,536,536,69,606,69,69,69,69,69,69,69,69,69,69,69,9,417,417,417,417,417,80,476,476,476,476,80,546,546,80,613,80,80,80,80,80,80,80,80,80,80,80,9,489,489,489,93,556,556,93,93,93,93,93,93,93,93,93,93,93,9,565,107,107,107,107,107,107,107,107,107,107,107,9,122,122,122,122,122,122,122,122,122,9,138,138,138,138,138,138,138,138,9,156,156,156,156,156,156,9,175,175,175,175,175,9,191,191,191,9,204,204,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1196,1196,1196,716,1225,716,716,716,716,716,716,716,716,237,1244,735,735,735,735,735,735,735,237,772,772,772,772,772,772,237,835,835,835,835,237,932,932,932,237,1047,237,237,237,237,237,237,237,237,237,237,38,746,746,746,746,746,746,746,248,783,783,783,783,783,248,846,846,846,846,248,943,943,248,1058,248,248,248,248,248,248,248,248,248,38,801,801,801,801,801,266,864,864,864,266,961,961,266,266,266,266,266,266,266,266,266,266,38,890,890,890,292,985,292,292,292,292,292,292,292,292,292,38,1012,328,328,328,328,328,328,328,328,328,38,375,375,375,375,375,375,375,38,434,434,434,434,434,434,38,505,505,505,505,38,577,577,577,38,639,38,38,38,38,38,38,38,38,38,38,38,38,10,752,752,752,752,752,752,254,789,789,789,789,789,254,852,852,852,254,949,949,254,254,254,254,254,254,254,254,254,254,44,807,807,807,807,272,870,870,870,272,967,272,272,272,272,272,272,272,272,272,44,896,896,298,991,298,298,298,298,298,298,298,298,298,44,334,334,334,334,334,334,334,334,44,381,381,381,381,381,381,381,44,440,440,440,440,440,44,511,511,511,511,44,583,583,44,645,44,44,44,44,44,44,44,44,44,44,44,10,814,814,814,814,279,877,877,279,974,279,279,279,279,279,279,279,279,279,51,903,903,305,305,305,305,305,305,305,305,305,51,341,341,341,341,341,341,341,341,51,388,388,388,388,388,388,51,447,447,447,447,447,51,518,518,518,51,590,590,51,51,51,51,51,51,51,51,51,51,51,51,10,912,314,314,314,314,314,314,314,314,314,60,350,350,350,350,350,350,350,60,397,397,397,397,397,397,60,456,456,456,456,60,527,527,527,60,599,60,60,60,60,60,60,60,60,60,60,60,10,360,360,360,360,360,360,360,70,407,407,407,407,407,70,466,466,466,466,70,537,537,70,607,70,70,70,70,70,70,70,70,70,70,70,10,418,418,418,418,418,81,477,477,477,81,547,547,81,81,81,81,81,81,81,81,81,81,81,10,490,490,490,94,557,94,94,94,94,94,94,94,94,94,94,94,10,566,108,108,108,108,108,108,108,108,108,108,10,123,123,123,123,123,123,123,123,123,10,139,139,139,139,139,139,139,10,157,157,157,157,157,157,10,176,176,176,176,10,192,192,192,10,205,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [753,753,753,753,753,753,255,790,790,790,790,255,853,853,853,255,950,255,255,255,255,255,255,255,255,255,45,808,808,808,808,273,871,871,273,968,273,273,273,273,273,273,273,273,273,45,897,897,299,299,299,299,299,299,299,299,299,45,335,335,335,335,335,335,335,335,45,382,382,382,382,382,382,45,441,441,441,441,441,45,512,512,512,45,584,584,45,45,45,45,45,45,45,45,45,45,45,45,11,815,815,815,280,878,878,280,280,280,280,280,280,280,280,280,52,904,306,306,306,306,306,306,306,306,306,52,342,342,342,342,342,342,342,52,389,389,389,389,389,389,52,448,448,448,448,52,519,519,519,52,591,52,52,52,52,52,52,52,52,52,52,52,11,913,315,315,315,315,315,315,315,315,61,351,351,351,351,351,351,351,61,398,398,398,398,398,61,457,457,457,457,61,528,528,61,600,61,61,61,61,61,61,61,61,61,61,61,11,361,361,361,361,361,361,71,408,408,408,408,408,71,467,467,467,71,538,538,71,71,71,71,71,71,71,71,71,71,71,11,419,419,419,419,82,478,478,478,82,548,82,82,82,82,82,82,82,82,82,82,82,11,491,491,95,558,95,95,95,95,95,95,95,95,95,95,11,109,109,109,109,109,109,109,109,109,109,11,124,124,124,124,124,124,124,124,11,140,140,140,140,140,140,140,11,158,158,158,158,158,11,177,177,177,177,11,193,193,11,206,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [816,816,816,281,879,281,281,281,281,281,281,281,281,281,53,905,307,307,307,307,307,307,307,307,53,343,343,343,343,343,343,343,53,390,390,390,390,390,53,449,449,449,449,53,520,520,53,592,53,53,53,53,53,53,53,53,53,53,53,12,316,316,316,316,316,316,316,316,62,352,352,352,352,352,352,62,399,399,399,399,399,62,458,458,458,62,529,529,62,62,62,62,62,62,62,62,62,62,62,12,362,362,362,362,362,362,72,409,409,409,409,72,468,468,468,72,539,72,72,72,72,72,72,72,72,72,72,72,12,420,420,420,420,83,479,479,83,549,83,83,83,83,83,83,83,83,83,83,12,492,492,96,96,96,96,96,96,96,96,96,96,96,12,110,110,110,110,110,110,110,110,110,12,125,125,125,125,125,125,125,125,12,141,141,141,141,141,141,12,159,159,159,159,159,12,178,178,178,12,194,194,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [317,317,317,317,317,317,317,63,353,353,353,353,353,353,63,400,400,400,400,63,459,459,459,63,530,63,63,63,63,63,63,63,63,63,63,63,13,363,363,363,363,363,73,410,410,410,410,73,469,469,73,540,73,73,73,73,73,73,73,73,73,73,13,421,421,421,84,480,480,84,84,84,84,84,84,84,84,84,84,84,13,493,97,97,97,97,97,97,97,97,97,97,13,111,111,111,111,111,111,111,111,111,13,126,126,126,126,126,126,126,13,142,142,142,142,142,142,13,160,160,160,160,13,179,179,179,13,195,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [364,364,364,364,364,74,411,411,411,74,470,470,74,74,74,74,74,74,74,74,74,74,74,14,422,422,422,85,481,85,85,85,85,85,85,85,85,85,85,14,494,98,98,98,98,98,98,98,98,98,98,14,112,112,112,112,112,112,112,112,14,127,127,127,127,127,127,127,14,143,143,143,143,143,14,161,161,161,161,14,180,180,14,196,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [423,423,86,482,86,86,86,86,86,86,86,86,86,86,15,99,99,99,99,99,99,99,99,99,15,113,113,113,113,113,113,113,113,15,128,128,128,128,128,128,15,144,144,144,144,144,15,162,162,162,15,181,181,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [100,100,100,100,100,100,100,100,100,16,114,114,114,114,114,114,114,16,129,129,129,129,129,129,16,145,145,145,145,16,163,163,163,16,182,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [115,115,115,115,115,115,115,17,130,130,130,130,130,17,146,146,146,146,17,164,164,17,183,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [131,131,131,131,131,18,147,147,147,18,165,165,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [148,148,148,19,166,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [167,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,0]
  | 28 => [26,26,26,0]
  | 29 => [27,0]
  | 30 => [0]
  | 31 => [0]
  | 32 => [0]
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
  | 45 => []
  | 46 => []
  | 47 => []
  | 48 => []
  | 49 => []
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
  | 88 => [0]
  | _ => []


end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 4).all (fun j=> if 4*b+j < gateCount then gateOK gateData coeffId (4*b+j) else true)


end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock1 : gateBlock 1=true := by decide +kernel
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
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
end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
private theorem gateBlocks_0_10 (b : ℕ) (low : 0 ≤ b) (high : b < 10) : gateBlock b=true := by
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

private theorem gateBlocks_10_21 (b : ℕ) (low : 10 ≤ b) (high : b < 21) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_0_21 (b : ℕ) (low : 0 ≤ b) (high : b < 21) : gateBlock b=true := by
  by_cases bound : b < 10
  · exact gateBlocks_0_10 b low bound
  · exact gateBlocks_10_21 b (by omega) high

private theorem gateBlocks_21_32 (b : ℕ) (low : 21 ≤ b) (high : b < 32) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_32_43 (b : ℕ) (low : 32 ≤ b) (high : b < 43) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_21_43 (b : ℕ) (low : 21 ≤ b) (high : b < 43) : gateBlock b=true := by
  by_cases bound : b < 32
  · exact gateBlocks_21_32 b low bound
  · exact gateBlocks_32_43 b (by omega) high

private theorem gateBlocks_0_43 (b : ℕ) (low : 0 ≤ b) (high : b < 43) : gateBlock b=true := by
  by_cases bound : b < 21
  · exact gateBlocks_0_21 b low bound
  · exact gateBlocks_21_43 b (by omega) high

private theorem gateBlocks_43_53 (b : ℕ) (low : 43 ≤ b) (high : b < 53) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_53_64 (b : ℕ) (low : 53 ≤ b) (high : b < 64) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_43_64 (b : ℕ) (low : 43 ≤ b) (high : b < 64) : gateBlock b=true := by
  by_cases bound : b < 53
  · exact gateBlocks_43_53 b low bound
  · exact gateBlocks_53_64 b (by omega) high

private theorem gateBlocks_64_75 (b : ℕ) (low : 64 ≤ b) (high : b < 75) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_75_86 (b : ℕ) (low : 75 ≤ b) (high : b < 86) : gateBlock b=true := by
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

private theorem gateBlocks_64_86 (b : ℕ) (low : 64 ≤ b) (high : b < 86) : gateBlock b=true := by
  by_cases bound : b < 75
  · exact gateBlocks_64_75 b low bound
  · exact gateBlocks_75_86 b (by omega) high

private theorem gateBlocks_43_86 (b : ℕ) (low : 43 ≤ b) (high : b < 86) : gateBlock b=true := by
  by_cases bound : b < 64
  · exact gateBlocks_43_64 b low bound
  · exact gateBlocks_64_86 b (by omega) high

private theorem gateBlocks_0_86 (b : ℕ) (low : 0 ≤ b) (high : b < 86) : gateBlock b=true := by
  by_cases bound : b < 43
  · exact gateBlocks_0_43 b low bound
  · exact gateBlocks_43_86 b (by omega) high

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

private theorem gateBlocks_96_107 (b : ℕ) (low : 96 ≤ b) (high : b < 107) : gateBlock b=true := by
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
  · exact gateBlock105
  · exact gateBlock106

private theorem gateBlocks_86_107 (b : ℕ) (low : 86 ≤ b) (high : b < 107) : gateBlock b=true := by
  by_cases bound : b < 96
  · exact gateBlocks_86_96 b low bound
  · exact gateBlocks_96_107 b (by omega) high

private theorem gateBlocks_107_118 (b : ℕ) (low : 107 ≤ b) (high : b < 118) : gateBlock b=true := by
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
  · exact gateBlock116
  · exact gateBlock117

private theorem gateBlocks_118_129 (b : ℕ) (low : 118 ≤ b) (high : b < 129) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_107_129 (b : ℕ) (low : 107 ≤ b) (high : b < 129) : gateBlock b=true := by
  by_cases bound : b < 118
  · exact gateBlocks_107_118 b low bound
  · exact gateBlocks_118_129 b (by omega) high

private theorem gateBlocks_86_129 (b : ℕ) (low : 86 ≤ b) (high : b < 129) : gateBlock b=true := by
  by_cases bound : b < 107
  · exact gateBlocks_86_107 b low bound
  · exact gateBlocks_107_129 b (by omega) high

private theorem gateBlocks_129_139 (b : ℕ) (low : 129 ≤ b) (high : b < 139) : gateBlock b=true := by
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

private theorem gateBlocks_139_150 (b : ℕ) (low : 139 ≤ b) (high : b < 150) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_129_150 (b : ℕ) (low : 129 ≤ b) (high : b < 150) : gateBlock b=true := by
  by_cases bound : b < 139
  · exact gateBlocks_129_139 b low bound
  · exact gateBlocks_139_150 b (by omega) high

private theorem gateBlocks_150_161 (b : ℕ) (low : 150 ≤ b) (high : b < 161) : gateBlock b=true := by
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

private theorem gateBlocks_161_172 (b : ℕ) (low : 161 ≤ b) (high : b < 172) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_150_172 (b : ℕ) (low : 150 ≤ b) (high : b < 172) : gateBlock b=true := by
  by_cases bound : b < 161
  · exact gateBlocks_150_161 b low bound
  · exact gateBlocks_161_172 b (by omega) high

private theorem gateBlocks_129_172 (b : ℕ) (low : 129 ≤ b) (high : b < 172) : gateBlock b=true := by
  by_cases bound : b < 150
  · exact gateBlocks_129_150 b low bound
  · exact gateBlocks_150_172 b (by omega) high

private theorem gateBlocks_86_172 (b : ℕ) (low : 86 ≤ b) (high : b < 172) : gateBlock b=true := by
  by_cases bound : b < 129
  · exact gateBlocks_86_129 b low bound
  · exact gateBlocks_129_172 b (by omega) high

private theorem gateBlocks_0_172 (b : ℕ) (low : 0 ≤ b) (high : b < 172) : gateBlock b=true := by
  by_cases bound : b < 86
  · exact gateBlocks_0_86 b low bound
  · exact gateBlocks_86_172 b (by omega) high

private theorem gateBlocks_172_182 (b : ℕ) (low : 172 ≤ b) (high : b < 182) : gateBlock b=true := by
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

private theorem gateBlocks_182_193 (b : ℕ) (low : 182 ≤ b) (high : b < 193) : gateBlock b=true := by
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

private theorem gateBlocks_172_193 (b : ℕ) (low : 172 ≤ b) (high : b < 193) : gateBlock b=true := by
  by_cases bound : b < 182
  · exact gateBlocks_172_182 b low bound
  · exact gateBlocks_182_193 b (by omega) high

private theorem gateBlocks_193_204 (b : ℕ) (low : 193 ≤ b) (high : b < 204) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock203

private theorem gateBlocks_204_215 (b : ℕ) (low : 204 ≤ b) (high : b < 215) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_193_215 (b : ℕ) (low : 193 ≤ b) (high : b < 215) : gateBlock b=true := by
  by_cases bound : b < 204
  · exact gateBlocks_193_204 b low bound
  · exact gateBlocks_204_215 b (by omega) high

private theorem gateBlocks_172_215 (b : ℕ) (low : 172 ≤ b) (high : b < 215) : gateBlock b=true := by
  by_cases bound : b < 193
  · exact gateBlocks_172_193 b low bound
  · exact gateBlocks_193_215 b (by omega) high

private theorem gateBlocks_215_225 (b : ℕ) (low : 215 ≤ b) (high : b < 225) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_225_236 (b : ℕ) (low : 225 ≤ b) (high : b < 236) : gateBlock b=true := by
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

private theorem gateBlocks_215_236 (b : ℕ) (low : 215 ≤ b) (high : b < 236) : gateBlock b=true := by
  by_cases bound : b < 225
  · exact gateBlocks_215_225 b low bound
  · exact gateBlocks_225_236 b (by omega) high

private theorem gateBlocks_236_247 (b : ℕ) (low : 236 ≤ b) (high : b < 247) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_247_258 (b : ℕ) (low : 247 ≤ b) (high : b < 258) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_236_258 (b : ℕ) (low : 236 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 247
  · exact gateBlocks_236_247 b low bound
  · exact gateBlocks_247_258 b (by omega) high

private theorem gateBlocks_215_258 (b : ℕ) (low : 215 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 236
  · exact gateBlocks_215_236 b low bound
  · exact gateBlocks_236_258 b (by omega) high

private theorem gateBlocks_172_258 (b : ℕ) (low : 172 ≤ b) (high : b < 258) : gateBlock b=true := by
  by_cases bound : b < 215
  · exact gateBlocks_172_215 b low bound
  · exact gateBlocks_215_258 b (by omega) high

private theorem gateBlocks_258_268 (b : ℕ) (low : 258 ≤ b) (high : b < 268) : gateBlock b=true := by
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

private theorem gateBlocks_268_279 (b : ℕ) (low : 268 ≤ b) (high : b < 279) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_258_279 (b : ℕ) (low : 258 ≤ b) (high : b < 279) : gateBlock b=true := by
  by_cases bound : b < 268
  · exact gateBlocks_258_268 b low bound
  · exact gateBlocks_268_279 b (by omega) high

private theorem gateBlocks_279_290 (b : ℕ) (low : 279 ≤ b) (high : b < 290) : gateBlock b=true := by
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
  · exact gateBlock289

private theorem gateBlocks_290_301 (b : ℕ) (low : 290 ≤ b) (high : b < 301) : gateBlock b=true := by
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
  · exact gateBlock299
  · exact gateBlock300

private theorem gateBlocks_279_301 (b : ℕ) (low : 279 ≤ b) (high : b < 301) : gateBlock b=true := by
  by_cases bound : b < 290
  · exact gateBlocks_279_290 b low bound
  · exact gateBlocks_290_301 b (by omega) high

private theorem gateBlocks_258_301 (b : ℕ) (low : 258 ≤ b) (high : b < 301) : gateBlock b=true := by
  by_cases bound : b < 279
  · exact gateBlocks_258_279 b low bound
  · exact gateBlocks_279_301 b (by omega) high

private theorem gateBlocks_301_311 (b : ℕ) (low : 301 ≤ b) (high : b < 311) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_311_322 (b : ℕ) (low : 311 ≤ b) (high : b < 322) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock311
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

private theorem gateBlocks_301_322 (b : ℕ) (low : 301 ≤ b) (high : b < 322) : gateBlock b=true := by
  by_cases bound : b < 311
  · exact gateBlocks_301_311 b low bound
  · exact gateBlocks_311_322 b (by omega) high

private theorem gateBlocks_322_333 (b : ℕ) (low : 322 ≤ b) (high : b < 333) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock322
  · exact gateBlock323
  · exact gateBlock324
  · exact gateBlock325
  · exact gateBlock326
  · exact gateBlock327
  · exact gateBlock328
  · exact gateBlock329
  · exact gateBlock330
  · exact gateBlock331
  · exact gateBlock332

private theorem gateBlocks_333_344 (b : ℕ) (low : 333 ≤ b) (high : b < 344) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_322_344 (b : ℕ) (low : 322 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 333
  · exact gateBlocks_322_333 b low bound
  · exact gateBlocks_333_344 b (by omega) high

private theorem gateBlocks_301_344 (b : ℕ) (low : 301 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 322
  · exact gateBlocks_301_322 b low bound
  · exact gateBlocks_322_344 b (by omega) high

private theorem gateBlocks_258_344 (b : ℕ) (low : 258 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 301
  · exact gateBlocks_258_301 b low bound
  · exact gateBlocks_301_344 b (by omega) high

private theorem gateBlocks_172_344 (b : ℕ) (low : 172 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 258
  · exact gateBlocks_172_258 b low bound
  · exact gateBlocks_258_344 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 344) : gateBlock b=true := by
  by_cases bound : b < 172
  · exact gateBlocks_0_172 b low bound
  · exact gateBlocks_172_344 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1375:=hi
  have group:=gateBlocks (i/4) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%4) (List.mem_range.mpr (by omega))
  rw [show 4*(i/4)+i%4=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 88 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 44 2 0 88

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 88 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 88 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=88) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 88 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 44 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
open ToroidalSide88Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 88)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=88 ∧ b*a/88 < width (gateData id).cap 0 0)
  | [],_ => false

def alternative : List ℕ → List ℕ
  | a::b::c::xs => b::c::a::xs
  | xs => xs

private theorem alternative_perm (w : List ℕ) : (alternative w).Perm w := by
  rcases w with _|⟨a,_|⟨b,_|⟨c,rest⟩⟩⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  exact ((List.Perm.swap a c rest).cons b).trans (List.Perm.swap a b (c::rest))

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  canStart s.reverse id || canStart (alternative s.reverse) id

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

def initial (b : ℕ) : List (List ℕ) :=
  (enum 43 b b (88-b)).map (b::·)
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first2 : cover (initial 2) (origins 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first3 : cover (initial 3) (origins 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first4 : cover (initial 4) (origins 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first5 : cover (initial 5) (origins 5) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first6 : cover (initial 6) (origins 6) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first7 : cover (initial 7) (origins 7) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first8 : cover (initial 8) (origins 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first9 : cover (initial 9) (origins 9) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first10 : cover (initial 10) (origins 10) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first11 : cover (initial 11) (origins 11) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first12 : cover (initial 12) (origins 12) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first13 : cover (initial 13) (origins 13) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first14 : cover (initial 14) (origins 14) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first15 : cover (initial 15) (origins 15) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first16 : cover (initial 16) (origins 16) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first17 : cover (initial 17) (origins 17) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first18 : cover (initial 18) (origins 18) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first19 : cover (initial 19) (origins 19) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first20 : cover (initial 20) (origins 20) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first21 : cover (initial 21) (origins 21) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first22 : cover (initial 22) (origins 22) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first23 : cover (initial 23) (origins 23) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first24 : cover (initial 24) (origins 24) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first25 : cover (initial 25) (origins 25) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first26 : cover (initial 26) (origins 26) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first27 : cover (initial 27) (origins 27) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first28 : cover (initial 28) (origins 28) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first29 : cover (initial 29) (origins 29) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first30 : cover (initial 30) (origins 30) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first31 : cover (initial 31) (origins 31) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first32 : cover (initial 32) (origins 32) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first33 : cover (initial 33) (origins 33) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first34 : cover (initial 34) (origins 34) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first35 : cover (initial 35) (origins 35) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first36 : cover (initial 36) (origins 36) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first37 : cover (initial 37) (origins 37) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first38 : cover (initial 38) (origins 38) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first39 : cover (initial 39) (origins 39) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first40 : cover (initial 40) (origins 40) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first41 : cover (initial 41) (origins 41) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first42 : cover (initial 42) (origins 42) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first43 : cover (initial 43) (origins 43) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first44 : cover (initial 44) (origins 44) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first45 : cover (initial 45) (origins 45) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first46 : cover (initial 46) (origins 46) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first47 : cover (initial 47) (origins 47) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first48 : cover (initial 48) (origins 48) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first49 : cover (initial 49) (origins 49) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first50 : cover (initial 50) (origins 50) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first51 : cover (initial 51) (origins 51) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first52 : cover (initial 52) (origins 52) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first53 : cover (initial 53) (origins 53) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first54 : cover (initial 54) (origins 54) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first55 : cover (initial 55) (origins 55) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first56 : cover (initial 56) (origins 56) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first57 : cover (initial 57) (origins 57) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first58 : cover (initial 58) (origins 58) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first59 : cover (initial 59) (origins 59) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first60 : cover (initial 60) (origins 60) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first61 : cover (initial 61) (origins 61) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first62 : cover (initial 62) (origins 62) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first63 : cover (initial 63) (origins 63) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first64 : cover (initial 64) (origins 64) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first65 : cover (initial 65) (origins 65) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first66 : cover (initial 66) (origins 66) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first67 : cover (initial 67) (origins 67) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first68 : cover (initial 68) (origins 68) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first69 : cover (initial 69) (origins 69) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first70 : cover (initial 70) (origins 70) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first71 : cover (initial 71) (origins 71) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first72 : cover (initial 72) (origins 72) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first73 : cover (initial 73) (origins 73) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first74 : cover (initial 74) (origins 74) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first75 : cover (initial 75) (origins 75) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first76 : cover (initial 76) (origins 76) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first77 : cover (initial 77) (origins 77) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first78 : cover (initial 78) (origins 78) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first79 : cover (initial 79) (origins 79) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first80 : cover (initial 80) (origins 80) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first81 : cover (initial 81) (origins 81) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first82 : cover (initial 82) (origins 82) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first83 : cover (initial 83) (origins 83) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first84 : cover (initial 84) (origins 84) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first85 : cover (initial 85) (origins 85) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first86 : cover (initial 86) (origins 86) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first87 : cover (initial 87) (origins 87) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first88 : cover (initial 88) (origins 88) = true := by decide +kernel
private theorem byFirst_2_12 (b : ℕ) (low : 2 ≤ b) (high : b < 12) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_12_23 (b : ℕ) (low : 12 ≤ b) (high : b < 23) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first12
  · exact first13
  · exact first14
  · exact first15
  · exact first16
  · exact first17
  · exact first18
  · exact first19
  · exact first20
  · exact first21
  · exact first22

private theorem byFirst_2_23 (b : ℕ) (low : 2 ≤ b) (high : b < 23) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 12
  · exact byFirst_2_12 b low bound
  · exact byFirst_12_23 b (by omega) high

private theorem byFirst_23_34 (b : ℕ) (low : 23 ≤ b) (high : b < 34) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27
  · exact first28
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33

private theorem byFirst_34_45 (b : ℕ) (low : 34 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44

private theorem byFirst_23_45 (b : ℕ) (low : 23 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 34
  · exact byFirst_23_34 b low bound
  · exact byFirst_34_45 b (by omega) high

private theorem byFirst_2_45 (b : ℕ) (low : 2 ≤ b) (high : b < 45) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 23
  · exact byFirst_2_23 b low bound
  · exact byFirst_23_45 b (by omega) high

private theorem byFirst_45_56 (b : ℕ) (low : 45 ≤ b) (high : b < 56) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54
  · exact first55

private theorem byFirst_56_67 (b : ℕ) (low : 56 ≤ b) (high : b < 67) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first56
  · exact first57
  · exact first58
  · exact first59
  · exact first60
  · exact first61
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66

private theorem byFirst_45_67 (b : ℕ) (low : 45 ≤ b) (high : b < 67) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 56
  · exact byFirst_45_56 b low bound
  · exact byFirst_56_67 b (by omega) high

private theorem byFirst_67_78 (b : ℕ) (low : 67 ≤ b) (high : b < 78) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first67
  · exact first68
  · exact first69
  · exact first70
  · exact first71
  · exact first72
  · exact first73
  · exact first74
  · exact first75
  · exact first76
  · exact first77

private theorem byFirst_78_89 (b : ℕ) (low : 78 ≤ b) (high : b < 89) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first78
  · exact first79
  · exact first80
  · exact first81
  · exact first82
  · exact first83
  · exact first84
  · exact first85
  · exact first86
  · exact first87
  · exact first88

private theorem byFirst_67_89 (b : ℕ) (low : 67 ≤ b) (high : b < 89) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 78
  · exact byFirst_67_78 b low bound
  · exact byFirst_78_89 b (by omega) high

private theorem byFirst_45_89 (b : ℕ) (low : 45 ≤ b) (high : b < 89) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 67
  · exact byFirst_45_67 b low bound
  · exact byFirst_67_89 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 89) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 45
  · exact byFirst_2_45 b low bound
  · exact byFirst_45_89 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [88,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  unfold rootOK at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · exact ⟨_,(alternative_perm s.reverse).trans (List.reverse_perm s),alt⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 88 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=88 ∧
      b*a/88 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide88Irreducible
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
namespace ToroidalSide88Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 88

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

end ToroidalSide88Strong
end

section
namespace ToroidalSide88Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 88 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [88,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[88,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [88,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide88Strong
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
namespace ToroidalSide88Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide88Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→88 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 88 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [88,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=88)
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
  change c.sum=88 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 88 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=88)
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

end ToroidalSide88Irreducible
end

section
namespace ToroidalSide88Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide88Strong
theorem shape88 (A : K→Finset K) (mass : (∑i,(A i).card)=88)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide88Irreducible
end
end ToroidalR8Vertical88

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical88.ToroidalSide88Irreducible.shape88
