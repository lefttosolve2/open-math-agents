import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 94 by 94 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical94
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
namespace ToroidalSide94Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (94*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 94+15 ∧ 3*(3*t+4*q) ≤ 94+8 ∧ 3*p+2*(3*t+4*q) ≤ 94+1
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

end ToroidalSide94Strong
end

section
namespace ToroidalSide94Irreducible
open ToroidalSide94Strong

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
  if word < 64 then 1 else if word < 4722366482869645213696 then 12 else 84

def width (word t q : ℕ) : ℕ :=
  if t < 12 ∧ t+12*q < spanCells word then (word >>> (6*(t+12*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=94-r-2*p-3*t-4*q
  [94-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=94-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 94 ∧ (q=0 ∨ bound < 94*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 94*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 94*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((94*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(94*(e:ℤ)-a*x)+(b:ℤ)*(94*f-a*y)+(c:ℤ)*(94*g-a*p)+(d:ℤ)*(94*k-a*t)+(u:ℤ)*(94*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=94-(a+rest.sum)-2*p-3*t-4*q
  let x:=94-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 94 ∧ (q=0 ∨ bound < 94*u) := of_decide_eq_true ok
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
  have sc : 94*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((94*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 94*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 94*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [94-a,a,0,0,0]) : Wins (a::rest) [94,0,0,0,0] := by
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
  change Wins rest [94-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=94)
    (later : ∀ f : ℕ, f ≤ b*a/94 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [94,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 94-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 94*f ≤ b*a := by
    change score 4 b [94-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((94*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [94-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [94-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [94] [94,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,94,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (11*p+((row.coeff >>> (16*(t+12*q)))%65536)))%2048)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (11*p+(((get i).coeff >>> (16*(t+12*q)))%65536)))%2048)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide94Irreducible

end

section
namespace ToroidalSide94Irreducible
set_option maxRecDepth 32000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,0,0),(1,1,1,9),(1,1,1,10),(1,1,1,11),(1,1,1,12),(1,1,1,8),(1,1,1,5),(1,2,2,0),(1,1,1,13),(1,1,1,6),(1,1,1,7),(1,1,1,14),(1,2,0,0),(1,1,1,15),(1,1,1,4),(1,2,1,10),(1,1,1,16),(1,2,1,9),(1,2,1,13),(1,1,1,17),(1,2,1,12),(1,2,1,11),(1,2,3,10),(1,2,1,8),(1,1,2,9),(1,2,1,14),(1,1,1,18),(1,2,3,9),(1,1,2,8),(1,1,6,0),(1,1,1,19),(1,1,2,12),(1,2,2,9),(1,2,2,10),(1,2,1,7),(1,1,2,10),(1,2,2,12),(1,2,1,15),(1,2,3,8),(1,2,2,8),(1,1,2,7),(1,1,2,11),(1,3,2,0),(1,2,1,5),(1,2,3,12),(1,2,2,6),(1,1,1,20),(1,2,2,11),(1,1,2,13),(1,2,3,13),(1,2,2,13),(1,1,1,21),(1,1,5,0),(1,2,3,11),(1,2,1,6),(1,1,2,6),(1,2,2,7),(1,1,1,22),(1,1,1,23),(1,2,1,16),(1,3,2,14),(1,1,2,5),(1,2,2,5),(1,2,3,14),(1,3,2,12),(1,2,6,0),(1,2,2,14),(1,3,2,10),(1,3,2,8),(1,1,2,14),(1,2,1,17),(1,1,1,27),(1,2,1,4),(1,3,2,5),(1,2,3,6),(1,3,2,6),(1,2,5,0),(1,2,3,15),(1,1,1,24),(1,3,2,16),(1,3,2,11),(1,3,2,7),(2,3,0,0),(47,1,188,0),(1,1,2,15),(1,2,3,16),(1,1,1,28),(1,1,1,25),(1,3,2,15),(1,3,2,17),(1,3,3,9),(1,3,3,6),(282,376,1,0),(1,2,2,15),(1,1,1,26),(94,1,376,0),(188,1,752,0),(1,2,2,16),(1,3,2,19),(1,3,2,18),(1,3,3,11),(1,3,0,0),(376,564,1504,0),(188,282,1,0),(376,564,1,0),(188,235,1,0),(1,3,2,21),(1,3,2,20),(1,3,3,12),(252,160,898,0),(440,645,1666,0),(169,209,650,0),(80,1,414,0),(94,1,329,0),(188,1,658,0),(470,437,1609,0),(329,423,1,0),(1,3,3,0),(153,263,508,0),(326,305,971,0),(92,139,1,0),(376,470,1,0),(1,1,2,16),(1,1,1,34),(1,1,1,33),(1,3,2,13),(1,1,0,7),(1,3,2,9),(1,3,3,10),(1,3,3,8),(1,2,3,5),(1,1,4,0),(94,188,329,0),(121,87,444,0),(70,93,233,0),(37,53,127,0),(222,269,700,0),(43,182,220,0),(162,290,567,0),(43,98,160,0),(557,611,1689,0),(564,564,1974,0),(658,846,1,0),(248,1,832,0),(188,1,846,0),(564,752,1,0),(72,1,448,0),(421,409,1294,0),(125,1,407,0),(207,213,692,0),(15,1,57,0),(237,229,827,0),(100,22,306,0),(94,1,423,0),(94,141,1,0),(3200,4800,12800,31361),(5280,80,18240,52081),(19200,28800,80,168001),(1440,80,7040,14561),(4320,5120,18080,42001),(85,132,1,0),(674,1011,2324,0),(14175,14256,56700,127414),(18630,29727,58725,170587),(79,126,1,0),(9430,6150,34522,77245),(5740,82,22140,49201),(2240,70,8260,21001),(329,470,1,0),(329,376,1,0),(1504,2444,3572,0),(1,1,0,9),(1,2,1,18),(1,1,1,29),(1,2,3,17),(1,3,2,23),(1,1,1,40),(1,1,1,32),(1,2,3,7),(1,3,4,0),(282,470,0,0),(1,1,7,0),(2,3,10,0),(470,658,1,0),(141,220,547,0),(235,329,1,0),(61,88,180,0),(267,314,943,0),(124,217,465,0),(109,250,389,0),(94,188,376,0),(87,174,346,0),(54,1,290,0),(107,187,401,0),(70,134,274,0),(106,175,1,0),(47,84,171,0),(13,1,48,0),(209,304,724,0),(81,1,264,0),(87,127,348,0),(55,97,186,0),(157,165,581,0),(261,254,910,0),(221,261,703,0),(120,159,1,0),(95,160,306,0),(69,97,201,0),(187,239,1,0),(280,429,920,0),(52,74,1,0),(125,181,369,0),(182,195,607,0),(69,63,235,0),(99,110,1,0),(219,288,436,0),(80,160,265,0),(21,25,1,0),(444,538,1366,0),(350,700,1390,0),(141,235,517,0),(538,679,2058,0),(446,716,1512,0),(235,423,799,0),(512,546,1826,0),(201,268,727,0),(282,376,1034,0),(108,202,479,0),(230,286,1,0),(256,384,960,0),(30,76,136,0),(188,282,658,0),(188,188,658,0),(86,135,307,0),(80,162,280,0),(175,175,589,0),(100,106,1,0),(48,94,192,0),(26,86,138,0),(43,63,1,0),(141,188,470,0),(145,212,425,0),(111,167,375,0),(37,1,149,0),(143,212,424,0),(76,148,310,0),(56,56,209,0),(101,160,1,0),(143,196,471,0),(74,106,1,0),(158,236,466,0),(200,331,720,0),(100,115,385,0),(40,90,155,0),(50,64,1,0),(182,135,593,0),(101,123,1,0),(37,74,140,0),(96,118,1,0),(143,212,281,0),(212,318,706,0),(135,179,1,0),(337,539,1119,0),(160,252,1,0),(376,564,1222,0),(271,264,813,0),(321,473,963,0),(92,1,232,0),(618,712,2176,0),(698,698,2260,0),(582,676,1869,0),(584,638,1828,0),(160,140,540,0),(141,141,470,0),(556,656,1,0),(983,1186,3368,0),(444,534,2020,0),(444,722,1915,0),(538,876,2308,0),(547,641,2190,0),(359,321,1410,0),(342,342,1342,0),(484,625,1814,0),(735,735,2818,0),(228,340,1304,0),(684,650,2470,0),(513,701,2124,0),(564,752,1504,0),(543,787,2049,0),(564,752,2021,0),(470,736,1760,0),(564,940,2068,0),(496,476,1780,0),(761,729,2632,0),(368,468,1,0),(731,975,2801,0),(744,754,2518,0),(838,806,2870,0),(274,374,1,0),(607,645,2283,0),(287,497,1073,0),(282,1,1128,0),(325,363,1140,0),(154,303,616,0),(216,362,764,0),(162,242,566,0),(831,787,2373,0),(355,333,1054,0),(398,531,1650,0),(299,519,1287,0),(932,1124,3503,0),(701,621,2351,0),(128,256,430,0),(648,1170,2236,0),(302,301,895,0),(1000,1053,3257,0),(752,1128,2632,0),(316,244,1280,0),(273,459,1133,0),(290,457,1037,0),(162,188,566,0),(539,749,1424,0),(1223,1445,3575,0),(248,367,744,0),(192,267,651,0),(718,911,1961,0),(186,238,1,0),(21,1,123,0),(55,55,259,0),(30,1,154,0),(79,133,476,0),(93,131,476,0),(119,217,528,0),(157,180,702,0),(297,290,1196,0),(118,204,573,0),(215,231,866,0),(222,255,848,0),(204,405,769,0),(143,239,472,0),(280,298,1032,0),(284,351,898,0),(102,126,381,0),(160,127,549,0),(578,571,1828,0),(667,677,2004,0),(164,153,563,0),(29,1,237,0),(60,102,300,0),(55,1,345,0),(94,47,470,0),(17,1,96,0),(71,143,435,0),(78,94,367,0),(188,282,846,0),(31,43,1,0),(94,94,376,0),(414,391,1610,0),(297,395,1009,0),(168,146,529,0),(85,87,297,0),(325,411,1140,0),(272,320,832,0),(86,87,299,0),(82,1,358,0),(53,125,352,0),(94,114,450,0),(53,56,266,0),(101,183,543,0),(75,116,408,0),(82,1,356,0),(184,196,679,0),(419,547,1428,0),(123,1,405,0),(176,218,581,0),(89,119,332,0),(369,471,1235,0),(150,269,481,0),(187,224,635,0),(468,481,1410,0),(738,792,2228,0),(101,185,331,0),(293,347,1163,0),(31,1,198,0),(213,336,840,0),(67,114,275,0),(272,279,828,0),(224,378,795,0),(484,497,1447,0),(477,470,1505,0),(168,235,571,0),(129,31,432,0),(220,382,770,0),(500,502,1495,0),(141,1,517,0),(66,111,224,0),(468,325,1410,0),(117,141,375,0),(249,293,1,0),(124,218,556,0),(188,1,1034,0),(231,201,1039,0),(276,536,1226,0),(94,1,517,0),(93,38,425,0),(242,272,998,0),(168,1,638,0),(273,333,1249,0),(456,262,1858,0),(214,274,1056,0),(152,1,692,0),(278,412,1,0),(179,101,652,0),(617,518,2252,0),(152,1,516,0),(958,1232,3483,0),(303,321,1197,0),(261,353,1016,0),(141,188,1,0),(494,436,1700,0),(162,170,467,0),(834,737,2436,0),(108,168,1,0),(346,519,1350,0),(168,1,732,0),(228,508,1236,0),(466,275,1922,0),(464,676,1970,0),(148,1,654,0),(250,274,896,0),(206,239,934,0),(456,544,2096,0),(152,1,610,0),(253,237,897,0),(270,322,1047,0),(234,388,856,0),(103,195,408,0),(489,434,1707,0),(937,840,2774,0),(334,337,1014,0),(523,472,1501,0),(321,314,949,0),(628,736,2331,0),(286,395,1059,0),(144,206,1,0),(510,534,1704,0),(405,549,1525,0),(298,422,1,0),(308,562,1076,0),(384,474,1268,0),(12166,18328,52140,118501),(226,250,1,0),(928,831,2718,0),(400,508,1348,0),(222,292,663,0),(695,905,2186,0),(67,113,247,0),(477,279,1409,0),(448,528,1344,0),(134,146,422,0),(401,552,1406,0),(316,468,945,0),(548,642,1,0),(311,382,844,0),(484,482,1290,0),(338,488,893,0),(23,1,176,0),(62,292,464,0),(181,129,817,0),(319,526,1338,0),(142,121,727,0),(132,240,694,0),(388,557,1613,0),(80,1,315,0),(94,94,423,0),(3200,80,22400,29681),(235,223,958,0),(381,465,1367,0),(141,282,564,0),(233,256,828,0),(392,653,1510,0),(282,259,1065,0),(308,411,1138,0),(65,145,233,0),(43,58,1,0),(179,273,499,0),(19200,25600,80,164641),(8080,12880,31440,74481),(1600,80,7200,15681),(109,168,333,0),(141,188,423,0),(6400,9600,80,56561),(10400,15200,39200,95761),(3200,6400,12800,31361),(162,189,437,0),(5120,7840,80,45921),(10880,16480,39840,101361),(205,253,932,0),(86,159,359,0),(148,273,639,0),(40,104,183,0),(514,591,1629,0),(308,402,1154,0),(237,338,695,0),(391,568,1348,0),(306,390,974,0),(60,102,214,0),(16000,22400,80,137201),(7520,14080,33440,70001),(243,337,486,0),(12160,18720,48800,112001),(2880,80,15520,29121),(4320,9280,19760,42561),(13280,17360,41120,119281),(15360,19200,46080,137761),(173,213,1,0),(329,450,818,0),(160,299,635,0),(348,446,1143,0),(115,247,411,0),(355,489,726,0),(334,501,1114,0),(59,108,199,0),(6560,10720,28000,61041),(6400,80,28800,62721),(19200,28800,80,169681),(12960,20160,43680,119281),(19200,25600,80,169121),(6400,9600,22400,61601),(265,360,660,0),(880,1200,80,7841),(9200,14720,33120,90161),(113,142,1,0),(16000,25600,80,143361),(8320,16000,35840,80081),(5760,9440,20960,56001),(329,423,705,0),(261,348,598,0),(2400,3200,80,21281),(12960,22240,46320,127681),(350,525,1269,0),(350,560,1354,0),(165,394,780,0),(6561,81,32805,55810),(4860,9720,29160,42121),(376,564,1410,0),(434,538,1458,0),(26244,39366,81,208495),(14175,17415,70875,121096),(9720,17010,53460,84241),(162,236,1,0),(32805,45927,81,260092),(10449,19035,47385,90559),(13122,81,65610,120043),(123,145,1,0),(70,78,213,0),(32805,45927,81,262198),(26892,38718,105948,227449),(7614,81,40338,71605),(11421,25191,49491,104248),(564,752,1598,0),(514,734,1419,0),(9153,10854,35802,81082),(421,504,965,0),(784,1058,2230,0),(180,249,489,0),(554,878,1498,0),(35154,45360,123039,309583),(376,470,940,0),(862,1162,3017,0),(20736,27297,93798,176905),(6561,13122,32805,57916),(807,1205,2561,0),(96,197,327,0),(8262,15957,33615,72658),(12069,81,51516,109513),(7614,7695,34263,68446),(543,689,1198,0),(700,875,1833,0),(979,1324,2694,0),(1034,1504,2914,0),(6561,13122,26244,58969),(28593,27459,113238,251668),(253,362,687,0),(164,268,442,0),(14175,21060,50220,126361),(1050,1400,2475,0),(548,752,1550,0),(1024,1536,2713,0),(39609,47142,81,321166),(29160,45927,104976,266410),(13122,19683,45927,117937),(460,554,1,0),(12069,18063,48276,108460),(156,247,406,0),(611,846,1457,0),(833,1126,2206,0),(18630,31023,65205,167428),(470,564,1,0),(1050,1400,2287,0),(496,674,1294,0),(17577,22275,81,144262),(19683,19683,59049,176905),(423,657,575,0),(1222,1692,2914,0),(846,1222,2256,0),(7047,11745,81,61075),(15147,27459,52002,136891),(42120,69174,136080,381187),(209,297,451,0),(371,454,1135,0),(265,371,928,0),(170,255,564,0),(58,92,191,0),(5084,8118,25912,40837),(3198,82,14022,26569),(212,300,460,0),(422,587,1266,0),(170,255,567,0),(104,180,350,0),(15088,20172,82,111193),(15170,21812,58876,119065),(5986,82,23124,49693),(2870,1394,12546,23617),(168,256,328,0),(83,105,215,0),(13366,17220,82,98401),(23944,33456,70602,185485),(12382,10496,47642,100369),(133,171,342,0),(4674,6724,82,35917),(14104,19434,40754,109717),(17876,18532,54120,141697),(1394,2542,4674,11809),(117,159,1,0),(124,159,310,0),(11234,13202,82,83149),(2542,3690,7790,20173),(14842,19106,48790,121033),(1066,2050,3936,9349),(314,449,615,0),(13366,20582,82,102337),(18204,31570,71340,148093),(5412,6642,20172,44281),(133,177,1,0),(181,269,207,0),(14596,23042,82,113653),(2952,5658,13530,25093),(8610,12874,29028,70849),(8692,14924,29848,73801),(235,282,1,0),(262,347,531,0),(143,199,332,0),(2542,4018,82,20173),(11480,17056,28536,90529),(136,180,1,0),(185,273,213,0),(12136,19106,82,95449),(14186,24190,52562,117589),(5740,9758,18942,48217),(2788,5248,9594,24109),(6230,8120,70,55441),(500,753,1071,0),(448,587,1344,0),(348,521,1035,0),(27556,41334,83,191731),(28718,49468,115951,214556),(25315,23240,94869,188992),(8715,14525,37018,67563),(11952,83,42994,93127),(12865,25398,51460,102257),(433,678,1130,0),(163,226,389,0),(27556,48223,103335,208165),(34943,55776,118607,264771),(24817,49634,86071,195383),(5184,6912,72,41185),(5184,72,20736,43561),(360,430,1,0),(896,1250,2112,0),(520,674,1300,0),(16102,21248,83,111387),(320,471,843,0),(1128,1692,2820,0),(9628,16849,38097,73954),(35773,64076,128152,280292),(10368,10368,41472,87121),(179,245,232,0),(14112,21168,84,91561),(7308,15372,36036,54601),(17892,34440,68880,130621),(6216,12432,20160,44941),(5476,8214,21904,41441),(1036,74,4218,8141),(385,412,1,0),(487,567,1,0),(150,288,85,0),(818,890,1,0),(800,890,1,0),(391,436,1,0),(1327,1445,279,0),(270,364,893,0),(209,296,661,0),(147,245,517,0),(75,115,1,0),(666,837,1350,0),(561,730,1346,0),(468,663,117,0),(452,529,1,0),(397,413,1,0),(64,97,1,0),(507,599,509,0),(290,702,1385,0),(415,795,2430,0),(431,1080,2537,0),(506,694,1,0),(402,607,1970,0),(219,357,876,0),(234,285,1,0),(289,390,1409,0),(648,1006,2186,0),(1491,1923,4581,0),(1014,1427,3197,0),(732,1126,2355,0),(328,451,990,0),(291,372,1126,0),(440,629,1995,0),(233,256,1050,0),(275,416,1,0),(271,402,701,0),(217,327,1003,0),(359,583,1396,0),(310,340,1098,0),(238,389,912,0),(416,591,1664,0),(313,455,1252,0),(468,651,1593,0),(483,668,1697,0),(81,133,275,0),(223,308,1,0),(143,286,479,0),(693,878,1421,0),(559,747,1222,0),(280,388,668,0),(894,1222,1224,0),(406,734,1492,0),(684,1123,2736,0),(522,670,1,0),(1210,1521,4390,0),(821,1209,3284,0),(650,911,2600,0),(275,476,1310,0),(530,567,1932,0),(377,731,1462,0),(658,940,1,0),(1360,1714,4357,0),(907,1261,2852,0),(626,1036,2160,0),(402,559,2213,0),(599,770,1824,0),(778,1157,2582,0),(291,582,1004,0),(224,317,1,0),(1615,1950,1775,0),(984,1218,1068,0),(1365,2112,1911,0),(1078,1627,1617,0),(12859,16940,77,162317),(53361,71148,77,667591),(94864,136367,88935,1191191),(111958,162008,183414,1418957),(78001,118580,134365,994841),(31647,46970,63294,408409),(1385,1544,1052,0),(1316,1692,1504,0),(1348,2007,1949,0),(2261,3603,3101,0),(2377,4181,3481,0),(59290,83006,77,764457),(41580,53592,77,518365),(2170,2786,2043,0),(1819,2468,2021,0),(3191,4370,2649,0),(889,1617,1106,0),(41580,50127,77,518365),(94325,126357,99561,1196427),(116732,172942,196735,1526295),(5082,77,12705,70687),(21120,24480,34560,342721),(1,1,2,17),(1937,2391,1395,0),(928,1055,1391,0),(2085,2367,2160,0),(1230,1663,1456,0),(684,855,683,0),(2684,3614,2537,0),(3070,4580,3080,0),(59290,77077,77,757912),(36575,48202,73997,472550),(137753,206206,204358,1807730),(25333,44352,50666,348195),(17787,17787,41503,243475),(29,39,1,0),(173,221,599,0),(114,159,357,0),(33,57,123,0),(67,67,239,0),(370,450,1190,0),(247,344,930,0),(189,315,673,0),(225,254,1,0),(231,325,337,0),(112,169,595,0),(67,94,228,0),(189,315,665,0),(2574,4212,78,29953),(17082,23166,95472,210289),(13338,21996,75348,166609),(12714,22230,73242,159745),(7878,8034,32292,97345),(3978,6240,19890,51169),(702,78,3276,9361),(221,252,1,0),(179,247,309,0),(643,894,1956,0),(285,407,855,0),(243,379,700,0),(282,470,893,0),(113,151,325,0),(15366,23088,78,176593),(10920,15678,39390,130417),(6396,12324,36894,82993),(13884,21294,53976,173473),(195,226,1,0),(181,253,119,0),(987,1410,2303,0),(383,548,820,0),(210,315,480,0),(149,285,379,0),(19656,25740,78,222145),(208,283,159,0),(209,374,330,0),(393,536,1095,0),(843,1257,1967,0),(232,436,548,0),(75,1,192,0),(19188,25272,78,218401),(3844,3844,11532,57537),(521,644,1013,0),(96,134,145,0),(330,530,480,0),(790,1020,1464,0),(109,112,277,0),(27378,39546,78,325105),(18720,24804,78,214657),(26442,41808,78078,330721),(2106,78,4914,26209),(7626,12152,62,114081),(576,718,1101,0),(570,611,635,0),(313,429,304,0),(167,266,208,0),(1101,1455,1681,0),(721,1094,1220,0),(27378,36504,78,323857),(21762,28314,78,252721),(9610,13454,62,142353),(11036,16554,22010,165169),(610,786,503,0),(522,900,630,0),(687,854,1083,0),(1410,2256,1974,0),(512,879,775,0),(9126,12168,78,108577),(43368,59280,45942,513553),(27924,41886,36426,335713),(1638,78,4134,21217),(4340,4836,62,63489),(13454,19220,62,201377),(749,952,897,0),(1122,1308,684,0),(514,734,388,0),(1079,1344,916,0),(1380,1922,1292,0),(1405,2015,1686,0),(1030,1530,1203,0),(639,1266,1016,0),(585,975,691,0),(27378,36504,78,327601),(26364,38454,12012,316369),(53898,76284,90402,653329),(22932,35100,38064,280801),(8502,8502,18174,106081),(1860,2356,62,27777),(6820,9424,62,102177),(1028,1173,1115,0),(910,1164,528,0),(655,915,626,0),(296,439,285,0),(189,365,239,0),(334,557,390,0),(552,1190,891,0),(19578,27066,78,238369),(38298,49842,55380,456145),(41886,60138,76050,515425),(17238,28236,26442,214657),(8268,15366,15288,106081),(9282,16068,20826,119809),(11310,78,24882,144769),(15376,19220,62,230145),(15624,18786,15438,230641),(4836,62,6324,71425),(133,175,1,0),(508,622,1,0),(618,906,1042,0),(636,708,1766,0),(410,656,1444,0),(263,411,1032,0),(697,886,2087,0),(647,1077,2494,0),(178,281,581,0),(301,602,1017,0),(37446,62410,79,405271),(31600,42897,146071,354316),(30020,53799,161160,349576),(9638,19434,45425,116131),(454,472,1,0),(508,632,1,0),(214,296,254,0),(872,1324,2909,0),(526,658,1681,0),(1226,1745,3925,0),(398,593,1384,0),(497,809,1542,0),(301,602,1032,0),(8611,28045,70547,118501),(28045,50639,147335,330616),(12877,22831,68414,158791),(12482,18723,56169,154051),(442,462,1,0),(214,262,1,0),(569,712,805,0),(724,972,1954,0),(670,991,1947,0),(301,602,1047,0),(20698,33101,79,226336),(27492,47795,107124,318766),(7189,11613,34839,82951),(28677,50639,121897,344836),(498,538,1,0),(1012,1209,723,0),(514,639,750,0),(1206,1482,2172,0),(508,692,1146,0),(309,447,727,0),(460,732,1138,0),(49928,68651,79,532066),(116,144,1,0),(585,745,261,0),(631,752,1039,0),(724,878,1186,0),(469,635,1061,0),(171,247,381,0),(41238,51903,79,437266),(23147,33101,79,251221),(16384,24576,64,220801),(8192,8192,24576,111361),(626,754,276,0),(1892,2514,2448,0),(1960,2506,3270,0),(562,786,1010,0),(402,769,1002,0),(10507,13509,79,112576),(49928,68651,79,539176),(38868,54905,83977,430156),(7742,19197,19197,92431),(20480,32768,64,281281),(1877,2314,1748,0),(926,1136,1406,0),(2238,3072,3138,0),(333,535,506,0),(1026,1814,1709,0),(7031,9717,79,78211),(49928,62410,79,533251),(79790,106413,67071,866236),(49770,71337,61383,547471),(28672,40960,64,389761),(24576,36864,49152,336961),(1040,1273,895,0),(1538,1822,2308,0),(1596,2196,2308,0),(857,1566,1204,0),(906,1614,1548,0),(18723,24964,79,207376),(21488,26623,79,229891),(86900,118263,67071,952741),(97960,141094,123556,1087831),(92430,140462,130666,1033321),(28672,40960,64,392641),(12608,19200,25088,174721),(12288,20480,24576,171841),(2632,3114,2114,0),(395,542,335,0),(1035,1470,1099,0),(359,581,384,0),(2712,4616,3800,0),(15958,20382,79,175381),(84056,110679,56090,917191),(98355,128533,112812,1071241),(98592,142042,115735,1086646),(17854,29941,23937,201451),(3200,3840,64,43201),(43,66,1,0),(226,260,1,0),(369,510,491,0),(600,750,1875,0),(312,437,1092,0),(186,317,639,0),(94,154,333,0),(16000,28800,92800,178081),(6880,15120,51760,81761),(4880,9040,26400,56561),(2640,5120,13200,31361),(87,124,1,0),(282,329,1,0),(195,269,306,0),(193,268,579,0),(8480,15520,80,90721),(19200,28800,80,191521),(16240,29520,70320,179201),(17520,29200,77120,189281),(6960,11600,35280,75601),(19600,33360,73600,216161),(14880,26560,67120,168561),(10560,16960,41280,119281),(3200,80,12800,37521),(134,155,1,0),(162,189,190,0),(127,187,272,0),(163,258,351,0),(783,1044,1804,0),(875,1242,1846,0),(518,810,1146,0),(193,334,470,0),(94,1,235,0),(12640,19520,80,130481),(3680,4800,80,35841),(19360,29440,51360,201041),(13680,22080,50640,154561),(1520,3040,5840,17921),(155,178,1,0),(372,498,644,0),(307,544,689,0),(783,1044,1811,0),(502,797,1086,0),(401,717,960,0),(242,433,609,0),(188,188,470,0),(21120,27040,80,208321),(19200,25600,80,189281),(18720,28320,44160,194881),(333,420,390,0),(474,663,807,0),(809,1110,1562,0),(415,731,988,0),(165,331,410,0),(157,247,404,0),(52,1,124,0),(25600,35200,80,259281),(11200,14400,80,109761),(35040,52800,75360,366241),(10890,17424,66,136753),(3828,6666,12144,49435),(470,517,752,0),(723,1113,943,0),(240,354,338,0),(593,823,938,0),(798,1196,1328,0),(141,235,235,0),(25600,32000,80,256481),(13760,17440,80,136641),(38560,55440,45840,398161),(19040,24480,29440,189841),(37440,56640,53760,389761),(37600,61440,58240,395361),(32160,50400,64000,342161),(3234,4686,66,40195),(14784,22176,28512,184801),(329,423,376,0),(817,955,1163,0),(805,1072,999,0),(553,930,652,0),(664,870,1099,0),(14400,17600,80,143921),(22400,25600,80,216161),(44640,61360,54240,458641),(23360,29200,34160,231841),(22080,30480,31920,226801),(27840,47840,38720,296801),(11880,17688,66,149689),(9372,14718,18414,119197),(15576,24882,33330,199123),(946,1070,747,0),(809,979,754,0),(681,903,653,0),(670,1005,754,0),(1270,1905,1498,0),(300,515,365,0),(705,1269,940,0),(423,893,564,0),(28800,38400,80,300721),(15200,20640,80,157921),(25600,28800,80,246401),(30000,41680,30960,310241),(45760,58000,50720,455281),(19360,25760,24640,197121),(63680,92320,79520,655201),(73600,114880,108560,770561),(20000,38800,34800,218401),(17292,24552,66,217141),(17424,28314,34848,225457),(17028,23958,24552,210673),(19932,29898,34716,250405),(129,215,1,0),(564,658,1,0),(470,658,658,0),(525,700,829,0),(392,521,1176,0),(745,1104,2145,0),(311,622,1065,0),(188,1,470,0),(33048,47304,81,303265),(43416,62532,163863,420148),(29889,45927,131949,293788),(36450,57267,131463,366445),(15795,28674,66420,169534),(5832,7047,22113,62128),(2176,2924,68,23869),(658,752,1,0),(856,1035,941,0),(1374,1726,3083,0),(547,669,1277,0),(1263,1536,2762,0),(460,690,1096,0),(940,1504,2350,0),(268,278,670,0),(39366,52488,81,360127),(31590,44064,109026,301159),(32805,52488,124659,344332),(878,1009,972,0),(1025,1410,2286,0),(311,386,630,0),(1575,2100,3503,0),(602,978,1438,0),(39366,52488,81,362233),(44469,61479,138024,423307),(37989,56295,113481,373816),(1118,1346,1432,0),(1954,2640,3778,0),(1211,1407,2282,0),(926,1136,1841,0),(926,1510,2208,0),(45927,59049,81,420148),(21546,31752,69336,210601),(24381,38556,65205,243244),(23120,36992,68,264317),(10132,17544,32640,119341),(6256,6800,18768,74257),(485,570,595,0),(972,1110,1251,0),(2044,2576,2604,0),(1288,1564,2028,0),(1202,1622,1832,0),(1280,1920,2036,0),(638,1147,1061,0),(26244,32805,81,242191),(33291,37260,81,292735),(46494,56457,86589,428572),(79461,108783,129681,751843),(95337,142479,158436,917164),(11421,19116,22842,113725),(32368,46240,68,364209),(29240,43860,57324,332385),(154,176,338,0),(940,1128,1034,0),(1977,2713,2807,0),(1137,1344,1516,0),(2037,2883,3090,0),(1338,2504,1972,0),(535,963,939,0),(31185,34911,81,274834),(46656,63423,58320,441208),(72414,109512,124254,709723),(20250,33534,31428,200071),(55566,92178,100845,551773),(25434,41634,58077,261145),(32368,46240,68,366861),(23324,34068,41752,265201),(27744,43656,63240,323545),(414,483,862,0),(51,73,119,0),(356,498,889,0),(15908,19844,82,130873),(18286,25584,54776,158917),(10906,16564,38622,103321),(356,421,713,0),(264,352,563,0),(132,176,303,0),(417,592,821,0),(495,688,1150,0),(568,860,1244,0),(320,561,819,0),(39,1,94,0),(15580,19516,82,128905),(21648,28946,50840,184993),(418,423,607,0),(667,737,1165,0),(294,414,537,0),(556,848,1228,0),(356,663,887,0),(108,168,261,0),(35,60,85,0),(18614,22550,82,153013),(30258,40426,59450,258301),(498,675,731,0),(173,241,259,0),(629,868,1076,0),(75,123,129,0),(11726,13448,82,97909),(33784,44116,38540,287329),(22304,30094,37884,193357),(15990,23944,27060,141697),(3430,4900,70,34861),(817,1032,793,0),(208,289,259,0),(510,705,863,0),(18040,22304,23042,152029),(26158,34276,47806,227305),(6642,10004,11480,59533),(11316,21976,26650,109225),(12950,16800,70,129361),(13300,20720,23520,138601),(1034,1222,1128,0),(537,674,1024,0),(282,376,658,0),(705,987,1645,0),(1189,1893,2863,0),(342,570,874,0),(111,222,274,0),(41334,55112,83,321377),(32204,41500,83,244685),(34445,48223,89557,272988),(63910,93624,173802,525889),(50381,82419,151143,434589),(1692,1974,2820,0),(1568,2356,2901,0),(7221,11537,83,60259),(34445,41334,83,256554),(21912,36354,63163,187166),(31706,40836,62831,243772),(58930,94454,160024,500325),(58930,100181,162680,512194),(6889,13778,27556,68476),(4819,5917,61,50326),(397,501,502,0),(1036,1199,1618,0),(1595,2020,2042,0),(529,667,846,0),(1500,2257,2663,0),(40919,44903,83,301291),(35856,56025,81838,302204),(20584,24568,51958,158863),(45318,74036,87814,383461),(20667,27556,34445,162515),(36288,51840,72,331057),(4320,6048,72,38809),(11224,15616,61,118097),(545,690,1017,0),(734,731,1213,0),(625,750,1111,0),(514,771,1198,0),(17640,21168,84,118441),(30492,40656,51492,215461),(10416,13188,23604,72241),(19656,26712,46368,142801),(15204,27048,40740,120961),(852,1074,1,0),(1128,1504,1,0),(503,775,1272,0),(2496,3933,1609,0),(3816,9477,2404,0),(119,149,1,0),(66,100,77,0),(600,930,1,0),(817,983,515,0),(1696,2408,1045,0),(3099,7294,1640,0),(2923,7977,1839,0),(262,227,690,0),(502,502,1186,0),(231,261,1,0),(419,499,199,0),(1497,3970,897,0),(788,1083,1577,0),(358,481,1860,0),(662,971,980,0),(1064,1267,245,0),(811,918,535,0),(1004,1451,295,0),(852,1116,354,0),(493,795,639,0),(1133,2659,718,0),(31768,49096,76,497269),(10336,15580,76,159373),(24928,33592,76,367309),(34124,54644,49780,530785),(19304,36024,18468,304381),(20216,46208,20216,325585),(24016,51300,22192,380305),(1,2,2,17),(15276,38000,15276,242137),(1,2,3,18),(6232,8056,18772,105337),(3032,3980,2887,0),(1484,1736,931,0),(2384,2628,1802,0),(904,1302,796,0),(3132,3712,1740,0),(3002,4550,1569,0),(3157,5516,2324,0),(33957,55594,77,509202),(65219,88935,77,913683),(65219,83006,77,883576),(24563,36806,29722,350813),(106106,150920,124509,1477862),(118118,201355,133210,1721336),(133287,318395,138215,1985754),(35574,35574,94864,541927),(35574,77,94864,555017),(1,1,1,39),(490,629,285,0),(425,538,339,0),(684,760,467,0),(995,1437,455,0),(722,889,440,0),(1851,3000,1045,0),(1550,2946,993,0),(33462,45630,78,442417),(8346,11934,78,111073),(23478,25818,78,282673),(3978,4446,78,47425),(43836,62712,26598,572209),(23712,30966,29562,300769),(35802,55380,51246,480481),(92742,205140,114504,1301665),(11622,25038,12480,160993),(40794,120510,47346,582193),(14508,37518,14508,200929),(16848,20982,48360,245233),(14118,7254,36036,200929),(1426,62,5518,27361),(1226,1488,528,0),(1256,1284,492,0),(2182,2858,1998,0),(2398,2818,1137,0),(2237,3473,2013,0),(3194,4481,1820,0),(626,1079,410,0),(567,1351,944,0),(126,565,226,0),(114,1,278,0),(68651,87374,79,825946),(68651,81133,79,796321),(32548,49375,39263,407641),(60672,74339,34681,693226),(49375,54826,50086,542731),(100804,148599,84056,1221736),(84609,114629,81212,994216),(82871,138566,115498,1047541),(105307,259436,103174,1353271),(31205,74892,31205,401716),(448,64,1600,7756),(3136,3136,10624,52876),(962,1205,380,0),(593,653,507,0),(1547,2243,769,0),(874,1137,529,0),(1351,2229,834,0),(445,979,773,0),(380,1045,634,0),(129,515,259,0),(166,641,272,0),(58560,68960,50880,622161),(32720,43040,27600,355601),(71600,87520,78000,758241),(33440,51200,24160,371841),(22400,32000,22400,245281),(130480,304320,130480,1560161),(16320,35600,13760,190401),(27120,73120,59120,350561),(8580,66,26400,131741),(1716,8580,5610,27791),(8580,4290,25014,124811),(2706,66,8382,41665),(1,3,3,20),(988,52,5148,20441),(1976,3952,10244,40825),(1,1,1,36),(1,1,1,35),(2396,3065,1256,0),(2770,3178,1824,0),(4565,5786,2712,0),(269,306,182,0),(2278,3424,1531,0),(1645,3387,2817,0),(2562,5019,3540,0),(906,2329,1288,0),(1322,5262,1974,0),(160,1146,361,0),(148230,176499,161352,1452088),(120447,133893,126360,1138294),(70794,100359,113643,741313),(116964,147582,122472,1141453),(160461,255798,164835,1664794),(1,3,3,14),(131949,325134,270945,1559494),(125874,310635,251748,1491049),(9720,34830,19683,116884),(6800,9520,68,83981),(10472,16388,5984,130833),(12784,23392,10336,163541),(1,3,3,18),(3080,55,13640,54393),(9240,9240,40095,160213),(9240,4620,38665,154493),(8525,55,38665,154506),(8526,27888,42,195014),(7308,28434,28434,170431),(3654,42,30618,91768),(1218,3654,10416,31162),(928,29,20764,41497),(1,1,1,47),(1,1,1,46),(1903,2369,843,0),(922,995,541,0),(497,632,295,0),(1253,2191,1565,0),(350,937,469,0),(545,1223,697,0),(442,1998,698,0),(269,906,365,0),(235,1551,517,0),(30586,37392,27224,272077),(39852,43788,32882,338005),(78638,110618,64534,715369),(26076,34686,25748,233701),(37228,82902,77900,403933),(16646,50840,30586,183025),(2952,13530,5904,32473),(6300,7980,70,68041),(11830,15190,70,126841),(13580,19390,1680,148261),(12740,17710,12740,138601),(17710,27930,1330,192781),(18900,45150,13300,218821),(16100,64750,48580,226801),(1334,58,5104,20233),(1334,2668,5104,20233),(1334,1334,4930,19537),(1566,4176,11890,29281),(2494,58,9628,38341),(2494,2494,9454,37645),(4692,14674,14674,87841),(4370,16514,3128,84805),(1288,3634,14398,28777),(782,46,5290,15769),(782,782,5198,15493),(782,782,5106,15217),(230,46,1702,5017),(1870,10642,34,53101),(374,34,5746,11449),(374,374,5644,11245),(1,1,1,31),(22,22,1474,1465),(1650,2011,965,0),(1535,1809,1096,0),(1075,1785,1340,0),(2632,5922,3384,0),(2368,4736,2699,0),(1376,4070,1694,0),(1277,4313,2072,0),(1682,5328,2188,0),(115,669,202,0),(360,1842,885,0),(129812,166830,142262,1068211),(72957,83913,85158,577930),(55112,89474,52539,472022),(107568,295729,179280,1057255),(58930,250245,105991,577017),(56938,237795,95118,565148),(35136,36144,72,319177),(22320,28656,6048,212257),(28872,37296,26784,274825),(36288,51840,36288,352441),(23976,39960,23688,239185),(67968,141048,42912,686665),(18000,77400,61920,237601),(13608,47952,49248,178201),(17208,75960,45576,210673),(12200,61,39650,158401),(12200,12200,38979,155717),(2440,6100,8113,32253),(37332,83326,144326,505979),(3172,15128,15128,50997),(1647,61,5429,21528),(427,11529,2074,8108),(14274,46421,71187,214776),(10858,61,35624,142319),(9200,29200,29200,145817),(15900,57250,37800,258006),(5850,50,31950,95734),(5850,5850,31400,94084),(650,5850,4450,13234),(15100,59150,115000,287684),(5300,50,30300,90795),(100,5300,1150,3345),(5460,22776,39,113741),(1677,7332,39,36532),(1092,6045,4368,24069),(2184,39,24492,48929),(2184,2184,24063,48071),(2184,1092,23205,46355),(195,39,2613,5182),(476,28,17276,17260),(476,476,16968,16952),(937,937,624,0),(539,700,530,0),(534,534,354,0),(609,1204,696,0),(307,425,307,0),(299,598,319,0),(1046,1829,1046,0),(732,2092,836,0),(28,115,93,0),(96,437,194,0),(121,557,272,0),(95508,126420,78372,693421),(36036,59724,48048,285601),(48804,118188,71568,419581),(15792,63504,33264,144561),(35280,147168,73584,332641),(2772,10752,4452,25201),(3024,32004,10668,33601),(1,1,0,8),(13616,18944,22274,119141),(12358,14134,12358,98791),(48174,68302,27454,401821),(13986,24864,11248,122841),(222,3404,1850,4441),(5402,23014,18130,63641),(3700,22570,12358,43291),(5254,74,19314,57801),(6400,7680,64,60801),(11712,16256,832,112961),(5312,24192,24192,75521),(5312,29952,22464,73921),(2496,14592,12864,34621),(3564,54,15984,47821),(1188,3564,5454,16231),(324,1782,1674,4891),(9720,29808,57564,143941),(216,3402,6372,8101),(3294,54,15174,45401),(3294,3294,14904,44591),(3132,17334,28674,57821),(3024,54,14364,42981),(748,2420,44,11931),(176,616,44,2921),(132,484,44,2271),(2992,11924,2992,47561),(924,4004,2772,15891),(748,44,6424,12781),(748,1496,6424,12781),(748,748,6204,12341),(792,7656,11484,19801),(1276,44,12144,24231),(1276,1276,11924,23791),(408,2244,34,8881),(136,34,3264,3241),(408,408,9554,9531),(408,204,9214,9191),(238,34,9214,9201),(2450,2821,2032,0),(1102,2614,1102,0),(576,2494,944,0),(556,2340,954,0),(684,3112,1171,0),(89,1,469,0),(80325,98600,67745,511786),(100555,143480,129965,686206),(19805,70975,31960,159886),(20230,67235,27880,159886),(5015,51850,20740,52867),(9520,90100,60350,126991),(46512,62548,26980,337213),(79648,127072,66500,602605),(41800,90060,72048,355681),(19076,82004,41572,188785),(20672,61864,37088,185365),(10336,73340,29336,105337),(37924,199880,79952,361837),(3952,76,12160,36325),(3268,44308,16948,41041),(1876,2747,2948,16282),(11725,13735,6566,92863),(29279,45761,9782,247231),(45292,84286,28274,393157),(12529,57754,37051,135676),(469,16750,4355,15076),(18492,78256,64588,194221),(11926,70484,35242,129043),(4757,67,31423,62776),(2842,58,10498,31348),(2842,2842,10324,30826),(406,2842,1798,5248),(4292,9106,38164,57970),(2320,11194,21112,35497),(8758,30508,46516,113275),(2668,58,9976,29791),(2668,2668,9802,29269),(3596,10556,37120,55891),(2146,12238,12238,30277),(2494,58,9454,28234),(2204,20590,11368,29800),(3920,12397,7840,49429),(7399,23422,7399,93538),(3479,11515,6958,45919),(6517,21658,6517,86500),(3920,49,26068,52057),(3920,3920,25627,51175),(784,1960,5341,10603),(3038,19649,25676,49834),(2744,16268,24745,46747),(3479,49,24745,49420),(3479,3479,24304,48538),(2597,27734,27734,50275),(3038,49,23422,46783),(4960,19120,40,76357),(4600,18400,40,73486),(4240,17680,40,70615),(1240,40,20920,20890),(1240,1240,20560,20530),(1240,1240,20200,20170),(440,4480,11680,10801),(80,40,1840,1819),(880,880,19480,19459),(282,282,141,0),(654,648,430,0),(814,814,534,0),(614,598,398,0),(647,633,422,0),(1407,1561,1115,0),(1533,1533,1067,0),(204,943,311,0),(190,785,295,0),(89,367,131,0),(190,761,273,0),(25,1,107,0),(7,137,79,0),(30788,50654,38614,193673),(27004,31734,31390,153425),(10922,33024,12728,75681),(3268,16598,22962,36881),(3010,18060,8514,24769),(3784,25542,16082,37841),(258,86,17974,17969),(22698,32292,25272,147889),(14430,25194,20202,99841),(30186,74880,45240,224017),(11466,54522,17550,86113),(10686,53898,19422,86425),(9906,52338,18954,84865),(5694,57798,19266,52105),(4758,55926,18642,51169),(15050,19670,4130,103601),(16940,20930,9240,114521),(30870,43820,20790,213921),(700,2660,2730,7001),(1750,10150,5950,16801),(1610,9870,5740,16521),(1470,70,7490,14897),(70,4270,2730,3081),(1860,2108,62,13889),(7254,9672,8308,56297),(5022,62,15190,45409),(5022,5022,14942,44665),(1674,5022,5270,15649),(14756,28954,54870,137169),(4278,14942,14694,42657),(1364,8370,7068,17113),(558,3162,3782,7441),(4774,62,14446,43185),(682,4774,2294,6729),(1736,9238,9486,19377),(310,6758,6758,8185),(3782,18166,18166,43153),(4526,62,13702,40961),(4712,30814,26598,53361),(1240,13950,6758,16121),(434,62,12958,12945),(1242,54,6534,12977),(1242,1242,6426,12761),(1242,1242,6318,12545),(1026,5562,9882,13609),(2862,12906,20790,35857),(2646,12474,20034,34777),(378,54,2106,4129),(1134,1134,6102,12121),(918,7182,7182,12529),(270,2322,2322,4105),(1026,54,5886,11697),(810,13122,6966,12313),(46,184,46,609),(874,46,10902,10865),(46,874,782,745),(874,874,10534,10497),(2070,10810,32430,30361),(1886,10442,31326,29441),(690,46,10350,10321),(230,690,3542,3513),(506,5658,10810,10305),(506,46,9798,9777),(498,580,516,0),(376,642,298,0),(566,1822,709,0),(556,1748,724,0),(488,1640,627,0),(37,1,127,0),(97,916,458,0),(83,888,444,0),(20271,27144,19923,100486),(66468,155295,66468,372709),(4176,41238,11658,29905),(29580,156948,78474,205843),(10440,57594,20358,70645),(13050,88740,54114,118147),(1479,87,32364,32348),(870,33147,32364,32278),(261,37410,37410,37150),(99200,119680,83840,521361),(122400,183600,142320,688801),(68160,140000,84000,410481),(89280,178560,106720,532561),(25280,107600,43040,164641),(47760,158880,69920,301841),(22480,102000,40800,159041),(42160,166400,66560,290641),(23200,78000,31200,153441),(13040,108240,36080,95201),(11360,95280,31760,89601),(9680,101520,33840,91841),(70956,79716,41318,389383),(4964,11972,8979,34238),(16206,63802,29200,111399),(15184,73438,36719,116509),(14162,60736,30368,107311),(7081,73,27667,55238),(6059,63802,31901,57744),(5037,61758,30879,56722),(42900,58740,39600,272581),(11880,60654,50424,101214),(14388,85140,56760,127513),(10494,70818,43362,101179),(1584,66,24552,24529),(66,5742,5742,4621),(6136,59,25252,50401),(6136,6136,24839,49575),(6136,3068,24013,47923),(3186,15635,19470,30976),(15104,46138,74871,134639),(14278,48675,69443,131748),(13452,44368,69915,126379),(12626,45371,64900,123488),(5723,59,24013,47930),(5723,5723,23600,47104),(4897,29264,29264,48735),(1121,12331,12331,15695),(4071,26786,24072,45431),(1829,16874,16874,26433),(1062,59,4602,9115),(4484,49501,23069,45018),(3658,46433,24131,44605),(156,52,1508,1464),(2340,2340,21528,21484),(2340,2340,21164,21120),(988,4420,17212,11285),(5564,21632,64896,59333),(104,1196,7748,2549),(1612,6968,24128,19293),(104,52,1144,1107),(1976,1976,20436,20399),(3224,20644,41288,39677),(2860,21268,42536,39677),(2496,19188,38376,37129),(1612,52,19708,19678),(312,6708,5876,5461),(122,165,86,0),(181,487,221,0),(55,382,166,0),(49,400,200,0),(43,388,194,0),(10032,54560,20944,61249),(13200,65120,32560,84481),(2992,13288,4576,17425),(616,88,7216,7189),(968,17600,17600,16633),(352,8536,8536,8185),(440,14432,14080,13993),(55432,62074,55432,241081),(410,5904,2378,3445),(2214,17466,7298,15253),(984,7298,2460,6643),(574,8610,4018,6889),(21812,29032,29032,106705),(3952,11248,5624,22345),(76,76,304,499),(3724,28576,12692,24853),(3268,29032,14516,25765),(2812,28120,14060,25309),(2240,9800,6300,14101),(5250,20650,19390,35701),(3780,14840,16240,27301),(4550,19250,17920,33391),(4200,17080,14000,30241),(1190,70,11410,11377),(490,7280,6790,6301),(770,12950,12950,12181),(8576,9472,64,45313),(6144,8768,3904,34177),(1856,64,6016,11917),(1856,3712,6016,11917),(64,1856,448,781),(832,5632,5120,6913),(1600,5376,6464,11329),(768,5504,5184,7297),(1472,5120,6208,10945),(704,5376,5248,7681),(1344,4864,5952,10561),(3520,64,11392,22675),(3520,3520,11200,22291),(3136,14656,14656,23041),(2944,14272,14272,22657),(2752,13888,13888,22273),(2560,10688,12736,20353),(2368,13120,13120,21505),(832,64,2752,5401),(1472,14464,7232,11521),(640,7040,3520,5761),(1088,13696,6848,11521),(448,5632,2816,5185),(1508,58,10672,10621),(1508,1508,10498,10447),(1508,754,10150,10099),(1334,4756,11600,10267),(1276,3886,11020,9745),(406,2552,5220,4003),(1160,3654,10382,9223),(1102,4292,10672,9571),(1334,58,10150,10105),(1334,1334,9976,9931),(1160,6206,11252,10093),(2146,10730,21460,19315),(986,5858,10730,9745),(1798,10034,20068,18271),(232,58,1972,1933),(986,10904,10904,9919),(812,9976,10382,9571),(638,10208,10208,9571),(41,368,184,0),(113,708,354,0),(103,688,344,0),(31,348,174,0),(3471,89,24564,24526),(3026,29281,27768,26256),(2581,30616,30616,28036),(2136,25187,25543,24476),(16548,90468,30156,73921),(15288,77364,25788,69721),(14028,85428,28476,71401),(12768,66612,21672,63421),(8927,55142,27571,46216),(8137,53562,26781,45426),(7347,45504,25201,43056),(296,74,1924,1881),(2886,23606,21682,20721),(148,3848,3848,2591),(7452,46437,20424,38986),(6762,42021,22701,38641),(6072,44022,20493,37951),(3776,64,19904,19846),(3776,3776,19584,19526),(3776,3776,19264,19206),(5184,13056,39168,28801),(10048,21376,64128,54081),(2432,8256,24768,15041),(9408,20096,60288,50881),(3456,64,18944,18891),(1152,3456,6464,6411),(6272,19648,39296,36161),(5952,18752,41472,35521),(5632,18368,36736,33921),(448,64,2624,2576),(1408,12736,12736,9921),(192,4736,3072,2241),(34,168,101,0),(32,146,97,0),(10,68,59,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x28c39000000000000b34f45300000000930e41251600000028c39049459800000b34f45355765b00a30e41251661a71e28c39049459869c7a0,0x0,0⟩,
  ⟨[3],0x17,0x10,0⟩,
  ⟨[4],0x10620a30e41251661a,0xf01dffbf00100400801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000850080e07b6074806c4062a057a04b403d802e601de00c0,0⟩,
  ⟨[5],0xc51c900000000000418828c00000000314724b35000000010620a30e4540000051c92cd3d255700418828c3904d661b14828c3904945d96dd,0x3bef7cef7debbcf78eefddbbaf74ee7dcbb8f70ede0e81d03a0740e80500a01a037b776ded81382f85f0be17c2704e09c1382704e09c1382704e05e0bc1782f05e0bc0500a0140280500a0140280500a0140280500a014037b5f6aed21342684d10c104210420841082104108210821042084108208410821040900a0140280500a0140280500a0140480500a0140280500a0140280500a014028090120140280500a0140280500a0140280500a01402bb4767ecc2182684d09a1342084108410821042084104208410240480901208410820841082104090120240480500a0140280500a014028090120240480500a0140280500a0140280500a024048090120240280500a0140280500a0140280500a014048090120240480900a0140280500a0140280500a0140280500a015d97b2763ec41042604c098130260120240bc1782f05e0bc1781201402809012024048090120240280500a01404809012024048090120140280500a01402809012024048090120240280500a0140280500a01404809012024048090120240280500a0140280500a0140280501202404809012024048090120140280500a0140280500a0140280500a02404809012024048090120240280500a0140280500a0140280500a01402805761ec1d7faf04d09a134268860241302604c0981302601202404809012024048090120240480901202404809012024048090120240280501202404809012024048090120240280500a01404809012024048090120240480900a0140280500a0140480901202404809012024048090120140280500a0140280500a0240480901202404809012024048090120140280500a0140280500a0140280901202404809012024048090120240480500a0140280500a0140280500a0140280901202404809012024048090120240480900a0140280500a0140280500a0140280500a015d77ae75beb400c010020040080100200200001002004008010020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000232122ea229d223a0000000000000000000000000000220e21cc217421062082000000000000000000002061202a1fdd1f7a1f011e721dc200000000000000001d961d541cfc1c8e1c0a1b701ab519d900000000000019a2195518f2187917ea1745167f1598149b0000146f142d13d5136712e31249119910c80fd60ece0da50d6e0d160ca80c240b8a0ada0a140938083b072805ff04c0,0⟩,
  ⟨[6],0x10620a0000000000051c930e00000000318828d3d100000010724c39049400000520b34f4535570041ca34f45355765b1082cd3d14d55d96dd,0xeb3d63abf56eabd53a9f52ea3d43a7f4ee9bd33a5f4ae93d201302604c0981302601c0380700ee8fd1ba2f44e87d0ba0f40e7fcfb9ef3ce77ceb9cf38e6fcdb9af34e67cc81302604c0981302604c0340700e01dcc41302604c0981302604c0980700e01c03807730e5fcbb96f2ce57cab9483b0620c4188310620c41d83b0620c4188310620c41883b0760ec0500a0140e81d03a0740e81d80d01a0340680a0140280680d01a0340680d01a0340680d01a0380500a0140340680d01a0340680d01a0340680d01c03807728e4fc9b92f2409e13c2784f0620ec188310620c4188310760ec1df230620c4188310620c41883b0760ec1d80a0140280500a0140281d03a01a0340680d01a0280500a0140280500a01a0340680d01a0340680d01a0280500a0140280500a01a0340680d01a0340680d01a0340680a0140280500a0140280680d01a0340680d01a0340680d01a03407722e43c838f83b09e13c2784f09e13c1d80a05e0bc1782f05e0bc1782f0140280571e0620c4188310620c4188310140281d83b0140280500a0140280500a0140280500d01a0340680a0140280500a0140280500a0140280680d01a0340680d0140280500a0140280500a0140280500d01a0340680d01a0340680a0140280500a0140280500a0140280680d01a0340680d01a0340680d0140280500a0140280500a0140280500d01a0340680d01a0340680d01a03406f1de39c6f8d719e31c5c2f85f0be0ec1782f05e0bc1782f05e0bc0500a0240bc1782f05e0bc1782f05e0bc0500a0140480500a0140280500a0140280500a0140280500a0240280500a0140280500a0140280500a0140280500a01a0480500a0140280500a0140280500a0140280500a0140340680d0240280500a0140280500a0140280500a0140280500a01a0340680d01a0480500a0140280500a0140280500a0140280500a0140340680d01a0340680d0240280500a0140280500a0140280500a0140280500a01a0340680d01a0340680d01a0480500a0140280500a0140280500a0140280500a0140340680d01a0340680d01a0340680de2dc578a003e260b81702e05c0b800800e24008010020040080100200200000000000000010020040080100200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025c0257e252624b800000000000000000000000000002481243423d1234d22b3000000000000000000002292225021f8218a20fb20561f9b00000000000000001f6f1f221ebf1e3b1da11cf11c2b1b4f0000000000001b181ac01a4719b819131858178716a015a300001577152a14bc142d138812cd11fc111510180f050ddc0db00d580cdf0c500bab0af00a1f0938083b072805ff04c0,0⟩,
  ⟨[7],0x851c900000000000318828c00000000210724c3900000000c520a34f4530000041ca30f45355700314930e41251661a0c728c39049459869b,0xe23c4387f0ee1bc3385f0ae13c2383f06e0bc102384708e11c2380500a01402f03e05c07806ffdfdbf77e6fbdf5be77c6f7dedbd77a6f303606c0d81b03606c048090120240d81b03606c0d81b03602404809012027796f1de1bbf7702a0bc1784288510a0a81502a0540a81502a0540a81502adda06c0d81b03606c0d81b01c0380480901a06c0d81b03606c0d81b058038048090120240680e01c0380700e01c0380700e01202404809012027766ebdd5ba7746e70540b3730480901202403c0580b01e03c0780f01e03c0580b01602cdca0981302604c098130260580380700e01c0340680d01a0340682604c0980700e01c0380700e01a0340680d01a0340700e01c0380700e01c0380700e0120340680d01a0340680e01c0380700e01c0380700e01c02404809dc9b8f710b6dc3b836fededba0b0166dcdb61202a8550aa1541602c059b681e03c0780f01e03c0780b01602c05802b6c82604c0981302604c0981300d01a0380700e0140340680d01a0340680d01a0340680d01c0380700e01c0280680d01a0340680d01a0340680d01a0380700e01c0380700e0140340680d01a0340680d01a0340680d01c0380700e01c0380700e01c0280680d01a0340680d01a0340680d01a0380700e01c0380700e01c0380700edb1b5f6b6d5da9b4f6903bda21542a8550aa1545b03b01bb401d03a0740e81d03a0740e80680d01a0280500a0140281d03a0740e81d80d01a0340680a0140280500a01a0340680d01a0340680d01a0340680a0140280500a01a0340680d01a0340680d01a0340680d01c0280500a0140280680d01a0340680d01a0340680d01a0340700e01c0280500a0140280680d01a0340680d01a0340680d01a0340700e01c0380700a0140280500a01a0340680d01a0340680d01a0340680d01c0380700e01c0380700a0140280500a01a0340680d01a0340680d01a0340680d01c0380700e01c0380700e01db3f676cdd99b2f6502e05c02c006c90040080100200400800800001b200100200400801002004004000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002342230b22be225b0000000000000000000000000000223a21f821a0213220ae000000000000000000002098206c201f1fbc1f381e9e1dee00000000000000001dcd1d961d3e1cd01c411b9c1ae11a1000000000000019e41997192918a5180017451674158d14900000146f143813d5135112b71207114110650f730e6b0d4d0d2c0cdf0c710bed0b530aa309dd0901080f070705e904c0,0⟩,
  ⟨[8],0x4314800000000000210624b0000000010c51ca34f00000008418830e4120000031482cd41251600110828d3d14d55d908624b39049459869b,0x363ec6d8bb1361ec2d83b035febe0881102200700e01c03ebdd79aef5d6b9d71adf5b6b5d69acf590540a81502a05400c0180300602604c0981302604c0300600c018036b1d61abf576add59aaf556a9d51a9f536a5d49a8f5101502a0540a81502a0140280500ba840a81502a0540a81502a0140280500a0175001302604c0981302604c0280500a0140280500da7f4f69dd381781069b0bc17815820040210420840bc07c1002003fa680d81b03606c0d81b04002404809013a674c01502a0540a81502a080048090120240280e01c0380700e1040540a8150120240480900a0140280e01c0380700e012024048090120240480900a0140280500ba5f4b01fd2ba534982b041a484184809012010020041a441582b0560ac1582b04008010020d2006c0d81b03606c0d81b01c038070090120340681b03606c0d81b03606c0d80e01c024048090120340680e01c0380700e01c0380700e01c024048090120240480d01a0380700e01c0380700e01c03807009012024048090120240480d01a0380700e01c0380700e01c03807009012024048090120240480900ba3f4768dd180b345848090120240480580b01e03c0780f01e03c0780b01602cd15a241582b0560ac1582b0560b01602c0400340680d01a0340680d04c0981600e01c0380700e01a0340680d01a0340680e01c0380700e01c0380700e01c0340680d01a0340680d01c0380700e01c0380700e01c0380700901a0340680d01a0340680e01c0380700e01c0380700e01c038048090120340680d01a0340680d01c0380700e01c0380700e01c038070090120240480901a0340680d01a0340680e01c0380700e01c0380700e01c0380480901202404809013a2343e86d0ba13418030020080100200400801002000000010020040080100200400400000001a0b408020040080100200400800000000000006800000000000000000000000000000000000000000067f000000000000000000000000000000000000000000000019f800000000000000000000000000000000000000000000000000019f400000000000000000000000000000000000000000000000000000000067c0000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a32082204b1ff300000000000000000000000000001fdd1fb11f6f1f0c1e93000000000000000000001e881e671e301de31d751ce61c4100000000000000001c2b1bff1bbd1b651ae11a47199718d100000000000018b01879182117a81719166915a314c713d5000013ca139e134612d8124911a410e910180f310e340d210d0b0cc90c660bed0b530aa309dd0901080f070705e904c0,0⟩,
  ⟨[9],0x21070000000000010c520a0000000000841892cd00000004314728c3d100000210724c3914d50000c624c39049459804520a34f45355765b,0xcf79eb3ce78cef9db3ae74ce603c0780f01f9cb38e70cdf9bb36e6ccd79ab34e68ccf99804008010020200400801004080801002004008ccb99331e62cc39832fe5ecbb9732de5a088110220440720180300600e0640c8190320640c80600c01c038070320640c8190320640300600e01c0380700f9672c65703595b2a81a034068340680d00680d01a0359500981302604c0980500a0140365302604c098130260700280500c01803652ca204c0981302604c0980500a0180300600c0180480901204c0981302604c0980500c0180300600c01803650c9f93b2681a039933258831060900e01cc9411c2384708e0700e01c0399240a81502a0540a8150380240480500b9200a81502a0540a81502a0240480500a0140280e01c0384108202a0540a81502a0240280500a0140280501c03807009012024048090120240480500a0140280500a0140280e01c03804809012024048090120240280500a0140280500a01403006c8f91810645c88178240200400ac1582b0560ac158200400832182b0560ac1582b0560ac100200400832101b03606c0d81b03606c0d8090120240480901c0380700e01c0380700e01c080048090120240480901c0380700e01c0380700e01c02404809012024048090120240700e01c0380700e01c03807009012024048090120240480900a0140700e01c0380700e01c03807009012024048090120240480900a0140280501c0380700e01c0380700e01c02404809012024048090120240280500a01402805c839031fe3e0f20071e82e05c0b81700b002000010020040080100200400000000c78008010020040080100200200000000000000000000000080100200400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dde1db21d6500000000000000000000000000001d5a1d391d021caa1c3c0000000000000000000000001c261bfa1bb81b551adc1a4d00000000000000001a421a2119ea199d192f18ab1806174b0000000000001735170916bc165915d5153b148013af12c80000000012a712651202117e10e410340f6e0e920da00c980c8d0c560bfe0b900b010a5c09a108d007e906ec05d904b0,0⟩,
  ⟨[10],0x10c500000000000008418800000000004314728c00000000210620a34f0000010c51cb35049400008520b3504945980041ca30f45251661a,0x63bc758e71c63702e0780f01ec6d8d71a633c658c71862f01e03c07811c5d8b71600f01e04408811c578ab14e28c4f89b12e24c4610020081010020040080b81002004006a020040080180300b01602c0580b0080100200600c01803311030c421c018030c401c0180300600c0220440880cc0300700e01c0c8190320640c80700e01c03807c3e0640c8190320640380700e01c0380700f8780c0180300600c01800e01c0380700e01c04008c3b8701c827c378681282704e1c03406804a09c13827c3204c0981302604c1380500a0180361802604c0981302604c1380500c01803006c2f8580981302604c098130260140300600c0180300601202404e150320640c8190320640300600c0180300600c01c048090120140280500a014028050320180300600c0180300700e01f0a01ac2784b0881c0398402384708e11c0e01c03983c12024048090120240380700e01cc1c0540a81502a0540a8150120240280500a0380701502a0540a81502a0540a80900a0140280500a03807009012024048090120240480900a0140280500a0140280e01c02404809012024048090120240280500a0140280500a0140300e01c02404809012024048090120240280500a0140280500a0140300600c03807009012024048090120240480900a0140280500a0140280500c0180300600d8370660b0038281702e05c02c00801c138201702e05c0b80580100200703e0601602c0580b0160040080100200702e0400400801002004008010010000000000000180c00000000000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b8c1b6b1b34000000000000000000000000000000001b1e1af21ab01a580000000000000000000000001a4d1a2c19f519a8193a18b60000000000000000000018a01874183217da176c16dd1638000000000000162d160c15d51588150f148013d0130a122e00000000121811e11189111010810fd10f0b0e2f0d3d0c3500000c090bbc0b4e0aca0a25096a08a407c806d605ce04b0,0⟩,
  ⟨[11],0x8400000000000004314700000000000210620a0000000010c51c92cd00000008418930e4130000441c930f4535570031892ce41251661a,0xc058041f03e07c14b005ffbfd7f6fe01702e05c0f5fbbf405c0b81e03c07afcdf8bef7dafadf4be77c80780f01e03c2e8530a603c0780f0220442e85d0ba03c0780f02204408811be37c2f7deebdb7b2f5deabd2100200350100200400808010020036010020040080180580b01602c020040080100300600c02c0580b01602c020040080180300600c0181c0185e80600c0185e7bcc0c018030061794220440880640300600e01ef20190320640c81905a0180380700e01ef18190320640c8190320180380700e01c03807bc57840c0180300600c01800e01c0380700e01c0400800a016f00180300600c0180300600380700e01c0380801002004039bbf77812827bba1502a04704e09c1382504a0941282504e09c13827bb804c0981302604c0982700a01403006bb77680981302604c098130260140280600c018030090120240481302604c098130260140300600c018030060120240480900a0140280500a0140280600c0180300600c018030090120240480500a0140280500a0140300600c0180300600c018038070120240480900a0140280500a0140280600c0180300600c0180300700e01c03dd9bb0006ebdd6baa00c00801ba974c1702e05c02c008010037480580b01602c0580b00200400801ba37400100200400801002002000000000000000000000400801002004008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000192a18fe0000000000000000000000000000000018f318d2189b184e00000000000000000000000000001838180c17ca177217040000000000000000000016f916d816a1165415f1157814e9000000000000000014d314a714651402137e12e412341163000000001158112c10df107c0ff80f530e980dc70ce00be300000bc20b800b1d0aa40a0a095a089407b806c605be04a0,0⟩,
  ⟨[12],0x430000000000000021060000000000010c51c900000000008418828c00000004314828c3d10000431882ce41251600214828d3d14d55d9,0x173ee70b516b736e603706e0dc1edcb06e0dc1e83d07b72ae4dc8b8f7180a01402805ee2dc40280500b81702e1bc3781402805c0b81702e07ae1dc2b83702dfdbe0b81700600c01e03c298530a20300780f01e03c2e8530a60300780f01e03c078110520a41482901e03c0780f01e0440881106a0d41a835b7a0d41a83506b6f02008106c01c038080100600c01803006003808010020045bb02c0580b01600e02004008010020065bab720580b01602c058040080100200400c018032dc5b702c0580b01602c058040080100200600c01803006030b6c0c016db50a81501982d05b6d0220440880b41682d05a04c0981302604c0982d00c01803006b676c80c8190320640c81905a0180300600e01ed8db00320640c8190320640c80600c0180380700e01c0280500a014028190320640c82700c0180380700e01c0380700a0140280500a0180300600c0180300600e01c0380700e01c0380800a0140280500a0180300600c0180300600e01c0380700e01c03808010022d7801b5d6b4170010036b2d582e05c02c008010036a80580b01602c0580100200400da9004008010020040080100000000000000b5169c010020040080100200200000000000000000000000000000000400801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000171a16f900000000000000000000000000000000000016e316b716750000000000000000000000000000166a1649161215c51562000000000000000000000000154c152014de148614181394000000000000000013891368133112d9126b11e71142108700000000107c105b10190fc10f480eae0dfe0d380c5c0b6a00000b540b1d0ac50a5709c809230868079706b005b304a0,0⟩,
  ⟨[13],0x20000000000000010c500000000000008418800000000004314724b00000000210620b34f00000210728c3d251600210724c3d14d55d9,0x2d35a5b481882584b0c412c2584b0b568ed101e044088115a104408811032065680110220440c81903206f67ecf59db3966c08811022044338670220440881402819c338110220440a014028050330660cc044088140280500a01702e10c2184308610c2185c08c0200600c0181702e0160180300600c0196680e81d03a0300600c0180300780fb320740e81d03a0300600c01803c0780f01f6600e81d03a0740e80c0180300780f01e03c0780f06a08ecb82804608ecb595b280b4118230460640c8190320641680700e01c03d930300600c0180300b40380700e01c04592b220600c0180300600c00700e01c0380801002002d90b1e0600c0180300600c01800e01c038080100200400800a0180300600c0180301602c0581680700e020040080100200400c00a0180300600c0180300700e01c0380700e020040080100200400c018032c7001b1a1e400801b180b81700300200400d8bb140b81700b00200400801b12008010020040080100000000000000b1161c01002004008010020020000000000000000000b0d6140100200400801002002000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153c0000000000000000000000000000000000001531151014d90000000000000000000000000000000014c31497145513fd00000000000000000000000013f213d1139a134d12ea127100000000000000000000125b122f11ed1195111c108d0fe80000000000000fd20fa60f590eeb0e670dc20cfc0c200b2e00000b180aec0a9f0a3c09b809130858078706a005a30490,0⟩,
  ⟨[14],0x400000000000000314700000000000210620a0000000010c51c92cd0000010c524b3904d500110620b390494598,0x7f0ff612c183d07a0f81e83d07c0f81f03d07a0f81f03e0a414ac158102805c0b817b0005c0b81702e0783781702e05c0b81e03c0783706e02e05c0b81e03c07811022aff5fabed7c0b20300780f01e14c3080f01e03c078110ba1740780f01e03c088110220a41482901e03c078110220440881107e0fc1f83f01e03c088110220440881402808c218230875ec2182308610ebd57908010011808010020040180300600c01804602004008010022bc57702c0580b01602c020040080100200600caed5d40b01602c0580b016010020040080180300600c00c01aba01602c0580b01602c058040080100300600c0180300600600c01c0380700e01c0e81d03a020040080180300600c0180300780f0075ceb90010035c41700300200400d7005c0b80580100200400d6f0040080100200400400000000002b756d004008010020040080000000000000000ad95ac01002004008010020020000000000000000000000000000000040080100200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000124b000000000000000000000000000000000000122a11f311a6000000000000000000000000000011901164112210ca105c00000000000000000000105110300ff90fac0f490ed00e410000000000000e360e150dde0d7b0d020c680bb80ae70a00000009f509c90987092f08b6081c076c06a605ca04d803d0,0⟩,
  ⟨[15],0x1060000000000000c51c900000000008418828c00000008420a30f4940010c51cb34f494598,0xc412c2584b0c412c2584b0b416811022044088110220440c811022044088190320642cc110220440c81903206e0deb5569022044088110ca04408811028050338110220440a014028050330660220440a0140280500a017094128250110280500a01402805c0b8170a2144288510a2146b45670b8118040080180300b01602c0581a0080180300600cacc0740e81d03a0200600c0180300600facb5900e81d03a0740e80c0180300600c01e03c07d63ac55840e81d03a0740e81d0180300600c01e03c0780f01e01c03d60abe0a4148290520a40600c0180300780f01e03c0781102357aae80b0020b817001002006ae02e0160040080100356c010020040080100100000000000ab5564010020040080100100000000000001562ab80200400801002002000000000000000000000155aaa802004008010020040040000000000000000000000000000000000000000000801002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010040fc2000000000000000000000000000000000fa10f6a0f1d0eba0000000000000000000000000ea40e780e360dde0d700cec00000000000000000cd60caa0c520be40b600abb09f509190000090e08ed08b6086907f0076106bc05f6051a04280320,0⟩,
  ⟨[16],0x4300000000000004318800000000004314724b0000000841c92cd41300008418a30f453557,0x1002004007f06e0dc1e83d06e0dc1e83d07a0f81b83707a0f41e83e07c0faaa01402805c0a01402e05c0b81402805c0b81702e0783781402e05c0b81703c0780f06e0dc05c0b81702e0780f01e03c08aa9859aa41642c859aa35403080c01803007d4fa9c14c0e80c01803c0780f03a0740e81d0180300780f01e03c07d4d0520a41482901803c0780f01e03c08811a9952c148290520a41480f01e03c0780f02204408811a95526a454707e0fc1f83f01e03c0780f01e044088110220440a00b0020b8008010020b80180100200400d460040080100200200000000001514010020040080100100000000000001512a1802004008010020040000000000000000000a85506a0002004008010020020000000000000000000000000000000040080100200400800800000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e990e78000000000000000000000000000000000e6d0e4c0e0a0db20000000000000000000000000da70d860d4f0d020c9f0c2600000000000000000c100be40b970b340abb0a2c097c08ab0000000008950869082707b90735069005d50504041d0320,0⟩,
  ⟨[17],0x300000000000000214700000000000210720a00000004314728c3d10000431482cd413517,0x53f1682d02905b0a41482d85b0b61482905b0b616c3106203c0780f01e03c0780b81e03c0780f0220440780f01e03c088110220442cc0f01e03c088110220440c81953ea7a2c85906501e03c0780fa781940780f01e044088290520a40780f01e044088110234ec1f83f07e03c07811022044088140294ea9c83f07e0fc1f80f022044088110280500a014a714de9b04a09412807811022044088140280500a01402e0040580100200c0080100200401002004004000000000029a80200400801001000000000000014d001002004008010000000000000000000299d3200400801002004004000000000000000000000000531a614bc0100200400801001000000000000000000000000000000000000000020020040080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1e0000000000000000000000000000000000000d080cd10c8400000000000000000000000000000c6e0c420bf50b9d0b2f00000000000000000b240b030acc0a7f0a11098d08e8082d000000000822080107ca077206f9066a05ba04e9040d0310,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x450000000000000451c900000000214724b35000004314728c3d24d6,0x1682d05a0b42c45883204408819032064088110320640c81b837044088190320640dc1b83707b4ba9686501e04408811a594ac088110220440a52aa52044088110220500a014a50128250110220440a0140280500bd27094128250110220500a01402805c0b817a4d496920b0160044088140280500a01702e05c0b81e00202c0080105c0040080100348c0580100000000000004008010020020000000000000291002004008010000000000000000000290d2000400801002004000000000000000000000147e8f51d00400801002004004000000000000000000000000000000010010020040080100000000000000000000000000000000000000000000000000000010020000000000000000000000000000000000b0e0ad7000000000000000000000000000000000acc0a950a4809e50000000000000000000009cf0998094b08e8086f07e00730000000000725070406cd06800612058e04e9042303520260,0⟩,
  ⟨[19],0x210620a30e454,0x100202c0080100202c0080000000000002004004000000000000000200400800000000000000000000080100200400000000000000000000000080100200400400000000000000000000000051c0040080100200400000000000000000000000000000000000000000004008010020000000000000000000000000000000000479044d040b03b3034502c10227016c0090,0⟩,
  ⟨[20],0x10620a30e412,0xa3600401803a340040000000000001002002000000000000000100200400000000000000000000040080100200000000000000000000000040080100200400000000000000000000000028c8020040080100000000000000000000000000000028c00200400801002000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[21],0x10620a30e412,0xa2f45801803a2a02c000000000028a00b00200000000000000010020040000000000000000000004008010020000000000000000000000a26008010020040000000000000000000000002890020040080100000000000000000000000000000003ed1100400801002000000000000000000000000000000000041c03da03820314029001f601460080,0⟩,
  ⟨[22],0x51c92cd3d1,0xb0000000000001600400000000000000020040000000000000000000004008010000000000000000000000002004008010000000000000000000000000a200080100200000000000000000000000000000050f004008010020000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[23],0x51c92cd3d1,0xb00000000000a1c0040000000000000002004000000000000000000000400801000000000000000000000050d004008010000000000000000000000000a180080100200000000000000000000000000000050ba14008010020000000000000000000000000000000000388033b02d8025f01d0012b0070,0⟩,
  ⟨[24],0xe,0x10020000000000000000000000000000000000010,0⟩,
  ⟨[25],0xd,0x20000000000000000000000000000000000010,0⟩,
  ⟨[26],0xd,0x20000000000000000000000000000000000010,0⟩,
  ⟨[27],0xc,0x10,0⟩,
  ⟨[28],0xc,0x10,0⟩,
  ⟨[29],0xc,0x10,0⟩,
  ⟨[30],0xb,0x10,0⟩,
  ⟨[31],0xb,0x10,0⟩,
  ⟨[10,10],0x200000000000000210600000000000214828c0000000021482cd4120000431482cc3d14d5,0xe01c0280600a0180300600a0180300600c0180480903e0240480900a07c120090120240280500a07c120090120240280500a0140281502a0240480900a0140280500a014028200400ac0700e0120240f82b01c038048090120268482b05603807009012024048090134200f82c01c038048090120240480901202683d060580b00700e01202404809012024048090120168280e01c0380700e01202404809012024048090120140280500200c008000060040000000000c0580b000000000000014100180b0160080000000000000000a0602c008000000000000000000000000a054040080100000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d1e0000000000000000000000000000000000000d080cdc0c9a00000000000000000000000000000c840c4d0bf50b870b03000000000000000000000aed0ab60a5e09e5095608a607e00000000007d507b4077d072506ac0628058304c803f70310,8⟩,
  ⟨[11,9],0x200000000000000210700000000000314828d00000004318828d3d100004318828d3d14d5,0x180300380703201c03807a000600380700e0200401500a0141280500a0180302504a0140280600c018030250260140280600c0180300600d3fe7f01900a0140300600c0180300600c01c0e0240380701201b0120240480904809004809012024028050480900a8090120240280500a0167ecfc02a024048090120140280500a01402cfb9f4024048090120240280500a0140280500a01a7c809012024048090120140280500a0140280500c018030010160000000b0160000000000202c05802000000000000013e00580200000000000000000004f79ec02c0000000000000000000000000009ea004000000000000000000000000000000000004f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4a0000000000000000000000000000000000000d340d080cbb00000000000000000000000000000c9a0c630c0b0b9d0b0e00000000000000000b030ae20aa00a4809da094b08a607eb0000000007e007bf077d072506b70628058304c803f70310,7⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,10],0x10000000000000000c500000000000110724b00000000210728c3d100000210728b390494,0x601900e01e7980700e01c04005034014028060340940280500c0180301a04a0140280600c0180300602604c0280500c0180300600c018034f20380900480901206812009012024048059e2090120090120240480500a01678024048024048090120140280500a01677cee02a080048090120240280500a0140280500b3b676009012024048090120140280500a0140280500c018008000160000000001602c00000000000000ae01602c05800000000000000013ac0580000000000000000000000009d400400800000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0b00000000000000000000000000000000000000000bea0bb300000000000000000000000000000ba80b7c0b2f0acc0a53000000000000000000000a3d0a1109c4095608d2082d0772000000000000075c073006e3067505fc056204b203ec0310,8⟩,
  ⟨[11,11],0x430000000000000c51ca0000000000c624b39000000210624b350494,0x1c0380700e068028050340140280600c0680280500c0180300602604c0280500c0180300600c018120090120681000901202404ce903409004809012024028059d0068120090120240480500a01402ce7048054100090120240480500a0140280500b39a72809012024048090120140280500a0140280500d39000ce30020000000b016000000000013880580b000000000000000027080b01600000000000000000000013800080100000000000000000000000000026f8010020000000000000000000000000000000000026f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a5e0a3d000000000000000000000000000000000a1c09e50998092a000000000000000000000000090908c7086407eb075106a1000000000000068b065f061d05ba054104b20402033c0260,9⟩,
  ⟨[12,8],0x300000000000000210600000000000318828c0000000441882cd3d10000431882cd3d1515,0xa60440a0080180580600c0180580b00c0180300601300c0181983300c018038070660640300600e01c038079ba0640300600e01c0380700e01e6e0180300180380700e01c0380701002013cdb04a09c1382502a0140280500a0941280500a0140280500d368128130260140280500a018030069b20940981300a0140280500c0180300600d3600981300a0140280500a0180300600c018030060120140280500a0140280500c0180300600c0180300700e0040580100202c058010020040080b00400800000000000004d701602c01000000000000000000026b00b0040080000000000000000000000000009aa0040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6b0000000000000000000000000000000000000d550d290ce700000000000000000000000000000cc60c840c2c0bbe0b3a00000000000000000b2f0b030ac10a6909f0096108bc08010000000007f607d50793073b06c20633058e04d303f70310,6⟩,
  ⟨[12,9],0x10000000000000010c500000000000210724b00000000214728c39000000314728c3904d5,0x220200400c0180580600c01803009806066018030070660cc0300600e01c038330320180300700e01c038079a80600300600e01c0380700e01c0402704e0940e00500a0141281500a0140280500b34c1282500a0140280500a018034d204a04c0980500a0140280600c018034d102604c0280500a0140280600c0180300600c0266800500a0140280500a0180300600c0180300600f33c0080101602c0080100202c010000000000000099c02c05802000000000000000026680b01600800000000000000000000026600b00200000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4d0000000000000000000000000000000000000c420c210bea00000000000000000000000000000bd40ba80b5b0af80a7f000000000000000000000a690a3209e5097708f3085907a900000000000007880751070406960612057804c803f70310,7⟩,
  ⟨[12,10],0x430000000000010c620a00000000110724b39000000210724b350494,0x60160180301c83900c0181c83300c018038070720cc0300600e01c038070320640300600e01c0380700e01c0d01a0380140281a0340700280500a0140d02504a0140280500a0140301a04a0940280500a0140280600c01a6582502604c0280500a0140280600c018030069940240980500a0140280500a0180300600c01803006992006640010020066380b002000000000013180580b000000000000000026280b016008000000000000000000131005801000000000000000000000000000261800002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aab0a8a00000000000000000000000000000a7f0a5e0a1c09c4095600000000000000000000094b091f08d2086f07f6075c06ac0000000000000696066a061d05ba054104b20402033c0260,8⟩,
  ⟨[12,11],0x10000000000000841890000000000c620a34f0000010c620b34f454,0x301c806072018030070720180300700e01c0c81900c0180380700e01c0381a0380140d01a038014028050340680e00500a014028050340681280500a0140280500c01a6102502604c0280500a0140280600c018034c101204c0280500a0140280500c0180300600c01a600010020065f80b0020000000097c02c008000000000000097b2f00580b00000000000000000004bb97402c00800000000000000000000000097202c00801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099e000000000000000000000000000000000988095c091a08b70000000000000000000000000896085407fc078e06ff065a000000000000064f062e05ec0594051b048c03e7032c0250,9⟩,
  ⟨[12,12],0x31470000000000841c930e0000000851ca30e413,0x4e0180303900c018038070320180300700e01c038240380680e00500b2e00d01c00a014028050340680e00500a0140280500d2dc0d0250380140280500a0140300600d2d80481300a0140280500a0140300600c0180300100200c008010000000180b002000000000012d40180b00200000000000000004b400602c0080000000000000000000004b301600400800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007eb07b407670000000000000000000000000751072506d8067505f1055700000000000000000541050a04bd044f03cb0331028101b0,10⟩,
  ⟨[13,8],0x10000000000000010c500000000000214724b00000004314828c39100004314828c3d14d4,0x3c1242480f01e0a40780f0220440c8070500a0038080112c80c007010020040089620d803808010020040080192c00b007010020040080100300600c04f2bc1382d0660140300600d2b81980500c0180300600d2b41981900c0180300600c01803cac0660640c80600c0180300600e01c03cab0320145780600c0180300600e01c0380700f2a80280500a0180300600c0180300700e01c0380700e0200080b0020040580100200400ca901600800000000000004a8016008000000000000000000129c01002000000000000000000000000129a5280b0000000000000000000000000000000009480000000000000000000000000000000000000000000128c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca50000000000000000000000000000000000000c9a0c790c4200000000000000000000000000000c2c0bf50ba80b450acc00000000000000000ac10aa00a690a1109a3091f088507ca0000000007bf079e0767070f06a1061d057804bd03ec0310,6⟩,
  ⟨[13,9],0x840000000000010c620a00000000210724b35000000214724b390493,0x4601e0a40780f02201c140070100a014007010020044a203001c04008010020044a102c01c040080100200400c01809c1383300a018034a00660140300600c01a4f83300a0180300600c0180349e0660640300600c0180300600e01e4e81900a2bc0300600c0180300700e01c03c9c9360140280600c0180300600c01c0380700e01c0380100202c058010020064d00b0000000000000126405802000000000000000024c00b004000000000000000000000125e4b00b000000000000000000000000000000495002000000000000000000000000000000000000004940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac10a9500000000000000000000000000000a8a0a690a2709cf096100000000000000000000094b091f08d2086f07f6076706b700000000000006a1066a061d05ba054104a703f703310260,7⟩,
  ⟨[13,10],0x20000000000000841c90000000000c620b34f0000010c624a34f453,0xf01f24c0382800e0200449205001c040080100224881600e020040080100200602500a0181c83900a018030060720cc0280600c018030069200e41980500c0180300600c01803c8f0660640280600c0180300600c01c0380791c0640280500c0180300600c0180380700e01c038010020040080b016000000000012340180b000000000000000024600b00400000000000000000009172280580000000000000000000000000012240080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009a90000000000000000000000000000000009930967091a08b70000000000000000000000000896085407fc078306f4064f0000000000000644062305e1057e0510048103dc03210250,8⟩,
  ⟨[13,11],0x431480000000000851ca30e00000008520a30f453,0xc0180070100c0038080100200c01800e02004008010020128050720940280600c0e41c80500c018030069100e41c80500c0180300600c01a438330320140300600c0180300600e01e4301900a0140300600c0180300600e01c0380700200405801000000000ae01602c000000000000048500602c00000000000000000012100180b000000000000000000000000120e41001002000000000000000000000000000000902004000000000000000000000000000000000000000002b40000000000000000000000000000000000000000000000000085e083d080607ae00000000000000000000000007980761071406a60622058800000000000000000572053b04e3047503f1034c029101c0,9⟩,
  ⟨[13,12],0x11060000000000431882cd0000000841c92ce412,0x382d00e0200401800e0200400801009c1280500d2001280500c018030390720140300600c0180347f0720700280600c0180300600c01e3f01900a0140300600c0180300600e01c03c7d00202c008000011f005801000000000008f602c05800000000000000011e80180b00000000000000000000008f31e00080100000000000000000000000000023b8010000000000000000000000000000000000000023b000000000000000000000000000000000000000000000000767073b06f900000000000000000000000006ee06cd068b063305ba052b0000000000000000051504e9049c043903c00326027601b0,10⟩,
  ⟨[13,13],0x8500000000000214728d0000000431882cd412,0xe0223a8070100200447400b1cc1280500c01a3902500a0180300600d1c63801c00a0180300600c0180346f0320640280500c0180300600c018038078dc00c008008da00c008000000000180b002000000000000023600300200400000000000000000011ac01801002000000000000000000000000235469002000000000000000000000000000000000002344670000000000000000000000000000000000000000000006b2067b00000000000000000000000000000665062e05e1057304e4000000000000000004d904b80476041e03a50316026601a0,11⟩,
  ⟨[14,7],0x10000000000000010c500000000000314724b00000004318828c3d100004418828c391493,0x1e87e0280500a04a0280500b81706c020064660100300600c8ca0580600c0180300646408c0d00600c0180300780f8c60740e80c0180300600f01e03c0782d05a0b411c620500180300700f1841401900c01c0380700f1801401800c01c0380700e01c0445f0500600c00700e01c038070100200445e8ba0600300605a01c0380700e020040080100222e45b8b40180300700e01c0380701002004008010020060018b202c008018b002c008010020062b80b004000000000000022b45500400800000000000000008a80080100200000000000000000000008a600801000000000000000000000000000000000452000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbb0000000000000000000000000000000000000cb00c8f0c5800000000000000000000000000000c370c000bb30b500ad700000000000000000acc0aab0a690a1109a3091f087a07bf0000000007b40788074606ee068005fc056204a703e10310,5⟩,
  ⟨[14,8],0x8400000000000110620a00000000210624b39000000214724c390493,0x500a0140280500b80806c0d80600c8a20581a00c018032280460680300600c01803e2781d03a0300600c01803c0780f05a0b41400600c01c1400600c01c0380789c0640300600e01c0380700f1341401800c01c0380700e01c0400889912c0c01800c01c0380700e01c04008010022254490300180300700e01c03807010020040080100200080101602c0080100202c010000000000000001602c010000000000000000112223802004000000000000000000000111a22802004000000000000000000000000000000888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ad70aab00000000000000000000000000000aa00a740a3209da096c000000000000000000000956092a08e80885080c077206c200000000000006ac0675062805c5054104a703f703310260,6⟩,
  ⟨[14,9],0x430000000000000851c900000000110620a34f00000210624b34f454,0x5907e0500a0080180d81b00c018032218160680300600c0191080e80c0180300600c01e03c1683305a018034410500180300700f1001400600c01c0380700f0fc1400600c01c0380700e01c0443e87a0600c00600e01c0380700e020040088790ec0c00600c01c0380700e01c040080100200443a00202c0080100202c010000000000043901602c000000000000000087002c05802000000000000000000043786c00801000000000000000000000000086a008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1c09fb0000000000000000000000000000000009e509ae096108fe0000000000000000000008f308c70885082d07bf0730068b00000000000006750649060705a4052b049c03f7033c0260,7⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,10],0x10000000000000031880000000000851c930f0000010c620a30e453,0xa0360680321a0360680300600c8660740e80c0180300600f0660181803300c018038300500180300700e01c1802800c0180380700e01c03c320500600300600e01c0380700e020044318600600c00600c01c0380700e01c0400801002217c2e0020061680b0020000000085802c008000000000000085602c05800000000000000000021500b016008000000000000000000000214802002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090f00000000000000000000000000000000000008ee08ac0854000000000000000000000000083e080707ba075706d3062e0000000000000623060205c0056804fa047603dc03210250,8⟩,
  ⟨[14,11],0x21070000000000441882ce0000000851c930e413,0x350680d41a00c0180580b00c0180300600c05a0c01980600c0c01980600c01c0383004e0180300700e01c03c280500600300600e01c0380700e02213c260300600300600e01c0380700e0200400884a0061200100200000423016004000000000021100b002000000000000000042184002c05800000000000000000000041f01600800800000000000000000000000000000400000000000000000000000000000000000000001078000000000000000000000000000000000000000000000000007a9077d0730000000000000000000000000072506f906b7065f05e6054c0000000000000000053604ff04b2044f03cb0331028101b0,9⟩,
  ⟨[14,12],0xc500000000000314728d0000000441882cd412,0xd41a00c0100300600c019074168068380cc0300600e0c01380600c01c038078360c01380600c01c0380700e01e0d4190300180300600e01c0380700e0200441882e0040080082c004008000000020a80b002000000000000020a41301600400000000000000000010480580b002000000000000000000000000208801000000000000000000000000000000000000002080000000000000000000000000000000000000000000000006c8069100000000000000000000000000000670063905ec057e04ef000000000000000004e404b80476041e03a50316026601a0,10⟩,
  ⟨[14,13],0x4300000000000110728d00000000314828d3d2,0xd00600c01903e0703300c01a06c0c04e0180300700f02e0540904e0180300700e01c03c0880e0600c00600c0180380700e01c03808006004008030020040000000600c008010000000000000600c0080100000000000000002030030060040080000000000000000000004050020000080000000000000000000000000000020240300000000000000000000000000000000000000000000065a06390000000000000000000000000000062e060205b5054704b800000000000000000000049704600408039a030b026601a0,11⟩,
  ⟨[14,14],0x10000000000000c520b00000000210724c391,0xc8040e40340104e01803007800ffc1380600c01c038070320640c80600c0180380700e01c0380300200c00801000ff801801002000000007fa00c0080100000000000000ff1fd8030020040000000000000000000fe8008020020000000000000000000000000003f97f0000000000000000000000000000000000000000000584000000000000000000000000000000000563052c04d4045b000000000000000000000445041903cc036902e5024b0190,12⟩,
  ⟨[15,7],0x840000000000010c51c900000004314724b34f00000214724b34f453,0x1e03c0780f0220441602480f01e1240780f01e0443080f01e03c08811022fdc0780f01e044088110220501182804608c1402300e01c043f606c01c03808010021fa81800e01c04008010020043f406c0580380801002004008010031f981602c0580400801002004008018030063f202c01c03808010020040080100300600c018030008017e200400801002fc001000000000000007de0080100000000000000000fb80100200200000000000000000007da008000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a950a6900000000000000000000000000000a5e0a3d0a0609b909560000000000000000094b092a08f308a6084307ca073b06960000000000000680064905fc05990520049103ec03310260,5⟩,
  ⟨[15,8],0x430000000000000851c900000000110620a30f00000210724b34f452,0x780f01e04412407bec03a03c0780f7d61842480f01e04408bea05203c0780f022044088110460a01180700e0a01400700e020043e903001c03808010020043e803001c0380801002004008010f9c0b01600e020040080100200400c018f99f281602c01c04008010020040080180300600c00200405801002005f200b00000000000000f8c0580200000000000000001f100b0040000000000000000000000f84058020000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0609e50000000000000000000000000000000009cf0998094b08e80000000000000000000008dd08b1086f081707a907250680000000000000066a063e05f1058e0515048603e103260260,6⟩,
  ⟨[15,9],0x20000000000000431880000000000c51c92ce0000010c620a30e411,0x3c0782484901e03def86101e03c078117bc0a40780f01e0440881105008c0382804601c038080500a003807010020043dd03001c03808010020040087b80580380701002004008010020063db7b40580b007010020040080100200600c01800400801002f6405800000000003d801600000000000000003d70160080000000000000000000f58058020000000000000000000000000f5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ee0000000000000000000000000000000008e308c208800828000000000000000000000000080707d00783072006a7060d000000000000060205e1059f054704d9045503bb030b0250,7⟩,
  ⟨[15,10],0x21070000000000841882ce0000000841c92cd412,0x2300f0a21240780f7a80a40780f01e04408bd30460d41400700e0a01400700e0200402805a01c03808010020043d20300600380701002004008010021e8bd002c05803807010020040080100200600c00200400800000001e780b00000000000000f380580000000000000000001e680b0160000000000000000000000f30008000000000000000000000000000001e580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000788075c070f00000000000000000000000006f906cd068b063305ba05200000000000000000050a04de0491042e03b50326027601b0,8⟩,
  ⟨[15,11],0xc600000000000314728d0000000441892cd412,0x3ca09203de482901e03c0781106a08c0383505001c0380806a0b403807010020040280300b40380701002004008010f21e381602c01c03808010020040080100300080b0020000000300200000000000f180180b00000000000000001e28030160000000000000000000000f10058010000000000000000000000000001e1bc2000000000000000000000000000000000000001e08000000000000000000000000000000000000000000000006de069c0000000000000000000000000000067b064405f7058904fa000000000000000004ef04c30481041e03a50316026601a0,9⟩,
  ⟨[15,12],0x8400000000000210624c00000000318828c3d1,0x2184903a03c0780f06008c1802300e01c1802d00e01c040080600a01680700e02004008010f000c01800e01c038080100200400801002c0080077e02c00800000001df00300200000000000001de803016000000000000000000077802c008000000000000000000000000776ee8000000000000000000000000000000000003b900000000000000000000000000000000000000000000064406180000000000000000000000000000060205d60594053104ad00000000000000000000048c044a03f203840300025b01a0,10⟩,
  ⟨[15,13],0x10000000000000c624c00000000214728c391,0x783005001ddc03005a01c0380876eed81802d00e01c04008010ed40c01803001c038070100200400801000c00bb40060040000000602c00800000000003b30060040080000000000000000ec8018010020000000000000000000000ec4010010000000000000000000000000000003b075e0000000000000000000000000000000000000000005bb00000000000000000000000000000000059a055804f5047100000000000000000000045b042403d7036902e5024b0190,11⟩,
  ⟨[15,14],0x841ca00000000010624b350,0x1d703075a0b403807758eac1680700e020040180300600380700e02004008010ea801801000ea401801000000003a874e004008000000000000074ce940080100000000000000000003a4004004000000000000000000000000000746e88000000000000000000000000000000000000000470044403f70389000000000000000000000000035d031b02b8023f01b00100,12⟩,
  ⟨[15,15],0x318a0000000010c520b350,0x7420b403ba073e0b403807010e780c01803001c038070100200407573a00c00b9c00600400000736e680080100000000000732e61cb801002000000000000000039600400800800000000000000000000000072ae5001000000000000000000000000000000000000041303d103630000000000000000000003580337030002a8022f01a000f0,13⟩,
  ⟨[16,6],0x840000000000010c51c900000004314724b34f00000314828c34f412,0xc81b83206e0dc1bb93052044088580220440a014724044088140280500bb910220440a01402805c0b817720e3c2184306c02004008010e380b0080100200600c71a058040080100300600c018e302301d0100200600c0180300600f7161180e81d0100300600c0180300780f01ee280e81d03a0200600c0180300600f01e03c0780f01600400b8900200400801710e1c010010000000000070c0080100200000000000000001c28020040080080000000000000000001c20020040080000000000000000000000003830040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aab0a7f00000000000000000000000000000a740a530a1c09cf096c000000000000000009610940090908bc085907e0075106ac000000000000068b065405fc058e050a047b03d603260260,4⟩,
  ⟨[16,7],0x4300000000000008418900000000210620a30e00000210724b34f412,0x640c81b8370fc0442c0110220502c0110220500a014704e04088110280500a01702ee00218360100200403606802004008018dfc0b0080100200600c018df80b0080100200600c0180300637d03a074040080180300600c01803c07b7c03a074040080180300600c01803c0780f01e0040080b00200400b7b6f400400000000001bcb7800400000000000000003770040080100000000000000000001bb3750040080000000000000000000000003746e600800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e509c40000000000000000000000000000000009ae0982094008dd0000000000000000000008c7089b085908010793070f0675000000000000065f063305e60583050a047b03d603260260,5⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,8],0x20000000000000431480000000010c51c92cd00000110620a34e3d1,0x640dc3f058022044328110220500a3726e2044088140280500bb7006c0d0040360680200400806c08c040080100300636f02c020040080180300600c6dc074040080100300600c01803007b6d03a074040080180300600c01803c0780f00202c0080100202c010000000000036c016000000000000000036b0040080000000000000000000da9b48020040000000000000000000000001b4002004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ee0000000000000000000000000000000008e308c2088b0833000000000000000000000828080707d00783072006a70618000000000000060d05e1059f054704d9044a03b0030b0250,6⟩,
  ⟨[16,9],0x100000000000000214700000000008418828d0000000851c930e410,0xc82c0116ce16008811028d981f8110220500a01406c020118340100201b0230100200400c06c08c040080100300600c02c058040080100300600c018031b2b6403a020040080180300600c01803c0780100202c008000000000580b00000000000000d8c0580000000000000000001b13610040080000000000000000000001b035f004008000000000000000000000000000000d780000000000000000000000000000000000000000000000000000000000000000000000000000000000083e000000000000000000000000000000000000082807f107a4000000000000000000000000078e0762072006c8065a05cb000000000000000005b5057e053104ce044a03b003000250,7⟩,
  ⟨[16,10],0xc600000000004314828d0000000841882cd3d2,0x2c811022d74088110220500a35c0860d004036046020040086b60d8118080100200600c06c058118080100200600c018031ad35903a074040080100300600c01803007b5800202c0080000002c008000000000000b00200000000000000003576ac02c0000000000000000000001aa8020040080000000000000000000000000006a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e906a7000000000000000000000000069c067b064405ec057e04ef000000000000000004d904ad046b0413039a030b026601a0,8⟩,
  ⟨[16,11],0x8400000000000314724c00000004318828c3d2,0xd4c2c0110220440a0350460d01a8350460200403506a08c040080100301b016046020040080180300635202c058040080100200600c018030063510160040035000200400000000d3c0580100000000000000d3805801000000000000000000034d00400800000000000000000000000034c0000080000000000000000000000000000000005680000000000000000000000000000000000000000000000067b064f0000000000000000000000000000062e05f705aa054704c3000000000000000004b80497045503fd038f030b026601a0,9⟩,
  ⟨[16,12],0x30000000000000c520b00000000314724b391,0x52044088230460201a8230100200403506c08c040080100300634b02c058040080100200600c018031a500b002d2400801000001a400100200000000000d1c05801000000000000000000580b0020000000000000000000000d180000200000000000000000000000000000034500000000000000000000000000000000000000000000058f00000000000000000000000000000000056e053704df0466000000000000000000000445040e03c1035e02e5024b0190,10⟩,
  ⟨[16,13],0x8520b00000000010724c390,0x5008da2035046020043436840d4118080100200634102c0580b0080100200400c018031a00010020019f80300200400000000cf801801002000000000000019eb3c00600400800000000000000000019d8020040040000000000000000000000000006740000000000000000000000000000000000000000004b2047b042303aa000000000000000000000000037e033102ce024a01b00100,11⟩,
  ⟨[16,14],0x441ca0000000000c620a34f,0x339670cdc1180866ccd59a0230100200433302c0580b0080100200400c01800c0080166400c00801000001988030020040000000000198003002004000000000000000065e008010010000000000000000000000000cb8000000000000000000000000000000000000000444041803cb035d000000000000000000000000033c02fa02a2023401a50100,12⟩,
  ⟨[16,15],0x51c92ce,0x1968030020040032c00600400800000001958030020040000000000000002004004000000000000000000000001000000000000000000000000000000000000021301c6016300ea0050,13⟩,
  ⟨[16,16],0x841882ce,0x32a006ca401801002ca00180100200000327006004008000000000000b0020000000000000000000000001930020000000000000000000000000000000000239020d01cb017300fa0060,14⟩,
  ⟨[17,6],0x200000000000004314700000000210620a30e00000210624b390412,0x1f05202e05c0b81702e05c0b81e03c05c0b81703c0780f01e64a1440400c0180302300c0180300600f6480d00600c01803c0780f6460740600c01803c0780f01e03d910610520300600f01e03c0780f022045908290520300600f01e03c0780f022044088110020040580100200401001000000000006400080100100000000000000c7c01002002000000000000000000063cc740100200400400000000000000000000018e31b634000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098800000000000000000000000000000000097d095c092508d80000000000000000000008c20896085407fc078e070a0670000000000000065a062e05ec05890510047603c603160250,4⟩,
  ⟨[17,7],0x20000000000000431470000000010c51c92cd0000010c520a30e3d1,0x7c0f98c81402e05d8c01702e05c0f01402e05c0b81e03c0798b8080180301a00c018030060460680300600c01e03d8b01d0180300600f01e03c07b150520300600c01e03c0780f01e0458a0290180300600f01e03c0780f0220440880100200400801000000000006260080000000000000000624008010000000000000000000188802004004000000000000000000000188002000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c20000000000000000000000000000000008b70896085f081200000000000000000000080707e607af076206ff068605f700000000000005ec05cb0594053c04ce044a03b0030b0250,5⟩,
  ⟨[17,8],0x100000000000000210600000000008418828d00000008520a30e410,0xf80a01702805c0b81702805c0b81703c0782300c0681240600c08c0d00600c01803c230340180300600f01e03c0e81d0180300600f01e03c0780f61ec381480c0180300780f01e03c078110220040080b0000000000061a02c000000000000000061802c01000000000000000000018580b0040000000000000000000000001850020040000000000000000000000000000006120000000000000000000000000000000000000000000000000000000000000000000000000000000000000083e000000000000000000000000000000000000082807fc07ba00000000000000000000000007a40778073606de067005e1000000000000000005cb0594053c04ce044a03b003000250,6⟩,
  ⟨[17,9],0x8500000000000418828c0000000841892cd3d1,0x2e05c0a01702e05c0f308068030063070680d00600c018c18230340180300600f01ec140e8340180300600f01e03c07b046060a40600c01803c0780f01e03c088010020040000000002c0000000000000302016000000000000000000060202c0100000000000000000000003000040080000000000000000000000000005fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000006de06a70000000000000000000000000000067b063905e1057304ef000000000000000004d904ad046b0408038f0300025b01a0,7⟩,
  ⟨[17,10],0x314724b34f,0x4000000020000000000002c0000000000000000016000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,8⟩,
  ⟨[17,11],0x314724b34f,0x2c008000060040000000000c008000000000000000602c000000000000000000002c01000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,9⟩,
  ⟨[17,12],0x210620a30e,0x16004058010000000180100000000000006004000000000000000001600400000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000002c20296025401fc018e010a0070,10⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,13],0xc51c930f,0xc008000160040000000000400800000000000000020040000000000000000000008008000000000000000000000000000bf8010000000000000000000000000000000000000270023901ec018901050060,11⟩,
  ⟨[17,14],0xc51c92cd,0x5fa00c00afc006004000005f600400800000000002fa0020040000000000000000004004000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,12⟩,
  ⟨[17,15],0x41882ce,0xbe401801000be000801000000002f7002004000000000000000200400400000000000000000000017b00200000000000000000000000000000000001fd01bb016300ea0050,13⟩,
  ⟨[17,16],0x418828d,0x2f55e800c00af35e400400800000bc578001002000000000000080080000000000000000000002ef00400000000000000000000000000000001e701a5014d00df0050,14⟩,
  ⟨[17,17],0x114728d,0x2bb801801002001768030020040000000000c05801000000000000000000000200400800000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[18,6],0x8418828c390,0x200400000000000008000000000000000400000000000000000000040040000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003820356031402bc024e01ca01300080,4⟩,
  ⟨[18,7],0x418828c390,0x800000000000000040000000000000000000004008000000000000000000000001002000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,5⟩,
  ⟨[18,8],0x314724b34f,0x4000000000000000000000000800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[18,9],0x314724b34f,0x400000002000000000000040000000000000000004000000000000000000000000801000000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,7⟩,
  ⟨[18,10],0x314724b34f,0x2c008000020040000000002c00800000000000005d8004000000000000000000000801000000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,8⟩,
  ⟨[18,11],0x10620a30e,0x801000000008010000000000001600400000000000000000040040000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[18,12],0x10620a30e,0x17580100200175001002000000005d2004008000000000000001602c0080000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,10⟩,
  ⟨[18,13],0xc51c92cd,0x5d0004008030020040000000600400800000000000030020040000000000000000002000000000000000000000000000000000000000000000000000000000000000024f021801cb016800ef0060,11⟩,
  ⟨[18,14],0x41882ce,0xc0080100000c0080100000000003002004000000000000000200200000000000000000000000017380000000000000000000000000000000000001fd01bb016300ea0050,12⟩,
  ⟨[18,15],0x418828c,0x5cc00c008015ca00c00801000001720030020040000000000001001000000000000000000000000000000000000000000000000000000001dc019a014200d40050,13⟩,
  ⟨[18,16],0x114728d,0x2b8c01801002001710030020040000000002c0080000000000000000000000ac00400000000000000000000000000000001d1019a014d00df0050,14⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,17],0x114728d,0x2b85700030020056fade00600400800000b740180100000000000000000002dc00400800000000000000000000000000001d1019a014d00df0050,15⟩,
  ⟨[18,18],0xc624c,0x16d803002b696c803002004002d801600400000000000000001580080000000000000000000000000000169012700c40040,16⟩,
  ⟨[19,5],0x418828c390,0x800000000000000040000000000000000000004004000000000000000000000001002002000000000000000000000000002002004000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[19,6],0x418828c390,0x800000000000000040000000000000000000004004000000000000000000000001002002000000000000000000000000000004004000000000000000000000000000000000000000000000000000000000000000000000000000346030402ac023e01ba01200070,4⟩,
  ⟨[19,7],0x314724b34f,0x4000000000000000000000000800800000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,5⟩,
  ⟨[19,8],0x314724b34f,0x4000000000000000000000000800000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,6⟩,
  ⟨[19,9],0x14724b34f,0x20000000000002c000000000000000001600000000000000000000000080100000000000000000000000000040080000000000000000000000000000000000000000000000000000000000000000000000002bd0270020d019401050060,7⟩,
  ⟨[19,10],0x10620a30e,0x800000000008000000000000001600000000000000000000040000000000000000000000000010020000000000000000000000000000000000000000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[19,11],0x10620a30e,0x5801000000018010000000000000600400000000000000000160040000000000000000000000010020000000000000000000000000000010000000000000000000000000000000000000286024401ec017e00fa0060,9⟩,
  ⟨[19,12],0xc51c92cd,0x160040000b00200000000002004000000000000000b0020000000000000000000004000000000000000000000000000002000000000000000000000000000000000024f021801cb016800ef0060,10⟩,
  ⟨[19,13],0x51c92cd,0x30160040000000600400800000000000030020040000000000000000004004000000000000000000000000002000000000000000000000000000000000020801bb015800df0050,11⟩,
  ⟨[19,14],0x418828c,0x5ae00c008005ac004008000000016a8010020000000000000001001000000000000000000000000400000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[19,15],0x114728d,0x2b500080100000169801002000000000000080100100000000000000000002d200000000000000000000000000000000001d1019a014d00df0050,13⟩,
  ⟨[19,16],0x114728d,0x6b4401801002001680030020040000000002c0100100000000000000000002cf00400000000000000000000000000000001d1019a014d00df0050,14⟩,
  ⟨[19,17],0xc624c,0x1801002b38018010020000000301600400000000000000000040080000000000000000000000000000169012700c40040,15⟩,
  ⟨[19,18],0x8620b,0xc00acd59800c0080100000c05800000000000000000080000000000000000000000000000153011100b90040,16⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,19],0x9,0x10,17⟩,
  ⟨[20,5],0x418828c390,0x800000000000000040000000000000000000004008000000000000000000000001002002000000000000000000000000165802004000000000000000000000000000000000000000020000000000000000000000000000000000346030402ac023e01ba01200070,3⟩,
  ⟨[20,6],0x314724b34f,0x4000000000000000000000000800800000000000000000000000000400800000000000000000000000000000000000000000000000000000000000000000000000030402cd0280021d01a401150070,4⟩,
  ⟨[20,7],0x14724b34f,0x40000000000000000000000008008000000000000000000000000004008000000000000000000000000000000b280000000000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[20,8],0x14724b34f,0x20000000000000400000000000000000040000000000000000000000008010000000000000000000000000004008000000000000000000000000000000b256400000000000000000000000000000000000002bd0270020d019401050060,6⟩,
  ⟨[20,9],0x10620a30e,0x800000000008000000000000000200000000000000000000040000000000000000000000000010020000000000000000000000000000010020000000000000000000000000000000000286024401ec017e00fa0060,7⟩,
  ⟨[20,10],0x10620a30e,0x801000000008010000000000001600400000000000000000040040000000000000000000001638020000000000000000000000000000000020040000000000000000000000000000000286024401ec017e00fa0060,8⟩,
  ⟨[20,11],0x51c92cd,0x10020000000000200400000000000000020020000000000000000000004004000000000000000000000000000004000000000000000000000000000000020801bb015800df0050,9⟩,
  ⟨[20,12],0x51c92cd,0x2c60020040000058a004008000000000000b00200400000000000000000040000000000000000000000000002c4000000000000000000000000000000000020801bb015800df0050,10⟩,
  ⟨[20,13],0x418828c,0x60040080000600400800000000018010020000000000000000800000000000000000000000000000000000000000000000000000000001dc019a014200d40050,11⟩,
  ⟨[20,14],0x418828c,0x58600c0080158400c00801000001608030020040000000000001001000000000000000000000000400000000000000000000000000000001dc019a014200d40050,12⟩,
  ⟨[20,15],0xa,0x10,13⟩,
  ⟨[20,16],0x9,0x10,14⟩,
  ⟨[20,17],0x9,0x10,15⟩,
  ⟨[20,18],0x9,0x10,16⟩,
  ⟨[20,19],0x9,0x200000000000000000000000010,17⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,20],0x8,0x10,18⟩,
  ⟨[21,5],0x14724b34f,0x400000000000000000000000080080000000000000000000000000040080000000000000000000000000000001b40100200000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[21,6],0x14724b34f,0x400000000000000000000000080080000000000000000000000000040080000000000000000000000000000000000100200000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[21,7],0x14724b34f,0x40000000000000000000000008010000000000000000000000000580008000000000000000000000000000000afc0000200000000000000000000000000000000002bd0270020d019401050060,5⟩,
  ⟨[21,8],0x10620a30e,0x400000000000000000000000000100000000000000000000000000000015f0000000000000000000000000000000000000286024401ec017e00fa0060,6⟩,
  ⟨[21,9],0x51c92cd,0x4000000000000000000000000000002000000000000000000000000000000000020801bb015800df0050,7⟩,
  ⟨[21,10],0x51c92cd,0x100000000000002000000000000000000100000000000000000000000040000000000000000000000000002bd004000000000000000000000000000000020801bb015800df0050,8⟩,
  ⟨[21,11],0xb,0x10,9⟩,
  ⟨[21,12],0xa,0x10,10⟩,
  ⟨[21,13],0xa,0x10,11⟩,
  ⟨[21,14],0xa,0x10,12⟩,
  ⟨[21,15],0x9,0x10,13⟩,
  ⟨[21,16],0x9,0x10,14⟩,
  ⟨[21,17],0x9,0x10,15⟩,
  ⟨[21,18],0x9,0x10,16⟩,
  ⟨[21,19],0x8,0x10,17⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,20],0x8,0x10,18⟩,
  ⟨[21,21],0x8,0x10,19⟩,
  ⟨[22,5],0x14724b34f,0x40000000000000000000000008010000000000000000000000000578008000000000000000000000000000000aec0100200000000000000000000000000000000002bd0270020d019401050060,3⟩,
  ⟨[22,6],0x14724b34f,0x40000000000000000000000008008000000000000000000000000004008000000000000000000000000000000ae80100200000000000000000000000000000000002bd0270020d019401050060,4⟩,
  ⟨[22,7],0xc,0x10,5⟩,
  ⟨[22,8],0xb,0x10,6⟩,
  ⟨[22,9],0xb,0x10,7⟩,
  ⟨[22,10],0xb,0x10,8⟩,
  ⟨[22,11],0xa,0x10,9⟩,
  ⟨[22,12],0xa,0x10,10⟩,
  ⟨[22,13],0xa,0x10,11⟩,
  ⟨[22,14],0x9,0x10,12⟩,
  ⟨[22,15],0x9,0x10,13⟩,
  ⟨[22,16],0x9,0x10,14⟩,
  ⟨[22,17],0x9,0x200000000000000000000000010,15⟩,
  ⟨[22,18],0x8,0x10,16⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,19],0x8,0x10,17⟩,
  ⟨[22,20],0x8,0x10,18⟩,
  ⟨[22,21],0x7,0x10,19⟩,
  ⟨[22,22],0x7,0x10,20⟩,
  ⟨[23,5],0xc,0x10,3⟩,
  ⟨[23,6],0xc,0x10,4⟩,
  ⟨[23,7],0xb,0x10,5⟩,
  ⟨[23,8],0xb,0x10,6⟩,
  ⟨[23,9],0xb,0x10,7⟩,
  ⟨[23,10],0xa,0x10,8⟩,
  ⟨[23,11],0xa,0x10,9⟩,
  ⟨[23,12],0xa,0x10,10⟩,
  ⟨[23,13],0x9,0x10,11⟩,
  ⟨[23,14],0x9,0x10,12⟩,
  ⟨[23,15],0x9,0x10,13⟩,
  ⟨[23,16],0x9,0x10,14⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,17],0x8,0x10,15⟩,
  ⟨[23,18],0x8,0x10,16⟩,
  ⟨[23,19],0x8,0x400000000000000000000010,17⟩,
  ⟨[23,20],0x7,0x10,18⟩,
  ⟨[23,21],0x7,0x10,19⟩,
  ⟨[23,22],0x7,0x10,20⟩,
  ⟨[23,23],0x7,0x10,21⟩,
  ⟨[24,4],0xc,0x10,2⟩,
  ⟨[24,5],0xc,0x10,3⟩,
  ⟨[24,6],0xb,0x10,4⟩,
  ⟨[24,7],0xb,0x10,5⟩,
  ⟨[24,8],0xb,0x10,6⟩,
  ⟨[24,9],0xa,0x10,7⟩,
  ⟨[24,10],0xa,0x10,8⟩,
  ⟨[24,11],0xa,0x10,9⟩,
  ⟨[24,12],0x9,0x10,10⟩]
def gateData12 : Array RowGate := #[
  ⟨[24,13],0x9,0x10,11⟩,
  ⟨[24,14],0x9,0x10,12⟩,
  ⟨[24,15],0x9,0x10,13⟩,
  ⟨[24,16],0x8,0x10,14⟩,
  ⟨[24,17],0x8,0x10,15⟩,
  ⟨[24,18],0x8,0x10,16⟩,
  ⟨[24,19],0x7,0x10,17⟩,
  ⟨[24,20],0x7,0x10,18⟩,
  ⟨[24,21],0x7,0x10,19⟩,
  ⟨[24,22],0x7,0x10,20⟩,
  ⟨[25,4],0xc,0x10,2⟩,
  ⟨[25,5],0xb,0x10,3⟩,
  ⟨[25,6],0xb,0x10,4⟩,
  ⟨[25,7],0xb,0x10,5⟩,
  ⟨[25,8],0xa,0x10,6⟩,
  ⟨[25,9],0xa,0x10,7⟩]
def gateData13 : Array RowGate := #[
  ⟨[25,10],0xa,0x10,8⟩,
  ⟨[25,11],0x9,0x10,9⟩,
  ⟨[25,12],0x9,0x10,10⟩,
  ⟨[25,13],0x9,0x10,11⟩,
  ⟨[25,14],0x9,0x10,12⟩,
  ⟨[25,15],0x8,0x10,13⟩,
  ⟨[25,16],0x8,0x10,14⟩,
  ⟨[25,17],0x8,0x10,15⟩,
  ⟨[25,18],0x7,0x10,16⟩,
  ⟨[25,19],0x7,0x10,17⟩,
  ⟨[26,4],0xb,0x10,2⟩,
  ⟨[26,5],0xb,0x10,3⟩,
  ⟨[26,6],0xb,0x10,4⟩,
  ⟨[26,7],0xa,0x10,5⟩,
  ⟨[26,8],0xa,0x10,6⟩,
  ⟨[26,9],0xa,0x10,7⟩]
def gateData14 : Array RowGate := #[
  ⟨[26,10],0x9,0x10,8⟩,
  ⟨[26,11],0x9,0x10,9⟩,
  ⟨[26,12],0x9,0x10,10⟩,
  ⟨[26,13],0x9,0x10,11⟩,
  ⟨[26,14],0x8,0x10,12⟩,
  ⟨[26,15],0x8,0x10,13⟩,
  ⟨[26,16],0x8,0x10,14⟩,
  ⟨[27,4],0xb,0x10,2⟩,
  ⟨[27,5],0xb,0x10,3⟩,
  ⟨[27,6],0xa,0x10,4⟩,
  ⟨[27,7],0xa,0x10,5⟩,
  ⟨[27,8],0xa,0x10,6⟩,
  ⟨[27,9],0x9,0x10,7⟩,
  ⟨[27,10],0x9,0x10,8⟩,
  ⟨[27,11],0x9,0x10,9⟩,
  ⟨[27,12],0x9,0x10,10⟩]
def gateData15 : Array RowGate := #[
  ⟨[27,13],0x8,0x10,11⟩,
  ⟨[28,4],0xb,0x10,2⟩,
  ⟨[28,5],0xa,0x10,3⟩,
  ⟨[28,6],0xa,0x10,4⟩,
  ⟨[28,7],0xa,0x10,5⟩,
  ⟨[28,8],0x9,0x10,6⟩,
  ⟨[28,9],0x9,0x10,7⟩,
  ⟨[28,10],0x9,0x10,8⟩,
  ⟨[29,4],0xa,0x10,2⟩,
  ⟨[29,5],0xa,0x10,3⟩,
  ⟨[29,6],0xa,0x10,4⟩,
  ⟨[29,7],0x9,0x10,5⟩,
  ⟨[30,4],0xa,0x10,2⟩,
  ⟨[10,10,10],0x10c500000000000110624c00000000210624b390,0xae55c02a04006c04809012024152b70540b0162b60540b01600e01cad4150260580380700e01c0395a01b03606c0700e01c0380700e0120240180300600c00801006004008010020000180100200400800000000000030020040000000000000000000001598010000000000000000000000000000000000da00000000000000000000000000000000000000000061205f105ba000000000000000000000000000005af0583054104de045a000000000000000000000444041803d6037302fa026001b0,30⟩,
  ⟨[11,10,10],0x840000000000010c624b00000000110620b34f,0x15901f012014028050540a8150205620a8150200400255802a05606c100090120240481b03606c07009012024048090120240180300600400aaf0060040080100200c0180100200400000000ab801801002004000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000059405680000000000000000000000000000055d053c04fa0497041e00000000000000000000041303e703a5034d02d4024501a0,30⟩,
  ⟨[11,11,9],0x850000000000010c620b00000000110624b350,0x3e0700a80900a0140282a0540a81002a0540ac100200120ac1601b01202404809012ab40d80e01c0240480901202404809006ab00180100200c0180100200400aab006004008010020000000000202c0080100000000000000000000010000000000000000000000000000000005540000000000000000000000000000000000000000005aa0573000000000000000000000000000005680547050504ad043400000000000000000000042903fd03bb035802df025001a0,31⟩]
def gateData16 : Array RowGate := #[
  ⟨[11,11,10],0x440000000000000c520a0000000000c51ca30e,0x154aa801201402aa70540a95302a054080102a50540ac0d8090120240481b036038070090120240480901200c0180354800c0080100200c018010020040000054600c008010020000000000000000800000000000000000000000000000000000000000000000000000000000000000000051b04ef0000000000000000000000000000000004ce0497043f03d100000000000000000000000003b00379032c02be023a01a0,32⟩,
  ⟨[11,11,11],0x20000000000000841ca0000000000851c930e,0x4805544a855029f0540a94f02a05603804809012a740d81b0360380480901202404803006a70018030060054d80300600c0080100200c05801002004000000000014d00100000000000000000000000000000000000000000000000000000000000000000004a80000000000000000000000000000000004920466041903ab0000000000000000000000000395035e031102ae022a0190,33⟩,
  ⟨[12,10,10],0x440000000000000c520b0000000010c520a34f,0x2ad4c80500c0194c01f03ea5c0f8200380254b01f0480800480900a0154a81502a054048090120140280500a00c0180300200c018010020040180300200400800000000018010020040000000000000000528008008000000000000000000000000000a4c000000000000000000000000000000000000000552052600000000000000000000000000000000050504ce047603fd0000000000000000000003f203d1039a034202d4024501a0,30⟩,
  ⟨[12,11,9],0x4400000000000008520a0000000010c620b34f,0x680980500c0180f81f03e07c1001c012a48120150120240480500aa440a8090120240480500a0140280300600c0080300600c0080100200c0080100200400000000a4005801002000000000000000000051e004000000000000000000000000000000a38000000000000000000000000000000000000000552052600000000000000000000000000000000051004d90481041300000000000000000000040803e703a5034d02d4024501a0,31⟩,
  ⟨[12,11,10],0x30000000000000841ca0000000000841c930e,0x280500ca340fa8c03e0800e28b03e090048090120154501502a024048090120140280500600c01803016004018030020040080000000c008010020000000000000144802002000000000000000000000000144000000000000000000000000000000000000049d000000000000000000000000000000000487045b040e03a0000000000000000000000000038a035e031102ae022a0190,32⟩,
  ⟨[12,11,11],0x200000000000004318900000000008418930e,0x2a0145528715207d4301f0400240480950a0540a8090120240480500a00c0180300600c0180300600c0180100200c01801002004000000000014200b002004000000000000000000000054002000000000000000000000000000000000046600000000000000000000000000000000045b043a03f80395000000000000000000000000037f0353031102ae022a0190,33⟩,
  ⟨[12,12,8],0x440000000000000c520a00000000110620b34f,0xab00a0140300650607c0fa8203e0800e00950207c1200901202402805500054048090120240280500a0140180300600c0080300600c0080100000c01801002004000000009fc0180100200000000000000000000060040000000000000000000000000000009f8000000000000000000000000000000000000000568053c00000000000000000000000000000000051b04e4048c041e00000000000000000000041303e703a5034d02d4024501a0,34⟩,
  ⟨[12,12,9],0x30000000000000841c90000000000c51ca30f,0x500a0193e81f4f807c1001c4f607c1000901202402a7a02a024048090120140280500600c0180300600c0080100600c0080100200000279002004008000000000000000000c0080000000000000000000000000002900100000000000000000000000000000000000004be0000000000000000000000000000000004a8047c042f03cc00000000000000000000000003ab0374032702b902350190,35⟩,
  ⟨[12,12,10],0x20000000000000431890000000000841c930e,0x500a2a93c0a903e9dc0f82001202404a7602a054048090120240280500600c0180300600d3a80300600c0180100200c00801002000000000000013a00b00200000000000000000000000005400000000000000000000000000000000000004710000000000000000000000000000000004660445040303a0000000000000000000000000038a035e031102ae022a0190,36⟩,
  ⟨[12,12,11],0x10000000000000021480000000000441892cd,0xa9cd39271056080048094e005404809012024048050069bc018030069b80180300600c01a6d00600c00801000000000004d802c0080000000000000000000000020000000000000000000000000000000000419000000000000000000000000000000000000040303cc03740000000000000000000000000369033d02fb0298021f0190,37⟩,
  ⟨[12,12,12],0x110700000000000314828c,0x135a6a0540800481b03602404809012025348030069a00180300600d33a66006004008000000013280b0020000000000000000000004000000000000000000000000000000030b02df029200000000000000000000000000000271023a01e2017400f0,38⟩,
  ⟨[13,10,10],0x30000000000000841ca0000000000c51ca30f,0x300600e29c0d2640340700e2630480540280500a0153101302604c0280500a0140280600600c00a610060040080100600c008010020000026000602c008010000000000000097c0080000200000000000000000000001f40000000000000000000000000000000000000004c90000000000000000000000000000000004b30487043a03cc00000000000000000000000003ab0374032702b902350190,30⟩,
  ⟨[13,11,9],0x300000000000008418900000000008520a30f,0xc01803a5e0340681201c00a0540e00500a01402a5d0260140280500a014028060060040180300200400a5c00600c008010020000025b01600400801000000000000000040000000000000000000000000000009680000000000000000000000000000000000000004b300000000000000000000000000000000049d0471042f03cc00000000000000000000000003b6037f032702b902350190,31⟩,
  ⟨[13,11,10],0x20000000000000441890000000000841892ce,0xc0180fa5903e07c0e01f0480700280500a0540a81500a0140280500a014018034b000c0580100600c008010020012b803002004008000000000025600200000000000000000000000003e800000000000000000000000000000000000046600000000000000000000000000000000045b042f03ed038a00000000000000000000000003740348030602a3022a0190,32⟩,
  ⟨[13,11,11],0x100000000000000314800000000004314728d,0xc9545301f03e0900e00500a0540a81500a0140280500a00c0180300600c018030020040580b0020000000000000400800002000000000000000025400000000000000000000000000000000003ed00000000000000000000000000000000000003cc0395033d0000000000000000000000000332031102da028d021f0190,33⟩,
  ⟨[13,12,8],0x30000000000000851890000000000c620a30e,0x300600e29c0d2534a40680e01c0480700280500a0152881300a0140280500a01403003006005280030060040080149e00c018010020040000049c00c00801002000000000000000080000000000000000000000000000000000000000000000000000000000000000000004c90000000000000000000000000000000004b3047c043a03d700000000000000000000000003b60374031c02ae022a0190,34⟩]
def gateData17 : Array RowGate := #[
  ⟨[13,12,9],0x20000000000000441880000000000851c92ce,0x600c07d2681f03e0700f8240380140280502a0540280500a0140280500600d2600300600400a4b00600c0080100200000803002004000000000000000100000000000000000000000000004a8000000000000000000000000000000000000471000000000000000000000000000000000466043a03f803a0000000000000000000000000038a0353030602a3022a0190,35⟩,
  ⟨[13,12,10],0x10000000000000031880000000000441892cd,0x324a14c07d2481f0480140280502a0540280500a014028050069200180300691c0180300600400a4600202c008010000000000048a004000000000000000000000000000000000000000000000000000000000000042f000000000000000000000000000000000000040e03cc03740000000000000000000000000369033d02fb0298021f0190,36⟩,
  ⟨[13,12,11],0x214700000000000314728d,0x48890d2101f048070028150120140280500a015208030069000180300600c0180b0020040000000002c00800000000000000000000006d000000000000000000000000000000000031602df029200000000000000000000000000000271023a01ed017f00f0,37⟩,
  ⟨[13,12,12],0x10600000000000214728c,0x11fa3e03e0700a80900a0140280500600c5280300600c01a3d00600c058010000011e00b002000000000000000000000400000000000000000000000000000002ae026c00000000000000000000000000000256021f01d2016400e0,38⟩,
  ⟨[13,13,8],0x20000000000000441890000000000c51ca30e,0x600c07d1d81f03e0700f82400a0140280502a0240280500a0140280500a8e80180347200c0180100200c018030020040080047000400801002000000000000011b801000000000000000000000000000000000000000000000000000000000000000000049d0000000000000000000000000000000004920466042403c100000000000000000000000003a00369031c02ae022a0190,39⟩,
  ⟨[13,13,9],0x10000000000000031480000000000441892cd,0x646c07c0f81f0480140280502a0240280500a014028050068d40180300200c0180300200400a3400202c00801000000000000020040000000000000000000000000000000000000000000000000000000000000424000000000000000000000000000000000000040303cc03740000000000000000000000000369033d02fb0298021f0190,40⟩,
  ⟨[13,13,10],0x214800000000004314728d,0x119a3246207c1200500a8c00a80900a0140280500a1d91780300600c018030060040180b0020040000000002c00800000000000000000000022e000000000000000000000000000000000032c02f5029d00000000000000000000000002920271023a01ed017f00f0,41⟩,
  ⟨[13,13,11],0x110700000000000214728d,0x22d45807c120054560540480500a014028030062940180300600c018030160040080000000c05801000000000000000000022a004000000000000000000000000000000030002d4028700000000000000000000000000000271023a01ed017f00f0,42⟩,
  ⟨[13,13,12],0xc600000000000010624c,0x4528a00fa2702a0240280500a89801803006894018030160040000301600400000000000000000c00080000000000000000000000000000277023500000000000000000000000000000000020901c7016400e0,43⟩,
  ⟨[13,13,13],0x850000000000000c624c,0x2244460540480900a015112210061a91000300602c0080301600800800000000000000d80080100000000000000000000000000261022a00000000000000000000000000000000020901c7016400e0,44⟩,
  ⟨[14,10,10],0x20000000000000441890000000000841c92ce,0x70100690f81a03409c0d02500a0180300602604c0980500c0180300600c00c0180300600400803006004008010000000180b002004000000000000000200200400000000000000000000003e0020000000000000000000000000000000000471000000000000000000000000000000000466043a03f80395000000000000000000000000037f0353030602a3022a0190,30⟩,
  ⟨[14,11,9],0x20000000000000441890000000000851ca30e,0xe0200d01a034094138250380140300600c8780980500a0180300600c0180180300600c0180100200c018010020040000043a02c00801002000000000000010e00b00200000000000000000000000003e0000000000000000000000000000000000000492000000000000000000000000000000000487045b041903b600000000000000000000000003a00369031c02ae022a0190,31⟩,
  ⟨[14,11,10],0x100000000000000314800000000004314728d,0xe86c0d01a0340700280600c04c0980500a0180300600c00c0180300200c0080b00200000801002000000000000080080000000000000000000000a400400000000000000000000000000000003ed00000000000000000000000000000000000003cc0395033d0000000000000000000000000332031102da028d021f0190,32⟩,
  ⟨[14,11,11],0x214800000000004314728d,0x518a24340680e00500c8640981300a0140300600c00c0180300600c018030060040180b0020000000000002c010010020000000000000000218004000000000000000000000000000000032c02f5029d00000000000000000000000002920271023a01ed017f00f0,33⟩,
  ⟨[14,12,8],0x20000000000000441890000000000851ca30e,0xe0200d2170340681381a0380140300600c8580980500a0180300600c0180180300600c0180100200c018010020040000042a00c00801002000000000000000180b00000000000000000000000000003e0000000000000000000000000000000000000492000000000000000000000000000000000487045b041903b600000000000000000000000003a00369031c02ae022a0190,34⟩,
  ⟨[14,12,9],0x100000000000000314800000000008418828c,0x1d0a01a0340680e00500c0190981300a0140300600c0180180300600c0180100600c008010020000180100200000000000000008010000000000000000000000000000000000000000000000000000000040e00000000000000000000000000000000000003ed03b6035e0000000000000000000000000348031c02da028202140190,35⟩]
def gateData18 : Array RowGate := #[
  ⟨[14,12,10],0x214800000000004314728d,0x518a24240680280500c8440980500a0140300600c00c0180300600c01803006004018010020000000000002c008010000000000000000000000004000000000000000000000000000000032c02f5029d00000000000000000000000002920271023a01ed017f00f0,36⟩,
  ⟨[14,12,11],0x110700000000000314728d,0x10820f034070028a10260140280500c019070030068340180300600c018030020040000000083005801002000000000000000006d000008000000000000000000000000000030b02df029200000000000000000000000000000271023a01ed017f00f0,37⟩,
  ⟨[14,12,12],0x210624c,0x20b006828018030068240180300200000208016004000000000000000040e00001000000000000000000000000001a50179013700d40050,38⟩,
  ⟨[14,13,8],0x10000000000000431880000000000841c92cc,0xe2804f81a0348180d00500a0180301300a0140280600c0180300300600c0180300200c0180300200400800006004008010000000000000002c008000000000000000000000000000000000000000000000000000000000044500000000000000000000000000000000043a041903d7037f0000000000000000000000000369033d02f0028d02140190,39⟩,
  ⟨[14,13,9],0x114700000000004314728d,0x348140d00500a0180980500a0140300600c00c0180300600c01801002004018010020000000000002c008000000000000000000000000000000000000000000000000000000000032102ea029d00000000000000000000000002920271023a01ed017f00f0,40⟩,
  ⟨[14,13,10],0x210700000000000214728c,0x2044068080d00500a2840980500a0140300600600c0180300600c01803006004008000000010080b002004000000000000000000000800000000000000000000000000002f502c9027c00000000000000000000000000000266022f01e2017400f0,41⟩,
  ⟨[14,13,11],0xc600000000000210728c,0x400090029ff00a0140280500c7f8019fd00600c019fc00600c00801000000fd80301600400000000000000000c000001000000000000000000000000002a302610000000000000000000000000000024b021f01d2016400e0,42⟩,
  ⟨[14,13,12],0xc520b,0x7e8018033f200c0580100000c01001000000000000001800000000000000000000000000000148011100b90040,43⟩,
  ⟨[14,13,13],0xc520b,0x7e0fb89d3ec7d40180b00202c01002002000000000002780100000000000000000000000000148011100b90040,44⟩,
  ⟨[14,14,7],0x10000000000000431890000000000841c92cc,0x714027c0d01a3e80700280500c018f981300a0140280600c0180300300600c018030027c8018030020040080000600400801000000000000000040080000000000000000000000000000000000000000000000000000000000450000000000000000000000000000000000445042403e2037f0000000000000000000000000369033d02f0028d02140190,45⟩,
  ⟨[14,14,8],0x21480000000000441892cd,0x7c40d1f0038014028063de04c0280500a0180300600600c0180300600c01803002004009ee00600400801000000000003da02c0080000000000000000000000000000000000000000000000000000000000363032c02d400000000000000000000000002c9029d025b01f8017f00f0,46⟩,
  ⟨[14,14,9],0x110700000000004314728d,0x7b0f581c00a014f500500a0140280600c1d40180300600c0180300200401803002004000000007a40080100000000000000000001e8000000000000000000000000000000000031602ea029d00000000000000000000000002920271023a01ed017f00f0,47⟩,
  ⟨[14,14,10],0x210624c,0x1e700600c0180300600c0180b0020000000b004004000000000000000000000000000000000000000000000000001a50179013700d40050,48⟩,
  ⟨[14,14,11],0x10620b,0x1e63ca00c019e400602c0080100000801001000000000000000000000000000000000000000000000153011100b90040,49⟩,
  ⟨[14,14,12],0xc520b,0x78cf10033c27800180100202c01002000000000000002780000000000000000000000000000148011100b90040,50⟩,
  ⟨[14,14,13],0x4500000000000008520a,0x77c0a81500a014029de3ba770ed9da00600c0580200400800000000000010000000000000000000000000022a01f30000000000000000000000000000000001dd01a6014e00e0,51⟩]
def gateData19 : Array RowGate := #[
  ⟨[14,14,14],0x30000000000000441ca,0x1500a0144e9d93b075ceb0030160080080000000001002000000000000000000000001c20000000000000000000000000000000001b7018b013e00d0,52⟩,
  ⟨[15,10,10],0x8418828c,0x18033aa00c0080100600c008010020000180b00200400000000000008010000000000000000000000000000000000000000000000000000000021801ec01aa015200e40060,30⟩,
  ⟨[15,11,9],0x8418828c,0xea00300600c0080100602c008010020000080100200000000000000008000000000000000000000000000000000000000000000000000000000021801ec01aa015200e40060,31⟩,
  ⟨[15,11,10],0x314724c,0x3a600c0080300602c0080100202c008000000000000100000000000000000000003a400000000000000000000000000000001bb0184013700d40050,32⟩,
  ⟨[15,11,11],0x314724b,0x7444e0033a073c0180300200c0580b00000000000004004008000000000000000000000000000000000000000000000001b00179012c00c90050,33⟩,
  ⟨[15,12,8],0x8418828c,0x180300600c0080100600c008010020000080100200000000000000000000000000000000000000000000000000000000000000000000000000021801ec01aa015200e40060,34⟩,
  ⟨[15,12,9],0x314724c,0x600c00803006004008010020040000000000000001000000000000000000000000000000000000000000000000000000001bb0184013700d40050,35⟩,
  ⟨[15,12,10],0x314724b,0x1ec4e00339c7340180300200c0080100000000000002004000000000000000000000000000000000000000000000000001b00179012c00c90050,36⟩,
  ⟨[15,12,11],0x210624c,0x300600c0180300600c008010000000000b002004000000000000000000400800000000000000000000000000001a50179013700d40050,37⟩,
  ⟨[15,12,12],0x10620b,0x1cc00600c019cb00600c0080000002c00800000000000000000080100000000000000000000000000153011100b90040,38⟩,
  ⟨[15,13,8],0x418828c,0x39400c0180139200c01801002004008010020000000000000000800000000000000000000000000000000000000000000000000000000001dc019a014200d40050,39⟩,
  ⟨[15,13,9],0x314724b,0x1ec0180339000c0180100200c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,40⟩,
  ⟨[15,13,10],0x210624c,0x300600c0180300600c008010000000000b002004000000000000000038e00800000000000000000000000000001a50179013700d40050,41⟩,
  ⟨[15,13,11],0xc500000000000210724c,0xe301a04e0140300600c0184d80338a00c0180338800c01801002000000030160040000000000000000386008010000000000000000000000000028d025600000000000000000000000000000240021401c7016400e0,42⟩,
  ⟨[15,13,12],0xc520b,0x7080180338200c0180100000c05801000000000000007000100000000000000000000000000148011100b90040,43⟩,
  ⟨[15,13,13],0x451ca,0x250df9be00600c0080b00400400000000000010020000000000000000000000013200fb00ae0040,44⟩]
def gateData20 : Array RowGate := #[
  ⟨[15,14,7],0x418828c,0x37a00c0180137800c01801002004008010020000000000000000800000000000000000000000000000000000000000000000000000000001dc019a014200d40050,45⟩,
  ⟨[15,14,8],0x314724b,0x6ec0180337400c018010020040080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[15,14,9],0x314724b,0xc0180300600c0180300200c0180100200000000002004000000000000000000000000000000000000000000000000001b00179012c00c90050,47⟩,
  ⟨[15,14,10],0x10620b,0x300600c0180300602c0080000000800800000000000000000080000000000000000000000000000153011100b90040,48⟩,
  ⟨[15,14,11],0xc520b,0x6e40180300600c0080100002c01001000000000000000080100000000000000000000000000148011100b90040,49⟩,
  ⟨[15,14,12],0xc51c9,0x3706dc019b636a00c0080101600800000000000000020000000000000000000000012700f000a30040,50⟩,
  ⟨[15,14,13],0x441ca,0xda1b33646c40180200400800000000000010020040000000000000000000012700fb00ae0040,51⟩,
  ⟨[15,14,14],0x441ca,0xd81af35c6b4d61ab01600800800000000d50020040000000000000000000012700fb00ae0040,52⟩,
  ⟨[15,15,7],0x314724b,0x1ec0180335200c018010026a00080100000000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,53⟩,
  ⟨[15,15,8],0x314724b,0xc0180300600c0180300200c0180100200000000002004000000000000000000000000000000000000000000000000001b00179012c00c90050,54⟩,
  ⟨[15,15,9],0x210620a,0x4d80300600c0180300600c00801000000008010000000000000000000000000000000000000000000001840158011600be0050,55⟩,
  ⟨[15,15,10],0xc520b,0x69c0180300600c0080100002c00800000000000000006980100000000000000000000000000148011100b90040,56⟩,
  ⟨[15,15,11],0xc51c9,0x34a690019a300600c0080001600800000000000000020000000000000000000000012700f000a30040,57⟩,
  ⟨[15,15,12],0x441ca,0xd11a134000c0080300400400000000000cf8020040000000000000000000012700fb00ae0040,58⟩,
  ⟨[15,15,13],0x441ca,0xcf19d33866ccd00b00400800800000000360020040000000000000000000012700fb00ae0040,59⟩,
  ⟨[15,15,14],0x3189,0xcc99832e00c0580200200000002004008000000000000000000d500930030,60⟩]
def gateData21 : Array RowGate := #[
  ⟨[15,15,15],0x3189,0xcb19532864c0180b00400000002004000000000000000000000d500930030,61⟩,
  ⟨[16,10,10],0x314724c,0x600c00803002004008000160040080000000000002002000000000000000000000400000000000000000000000000000001bb0184013700d40050,30⟩,
  ⟨[16,11,9],0x418828c,0x600c0180100600c00801002000058010020000000000000005801000000000000000000000000400000000000000000000000000000001dc019a014200d40050,31⟩,
  ⟨[16,11,10],0x14724c,0x300600c0080100602c008000000000000200200000000000000000003240080000000000000000000000000000174012700c40040,32⟩,
  ⟨[16,11,11],0x10624c,0x6440180300600c058010000000000b00400800000000000000000c00000000000000000000000000000000169012700c40040,33⟩,
  ⟨[16,12,8],0x418828c,0x600c0180100600c00801002000018010020000000000000005801000000000000000000000000400000000000000000000000000000001dc019a014200d40050,34⟩,
  ⟨[16,12,9],0x314724b,0xc0180300600c0080100200c0080100000000000016004000000000000000000000000000000000000000000000000001b00179012c00c90050,35⟩,
  ⟨[16,12,10],0x10624c,0x6400180300600c008010000000000b00400400000000000000000f00000000000000000000000000000000169012700c40040,36⟩,
  ⟨[16,12,11],0x210620a,0xc798e31a630c580300600c00801000000058020000000000000000000000000000000000000000000001840158011600be0050,37⟩,
  ⟨[16,12,12],0xc51ca,0x18a0f4268c48030020040000200200000000000000010000000000000000000000000013200fb00ae0040,38⟩,
  ⟨[16,13,8],0x314724b,0xc0180300600c0080100200c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[16,13,9],0x10624c,0xc0180100200c008010000000000b00200000000000000000000000000000000000000000000000000000169012700c40040,40⟩,
  ⟨[16,13,10],0x10620b,0x18830e00c018030060040080000002c01000000000000000001e00000000000000000000000000000153011100b90040,41⟩,
  ⟨[16,13,11],0xc51ca,0x1860f42680180b0020040000200200000000000000010000000000000000000000000013200fb00ae0040,42⟩,
  ⟨[16,13,12],0x451ca,0x260c29840060040080b00400400000000000300000000000000000000000000013200fb00ae0040,43⟩,
  ⟨[16,13,13],0x441ca,0xc198200600c0080b00400800000000000010020000000000000000000000012700fb00ae0040,44⟩]
def gateData22 : Array RowGate := #[
  ⟨[16,14,7],0x314724b,0xc0180300600c008010020040080000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[16,14,8],0x314724b,0x6040180330000c0180100200c0180100000000000016004000000000000000000000000000000000000000000000000001b00179012c00c90050,46⟩,
  ⟨[16,14,9],0x210620a,0x4c8032fe00c0180100600c00800000000058010000000000000000000000000000000000000000000001840158011600be0050,47⟩,
  ⟨[16,14,10],0x10620a,0x2fc5f43d0032f800c0580100000001002002000000000000000000000000000000000000000000148010600ae0040,48⟩,
  ⟨[16,14,11],0xc51c9,0x2f65e8bc97800602c0080000400800000000000000000000000000000000000000012700f000a30040,49⟩,
  ⟨[16,14,12],0x441ca,0x197700600c0080b00400000000000000010020000000000000000000000012700fb00ae0040,50⟩,
  ⟨[16,14,13],0x441ca,0xbb1752e85cc0180b00400800000000000010020040000000000000000000012700fb00ae0040,51⟩,
  ⟨[16,14,14],0x3189,0xb91712e000c0580100000000002004000000000000000000000d500930030,52⟩,
  ⟨[16,15,7],0x10624c,0xc0180100200c008010000000000000000000000000000000000000000000000000000000000000000000169012700c40040,53⟩,
  ⟨[16,15,8],0x210620a,0x4c80312e00c0180100600c00800000000058010000000000000000000000000000000000000000000001840158011600be0050,54⟩,
  ⟨[16,15,9],0x10620a,0x2de5b8018032da00c0580100000000802000000000000000000000000000000000000000000000148010600ae0040,55⟩,
  ⟨[16,15,10],0xc51c9,0x2d85ac4c16a00602c0080000200000000000000000000000000000000000000000012700f000a30040,56⟩,
  ⟨[16,15,11],0x441ca,0x180300602c0080b00400000000000000010020000000000000000000000012700fb00ae0040,57⟩,
  ⟨[16,15,12],0x441ca,0x2b9692d000c0180301600400000000000b38020040000000000000000000012700fb00ae0040,58⟩,
  ⟨[16,15,13],0x4189,0x598b29642c602c0100100000000002004000000000000000000000d500930030,59⟩,
  ⟨[16,15,14],0x2148,0x588b080301600400000004008000000000000000000bf00880030,60⟩]
def gateData23 : Array RowGate := #[
  ⟨[16,15,15],0x2148,0x580af87900600800000004008000000000000000000bf00880030,61⟩,
  ⟨[16,16,6],0x314724b,0x578018032ba00c018010025700180100200000000000000000000000000000000000000000000000000000000000000001b00179012c00c90050,62⟩,
  ⟨[16,16,7],0x210620a,0xad80312e00c0180100600c00801000000000000000000000000000000000000000000000000000000001840158011600be0050,63⟩,
  ⟨[16,16,8],0x10620a,0x2b4564018032b000c0580100200000800000000000000000000000000000000000000000000000148010600ae0040,64⟩,
  ⟨[16,16,9],0xc51c9,0x2ae5580195500602c0080000200000000000000000000000000000000000000000012700f000a30040,65⟩,
  ⟨[16,16,10],0x441ca,0x180300602c0080b00200000000000000010000000000000000000000000012700fb00ae0040,66⟩,
  ⟨[16,16,11],0x441ca,0x2b9542a600c0180301600000000000000010020000000000000000000000012700fb00ae0040,67⟩,
  ⟨[16,16,12],0x3189,0xa915100600c0580100000000002004000000000000000000000d500930030,68⟩,
  ⟨[16,16,13],0x4188,0xa814f29c5340180b00400000000004008000000000000000000ca00880030,69⟩,
  ⟨[16,16,14],0x2148,0x530a580300400400000294008000000000000000000bf00880030,70⟩,
  ⟨[16,16,15],0x6,0x1000000000000000010,71⟩,
  ⟨[16,16,16],0x6,0x10,72⟩,
  ⟨[17,10,10],0x314724b,0x5240180100600c0080100202c0580100000000000004004000000000000000000000000000000000000000000000000001b00179012c00c90050,30⟩,
  ⟨[17,11,9],0x314724b,0xc0180100602c008010000040100000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,31⟩,
  ⟨[17,11,10],0x10624c,0xc0180100202c058000000000000200200000000000000000001241e00000000000000000000000000000169012700c40040,32⟩,
  ⟨[17,11,11],0x10620a,0x29000c0180300602c0080000000001002000000000000000000000000000000000000000000000148010600ae0040,33⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,12,8],0x314724b,0xc0180100600c008010020040580000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,34⟩,
  ⟨[17,12,9],0x314724b,0x51c0180328c00c018010025140080100000000000016004000000000000000000000000000000000000000000000000001b00179012c00c90050,35⟩,
  ⟨[17,12,10],0x10620a,0x28800c018030060040080000000001001000000000000000000000000000000000000000000000148010600ae0040,36⟩,
  ⟨[17,12,11],0x10620a,0x286508a080300600c0080100000005802000000000000000000100000000000000000000000000148010600ae0040,37⟩,
  ⟨[17,12,12],0xc51c9,0x2801dc4b13f0060040080001600400000000000000020000000000000000000000012700f000a30040,38⟩,
  ⟨[17,13,8],0x314724b,0x4f80180327a00c0180100200c0080100000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,39⟩,
  ⟨[17,13,9],0x10620a,0x600c018010060040080000000000800000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[17,13,10],0x10620a,0x2784ec0180300600c0080100000005802000000000000000000100000000000000000000000000148010600ae0040,41⟩,
  ⟨[17,13,11],0xc51c9,0x1221dc4b0030060040080001600400000000000000020000000000000000000000012700f000a30040,42⟩,
  ⟨[17,13,12],0x441ca,0x4993a00600400803016004000000000004a8000000000000000000000000012700fb00ae0040,43⟩,
  ⟨[17,13,13],0x441ca,0x4a13927000c0080300400800000000000358020000000000000000000000012700fb00ae0040,44⟩,
  ⟨[17,14,7],0x314724b,0x4dc0180326c00c018010020040080000000000000002000000000000000000000000000000000000000000000000000001b00179012c00c90050,45⟩,
  ⟨[17,14,8],0x10620a,0x600c018010060040000000000000800000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[17,14,9],0x10620a,0x26a00c0180300600c0080000000005801000000000000000000000000000000000000000000000148010600ae0040,47⟩,
  ⟨[17,14,10],0xc51c9,0x2681dc018030060040000000400400000000000000000000000000000000000000012700f000a30040,48⟩,
  ⟨[17,14,11],0xc51c9,0x2664c89893000600c0080001600800000000000000000000000000000000000000012700f000a30040,49⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,14,12],0x441ca,0x3212f0d400c0080300400400000000000970020000000000000000000000012700fb00ae0040,50⟩,
  ⟨[17,14,13],0x7,0x10,51⟩,
  ⟨[17,14,14],0x7,0x10,52⟩,
  ⟨[17,15,7],0x10620a,0x600c018010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[17,15,8],0x10620a,0x25a00c0180300600c0080000000005801000000000000000000000000000000000000000000000148010600ae0040,54⟩,
  ⟨[17,15,9],0xc51c9,0x25800c018030060040000001600000000000000000000000000000000000000000012700f000a30040,55⟩,
  ⟨[17,15,10],0x441ca,0x498030060040000b00200000000000000490000000000000000000000000012700fb00ae0040,56⟩,
  ⟨[17,15,11],0x441ca,0x3212b00602c0080300400400000000000950020000000000000000000000012700fb00ae0040,57⟩,
  ⟨[17,15,12],0x7,0x10,58⟩,
  ⟨[17,15,13],0x7,0x10,59⟩,
  ⟨[17,15,14],0x7,0x800000000000000000010,60⟩,
  ⟨[17,15,15],0x6,0x10,61⟩,
  ⟨[17,16,6],0x10620a,0x600c018010060040080000000000000000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[17,16,7],0x10620a,0x25200c0180300600c0080100000000800000000000000000000000000000000000000000000000148010600ae0040,63⟩,
  ⟨[17,16,8],0xc51c9,0x25000c018030060040080000200000000000000000000000000000000000000000012700f000a30040,64⟩,
  ⟨[17,16,9],0xc51c9,0x24e4980192500600c0080000600400000000000000000000000000000000000000012700f000a30040,65⟩]
def gateData26 : Array RowGate := #[
  ⟨[17,16,10],0x441ca,0x3212400602c0092300400400000000000300000000000000000000000000012700fb00ae0040,66⟩,
  ⟨[17,16,11],0x7,0x10,67⟩,
  ⟨[17,16,12],0x7,0x10,68⟩,
  ⟨[17,16,13],0x7,0x800000000000000000010,69⟩,
  ⟨[17,16,14],0x6,0x10,70⟩,
  ⟨[17,16,15],0x6,0x1000000000000000010,71⟩,
  ⟨[17,16,16],0x6,0x1000000000000000010,72⟩,
  ⟨[17,17,6],0x10620a,0x2444840180324047c0180300200400800000000000000000000000000000000000000000000000148010600ae0040,73⟩,
  ⟨[17,17,7],0xc51c9,0x12200c0191e0060040080000200000000000000000000000000000000000000000012700f000a30040,74⟩,
  ⟨[17,17,8],0xc51c9,0x23a4700191b23400c0080100600400000000000000000000000000000000000000012700f000a30040,75⟩,
  ⟨[17,17,9],0x441ca,0x3211923000c00917006000000000000008b0000000000000000000000000012700fb00ae0040,76⟩,
  ⟨[17,17,10],0x7,0x10,77⟩,
  ⟨[17,17,11],0x7,0x10,78⟩,
  ⟨[17,17,12],0x7,0x10,79⟩,
  ⟨[17,17,13],0x6,0x10,80⟩,
  ⟨[17,17,14],0x6,0x10,81⟩]
def gateData27 : Array RowGate := #[
  ⟨[17,17,15],0x6,0x1000000000000000010,82⟩,
  ⟨[17,17,16],0x6,0x1000000000000000010,83⟩,
  ⟨[17,17,17],0x5,0x2000000000000010,84⟩,
  ⟨[18,10,10],0x10620a,0x6004008010160040000000000001001000000000000000000000000000000000000000000000148010600ae0040,30⟩,
  ⟨[18,11,9],0x10620a,0x6004008000040040000000000000800000000000000000000000000000000000000000000000148010600ae0040,31⟩,
  ⟨[18,11,10],0x10620a,0x600c0080100602c0080000000001001000000000000000000000000000000000000000000000148010600ae0040,32⟩,
  ⟨[18,11,11],0x451ca,0xc058010020000000200200000000000000000000000000000000000000000013200fb00ae0040,33⟩,
  ⟨[18,12,8],0x10620a,0x6004008010160040000000000000800000000000000000000000000000000000000000000000148010600ae0040,34⟩,
  ⟨[18,12,9],0x10620a,0x600c008010060040080000000005801000000000000000000000000000000000000000000000148010600ae0040,35⟩,
  ⟨[18,12,10],0x10620a,0x22a4500180300602c0080000000001002000000000000000000000000000000000000000000000148010600ae0040,36⟩,
  ⟨[18,12,11],0x8,0x10,37⟩,
  ⟨[18,12,12],0x8,0x10,38⟩,
  ⟨[18,13,8],0x10620a,0x600c008010060040000000000000000000000000000000000000000000000000000000000000148010600ae0040,39⟩,
  ⟨[18,13,9],0x10620a,0x12000c0180100602c0080000000000800000000000000000000000000000000000000000000000148010600ae0040,40⟩,
  ⟨[18,13,10],0x8,0x10,41⟩,
  ⟨[18,13,11],0x8,0x10,42⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,13,12],0x7,0x10,43⟩,
  ⟨[18,13,13],0x7,0x10,44⟩,
  ⟨[18,14,7],0x10620a,0x600c008010060040000000000000000000000000000000000000000000000000000000000000148010600ae0040,45⟩,
  ⟨[18,14,8],0x10620a,0x22600c0180100602c0080000000000800000000000000000000000000000000000000000000000148010600ae0040,46⟩,
  ⟨[18,14,9],0x8,0x10,47⟩,
  ⟨[18,14,10],0x8,0x10,48⟩,
  ⟨[18,14,11],0x7,0x10,49⟩,
  ⟨[18,14,12],0x7,0x10,50⟩,
  ⟨[18,14,13],0x7,0x10,51⟩,
  ⟨[18,14,14],0x7,0x800000000000000000010,52⟩,
  ⟨[18,15,7],0x10620a,0x12000c0180122400c0080100000000000000000000000000000000000000000000000000000000148010600ae0040,53⟩,
  ⟨[18,15,8],0x8,0x10,54⟩,
  ⟨[18,15,9],0x8,0x10,55⟩,
  ⟨[18,15,10],0x7,0x10,56⟩,
  ⟨[18,15,11],0x7,0x10,57⟩,
  ⟨[18,15,12],0x7,0x10,58⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,15,13],0x7,0x800000000000000000010,59⟩,
  ⟨[18,15,14],0x6,0x10,60⟩,
  ⟨[18,15,15],0x6,0x10,61⟩,
  ⟨[18,16,6],0x10620a,0x22200c0180122000c0080100000000000000000000000000000000000000000000000000000000148010600ae0040,62⟩,
  ⟨[18,16,7],0x8,0x10,63⟩,
  ⟨[18,16,8],0x8,0x10,64⟩,
  ⟨[18,16,9],0x7,0x10,65⟩,
  ⟨[18,16,10],0x7,0x10,66⟩,
  ⟨[18,16,11],0x7,0x10,67⟩,
  ⟨[18,16,12],0x7,0x10,68⟩,
  ⟨[18,16,13],0x6,0x10,69⟩,
  ⟨[18,16,14],0x6,0x10,70⟩,
  ⟨[18,16,15],0x6,0x1000000000000000010,71⟩,
  ⟨[18,16,16],0x6,0x1000000000000000010,72⟩,
  ⟨[18,17,6],0x8,0x10,73⟩,
  ⟨[18,17,7],0x8,0x10,74⟩]
def gateData30 : Array RowGate := #[
  ⟨[18,17,8],0x7,0x10,75⟩,
  ⟨[18,17,9],0x7,0x10,76⟩,
  ⟨[18,17,10],0x7,0x10,77⟩,
  ⟨[18,17,11],0x7,0x10,78⟩,
  ⟨[18,17,12],0x6,0x10,79⟩,
  ⟨[18,17,13],0x6,0x10,80⟩,
  ⟨[18,17,14],0x6,0x10,81⟩,
  ⟨[18,17,15],0x6,0x1000000000000000010,82⟩,
  ⟨[18,17,16],0x5,0x10,83⟩,
  ⟨[18,17,17],0x5,0x2000000000000010,84⟩,
  ⟨[18,18,6],0x8,0x10,85⟩,
  ⟨[18,18,7],0x7,0x10,86⟩,
  ⟨[18,18,8],0x7,0x10,87⟩,
  ⟨[18,18,9],0x7,0x10,88⟩,
  ⟨[18,18,10],0x7,0x10,89⟩,
  ⟨[18,18,11],0x6,0x10,90⟩]
def gateData31 : Array RowGate := #[
  ⟨[18,18,12],0x6,0x10,91⟩,
  ⟨[18,18,13],0x6,0x10,92⟩,
  ⟨[18,18,14],0x6,0x1000000000000000010,93⟩,
  ⟨[18,18,15],0x5,0x10,94⟩,
  ⟨[18,18,16],0x5,0x2000000000000010,95⟩,
  ⟨[18,18,17],0x5,0x2000000000000010,96⟩,
  ⟨[18,18,18],0x5,0x2004000000000010,97⟩,
  ⟨[19,10,10],0x9,0x10,30⟩,
  ⟨[19,11,9],0x9,0x10,31⟩,
  ⟨[19,11,10],0x8,0x10,32⟩,
  ⟨[19,11,11],0x8,0x10,33⟩,
  ⟨[19,12,8],0x9,0x10,34⟩,
  ⟨[19,12,9],0x8,0x10,35⟩,
  ⟨[19,12,10],0x8,0x10,36⟩,
  ⟨[19,12,11],0x8,0x10,37⟩,
  ⟨[19,12,12],0x7,0x10,38⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,13,8],0x8,0x10,39⟩,
  ⟨[19,13,9],0x8,0x10,40⟩,
  ⟨[19,13,10],0x8,0x10,41⟩,
  ⟨[19,13,11],0x7,0x10,42⟩,
  ⟨[19,13,12],0x7,0x10,43⟩,
  ⟨[19,13,13],0x7,0x10,44⟩,
  ⟨[19,14,7],0x8,0x10,45⟩,
  ⟨[19,14,8],0x8,0x10,46⟩,
  ⟨[19,14,9],0x8,0x10,47⟩,
  ⟨[19,14,10],0x7,0x10,48⟩,
  ⟨[19,14,11],0x7,0x10,49⟩,
  ⟨[19,14,12],0x7,0x10,50⟩,
  ⟨[19,14,13],0x7,0x10,51⟩,
  ⟨[19,14,14],0x6,0x10,52⟩,
  ⟨[19,15,7],0x8,0x10,53⟩,
  ⟨[19,15,8],0x8,0x10,54⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,15,9],0x7,0x10,55⟩,
  ⟨[19,15,10],0x7,0x10,56⟩,
  ⟨[19,15,11],0x7,0x10,57⟩,
  ⟨[19,15,12],0x7,0x10,58⟩,
  ⟨[19,15,13],0x6,0x10,59⟩,
  ⟨[19,15,14],0x6,0x10,60⟩,
  ⟨[19,15,15],0x6,0x1000000000000000010,61⟩,
  ⟨[19,16,6],0x8,0x10,62⟩,
  ⟨[19,16,7],0x8,0x10,63⟩,
  ⟨[19,16,8],0x7,0x10,64⟩,
  ⟨[19,16,9],0x7,0x10,65⟩,
  ⟨[19,16,10],0x7,0x10,66⟩,
  ⟨[19,16,11],0x7,0x10,67⟩,
  ⟨[19,16,12],0x6,0x10,68⟩,
  ⟨[19,16,13],0x6,0x10,69⟩,
  ⟨[19,16,14],0x6,0x1000000000000000010,70⟩]
def gateData34 : Array RowGate := #[
  ⟨[19,16,15],0x6,0x1000000000000000010,71⟩,
  ⟨[19,16,16],0x5,0x10,72⟩,
  ⟨[19,17,6],0x8,0x10,73⟩,
  ⟨[19,17,7],0x7,0x10,74⟩,
  ⟨[19,17,8],0x7,0x10,75⟩,
  ⟨[19,17,9],0x7,0x10,76⟩,
  ⟨[19,17,10],0x7,0x10,77⟩,
  ⟨[19,17,11],0x6,0x10,78⟩,
  ⟨[19,17,12],0x6,0x10,79⟩,
  ⟨[19,17,13],0x6,0x1000000000000000010,80⟩,
  ⟨[19,17,14],0x6,0x10,81⟩,
  ⟨[19,17,15],0x5,0x10,82⟩,
  ⟨[19,17,16],0x5,0x10,83⟩,
  ⟨[19,17,17],0x5,0x2000000000000010,84⟩,
  ⟨[19,18,6],0x7,0x10,85⟩,
  ⟨[19,18,7],0x7,0x10,86⟩]
def gateData35 : Array RowGate := #[
  ⟨[19,18,8],0x7,0x10,87⟩,
  ⟨[19,18,9],0x7,0x10,88⟩,
  ⟨[19,18,10],0x6,0x10,89⟩,
  ⟨[19,18,11],0x6,0x10,90⟩,
  ⟨[19,18,12],0x6,0x10,91⟩,
  ⟨[19,18,13],0x6,0x10,92⟩,
  ⟨[19,18,14],0x5,0x10,93⟩,
  ⟨[19,18,15],0x5,0x10,94⟩,
  ⟨[19,18,16],0x5,0x2000000000000010,95⟩,
  ⟨[19,18,17],0x5,0x2000000000000010,96⟩,
  ⟨[19,18,18],0x5,0x2004000000000010,97⟩,
  ⟨[19,19,5],0x7,0x10,98⟩,
  ⟨[19,19,6],0x7,0x10,99⟩,
  ⟨[19,19,7],0x7,0x10,100⟩,
  ⟨[19,19,8],0x7,0x10,101⟩,
  ⟨[19,19,9],0x6,0x10,102⟩]
def gateData36 : Array RowGate := #[
  ⟨[19,19,10],0x6,0x10,103⟩,
  ⟨[19,19,11],0x6,0x10,104⟩,
  ⟨[19,19,12],0x6,0x10,105⟩,
  ⟨[19,19,13],0x5,0x10,106⟩,
  ⟨[19,19,14],0x5,0x10,107⟩,
  ⟨[19,19,15],0x5,0x2000000000000010,108⟩,
  ⟨[19,19,16],0x5,0x2000000000000010,109⟩,
  ⟨[19,19,17],0x5,0x2004000000000010,110⟩,
  ⟨[19,19,18],0x4,0x4000000000010,111⟩,
  ⟨[20,10,10],0x8,0x10,30⟩,
  ⟨[20,11,9],0x8,0x10,31⟩,
  ⟨[20,11,10],0x8,0x10,32⟩,
  ⟨[20,11,11],0x8,0x10,33⟩,
  ⟨[20,12,8],0x8,0x10,34⟩,
  ⟨[20,12,9],0x8,0x10,35⟩,
  ⟨[20,12,10],0x8,0x10,36⟩]
def gateData37 : Array RowGate := #[
  ⟨[20,12,11],0x7,0x10,37⟩,
  ⟨[20,12,12],0x7,0x10,38⟩,
  ⟨[20,13,8],0x8,0x10,39⟩,
  ⟨[20,13,9],0x8,0x10,40⟩,
  ⟨[20,13,10],0x7,0x10,41⟩,
  ⟨[20,13,11],0x7,0x10,42⟩,
  ⟨[20,13,12],0x7,0x10,43⟩,
  ⟨[20,13,13],0x7,0x10,44⟩,
  ⟨[20,14,7],0x8,0x10,45⟩,
  ⟨[20,14,8],0x8,0x10,46⟩,
  ⟨[20,14,9],0x7,0x10,47⟩,
  ⟨[20,14,10],0x7,0x10,48⟩,
  ⟨[20,14,11],0x7,0x10,49⟩,
  ⟨[20,14,12],0x7,0x10,50⟩,
  ⟨[20,14,13],0x6,0x10,51⟩,
  ⟨[20,14,14],0x6,0x10,52⟩]
def gateData38 : Array RowGate := #[
  ⟨[20,15,7],0x8,0x10,53⟩,
  ⟨[20,15,8],0x7,0x10,54⟩,
  ⟨[20,15,9],0x7,0x10,55⟩,
  ⟨[20,15,10],0x7,0x10,56⟩,
  ⟨[20,15,11],0x7,0x10,57⟩,
  ⟨[20,15,12],0x6,0x10,58⟩,
  ⟨[20,15,13],0x6,0x10,59⟩,
  ⟨[20,15,14],0x6,0x10,60⟩,
  ⟨[20,15,15],0x6,0x1000000000000000010,61⟩,
  ⟨[20,16,6],0x8,0x10,62⟩,
  ⟨[20,16,7],0x7,0x10,63⟩,
  ⟨[20,16,8],0x7,0x10,64⟩,
  ⟨[20,16,9],0x7,0x10,65⟩,
  ⟨[20,16,10],0x7,0x10,66⟩,
  ⟨[20,16,11],0x6,0x10,67⟩,
  ⟨[20,16,12],0x6,0x10,68⟩]
def gateData39 : Array RowGate := #[
  ⟨[20,16,13],0x6,0x10,69⟩,
  ⟨[20,16,14],0x6,0x1000000000000000010,70⟩,
  ⟨[20,16,15],0x5,0x10,71⟩,
  ⟨[20,16,16],0x5,0x2000000000000010,72⟩,
  ⟨[20,17,6],0x7,0x10,73⟩,
  ⟨[20,17,7],0x7,0x10,74⟩,
  ⟨[20,17,8],0x7,0x10,75⟩,
  ⟨[20,17,9],0x7,0x10,76⟩,
  ⟨[20,17,10],0x6,0x10,77⟩,
  ⟨[20,17,11],0x6,0x10,78⟩,
  ⟨[20,17,12],0x6,0x10,79⟩,
  ⟨[20,17,13],0x6,0x1000000000000000010,80⟩,
  ⟨[20,17,14],0x5,0x10,81⟩,
  ⟨[20,17,15],0x5,0x2000000000000010,82⟩,
  ⟨[20,17,16],0x5,0x10,83⟩,
  ⟨[20,17,17],0x5,0x2000000000000010,84⟩]
def gateData40 : Array RowGate := #[
  ⟨[20,18,6],0x7,0x10,85⟩,
  ⟨[20,18,7],0x7,0x10,86⟩,
  ⟨[20,18,8],0x7,0x10,87⟩,
  ⟨[20,18,9],0x6,0x10,88⟩,
  ⟨[20,18,10],0x6,0x10,89⟩,
  ⟨[20,18,11],0x6,0x10,90⟩,
  ⟨[20,18,12],0x6,0x10,91⟩,
  ⟨[20,18,13],0x5,0x10,92⟩,
  ⟨[20,18,14],0x5,0x2000000000000010,93⟩,
  ⟨[20,18,15],0x5,0x10,94⟩,
  ⟨[20,18,16],0x5,0x2000000000000010,95⟩,
  ⟨[20,19,5],0x7,0x10,98⟩,
  ⟨[20,19,6],0x7,0x10,99⟩,
  ⟨[20,19,7],0x7,0x10,100⟩,
  ⟨[20,19,8],0x6,0x10,101⟩,
  ⟨[20,19,9],0x6,0x10,102⟩]
def gateData41 : Array RowGate := #[
  ⟨[20,19,10],0x6,0x10,103⟩,
  ⟨[20,19,11],0x6,0x10,104⟩,
  ⟨[20,19,12],0x5,0x10,105⟩,
  ⟨[20,19,13],0x5,0x10,106⟩,
  ⟨[20,19,14],0x5,0x10,107⟩,
  ⟨[20,19,15],0x5,0x2000000000000010,108⟩,
  ⟨[20,20,5],0x7,0x10,113⟩,
  ⟨[20,20,6],0x7,0x10,114⟩,
  ⟨[20,20,7],0x6,0x10,115⟩,
  ⟨[20,20,8],0x6,0x10,116⟩,
  ⟨[20,20,9],0x6,0x10,117⟩,
  ⟨[20,20,10],0x6,0x10,118⟩,
  ⟨[20,20,11],0x5,0x10,119⟩,
  ⟨[20,20,12],0x5,0x10,120⟩,
  ⟨[20,20,13],0x5,0x10,121⟩,
  ⟨[20,20,14],0x5,0x10,122⟩]
def gateData42 : Array RowGate := #[
  ⟨[21,10,10],0x8,0x10,30⟩,
  ⟨[21,11,9],0x8,0x10,31⟩,
  ⟨[21,11,10],0x8,0x10,32⟩,
  ⟨[21,11,11],0x7,0x10,33⟩,
  ⟨[21,12,8],0x8,0x10,34⟩,
  ⟨[21,12,9],0x8,0x10,35⟩,
  ⟨[21,12,10],0x7,0x10,36⟩,
  ⟨[21,12,11],0x7,0x10,37⟩,
  ⟨[21,12,12],0x7,0x10,38⟩,
  ⟨[21,13,8],0x8,0x10,39⟩,
  ⟨[21,13,9],0x7,0x10,40⟩,
  ⟨[21,13,10],0x7,0x10,41⟩,
  ⟨[21,13,11],0x7,0x10,42⟩,
  ⟨[21,13,12],0x7,0x10,43⟩,
  ⟨[21,13,13],0x6,0x10,44⟩,
  ⟨[21,14,7],0x8,0x10,45⟩]
def gateData43 : Array RowGate := #[
  ⟨[21,14,8],0x7,0x10,46⟩,
  ⟨[21,14,9],0x7,0x10,47⟩,
  ⟨[21,14,10],0x7,0x10,48⟩,
  ⟨[21,14,11],0x7,0x10,49⟩,
  ⟨[21,14,12],0x6,0x10,50⟩,
  ⟨[21,14,13],0x6,0x10,51⟩,
  ⟨[21,14,14],0x6,0x10,52⟩,
  ⟨[21,15,7],0x7,0x10,53⟩,
  ⟨[21,15,8],0x7,0x10,54⟩,
  ⟨[21,15,9],0x7,0x10,55⟩,
  ⟨[21,15,10],0x7,0x10,56⟩,
  ⟨[21,15,11],0x6,0x10,57⟩,
  ⟨[21,15,12],0x6,0x10,58⟩,
  ⟨[21,15,13],0x6,0x10,59⟩,
  ⟨[21,15,14],0x6,0x10,60⟩,
  ⟨[21,15,15],0x5,0x10,61⟩]
def gateData44 : Array RowGate := #[
  ⟨[21,16,6],0x7,0x10,62⟩,
  ⟨[21,16,7],0x7,0x10,63⟩,
  ⟨[21,16,8],0x7,0x10,64⟩,
  ⟨[21,16,9],0x7,0x10,65⟩,
  ⟨[21,16,10],0x6,0x10,66⟩,
  ⟨[21,16,11],0x6,0x10,67⟩,
  ⟨[21,16,12],0x6,0x10,68⟩,
  ⟨[21,16,13],0x6,0x10,69⟩,
  ⟨[21,16,14],0x5,0x10,70⟩,
  ⟨[21,16,15],0x5,0x10,71⟩,
  ⟨[21,17,6],0x7,0x10,73⟩,
  ⟨[21,17,7],0x7,0x10,74⟩,
  ⟨[21,17,8],0x7,0x10,75⟩,
  ⟨[21,17,9],0x6,0x10,76⟩,
  ⟨[21,17,10],0x6,0x10,77⟩,
  ⟨[21,17,11],0x6,0x10,78⟩]
def gateData45 : Array RowGate := #[
  ⟨[21,17,12],0x6,0x10,79⟩,
  ⟨[21,17,13],0x5,0x10,80⟩,
  ⟨[21,17,14],0x5,0x10,81⟩,
  ⟨[21,18,6],0x7,0x10,85⟩,
  ⟨[21,18,7],0x7,0x10,86⟩,
  ⟨[21,18,8],0x6,0x10,87⟩,
  ⟨[21,18,9],0x6,0x10,88⟩,
  ⟨[21,18,10],0x6,0x10,89⟩,
  ⟨[21,18,11],0x6,0x10,90⟩,
  ⟨[21,18,12],0x5,0x10,91⟩,
  ⟨[21,18,13],0x5,0x10,92⟩,
  ⟨[21,19,5],0x7,0x10,98⟩,
  ⟨[21,19,6],0x7,0x10,99⟩,
  ⟨[21,19,7],0x6,0x10,100⟩,
  ⟨[21,19,8],0x6,0x10,101⟩,
  ⟨[21,19,9],0x6,0x10,102⟩]
def gateData46 : Array RowGate := #[
  ⟨[21,19,10],0x6,0x10,103⟩,
  ⟨[21,19,11],0x5,0x10,104⟩,
  ⟨[21,19,12],0x5,0x10,105⟩,
  ⟨[21,20,5],0x7,0x10,113⟩,
  ⟨[21,20,6],0x6,0x10,114⟩,
  ⟨[21,20,7],0x6,0x10,115⟩,
  ⟨[21,20,8],0x6,0x10,116⟩,
  ⟨[21,20,9],0x6,0x10,117⟩,
  ⟨[21,20,10],0x5,0x10,118⟩,
  ⟨[21,20,11],0x5,0x10,119⟩,
  ⟨[21,21,5],0x6,0x10,129⟩,
  ⟨[21,21,6],0x6,0x10,130⟩,
  ⟨[21,21,7],0x6,0x10,131⟩,
  ⟨[21,21,8],0x6,0x10,132⟩,
  ⟨[21,21,9],0x5,0x10,133⟩,
  ⟨[21,21,10],0x5,0x10,134⟩]
def gateData47 : Array RowGate := #[
  ⟨[22,10,10],0x8,0x10,30⟩,
  ⟨[22,11,9],0x8,0x10,31⟩,
  ⟨[22,11,10],0x7,0x10,32⟩,
  ⟨[22,11,11],0x7,0x10,33⟩,
  ⟨[22,12,8],0x8,0x10,34⟩,
  ⟨[22,12,9],0x7,0x10,35⟩,
  ⟨[22,12,10],0x7,0x10,36⟩,
  ⟨[22,12,11],0x7,0x10,37⟩,
  ⟨[22,12,12],0x7,0x10,38⟩,
  ⟨[22,13,8],0x7,0x10,39⟩,
  ⟨[22,13,9],0x7,0x10,40⟩,
  ⟨[22,13,10],0x7,0x10,41⟩,
  ⟨[22,13,11],0x7,0x10,42⟩,
  ⟨[22,13,12],0x6,0x10,43⟩,
  ⟨[22,13,13],0x6,0x10,44⟩,
  ⟨[22,14,7],0x7,0x10,45⟩]
def gateData48 : Array RowGate := #[
  ⟨[22,14,8],0x7,0x10,46⟩,
  ⟨[22,14,9],0x7,0x10,47⟩,
  ⟨[22,14,10],0x7,0x10,48⟩,
  ⟨[22,14,11],0x6,0x10,49⟩,
  ⟨[22,14,12],0x6,0x10,50⟩,
  ⟨[22,14,13],0x6,0x10,51⟩,
  ⟨[22,14,14],0x6,0x1000000000000000010,52⟩,
  ⟨[22,15,7],0x7,0x10,53⟩,
  ⟨[22,15,8],0x7,0x10,54⟩,
  ⟨[22,15,9],0x7,0x10,55⟩,
  ⟨[22,15,10],0x6,0x10,56⟩,
  ⟨[22,15,11],0x6,0x10,57⟩,
  ⟨[22,15,12],0x6,0x10,58⟩,
  ⟨[22,15,13],0x6,0x10,59⟩,
  ⟨[22,16,6],0x7,0x10,62⟩,
  ⟨[22,16,7],0x7,0x10,63⟩]
def gateData49 : Array RowGate := #[
  ⟨[22,16,8],0x7,0x10,64⟩,
  ⟨[22,16,9],0x6,0x10,65⟩,
  ⟨[22,16,10],0x6,0x10,66⟩,
  ⟨[22,16,11],0x6,0x10,67⟩,
  ⟨[22,16,12],0x6,0x10,68⟩,
  ⟨[22,17,6],0x7,0x10,73⟩,
  ⟨[22,17,7],0x7,0x10,74⟩,
  ⟨[22,17,8],0x6,0x10,75⟩,
  ⟨[22,17,9],0x6,0x10,76⟩,
  ⟨[22,17,10],0x6,0x10,77⟩,
  ⟨[22,17,11],0x6,0x10,78⟩,
  ⟨[22,18,6],0x7,0x10,85⟩,
  ⟨[22,18,7],0x6,0x10,86⟩,
  ⟨[22,18,8],0x6,0x10,87⟩,
  ⟨[22,18,9],0x6,0x10,88⟩,
  ⟨[22,18,10],0x6,0x10,89⟩]
def gateData50 : Array RowGate := #[
  ⟨[22,19,5],0x7,0x10,98⟩,
  ⟨[22,19,6],0x6,0x10,99⟩,
  ⟨[22,19,7],0x6,0x10,100⟩,
  ⟨[22,19,8],0x6,0x10,101⟩,
  ⟨[22,19,9],0x6,0x10,102⟩,
  ⟨[22,20,5],0x6,0x10,113⟩,
  ⟨[22,20,6],0x6,0x10,114⟩,
  ⟨[22,20,7],0x6,0x10,115⟩,
  ⟨[22,20,8],0x6,0x10,116⟩,
  ⟨[22,21,5],0x6,0x10,129⟩,
  ⟨[22,21,6],0x6,0x10,130⟩,
  ⟨[22,21,7],0x6,0x10,131⟩,
  ⟨[22,22,5],0x6,0x10,146⟩,
  ⟨[22,22,6],0x6,0x10,147⟩,
  ⟨[23,10,10],0x7,0x10,30⟩,
  ⟨[23,11,9],0x7,0x10,31⟩]
def gateData51 : Array RowGate := #[
  ⟨[23,11,10],0x7,0x10,32⟩,
  ⟨[23,11,11],0x7,0x10,33⟩,
  ⟨[23,12,8],0x7,0x10,34⟩,
  ⟨[23,12,9],0x7,0x10,35⟩,
  ⟨[23,12,10],0x7,0x10,36⟩,
  ⟨[23,12,11],0x7,0x10,37⟩,
  ⟨[23,12,12],0x6,0x10,38⟩,
  ⟨[23,13,8],0x7,0x10,39⟩,
  ⟨[23,13,9],0x7,0x10,40⟩,
  ⟨[23,13,10],0x7,0x10,41⟩,
  ⟨[23,13,11],0x6,0x10,42⟩,
  ⟨[23,13,12],0x6,0x10,43⟩,
  ⟨[23,14,7],0x7,0x10,45⟩,
  ⟨[23,14,8],0x7,0x10,46⟩,
  ⟨[23,14,9],0x7,0x10,47⟩,
  ⟨[23,14,10],0x6,0x10,48⟩]
def gateData52 : Array RowGate := #[
  ⟨[23,14,11],0x6,0x10,49⟩,
  ⟨[23,15,7],0x7,0x10,53⟩,
  ⟨[23,15,8],0x7,0x10,54⟩,
  ⟨[23,15,9],0x6,0x10,55⟩,
  ⟨[23,15,10],0x6,0x10,56⟩,
  ⟨[23,16,6],0x7,0x10,62⟩,
  ⟨[23,16,7],0x7,0x10,63⟩,
  ⟨[23,16,8],0x6,0x10,64⟩,
  ⟨[23,16,9],0x6,0x10,65⟩,
  ⟨[23,17,6],0x7,0x10,73⟩,
  ⟨[23,17,7],0x6,0x10,74⟩,
  ⟨[23,17,8],0x6,0x10,75⟩,
  ⟨[23,18,6],0x6,0x10,85⟩,
  ⟨[23,18,7],0x6,0x10,86⟩,
  ⟨[23,19,5],0x6,0x10,98⟩,
  ⟨[23,19,6],0x6,0x10,99⟩]
def gateData53 : Array RowGate := #[
  ⟨[23,20,5],0x6,0x10,113⟩,
  ⟨[24,10,10],0x7,0x10,30⟩,
  ⟨[24,11,9],0x7,0x10,31⟩,
  ⟨[24,11,10],0x7,0x10,32⟩,
  ⟨[24,11,11],0x7,0x10,33⟩,
  ⟨[24,12,8],0x7,0x10,34⟩,
  ⟨[24,12,9],0x7,0x10,35⟩,
  ⟨[24,12,10],0x7,0x10,36⟩,
  ⟨[24,13,8],0x7,0x10,39⟩,
  ⟨[24,13,9],0x7,0x10,40⟩,
  ⟨[24,14,7],0x7,0x10,45⟩,
  ⟨[24,14,8],0x7,0x10,46⟩,
  ⟨[24,15,7],0x7,0x10,53⟩,
  ⟨[24,16,6],0x7,0x10,62⟩,
  ⟨[10,10,10,10],0x110624b,0xc0180300200401803002004000000160040000100000000000000008000000000000000000000000000019a016e012c00c90050,253⟩,
  ⟨[11,10,10,10],0x10c620b,0x10f0060040090e0060040080000000800801000000000000001b001000000000000000000000000001840163012100c90050,253⟩]
def gateData54 : Array RowGate := #[
  ⟨[11,11,10,10],0xc520a,0x86803002430018010020000580200200000000000000858000000000000000000000000013d010600ae0040,254⟩,
  ⟨[11,11,11,9],0xc520b,0x4280180100602c0080100002c01001000000000000004240100000000000000000000000000148011100b90040,255⟩,
  ⟨[11,11,11,10],0x851c9,0xc0180300602c0080001600800800000000000020000000000000000000000012700f000a30040,256⟩,
  ⟨[11,11,11,11],0x841c9,0x180300600c0180101600800800000000000000040000000000000000000011c00f000a30040,257⟩,
  ⟨[12,10,10,10],0xc520a,0x180300600c018010020000580100200000000000000010000000000000000000000000013d010600ae0040,253⟩,
  ⟨[12,11,10,10],0x8520a,0x3006420018030020048380b00200000000000000830000000000000000000000000013d010600ae0040,254⟩,
  ⟨[12,11,11,9],0xc51c9,0x20a00c0180300602c0080001600400000000000000000000000000000000000000012700f000a30040,255⟩,
  ⟨[12,11,11,10],0x4189,0xc0180b00002c0080000000000104000000000000000000000000d500930030,256⟩,
  ⟨[12,11,11,11],0x3189,0x8180300602c0080000000000102004000000000000000000000d500930030,257⟩,
  ⟨[12,12,10,10],0x84189,0x10100600c0180b00000400800000000000020000000000000000000000011100e500a30040,258⟩,
  ⟨[12,12,11,9],0x85209,0x20000c7f80300602c000fe00602c00800000000000020000000000000000000000013200fb00a30040,259⟩,
  ⟨[12,12,11,10],0x3189,0x180300202c00800000000000fd004000000000000000000000d500930030,260⟩,
  ⟨[12,12,11,11],0x3189,0x7e00300200c01001000000000fb004000000000000000000000d500930030,261⟩,
  ⟨[12,12,12,8],0x85209,0x1f400c7c80300602c000f800600400800000000000000000000000000000000000013200fb00a30040,262⟩,
  ⟨[12,12,12,9],0x441c9,0xf71ec00c018011ea00c00800000000000020000000000000000000000011c00f000a30040,263⟩,
  ⟨[12,12,12,10],0x3189,0x7a00300200c01001000000000f3004000000000000000000000d500930030,264⟩]
def gateData55 : Array RowGate := #[
  ⟨[12,12,12,11],0x3148,0x1e43c40180b004004000001e0008000000000000000000bf00880030,265⟩,
  ⟨[12,12,12,12],0x1107,0x602c01000000008010000000000000000a9007d0030,266⟩,
  ⟨[13,10,10,10],0x841ca,0xc018030020040000200400400000000000360000000000000000000000000012700fb00ae0040,253⟩,
  ⟨[13,11,10,10],0x84189,0x300600c0180100200800800000000000000000000000000000000000011100e500a30040,254⟩,
  ⟨[13,11,11,9],0x84189,0x300600c0580100000800800000000000000000000000000000000000011100e500a30040,255⟩,
  ⟨[13,11,11,10],0x44188,0xc0180301600405802000000000000000000000000000000000010600da00980040,256⟩,
  ⟨[13,11,11,11],0x43188,0x3b0ef00600c0580100000000000004000000000000000000000fb00da00980040,257⟩,
  ⟨[13,12,10,10],0x84188,0x1dc00c0180301600400802000000000000000000000000000000000010600da00980040,258⟩,
  ⟨[13,12,11,9],0x84188,0x1da00c0180301600405802002000000000000000000000000000000010600da00980040,259⟩,
  ⟨[13,12,11,10],0x43188,0x3b0030060040580100000000000004000000000000000000000fb00da00980040,260⟩,
  ⟨[13,12,11,11],0x3148,0x11c00c0180b00200000000004000000000000000000000bf00880030,261⟩,
  ⟨[13,12,12,8],0x84188,0x1d800c0180301600400802000000000000000000000000000000000010600da00980040,262⟩,
  ⟨[13,12,12,9],0x4189,0x23c0180300200c0080000000000002000000000000000000000000d500930030,263⟩,
  ⟨[13,12,12,10],0x3148,0x1d600c0180b00200000000004000000000000000000000bf00880030,264⟩,
  ⟨[13,12,12,11],0x3147,0x3a87480300602c00800000008000000000000000000b4007d0030,265⟩,
  ⟨[13,12,12,12],0x1107,0xe800c010000003a0010000000000000000a9007d0030,266⟩]
def gateData56 : Array RowGate := #[
  ⟨[13,13,10,10],0x4189,0x23c0180300202c0080000000000002000000000000000000000000d500930030,267⟩,
  ⟨[13,13,11,9],0x4189,0x39c0180300200c0080000000000002004000000000000000000000d500930030,268⟩,
  ⟨[13,13,11,10],0x3148,0x11c00c0180b00200000000004000000000000000000000bf00880030,269⟩,
  ⟨[13,13,11,11],0x1107,0x602c00000000008000000000000000000a9007d0030,270⟩,
  ⟨[13,13,12,8],0x84188,0x1cc1907280300600401801000000000000000000000000000000000010600da00980040,271⟩,
  ⟨[13,13,12,9],0x3148,0x1c800c0180300200000000004000000000000000000000bf00880030,272⟩,
  ⟨[13,13,12,10],0x3147,0x38c4680300602c00000000008000000000000000000b4007d0030,273⟩,
  ⟨[13,13,12,11],0x1107,0xe800c00800000008010000000000000000a9007d0030,274⟩,
  ⟨[13,13,12,12],0x1107,0xea388058000001ac010000000000000000a9007d0030,275⟩,
  ⟨[13,13,13,8],0x3148,0x1c200c0180b00200000000000000000000000000000000bf00880030,276⟩,
  ⟨[13,13,13,9],0x3147,0x3804680300602c00000000008000000000000000000b4007d0030,277⟩,
  ⟨[13,13,13,10],0x1107,0xe800800800000008000000000000000000a9007d0030,278⟩,
  ⟨[13,13,13,11],0x1107,0xc602c01000000008010000000000000000a9007d0030,279⟩,
  ⟨[13,13,13,12],0x1107,0x600c05801000008010020000000000000a9007d0030,280⟩,
  ⟨[13,13,13,13],0x107,0x37c0180b0000080100200000000000006d0020,281⟩,
  ⟨[14,10,10,10],0x84189,0x300600c0080100000800800000000000020000000000000000000000011100e500a30040,253⟩]
def gateData57 : Array RowGate := #[
  ⟨[14,11,10,10],0x4189,0x3780180100202c00800000000000dd004000000000000000000000d500930030,254⟩,
  ⟨[14,11,11,9],0x84188,0x1b800c0180300200005801000000000000040000000000000000000010600da00980040,255⟩,
  ⟨[14,11,11,10],0x3188,0x30160046d802000000000001b4008000000000000000000ca00880030,256⟩,
  ⟨[14,11,11,11],0x3147,0x3646c00300400400000000008000000000000000000b4007d0030,257⟩,
  ⟨[14,12,10,10],0x4189,0x35c0180b00200801000000000000d6004000000000000000000000d500930030,258⟩,
  ⟨[14,12,11,9],0x4189,0x3540180b00200c01001000000000d4004000000000000000000000d500930030,259⟩,
  ⟨[14,12,11,10],0x3147,0x34c0180100400400000000008000000000000000000b4007d0030,260⟩,
  ⟨[14,12,11,11],0x1107,0x600800800000000000000000000000000a9007d0030,261⟩,
  ⟨[14,12,12,8],0x4189,0x3480180b00200c0100000000000000004000000000000000000000d500930030,262⟩,
  ⟨[14,12,12,9],0x3147,0x2300180101600400000000008000000000000000000b4007d0030,263⟩,
  ⟨[14,12,12,10],0x3147,0x22c0180301600800800000000000000000000000000b4007d0030,264⟩,
  ⟨[14,12,12,11],0x1107,0x602c01000000008000000000000000000a9007d0030,265⟩,
  ⟨[14,12,12,12],0x1107,0xae00c05801000344010000000000000000a9007d0030,266⟩,
  ⟨[14,13,10,10],0x3147,0x2300180100400400000000008000000000000000000b4007d0030,267⟩,
  ⟨[14,13,11,9],0x3147,0x3400180101600400000000008000000000000000000b4007d0030,268⟩,
  ⟨[14,13,11,10],0x1107,0x600800000000000000000000000000000a9007d0030,269⟩]
def gateData58 : Array RowGate := #[
  ⟨[14,13,11,11],0x1107,0x602c00800000008000000000000000000a9007d0030,270⟩,
  ⟨[14,13,12,8],0x3147,0x33c0180101600400000000008000000000000000000b4007d0030,271⟩,
  ⟨[14,13,12,9],0x3147,0x3380180300602c00000000000000000000000000000b4007d0030,272⟩,
  ⟨[14,13,12,10],0x3147,0x3346600300602c00800000008000000000000000000b4007d0030,273⟩,
  ⟨[14,13,12,11],0x1107,0xae00c05800000008010000000000000000a9007d0030,274⟩,
  ⟨[14,13,12,12],0x1107,0x196328018000001ac010000000000000000a9007d0030,275⟩,
  ⟨[14,13,13,8],0x3147,0x1cc0180301600800000000000000000000000000000b4007d0030,276⟩,
  ⟨[14,13,13,9],0x1107,0x602c00800000008000000000000000000a9007d0030,277⟩,
  ⟨[14,13,13,10],0x1107,0xae02c01000000008000000000000000000a9007d0030,278⟩,
  ⟨[14,13,13,11],0x1107,0xc600c05800000008010000000000000000a9007d0030,279⟩,
  ⟨[14,13,13,12],0x5,0x2000000000000010,280⟩,
  ⟨[14,13,13,13],0x5,0x2000000000000010,281⟩,
  ⟨[14,14,10,10],0x3147,0x22c0180301600800000000000000000000000000000b4007d0030,282⟩,
  ⟨[14,14,11,9],0x3147,0x1cc0180301600800000000000000000000000000000b4007d0030,283⟩,
  ⟨[14,14,11,10],0x1107,0x602c00800000008000000000000000000a9007d0030,284⟩,
  ⟨[14,14,11,11],0x1107,0xae02c01000000008000000000000000000a9007d0030,285⟩]
def gateData59 : Array RowGate := #[
  ⟨[14,14,12,8],0x3147,0x1cc0180301600800000000000000000000000000000b4007d0030,286⟩,
  ⟨[14,14,12,9],0x1107,0x602c00800000000000000000000000000a9007d0030,287⟩,
  ⟨[14,14,12,10],0x1107,0xae02c01000000008000000000000000000a9007d0030,288⟩,
  ⟨[14,14,12,11],0x1107,0xc600c05800000008010000000000000000a9007d0030,289⟩,
  ⟨[14,14,12,12],0x5,0x10,290⟩,
  ⟨[14,14,13,8],0x3147,0x2284480300602c00800000000000000000000000000b4007d0030,291⟩,
  ⟨[14,14,13,9],0x1107,0xae00c05800000008000000000000000000a9007d0030,292⟩,
  ⟨[14,14,13,10],0x1107,0xc600c008000001ac010000000000000000a9007d0030,293⟩,
  ⟨[14,14,13,11],0x1107,0x1923200180100031c010000000000000000a9007d0030,294⟩,
  ⟨[14,14,13,12],0x5,0x2000000000000010,295⟩,
  ⟨[14,14,13,13],0x5,0x2000000000000010,296⟩,
  ⟨[14,14,14,7],0x3147,0x2284480301600800800000000000000000000000000b4007d0030,297⟩,
  ⟨[14,14,14,8],0x3147,0x318628c400602c01000000008000000000000000000b4007d0030,298⟩,
  ⟨[14,14,14,9],0x1107,0xc600c05800000008000000000000000000a9007d0030,299⟩,
  ⟨[14,14,14,10],0x5,0x10,300⟩,
  ⟨[14,14,14,11],0x5,0x2000000000000010,301⟩]
def gateData60 : Array RowGate := #[
  ⟨[14,14,14,12],0x5,0x2000000000000010,302⟩,
  ⟨[14,14,14,13],0xc5,0x18600c000020040000000000570020,303⟩,
  ⟨[14,14,14,14],0x85,0x308018020040000000000570020,304⟩,
  ⟨[15,10,10,10],0x84188,0x600c0180300200401002000000000000000000000000000000000010600da00980040,253⟩,
  ⟨[15,11,10,10],0x4188,0x608030060040580100000000000004000000000000000000000ca00880030,254⟩,
  ⟨[15,11,11,9],0x4188,0x18030160040580100000000000004000000000000000000000ca00880030,255⟩,
  ⟨[15,11,11,10],0x3147,0xc0180101600000000000008000000000000000000b4007d0030,256⟩,
  ⟨[15,11,11,11],0x1107,0x600400000000008000000000000000000a9007d0030,257⟩,
  ⟨[15,12,10,10],0x3147,0xc0180100400000000000000000000000000000000b4007d0030,258⟩,
  ⟨[15,12,11,9],0x3147,0xc0180101600400000000000000000000000000000b4007d0030,259⟩,
  ⟨[15,12,11,10],0x1107,0x600400000000008000000000000000000a9007d0030,260⟩,
  ⟨[15,12,11,11],0x1107,0x600800800000008000000000000000000a9007d0030,261⟩,
  ⟨[15,12,12,8],0x3147,0xc0180101600000000000000000000000000000000b4007d0030,262⟩,
  ⟨[15,12,12,9],0x3147,0x2200180300600400000000008000000000000000000b4007d0030,263⟩,
  ⟨[15,12,12,10],0x1107,0x600800800000008000000000000000000a9007d0030,264⟩,
  ⟨[15,12,12,11],0x6,0x1000000000000000010,265⟩]
def gateData61 : Array RowGate := #[
  ⟨[15,12,12,12],0xc6,0xb002000010000000000000000620020,266⟩,
  ⟨[15,13,10,10],0x3147,0x2200180301600400000000008000000000000000000b4007d0030,267⟩,
  ⟨[15,13,11,9],0x3147,0x3000180300600400000000008000000000000000000b4007d0030,268⟩,
  ⟨[15,13,11,10],0x1107,0x600800000000008000000000000000000a9007d0030,269⟩,
  ⟨[15,13,11,11],0x6,0x1000000000000000010,270⟩,
  ⟨[15,13,12,8],0x3147,0x2fc0180300600400000000008000000000000000000b4007d0030,271⟩,
  ⟨[15,13,12,9],0x1107,0x600c00000000008000000000000000000a9007d0030,272⟩,
  ⟨[15,13,12,10],0x6,0x1000000000000000010,273⟩,
  ⟨[15,13,12,11],0x5,0x10,274⟩,
  ⟨[15,13,12,12],0x5,0x2000000000000010,275⟩,
  ⟨[15,13,13,8],0x3147,0x1c83880300600800000000008000000000000000000b4007d0030,276⟩,
  ⟨[15,13,13,9],0x6,0x1000000000000000010,277⟩,
  ⟨[15,13,13,10],0x5,0x10,278⟩,
  ⟨[15,13,13,11],0x5,0x2000000000000010,279⟩,
  ⟨[15,13,13,12],0x5,0x2000000000000010,280⟩,
  ⟨[15,13,13,13],0x5,0x2000000000000010,281⟩]
def gateData62 : Array RowGate := #[
  ⟨[15,14,10,10],0x1107,0x600800000000008000000000000000000a9007d0030,282⟩,
  ⟨[15,14,11,9],0x3147,0x1c83880300600800000000008000000000000000000b4007d0030,283⟩,
  ⟨[15,14,11,10],0x6,0x1000000000000000010,284⟩,
  ⟨[15,14,11,11],0x5,0x10,285⟩,
  ⟨[15,14,12,8],0x3147,0x1c83880300600800000000008000000000000000000b4007d0030,286⟩,
  ⟨[15,14,12,9],0x6,0x10,287⟩,
  ⟨[15,14,12,10],0x5,0x10,288⟩,
  ⟨[15,14,12,11],0x5,0x10,289⟩,
  ⟨[15,14,12,12],0x5,0x10,290⟩,
  ⟨[15,14,13,8],0x6,0x10,291⟩,
  ⟨[15,14,13,9],0x5,0x10,292⟩,
  ⟨[15,14,13,10],0x5,0x2000000000000010,293⟩,
  ⟨[15,14,13,11],0x5,0x10,294⟩,
  ⟨[15,14,13,12],0x5,0x2000000000000010,295⟩,
  ⟨[15,14,13,13],0x5,0x2000000000000010,296⟩,
  ⟨[15,14,14,7],0x6,0x10,297⟩]
def gateData63 : Array RowGate := #[
  ⟨[15,14,14,8],0x5,0x10,298⟩,
  ⟨[15,14,14,9],0x5,0x10,299⟩,
  ⟨[15,14,14,10],0x5,0x10,300⟩,
  ⟨[15,14,14,11],0x5,0x2000000000000010,301⟩,
  ⟨[15,14,14,12],0x5,0x2000000000000010,302⟩,
  ⟨[15,14,14,13],0x4,0x4000000000010,303⟩,
  ⟨[15,14,14,14],0x4,0x4000000000010,304⟩,
  ⟨[15,15,10,10],0x6,0x10,305⟩,
  ⟨[15,15,11,9],0x6,0x10,306⟩,
  ⟨[15,15,11,10],0x5,0x10,307⟩,
  ⟨[15,15,11,11],0x5,0x10,308⟩,
  ⟨[15,15,12,8],0x6,0x10,309⟩,
  ⟨[15,15,12,9],0x5,0x10,310⟩,
  ⟨[15,15,12,10],0x5,0x10,311⟩,
  ⟨[15,15,12,11],0x5,0x10,312⟩,
  ⟨[15,15,12,12],0x5,0x2000000000000010,313⟩]
def gateData64 : Array RowGate := #[
  ⟨[15,15,13,8],0x5,0x10,314⟩,
  ⟨[15,15,13,9],0x5,0x10,315⟩,
  ⟨[15,15,13,10],0x5,0x10,316⟩,
  ⟨[15,15,13,11],0xc6,0x6a006004010000000000000000620020,317⟩,
  ⟨[15,15,13,12],0x5,0x2000000000000010,318⟩,
  ⟨[15,15,13,13],0x4,0x4000000000010,319⟩,
  ⟨[15,15,14,7],0x5,0x10,320⟩,
  ⟨[15,15,14,8],0x5,0x10,321⟩,
  ⟨[15,15,14,9],0x5,0x10,322⟩,
  ⟨[15,15,14,10],0x5,0x2000000000000010,323⟩,
  ⟨[15,15,14,11],0x5,0x2000000000000010,324⟩,
  ⟨[15,15,14,12],0x4,0x10,325⟩,
  ⟨[15,15,14,13],0x4,0x4000000000010,326⟩,
  ⟨[15,15,14,14],0x4,0x4000000000010,327⟩,
  ⟨[15,15,15,7],0x5,0x10,328⟩,
  ⟨[15,15,15,8],0x5,0x10,329⟩]
def gateData65 : Array RowGate := #[
  ⟨[15,15,15,9],0x5,0x10,330⟩,
  ⟨[15,15,15,10],0x5,0x2000000000000010,331⟩,
  ⟨[15,15,15,11],0x4,0x10,332⟩,
  ⟨[15,15,15,12],0x4,0x4000000000010,333⟩,
  ⟨[15,15,15,13],0x4,0x4000000000010,334⟩,
  ⟨[15,15,15,14],0x4,0x4008000000010,335⟩,
  ⟨[15,15,15,15],0x4,0x4008000000010,336⟩,
  ⟨[16,10,10,10],0x4188,0x5f0030020040100200000000000000000000000000000000000ca00880030,253⟩,
  ⟨[16,11,10,10],0x6,0x10,254⟩,
  ⟨[16,11,11,9],0x6,0x10,255⟩,
  ⟨[16,11,11,10],0x6,0x10,256⟩,
  ⟨[16,11,11,11],0x6,0x10,257⟩,
  ⟨[16,12,10,10],0x6,0x10,258⟩,
  ⟨[16,12,11,9],0x6,0x10,259⟩,
  ⟨[16,12,11,10],0x6,0x10,260⟩,
  ⟨[16,12,11,11],0x6,0x10,261⟩]
def gateData66 : Array RowGate := #[
  ⟨[16,12,12,8],0x6,0x10,262⟩,
  ⟨[16,12,12,9],0x6,0x10,263⟩,
  ⟨[16,12,12,10],0x6,0x10,264⟩,
  ⟨[16,12,12,11],0x5,0x10,265⟩,
  ⟨[16,12,12,12],0xc6,0xb0020005e8000000000000000620020,266⟩,
  ⟨[16,13,10,10],0x6,0x10,267⟩,
  ⟨[16,13,11,9],0x6,0x10,268⟩,
  ⟨[16,13,11,10],0x6,0x10,269⟩,
  ⟨[16,13,11,11],0x5,0x10,270⟩,
  ⟨[16,13,12,8],0x6,0x10,271⟩,
  ⟨[16,13,12,9],0x6,0x10,272⟩,
  ⟨[16,13,12,10],0x5,0x10,273⟩,
  ⟨[16,13,12,11],0x5,0x10,274⟩,
  ⟨[16,13,12,12],0x5,0x2000000000000010,275⟩,
  ⟨[16,13,13,8],0x6,0x10,276⟩,
  ⟨[16,13,13,9],0x5,0x10,277⟩]
def gateData67 : Array RowGate := #[
  ⟨[16,13,13,10],0x5,0x10,278⟩,
  ⟨[16,13,13,11],0x5,0x2000000000000010,279⟩,
  ⟨[16,13,13,12],0x5,0x2000000000000010,280⟩,
  ⟨[16,13,13,13],0x5,0x2004000000000010,281⟩,
  ⟨[16,14,10,10],0x6,0x10,282⟩,
  ⟨[16,14,11,9],0x6,0x10,283⟩,
  ⟨[16,14,11,10],0x5,0x10,284⟩,
  ⟨[16,14,11,11],0x5,0x10,285⟩,
  ⟨[16,14,12,8],0x6,0x10,286⟩,
  ⟨[16,14,12,9],0x5,0x10,287⟩,
  ⟨[16,14,12,10],0x5,0x10,288⟩,
  ⟨[16,14,12,11],0x5,0x10,289⟩,
  ⟨[16,14,12,12],0x5,0x2000000000000010,290⟩,
  ⟨[16,14,13,8],0x5,0x10,291⟩,
  ⟨[16,14,13,9],0x5,0x10,292⟩,
  ⟨[16,14,13,10],0x5,0x2000000000000010,293⟩]
def gateData68 : Array RowGate := #[
  ⟨[16,14,13,11],0x5,0x2000000000000010,294⟩,
  ⟨[16,14,13,12],0x5,0x2004000000000010,295⟩,
  ⟨[16,14,13,13],0x4,0x10,296⟩,
  ⟨[16,14,14,7],0x5,0x10,297⟩,
  ⟨[16,14,14,8],0x5,0x10,298⟩,
  ⟨[16,14,14,9],0x5,0x10,299⟩,
  ⟨[16,14,14,10],0x5,0x2000000000000010,300⟩,
  ⟨[16,14,14,11],0x5,0x2000000000000010,301⟩,
  ⟨[16,14,14,12],0x4,0x10,302⟩,
  ⟨[16,14,14,13],0x4,0x4000000000010,303⟩,
  ⟨[16,14,14,14],0x4,0x4000000000010,304⟩,
  ⟨[16,15,10,10],0x5,0x10,305⟩,
  ⟨[16,15,11,9],0x5,0x10,306⟩,
  ⟨[16,15,11,10],0x5,0x10,307⟩,
  ⟨[16,15,11,11],0x5,0x10,308⟩,
  ⟨[16,15,12,8],0x5,0x10,309⟩]
def gateData69 : Array RowGate := #[
  ⟨[16,15,12,9],0x5,0x10,310⟩,
  ⟨[16,15,12,10],0x5,0x10,311⟩,
  ⟨[16,15,12,11],0x5,0x2000000000000010,312⟩,
  ⟨[16,15,12,12],0x5,0x2000000000000010,313⟩,
  ⟨[16,15,13,8],0x5,0x10,314⟩,
  ⟨[16,15,13,9],0x5,0x10,315⟩,
  ⟨[16,15,13,10],0x5,0x2000000000000010,316⟩,
  ⟨[16,15,13,11],0xc5,0x17800c008000000000000000570020,317⟩,
  ⟨[16,15,13,12],0x4,0x10,318⟩,
  ⟨[16,15,13,13],0x4,0x4000000000010,319⟩,
  ⟨[16,15,14,7],0x5,0x10,320⟩,
  ⟨[16,15,14,8],0x5,0x10,321⟩,
  ⟨[16,15,14,9],0x5,0x10,322⟩,
  ⟨[16,15,14,10],0x5,0x2000000000000010,323⟩,
  ⟨[16,15,14,11],0x4,0x10,324⟩,
  ⟨[16,15,14,12],0x4,0x10,325⟩]
def gateData70 : Array RowGate := #[
  ⟨[16,15,14,13],0x4,0x4000000000010,326⟩,
  ⟨[16,15,14,14],0x4,0x4000000000010,327⟩,
  ⟨[16,15,15,7],0x5,0x10,328⟩,
  ⟨[16,15,15,8],0x5,0x10,329⟩,
  ⟨[16,15,15,9],0x5,0x10,330⟩,
  ⟨[16,15,15,10],0x4,0x10,331⟩,
  ⟨[16,15,15,11],0x4,0x10,332⟩,
  ⟨[16,15,15,12],0x4,0x4000000000010,333⟩,
  ⟨[16,15,15,13],0x4,0x4000000000010,334⟩,
  ⟨[16,15,15,14],0x4,0x4008000000010,335⟩,
  ⟨[16,15,15,15],0x3,0x8000000010,336⟩,
  ⟨[16,16,10,10],0x5,0x10,337⟩,
  ⟨[16,16,11,9],0x5,0x10,338⟩,
  ⟨[16,16,11,10],0x5,0x2000000000000010,339⟩,
  ⟨[16,16,11,11],0x5,0x2000000000000010,340⟩,
  ⟨[16,16,12,8],0x5,0x10,341⟩]
def gateData71 : Array RowGate := #[
  ⟨[16,16,12,9],0x5,0x10,342⟩,
  ⟨[16,16,12,10],0x5,0x2000000000000010,343⟩,
  ⟨[16,16,12,11],0x5,0x10,344⟩,
  ⟨[16,16,12,12],0x4,0x10,345⟩,
  ⟨[16,16,13,8],0x5,0x10,346⟩,
  ⟨[16,16,13,9],0x5,0x2000000000000010,347⟩,
  ⟨[16,16,13,10],0x5,0x2000000000000010,348⟩,
  ⟨[16,16,13,11],0x4,0x10,349⟩,
  ⟨[16,16,13,12],0x4,0x4000000000010,350⟩,
  ⟨[16,16,13,13],0x4,0x4000000000010,351⟩,
  ⟨[16,16,14,7],0x5,0x10,352⟩,
  ⟨[16,16,14,8],0x5,0x10,353⟩,
  ⟨[16,16,14,9],0x5,0x10,354⟩,
  ⟨[16,16,14,10],0x4,0x10,355⟩,
  ⟨[16,16,14,11],0x4,0x10,356⟩,
  ⟨[16,16,14,12],0x4,0x4000000000010,357⟩]
def gateData72 : Array RowGate := #[
  ⟨[16,16,14,13],0x4,0x4000000000010,358⟩,
  ⟨[16,16,14,14],0x4,0x4008000000010,359⟩,
  ⟨[16,16,15,7],0x5,0x2000000000000010,360⟩,
  ⟨[16,16,15,8],0x5,0x10,361⟩,
  ⟨[16,16,15,9],0x4,0x10,362⟩,
  ⟨[16,16,15,10],0x4,0x10,363⟩,
  ⟨[16,16,15,11],0x4,0x4000000000010,364⟩,
  ⟨[16,16,15,12],0x4,0x4000000000010,365⟩,
  ⟨[16,16,15,13],0x4,0x4000000000010,366⟩,
  ⟨[16,16,15,14],0x3,0x8000000010,367⟩,
  ⟨[16,16,15,15],0x3,0x8000000010,368⟩,
  ⟨[16,16,16,6],0x5,0x10,369⟩,
  ⟨[16,16,16,7],0x5,0x10,370⟩,
  ⟨[16,16,16,8],0x4,0x10,371⟩,
  ⟨[16,16,16,9],0x4,0x10,372⟩,
  ⟨[16,16,16,10],0x4,0x4000000000010,373⟩]
def gateData73 : Array RowGate := #[
  ⟨[16,16,16,11],0x4,0x4000000000010,374⟩,
  ⟨[16,16,16,12],0x4,0x4008000000010,375⟩,
  ⟨[16,16,16,13],0x3,0x10,376⟩,
  ⟨[16,16,16,14],0x3,0x8000000010,377⟩,
  ⟨[17,10,10,10],0x6,0x10,253⟩,
  ⟨[17,11,10,10],0x6,0x10,254⟩,
  ⟨[17,11,11,9],0x6,0x10,255⟩,
  ⟨[17,11,11,10],0x6,0x10,256⟩,
  ⟨[17,11,11,11],0x6,0x1000000000000000010,257⟩,
  ⟨[17,12,10,10],0x6,0x10,258⟩,
  ⟨[17,12,11,9],0x6,0x10,259⟩,
  ⟨[17,12,11,10],0x6,0x1000000000000000010,260⟩,
  ⟨[17,12,11,11],0x5,0x10,261⟩,
  ⟨[17,12,12,8],0x6,0x10,262⟩,
  ⟨[17,12,12,9],0x6,0x10,263⟩,
  ⟨[17,12,12,10],0x5,0x10,264⟩]
def gateData74 : Array RowGate := #[
  ⟨[17,12,12,11],0x5,0x10,265⟩,
  ⟨[17,12,12,12],0xc6,0x30160005d8000000000000000620020,266⟩,
  ⟨[17,13,10,10],0x6,0x10,267⟩,
  ⟨[17,13,11,9],0x6,0x1000000000000000010,268⟩,
  ⟨[17,13,11,10],0x5,0x10,269⟩,
  ⟨[17,13,11,11],0x5,0x10,270⟩,
  ⟨[17,13,12,8],0x6,0x10,271⟩,
  ⟨[17,13,12,9],0x5,0x10,272⟩,
  ⟨[17,13,12,10],0x5,0x10,273⟩,
  ⟨[17,13,12,11],0x5,0x10,274⟩,
  ⟨[17,13,12,12],0x5,0x2000000000000010,275⟩,
  ⟨[17,13,13,8],0x5,0x10,276⟩,
  ⟨[17,13,13,9],0x5,0x10,277⟩,
  ⟨[17,13,13,10],0x5,0x10,278⟩,
  ⟨[17,13,13,11],0x5,0x2000000000000010,279⟩,
  ⟨[17,13,13,12],0x5,0x2000000000000010,280⟩]
def gateData75 : Array RowGate := #[
  ⟨[17,13,13,13],0x4,0x4000000000010,281⟩,
  ⟨[17,14,10,10],0x5,0x10,282⟩,
  ⟨[17,14,11,9],0x5,0x10,283⟩,
  ⟨[17,14,11,10],0x5,0x10,284⟩,
  ⟨[17,14,11,11],0x5,0x10,285⟩,
  ⟨[17,14,12,8],0x5,0x10,286⟩,
  ⟨[17,14,12,9],0x5,0x10,287⟩,
  ⟨[17,14,12,10],0x5,0x10,288⟩,
  ⟨[17,14,12,11],0x5,0x10,289⟩,
  ⟨[17,14,12,12],0x5,0x2000000000000010,290⟩,
  ⟨[17,14,13,8],0x5,0x10,291⟩,
  ⟨[17,14,13,9],0x5,0x10,292⟩,
  ⟨[17,14,13,10],0x5,0x2000000000000010,293⟩,
  ⟨[17,14,13,11],0x5,0x2000000000000010,294⟩,
  ⟨[17,14,13,12],0x4,0x4000000000010,295⟩,
  ⟨[17,14,13,13],0x4,0x4000000000010,296⟩]
def gateData76 : Array RowGate := #[
  ⟨[17,14,14,7],0x5,0x10,297⟩,
  ⟨[17,14,14,8],0x5,0x10,298⟩,
  ⟨[17,14,14,9],0x5,0x10,299⟩,
  ⟨[17,14,14,10],0x5,0x2000000000000010,300⟩,
  ⟨[17,14,14,11],0x4,0x10,301⟩,
  ⟨[17,14,14,12],0x4,0x4000000000010,302⟩,
  ⟨[17,14,14,13],0x4,0x4000000000010,303⟩,
  ⟨[17,14,14,14],0x4,0x4000000000010,304⟩,
  ⟨[17,15,10,10],0x5,0x10,305⟩,
  ⟨[17,15,11,9],0x5,0x10,306⟩,
  ⟨[17,15,11,10],0x5,0x10,307⟩,
  ⟨[17,15,11,11],0x5,0x10,308⟩,
  ⟨[17,15,12,8],0x5,0x10,309⟩,
  ⟨[17,15,12,9],0x5,0x10,310⟩,
  ⟨[17,15,12,10],0x5,0x10,311⟩,
  ⟨[17,15,12,11],0x5,0x2000000000000010,312⟩]
def gateData77 : Array RowGate := #[
  ⟨[17,15,12,12],0x4,0x10,313⟩,
  ⟨[17,15,13,8],0x5,0x10,314⟩,
  ⟨[17,15,13,9],0x5,0x10,315⟩,
  ⟨[17,15,13,10],0x5,0x2000000000000010,316⟩,
  ⟨[17,15,13,11],0xc5,0xd400c008020000000000000570020,317⟩,
  ⟨[17,15,13,12],0x4,0x4000000000010,318⟩,
  ⟨[17,15,13,13],0x4,0x4000000000010,319⟩,
  ⟨[17,15,14,7],0x5,0x10,320⟩,
  ⟨[17,15,14,8],0x5,0x10,321⟩,
  ⟨[17,15,14,9],0x5,0x10,322⟩,
  ⟨[17,15,14,10],0x4,0x10,323⟩,
  ⟨[17,15,14,11],0x4,0x4000000000010,324⟩,
  ⟨[17,15,14,12],0x4,0x10,325⟩,
  ⟨[17,15,14,13],0x4,0x4000000000010,326⟩,
  ⟨[17,15,14,14],0x4,0x4000000000010,327⟩,
  ⟨[17,15,15,7],0x5,0x10,328⟩]
def gateData78 : Array RowGate := #[
  ⟨[17,15,15,8],0x5,0x10,329⟩,
  ⟨[17,15,15,9],0x4,0x10,330⟩,
  ⟨[17,15,15,10],0x4,0x4000000000010,331⟩,
  ⟨[17,15,15,11],0x4,0x10,332⟩,
  ⟨[17,15,15,12],0x4,0x4000000000010,333⟩,
  ⟨[17,15,15,13],0x4,0x4000000000010,334⟩,
  ⟨[17,16,10,10],0x5,0x10,337⟩,
  ⟨[17,16,11,9],0x5,0x10,338⟩,
  ⟨[17,16,11,10],0x5,0x2000000000000010,339⟩,
  ⟨[17,16,11,11],0x5,0x2000000000000010,340⟩,
  ⟨[17,16,12,8],0x5,0x10,341⟩,
  ⟨[17,16,12,9],0x5,0x10,342⟩,
  ⟨[17,16,12,10],0x5,0x2000000000000010,343⟩,
  ⟨[17,16,12,11],0x4,0x10,344⟩,
  ⟨[17,16,12,12],0x4,0x4000000000010,345⟩,
  ⟨[17,16,13,8],0x5,0x10,346⟩]
def gateData79 : Array RowGate := #[
  ⟨[17,16,13,9],0x5,0x2000000000000010,347⟩,
  ⟨[17,16,13,10],0x4,0x10,348⟩,
  ⟨[17,16,13,11],0x4,0x4000000000010,349⟩,
  ⟨[17,16,13,12],0x4,0x4000000000010,350⟩,
  ⟨[17,16,13,13],0x4,0x4000000000010,351⟩,
  ⟨[17,16,14,7],0x5,0x10,352⟩,
  ⟨[17,16,14,8],0x5,0x10,353⟩,
  ⟨[17,16,14,9],0x4,0x10,354⟩,
  ⟨[17,16,14,10],0x4,0x10,355⟩,
  ⟨[17,16,14,11],0x4,0x10,356⟩,
  ⟨[17,16,14,12],0x4,0x4000000000010,357⟩,
  ⟨[17,16,14,13],0x4,0x4000000000010,358⟩,
  ⟨[17,16,15,7],0x5,0x2000000000000010,360⟩,
  ⟨[17,16,15,8],0x4,0x10,361⟩,
  ⟨[17,16,15,9],0x4,0x10,362⟩,
  ⟨[17,16,15,10],0x4,0x10,363⟩]
def gateData80 : Array RowGate := #[
  ⟨[17,16,15,11],0x4,0x4000000000010,364⟩,
  ⟨[17,16,15,12],0x4,0x4000000000010,365⟩,
  ⟨[17,16,16,6],0x5,0x10,369⟩,
  ⟨[17,16,16,7],0x4,0x10,370⟩,
  ⟨[17,16,16,8],0x4,0x10,371⟩,
  ⟨[17,16,16,9],0x4,0x10,372⟩,
  ⟨[17,16,16,10],0x4,0x4000000000010,373⟩,
  ⟨[17,16,16,11],0x4,0x4000000000010,374⟩,
  ⟨[17,17,10,10],0x5,0x10,380⟩,
  ⟨[17,17,11,9],0x5,0x10,381⟩,
  ⟨[17,17,11,10],0x5,0x2000000000000010,382⟩,
  ⟨[17,17,11,11],0x4,0x10,383⟩,
  ⟨[17,17,12,8],0x5,0x10,384⟩,
  ⟨[17,17,12,9],0x5,0x10,385⟩,
  ⟨[17,17,12,10],0x4,0x10,386⟩,
  ⟨[17,17,12,11],0x4,0x10,387⟩]
def gateData81 : Array RowGate := #[
  ⟨[17,17,12,12],0x4,0x10,388⟩,
  ⟨[17,17,13,8],0x5,0x10,389⟩,
  ⟨[17,17,13,9],0x4,0x10,390⟩,
  ⟨[17,17,13,10],0x4,0x10,391⟩,
  ⟨[17,17,13,11],0x4,0x10,392⟩,
  ⟨[17,17,13,12],0x4,0x4000000000010,393⟩,
  ⟨[17,17,13,13],0x4,0x4000000000010,394⟩,
  ⟨[17,17,14,7],0x5,0x10,395⟩,
  ⟨[17,17,14,8],0x4,0x10,396⟩,
  ⟨[17,17,14,9],0x4,0x10,397⟩,
  ⟨[17,17,14,10],0x4,0x10,398⟩,
  ⟨[17,17,14,11],0x4,0x10,399⟩,
  ⟨[17,17,14,12],0x4,0x4000000000010,400⟩,
  ⟨[17,17,15,7],0x4,0x10,403⟩,
  ⟨[17,17,15,8],0x4,0x10,404⟩,
  ⟨[17,17,15,9],0x4,0x10,405⟩]
def gateData82 : Array RowGate := #[
  ⟨[17,17,15,10],0x4,0x4000000000010,406⟩,
  ⟨[17,17,15,11],0x4,0x4000000000010,407⟩,
  ⟨[17,17,16,6],0x4,0x10,412⟩,
  ⟨[17,17,16,7],0x4,0x10,413⟩,
  ⟨[17,17,16,8],0x4,0x10,414⟩,
  ⟨[17,17,16,9],0x4,0x10,415⟩,
  ⟨[17,17,16,10],0x4,0x4000000000010,416⟩,
  ⟨[17,17,17,6],0x4,0x10,423⟩,
  ⟨[17,17,17,7],0x4,0x10,424⟩,
  ⟨[17,17,17,8],0x4,0x10,425⟩,
  ⟨[17,17,17,9],0x4,0x4000000000010,426⟩,
  ⟨[18,10,10,10],0x6,0x10,253⟩,
  ⟨[18,11,10,10],0x6,0x10,254⟩,
  ⟨[18,11,11,9],0x6,0x10,255⟩,
  ⟨[18,11,11,10],0x6,0x10,256⟩,
  ⟨[18,11,11,11],0x5,0x10,257⟩]
def gateData83 : Array RowGate := #[
  ⟨[18,12,10,10],0x6,0x10,258⟩,
  ⟨[18,12,11,9],0x6,0x10,259⟩,
  ⟨[18,12,11,10],0x5,0x10,260⟩,
  ⟨[18,12,11,11],0x5,0x10,261⟩,
  ⟨[18,12,12,8],0x6,0x10,262⟩,
  ⟨[18,12,12,9],0x5,0x10,263⟩,
  ⟨[18,12,12,10],0x5,0x10,264⟩,
  ⟨[18,12,12,11],0x5,0x10,265⟩,
  ⟨[18,12,12,12],0x5,0x10,266⟩,
  ⟨[18,13,10,10],0x5,0x10,267⟩,
  ⟨[18,13,11,9],0x5,0x10,268⟩,
  ⟨[18,13,11,10],0x5,0x10,269⟩,
  ⟨[18,13,11,11],0x5,0x2000000000000010,270⟩,
  ⟨[18,13,12,8],0x5,0x10,271⟩,
  ⟨[18,13,12,9],0x5,0x10,272⟩,
  ⟨[18,13,12,10],0x5,0x10,273⟩]
def gateData84 : Array RowGate := #[
  ⟨[18,13,12,11],0x5,0x10,274⟩,
  ⟨[18,13,12,12],0x5,0x2000000000000010,275⟩,
  ⟨[18,13,13,8],0x5,0x10,276⟩,
  ⟨[18,13,13,9],0x5,0x10,277⟩,
  ⟨[18,13,13,10],0x5,0x10,278⟩,
  ⟨[18,13,13,11],0x5,0x2000000000000010,279⟩,
  ⟨[18,13,13,12],0x4,0x10,280⟩,
  ⟨[18,13,13,13],0x4,0x4000000000010,281⟩,
  ⟨[18,14,10,10],0x5,0x10,282⟩,
  ⟨[18,14,11,9],0x5,0x10,283⟩,
  ⟨[18,14,11,10],0x5,0x2000000000000010,284⟩,
  ⟨[18,14,11,11],0x5,0x10,285⟩,
  ⟨[18,14,12,8],0x5,0x10,286⟩,
  ⟨[18,14,12,9],0x5,0x10,287⟩,
  ⟨[18,14,12,10],0x5,0x10,288⟩,
  ⟨[18,14,12,11],0x5,0x10,289⟩]
def gateData85 : Array RowGate := #[
  ⟨[18,14,12,12],0x4,0x10,290⟩,
  ⟨[18,14,13,8],0x5,0x10,291⟩,
  ⟨[18,14,13,9],0x5,0x10,292⟩,
  ⟨[18,14,13,10],0x5,0x2000000000000010,293⟩,
  ⟨[18,14,13,11],0x4,0x10,294⟩,
  ⟨[18,14,13,12],0x4,0x4000000000010,295⟩,
  ⟨[18,14,13,13],0x4,0x4000000000010,296⟩,
  ⟨[18,14,14,7],0x5,0x10,297⟩,
  ⟨[18,14,14,8],0x5,0x10,298⟩,
  ⟨[18,14,14,9],0x5,0x10,299⟩,
  ⟨[18,14,14,10],0x4,0x10,300⟩,
  ⟨[18,14,14,11],0x4,0x10,301⟩,
  ⟨[18,14,14,12],0x4,0x4000000000010,302⟩,
  ⟨[18,15,10,10],0x5,0x10,305⟩,
  ⟨[18,15,11,9],0x5,0x10,306⟩,
  ⟨[18,15,11,10],0x5,0x10,307⟩]
def gateData86 : Array RowGate := #[
  ⟨[18,15,11,11],0x5,0x10,308⟩,
  ⟨[18,15,12,8],0x5,0x10,309⟩,
  ⟨[18,15,12,9],0x5,0x10,310⟩,
  ⟨[18,15,12,10],0x5,0x10,311⟩,
  ⟨[18,15,12,11],0x4,0x10,312⟩,
  ⟨[18,15,12,12],0x4,0x10,313⟩,
  ⟨[18,15,13,8],0x5,0x10,314⟩,
  ⟨[18,15,13,9],0x5,0x10,315⟩,
  ⟨[18,15,13,10],0x4,0x10,316⟩,
  ⟨[18,15,13,11],0x4,0x10,317⟩,
  ⟨[18,15,13,12],0x4,0x4000000000010,318⟩,
  ⟨[18,15,14,7],0x5,0x10,320⟩,
  ⟨[18,15,14,8],0x5,0x10,321⟩,
  ⟨[18,15,14,9],0x4,0x10,322⟩,
  ⟨[18,15,14,10],0x4,0x10,323⟩,
  ⟨[18,15,14,11],0x4,0x4000000000010,324⟩]
def gateData87 : Array RowGate := #[
  ⟨[18,15,15,7],0x5,0x10,328⟩,
  ⟨[18,15,15,8],0x4,0x10,329⟩,
  ⟨[18,15,15,9],0x4,0x10,330⟩,
  ⟨[18,15,15,10],0x4,0x4000000000010,331⟩,
  ⟨[18,16,10,10],0x5,0x10,337⟩,
  ⟨[18,16,11,9],0x5,0x10,338⟩,
  ⟨[18,16,11,10],0x5,0x2000000000000010,339⟩,
  ⟨[18,16,11,11],0x4,0x10,340⟩,
  ⟨[18,16,12,8],0x5,0x10,341⟩,
  ⟨[18,16,12,9],0x5,0x10,342⟩,
  ⟨[18,16,12,10],0x4,0x10,343⟩,
  ⟨[18,16,12,11],0x4,0x10,344⟩,
  ⟨[18,16,12,12],0x4,0x4000000000010,345⟩,
  ⟨[18,16,13,8],0x5,0x10,346⟩,
  ⟨[18,16,13,9],0x4,0x10,347⟩,
  ⟨[18,16,13,10],0x4,0x10,348⟩]
def gateData88 : Array RowGate := #[
  ⟨[18,16,13,11],0x4,0x4000000000010,349⟩,
  ⟨[18,16,14,7],0x5,0x10,352⟩,
  ⟨[18,16,14,8],0x4,0x10,353⟩,
  ⟨[18,16,14,9],0x4,0x10,354⟩,
  ⟨[18,16,14,10],0x4,0x10,355⟩,
  ⟨[18,16,15,7],0x4,0x10,360⟩,
  ⟨[18,16,15,8],0x4,0x10,361⟩,
  ⟨[18,16,15,9],0x4,0x10,362⟩,
  ⟨[18,16,16,6],0x4,0x10,369⟩,
  ⟨[18,16,16,7],0x4,0x10,370⟩,
  ⟨[18,16,16,8],0x4,0x10,371⟩,
  ⟨[18,17,10,10],0x5,0x10,380⟩,
  ⟨[18,17,11,9],0x5,0x10,381⟩,
  ⟨[18,17,11,10],0x4,0x10,382⟩,
  ⟨[18,17,11,11],0x4,0x10,383⟩,
  ⟨[18,17,12,8],0x5,0x10,384⟩]
def gateData89 : Array RowGate := #[
  ⟨[18,17,12,9],0x4,0x10,385⟩,
  ⟨[18,17,12,10],0x4,0x10,386⟩,
  ⟨[18,17,12,11],0x4,0x10,387⟩,
  ⟨[18,17,13,8],0x4,0x10,389⟩,
  ⟨[18,17,13,9],0x4,0x10,390⟩,
  ⟨[18,17,13,10],0x4,0x10,391⟩,
  ⟨[18,17,14,7],0x4,0x10,395⟩,
  ⟨[18,17,14,8],0x4,0x10,396⟩,
  ⟨[18,17,14,9],0x4,0x10,397⟩,
  ⟨[18,17,15,7],0x4,0x10,403⟩,
  ⟨[18,17,15,8],0x4,0x10,404⟩,
  ⟨[18,17,16,6],0x4,0x10,412⟩,
  ⟨[18,17,16,7],0x4,0x10,413⟩,
  ⟨[18,17,17,6],0x4,0x10,423⟩,
  ⟨[18,18,10,10],0x4,0x10,435⟩,
  ⟨[18,18,11,9],0x4,0x10,436⟩]
def gateData90 : Array RowGate := #[
  ⟨[18,18,11,10],0x4,0x10,437⟩,
  ⟨[18,18,11,11],0x4,0x4000000000010,438⟩,
  ⟨[18,18,12,8],0x4,0x10,439⟩,
  ⟨[18,18,12,9],0x4,0x10,440⟩,
  ⟨[18,18,12,10],0x4,0x10,441⟩,
  ⟨[18,18,13,8],0x4,0x10,444⟩,
  ⟨[18,18,13,9],0x4,0x10,445⟩,
  ⟨[18,18,14,7],0x4,0x10,450⟩,
  ⟨[18,18,14,8],0x4,0x10,451⟩,
  ⟨[18,18,15,7],0x4,0x10,458⟩,
  ⟨[18,18,16,6],0x4,0x10,467⟩,
  ⟨[19,10,10,10],0x6,0x10,253⟩,
  ⟨[19,11,10,10],0x6,0x10,254⟩,
  ⟨[19,11,11,9],0x6,0x10,255⟩,
  ⟨[19,11,11,10],0x5,0x10,256⟩,
  ⟨[19,11,11,11],0x5,0x10,257⟩]
def gateData91 : Array RowGate := #[
  ⟨[19,12,10,10],0x5,0x10,258⟩,
  ⟨[19,12,11,9],0x5,0x10,259⟩,
  ⟨[19,12,11,10],0x5,0x10,260⟩,
  ⟨[19,12,11,11],0x5,0x10,261⟩,
  ⟨[19,12,12,8],0x5,0x10,262⟩,
  ⟨[19,12,12,9],0x5,0x10,263⟩,
  ⟨[19,12,12,10],0x5,0x10,264⟩,
  ⟨[19,12,12,11],0x5,0x10,265⟩,
  ⟨[19,12,12,12],0x5,0x2000000000000010,266⟩,
  ⟨[19,13,10,10],0x5,0x10,267⟩,
  ⟨[19,13,11,9],0x5,0x10,268⟩,
  ⟨[19,13,11,10],0x5,0x10,269⟩,
  ⟨[19,13,11,11],0x5,0x2000000000000010,270⟩,
  ⟨[19,13,12,8],0x5,0x10,271⟩,
  ⟨[19,13,12,9],0x5,0x10,272⟩,
  ⟨[19,13,12,10],0x5,0x10,273⟩]
def gateData92 : Array RowGate := #[
  ⟨[19,13,12,11],0x5,0x2000000000000010,274⟩,
  ⟨[19,13,12,12],0x4,0x10,275⟩,
  ⟨[19,13,13,8],0x5,0x10,276⟩,
  ⟨[19,13,13,9],0x5,0x10,277⟩,
  ⟨[19,13,13,10],0x5,0x2000000000000010,278⟩,
  ⟨[19,13,13,11],0x4,0x10,279⟩,
  ⟨[19,14,10,10],0x5,0x10,282⟩,
  ⟨[19,14,11,9],0x5,0x10,283⟩,
  ⟨[19,14,11,10],0x5,0x2000000000000010,284⟩,
  ⟨[19,14,11,11],0x5,0x2000000000000010,285⟩,
  ⟨[19,14,12,8],0x5,0x10,286⟩,
  ⟨[19,14,12,9],0x5,0x10,287⟩,
  ⟨[19,14,12,10],0x5,0x2000000000000010,288⟩,
  ⟨[19,14,12,11],0x4,0x10,289⟩,
  ⟨[19,14,13,8],0x5,0x10,291⟩,
  ⟨[19,14,13,9],0x5,0x2000000000000010,292⟩]
def gateData93 : Array RowGate := #[
  ⟨[19,14,13,10],0x4,0x10,293⟩,
  ⟨[19,14,14,7],0x5,0x10,297⟩,
  ⟨[19,14,14,8],0x5,0x10,298⟩,
  ⟨[19,14,14,9],0x4,0x10,299⟩,
  ⟨[19,15,10,10],0x5,0x10,305⟩,
  ⟨[19,15,11,9],0x5,0x10,306⟩,
  ⟨[19,15,11,10],0x5,0x2000000000000010,307⟩,
  ⟨[19,15,11,11],0x4,0x10,308⟩,
  ⟨[19,15,12,8],0x5,0x10,309⟩,
  ⟨[19,15,12,9],0x5,0x2000000000000010,310⟩,
  ⟨[19,15,12,10],0x4,0x10,311⟩,
  ⟨[19,15,13,8],0x5,0x10,314⟩,
  ⟨[19,15,13,9],0x4,0x10,315⟩,
  ⟨[19,15,14,7],0x5,0x10,320⟩,
  ⟨[19,15,14,8],0x4,0x10,321⟩,
  ⟨[19,15,15,7],0x4,0x10,328⟩]
def gateData94 : Array RowGate := #[
  ⟨[19,16,10,10],0x5,0x2000000000000010,337⟩,
  ⟨[19,16,11,9],0x5,0x10,338⟩,
  ⟨[19,16,11,10],0x4,0x10,339⟩,
  ⟨[19,16,12,8],0x5,0x10,341⟩,
  ⟨[19,16,12,9],0x4,0x10,342⟩,
  ⟨[19,16,13,8],0x4,0x10,346⟩,
  ⟨[19,16,14,7],0x4,0x10,352⟩,
  ⟨[19,17,10,10],0x4,0x10,380⟩,
  ⟨[19,17,11,9],0x4,0x10,381⟩,
  ⟨[19,17,12,8],0x4,0x10,384⟩,
  ⟨[20,10,10,10],0x6,0x10,253⟩,
  ⟨[20,11,10,10],0x5,0x10,254⟩,
  ⟨[20,11,11,9],0x5,0x10,255⟩,
  ⟨[20,11,11,10],0x5,0x10,256⟩,
  ⟨[20,11,11,11],0x5,0x10,257⟩,
  ⟨[20,12,10,10],0x5,0x10,258⟩]
def gateData95 : Array RowGate := #[
  ⟨[20,12,11,9],0x5,0x10,259⟩,
  ⟨[20,12,11,10],0x5,0x10,260⟩,
  ⟨[20,12,11,11],0x5,0x10,261⟩,
  ⟨[20,12,12,8],0x5,0x10,262⟩,
  ⟨[20,12,12,9],0x5,0x10,263⟩,
  ⟨[20,12,12,10],0x5,0x10,264⟩,
  ⟨[20,13,10,10],0x5,0x10,267⟩,
  ⟨[20,13,11,9],0x5,0x10,268⟩,
  ⟨[20,13,11,10],0x5,0x10,269⟩,
  ⟨[20,13,12,8],0x5,0x10,271⟩,
  ⟨[20,13,12,9],0x5,0x10,272⟩,
  ⟨[20,13,13,8],0x5,0x10,276⟩,
  ⟨[20,14,10,10],0x5,0x10,282⟩,
  ⟨[20,14,11,9],0x5,0x10,283⟩,
  ⟨[20,14,12,8],0x5,0x10,286⟩,
  ⟨[21,10,10,10],0x5,0x10,253⟩]
def gateData96 : Array RowGate := #[
  ⟨[21,11,10,10],0x5,0x10,254⟩,
  ⟨[21,11,11,9],0x5,0x10,255⟩,
  ⟨[10,10,10,10,10],0x1147,0x210a01401c038070040080040080100200400b4007d0030,862⟩,
  ⟨[11,10,10,10,10],0x1107,0x4211410821042158080040080100200400a9007d0030,862⟩,
  ⟨[11,11,10,10,10],0x1107,0x422e81c021042040080040080100200400a9007d0030,863⟩,
  ⟨[11,11,11,10,10],0xc6,0x38070084080100080100200400620020,864⟩,
  ⟨[11,11,11,11,9],0xc6,0x38070084080100080100200400620020,865⟩,
  ⟨[11,11,11,11,10],0xc5,0xa00e01c0100080100200400570020,866⟩,
  ⟨[11,11,11,11,11],0xc5,0xa00e01c0100080100200400570020,867⟩,
  ⟨[11,15,15,13,11],0x3,0x40020040010,1027⟩,
  ⟨[11,16,15,13,11],0x2,0x20040010,1111⟩,
  ⟨[11,17,15,13,11],0x2,0x20040010,1236⟩,
  ⟨[12,10,10,10,10],0x107,0x114108210421580800400801002004006d0020,862⟩,
  ⟨[12,11,10,10,10],0xc6,0x45042084080040080100200400620020,863⟩,
  ⟨[12,11,11,10,10],0xc6,0x450420842b0100080100200400620020,864⟩,
  ⟨[12,11,11,11,9],0xc6,0x45042084080100080100200400620020,865⟩]
def gateData97 : Array RowGate := #[
  ⟨[12,11,11,11,10],0x85,0x84108100080100200400570020,866⟩,
  ⟨[12,11,11,11,11],0x85,0xe0108100080100200400570020,867⟩,
  ⟨[12,12,10,10,10],0xc6,0x450420842b0100080100200400620020,868⟩,
  ⟨[12,12,11,10,10],0xc5,0x8a084108100080100200400570020,869⟩,
  ⟨[12,12,11,11,9],0xc5,0x70084108100080100200400570020,870⟩,
  ⟨[12,12,11,11,10],0x85,0xe0108100200100200400570020,871⟩,
  ⟨[12,12,11,11,11],0x85,0x1401c0100200100200400570020,872⟩,
  ⟨[12,12,12,10,10],0x85,0xe0108100080100200400570020,873⟩,
  ⟨[12,12,12,11,9],0xc5,0x8a0e0108100080100200400570020,874⟩,
  ⟨[12,12,12,11,10],0x85,0x1401c0100200100200400570020,875⟩,
  ⟨[12,12,12,11,11],0x84,0x2803802001002004004c0020,876⟩,
  ⟨[12,12,12,12,8],0xc5,0x8a0e0108100080100200400570020,877⟩,
  ⟨[12,12,12,12,9],0xc5,0xa00e01c0100200100200400570020,878⟩,
  ⟨[12,12,12,12,10],0x84,0x2803802001002004004c0020,879⟩,
  ⟨[12,12,12,12,11],0x4,0x20010020040010,880⟩,
  ⟨[12,12,12,12,12],0x3,0x40020040010,881⟩]
def gateData98 : Array RowGate := #[
  ⟨[12,14,14,14,14],0x2,0x80040010,962⟩,
  ⟨[12,15,12,12,12],0x3,0x40020040010,976⟩,
  ⟨[12,16,12,12,12],0x3,0x40020040010,1060⟩,
  ⟨[12,17,12,12,12],0x3,0x40020040010,1185⟩,
  ⟨[13,10,10,10,10],0xc6,0x210422e4080100080100200400620020,862⟩,
  ⟨[13,11,10,10,10],0xc5,0x8a084108040080100200400570020,863⟩,
  ⟨[13,11,11,10,10],0xc5,0x8a084108100080100200400570020,864⟩,
  ⟨[13,11,11,11,9],0xc5,0x8a084108100080100200400570020,865⟩,
  ⟨[13,11,11,11,10],0x4,0x8010020040010,866⟩,
  ⟨[13,11,11,11,11],0x84,0x2282100801002004004c0020,867⟩,
  ⟨[13,12,10,10,10],0xc5,0x8a084108100080100200400570020,868⟩,
  ⟨[13,12,11,10,10],0x4,0x8010020040010,869⟩,
  ⟨[13,12,11,11,9],0x4,0x8010020040010,870⟩,
  ⟨[13,12,11,11,10],0x4,0x20010020040010,871⟩,
  ⟨[13,12,11,11,11],0x44,0x2102001002004004c0020,872⟩,
  ⟨[13,12,12,10,10],0x4,0x8010020040010,873⟩]
def gateData99 : Array RowGate := #[
  ⟨[13,12,12,11,9],0x4,0x8010020040010,874⟩,
  ⟨[13,12,12,11,10],0x4,0x20010020040010,875⟩,
  ⟨[13,12,12,11,11],0x4,0x20010020040010,876⟩,
  ⟨[13,12,12,12,8],0x4,0x8010020040010,877⟩,
  ⟨[13,12,12,12,9],0x4,0x20010020040010,878⟩,
  ⟨[13,12,12,12,10],0x4,0x20010020040010,879⟩,
  ⟨[13,12,12,12,11],0x4,0x20010020040010,880⟩,
  ⟨[13,12,12,12,12],0x3,0x40020040010,881⟩,
  ⟨[13,13,10,10,10],0x4,0x8010020040010,882⟩,
  ⟨[13,13,11,10,10],0x4,0x8010020040010,883⟩,
  ⟨[13,13,11,11,9],0x4,0x8010020040010,884⟩,
  ⟨[13,13,11,11,10],0x4,0x20010020040010,885⟩,
  ⟨[13,13,11,11,11],0x4,0x20010020040010,886⟩,
  ⟨[13,13,12,10,10],0x4,0x8010020040010,887⟩,
  ⟨[13,13,12,11,9],0x4,0x8010020040010,888⟩,
  ⟨[13,13,12,11,10],0x4,0x20010020040010,889⟩]
def gateData100 : Array RowGate := #[
  ⟨[13,13,12,11,11],0x4,0x20010020040010,890⟩,
  ⟨[13,13,12,12,8],0x4,0x8010020040010,891⟩,
  ⟨[13,13,12,12,9],0x4,0x20010020040010,892⟩,
  ⟨[13,13,12,12,10],0x4,0x20010020040010,893⟩,
  ⟨[13,13,12,12,11],0x3,0x10020040010,894⟩,
  ⟨[13,13,12,12,12],0x3,0x40020040010,895⟩,
  ⟨[13,13,13,10,10],0x4,0x20010020040010,896⟩,
  ⟨[13,13,13,11,9],0x4,0x20010020040010,897⟩,
  ⟨[13,13,13,11,10],0x4,0x20010020040010,898⟩,
  ⟨[13,13,13,11,11],0x3,0x40020040010,899⟩,
  ⟨[13,13,13,12,8],0x4,0x8010020040010,900⟩,
  ⟨[13,13,13,12,9],0x4,0x20010020040010,901⟩,
  ⟨[13,13,13,12,10],0x3,0x10020040010,902⟩,
  ⟨[13,13,13,12,11],0x3,0x40020040010,903⟩,
  ⟨[13,13,13,12,12],0x3,0x40020040010,904⟩,
  ⟨[13,13,13,13,8],0x4,0x20010020040010,905⟩]
def gateData101 : Array RowGate := #[
  ⟨[13,13,13,13,9],0x3,0x10020040010,906⟩,
  ⟨[13,13,13,13,10],0x3,0x40020040010,907⟩,
  ⟨[13,13,13,13,11],0x3,0x40020040010,908⟩,
  ⟨[13,13,13,13,12],0x3,0x40020040010,909⟩,
  ⟨[13,13,13,13,13],0x3,0x1a4020040010,910⟩,
  ⟨[13,14,14,14,13],0x2,0x20040010,961⟩,
  ⟨[14,10,10,10,10],0x5,0x10008010020040010,862⟩,
  ⟨[14,11,10,10,10],0x5,0x10008010020040010,863⟩,
  ⟨[14,11,11,10,10],0x4,0x8010020040010,864⟩,
  ⟨[14,11,11,11,9],0x4,0x8010020040010,865⟩,
  ⟨[14,11,11,11,10],0x4,0x20010020040010,866⟩,
  ⟨[14,11,11,11,11],0x84,0x2282100801002004004c0020,867⟩,
  ⟨[14,12,10,10,10],0x4,0x8010020040010,868⟩,
  ⟨[14,12,11,10,10],0x4,0x20010020040010,869⟩,
  ⟨[14,12,11,11,9],0x4,0x8010020040010,870⟩,
  ⟨[14,12,11,11,10],0x4,0x20010020040010,871⟩]
def gateData102 : Array RowGate := #[
  ⟨[14,12,11,11,11],0x44,0x2102001002004004c0020,872⟩,
  ⟨[14,12,12,10,10],0x4,0x8010020040010,873⟩,
  ⟨[14,12,12,11,9],0x4,0x8010020040010,874⟩,
  ⟨[14,12,12,11,10],0x4,0x20010020040010,875⟩,
  ⟨[14,12,12,11,11],0x4,0x20010020040010,876⟩,
  ⟨[14,12,12,12,8],0x4,0x8010020040010,877⟩,
  ⟨[14,12,12,12,9],0x4,0x20010020040010,878⟩,
  ⟨[14,12,12,12,10],0x4,0x20010020040010,879⟩,
  ⟨[14,12,12,12,11],0x3,0x10020040010,880⟩,
  ⟨[14,12,12,12,12],0x3,0x40020040010,881⟩,
  ⟨[14,13,10,10,10],0x4,0x20010020040010,882⟩,
  ⟨[14,13,11,10,10],0x4,0x8010020040010,883⟩,
  ⟨[14,13,11,11,9],0x4,0x8010020040010,884⟩,
  ⟨[14,13,11,11,10],0x4,0xac010020040010,885⟩,
  ⟨[14,13,11,11,11],0x4,0xac010020040010,886⟩,
  ⟨[14,13,12,10,10],0x4,0x8010020040010,887⟩]
def gateData103 : Array RowGate := #[
  ⟨[14,13,12,11,9],0x4,0x8010020040010,888⟩,
  ⟨[14,13,12,11,10],0x4,0xac010020040010,889⟩,
  ⟨[14,13,12,11,11],0x3,0x10020040010,890⟩,
  ⟨[14,13,12,12,8],0x4,0x8010020040010,891⟩,
  ⟨[14,13,12,12,9],0x4,0x20010020040010,892⟩,
  ⟨[14,13,12,12,10],0x3,0x10020040010,893⟩,
  ⟨[14,13,12,12,11],0x3,0x10020040010,894⟩,
  ⟨[14,13,12,12,12],0x3,0x40020040010,895⟩,
  ⟨[14,13,13,10,10],0x4,0x20010020040010,896⟩,
  ⟨[14,13,13,11,9],0x4,0x20010020040010,897⟩,
  ⟨[14,13,13,11,10],0x3,0x10020040010,898⟩,
  ⟨[14,13,13,11,11],0x3,0x40020040010,899⟩,
  ⟨[14,13,13,12,8],0x4,0x8010020040010,900⟩,
  ⟨[14,13,13,12,9],0x3,0x10020040010,901⟩,
  ⟨[14,13,13,12,10],0x3,0x10020040010,902⟩,
  ⟨[14,13,13,12,11],0x3,0x40020040010,903⟩]
def gateData104 : Array RowGate := #[
  ⟨[14,13,13,12,12],0x3,0x40020040010,904⟩,
  ⟨[14,13,13,13,8],0x3,0x10020040010,905⟩,
  ⟨[14,13,13,13,9],0x3,0x10020040010,906⟩,
  ⟨[14,13,13,13,10],0x3,0x40020040010,907⟩,
  ⟨[14,13,13,13,11],0x3,0x40020040010,908⟩,
  ⟨[14,13,13,13,12],0x3,0x40020040010,909⟩,
  ⟨[14,13,13,13,13],0x3,0x1a4020040010,910⟩,
  ⟨[14,14,10,10,10],0x4,0x8010020040010,911⟩,
  ⟨[14,14,11,10,10],0x4,0x20010020040010,912⟩,
  ⟨[14,14,11,11,9],0x4,0x8010020040010,913⟩,
  ⟨[14,14,11,11,10],0x4,0x170010020040010,914⟩,
  ⟨[14,14,11,11,11],0x3,0x10020040010,915⟩,
  ⟨[14,14,12,10,10],0x4,0x20010020040010,916⟩,
  ⟨[14,14,12,11,9],0x4,0x20010020040010,917⟩,
  ⟨[14,14,12,11,10],0x3,0x10020040010,918⟩,
  ⟨[14,14,12,11,11],0x3,0x40020040010,919⟩]
def gateData105 : Array RowGate := #[
  ⟨[14,14,12,12,8],0x4,0x20010020040010,920⟩,
  ⟨[14,14,12,12,9],0x3,0x10020040010,921⟩,
  ⟨[14,14,12,12,10],0x3,0x10020040010,922⟩,
  ⟨[14,14,12,12,11],0x3,0x40020040010,923⟩,
  ⟨[14,14,12,12,12],0x3,0x40020040010,924⟩,
  ⟨[14,14,13,10,10],0x3,0x10020040010,925⟩,
  ⟨[14,14,13,11,9],0x3,0x10020040010,926⟩,
  ⟨[14,14,13,11,10],0x3,0x40020040010,927⟩,
  ⟨[14,14,13,11,11],0x3,0x40020040010,928⟩,
  ⟨[14,14,13,12,8],0x3,0x10020040010,929⟩,
  ⟨[14,14,13,12,9],0x3,0x10020040010,930⟩,
  ⟨[14,14,13,12,10],0x3,0x10020040010,931⟩,
  ⟨[14,14,13,12,11],0x3,0x40020040010,932⟩,
  ⟨[14,14,13,12,12],0x3,0x40020040010,933⟩,
  ⟨[14,14,13,13,8],0x3,0x10020040010,934⟩,
  ⟨[14,14,13,13,9],0x3,0x40020040010,935⟩]
def gateData106 : Array RowGate := #[
  ⟨[14,14,13,13,10],0x3,0x40020040010,936⟩,
  ⟨[14,14,13,13,11],0x3,0x40020040010,937⟩,
  ⟨[14,14,14,10,10],0x3,0x10020040010,940⟩,
  ⟨[14,14,14,11,9],0x3,0x10020040010,941⟩,
  ⟨[14,14,14,11,10],0x3,0x40020040010,942⟩,
  ⟨[14,14,14,11,11],0x3,0x40020040010,943⟩,
  ⟨[14,14,14,12,8],0x3,0x10020040010,944⟩,
  ⟨[14,14,14,12,9],0x3,0x40020040010,945⟩,
  ⟨[14,14,14,12,10],0x3,0x40020040010,946⟩,
  ⟨[14,14,14,12,11],0x3,0x40020040010,947⟩,
  ⟨[14,14,14,13,8],0x3,0x10020040010,949⟩,
  ⟨[14,14,14,13,9],0x3,0x40020040010,950⟩,
  ⟨[14,14,14,13,10],0x3,0x40020040010,951⟩,
  ⟨[14,14,14,13,11],0x3,0x40020040010,952⟩,
  ⟨[14,14,14,14,7],0x3,0x10020040010,955⟩,
  ⟨[14,14,14,14,8],0x3,0x10020040010,956⟩]
def gateData107 : Array RowGate := #[
  ⟨[14,14,14,14,9],0x3,0x40020040010,957⟩,
  ⟨[14,14,14,14,14],0x2,0x80040010,962⟩,
  ⟨[15,10,10,10,10],0x5,0x10008010020040010,862⟩,
  ⟨[15,11,10,10,10],0x4,0x8010020040010,863⟩,
  ⟨[15,11,11,10,10],0x4,0x8010020040010,864⟩,
  ⟨[15,11,11,11,9],0x4,0x8010020040010,865⟩,
  ⟨[15,11,11,11,10],0x4,0x20010020040010,866⟩,
  ⟨[15,11,11,11,11],0x4,0x20010020040010,867⟩,
  ⟨[15,12,10,10,10],0x4,0x8010020040010,868⟩,
  ⟨[15,12,11,10,10],0x4,0x20010020040010,869⟩,
  ⟨[15,12,11,11,9],0x4,0x8010020040010,870⟩,
  ⟨[15,12,11,11,10],0x4,0x20010020040010,871⟩,
  ⟨[15,12,11,11,11],0x4,0x20040020040010,872⟩,
  ⟨[15,12,12,10,10],0x4,0x20010020040010,873⟩,
  ⟨[15,12,12,11,9],0x4,0x20010020040010,874⟩,
  ⟨[15,12,12,11,10],0x4,0x20040020040010,875⟩]
def gateData108 : Array RowGate := #[
  ⟨[15,12,12,11,11],0x3,0x10020040010,876⟩,
  ⟨[15,12,12,12,8],0x4,0x20010020040010,877⟩,
  ⟨[15,12,12,12,9],0x4,0x20010020040010,878⟩,
  ⟨[15,12,12,12,10],0x3,0x10020040010,879⟩,
  ⟨[15,12,12,12,11],0x3,0x10020040010,880⟩,
  ⟨[15,12,12,12,12],0x3,0x40020040010,881⟩,
  ⟨[15,13,10,10,10],0x4,0x20010020040010,882⟩,
  ⟨[15,13,11,10,10],0x4,0x20010020040010,883⟩,
  ⟨[15,13,11,11,9],0x4,0x20010020040010,884⟩,
  ⟨[15,13,11,11,11],0x3,0x10020040010,886⟩,
  ⟨[15,13,12,10,10],0x4,0x8010020040010,887⟩,
  ⟨[15,13,12,11,9],0x4,0x8010020040010,888⟩,
  ⟨[15,13,12,11,10],0x3,0x10020040010,889⟩,
  ⟨[15,13,12,11,11],0x3,0x10020040010,890⟩,
  ⟨[15,13,12,12,8],0x4,0x8010020040010,891⟩,
  ⟨[15,13,12,12,9],0x3,0x10020040010,892⟩]
def gateData109 : Array RowGate := #[
  ⟨[15,13,12,12,10],0x3,0x10020040010,893⟩,
  ⟨[15,13,12,12,11],0x3,0x10020040010,894⟩,
  ⟨[15,13,12,12,12],0x3,0x40020040010,895⟩,
  ⟨[15,13,13,10,10],0x3,0x10020040010,896⟩,
  ⟨[15,13,13,11,9],0x3,0x10020040010,897⟩,
  ⟨[15,13,13,11,10],0x3,0x10020040010,898⟩,
  ⟨[15,13,13,11,11],0x3,0x40020040010,899⟩,
  ⟨[15,13,13,12,8],0x3,0x10020040010,900⟩,
  ⟨[15,13,13,12,9],0x3,0x10020040010,901⟩,
  ⟨[15,13,13,12,10],0x3,0x10020040010,902⟩,
  ⟨[15,13,13,12,11],0x3,0x40020040010,903⟩,
  ⟨[15,13,13,13,8],0x3,0x10020040010,905⟩,
  ⟨[15,13,13,13,9],0x3,0x10020040010,906⟩,
  ⟨[15,13,13,13,10],0x3,0x40020040010,907⟩,
  ⟨[15,14,10,10,10],0x4,0x20010020040010,911⟩,
  ⟨[15,14,11,10,10],0x4,0x20010020040010,912⟩]
def gateData110 : Array RowGate := #[
  ⟨[15,14,11,11,9],0x4,0x8010020040010,913⟩,
  ⟨[15,14,11,11,10],0x3,0x10020040010,914⟩,
  ⟨[15,14,11,11,11],0x3,0x10020040010,915⟩,
  ⟨[15,14,12,10,10],0x3,0x10020040010,916⟩,
  ⟨[15,14,12,11,9],0x3,0x10020040010,917⟩,
  ⟨[15,14,12,11,10],0x3,0x10020040010,918⟩,
  ⟨[15,14,12,11,11],0x3,0x40020040010,919⟩,
  ⟨[15,14,12,12,8],0x3,0x10020040010,920⟩,
  ⟨[15,14,12,12,9],0x3,0x10020040010,921⟩,
  ⟨[15,14,12,12,10],0x3,0x10020040010,922⟩,
  ⟨[15,14,12,12,11],0x3,0x40020040010,923⟩,
  ⟨[15,14,13,10,10],0x3,0x10020040010,925⟩,
  ⟨[15,14,13,11,9],0x3,0x10020040010,926⟩,
  ⟨[15,14,13,11,10],0x3,0x40020040010,927⟩,
  ⟨[15,14,13,11,11],0x3,0x40020040010,928⟩,
  ⟨[15,14,13,12,8],0x3,0x10020040010,929⟩]
def gateData111 : Array RowGate := #[
  ⟨[15,14,13,12,9],0x3,0x10020040010,930⟩,
  ⟨[15,14,13,12,10],0x3,0x10020040010,931⟩,
  ⟨[15,14,13,13,8],0x3,0x10020040010,934⟩,
  ⟨[15,14,13,13,9],0x3,0x40020040010,935⟩,
  ⟨[15,14,14,10,10],0x3,0x10020040010,940⟩,
  ⟨[15,14,14,11,9],0x3,0x10020040010,941⟩,
  ⟨[15,14,14,11,10],0x3,0x40020040010,942⟩,
  ⟨[15,14,14,12,8],0x3,0x10020040010,944⟩,
  ⟨[15,14,14,12,9],0x3,0x40020040010,945⟩,
  ⟨[15,14,14,13,8],0x3,0x10020040010,949⟩,
  ⟨[15,14,14,14,7],0x3,0x10020040010,955⟩,
  ⟨[15,15,10,10,10],0x4,0x8010020040010,963⟩,
  ⟨[15,15,11,10,10],0x3,0x10020040010,964⟩,
  ⟨[15,15,11,11,9],0x3,0x10020040010,965⟩,
  ⟨[15,15,11,11,10],0x3,0x10020040010,966⟩,
  ⟨[15,15,11,11,11],0x3,0x40020040010,967⟩]
def gateData112 : Array RowGate := #[
  ⟨[15,15,12,10,10],0x3,0x10020040010,968⟩,
  ⟨[15,15,12,11,9],0x3,0x10020040010,969⟩,
  ⟨[15,15,12,11,10],0x3,0x40020040010,970⟩,
  ⟨[15,15,12,11,11],0x3,0x40020040010,971⟩,
  ⟨[15,15,12,12,8],0x3,0x10020040010,972⟩,
  ⟨[15,15,12,12,9],0x3,0x10020040010,973⟩,
  ⟨[15,15,12,12,10],0x3,0x40020040010,974⟩,
  ⟨[15,15,13,10,10],0x3,0x10020040010,977⟩,
  ⟨[15,15,13,11,9],0x3,0x10020040010,978⟩,
  ⟨[15,15,13,11,10],0x3,0x40020040010,979⟩,
  ⟨[15,15,13,12,8],0x3,0x10020040010,981⟩,
  ⟨[15,15,13,12,9],0x3,0x40020040010,982⟩,
  ⟨[15,15,13,13,8],0x3,0x10020040010,986⟩,
  ⟨[15,15,14,10,10],0x3,0x40020040010,992⟩,
  ⟨[15,15,14,11,9],0x3,0x10020040010,993⟩,
  ⟨[15,15,14,12,8],0x3,0x10020040010,996⟩]
def gateData113 : Array RowGate := #[
  ⟨[16,10,10,10,10],0x4,0x8010020040010,862⟩,
  ⟨[16,11,10,10,10],0x4,0x8010020040010,863⟩,
  ⟨[16,11,11,10,10],0x4,0x8010020040010,864⟩,
  ⟨[16,11,11,11,9],0x4,0x8010020040010,865⟩,
  ⟨[16,11,11,11,10],0x4,0x20010020040010,866⟩,
  ⟨[16,11,11,11,11],0x4,0x20010020040010,867⟩,
  ⟨[16,12,10,10,10],0x4,0x8010020040010,868⟩,
  ⟨[16,12,11,10,10],0x4,0x20010020040010,869⟩,
  ⟨[16,12,11,11,9],0x4,0x8010020040010,870⟩,
  ⟨[16,12,11,11,10],0x4,0x20010020040010,871⟩,
  ⟨[16,12,11,11,11],0x3,0x40020040010,872⟩,
  ⟨[16,12,12,10,10],0x4,0x20010020040010,873⟩,
  ⟨[16,12,12,11,9],0x4,0x20010020040010,874⟩,
  ⟨[16,12,12,11,10],0x3,0x40020040010,875⟩,
  ⟨[16,12,12,11,11],0x3,0x40020040010,876⟩,
  ⟨[16,12,12,12,8],0x4,0x20010020040010,877⟩]
def gateData114 : Array RowGate := #[
  ⟨[16,12,12,12,9],0x3,0x10020040010,878⟩,
  ⟨[16,12,12,12,10],0x3,0x40020040010,879⟩,
  ⟨[16,13,10,10,10],0x4,0x20010020040010,882⟩,
  ⟨[16,13,11,10,10],0x4,0x20010020040010,883⟩,
  ⟨[16,13,11,11,9],0x4,0x20010020040010,884⟩,
  ⟨[16,13,11,11,10],0x3,0x10020040010,885⟩,
  ⟨[16,13,11,11,11],0x3,0x40020040010,886⟩,
  ⟨[16,13,12,10,10],0x3,0x10020040010,887⟩,
  ⟨[16,13,12,11,9],0x3,0x10020040010,888⟩,
  ⟨[16,13,12,11,10],0x3,0x40020040010,889⟩,
  ⟨[16,13,12,12,8],0x3,0x10020040010,891⟩,
  ⟨[16,13,12,12,9],0x3,0x10020040010,892⟩,
  ⟨[16,13,13,10,10],0x3,0x10020040010,896⟩,
  ⟨[16,13,13,11,9],0x3,0x10020040010,897⟩,
  ⟨[16,13,13,12,8],0x3,0x10020040010,900⟩,
  ⟨[16,14,10,10,10],0x4,0x20010020040010,911⟩]
def gateData115 : Array RowGate := #[
  ⟨[16,14,11,10,10],0x3,0x10020040010,912⟩,
  ⟨[16,14,11,11,9],0x3,0x10020040010,913⟩,
  ⟨[16,14,11,11,10],0x3,0x40020040010,914⟩,
  ⟨[16,14,12,10,10],0x3,0x10020040010,916⟩,
  ⟨[16,14,12,11,9],0x3,0x10020040010,917⟩,
  ⟨[16,14,12,12,8],0x3,0x10020040010,920⟩,
  ⟨[16,15,10,10,10],0x3,0x10020040010,963⟩,
  ⟨[16,15,11,10,10],0x3,0x10020040010,964⟩,
  ⟨[16,15,11,11,9],0x3,0x10020040010,965⟩,
  ⟨[16,16,10,10,10],0x3,0x10020040010,1047⟩,
  ⟨[17,10,10,10,10],0x4,0x8010020040010,862⟩,
  ⟨[17,11,10,10,10],0x4,0x8010020040010,863⟩,
  ⟨[17,11,11,10,10],0x4,0x8010020040010,864⟩,
  ⟨[17,11,11,11,9],0x4,0x8010020040010,865⟩,
  ⟨[17,11,11,11,10],0x4,0xac010020040010,866⟩,
  ⟨[17,12,10,10,10],0x4,0x8010020040010,868⟩]
def gateData116 : Array RowGate := #[
  ⟨[17,12,11,10,10],0x4,0x20010020040010,869⟩,
  ⟨[17,12,11,11,9],0x4,0x8010020040010,870⟩,
  ⟨[17,13,10,10,10],0x4,0x20010020040010,882⟩,
  ⟨[18,10,10,10,10],0x4,0x8010020040010,862⟩,
  ⟨[10,10,10,10,10,10],0x84,0x5b88702004002004004c0020,1538⟩,
  ⟨[11,10,10,10,10,10],0x44,0x8702004002004004c0020,1538⟩,
  ⟨[11,11,10,10,10,10],0x3,0x40020040010,1539⟩,
  ⟨[11,11,11,10,10,10],0x3,0x40020040010,1540⟩,
  ⟨[11,11,11,11,10,10],0x3,0x40020040010,1541⟩,
  ⟨[11,11,11,11,11,9],0x3,0x40020040010,1542⟩,
  ⟨[11,11,11,11,11,11],0x2,0x20040010,1544⟩,
  ⟨[11,12,11,11,11,11],0x2,0x80040010,1553⟩,
  ⟨[11,12,12,11,11,11],0x2,0x20040010,1558⟩,
  ⟨[11,13,11,11,11,11],0x2,0x20040010,1577⟩,
  ⟨[11,13,12,11,11,11],0x2,0x80040010,1582⟩,
  ⟨[11,14,11,11,11,11],0x2,0x20040010,1627⟩]
def gateData117 : Array RowGate := #[
  ⟨[11,14,12,11,11,11],0x2,0x80040010,1632⟩,
  ⟨[12,10,10,10,10,10],0x3,0x40020040010,1538⟩,
  ⟨[12,11,10,10,10,10],0x3,0x40020040010,1539⟩,
  ⟨[12,11,11,10,10,10],0x3,0x40020040010,1540⟩,
  ⟨[12,11,11,11,10,10],0x3,0x40020040010,1541⟩,
  ⟨[12,11,11,11,11,9],0x3,0x40020040010,1542⟩,
  ⟨[12,11,11,11,11,11],0x2,0x20040010,1544⟩,
  ⟨[12,12,10,10,10,10],0x3,0x40020040010,1548⟩,
  ⟨[12,12,11,10,10,10],0x3,0x40020040010,1549⟩,
  ⟨[12,12,11,11,10,10],0x3,0x40020040010,1550⟩,
  ⟨[12,12,11,11,11,9],0x3,0x40020040010,1551⟩,
  ⟨[12,12,11,11,11,10],0x2,0x80040010,1552⟩,
  ⟨[12,12,11,11,11,11],0x2,0x80040010,1553⟩,
  ⟨[12,12,12,10,10,10],0x3,0x40020040010,1554⟩,
  ⟨[12,12,12,11,10,10],0x2,0x20040010,1555⟩,
  ⟨[12,12,12,11,11,9],0x2,0x20040010,1556⟩]
def gateData118 : Array RowGate := #[
  ⟨[12,12,12,11,11,10],0x2,0x80040010,1557⟩,
  ⟨[12,12,12,11,11,11],0x2,0x80040010,1558⟩,
  ⟨[12,12,12,12,10,10],0x2,0x80040010,1559⟩,
  ⟨[12,12,12,12,11,9],0x2,0x20040010,1560⟩,
  ⟨[12,12,12,12,11,10],0x2,0x80040010,1561⟩,
  ⟨[12,12,12,12,11,11],0x2,0x20040010,1562⟩,
  ⟨[12,12,12,12,12,8],0x2,0x20040010,1563⟩,
  ⟨[12,12,12,12,12,9],0x2,0x20040010,1564⟩,
  ⟨[12,12,12,12,12,10],0x2,0x20040010,1565⟩,
  ⟨[13,10,10,10,10,10],0x3,0x40020040010,1538⟩,
  ⟨[13,11,10,10,10,10],0x3,0x40020040010,1539⟩,
  ⟨[13,11,11,10,10,10],0x3,0x40020040010,1540⟩,
  ⟨[13,11,11,11,10,10],0x3,0x40020040010,1541⟩,
  ⟨[13,11,11,11,11,9],0x3,0x40020040010,1542⟩,
  ⟨[13,11,11,11,11,10],0x2,0x20040010,1543⟩,
  ⟨[13,11,11,11,11,11],0x2,0x20040010,1544⟩]
def gateData119 : Array RowGate := #[
  ⟨[13,12,10,10,10,10],0x3,0x1a4020040010,1548⟩,
  ⟨[13,12,11,10,10,10],0x3,0x40020040010,1549⟩,
  ⟨[13,12,11,11,10,10],0x2,0x20040010,1550⟩,
  ⟨[13,12,11,11,11,9],0x2,0x20040010,1551⟩,
  ⟨[13,12,11,11,11,10],0x2,0x80040010,1552⟩,
  ⟨[13,12,12,10,10,10],0x2,0x20040010,1554⟩,
  ⟨[13,12,12,11,10,10],0x2,0x20040010,1555⟩,
  ⟨[13,12,12,11,11,9],0x2,0x20040010,1556⟩,
  ⟨[13,13,10,10,10,10],0x3,0x40020040010,1572⟩,
  ⟨[13,13,11,10,10,10],0x2,0x20040010,1573⟩,
  ⟨[13,13,11,11,10,10],0x2,0x20040010,1574⟩,
  ⟨[13,13,11,11,11,9],0x2,0x20040010,1575⟩,
  ⟨[13,13,12,10,10,10],0x2,0x20040010,1578⟩,
  ⟨[14,10,10,10,10,10],0x3,0x40020040010,1538⟩,
  ⟨[14,11,10,10,10,10],0x3,0x40020040010,1539⟩,
  ⟨[14,11,11,10,10,10],0x3,0x40020040010,1540⟩]
def gateData120 : Array RowGate := #[
  ⟨[14,12,10,10,10,10],0x3,0x1a4020040010,1548⟩,
  ⟨[10,10,10,10,10,10,10],0x2,0x20040010,1860⟩,
  ⟨[11,10,10,10,10,10,10],0x2,0x20040010,1860⟩,
  ⟨[11,11,10,10,10,10,10],0x2,0x80040010,1861⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63,gateData64,gateData65,gateData66,gateData67,gateData68,gateData69,gateData70,gateData71,gateData72,gateData73,gateData74,gateData75,gateData76,gateData77,gateData78,gateData79,gateData80,gateData81,gateData82,gateData83,gateData84,gateData85,gateData86,gateData87,gateData88,gateData89,gateData90,gateData91,gateData92,gateData93,gateData94,gateData95,gateData96,gateData97,gateData98,gateData99,gateData100,gateData101,gateData102,gateData103,gateData104,gateData105,gateData106,gateData107,gateData108,gateData109,gateData110,gateData111,gateData112,gateData113,gateData114,gateData115,gateData116,gateData117,gateData118,gateData119,gateData120]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1924
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [183,183,183,183,183,183,183,183,183,183,2,202,202,202,202,202,202,202,202,2,218,218,218,218,218,218,218,2,231,231,231,231,231,2,241,241,241,241,2,248,248,2,252,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [571,571,571,571,571,571,571,98,651,651,651,651,651,651,98,731,731,731,731,98,800,800,800,98,846,98,98,98,98,98,98,98,98,98,98,98,98,98,3,662,662,662,662,662,113,739,739,739,739,113,805,805,113,848,113,113,113,113,113,113,113,113,113,113,113,113,3,746,746,746,129,809,809,129,129,129,129,129,129,129,129,129,129,129,129,129,3,812,146,146,146,146,146,146,146,146,146,146,146,146,3,164,164,164,164,164,164,164,164,164,164,164,3,184,184,184,184,184,184,184,184,184,3,203,203,203,203,203,203,203,203,3,219,219,219,219,219,219,3,232,232,232,232,232,3,242,242,242,3,249,249,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [1163,1163,1163,1163,1163,369,1282,1282,1282,369,1416,1416,369,369,369,369,369,369,369,369,369,369,369,62,1314,1314,1314,412,1435,412,412,412,412,412,412,412,412,412,412,62,1450,467,467,467,467,467,467,467,467,467,467,62,535,535,535,535,535,535,535,535,62,617,617,617,617,617,617,617,62,704,704,704,704,704,62,782,782,782,782,62,837,837,62,861,62,62,62,62,62,62,62,62,62,62,62,62,62,4,1319,1319,423,1437,423,423,423,423,423,423,423,423,423,423,73,478,478,478,478,478,478,478,478,478,73,546,546,546,546,546,546,546,546,73,628,628,628,628,628,628,73,714,714,714,714,714,73,789,789,789,73,841,841,73,73,73,73,73,73,73,73,73,73,73,73,73,4,490,490,490,490,490,490,490,490,490,85,558,558,558,558,558,558,558,85,640,640,640,640,640,640,85,723,723,723,723,85,795,795,795,85,844,85,85,85,85,85,85,85,85,85,85,85,85,85,4,572,572,572,572,572,572,572,99,652,652,652,652,652,99,732,732,732,732,99,801,801,99,847,99,99,99,99,99,99,99,99,99,99,99,99,4,663,663,663,663,663,114,740,740,740,114,806,806,114,114,114,114,114,114,114,114,114,114,114,114,114,4,747,747,747,130,810,130,130,130,130,130,130,130,130,130,130,130,130,4,813,147,147,147,147,147,147,147,147,147,147,147,147,4,165,165,165,165,165,165,165,165,165,165,4,185,185,185,185,185,185,185,185,185,4,204,204,204,204,204,204,204,4,220,220,220,220,220,220,4,233,233,233,233,4,243,243,243,4,250,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [1710,1710,955,1786,955,955,955,955,955,955,955,955,297,1007,1007,1007,1007,1007,1007,1007,1007,297,1091,1091,1091,1091,1091,1091,297,1216,1216,1216,1216,1216,297,1367,1367,1367,297,1489,1489,297,297,297,297,297,297,297,297,297,297,297,45,1030,1030,1030,1030,1030,1030,1030,320,1114,1114,1114,1114,1114,1114,320,1239,1239,1239,1239,320,1387,1387,1387,320,1501,320,320,320,320,320,320,320,320,320,320,320,45,1146,1146,1146,1146,1146,352,1269,1269,1269,1269,352,1409,1409,352,1510,352,352,352,352,352,352,352,352,352,352,45,1303,1303,1303,395,1430,1430,395,395,395,395,395,395,395,395,395,395,395,45,1447,450,450,450,450,450,450,450,450,450,450,45,518,518,518,518,518,518,518,518,518,45,600,600,600,600,600,600,600,45,687,687,687,687,687,687,45,767,767,767,767,45,828,828,828,45,858,45,45,45,45,45,45,45,45,45,45,45,45,45,5,1038,1038,1038,1038,1038,1038,1038,328,1122,1122,1122,1122,1122,328,1247,1247,1247,1247,328,1392,1392,328,1503,328,328,328,328,328,328,328,328,328,328,53,1154,1154,1154,1154,1154,360,1276,1276,1276,360,1413,1413,360,360,360,360,360,360,360,360,360,360,360,53,1309,1309,1309,403,1433,403,403,403,403,403,403,403,403,403,403,53,1449,458,458,458,458,458,458,458,458,458,458,53,526,526,526,526,526,526,526,526,53,608,608,608,608,608,608,608,53,695,695,695,695,695,53,775,775,775,775,53,833,833,53,860,53,53,53,53,53,53,53,53,53,53,53,53,53,5,1164,1164,1164,1164,370,1283,1283,1283,370,1417,370,370,370,370,370,370,370,370,370,370,63,1315,1315,413,1436,413,413,413,413,413,413,413,413,413,413,63,468,468,468,468,468,468,468,468,468,63,536,536,536,536,536,536,536,536,63,618,618,618,618,618,618,63,705,705,705,705,705,63,783,783,783,63,838,838,63,63,63,63,63,63,63,63,63,63,63,63,63,5,1320,1320,424,424,424,424,424,424,424,424,424,424,74,479,479,479,479,479,479,479,479,479,74,547,547,547,547,547,547,547,74,629,629,629,629,629,629,74,715,715,715,715,74,790,790,790,74,842,74,74,74,74,74,74,74,74,74,74,74,74,74,5,491,491,491,491,491,491,491,491,86,559,559,559,559,559,559,559,86,641,641,641,641,641,86,724,724,724,724,86,796,796,86,845,86,86,86,86,86,86,86,86,86,86,86,86,5,573,573,573,573,573,573,100,653,653,653,653,653,100,733,733,733,100,802,802,100,100,100,100,100,100,100,100,100,100,100,100,100,5,664,664,664,664,115,741,741,741,115,807,115,115,115,115,115,115,115,115,115,115,115,115,5,748,748,131,811,131,131,131,131,131,131,131,131,131,131,131,131,5,148,148,148,148,148,148,148,148,148,148,148,5,166,166,166,166,166,166,166,166,166,166,5,186,186,186,186,186,186,186,186,5,205,205,205,205,205,205,205,5,221,221,221,221,221,5,234,234,234,234,5,244,244,5,251,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [1894,1894,1563,1563,1563,1563,1563,1563,1563,1563,877,1587,1587,1587,1587,1587,1587,877,1637,1637,1637,1637,1637,877,1729,1729,1729,877,1823,1823,877,877,877,877,877,877,877,877,877,877,262,1601,1601,1601,1601,1601,1601,891,1651,1651,1651,1651,891,1742,1742,1742,891,1834,891,891,891,891,891,891,891,891,891,262,1680,1680,1680,1680,920,1767,1767,920,1845,920,920,920,920,920,920,920,920,920,262,1796,1796,972,972,972,972,972,972,972,972,972,262,1056,1056,1056,1056,1056,1056,1056,1056,262,1181,1181,1181,1181,1181,1181,262,1332,1332,1332,1332,1332,262,1460,1460,1460,262,1523,1523,262,262,262,262,262,262,262,262,262,262,262,262,34,1610,1610,1610,1610,1610,900,1660,1660,1660,1660,900,1751,1751,900,1838,900,900,900,900,900,900,900,900,900,271,1689,1689,1689,929,1775,1775,929,929,929,929,929,929,929,929,929,271,1802,981,981,981,981,981,981,981,981,981,271,1065,1065,1065,1065,1065,1065,1065,271,1190,1190,1190,1190,1190,1190,271,1341,1341,1341,1341,271,1469,1469,1469,271,1529,271,271,271,271,271,271,271,271,271,271,271,34,1702,1702,1702,944,1783,944,944,944,944,944,944,944,944,944,286,1807,996,996,996,996,996,996,996,996,286,1080,1080,1080,1080,1080,1080,1080,286,1205,1205,1205,1205,1205,286,1356,1356,1356,1356,286,1482,1482,286,1534,286,286,286,286,286,286,286,286,286,286,286,34,1019,1019,1019,1019,1019,1019,1019,1019,309,1103,1103,1103,1103,1103,1103,309,1228,1228,1228,1228,1228,309,1377,1377,1377,309,1496,1496,309,309,309,309,309,309,309,309,309,309,309,34,1135,1135,1135,1135,1135,1135,341,1258,1258,1258,1258,341,1400,1400,1400,341,1507,341,341,341,341,341,341,341,341,341,341,341,34,1292,1292,1292,1292,384,1423,1423,384,1513,384,384,384,384,384,384,384,384,384,384,34,1442,1442,439,439,439,439,439,439,439,439,439,439,439,34,507,507,507,507,507,507,507,507,507,34,589,589,589,589,589,589,589,589,34,676,676,676,676,676,676,34,756,756,756,756,756,34,818,818,818,34,853,853,34,34,34,34,34,34,34,34,34,34,34,34,34,34,6,1615,1615,1615,1615,1615,905,1665,1665,1665,905,1755,1755,905,905,905,905,905,905,905,905,905,276,1694,1694,1694,934,1778,934,934,934,934,934,934,934,934,934,276,1804,986,986,986,986,986,986,986,986,276,1070,1070,1070,1070,1070,1070,1070,276,1195,1195,1195,1195,1195,276,1346,1346,1346,1346,276,1474,1474,276,1531,276,276,276,276,276,276,276,276,276,276,276,39,1706,1706,949,1785,949,949,949,949,949,949,949,949,291,1001,1001,1001,1001,1001,1001,1001,1001,291,1085,1085,1085,1085,1085,1085,291,1210,1210,1210,1210,1210,291,1361,1361,1361,291,1486,1486,291,291,291,291,291,291,291,291,291,291,291,39,1024,1024,1024,1024,1024,1024,1024,314,1108,1108,1108,1108,1108,1108,314,1233,1233,1233,1233,314,1382,1382,1382,314,1499,314,314,314,314,314,314,314,314,314,314,314,39,1140,1140,1140,1140,1140,346,1263,1263,1263,1263,346,1405,1405,346,1509,346,346,346,346,346,346,346,346,346,346,39,1297,1297,1297,389,1427,1427,389,389,389,389,389,389,389,389,389,389,389,39,1445,444,444,444,444,444,444,444,444,444,444,39,512,512,512,512,512,512,512,512,512,39,594,594,594,594,594,594,594,39,681,681,681,681,681,681,39,761,761,761,761,39,823,823,823,39,856,39,39,39,39,39,39,39,39,39,39,39,39,39,6,1711,1711,956,956,956,956,956,956,956,956,956,298,1008,1008,1008,1008,1008,1008,1008,298,1092,1092,1092,1092,1092,1092,298,1217,1217,1217,1217,298,1368,1368,1368,298,1490,298,298,298,298,298,298,298,298,298,298,298,46,1031,1031,1031,1031,1031,1031,1031,321,1115,1115,1115,1115,1115,321,1240,1240,1240,1240,321,1388,1388,321,1502,321,321,321,321,321,321,321,321,321,321,46,1147,1147,1147,1147,1147,353,1270,1270,1270,353,1410,1410,353,353,353,353,353,353,353,353,353,353,353,46,1304,1304,1304,396,1431,396,396,396,396,396,396,396,396,396,396,46,1448,451,451,451,451,451,451,451,451,451,451,46,519,519,519,519,519,519,519,519,46,601,601,601,601,601,601,601,46,688,688,688,688,688,46,768,768,768,768,46,829,829,46,859,46,46,46,46,46,46,46,46,46,46,46,46,46,6,1039,1039,1039,1039,1039,1039,329,1123,1123,1123,1123,1123,329,1248,1248,1248,329,1393,1393,329,329,329,329,329,329,329,329,329,329,329,54,1155,1155,1155,1155,361,1277,1277,1277,361,1414,361,361,361,361,361,361,361,361,361,361,54,1310,1310,404,1434,404,404,404,404,404,404,404,404,404,404,54,459,459,459,459,459,459,459,459,459,54,527,527,527,527,527,527,527,527,54,609,609,609,609,609,609,54,696,696,696,696,696,54,776,776,776,54,834,834,54,54,54,54,54,54,54,54,54,54,54,54,54,6,1165,1165,1165,1165,371,1284,1284,371,1418,371,371,371,371,371,371,371,371,371,371,64,1316,1316,414,414,414,414,414,414,414,414,414,414,64,469,469,469,469,469,469,469,469,469,64,537,537,537,537,537,537,537,64,619,619,619,619,619,619,64,706,706,706,706,64,784,784,784,64,839,64,64,64,64,64,64,64,64,64,64,64,64,64,6,1321,425,425,425,425,425,425,425,425,425,425,75,480,480,480,480,480,480,480,480,75,548,548,548,548,548,548,548,75,630,630,630,630,630,75,716,716,716,716,75,791,791,75,843,75,75,75,75,75,75,75,75,75,75,75,75,6,492,492,492,492,492,492,492,492,87,560,560,560,560,560,560,87,642,642,642,642,642,87,725,725,725,87,797,797,87,87,87,87,87,87,87,87,87,87,87,87,87,6,574,574,574,574,574,574,101,654,654,654,654,101,734,734,734,101,803,101,101,101,101,101,101,101,101,101,101,101,101,6,665,665,665,665,116,742,742,116,808,116,116,116,116,116,116,116,116,116,116,116,116,6,749,749,132,132,132,132,132,132,132,132,132,132,132,132,6,149,149,149,149,149,149,149,149,149,149,149,6,167,167,167,167,167,167,167,167,167,6,187,187,187,187,187,187,187,187,6,206,206,206,206,206,206,6,222,222,222,222,222,6,235,235,235,6,245,245,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1865,1865,1865,1865,1865,1542,1877,1877,1877,1542,1901,1901,1542,1542,1542,1542,1542,1542,1542,1542,865,1882,1882,1882,1551,1907,1551,1551,1551,1551,1551,1551,1551,1551,865,1915,1575,1575,1575,1575,1575,1575,1575,865,1625,1625,1625,1625,1625,1625,865,1717,1717,1717,1717,865,1811,1811,1811,865,1853,865,865,865,865,865,865,865,865,865,865,255,1887,1887,1556,1911,1556,1556,1556,1556,1556,1556,1556,870,1580,1580,1580,1580,1580,1580,1580,870,1630,1630,1630,1630,1630,870,1722,1722,1722,1722,870,1816,1816,870,1857,870,870,870,870,870,870,870,870,870,255,1594,1594,1594,1594,1594,1594,884,1644,1644,1644,1644,1644,884,1736,1736,1736,884,1828,1828,884,884,884,884,884,884,884,884,884,884,255,1673,1673,1673,1673,913,1760,1760,1760,913,1841,913,913,913,913,913,913,913,913,913,255,1789,1789,965,1848,965,965,965,965,965,965,965,965,965,255,1049,1049,1049,1049,1049,1049,1049,1049,255,1174,1174,1174,1174,1174,1174,1174,255,1325,1325,1325,1325,1325,255,1453,1453,1453,1453,255,1516,1516,255,1537,255,255,255,255,255,255,255,255,255,255,255,31,1891,1891,1560,1560,1560,1560,1560,1560,1560,1560,874,1584,1584,1584,1584,1584,1584,874,1634,1634,1634,1634,1634,874,1726,1726,1726,874,1820,1820,874,874,874,874,874,874,874,874,874,874,259,1598,1598,1598,1598,1598,1598,888,1648,1648,1648,1648,888,1739,1739,1739,888,1832,888,888,888,888,888,888,888,888,888,259,1677,1677,1677,1677,917,1764,1764,917,1844,917,917,917,917,917,917,917,917,917,259,1793,1793,969,969,969,969,969,969,969,969,969,259,1053,1053,1053,1053,1053,1053,1053,1053,259,1178,1178,1178,1178,1178,1178,259,1329,1329,1329,1329,1329,259,1457,1457,1457,259,1520,1520,259,259,259,259,259,259,259,259,259,259,259,259,31,1607,1607,1607,1607,1607,897,1657,1657,1657,1657,897,1748,1748,897,1837,897,897,897,897,897,897,897,897,897,268,1686,1686,1686,926,1772,1772,926,926,926,926,926,926,926,926,926,268,1800,978,978,978,978,978,978,978,978,978,268,1062,1062,1062,1062,1062,1062,1062,268,1187,1187,1187,1187,1187,1187,268,1338,1338,1338,1338,268,1466,1466,1466,268,1527,268,268,268,268,268,268,268,268,268,268,268,31,1699,1699,1699,941,1781,941,941,941,941,941,941,941,941,941,283,1806,993,993,993,993,993,993,993,993,283,1077,1077,1077,1077,1077,1077,1077,283,1202,1202,1202,1202,1202,283,1353,1353,1353,1353,283,1479,1479,283,1533,283,283,283,283,283,283,283,283,283,283,283,31,1016,1016,1016,1016,1016,1016,1016,1016,306,1100,1100,1100,1100,1100,1100,306,1225,1225,1225,1225,1225,306,1374,1374,1374,306,1493,1493,306,306,306,306,306,306,306,306,306,306,306,31,1132,1132,1132,1132,1132,1132,338,1255,1255,1255,1255,338,1397,1397,1397,338,1505,338,338,338,338,338,338,338,338,338,338,338,31,1289,1289,1289,1289,381,1420,1420,381,1512,381,381,381,381,381,381,381,381,381,381,31,1439,1439,436,436,436,436,436,436,436,436,436,436,436,31,504,504,504,504,504,504,504,504,504,31,586,586,586,586,586,586,586,586,31,673,673,673,673,673,673,31,753,753,753,753,753,31,815,815,815,31,850,850,31,31,31,31,31,31,31,31,31,31,31,31,31,31,7,1895,1564,1564,1564,1564,1564,1564,1564,878,1588,1588,1588,1588,1588,1588,878,1638,1638,1638,1638,878,1730,1730,1730,878,1824,878,878,878,878,878,878,878,878,878,263,1602,1602,1602,1602,1602,892,1652,1652,1652,1652,892,1743,1743,892,1835,892,892,892,892,892,892,892,892,892,263,1681,1681,1681,921,1768,1768,921,921,921,921,921,921,921,921,921,263,1797,973,973,973,973,973,973,973,973,973,263,1057,1057,1057,1057,1057,1057,1057,263,1182,1182,1182,1182,1182,1182,263,1333,1333,1333,1333,263,1461,1461,1461,263,1524,263,263,263,263,263,263,263,263,263,263,263,35,1611,1611,1611,1611,1611,901,1661,1661,1661,901,1752,1752,901,901,901,901,901,901,901,901,901,272,1690,1690,1690,930,1776,930,930,930,930,930,930,930,930,930,272,1803,982,982,982,982,982,982,982,982,272,1066,1066,1066,1066,1066,1066,1066,272,1191,1191,1191,1191,1191,272,1342,1342,1342,1342,272,1470,1470,272,1530,272,272,272,272,272,272,272,272,272,272,272,35,1703,1703,945,1784,945,945,945,945,945,945,945,945,287,997,997,997,997,997,997,997,997,287,1081,1081,1081,1081,1081,1081,287,1206,1206,1206,1206,1206,287,1357,1357,1357,287,1483,1483,287,287,287,287,287,287,287,287,287,287,287,35,1020,1020,1020,1020,1020,1020,1020,310,1104,1104,1104,1104,1104,1104,310,1229,1229,1229,1229,310,1378,1378,1378,310,1497,310,310,310,310,310,310,310,310,310,310,310,35,1136,1136,1136,1136,1136,342,1259,1259,1259,1259,342,1401,1401,342,1508,342,342,342,342,342,342,342,342,342,342,35,1293,1293,1293,385,1424,1424,385,385,385,385,385,385,385,385,385,385,385,35,1443,440,440,440,440,440,440,440,440,440,440,35,508,508,508,508,508,508,508,508,508,35,590,590,590,590,590,590,590,35,677,677,677,677,677,677,35,757,757,757,757,35,819,819,819,35,854,35,35,35,35,35,35,35,35,35,35,35,35,35,7,1616,1616,1616,1616,906,1666,1666,1666,906,1756,906,906,906,906,906,906,906,906,906,277,1695,1695,935,1779,935,935,935,935,935,935,935,935,277,987,987,987,987,987,987,987,987,277,1071,1071,1071,1071,1071,1071,277,1196,1196,1196,1196,1196,277,1347,1347,1347,277,1475,1475,277,277,277,277,277,277,277,277,277,277,277,40,1707,1707,950,950,950,950,950,950,950,950,950,292,1002,1002,1002,1002,1002,1002,1002,292,1086,1086,1086,1086,1086,1086,292,1211,1211,1211,1211,292,1362,1362,1362,292,1487,292,292,292,292,292,292,292,292,292,292,292,40,1025,1025,1025,1025,1025,1025,1025,315,1109,1109,1109,1109,1109,315,1234,1234,1234,1234,315,1383,1383,315,1500,315,315,315,315,315,315,315,315,315,315,40,1141,1141,1141,1141,1141,347,1264,1264,1264,347,1406,1406,347,347,347,347,347,347,347,347,347,347,347,40,1298,1298,1298,390,1428,390,390,390,390,390,390,390,390,390,390,40,1446,445,445,445,445,445,445,445,445,445,445,40,513,513,513,513,513,513,513,513,40,595,595,595,595,595,595,595,40,682,682,682,682,682,40,762,762,762,762,40,824,824,40,857,40,40,40,40,40,40,40,40,40,40,40,40,40,7,1712,957,957,957,957,957,957,957,957,299,1009,1009,1009,1009,1009,1009,1009,299,1093,1093,1093,1093,1093,299,1218,1218,1218,1218,299,1369,1369,299,1491,299,299,299,299,299,299,299,299,299,299,47,1032,1032,1032,1032,1032,1032,322,1116,1116,1116,1116,1116,322,1241,1241,1241,322,1389,1389,322,322,322,322,322,322,322,322,322,322,322,47,1148,1148,1148,1148,354,1271,1271,1271,354,1411,354,354,354,354,354,354,354,354,354,354,47,1305,1305,397,1432,397,397,397,397,397,397,397,397,397,397,47,452,452,452,452,452,452,452,452,452,47,520,520,520,520,520,520,520,520,47,602,602,602,602,602,602,47,689,689,689,689,689,47,769,769,769,47,830,830,47,47,47,47,47,47,47,47,47,47,47,47,47,7,1040,1040,1040,1040,1040,1040,330,1124,1124,1124,1124,330,1249,1249,1249,330,1394,330,330,330,330,330,330,330,330,330,330,55,1156,1156,1156,1156,362,1278,1278,362,1415,362,362,362,362,362,362,362,362,362,362,55,1311,1311,405,405,405,405,405,405,405,405,405,405,55,460,460,460,460,460,460,460,460,460,55,528,528,528,528,528,528,528,55,610,610,610,610,610,610,55,697,697,697,697,55,777,777,777,55,835,55,55,55,55,55,55,55,55,55,55,55,55,55,7,1166,1166,1166,372,1285,1285,372,372,372,372,372,372,372,372,372,372,65,1317,415,415,415,415,415,415,415,415,415,415,65,470,470,470,470,470,470,470,470,65,538,538,538,538,538,538,538,65,620,620,620,620,620,65,707,707,707,707,65,785,785,65,840,65,65,65,65,65,65,65,65,65,65,65,65,7,1322,426,426,426,426,426,426,426,426,426,76,481,481,481,481,481,481,481,481,76,549,549,549,549,549,549,76,631,631,631,631,631,76,717,717,717,76,792,792,76,76,76,76,76,76,76,76,76,76,76,76,76,7,493,493,493,493,493,493,493,88,561,561,561,561,561,561,88,643,643,643,643,88,726,726,726,88,798,88,88,88,88,88,88,88,88,88,88,88,88,7,575,575,575,575,575,102,655,655,655,655,102,735,735,102,804,102,102,102,102,102,102,102,102,102,102,102,102,7,666,666,666,117,743,743,117,117,117,117,117,117,117,117,117,117,117,117,7,750,133,133,133,133,133,133,133,133,133,133,133,133,7,150,150,150,150,150,150,150,150,150,150,7,168,168,168,168,168,168,168,168,168,7,188,188,188,188,188,188,188,7,207,207,207,207,207,207,7,223,223,223,223,7,236,236,236,7,246,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1921,1921,1921,1860,1922,1860,1860,1860,1860,1860,1860,1860,1538,1923,1861,1861,1861,1861,1861,1861,1538,1873,1873,1873,1873,1873,1538,1897,1897,1897,1538,1917,1917,1538,1538,1538,1538,1538,1538,1538,1538,1538,862,1862,1862,1862,1862,1862,1862,1539,1874,1874,1874,1874,1539,1898,1898,1898,1539,1918,1539,1539,1539,1539,1539,1539,1539,1539,862,1879,1879,1879,1879,1548,1904,1904,1548,1920,1548,1548,1548,1548,1548,1548,1548,1548,862,1912,1912,1572,1572,1572,1572,1572,1572,1572,1572,862,1622,1622,1622,1622,1622,1622,1622,862,1714,1714,1714,1714,1714,862,1808,1808,1808,1808,862,1850,1850,862,1859,862,862,862,862,862,862,862,862,862,862,253,1863,1863,1863,1863,1863,1540,1875,1875,1875,1875,1540,1899,1899,1540,1919,1540,1540,1540,1540,1540,1540,1540,1540,863,1880,1880,1880,1549,1905,1905,1549,1549,1549,1549,1549,1549,1549,1549,863,1913,1573,1573,1573,1573,1573,1573,1573,1573,863,1623,1623,1623,1623,1623,1623,863,1715,1715,1715,1715,1715,863,1809,1809,1809,863,1851,1851,863,863,863,863,863,863,863,863,863,863,253,1885,1885,1885,1554,1909,1554,1554,1554,1554,1554,1554,1554,1554,868,1916,1578,1578,1578,1578,1578,1578,1578,868,1628,1628,1628,1628,1628,1628,868,1720,1720,1720,1720,868,1814,1814,1814,868,1855,868,868,868,868,868,868,868,868,868,868,253,1592,1592,1592,1592,1592,1592,1592,882,1642,1642,1642,1642,1642,882,1734,1734,1734,1734,882,1826,1826,882,1858,882,882,882,882,882,882,882,882,882,253,1671,1671,1671,1671,1671,911,1758,1758,1758,911,1839,1839,911,911,911,911,911,911,911,911,911,911,253,1787,1787,1787,963,1846,963,963,963,963,963,963,963,963,963,253,1849,1047,1047,1047,1047,1047,1047,1047,1047,1047,253,1172,1172,1172,1172,1172,1172,1172,253,1323,1323,1323,1323,1323,1323,253,1451,1451,1451,1451,253,1514,1514,1514,253,1535,253,253,253,253,253,253,253,253,253,253,253,253,30,1864,1864,1864,1864,1864,1541,1876,1876,1876,1541,1900,1900,1541,1541,1541,1541,1541,1541,1541,1541,864,1881,1881,1881,1550,1906,1550,1550,1550,1550,1550,1550,1550,1550,864,1914,1574,1574,1574,1574,1574,1574,1574,864,1624,1624,1624,1624,1624,1624,864,1716,1716,1716,1716,864,1810,1810,1810,864,1852,864,864,864,864,864,864,864,864,864,864,254,1886,1886,1555,1910,1555,1555,1555,1555,1555,1555,1555,869,1579,1579,1579,1579,1579,1579,1579,869,1629,1629,1629,1629,1629,869,1721,1721,1721,1721,869,1815,1815,869,1856,869,869,869,869,869,869,869,869,869,254,1593,1593,1593,1593,1593,1593,883,1643,1643,1643,1643,1643,883,1735,1735,1735,883,1827,1827,883,883,883,883,883,883,883,883,883,883,254,1672,1672,1672,1672,912,1759,1759,1759,912,1840,912,912,912,912,912,912,912,912,912,254,1788,1788,964,1847,964,964,964,964,964,964,964,964,964,254,1048,1048,1048,1048,1048,1048,1048,1048,254,1173,1173,1173,1173,1173,1173,1173,254,1324,1324,1324,1324,1324,254,1452,1452,1452,1452,254,1515,1515,254,1536,254,254,254,254,254,254,254,254,254,254,254,30,1890,1890,1559,1559,1559,1559,1559,1559,1559,1559,873,1583,1583,1583,1583,1583,1583,873,1633,1633,1633,1633,1633,873,1725,1725,1725,873,1819,1819,873,873,873,873,873,873,873,873,873,873,258,1597,1597,1597,1597,1597,1597,887,1647,1647,1647,1647,887,1738,1738,1738,887,1831,887,887,887,887,887,887,887,887,887,258,1676,1676,1676,1676,916,1763,1763,916,1843,916,916,916,916,916,916,916,916,916,258,1792,1792,968,968,968,968,968,968,968,968,968,258,1052,1052,1052,1052,1052,1052,1052,1052,258,1177,1177,1177,1177,1177,1177,258,1328,1328,1328,1328,1328,258,1456,1456,1456,258,1519,1519,258,258,258,258,258,258,258,258,258,258,258,258,30,1606,1606,1606,1606,1606,896,1656,1656,1656,1656,896,1747,1747,896,1836,896,896,896,896,896,896,896,896,896,267,1685,1685,1685,925,1771,1771,925,925,925,925,925,925,925,925,925,267,1799,977,977,977,977,977,977,977,977,977,267,1061,1061,1061,1061,1061,1061,1061,267,1186,1186,1186,1186,1186,1186,267,1337,1337,1337,1337,267,1465,1465,1465,267,1526,267,267,267,267,267,267,267,267,267,267,267,30,1698,1698,1698,940,1780,940,940,940,940,940,940,940,940,940,282,1805,992,992,992,992,992,992,992,992,282,1076,1076,1076,1076,1076,1076,1076,282,1201,1201,1201,1201,1201,282,1352,1352,1352,1352,282,1478,1478,282,1532,282,282,282,282,282,282,282,282,282,282,282,30,1015,1015,1015,1015,1015,1015,1015,1015,305,1099,1099,1099,1099,1099,1099,305,1224,1224,1224,1224,1224,305,1373,1373,1373,305,1492,1492,305,305,305,305,305,305,305,305,305,305,305,30,1131,1131,1131,1131,1131,1131,337,1254,1254,1254,1254,337,1396,1396,1396,337,1504,337,337,337,337,337,337,337,337,337,337,337,30,1288,1288,1288,1288,380,1419,1419,380,1511,380,380,380,380,380,380,380,380,380,380,30,1438,1438,435,435,435,435,435,435,435,435,435,435,435,30,503,503,503,503,503,503,503,503,503,30,585,585,585,585,585,585,585,585,30,672,672,672,672,672,672,30,752,752,752,752,752,30,814,814,814,30,849,849,30,30,30,30,30,30,30,30,30,30,30,30,30,30,8,1866,1867,1869,1871,1543,1868,1870,1872,1543,1902,1543,1543,1543,1543,1543,1543,1543,1543,866,1883,1883,1552,1908,1552,1552,1552,1552,1552,1552,1552,866,1576,1576,1576,1576,1576,1576,1576,866,1626,1626,1626,1626,1626,866,1718,1718,1718,1718,866,1812,1812,866,1854,866,866,866,866,866,866,866,866,866,256,1888,1888,1557,1557,1557,1557,1557,1557,1557,1557,871,1581,1581,1581,1581,1581,1581,871,1631,1631,1631,1631,1631,871,1723,1723,1723,871,1817,1817,871,871,871,871,871,871,871,871,871,871,256,1595,1595,1595,1595,1595,1595,885,1645,1645,1645,1645,885,1545,1546,1547,885,1829,885,885,885,885,885,885,885,885,885,256,1674,1674,1674,1674,914,1761,1761,914,1842,914,914,914,914,914,914,914,914,914,256,1790,1790,966,966,966,966,966,966,966,966,966,256,1050,1050,1050,1050,1050,1050,1050,1050,256,1175,1175,1175,1175,1175,1175,256,1326,1326,1326,1326,1326,256,1454,1454,1454,256,1517,1517,256,256,256,256,256,256,256,256,256,256,256,256,32,1892,1561,1561,1561,1561,1561,1561,1561,875,1585,1585,1585,1585,1585,1585,875,1635,1635,1635,1635,875,1727,1727,1727,875,1821,875,875,875,875,875,875,875,875,875,260,1599,1599,1599,1599,1599,889,1649,1649,1649,1649,889,1740,1740,889,1833,889,889,889,889,889,889,889,889,889,260,1678,1678,1678,918,1765,1765,918,918,918,918,918,918,918,918,918,260,1794,970,970,970,970,970,970,970,970,970,260,1054,1054,1054,1054,1054,1054,1054,260,1179,1179,1179,1179,1179,1179,260,1330,1330,1330,1330,260,1458,1458,1458,260,1521,260,260,260,260,260,260,260,260,260,260,260,32,1608,1608,1608,1608,1608,898,1658,1658,1658,898,1749,1749,898,898,898,898,898,898,898,898,898,269,1687,1687,1687,927,1773,927,927,927,927,927,927,927,927,927,269,1801,979,979,979,979,979,979,979,979,269,1063,1063,1063,1063,1063,1063,1063,269,1188,1188,1188,1188,1188,269,1339,1339,1339,1339,269,1467,1467,269,1528,269,269,269,269,269,269,269,269,269,269,269,32,1700,1700,942,1782,942,942,942,942,942,942,942,942,284,994,994,994,994,994,994,994,994,284,1078,1078,1078,1078,1078,1078,284,1203,1203,1203,1203,1203,284,1354,1354,1354,284,1480,1480,284,284,284,284,284,284,284,284,284,284,284,32,1017,1017,1017,1017,1017,1017,1017,307,1101,1101,1101,1101,1101,1101,307,1226,1226,1226,1226,307,1375,1375,1375,307,1494,307,307,307,307,307,307,307,307,307,307,307,32,1133,1133,1133,1133,1133,339,1256,1256,1256,1256,339,1398,1398,339,1506,339,339,339,339,339,339,339,339,339,339,32,1290,1290,1290,382,1421,1421,382,382,382,382,382,382,382,382,382,382,382,32,1440,437,437,437,437,437,437,437,437,437,437,32,505,505,505,505,505,505,505,505,505,32,587,587,587,587,587,587,587,32,674,674,674,674,674,674,32,754,754,754,754,32,816,816,816,32,851,32,32,32,32,32,32,32,32,32,32,32,32,32,8,1896,1565,1565,1565,1565,1565,1565,1565,879,1589,1589,1589,1589,1589,879,1639,1639,1639,1639,879,1731,1731,879,1825,879,879,879,879,879,879,879,879,879,264,1603,1603,1603,1603,1603,893,1653,1653,1653,893,1744,1744,893,893,893,893,893,893,893,893,893,264,1682,1682,1682,922,1769,922,922,922,922,922,922,922,922,922,264,1798,974,974,974,974,974,974,974,974,264,1058,1058,1058,1058,1058,1058,1058,264,1183,1183,1183,1183,1183,264,1334,1334,1334,1334,264,1462,1462,264,1525,264,264,264,264,264,264,264,264,264,264,264,36,1612,1612,1612,1612,902,1662,1662,1662,902,1753,902,902,902,902,902,902,902,902,902,273,1691,1691,931,1777,931,931,931,931,931,931,931,931,273,983,983,983,983,983,983,983,983,273,1067,1067,1067,1067,1067,1067,273,1192,1192,1192,1192,1192,273,1343,1343,1343,273,1471,1471,273,273,273,273,273,273,273,273,273,273,273,36,1704,1704,946,946,946,946,946,946,946,946,946,288,998,998,998,998,998,998,998,288,1082,1082,1082,1082,1082,1082,288,1207,1207,1207,1207,288,1358,1358,1358,288,1484,288,288,288,288,288,288,288,288,288,288,288,36,1021,1021,1021,1021,1021,1021,1021,311,1105,1105,1105,1105,1105,311,1230,1230,1230,1230,311,1379,1379,311,1498,311,311,311,311,311,311,311,311,311,311,36,1137,1137,1137,1137,1137,343,1260,1260,1260,343,1402,1402,343,343,343,343,343,343,343,343,343,343,343,36,1294,1294,1294,386,1425,386,386,386,386,386,386,386,386,386,386,36,1444,441,441,441,441,441,441,441,441,441,441,36,509,509,509,509,509,509,509,509,36,591,591,591,591,591,591,591,36,678,678,678,678,678,36,758,758,758,758,36,820,820,36,855,36,36,36,36,36,36,36,36,36,36,36,36,36,8,1617,1617,1617,1617,907,1667,1667,907,1757,907,907,907,907,907,907,907,907,278,1696,1696,936,936,936,936,936,936,936,936,936,278,988,988,988,988,988,988,988,278,1072,1072,1072,1072,1072,1072,278,1197,1197,1197,1197,278,1348,1348,1348,278,1476,278,278,278,278,278,278,278,278,278,278,278,41,1708,951,951,951,951,951,951,951,951,293,1003,1003,1003,1003,1003,1003,1003,293,1087,1087,1087,1087,1087,293,1212,1212,1212,1212,293,1363,1363,293,1488,293,293,293,293,293,293,293,293,293,293,41,1026,1026,1026,1026,1026,1026,316,1110,1110,1110,1110,1110,316,1235,1235,1235,316,1384,1384,316,316,316,316,316,316,316,316,316,316,316,41,1142,1142,1142,1142,348,1265,1265,1265,348,1407,348,348,348,348,348,348,348,348,348,348,41,1299,1299,391,1429,391,391,391,391,391,391,391,391,391,391,41,446,446,446,446,446,446,446,446,446,41,514,514,514,514,514,514,514,514,41,596,596,596,596,596,596,41,683,683,683,683,683,41,763,763,763,41,825,825,41,41,41,41,41,41,41,41,41,41,41,41,41,8,1713,958,958,958,958,958,958,958,958,300,1010,1010,1010,1010,1010,1010,300,1094,1094,1094,1094,1094,300,1219,1219,1219,300,1370,1370,300,300,300,300,300,300,300,300,300,300,300,48,1033,1033,1033,1033,1033,1033,323,1117,1117,1117,1117,323,1242,1242,1242,323,1390,323,323,323,323,323,323,323,323,323,323,48,1149,1149,1149,1149,355,1272,1272,355,1412,355,355,355,355,355,355,355,355,355,355,48,1306,1306,398,398,398,398,398,398,398,398,398,398,48,453,453,453,453,453,453,453,453,453,48,521,521,521,521,521,521,521,48,603,603,603,603,603,603,48,690,690,690,690,48,770,770,770,48,831,48,48,48,48,48,48,48,48,48,48,48,48,48,8,1041,1041,1041,1041,1041,331,1125,1125,1125,1125,331,1250,1250,331,1395,331,331,331,331,331,331,331,331,331,331,56,1157,1157,1157,363,1279,1279,363,363,363,363,363,363,363,363,363,363,56,1312,406,406,406,406,406,406,406,406,406,406,56,461,461,461,461,461,461,461,461,56,529,529,529,529,529,529,529,56,611,611,611,611,611,56,698,698,698,698,56,778,778,56,836,56,56,56,56,56,56,56,56,56,56,56,56,8,1167,1167,1167,373,1286,373,373,373,373,373,373,373,373,373,373,66,1318,416,416,416,416,416,416,416,416,416,66,471,471,471,471,471,471,471,471,66,539,539,539,539,539,539,66,621,621,621,621,621,66,708,708,708,66,786,786,66,66,66,66,66,66,66,66,66,66,66,66,66,8,427,427,427,427,427,427,427,427,427,77,482,482,482,482,482,482,482,77,550,550,550,550,550,550,77,632,632,632,632,77,718,718,718,77,793,77,77,77,77,77,77,77,77,77,77,77,77,8,494,494,494,494,494,494,494,89,562,562,562,562,562,89,644,644,644,644,89,727,727,89,799,89,89,89,89,89,89,89,89,89,89,89,89,8,576,576,576,576,576,103,656,656,656,103,736,736,103,103,103,103,103,103,103,103,103,103,103,103,8,667,667,667,118,744,118,118,118,118,118,118,118,118,118,118,118,118,8,751,134,134,134,134,134,134,134,134,134,134,134,8,151,151,151,151,151,151,151,151,151,151,8,169,169,169,169,169,169,169,169,8,189,189,189,189,189,189,189,8,208,208,208,208,208,8,224,224,224,224,8,237,237,8,247,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [1866,1867,1869,1871,1544,1878,1878,1544,1903,1544,1544,1544,1544,1544,1544,1544,867,1884,1884,1553,1553,1553,1553,1553,1553,1553,1553,867,1577,1577,1577,1577,1577,1577,867,1627,1627,1627,1627,1627,867,1719,1719,1719,867,1813,1813,867,867,867,867,867,867,867,867,867,867,257,1889,1558,1558,1558,1558,1558,1558,1558,872,1582,1582,1582,1582,1582,1582,872,1632,1632,1632,1632,872,1724,1724,1724,872,1818,872,872,872,872,872,872,872,872,872,257,1596,1596,1596,1596,1596,886,1646,1646,1646,1646,886,1737,1737,886,1830,886,886,886,886,886,886,886,886,886,257,1675,1675,1675,915,1762,1762,915,915,915,915,915,915,915,915,915,257,1791,967,967,967,967,967,967,967,967,967,257,1051,1051,1051,1051,1051,1051,1051,257,1176,1176,1176,1176,1176,1176,257,1327,1327,1327,1327,257,1455,1455,1455,257,1518,257,257,257,257,257,257,257,257,257,257,257,33,1893,1562,1562,1562,1562,1562,1562,1562,876,1586,1586,1586,1586,1586,876,1636,1636,1636,1636,876,1728,1728,876,1822,876,876,876,876,876,876,876,876,876,261,1600,1600,1600,1600,1600,890,1650,1650,1650,890,1741,1741,890,890,890,890,890,890,890,890,890,261,1679,1679,1679,919,1766,919,919,919,919,919,919,919,919,919,261,1795,971,971,971,971,971,971,971,971,261,1055,1055,1055,1055,1055,1055,1055,261,1180,1180,1180,1180,1180,261,1331,1331,1331,1331,261,1459,1459,261,1522,261,261,261,261,261,261,261,261,261,261,261,33,1609,1609,1609,1609,899,1659,1659,1659,899,1750,899,899,899,899,899,899,899,899,899,270,1688,1688,928,1774,928,928,928,928,928,928,928,928,270,980,980,980,980,980,980,980,980,270,1064,1064,1064,1064,1064,1064,270,1189,1189,1189,1189,1189,270,1340,1340,1340,270,1468,1468,270,270,270,270,270,270,270,270,270,270,270,33,1701,1701,943,943,943,943,943,943,943,943,943,285,995,995,995,995,995,995,995,285,1079,1079,1079,1079,1079,1079,285,1204,1204,1204,1204,285,1355,1355,1355,285,1481,285,285,285,285,285,285,285,285,285,285,285,33,1018,1018,1018,1018,1018,1018,1018,308,1102,1102,1102,1102,1102,308,1227,1227,1227,1227,308,1376,1376,308,1495,308,308,308,308,308,308,308,308,308,308,33,1134,1134,1134,1134,1134,340,1257,1257,1257,340,1399,1399,340,340,340,340,340,340,340,340,340,340,340,33,1291,1291,1291,383,1422,383,383,383,383,383,383,383,383,383,383,33,1441,438,438,438,438,438,438,438,438,438,438,33,506,506,506,506,506,506,506,506,33,588,588,588,588,588,588,588,33,675,675,675,675,675,33,755,755,755,755,33,817,817,33,852,33,33,33,33,33,33,33,33,33,33,33,33,33,9,1566,1566,1566,1566,1566,1566,880,1590,1590,1590,1590,1590,880,1640,1640,1640,880,1732,1732,880,880,880,880,880,880,880,880,880,265,1604,1604,1604,1604,894,1654,1654,1654,894,1745,894,894,894,894,894,894,894,894,894,265,1683,1683,923,1770,923,923,923,923,923,923,923,923,265,975,975,975,975,975,975,975,975,265,1059,1059,1059,1059,1059,1059,265,1184,1184,1184,1184,1184,265,1335,1335,1335,265,1463,1463,265,265,265,265,265,265,265,265,265,265,265,37,1613,1613,1613,1613,903,1663,1663,903,1754,903,903,903,903,903,903,903,903,274,1692,1692,932,932,932,932,932,932,932,932,932,274,984,984,984,984,984,984,984,274,1068,1068,1068,1068,1068,1068,274,1193,1193,1193,1193,274,1344,1344,1344,274,1472,274,274,274,274,274,274,274,274,274,274,274,37,1705,947,947,947,947,947,947,947,947,289,999,999,999,999,999,999,999,289,1083,1083,1083,1083,1083,289,1208,1208,1208,1208,289,1359,1359,289,1485,289,289,289,289,289,289,289,289,289,289,37,1022,1022,1022,1022,1022,1022,312,1106,1106,1106,1106,1106,312,1231,1231,1231,312,1380,1380,312,312,312,312,312,312,312,312,312,312,312,37,1138,1138,1138,1138,344,1261,1261,1261,344,1403,344,344,344,344,344,344,344,344,344,344,37,1295,1295,387,1426,387,387,387,387,387,387,387,387,387,387,37,442,442,442,442,442,442,442,442,442,37,510,510,510,510,510,510,510,510,37,592,592,592,592,592,592,37,679,679,679,679,679,37,759,759,759,37,821,821,37,37,37,37,37,37,37,37,37,37,37,37,37,9,1618,1618,1618,908,1668,1668,908,908,908,908,908,908,908,908,908,279,1697,937,937,937,937,937,937,937,937,279,989,989,989,989,989,989,989,279,1073,1073,1073,1073,1073,279,1198,1198,1198,1198,279,1349,1349,279,1477,279,279,279,279,279,279,279,279,279,279,42,1709,952,952,952,952,952,952,952,952,294,1004,1004,1004,1004,1004,1004,294,1088,1088,1088,1088,1088,294,1213,1213,1213,294,1364,1364,294,294,294,294,294,294,294,294,294,294,294,42,1027,1027,1027,1027,1027,1027,317,1111,1111,1111,1111,317,1236,1236,1236,317,1385,317,317,317,317,317,317,317,317,317,317,42,1143,1143,1143,1143,349,1266,1266,349,1408,349,349,349,349,349,349,349,349,349,349,42,1300,1300,392,392,392,392,392,392,392,392,392,392,42,447,447,447,447,447,447,447,447,447,42,515,515,515,515,515,515,515,42,597,597,597,597,597,597,42,684,684,684,684,42,764,764,764,42,826,42,42,42,42,42,42,42,42,42,42,42,42,42,9,959,959,959,959,959,959,959,301,1011,1011,1011,1011,1011,1011,301,1095,1095,1095,1095,301,1220,1220,1220,301,1371,301,301,301,301,301,301,301,301,301,301,49,1034,1034,1034,1034,1034,324,1118,1118,1118,1118,324,1243,1243,324,1391,324,324,324,324,324,324,324,324,324,324,49,1150,1150,1150,356,1273,1273,356,356,356,356,356,356,356,356,356,356,49,1307,399,399,399,399,399,399,399,399,399,399,49,454,454,454,454,454,454,454,454,49,522,522,522,522,522,522,522,49,604,604,604,604,604,49,691,691,691,691,49,771,771,49,832,49,49,49,49,49,49,49,49,49,49,49,49,9,1042,1042,1042,1042,1042,332,1126,1126,1126,332,1251,1251,332,332,332,332,332,332,332,332,332,332,57,1158,1158,1158,364,1280,364,364,364,364,364,364,364,364,364,364,57,1313,407,407,407,407,407,407,407,407,407,57,462,462,462,462,462,462,462,462,57,530,530,530,530,530,530,57,612,612,612,612,612,57,699,699,699,57,779,779,57,57,57,57,57,57,57,57,57,57,57,57,57,9,1168,1168,374,1287,374,374,374,374,374,374,374,374,374,67,417,417,417,417,417,417,417,417,417,67,472,472,472,472,472,472,472,67,540,540,540,540,540,540,67,622,622,622,622,67,709,709,709,67,787,67,67,67,67,67,67,67,67,67,67,67,67,9,428,428,428,428,428,428,428,428,78,483,483,483,483,483,483,483,78,551,551,551,551,551,78,633,633,633,633,78,719,719,78,794,78,78,78,78,78,78,78,78,78,78,78,78,9,495,495,495,495,495,495,90,563,563,563,563,563,90,645,645,645,90,728,728,90,90,90,90,90,90,90,90,90,90,90,90,9,577,577,577,577,104,657,657,657,104,737,104,104,104,104,104,104,104,104,104,104,104,104,9,668,668,119,745,119,119,119,119,119,119,119,119,119,119,119,9,135,135,135,135,135,135,135,135,135,135,135,9,152,152,152,152,152,152,152,152,152,9,170,170,170,170,170,170,170,170,9,190,190,190,190,190,190,9,209,209,209,209,209,9,225,225,225,9,238,238,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [1567,1567,1567,1569,1570,1571,881,1591,1591,1591,1591,881,1641,1641,1641,881,1733,881,881,881,881,881,881,881,881,881,266,1605,1605,1605,1605,895,1655,1655,895,1746,895,895,895,895,895,895,895,895,266,1684,1684,924,924,924,924,924,924,924,924,924,266,976,976,976,976,976,976,976,266,1060,1060,1060,1060,1060,1060,266,1185,1185,1185,1185,266,1336,1336,1336,266,1464,266,266,266,266,266,266,266,266,266,266,266,38,1614,1614,1614,904,1664,1664,904,904,904,904,904,904,904,904,904,275,1693,933,933,933,933,933,933,933,933,275,985,985,985,985,985,985,985,275,1069,1069,1069,1069,1069,275,1194,1194,1194,1194,275,1345,1345,275,1473,275,275,275,275,275,275,275,275,275,275,38,1568,948,948,948,948,948,948,948,948,290,1000,1000,1000,1000,1000,1000,290,1084,1084,1084,1084,1084,290,1209,1209,1209,290,1360,1360,290,290,290,290,290,290,290,290,290,290,290,38,1023,1023,1023,1023,1023,1023,313,1107,1107,1107,1107,313,1232,1232,1232,313,1381,313,313,313,313,313,313,313,313,313,313,38,1139,1139,1139,1139,345,1262,1262,345,1404,345,345,345,345,345,345,345,345,345,345,38,1296,1296,388,388,388,388,388,388,388,388,388,388,38,443,443,443,443,443,443,443,443,443,38,511,511,511,511,511,511,511,38,593,593,593,593,593,593,38,680,680,680,680,38,760,760,760,38,822,38,38,38,38,38,38,38,38,38,38,38,38,38,10,1619,1619,1619,909,1669,909,909,909,909,909,909,909,909,280,1621,938,938,938,938,938,938,938,938,280,990,990,990,990,990,990,280,1074,1074,1074,1074,1074,280,1199,1199,1199,280,1350,1350,280,280,280,280,280,280,280,280,280,280,280,43,953,953,953,953,953,953,953,295,1005,1005,1005,1005,1005,1005,295,1089,1089,1089,1089,295,1214,1214,1214,295,1365,295,295,295,295,295,295,295,295,295,295,43,1028,1028,1028,1028,1028,318,1112,1112,1112,1112,318,1237,1237,318,1386,318,318,318,318,318,318,318,318,318,318,43,1144,1144,1144,350,1267,1267,350,350,350,350,350,350,350,350,350,350,43,1301,393,393,393,393,393,393,393,393,393,393,43,448,448,448,448,448,448,448,448,43,516,516,516,516,516,516,516,43,598,598,598,598,598,43,685,685,685,685,43,765,765,43,827,43,43,43,43,43,43,43,43,43,43,43,43,10,960,960,960,960,960,960,960,302,1012,1012,1012,1012,1012,302,1096,1096,1096,1096,302,1221,1221,302,1372,302,302,302,302,302,302,302,302,302,302,50,1035,1035,1035,1035,1035,325,1119,1119,1119,325,1244,1244,325,325,325,325,325,325,325,325,325,325,50,1151,1151,1151,357,1274,357,357,357,357,357,357,357,357,357,357,50,1308,400,400,400,400,400,400,400,400,400,50,455,455,455,455,455,455,455,455,50,523,523,523,523,523,523,50,605,605,605,605,605,50,692,692,692,50,772,772,50,50,50,50,50,50,50,50,50,50,50,50,50,10,1043,1043,1043,1043,333,1127,1127,1127,333,1252,333,333,333,333,333,333,333,333,333,333,58,1159,1159,365,1281,365,365,365,365,365,365,365,365,365,58,408,408,408,408,408,408,408,408,408,58,463,463,463,463,463,463,463,58,531,531,531,531,531,531,58,613,613,613,613,58,700,700,700,58,780,58,58,58,58,58,58,58,58,58,58,58,58,10,1169,1169,375,375,375,375,375,375,375,375,375,375,68,418,418,418,418,418,418,418,418,68,473,473,473,473,473,473,473,68,541,541,541,541,541,68,623,623,623,623,68,710,710,68,788,68,68,68,68,68,68,68,68,68,68,68,68,10,429,429,429,429,429,429,429,429,79,484,484,484,484,484,484,79,552,552,552,552,552,79,634,634,634,79,720,720,79,79,79,79,79,79,79,79,79,79,79,79,10,496,496,496,496,496,496,91,564,564,564,564,91,646,646,646,91,729,91,91,91,91,91,91,91,91,91,91,91,91,10,578,578,578,578,105,658,658,105,738,105,105,105,105,105,105,105,105,105,105,105,10,669,669,120,120,120,120,120,120,120,120,120,120,120,120,10,136,136,136,136,136,136,136,136,136,136,10,153,153,153,153,153,153,153,153,153,10,171,171,171,171,171,171,171,10,191,191,191,191,191,191,10,210,210,210,210,10,226,226,226,10,239,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [1620,1620,910,1670,910,910,910,910,910,910,910,910,281,939,939,939,939,939,939,939,281,991,991,991,991,991,991,281,1075,1075,1075,1075,281,1200,1200,1200,281,1351,281,281,281,281,281,281,281,281,281,281,44,954,954,954,954,954,954,954,296,1006,1006,1006,1006,1006,296,1090,1090,1090,1090,296,1215,1215,296,1366,296,296,296,296,296,296,296,296,296,296,44,1029,1029,1029,1029,1029,319,1113,1113,1113,319,1238,1238,319,319,319,319,319,319,319,319,319,319,44,1145,1145,1145,351,1268,351,351,351,351,351,351,351,351,351,351,44,1302,394,394,394,394,394,394,394,394,394,44,449,449,449,449,449,449,449,449,44,517,517,517,517,517,517,44,599,599,599,599,599,44,686,686,686,44,766,766,44,44,44,44,44,44,44,44,44,44,44,44,44,11,961,961,961,961,961,961,303,1013,1013,1013,1013,1013,303,1097,1097,1097,303,1222,1222,303,303,303,303,303,303,303,303,303,303,51,1036,1036,1036,1036,326,1120,1120,1120,326,1245,326,326,326,326,326,326,326,326,326,326,51,1152,1152,358,1275,358,358,358,358,358,358,358,358,358,51,401,401,401,401,401,401,401,401,401,51,456,456,456,456,456,456,456,51,524,524,524,524,524,524,51,606,606,606,606,51,693,693,693,51,773,51,51,51,51,51,51,51,51,51,51,51,51,11,1044,1044,1044,1044,334,1128,1128,334,1253,334,334,334,334,334,334,334,334,334,59,1160,1160,366,366,366,366,366,366,366,366,366,366,59,409,409,409,409,409,409,409,409,59,464,464,464,464,464,464,464,59,532,532,532,532,532,59,614,614,614,614,59,701,701,59,781,59,59,59,59,59,59,59,59,59,59,59,59,11,1170,376,376,376,376,376,376,376,376,376,69,419,419,419,419,419,419,419,419,69,474,474,474,474,474,474,69,542,542,542,542,542,69,624,624,624,69,711,711,69,69,69,69,69,69,69,69,69,69,69,69,11,430,430,430,430,430,430,430,80,485,485,485,485,485,485,80,553,553,553,553,80,635,635,635,80,721,80,80,80,80,80,80,80,80,80,80,80,80,11,497,497,497,497,497,92,565,565,565,565,92,647,647,92,730,92,92,92,92,92,92,92,92,92,92,92,11,579,579,579,106,659,659,106,106,106,106,106,106,106,106,106,106,106,106,11,670,121,121,121,121,121,121,121,121,121,121,121,11,137,137,137,137,137,137,137,137,137,137,11,154,154,154,154,154,154,154,154,11,172,172,172,172,172,172,172,11,192,192,192,192,192,11,211,211,211,211,11,227,227,11,240,11,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [962,962,962,962,962,962,304,1014,1014,1014,1014,304,1098,1098,1098,304,1223,304,304,304,304,304,304,304,304,304,304,52,1037,1037,1037,1037,327,1121,1121,327,1246,327,327,327,327,327,327,327,327,327,52,1153,1153,359,359,359,359,359,359,359,359,359,359,52,402,402,402,402,402,402,402,402,52,457,457,457,457,457,457,457,52,525,525,525,525,525,52,607,607,607,607,52,694,694,52,774,52,52,52,52,52,52,52,52,52,52,52,52,12,1045,1045,1045,335,1129,1129,335,335,335,335,335,335,335,335,335,335,60,1161,367,367,367,367,367,367,367,367,367,60,410,410,410,410,410,410,410,410,60,465,465,465,465,465,465,60,533,533,533,533,533,60,615,615,615,60,702,702,60,60,60,60,60,60,60,60,60,60,60,60,12,1171,377,377,377,377,377,377,377,377,377,70,420,420,420,420,420,420,420,70,475,475,475,475,475,475,70,543,543,543,543,70,625,625,625,70,712,70,70,70,70,70,70,70,70,70,70,70,70,12,431,431,431,431,431,431,431,81,486,486,486,486,486,81,554,554,554,554,81,636,636,81,722,81,81,81,81,81,81,81,81,81,81,81,12,498,498,498,498,498,93,566,566,566,93,648,648,93,93,93,93,93,93,93,93,93,93,93,93,12,580,580,580,107,660,107,107,107,107,107,107,107,107,107,107,107,12,671,122,122,122,122,122,122,122,122,122,122,122,12,138,138,138,138,138,138,138,138,138,12,155,155,155,155,155,155,155,155,12,173,173,173,173,173,173,12,193,193,193,193,193,12,212,212,212,12,228,228,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [1046,1046,1046,336,1130,336,336,336,336,336,336,336,336,336,61,1162,368,368,368,368,368,368,368,368,368,61,411,411,411,411,411,411,411,61,466,466,466,466,466,466,61,534,534,534,534,61,616,616,616,61,703,61,61,61,61,61,61,61,61,61,61,61,61,13,378,378,378,378,378,378,378,378,71,421,421,421,421,421,421,421,71,476,476,476,476,476,71,544,544,544,544,71,626,626,71,713,71,71,71,71,71,71,71,71,71,71,71,13,432,432,432,432,432,432,82,487,487,487,487,487,82,555,555,555,82,637,637,82,82,82,82,82,82,82,82,82,82,82,82,13,499,499,499,499,94,567,567,567,94,649,94,94,94,94,94,94,94,94,94,94,94,13,581,581,108,661,108,108,108,108,108,108,108,108,108,108,108,13,123,123,123,123,123,123,123,123,123,123,13,139,139,139,139,139,139,139,139,139,13,156,156,156,156,156,156,156,13,174,174,174,174,174,174,13,194,194,194,194,13,213,213,213,13,229,13,13,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [379,379,379,379,379,379,379,379,72,422,422,422,422,422,422,72,477,477,477,477,477,72,545,545,545,72,627,627,72,72,72,72,72,72,72,72,72,72,72,72,14,433,433,433,433,433,433,83,488,488,488,488,83,556,556,556,83,638,83,83,83,83,83,83,83,83,83,83,83,14,500,500,500,500,95,568,568,95,650,95,95,95,95,95,95,95,95,95,95,95,14,582,582,109,109,109,109,109,109,109,109,109,109,109,14,124,124,124,124,124,124,124,124,124,124,14,140,140,140,140,140,140,140,140,14,157,157,157,157,157,157,157,14,175,175,175,175,175,14,195,195,195,195,14,214,214,14,230,14,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [434,434,434,434,434,84,489,489,489,489,84,557,557,84,639,84,84,84,84,84,84,84,84,84,84,84,15,501,501,501,96,569,569,96,96,96,96,96,96,96,96,96,96,96,15,583,110,110,110,110,110,110,110,110,110,110,110,15,125,125,125,125,125,125,125,125,125,15,141,141,141,141,141,141,141,141,15,158,158,158,158,158,158,15,176,176,176,176,176,15,196,196,196,15,215,215,15,15,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [502,502,502,97,570,97,97,97,97,97,97,97,97,97,97,97,16,584,111,111,111,111,111,111,111,111,111,111,16,126,126,126,126,126,126,126,126,126,16,142,142,142,142,142,142,142,16,159,159,159,159,159,159,16,177,177,177,177,16,197,197,197,16,216,16,16,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [112,112,112,112,112,112,112,112,112,112,17,127,127,127,127,127,127,127,127,17,143,143,143,143,143,143,143,17,160,160,160,160,160,17,178,178,178,178,17,198,198,17,217,17,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [128,128,128,128,128,128,128,128,18,144,144,144,144,144,144,18,161,161,161,161,161,18,179,179,179,18,199,199,18,18,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [145,145,145,145,145,145,19,162,162,162,162,19,180,180,180,19,200,19,19,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [163,163,163,163,20,181,181,20,201,20,20,20,20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [182,182,21,21,21,21,21,21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,23,23,23,23,23,0]
  | 26 => [24,24,24,24,24,24,24,24,24,0]
  | 27 => [25,25,25,25,25,25,25,0]
  | 28 => [26,26,26,26,26,26,0]
  | 29 => [27,27,27,27,0]
  | 30 => [28,28,28,0]
  | 31 => [29,0]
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
  | 45 => [0]
  | 46 => [0]
  | 47 => [0]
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
  | 88 => []
  | 89 => []
  | 90 => []
  | 91 => []
  | 92 => []
  | 93 => []
  | 94 => [0]
  | _ => []


end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock2 : gateBlock 2=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock3 : gateBlock 3=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock4 : gateBlock 4=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock5 : gateBlock 5=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock6 : gateBlock 6=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock7 : gateBlock 7=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock8 : gateBlock 8=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock9 : gateBlock 9=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock10 : gateBlock 10=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock11 : gateBlock 11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock12 : gateBlock 12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock13 : gateBlock 13=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock65 : gateBlock 65=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock66 : gateBlock 66=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock67 : gateBlock 67=true := by decide +kernel

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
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

private theorem gateBlocks_9_18 (b : ℕ) (low : 9 ≤ b) (high : b < 18) : gateBlock b=true := by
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

private theorem gateBlocks_0_18 (b : ℕ) (low : 0 ≤ b) (high : b < 18) : gateBlock b=true := by
  by_cases bound : b < 9
  · exact gateBlocks_0_9 b low bound
  · exact gateBlocks_9_18 b (by omega) high

private theorem gateBlocks_18_27 (b : ℕ) (low : 18 ≤ b) (high : b < 27) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock18
  · exact gateBlock19
  · exact gateBlock20
  · exact gateBlock21
  · exact gateBlock22
  · exact gateBlock23
  · exact gateBlock24
  · exact gateBlock25
  · exact gateBlock26

private theorem gateBlocks_27_37 (b : ℕ) (low : 27 ≤ b) (high : b < 37) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_18_37 (b : ℕ) (low : 18 ≤ b) (high : b < 37) : gateBlock b=true := by
  by_cases bound : b < 27
  · exact gateBlocks_18_27 b low bound
  · exact gateBlocks_27_37 b (by omega) high

private theorem gateBlocks_0_37 (b : ℕ) (low : 0 ≤ b) (high : b < 37) : gateBlock b=true := by
  by_cases bound : b < 18
  · exact gateBlocks_0_18 b low bound
  · exact gateBlocks_18_37 b (by omega) high

private theorem gateBlocks_37_46 (b : ℕ) (low : 37 ≤ b) (high : b < 46) : gateBlock b=true := by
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

private theorem gateBlocks_46_55 (b : ℕ) (low : 46 ≤ b) (high : b < 55) : gateBlock b=true := by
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

private theorem gateBlocks_37_55 (b : ℕ) (low : 37 ≤ b) (high : b < 55) : gateBlock b=true := by
  by_cases bound : b < 46
  · exact gateBlocks_37_46 b low bound
  · exact gateBlocks_46_55 b (by omega) high

private theorem gateBlocks_55_64 (b : ℕ) (low : 55 ≤ b) (high : b < 64) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock55
  · exact gateBlock56
  · exact gateBlock57
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62
  · exact gateBlock63

private theorem gateBlocks_64_74 (b : ℕ) (low : 64 ≤ b) (high : b < 74) : gateBlock b=true := by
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

private theorem gateBlocks_55_74 (b : ℕ) (low : 55 ≤ b) (high : b < 74) : gateBlock b=true := by
  by_cases bound : b < 64
  · exact gateBlocks_55_64 b low bound
  · exact gateBlocks_64_74 b (by omega) high

private theorem gateBlocks_37_74 (b : ℕ) (low : 37 ≤ b) (high : b < 74) : gateBlock b=true := by
  by_cases bound : b < 55
  · exact gateBlocks_37_55 b low bound
  · exact gateBlocks_55_74 b (by omega) high

private theorem gateBlocks_0_74 (b : ℕ) (low : 0 ≤ b) (high : b < 74) : gateBlock b=true := by
  by_cases bound : b < 37
  · exact gateBlocks_0_37 b low bound
  · exact gateBlocks_37_74 b (by omega) high

private theorem gateBlocks_74_83 (b : ℕ) (low : 74 ≤ b) (high : b < 83) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock74
  · exact gateBlock75
  · exact gateBlock76
  · exact gateBlock77
  · exact gateBlock78
  · exact gateBlock79
  · exact gateBlock80
  · exact gateBlock81
  · exact gateBlock82

private theorem gateBlocks_83_92 (b : ℕ) (low : 83 ≤ b) (high : b < 92) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock83
  · exact gateBlock84
  · exact gateBlock85
  · exact gateBlock86
  · exact gateBlock87
  · exact gateBlock88
  · exact gateBlock89
  · exact gateBlock90
  · exact gateBlock91

private theorem gateBlocks_74_92 (b : ℕ) (low : 74 ≤ b) (high : b < 92) : gateBlock b=true := by
  by_cases bound : b < 83
  · exact gateBlocks_74_83 b low bound
  · exact gateBlocks_83_92 b (by omega) high

private theorem gateBlocks_92_101 (b : ℕ) (low : 92 ≤ b) (high : b < 101) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock92
  · exact gateBlock93
  · exact gateBlock94
  · exact gateBlock95
  · exact gateBlock96
  · exact gateBlock97
  · exact gateBlock98
  · exact gateBlock99
  · exact gateBlock100

private theorem gateBlocks_101_111 (b : ℕ) (low : 101 ≤ b) (high : b < 111) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_92_111 (b : ℕ) (low : 92 ≤ b) (high : b < 111) : gateBlock b=true := by
  by_cases bound : b < 101
  · exact gateBlocks_92_101 b low bound
  · exact gateBlocks_101_111 b (by omega) high

private theorem gateBlocks_74_111 (b : ℕ) (low : 74 ≤ b) (high : b < 111) : gateBlock b=true := by
  by_cases bound : b < 92
  · exact gateBlocks_74_92 b low bound
  · exact gateBlocks_92_111 b (by omega) high

private theorem gateBlocks_111_120 (b : ℕ) (low : 111 ≤ b) (high : b < 120) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock111
  · exact gateBlock112
  · exact gateBlock113
  · exact gateBlock114
  · exact gateBlock115
  · exact gateBlock116
  · exact gateBlock117
  · exact gateBlock118
  · exact gateBlock119

private theorem gateBlocks_120_129 (b : ℕ) (low : 120 ≤ b) (high : b < 129) : gateBlock b=true := by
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

private theorem gateBlocks_111_129 (b : ℕ) (low : 111 ≤ b) (high : b < 129) : gateBlock b=true := by
  by_cases bound : b < 120
  · exact gateBlocks_111_120 b low bound
  · exact gateBlocks_120_129 b (by omega) high

private theorem gateBlocks_129_138 (b : ℕ) (low : 129 ≤ b) (high : b < 138) : gateBlock b=true := by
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

private theorem gateBlocks_138_148 (b : ℕ) (low : 138 ≤ b) (high : b < 148) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_129_148 (b : ℕ) (low : 129 ≤ b) (high : b < 148) : gateBlock b=true := by
  by_cases bound : b < 138
  · exact gateBlocks_129_138 b low bound
  · exact gateBlocks_138_148 b (by omega) high

private theorem gateBlocks_111_148 (b : ℕ) (low : 111 ≤ b) (high : b < 148) : gateBlock b=true := by
  by_cases bound : b < 129
  · exact gateBlocks_111_129 b low bound
  · exact gateBlocks_129_148 b (by omega) high

private theorem gateBlocks_74_148 (b : ℕ) (low : 74 ≤ b) (high : b < 148) : gateBlock b=true := by
  by_cases bound : b < 111
  · exact gateBlocks_74_111 b low bound
  · exact gateBlocks_111_148 b (by omega) high

private theorem gateBlocks_0_148 (b : ℕ) (low : 0 ≤ b) (high : b < 148) : gateBlock b=true := by
  by_cases bound : b < 74
  · exact gateBlocks_0_74 b low bound
  · exact gateBlocks_74_148 b (by omega) high

private theorem gateBlocks_148_157 (b : ℕ) (low : 148 ≤ b) (high : b < 157) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock148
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

private theorem gateBlocks_148_166 (b : ℕ) (low : 148 ≤ b) (high : b < 166) : gateBlock b=true := by
  by_cases bound : b < 157
  · exact gateBlocks_148_157 b low bound
  · exact gateBlocks_157_166 b (by omega) high

private theorem gateBlocks_166_175 (b : ℕ) (low : 166 ≤ b) (high : b < 175) : gateBlock b=true := by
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

private theorem gateBlocks_175_185 (b : ℕ) (low : 175 ≤ b) (high : b < 185) : gateBlock b=true := by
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

private theorem gateBlocks_166_185 (b : ℕ) (low : 166 ≤ b) (high : b < 185) : gateBlock b=true := by
  by_cases bound : b < 175
  · exact gateBlocks_166_175 b low bound
  · exact gateBlocks_175_185 b (by omega) high

private theorem gateBlocks_148_185 (b : ℕ) (low : 148 ≤ b) (high : b < 185) : gateBlock b=true := by
  by_cases bound : b < 166
  · exact gateBlocks_148_166 b low bound
  · exact gateBlocks_166_185 b (by omega) high

private theorem gateBlocks_185_194 (b : ℕ) (low : 185 ≤ b) (high : b < 194) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock185
  · exact gateBlock186
  · exact gateBlock187
  · exact gateBlock188
  · exact gateBlock189
  · exact gateBlock190
  · exact gateBlock191
  · exact gateBlock192
  · exact gateBlock193

private theorem gateBlocks_194_203 (b : ℕ) (low : 194 ≤ b) (high : b < 203) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock194
  · exact gateBlock195
  · exact gateBlock196
  · exact gateBlock197
  · exact gateBlock198
  · exact gateBlock199
  · exact gateBlock200
  · exact gateBlock201
  · exact gateBlock202

private theorem gateBlocks_185_203 (b : ℕ) (low : 185 ≤ b) (high : b < 203) : gateBlock b=true := by
  by_cases bound : b < 194
  · exact gateBlocks_185_194 b low bound
  · exact gateBlocks_194_203 b (by omega) high

private theorem gateBlocks_203_212 (b : ℕ) (low : 203 ≤ b) (high : b < 212) : gateBlock b=true := by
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

private theorem gateBlocks_212_222 (b : ℕ) (low : 212 ≤ b) (high : b < 222) : gateBlock b=true := by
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

private theorem gateBlocks_203_222 (b : ℕ) (low : 203 ≤ b) (high : b < 222) : gateBlock b=true := by
  by_cases bound : b < 212
  · exact gateBlocks_203_212 b low bound
  · exact gateBlocks_212_222 b (by omega) high

private theorem gateBlocks_185_222 (b : ℕ) (low : 185 ≤ b) (high : b < 222) : gateBlock b=true := by
  by_cases bound : b < 203
  · exact gateBlocks_185_203 b low bound
  · exact gateBlocks_203_222 b (by omega) high

private theorem gateBlocks_148_222 (b : ℕ) (low : 148 ≤ b) (high : b < 222) : gateBlock b=true := by
  by_cases bound : b < 185
  · exact gateBlocks_148_185 b low bound
  · exact gateBlocks_185_222 b (by omega) high

private theorem gateBlocks_222_231 (b : ℕ) (low : 222 ≤ b) (high : b < 231) : gateBlock b=true := by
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

private theorem gateBlocks_222_240 (b : ℕ) (low : 222 ≤ b) (high : b < 240) : gateBlock b=true := by
  by_cases bound : b < 231
  · exact gateBlocks_222_231 b low bound
  · exact gateBlocks_231_240 b (by omega) high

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

private theorem gateBlocks_249_259 (b : ℕ) (low : 249 ≤ b) (high : b < 259) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_240_259 (b : ℕ) (low : 240 ≤ b) (high : b < 259) : gateBlock b=true := by
  by_cases bound : b < 249
  · exact gateBlocks_240_249 b low bound
  · exact gateBlocks_249_259 b (by omega) high

private theorem gateBlocks_222_259 (b : ℕ) (low : 222 ≤ b) (high : b < 259) : gateBlock b=true := by
  by_cases bound : b < 240
  · exact gateBlocks_222_240 b low bound
  · exact gateBlocks_240_259 b (by omega) high

private theorem gateBlocks_259_268 (b : ℕ) (low : 259 ≤ b) (high : b < 268) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock259
  · exact gateBlock260
  · exact gateBlock261
  · exact gateBlock262
  · exact gateBlock263
  · exact gateBlock264
  · exact gateBlock265
  · exact gateBlock266
  · exact gateBlock267

private theorem gateBlocks_268_278 (b : ℕ) (low : 268 ≤ b) (high : b < 278) : gateBlock b=true := by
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

private theorem gateBlocks_259_278 (b : ℕ) (low : 259 ≤ b) (high : b < 278) : gateBlock b=true := by
  by_cases bound : b < 268
  · exact gateBlocks_259_268 b low bound
  · exact gateBlocks_268_278 b (by omega) high

private theorem gateBlocks_278_287 (b : ℕ) (low : 278 ≤ b) (high : b < 287) : gateBlock b=true := by
  interval_cases b
  · exact gateBlock278
  · exact gateBlock279
  · exact gateBlock280
  · exact gateBlock281
  · exact gateBlock282
  · exact gateBlock283
  · exact gateBlock284
  · exact gateBlock285
  · exact gateBlock286

private theorem gateBlocks_287_297 (b : ℕ) (low : 287 ≤ b) (high : b < 297) : gateBlock b=true := by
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

private theorem gateBlocks_278_297 (b : ℕ) (low : 278 ≤ b) (high : b < 297) : gateBlock b=true := by
  by_cases bound : b < 287
  · exact gateBlocks_278_287 b low bound
  · exact gateBlocks_287_297 b (by omega) high

private theorem gateBlocks_259_297 (b : ℕ) (low : 259 ≤ b) (high : b < 297) : gateBlock b=true := by
  by_cases bound : b < 278
  · exact gateBlocks_259_278 b low bound
  · exact gateBlocks_278_297 b (by omega) high

private theorem gateBlocks_222_297 (b : ℕ) (low : 222 ≤ b) (high : b < 297) : gateBlock b=true := by
  by_cases bound : b < 259
  · exact gateBlocks_222_259 b low bound
  · exact gateBlocks_259_297 b (by omega) high

private theorem gateBlocks_148_297 (b : ℕ) (low : 148 ≤ b) (high : b < 297) : gateBlock b=true := by
  by_cases bound : b < 222
  · exact gateBlocks_148_222 b low bound
  · exact gateBlocks_222_297 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 297) : gateBlock b=true := by
  by_cases bound : b < 148
  · exact gateBlocks_0_148 b low bound
  · exact gateBlocks_148_297 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1924 := hi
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 94 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 47 2 0 94

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 94 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 94 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=94) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 94 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 47 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
open ToroidalSide94Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 94)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=94 ∧ b*a/94 < width (gateData id).cap 0 0)
  | [],_ => false

def nextFirst : List ℕ → List ℕ
  | a::b::xs =>
    match xs.reverse with
    | [] => [a,b]
    | c::cs => a::c::b::cs
  | xs => xs

private theorem nextFirst_perm (s : List ℕ) : (nextFirst s).Perm s := by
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

def rootOK (s : List ℕ) (id : ℕ) : Bool :=
  canStart s.reverse id || canStart (nextFirst s) id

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
  (enum 46 b b (94-b)).map (b::·)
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first89 : cover (initial 89) (origins 89) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first90 : cover (initial 90) (origins 90) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first91 : cover (initial 91) (origins 91) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first92 : cover (initial 92) (origins 92) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first93 : cover (initial 93) (origins 93) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem first94 : cover (initial 94) (origins 94) = true := by decide +kernel
private theorem byFirst_2_13 (b : ℕ) (low : 2 ≤ b) (high : b < 13) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_13_25 (b : ℕ) (low : 13 ≤ b) (high : b < 25) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first23
  · exact first24

private theorem byFirst_2_25 (b : ℕ) (low : 2 ≤ b) (high : b < 25) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 13
  · exact byFirst_2_13 b low bound
  · exact byFirst_13_25 b (by omega) high

private theorem byFirst_25_36 (b : ℕ) (low : 25 ≤ b) (high : b < 36) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first25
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

private theorem byFirst_36_48 (b : ℕ) (low : 36 ≤ b) (high : b < 48) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first36
  · exact first37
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

private theorem byFirst_25_48 (b : ℕ) (low : 25 ≤ b) (high : b < 48) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 36
  · exact byFirst_25_36 b low bound
  · exact byFirst_36_48 b (by omega) high

private theorem byFirst_2_48 (b : ℕ) (low : 2 ≤ b) (high : b < 48) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 25
  · exact byFirst_2_25 b low bound
  · exact byFirst_25_48 b (by omega) high

private theorem byFirst_48_59 (b : ℕ) (low : 48 ≤ b) (high : b < 59) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52
  · exact first53
  · exact first54
  · exact first55
  · exact first56
  · exact first57
  · exact first58

private theorem byFirst_59_71 (b : ℕ) (low : 59 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first59
  · exact first60
  · exact first61
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70

private theorem byFirst_48_71 (b : ℕ) (low : 48 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 59
  · exact byFirst_48_59 b low bound
  · exact byFirst_59_71 b (by omega) high

private theorem byFirst_71_83 (b : ℕ) (low : 71 ≤ b) (high : b < 83) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first71
  · exact first72
  · exact first73
  · exact first74
  · exact first75
  · exact first76
  · exact first77
  · exact first78
  · exact first79
  · exact first80
  · exact first81
  · exact first82

private theorem byFirst_83_95 (b : ℕ) (low : 83 ≤ b) (high : b < 95) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first83
  · exact first84
  · exact first85
  · exact first86
  · exact first87
  · exact first88
  · exact first89
  · exact first90
  · exact first91
  · exact first92
  · exact first93
  · exact first94

private theorem byFirst_71_95 (b : ℕ) (low : 71 ≤ b) (high : b < 95) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 83
  · exact byFirst_71_83 b low bound
  · exact byFirst_83_95 b (by omega) high

private theorem byFirst_48_95 (b : ℕ) (low : 48 ≤ b) (high : b < 95) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 71
  · exact byFirst_48_71 b low bound
  · exact byFirst_71_95 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 95) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 48
  · exact byFirst_2_48 b low bound
  · exact byFirst_48_95 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [94,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  unfold rootOK at h
  have chosen : ∃w,w.Perm s ∧ canStart w id=true := by
    rcases Bool.or_eq_true_iff.mp h with deflt|alt
    · exact ⟨_,List.reverse_perm s,deflt⟩
    · exact ⟨_,nextFirst_perm s,alt⟩
  obtain ⟨w,ord,good⟩ := chosen
  refine ⟨_,ord,?_⟩
  clear h
  have h := good
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 94 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=94 ∧
      b*a/94 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide94Irreducible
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
namespace ToroidalSide94Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 94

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

end ToroidalSide94Strong
end

section
namespace ToroidalSide94Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 94 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [94,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[94,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [94,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide94Strong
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
namespace ToroidalSide94Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide94Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→94 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 94 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [94,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=94)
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
  change c.sum=94 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 94 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=94)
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

end ToroidalSide94Irreducible
end

section
namespace ToroidalSide94Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide94Strong
theorem shape94 (A : K→Finset K) (mass : (∑i,(A i).card)=94)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide94Irreducible
end
end ToroidalR8Vertical94

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical94.ToroidalSide94Irreducible.shape94
