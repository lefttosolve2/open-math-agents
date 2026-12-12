import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 80 by 80 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical80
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
namespace ToroidalSide80Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (80*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 80+15 ∧ 3*(3*t+4*q) ≤ 80+8 ∧ 3*p+2*(3*t+4*q) ≤ 80+1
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

end ToroidalSide80Strong
end

section
namespace ToroidalSide80Irreducible
open ToroidalSide80Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 80

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=80-r-2*p-3*t-4*q
  [80-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=80-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 80 ∧ (q=0 ∨ bound < 80*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 80*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 80*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((80*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(80*(e:ℤ)-a*x)+(b:ℤ)*(80*f-a*y)+(c:ℤ)*(80*g-a*p)+(d:ℤ)*(80*k-a*t)+(u:ℤ)*(80*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=80-(a+rest.sum)-2*p-3*t-4*q
  let x:=80-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 80 ∧ (q=0 ∨ bound < 80*u) := of_decide_eq_true ok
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
  have sc : 80*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((80*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 80*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 80*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [80-a,a,0,0,0]) : Wins (a::rest) [80,0,0,0,0] := by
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
  change Wins rest [80-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=80)
    (later : ∀ f : ℕ, f ≤ b*a/80 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [80,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 80-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 80*f ≤ b*a := by
    change score 4 b [80-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((80*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [80-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [80-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [80] [80,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,80,0,0,0] = true)

def cellsOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) : Bool :=
  (List.range (spanCells word)).all (fun l =>
    (List.range (width word (l%10) (l/10))).all (fun p => test p (l%10) (l/10)))

private theorem cellOK (word : ℕ) (test : ℕ→ℕ→ℕ→Bool) (ok : cellsOK word test=true)
    (p t q : ℕ) (fits : p < width word t q) : test p t q=true := by
  have ht : t < 10 ∧ t+10*q < spanCells word := by
    by_contra h
    simp only [width,if_neg h] at fits
    omega
  have all:=List.all_eq_true.mp ok (t+10*q) (List.mem_range.mpr ht.2)
  have rem : (t+10*q)%10=t := by omega
  have div : (t+10*q)/10=q := by omega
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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (10*(p+28*(t+10*q))))%1024)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (10*(p+28*(t+10*q))))%1024)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide80Irreducible

end

section
namespace ToroidalSide80Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,1,0),(1,1,2,0),(1,1,1,5),(1,1,8,0),(1,1,9,0),(1,1,1,6),(1,2,2,0),(1,1,10,0),(1,1,1,7),(1,1,7,0),(1,1,1,8),(1,1,1,4),(1,1,1,9),(1,2,3,0),(1,1,1,11),(1,1,1,10),(1,1,1,13),(1,3,0,0),(1,1,1,12),(1,1,6,0),(1,1,1,14),(1,1,11,0),(1,2,1,8),(1,2,1,9),(1,2,1,7),(1,2,1,11),(1,1,1,15),(1,3,2,0),(1,2,1,12),(1,2,1,10),(1,2,8,0),(1,2,6,0),(1,1,1,16),(1,1,12,0),(1,2,9,0),(1,2,1,5),(1,2,1,6),(1,1,2,6),(1,2,2,6),(1,2,10,0),(1,1,1,17),(1,1,2,8),(1,1,2,7),(1,2,7,0),(1,3,7,0),(1,2,1,13),(1,2,2,8),(1,1,2,5),(1,1,1,19),(1,2,3,5),(1,2,2,7),(1,2,3,12),(1,2,2,5),(1,1,1,18),(1,3,2,10),(1,2,1,4),(1,1,5,0),(1,1,2,10),(1,1,2,9),(1,1,13,0),(2,3,14,0),(1,2,1,14),(1,2,3,10),(1,2,3,8),(1,3,2,7),(1,3,2,5),(1,3,6,0),(2,3,16,0),(1,1,1,22),(1,1,1,20),(1,3,2,13),(1,3,2,8),(1,2,3,9),(1,3,2,6),(1,2,11,0),(2,3,18,0),(1,2,3,13),(1,3,2,15),(1,2,3,11),(1,3,2,11),(2,3,20,0),(1,2,1,15),(1,2,2,10),(1,3,2,12),(1,3,2,9),(1,3,3,8),(1,3,3,6),(1,3,8,0),(2,5,12,0),(2,3,13,0),(1,2,5,0),(1,1,4,0),(2,3,0,0),(2,3,22,0),(2,3,15,0),(320,640,800,0),(480,560,1,0),(1,2,2,14),(1,1,0,15),(1,1,1,23),(1,2,3,14),(1,1,1,29),(1,1,0,8),(1,3,3,10),(1,1,0,5),(1,1,0,4),(1,3,5,0),(2,5,14,0),(1,2,12,0),(19600,24500,115501,0),(18000,25200,124201,0),(19600,24500,116201,0),(2,3,12,0),(21,37,125,0),(20,38,93,0),(15,29,77,0),(10,26,58,0),(9,12,39,0),(10,20,50,0),(20,22,77,0),(27,42,103,0),(15,33,90,0),(7,12,24,0),(45,70,150,0),(10,20,35,0),(150,208,490,0),(84,97,286,0),(82,146,353,0),(39,68,149,0),(141,171,489,0),(25,60,120,0),(577,626,1829,0),(80,120,320,0),(206,289,717,0),(170,259,618,0),(98,148,294,0),(160,280,640,0),(135,186,412,0),(80,160,280,0),(92,110,1,0),(289,468,995,0),(118,236,401,0),(370,460,730,0),(308,416,546,0),(212,313,424,0),(660,834,1153,0),(436,636,760,0),(518,680,631,0),(360,560,400,0),(739,1155,1002,0),(564,790,471,0),(42,60,70,0),(289,440,427,0),(100,160,150,0),(250,450,378,0),(549,866,2196,0),(229,385,916,0),(681,1068,1738,0),(389,626,1167,0),(428,567,931,0),(872,1328,2150,0),(108,1,258,0),(541,681,1137,0),(646,798,1292,0),(627,827,1033,0),(1379,1711,2375,0),(1077,1558,1758,0),(1194,1582,1955,0),(275,345,485,0),(467,616,641,0),(1518,2520,1967,0),(48,80,1,0),(32,36,1,0),(140,200,300,0),(62,90,203,0),(49,78,159,0),(11,20,36,0),(68,102,1,0),(100,120,1,0),(133,172,246,0),(142,213,374,0),(70,84,1,0),(78,112,152,0),(200,280,460,0),(95,125,140,0),(246,328,492,0),(258,406,516,0),(32,46,64,0),(218,298,434,0),(41,65,82,0),(87,132,92,0),(148,262,225,0),(284,489,426,0),(74,148,123,0),(640,880,1200,0),(640,800,800,0),(463,597,1060,0),(880,1354,2189,0),(800,1440,2000,0),(240,240,600,0),(120,140,1,0),(400,480,800,0),(276,338,552,0),(160,1,400,0),(133,158,386,0),(204,272,566,0),(817,1003,1634,0),(22,27,32,0),(80,112,184,0),(56,84,137,0),(95,123,190,0),(64,93,122,0),(41,57,74,0),(79,116,153,0),(104,130,234,0),(674,784,1114,0),(232,296,464,0),(28,36,1,0),(444,702,1,0),(759,1241,1302,0),(2584,5788,1696,0),(402,962,148,0),(800,1040,1,0),(1945,5038,1220,0),(262,598,598,0),(48,61,32,0),(69,84,66,0),(20,26,9,0),(67,89,67,0),(20,25,20,0),(27,43,27,0),(1,2,1,16),(896,1408,64,12481),(2304,3584,64,31745),(1792,3136,1728,24961),(1,2,2,15),(1,1,1,27),(189,251,226,0),(116,145,99,0),(149,167,147,0),(191,298,220,0),(188,265,188,0),(113,282,102,0),(380,813,305,0),(3965,6760,65,52846),(2925,4290,65,36856),(4160,6760,5005,53236),(11895,21905,11245,152686),(5395,11765,5655,70006),(1,2,3,15),(4225,4225,11830,57526),(160,200,160,0),(535,584,535,0),(215,287,127,0),(145,190,145,0),(662,1008,363,0),(669,1842,1228,0),(422,1548,774,0),(240,1320,440,0),(19602,28314,66,230077),(12804,17820,66,146917),(19602,23958,66,212521),(14652,21978,8910,168169),(10032,17688,8580,118273),(8052,23364,9702,99793),(7326,18348,7260,87781),(19470,19470,49104,237931),(10890,66,28314,137677),(1,1,1,30),(1904,2231,1303,0),(296,341,302,0),(609,889,511,0),(584,2342,1042,0),(40401,53868,67,425920),(34304,39932,67,341433),(22177,25728,67,216880),(21172,28475,31825,220364),(75844,115709,56347,790869),(58826,105994,58558,632347),(1,2,2,12),(116714,291785,107736,1295178),(7705,19028,19028,92327),(26800,21976,61640,299625),(8856,54,33048,132029),(1,1,1,24),(193,218,79,0),(302,318,262,0),(465,610,195,0),(16,22,16,0),(52,130,94,0),(54,198,116,0),(49,160,87,0),(28,140,50,0),(10948,13464,7072,99757),(10064,14280,9656,95065),(21760,36856,13328,207673),(2576,3808,56,30241),(3136,9240,224,36961),(616,56,2072,8113),(1232,2464,4088,16177),(1,3,2,17),(960,1200,720,0),(817,945,817,0),(415,653,352,0),(1015,2243,1604,0),(426,1641,948,0),(480,1440,720,0),(480,2400,800,0),(491,2185,747,0),(146,1,492,0),(28773,37329,27117,240604),(33327,38088,33327,264892),(105018,153594,60789,876646),(87216,156699,70104,759001),(34155,84870,68931,337756),(14490,36087,28911,144211),(20532,25984,58,206075),(26912,33640,58,265409),(17052,29464,4756,180555),(4118,10846,522,43385),(1,3,2,16),(6768,22795,3384,91037),(423,47,2115,6238),(2538,5076,12455,37258),(4500,17064,36,85196),(1800,36,18648,37247),(1,1,1,21),(124,136,108,0),(89,121,84,0),(12,26,16,0),(68,183,94,0),(22,110,33,0),(53,232,86,0),(6860,7840,3920,49001),(12600,16310,7490,91841),(6930,10990,4900,52571),(1,2,2,9),(4200,9450,7840,37101),(1260,4270,2520,11551),(6510,19530,11690,58381),(2170,11060,4340,19251),(1440,1800,60,12721),(2880,3240,60,24301),(3000,4380,5160,27661),(4380,6000,3420,38581),(1,3,3,11),(200,650,400,2441),(250,850,750,3251),(600,50,2500,7381),(600,600,2450,7231),(200,300,850,2431),(550,50,2350,6941),(40,160,40,661),(480,1800,480,7081),(40,40,360,661),(120,240,1000,1941),(60,30,1440,1421),(470,535,412,0),(407,787,632,0),(286,688,344,0),(118,491,203,0),(127,459,177,0),(208,832,310,0),(32,281,95,0),(82360,89460,41251,506728),(89460,120416,60492,580213),(35855,98122,57368,283078),(1,3,3,9),(15691,66811,32234,129079),(26598,28892,41168,195301),(39432,57660,20088,301321),(6758,12214,4836,53569),(12586,28086,28086,111601),(1550,14260,26846,33526),(1166,53,4028,11953),(583,2332,2120,6229),(1166,1166,3869,11476),(1855,9805,9805,23851),(848,4399,5671,11926),(2173,53,7526,22456),(2173,2173,7367,21979),(5764,17072,5764,68158),(440,44,2816,5563),(3080,3080,19052,38035),(616,1540,4004,7939),(2288,14696,19756,37225),(2684,44,18260,36460),(3640,13580,35,54217),(455,35,7595,7570),(455,910,7595,7570),(455,455,7280,7255),(227,232,181,0),(46,62,46,0),(23,96,32,0),(43,186,62,0),(5,29,8,0),(83,306,102,0),(18,151,45,0),(5976,7344,4824,33697),(12960,22680,18144,83521),(8856,20664,12024,59185),(4104,17352,7416,29233),(4608,19152,7848,33481),(360,72,1656,3233),(1,1,0,6),(8192,10240,6144,52481),(3456,4992,4864,23425),(1536,10112,4352,12977),(448,616,56,3361),(56,560,560,841),(784,3080,3472,8065),(728,3472,3472,8233),(392,2856,1512,4145),(1400,8232,5488,15065),(48,48,288,497),(240,480,1248,2417),(240,240,1200,2321),(288,1632,2448,3745),(528,2304,3456,6385),(432,48,2304,4537),(48,432,336,601),(336,2640,2640,4609),(160,40,2000,1969),(160,160,1960,1929),(160,80,1880,1849),(360,1920,5760,5401),(120,40,1880,1857),(120,120,1840,1817),(656,818,559,0),(417,687,417,0),(340,981,327,0),(341,913,327,0),(368,1000,368,0),(39,471,157,0),(45,492,134,0),(32120,44165,40953,168631),(48180,59568,48837,237616),(71759,143518,80154,397048),(25696,93805,43873,155856),(23360,105339,39274,150746),(17155,54239,26280,104245),(146,73,584,1079),(5548,52560,24893,47013),(28842,33264,27984,154309),(17424,26136,26136,101641),(1,2,3,7),(4950,35442,14388,36541),(16896,88176,44088,123817),(1122,66,20394,20378),(11328,13983,2301,66907),(15104,64959,39530,114815),(13865,63720,42480,113576),(12626,60416,38173,108207),(649,15399,5133,8261),(9984,13624,52,68069),(1560,52,6240,12391),(4680,4680,18252,36415),(4680,2340,17524,34959),(3952,13208,23764,35673),(11128,34008,51012,96461),(10400,31512,51428,92457),(4316,52,17524,34966),(4316,4316,17160,34238),(3588,20696,18304,34217),(1612,13052,13052,19657),(3952,52,16432,32789),(855,45,7920,7883),(855,1710,7920,7883),(855,855,7605,7568),(4185,15885,47655,43471),(1935,7785,25290,21421),(1395,45,14850,14820),(1395,1395,14535,14505),(2160,15255,29430,28351),(114,296,133,0),(28,193,83,0),(25,187,79,0),(22,181,75,0),(1,2,3,6),(74,5032,1702,1777),(1406,12950,7178,11545),(17204,24208,24208,82417),(1768,11560,4760,11425),(3672,21488,14416,26929),(884,68,9248,9223),(680,11084,11084,10405),(62,2232,1922,1861),(1426,10912,4588,9487),(1240,8990,3038,8371),(6608,7168,56,33937),(1400,56,4424,8749),(56,2800,392,685),(1400,1400,4256,8413),(1232,5488,5768,9073),(1176,3920,4704,8233),(1120,3024,4984,7729),(1064,3696,4480,7897),(2632,56,8288,16483),(56,2632,392,691),(2296,10696,10696,16801),(2128,10360,10360,16465),(1232,56,3920,7753),(1064,10528,5264,8401),(1100,50,7700,7657),(1100,1100,7550,7507),(1100,550,7250,7207),(950,3400,8300,7351),(900,2750,7800,6901),(950,50,7250,7213),(950,950,7100,7063),(400,2750,4700,3901),(800,50,6800,6769),(18,111,29,0),(3,60,20,0),(5,43,21,0),(27,162,48,0),(36,183,61,0),(300,3300,1275,1801),(1350,7875,4275,7201),(1200,7950,3525,6751),(490,70,3290,3256),(210,2520,2520,2101),(2015,11505,3835,9491),(455,3575,1495,2666),(1625,10465,3055,8841),(120,2040,1020,961),(960,5880,2940,5401),(275,55,1485,1436),(55,550,385,336),(275,275,1430,1381),(1485,3135,9405,7921),(715,1540,5335,3906),(1375,2475,8525,7151),(495,55,2750,2706),(495,495,2695,2651),(880,3025,5610,5171),(825,2640,5830,5006),(220,55,1320,1281),(385,3025,3025,2641),(48,201,67,0),(1,55,5,0),(42,155,61,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x20a30e0000000092cd3d100000028c39049400020a30e4125160092cd3d14d55d928c39049459869c,0x0,0⟩,
  ⟨[3],0x13,0x0,0⟩,
  ⟨[4],0x10620a30e412516,0x8821f87800000000000000000000000000000000000000000000000000000000000c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x8418800000000314724b00000010620a30f0000851c92cd41300418828c39151618828c3904955d9,0x8761c00000000000000000000000000000000000000000000000000000000000086e1a86618000000000000000000000000000000000000000000000000000000085e168561484e120000000000000000000000000000000000000000000000000009c2709c270140501408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021184034000000000000000000000000000000000000000000000000000000000059164590d03400000000000000000000000000000000000000000000000000000340d0340d0340d03400000000000000000000000000000000000000000000000026098260982601405014050000000000000000000000000000000000000000000050140501405014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083e0e83432000000000000000000000000000000000000000000000000000000011044110440c832000000000000000000000000000000000000000000000000000dc370dc370dc320c8320000000000000000000000000000000000000000000000380e1b06c09826014050140500000000000000000000000000000000000000000380e01405014050140501405014050000000000000000000000000000000000e0380e01405014050140501405014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008320b000000000000000000000000000000000000000000000000000000000044110440d00e00000000000000000000000000000000000000000000000000000370dc370dc370c8320000000000000000000000000000000000000000000000000e0380e0380e0c8320c83200000000000000000000000000000000000000000000e0380e0380e014050140501405000000000000000000000000000000000000000e0380e0380e014050140501405014050000000000000000000000000000000380e0380e0380e0140501405014050140501405000000000000000000000000e0380e0380e0380e014050140501405014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082a098203400000000000000000000000000000000000000000000000000000000e83a0e83a0c80e000000000000000000000000000000000000000000000000000e83a0e83a0e80e0380e0000000000000000000000000000000000000000000000380e0380e0380e0380e0140500000000000000000000000000000000000000000380e0380e0380e0380e0140501405000000000000000000000000000000000000380e0380e0380e0380e01405014050140500000000000000000000000000000e0380e0380e0380e0380e01405014050140501405000000000000000000000380e0380e0380e0380e0380e01405014050140501405014050000000000000000380e0380e0380e0380e0380e014050140501405014050140501405000000000000000000000000000000000000000000000000000000081e068160480c040000000000000000000000000000000000000000000000000000c0300c0300c030000000000000000000000000000000000000000000000000000c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x4314800000000210724c0000000c520b34f0000841ca30e4120031882ce41251510828d3d14d5598,0x20200000000000000000000000000000000000000000000000000000000000000201801ff0000000000000000000000000000000000000000000000000000000001fe7f5fc7edfa0000000000000000000000000000000000000000000000000006c1b06c1b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e5f80000000000000000000000000000000000000000000000000000000000007ddf67d5f400000000000000000000000000000000000000000000000000001f37c9f17c1ef7b9ed0000000000000000000000000000000000000000000000001b06c1b06c1b020080200b00000000000000000000000000000000000000007b01b06c1b06c1b06c080200b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb7a8280000000000000000000000000000000000000000000000000000000001e91304c0a028000000000000000000000000000000000000000000000000000a4290a4290a4280a02800000000000000000000000000000000000000000002709c2709c2709c2702008020080000000000000000000000000000000000000005014050146b09c2709c080200802008000000000000000000000000000000000050140501408020080200802008020080200b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a1e7000000000000000000000000000000000000000000000000000000000000799e51642800000000000000000000000000000000000000000000000000000290a4290a4290a028000000000000000000000000000000000000000000000790290a4290a4290a4280a02800000000000000000000000000000000000000000140501405014050140502008020080000000000000000000000000000000000001405014050140501405020080200802008000000000000000000000000000000014050140501405014050200802008020080200800000000000000000000000000140501405014050140502008020080200802008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e3789e100000000000000000000000000000000000000000000000000000001304c1304c0a4050000000000000000000000000000000000000000000000000009826098260982801405000000000000000000000000000000000000000000026098260982609826014050140500000000000000000000000000000000000038050140501405014050140501405014080000000000000000000000000000000380501405014050140501405014050140802008000000000000000000000000003805014050140501405014050140501408020080200800000000000000000000038050140501405014050140501405014080200802008020080000000000000000000501405014050140501405014050140802008020080200802008000000000000000000000000000000000000000000000000000000000000781df77804000000000000000000000000000000000000000000000000007741e0781e0781e0100000000000000000000000000000000000000000000000000c0300c0300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x314700000000110620b0000000851ca30f0000431892cd4110021482cd3d14d50c728c390494598,0x1dc76dda0000000000000000000000000000000000000000000000000000000001d9761d7759d500000000000000000000000000000000000000000000000000000390e4570340d03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d400000000000000000000000000000000000000000000000000000000000074dd2745d0000000000000000000000000000000000000000000000000000000073dce735cc72dca0000000000000000000000000000000000000000000000000006419064190340d0340d0000000000000000000000000000000000000000001c906419064190640d0340d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000720420000000000000000000000000000000000000000000000000000000001c7719c510842000000000000000000000000000000000000000000000000000005816058160421084200000000000000000000000000000000000000000000006c1b06c1b06c1b02c0b02c0b00000000000000000000000000000000000000007101906419064190640b02c0b02c0d000000000000000000000000000000000080200802019064190641902c0b02c0d0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c3000000000000000000000000000000000000000000000000000000000000001c27042d000000000000000000000000000000000000000000000000000000010c4310dc00b42d000000000000000000000000000000000000000000000001bf0d4350d4350d42d0b42d0000000000000000000000000000000000000000001be06c1b06c1b06c1b0200b02c0b00000000000000000000000000000000000000080200802008020080200b02c0b02c0b0000000000000000000000000000001ac080200802008020080200b02c0b02c0b02c0b0000000000000000000000000000080200802008020080200b02c0b02c0b02c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5bc0000000000000000000000000000000000000000000000000000000001bb6e9b90a428000000000000000000000000000000000000000000000000006e04310c4310c280a02d0000000000000000000000000000000000000000001b76d8350d4350d4350a0280b42d0000000000000000000000000000000000000005014050142709c2709c080200802008000000000000000000000000000000000050140501408020080200802008020080200b0000000000000000000000000000050140501408020080200802008020080200b02c0b00000000000000000000000050140501408020080200802008020080200b02c0b02c0b000000000000000000050140501408020080200802008020080200b02c0b02c0b02c0b000000000000000000000000000000000000000000000000000000000000001b56d00400000000000000000000000000000000000000000000000000001b36c9b10781e010000000000000000000000000000000000000000000000006c00300c0300c0300c000000000000000000000000000000000000000000000006bc0300c0300c0300c030000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x21060000000000c51c900000004418828d00000214728c3d000110724c39049408624b390494598,0x6b9ad0000000000000000000000000000000000000000000000000000000000006b1ab6a9a90000000000000000000000000000000000000000000000000000000158560481104411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a869da60000000000000000000000000000000000000000000000000000000001a5691a3689a100000000000000000000000000000000000000000000000000000521483903c0f03c1200000000000000000000000000000000000000000000000020080200800f03c12048120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b0000000000000000000000000000000000000000000000000000000000006819f12c4b00000000000000000000000000000000000000000000000000000006799d6704b12c4b000000000000000000000000000000000000000000000000000e4390e4570340d0340f0000000000000000000000000000000000000000000000681a0681a0680d0340f03c0f000000000000000000000000000000000000019b0681a0681a0681a0340f03c0f03c0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006682c00000000000000000000000000000000000000000000000000000000004a1284a0b02c00000000000000000000000000000000000000000000000000000310c4310c42c0b02c00000000000000000000000000000000000000000000066419064190641902c0d0340d00000000000000000000000000000000000000006601906419064190640d0340d0340d0000000000000000000000000000000019702c0b02c0b02c0b02c2c0340d0340d0340d00000000000000000000000000000002c0b02c0b02c0b02c0d0340d0340d0340d0340f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000196000000000000000000000000000000000000000000000000000000000000655941082d00000000000000000000000000000000000000000000000000001931284a128350b42d000000000000000000000000000000000000000000000001920c4310c4310b42d0b42c00000000000000000000000000000000000000006441b06c1b06c1b06c2d02c0b02c0b0000000000000000000000000000000000002008020080201b06c1b02c0b02c0b02c0b00000000000000000000000000000002008020080200b02c0b02c0b02c0b02c0b0340d000000000000000000000000002008020080200b02c0b02c0b02c0b02c0b0340d0340d0000000000000000000002008020080200b02c0b02c0b02c0b02c0b0340d0340d0340d0000000000000000000000000000000000000000000000000000000000000000064010000000000000000000000000000000000000000000000000000000063d8e6358c010000000000000000000000000000000000000000000000000000300c0300c0300c040000000000000000000000000000000000000000000000018b0240902409024090000000004000000000000000000000000000000000000018a00c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0xc500000000004418800000000214724b0000010c624b3900000c620b34f45308520a34f453557,0x1896218700000000000000000000000000000000000000000000000000000000018604c1304c17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018500000000000000000000000000000000000000000000000000000000000061183609810000000000000000000000000000000000000000000000000000000600560441104411000000000000000000000000000000000000000000000000001244912411044110541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fd7e00000000000000000000000000000000000000000000000000000000017d5f17b5e97900000000000000000000000000000000000000000000000000000521485203c1204812000000000000000000000000000000000000000000000000200802008012048120481200000000000000000000000000000000000000000001c0701c0701c0481204812048110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000001781044100000000000000000000000000000000000000000000000000000005dc6a1a84110441000000000000000000000000000000000000000000000001760681a0681a0340d03c0f0000000000000000000000000000000000000000001750681a0681a0680d03c0f03c0f0000000000000000000000000000000000002d740681a0681a0681a03c0f03c0f03c0f00000000000000000000000000000002c0d0340d0340d0340d03c0f03c0f03c0f0481200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001735c82c00000000000000000000000000000000000000000000000000000005c45715c310b02c000000000000000000000000000000000000000000000000000c4310c4310c42c0b02c00000000000000000000000000000000000000000017006419064190642c0340d0340d000000000000000000000000000000000000016f0641906419064190b00d0340d0340d0000000000000000000000000000000000b02c0b02c0b02c0b0640d0340d0340d0340d00000000000000000000000000000b02c0b02c0b02c0b0340d0340d0340d0340d03c0f000000000000000000000000b02c0b02c0b02c0b0340d0340d0340d0340d03c0f03c0f000000000000000000000000000000000000000000000000000000000000000005b81000000000000000000000000000000000000000000000000000000000016d5b16b01004000000000000000000000000000000000000000000000000005a81e0781e07804010040000000000000000000000000000000000000000000005a40902409024090100401004000000000000000000000000000000000000016800c0300c0300c0300c00000000000000000000000000000000000000000000000000000000000c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x440000000000021470000000010c620a0000000841c930e0000851ca30f4530441c930e412516,0x16700000000000000000000000000000000000000000000000000000000000008c2b0ac2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005996500000000000000000000000000000000000000000000000000000000016404c1304c1700000000000000000000000000000000000000000000000000001631401304c1705c17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000162000000000000000000000000000000000000000000000000000000000000001615815f00000000000000000000000000000000000000000000000000000005795d0441104411000000000000000000000000000000000000000000000000001244912411044110541500000000000000000000000000000000000000000000007c1f07c1f04411054150541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014451000000000000000000000000000000000000000000000000000000000000570511445100000000000000000000000000000000000000000000000000000551545503c12048120000000000000000000000000000000000000000000000002008020080120481204812000000000000000000000000000000000000000056d5a0701c0701c04812048120481100000000000000000000000000000000000565580701c0701c04812048120481104411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c3d000000000000000000000000000000000000000000000000000000000156554410f43d00000000000000000000000000000000000000000000000000001540e43954c3d0f43d0000000000000000000000000000000000000000000005481a0681a0681a0340f03c0f00000000000000000000000000000000000000005441a0681a0681a0f40f03c0f03c0f0000000000000000000000000000000000b5401a0681a0681a0683d03c0f03c0f03c0f00000000000000000000000000000b0340d0340d0340d0346903c0f03c0f03c0f04812000000000000000000000000b0340d0340d0340d0340f03c0f03c0f03c0f0481204812000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000053d4e02404000000000000000000000000000000000000000000000000000014d0781e07804010040000000000000000000000000000000000000000000000014c0781e0781e0100401004000000000000000000000000000000000000000052c0300c0300c0300c040000000000000000000000000000000000000000000005280300c0300c0300c030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x30000000000011060000000000851c900000004318828d0000431892ce4120441882ce412516,0x14911c47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001480000000000000000000000000000000000000000000000000000000000000741d08c23000000000000000000000000000000000000000000000000000000051c1d08c2308c2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000519450000000000000000000000000000000000000000000000000000000001440541504c1300000000000000000000000000000000000000000000000000000501401504c1304c13000000000000000000000000000000000000000000000001431405004c1304c1305c1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036000000000000000000000000000000000000000000000000000000000000000360d8360000000000000000000000000000000000000000000000000000000508560481104411000000000000000000000000000000000000000000000000000701c0701104411044110000000000000000000000000000000000000000000005041f07c1f04411044110541500000000000000000000000000000000000001404fc1f07c1f0441104411054150541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000000000000000000000000000000000390f03c00000000000000000000000000000000000000000000000000000004f93d1543c0f03c0000000000000000000000000000000000000000000000013c080200802003c0f03c1200000000000000000000000000000000000000000013b08020080200800f03c1204812000000000000000000000000000000000004e93908020080200803c03c1204812048120000000000000000000000000000000340d034690701c0701c03c1204812048120481100000000000000000000000000340d0340f03c0f03c0f03c120481204812048110441100000000000000000000000000000000000000000000000000000000000000000001380000000000000000000000000000000000000000000000000000000000004dd360400400000000000000000000000000000000000000000000000000000004d5340780901004000000000000000000000000000000000000000000000000004cc1e0781e010040100400000000000000000000000000000000000000000013200c0300c0300c040000000000000000000000000000000000000000000004c53000c0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x20000000000000c400000000000414700000000214620b00000210728c39100314728d3d14d5,0x1a06800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330cc330000000000000000000000000000000000000000000000000000000000000cc3312048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c1705c1d00000000000000000000000000000000000000000000000000000000001705c1d0741d000000000000000000000000000000000000000000000000000012f05c1d0741d08c2300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b92d00000000000000000000000000000000000000000000000000000000012c0441505415000000000000000000000000000000000000000000000000000000013c150541505413000000000000000000000000000000000000000000000000000c030054150541304c1300000000000000000000000000000000000000000012b0c030054150541304c1304c13000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8360000000000000000000000000000000000000000000000000000000000000d8360d83600000000000000000000000000000000000000000000000000000200802004812048120000000000000000000000000000000000000000000004a81c0701c07012048120441100000000000000000000000000000000000000004a41c0701c0703c048120441104411000000000000000000000000000000000004a01c0701c0701c0481204411044110441100000000000000000000000000000f03c0f07c1f07c1f07c120441104411044110541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012704004000000000000000000000000000000000000000000000000000000000126494090100400000000000000000000000000000000000000000000000000001240781e010040100400000000000000000000000000000000000000000000000c0300c0300c04000000000000000000000000000000000000000000000001234880300c0300c03010000000000000000000000000000000000000000000001214800300c0300c0300c00000000000000000000000000000000000000000000000000000000000001004030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x10000000000021060000000011051c900000210624b35000210624c3d14d5,0x11f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c2b00000000000000000000000000000000000000000000000000000000000008c2b0ac2b000000000000000000000000000000000000000000000000000000008c2b0ac2b0e03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e00000000000000000000000000000000000000000000000000000000000004c1304c1300000000000000000000000000000000000000000000000000000000001304c1305c17000000000000000000000000000000000000000000000000000006404c1305c1705c170000000000000000000000000000000000000000000000005404c1305c1705c1705c1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004744f0000000000000000000000000000000000000000000000000000000000004704f13c4f000000000000000000000000000000000000000000000000000000046d1a04411044110000000000000000000000000000000000000000000000011907c1f07c11044110441500000000000000000000000000000000000000000011807c1f07c1f044110441505415000000000000000000000000000000000000011707c1f07c1f0441104415054150541500000000000000000000000000000045915450300c0300c01104415054150541504c130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400400000000000000000000000000000000000000000000000000000000000044c090100400000000000000000000000000000000000000000000000000000000781e02404010040000000000000000000000000000000000000000000000000300c0300c04000000000000000000000000000000000000000000000000004480300c0300c03010000000000000000000000000000000000000000000001114400300c0300c0300c00000000000000000000000000000000000000000000000000000040100c0300c030000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x10000000000000c40000000000c51880000010c620a30f00210624b390452,0x10f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330cc480000000000000000000000000000000000000000000000000000000000000cc48120480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001705c1d00000000000000000000000000000000000000000000000000000000001705c1d0741d000000000000000000000000000000000000000000000000000000005c1d0741d074230000000000000000000000000000000000000000000000000005c1d0741d0742308c23000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010e0000000000000000000000000000000000000000000000000000000000000010d19c6700000000000000000000000000000000000000000000000000000004310b04415054150000000000000000000000000000000000000000000000000007c1f07c150541505415000000000000000000000000000000000000000000000428300c030054150541504c130000000000000000000000000000000000000000424300c030054150541504c1304c130000000000000000000000000000000010841d0610040100150541504c1304c1304c17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000414040000000000000000000000000000000000000000000000000000000000004101001004000000000000000000000000000000000000000000000000000000040c1e02404010040000000000000000000000000000000000000000000000000300c0300c04000000000000000000000000000000000000000000000000000010200c0300c03010000000000000000000000000000000000000000000000004050000c0300c0300c040000000000000000000000000000000000000000000003fcfe00c0300c0300c0300000000000000000000000000000000000000000000000000000000000100c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x840000000000041870000000841c92cd0010c520a350413,0x11c4700000000000000000000000000000000000000000000000000000000000011c471986600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001942308c2300000000000000000000000000000000000000000000000000000001942308c230ac2b000000000000000000000000000000000000000000000000000002308c230ac2b0ac380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f4fc0000000000000000000000000000000000000000000000000000000000000541504c1300000000000000000000000000000000000000000000000000000fb1901504c1304c13000000000000000000000000000000000000000000000000fa1004004c1304c1304c170000000000000000000000000000000000000000000f91004004c1304c1304c1705c1700000000000000000000000000000000000000f83dc541501304c1304c1705c1705c1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000001e0100400000000000000000000000000000000000000000000000000000000001e0240401004000000000000000000000000000000000000000000000000003d8f507803000000000000000000000000000000000000000000000000000000000c0300c0301000000000000000000000000000000000000000000000000000f43cc0300c0300c040000000000000000000000000000000000000000000003c8f13c00300c0300c03000000000000000000000000000000000000000000000000000040300c0300c0300c0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,0⟩,
  ⟨[16],0x100000000000010600000000314728c00008418930f413,0xef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0380e03300000000000000000000000000000000000000000000000000000000e0380e0330cc33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001304c1700000000000000000000000000000000000000000000000000000000001304c1705c1700000000000000000000000000000000000000000000000000000ee04c1705c1705c1d0000000000000000000000000000000000000000000003b45404c1705c1705c1d0741d00000000000000000000000000000000000000003b0eb3a81705c1705c1d0741d07423000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004000000000000000000000000000000000000000000000000000000000000024040100400000000000000000000000000000000000000000000000000000000780300000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000003a40300c0300c04000000000000000000000000000000000000000000000000e839ce600c0300c0300000000000000000000000000000000000000000000000000394e400c0300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000,0⟩,
  ⟨[17],0x418828c390,0x38c040101000000000000000000000000000000000000000000000000000000003880900000000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000000c0300c04000000000000000000000000000000000000000000000000000000000c0300c03000000000000000000000000000000000000000000000000000000000c0300c0300c00000000000000000000000000000000000000000000000000003840300c0300c030000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x314724b34f,0x1004010000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000e000c0000000000000000000000000000000000000000000000000000000000000300c0400000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000,0⟩,
  ⟨[19],0x14724b34f,0x9000000000000000000000000000000000000000000000000000000000000000df00c0000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000000000000000000000000000000000000de00c0300c0000000000000000000000000000000000000000000000000000000dd00c0300c030000000000000000000000000,0⟩,
  ⟨[20],0x10620a30e,0x240000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000003700300c030000000000000000000000000,0⟩,
  ⟨[21],0xb,0x30000000000000000000000000,0⟩,
  ⟨[22],0xb,0x30000000000000000000000000,0⟩,
  ⟨[23],0xb,0x30000000000000000000000000,0⟩,
  ⟨[24],0xa,0x0,0⟩,
  ⟨[25],0xa,0x0,0⟩,
  ⟨[26],0xa,0x0,0⟩,
  ⟨[9,9],0x841c930e413,0x4004000000000000000000000000000000000000000000000000000000000000024040000000000000000000000000000000000000000000000000000000000090240400000000000000000000000000000000000000000000000000000000000902404000000000000000000000000000000000000000000000000000000036c090100000000000000000000000000000000000000000000000000000000003680400000000000000000000000000000000000000000000000000000000000036400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,8],0x841ca30e413,0x1004000000000000000000000000000000000000000000000000000000000000024040100400000000000000000000000000000000000000000000000000000090240300000000000000000000000000000000000000000000000000000003600902403000000000000000000000000000000000000000000000000000000035c090000300000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[10,9],0x441892cd3d2,0x400000000000000000000000000000000000000000000000000000000000002404010040000000000000000000000000000000000000000000000000000000024090100000000000000000000000000000000000000000000000000000000d6024090100000000000000000000000000000000000000000000000000000000d50240001000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x214828c3d1,0x10040000000000000000000000000000000000000000000000000000000000090100400000000000000000000000000000000000000000000000000000003501002404000000000000000000000000000000000000000000000000000000034c09024040000000000000000000000000000000000000000000000000000000010090000400000000000000000000000000000000000000000000000000000d2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x841c92ce412,0x2404000000000000000000000000000000000000000000000000000000000000024040100400000000000000000000000000000000000000000000000000000090240900000000000000000000000000000000000000000000000000000000000902409000000000000000000000000000000000000000000000000000000000009024030000000000000000000000000000000000000000000000000000000344d001000000000000000000000000000000000000000000000000000000000033c0400000000000000000000000000000000000000000000000000000000000018c000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x4318828d3d1,0xce000000000000000000000000000000000000000000000000000000000000000090100400000000000000000000000000000000000000000000000000000000240901000000000000000000000000000000000000000000000000000000000002409024000000000000000000000000000000000000000000000000000000000024090100000000000000000000000000000000000000000000000000000000cd024040000000000000000000000000000000000000000000000000000000000cc010000000000000000000000000000000000000000000000000000000000000cb0000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x214724c391,0x328040000000000000000000000000000000000000000000000000000000000c9024040000000000000000000000000000000000000000000000000000000000c80240400000000000000000000000000000000000000000000000000000000000902404000000000000000000000000000000000000000000000000000000031c090100400000000000000000000000000000000000000000000000000000003180400000000000000000000000000000000000000000000000000000000000018c0000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x110724b390,0x10000000000000000000000000000000000000000000000000000000000000040090100000000000000000000000000000000000000000000000000000000100400401000000000000000000000000000000000000000000000000000000001004004010000000000000000000000000000000000000000000000000000000010010040100000000000000000000000000000000000000000000000000000314090100000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000,9⟩,
  ⟨[12,7],0x851c92cd411,0x10040000000000000000000000000000000000000000000000000000000000c4024040100400000000000000000000000000000000000000000000000000000c3024030000000000000000000000000000000000000000000000000000000000c200c030000000000000000000000000000000000000000000000000000000000c100c0300c00000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x431892cd3d1,0x400000000000000000000000000000000000000000000000000000000000000004010040000000000000000000000000000000000000000000000000000000024090100000000000000000000000000000000000000000000000000000000c00240900c0000000000000000000000000000000000000000000000000000000bf0240900c0000000000000000000000000000000000000000000000000000000be0240000c000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x314828c34f,0x9010040000000000000000000000000000000000000000000000000000000000090100400000000000000000000000000000000000000000000000000000002f4090240400000000000000000000000000000000000000000000000000000002f0090240400000000000000000000000000000000000000000000000000000002ec09000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x110624b350,0x400000000000000000000000000000000000000000000000000000000000002404010000000000000000000000000000000000000000000000000000000000040040100000000000000000000000000000000000000000000000000000000ba024090100000000000000000000000000000000000000000000000000000000b9024090100000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000002e00000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0xc620b350,0x901000000000000000000000000000000000000000000000000000000000004009010040000000000000000000000000000000000000000000000000000000040100100400000000000000000000000000000000000000000000000000000b7010090100400000000000000000000000000000000000000000000000000000b60100000000000000000000000000000000000000000000000000000000002d4b400000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x851ca30f,0x24000000000000000000000000000000000000000000000000000000000000b3040040100000000000000000000000000000000000000000000000000000000b20400401000000000000000000000000000000000000000000000000000002c4100400401000000000000000000000000000000000000000000000000000002c0040100000000000000000000000000000000000000000000000000000000af2b800000000000000000000000000000000,10⟩,
  ⟨[13,7],0x441882cd390,0x400000000000000000000000000000000000000000000000000000000000002404010040000000000000000000000000000000000000000000000000000000024090000000000000000000000000000000000000000000000000000000000002b4030000000000000000000000000000000000000000000000000000000000ac00c0300c0000000000000000000000000000000000000000000000000000000ab2a809000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x318828c34f,0x901004000000000000000000000000000000000000000000000000000000002409010000000000000000000000000000000000000000000000000000000000024090240000000000000000000000000000000000000000000000000000000002a40900c0000000000000000000000000000000000000000000000000000000002a00900c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x210724b390,0x24040000000000000000000000000000000000000000000000000000000000000240400000000000000000000000000000000000000000000000000000000000902404000000000000000000000000000000000000000000000000000000000009024040000000000000000000000000000000000000000000000000000000000a700c040000000000000000000000000000000000000000000000000000000298a50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x110620b30f,0xa40000000000000000000000000000000000000000000000000000000000001880901000000000000000000000000000000000000000000000000000000000028c04010000000000000000000000000000000000000000000000000000000000024090100000000000000000000000000000000000000000000000000000000a20240901000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0xc520a2ce,0x620240000000000000000000000000000000000000000000000000000000000001001004000000000000000000000000000000000000000000000000000000028410010040000000000000000000000000000000000000000000000000000000280090100400000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x8418928c,0x400400000000000000000000000000000000000000000000000000000000000004004010000000000000000000000000000000000000000000000000000000000040040100000000000000000000000000000000000000000000000000000000100400401000000000000000000000000000000000000000000000000000000000000c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x431492cd,0x4000000000000000000000000000000000000000000000000000000000000000100100400000000000000000000000000000000000000000000000000000000001001004000000000000000000000000000000000000000000000000000009f2781001004000000000000000000000000000000000000000000000000000001002404000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,11⟩,
  ⟨[14,6],0x441c92cd38f,0x40000000000000000000000000000000000000000000000000000000000000240401004000000000000000000000000000000000000000000000000000009d0240300000000000000000000000000000000000000000000000000000000009c0240301000000000000000000000000000000000000000000000000000000009b0240300c00000000000000000000000000000000000000000000000000000009a2640300c030000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[14,7],0x314828c34f,0x4010040000000000000000000000000000000000000000000000000000000000090100000000000000000000000000000000000000000000000000000000002600300c00000000000000000000000000000000000000000000000000000000025c0300c0000000000000000000000000000000000000000000000000000000002580900c030000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,8],0x110728c30d,0x4000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000090240400000000000000000000000000000000000000000000000000000002540902403000000000000000000000000000000000000000000000000000000025009024030000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x210624b30e,0x2404000000000000000000000000000000000000000000000000000000000000024040000000000000000000000000000000000000000000000000000000000000240401000000000000000000000000000000000000000000000000000000009302409010000000000000000000000000000000000000000000000000000000092024030100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0xc51ca2ce,0x90100000000000000000000000000000000000000000000000000000000000001001004000000000000000000000000000000000000000000000000000000000009010040000000000000000000000000000000000000000000000000000000244090240400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x8418828c,0x240000000000000000000000000000000000000000000000000000000000000002404000000000000000000000000000000000000000000000000000000000000040040100000000000000000000000000000000000000000000000000000000000240401000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x418828d,0x2401001004000000000000000000000000000000000000000000000000000000023c10010040000000000000000000000000000000000000000000000000000000040100100400000000000000000000000000000000000000000000000000000000240400000000000000000000000000000000000000000000000000000000008e000000000000000000000000000000,10⟩,
  ⟨[14,13],0x314724b,0x8d0400400000000000000000000000000000000000000000000000000000000008c0400401000000000000000000000000000000000000000000000000000000008b04004010000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x314724b,0x8a040040000000000000000000000000000000000000000000000000000000000892201001004000000000000000000000000000000000000000000000000000008721810010040000000000000000000000000000000000000000000000000000009010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,6],0x210620a30e,0x10040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0xc51c92cd,0x400000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0xc51c92cd,0x90000000000000000000000000000000000000000000000000000000000000000901000000000000000000000000000000000000000000000000000000000000009010000000000000000000000000000000000000000000000000000000000000030100000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x8418828c,0x240000000000000000000000000000000000000000000000000000000000000002404000000000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000240400000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x418828c,0x4009000000000000000000000000000000000000000000000000000000000000040040100000000000000000000000000000000000000000000000000000000000240401000000000000000000000000000000000000000000000000000000000000c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x314724b,0x10040040000000000000000000000000000000000000000000000000000000000100100400000000000000000000000000000000000000000000000000000000001001004000000000000000000000000000000000000000000000000000000000003010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x10624c,0x40040100000000000000000000000000000000000000000000000000000000000400401000000000000000000000000000000000000000000000000000000000901000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,11⟩,
  ⟨[15,14],0x10620b,0x2141001004000000000000000000000000000000000000000000000000000000021010010040000000000000000000000000000000000000000000000000000000024040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩]
def gateData4 : Array RowGate := #[
  ⟨[15,15],0x10620a,0x20c1001004000000000000000000000000000000000000000000000000000000020881040040100000000000000000000000000000000000000000000000000000200100100000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[16,5],0x10620a30e,0x100000000000000000000000000000000000000000000000000000000000000000c0400000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[16,6],0xc51c92cd,0x4000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[16,7],0xc51c92cd,0x400000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,5⟩,
  ⟨[16,8],0xc51c92cd,0x4000000000000000000000000000000000000000000000000000000000000000090100000000000000000000000000000000000000000000000000000000000000900c0000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[16,9],0x418828c,0x10000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000c0400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x418828c,0x4004000000000000000000000000000000000000000000000000000000000000024040100000000000000000000000000000000000000000000000000000000000240401000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x314724b,0x9000000000000000000000000000000000000000000000000000000000000000100100000000000000000000000000000000000000000000000000000000000000901004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x314724b,0x7f0400400000000000000000000000000000000000000000000000000000000007e0400401000000000000000000000000000000000000000000000000000000001004004010000000000000000000000000000000000000000000000000000000009010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x10620a,0x1f4100100400000000000000000000000000000000000000000000000000000001f010010040000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x10620a,0x1ec7a0400400000000000000000000000000000000000000000000000000000001e478040040100000000000000000000000000000000000000000000000000000024040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x451ca,0x40000000000000000000000000000000000000000000000000000000000770401001004000000000000000000000000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,13⟩,
  ⟨[16,16],0x451ca,0x100000000000000000000000000000000000000000000000000000000000761d41004004000000000000000000000000000000000000000000000000000007404004000000000000000000000000000000000000000000000000000000000c0300000000000000000000,14⟩,
  ⟨[17,5],0xc51c92cd,0x4000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,3⟩,
  ⟨[17,6],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x418828c,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,8],0x418828c,0x100000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[17,9],0x418828c,0x10000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000c040000000000000000000000000000000000000000000000000000000000000240400000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,7⟩,
  ⟨[17,10],0x314724b,0x4000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,8⟩,
  ⟨[17,11],0x10620a,0x100000000000000000000000000000000000000000000000000000000000000001004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[17,12],0x10620a,0x40040100000000000000000000000000000000000000000000000000000000000400401000000000000000000000000000000000000000000000000000000000000c040000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[17,13],0x8,0x0,11⟩,
  ⟨[17,14],0x8,0x0,12⟩,
  ⟨[17,15],0x8,0x0,13⟩,
  ⟨[17,16],0x7,0x0,14⟩,
  ⟨[17,17],0x7,0x0,15⟩,
  ⟨[18,5],0x51c92cd,0x4000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c030000000000000000000000000,3⟩,
  ⟨[18,6],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000,4⟩,
  ⟨[18,7],0x418828c,0xc00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,5⟩,
  ⟨[18,8],0x418828c,0x10000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,6⟩,
  ⟨[18,9],0x9,0x0,7⟩,
  ⟨[18,10],0x9,0x0,8⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,11],0x9,0x0,9⟩,
  ⟨[18,12],0x8,0x0,10⟩,
  ⟨[18,13],0x8,0x0,11⟩,
  ⟨[18,14],0x8,0x0,12⟩,
  ⟨[18,15],0x7,0x0,13⟩,
  ⟨[18,16],0x7,0x0,14⟩,
  ⟨[18,17],0x7,0x0,15⟩,
  ⟨[18,18],0x7,0x0,16⟩,
  ⟨[19,5],0xa,0x0,3⟩,
  ⟨[19,6],0xa,0x0,4⟩,
  ⟨[19,7],0xa,0x0,5⟩,
  ⟨[19,8],0x9,0x0,6⟩,
  ⟨[19,9],0x9,0x0,7⟩,
  ⟨[19,10],0x9,0x0,8⟩,
  ⟨[19,11],0x8,0x0,9⟩,
  ⟨[19,12],0x8,0x0,10⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,13],0x8,0x0,11⟩,
  ⟨[19,14],0x7,0x0,12⟩,
  ⟨[19,15],0x7,0x0,13⟩,
  ⟨[19,16],0x7,0x0,14⟩,
  ⟨[19,17],0x7,0x0,15⟩,
  ⟨[19,18],0x6,0x0,16⟩,
  ⟨[19,19],0x6,0x0,17⟩,
  ⟨[20,4],0xa,0x0,2⟩,
  ⟨[20,5],0xa,0x0,3⟩,
  ⟨[20,6],0xa,0x0,4⟩,
  ⟨[20,7],0x9,0x0,5⟩,
  ⟨[20,8],0x9,0x0,6⟩,
  ⟨[20,9],0x9,0x0,7⟩,
  ⟨[20,10],0x8,0x0,8⟩,
  ⟨[20,11],0x8,0x0,9⟩,
  ⟨[20,12],0x8,0x0,10⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,13],0x7,0x0,11⟩,
  ⟨[20,14],0x7,0x0,12⟩,
  ⟨[20,15],0x7,0x0,13⟩,
  ⟨[20,16],0x7,0x0,14⟩,
  ⟨[20,17],0x6,0x0,15⟩,
  ⟨[20,18],0x6,0x0,16⟩,
  ⟨[20,19],0x6,0x0,17⟩,
  ⟨[20,20],0x6,0x0,18⟩,
  ⟨[21,4],0xa,0x0,2⟩,
  ⟨[21,5],0xa,0x0,3⟩,
  ⟨[21,6],0x9,0x0,4⟩,
  ⟨[21,7],0x9,0x0,5⟩,
  ⟨[21,8],0x9,0x0,6⟩,
  ⟨[21,9],0x8,0x0,7⟩,
  ⟨[21,10],0x8,0x0,8⟩,
  ⟨[21,11],0x8,0x0,9⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,12],0x7,0x0,10⟩,
  ⟨[21,13],0x7,0x0,11⟩,
  ⟨[21,14],0x7,0x0,12⟩,
  ⟨[21,15],0x7,0x0,13⟩,
  ⟨[21,16],0x6,0x0,14⟩,
  ⟨[21,17],0x6,0x0,15⟩,
  ⟨[22,4],0xa,0x0,2⟩,
  ⟨[22,5],0x9,0x0,3⟩,
  ⟨[22,6],0x9,0x0,4⟩,
  ⟨[22,7],0x9,0x0,5⟩,
  ⟨[22,8],0x8,0x0,6⟩,
  ⟨[22,9],0x8,0x0,7⟩,
  ⟨[22,10],0x8,0x0,8⟩,
  ⟨[22,11],0x7,0x0,9⟩,
  ⟨[22,12],0x7,0x0,10⟩,
  ⟨[22,13],0x7,0x0,11⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,14],0x7,0x0,12⟩,
  ⟨[23,4],0x9,0x0,2⟩,
  ⟨[23,5],0x9,0x0,3⟩,
  ⟨[23,6],0x9,0x0,4⟩,
  ⟨[23,7],0x8,0x0,5⟩,
  ⟨[23,8],0x8,0x0,6⟩,
  ⟨[23,9],0x8,0x0,7⟩,
  ⟨[23,10],0x7,0x0,8⟩,
  ⟨[23,11],0x7,0x0,9⟩,
  ⟨[24,4],0x9,0x0,2⟩,
  ⟨[24,5],0x9,0x0,3⟩,
  ⟨[24,6],0x8,0x0,4⟩,
  ⟨[24,7],0x8,0x0,5⟩,
  ⟨[24,8],0x8,0x0,6⟩,
  ⟨[25,4],0x9,0x0,2⟩,
  ⟨[25,5],0x8,0x0,3⟩]
def gateData11 : Array RowGate := #[
  ⟨[9,9,9],0x11482cd,0x70000000000000000000000000000000000000000000000000000000000210300601806000000000000000000000000000000000000000000000000000b8160300c0300c0300c0000000000000000000000000000000000000000000730b81605816058160580c0300c0000000000000000000000000000000000000001004010040100401004010040100401,25⟩,
  ⟨[10,9,9],0x10728d,0x940701c070000000000000000000000000000000000000000000000000000021030060180601806000000000000000000000000000000000000000000000170160300c0300c0300c030060000000000000000000000000000000000000002004010040100401004010040100401,25⟩,
  ⟨[10,10,8],0x1072cd,0x940701c070000000000000000000000000000000000000000000000000000021030060180601806000000000000000000000000000000000000000000072170160300c0300c0300c030060000000000000000000000000000000000000002004010040100401004010040100401,26⟩,
  ⟨[10,10,9],0xc728c,0x2501c0700000000000000000000000000000000000000000000000000000710840c01806018060000000000000000000000000000000000000000000001c0160580c0300c0300c0300c0000000000000000000000000000000000000000008010040100401004010040100401,27⟩,
  ⟨[10,10,10],0x8624c,0x1c0700000000000000000000000000000000000000000000000000000000fc2103006018060000000000000000000000000000000000000000000000002e0b8160300c0300c0300c0000000000000000000000000000000000000000004020040100401004010040100401,28⟩,
  ⟨[11,9,9],0xc728c,0x2a0280a0000000000000000000000000000000000000000000000000000046094060180701c070000000000000000000000000000000000000000000000fc210300c0300601806018060000000000000000000000000000000000000000004010040100401004010040100401,25⟩,
  ⟨[11,10,8],0xc728c,0x2a0280a0000000000000000000000000000000000000000000000000000046094060180701c070000000000000000000000000000000000000000000000fc210300c0300601806018060000000000000000000000000000000000000000004010040100401004010040100401,26⟩,
  ⟨[11,10,9],0x8624c,0x280a0000000000000000000000000000000000000000000000000000000118060180601c070000000000000000000000000000000000000000000000003f0840c0300c01806018060000000000000000000000000000000000000000008010040100401004010040100401,27⟩,
  ⟨[11,10,10],0x4520b,0xa000000000000000000000000000000000000000000000000000000000046018060180700000000000000000000000000000000000000000000000000084210300c03006018060000000000000000000000000000000000000000000020040100401004010040100401,28⟩,
  ⟨[11,11,8],0x8628c,0x280a0000000000000000000000000000000000000000000000000000000094060180601c070000000000000000000000000000000000000000000000fc210300c0300c01806018060000000000000000000000000000000000000000004010040100401004010040100401,29⟩,
  ⟨[11,11,9],0x4524b,0xa00000000000000000000000000000000000000000000000000000000002501806018070000000000000000000000000000000000000000000000003f0840c0300c03006018060000000000000000000000000000000000000000000010040100401004010040100401,30⟩,
  ⟨[11,11,10],0x520b,0x210180601806000000000000000000000000000000000000000000000000000fc210300c0300c018060000000000000000000000000000000000000000000020040100401004010040100401,31⟩,
  ⟨[11,11,11],0x4420a,0x7000000000000000000000000000000000000000000000000000000000000084060180600000000000000000000000000000000000000000000000000170210840c0300c030060000000000000000000000000000000000000000000000080100401004010040100401,32⟩,
  ⟨[12,9,9],0x4624c,0x2400000000000000000000000000000000000000000000000000000001382a01c0a0280a0000000000000000000000000000000000000000000000004609406018060180601c070000000000000000000000000000000000000000004020040100401004010040100401,25⟩,
  ⟨[12,10,8],0x8624b,0x602400000000000000000000000000000000000000000000000000000001382a01c0a0280a0000000000000000000000000000000000000000000000004609406018060180601c070000000000000000000000000000000000000000000020040100401004010040100401,26⟩,
  ⟨[12,10,9],0x451ca,0x1800000000000000000000000000000000000000000000000000000000004e01c070280a00000000000000000000000000000000000000000000000000000250180601806018070000000000000000000000000000000000000000000000040100401004010040100401,27⟩]
def gateData12 : Array RowGate := #[
  ⟨[12,10,10],0x41cb,0x1380701c0a000000000000000000000000000000000000000000000000000002108406018060180600000000000000000000000000000000000000000005f0040200401004010040100401,28⟩,
  ⟨[12,11,8],0x4524a,0x1800000000000000000000000000000000000000000000000000000000002a01c070280a00000000000000000000000000000000000000000000000061030060180601806018070000000000000000000000000000000000000000000000040100401004010040100401,29⟩,
  ⟨[12,11,9],0x41cb,0x1c0701c0a000000000000000000000000000000000000000000000000000000c0180601806018060000000000000000000000000000000000000000000010040100401004010040100401,30⟩,
  ⟨[12,11,10],0x418a,0x940701c0700000000000000000000000000000000000000000000000000000000300601806018060000000000000000000000000000000000000000000000040100401004010040100401,31⟩,
  ⟨[12,11,11],0x3189,0x701c0700000000000000000000000000000000000000000000000000000000840c01806018060000000000000000000000000000000000000000000000000100401004010040100401,32⟩,
  ⟨[12,12,7],0x4524a,0x1800000000000000000000000000000000000000000000000000000000000701c070280a00000000000000000000000000000000000000000000000061030060180601806018070000000000000000000000000000000000000000000000040100401004010040100401,33⟩,
  ⟨[12,12,8],0x451ca,0x1800000000000000000000000000000000000000000000000000000000004e01c0701c0a000000000000000000000000000000000000000000000000000000c0180601806018060000000000000000000000000000000000000000000000040100401004010040100401,34⟩,
  ⟨[12,12,9],0x418a,0x940701c0700000000000000000000000000000000000000000000000000000000300601806018060000000000000000000000000000000000000000000000040100401004010040100401,35⟩,
  ⟨[12,12,10],0x3189,0x2501c0700000000000000000000000000000000000000000000000000000000840c01806018060000000000000000000000000000000000000000000000000100401004010040100401,36⟩,
  ⟨[12,12,11],0x3189,0x601c0700000000000000000000000000000000000000000000000000000000840c03006018060000000000000000000000000000000000000000000000000200401004010040100401,37⟩,
  ⟨[12,12,12],0x2149,0x18070000000000000000000000000000000000000000000000000000000000210300c018060000000000000000000000000000000000000000000000000200801004010040100401,38⟩,
  ⟨[13,9,9],0x51cb,0x530280a0601800000000000000000000000000000000000000000000000000000060180701c0701c070000000000000000000000000000000000000000000020040100401004010040100401,25⟩,
  ⟨[13,10,8],0x51cb,0x530280a0601800000000000000000000000000000000000000000000000000000060180701c0701c070000000000000000000000000000000000000000000020040100401004010040100401,26⟩,
  ⟨[13,10,9],0x41cb,0x14c0a0281800000000000000000000000000000000000000000000000000000250180601c0701c070000000000000000000000000000000000000000000020040100401004010040100401,27⟩,
  ⟨[13,10,10],0x318a,0xa0280a0000000000000000000000000000000000000000000000000000000094060180701c070000000000000000000000000000000000000000000000080200401004010040100401,28⟩,
  ⟨[13,11,8],0x41cb,0x280a0281800000000000000000000000000000000000000000000000000000060180601c0701c070000000000000000000000000000000000000000000020040100401004010040100401,29⟩]
def gateData13 : Array RowGate := #[
  ⟨[13,11,9],0x418a,0xa80a0280a0000000000000000000000000000000000000000000000000000000018060180701c070000000000000000000000000000000000000000000000080100401004010040100401,30⟩,
  ⟨[13,11,10],0x3189,0x2a0280a0000000000000000000000000000000000000000000000000000000094060180601c070000000000000000000000000000000000000000000000000200401004010040100401,31⟩,
  ⟨[13,11,11],0x3189,0x70280a00000000000000000000000000000000000000000000000000000000940601806018070000000000000000000000000000000000000000000000000200801004010040100401,32⟩,
  ⟨[13,12,7],0x41cb,0x280a0281800000000000000000000000000000000000000000000000000000060180601c0701c070000000000000000000000000000000000000000000010040100401004010040100401,33⟩,
  ⟨[13,12,8],0x418a,0xa80a0280a0000000000000000000000000000000000000000000000000000000018060180701c070000000000000000000000000000000000000000000000080100401004010040100401,34⟩,
  ⟨[13,12,9],0x3189,0xa0280a0000000000000000000000000000000000000000000000000000000018060180601c070000000000000000000000000000000000000000000000000100401004010040100401,35⟩,
  ⟨[13,12,10],0x2149,0x280a00000000000000000000000000000000000000000000000000000000000601806018070000000000000000000000000000000000000000000000000200801004010040100401,36⟩,
  ⟨[13,12,11],0x2149,0x1c0a00000000000000000000000000000000000000000000000000000000002101806018060000000000000000000000000000000000000000000000000200802004010040100401,37⟩,
  ⟨[13,12,12],0x2148,0x940700000000000000000000000000000000000000000000000000000000002101806018060000000000000000000000000000000000000000000000000000802004010040100401,38⟩,
  ⟨[13,13,7],0x418a,0xa80a0280a0000000000000000000000000000000000000000000000000000000018060180701c070000000000000000000000000000000000000000000000040100401004010040100401,39⟩,
  ⟨[13,13,8],0x4189,0x1c0a0280a0000000000000000000000000000000000000000000000000000000018060180601c070000000000000000000000000000000000000000000000000100401004010040100401,40⟩,
  ⟨[13,13,9],0x3189,0x70280a00000000000000000000000000000000000000000000000000000000940601806018070000000000000000000000000000000000000000000000000200401004010040100401,41⟩,
  ⟨[13,13,10],0x2149,0x1c0a00000000000000000000000000000000000000000000000000000000000601806018060000000000000000000000000000000000000000000000000100801004010040100401,42⟩,
  ⟨[13,13,11],0x2148,0x1c0700000000000000000000000000000000000000000000000000000000000c01806018060000000000000000000000000000000000000000000000000000402004010040100401,43⟩,
  ⟨[13,13,12],0x1107,0x700000000000000000000000000000000000000000000000000000000000003006018060000000000000000000000000000000000000000000000000000001004010040100401,44⟩,
  ⟨[13,13,13],0x1107,0x70000000000000000000000000000000000000000000000000000000000000840c018060000000000000000000000000000000000000000000000000000002004010040100401,45⟩]
def gateData14 : Array RowGate := #[
  ⟨[14,9,9],0x41cb,0x1801809024000000000000000000000000000000000000000000000000000002a01c0701c0a0280a0000000000000000000000000000000000000000000020040100401004010040100401,25⟩,
  ⟨[14,10,8],0x41cb,0x1801809024000000000000000000000000000000000000000000000000000002a01c0701c0a0280a0000000000000000000000000000000000000000000020040100401004010040100401,26⟩,
  ⟨[14,10,9],0x318a,0x1806024000000000000000000000000000000000000000000000000000000001c0701c070280a0000000000000000000000000000000000000000000000040100401004010040100401,27⟩,
  ⟨[14,10,10],0x218a,0x601800000000000000000000000000000000000000000000000000000000a80701c0701c0a00000000000000000000000000000000000000000000017c0200401004010040100401,28⟩,
  ⟨[14,11,8],0x318a,0x1806024000000000000000000000000000000000000000000000000000000001c0701c070280a0000000000000000000000000000000000000000000000040100401004010040100401,29⟩,
  ⟨[14,11,9],0x3189,0x4d0601800000000000000000000000000000000000000000000000000000000a80701c0701c0a0000000000000000000000000000000000000000000000000100401004010040100401,30⟩,
  ⟨[14,11,10],0x2149,0x1341800000000000000000000000000000000000000000000000000000000000701c0701c070000000000000000000000000000000000000000000000000200401004010040100401,31⟩,
  ⟨[14,11,11],0x2148,0x281800000000000000000000000000000000000000000000000000000000000601c0701c070000000000000000000000000000000000000000000000000000801004010040100401,32⟩,
  ⟨[14,12,7],0x318a,0x1806024000000000000000000000000000000000000000000000000000000001c0701c070280a0000000000000000000000000000000000000000000000040100401004010040100401,33⟩,
  ⟨[14,12,8],0x3189,0x180601800000000000000000000000000000000000000000000000000000000a80701c0701c0a0000000000000000000000000000000000000000000000000100401004010040100401,34⟩,
  ⟨[14,12,9],0x3189,0xa0601800000000000000000000000000000000000000000000000000000000180701c0701c070000000000000000000000000000000000000000000000000100401004010040100401,35⟩,
  ⟨[14,12,10],0x2148,0x281800000000000000000000000000000000000000000000000000000000000601c0701c070000000000000000000000000000000000000000000000000000801004010040100401,36⟩,
  ⟨[14,12,11],0x2148,0xa80a0000000000000000000000000000000000000000000000000000000000250180701c070000000000000000000000000000000000000000000000000000802004010040100401,37⟩,
  ⟨[14,12,12],0x1107,0xa0000000000000000000000000000000000000000000000000000000000000180601c070000000000000000000000000000000000000000000000000000002004010040100401,38⟩,
  ⟨[14,13,7],0x3189,0x4d06018000000000000000000000000000000000000000000000000000000001c0701c0701c0a0000000000000000000000000000000000000000000000000100401004010040100401,39⟩,
  ⟨[14,13,8],0x3189,0xa0601800000000000000000000000000000000000000000000000000000000180701c0701c070000000000000000000000000000000000000000000000000100401004010040100401,40⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,13,9],0x2148,0x281800000000000000000000000000000000000000000000000000000000000601c0701c070000000000000000000000000000000000000000000000000000401004010040100401,41⟩,
  ⟨[14,13,10],0x2148,0xa80a0000000000000000000000000000000000000000000000000000000000060180701c070000000000000000000000000000000000000000000000000000801004010040100401,42⟩,
  ⟨[14,13,11],0x1107,0xa0000000000000000000000000000000000000000000000000000000000000180601c070000000000000000000000000000000000000000000000000000002004010040100401,43⟩,
  ⟨[14,13,12],0x6,0x4010040100401,44⟩,
  ⟨[14,13,13],0x6,0x8010040100401,45⟩,
  ⟨[14,14,6],0x4189,0x281806018000000000000000000000000000000000000000000000000000000001c0701c0701c0a0000000000000000000000000000000000000000000000000100401004010040100401,46⟩,
  ⟨[14,14,7],0x3189,0xa0601800000000000000000000000000000000000000000000000000000000180701c0701c070000000000000000000000000000000000000000000000000100401004010040100401,47⟩,
  ⟨[14,14,8],0x3147,0x530281800000000000000000000000000000000000000000000000000000000000601c0701c070000000000000000000000000000000000000000000000000000001004010040100401,48⟩,
  ⟨[14,14,9],0x2148,0x280a0000000000000000000000000000000000000000000000000000000000060180701c070000000000000000000000000000000000000000000000000000401004010040100401,49⟩,
  ⟨[14,14,10],0x1107,0xa0000000000000000000000000000000000000000000000000000000000000180601c070000000000000000000000000000000000000000000000000000002004010040100401,50⟩,
  ⟨[14,14,11],0x6,0x4010040100401,51⟩,
  ⟨[14,14,12],0x6,0x8010040100401,52⟩,
  ⟨[14,14,13],0x5,0x10040100401,53⟩,
  ⟨[14,14,14],0x5,0x10040100401,54⟩,
  ⟨[15,9,9],0x218a,0xf83e00000000000000000000000000000000000000000000000000000001340a0280a028180000000000000000000000000000000000000000000000080100401004010040100401,25⟩,
  ⟨[15,10,8],0x318a,0x240f83e00000000000000000000000000000000000000000000000000000001340a0280a028180000000000000000000000000000000000000000000000080100401004010040100401,26⟩]
def gateData16 : Array RowGate := #[
  ⟨[15,10,9],0x218a,0x903e000000000000000000000000000000000000000000000000000000001c0a0280a0280a0000000000000000000000000000000000000000000000040200401004010040100401,27⟩,
  ⟨[15,10,10],0x1149,0x240000000000000000000000000000000000000000000000000000000000070280a0280a0000000000000000000000000000000000000000000000000200801004010040100401,28⟩,
  ⟨[15,11,8],0x218a,0x903e000000000000000000000000000000000000000000000000000000001c0a0280a0280a0000000000000000000000000000000000000000000000040100401004010040100401,29⟩,
  ⟨[15,11,9],0x2148,0x1bc240000000000000000000000000000000000000000000000000000000000070280a0280a0000000000000000000000000000000000000000000000000000401004010040100401,30⟩,
  ⟨[15,11,10],0x7,0x1004010040100401,31⟩,
  ⟨[15,11,11],0x6,0x4010040100401,32⟩,
  ⟨[15,12,7],0x218a,0x903e000000000000000000000000000000000000000000000000000000001c0a0280a0280a0000000000000000000000000000000000000000000000040100401004010040100401,33⟩,
  ⟨[15,12,8],0x2148,0x90240000000000000000000000000000000000000000000000000000000000070280a0280a0000000000000000000000000000000000000000000000000000401004010040100401,34⟩,
  ⟨[15,12,9],0x7,0x1004010040100401,35⟩,
  ⟨[15,12,10],0x6,0x4010040100401,36⟩,
  ⟨[15,12,11],0x6,0x4010040100401,37⟩,
  ⟨[15,12,12],0x6,0x4010040100401,38⟩,
  ⟨[15,13,7],0x2148,0x90240000000000000000000000000000000000000000000000000000000000070280a0280a0000000000000000000000000000000000000000000000000000401004010040100401,39⟩,
  ⟨[15,13,8],0x7,0x1004010040100401,40⟩,
  ⟨[15,13,9],0x6,0x4010040100401,41⟩,
  ⟨[15,13,10],0x6,0x4010040100401,42⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,13,11],0x6,0x4010040100401,43⟩,
  ⟨[15,13,12],0x6,0x4010040100401,44⟩,
  ⟨[15,13,13],0x5,0x10040100401,45⟩,
  ⟨[15,14,6],0x2148,0x90240000000000000000000000000000000000000000000000000000000000070280a0280a0000000000000000000000000000000000000000000000000000401004010040100401,46⟩,
  ⟨[15,14,7],0x7,0x1004010040100401,47⟩,
  ⟨[15,14,8],0x6,0x4010040100401,48⟩,
  ⟨[15,14,9],0x6,0x4010040100401,49⟩,
  ⟨[15,14,10],0x6,0x4010040100401,50⟩,
  ⟨[15,14,11],0x6,0x4010040100401,51⟩,
  ⟨[15,14,12],0x5,0x10040100401,52⟩,
  ⟨[15,14,13],0x5,0x10040100401,53⟩,
  ⟨[15,14,14],0x5,0x10040100401,54⟩,
  ⟨[15,15,6],0x7,0x1004010040100401,55⟩,
  ⟨[15,15,7],0x6,0x4010040100401,56⟩,
  ⟨[15,15,8],0x6,0x4010040100401,57⟩,
  ⟨[15,15,9],0x6,0x4010040100401,58⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,15,10],0x6,0x4010040100401,59⟩,
  ⟨[15,15,11],0x5,0x10040100401,60⟩,
  ⟨[15,15,12],0x5,0x10040100401,61⟩,
  ⟨[15,15,13],0x5,0x20040100401,62⟩,
  ⟨[15,15,14],0x5,0x20040100401,63⟩,
  ⟨[15,15,15],0x4,0x40100401,64⟩,
  ⟨[16,9,9],0x7,0x1004010040100401,25⟩,
  ⟨[16,10,8],0x7,0x1004010040100401,26⟩,
  ⟨[16,10,9],0x7,0x1004010040100401,27⟩,
  ⟨[16,10,10],0x7,0x1004010040100401,28⟩,
  ⟨[16,11,8],0x7,0x1004010040100401,29⟩,
  ⟨[16,11,9],0x7,0x1004010040100401,30⟩,
  ⟨[16,11,10],0x6,0x4010040100401,31⟩,
  ⟨[16,11,11],0x6,0x4010040100401,32⟩,
  ⟨[16,12,7],0x7,0x1004010040100401,33⟩,
  ⟨[16,12,8],0x7,0x1004010040100401,34⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,12,9],0x6,0x4010040100401,35⟩,
  ⟨[16,12,10],0x6,0x4010040100401,36⟩,
  ⟨[16,12,11],0x6,0x4010040100401,37⟩,
  ⟨[16,12,12],0x6,0x8010040100401,38⟩,
  ⟨[16,13,7],0x7,0x1004010040100401,39⟩,
  ⟨[16,13,8],0x6,0x4010040100401,40⟩,
  ⟨[16,13,9],0x6,0x4010040100401,41⟩,
  ⟨[16,13,10],0x6,0x4010040100401,42⟩,
  ⟨[16,13,11],0x6,0x4010040100401,43⟩,
  ⟨[16,13,12],0x5,0x10040100401,44⟩,
  ⟨[16,13,13],0x5,0x10040100401,45⟩,
  ⟨[16,14,6],0x7,0x1004010040100401,46⟩,
  ⟨[16,14,7],0x6,0x4010040100401,47⟩,
  ⟨[16,14,8],0x6,0x4010040100401,48⟩,
  ⟨[16,14,9],0x6,0x4010040100401,49⟩,
  ⟨[16,14,10],0x6,0x4010040100401,50⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,14,11],0x5,0x10040100401,51⟩,
  ⟨[16,14,12],0x5,0x10040100401,52⟩,
  ⟨[16,14,13],0x5,0x10040100401,53⟩,
  ⟨[16,14,14],0x5,0x10040100401,54⟩,
  ⟨[16,15,6],0x6,0x4010040100401,55⟩,
  ⟨[16,15,7],0x6,0x4010040100401,56⟩,
  ⟨[16,15,8],0x6,0x4010040100401,57⟩,
  ⟨[16,15,9],0x6,0x4010040100401,58⟩,
  ⟨[16,15,10],0x5,0x10040100401,59⟩,
  ⟨[16,15,11],0x5,0x10040100401,60⟩,
  ⟨[16,15,12],0x5,0x10040100401,61⟩,
  ⟨[16,15,13],0x5,0x20040100401,62⟩,
  ⟨[16,15,14],0x4,0x40100401,63⟩,
  ⟨[16,15,15],0x4,0x40100401,64⟩,
  ⟨[16,16,5],0x6,0x4010040100401,65⟩,
  ⟨[16,16,6],0x6,0x4010040100401,66⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,16,7],0x6,0x4010040100401,67⟩,
  ⟨[16,16,8],0x6,0x4010040100401,68⟩,
  ⟨[16,16,9],0x5,0x10040100401,69⟩,
  ⟨[16,16,10],0x5,0x10040100401,70⟩,
  ⟨[16,16,11],0x5,0x10040100401,71⟩,
  ⟨[16,16,12],0x5,0x10040100401,72⟩,
  ⟨[16,16,13],0x4,0x40100401,73⟩,
  ⟨[16,16,14],0x4,0x40100401,74⟩,
  ⟨[16,16,15],0x4,0x80100401,75⟩,
  ⟨[16,16,16],0x4,0x80100401,76⟩,
  ⟨[17,9,9],0x7,0x1004010040100401,25⟩,
  ⟨[17,10,8],0x7,0x1004010040100401,26⟩,
  ⟨[17,10,9],0x7,0x1004010040100401,27⟩,
  ⟨[17,10,10],0x6,0x4010040100401,28⟩,
  ⟨[17,11,8],0x7,0x1004010040100401,29⟩,
  ⟨[17,11,9],0x6,0x4010040100401,30⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,11,10],0x6,0x4010040100401,31⟩,
  ⟨[17,11,11],0x6,0x4010040100401,32⟩,
  ⟨[17,12,7],0x7,0x1004010040100401,33⟩,
  ⟨[17,12,8],0x6,0x4010040100401,34⟩,
  ⟨[17,12,9],0x6,0x4010040100401,35⟩,
  ⟨[17,12,10],0x6,0x4010040100401,36⟩,
  ⟨[17,12,11],0x6,0x4010040100401,37⟩,
  ⟨[17,12,12],0x5,0x10040100401,38⟩,
  ⟨[17,13,7],0x6,0x4010040100401,39⟩,
  ⟨[17,13,8],0x6,0x4010040100401,40⟩,
  ⟨[17,13,9],0x6,0x4010040100401,41⟩,
  ⟨[17,13,10],0x6,0x4010040100401,42⟩,
  ⟨[17,13,11],0x5,0x10040100401,43⟩,
  ⟨[17,13,12],0x5,0x10040100401,44⟩,
  ⟨[17,13,13],0x5,0x20040100401,45⟩,
  ⟨[17,14,6],0x6,0x4010040100401,46⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,14,7],0x6,0x4010040100401,47⟩,
  ⟨[17,14,8],0x6,0x4010040100401,48⟩,
  ⟨[17,14,9],0x6,0x4010040100401,49⟩,
  ⟨[17,14,10],0x5,0x10040100401,50⟩,
  ⟨[17,14,11],0x5,0x10040100401,51⟩,
  ⟨[17,14,12],0x5,0x10040100401,52⟩,
  ⟨[17,14,13],0x5,0x10040100401,53⟩,
  ⟨[17,14,14],0x4,0x40100401,54⟩,
  ⟨[17,15,6],0x6,0x4010040100401,55⟩,
  ⟨[17,15,7],0x6,0x4010040100401,56⟩,
  ⟨[17,15,8],0x6,0x4010040100401,57⟩,
  ⟨[17,15,9],0x5,0x10040100401,58⟩,
  ⟨[17,15,10],0x5,0x10040100401,59⟩,
  ⟨[17,15,11],0x5,0x10040100401,60⟩,
  ⟨[17,15,12],0x5,0x10040100401,61⟩,
  ⟨[17,15,13],0x4,0x40100401,62⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,15,14],0x4,0x40100401,63⟩,
  ⟨[17,16,5],0x6,0x4010040100401,65⟩,
  ⟨[17,16,6],0x6,0x4010040100401,66⟩,
  ⟨[17,16,7],0x6,0x4010040100401,67⟩,
  ⟨[17,16,8],0x5,0x10040100401,68⟩,
  ⟨[17,16,9],0x5,0x10040100401,69⟩,
  ⟨[17,16,10],0x5,0x10040100401,70⟩,
  ⟨[17,16,11],0x5,0x10040100401,71⟩,
  ⟨[17,16,12],0x4,0x40100401,72⟩,
  ⟨[17,16,13],0x4,0x40100401,73⟩,
  ⟨[17,17,5],0x6,0x4010040100401,77⟩,
  ⟨[17,17,6],0x6,0x4010040100401,78⟩,
  ⟨[17,17,7],0x5,0x10040100401,79⟩,
  ⟨[17,17,8],0x5,0x10040100401,80⟩,
  ⟨[17,17,9],0x5,0x10040100401,81⟩,
  ⟨[17,17,10],0x5,0x10040100401,82⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,17,11],0x4,0x40100401,83⟩,
  ⟨[17,17,12],0x4,0x40100401,84⟩,
  ⟨[18,9,9],0x7,0x1004010040100401,25⟩,
  ⟨[18,10,8],0x7,0x1004010040100401,26⟩,
  ⟨[18,10,9],0x6,0x4010040100401,27⟩,
  ⟨[18,10,10],0x6,0x4010040100401,28⟩,
  ⟨[18,11,8],0x6,0x4010040100401,29⟩,
  ⟨[18,11,9],0x6,0x4010040100401,30⟩,
  ⟨[18,11,10],0x6,0x4010040100401,31⟩,
  ⟨[18,11,11],0x6,0x4010040100401,32⟩,
  ⟨[18,12,7],0x6,0x4010040100401,33⟩,
  ⟨[18,12,8],0x6,0x4010040100401,34⟩,
  ⟨[18,12,9],0x6,0x4010040100401,35⟩,
  ⟨[18,12,10],0x6,0x4010040100401,36⟩,
  ⟨[18,12,11],0x5,0x10040100401,37⟩,
  ⟨[18,12,12],0x5,0x10040100401,38⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,13,7],0x6,0x4010040100401,39⟩,
  ⟨[18,13,8],0x6,0x4010040100401,40⟩,
  ⟨[18,13,9],0x6,0x4010040100401,41⟩,
  ⟨[18,13,10],0x5,0x10040100401,42⟩,
  ⟨[18,13,11],0x5,0x10040100401,43⟩,
  ⟨[18,13,12],0x5,0x10040100401,44⟩,
  ⟨[18,13,13],0x5,0x20040100401,45⟩,
  ⟨[18,14,6],0x6,0x4010040100401,46⟩,
  ⟨[18,14,7],0x6,0x4010040100401,47⟩,
  ⟨[18,14,8],0x6,0x4010040100401,48⟩,
  ⟨[18,14,9],0x5,0x10040100401,49⟩,
  ⟨[18,14,10],0x5,0x10040100401,50⟩,
  ⟨[18,14,11],0x5,0x10040100401,51⟩,
  ⟨[18,14,12],0x5,0x10040100401,52⟩,
  ⟨[18,15,6],0x6,0x4010040100401,55⟩,
  ⟨[18,15,7],0x6,0x4010040100401,56⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,15,8],0x5,0x10040100401,57⟩,
  ⟨[18,15,9],0x5,0x10040100401,58⟩,
  ⟨[18,15,10],0x5,0x10040100401,59⟩,
  ⟨[18,15,11],0x5,0x10040100401,60⟩,
  ⟨[18,16,5],0x6,0x4010040100401,65⟩,
  ⟨[18,16,6],0x6,0x4010040100401,66⟩,
  ⟨[18,16,7],0x5,0x10040100401,67⟩,
  ⟨[18,16,8],0x5,0x10040100401,68⟩,
  ⟨[18,16,9],0x5,0x10040100401,69⟩,
  ⟨[18,16,10],0x5,0x10040100401,70⟩,
  ⟨[18,17,5],0x6,0x4010040100401,77⟩,
  ⟨[18,17,6],0x5,0x10040100401,78⟩,
  ⟨[18,17,7],0x5,0x10040100401,79⟩,
  ⟨[18,17,8],0x5,0x10040100401,80⟩,
  ⟨[18,17,9],0x5,0x10040100401,81⟩,
  ⟨[18,18,5],0x5,0x10040100401,90⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,18,6],0x5,0x10040100401,91⟩,
  ⟨[18,18,7],0x5,0x10040100401,92⟩,
  ⟨[18,18,8],0x5,0x10040100401,93⟩,
  ⟨[19,9,9],0x6,0x4010040100401,25⟩,
  ⟨[19,10,8],0x6,0x4010040100401,26⟩,
  ⟨[19,10,9],0x6,0x4010040100401,27⟩,
  ⟨[19,10,10],0x6,0x4010040100401,28⟩,
  ⟨[19,11,8],0x6,0x4010040100401,29⟩,
  ⟨[19,11,9],0x6,0x4010040100401,30⟩,
  ⟨[19,11,10],0x6,0x4010040100401,31⟩,
  ⟨[19,11,11],0x5,0x10040100401,32⟩,
  ⟨[19,12,7],0x6,0x4010040100401,33⟩,
  ⟨[19,12,8],0x6,0x4010040100401,34⟩,
  ⟨[19,12,9],0x6,0x4010040100401,35⟩,
  ⟨[19,12,10],0x5,0x10040100401,36⟩,
  ⟨[19,12,11],0x5,0x10040100401,37⟩]
def gateData29 : Array RowGate := #[
  ⟨[19,13,7],0x6,0x4010040100401,39⟩,
  ⟨[19,13,8],0x6,0x4010040100401,40⟩,
  ⟨[19,13,9],0x5,0x10040100401,41⟩,
  ⟨[19,13,10],0x5,0x10040100401,42⟩,
  ⟨[19,14,6],0x6,0x4010040100401,46⟩,
  ⟨[19,14,7],0x6,0x4010040100401,47⟩,
  ⟨[19,14,8],0x5,0x10040100401,48⟩,
  ⟨[19,14,9],0x5,0x10040100401,49⟩,
  ⟨[19,15,6],0x6,0x4010040100401,55⟩,
  ⟨[19,15,7],0x5,0x10040100401,56⟩,
  ⟨[19,15,8],0x5,0x10040100401,57⟩,
  ⟨[19,16,5],0x6,0x4010040100401,65⟩,
  ⟨[19,16,6],0x5,0x10040100401,66⟩,
  ⟨[19,16,7],0x5,0x10040100401,67⟩,
  ⟨[19,17,5],0x5,0x10040100401,77⟩,
  ⟨[19,17,6],0x5,0x10040100401,78⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,18,5],0x5,0x10040100401,90⟩,
  ⟨[20,9,9],0x6,0x4010040100401,25⟩,
  ⟨[20,10,8],0x6,0x4010040100401,26⟩,
  ⟨[20,10,9],0x6,0x4010040100401,27⟩,
  ⟨[20,10,10],0x6,0x4010040100401,28⟩,
  ⟨[20,11,8],0x6,0x4010040100401,29⟩,
  ⟨[20,11,9],0x6,0x4010040100401,30⟩,
  ⟨[20,12,7],0x6,0x4010040100401,33⟩,
  ⟨[20,12,8],0x6,0x4010040100401,34⟩,
  ⟨[20,13,7],0x6,0x4010040100401,39⟩,
  ⟨[20,14,6],0x6,0x4010040100401,46⟩,
  ⟨[9,9,9,9],0x3189,0x45058160000000000000000000000000000000000000000000000000000000088220883b058160000000000000000000000000000000000000000000000000200802008010040100401,176⟩,
  ⟨[10,9,9,9],0x2188,0xb80c00000000000000000000000000000000000000000000000000000000882208816058160000000000000000000000000000000000000000000000000000802008010040100401,176⟩,
  ⟨[10,10,9,9],0x1148,0xc00000000000000000000000000000000000000000000000000000000002208816058160000000000000000000000000000000000000000000000000000802008020040100401,177⟩,
  ⟨[10,10,10,8],0x1148,0xc00000000000000000000000000000000000000000000000000000000002208816058160000000000000000000000000000000000000000000000000000802008020040100401,178⟩,
  ⟨[10,10,10,9],0x1147,0x1600000000000000000000000000000000000000000000000000000000005b08822058160000000000000000000000000000000000000000000000000000002008020040100401,179⟩]
def gateData31 : Array RowGate := #[
  ⟨[10,10,10,10],0x1107,0x1600000000000000000000000000000000000000000000000000000000000011422058160000000000000000000000000000000000000000000000000000002008020040100401,180⟩,
  ⟨[11,9,9,9],0x2148,0xb80c00000000000000000000000000000000000000000000000000000000002f0b8160300c0000000000000000000000000000000000000000000000000000802008020040100401,176⟩,
  ⟨[11,10,9,9],0x1107,0xc0000000000000000000000000000000000000000000000000000000000000bc160580c0000000000000000000000000000000000000000000000000000002008020040100401,177⟩,
  ⟨[11,10,10,8],0x1107,0xc0000000000000000000000000000000000000000000000000000000000000bc160580c0000000000000000000000000000000000000000000000000000002008020040100401,178⟩,
  ⟨[11,10,10,9],0x1107,0xc00000000000000000000000000000000000000000000000000000000000008822058160000000000000000000000000000000000000000000000000000002008020040100401,179⟩,
  ⟨[11,10,10,10],0x107,0x16c22058160000000000000000000000000000000000000000000000000000002008020040100401,180⟩,
  ⟨[11,11,9,9],0x1107,0xc00000000000000000000000000000000000000000000000000000000000008822058160000000000000000000000000000000000000000000000000000002008020040100401,181⟩,
  ⟨[11,11,10,8],0x1107,0xc00000000000000000000000000000000000000000000000000000000000008822058160000000000000000000000000000000000000000000000000000002008020040100401,182⟩,
  ⟨[11,11,10,9],0x107,0x16c22058160000000000000000000000000000000000000000000000000000002008020040100401,183⟩,
  ⟨[11,11,10,10],0xc6,0x45058160000000000000000000000000000000000000000000000000000000008020080100401,184⟩,
  ⟨[11,11,11,8],0x107,0xbc22058160000000000000000000000000000000000000000000000000000002008020040100401,185⟩,
  ⟨[11,11,11,9],0xc6,0x45058160000000000000000000000000000000000000000000000000000000008020080100401,186⟩,
  ⟨[11,11,11,10],0xc6,0x45058160000000000000000000000000000000000000000000000000000000008020080100401,187⟩,
  ⟨[11,11,11,11],0xc5,0x45088160000000000000000000000000000000000000000000000000000000000020080100401,188⟩,
  ⟨[12,9,9,9],0x1107,0x60000000000000000000000000000000000000000000000000000000000000b80c0300c0000000000000000000000000000000000000000000000000000002008020040100401,176⟩,
  ⟨[12,10,9,9],0x107,0x1b82e0300c0000000000000000000000000000000000000000000000000000002008020040100401,177⟩]
def gateData32 : Array RowGate := #[
  ⟨[12,10,10,8],0x107,0x1682e0300c0000000000000000000000000000000000000000000000000000002008020040100401,178⟩,
  ⟨[12,10,10,9],0x107,0xbc2e0300c0000000000000000000000000000000000000000000000000000002008020040100401,179⟩,
  ⟨[12,10,10,10],0xc6,0x2f0300c0000000000000000000000000000000000000000000000000000000008020080100401,180⟩,
  ⟨[12,11,9,9],0x107,0xbc2e0300c0000000000000000000000000000000000000000000000000000002008020040100401,181⟩,
  ⟨[12,11,10,8],0x107,0xbc2e0300c0000000000000000000000000000000000000000000000000000002008020040100401,182⟩,
  ⟨[12,11,10,9],0xc6,0x2f0300c0000000000000000000000000000000000000000000000000000000008020080100401,183⟩,
  ⟨[12,11,10,10],0x85,0x580c0000000000000000000000000000000000000000000000000000000000020080100401,184⟩,
  ⟨[12,11,11,8],0xc6,0x2f0300c0000000000000000000000000000000000000000000000000000000008020080100401,185⟩,
  ⟨[12,11,11,9],0xc5,0x2f0580c0000000000000000000000000000000000000000000000000000000000020080100401,186⟩,
  ⟨[12,11,11,10],0x85,0x58160000000000000000000000000000000000000000000000000000000000020080100401,187⟩,
  ⟨[12,11,11,11],0x4,0x80100401,188⟩,
  ⟨[12,12,9,9],0xc6,0x2f0300c0000000000000000000000000000000000000000000000000000000008020080100401,189⟩,
  ⟨[12,12,10,8],0xc6,0x2f0300c0000000000000000000000000000000000000000000000000000000008020080100401,190⟩,
  ⟨[12,12,10,9],0x85,0x580c0000000000000000000000000000000000000000000000000000000000020080100401,191⟩,
  ⟨[12,12,10,10],0x85,0x88160000000000000000000000000000000000000000000000000000000000020080100401,192⟩,
  ⟨[12,12,11,8],0xc5,0x2f0580c0000000000000000000000000000000000000000000000000000000000020080100401,193⟩]
def gateData33 : Array RowGate := #[
  ⟨[12,12,11,9],0x85,0x88160000000000000000000000000000000000000000000000000000000000020080100401,194⟩,
  ⟨[12,12,11,10],0x4,0x80100401,195⟩,
  ⟨[12,12,11,11],0x4,0x80100401,196⟩,
  ⟨[12,12,12,7],0xc5,0x2f0580c0000000000000000000000000000000000000000000000000000000000020080100401,197⟩,
  ⟨[12,12,12,8],0x85,0x58160000000000000000000000000000000000000000000000000000000000020080100401,198⟩,
  ⟨[12,12,12,9],0x4,0x80100401,199⟩,
  ⟨[12,12,12,10],0x4,0x80100401,200⟩,
  ⟨[12,12,12,11],0x4,0x80100401,201⟩,
  ⟨[12,12,12,12],0x4,0x80200401,202⟩,
  ⟨[13,9,9,9],0x107,0x1680c030060000000000000000000000000000000000000000000000000000002008020040100401,176⟩,
  ⟨[13,10,9,9],0xc7,0x2e0300c0000000000000000000000000000000000000000000000000000002008020040100401,177⟩,
  ⟨[13,10,10,8],0x107,0x1682e0300c0000000000000000000000000000000000000000000000000000002008020040100401,178⟩,
  ⟨[13,10,10,9],0x5,0x20040100401,179⟩,
  ⟨[13,10,10,10],0x5,0x20080100401,180⟩,
  ⟨[13,11,9,9],0x5,0x20040100401,181⟩,
  ⟨[13,11,10,8],0x5,0x20040100401,182⟩]
def gateData34 : Array RowGate := #[
  ⟨[13,11,10,9],0x5,0x20080100401,183⟩,
  ⟨[13,11,10,10],0x5,0x20080100401,184⟩,
  ⟨[13,11,11,8],0x5,0x20080100401,185⟩,
  ⟨[13,11,11,9],0x5,0x20080100401,186⟩,
  ⟨[13,11,11,10],0x4,0x80100401,187⟩,
  ⟨[13,11,11,11],0x4,0x80100401,188⟩,
  ⟨[13,12,9,9],0x5,0x140080100401,189⟩,
  ⟨[13,12,10,8],0x5,0x20080100401,190⟩,
  ⟨[13,12,10,9],0x5,0x20080100401,191⟩,
  ⟨[13,12,10,10],0x4,0x80100401,192⟩,
  ⟨[13,12,11,8],0x5,0x20080100401,193⟩,
  ⟨[13,12,11,9],0x4,0x80100401,194⟩,
  ⟨[13,12,11,10],0x4,0x80100401,195⟩,
  ⟨[13,12,11,11],0x4,0x80200401,196⟩,
  ⟨[13,12,12,7],0x5,0x20080100401,197⟩,
  ⟨[13,12,12,8],0x4,0x80100401,198⟩]
def gateData35 : Array RowGate := #[
  ⟨[13,12,12,9],0x4,0x80100401,199⟩,
  ⟨[13,12,12,10],0x4,0x80200401,200⟩,
  ⟨[13,12,12,11],0x4,0x80100401,201⟩,
  ⟨[13,12,12,12],0x4,0x500200401,202⟩,
  ⟨[13,13,9,9],0x5,0x20080100401,203⟩,
  ⟨[13,13,10,8],0x5,0x20080100401,204⟩,
  ⟨[13,13,10,9],0x4,0x80100401,205⟩,
  ⟨[13,13,10,10],0x4,0x80200401,206⟩,
  ⟨[13,13,11,8],0x4,0x80100401,207⟩,
  ⟨[13,13,11,9],0x4,0x80100401,208⟩,
  ⟨[13,13,11,10],0x4,0x80200401,209⟩,
  ⟨[13,13,11,11],0x4,0x80100401,210⟩,
  ⟨[13,13,12,7],0x4,0x80100401,211⟩,
  ⟨[13,13,12,8],0x4,0x80100401,212⟩,
  ⟨[13,13,12,9],0x4,0x80200401,213⟩,
  ⟨[13,13,12,10],0x4,0x500200401,214⟩]
def gateData36 : Array RowGate := #[
  ⟨[13,13,12,11],0x4,0x500200401,215⟩,
  ⟨[13,13,12,12],0x3,0x200401,216⟩,
  ⟨[13,13,13,7],0x4,0x80100401,217⟩,
  ⟨[13,13,13,8],0x4,0x80100401,218⟩,
  ⟨[13,13,13,9],0x4,0x80100401,219⟩,
  ⟨[13,13,13,10],0x4,0x500200401,220⟩,
  ⟨[13,13,13,11],0x3,0x200401,221⟩,
  ⟨[13,13,13,12],0x3,0x200401,222⟩,
  ⟨[13,13,13,13],0x3,0x200401,223⟩,
  ⟨[14,9,9,9],0x5,0x20040100401,176⟩,
  ⟨[14,10,9,9],0x5,0x20040100401,177⟩,
  ⟨[14,10,10,8],0x5,0x20040100401,178⟩,
  ⟨[14,10,10,9],0x5,0x20040100401,179⟩,
  ⟨[14,10,10,10],0x5,0x20080100401,180⟩,
  ⟨[14,11,9,9],0x5,0x20040100401,181⟩,
  ⟨[14,11,10,8],0x5,0x20040100401,182⟩]
def gateData37 : Array RowGate := #[
  ⟨[14,11,10,9],0x5,0x20080100401,183⟩,
  ⟨[14,11,10,10],0x4,0x80100401,184⟩,
  ⟨[14,11,11,8],0x5,0x20080100401,185⟩,
  ⟨[14,11,11,9],0x4,0x80100401,186⟩,
  ⟨[14,11,11,10],0x4,0x80100401,187⟩,
  ⟨[14,11,11,11],0x4,0x80100401,188⟩,
  ⟨[14,12,9,9],0x5,0x140080100401,189⟩,
  ⟨[14,12,10,8],0x5,0x20080100401,190⟩,
  ⟨[14,12,10,9],0x4,0x80100401,191⟩,
  ⟨[14,12,10,10],0x4,0x80100401,192⟩,
  ⟨[14,12,11,8],0x4,0x80100401,193⟩,
  ⟨[14,12,11,9],0x4,0x80100401,194⟩,
  ⟨[14,12,11,10],0x4,0x80100401,195⟩,
  ⟨[14,12,11,11],0x4,0x80200401,196⟩,
  ⟨[14,12,12,7],0x4,0x80100401,197⟩,
  ⟨[14,12,12,8],0x4,0x80100401,198⟩]
def gateData38 : Array RowGate := #[
  ⟨[14,12,12,9],0x4,0x80100401,199⟩,
  ⟨[14,12,12,10],0x4,0x80200401,200⟩,
  ⟨[14,12,12,11],0x4,0x80200401,201⟩,
  ⟨[14,12,12,12],0x3,0x200401,202⟩,
  ⟨[14,13,9,9],0x4,0x500100401,203⟩,
  ⟨[14,13,10,8],0x4,0x500100401,204⟩,
  ⟨[14,13,10,9],0x4,0x80100401,205⟩,
  ⟨[14,13,10,10],0x4,0x80200401,206⟩,
  ⟨[14,13,11,8],0x4,0x80100401,207⟩,
  ⟨[14,13,11,9],0x4,0x80100401,208⟩,
  ⟨[14,13,11,10],0x4,0x80200401,209⟩,
  ⟨[14,13,11,11],0x4,0x80200401,210⟩,
  ⟨[14,13,12,7],0x4,0x80100401,211⟩,
  ⟨[14,13,12,8],0x4,0x80100401,212⟩,
  ⟨[14,13,12,9],0x4,0x80200401,213⟩,
  ⟨[14,13,12,10],0x4,0x500200401,214⟩]
def gateData39 : Array RowGate := #[
  ⟨[14,13,12,11],0x3,0x200401,215⟩,
  ⟨[14,13,12,12],0x3,0x200401,216⟩,
  ⟨[14,13,13,7],0x4,0x80100401,217⟩,
  ⟨[14,13,13,8],0x4,0x80100401,218⟩,
  ⟨[14,13,13,9],0x4,0x80200401,219⟩,
  ⟨[14,13,13,10],0x3,0x200401,220⟩,
  ⟨[14,13,13,11],0x3,0x200401,221⟩,
  ⟨[14,13,13,12],0x3,0x200401,222⟩,
  ⟨[14,14,9,9],0x4,0x80100401,224⟩,
  ⟨[14,14,10,8],0x4,0x80100401,225⟩,
  ⟨[14,14,10,9],0x4,0x80200401,226⟩,
  ⟨[14,14,10,10],0x4,0x500200401,227⟩,
  ⟨[14,14,11,8],0x4,0x80200401,228⟩,
  ⟨[14,14,11,9],0x4,0x80200401,229⟩,
  ⟨[14,14,11,10],0x4,0x500200401,230⟩,
  ⟨[14,14,11,11],0x3,0x200401,231⟩]
def gateData40 : Array RowGate := #[
  ⟨[14,14,12,7],0x4,0x80200401,232⟩,
  ⟨[14,14,12,8],0x4,0x80200401,233⟩,
  ⟨[14,14,12,9],0x4,0x80200401,234⟩,
  ⟨[14,14,12,10],0x3,0x200401,235⟩,
  ⟨[14,14,12,11],0x3,0x200401,236⟩,
  ⟨[14,14,12,12],0x3,0x200401,237⟩,
  ⟨[14,14,13,7],0x4,0x80200401,238⟩,
  ⟨[14,14,13,8],0x4,0x80200401,239⟩,
  ⟨[14,14,13,9],0x3,0x200401,240⟩,
  ⟨[14,14,13,10],0x3,0x200401,241⟩,
  ⟨[14,14,13,11],0x3,0x200401,242⟩,
  ⟨[14,14,14,6],0x4,0x80100401,245⟩,
  ⟨[14,14,14,7],0x4,0x80200401,246⟩,
  ⟨[14,14,14,8],0x3,0x100401,247⟩,
  ⟨[14,14,14,9],0x3,0x200401,248⟩,
  ⟨[14,14,14,10],0x3,0x200401,249⟩]
def gateData41 : Array RowGate := #[
  ⟨[15,9,9,9],0x5,0x20040100401,176⟩,
  ⟨[15,10,9,9],0x5,0x20040100401,177⟩,
  ⟨[15,10,10,8],0x5,0x20040100401,178⟩,
  ⟨[15,10,10,9],0x5,0x20080100401,179⟩,
  ⟨[15,10,10,10],0x4,0x80100401,180⟩,
  ⟨[15,11,9,9],0x5,0x20080100401,181⟩,
  ⟨[15,11,10,8],0x5,0x20080100401,182⟩,
  ⟨[15,11,10,9],0x4,0x80100401,183⟩,
  ⟨[15,11,10,10],0x4,0x80100401,184⟩,
  ⟨[15,11,11,8],0x4,0x80100401,185⟩,
  ⟨[15,11,11,9],0x4,0x80100401,186⟩,
  ⟨[15,11,11,10],0x4,0x500100401,187⟩,
  ⟨[15,11,11,11],0x4,0x80100401,188⟩,
  ⟨[15,12,9,9],0x4,0x80100401,189⟩,
  ⟨[15,12,10,8],0x4,0x80100401,190⟩,
  ⟨[15,12,10,9],0x4,0x80100401,191⟩]
def gateData42 : Array RowGate := #[
  ⟨[15,12,10,10],0x4,0x500100401,192⟩,
  ⟨[15,12,11,8],0x4,0x80100401,193⟩,
  ⟨[15,12,11,9],0x4,0x500100401,194⟩,
  ⟨[15,12,11,10],0x4,0x500100401,195⟩,
  ⟨[15,12,11,11],0x4,0x80200401,196⟩,
  ⟨[15,12,12,7],0x4,0x80100401,197⟩,
  ⟨[15,12,12,8],0x4,0x80100401,198⟩,
  ⟨[15,12,12,9],0x4,0x500100401,199⟩,
  ⟨[15,12,12,10],0x4,0x80200401,200⟩,
  ⟨[15,12,12,11],0x3,0x200401,201⟩,
  ⟨[15,13,9,9],0x4,0x500100401,203⟩,
  ⟨[15,13,10,8],0x4,0x500100401,204⟩,
  ⟨[15,13,10,9],0x4,0x500100401,205⟩,
  ⟨[15,13,10,10],0x4,0x500200401,206⟩,
  ⟨[15,13,11,8],0x4,0x500100401,207⟩,
  ⟨[15,13,11,9],0x4,0x500100401,208⟩]
def gateData43 : Array RowGate := #[
  ⟨[15,13,11,10],0x4,0x80200401,209⟩,
  ⟨[15,13,11,11],0x3,0x200401,210⟩,
  ⟨[15,13,12,7],0x4,0x500100401,211⟩,
  ⟨[15,13,12,8],0x4,0x500100401,212⟩,
  ⟨[15,13,12,9],0x4,0x80200401,213⟩,
  ⟨[15,13,12,10],0x3,0x200401,214⟩,
  ⟨[15,13,13,7],0x4,0x500100401,217⟩,
  ⟨[15,13,13,8],0x4,0x80100401,218⟩,
  ⟨[15,13,13,9],0x3,0x200401,219⟩,
  ⟨[15,14,9,9],0x4,0x500100401,224⟩,
  ⟨[15,14,10,8],0x4,0x500100401,225⟩,
  ⟨[15,14,10,9],0x4,0x500200401,226⟩,
  ⟨[15,14,10,10],0x4,0x500200401,227⟩,
  ⟨[15,14,11,8],0x4,0x500200401,228⟩,
  ⟨[15,14,11,9],0x4,0x80200401,229⟩,
  ⟨[15,14,11,10],0x3,0x200401,230⟩]
def gateData44 : Array RowGate := #[
  ⟨[15,14,12,7],0x4,0x500200401,232⟩,
  ⟨[15,14,12,8],0x4,0x80200401,233⟩,
  ⟨[15,14,12,9],0x3,0x200401,234⟩,
  ⟨[15,14,13,7],0x4,0x80200401,238⟩,
  ⟨[15,14,13,8],0x3,0x200401,239⟩,
  ⟨[15,14,14,6],0x4,0x80100401,245⟩,
  ⟨[15,14,14,7],0x3,0x200401,246⟩,
  ⟨[15,15,9,9],0x4,0x501400401,254⟩,
  ⟨[15,15,10,8],0x4,0x500200401,255⟩,
  ⟨[15,15,10,9],0x4,0x500200401,256⟩,
  ⟨[15,15,10,10],0x3,0x1400401,257⟩,
  ⟨[15,15,11,8],0x4,0x500200401,258⟩,
  ⟨[15,15,11,9],0x3,0x200401,259⟩,
  ⟨[15,15,12,7],0x4,0x500200401,262⟩,
  ⟨[15,15,12,8],0x3,0x200401,263⟩,
  ⟨[15,15,13,7],0x3,0x200401,268⟩]
def gateData45 : Array RowGate := #[
  ⟨[15,15,14,6],0x3,0x200401,275⟩,
  ⟨[16,9,9,9],0x5,0x20040100401,176⟩,
  ⟨[16,10,9,9],0x5,0x20040100401,177⟩,
  ⟨[16,10,10,8],0x5,0x20040100401,178⟩,
  ⟨[16,10,10,9],0x4,0x80100401,179⟩,
  ⟨[16,10,10,10],0x4,0x80100401,180⟩,
  ⟨[16,11,9,9],0x4,0x80100401,181⟩,
  ⟨[16,11,10,8],0x4,0x80100401,182⟩,
  ⟨[16,11,10,9],0x4,0x80100401,183⟩,
  ⟨[16,11,10,10],0x4,0x80100401,184⟩,
  ⟨[16,11,11,8],0x4,0x80100401,185⟩,
  ⟨[16,11,11,9],0x4,0x80100401,186⟩,
  ⟨[16,11,11,10],0x4,0x500100401,187⟩,
  ⟨[16,12,9,9],0x4,0x80100401,189⟩,
  ⟨[16,12,10,8],0x4,0x80100401,190⟩,
  ⟨[16,12,10,9],0x4,0x80100401,191⟩]
def gateData46 : Array RowGate := #[
  ⟨[16,12,10,10],0x4,0x500200401,192⟩,
  ⟨[16,12,11,8],0x4,0x80100401,193⟩,
  ⟨[16,12,11,9],0x4,0x500200401,194⟩,
  ⟨[16,12,12,7],0x4,0x80100401,197⟩,
  ⟨[16,12,12,8],0x4,0x80100401,198⟩,
  ⟨[16,13,9,9],0x4,0x500100401,203⟩,
  ⟨[16,13,10,8],0x4,0x500100401,204⟩,
  ⟨[16,13,10,9],0x4,0x500200401,205⟩,
  ⟨[16,13,11,8],0x4,0x500200401,207⟩,
  ⟨[16,13,12,7],0x4,0x500200401,211⟩,
  ⟨[16,14,9,9],0x4,0x500200401,224⟩,
  ⟨[16,14,10,8],0x4,0x500200401,225⟩,
  ⟨[17,9,9,9],0x5,0x20040100401,176⟩,
  ⟨[17,10,9,9],0x4,0x40100401,177⟩,
  ⟨[17,10,10,8],0x4,0x40100401,178⟩,
  ⟨[17,10,10,9],0x4,0x80100401,179⟩]
def gateData47 : Array RowGate := #[
  ⟨[17,11,9,9],0x4,0x80100401,181⟩,
  ⟨[17,11,10,8],0x4,0x80100401,182⟩,
  ⟨[9,9,9,9,9],0x85,0x1783b0000000000000000000000000000000000000000000000000000000000020080100401,491⟩,
  ⟨[10,9,9,9,9],0x85,0x1743b0000000000000000000000000000000000000000000000000000000000020080100401,491⟩,
  ⟨[10,10,9,9,9],0x84,0x1b43b0000000000000000000000000000000000000000000000000000000000000080100401,492⟩,
  ⟨[10,10,10,9,9],0x44,0x3b0000000000000000000000000000000000000000000000000000000000000500200401,493⟩,
  ⟨[10,10,10,10,8],0x44,0x3b0000000000000000000000000000000000000000000000000000000000000500200401,494⟩,
  ⟨[10,10,10,10,9],0x44,0x3b0000000000000000000000000000000000000000000000000000000000000080200401,495⟩,
  ⟨[10,10,10,10,10],0x44,0x5e0000000000000000000000000000000000000000000000000000000000000080200401,496⟩,
  ⟨[11,9,9,9,9],0x84,0x1743b0000000000000000000000000000000000000000000000000000000000000080100401,491⟩,
  ⟨[11,10,9,9,9],0x4,0x80200401,492⟩,
  ⟨[11,10,10,9,9],0x4,0x500200401,493⟩,
  ⟨[11,10,10,10,8],0x4,0x500200401,494⟩,
  ⟨[11,10,10,10,9],0x3,0x200401,495⟩,
  ⟨[11,10,10,10,10],0x3,0x200401,496⟩,
  ⟨[11,11,9,9,9],0x4,0x80100401,497⟩]
def gateData48 : Array RowGate := #[
  ⟨[11,11,10,9,9],0x3,0x200401,498⟩,
  ⟨[11,11,10,10,8],0x3,0x200401,499⟩,
  ⟨[11,11,10,10,9],0x3,0x200401,500⟩,
  ⟨[11,11,10,10,10],0x3,0x200401,501⟩,
  ⟨[11,11,11,9,9],0x3,0x200401,502⟩,
  ⟨[11,11,11,10,8],0x3,0x200401,503⟩,
  ⟨[11,11,11,10,9],0x3,0x200401,504⟩,
  ⟨[11,11,11,10,10],0x3,0x200401,505⟩,
  ⟨[11,11,11,11,8],0x3,0x200401,506⟩,
  ⟨[11,11,11,11,9],0x3,0x200401,507⟩,
  ⟨[11,11,11,11,10],0x3,0x200401,508⟩,
  ⟨[11,11,11,11,11],0x2,0x401,509⟩,
  ⟨[12,9,9,9,9],0x4,0x80100401,491⟩,
  ⟨[12,10,9,9,9],0x4,0x80200401,492⟩,
  ⟨[12,10,10,9,9],0x3,0x200401,493⟩,
  ⟨[12,10,10,10,8],0x3,0x200401,494⟩]
def gateData49 : Array RowGate := #[
  ⟨[12,10,10,10,9],0x3,0x200401,495⟩,
  ⟨[12,10,10,10,10],0x3,0x200401,496⟩,
  ⟨[12,11,9,9,9],0x3,0x200401,497⟩,
  ⟨[12,11,10,9,9],0x3,0x200401,498⟩,
  ⟨[12,11,10,10,8],0x3,0x200401,499⟩,
  ⟨[12,11,10,10,9],0x3,0x200401,500⟩,
  ⟨[12,11,10,10,10],0x3,0x1400401,501⟩,
  ⟨[12,11,11,9,9],0x3,0x200401,502⟩,
  ⟨[12,11,11,10,8],0x3,0x200401,503⟩,
  ⟨[12,11,11,10,9],0x3,0x1400401,504⟩,
  ⟨[12,11,11,10,10],0x3,0x200401,505⟩,
  ⟨[12,11,11,11,8],0x3,0x1400401,506⟩,
  ⟨[12,11,11,11,9],0x3,0x200401,507⟩,
  ⟨[12,11,11,11,10],0x2,0x401,508⟩,
  ⟨[12,11,11,11,11],0x2,0x401,509⟩,
  ⟨[12,12,9,9,9],0x3,0x200401,510⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,12,10,9,9],0x3,0x1400401,511⟩,
  ⟨[12,12,10,10,8],0x3,0x1400401,512⟩,
  ⟨[12,12,10,10,9],0x3,0x1400401,513⟩,
  ⟨[12,12,10,10,10],0x3,0x200401,514⟩,
  ⟨[12,12,11,9,9],0x3,0x1400401,515⟩,
  ⟨[12,12,11,10,8],0x3,0x1400401,516⟩,
  ⟨[12,12,11,10,9],0x3,0x200401,517⟩,
  ⟨[12,12,11,10,10],0x2,0x801,518⟩,
  ⟨[12,12,11,11,8],0x3,0x200401,519⟩,
  ⟨[12,12,11,11,9],0x2,0x401,520⟩,
  ⟨[12,12,11,11,10],0x2,0x801,521⟩,
  ⟨[12,12,12,9,9],0x3,0x200401,523⟩,
  ⟨[12,12,12,10,8],0x3,0x200401,524⟩,
  ⟨[12,12,12,10,9],0x2,0x801,525⟩,
  ⟨[12,12,12,10,10],0x2,0x801,526⟩,
  ⟨[12,12,12,11,8],0x2,0x401,527⟩]
def gateData51 : Array RowGate := #[
  ⟨[12,12,12,11,9],0x2,0x801,528⟩,
  ⟨[12,12,12,12,7],0x2,0x401,531⟩,
  ⟨[12,12,12,12,8],0x2,0x801,532⟩,
  ⟨[13,9,9,9,9],0x4,0x80100401,491⟩,
  ⟨[13,10,9,9,9],0x3,0x200401,492⟩,
  ⟨[13,10,10,9,9],0x3,0x200401,493⟩,
  ⟨[13,10,10,10,8],0x3,0x200401,494⟩,
  ⟨[13,10,10,10,9],0x3,0x200401,495⟩,
  ⟨[13,10,10,10,10],0x3,0x200401,496⟩,
  ⟨[13,11,9,9,9],0x3,0x200401,497⟩,
  ⟨[13,11,10,9,9],0x3,0x200401,498⟩,
  ⟨[13,11,10,10,8],0x3,0x200401,499⟩,
  ⟨[13,11,10,10,9],0x3,0x200401,500⟩,
  ⟨[13,11,10,10,10],0x3,0x1400401,501⟩,
  ⟨[13,11,11,9,9],0x3,0x200401,502⟩,
  ⟨[13,11,11,10,8],0x3,0x200401,503⟩]
def gateData52 : Array RowGate := #[
  ⟨[13,11,11,10,9],0x3,0x1400401,504⟩,
  ⟨[13,11,11,11,8],0x3,0x1400401,506⟩,
  ⟨[13,12,9,9,9],0x3,0x200401,510⟩,
  ⟨[13,12,10,9,9],0x3,0x1400401,511⟩,
  ⟨[13,12,10,10,8],0x3,0x1400401,512⟩,
  ⟨[13,12,10,10,9],0x3,0x1400401,513⟩,
  ⟨[13,12,11,9,9],0x3,0x1400401,515⟩,
  ⟨[13,12,11,10,8],0x3,0x1400401,516⟩,
  ⟨[13,13,9,9,9],0x3,0x1400401,537⟩,
  ⟨[13,13,10,9,9],0x3,0x1400801,538⟩,
  ⟨[13,13,10,10,8],0x3,0x1400401,539⟩,
  ⟨[14,9,9,9,9],0x3,0x100401,491⟩,
  ⟨[14,10,9,9,9],0x3,0x200401,492⟩,
  ⟨[14,10,10,9,9],0x3,0x200401,493⟩,
  ⟨[14,10,10,10,8],0x3,0x200401,494⟩,
  ⟨[14,11,9,9,9],0x3,0x200401,497⟩]
def gateData53 : Array RowGate := #[
  ⟨[9,9,9,9,9,9],0x3,0x200401,754⟩,
  ⟨[10,9,9,9,9,9],0x2,0x801,754⟩,
  ⟨[10,10,9,9,9,9],0x2,0x401,755⟩,
  ⟨[10,10,10,9,9,9],0x2,0x401,756⟩,
  ⟨[10,10,10,10,9,9],0x2,0x801,757⟩,
  ⟨[10,10,10,10,10,8],0x2,0x801,758⟩,
  ⟨[10,10,10,10,10,9],0x2,0x801,759⟩,
  ⟨[10,10,10,10,10,10],0x2,0x801,760⟩,
  ⟨[11,9,9,9,9,9],0x2,0x801,754⟩,
  ⟨[11,10,9,9,9,9],0x2,0x801,755⟩,
  ⟨[11,10,10,9,9,9],0x2,0x401,756⟩,
  ⟨[11,11,9,9,9,9],0x2,0x401,761⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 860
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [119,119,119,119,119,119,119,119,119,2,136,136,136,136,136,136,136,2,150,150,150,150,150,150,2,161,161,161,161,2,169,169,169,2,174,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [334,334,334,334,334,334,65,385,385,385,385,385,65,436,436,436,65,475,475,65,65,65,65,65,65,65,65,65,65,65,3,394,394,394,394,77,442,442,442,77,478,77,77,77,77,77,77,77,77,77,77,77,3,447,447,90,480,90,90,90,90,90,90,90,90,90,90,3,104,104,104,104,104,104,104,104,104,104,3,120,120,120,120,120,120,120,120,3,137,137,137,137,137,137,137,3,151,151,151,151,151,3,162,162,162,162,3,170,170,3,175,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [651,651,651,245,709,245,245,245,245,245,245,245,245,245,46,720,275,275,275,275,275,275,275,275,46,315,315,315,315,315,315,315,46,367,367,367,367,367,46,423,423,423,423,46,468,468,46,490,46,46,46,46,46,46,46,46,46,46,46,4,284,284,284,284,284,284,284,284,55,324,324,324,324,324,324,55,376,376,376,376,376,55,430,430,430,55,472,472,55,55,55,55,55,55,55,55,55,55,55,4,335,335,335,335,335,335,66,386,386,386,386,66,437,437,437,66,476,66,66,66,66,66,66,66,66,66,66,66,4,395,395,395,395,78,443,443,78,479,78,78,78,78,78,78,78,78,78,78,4,448,448,91,91,91,91,91,91,91,91,91,91,91,4,105,105,105,105,105,105,105,105,105,4,121,121,121,121,121,121,121,121,4,138,138,138,138,138,138,4,152,152,152,152,152,4,163,163,163,4,171,171,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [817,531,531,531,531,531,531,531,197,558,558,558,558,558,558,197,606,606,606,606,197,677,677,677,197,739,197,197,197,197,197,197,197,197,197,33,572,572,572,572,572,211,620,620,620,620,211,690,690,211,745,211,211,211,211,211,211,211,211,211,33,640,640,640,232,704,704,232,232,232,232,232,232,232,232,232,33,717,262,262,262,262,262,262,262,262,262,33,302,302,302,302,302,302,302,33,354,354,354,354,354,354,33,410,410,410,410,33,459,459,459,33,487,33,33,33,33,33,33,33,33,33,33,33,5,578,578,578,578,578,217,626,626,626,217,694,694,217,217,217,217,217,217,217,217,217,39,646,646,646,238,707,238,238,238,238,238,238,238,238,238,39,719,268,268,268,268,268,268,268,268,39,308,308,308,308,308,308,308,39,360,360,360,360,360,39,416,416,416,416,39,464,464,39,489,39,39,39,39,39,39,39,39,39,39,39,5,652,652,246,710,246,246,246,246,246,246,246,246,47,276,276,276,276,276,276,276,276,47,316,316,316,316,316,316,47,368,368,368,368,368,47,424,424,424,47,469,469,47,47,47,47,47,47,47,47,47,47,47,5,285,285,285,285,285,285,285,56,325,325,325,325,325,325,56,377,377,377,377,56,431,431,431,56,473,56,56,56,56,56,56,56,56,56,56,56,5,336,336,336,336,336,67,387,387,387,387,67,438,438,67,477,67,67,67,67,67,67,67,67,67,67,5,396,396,396,79,444,444,79,79,79,79,79,79,79,79,79,79,79,5,449,92,92,92,92,92,92,92,92,92,92,5,106,106,106,106,106,106,106,106,106,5,122,122,122,122,122,122,122,5,139,139,139,139,139,139,5,153,153,153,153,5,164,164,164,5,172,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [853,853,758,758,758,758,758,758,758,494,764,764,764,764,764,494,783,783,783,783,494,822,822,494,846,494,494,494,494,494,494,494,494,178,769,769,769,769,769,499,788,788,788,499,827,827,499,499,499,499,499,499,499,499,178,801,801,801,512,836,512,512,512,512,512,512,512,512,178,842,539,539,539,539,539,539,539,178,587,587,587,587,587,587,178,658,658,658,658,178,723,723,723,178,750,178,178,178,178,178,178,178,178,178,178,26,773,773,773,773,503,792,792,792,503,831,503,503,503,503,503,503,503,503,182,805,805,516,839,516,516,516,516,516,516,516,182,543,543,543,543,543,543,543,182,591,591,591,591,591,182,662,662,662,662,182,727,727,182,753,182,182,182,182,182,182,182,182,182,26,812,812,524,524,524,524,524,524,524,524,190,551,551,551,551,551,551,190,599,599,599,599,599,190,670,670,670,190,734,734,190,190,190,190,190,190,190,190,190,190,26,565,565,565,565,565,565,204,613,613,613,613,204,683,683,683,204,742,204,204,204,204,204,204,204,204,204,26,633,633,633,633,225,698,698,225,747,225,225,225,225,225,225,225,225,225,26,712,712,255,255,255,255,255,255,255,255,255,26,295,295,295,295,295,295,295,295,26,347,347,347,347,347,347,26,403,403,403,403,403,26,452,452,452,26,482,482,26,26,26,26,26,26,26,26,26,26,26,26,6,776,776,776,776,506,795,795,506,833,506,506,506,506,506,506,506,185,808,808,519,519,519,519,519,519,519,519,185,546,546,546,546,546,546,185,594,594,594,594,594,185,665,665,665,185,730,730,185,185,185,185,185,185,185,185,185,185,29,815,527,527,527,527,527,527,527,193,554,554,554,554,554,554,193,602,602,602,602,193,673,673,673,193,737,193,193,193,193,193,193,193,193,193,29,568,568,568,568,568,207,616,616,616,616,207,686,686,207,744,207,207,207,207,207,207,207,207,207,29,636,636,636,228,701,701,228,228,228,228,228,228,228,228,228,29,715,258,258,258,258,258,258,258,258,258,29,298,298,298,298,298,298,298,29,350,350,350,350,350,350,29,406,406,406,406,29,455,455,455,29,485,29,29,29,29,29,29,29,29,29,29,29,6,818,532,532,532,532,532,532,532,198,559,559,559,559,559,198,607,607,607,607,198,678,678,198,740,198,198,198,198,198,198,198,198,198,34,573,573,573,573,573,212,621,621,621,212,691,691,212,212,212,212,212,212,212,212,212,34,641,641,641,233,705,233,233,233,233,233,233,233,233,233,34,718,263,263,263,263,263,263,263,263,34,303,303,303,303,303,303,303,34,355,355,355,355,355,34,411,411,411,411,34,460,460,34,488,34,34,34,34,34,34,34,34,34,34,34,6,579,579,579,579,218,627,627,627,218,695,218,218,218,218,218,218,218,218,218,40,647,647,239,708,239,239,239,239,239,239,239,239,40,269,269,269,269,269,269,269,269,40,309,309,309,309,309,309,40,361,361,361,361,361,40,417,417,417,40,465,465,40,40,40,40,40,40,40,40,40,40,40,6,653,653,247,247,247,247,247,247,247,247,247,48,277,277,277,277,277,277,277,48,317,317,317,317,317,317,48,369,369,369,369,48,425,425,425,48,470,48,48,48,48,48,48,48,48,48,48,48,6,286,286,286,286,286,286,286,57,326,326,326,326,326,57,378,378,378,378,57,432,432,57,474,57,57,57,57,57,57,57,57,57,57,6,337,337,337,337,337,68,388,388,388,68,439,439,68,68,68,68,68,68,68,68,68,68,68,6,397,397,397,80,445,80,80,80,80,80,80,80,80,80,80,6,450,93,93,93,93,93,93,93,93,93,93,6,107,107,107,107,107,107,107,107,6,123,123,123,123,123,123,123,6,140,140,140,140,140,6,154,154,154,154,6,165,165,6,173,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [848,848,848,848,848,754,849,849,849,754,856,856,754,754,754,754,754,754,754,491,850,850,850,755,857,755,755,755,755,755,755,755,491,859,761,761,761,761,761,761,491,780,780,780,780,780,491,819,819,819,491,843,843,491,491,491,491,491,491,491,491,491,176,851,851,756,858,756,756,756,756,756,756,492,762,762,762,762,762,762,492,781,781,781,781,492,820,820,820,492,844,492,492,492,492,492,492,492,492,176,767,767,767,767,767,497,786,786,786,786,497,825,825,497,847,497,497,497,497,497,497,497,497,176,799,799,799,510,834,834,510,510,510,510,510,510,510,510,176,840,537,537,537,537,537,537,537,537,176,585,585,585,585,585,585,176,656,656,656,656,656,176,721,721,721,176,748,748,176,176,176,176,176,176,176,176,176,176,25,852,852,757,757,757,757,757,757,757,493,763,763,763,763,763,493,782,782,782,782,493,821,821,493,845,493,493,493,493,493,493,493,493,177,768,768,768,768,768,498,787,787,787,498,826,826,498,498,498,498,498,498,498,498,177,800,800,800,511,835,511,511,511,511,511,511,511,511,177,841,538,538,538,538,538,538,538,177,586,586,586,586,586,586,177,657,657,657,657,177,722,722,722,177,749,177,177,177,177,177,177,177,177,177,177,25,772,772,772,772,502,791,791,791,502,830,502,502,502,502,502,502,502,502,181,804,804,515,838,515,515,515,515,515,515,515,181,542,542,542,542,542,542,542,181,590,590,590,590,590,181,661,661,661,661,181,726,726,181,752,181,181,181,181,181,181,181,181,181,25,811,811,523,523,523,523,523,523,523,523,189,550,550,550,550,550,550,189,598,598,598,598,598,189,669,669,669,189,733,733,189,189,189,189,189,189,189,189,189,189,25,564,564,564,564,564,564,203,612,612,612,612,203,682,682,682,203,741,203,203,203,203,203,203,203,203,203,25,632,632,632,632,224,697,697,224,746,224,224,224,224,224,224,224,224,224,25,711,711,254,254,254,254,254,254,254,254,254,25,294,294,294,294,294,294,294,294,25,346,346,346,346,346,346,25,402,402,402,402,402,25,451,451,451,25,481,481,25,25,25,25,25,25,25,25,25,25,25,25,7,854,759,759,759,759,759,759,495,765,765,765,765,765,495,784,784,784,495,823,823,495,495,495,495,495,495,495,495,179,770,770,770,770,500,789,789,789,500,828,500,500,500,500,500,500,500,500,179,802,802,513,837,513,513,513,513,513,513,513,179,540,540,540,540,540,540,540,179,588,588,588,588,588,179,659,659,659,659,179,724,724,179,751,179,179,179,179,179,179,179,179,179,27,774,774,774,774,504,793,793,504,832,504,504,504,504,504,504,504,183,806,806,517,517,517,517,517,517,517,517,183,544,544,544,544,544,544,183,592,592,592,592,592,183,663,663,663,183,728,728,183,183,183,183,183,183,183,183,183,183,27,813,525,525,525,525,525,525,525,191,552,552,552,552,552,552,191,600,600,600,600,191,671,671,671,191,735,191,191,191,191,191,191,191,191,191,27,566,566,566,566,566,205,614,614,614,614,205,684,684,205,743,205,205,205,205,205,205,205,205,205,27,634,634,634,226,699,699,226,226,226,226,226,226,226,226,226,27,713,256,256,256,256,256,256,256,256,256,27,296,296,296,296,296,296,296,27,348,348,348,348,348,348,27,404,404,404,404,27,453,453,453,27,483,27,27,27,27,27,27,27,27,27,27,27,7,777,777,777,507,796,796,507,507,507,507,507,507,507,507,186,809,520,520,520,520,520,520,520,186,547,547,547,547,547,547,186,595,595,595,595,186,666,666,666,186,731,186,186,186,186,186,186,186,186,186,30,816,528,528,528,528,528,528,528,194,555,555,555,555,555,194,603,603,603,603,194,674,674,194,738,194,194,194,194,194,194,194,194,194,30,569,569,569,569,569,208,617,617,617,208,687,687,208,208,208,208,208,208,208,208,208,30,637,637,637,229,702,229,229,229,229,229,229,229,229,229,30,716,259,259,259,259,259,259,259,259,30,299,299,299,299,299,299,299,30,351,351,351,351,351,30,407,407,407,407,30,456,456,30,486,30,30,30,30,30,30,30,30,30,30,30,7,533,533,533,533,533,533,199,560,560,560,560,560,199,608,608,608,199,679,679,199,199,199,199,199,199,199,199,199,35,574,574,574,574,213,622,622,622,213,692,213,213,213,213,213,213,213,213,213,35,642,642,234,706,234,234,234,234,234,234,234,234,35,264,264,264,264,264,264,264,264,35,304,304,304,304,304,304,35,356,356,356,356,356,35,412,412,412,35,461,461,35,35,35,35,35,35,35,35,35,35,35,7,580,580,580,580,219,628,628,219,696,219,219,219,219,219,219,219,219,41,648,648,240,240,240,240,240,240,240,240,240,41,270,270,270,270,270,270,270,41,310,310,310,310,310,310,41,362,362,362,362,41,418,418,418,41,466,41,41,41,41,41,41,41,41,41,41,41,7,654,248,248,248,248,248,248,248,248,49,278,278,278,278,278,278,278,49,318,318,318,318,318,49,370,370,370,370,49,426,426,49,471,49,49,49,49,49,49,49,49,49,49,7,287,287,287,287,287,287,58,327,327,327,327,327,58,379,379,379,58,433,433,58,58,58,58,58,58,58,58,58,58,58,7,338,338,338,338,69,389,389,389,69,440,69,69,69,69,69,69,69,69,69,69,7,398,398,81,446,81,81,81,81,81,81,81,81,81,81,7,94,94,94,94,94,94,94,94,94,7,108,108,108,108,108,108,108,108,7,124,124,124,124,124,124,7,141,141,141,141,141,7,155,155,155,7,166,166,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [855,760,760,760,760,760,760,496,766,766,766,766,496,785,785,785,496,824,496,496,496,496,496,496,496,496,180,771,771,771,771,501,790,790,501,829,501,501,501,501,501,501,501,180,803,803,514,514,514,514,514,514,514,514,180,541,541,541,541,541,541,180,589,589,589,589,589,180,660,660,660,180,725,725,180,180,180,180,180,180,180,180,180,180,28,775,775,775,505,794,794,505,505,505,505,505,505,505,505,184,807,518,518,518,518,518,518,518,184,545,545,545,545,545,545,184,593,593,593,593,184,664,664,664,184,729,184,184,184,184,184,184,184,184,184,28,814,526,526,526,526,526,526,526,192,553,553,553,553,553,192,601,601,601,601,192,672,672,192,736,192,192,192,192,192,192,192,192,192,28,567,567,567,567,567,206,615,615,615,206,685,685,206,206,206,206,206,206,206,206,206,28,635,635,635,227,700,227,227,227,227,227,227,227,227,227,28,714,257,257,257,257,257,257,257,257,28,297,297,297,297,297,297,297,28,349,349,349,349,349,28,405,405,405,405,28,454,454,28,484,28,28,28,28,28,28,28,28,28,28,28,8,778,778,778,508,797,508,508,508,508,508,508,508,187,810,521,521,521,521,521,521,521,187,548,548,548,548,548,187,596,596,596,596,187,667,667,187,732,187,187,187,187,187,187,187,187,187,31,529,529,529,529,529,529,195,556,556,556,556,556,195,604,604,604,195,675,675,195,195,195,195,195,195,195,195,195,31,570,570,570,570,209,618,618,618,209,688,209,209,209,209,209,209,209,209,209,31,638,638,230,703,230,230,230,230,230,230,230,230,31,260,260,260,260,260,260,260,260,31,300,300,300,300,300,300,31,352,352,352,352,352,31,408,408,408,31,457,457,31,31,31,31,31,31,31,31,31,31,31,8,534,534,534,534,534,534,200,561,561,561,561,200,609,609,609,200,680,200,200,200,200,200,200,200,200,200,36,575,575,575,575,214,623,623,214,693,214,214,214,214,214,214,214,214,36,643,643,235,235,235,235,235,235,235,235,235,36,265,265,265,265,265,265,265,36,305,305,305,305,305,305,36,357,357,357,357,36,413,413,413,36,462,36,36,36,36,36,36,36,36,36,36,36,8,581,581,581,220,629,629,220,220,220,220,220,220,220,220,220,42,649,241,241,241,241,241,241,241,241,42,271,271,271,271,271,271,271,42,311,311,311,311,311,42,363,363,363,363,42,419,419,42,467,42,42,42,42,42,42,42,42,42,42,8,655,249,249,249,249,249,249,249,249,50,279,279,279,279,279,279,50,319,319,319,319,319,50,371,371,371,50,427,427,50,50,50,50,50,50,50,50,50,50,50,8,288,288,288,288,288,288,59,328,328,328,328,59,380,380,380,59,434,59,59,59,59,59,59,59,59,59,59,8,339,339,339,339,70,390,390,70,441,70,70,70,70,70,70,70,70,70,70,8,399,399,82,82,82,82,82,82,82,82,82,82,8,95,95,95,95,95,95,95,95,95,8,109,109,109,109,109,109,109,8,125,125,125,125,125,125,8,142,142,142,142,8,156,156,156,8,167,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [779,779,509,798,509,509,509,509,509,509,509,188,522,522,522,522,522,522,188,549,549,549,549,549,188,597,597,597,188,668,668,188,188,188,188,188,188,188,188,188,32,530,530,530,530,530,530,196,557,557,557,557,196,605,605,605,196,676,196,196,196,196,196,196,196,196,196,32,571,571,571,571,210,619,619,210,689,210,210,210,210,210,210,210,210,32,639,639,231,231,231,231,231,231,231,231,231,32,261,261,261,261,261,261,261,32,301,301,301,301,301,301,32,353,353,353,353,32,409,409,409,32,458,32,32,32,32,32,32,32,32,32,32,32,9,535,535,535,535,535,201,562,562,562,562,201,610,610,201,681,201,201,201,201,201,201,201,201,37,576,576,576,215,624,624,215,215,215,215,215,215,215,215,215,37,644,236,236,236,236,236,236,236,236,37,266,266,266,266,266,266,266,37,306,306,306,306,306,37,358,358,358,358,37,414,414,37,463,37,37,37,37,37,37,37,37,37,37,9,582,582,582,221,630,221,221,221,221,221,221,221,221,43,650,242,242,242,242,242,242,242,242,43,272,272,272,272,272,272,43,312,312,312,312,312,43,364,364,364,43,420,420,43,43,43,43,43,43,43,43,43,43,43,9,250,250,250,250,250,250,250,51,280,280,280,280,280,280,51,320,320,320,320,51,372,372,372,51,428,51,51,51,51,51,51,51,51,51,51,9,289,289,289,289,289,60,329,329,329,329,60,381,381,60,435,60,60,60,60,60,60,60,60,60,60,9,340,340,340,71,391,391,71,71,71,71,71,71,71,71,71,71,9,400,83,83,83,83,83,83,83,83,83,83,9,96,96,96,96,96,96,96,96,9,110,110,110,110,110,110,110,9,126,126,126,126,126,9,143,143,143,143,9,157,157,9,168,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [536,536,536,536,536,202,563,563,563,202,611,611,202,202,202,202,202,202,202,202,202,38,577,577,577,216,625,216,216,216,216,216,216,216,216,38,645,237,237,237,237,237,237,237,237,38,267,267,267,267,267,267,38,307,307,307,307,307,38,359,359,359,38,415,415,38,38,38,38,38,38,38,38,38,38,38,10,583,583,222,631,222,222,222,222,222,222,222,222,44,243,243,243,243,243,243,243,44,273,273,273,273,273,273,44,313,313,313,313,44,365,365,365,44,421,44,44,44,44,44,44,44,44,44,44,10,251,251,251,251,251,251,251,52,281,281,281,281,281,52,321,321,321,321,52,373,373,52,429,52,52,52,52,52,52,52,52,52,52,10,290,290,290,290,290,61,330,330,330,61,382,382,61,61,61,61,61,61,61,61,61,61,10,341,341,341,72,392,72,72,72,72,72,72,72,72,72,72,10,401,84,84,84,84,84,84,84,84,84,10,97,97,97,97,97,97,97,97,10,111,111,111,111,111,111,10,127,127,127,127,127,10,144,144,144,10,158,158,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [584,584,223,223,223,223,223,223,223,223,45,244,244,244,244,244,244,244,45,274,274,274,274,274,45,314,314,314,314,45,366,366,45,422,45,45,45,45,45,45,45,45,45,45,11,252,252,252,252,252,252,53,282,282,282,282,282,53,322,322,322,53,374,374,53,53,53,53,53,53,53,53,53,53,11,291,291,291,291,62,331,331,331,62,383,62,62,62,62,62,62,62,62,62,62,11,342,342,73,393,73,73,73,73,73,73,73,73,73,11,85,85,85,85,85,85,85,85,85,11,98,98,98,98,98,98,98,11,112,112,112,112,112,112,11,128,128,128,128,11,145,145,145,11,159,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [253,253,253,253,253,253,54,283,283,283,283,54,323,323,323,54,375,54,54,54,54,54,54,54,54,54,54,12,292,292,292,292,63,332,332,63,384,63,63,63,63,63,63,63,63,63,12,343,343,74,74,74,74,74,74,74,74,74,74,12,86,86,86,86,86,86,86,86,12,99,99,99,99,99,99,99,12,113,113,113,113,113,12,129,129,129,129,12,146,146,12,160,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [293,293,293,64,333,333,64,64,64,64,64,64,64,64,64,64,13,344,75,75,75,75,75,75,75,75,75,13,87,87,87,87,87,87,87,87,13,100,100,100,100,100,100,13,114,114,114,114,114,13,130,130,130,13,147,147,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [345,76,76,76,76,76,76,76,76,76,14,88,88,88,88,88,88,88,14,101,101,101,101,101,101,14,115,115,115,115,14,131,131,131,14,148,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [89,89,89,89,89,89,89,15,102,102,102,102,102,15,116,116,116,116,15,132,132,15,149,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [103,103,103,103,103,16,117,117,117,16,133,133,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [118,118,118,17,134,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [135,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,0]
  | 25 => [23,23,23,0]
  | 26 => [24,24,0]
  | 27 => [0]
  | 28 => [0]
  | 29 => [0]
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
  | 41 => []
  | 42 => []
  | 43 => []
  | 44 => []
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
  | 80 => [0]
  | _ => []


end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible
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
end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible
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

private theorem gateBlocks_13_27 (b : ℕ) (low : 13 ≤ b) (high : b < 27) : gateBlock b=true := by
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
  · exact gateBlock26

private theorem gateBlocks_0_27 (b : ℕ) (low : 0 ≤ b) (high : b < 27) : gateBlock b=true := by
  by_cases bound : b < 13
  · exact gateBlocks_0_13 b low bound
  · exact gateBlocks_13_27 b (by omega) high

private theorem gateBlocks_27_40 (b : ℕ) (low : 27 ≤ b) (high : b < 40) : gateBlock b=true := by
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
  · exact gateBlock37
  · exact gateBlock38
  · exact gateBlock39

private theorem gateBlocks_40_54 (b : ℕ) (low : 40 ≤ b) (high : b < 54) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_27_54 (b : ℕ) (low : 27 ≤ b) (high : b < 54) : gateBlock b=true := by
  by_cases bound : b < 40
  · exact gateBlocks_27_40 b low bound
  · exact gateBlocks_40_54 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 54) : gateBlock b=true := by
  by_cases bound : b < 27
  · exact gateBlocks_0_27 b low bound
  · exact gateBlocks_27_54 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 860:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 80 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 40 2 0 80

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 80 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 80 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=80) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 80 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 40 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible
open ToroidalSide80Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 80)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=80 ∧ b*a/80 < width (gateData id).cap 0 0)
  | [],_ => false

def rootOK (s : List ℕ) (id : ℕ) : Bool := canStart s.reverse id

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
  (enum 39 b b (80-b)).map (b::·)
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
private theorem byFirst_2_11 (b : ℕ) (low : 2 ≤ b) (high : b < 11) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_11_21 (b : ℕ) (low : 11 ≤ b) (high : b < 21) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first11
  · exact first12
  · exact first13
  · exact first14
  · exact first15
  · exact first16
  · exact first17
  · exact first18
  · exact first19
  · exact first20

private theorem byFirst_2_21 (b : ℕ) (low : 2 ≤ b) (high : b < 21) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 11
  · exact byFirst_2_11 b low bound
  · exact byFirst_11_21 b (by omega) high

private theorem byFirst_21_31 (b : ℕ) (low : 21 ≤ b) (high : b < 31) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27
  · exact first28
  · exact first29
  · exact first30

private theorem byFirst_31_41 (b : ℕ) (low : 31 ≤ b) (high : b < 41) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38
  · exact first39
  · exact first40

private theorem byFirst_21_41 (b : ℕ) (low : 21 ≤ b) (high : b < 41) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 31
  · exact byFirst_21_31 b low bound
  · exact byFirst_31_41 b (by omega) high

private theorem byFirst_2_41 (b : ℕ) (low : 2 ≤ b) (high : b < 41) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 21
  · exact byFirst_2_21 b low bound
  · exact byFirst_21_41 b (by omega) high

private theorem byFirst_41_51 (b : ℕ) (low : 41 ≤ b) (high : b < 51) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_51_61 (b : ℕ) (low : 51 ≤ b) (high : b < 61) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_41_61 (b : ℕ) (low : 41 ≤ b) (high : b < 61) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 51
  · exact byFirst_41_51 b low bound
  · exact byFirst_51_61 b (by omega) high

private theorem byFirst_61_71 (b : ℕ) (low : 61 ≤ b) (high : b < 71) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_71_81 (b : ℕ) (low : 71 ≤ b) (high : b < 81) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_61_81 (b : ℕ) (low : 61 ≤ b) (high : b < 81) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 71
  · exact byFirst_61_71 b low bound
  · exact byFirst_71_81 b (by omega) high

private theorem byFirst_41_81 (b : ℕ) (low : 41 ≤ b) (high : b < 81) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 61
  · exact byFirst_41_61 b low bound
  · exact byFirst_61_81 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 81) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 41
  · exact byFirst_2_41 b low bound
  · exact byFirst_41_81 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [80,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 80 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=80 ∧
      b*a/80 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide80Irreducible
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
namespace ToroidalSide80Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 80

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

end ToroidalSide80Strong
end

section
namespace ToroidalSide80Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 80 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [80,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[80,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [80,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide80Strong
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
namespace ToroidalSide80Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide80Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→80 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 80 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [80,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=80)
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
  change c.sum=80 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 80 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=80)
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

end ToroidalSide80Irreducible
end

section
namespace ToroidalSide80Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide80Strong
theorem shape80 (A : K→Finset K) (mass : (∑i,(A i).card)=80)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide80Irreducible
end
end ToroidalR8Vertical80

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical80.ToroidalSide80Irreducible.shape80
