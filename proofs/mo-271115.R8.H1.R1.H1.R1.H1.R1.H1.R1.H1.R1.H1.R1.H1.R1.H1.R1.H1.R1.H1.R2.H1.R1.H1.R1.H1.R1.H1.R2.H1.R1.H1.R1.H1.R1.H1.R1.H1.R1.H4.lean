import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 84 by 84 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical84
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
namespace ToroidalSide84Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (84*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 84+15 ∧ 3*(3*t+4*q) ≤ 84+8 ∧ 3*p+2*(3*t+4*q) ≤ 84+1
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

end ToroidalSide84Strong
end

section
namespace ToroidalSide84Irreducible
open ToroidalSide84Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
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
  let y:=84-r-2*p-3*t-4*q
  [84-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=84-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 84 ∧ (q=0 ∨ bound < 84*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 84*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 84*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((84*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(84*(e:ℤ)-a*x)+(b:ℤ)*(84*f-a*y)+(c:ℤ)*(84*g-a*p)+(d:ℤ)*(84*k-a*t)+(u:ℤ)*(84*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=84-(a+rest.sum)-2*p-3*t-4*q
  let x:=84-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 84 ∧ (q=0 ∨ bound < 84*u) := of_decide_eq_true ok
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
  have sc : 84*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((84*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 84*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 84*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [84-a,a,0,0,0]) : Wins (a::rest) [84,0,0,0,0] := by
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
  change Wins rest [84-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=84)
    (later : ∀ f : ℕ, f ≤ b*a/84 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [84,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 84-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 84*f ≤ b*a := by
    change score 4 b [84-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((84*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [84-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [84-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [84] [84,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,84,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (10*(p+29*(t+11*q))))%1024)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (10*(p+29*(t+11*q))))%1024)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide84Irreducible

end

section
namespace ToroidalSide84Irreducible
set_option maxRecDepth 16000 in
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,2,0),(1,2,1,0),(1,2,3,0),(1,1,1,8),(1,1,1,9),(1,1,1,10),(1,1,1,11),(1,2,2,0),(1,1,0,0),(1,1,1,5),(1,1,1,7),(1,1,1,12),(1,1,1,6),(1,1,1,13),(1,1,1,4),(1,1,1,14),(1,2,1,10),(1,2,1,9),(1,2,1,8),(1,2,1,11),(1,1,1,15),(1,2,1,7),(1,2,1,12),(1,2,1,6),(1,1,1,16),(1,2,1,5),(1,2,1,13),(1,1,2,8),(1,2,2,10),(1,3,2,0),(1,1,2,11),(1,2,0,0),(1,1,1,17),(1,1,2,9),(1,1,1,18),(1,2,2,8),(1,1,2,7),(1,2,1,14),(1,3,2,8),(1,2,2,9),(1,2,3,9),(1,1,2,12),(1,1,2,10),(1,2,3,10),(1,1,1,19),(1,3,2,9),(1,2,1,4),(1,2,3,8),(1,1,2,6),(1,2,2,11),(1,3,2,10),(1,2,2,6),(1,2,2,12),(1,2,3,12),(1,3,2,6),(1,1,1,21),(1,3,2,12),(1,2,3,11),(1,3,2,13),(1,1,1,22),(1,3,2,11),(1,1,2,5),(1,1,5,0),(1,2,1,15),(1,3,2,15),(1,3,3,0),(1,3,2,14),(1,3,2,7),(1,2,3,7),(1,1,2,14),(1,1,2,13),(1,1,1,20),(1,1,0,7),(1,2,2,5),(1,3,2,5),(1,2,1,16),(1,2,3,6),(1,2,2,7),(1,2,2,14),(1,1,1,25),(1,2,3,13),(1,3,2,17),(1,3,3,9),(1,3,3,6),(1,2,5,0),(220,328,900,0),(252,336,840,0),(14,28,56,0),(158,154,553,0),(6,1,27,0),(18,18,54,0),(660,897,1856,0),(144,72,648,1225),(3650,11972,15111,28909),(42,54,1,0),(1,2,3,14),(1,3,2,20),(1,2,2,13),(1,3,2,18),(1,1,1,27),(1,1,1,26),(1,1,0,8),(1,1,0,4),(1,2,3,5),(2,3,0,0),(168,1,588,0),(226,216,673,0),(36,62,1,0),(407,575,1521,0),(84,1,336,0),(136,188,502,0),(245,455,1029,0),(168,336,672,0),(219,321,699,0),(41,110,171,0),(112,168,1,0),(194,333,734,0),(84,126,1,0),(4,9,21,0),(4,8,25,0),(14,21,56,0),(15,29,53,0),(26,38,78,0),(126,252,504,0),(98,124,248,0),(103,128,316,0),(148,143,439,0),(242,298,902,0),(200,284,740,0),(149,121,610,0),(55,66,280,0),(326,349,1007,0),(23,45,92,0),(170,143,476,0),(143,221,451,0),(94,124,335,0),(144,160,490,0),(112,170,410,0),(78,110,284,0),(81,35,304,0),(158,226,545,0),(14,27,75,0),(22,35,104,0),(12,1,60,0),(12,26,62,0),(16,32,79,0),(41,53,157,0),(11,22,46,0),(5,9,20,0),(32,40,120,0),(33,47,132,0),(33,44,111,0),(11,17,38,0),(18,20,56,0),(23,25,67,0),(32,40,134,0),(6,1,30,0),(11,18,48,0),(19,15,76,0),(20,19,81,0),(27,38,93,0),(22,24,67,0),(17,22,68,0),(25,36,100,0),(30,42,84,0),(27,42,87,0),(24,36,78,0),(168,1,840,0),(265,339,1144,0),(278,362,1199,0),(210,294,1,0),(325,573,1194,0),(265,326,1060,0),(226,189,867,0),(717,769,2385,0),(132,132,556,0),(536,630,1928,0),(465,643,1860,0),(168,1,672,0),(181,351,735,0),(310,465,1024,0),(58,116,226,0),(194,240,549,0),(252,1,672,0),(22436,26696,71,177217),(504,672,1344,0),(504,672,1,0),(261,373,732,0),(847,1066,2333,0),(27,32,117,0),(12,23,52,0),(43,58,136,0),(14,21,49,0),(33,38,106,0),(9,13,42,0),(48,65,133,0),(14,21,42,0),(1872,2016,72,13537),(1296,1296,3888,10153),(42,53,105,0),(2160,2592,72,15913),(1152,1512,3744,8929),(1728,1728,5184,13537),(12,1,40,0),(432,864,1728,3385),(42,63,105,0),(28,44,78,0),(24,30,78,0),(28,42,84,0),(1008,1152,72,7345),(1296,1728,72,9721),(1656,2376,3600,12673),(56,70,140,0),(28,35,77,0),(2592,3456,72,19441),(1296,1296,3240,10153),(416,659,1365,0),(117,239,412,0),(21316,31974,73,142935),(15987,21535,63510,112421),(336,420,1,0),(181,244,425,0),(15987,26645,73,110815),(5329,73,21316,40151),(13578,17520,73,91543),(13067,19783,26499,90740),(668,784,1860,0),(252,336,672,0),(406,686,980,0),(131,164,357,0),(103,104,309,0),(15987,21316,73,109209),(310,434,840,0),(293,408,837,0),(3844,5766,62,30691),(11,18,1,0),(76,96,178,0),(130,179,341,0),(3108,6216,11026,21461),(66,108,1,0),(148,185,388,0),(2048,64,8192,15361),(1767,2328,2427,0),(32,36,1,0),(672,968,2256,0),(640,832,2330,0),(380,626,1591,0),(840,924,2688,0),(1596,2352,4200,0),(607,1050,1662,0),(603,999,1800,0),(69,118,287,0),(125,167,1,0),(71,120,301,0),(122,150,413,0),(159,169,498,0),(135,184,420,0),(158,214,524,0),(81,79,241,0),(118,141,398,0),(110,141,383,0),(42,59,150,0),(193,330,635,0),(226,327,709,0),(69,94,205,0),(223,253,189,0),(86,123,107,0),(390,575,562,0),(240,386,383,0),(4002,5382,69,44161),(9936,13593,69,108676),(11592,17388,7038,126271),(972,1458,54,13501),(210,276,281,0),(165,300,276,0),(9936,12489,69,108676),(12558,18354,4416,136621),(4860,6804,54,67501),(334,378,52,0),(458,534,295,0),(462,619,453,0),(222,294,274,0),(672,964,742,0),(584,976,756,0),(278,442,403,0),(10971,14490,69,122131),(6072,8832,3588,67621),(4860,5832,54,67501),(3888,3888,5832,54001),(416,481,260,0),(742,1022,588,0),(296,609,326,0),(231,455,304,0),(14283,19044,69,162496),(10971,15249,2898,121096),(5832,6804,54,81001),(21,27,1,0),(24,30,1,0),(40,53,118,0),(84,120,288,0),(490,700,70,4761),(1470,1820,4830,14701),(36,48,1,0),(34,48,112,0),(28,39,86,0),(43,65,150,0),(16,23,50,0),(700,1050,70,6931),(840,1400,3220,8821),(45,65,86,0),(72,100,186,0),(28,37,52,0),(66,92,140,0),(24,36,58,0),(2310,2870,70,22611),(1120,1540,70,11061),(2450,3570,5460,25131),(25,36,46,0),(25,38,51,0),(39,62,78,0),(2450,3500,70,24921),(2380,3570,5250,24711),(448,448,1344,5713),(2800,3850,70,28771),(2450,3150,70,24431),(4060,5810,3430,41301),(4900,7000,7700,50261),(1120,1792,56,14281),(97,126,88,0),(1750,2520,70,18341),(3920,5180,2730,39411),(2100,3570,3640,22261),(672,1008,56,8569),(1456,2296,3248,18761),(90,113,87,0),(121,161,138,0),(2800,3850,70,29191),(1,1,0,10),(3150,4410,2660,32411),(5670,8400,5460,58171),(7350,11550,9450,76021),(3010,5460,4340,31431),(896,1008,56,11145),(1120,1568,1792,14337),(336,56,448,4201),(32,38,41,0),(94,116,85,0),(141,180,119,0),(560,700,70,5881),(2800,3500,70,28981),(3640,5040,2520,37521),(4340,6650,4340,45361),(1568,2016,56,19993),(2240,2912,3360,28561),(560,672,784,7057),(252,336,1,0),(595,940,2035,0),(588,756,1,0),(433,581,844,0),(627,1039,1614,0),(862,1425,2263,0),(574,946,1698,0),(18815,29891,71,178140),(6035,6319,18602,59996),(294,378,1,0),(717,956,1155,0),(1452,2055,3088,0),(100,166,300,0),(103,206,245,0),(22862,26696,71,203061),(47215,68302,105222,443964),(588,672,1,0),(608,771,845,0),(813,975,1509,0),(35287,50410,71,331358),(23856,37701,31950,227059),(1428,1764,2268,0),(1860,2706,2858,0),(30672,37701,71,282439),(57723,83709,43239,542725),(22010,34222,31808,210445),(33583,47641,52185,315667),(6902,10556,58,79171),(958,1246,1245,0),(873,1284,1282,0),(1392,2088,2460,0),(22720,30814,71,215983),(1,1,0,9),(40754,55096,32376,380277),(37346,57510,43381,356279),(32589,51546,59285,318436),(15407,30175,26128,151373),(20184,30276,58,232987),(865,996,739,0),(1240,1444,1392,0),(1382,1836,1362,0),(562,873,651,0),(12851,16898,71,121837),(15975,23359,27264,155988),(20164,30246,20164,191985),(14697,25489,20093,143989),(59001,103873,77390,564877),(9301,17253,14626,89532),(11368,15892,58,131951),(21692,29174,38222,250329),(28478,43384,41760,328745),(1440,45,4410,21659),(24,29,1,0),(40,50,75,0),(43,61,112,0),(46,69,124,0),(2592,3888,72,22249),(38,53,76,0),(61,88,123,0),(14,21,35,0),(2592,3456,72,21745),(936,1296,2016,8209),(42,49,63,0),(52,67,81,0),(15,20,31,0),(28,45,56,0),(74,129,148,0),(1152,1728,72,10081),(3024,4464,4320,26065),(1224,1872,2520,10873),(1224,1800,2448,10801),(83,104,138,0),(63,81,115,0),(35,56,70,0),(3024,3888,72,25777),(3312,4896,2016,28657),(6336,9504,9072,55297),(4536,7344,7488,40105),(600,900,60,6181),(900,1500,2400,9541),(68,86,96,0),(77,102,123,0),(2304,2448,72,19081),(504,648,72,4321),(3744,5328,1728,32257),(3312,5112,3672,29017),(1944,3096,3240,17353),(1140,1800,60,12001),(48,48,192,637),(158,202,145,0),(140,208,176,0),(140,231,196,0),(66,118,99,0),(9,1,16,0),(3456,4320,72,29953),(1008,1440,72,9001),(5184,6480,3888,43633),(5544,8136,5328,48169),(3816,6192,5040,33913),(5760,10368,7992,51409),(2592,72,3888,22465),(2160,2880,60,22321),(1140,1500,1920,11761),(1980,2760,3360,20581),(252,294,1,0),(672,840,1512,0),(210,294,462,0),(1014,1273,2131,0),(420,672,1176,0),(84,168,210,0),(31974,42632,73,244113),(22922,34383,46793,181479),(10658,15987,21316,85119),(756,924,1008,0),(574,718,1005,0),(868,1064,1708,0),(31974,42632,73,245719),(21316,31974,31974,168631),(98,114,376,0),(365,438,679,0),(672,840,1344,0),(23068,32704,73,186297),(3723,4818,73,28909),(52195,75555,36354,410334),(37303,53290,58619,295505),(372,411,744,0),(632,846,915,0),(144,174,372,0),(763,1123,1375,0),(32485,38836,73,251340),(31974,37303,73,241704),(51392,68620,11607,394274),(17739,25112,25112,140526),(3066,73,4672,24091),(23064,34596,62,214831),(19468,35340,46872,189597),(572,662,1144,0),(71,103,142,0),(287,499,587,0),(1776,2886,74,13321),(8214,10952,74,56981),(7178,12358,16798,54761),(505,643,949,0),(189,281,339,0),(434,754,868,0),(16428,19166,74,111371),(9990,11544,11692,67341),(20,32,1,0),(22,38,28,0),(56,134,44,0),(175,207,1,0),(438,990,309,0),(924,1176,1,0),(1385,2040,1320,0),(1775,4973,1239,0),(92,250,180,0),(851,1256,2012,0),(2469,5680,2832,0),(1646,5042,1701,0),(143,204,90,0),(295,365,431,0),(214,557,269,0),(182,437,119,0),(10404,17340,68,147697),(1972,3060,68,27201),(3264,5780,272,45153),(12852,27336,9996,182785),(9384,18564,3808,129473),(1,2,2,15),(22032,52292,15436,307633),(2652,7956,2176,36993),(1,1,1,24),(356,436,672,0),(490,688,636,0),(580,740,328,0),(40,60,38,0),(472,1264,500,0),(700,1792,560,0),(181,623,303,0),(278,1090,557,0),(11523,16836,69,146626),(10143,14007,69,125581),(12006,18906,5313,150766),(22218,41262,11109,283591),(32706,73485,20838,422281),(23253,51336,16491,301186),(23529,64308,16215,303946),(4554,17457,3726,58996),(8142,69,18216,106951),(4554,5658,9867,58651),(162,207,109,0),(148,224,107,0),(184,326,124,0),(87,220,65,0),(82,184,68,0),(68,260,130,0),(58,183,94,0),(16,81,27,0),(1190,2100,70,14981),(2660,3430,70,29821),(1400,1750,70,15331),(2380,3430,420,26881),(3360,4620,70,36891),(3710,6230,1400,42701),(11550,25200,8050,139441),(7000,14000,4550,82531),(1820,4760,1680,22121),(6580,15960,4970,78401),(3010,10080,1960,35911),(1,2,3,16),(1,1,1,28),(1367,1938,1098,0),(940,1216,1084,0),(1163,1845,822,0),(991,2403,905,0),(562,1601,805,0),(770,3867,1289,0),(45369,60492,71,479038),(1775,2343,71,18461),(45369,50410,71,438426),(20874,32376,31027,227982),(23856,29820,4118,234443),(70574,110902,35287,740247),(52611,96276,33015,562108),(113245,275551,94572,1263588),(136107,302460,95779,1479570),(70716,213426,56871,778090),(1,3,2,16),(1,2,3,15),(4320,13500,13500,80809),(1,1,1,23),(108,142,128,0),(187,219,140,0),(35,49,35,0),(83,256,128,0),(63,330,110,0),(38,183,53,0),(4032,5544,5256,39097),(3744,4680,1584,34273),(4032,4536,1224,35065),(2088,2880,1368,19441),(3672,4752,1944,32977),(5688,9720,3816,55081),(11664,25920,8208,117361),(3240,6408,2088,31537),(7200,20304,6768,74161),(600,900,60,6961),(900,1560,1200,10741),(336,1152,1152,5593),(48,48,240,817),(180,864,36,4201),(1773,2507,1291,0),(332,398,332,0),(1006,2776,1388,0),(450,1677,525,0),(621,2495,987,0),(808,3183,1061,0),(117,897,299,0),(69423,91980,44238,580570),(23944,28178,17885,191115),(98769,148044,55261,835924),(52195,97528,40369,463332),(39712,107748,30587,371790),(42340,98258,28908,380623),(3358,12118,6059,33727),(44822,149431,74752,448075),(31974,159870,53290,316383),(22692,28024,62,221651),(30752,38440,62,297353),(28024,40424,2728,278257),(26908,38440,26908,268027),(50778,111166,49662,542873),(1,3,3,12),(3519,12954,12954,51679),(8160,51,27540,110001),(8160,8160,26979,107757),(5800,20720,40,103456),(5360,19840,40,99067),(2320,10600,4640,42285),(1160,40,7080,21154),(1,1,1,30),(918,1043,798,0),(269,399,199,0),(113,472,236,0),(123,520,315,0),(137,535,163,0),(409,1416,472,0),(22,159,59,0),(75924,92648,31894,542791),(25456,40108,13838,192401),(57498,131424,41070,470641),(18796,38480,12506,149111),(5994,22126,10064,54391),(3700,11470,6290,33301),(9324,28194,13912,83251),(12358,54464,18426,107301),(5402,74,17538,52541),(6400,6912,64,53121),(12288,15232,3584,104001),(14336,18432,14336,122561),(15296,22272,13888,133441),(10176,25536,10496,97281),(1408,6976,8128,19521),(1152,2048,7616,15741),(4212,12744,12744,50821),(7236,25164,16902,88331),(4320,21006,25164,63221),(2992,10604,2992,42281),(308,1364,2772,5331),(2244,10604,2244,31711),(2244,44,10824,32371),(2244,2244,10604,31711),(816,3944,34,15681),(34,34,374,701),(486,602,378,0),(166,495,167,0),(39,292,211,0),(82,516,172,0),(4500,6375,5250,31276),(23175,30975,15450,151201),(13500,22875,8100,91126),(5100,13725,7050,40051),(2775,15150,6900,24751),(1875,8700,2700,15301),(19404,24354,13266,141373),(12540,19734,12540,97021),(12342,26202,12408,100783),(4950,21120,10692,48511),(7194,33990,18876,66187),(8712,48180,19272,82369),(66,66,462,856),(5643,6840,57,47710),(1938,2907,2793,17272),(6669,25935,24339,73054),(5985,27645,16986,66349),(1596,15276,8094,20395),(1104,3360,2208,13303),(624,2400,624,7084),(192,816,288,2341),(624,48,2448,7228),(624,624,2400,7084),(480,4368,3552,7777),(576,48,2304,6805),(1560,5538,39,22033),(1443,5304,39,21106),(195,975,390,2836),(780,39,5772,11485),(780,780,5655,11251),(210,30,4350,4330),(353,438,243,0),(78,193,153,0),(33,174,143,0),(5,66,35,0),(33,183,66,0),(1,1,93,0),(17404,19988,10108,95457),(5244,7524,3040,29945),(8740,21356,11400,59737),(3344,13148,4940,22953),(3116,14592,4864,22953),(4332,17328,5776,31161),(2660,25308,8436,22649),(6732,7888,5576,41889),(11424,15300,11084,73441),(9180,15708,8364,61609),(14280,37060,22236,108121),(4964,26996,8432,39169),(408,7072,1564,5713),(680,68,3264,6449),(544,7752,4148,7209),(5400,7680,3720,39841),(7620,9060,8040,53161),(6180,10020,7260,46921),(2340,8520,8940,23041),(1620,9960,8580,17201),(1620,12600,6300,17281),(572,1924,1716,5641),(1612,5044,1612,15009),(1508,4836,1508,14393),(572,52,1820,5329),(1716,1716,5252,15625),(1404,9204,5668,15601),(416,3068,2184,5305),(1612,52,5044,15009),(1300,16380,5460,15081),(1188,4268,1188,12697),(220,924,1100,2673),(396,44,2244,4417),(132,396,792,1513),(308,2508,2508,4401),(352,44,2112,4161),(756,3348,36,9961),(36,36,540,513),(252,252,3492,3465),(103,135,114,0),(4,51,22,0),(46,232,116,0),(18,93,41,0),(30,168,56,0),(2,1,48,0),(1,57,57,0),(10164,12705,6776,49050),(4081,16170,5390,24179),(1925,10395,3465,13091),(3619,15246,5082,23255),(4158,17787,4697,26951),(4158,12320,4158,24487),(1694,13090,4081,11397),(1463,12936,4312,11474),(6930,7140,4480,34861),(8120,11200,5740,43541),(3850,11200,6720,26601),(4760,18060,6860,30101),(2450,11690,5180,17641),(4060,16030,6650,27861),(2660,9240,4690,18341),(910,70,3430,6770),(770,7840,3920,7071),(630,7560,3780,6931),(5103,6237,5670,29863),(504,4221,1638,4068),(2268,13860,6930,18523),(378,3780,1890,4159),(189,63,3024,3004),(2240,3136,56,15233),(2016,3528,56,14057),(168,2016,1344,2017),(1848,8288,5936,15961),(840,4928,2912,8177),(952,9240,3080,8289),(784,8232,2744,7841),(196,49,882,1681),(588,588,2499,4915),(490,2646,2646,4803),(49,539,833,785),(539,49,2401,4726),(441,5096,2401,4656),(630,2016,42,5944),(588,1932,42,5699),(42,42,462,428),(210,210,2100,2066),(168,1218,2436,2101),(168,42,2016,1989),(1,1,13,0),(3,60,60,0),(1,29,29,0),(5928,5928,2886,23245),(9282,9438,6084,36583),(8580,8580,5538,33385),(7254,7566,4680,28315),(8268,21294,7098,40093),(546,5382,1248,3199),(1950,13806,4602,11857),(78,3198,780,1483),(6120,7200,6120,27001),(9792,15264,9792,45721),(1080,8496,4248,7417),(936,8208,4104,7273),(792,7920,3960,7129),(4554,5742,5280,21979),(2772,12276,6600,16465),(3168,15048,6600,19273),(1056,4752,4488,7657),(2640,14256,7128,18745),(330,66,3234,3205),(132,2046,1914,1783),(420,720,60,2461),(1320,2220,720,7441),(2880,10500,6360,18121),(2700,9180,6720,17461),(840,4500,3000,6481),(2340,9420,5760,16501),(1380,10440,3480,9061),(600,4980,1560,4381),(1020,9720,3240,8701),(216,54,756,1417),(432,864,1458,2821),(378,1782,1782,2809),(702,3456,3456,5509),(162,864,1026,1405),(810,54,2700,5311),(702,6048,3024,5347),(594,5832,2916,5239),(336,48,2496,2455),(48,336,432,391),(576,2640,5280,4705),(528,2544,5088,4561),(48,48,432,397),(34,1,246,0),(29,319,319,0),(8,117,117,0),(19,299,299,0),(2054,25438,6083,11061),(13193,74418,24806,61226),(12008,69283,19592,57276),(10823,69678,23226,58856),(7622,46472,23236,38851),(6882,44992,22496,38111),(2691,69,16974,16936),(2346,19941,18768,17596),(10048,59328,19776,49281),(9088,51264,17088,46721),(8128,55488,18496,47361),(1829,15812,6077,10326),(4897,34102,17051,29206),(2646,54,14094,14046),(2646,2646,13824,13776),(594,4536,9072,4321),(11,1,51,0),(5,36,27,0),(9,67,67,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x82cd00000000000a30e40000000000a30e41200000024b34f45354000028c39049459800028c3904945986892cd3d14d55d96dd,0x0,0⟩,
  ⟨[3],0x14,0x0,0⟩,
  ⟨[4],0x314724b34f453557,0x362d876000000000000000000000000000000000000000000000000000000000000000802008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0xc500000000000314724000000000418828b0000000851c92ce4400000c620a30f49400014724b3504d55c41c92cd3d1516619,0xd7f5ed74000000000000000000000000000000000000000000000000000000000000180600a0340d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035cd6c4d000000000000000000000000000000000000000000000000000000000000150541504d13400000000000000000000000000000000000000000000000000000001a0681a0680a0280a0000000000000000000000000000000000000000000000000006018060180600a0280a03400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d6b59d603e0000000000000000000000000000000000000000000000000000000000370dc4b12c3e0f800000000000000000000000000000000000000000000000000000681a0681a0680a0280a000000000000000000000000000000000000000000000000670681a0681a0680a0280a0280000000000000000000000000000000000000000000000a0280a0280a0280a0280a0280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000357d580000000000000000000000000000000000000000000000000000000000004b12c4b1a03e00000000000000000000000000000000000000000000000000000001284a1284a1283e0f8000000000000000000000000000000000000000000000000000f03c0f0681a0f80a0280a00000000000000000000000000000000000000000000003c0f03c0a0280a0280a0280a028000000000000000000000000000000000000003c0f03c0f0280a0280a0280a0280a0280a00000000000000000000000000000003c0f03c0f03c0a0280a0280a0280a0280a0280a028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d57541a00000000000000000000000000000000000000000000000000000000000bc2f0bc2f0f80f000000000000000000000000000000000000000000000000000001a0681a0681a03c0a0280000000000000000000000000000000000000000000000003c0f03c0f03c0f0280a0280a00000000000000000000000000000000000000000000f03c0f03c0f03c0a0280a0280a028000000000000000000000000000000000000f03c0f03c0f03c0f0280a0280a0280a0280a00000000000000000000000000000f03c0f03c0f03c0f03c0a0280a0280a0280a0280a028000000000000000000000003c0f03c0f03c0f03c0f0280a0280a0280a0280a0280a0280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4f52d47500f800000000000000000000000000000000000000000000000000000002f0bc2f0bc2f03c0f000000000000000000000000000000000000000000000000000bc2f0bc2f0bc2f03c0f03c0000000000000000000000000000000000000000000000f03c0f03c0f03c0f03c0f0280a000000000000000000000000000000000000000003c0f03c0f03c0f03c0f03c0a0280a0280000000000000000000000000000000003c0f03c0f03c0f03c0f03c0f0280a0280a0280a000000000000000000000000003c0f03c0f03c0f03c0f03c0f03c0a0280a0280a0280a028000000000000000000000f03c0f03c0f03c0f03c0f03c0f0280a0280a0280a0280a0280a00000000000000003c0f03c0f03c0f03c0f03c0f03c0a0280a0280a0280a0280a0280a02800000000000000000000000000000000000000000000000000000000000000d3f4ed374c00000000000000000000000000000000000000000000000000000000781e0781e078030000000000000000000000000000000000000000000000000000002008020080200802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x11070000000000031482800000000041892ce00000008520b34f44000010728c39049400010828d3d14d558318930e3d251661a,0x34b0000000000000000000000000000000000000000000000000000000000000034ad2748d1c00000000000000000000000000000000000000000000000000000002709c2709c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346d1744000000000000000000000000000000000000000000000000000000000000d0f42d0740cfc000000000000000000000000000000000000000000000000000009c27110441100b02c0b0000000000000000000000000000000000000000000000001605816058160580b02c0b02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cfb3dcf03100000000000000000000000000000000000000000000000000000000033bceb39ce0310c4000000000000000000000000000000000000000000000000001806018060180600d0340d000000000000000000000000000000000000000000000cdc1605816058160580d0340d02c000000000000000000000000000000000000002b360581605816058160580d0340b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000335cd000000000000000000000000000000000000000000000000000000000000333ccb31cc03100000000000000000000000000000000000000000000000000000340d0340d0340d0310c40000000000000000000000000000000000000000000032f0601806018060180600d0340d00000000000000000000000000000000000000000280a0280a02818060180c40d0340d034000000000000000000000000000000000000a0280a0280a0340d0340d0340d0340d0340d0000000000000000000000000000000280a0280a0280d0340d0340d0340d0340d0340d02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032ecb72c1340000000000000000000000000000000000000000000000000000000370dc370dc370d00a0000000000000000000000000000000000000000000000032b0d0340d0340d0340c40a0c4000000000000000000000000000000000000000000ca8180601806018060180280d0340d000000000000000000000000000000000000000a0280a0280a0280a0280a0340d0340d034000000000000000000000000000000000280a0280a0280a0280a0280d0340d0340d0340d00000000000000000000000000000a0280a0280a0280a0280a0340d0340d0340d0340d03400000000000000000000000280a0280a0280a0280a0280d0340d0340d0340d0340d0340d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000329ca3270c40000000000000000000000000000000000000000000000000000c98370dc370dc370c40a0000000000000000000000000000000000000000000000001a0681a0681a0681a0280a0280000000000000000000000000000000000000003250681a0681a0681a0681a0280a0280a00000000000000000000000000000000000c900a0280a0280a0280a0280a0280a0280d034000000000000000000000000000003230280a0280a0280a0280a0280a0280a0340d0340d0000000000000000000000000c880a0280a0280a0280a0280a0280a0280d0340d0340d03400000000000000000000670280a0280a0280a0280a0280a0280a0340d0340d0340d0340d0000000000000000000a0280a0280a0280a0280a0280a0280d0340d0340d0340d0340d0340000000000000000000000000000000000000000000000000000000000000000321c831f00000000000000000000000000000000000000000000000000000000004210842108420040000000000000000000000000000000000000000000000000002008020080200802000000000000000000000000000000000000000000000000000000000802008020080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x10c500000000000210624000000000314728c00000004418930e4000000c620b34f4530000c724c3904945821482cd3d14d55d9,0x31e00000000000000000000000000000000000000000000000000000000000000000c771cc6c0000000000000000000000000000000000000000000000000000000000031ac64050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c631700000000000000000000000000000000000000000000000000000000000000316c5714c4c0000000000000000000000000000000000000000000000000000000000b82e0b80401004000000000000000000000000000000000000000000000000000cc330cc2e0b804010050140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000312c4430000000000000000000000000000000000000000000000000000000000000c430fc38300c000000000000000000000000000000000000000000000000000000002e0b82709c0b010040000000000000000000000000000000000000000000000030d04c1304c1304c0401004010000000000000000000000000000000000000000000c301304c1304c1304c040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c00000000000000000000000000000000000000000000000000000000000000c2b09c202500000000000000000000000000000000000000000000000000000000002709c2709c25094000000000000000000000000000000000000000000000000001605816058160580b02c0b0000000000000000000000000000000000000000003070581605816058160580b02c0b02c00000000000000000000000000000000000000340d0340d04c1304c130940b02c0b02c040000000000000000000000000000000000d0340d0340b02c0b02c0b02c0b02c0b01004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1b05c10000000000000000000000000000000000000000000000000000000000c0f02c07001142500000000000000000000000000000000000000000000000000002ff09c441104413825094000000000000000000000000000000000000000000002fe0581605816058160940d02c0b0000000000000000000000000000000000000000bf4160581605816058160340b02c0b02c000000000000000000000000000000000000d0340d0340d0340d0340d02c0b02c0b02c0b0000000000000000000000000000000340d0340d0340d0340d0340b02c0b02c0b02c0b02c00000000000000000000000000d0340d0340d0340d0340d02c0b02c0b02c0b02c0b02c0b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf2fb0c40000000000000000000000000000000000000000000000000000002fabe6f8bdef60c40d000000000000000000000000000000000000000000000000000601806018060180c40d034000000000000000000000000000000000000000000bd4180601806018060180340d0340d000000000000000000000000000000000000000a0280a0601806018060180340d0340d034000000000000000000000000000000000280a0280d0340d0340d0340d0340d0340d02c0b00000000000000000000000000000a0280a0340d0340d0340d0340d0340d0340b02c0b02c00000000000000000000000280a0280d0340d0340d0340d0340d0340d02c0b02c0b02c0b0000000000000000000a0280a0340d0340d0340d0340d0340d0340b02c0b02c0b02c0b02c0000000000000000000000000000000000000000000000000000000000000000000bd2f3000000000000000000000000000000000000000000000000000000000000bcaf1bc2ef004000000000000000000000000000000000000000000000000000002008020080200800400000000000000000000000000000000000000000000000bb80200802008020080200000000000000000000000000000000000000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x840000000000010c51c000000000210620a00000000314728d3c00000841ca30f45300008520b34f45354110728d3d14d55d8,0x2edbb000000000000000000000000000000000000000000000000000000000000000bac0c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ea00000000000000000000000000000000000000000000000000000000000000000ba6e8b9c000000000000000000000000000000000000000000000000000000000002e6b94060180600000000000000000000000000000000000000000000000000000000e4390f4060180701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b92e3000000000000000000000000000000000000000000000000000000000000002e2b86e0b7c000000000000000000000000000000000000000000000000000000000b7addb700501405000000000000000000000000000000000000000000000000000003d0f4330cc050140501400000000000000000000000000000000000000000000000044110441104405014050180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002dbb681c000000000000000000000000000000000000000000000000000000000000b645314c1c0a400000000000000000000000000000000000000000000000000000002e0b82e0a40401004000000000000000000000000000000000000000000000002d8048120481204804010040140000000000000000000000000000000000000002d7b581204812048120480401005014050000000000000000000000000000000000002c0b02c120481204812010040140501405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d5b5000000000000000000000000000000000000000000000000000000000000000b4ed214c1c0000000000000000000000000000000000000000000000000000000b442e09c270901c07000000000000000000000000000000000000000000000000b401304c1304c1304c0b02c040000000000000000000000000000000000000000002cf04c1304c1304c130700b01004010000000000000000000000000000000000000db381304c1304c1304c1302c0401004010040000000000000000000000000000000340b02c0b02c0b02c0b02c0b01004010040100401000000000000000000000000000d02c0b02c0b02c0b02c0b02c0401004010040100401005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cd0c0000000000000000000000000000000000000000000000000000000000002ccb2eca0942500000000000000000000000000000000000000000000000000002c909c2709c2709425094000000000000000000000000000000000000000000002c80581605816058160940b02c0b0000000000000000000000000000000000000000b1c1605816058160581602c0b02c0b02c000000000000000000000000000000000000d0340d0340d058160581602c0b02c0b02c0b0000000000000000000000000000000340d0340d0340b02c0b02c0b02c0b02c0b02c0401000000000000000000000000000d0340d0340d02c0b02c0b02c0b02c0b02c0b0100401004000000000000000000000340d0340d0340b02c0b02c0b02c0b02c0b02c0401004010040100000000000000000000000000000000000000000000000000000000000000000000002c6000000000000000000000000000000000000000000000000000000000000002c5b12c30040000000000000000000000000000000000000000000000000000002c20781e0781e004000000000000000000000000000000000000000000000000000200802008020080200000000000000000000000000000000000000000000000000b04020080200802008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x430000000000000841800000000010c51c900000000210620b3400000431482cd4120000441ca30e4125000c724c390494598,0xb00000000000000000000000000000000000000000000000000000000000000000001506419000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bfaf800000000000000000000000000000000000000000000000000000000000000af40c0380e0000000000000000000000000000000000000000000000000000000002bcaec0e0380e0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ba00000000000000000000000000000000000000000000000000000000000000000ae6b8adc000000000000000000000000000000000000000000000000000000000002b6ad40601c070000000000000000000000000000000000000000000000000000000ad0390e40701c0701c000000000000000000000000000000000000000000000000003b0ec3b0ec0701c0701c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acc2c000000000000000000000000000000000000000000000000000000000000002b2ac42c0b00000000000000000000000000000000000000000000000000000000000f43d0cc0501406000000000000000000000000000000000000000000000000000001d0741d0740501806018000000000000000000000000000000000000000000002b004411044110440601806018060000000000000000000000000000000000000000abc11044110441101806018060180601800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab800000000000000000000000000000000000000000000000000000000000000002adab022000000000000000000000000000000000000000000000000000000000000aac2e0b0220880000000000000000000000000000000000000000000000000000aa8330cc330a00401005000000000000000000000000000000000000000000000aa412048120481204804014050140000000000000000000000000000000000000002a80481204812048120880501405014050000000000000000000000000000000000b02c4904812048120481201405014050140501400000000000000000000000000002c0b0100401004010040101101405014050140501806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a400000000000000000000000000000000000000000000000000000000000000a9ea60901c0000000000000000000000000000000000000000000000000000000a942e0b82e0701c07000000000000000000000000000000000000000000000000a901304c1304c1307004010040000000000000000000000000000000000000000002a304c1304c1304c1307004010040100000000000000000000000000000000000000a881304c1304c1304c130100401004010040000000000000000000000000000000000b02c0b02c0b02c0b1244901004010040100401400000000000000000000000000002c0b02c0b02c0b02c040100401004010040100501405000000000000000000000000b02c0b02c0b02c0b01004010040100401004014050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a86a000400000000000000000000000000000000000000000000000000000029f0781e0781e004000000000000000000000000000000000000000000000000000000802008020080200400000000000000000000000000000000000000000000000a78020080200802008020000000000000000000000000000000000000000000000000000000000020080200801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x20000000000000431400000000000841880000000010c51c92c000000210724c3910000431892cd41250008620b34f453557,0xe03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a74000000000000000000000000000000000000000000000000000000000000000001506419000000000000000000000000000000000000000000000000000000000000a701906419064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ba6800000000000000000000000000000000000000000000000000000000000000a640c0380e000000000000000000000000000000000000000000000000000000000298a5c0e0380e0380000000000000000000000000000000000000000000000000000104411040e0380e0381000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003600000000000000000000000000000000000000000000000000000000000000000a58360d800000000000000000000000000000000000000000000000000000000000295a500701c0700000000000000000000000000000000000000000000000000000000ec3b0e40701c0701c00000000000000000000000000000000000000000000000000350d4350d40701c0701c0c00000000000000000000000000000000000000000000005c1705c1701c0701c070300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4c2b000000000000000000000000000000000000000000000000000000000000002920cc2b0ac0000000000000000000000000000000000000000000000000000002910f43d07405014060000000000000000000000000000000000000000000000000004411044110440501806018000000000000000000000000000000000000000000a40110441104411044060180601806000000000000000000000000000000000000028fa3814050140501401806018060180601c000000000000000000000000000000040128d05014050140501401806018060180701c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30000000000000000000000000000000000000000000000000000000000000000028b0b02200000000000000000000000000000000000000000000000000000000028aa26880a0220880000000000000000000000000000000000000000000000000287a18330cc330880401005000000000000000000000000000000000000000000000a1412048120481208804014050140000000000000000000000000000000000000002840481204812048120100501405014050000000000000000000000000000000000b1244904812048120481201405014050140501400000000000000000000000000002c040100401004010040106601405014050140501806000000000000000000000000b0100401004010040100401405014050140501406018060180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000283004000000000000000000000000000000000000000000000000000000000a0a81a027f0040000000000000000000000000000000000000000000000000000000080200802008004010040000000000000000000000000000000000000000000027e008020080200802004000000000000000000000000000000000000000000000009f402008020080200802000000000000000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x10000000000000021000000000000431470000000000841882800000010c520a34f00000314828c3d14c00851ca34f453557,0x27c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4480000000000000000000000000000000000000000000000000000000000000002d120480e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009ec0000000000000000000000000000000000000000000000000000000000000000015054150000000000000000000000000000000000000000000000000000000000009e815054150640000000000000000000000000000000000000000000000000000002799e015054190641900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002779d8000000000000000000000000000000000000000000000000000000000000009d40c0300c00000000000000000000000000000000000000000000000000000000004310c0c0300e0380000000000000000000000000000000000000000000000000000104411040c0380e0380e00000000000000000000000000000000000000000000000026098260300e0380e0380e04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036000000000000000000000000000000000000000000000000000000000000000009d0360d8000000000000000000000000000000000000000000000000000000000000390d8060180700000000000000000000000000000000000000000000000000002730ec390d40601c0701c0000000000000000000000000000000000000000000000005014050140500701c0701c0700000000000000000000000000000000000000009ca7105c1705c1701c0701c0701c0c03000000000000000000000000000000000002709bc1705c1705c1701c0701c070300c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026e0e82b0000000000000000000000000000000000000000000000000000000000009b66c0742b0ac00000000000000000000000000000000000000000000000000009ae6a0f43d04805014050000000000000000000000000000000000000000000000026904411044110ac05014060180000000000000000000000000000000000000000009a01104411044110ac0501806018060000000000000000000000000000000000099e660441104411044110140601806018060180000000000000000000000000000000401004198140501405014018060180601806018070000000000000000000000000010040100501405014050141401806018060180601c0701c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026500c0000000000000000000000000000000000000000000000000000000000026498e620040100000000000000000000000000000000000000000000000000000009841e0781e0040100400000000000000000000000000000000000000000000000008020080200802004000000000000000000000000000000000000000000000009825f008020080200802000000000000000000000000000000000000000000000000000000000802008020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0xc00000000000021060000000000431472400000000841882cd0000010c624b39048004418930e412516,0x194651900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c230000000000000000000000000000000000000000000000000000000000000002308c230b40000000000000000000000000000000000000000000000000000000009782308c2d0b42d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097400000000000000000000000000000000000000000000000000000000000000000100401000000000000000000000000000000000000000000000000000000000000097010040100540000000000000000000000000000000000000000000000000000000521481004015054150000000000000000000000000000000000000000000000000018c52040100541505415064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051144000000000000000000000000000000000000000000000000000000000000000ec070300c0000000000000000000000000000000000000000000000000000000000431440c0300c030000000000000000000000000000000000000000000000000000010c431880c0300c0300e00000000000000000000000000000000000000000000096c1b06c1b0300c0300c0380e03800000000000000000000000000000000000000025a06c1b06c1b0300c0300e0380e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000d81f07c000000000000000000000000000000000000000000000000000000000964390c8060180600000000000000000000000000000000000000000000000000962570e439050060180601c00000000000000000000000000000000000000000000256050140501407c060180701c0700000000000000000000000000000000000002559501405014050140180601c0701c0701c0000000000000000000000000000000094e529441705c1705c170180701c0701c0701c0c0000000000000000000000000000050140505c1705c1705c1701c0701c0701c070300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000009424f0200100000000000000000000000000000000000000000000000000000000024e0781e0040100400000000000000000000000000000000000000000000000000020080200802004000000000000000000000000000000000000000000000000024d008020080200802004000000000000000000000000000000000000000000000009324b00802008020080200000000000000000000000000000000000000000000000000000000000000802008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0xc500000000000210620000000004314724b0000010c520a30f4400431882cd412516,0xe03c0f0000000000000000000000000000000000000000000000000000000000000380f03c0f24a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064190000000000000000000000000000000000000000000000000000000000000001906419064000000000000000000000000000000000000000000000000000000000924190641908421000000000000000000000000000000000000000000000000000006106419064210842108c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000920000000000000000000000000000000000000000000000000000000000000000000c0380e0000000000000000000000000000000000000000000000000000000000001040e0380e03800000000000000000000000000000000000000000000000000000024713c0e0380e0401000000000000000000000000000000000000000000000000000098260380e038100401004000000000000000000000000000000000000000000000040100400380e0401004010040150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000e41f0a8000000000000000000000000000000000000000000000000000000000002460d40701c0700000000000000000000000000000000000000000000000000002459103b0500701c0701c0000000000000000000000000000000000000000000000090c1705c1707c0701c0701c0c00000000000000000000000000000000000000000024205c1705c1701c0701c070300c03000000000000000000000000000000000002419001705c1705c1701c0701c0c0300c0300c0000000000000000000000000000008fe3e8f41b06c1b06c1b01c070300c0300c0300e038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000023c0200100000000000000000000000000000000000000000000000000000000023b0781e0040100400000000000000000000000000000000000000000000000000008e81e0780300400000000000000000000000000000000000000000000000000008e4020080200802004000000000000000000000000000000000000000000000000023800802008020080200000000000000000000000000000000000000000000000000002370080200802008020000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x20000000000000851c000000000210620a0000000851c92ce40000314828c3914d5,0x19236000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230b40000000000000000000000000000000000000000000000000000000000002308c2d0b42d000000000000000000000000000000000000000000000000000000008c230b42d0b44812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000000010040100540000000000000000000000000000000000000000000000000000000008d41004015054150000000000000000000000000000000000000000000000000000063040100541505415064000000000000000000000000000000000000000000000001304c0401505415054190641900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a180000000000000000000000000000000000000000000000000000000000002340ec070300c00000000000000000000000000000000000000000000000000000008ce321880c0300c03000000000000000000000000000000000000000000000000002318c04306c0c0300c0300e0000000000000000000000000000000000000000000008bc1b06c1b0300c0300c0380e03800000000000000000000000000000000000008ba2d06c1b06c1b0300c0300e0380e0380e0000000000000000000000000000000022c8ae2a09826098260300c0380e0380e038100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022900c010000000000000000000000000000000000000000000000000000000000008a22702001004000000000000000000000000000000000000000000000000000089a250781e0040000000000000000000000000000000000000000000000000000002240080200802004000000000000000000000000000000000000000000000000000088c02008020080200400000000000000000000000000000000000000000000000002220080200802008020000000000000000000000000000000000000000000000000000000000020080200802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x431800000000010c51c900000008418828c38000210724c390495,0xe000000000000000000000000000000000000000000000000000000000000000000380e03c0000000000000000000000000000000000000000000000000000000000380e0380f03c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000000000541906400000000000000000000000000000000000000000000000000000000000015064190641900000000000000000000000000000000000000000000000000000000541906419064210840000000000000000000000000000000000000000000000000061064190641908421084210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002218800000000000000000000000000000000000000000000000000000000000000087c0c0300c00000000000000000000000000000000000000000000000000000000021e13c0c0300e03800000000000000000000000000000000000000000000000000008761c06c0c0380e0380e0000000000000000000000000000000000000000000000021b098260300e0380e0381004000000000000000000000000000000000000000000086826098260380e0380e0401004010000000000000000000000000000000000000021986040100400380e0381004010040100540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085c0100000000000000000000000000000000000000000000000000000000000000216020010040000000000000000000000000000000000000000000000000000002158501e0040000000000000000000000000000000000000000000000000000000000080200802004000000000000000000000000000000000000000000000000000084c02008020080200400000000000000000000000000000000000000000000000002128440200802008020000000000000000000000000000000000000000000000000000210008020080200802000000000000000000000000000000000000000000000000000000000000000020080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x10000000000008418800000000314724b3400010c520a30f454,0x20f1405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210840000000000000000000000000000000000000000000000000000000000000008421084230000000000000000000000000000000000000000000000000000000000210842108c2308c0000000000000000000000000000000000000000000000000000084210842308c230b42d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0380e0000000000000000000000000000000000000000000000000000000000008380e0380e04000000000000000000000000000000000000000000000000000000020d8300e03810040100000000000000000000000000000000000000000000000000082e0a0380e04010040100540000000000000000000000000000000000000000000020910040038100401004015054150000000000000000000000000000000000000000822071304c04010040100541505415064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000020010040000000000000000000000000000000000000000000000000000000000001e020000000000000000000000000000000000000000000000000000000000002068140300400000000000000000000000000000000000000000000000000000000000802008020040000000000000000000000000000000000000000000000000000000020080200802000000000000000000000000000000000000000000000000000020480c020080200802000000000000000000000000000000000000000000000000000000000002008020080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0xc51c92cd3d1,0x780100400000000000000000000000000000000000000000000000000000000000202020000000000000000000000000000000000000000000000000000000000000008041e004000000000000000000000000000000000000000000000000000000000000020080200400000000000000000000000000000000000000000000000000000000000802008020000000000000000000000000000000000000000000000000000000000020080200802000000000000000000000000000000000000000000000000000000080002008020080200000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x418828c390,0x2000000000000000000000000000000000000000000000000000000000000000001ff020000000000000000000000000000000000000000000000000000000000000000080200400000000000000000000000000000000000000000000000000000000000002008020000000000000000000000000000000000000000000000000000000000000080200802000000000000000000000000000000000000000000000000000000000002008020080200000000000000000000000000000000000000000000000000000000000200802008000000000000000000000000000,0⟩,
  ⟨[19],0x418828c390,0x2000000000000000000000000000000000000000000000000000000000000000001fe0200000000000000000000000000000000000000000000000000000000000000000802004000000000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000000000802008020000000000000000000000000000000000000000000000000000000001fd008020080200000000000000000000000000000000000000000000000000000007f00200802008000000000000000000000000000,0⟩,
  ⟨[20],0x14724b34f,0x2000000000000000000000000000000000000000000000000000000000000000001fb0080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000000000802008020000000000000000000000000000000000000000000000000000000001fa00802008000000000000000000000000000,0⟩,
  ⟨[21],0x14724b34f,0x2000000000000000000000000000000000000000000000000000000000000000001f9008000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000002008020000000000000000000000000000000000000000000000000000000000007e002008020000000000000000000000000000000000000000000000000000000001f700802008000000000000000000000000000,0⟩,
  ⟨[22],0xc,0x8000000000000000000000000000,0⟩,
  ⟨[23],0xc,0x8000000000000000000000000000,0⟩,
  ⟨[24],0xb,0x0,0⟩,
  ⟨[25],0xb,0x0,0⟩,
  ⟨[26],0xb,0x0,0⟩,
  ⟨[27],0xa,0x0,0⟩,
  ⟨[28],0xa,0x0,0⟩,
  ⟨[10,9],0x21000000000000c520a00000000314724c3800000c520a30e453,0x74060000000000000000000000000000000000000000000000000000000000000001101806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a40401000000000000000000000000000000000000000000000000000000000000028010040140500000000000000000000000000000000000000000000000000000290a0040100501405014000000000000000000000000000000000000000000000000481201004014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002402c0b0000000000000000000000000000000000000000000000000000000000000900b02c040100000000000000000000000000000000000000000000000000000000240900b0100401004000000000000000000000000000000000000000000000000000901302c0401004010040100000000000000000000000000000000000000000007d81302c0b0100401004010040100400000000000000000000000000000000000001f502c0b02c04010040100401004010050140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000001f4020080040000000000000000000000000000000000000000000000000000000007cc08000020000000000000000000000000000000000000000000000000000000001f202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x8000000000004418900000000210624b3800000851c92cd412,0x60180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000a40401005000000000000000000000000000000000000000000000000000000000029010040140501400000000000000000000000000000000000000000000000000120480401005014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900b0000000000000000000000000000000000000000000000000000000000000002402c0b0100000000000000000000000000000000000000000000000000000000000900b02c0401004000000000000000000000000000000000000000000000000007c42402c0b01004010040100000000000000000000000000000000000000000000001304c0b02c0401004010040100400000000000000000000000000000000000001f07bc0b02c0b010040100401004010040140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000007b808000000000000000000000000000000000000000000000000000000000000001ed020000000000000000000000000000000000000000000000000000000000000007b008000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0x21000000000000c620a00000004314728c3800000c620a30f452,0xd82a000000000000000000000000000000000000000000000000000000000000000170300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074050180000000000000000000000000000000000000000000000000000000007ac1d0140601806000000000000000000000000000000000000000000000000000001d044050180601806018000000000000000000000000000000000000000000000007a814014060180601806018070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007a40000000000000000000000000000000000000000000000000000000000000000028010040000000000000000000000000000000000000000000000000000000000000a004010040100000000000000000000000000000000000000000000000000000000280a0040100401405000000000000000000000000000000000000000000000001e80481201004010050140501400000000000000000000000000000000000000000079c12048040100401405014050140500000000000000000000000000000000000001e67940401004010050140501405014060180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002008008000000000000000000000000000000000000000000000000000000000000080200800000000000000000000000000000000000000000000000000000000000002008020000000000000000000000000000000000000000000000000000000000001e4008000000000000000000000000000000000000000000000000000000000001e3788000000000000000000000000000000000000000000000000000000000000007840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x800000000000841c900000000210624b3400000851c930e411,0xc030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c01400000000000000000000000000000000000000000000000000000000000000074050180600000000000000000000000000000000000000000000000000000000b01d014060180601800000000000000000000000000000000000000000000000000110440501806018060180600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00400000000000000000000000000000000000000000000000000000000000000028010040100000000000000000000000000000000000000000000000000000000000a00401004010050000000000000000000000000000000000000000000000000078028048040100401405014000000000000000000000000000000000000000000001df04812010040100501405014050000000000000000000000000000000000000000779dd01004010040140501405014050180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000200802000000000000000000000000000000000000000000000000000000000000008020080000000000000000000000000000000000000000000000000000000001dc0200800000000000000000000000000000000000000000000000000000000000076c01000000000000000000000000000000000000000000000000000000000000001da00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x31480000000010c520b3400000441882cd3d1,0x2c014060000000000000000000000000000000000000000000000000000000000000b00501806018000000000000000000000000000000000000000000000000000004411014060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000000700401000000000000000000000000000000000000000000000000000000000000028010040100400000000000000000000000000000000000000000000000000000290a0040100401005014000000000000000000000000000000000000000000001d90481201004010040140501405000000000000000000000000000000000000000076012048040100401005014050140501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000075c08020000000000000000000000000000000000000000000000000000000000001d60040000000000000000000000000000000000000000000000000000000000000075400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0x11060000000000851ca30000000314828d3d2,0x50000000000000000000000000000000000000000000000000000000000000002c01406018000000000000000000000000000000000000000000000000000000000044050180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c010000000000000000000000000000000000000000000000000000000000001d4070040100400000000000000000000000000000000000000000000000000000000a41c01004010040140000000000000000000000000000000000000000000000074c28048040100401005014050000000000000000000000000000000000000000001d204804010040100401405014050140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d1004000000000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000000074008004000000000000000000000000000000000000000000000000000000000001cf020010000000000000000000000000000000000000000000000000000000001ce0200100400000000000000000000000000000000000000000000000000000000073408000000000000000000000000000000000000000000000000000000000000001cc0000000000000000000000000000000000000000,9⟩,
  ⟨[12,7],0x21000000000010c51c900000004318828c3800010c620a30e452,0x11c0e000000000000000000000000000000000000000000000000000000000000000260381004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000c81f01c000000000000000000000000000000000000000000000000000000000001cb07c0701c0700000000000000000000000000000000000000000000000000000007281f01c0701c0703000000000000000000000000000000000000000000000000001c905c0701c0701c0c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000720000000000000000000000000000000000000000000000000000000000000000001d014050000000000000000000000000000000000000000000000000000000001c7048050140501400000000000000000000000000000000000000000000000000007181d044050140501806000000000000000000000000000000000000000000000001c50441101405014060180601800000000000000000000000000000000000000000071011044110140501806018060180600000000000000000000000000000000000001c370814014050140601806018060180701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c1000000000000000000000000000000000000000000000000000000000000000000200100400000000000000000000000000000000000000000000000000000000070008008000000000000000000000000000000000000000000000000000000000001bf008020000000000000000000000000000000000000000000000000000000000006f808008010000000000000000000000000000000000000000000000000000000001bd00802000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x10c000000000008418900000000210724b3400000851c930e411,0x1bc000000000000000000000000000000000000000000000000000000000000000000980e040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003207c000000000000000000000000000000000000000000000000000000000000000c81f01c0700000000000000000000000000000000000000000000000000000000001407c0701c0701c00000000000000000000000000000000000000000000000001bb05c1701c0701c070300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074050000000000000000000000000000000000000000000000000000000000000001d014050140000000000000000000000000000000000000000000000000000001ba074050140501406000000000000000000000000000000000000000000000000006e411044050140501806018000000000000000000000000000000000000000000001b8044110140501406018060180600000000000000000000000000000000000000006ddb6050050140501806018060180601c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000200800400000000000000000000000000000000000000000000000000000000000008020080000000000000000000000000000000000000000000000000000000001b5020020080000000000000000000000000000000000000000000000000000000006d0000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x400000000000031880000000010c620a3000000441892cd3d1,0x380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003207c070000000000000000000000000000000000000000000000000000000001b30c81f01c0701c00000000000000000000000000000000000000000000000000006c81705c0701c0701c0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000000000000000000000000000000000000000000000000000000088050140000000000000000000000000000000000000000000000000000000006c41d014050140500000000000000000000000000000000000000000000000000001b0074050140501406018000000000000000000000000000000000000000000000006bc11044050140501806018060000000000000000000000000000000000000000001ae044110140501406018060180601800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000001ad020080040000000000000000000000000000000000000000000000000000000006b008020020000000000000000000000000000000000000000000000000000000001ab0000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x21070000000010c51ca30000004318828c3d0,0xe81f0000000000000000000000000000000000000000000000000000000000000003a07c0701c0000000000000000000000000000000000000000000000000000000140500701c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022000000000000000000000000000000000000000000000000000000000000000006a822014000000000000000000000000000000000000000000000000000000000001a9088050140500000000000000000000000000000000000000000000000000000000b01d0140501405018000000000000000000000000000000000000000000000006a011044050140501406018060000000000000000000000000000000000000000001a70441101405014050180601806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000001a60200100000000000000000000000000000000000000000000000000000000000069408020000000000000000000000000000000000000000000000000000000000001a40200800000000000000000000000000000000000000000000000000000000000068c0000800000000000000000000000000000000000000000000000000000000068800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0xc50000000000841882c000000214728c390,0xe81f01c0000000000000000000000000000000000000000000000000000000000001401c0701c07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002808800000000000000000000000000000000000000000000000000000000000000684220140500000000000000000000000000000000000000000000000000000000002c088050140501400000000000000000000000000000000000000000000000000000742201405014050180600000000000000000000000000000000000000000000068011044050140501406018060180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000c01004000000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000019f00c08004000000000000000000000000000000000000000000000000000000000678080200100000000000000000000000000000000000000000000000000000000019d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x4300000000000214728000000110624b350,0x7c000000000000000000000000000000000000000000000000000000000000000001401c0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088050000000000000000000000000000000000000000000000000000000000000b0220140501400000000000000000000000000000000000000000000000000000002c0740501405014060000000000000000000000000000000000000000000000019c0441101405014050180601800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000000000c0300400000000000000000000000000000000000000000000000000000000066c030200100000000000000000000000000000000000000000000000000000000019a00c08004000000000000000000000000000000000000000000000000000000000664010000100000000000000000000000000000000000000000000000000000006600000000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x10c000000000008418800000000314724b34000008418930e390,0x1970000000000000000000000000000000000000000000000000000000000000000005415064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a030000000000000000000000000000000000000000000000000000000000000006582a0300c0000000000000000000000000000000000000000000000000000000001950a80c0300c03800000000000000000000000000000000000000000000000000006500c0300c0300e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000193014060000000000000000000000000000000000000000000000000000000000006480501806018000000000000000000000000000000000000000000000000000000191044060180601806000000000000000000000000000000000000000000000000006401405006018060180701c0000000000000000000000000000000000000000000018f05014018060180601c0701c0700000000000000000000000000000000000000006381405014018060180701c0701c0701c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000018d0080200000000000000000000000000000000000000000000000000000000018c0080200000000000000000000000000000000000000000000000000000000000062d8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x8000000000004314800000000210620a3000000841892cd390,0x1505400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a800000000000000000000000000000000000000000000000000000000000000000350a80c00000000000000000000000000000000000000000000000000000000000005c2a0300c03000000000000000000000000000000000000000000000000000006241b0300c0300c0380e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007405000000000000000000000000000000000000000000000000000000000000001880140601800000000000000000000000000000000000000000000000000000000061c050180601806000000000000000000000000000000000000000000000000000018605006018060180601c000000000000000000000000000000000000000000000006141461006018060180701c0700000000000000000000000000000000000000000018305014018060180601c0701c0701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000001820200800000000000000000000000000000000000000000000000000000000000060402008000000000000000000000000000000000000000000000000000000000001800200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x21070000000010c51c92c000004418828c34f,0xd42a000000000000000000000000000000000000000000000000000000000000000350a80c03000000000000000000000000000000000000000000000000000000017f06c0c0300c0300e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b00000000000000000000000000000000000000000000000000000000000000000074050180000000000000000000000000000000000000000000000000000000000017e014060180600000000000000000000000000000000000000000000000000000005f4050180601806018000000000000000000000000000000000000000000000000017c05006018060180601c070000000000000000000000000000000000000000000005ec1405006018060180701c0701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000000017a020020000000000000000000000000000000000000000000000000000000000005e40200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x10c60000000000841892c000000314724c391,0x36000000000000000000000000000000000000000000000000000000000000000000d82a03000000000000000000000000000000000000000000000000000000000005c070300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b01400000000000000000000000000000000000000000000000000000000000000074050180600000000000000000000000000000000000000000000000000000000003a01406018060180000000000000000000000000000000000000000000000000178050050180601806018070000000000000000000000000000000000000000000005dc1401406018060180601c0701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000005d80200800000000000000000000000000000000000000000000000000000000000175004000000000000000000000000000000000000000000000000000000000000005d00000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x8400000000004314828000000210724b350,0x360a80000000000000000000000000000000000000000000000000000000000000001c0c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ac000000000000000000000000000000000000000000000000000000000000000001d01406000000000000000000000000000000000000000000000000000000000000074050180601800000000000000000000000000000000000000000000000000005cc22014060180601806000000000000000000000000000000000000000000000001720500501806018060180701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005c4010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000170020010000000000000000000000000000000000000000000000000000000000005bc0800400000000000000000000000000000000000000000000000000000000000008020010000000000000000000000000000000000000000000000000000000000005b8010000000000000000000000000000000000000000000000000000000000000016d00000000000000000000000000000000000,9⟩,
  ⟨[13,12],0x20000000000021062400000000c620a34f,0x300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b0050000000000000000000000000000000000000000000000000000000000000001d01406018000000000000000000000000000000000000000000000000000000000074050180601806000000000000000000000000000000000000000000000000005ac1401406018060180601c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000005a80302000000000000000000000000000000000000000000000000000000000000169020010000000000000000000000000000000000000000000000000000000000005a00800400000000000000000000000000000000000000000000000000000000059c080040100000000000000000000000000000000000000000000000000000000000059800000000000000000000000000000000,10⟩,
  ⟨[13,13],0x10c52000000000c51ca30f,0x2c000000000000000000000000000000000000000000000000000000000000000000b0050180000000000000000000000000000000000000000000000000000000000002201406018060000000000000000000000000000000000000000000000000000011014050180601806018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c03004000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c0100400000000000000000000000000000000000000000000000000000000059403004010000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000016400000000000000000000000000000000000,11⟩,
  ⟨[14,6],0x10c000000000008418800000000210624b30000008418930e390,0x21000000000000000000000000000000000000000000000000000000000000000000842308c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001630380000000000000000000000000000000000000000000000000000000000000011c0e038100000000000000000000000000000000000000000000000000000000001620380e0401004000000000000000000000000000000000000000000000000000005840e0381004010040150000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018070000000000000000000000000000000000000000000000000000000000000000601c0701c0000000000000000000000000000000000000000000000000000000000500701c0701c07000000000000000000000000000000000000000000000000005801705c0701c0701c0c0300000000000000000000000000000000000000000000015f05c1701c0701c070300c0300c00000000000000000000000000000000000000000015e5741b01c0701c0c0300c0300c03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000002004000000000000000000000000000000000000000000000000000000000000020080200000000000000000000000000000000000000000000000000000000015c0080200802000000000000000000000000000000000000000000000000000000056d5a0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[14,7],0x8000000000004314700000000210620a3000000841882cd390,0x2108c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056400000000000000000000000000000000000000000000000000000000000000000470380e0000000000000000000000000000000000000000000000000000000000005600e038100400000000000000000000000000000000000000000000000000000001570380e040100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c806000000000000000000000000000000000000000000000000000000000000001560180701c0000000000000000000000000000000000000000000000000000000005540601c0701c07000000000000000000000000000000000000000000000000000015405c0701c0701c070300000000000000000000000000000000000000000000000054c175480701c0701c0c0300c00000000000000000000000000000000000000000015105c1701c0701c070300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080040000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000002002000000000000000000000000000000000000000000000000000000000000540020080100000000000000000000000000000000000000000000000000000000014f0080200000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,8],0x21470000000010c51c92c000004418828c34f,0x11c460000000000000000000000000000000000000000000000000000000000005384f0380e04000000000000000000000000000000000000000000000000000000014d0980e038100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f000000000000000000000000000000000000000000000000000000000000000000c80601c0000000000000000000000000000000000000000000000000000000000014c0180701c0700000000000000000000000000000000000000000000000000000000500601c0701c0701c000000000000000000000000000000000000000000000000014b05c0701c0701c070300c0000000000000000000000000000000000000000000005281705c0701c0701c0c0300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000000200800400000000000000000000000000000000000000000000000000000000000008008020000000000000000000000000000000000000000000000000000000000005240200800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0xc60000000000841882c000000314724b38f,0x1800e038000000000000000000000000000000000000000000000000000000000520260380e04010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f018000000000000000000000000000000000000000000000000000000000000000c80601c070000000000000000000000000000000000000000000000000000000001470180701c0701c00000000000000000000000000000000000000000000000000005180601c0701c0701c0c0000000000000000000000000000000000000000000005154405c0701c0701c070300c03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020080040000000000000000000000000000000000000000000000000000000000000800802000000000000000000000000000000000000000000000000000000000001000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x8400000000004318828000000210724b34e,0x14311c000000000000000000000000000000000000000000000000000000000000000980e03810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000000000000000000000000000000000000001f018070000000000000000000000000000000000000000000000000000000001420c80601c0701c0000000000000000000000000000000000000000000000000000050140180701c0701c070000000000000000000000000000000000000000000000014105c0601c0701c0701c0c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000140020010000000000000000000000000000000000000000000000000000000000004fc080200000000000000000000000000000000000000000000000000000000000013e00802000000000000000000000000000000000000000000000000000000000000004000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x300000000000214728000000110624b34f,0x1b0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007c060000000000000000000000000000000000000000000000000000000000004f4320180701c0000000000000000000000000000000000000000000000000000000320ac0601c0701c070000000000000000000000000000000000000000000000013c4ec060180701c0701c0703000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c010040000000000000000000000000000000000000000000000000000000004e80302001000000000000000000000000000000000000000000000000000000000139020080040000000000000000000000000000000000000000000000000000000004e0010000000000000000000000000000000000000000000000000000000000000005f00000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x11062000000000c51ca30e,0x3a0000000000000000000000000000000000000000000000000000000000000003a0c80601c0000000000000000000000000000000000000000000000000000000000e82b0180701c0700000000000000000000000000000000000000000000000000000140500601c0701c0701c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c010040000000000000000000000000000000000000000000000000000000000000300c0100000000000000000000000000000000000000000000000000000000000000c080040000000000000000000000000000000000000000000000000000000004dc03020010000000000000000000000000000000000000000000000000000000001360040200400000000000000000000000000000000000000000000000000000000017c00000000000000000000000000000000,10⟩,
  ⟨[14,13],0x852000000000841ca30e,0x3a018000000000000000000000000000000000000000000000000000000000001350ac0601c070000000000000000000000000000000000000000000000000000134050060180701c0701c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000000c010040000000000000000000000000000000000000000000000000000000004cc030040100000000000000000000000000000000000000000000000000000004c93100c0100400000000000000000000000000000000000000000000000000000013000c010000000000000000000000000000000000000000000000000000000000004bc00000000000000000000000000000000,11⟩,
  ⟨[14,14],0x441c00000000031482ce,0xe8000000000000000000000000000000000000000000000000000000000000004b82b0180700000000000000000000000000000000000000000000000000000004b4060180601c0701c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c010040000000000000000000000000000000000000000000000000000000004b0030040100000000000000000000000000000000000000000000000000000004ac010040000000000000000000000000000000000000000000000000000000004a929000000000000000000000000000000,12⟩,
  ⟨[15,6],0x214700000000210520a2c00000c51882cd390,0x401500000000000000000000000000000000000000000000000000000000000011810054150540000000000000000000000000000000000000000000000000000001280401505415064190000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050070000000000000000000000000000000000000000000000000000000000000003501c070300000000000000000000000000000000000000000000000000000000000000701c0c0300c000000000000000000000000000000000000000000000000000001705c070300c0300c0300000000000000000000000000000000000000000000000049c1b01c0c0300c0300c0380e0000000000000000000000000000000000000000000004981b0300c0300c0300e0380e03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049401004000000000000000000000000000000000000000000000000000000000001240080000000000000000000000000000000000000000000000000000000000000000002004000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000048c02008020000000000000000000000000000000000000000000000000000000001220080000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x21060000000010c51c92c00000441882cc38f,0x48410000000000000000000000000000000000000000000000000000000000000000460401505400000000000000000000000000000000000000000000000000000000048010054150541900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a000000000000000000000000000000000000000000000000000000000000000000500701c0000000000000000000000000000000000000000000000000000000000003501c070300c000000000000000000000000000000000000000000000000000000005c0701c0c0300c030000000000000000000000000000000000000000000000000011f06c070300c0300c0300e0000000000000000000000000000000000000000000004781b01c0c0300c0300c0380e0380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000474000000000000000000000000000000000000000000000000000000000000000011c0080000000000000000000000000000000000000000000000000000000000000046c0200000000000000000000000000000000000000000000000000000000000046919008020000000000000000000000000000000000000000000000000000000000004600200000000000000000000000000000000000000000000000000000000000000117000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0xc600000000008418928000000418724c34e,0x11810054000000000000000000000000000000000000000000000000000000000458100401505415000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a01c000000000000000000000000000000000000000000000000000000000000000d40701c0c00000000000000000000000000000000000000000000000000000000001701c070300c030000000000000000000000000000000000000000000000000011505c0701c0c0300c0300c0000000000000000000000000000000000000000000000011406c070300c0300c0300e03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000113020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000004480800800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x8500000000004314828000000210724b34e,0x4604000000000000000000000000000000000000000000000000000000000000111040100541500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8000000000000000000000000000000000000000000000000000000000000000002a01c0700000000000000000000000000000000000000000000000000000000000007c0701c0c03000000000000000000000000000000000000000000000000000004401701c070300c0300c0000000000000000000000000000000000000000000000010f4380701c0c0300c0300c03800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000010d02000000000000000000000000000000000000000000000000000000000000000430080080000000000000000000000000000000000000000000000000000000000010b02002000000000000000000000000000000000000000000000000000000000000428080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0xc51c92cd,0x40000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0xc51c92cd,0x200100000000000000000000000000000000000000000000000000000000000000001004000000000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x8418828c,0x30040000000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x418828d,0x42401004000000000000000000000000000000000000000000000000000000000001080040100000000000000000000000000000000000000000000000000000000000041c010040000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,11⟩,
  ⟨[15,14],0x314724c,0x30040100000000000000000000000000000000000000000000000000000000000000c01004000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩]
def gateData4 : Array RowGate := #[
  ⟨[15,15],0x14724c,0x418030040100000000000000000000000000000000000000000000000000000000010500c0100400000000000000000000000000000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,13⟩,
  ⟨[16,6],0x210620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[16,7],0x210620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0x10620a30e,0x2000000000000000000000000000000000000000000000000000000000000000000020040000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0xc51c92cd,0x200000000000000000000000000000000000000000000000000000000000000000002004000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0xc51c92cd,0x40000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x8418828c,0x100000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x418828c,0xc01000000000000000000000000000000000000000000000000000000000000000030200000000000000000000000000000000000000000000000000000000000000000c080000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x314724c,0x30040000000000000000000000000000000000000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,11⟩,
  ⟨[16,14],0x314724b,0x10300c0100000000000000000000000000000000000000000000000000000000000040803004000000000000000000000000000000000000000000000000000000000001010040100000000000000000000000000000000000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x10624c,0x10000c010000000000000000000000000000000000000000000000000000000000003fc010040000000000000000000000000000000000000000000000000000000003f8010000000000000000000000000000000000000000000000000000000000003f4020000000000000000000000000,13⟩,
  ⟨[16,16],0x8520b,0x300400000000000000000000000000000000000000000000000000000000000003004010000000000000000000000000000000000000000000000000000000000fc00c000000000000000000000000000000000000000000000000000000000000020080000000000000000000000,14⟩,
  ⟨[17,5],0x210620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[17,6],0x10620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0x10620a30e,0x800000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0xc51c92cd,0x80000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,9],0xc51c92cd,0x40000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000002004000000000000000000000000000000000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000,7⟩,
  ⟨[17,10],0x418828c,0x4000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,8⟩,
  ⟨[17,11],0x418828c,0x4010000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,9⟩,
  ⟨[17,12],0x418828c,0x3ec01004000000000000000000000000000000000000000000000000000000000000fa020010000000000000000000000000000000000000000000000000000000000003e4080040000000000000000000000000000000000000000000000000000000000000800801000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000,10⟩,
  ⟨[17,13],0x314724b,0x30040100000000000000000000000000000000000000000000000000000000000000c01004000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x10620a,0x30040100000000000000000000000000000000000000000000000000000000000000c0100400000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0x10620a,0xf800c010040000000000000000000000000000000000000000000000000000000003dc0300401000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,13⟩,
  ⟨[17,16],0x451ca,0x4000000000000000000000000000000000000000000000000000000000000f600c010040000000000000000000000000000000000000000000000000000000003d4000000000000000000000000000000000000000000000000000000000000000080000000000000000000000,14⟩,
  ⟨[17,17],0x8,0x0,15⟩,
  ⟨[18,5],0x10620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000020080100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[18,6],0x10620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000080080100000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000,4⟩,
  ⟨[18,7],0xc51c92cd,0x40000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000080100000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000,5⟩,
  ⟨[18,8],0x418828c,0x4000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,6⟩,
  ⟨[18,9],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000000200400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000,7⟩,
  ⟨[18,10],0x418828c,0x40000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000003d0000000000000000000000000000,8⟩,
  ⟨[18,11],0x418828c,0x20010000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,9⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,12],0x14724b,0x2001000000000000000000000000000000000000000000000000000000000000000030200000000000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000,10⟩,
  ⟨[18,13],0x9,0x0,11⟩,
  ⟨[18,14],0x9,0x0,12⟩,
  ⟨[18,15],0x8,0x0,13⟩,
  ⟨[18,16],0x8,0x0,14⟩,
  ⟨[18,17],0x8,0x0,15⟩,
  ⟨[18,18],0x7,0x0,16⟩,
  ⟨[19,5],0x10620a30e,0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000f30080200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,3⟩,
  ⟨[19,6],0x51c92cd,0x2000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0x418828c,0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[19,8],0x418828c,0x4000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,6⟩,
  ⟨[19,9],0xa,0x0,7⟩,
  ⟨[19,10],0xa,0x0,8⟩,
  ⟨[19,11],0x9,0x0,9⟩,
  ⟨[19,12],0x9,0x0,10⟩,
  ⟨[19,13],0x9,0x0,11⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,14],0x8,0x0,12⟩,
  ⟨[19,15],0x8,0x0,13⟩,
  ⟨[19,16],0x8,0x0,14⟩,
  ⟨[19,17],0x7,0x0,15⟩,
  ⟨[19,18],0x7,0x0,16⟩,
  ⟨[19,19],0x7,0x0,17⟩,
  ⟨[20,5],0xb,0x0,3⟩,
  ⟨[20,6],0xb,0x0,4⟩,
  ⟨[20,7],0xa,0x0,5⟩,
  ⟨[20,8],0xa,0x0,6⟩,
  ⟨[20,9],0xa,0x0,7⟩,
  ⟨[20,10],0x9,0x0,8⟩,
  ⟨[20,11],0x9,0x0,9⟩,
  ⟨[20,12],0x9,0x0,10⟩,
  ⟨[20,13],0x8,0x0,11⟩,
  ⟨[20,14],0x8,0x0,12⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,15],0x8,0x0,13⟩,
  ⟨[20,16],0x7,0x0,14⟩,
  ⟨[20,17],0x7,0x0,15⟩,
  ⟨[20,18],0x7,0x0,16⟩,
  ⟨[20,19],0x7,0x0,17⟩,
  ⟨[20,20],0x6,0x0,18⟩,
  ⟨[21,4],0xb,0x0,2⟩,
  ⟨[21,5],0xb,0x0,3⟩,
  ⟨[21,6],0xa,0x0,4⟩,
  ⟨[21,7],0xa,0x0,5⟩,
  ⟨[21,8],0xa,0x0,6⟩,
  ⟨[21,9],0x9,0x0,7⟩,
  ⟨[21,10],0x9,0x0,8⟩,
  ⟨[21,11],0x9,0x0,9⟩,
  ⟨[21,12],0x8,0x0,10⟩,
  ⟨[21,13],0x8,0x0,11⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,14],0x8,0x0,12⟩,
  ⟨[21,15],0x7,0x0,13⟩,
  ⟨[21,16],0x7,0x0,14⟩,
  ⟨[21,17],0x7,0x0,15⟩,
  ⟨[21,18],0x7,0x0,16⟩,
  ⟨[21,19],0x6,0x0,17⟩,
  ⟨[21,20],0x6,0x0,18⟩,
  ⟨[21,21],0x6,0x0,19⟩,
  ⟨[22,4],0xb,0x0,2⟩,
  ⟨[22,5],0xa,0x0,3⟩,
  ⟨[22,6],0xa,0x0,4⟩,
  ⟨[22,7],0xa,0x0,5⟩,
  ⟨[22,8],0x9,0x0,6⟩,
  ⟨[22,9],0x9,0x0,7⟩,
  ⟨[22,10],0x9,0x0,8⟩,
  ⟨[22,11],0x8,0x0,9⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,12],0x8,0x0,10⟩,
  ⟨[22,13],0x8,0x0,11⟩,
  ⟨[22,14],0x7,0x0,12⟩,
  ⟨[22,15],0x7,0x0,13⟩,
  ⟨[22,16],0x7,0x0,14⟩,
  ⟨[22,17],0x7,0x0,15⟩,
  ⟨[22,18],0x6,0x0,16⟩,
  ⟨[23,4],0xa,0x0,2⟩,
  ⟨[23,5],0xa,0x0,3⟩,
  ⟨[23,6],0xa,0x0,4⟩,
  ⟨[23,7],0x9,0x0,5⟩,
  ⟨[23,8],0x9,0x0,6⟩,
  ⟨[23,9],0x9,0x0,7⟩,
  ⟨[23,10],0x8,0x0,8⟩,
  ⟨[23,11],0x8,0x0,9⟩,
  ⟨[23,12],0x8,0x0,10⟩]
def gateData11 : Array RowGate := #[
  ⟨[23,13],0x7,0x0,11⟩,
  ⟨[23,14],0x7,0x0,12⟩,
  ⟨[23,15],0x7,0x0,13⟩,
  ⟨[24,4],0xa,0x0,2⟩,
  ⟨[24,5],0xa,0x0,3⟩,
  ⟨[24,6],0x9,0x0,4⟩,
  ⟨[24,7],0x9,0x0,5⟩,
  ⟨[24,8],0x9,0x0,6⟩,
  ⟨[24,9],0x8,0x0,7⟩,
  ⟨[24,10],0x8,0x0,8⟩,
  ⟨[24,11],0x8,0x0,9⟩,
  ⟨[24,12],0x7,0x0,10⟩,
  ⟨[25,4],0xa,0x0,2⟩,
  ⟨[25,5],0x9,0x0,3⟩,
  ⟨[25,6],0x9,0x0,4⟩,
  ⟨[25,7],0x9,0x0,5⟩]
def gateData12 : Array RowGate := #[
  ⟨[25,8],0x8,0x0,6⟩,
  ⟨[25,9],0x8,0x0,7⟩,
  ⟨[26,4],0x9,0x0,2⟩,
  ⟨[26,5],0x9,0x0,3⟩,
  ⟨[26,6],0x9,0x0,4⟩,
  ⟨[10,10,9],0x430000000000010c62000000000841892ce,0x3c8000000000000000000000000000000000000000000000000000000000000000001301004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004500000000000000000000000000000000000000000000000000000000000000000114250940000000000000000000000000000000000000000000000000000000001381602c0b02c0b000000000000000000000000000000000000000000000000000000d0580b02c0b02c0b02c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080040000000000000000000000000000000000000000000000000000000000000000c0100401000000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000f10040100000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000003c000000000000000000000000000000000,27⟩,
  ⟨[10,10,10],0x20000000000000c520000000004318828d,0x4c040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bc451140000000000000000000000000000000000000000000000000000000000004e0580b02c0b00000000000000000000000000000000000000000000000000000160340b02c0b02c0b02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000008004010000000000000000000000000000000000000000000000000000000000ee004010040100400000000000000000000000000000000000000000000000000003b40100401000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000ec000000000000000000000000000000,28⟩,
  ⟨[11,10,9],0x30000000000000851c000000004418828d,0xeb01005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300700000000000000000000000000000000000000000000000000000000000002402c0b01004000000000000000000000000000000000000000000000000000000004c0b02c040100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000003a803004010000000000000000000000000000000000000000000000000000000000e900c01004010000000000000000000000000000000000000000000000000000000004080000100000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[11,10,10],0x20000000000000841c000000004314728c,0x4c040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e0c0000000000000000000000000000000000000000000000000000000000000000900b02c04000000000000000000000000000000000000000000000000000000004c0b02c0b0100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000c0300c010040000000000000000000000000000000000000000000000000000000010040100400000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[11,11,8],0x30000000000000c52000000000841892cc,0x4010050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0300700000000000000000000000000000000000000000000000000000000000002402c0b0100400000000000000000000000000000000000000000000000000000e802c0b02c04010040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e700c0000000000000000000000000000000000000000000000000000000000000039803004010000000000000000000000000000000000000000000000000000000000e500c010040100000000000000000000000000000000000000000000000000000e40040800001000000000000000000000000000000000000000000000000000000038c0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[11,11,9],0x20000000000000851c000000004314828c,0x10040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005e0c0000000000000000000000000000000000000000000000000000000000000e20940b02c0400000000000000000000000000000000000000000000000000000003840b02c0b0100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000000000c0300c01004000000000000000000000000000000000000000000000000000000c010040000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[11,11,10],0x10000000000000441c000000000214728c,0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380000000000000000000000000000000000000000000000000000000000000000c02502c0b000000000000000000000000000000000000000000000000000000037c1302c0b02c04010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c0300c000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000de02001000000000000000000000000000000000000000000000000000000000000374000000000000000000000000000,31⟩,
  ⟨[11,11,11],0x318000000000210724a,0xdc0940b0000000000000000000000000000000000000000000000000000000000db04c0b02c0b0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000368030000000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000d900c0102001000000000000000000000000000000000000000000000000000000000c01004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,10,9],0x20000000000000841c000000004314828c,0x1406000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d8070000000000000000000000000000000000000000000000000000000000000000700401004000000000000000000000000000000000000000000000000000000035c04010040100501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c01004010000000000000000000000000000000000000000000000000000000358080040100000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000,27⟩,
  ⟨[12,10,10],0x100000000000004418000000000210724c,0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174000000000000000000000000000000000000000000000000000000000000000901c010040000000000000000000000000000000000000000000000000000000000120100401004014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c010040000000000000000000000000000000000000000000000000000000d50040100400000000000000000000000000000000000000000000000000000000002001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[12,11,8],0x20000000000000851c000000004314828c,0x140600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029070000000000000000000000000000000000000000000000000000000000000d40700401004000000000000000000000000000000000000000000000000000000034c04010040100501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c0100401000000000000000000000000000000000000000000000000000000000c080040100000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩]
def gateData13 : Array RowGate := #[
  ⟨[12,11,9],0x100000000000004418000000000214828c,0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000174000000000000000000000000000000000000000000000000000000000000000901c010040000000000000000000000000000000000000000000000000000000000d20100401004014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c0300c01004000000000000000000000000000000000000000000000000000034403004010000000000000000000000000000000000000000000000000000000000d000c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[12,11,10],0x418000000000010724b,0xc0240700400000000000000000000000000000000000000000000000000000000001304c04010040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300c0300c0000000000000000000000000000000000000000000000000000000cf00c0100400000000000000000000000000000000000000000000000000000000033808004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,11,11],0x31400000000010c520b,0xcd0c01c00000000000000000000000000000000000000000000000000000000000004c04010040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000302001000000000000000000000000000000000000000000000000000000000003008010000000000000000000000000000000000000000000000000000000000020000000000000000000000000,32⟩,
  ⟨[12,12,7],0xc51c000000004314828c,0x32c29070000000000000000000000000000000000000000000000000000000000000ca0700401004000000000000000000000000000000000000000000000000000000032404010040100501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000000000c01004010000000000000000000000000000000000000000000000000000000320010040000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,12,8],0x100000000000008418000000000214824c,0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c70a4000000000000000000000000000000000000000000000000000000000000000901c010040000000000000000000000000000000000000000000000000000000000c60100401004014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000c03004010040000000000000000000000000000000000000000000000000000314030040100000000000000000000000000000000000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,9],0x314000000000210724a,0x240100400000000000000000000000000000000000000000000000000000000000004c0401004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000300c030040000000000000000000000000000000000000000000000000000000c400c0100400000000000000000000000000000000000000000000000000000000030c03004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,10],0x31400000000010c520b,0x300900400000000000000000000000000000000000000000000000000000000000004c04010040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000000800401000000000000000000000000000000000000000000000000000000000003004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,11],0x11000000000000c520a,0x300000000000000000000000000000000000000000000000000000000000000001301004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003080300c000000000000000000000000000000000000000000000000000000000000c100c080040000000000000000000000000000000000000000000000000000000c0020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[12,12,12],0xc00000000000841ca,0x4c0401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf00c000000000000000000000000000000000000000000000000000000000000002f80300c01000000000000000000000000000000000000000000000000000000000c080080100000000000000000000000000000000000000000000000000000000080000000000000000000000,38⟩,
  ⟨[13,10,9],0x100000000000000418000000000214728c,0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a022014050000000000000000000000000000000000000000000000000000000000040140501405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000002f40300401004000000000000000000000000000000000000000000000000000000008004010000000000000000000000000000000000000000000000000000000000bc004000000000000000000000000000000000000000000000000000000000000002ec000000000000000000000000000,27⟩,
  ⟨[13,10,10],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c030040000000000000000000000000000000000000000000000000000000000040100400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[13,11,8],0x100000000000008418000000000214824c,0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000290a4000000000000000000000000000000000000000000000000000000000000000a005014050000000000000000000000000000000000000000000000000000000000040140501405014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c01000000000000000000000000000000000000000000000000000000000000170030040100400000000000000000000000000000000000000000000000000002e8080040100000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[13,11,9],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c030040000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[13,11,10],0xc51ca,0xc0300c0000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[13,11,11],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300c01000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,12,7],0x841c000000004314724b,0x290a4000000000000000000000000000000000000000000000000000000000000000a4220140500000000000000000000000000000000000000000000000000000002e40401405014050140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e000000000000000000000000000000000000000000000000000000000000000000b700c0100000000000000000000000000000000000000000000000000000000000017003004010040000000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩]
def gateData14 : Array RowGate := #[
  ⟨[13,12,8],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c010040000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,9],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c0300c00000000000000000000000000000000000000000000000000000000000c0100400000000000000000000000000000000000000000000000000000000000003004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,10],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,11],0xc51c9,0x2d80300c000000000000000000000000000000000000000000000000000000000000b500c0300400000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000200000000000000000000,37⟩,
  ⟨[13,12,12],0x84189,0xb42cc000000000000000000000000000000000000000000000000000000000000002c8b100c010000000000000000000000000000000000000000000000000000000000030080100000000000000000000000000000000000000000000000000000000000200800000000000000000,38⟩,
  ⟨[13,13,7],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c010040000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,8],0x210620a,0xc030000000000000000000000000000000000000000000000000000000000000000300c0300400000000000000000000000000000000000000000000000000000000000c0100400000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,9],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,10],0x841ca,0x300c0000000000000000000000000000000000000000000000000000000000000000c0100400000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000080000000000000000000000,42⟩,
  ⟨[13,13,11],0x84189,0xb000c000000000000000000000000000000000000000000000000000000000000002bc03004010000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000200000000000000000000,43⟩,
  ⟨[13,13,12],0x3189,0xae2b4030000000000000000000000000000000000000000000000000000000000ac020010000000000000000000000000000000000000000000000000000000000ab00802000000000000000,44⟩,
  ⟨[13,13,13],0x3148,0xaa2a4a800000000000000000000000000000000000000000000000000000000000000c0800400000000000000000000000000000000000000000000000000000000000002000000000000000,45⟩,
  ⟨[14,10,9],0x210620a,0xc0100000000000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000000000000008004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[14,10,10],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[14,11,8],0x210620a,0xc0100000000000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[14,11,9],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,11,10],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000802001000000000000000000000000000000000000000000000000000000000000008010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[14,11,11],0xc51c9,0x29c0300c000000000000000000000000000000000000000000000000000000000000a600c08004000000000000000000000000000000000000000000000000000000000020020040000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,12,7],0x210620a,0xc0100000000000000000000000000000000000000000000000000000000000000003004010040000000000000000000000000000000000000000000000000000000000040100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,8],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,9],0xc51c9,0xc0300c000000000000000000000000000000000000000000000000000000000000080200100000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,10],0xc51c9,0x16c0300c000000000000000000000000000000000000000000000000000000000000a502001004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,11],0x4189,0xc03004010000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000200000000000000000000,37⟩,
  ⟨[14,12,12],0x4189,0x290a300c030000000000000000000000000000000000000000000000000000000000030200200000000000000000000000000000000000000000000000000000000000200800000000000000000,38⟩,
  ⟨[14,13,7],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,8],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000800401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,9],0xc51c9,0x16c0300c000000000000000000000000000000000000000000000000000000000000a202001004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,10],0x4189,0xc08004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[14,13,11],0x4189,0x2840300c010000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000200000000000000000000,43⟩,
  ⟨[14,13,12],0x3148,0xa027c0300000000000000000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000802000000000000000,44⟩,
  ⟨[14,13,13],0x2148,0x2789d0000000000000000000000000000000000000000000000000000000000002700300400000000000000000000000000000000000000000000000000000000000802000000000000000,45⟩,
  ⟨[14,14,6],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩]
def gateData16 : Array RowGate := #[
  ⟨[14,14,7],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,8],0xc51c9,0x26c0300c0000000000000000000000000000000000000000000000000000000000009a02001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,9],0x4189,0xc08004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[14,14,10],0x84188,0x9900c000000000000000000000000000000000000000000000000000000000000002600300c010000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[14,14,11],0x4188,0x25c9600c030000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000000000800000000000000000,51⟩,
  ⟨[14,14,12],0x3147,0x952505a00000000000000000000000000000000000000000000000000000000000024c0300000000000000000000000000000000000000000000000000000000000000002000000000000000,52⟩,
  ⟨[14,14,13],0x3147,0x922449000000000000000000000000000000000000000000000000000000000000023c0300800000000000000000000000000000000000000000000000000000000000002000000000000000,53⟩,
  ⟨[14,14,14],0x1107,0x5a0000000000000000000000000000000000000000000000000000000000000008e02001000000000000000000000000000000000000000000000000000000000002008000000000000,54⟩,
  ⟨[15,10,9],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[15,10,10],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,11,8],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[15,11,9],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[15,11,10],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000302001000000000000000000000000000000000000000000000000000000000000020010000000000000000000000000000000000000000000000000000000000000000200000000000000000000,31⟩,
  ⟨[15,11,11],0x4189,0xc03004000000000000000000000000000000000000000000000000000000000000080040000000000000000000000000000000000000000000000000000000000000000800000000000000000,32⟩,
  ⟨[15,12,7],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,12,8],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,12,9],0xc51c9,0xc0300c000000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000000000c010000000000000000000000000000000000000000000000000000000000000000200000000000000000000,35⟩,
  ⟨[15,12,10],0x4189,0xc01004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[15,12,11],0x4188,0x23403004010000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000000000000000000000000,37⟩,
  ⟨[15,12,12],0x2148,0x230030000000000000000000000000000000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000800000000000000000,38⟩,
  ⟨[15,13,7],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,8],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,9],0x4189,0xc01004000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[15,13,10],0x4188,0xc08004000000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩,
  ⟨[15,13,11],0x4188,0x22c5900c0100000000000000000000000000000000000000000000000000000000008a0200100000000000000000000000000000000000000000000000000000000000000000000000000000000,43⟩,
  ⟨[15,13,12],0x6,0x0,44⟩,
  ⟨[15,13,13],0x6,0x0,45⟩,
  ⟨[15,14,6],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[15,14,7],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,8],0x4189,0xc01000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[15,14,9],0x4188,0x22408004000000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[15,14,10],0x4188,0x2205900c010000000000000000000000000000000000000000000000000000000000870200100000000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,14,11],0x6,0x0,51⟩,
  ⟨[15,14,12],0x6,0x0,52⟩,
  ⟨[15,14,13],0x6,0x0,53⟩,
  ⟨[15,14,14],0x6,0x8000000000000,54⟩,
  ⟨[15,15,6],0xc51c9,0xc0300c0000000000000000000000000000000000000000000000000000000000000300c01000000000000000000000000000000000000000000000000000000000000218010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,7],0xc51c9,0x2140300c0000000000000000000000000000000000000000000000000000000000008400c0100400000000000000000000000000000000000000000000000000000000020c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000,56⟩,
  ⟨[15,15,8],0x4188,0xc08004000000000000000000000000000000000000000000000000000000000000820040000000000000000000000000000000000000000000000000000000000000000000000000000000000,57⟩,
  ⟨[15,15,9],0x4188,0x20403020010000000000000000000000000000000000000000000000000000000000800200100000000000000000000000000000000000000000000000000000000000000000000000000000000,58⟩,
  ⟨[15,15,10],0x6,0x0,59⟩,
  ⟨[15,15,11],0x6,0x0,60⟩,
  ⟨[15,15,12],0x6,0x0,61⟩,
  ⟨[15,15,13],0x6,0x8000000000000,62⟩,
  ⟨[15,15,14],0x5,0x0,63⟩,
  ⟨[15,15,15],0x5,0x20000000000,64⟩,
  ⟨[16,10,9],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[16,10,10],0xc51c9,0x1fc0300c0000000000000000000000000000000000000000000000000000000000000802001000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,11,8],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[16,11,9],0xc51c9,0x1f80300c0000000000000000000000000000000000000000000000000000000000000800401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[16,11,10],0x7,0x0,31⟩,
  ⟨[16,11,11],0x7,0x0,32⟩,
  ⟨[16,12,7],0xc51c9,0xc010040000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[16,12,8],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000800401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[16,12,9],0x7,0x0,35⟩,
  ⟨[16,12,10],0x7,0x0,36⟩,
  ⟨[16,12,11],0x7,0x0,37⟩,
  ⟨[16,12,12],0x6,0x0,38⟩,
  ⟨[16,13,7],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[16,13,8],0x7,0x0,40⟩,
  ⟨[16,13,9],0x7,0x0,41⟩,
  ⟨[16,13,10],0x7,0x0,42⟩,
  ⟨[16,13,11],0x6,0x0,43⟩,
  ⟨[16,13,12],0x6,0x0,44⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,13,13],0x6,0x0,45⟩,
  ⟨[16,14,6],0xc51c9,0xc030040000000000000000000000000000000000000000000000000000000000000300401000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[16,14,7],0x7,0x0,47⟩,
  ⟨[16,14,8],0x7,0x0,48⟩,
  ⟨[16,14,9],0x7,0x0,49⟩,
  ⟨[16,14,10],0x6,0x0,50⟩,
  ⟨[16,14,11],0x6,0x0,51⟩,
  ⟨[16,14,12],0x6,0x0,52⟩,
  ⟨[16,14,13],0x6,0x0,53⟩,
  ⟨[16,14,14],0x5,0x0,54⟩,
  ⟨[16,15,6],0x7,0x0,55⟩,
  ⟨[16,15,7],0x7,0x0,56⟩,
  ⟨[16,15,8],0x7,0x0,57⟩,
  ⟨[16,15,9],0x6,0x0,58⟩,
  ⟨[16,15,10],0x6,0x0,59⟩,
  ⟨[16,15,11],0x6,0x0,60⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,15,12],0x6,0x0,61⟩,
  ⟨[16,15,13],0x5,0x0,62⟩,
  ⟨[16,15,14],0x5,0x0,63⟩,
  ⟨[16,15,15],0x5,0x20000000000,64⟩,
  ⟨[16,16,6],0x7,0x0,65⟩,
  ⟨[16,16,7],0x7,0x0,66⟩,
  ⟨[16,16,8],0x6,0x0,67⟩,
  ⟨[16,16,9],0x6,0x0,68⟩,
  ⟨[16,16,10],0x6,0x0,69⟩,
  ⟨[16,16,11],0x6,0x0,70⟩,
  ⟨[16,16,12],0x5,0x0,71⟩,
  ⟨[16,16,13],0x5,0x0,72⟩,
  ⟨[16,16,14],0x5,0x0,73⟩,
  ⟨[16,16,15],0x5,0x20000000000,74⟩,
  ⟨[16,16,16],0x4,0x80000000,75⟩,
  ⟨[17,10,9],0x7,0x0,27⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,10,10],0x7,0x0,28⟩,
  ⟨[17,11,8],0x7,0x0,29⟩,
  ⟨[17,11,9],0x7,0x0,30⟩,
  ⟨[17,11,10],0x7,0x0,31⟩,
  ⟨[17,11,11],0x7,0x0,32⟩,
  ⟨[17,12,7],0x7,0x0,33⟩,
  ⟨[17,12,8],0x7,0x0,34⟩,
  ⟨[17,12,9],0x7,0x0,35⟩,
  ⟨[17,12,10],0x7,0x0,36⟩,
  ⟨[17,12,11],0x6,0x0,37⟩,
  ⟨[17,12,12],0x6,0x0,38⟩,
  ⟨[17,13,7],0x7,0x0,39⟩,
  ⟨[17,13,8],0x7,0x0,40⟩,
  ⟨[17,13,9],0x7,0x0,41⟩,
  ⟨[17,13,10],0x6,0x0,42⟩,
  ⟨[17,13,11],0x6,0x0,43⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,13,12],0x6,0x0,44⟩,
  ⟨[17,13,13],0x6,0x0,45⟩,
  ⟨[17,14,6],0x7,0x0,46⟩,
  ⟨[17,14,7],0x7,0x0,47⟩,
  ⟨[17,14,8],0x7,0x0,48⟩,
  ⟨[17,14,9],0x6,0x0,49⟩,
  ⟨[17,14,10],0x6,0x0,50⟩,
  ⟨[17,14,11],0x6,0x0,51⟩,
  ⟨[17,14,12],0x6,0x0,52⟩,
  ⟨[17,14,13],0x5,0x0,53⟩,
  ⟨[17,14,14],0x5,0x20000000000,54⟩,
  ⟨[17,15,6],0x7,0x0,55⟩,
  ⟨[17,15,7],0x7,0x0,56⟩,
  ⟨[17,15,8],0x6,0x0,57⟩,
  ⟨[17,15,9],0x6,0x0,58⟩,
  ⟨[17,15,10],0x6,0x0,59⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,15,11],0x6,0x0,60⟩,
  ⟨[17,15,12],0x5,0x0,61⟩,
  ⟨[17,15,13],0x5,0x0,62⟩,
  ⟨[17,15,14],0x5,0x0,63⟩,
  ⟨[17,15,15],0x5,0x20000000000,64⟩,
  ⟨[17,16,6],0x7,0x0,65⟩,
  ⟨[17,16,7],0x6,0x0,66⟩,
  ⟨[17,16,8],0x6,0x0,67⟩,
  ⟨[17,16,9],0x6,0x0,68⟩,
  ⟨[17,16,10],0x6,0x0,69⟩,
  ⟨[17,16,11],0x5,0x0,70⟩,
  ⟨[17,16,12],0x5,0x0,71⟩,
  ⟨[17,16,13],0x5,0x0,72⟩,
  ⟨[17,16,14],0x5,0x0,73⟩,
  ⟨[17,16,15],0x4,0x0,74⟩,
  ⟨[17,16,16],0x4,0x80000000,75⟩]
def gateData25 : Array RowGate := #[
  ⟨[17,17,5],0x7,0x0,76⟩,
  ⟨[17,17,6],0x6,0x0,77⟩,
  ⟨[17,17,7],0x6,0x0,78⟩,
  ⟨[17,17,8],0x6,0x0,79⟩,
  ⟨[17,17,9],0x6,0x0,80⟩,
  ⟨[17,17,10],0x5,0x0,81⟩,
  ⟨[17,17,11],0x5,0x0,82⟩,
  ⟨[17,17,12],0x5,0x0,83⟩,
  ⟨[17,17,13],0x5,0x0,84⟩,
  ⟨[17,17,14],0x4,0x0,85⟩,
  ⟨[17,17,15],0x4,0x0,86⟩,
  ⟨[17,17,16],0x4,0x80000000,87⟩,
  ⟨[18,10,9],0x7,0x0,27⟩,
  ⟨[18,10,10],0x7,0x0,28⟩,
  ⟨[18,11,8],0x7,0x0,29⟩,
  ⟨[18,11,9],0x7,0x0,30⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,11,10],0x7,0x0,31⟩,
  ⟨[18,11,11],0x6,0x0,32⟩,
  ⟨[18,12,7],0x7,0x0,33⟩,
  ⟨[18,12,8],0x7,0x0,34⟩,
  ⟨[18,12,9],0x7,0x0,35⟩,
  ⟨[18,12,10],0x6,0x0,36⟩,
  ⟨[18,12,11],0x6,0x0,37⟩,
  ⟨[18,12,12],0x6,0x0,38⟩,
  ⟨[18,13,7],0x7,0x0,39⟩,
  ⟨[18,13,8],0x7,0x0,40⟩,
  ⟨[18,13,9],0x6,0x0,41⟩,
  ⟨[18,13,10],0x6,0x0,42⟩,
  ⟨[18,13,11],0x6,0x0,43⟩,
  ⟨[18,13,12],0x6,0x0,44⟩,
  ⟨[18,13,13],0x5,0x0,45⟩,
  ⟨[18,14,6],0x7,0x0,46⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,14,7],0x7,0x0,47⟩,
  ⟨[18,14,8],0x6,0x0,48⟩,
  ⟨[18,14,9],0x6,0x0,49⟩,
  ⟨[18,14,10],0x6,0x0,50⟩,
  ⟨[18,14,11],0x6,0x0,51⟩,
  ⟨[18,14,12],0x5,0x0,52⟩,
  ⟨[18,14,13],0x5,0x0,53⟩,
  ⟨[18,14,14],0x5,0x20000000000,54⟩,
  ⟨[18,15,6],0x7,0x0,55⟩,
  ⟨[18,15,7],0x6,0x0,56⟩,
  ⟨[18,15,8],0x6,0x0,57⟩,
  ⟨[18,15,9],0x6,0x0,58⟩,
  ⟨[18,15,10],0x6,0x0,59⟩,
  ⟨[18,15,11],0x5,0x0,60⟩,
  ⟨[18,15,12],0x5,0x0,61⟩,
  ⟨[18,15,13],0x5,0x0,62⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,15,14],0x5,0x20000000000,63⟩,
  ⟨[18,15,15],0x4,0x0,64⟩,
  ⟨[18,16,6],0x6,0x0,65⟩,
  ⟨[18,16,7],0x6,0x0,66⟩,
  ⟨[18,16,8],0x6,0x0,67⟩,
  ⟨[18,16,9],0x6,0x0,68⟩,
  ⟨[18,16,10],0x5,0x0,69⟩,
  ⟨[18,16,11],0x5,0x0,70⟩,
  ⟨[18,16,12],0x5,0x0,71⟩,
  ⟨[18,16,13],0x5,0x20000000000,72⟩,
  ⟨[18,16,14],0x4,0x0,73⟩,
  ⟨[18,17,5],0x6,0x0,76⟩,
  ⟨[18,17,6],0x6,0x0,77⟩,
  ⟨[18,17,7],0x6,0x0,78⟩,
  ⟨[18,17,8],0x6,0x0,79⟩,
  ⟨[18,17,9],0x5,0x0,80⟩]
def gateData29 : Array RowGate := #[
  ⟨[18,17,10],0x5,0x0,81⟩,
  ⟨[18,17,11],0x5,0x0,82⟩,
  ⟨[18,17,12],0x5,0x0,83⟩,
  ⟨[18,17,13],0x4,0x0,84⟩,
  ⟨[18,18,5],0x6,0x0,89⟩,
  ⟨[18,18,6],0x6,0x0,90⟩,
  ⟨[18,18,7],0x6,0x0,91⟩,
  ⟨[18,18,8],0x5,0x0,92⟩,
  ⟨[18,18,9],0x5,0x0,93⟩,
  ⟨[18,18,10],0x5,0x0,94⟩,
  ⟨[18,18,11],0x5,0x0,95⟩,
  ⟨[18,18,12],0x4,0x0,96⟩,
  ⟨[19,10,9],0x7,0x0,27⟩,
  ⟨[19,10,10],0x7,0x0,28⟩,
  ⟨[19,11,8],0x7,0x0,29⟩,
  ⟨[19,11,9],0x7,0x0,30⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,11,10],0x6,0x0,31⟩,
  ⟨[19,11,11],0x6,0x0,32⟩,
  ⟨[19,12,7],0x7,0x0,33⟩,
  ⟨[19,12,8],0x7,0x0,34⟩,
  ⟨[19,12,9],0x6,0x0,35⟩,
  ⟨[19,12,10],0x6,0x0,36⟩,
  ⟨[19,12,11],0x6,0x0,37⟩,
  ⟨[19,12,12],0x6,0x0,38⟩,
  ⟨[19,13,7],0x7,0x0,39⟩,
  ⟨[19,13,8],0x6,0x0,40⟩,
  ⟨[19,13,9],0x6,0x0,41⟩,
  ⟨[19,13,10],0x6,0x0,42⟩,
  ⟨[19,13,11],0x6,0x0,43⟩,
  ⟨[19,13,12],0x5,0x0,44⟩,
  ⟨[19,13,13],0x5,0x0,45⟩,
  ⟨[19,14,6],0x7,0x0,46⟩]
def gateData31 : Array RowGate := #[
  ⟨[19,14,7],0x6,0x0,47⟩,
  ⟨[19,14,8],0x6,0x0,48⟩,
  ⟨[19,14,9],0x6,0x0,49⟩,
  ⟨[19,14,10],0x6,0x0,50⟩,
  ⟨[19,14,11],0x5,0x0,51⟩,
  ⟨[19,14,12],0x5,0x0,52⟩,
  ⟨[19,14,13],0x5,0x0,53⟩,
  ⟨[19,15,6],0x6,0x0,55⟩,
  ⟨[19,15,7],0x6,0x0,56⟩,
  ⟨[19,15,8],0x6,0x0,57⟩,
  ⟨[19,15,9],0x6,0x0,58⟩,
  ⟨[19,15,10],0x5,0x0,59⟩,
  ⟨[19,15,11],0x5,0x0,60⟩,
  ⟨[19,15,12],0x5,0x0,61⟩,
  ⟨[19,16,6],0x6,0x0,65⟩,
  ⟨[19,16,7],0x6,0x0,66⟩]
def gateData32 : Array RowGate := #[
  ⟨[19,16,8],0x6,0x0,67⟩,
  ⟨[19,16,9],0x5,0x0,68⟩,
  ⟨[19,16,10],0x5,0x0,69⟩,
  ⟨[19,16,11],0x5,0x0,70⟩,
  ⟨[19,17,5],0x6,0x0,76⟩,
  ⟨[19,17,6],0x6,0x0,77⟩,
  ⟨[19,17,7],0x6,0x0,78⟩,
  ⟨[19,17,8],0x5,0x0,79⟩,
  ⟨[19,17,9],0x5,0x0,80⟩,
  ⟨[19,17,10],0x5,0x0,81⟩,
  ⟨[19,18,5],0x6,0x0,89⟩,
  ⟨[19,18,6],0x6,0x0,90⟩,
  ⟨[19,18,7],0x5,0x0,91⟩,
  ⟨[19,18,8],0x5,0x0,92⟩,
  ⟨[19,18,9],0x5,0x0,93⟩,
  ⟨[19,19,5],0x6,0x0,103⟩]
def gateData33 : Array RowGate := #[
  ⟨[19,19,6],0x5,0x0,104⟩,
  ⟨[19,19,7],0x5,0x0,105⟩,
  ⟨[19,19,8],0x5,0x0,106⟩,
  ⟨[20,10,9],0x7,0x0,27⟩,
  ⟨[20,10,10],0x6,0x0,28⟩,
  ⟨[20,11,8],0x7,0x0,29⟩,
  ⟨[20,11,9],0x6,0x0,30⟩,
  ⟨[20,11,10],0x6,0x0,31⟩,
  ⟨[20,11,11],0x6,0x0,32⟩,
  ⟨[20,12,7],0x7,0x0,33⟩,
  ⟨[20,12,8],0x6,0x0,34⟩,
  ⟨[20,12,9],0x6,0x0,35⟩,
  ⟨[20,12,10],0x6,0x0,36⟩,
  ⟨[20,12,11],0x6,0x0,37⟩,
  ⟨[20,12,12],0x5,0x0,38⟩,
  ⟨[20,13,7],0x6,0x0,39⟩]
def gateData34 : Array RowGate := #[
  ⟨[20,13,8],0x6,0x0,40⟩,
  ⟨[20,13,9],0x6,0x0,41⟩,
  ⟨[20,13,10],0x6,0x0,42⟩,
  ⟨[20,13,11],0x5,0x0,43⟩,
  ⟨[20,14,6],0x6,0x0,46⟩,
  ⟨[20,14,7],0x6,0x0,47⟩,
  ⟨[20,14,8],0x6,0x0,48⟩,
  ⟨[20,14,9],0x6,0x0,49⟩,
  ⟨[20,14,10],0x5,0x0,50⟩,
  ⟨[20,15,6],0x6,0x0,55⟩,
  ⟨[20,15,7],0x6,0x0,56⟩,
  ⟨[20,15,8],0x6,0x0,57⟩,
  ⟨[20,15,9],0x5,0x0,58⟩,
  ⟨[20,16,6],0x6,0x0,65⟩,
  ⟨[20,16,7],0x6,0x0,66⟩,
  ⟨[20,16,8],0x5,0x0,67⟩]
def gateData35 : Array RowGate := #[
  ⟨[20,17,5],0x6,0x0,76⟩,
  ⟨[20,17,6],0x6,0x0,77⟩,
  ⟨[20,17,7],0x5,0x0,78⟩,
  ⟨[20,18,5],0x6,0x0,89⟩,
  ⟨[20,18,6],0x5,0x0,90⟩,
  ⟨[20,19,5],0x5,0x0,103⟩,
  ⟨[21,10,9],0x6,0x0,27⟩,
  ⟨[21,10,10],0x6,0x0,28⟩,
  ⟨[21,11,8],0x6,0x0,29⟩,
  ⟨[21,11,9],0x6,0x0,30⟩,
  ⟨[21,11,10],0x6,0x0,31⟩,
  ⟨[21,12,7],0x6,0x0,33⟩,
  ⟨[21,12,8],0x6,0x0,34⟩,
  ⟨[21,12,9],0x6,0x0,35⟩,
  ⟨[21,13,7],0x6,0x0,39⟩,
  ⟨[21,13,8],0x6,0x0,40⟩]
def gateData36 : Array RowGate := #[
  ⟨[21,14,6],0x6,0x0,46⟩,
  ⟨[21,14,7],0x6,0x0,47⟩,
  ⟨[21,15,6],0x6,0x0,55⟩,
  ⟨[10,10,10,9],0x44189,0xc0000000000000000000000000000000000000000000000000000000000000000c01004000000000000000000000000000000000000000000000000000000000000030040000000000000000000000000000000000000000000000000000000000000200000000000000000000,197⟩,
  ⟨[10,10,10,10],0x43188,0xc00000000000000000000000000000000000000000000000000000000000000000030040100000000000000000000000000000000000000000000000000000000007d0040100000000000000000000000000000000000000000000000000000000000000800000000000000000,198⟩,
  ⟨[11,10,10,9],0x44188,0xc0000000000000000000000000000000000000000000000000000000000000000c03004010000000000000000000000000000000000000000000000000000000000030200100000000000000000000000000000000000000000000000000000000000000000000000000000000,197⟩,
  ⟨[11,10,10,10],0x43147,0xc000000000000000000000000000000000000000000000000000000000000000000300c010000000000000000000000000000000000000000000000000000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000,198⟩,
  ⟨[11,11,10,9],0x3148,0x30200100000000000000000000000000000000000000000000000000000000000000c0800400000000000000000000000000000000000000000000000000000000000000000000000000000,199⟩,
  ⟨[11,11,10,10],0x2107,0xc010000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000,200⟩,
  ⟨[11,11,11,8],0x43147,0xc0000000000000000000000000000000000000000000000000000000000000000003020010000000000000000000000000000000000000000000000000000000000000040200000000000000000000000000000000000000000000000000000000000000000000000000000000,201⟩,
  ⟨[11,11,11,9],0x3147,0x300c0100000000000000000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000000000000000000000,202⟩,
  ⟨[11,11,11,10],0x2107,0xc030000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000002000000000000000,203⟩,
  ⟨[11,11,11,11],0x2106,0x1f0030000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000000000000,204⟩,
  ⟨[12,10,10,9],0x3147,0x30040100000000000000000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000000000000000000000,197⟩,
  ⟨[12,10,10,10],0x3147,0x7b00c010000000000000000000000000000000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000002000000000000000,198⟩,
  ⟨[12,11,10,9],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000002000000000000000,199⟩]
def gateData37 : Array RowGate := #[
  ⟨[12,11,10,10],0x2107,0xc010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000002000000000000000,200⟩,
  ⟨[12,11,11,8],0x3147,0x7a020010000000000000000000000000000000000000000000000000000000000000200200000000000000000000000000000000000000000000000000000000000000000000000000000000,201⟩,
  ⟨[12,11,11,9],0x3147,0x300c0100000000000000000000000000000000000000000000000000000000000000c0800400000000000000000000000000000000000000000000000000000000000002000000000000000,202⟩,
  ⟨[12,11,11,10],0x2106,0xc030000000000000000000000000000000000000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000000008000000000000,203⟩,
  ⟨[12,11,11,11],0x2106,0x160030000000000000000000000000000000000000000000000000000000000000000302001000000000000000000000000000000000000000000000000000000000000000000000000000,204⟩,
  ⟨[12,12,10,9],0x2107,0xc010000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000002000000000000000,205⟩,
  ⟨[12,12,10,10],0x2106,0xc030000000000000000000000000000000000000000000000000000000000000000302000000000000000000000000000000000000000000000000000000000000000008000000000000,206⟩,
  ⟨[12,12,11,8],0x3147,0x300c0100000000000000000000000000000000000000000000000000000000000000c0800400000000000000000000000000000000000000000000000000000000000002000000000000000,207⟩,
  ⟨[12,12,11,9],0x2106,0xc030000000000000000000000000000000000000000000000000000000000000000302000000000000000000000000000000000000000000000000000000000000000008000000000000,208⟩,
  ⟨[12,12,11,10],0x2106,0x108030000000000000000000000000000000000000000000000000000000000000000302000000000000000000000000000000000000000000000000000000000000000008020000000000,209⟩,
  ⟨[12,12,11,11],0xc6,0xc01000000000000000000000000000000000000000000000000000000000000008000000000000,210⟩,
  ⟨[12,12,12,7],0x3147,0x300c0300000000000000000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000000000000000002000000000000000,211⟩,
  ⟨[12,12,12,8],0x2106,0xc030000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000008000000000000,212⟩,
  ⟨[12,12,12,9],0x2106,0x160030000000000000000000000000000000000000000000000000000000000000007900c01000000000000000000000000000000000000000000000000000000000000000000000000000,213⟩,
  ⟨[12,12,12,10],0xc6,0xc01000000000000000000000000000000000000000000000000000000000000008000000000000,214⟩,
  ⟨[12,12,12,11],0xc5,0x1e003004000000000000000000000000000000000000000000000000000000000000020000000000,215⟩]
def gateData38 : Array RowGate := #[
  ⟨[12,12,12,12],0x85,0x7700c000000000000000000000000000000000000000000000000000000000000020000000000,216⟩,
  ⟨[13,10,10,9],0x3147,0x300c0100000000000000000000000000000000000000000000000000000000000000c0100000000000000000000000000000000000000000000000000000000000000000000000000000000,197⟩,
  ⟨[13,10,10,10],0x1107,0x30000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000002000000000000000,198⟩,
  ⟨[13,11,10,9],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000002000000000000000,199⟩,
  ⟨[13,11,10,10],0x1107,0x10000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000076000000000000000,200⟩,
  ⟨[13,11,11,8],0x3147,0x7500c0100000000000000000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000000000000000000000000000000000,201⟩,
  ⟨[13,11,11,9],0x2106,0xc010000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000,202⟩,
  ⟨[13,11,11,10],0x1107,0x30000000000000000000000000000000000000000000000000000000000000000800800000000000000000000000000000000000000000000000000000000000074008000000000000,203⟩,
  ⟨[13,11,11,11],0x5,0x0,204⟩,
  ⟨[13,12,10,9],0x2106,0x1cc010000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000,205⟩,
  ⟨[13,12,10,10],0x1106,0x30000000000000000000000000000000000000000000000000000000000000007202000000000000000000000000000000000000000000000000000000000000000008000000000000,206⟩,
  ⟨[13,12,11,8],0x2106,0xc010000000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000000000000000000000000000000000000000000000000000,207⟩,
  ⟨[13,12,11,9],0x2106,0x1c4030000000000000000000000000000000000000000000000000000000000000007002000000000000000000000000000000000000000000000000000000000000000008000000000000,208⟩,
  ⟨[13,12,11,10],0x5,0x20000000000,209⟩,
  ⟨[13,12,11,11],0x5,0x20000000000,210⟩,
  ⟨[13,12,12,7],0x2106,0x1bc6e0000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000,211⟩]
def gateData39 : Array RowGate := #[
  ⟨[13,12,12,8],0x2106,0x15c030000000000000000000000000000000000000000000000000000000000000005600400000000000000000000000000000000000000000000000000000000000000008000000000000,212⟩,
  ⟨[13,12,12,9],0x5,0x0,213⟩,
  ⟨[13,12,12,10],0x5,0x20000000000,214⟩,
  ⟨[13,12,12,11],0x4,0x0,215⟩,
  ⟨[13,12,12,12],0x4,0x0,216⟩,
  ⟨[13,13,10,9],0x1107,0x30000000000000000000000000000000000000000000000000000000000000006d0200000000000000000000000000000000000000000000000000000000000006c008000000000000,217⟩,
  ⟨[13,13,10,10],0x5,0x0,218⟩,
  ⟨[13,13,11,8],0x2106,0x15c030000000000000000000000000000000000000000000000000000000000000005600400000000000000000000000000000000000000000000000000000000000000008000000000000,219⟩,
  ⟨[13,13,11,9],0x5,0x0,220⟩,
  ⟨[13,13,11,10],0x5,0x20000000000,221⟩,
  ⟨[13,13,11,11],0x4,0x0,222⟩,
  ⟨[13,13,12,7],0x2106,0x1ac6a0000000000000000000000000000000000000000000000000000000000000000800400000000000000000000000000000000000000000000000000000000000000000000000000000,223⟩,
  ⟨[13,13,12,8],0x5,0x0,224⟩,
  ⟨[13,13,12,9],0x5,0x0,225⟩,
  ⟨[13,13,12,10],0x4,0x0,226⟩,
  ⟨[13,13,12,11],0x4,0x0,227⟩]
def gateData40 : Array RowGate := #[
  ⟨[13,13,12,12],0x4,0x0,228⟩,
  ⟨[13,13,13,7],0x5,0x0,229⟩,
  ⟨[13,13,13,8],0x5,0x0,230⟩,
  ⟨[13,13,13,9],0x4,0x0,231⟩,
  ⟨[13,13,13,10],0x4,0x0,232⟩,
  ⟨[13,13,13,11],0x4,0x0,233⟩,
  ⟨[13,13,13,12],0x4,0x80000000,234⟩,
  ⟨[13,13,13,13],0x4,0x80000000,235⟩,
  ⟨[14,10,10,9],0x6,0x0,197⟩,
  ⟨[14,10,10,10],0x5,0x0,198⟩,
  ⟨[14,11,10,9],0x5,0x0,199⟩,
  ⟨[14,11,10,10],0x5,0x0,200⟩,
  ⟨[14,11,11,8],0x5,0x0,201⟩,
  ⟨[14,11,11,9],0x5,0x0,202⟩,
  ⟨[14,11,11,10],0x5,0x0,203⟩,
  ⟨[14,11,11,11],0x5,0x0,204⟩]
def gateData41 : Array RowGate := #[
  ⟨[14,12,10,9],0x5,0x0,205⟩,
  ⟨[14,12,10,10],0x5,0x0,206⟩,
  ⟨[14,12,11,8],0x5,0x0,207⟩,
  ⟨[14,12,11,9],0x5,0x0,208⟩,
  ⟨[14,12,11,10],0x5,0x20000000000,209⟩,
  ⟨[14,12,11,11],0x4,0x0,210⟩,
  ⟨[14,12,12,7],0x5,0x0,211⟩,
  ⟨[14,12,12,8],0x5,0x0,212⟩,
  ⟨[14,12,12,9],0x5,0x0,213⟩,
  ⟨[14,12,12,10],0x4,0x0,214⟩,
  ⟨[14,12,12,11],0x4,0x0,215⟩,
  ⟨[14,12,12,12],0x4,0x80000000,216⟩,
  ⟨[14,13,10,9],0x5,0x0,217⟩,
  ⟨[14,13,10,10],0x5,0x0,218⟩,
  ⟨[14,13,11,8],0x5,0x0,219⟩,
  ⟨[14,13,11,9],0x5,0x0,220⟩]
def gateData42 : Array RowGate := #[
  ⟨[14,13,11,10],0x4,0x0,221⟩,
  ⟨[14,13,11,11],0x4,0x0,222⟩,
  ⟨[14,13,12,7],0x5,0x0,223⟩,
  ⟨[14,13,12,8],0x5,0x0,224⟩,
  ⟨[14,13,12,9],0x4,0x0,225⟩,
  ⟨[14,13,12,10],0x4,0x0,226⟩,
  ⟨[14,13,12,11],0x4,0x0,227⟩,
  ⟨[14,13,12,12],0x4,0x80000000,228⟩,
  ⟨[14,13,13,7],0x5,0x0,229⟩,
  ⟨[14,13,13,8],0x4,0x0,230⟩,
  ⟨[14,13,13,9],0x4,0x0,231⟩,
  ⟨[14,13,13,10],0x4,0x80000000,232⟩,
  ⟨[14,13,13,11],0x4,0x80000000,233⟩,
  ⟨[14,13,13,12],0x4,0x80200000,234⟩,
  ⟨[14,13,13,13],0x3,0x0,235⟩,
  ⟨[14,14,10,9],0x5,0x0,236⟩]
def gateData43 : Array RowGate := #[
  ⟨[14,14,10,10],0x4,0x0,237⟩,
  ⟨[14,14,11,8],0x5,0x0,238⟩,
  ⟨[14,14,11,9],0x4,0x0,239⟩,
  ⟨[14,14,11,10],0x4,0x0,240⟩,
  ⟨[14,14,11,11],0x4,0x0,241⟩,
  ⟨[14,14,12,7],0x5,0x0,242⟩,
  ⟨[14,14,12,8],0x4,0x0,243⟩,
  ⟨[14,14,12,9],0x4,0x0,244⟩,
  ⟨[14,14,12,10],0x4,0x0,245⟩,
  ⟨[14,14,12,11],0x4,0x80000000,246⟩,
  ⟨[14,14,12,12],0x4,0x80000000,247⟩,
  ⟨[14,14,13,7],0x4,0x0,248⟩,
  ⟨[14,14,13,8],0x4,0x0,249⟩,
  ⟨[14,14,13,9],0x4,0x0,250⟩,
  ⟨[14,14,13,10],0x4,0x80000000,251⟩,
  ⟨[14,14,13,11],0x4,0x80000000,252⟩]
def gateData44 : Array RowGate := #[
  ⟨[14,14,13,12],0x3,0x0,253⟩,
  ⟨[14,14,13,13],0x3,0x200000,254⟩,
  ⟨[14,14,14,6],0x4,0x0,255⟩,
  ⟨[14,14,14,7],0x4,0x0,256⟩,
  ⟨[14,14,14,8],0x4,0x0,257⟩,
  ⟨[14,14,14,9],0x4,0x80000000,258⟩,
  ⟨[14,14,14,10],0x4,0x0,259⟩,
  ⟨[14,14,14,11],0x3,0x0,260⟩,
  ⟨[14,14,14,12],0x3,0x0,261⟩,
  ⟨[14,14,14,13],0x3,0x0,262⟩,
  ⟨[14,14,14,14],0x3,0x200000,263⟩,
  ⟨[15,10,10,9],0x5,0x0,197⟩,
  ⟨[15,10,10,10],0x5,0x0,198⟩,
  ⟨[15,11,10,9],0x5,0x0,199⟩,
  ⟨[15,11,10,10],0x5,0x0,200⟩,
  ⟨[15,11,11,8],0x5,0x0,201⟩]
def gateData45 : Array RowGate := #[
  ⟨[15,11,11,9],0x5,0x0,202⟩,
  ⟨[15,11,11,10],0x5,0x0,203⟩,
  ⟨[15,11,11,11],0x4,0x0,204⟩,
  ⟨[15,12,10,9],0x5,0x0,205⟩,
  ⟨[15,12,10,10],0x5,0x0,206⟩,
  ⟨[15,12,11,8],0x5,0x0,207⟩,
  ⟨[15,12,11,9],0x5,0x0,208⟩,
  ⟨[15,12,11,10],0x4,0x0,209⟩,
  ⟨[15,12,11,11],0x4,0x0,210⟩,
  ⟨[15,12,12,7],0x5,0x0,211⟩,
  ⟨[15,12,12,8],0x5,0x0,212⟩,
  ⟨[15,12,12,9],0x4,0x0,213⟩,
  ⟨[15,12,12,10],0x4,0x0,214⟩,
  ⟨[15,12,12,11],0x4,0x0,215⟩,
  ⟨[15,12,12,12],0x4,0x80000000,216⟩,
  ⟨[15,13,10,9],0x5,0x0,217⟩]
def gateData46 : Array RowGate := #[
  ⟨[15,13,10,10],0x4,0x0,218⟩,
  ⟨[15,13,11,8],0x5,0x0,219⟩,
  ⟨[15,13,11,9],0x4,0x0,220⟩,
  ⟨[15,13,11,10],0x4,0x0,221⟩,
  ⟨[15,13,11,11],0x4,0x0,222⟩,
  ⟨[15,13,12,7],0x5,0x0,223⟩,
  ⟨[15,13,12,8],0x4,0x0,224⟩,
  ⟨[15,13,12,9],0x4,0x0,225⟩,
  ⟨[15,13,12,10],0x4,0x0,226⟩,
  ⟨[15,13,12,11],0x4,0x0,227⟩,
  ⟨[15,13,12,12],0x4,0x80000000,228⟩,
  ⟨[15,13,13,7],0x4,0x0,229⟩,
  ⟨[15,13,13,8],0x4,0x0,230⟩,
  ⟨[15,13,13,9],0x4,0x0,231⟩,
  ⟨[15,13,13,10],0x4,0x80000000,232⟩,
  ⟨[15,13,13,11],0x4,0x80000000,233⟩]
def gateData47 : Array RowGate := #[
  ⟨[15,13,13,12],0x3,0x200000,234⟩,
  ⟨[15,13,13,13],0x3,0x200000,235⟩,
  ⟨[15,14,10,9],0x4,0x0,236⟩,
  ⟨[15,14,10,10],0x4,0x0,237⟩,
  ⟨[15,14,11,8],0x4,0x0,238⟩,
  ⟨[15,14,11,9],0x4,0x0,239⟩,
  ⟨[15,14,11,10],0x4,0x0,240⟩,
  ⟨[15,14,11,11],0x4,0x0,241⟩,
  ⟨[15,14,12,7],0x4,0x0,242⟩,
  ⟨[15,14,12,8],0x4,0x0,243⟩,
  ⟨[15,14,12,9],0x4,0x0,244⟩,
  ⟨[15,14,12,10],0x4,0x0,245⟩,
  ⟨[15,14,12,11],0x4,0x80000000,246⟩,
  ⟨[15,14,12,12],0x3,0x0,247⟩,
  ⟨[15,14,13,7],0x4,0x0,248⟩,
  ⟨[15,14,13,8],0x4,0x0,249⟩]
def gateData48 : Array RowGate := #[
  ⟨[15,14,13,9],0x4,0x0,250⟩,
  ⟨[15,14,13,10],0x4,0x80000000,251⟩,
  ⟨[15,14,13,11],0x3,0x0,252⟩,
  ⟨[15,14,13,12],0x3,0x200000,253⟩,
  ⟨[15,14,14,6],0x4,0x0,255⟩,
  ⟨[15,14,14,7],0x4,0x0,256⟩,
  ⟨[15,14,14,8],0x4,0x0,257⟩,
  ⟨[15,14,14,9],0x4,0x80000000,258⟩,
  ⟨[15,14,14,10],0x3,0x0,259⟩,
  ⟨[15,14,14,11],0x3,0x0,260⟩,
  ⟨[15,15,10,9],0x4,0x0,264⟩,
  ⟨[15,15,10,10],0x4,0x0,265⟩,
  ⟨[15,15,11,8],0x4,0x0,266⟩,
  ⟨[15,15,11,9],0x4,0x0,267⟩,
  ⟨[15,15,11,10],0x4,0x0,268⟩,
  ⟨[15,15,11,11],0x4,0x80000000,269⟩]
def gateData49 : Array RowGate := #[
  ⟨[15,15,12,7],0x4,0x0,270⟩,
  ⟨[15,15,12,8],0x4,0x0,271⟩,
  ⟨[15,15,12,9],0x4,0x0,272⟩,
  ⟨[15,15,12,10],0x4,0x80000000,273⟩,
  ⟨[15,15,12,11],0x3,0x0,274⟩,
  ⟨[15,15,12,12],0x3,0x200000,275⟩,
  ⟨[15,15,13,7],0x4,0x0,276⟩,
  ⟨[15,15,13,8],0x4,0x0,277⟩,
  ⟨[15,15,13,9],0x4,0x80000000,278⟩,
  ⟨[15,15,13,10],0x3,0x0,279⟩,
  ⟨[15,15,13,11],0x3,0x0,280⟩,
  ⟨[15,15,14,6],0x4,0x0,283⟩,
  ⟨[15,15,14,7],0x4,0x0,284⟩,
  ⟨[15,15,14,8],0x4,0x80000000,285⟩,
  ⟨[15,15,14,9],0x3,0x0,286⟩,
  ⟨[15,15,14,10],0x3,0x0,287⟩]
def gateData50 : Array RowGate := #[
  ⟨[15,15,15,6],0x4,0x0,292⟩,
  ⟨[15,15,15,7],0x4,0x0,293⟩,
  ⟨[15,15,15,8],0x3,0x0,294⟩,
  ⟨[15,15,15,9],0x3,0x0,295⟩,
  ⟨[16,10,10,9],0x5,0x0,197⟩,
  ⟨[16,10,10,10],0x5,0x0,198⟩,
  ⟨[16,11,10,9],0x5,0x0,199⟩,
  ⟨[16,11,10,10],0x5,0x0,200⟩,
  ⟨[16,11,11,8],0x5,0x0,201⟩,
  ⟨[16,11,11,9],0x5,0x0,202⟩,
  ⟨[16,11,11,10],0x4,0x0,203⟩,
  ⟨[16,11,11,11],0x4,0x0,204⟩,
  ⟨[16,12,10,9],0x5,0x0,205⟩,
  ⟨[16,12,10,10],0x4,0x0,206⟩,
  ⟨[16,12,11,8],0x5,0x0,207⟩,
  ⟨[16,12,11,9],0x4,0x0,208⟩]
def gateData51 : Array RowGate := #[
  ⟨[16,12,11,10],0x4,0x0,209⟩,
  ⟨[16,12,11,11],0x4,0x0,210⟩,
  ⟨[16,12,12,7],0x5,0x0,211⟩,
  ⟨[16,12,12,8],0x4,0x0,212⟩,
  ⟨[16,12,12,9],0x4,0x0,213⟩,
  ⟨[16,12,12,10],0x4,0x0,214⟩,
  ⟨[16,12,12,11],0x4,0x0,215⟩,
  ⟨[16,12,12,12],0x4,0x80000000,216⟩,
  ⟨[16,13,10,9],0x4,0x0,217⟩,
  ⟨[16,13,10,10],0x4,0x0,218⟩,
  ⟨[16,13,11,8],0x4,0x0,219⟩,
  ⟨[16,13,11,9],0x4,0x0,220⟩,
  ⟨[16,13,11,10],0x4,0x0,221⟩,
  ⟨[16,13,11,11],0x4,0x0,222⟩,
  ⟨[16,13,12,7],0x4,0x0,223⟩,
  ⟨[16,13,12,8],0x4,0x0,224⟩]
def gateData52 : Array RowGate := #[
  ⟨[16,13,12,9],0x4,0x0,225⟩,
  ⟨[16,13,12,10],0x4,0x0,226⟩,
  ⟨[16,13,12,11],0x4,0x0,227⟩,
  ⟨[16,13,13,7],0x4,0x0,229⟩,
  ⟨[16,13,13,8],0x4,0x0,230⟩,
  ⟨[16,13,13,9],0x4,0x0,231⟩,
  ⟨[16,13,13,10],0x4,0x80000000,232⟩,
  ⟨[16,14,10,9],0x4,0x0,236⟩,
  ⟨[16,14,10,10],0x4,0x0,237⟩,
  ⟨[16,14,11,8],0x4,0x0,238⟩,
  ⟨[16,14,11,9],0x4,0x0,239⟩,
  ⟨[16,14,11,10],0x4,0x0,240⟩,
  ⟨[16,14,11,11],0x4,0x0,241⟩,
  ⟨[16,14,12,7],0x4,0x0,242⟩,
  ⟨[16,14,12,8],0x4,0x0,243⟩,
  ⟨[16,14,12,9],0x4,0x0,244⟩]
def gateData53 : Array RowGate := #[
  ⟨[16,14,12,10],0x4,0x0,245⟩,
  ⟨[16,14,13,7],0x4,0x0,248⟩,
  ⟨[16,14,13,8],0x4,0x0,249⟩,
  ⟨[16,14,13,9],0x4,0x0,250⟩,
  ⟨[16,14,14,6],0x4,0x0,255⟩,
  ⟨[16,14,14,7],0x4,0x0,256⟩,
  ⟨[16,14,14,8],0x4,0x0,257⟩,
  ⟨[16,15,10,9],0x4,0x0,264⟩,
  ⟨[16,15,10,10],0x4,0x0,265⟩,
  ⟨[16,15,11,8],0x4,0x0,266⟩,
  ⟨[16,15,11,9],0x4,0x0,267⟩,
  ⟨[16,15,11,10],0x4,0x0,268⟩,
  ⟨[16,15,12,7],0x4,0x0,270⟩,
  ⟨[16,15,12,8],0x4,0x0,271⟩,
  ⟨[16,15,12,9],0x4,0x0,272⟩,
  ⟨[16,15,13,7],0x4,0x0,276⟩]
def gateData54 : Array RowGate := #[
  ⟨[16,15,13,8],0x4,0x0,277⟩,
  ⟨[16,15,14,6],0x4,0x0,283⟩,
  ⟨[16,15,14,7],0x4,0x0,284⟩,
  ⟨[16,15,15,6],0x4,0x0,292⟩,
  ⟨[16,16,10,9],0x4,0x0,302⟩,
  ⟨[16,16,10,10],0x4,0x0,303⟩,
  ⟨[16,16,11,8],0x4,0x0,304⟩,
  ⟨[16,16,11,9],0x4,0x0,305⟩,
  ⟨[16,16,12,7],0x4,0x0,308⟩,
  ⟨[16,16,12,8],0x4,0x0,309⟩,
  ⟨[16,16,13,7],0x4,0x0,314⟩,
  ⟨[16,16,14,6],0x4,0x0,321⟩,
  ⟨[17,10,10,9],0x5,0x0,197⟩,
  ⟨[17,10,10,10],0x5,0x0,198⟩,
  ⟨[17,11,10,9],0x5,0x0,199⟩,
  ⟨[17,11,10,10],0x4,0x0,200⟩]
def gateData55 : Array RowGate := #[
  ⟨[17,11,11,8],0x5,0x0,201⟩,
  ⟨[17,11,11,9],0x4,0x0,202⟩,
  ⟨[17,11,11,10],0x4,0x0,203⟩,
  ⟨[17,11,11,11],0x4,0x0,204⟩,
  ⟨[17,12,10,9],0x4,0x0,205⟩,
  ⟨[17,12,10,10],0x4,0x0,206⟩,
  ⟨[17,12,11,8],0x4,0x0,207⟩,
  ⟨[17,12,11,9],0x4,0x0,208⟩,
  ⟨[17,12,11,10],0x4,0x0,209⟩,
  ⟨[17,12,12,7],0x4,0x0,211⟩,
  ⟨[17,12,12,8],0x4,0x0,212⟩,
  ⟨[17,12,12,9],0x4,0x0,213⟩,
  ⟨[17,13,10,9],0x4,0x0,217⟩,
  ⟨[17,13,10,10],0x4,0x0,218⟩,
  ⟨[17,13,11,8],0x4,0x0,219⟩,
  ⟨[17,13,11,9],0x4,0x0,220⟩]
def gateData56 : Array RowGate := #[
  ⟨[17,13,12,7],0x4,0x0,223⟩,
  ⟨[17,13,12,8],0x4,0x0,224⟩,
  ⟨[17,13,13,7],0x4,0x0,229⟩,
  ⟨[17,14,10,9],0x4,0x0,236⟩,
  ⟨[17,14,11,8],0x4,0x0,238⟩,
  ⟨[17,14,12,7],0x4,0x0,242⟩,
  ⟨[18,10,10,9],0x5,0x0,197⟩,
  ⟨[18,10,10,10],0x4,0x0,198⟩,
  ⟨[18,11,10,9],0x4,0x0,199⟩,
  ⟨[18,11,11,8],0x4,0x0,201⟩,
  ⟨[10,10,10,10,9],0x85,0x3f0fc000000000000000000000000000000000000000000000000000000000000200240902409,579⟩,
  ⟨[10,10,10,10,10],0x84,0x550fc000000000000000000000000000000000000000000000000000000000000000240902409,580⟩,
  ⟨[11,10,10,10,9],0x84,0x3f0fc000000000000000000000000000000000000000000000000000000000000000800902409,579⟩,
  ⟨[11,10,10,10,10],0x84,0x550fc000000000000000000000000000000000000000000000000000000000000000240902409,580⟩,
  ⟨[11,11,10,10,9],0x84,0x3f0fc000000000000000000000000000000000000000000000000000000000000000240902409,581⟩,
  ⟨[11,11,10,10,10],0x4,0x240902409,582⟩]
def gateData57 : Array RowGate := #[
  ⟨[11,11,11,10,9],0x4,0x800902409,583⟩,
  ⟨[11,11,11,10,10],0x3,0x902409,584⟩,
  ⟨[11,11,11,11,8],0x4,0x240902409,585⟩,
  ⟨[11,11,11,11,9],0x3,0x902409,586⟩,
  ⟨[11,11,11,11,10],0x3,0x902409,587⟩,
  ⟨[11,11,11,11,11],0x3,0x902409,588⟩,
  ⟨[12,10,10,10,9],0x4,0x800902409,579⟩,
  ⟨[12,10,10,10,10],0x4,0x800902409,580⟩,
  ⟨[12,11,10,10,9],0x4,0x800902409,581⟩,
  ⟨[12,11,10,10,10],0x3,0x902409,582⟩,
  ⟨[12,11,11,10,9],0x3,0x902409,583⟩,
  ⟨[12,11,11,10,10],0x3,0x2002409,584⟩,
  ⟨[12,11,11,11,8],0x3,0x902409,585⟩,
  ⟨[12,11,11,11,9],0x3,0x902409,586⟩,
  ⟨[12,11,11,11,10],0x3,0x902409,587⟩,
  ⟨[12,11,11,11,11],0x3,0x902409,588⟩]
def gateData58 : Array RowGate := #[
  ⟨[12,12,10,10,9],0x3,0x902409,589⟩,
  ⟨[12,12,10,10,10],0x3,0x902409,590⟩,
  ⟨[12,12,11,10,9],0x3,0x2002409,591⟩,
  ⟨[12,12,11,10,10],0x3,0x902409,592⟩,
  ⟨[12,12,11,11,8],0x3,0x902409,593⟩,
  ⟨[12,12,11,11,9],0x3,0x902409,594⟩,
  ⟨[12,12,11,11,10],0x3,0x902409,595⟩,
  ⟨[12,12,11,11,11],0x3,0x902409,596⟩,
  ⟨[12,12,12,10,9],0x3,0x902409,597⟩,
  ⟨[12,12,12,10,10],0x3,0x902409,598⟩,
  ⟨[12,12,12,11,8],0x3,0x902409,599⟩,
  ⟨[12,12,12,11,9],0x3,0x902409,600⟩,
  ⟨[12,12,12,11,10],0x3,0x902409,601⟩,
  ⟨[12,12,12,11,11],0x3,0x2002409,602⟩,
  ⟨[12,12,12,12,7],0x3,0x902409,603⟩,
  ⟨[12,12,12,12,8],0x3,0x902409,604⟩]
def gateData59 : Array RowGate := #[
  ⟨[12,12,12,12,9],0x3,0x902409,605⟩,
  ⟨[12,12,12,12,10],0x3,0x2002409,606⟩,
  ⟨[12,12,12,12,11],0x2,0x2409,607⟩,
  ⟨[12,12,12,12,12],0x2,0x8009,608⟩,
  ⟨[13,10,10,10,9],0x4,0x800902409,579⟩,
  ⟨[13,10,10,10,10],0x3,0x902409,580⟩,
  ⟨[13,11,10,10,9],0x3,0x902409,581⟩,
  ⟨[13,11,10,10,10],0x3,0x902409,582⟩,
  ⟨[13,11,11,10,9],0x3,0x902409,583⟩,
  ⟨[13,11,11,10,10],0x3,0x2002409,584⟩,
  ⟨[13,11,11,11,8],0x3,0x902409,585⟩,
  ⟨[13,11,11,11,9],0x3,0x902409,586⟩,
  ⟨[13,11,11,11,10],0x3,0x2002409,587⟩,
  ⟨[13,11,11,11,11],0x3,0x902409,588⟩,
  ⟨[13,12,10,10,9],0x3,0x902409,589⟩,
  ⟨[13,12,10,10,10],0x3,0x902409,590⟩]
def gateData60 : Array RowGate := #[
  ⟨[13,12,11,10,9],0x3,0x2002409,591⟩,
  ⟨[13,12,11,10,10],0x3,0x2002409,592⟩,
  ⟨[13,12,11,11,8],0x3,0x902409,593⟩,
  ⟨[13,12,11,11,9],0x3,0x902409,594⟩,
  ⟨[13,12,11,11,10],0x3,0x902409,595⟩,
  ⟨[13,12,11,11,11],0x3,0x902409,596⟩,
  ⟨[13,12,12,10,9],0x3,0x2002409,597⟩,
  ⟨[13,12,12,10,10],0x3,0x902409,598⟩,
  ⟨[13,12,12,11,8],0x3,0x902409,599⟩,
  ⟨[13,12,12,11,9],0x3,0x902409,600⟩,
  ⟨[13,12,12,11,10],0x3,0x902409,601⟩,
  ⟨[13,12,12,12,7],0x3,0x902409,603⟩,
  ⟨[13,12,12,12,8],0x3,0x902409,604⟩,
  ⟨[13,12,12,12,9],0x3,0x902409,605⟩,
  ⟨[13,13,10,10,9],0x3,0x902409,609⟩,
  ⟨[13,13,10,10,10],0x3,0x2002409,610⟩]
def gateData61 : Array RowGate := #[
  ⟨[13,13,11,10,9],0x3,0x2002409,611⟩,
  ⟨[13,13,11,10,10],0x3,0x2002409,612⟩,
  ⟨[13,13,11,11,8],0x3,0x902409,613⟩,
  ⟨[13,13,11,11,9],0x3,0x902409,614⟩,
  ⟨[13,13,11,11,10],0x3,0x2002409,615⟩,
  ⟨[13,13,12,10,9],0x3,0x902409,617⟩,
  ⟨[13,13,12,10,10],0x3,0x6902409,618⟩,
  ⟨[13,13,12,11,8],0x3,0x902409,619⟩,
  ⟨[13,13,12,11,9],0x3,0x902409,620⟩,
  ⟨[13,13,12,12,7],0x3,0x902409,623⟩,
  ⟨[13,13,12,12,8],0x3,0x902409,624⟩,
  ⟨[13,13,13,10,9],0x3,0x2002409,629⟩,
  ⟨[13,13,13,11,8],0x3,0x902409,631⟩,
  ⟨[13,13,13,12,7],0x3,0x902409,635⟩,
  ⟨[14,10,10,10,9],0x3,0x902409,579⟩,
  ⟨[14,10,10,10,10],0x3,0x902409,580⟩]
def gateData62 : Array RowGate := #[
  ⟨[14,11,10,10,9],0x3,0x902409,581⟩,
  ⟨[14,11,10,10,10],0x3,0x902409,582⟩,
  ⟨[14,11,11,10,9],0x3,0x902409,583⟩,
  ⟨[14,11,11,10,10],0x3,0x2002409,584⟩,
  ⟨[14,11,11,11,8],0x3,0x902409,585⟩,
  ⟨[14,11,11,11,9],0x3,0x902409,586⟩,
  ⟨[14,12,10,10,9],0x3,0x902409,589⟩,
  ⟨[14,12,10,10,10],0x3,0x902409,590⟩,
  ⟨[14,12,11,10,9],0x3,0x2002409,591⟩,
  ⟨[14,12,11,11,8],0x3,0x902409,593⟩,
  ⟨[14,13,10,10,9],0x3,0x902409,609⟩,
  ⟨[15,10,10,10,9],0x3,0x902409,579⟩,
  ⟨[10,10,10,10,10,9],0x2,0x2409,906⟩,
  ⟨[10,10,10,10,10,10],0x2,0x2409,907⟩,
  ⟨[11,10,10,10,10,9],0x2,0x8009,906⟩,
  ⟨[11,10,10,10,10,10],0x2,0x2409,907⟩]
def gateData63 : Array RowGate := #[
  ⟨[11,11,10,10,10,9],0x2,0x2409,908⟩,
  ⟨[11,11,10,10,10,10],0x2,0x2409,909⟩,
  ⟨[11,11,11,10,10,9],0x2,0x2409,910⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52,gateData53,gateData54,gateData55,gateData56,gateData57,gateData58,gateData59,gateData60,gateData61,gateData62,gateData63]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 1011
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [134,134,134,134,134,134,134,134,134,2,152,152,152,152,152,152,152,152,2,167,167,167,167,167,167,2,179,179,179,179,179,2,188,188,188,2,194,194,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [400,400,400,400,400,400,76,459,459,459,459,459,76,516,516,516,76,560,560,76,76,76,76,76,76,76,76,76,76,76,76,3,468,468,468,468,89,522,522,522,89,563,89,89,89,89,89,89,89,89,89,89,89,3,527,527,103,565,103,103,103,103,103,103,103,103,103,103,103,3,118,118,118,118,118,118,118,118,118,118,3,135,135,135,135,135,135,135,135,135,3,153,153,153,153,153,153,153,3,168,168,168,168,168,168,3,180,180,180,180,3,189,189,189,3,195,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [706,706,706,706,706,255,772,772,772,255,852,852,255,255,255,255,255,255,255,255,255,255,46,795,795,795,283,865,283,283,283,283,283,283,283,283,283,46,875,321,321,321,321,321,321,321,321,321,46,370,370,370,370,370,370,370,46,431,431,431,431,431,431,46,495,495,495,495,46,548,548,548,46,576,46,46,46,46,46,46,46,46,46,46,46,46,4,800,800,292,867,292,292,292,292,292,292,292,292,292,55,330,330,330,330,330,330,330,330,55,379,379,379,379,379,379,379,55,440,440,440,440,440,55,503,503,503,503,55,553,553,55,578,55,55,55,55,55,55,55,55,55,55,55,4,340,340,340,340,340,340,340,340,65,389,389,389,389,389,389,65,450,450,450,450,450,65,510,510,510,65,557,557,65,65,65,65,65,65,65,65,65,65,65,65,4,401,401,401,401,401,401,77,460,460,460,460,77,517,517,517,77,561,77,77,77,77,77,77,77,77,77,77,77,4,469,469,469,469,90,523,523,90,564,90,90,90,90,90,90,90,90,90,90,90,4,528,528,104,104,104,104,104,104,104,104,104,104,104,4,119,119,119,119,119,119,119,119,119,119,4,136,136,136,136,136,136,136,136,4,154,154,154,154,154,154,154,4,169,169,169,169,169,4,181,181,181,181,4,190,190,4,196,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [942,942,942,603,971,971,603,603,603,603,603,603,603,603,211,985,623,623,623,623,623,623,623,623,211,662,662,662,662,662,662,211,729,729,729,729,729,211,818,818,818,211,889,889,211,211,211,211,211,211,211,211,211,211,33,989,635,635,635,635,635,635,635,223,674,674,674,674,674,674,223,741,741,741,741,223,830,830,830,223,896,223,223,223,223,223,223,223,223,223,223,33,693,693,693,693,693,242,760,760,760,760,242,845,845,242,901,242,242,242,242,242,242,242,242,242,33,784,784,784,270,860,860,270,270,270,270,270,270,270,270,270,270,33,872,308,308,308,308,308,308,308,308,308,33,357,357,357,357,357,357,357,357,33,418,418,418,418,418,418,33,482,482,482,482,482,33,537,537,537,33,571,571,33,33,33,33,33,33,33,33,33,33,33,33,5,641,641,641,641,641,641,641,229,680,680,680,680,680,229,747,747,747,747,229,835,835,229,898,229,229,229,229,229,229,229,229,229,39,699,699,699,699,699,248,766,766,766,248,849,849,248,248,248,248,248,248,248,248,248,248,39,790,790,790,276,863,276,276,276,276,276,276,276,276,276,39,874,314,314,314,314,314,314,314,314,314,39,363,363,363,363,363,363,363,39,424,424,424,424,424,424,39,488,488,488,488,39,543,543,543,39,574,39,39,39,39,39,39,39,39,39,39,39,39,5,707,707,707,707,256,773,773,773,256,853,256,256,256,256,256,256,256,256,256,47,796,796,284,866,284,284,284,284,284,284,284,284,284,47,322,322,322,322,322,322,322,322,47,371,371,371,371,371,371,371,47,432,432,432,432,432,47,496,496,496,496,47,549,549,47,577,47,47,47,47,47,47,47,47,47,47,47,5,801,801,293,293,293,293,293,293,293,293,293,56,331,331,331,331,331,331,331,331,56,380,380,380,380,380,380,56,441,441,441,441,441,56,504,504,504,56,554,554,56,56,56,56,56,56,56,56,56,56,56,56,5,341,341,341,341,341,341,341,66,390,390,390,390,390,390,66,451,451,451,451,66,511,511,511,66,558,66,66,66,66,66,66,66,66,66,66,66,5,402,402,402,402,402,78,461,461,461,461,78,518,518,78,562,78,78,78,78,78,78,78,78,78,78,78,5,470,470,470,91,524,524,91,91,91,91,91,91,91,91,91,91,91,5,529,105,105,105,105,105,105,105,105,105,105,105,5,120,120,120,120,120,120,120,120,120,5,137,137,137,137,137,137,137,137,5,155,155,155,155,155,155,5,170,170,170,170,170,5,182,182,182,5,191,191,5,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [914,914,914,914,914,914,585,924,924,924,924,585,954,954,954,585,996,585,585,585,585,585,585,585,585,201,932,932,932,932,593,962,962,593,1001,593,593,593,593,593,593,593,593,201,978,978,613,613,613,613,613,613,613,613,201,652,652,652,652,652,652,652,201,719,719,719,719,719,201,808,808,808,808,201,880,880,201,905,201,201,201,201,201,201,201,201,201,201,29,938,938,938,599,968,968,599,599,599,599,599,599,599,599,207,983,619,619,619,619,619,619,619,619,207,658,658,658,658,658,658,207,725,725,725,725,725,207,814,814,814,207,886,886,207,207,207,207,207,207,207,207,207,207,29,988,631,631,631,631,631,631,631,219,670,670,670,670,670,670,219,737,737,737,737,219,826,826,826,219,894,219,219,219,219,219,219,219,219,219,219,29,689,689,689,689,689,238,756,756,756,756,238,841,841,238,900,238,238,238,238,238,238,238,238,238,29,780,780,780,266,857,857,266,266,266,266,266,266,266,266,266,266,29,870,304,304,304,304,304,304,304,304,304,29,353,353,353,353,353,353,353,353,29,414,414,414,414,414,414,29,478,478,478,478,478,29,533,533,533,29,568,568,29,29,29,29,29,29,29,29,29,29,29,29,6,943,943,943,604,972,604,604,604,604,604,604,604,604,212,986,624,624,624,624,624,624,624,212,663,663,663,663,663,663,212,730,730,730,730,212,819,819,819,212,890,212,212,212,212,212,212,212,212,212,212,34,636,636,636,636,636,636,636,224,675,675,675,675,675,224,742,742,742,742,224,831,831,224,897,224,224,224,224,224,224,224,224,224,34,694,694,694,694,694,243,761,761,761,243,846,846,243,243,243,243,243,243,243,243,243,243,34,785,785,785,271,861,271,271,271,271,271,271,271,271,271,34,873,309,309,309,309,309,309,309,309,309,34,358,358,358,358,358,358,358,34,419,419,419,419,419,419,34,483,483,483,483,34,538,538,538,34,572,34,34,34,34,34,34,34,34,34,34,34,34,6,642,642,642,642,642,642,230,681,681,681,681,681,230,748,748,748,230,836,836,230,230,230,230,230,230,230,230,230,230,40,700,700,700,700,249,767,767,767,249,850,249,249,249,249,249,249,249,249,249,40,791,791,277,864,277,277,277,277,277,277,277,277,277,40,315,315,315,315,315,315,315,315,40,364,364,364,364,364,364,364,40,425,425,425,425,425,40,489,489,489,489,40,544,544,40,575,40,40,40,40,40,40,40,40,40,40,40,6,708,708,708,708,257,774,774,257,854,257,257,257,257,257,257,257,257,257,48,797,797,285,285,285,285,285,285,285,285,285,48,323,323,323,323,323,323,323,323,48,372,372,372,372,372,372,48,433,433,433,433,433,48,497,497,497,48,550,550,48,48,48,48,48,48,48,48,48,48,48,48,6,802,294,294,294,294,294,294,294,294,294,57,332,332,332,332,332,332,332,57,381,381,381,381,381,381,57,442,442,442,442,57,505,505,505,57,555,57,57,57,57,57,57,57,57,57,57,57,6,342,342,342,342,342,342,342,67,391,391,391,391,391,67,452,452,452,452,67,512,512,67,559,67,67,67,67,67,67,67,67,67,67,67,6,403,403,403,403,403,79,462,462,462,79,519,519,79,79,79,79,79,79,79,79,79,79,79,6,471,471,471,92,525,92,92,92,92,92,92,92,92,92,92,92,6,530,106,106,106,106,106,106,106,106,106,106,6,121,121,121,121,121,121,121,121,121,6,138,138,138,138,138,138,138,6,156,156,156,156,156,156,6,171,171,171,171,6,183,183,183,6,192,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [1004,1004,1004,906,1006,1006,906,906,906,906,906,906,906,579,1008,908,908,908,908,908,908,908,579,918,918,918,918,918,579,948,948,948,948,579,990,990,579,1003,579,579,579,579,579,579,579,579,197,1010,910,910,910,910,910,910,581,920,920,920,920,920,581,950,950,950,581,992,992,581,581,581,581,581,581,581,581,581,197,928,928,928,928,589,958,958,958,589,998,589,589,589,589,589,589,589,589,197,974,974,609,1002,609,609,609,609,609,609,609,609,197,648,648,648,648,648,648,648,197,715,715,715,715,715,715,197,804,804,804,804,197,876,876,876,197,902,197,197,197,197,197,197,197,197,197,197,27,912,912,912,912,912,912,583,922,922,922,922,583,952,952,952,583,994,583,583,583,583,583,583,583,583,199,930,930,930,930,591,960,960,591,1000,591,591,591,591,591,591,591,591,199,976,976,611,611,611,611,611,611,611,611,199,650,650,650,650,650,650,650,199,717,717,717,717,717,199,806,806,806,806,199,878,878,199,904,199,199,199,199,199,199,199,199,199,199,27,936,936,936,597,966,966,597,597,597,597,597,597,597,597,205,981,617,617,617,617,617,617,617,617,205,656,656,656,656,656,656,205,723,723,723,723,723,205,812,812,812,205,884,884,205,205,205,205,205,205,205,205,205,205,27,987,629,629,629,629,629,629,629,217,668,668,668,668,668,668,217,735,735,735,735,217,824,824,824,217,892,217,217,217,217,217,217,217,217,217,217,27,687,687,687,687,687,236,754,754,754,754,236,839,839,236,899,236,236,236,236,236,236,236,236,236,27,778,778,778,264,855,855,264,264,264,264,264,264,264,264,264,264,27,868,302,302,302,302,302,302,302,302,302,27,351,351,351,351,351,351,351,351,27,412,412,412,412,412,412,27,476,476,476,476,476,27,531,531,531,27,566,566,27,27,27,27,27,27,27,27,27,27,27,27,7,915,915,915,915,915,586,925,925,925,925,586,955,955,586,997,586,586,586,586,586,586,586,586,202,933,933,933,594,963,963,594,594,594,594,594,594,594,594,202,979,614,614,614,614,614,614,614,614,202,653,653,653,653,653,653,202,720,720,720,720,720,202,809,809,809,202,881,881,202,202,202,202,202,202,202,202,202,202,30,939,939,939,600,969,600,600,600,600,600,600,600,600,208,984,620,620,620,620,620,620,620,208,659,659,659,659,659,659,208,726,726,726,726,208,815,815,815,208,887,208,208,208,208,208,208,208,208,208,208,30,632,632,632,632,632,632,632,220,671,671,671,671,671,220,738,738,738,738,220,827,827,220,895,220,220,220,220,220,220,220,220,220,30,690,690,690,690,690,239,757,757,757,239,842,842,239,239,239,239,239,239,239,239,239,239,30,781,781,781,267,858,267,267,267,267,267,267,267,267,267,30,871,305,305,305,305,305,305,305,305,305,30,354,354,354,354,354,354,354,30,415,415,415,415,415,415,30,479,479,479,479,30,534,534,534,30,569,30,30,30,30,30,30,30,30,30,30,30,30,7,944,944,605,973,605,605,605,605,605,605,605,213,625,625,625,625,625,625,625,213,664,664,664,664,664,213,731,731,731,731,213,820,820,213,891,213,213,213,213,213,213,213,213,213,35,637,637,637,637,637,637,225,676,676,676,676,676,225,743,743,743,225,832,832,225,225,225,225,225,225,225,225,225,225,35,695,695,695,695,244,762,762,762,244,847,244,244,244,244,244,244,244,244,244,35,786,786,272,862,272,272,272,272,272,272,272,272,272,35,310,310,310,310,310,310,310,310,35,359,359,359,359,359,359,359,35,420,420,420,420,420,35,484,484,484,484,35,539,539,35,573,35,35,35,35,35,35,35,35,35,35,35,7,643,643,643,643,643,643,231,682,682,682,682,231,749,749,749,231,837,231,231,231,231,231,231,231,231,231,41,701,701,701,701,250,768,768,250,851,250,250,250,250,250,250,250,250,250,41,792,792,278,278,278,278,278,278,278,278,278,41,316,316,316,316,316,316,316,316,41,365,365,365,365,365,365,41,426,426,426,426,426,41,490,490,490,41,545,545,41,41,41,41,41,41,41,41,41,41,41,41,7,709,709,709,258,775,775,258,258,258,258,258,258,258,258,258,49,798,286,286,286,286,286,286,286,286,286,49,324,324,324,324,324,324,324,49,373,373,373,373,373,373,49,434,434,434,434,49,498,498,498,49,551,49,49,49,49,49,49,49,49,49,49,49,7,803,295,295,295,295,295,295,295,295,58,333,333,333,333,333,333,333,58,382,382,382,382,382,58,443,443,443,443,58,506,506,58,556,58,58,58,58,58,58,58,58,58,58,58,7,343,343,343,343,343,343,68,392,392,392,392,392,68,453,453,453,68,513,513,68,68,68,68,68,68,68,68,68,68,68,7,404,404,404,404,80,463,463,463,80,520,80,80,80,80,80,80,80,80,80,80,80,7,472,472,93,526,93,93,93,93,93,93,93,93,93,93,7,107,107,107,107,107,107,107,107,107,107,7,122,122,122,122,122,122,122,122,7,139,139,139,139,139,139,139,7,157,157,157,157,157,7,172,172,172,172,7,184,184,7,193,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [1005,1005,1005,907,1007,907,907,907,907,907,907,907,580,1009,909,909,909,909,909,909,580,919,919,919,919,919,580,949,949,949,580,991,991,580,580,580,580,580,580,580,580,580,198,911,911,911,911,911,911,582,921,921,921,921,582,951,951,951,582,993,582,582,582,582,582,582,582,582,198,929,929,929,929,590,959,959,590,999,590,590,590,590,590,590,590,590,198,975,975,610,610,610,610,610,610,610,610,198,649,649,649,649,649,649,649,198,716,716,716,716,716,198,805,805,805,805,198,877,877,198,903,198,198,198,198,198,198,198,198,198,198,28,913,913,913,913,913,584,923,923,923,923,584,953,953,584,995,584,584,584,584,584,584,584,584,200,931,931,931,592,961,961,592,592,592,592,592,592,592,592,200,977,612,612,612,612,612,612,612,612,200,651,651,651,651,651,651,200,718,718,718,718,718,200,807,807,807,200,879,879,200,200,200,200,200,200,200,200,200,200,28,937,937,937,598,967,598,598,598,598,598,598,598,598,206,982,618,618,618,618,618,618,618,206,657,657,657,657,657,657,206,724,724,724,724,206,813,813,813,206,885,206,206,206,206,206,206,206,206,206,206,28,630,630,630,630,630,630,630,218,669,669,669,669,669,218,736,736,736,736,218,825,825,218,893,218,218,218,218,218,218,218,218,218,28,688,688,688,688,688,237,755,755,755,237,840,840,237,237,237,237,237,237,237,237,237,237,28,779,779,779,265,856,265,265,265,265,265,265,265,265,265,28,869,303,303,303,303,303,303,303,303,303,28,352,352,352,352,352,352,352,28,413,413,413,413,413,413,28,477,477,477,477,28,532,532,532,28,567,28,28,28,28,28,28,28,28,28,28,28,28,8,916,916,916,916,916,587,926,926,926,587,956,956,587,587,587,587,587,587,587,587,203,934,934,934,595,964,595,595,595,595,595,595,595,595,203,980,615,615,615,615,615,615,615,203,654,654,654,654,654,654,203,721,721,721,721,203,810,810,810,203,882,203,203,203,203,203,203,203,203,203,203,31,940,940,601,970,601,601,601,601,601,601,601,209,621,621,621,621,621,621,621,209,660,660,660,660,660,209,727,727,727,727,209,816,816,209,888,209,209,209,209,209,209,209,209,209,31,633,633,633,633,633,633,221,672,672,672,672,672,221,739,739,739,221,828,828,221,221,221,221,221,221,221,221,221,221,31,691,691,691,691,240,758,758,758,240,843,240,240,240,240,240,240,240,240,240,31,782,782,268,859,268,268,268,268,268,268,268,268,268,31,306,306,306,306,306,306,306,306,31,355,355,355,355,355,355,355,31,416,416,416,416,416,31,480,480,480,480,31,535,535,31,570,31,31,31,31,31,31,31,31,31,31,31,8,945,945,606,606,606,606,606,606,606,606,214,626,626,626,626,626,626,214,665,665,665,665,665,214,732,732,732,214,821,821,214,214,214,214,214,214,214,214,214,214,36,638,638,638,638,638,638,226,677,677,677,677,226,744,744,744,226,833,226,226,226,226,226,226,226,226,226,36,696,696,696,696,245,763,763,245,848,245,245,245,245,245,245,245,245,245,36,787,787,273,273,273,273,273,273,273,273,273,36,311,311,311,311,311,311,311,311,36,360,360,360,360,360,360,36,421,421,421,421,421,36,485,485,485,36,540,540,36,36,36,36,36,36,36,36,36,36,36,36,8,644,644,644,644,644,232,683,683,683,683,232,750,750,232,838,232,232,232,232,232,232,232,232,232,42,702,702,702,251,769,769,251,251,251,251,251,251,251,251,251,42,793,279,279,279,279,279,279,279,279,279,42,317,317,317,317,317,317,317,42,366,366,366,366,366,366,42,427,427,427,427,42,491,491,491,42,546,42,42,42,42,42,42,42,42,42,42,42,8,710,710,710,259,776,259,259,259,259,259,259,259,259,259,50,799,287,287,287,287,287,287,287,287,50,325,325,325,325,325,325,325,50,374,374,374,374,374,50,435,435,435,435,50,499,499,50,552,50,50,50,50,50,50,50,50,50,50,50,8,296,296,296,296,296,296,296,296,59,334,334,334,334,334,334,59,383,383,383,383,383,59,444,444,444,59,507,507,59,59,59,59,59,59,59,59,59,59,59,8,344,344,344,344,344,344,69,393,393,393,393,69,454,454,454,69,514,69,69,69,69,69,69,69,69,69,69,69,8,405,405,405,405,81,464,464,81,521,81,81,81,81,81,81,81,81,81,81,8,473,473,94,94,94,94,94,94,94,94,94,94,94,8,108,108,108,108,108,108,108,108,108,8,123,123,123,123,123,123,123,123,8,140,140,140,140,140,140,8,158,158,158,158,158,8,173,173,173,8,185,185,8,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [917,917,917,917,588,927,927,927,588,957,588,588,588,588,588,588,588,588,204,935,935,596,965,596,596,596,596,596,596,596,204,616,616,616,616,616,616,616,204,655,655,655,655,655,204,722,722,722,722,204,811,811,204,883,204,204,204,204,204,204,204,204,204,32,941,941,602,602,602,602,602,602,602,602,210,622,622,622,622,622,622,210,661,661,661,661,661,210,728,728,728,210,817,817,210,210,210,210,210,210,210,210,210,210,32,634,634,634,634,634,634,222,673,673,673,673,222,740,740,740,222,829,222,222,222,222,222,222,222,222,222,32,692,692,692,692,241,759,759,241,844,241,241,241,241,241,241,241,241,241,32,783,783,269,269,269,269,269,269,269,269,269,32,307,307,307,307,307,307,307,307,32,356,356,356,356,356,356,32,417,417,417,417,417,32,481,481,481,32,536,536,32,32,32,32,32,32,32,32,32,32,32,32,9,946,607,607,607,607,607,607,607,215,627,627,627,627,627,627,215,666,666,666,666,215,733,733,733,215,822,215,215,215,215,215,215,215,215,215,37,639,639,639,639,639,227,678,678,678,678,227,745,745,227,834,227,227,227,227,227,227,227,227,227,37,697,697,697,246,764,764,246,246,246,246,246,246,246,246,246,37,788,274,274,274,274,274,274,274,274,274,37,312,312,312,312,312,312,312,37,361,361,361,361,361,361,37,422,422,422,422,37,486,486,486,37,541,37,37,37,37,37,37,37,37,37,37,37,9,645,645,645,645,645,233,684,684,684,233,751,751,233,233,233,233,233,233,233,233,233,43,703,703,703,252,770,252,252,252,252,252,252,252,252,252,43,794,280,280,280,280,280,280,280,280,43,318,318,318,318,318,318,318,43,367,367,367,367,367,43,428,428,428,428,43,492,492,43,547,43,43,43,43,43,43,43,43,43,43,43,9,711,711,260,777,260,260,260,260,260,260,260,260,51,288,288,288,288,288,288,288,288,51,326,326,326,326,326,326,51,375,375,375,375,375,51,436,436,436,51,500,500,51,51,51,51,51,51,51,51,51,51,51,9,297,297,297,297,297,297,297,60,335,335,335,335,335,335,60,384,384,384,384,60,445,445,445,60,508,60,60,60,60,60,60,60,60,60,60,60,9,345,345,345,345,345,70,394,394,394,394,70,455,455,70,515,70,70,70,70,70,70,70,70,70,70,9,406,406,406,82,465,465,82,82,82,82,82,82,82,82,82,82,82,9,474,95,95,95,95,95,95,95,95,95,95,9,109,109,109,109,109,109,109,109,109,9,124,124,124,124,124,124,124,9,141,141,141,141,141,141,9,159,159,159,159,9,174,174,174,9,186,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [947,608,608,608,608,608,608,608,216,628,628,628,628,628,216,667,667,667,667,216,734,734,216,823,216,216,216,216,216,216,216,216,216,38,640,640,640,640,640,228,679,679,679,228,746,746,228,228,228,228,228,228,228,228,228,38,698,698,698,247,765,247,247,247,247,247,247,247,247,247,38,789,275,275,275,275,275,275,275,275,38,313,313,313,313,313,313,313,38,362,362,362,362,362,38,423,423,423,423,38,487,487,38,542,38,38,38,38,38,38,38,38,38,38,38,10,646,646,646,646,234,685,685,685,234,752,234,234,234,234,234,234,234,234,234,44,704,704,253,771,253,253,253,253,253,253,253,253,44,281,281,281,281,281,281,281,281,44,319,319,319,319,319,319,44,368,368,368,368,368,44,429,429,429,44,493,493,44,44,44,44,44,44,44,44,44,44,44,10,712,712,261,261,261,261,261,261,261,261,261,52,289,289,289,289,289,289,289,52,327,327,327,327,327,327,52,376,376,376,376,52,437,437,437,52,501,52,52,52,52,52,52,52,52,52,52,52,10,298,298,298,298,298,298,298,61,336,336,336,336,336,61,385,385,385,385,61,446,446,61,509,61,61,61,61,61,61,61,61,61,61,10,346,346,346,346,346,71,395,395,395,71,456,456,71,71,71,71,71,71,71,71,71,71,71,10,407,407,407,83,466,83,83,83,83,83,83,83,83,83,83,10,475,96,96,96,96,96,96,96,96,96,96,10,110,110,110,110,110,110,110,110,10,125,125,125,125,125,125,125,10,142,142,142,142,142,10,160,160,160,160,10,175,175,10,187,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [647,647,647,647,235,686,686,235,753,235,235,235,235,235,235,235,235,45,705,705,254,254,254,254,254,254,254,254,254,45,282,282,282,282,282,282,282,45,320,320,320,320,320,320,45,369,369,369,369,45,430,430,430,45,494,45,45,45,45,45,45,45,45,45,45,45,11,713,262,262,262,262,262,262,262,262,53,290,290,290,290,290,290,290,53,328,328,328,328,328,53,377,377,377,377,53,438,438,53,502,53,53,53,53,53,53,53,53,53,53,11,299,299,299,299,299,299,62,337,337,337,337,337,62,386,386,386,62,447,447,62,62,62,62,62,62,62,62,62,62,62,11,347,347,347,347,72,396,396,396,72,457,72,72,72,72,72,72,72,72,72,72,11,408,408,84,467,84,84,84,84,84,84,84,84,84,84,11,97,97,97,97,97,97,97,97,97,11,111,111,111,111,111,111,111,111,11,126,126,126,126,126,126,11,143,143,143,143,143,11,161,161,161,11,176,176,11,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [714,263,263,263,263,263,263,263,263,54,291,291,291,291,291,291,54,329,329,329,329,329,54,378,378,378,54,439,439,54,54,54,54,54,54,54,54,54,54,54,12,300,300,300,300,300,300,63,338,338,338,338,63,387,387,387,63,448,63,63,63,63,63,63,63,63,63,63,12,348,348,348,348,73,397,397,73,458,73,73,73,73,73,73,73,73,73,73,12,409,409,85,85,85,85,85,85,85,85,85,85,12,98,98,98,98,98,98,98,98,98,12,112,112,112,112,112,112,112,12,127,127,127,127,127,127,12,144,144,144,144,12,162,162,162,12,177,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [301,301,301,301,301,64,339,339,339,339,64,388,388,64,449,64,64,64,64,64,64,64,64,64,64,13,349,349,349,74,398,398,74,74,74,74,74,74,74,74,74,74,13,410,86,86,86,86,86,86,86,86,86,86,13,99,99,99,99,99,99,99,99,13,113,113,113,113,113,113,113,13,128,128,128,128,128,13,145,145,145,145,13,163,163,13,178,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [350,350,350,75,399,75,75,75,75,75,75,75,75,75,75,14,411,87,87,87,87,87,87,87,87,87,14,100,100,100,100,100,100,100,100,14,114,114,114,114,114,114,14,129,129,129,129,129,14,146,146,146,14,164,164,14,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [88,88,88,88,88,88,88,88,88,15,101,101,101,101,101,101,101,15,115,115,115,115,115,115,15,130,130,130,130,15,147,147,147,15,165,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [102,102,102,102,102,102,102,16,116,116,116,116,116,16,131,131,131,131,16,148,148,16,166,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [117,117,117,117,117,17,132,132,132,17,149,149,17,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [133,133,133,18,150,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [151,19,19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,23,0]
  | 26 => [24,24,24,24,0]
  | 27 => [25,25,0]
  | 28 => [26,0]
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
  | 41 => [0]
  | 42 => [0]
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
  | 80 => []
  | 81 => []
  | 82 => []
  | 83 => []
  | 84 => [0]
  | _ => []


end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 8).all (fun j=> if 8*b+j < gateCount then gateOK gateData coeffId (8*b+j) else true)


end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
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
end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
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
end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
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
end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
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
end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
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

private theorem gateBlocks_31_47 (b : ℕ) (low : 31 ≤ b) (high : b < 47) : gateBlock b=true := by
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
  · exact gateBlock46

private theorem gateBlocks_47_63 (b : ℕ) (low : 47 ≤ b) (high : b < 63) : gateBlock b=true := by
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
  · exact gateBlock58
  · exact gateBlock59
  · exact gateBlock60
  · exact gateBlock61
  · exact gateBlock62

private theorem gateBlocks_31_63 (b : ℕ) (low : 31 ≤ b) (high : b < 63) : gateBlock b=true := by
  by_cases bound : b < 47
  · exact gateBlocks_31_47 b low bound
  · exact gateBlocks_47_63 b (by omega) high

private theorem gateBlocks_0_63 (b : ℕ) (low : 0 ≤ b) (high : b < 63) : gateBlock b=true := by
  by_cases bound : b < 31
  · exact gateBlocks_0_31 b low bound
  · exact gateBlocks_31_63 b (by omega) high

private theorem gateBlocks_63_79 (b : ℕ) (low : 63 ≤ b) (high : b < 79) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock77
  · exact gateBlock78

private theorem gateBlocks_79_95 (b : ℕ) (low : 79 ≤ b) (high : b < 95) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock93
  · exact gateBlock94

private theorem gateBlocks_63_95 (b : ℕ) (low : 63 ≤ b) (high : b < 95) : gateBlock b=true := by
  by_cases bound : b < 79
  · exact gateBlocks_63_79 b low bound
  · exact gateBlocks_79_95 b (by omega) high

private theorem gateBlocks_95_111 (b : ℕ) (low : 95 ≤ b) (high : b < 111) : gateBlock b=true := by
  interval_cases b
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
  · exact gateBlock109
  · exact gateBlock110

private theorem gateBlocks_111_127 (b : ℕ) (low : 111 ≤ b) (high : b < 127) : gateBlock b=true := by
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
  · exact gateBlock120
  · exact gateBlock121
  · exact gateBlock122
  · exact gateBlock123
  · exact gateBlock124
  · exact gateBlock125
  · exact gateBlock126

private theorem gateBlocks_95_127 (b : ℕ) (low : 95 ≤ b) (high : b < 127) : gateBlock b=true := by
  by_cases bound : b < 111
  · exact gateBlocks_95_111 b low bound
  · exact gateBlocks_111_127 b (by omega) high

private theorem gateBlocks_63_127 (b : ℕ) (low : 63 ≤ b) (high : b < 127) : gateBlock b=true := by
  by_cases bound : b < 95
  · exact gateBlocks_63_95 b low bound
  · exact gateBlocks_95_127 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 127) : gateBlock b=true := by
  by_cases bound : b < 63
  · exact gateBlocks_0_63 b low bound
  · exact gateBlocks_63_127 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 1011:=hi
  have group:=gateBlocks (i/8) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%8) (List.mem_range.mpr (by omega))
  rw [show 8*(i/8)+i%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 84 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 42 2 0 84

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 84 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 84 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=84) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 84 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 42 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
open ToroidalSide84Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 84)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=84 ∧ b*a/84 < width (gateData id).cap 0 0)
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
  (enum 41 b b (84-b)).map (b::·)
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

private theorem byFirst_12_22 (b : ℕ) (low : 12 ≤ b) (high : b < 22) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_2_22 (b : ℕ) (low : 2 ≤ b) (high : b < 22) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 12
  · exact byFirst_2_12 b low bound
  · exact byFirst_12_22 b (by omega) high

private theorem byFirst_22_32 (b : ℕ) (low : 22 ≤ b) (high : b < 32) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27
  · exact first28
  · exact first29
  · exact first30
  · exact first31

private theorem byFirst_32_43 (b : ℕ) (low : 32 ≤ b) (high : b < 43) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38
  · exact first39
  · exact first40
  · exact first41
  · exact first42

private theorem byFirst_22_43 (b : ℕ) (low : 22 ≤ b) (high : b < 43) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 32
  · exact byFirst_22_32 b low bound
  · exact byFirst_32_43 b (by omega) high

private theorem byFirst_2_43 (b : ℕ) (low : 2 ≤ b) (high : b < 43) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 22
  · exact byFirst_2_22 b low bound
  · exact byFirst_22_43 b (by omega) high

private theorem byFirst_43_53 (b : ℕ) (low : 43 ≤ b) (high : b < 53) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51
  · exact first52

private theorem byFirst_53_64 (b : ℕ) (low : 53 ≤ b) (high : b < 64) : cover (initial b) (origins b) = true := by
  interval_cases b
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
  · exact first63

private theorem byFirst_43_64 (b : ℕ) (low : 43 ≤ b) (high : b < 64) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 53
  · exact byFirst_43_53 b low bound
  · exact byFirst_53_64 b (by omega) high

private theorem byFirst_64_74 (b : ℕ) (low : 64 ≤ b) (high : b < 74) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_74_85 (b : ℕ) (low : 74 ≤ b) (high : b < 85) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_64_85 (b : ℕ) (low : 64 ≤ b) (high : b < 85) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 74
  · exact byFirst_64_74 b low bound
  · exact byFirst_74_85 b (by omega) high

private theorem byFirst_43_85 (b : ℕ) (low : 43 ≤ b) (high : b < 85) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 64
  · exact byFirst_43_64 b low bound
  · exact byFirst_64_85 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 85) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 43
  · exact byFirst_2_43 b low bound
  · exact byFirst_43_85 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [84,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 84 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=84 ∧
      b*a/84 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide84Irreducible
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
namespace ToroidalSide84Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 84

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

end ToroidalSide84Strong
end

section
namespace ToroidalSide84Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 84 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [84,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[84,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [84,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide84Strong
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
namespace ToroidalSide84Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide84Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→84 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 84 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [84,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=84)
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
  change c.sum=84 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 84 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=84)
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

end ToroidalSide84Irreducible
end

section
namespace ToroidalSide84Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide84Strong
theorem shape84 (A : K→Finset K) (mass : (∑i,(A i).card)=84)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide84Irreducible
end
end ToroidalR8Vertical84

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical84.ToroidalSide84Irreducible.shape84
