import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 82 by 82 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical82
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
namespace ToroidalSide82Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (82*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 82+15 ∧ 3*(3*t+4*q) ≤ 82+8 ∧ 3*p+2*(3*t+4*q) ≤ 82+1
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

end ToroidalSide82Strong
end

section
namespace ToroidalSide82Irreducible
open ToroidalSide82Strong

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
  let y:=82-r-2*p-3*t-4*q
  [82-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=82-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 82 ∧ (q=0 ∨ bound < 82*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 82*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 82*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((82*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(82*(e:ℤ)-a*x)+(b:ℤ)*(82*f-a*y)+(c:ℤ)*(82*g-a*p)+(d:ℤ)*(82*k-a*t)+(u:ℤ)*(82*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=82-(a+rest.sum)-2*p-3*t-4*q
  let x:=82-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 82 ∧ (q=0 ∨ bound < 82*u) := of_decide_eq_true ok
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
  have sc : 82*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((82*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 82*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 82*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [82-a,a,0,0,0]) : Wins (a::rest) [82,0,0,0,0] := by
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
  change Wins rest [82-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=82)
    (later : ∀ f : ℕ, f ≤ b*a/82 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [82,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 82-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 82*f ≤ b*a := by
    change score 4 b [82-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((82*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [82-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [82-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [82] [82,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,82,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (10*(p+28*(t+11*q))))%1024)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (10*(p+28*(t+11*q))))%1024)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide82Irreducible

end

section
namespace ToroidalSide82Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,1,2,0),(1,2,1,0),(1,1,1,10),(1,1,1,9),(1,1,1,5),(1,2,3,0),(1,1,1,11),(1,1,1,8),(1,1,1,6),(1,1,1,7),(1,1,1,12),(1,2,2,0),(1,1,1,13),(1,1,1,4),(1,1,1,14),(1,1,6,0),(1,2,1,10),(1,2,0,0),(1,2,1,11),(1,2,1,9),(1,1,7,0),(1,2,1,7),(1,1,1,15),(1,2,1,8),(1,2,1,12),(1,1,1,16),(1,2,1,6),(1,1,2,10),(1,1,2,9),(1,2,1,5),(1,2,1,13),(1,1,2,11),(1,2,2,10),(1,1,2,8),(1,3,2,0),(1,2,3,10),(1,1,1,17),(1,2,3,9),(1,1,2,7),(1,3,2,8),(1,2,2,11),(1,1,1,18),(1,1,1,19),(1,2,2,9),(1,3,2,9),(1,1,2,6),(1,1,2,12),(1,2,1,14),(1,2,1,4),(1,2,2,12),(1,3,2,10),(1,3,2,6),(1,2,6,0),(1,2,3,11),(1,2,2,8),(1,3,2,12),(1,1,2,5),(1,1,8,0),(1,2,3,12),(1,2,7,0),(1,2,1,15),(1,1,1,22),(1,3,2,13),(1,3,2,11),(1,3,2,7),(1,2,2,6),(1,2,2,13),(1,1,1,21),(1,1,1,20),(1,1,0,7),(1,1,2,13),(1,1,1,23),(1,3,2,15),(1,2,3,8),(1,2,3,6),(1,2,2,5),(1,3,2,5),(1,3,2,14),(1,2,1,16),(1,3,3,9),(1,3,3,0),(1,1,5,0),(2,3,0,0),(31,1,180,0),(164,164,492,0),(79,83,200,0),(1,2,2,14),(1,2,3,13),(1,3,2,17),(1,1,0,8),(1,2,3,5),(1,3,3,6),(1,1,4,0),(313,359,1021,0),(576,596,1738,0),(171,150,684,0),(82,123,328,0),(239,280,724,0),(48,1,260,0),(48,143,216,0),(68,123,272,0),(150,150,498,0),(72,102,293,0),(75,106,300,0),(89,128,328,0),(198,246,546,0),(182,205,534,0),(164,1,738,0),(233,151,890,0),(218,327,873,0),(75,332,370,0),(233,314,891,0),(348,264,1190,0),(371,397,1401,0),(328,328,1148,0),(328,492,1,0),(259,235,1036,0),(108,191,461,0),(538,600,1762,0),(164,1,656,0),(151,283,604,0),(138,276,466,0),(67,66,245,0),(37,66,133,0),(25,50,107,0),(266,296,813,0),(109,147,294,0),(126,198,342,0),(174,189,441,0),(91,135,315,0),(257,246,760,0),(217,289,641,0),(73,76,185,0),(199,278,473,0),(317,405,750,0),(182,228,435,0),(61,76,156,0),(164,1,574,0),(190,252,1,0),(246,328,574,0),(131,159,1,0),(410,492,820,0),(56,97,1,0),(158,225,395,0),(61,102,1,0),(103,135,206,0),(328,410,779,0),(226,300,565,0),(415,673,1510,0),(404,575,1383,0),(568,592,1,0),(197,258,735,0),(338,501,1217,0),(294,392,1108,0),(106,159,365,0),(525,622,1677,0),(140,210,459,0),(197,253,624,0),(370,596,1280,0),(464,556,1,0),(524,560,1,0),(643,859,1403,0),(97,170,302,0),(151,195,425,0),(642,747,398,0),(936,1322,954,0),(27537,34639,67,299491),(23182,33031,27202,257281),(17487,25594,21909,192961),(1236,1440,714,0),(28542,36917,67,314566),(20502,28877,25527,229141),(15343,25728,27872,179896),(51255,77318,62846,564811),(333,416,1040,0),(286,429,930,0),(57,95,190,0),(50,69,1,0),(166,316,581,0),(286,429,937,0),(158,286,538,0),(246,287,1,0),(191,291,176,0),(252,328,677,0),(1768,2448,68,17137),(13872,20808,50864,143277),(322,465,284,0),(191,252,491,0),(207,318,520,0),(11560,16184,68,113289),(16184,23120,68,162793),(3196,4624,68,31893),(3604,6936,9316,39033),(124,189,125,0),(18496,25432,68,188021),(6528,9928,16320,69973),(4624,6936,11560,49981),(1026,1728,54,13231),(176,267,164,0),(9248,12716,68,94725),(3128,4964,4080,32845),(11152,16184,17000,114241),(3240,4860,54,41581),(557,684,352,0),(795,1056,860,0),(779,1152,854,0),(803,1293,945,0),(7888,12104,68,84253),(1428,2108,3604,15233),(4692,7956,9044,50933),(15912,25500,31076,169933),(309,395,230,0),(709,908,668,0),(1296,1620,54,16633),(410,574,1435,0),(531,826,1829,0),(14283,23805,66654,140830),(6831,10212,27255,68173),(682,882,1192,0),(604,793,1592,0),(492,656,1312,0),(369,608,998,0),(276,414,805,0),(574,738,1,0),(1164,1580,2468,0),(716,1088,1708,0),(131,262,333,0),(7935,11109,69,72658),(33327,47610,104742,326509),(7452,11178,22425,74452),(554,676,728,0),(686,997,1449,0),(855,1356,1946,0),(1178,1890,2663,0),(26151,34638,69,237706),(984,1148,984,0),(410,492,656,0),(1449,1977,2505,0),(28842,35190,69,261925),(34293,46989,64446,322024),(43677,64101,91908,419797),(29118,43677,71070,287041),(9522,14283,23805,95083),(6608,10976,56,77169),(374,550,726,0),(652,806,843,0),(432,814,698,0),(427,564,672,0),(1230,1968,2050,0),(38088,47610,69,349831),(46437,67275,69966,442222),(8349,12834,17250,81628),(43125,68034,86250,421591),(18816,28224,56,218401),(11088,16632,25984,129585),(1571,1912,1358,0),(496,549,496,0),(1772,2326,1728,0),(660,1275,811,0),(7952,8624,56,89545),(11088,13552,20944,128129),(93,117,1,0),(205,246,328,0),(141,220,344,0),(175,237,494,0),(8890,10990,70,71821),(7140,10710,24780,63001),(4060,3570,15750,38641),(221,322,93,0),(326,438,713,0),(146,219,358,0),(1890,2450,70,15541),(244,348,130,0),(484,672,860,0),(174,254,399,0),(9170,11970,70,76021),(97,116,99,0),(348,410,531,0),(108,168,199,0),(387,509,725,0),(405,638,792,0),(14070,17150,70,116761),(5040,7630,11130,44941),(168,246,243,0),(81,129,140,0),(6264,9860,58,66121),(228,304,202,0),(282,443,357,0),(796,1248,963,0),(159,305,217,0),(34,70,59,0),(8540,9800,70,71401),(11774,15138,58,121801),(274,354,1,0),(656,820,820,0),(477,773,1175,0),(149,248,419,0),(273,546,659,0),(14129,20945,71,110122),(500,662,660,0),(586,829,1072,0),(676,901,1389,0),(1131,1803,2467,0),(141,262,330,0),(25205,35287,71,194470),(415,463,415,0),(265,366,370,0),(896,1120,1690,0),(11644,14058,71,87473),(20945,28897,31524,163230),(318,398,480,0),(714,948,852,0),(1458,1971,1998,0),(361,442,624,0),(30246,35287,71,225710),(26128,34151,46647,203061),(21600,32400,60,201961),(26,32,37,0),(125,224,223,0),(462,693,1054,0),(369,615,861,0),(6480,9072,72,45721),(6336,8928,72,44281),(18576,28512,42768,138241),(723,846,1327,0),(89,117,166,0),(362,511,700,0),(15552,18144,72,104041),(8640,15264,21600,67321),(8928,15624,21744,69121),(133,171,1,0),(381,457,1,0),(273,390,33,0),(342,565,408,0),(1154,2560,654,0),(674,734,1,0),(428,591,952,0),(495,655,974,0),(476,802,141,0),(1386,3427,965,0),(1005,1389,1769,0),(1115,2960,1240,0),(418,552,357,0),(563,705,791,0),(832,1246,430,0),(718,1950,528,0),(19602,32670,66,277201),(16434,25278,66,224929),(26796,55902,26796,380689),(1,2,2,15),(1,1,1,26),(1106,1538,578,0),(1107,1568,1494,0),(1523,1885,1002,0),(15209,28006,67,208036),(22177,33567,67,281401),(25862,40937,25862,326626),(53801,99562,53801,694456),(51523,121940,31356,669331),(12998,67,32696,174871),(377,481,388,0),(477,598,389,0),(1208,1825,535,0),(738,1025,492,0),(690,1822,592,0),(473,1060,345,0),(20808,30056,68,243237),(6868,9588,68,78541),(20808,25432,68,224197),(8296,12444,6120,95201),(4012,7072,4012,47601),(63580,159392,51612,756365),(1,1,1,29),(2226,3010,1601,0),(662,813,443,0),(1282,2159,889,0),(814,1724,595,0),(782,2245,1160,0),(756,3321,1107,0),(42849,57132,69,449398),(42849,52371,69,430561),(42849,47610,69,409930),(56925,76659,44022,582154),(56787,87354,56787,598300),(38295,69414,35121,411724),(105018,239292,90528,1149955),(80730,238257,67275,881752),(1437,1837,742,0),(254,278,287,0),(190,272,135,0),(287,738,369,0),(77,444,110,0),(82,1,205,0),(5040,7140,7840,48721),(7630,8470,5810,65941),(14630,20230,14630,136921),(2170,3570,2170,21001),(24850,71610,22050,254941),(5390,19810,9940,59221),(3850,18200,8050,41161),(5452,8004,58,63337),(7134,12064,5974,84217),(1808,2519,870,0),(1230,1558,820,0),(1129,3076,1742,0),(728,3501,1167,0),(761,3075,1025,0),(60421,74266,60421,495936),(59640,67663,59640,470163),(39405,57084,28613,330364),(43381,77390,43381,383472),(78384,184387,56019,700558),(21726,71142,35571,210871),(42742,142639,71568,426427),(30246,151230,50410,298343),(7200,9000,60,71281),(28800,36000,60,281161),(3540,5400,2400,36301),(10860,23520,10920,115501),(26880,75420,32520,291061),(7448,49,25382,101377),(114,456,38,2146),(318,318,158,0),(831,831,552,0),(274,277,180,0),(1121,1298,802,0),(615,656,410,0),(256,379,171,0),(225,756,234,0),(201,767,333,0),(227,760,248,0),(164,1107,369,0),(11232,14328,8640,82081),(2448,4176,2520,19441),(38664,81216,35208,312841),(2808,13104,6552,28081),(6120,18360,9720,54001),(6984,21456,10728,62641),(11592,50832,17208,100081),(1368,72,4464,13321),(12152,13268,62,102301),(9858,11718,62,83701),(7254,9982,3224,63861),(13454,17298,13454,115941),(21452,31620,16678,187861),(8122,20460,8308,76881),(936,1352,11752,15661),(2688,9702,2688,38681),(2016,42,9912,29641),(344,433,292,0),(511,1485,527,0),(17,141,47,0),(265,1562,530,0),(36135,41172,30222,228637),(46063,62926,46063,306820),(36719,64240,36719,256888),(14600,39347,20294,114319),(7811,42632,19418,69643),(1095,5621,1679,9199),(40320,54016,24000,300097),(57344,90112,49152,441217),(33280,73088,25408,267841),(15104,44672,26624,133057),(20032,94784,52480,184375),(1815,2365,55,15841),(18315,71885,67375,202492),(1702,6532,1702,19486),(1702,46,6670,19900),(1702,1702,6532,19486),(4144,15022,37,59977),(2072,37,15688,31321),(471,578,297,0),(287,738,246,0),(30,167,83,0),(35,183,70,0),(11914,13838,11914,66897),(3478,5254,3478,20721),(16798,41218,22126,114553),(1258,12210,4070,11841),(5846,27306,9102,42921),(6808,25530,8510,47657),(11470,40182,13394,80217),(4958,47286,15762,42329),(20988,25278,12870,131473),(18018,25542,13530,116689),(10956,19668,9042,73921),(22638,55770,33462,166585),(9240,50754,16962,73921),(1254,66,6006,11937),(3074,4698,1334,23201),(2958,5162,2610,22737),(4176,10904,174,32713),(464,4002,2146,4913),(3150,9650,3150,28825),(2950,9250,2950,27633),(2750,8850,2750,26441),(450,50,1450,4225),(3150,3150,9650,28825),(850,7750,3750,10401),(2950,50,9250,27633),(714,2730,2142,8089),(1974,7434,1974,22209),(714,42,4074,8081),(714,714,3990,7913),(1326,6018,34,17977),(442,34,6426,6401),(242,317,351,0),(123,265,91,0),(141,748,491,0),(310,1518,680,0),(119,561,187,0),(4,1,106,0),(39225,48600,39225,192676),(26925,106200,35400,158551),(12675,68400,22800,86101),(23775,99900,33300,152251),(5175,20475,5625,32551),(25350,74250,25350,148051),(11100,84600,25425,73501),(9525,84600,28200,75076),(96968,109888,50320,499325),(68068,99756,49912,372233),(1,2,2,7),(11288,23800,15232,69021),(41820,83980,50116,249901),(1,2,3,7),(31144,118660,47464,198017),(28764,125460,50184,197065),(28152,105332,41820,188021),(5916,68,21964,43842),(4964,51136,25568,46173),(29646,37210,28304,175071),(6527,42212,20130,50849),(14640,90036,45018,120415),(1159,61,19276,19258),(11016,14904,54,74089),(6480,34830,23220,56701),(11826,52812,35208,101683),(6102,59778,19926,53677),(3760,47,16168,32257),(3760,3760,15839,31599),(1034,7144,7144,11187),(3431,47,15181,30290),(440,1440,40,4222),(3680,12080,40,36149),(440,40,4520,4488),(1320,1320,13200,13168),(11,1,139,0),(2,59,55,0),(9956,24472,9956,48109),(2052,14592,6232,12541),(456,3876,1216,2965),(76,3040,2432,2509),(12110,14980,10360,53761),(3010,23800,11900,20791),(2590,22960,11480,20371),(14336,18944,14848,69889),(7744,34304,18304,45919),(3968,22016,14464,27649),(2688,16256,9728,19969),(448,64,4480,4453),(64,2816,2816,2113),(2320,3074,1160,12181),(2668,9454,8526,17575),(2494,9860,8236,17227),(2320,8758,7772,16357),(2146,9164,7540,16183),(638,5800,2146,4525),(1102,9802,4002,8701),(4472,6656,52,26521),(1196,52,3952,7813),(1196,2392,3952,7813),(1040,4940,4940,7801),(1924,9568,9568,15289),(884,4628,4628,7489),(2236,52,7384,14683),(1924,16744,8372,14821),(920,46,6808,6769),(920,920,6670,6631),(1564,6808,14398,12835),(1426,6992,13984,12559),(782,46,6394,6361),(32,1,236,0),(3,107,107,0),(22,256,256,0),(13552,69377,19173,55826),(12397,69762,23254,57366),(11242,65912,20097,54671),(7128,43488,21744,36361),(6408,42048,21024,35641),(2479,67,15812,15776),(2144,18559,17487,16416),(9362,55242,18414,45881),(8432,47306,15066,43091),(5073,32718,16359,27646)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x828c0000000000092cd3c000000000a30e41200000020a30e41250000024b34f45355700028c39049459868828c39049459869c,0x0,0⟩,
  ⟨[3],0x14,0x0,0⟩,
  ⟨[4],0x10620a30e412516,0xc0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x210620000000000314724b00000008418828d4000000c51c92ce45300010620a30f49458318828c3904d55d7,0x9504c0000000000000000000000000000000000000000000000000000000000001745d1304c000000000000000000000000000000000000000000000000000000007c1f07c0601806000000000000000000000000000000000000000000000000000701c0701c018060180a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002539483a0000000000000000000000000000000000000000000000000000000000351384e0e83a000000000000000000000000000000000000000000000000000001f07c1f07c06018060000000000000000000000000000000000000000000000001f07c1f07c1f01806018060000000000000000000000000000000000000000000060180601806018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000946500000000000000000000000000000000000000000000000000000000000001384e1703a00000000000000000000000000000000000000000000000000000001344d1344d0e83a0000000000000000000000000000000000000000000000000003c0f07c1f0e8060180600000000000000000000000000000000000000000000003c0f01806018060180601806000000000000000000000000000000000000000f03c0f018060180601806018060180600000000000000000000000000000003c0f03c0f0180601806018060180601806018060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024f9385c0000000000000000000000000000000000000000000000000000000000320c8320e80f000000000000000000000000000000000000000000000000000001f07c1f07c0f018060000000000000000000000000000000000000000000000000f03c0f03c0f018060180600000000000000000000000000000000000000000000f03c0f03c0f0180601806018060000000000000000000000000000000000003c0f03c0f03c0f0180601806018060180600000000000000000000000000000f03c0f03c0f03c0f0180601806018060180601806000000000000000000000000f03c0f03c0f03c0f018060180601806018060180601806000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009364c92c3a00000000000000000000000000000000000000000000000000000000c8320c83203c0f000000000000000000000000000000000000000000000000000c8320c8320c80f03c0f00000000000000000000000000000000000000000000003c0f03c0f03c0f03c0f01806000000000000000000000000000000000000000003c0f03c0f03c0f03c0f01806018060000000000000000000000000000000000f03c0f03c0f03c0f03c0f018060180601806000000000000000000000000003c0f03c0f03c0f03c0f03c0f018060180601806018060000000000000000000003c0f03c0f03c0f03c0f03c0f018060180601806018060180600000000000000003c0f03c0f03c0f03c0f03c0f0180601806018060180601806018060000000000000000000000000000000000000000000000000000000000000024a926480000000000000000000000000000000000000000000000000000000090240902401c000000000000000000000000000000000000000000000000000000c0300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x11060000000000021472800000000031892cd0000000841ca30e4000000c624b34f45300010828d3914d55c21482cc3914d55d9,0x24700000000000000000000000000000000000000000000000000000000000091a459124300000000000000000000000000000000000000000000000000000000a4290a40b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a410000000000000000000000000000000000000000000000000000000002408fe3e8f63c0000000000000000000000000000000000000000000000000000029108421080b02c0b0000000000000000000000000000000000000000000008ec1705c1705c1702c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023a8e42f00000000000000000000000000000000000000000000000000000008e2378da350bc2f0000000000000000000000000000000000000000000000001c0701c0701c0700a0280a00000000000000000000000000000000000000000023405c1705c1705c170280a0280b000000000000000000000000000000000000000605c1705c1705c1705c0a0280b02c0b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ce320000000000000000000000000000000000000000000000000000000000008c6308bc2f000000000000000000000000000000000000000000000000000004310c4310c430bc2f0000000000000000000000000000000000000000000008b81c0701c0701c0700a0280a000000000000000000000000000000000000000001806018060181c0702f0280a0280a0000000000000000000000000000000000001806018060180a0280a0280a0280a0280a00000000000000000000000000000001806018060180a0280a0280a0280a0280a0280b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022d8b04c00000000000000000000000000000000000000000000000000000000d4350d43510c060000000000000000000000000000000000000000000000001f07c1f07c1f07c2f0180600000000000000000000000000000000000000000022b0701c0701c0701c018060280a0000000000000000000000000000000000000006018060180601806018060280a0280a00000000000000000000000000000000006018060180601806018060280a0280a0280a000000000000000000000000000006018060180601806018060280a0280a0280a0280a0000000000000000000000006018060180601806018060280a0280a0280a0280a0280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008aa298a02f0000000000000000000000000000000000000000000000000089c350d4350d4350bc0600000000000000000000000000000000000000000000007c1f07c1f07c1f07c0601806000000000000000000000000000000000000000f07c1f07c1f07c1f07c1f0180601806000000000000000000000000000000000000180601806018060180601806018060180a00000000000000000000000000000f0180601806018060180601806018060180a0280a000000000000000000000000f0180601806018060180601806018060180a0280a0280a0000000000000000000f0180601806018060180601806018060180a0280a0280a0280a00000000000000f0180601806018060180601806018060180a0280a0280a0280a0280a0000000000000000000000000000000000000000000000000000000000000000089a2500000000000000000000000000000000000000000000000000000000005214852090020000000000000000000000000000000000000000000000000000c0300c0300c03000000000000000000000000000000000000000000000000000000000c0300c0300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x850000000000010c620000000000210724c0000000431482cd3c000008520a30e4120000c724c39049458110828c390494598,0x892230000000000000000000000000000000000000000000000000000000002228840501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000000000000000000000000000000000000000000000000021f87a1d00000000000000000000000000000000000000000000000000000000b82e0b80902409000000000000000000000000000000000000000000000000000d0340b82e0240901405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008704b00000000000000000000000000000000000000000000000000000000000086e1a12c4b000000000000000000000000000000000000000000000000000002e0b8290a40b02409000000000000000000000000000000000000000000000000190641906419024090240900000000000000000000000000000000000000008641906419064190640902409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021800000000000000000000000000000000000000000000000000000000000000217858280000000000000000000000000000000000000000000000000000000000290a4290a0280000000000000000000000000000000000000000000000000005c1705c1705c0b02c0b00000000000000000000000000000000000000000021505c1705c1705c1702c0b02c0b000000000000000000000000000000000000000a0280a02819064190a00b02c0b02c090000000000000000000000000000000000a0280a0280b02c0b02c0b02c0b02c090240900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000852130000000000000000000000000000000000000000000000000000000002128461083c280000000000000000000000000000000000000000000000000083a0d1084210a0c0a02800000000000000000000000000000000000000000000082c1705c1705c170a00a0280b00000000000000000000000000000000000000008281705c1705c1705c0a0280b02c0b000000000000000000000000000000000000280a0280a0280a0280a0280b02c0b02c0b0000000000000000000000000000000280a0280a0280a0280a0280b02c0b02c0b02c0b00000000000000000000000000280a0280a0280a0280a0280b02c0b02c0b02c0b02c0b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002098202f000000000000000000000000000000000000000000000000000020781a05812030bc0a0000000000000000000000000000000000000000000000001c0701c0701c0702f0280a00000000000000000000000000000000000000008081c0701c0701c0701c0280a0280a0000000000000000000000000000000000001806018060701c0701c0700a0280a0280a00000000000000000000000000000001806018060280a0280a0280a0280a0280a0280b000000000000000000000000001806018060280a0280a0280a0280a0280a0280b02c0b0000000000000000000001806018060280a0280a0280a0280a0280a0280b02c0b02c0b00000000000000001806018060280a0280a0280a0280a0280a0280b02c0b02c0b02c0b0000000000000000000000000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000000000000000801ff7f802000000000000000000000000000000000000000000000000007f40d0340d0340d000000000000000000000000000000000000000000000000007f00300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x440000000000000851c00000000010c620a00000000210724b3800000431892ce41200008620b34f4535400c724c390494598,0x1fb0000000000000000000000000000000000000000000000000000000000007e80c0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e5f80000000000000000000000000000000000000000000000000000000001f77d8040100400000000000000000000000000000000000000000000000000000390e439010040200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f5000000000000000000000000000000000000000000000000000000000000001f47cdf200000000000000000000000000000000000000000000000000000007c5f07bc050140500000000000000000000000000000000000000000000000000104410d0340140501405000000000000000000000000000000000000000000000048120481204805014050100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b8230000000000000000000000000000000000000000000000000000000000001445108c2700000000000000000000000000000000000000000000000000001ed0b82e09c0902409000000000000000000000000000000000000000000000001ec054150541502409024050000000000000000000000000000000000000000001eb05415054150540902405014050000000000000000000000000000000000002c0b05415054150540902405014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ea000000000000000000000000000000000000000000000000000000000000001e91442300000000000000000000000000000000000000000000000000000007a0290a43808c23000000000000000000000000000000000000000000000001e706419064190640b02c090000000000000000000000000000000000000000001e606419064190642302c090240900000000000000000000000000000000000029e506419064190641902c0902409024090000000000000000000000000000000280b02c0b02c0b02c0b02c0902409024090240900000000000000000000000000280b02c0b02c0b02c0b02c090240902409024090240500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007904b000000000000000000000000000000000000000000000000000000078de2785e00a0280000000000000000000000000000000000000000000000000077c290a4290a4280a0280000000000000000000000000000000000000000001de05c1705c1705c170a00b02c0b00000000000000000000000000000000000001dd05c1705c1705c1705c0b02c0b02c0b0000000000000000000000000000000000a0280a0280a0281705c1702c0b02c0b02c0b00000000000000000000000000000a0280a0280a0280b02c0b02c0b02c0b02c0b02409000000000000000000000000a0280a0280a0280b02c0b02c0b02c0b02c0b02409024090000000000000000000a0280a0280a0280b02c0b02c0b02c0b02c0b0240902409024090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dc76c0200000000000000000000000000000000000000000000000000001da0902409024008000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000001d900c0300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x20000000000000431400000000000841880000000010c51c930000000214728c3d10000441ca30e4125000c620b34f453557,0x6c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d80000000000000000000000000000000000000000000000000000000000000000c0380e0000000000000000000000000000000000000000000000000000000001d70380e0380e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000759d5000000000000000000000000000000000000000000000000000000000000750040200800000000000000000000000000000000000000000000000000000000e4390200802008000000000000000000000000000000000000000000000000001004010008020080200c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000001d3094250000000000000000000000000000000000000000000000000000000000410d005014040000000000000000000000000000000000000000000000000000022088220140401004000000000000000000000000000000000000000000000000120481204804010040100400000000000000000000000000000000000000007481204812048040100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007441e0000000000000000000000000000000000000000000000000000000001d00b8250781e00000000000000000000000000000000000000000000000000001cf0d0340b40902405000000000000000000000000000000000000000000000738150541505415024050140500000000000000000000000000000000000000007341505415054150780501405014050000000000000000000000000000000000b11c1505415054150540501405014050140500000000000000000000000000000b0240902409024090241201405014050140501004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027000000000000000000000000000000000000000000000000000000000000731cb0e02300000000000000000000000000000000000000000000000000001ca0b82e0b82308c2300000000000000000000000000000000000000000000072419064190641908c090240900000000000000000000000000000000000000007201906419064190642302409024090000000000000000000000000000000000071c1906419064190641902409024090240900000000000000000000000000000002c0b02c0b02c0b02c4711c09024090240902405000000000000000000000000002c0b02c0b02c0b02c0902409024090240902405014050000000000000000000002c0b02c0b02c0b02c090240902409024090240501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c67140200000000000000000000000000000000000000000000000000000007102409024008000000000000000000000000000000000000000000000000000000c0300c0300c02000000000000000000000000000000000000000000000001c300c0300c0300c0300000000000000000000000000000000000000000000000000000000000300c0300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x10000000000000021000000000000431470000000000841882800000010c620b3500000431882cd4125000851ca34f453556,0x3f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c1b00000000000000000000000000000000000000000000000000000000000006c1b06c26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c20000000000000000000000000000000000000000000000000000000000000000c0380e0000000000000000000000000000000000000000000000000000000001c10380e0380e000000000000000000000000000000000000000000000000000004a1280e0380e04010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f03c00000000000000000000000000000000000000000000000000000000000070008020080000000000000000000000000000000000000000000000000000000100390200802008000000000000000000000000000000000000000000000000000cc330cc08020080200c0000000000000000000000000000000000000000000000681a06808020080200c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d000000000000000000000000000000000000000000000000000000000000000340741d00000000000000000000000000000000000000000000000000000006fc41088050140400000000000000000000000000000000000000000000000000048120481201404010040000000000000000000000000000000000000000001be048120481204804010040100400000000000000000000000000000000000001bd6f0140501405004010040100401008000000000000000000000000000000025bb6e8140501405014010040100401008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9000000000000000000000000000000000000000000000000000000000000001b80941e00000000000000000000000000000000000000000000000000000006ddb66d42d0781e000000000000000000000000000000000000000000000000006d0340d03407809024050000000000000000000000000000000000000000001b305415054150541e024050140500000000000000000000000000000000000001b205415054150541502405014050140500000000000000000000000000000002c0b11c47054150541505405014050140501405000000000000000000000000002c0b0240902409024090245b014050140501405010040000000000000000000002c0b0240902409024090240501405014050140501004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4020000000000000000000000000000000000000000000000000000000001b06bdae00800000000000000000000000000000000000000000000000000000000d0340d03402000020000000000000000000000000000000000000000000006b40300c0300c03000000000000000000000000000000000000000000000001ac6ac0300c0300c0300c000000000000000000000000000000000000000000001aa000000000000000000020000000000000000000000000000000000000000001a9000000000000000000000000000000000000000000000000000000000000001a800000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x10c00000000000021060000000000431472400000000851c92ce00000314728c3d14c004418930e412516,0x4600000000000000000000000000000000000000000000000000000000000000046114450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060180000000000000000000000000000000000000000000000000000000000000601806c1b000000000000000000000000000000000000000000000000000000069c1806c1b06c1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a60000000000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000004f0300c0380e000000000000000000000000000000000000000000000000000004a1280c0380e0380e000000000000000000000000000000000000000000000000310c40c0380e0380e0401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f03c0000000000000000000000000000000000000000000000000000000001a50f0040100800000000000000000000000000000000000000000000000000001a40e433010080200800000000000000000000000000000000000000000000000014050140500802008020080000000000000000000000000000000000000000001a30681a0680802008020080300c00000000000000000000000000000000000689a10681a0681a02008020080300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a00dc1d00000000000000000000000000000000000000000000000000000000019f678220741d000000000000000000000000000000000000000000000000000019d10441054050140500000000000000000000000000000000000000000000067012048120481d0140501404000000000000000000000000000000000000000066c1204812048120740501404010040000000000000000000000000000000019a664120481204812048050140401004010040000000000000000000000000000090240916c14050140501401404010040100401008000000000000000000000000902409014050140501405014040100401004010080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000661970080200000000000000000000000000000000000000000000000000000006582409002008020000000000000000000000000000000000000000000000000300c0300c03008000000000000000000000000000000000000000000000006559400c0300c0300c00000000000000000000000000000000000000000000000000000000300c0300c030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0xc500000000000210620000000004314728c00000210624b3504800431882cd3d14d5,0x2b0b02c00000000000000000000000000000000000000000000000000000000002b0b02c0b0460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401000000000000000000000000000000000000000000000000000000000000004010040180000000000000000000000000000000000000000000000000000000168100401806018000000000000000000000000000000000000000000000000001681004018060180601b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059000000000000000000000000000000000000000000000000000000000000000080200c0000000000000000000000000000000000000000000000000000000000590200c0300c000000000000000000000000000000000000000000000000000004f1100c0300c0300e00000000000000000000000000000000000000000000064c200800c0300c0300e0380e000000000000000000000000000000000000000064820080200300c0300e0380e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000644210000000000000000000000000000000000000000000000000000000000006403c08421000000000000000000000000000000000000000000000000000000063c390a8040100400000000000000000000000000000000000000000000000012048120481d010040100400000000000000000000000000000000000000000018e0501405014074040100402008000000000000000000000000000000000000018d0501405014050040100402008020080000000000000000000000000000006318b05014050140501401004020080200802008000000000000000000000000001405014050681a0681a068040200802008020080300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a000000000000000000000000000000000000000000000000000000000000001890080200000000000000000000000000000000000000000000000000000006202409002008020000000000000000000000000000000000000000000000000000c0300c03008000000000000000000000000000000000000000000000000018700c0300c0300c02000000000000000000000000000000000000000000000001866140300c0300c0300000000000000000000000000000000000000000000000000000000000000c0300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x40000000000000c51c000000000210620a0000010c51ca30e44000314828d3d14d5,0xfc4912449000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b06c2600000000000000000000000000000000000000000000000000000000001b06c2609826000000000000000000000000000000000000000000000000000001b06c26098260982b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380e0000000000000000000000000000000000000000000000000000000000000380e0380e00000000000000000000000000000000000000000000000000000001600e0380e04010000000000000000000000000000000000000000000000000000c40e0380e04010040100000000000000000000000000000000000000000000000f83e0380e040100401004018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002100000000000000000000000000000000000000000000000000000000000000039084300000000000000000000000000000000000000000000000000000000001840cc040200800000000000000000000000000000000000000000000000000001831001402008020080000000000000000000000000000000000000000000006081a0681a08408020080200c00000000000000000000000000000000000000006041a0681a06808020080200c0300c000000000000000000000000000000000006001a0681a0681a020080200c0300c0300c00000000000000000000000000017f5f97d0802008020080080200c0300c0300c0380e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017c0340200000000000000000000000000000000000000000000000000000000017b0900200802000000000000000000000000000000000000000000000000005e80d0340d00800000000000000000000000000000000000000000000000000005e40300c0300c02000000000000000000000000000000000000000000000001785dc0300c0300c03000000000000000000000000000000000000000000000000000000300c0300c0300c00000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x10000000000000431800000000010c51c90000000841892cd40000210724c390494,0x17600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0000000000000000000000000000000000000000000000000000000000000002c0b02c00000000000000000000000000000000000000000000000000000000ac2c0b02c11846000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010040180000000000000000000000000000000000000000000000000000000000100401806018000000000000000000000000000000000000000000000000000001004018060180601b0000000000000000000000000000000000000000000000005004018060180601b06c1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000100080200c00000000000000000000000000000000000000000000000000000005d4440200c0300c0000000000000000000000000000000000000000000000001a0681a0680c0300c0300c000000000000000000000000000000000000000000174080200800c0300c0300c0380e000000000000000000000000000000000000017308020080200300c0300c0380e0380e0000000000000000000000000000005c9715c0310c4310c40c0300c0380e0380e038100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090020000000000000000000000000000000000000000000000000000000000000900d00802000000000000000000000000000000000000000000000000000016f5b82400800000000000000000000000000000000000000000000000000000000300c0300c02000000000000000000000000000000000000000000000000005b56c00c0300c03008000000000000000000000000000000000000000000000005ad6a00c0300c0300c00000000000000000000000000000000000000000000000000000000000c0300c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x431400000000000c51c800000004314728c3800010c520a34f454,0x45000000000000000000000000000000000000000000000000000000000000000450fc3f0000000000000000000000000000000000000000000000000000000000450fc3f0fc4900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001806c1b00000000000000000000000000000000000000000000000000000000001806c1b06c1b000000000000000000000000000000000000000000000000000001806c1b06c1b098260000000000000000000000000000000000000000000000000006c1b06c1b098260982b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001690000000000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000000580300c0380e00000000000000000000000000000000000000000000000000001680800c0380e0380e00000000000000000000000000000000000000000000059c310c40c0380e0380e038100000000000000000000000000000000000000000598310c4310380e0380e038100401000000000000000000000000000000000000595640f83e0f80e0380e0381004010040180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000d0080200000000000000000000000000000000000000000000000000000000002400800000000000000000000000000000000000000000000000000000000000c0300c02000000000000000000000000000000000000000000000000000000000c0300c0300800000000000000000000000000000000000000000000000001635880300c0300c00000000000000000000000000000000000000000000000000005840300c0300c030000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[16],0x4000000000000314700000000210620a3400010c51c930e413,0x16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260982b0000000000000000000000000000000000000000000000000000000000260982b0ac2b00000000000000000000000000000000000000000000000000000260982b0ac2b0b02c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000380e0000000000000000000000000000000000000000000000000000000000000380e03810000000000000000000000000000000000000000000000000000000057c0e0381004010000000000000000000000000000000000000000000000000005780e0381004010040180000000000000000000000000000000000000000000000f83e03810040100401806018000000000000000000000000000000000000015d57050140100401004018060180601b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000d0080200000000000000000000000000000000000000000000000000000000015b0340000000000000000000000000000000000000000000000000000000000000300c0200000000000000000000000000000000000000000000000000000000000300c0300800000000000000000000000000000000000000000000000000005680300c0300c00000000000000000000000000000000000000000000000000005655800c0300c0300000000000000000000000000000000000000000000000000000000000300c0300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[17],0x8418828c390,0x8020000000000000000000000000000000000000000000000000000000000000340000000000000000000000000000000000000000000000000000000000000055c0200000000000000000000000000000000000000000000000000000000000000c0300800000000000000000000000000000000000000000000000000000000000c0300c00000000000000000000000000000000000000000000000000000000000c0300c0300000000000000000000000000000000000000000000000000000005580300c0300c0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x418828c390,0x34000000000000000000000000000000000000000000000000000000000000005540300000000000000000000000000000000000000000000000000000000000000c0300800000000000000000000000000000000000000000000000000000000000c0300c0000000000000000000000000000000000000000000000000000000005500300c03000000000000000000000000000000000000000000000000000000054c0300c0300c00000000000000000000000000000000000000000000000000000000000c0300c000000000000000000000000000,0⟩,
  ⟨[19],0x14724b34f,0xd000000000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000300c0300000000000000000000000000000000000000000000000000000000015200c0300c00000000000000000000000000000000000000000000000000000015100c0300c000000000000000000000000000,0⟩,
  ⟨[20],0x14724b34f,0xd000000000000000000000000000000000000000000000000000000000000001500080000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000014f00c0300000000000000000000000000000000000000000000000000000000014e00c0300c00000000000000000000000000000000000000000000000000000014d5300300c000000000000000000000000000,0⟩,
  ⟨[21],0xc,0xc000000000000000000000000000,0⟩,
  ⟨[22],0xb,0x0,0⟩,
  ⟨[23],0xb,0x0,0⟩,
  ⟨[24],0xb,0x0,0⟩,
  ⟨[25],0xa,0x0,0⟩,
  ⟨[26],0xa,0x0,0⟩,
  ⟨[27],0xa,0x0,0⟩,
  ⟨[10,9],0xc00000000000841c900000000214724b3800000851c92cd412,0x120100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c0900000000000000000000000000000000000000000000000000000000000009c090140500000000000000000000000000000000000000000000000000000270b40901405014050000000000000000000000000000000000000000000000001505409014050140501405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c0b00000000000000000000000000000000000000000000000000000000014b0e00b02c09000000000000000000000000000000000000000000000000000014a0e00b02c0902409000000000000000000000000000000000000000000000000380e00b02c09024090240900000000000000000000000000000000000000000001902c0b02c09024090240902409000000000000000000000000000000000005240b02c0b02c0902409024090240901405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000d0340000000000000000000000000000000000000000000000000000000000014803400000000000000000000000000000000000000000000000000000000000147034000000000000000000000000000000000000000000000000000000000001460340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x400000000000031480000000010c620b3800000441892cd411,0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002702405000000000000000000000000000000000000000000000000000000000027024050140500000000000000000000000000000000000000000000000000054150240501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000230000000000000000000000000000000000000000000000000000000000000003802c0b00000000000000000000000000000000000000000000000000000005143802c0b024090000000000000000000000000000000000000000000000000009c2802c0b02409024090000000000000000000000000000000000000000000380642802c0b024090240902409000000000000000000000000000000000005114302c0b02c0b024090240902409024050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000340d00000000000000000000000000000000000000000000000000000000014201c0d00000000000000000000000000000000000000000000000000000000014101c0d0000000000000000000000000000000000000000000000000000000001400080000000000000000000000000000000000000000000000000000000004fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,8],0xc00000000000841c900000000314724c3800000851c930e412,0x1a0300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405000000000000000000000000000000000000000000000000000000000000088050100400000000000000000000000000000000000000000000000000000220480501004010040000000000000000000000000000000000000000000000013e05005010040100401008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d0780900000000000000000000000000000000000000000000000000000000002d0640902409000000000000000000000000000000000000000000000000000002d0b40902409014050000000000000000000000000000000000000000000000002d0540902409014050140500000000000000000000000000000000000000004f4150540902409014050140501405000000000000000000000000000000000004f009024090240901405014050140501404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000000000d0340000000000000000000000000000000000000000000000000000000000000d0340300000000000000000000000000000000000000000000000000000004ed3a00c0000000000000000000000000000000000000000000000000000000004e4000000000000000000000000000000000000000000000000000000000000004e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x4000000000004314800000000210620b3400000441882cd3d1,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000000250140400000000000000000000000000000000000000000000000000000000001e01404010040000000000000000000000000000000000000000000000000004812014040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009c1e00000000000000000000000000000000000000000000000000000000000009c1e02409000000000000000000000000000000000000000000000000000000009c230240902405000000000000000000000000000000000000000000000000000b42d024090240501405000000000000000000000000000000000000000000137054150240902405014050140500000000000000000000000000000000000001360540902409024050140501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000340d0000000000000000000000000000000000000000000000000000000000000340d0000000000000000000000000000000000000000000000000000000001350340200000000000000000000000000000000000000000000000000000000013400800000000000000000000000000000000000000000000000000000000000133000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[11,10],0x21070000000000c51ca34000000318828d3d0,0x940500000000000000000000000000000000000000000000000000000000000007805010040000000000000000000000000000000000000000000000000000012048050100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270780900000000000000000000000000000000000000000000000000000000002708c0902409000000000000000000000000000000000000000000000000000002708c0902409014050000000000000000000000000000000000000000000000b41508c09024090140501405000000000000000000000000000000000000013205415024090240901405014050140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000004c40d0080000000000000000000000000000000000000000000000000000000004c00d0080000000000000000000000000000000000000000000000000000000004bc0d00800000000000000000000000000000000000000000000000000000012e0340200000000000000000000000000000000000000000000000000000000012d00c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,11],0xc500000000008418930000000214724b391,0x1e0140400000000000000000000000000000000000000000000000000000000000501404010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c1e00000000000000000000000000000000000000000000000000000000000009c2302409000000000000000000000000000000000000000000000000000000009c230240902405000000000000000000000000000000000000000000000000270b42302409024050140500000000000000000000000000000000000000004b01502409024090240501405014050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000012b0080200000000000000000000000000000000000000000000000000000000012a034020000000000000000000000000000000000000000000000000000000001290340200000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000004a00300000000000000000000000000000000000000000000000000000000000049c0000000000000000000000000000000000000,9⟩]
def gateData2 : Array RowGate := #[
  ⟨[12,7],0x10c000000000008418800000000314724b3400000c51c92ce3d1,0xe0000000000000000000000000000000000000000000000000000000000000000e040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000000000000000000005008020080000000000000000000000000000000000000000000000000000000050210200802008000000000000000000000000000000000000000000000000004980802008020080300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0740500000000000000000000000000000000000000000000000000000000002207805014050000000000000000000000000000000000000000000000000000022048050140501404000000000000000000000000000000000000000000000000220480501405014040100400000000000000000000000000000000000000000002204812014050140401004010040000000000000000000000000000000000000125050050140501404010040100401008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001240080200000000000000000000000000000000000000000000000000000000012300c0000000000000000000000000000000000000000000000000000000000012200c0000000000000000000000000000000000000000000000000000000000012100c0300000000000000000000000000000000000000000000000000000000012000c0300000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x8000000000004314800000000210620a3000000841892cd390,0x13c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040200800000000000000000000000000000000000000000000000000000000001402008020080000000000000000000000000000000000000000000000000047c1a02008020080200c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078050000000000000000000000000000000000000000000000000000000000000881e0140500000000000000000000000000000000000000000000000000000000881e01405014050000000000000000000000000000000000000000000000000008812014050140501004000000000000000000000000000000000000000000000048120140501405010040100400000000000000000000000000000000000000000481201405014050100401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000340300000000000000000000000000000000000000000000000000000000011e0340300000000000000000000000000000000000000000000000000000000011d0340300c00000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x21470000000010c520930000004318828c3cf,0xdc210000000000000000000000000000000000000000000000000000000000370a82102008000000000000000000000000000000000000000000000000000001401008020080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000001e07805000000000000000000000000000000000000000000000000000000000025078050140500000000000000000000000000000000000000000000000000470220780501405014040000000000000000000000000000000000000000000000001204805014050140401004000000000000000000000000000000000000000046c1204805014050140401004010040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000004680d0080000000000000000000000000000000000000000000000000000000004640d0080000000000000000000000000000000000000000000000000000000004600d03400000000000000000000000000000000000000000000000000000000045c00000000000000000000000000000000000000000000000000000000000116000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0x10c60000000000841c930000000314728c38f,0x3700000000000000000000000000000000000000000000000000000000000000037084080000000000000000000000000000000000000000000000000000000050040200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000781e0000000000000000000000000000000000000000000000000000000000000941e0140500000000000000000000000000000000000000000000000000000250941e0140501405000000000000000000000000000000000000000000000000220481e014050140501004000000000000000000000000000000000000000045412048050140501405010040100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d00802000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000070340200000000000000000000000000000000000000000000000000000004500703402000000000000000000000000000000000000000000000000000000044c0d000020000000000000000000000000000000000000000000000000000000448000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x440000000000431482c000000210624b34e,0x210000000000000000000000000000000000000000000000000000000000000100802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000000000000000000000001e07805000000000000000000000000000000000000000000000000000000000025078050140500000000000000000000000000000000000000000000000000094220780501405014040000000000000000000000000000000000000000001110241201405014050140401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000000340200800000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000011001c0d00800000000000000000000000000000000000000000000000000000010f0340000800000000000000000000000000000000000000000000000000000010e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x20000000000021072800000000c520a34f,0x20080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004341e0000000000000000000000000000000000000000000000000000000000000b41e01405000000000000000000000000000000000000000000000000000010c0941e014050140500000000000000000000000000000000000000000000042c090140501405014050100400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000700802000000000000000000000000000000000000000000000000000000042807008020000000000000000000000000000000000000000000000000000000424070080200000000000000000000000000000000000000000000000000001080080000000000000000000000000000000000000000000000000000000000010700000000000000000000000000000000000,10⟩,
  ⟨[13,7],0x8000000000004314700000000210620a3000000841882cd390,0x601b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300300c0000000000000000000000000000000000000000000000000000000001060300c0300e00000000000000000000000000000000000000000000000000001050300c0300e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074040000000000000000000000000000000000000000000000000000000000000741d0100400000000000000000000000000000000000000000000000000000000481d0100401004000000000000000000000000000000000000000000000000000a8140100401004010080000000000000000000000000000000000000000000000a814010040100401008020080000000000000000000000000000000000000000050140500401004010080200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000004100000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000010300c0300000000000000000000000000000000000000000000000000000000010240400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x214700000000210620a3000000431482cd34f,0xc00c0000000000000000000000000000000000000000000000000000000001000c00c0300c00000000000000000000000000000000000000000000000000000ff0800c0300c0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088050000000000000000000000000000000000000000000000000000000000000881d0100400000000000000000000000000000000000000000000000000000003f82a0740401004000000000000000000000000000000000000000000000000003f4120740401004010040000000000000000000000000000000000000000000003f0140500401004010040200800000000000000000000000000000000000000003ec1405004010040100402008020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000003e80d0000000000000000000000000000000000000000000000000000000000f93e00300c0000000000000000000000000000000000000000000000000000000f73d803000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0xc60000000000c51c92c000000314724c38f,0x330c00c00000000000000000000000000000000000000000000000000000003d4200300c0300e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f40741d0000000000000000000000000000000000000000000000000000000000f30741d0100400000000000000000000000000000000000000000000000000000f20a81d0100401004000000000000000000000000000000000000000000000000f10501d0100401004010080000000000000000000000000000000000000000000f0050140100401004010080200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000d034000000000000000000000000000000000000000000000000000000000000ef0340000000000000000000000000000000000000000000000000000000003b8030000000000000000000000000000000000000000000000000000000000003b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x850000000000431482c000000210724b34e,0xf03000000000000000000000000000000000000000000000000000000000001a0680c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000001d07404000000000000000000000000000000000000000000000000000000000022074040100400000000000000000000000000000000000000000000000000048120740401004010040000000000000000000000000000000000000000000ec050050100401004010040200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000eb034020000000000000000000000000000000000000000000000000000000000ea034020000000000000000000000000000000000000000000000000000000000e900c020000000000000000000000000000000000000000000000000000000000e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x300000000000314728000000110620a30f,0x1a0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e70741d0000000000000000000000000000000000000000000000000000000000e60741d0100400000000000000000000000000000000000000000000000000000220480401004010040000000000000000000000000000000000000000000003941401404010040100401008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000003900d00800000000000000000000000000000000000000000000000000000000038c020080000000000000000000000000000000000000000000000000000000003880d0080000000000000000000000000000000000000000000000000000000000340d00800000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000038400000000000000000000000000000000,9⟩,
  ⟨[13,12],0x10000000000011062400000000851ca30e,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025000000000000000000000000000000000000000000000000000000000000094220740400000000000000000000000000000000000000000000000000000000942207404010040000000000000000000000000000000000000000000000001201405010040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000e0008020000000000000000000000000000000000000000000000000000000000df008020000000000000000000000000000000000000000000000000000000378dd0080200000000000000000000000000000000000000000000000000000003700300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0xc52000000000841c92ce,0xdb0941d0000000000000000000000000000000000000000000000000000000000da0941d010040000000000000000000000000000000000000000000000000004805014040100401004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0700000000000000000000000000000000000000000000000000000000000001c020080000000000000000000000000000000000000000000000000000000d901c020080000000000000000000000000000000000000000000000000000000d801c0200800000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,6],0x8000000000004314700000000210620a3000000841882cd390,0xac2b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e0000000000000000000000000000000000000000000000000000000000000000e0380e0000000000000000000000000000000000000000000000000000000000480380e0401000000000000000000000000000000000000000000000000000000d70380e040100401800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100400000000000000000000000000000000000000000000000000000000000008404020080000000000000000000000000000000000000000000000000000000050040200802008000000000000000000000000000000000000000000000000000cc0402008020080200c0000000000000000000000000000000000000000000000cc1a02008020080200c0300c00000000000000000000000000000000000000000681a06808020080200c0300c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c0300000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000d600c030080000000000000000000000000000000000000000000000000000000d500c03000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[14,7],0x210600000000210620a30000004318828c34f,0x1200e0000000000000000000000000000000000000000000000000000000000001200e0381000000000000000000000000000000000000000000000000000000000380e038100401000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8040000000000000000000000000000000000000000000000000000000000000a8210100800000000000000000000000000000000000000000000000000000003502101008020080000000000000000000000000000000000000000000000000034c14010080200802008000000000000000000000000000000000000000000000348330100802008020080300c00000000000000000000000000000000000000003441a0680802008020080300c0300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000003400300000000000000000000000000000000000000000000000000000000000033c030000000000000000000000000000000000000000000000000000000000003380300c0000000000000000000000000000000000000000000000000000000003340300c000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0xc60000000010c51c92c000000210624c30e,0x480380e00000000000000000000000000000000000000000000000000000003300e0380e040100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000002a0100400000000000000000000000000000000000000000000000000000000002a084040200800000000000000000000000000000000000000000000000000000cb050040200802008000000000000000000000000000000000000000000000000ca0680402008020080200c0000000000000000000000000000000000000000000c90680402008020080200c0300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000d00c0000000000000000000000000000000000000000000000000000000003200300c030000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,9],0x8500000000008418828000000210620b30e,0x1100e0000000000000000000000000000000000000000000000000000000000c70380e038100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031821000000000000000000000000000000000000000000000000000000000000314210100800000000000000000000000000000000000000000000000000000000a8210100802008000000000000000000000000000000000000000000000000000501d0100802008020080000000000000000000000000000000000000000000003101a0100802008020080300c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000003402000000000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000c3000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x40000000000031482c00000010c51ca30d,0x800e0380e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c20840400000000000000000000000000000000000000000000000000000000003c0840402008000000000000000000000000000000000000000000000000000a8140740402008020080000000000000000000000000000000000000000000c13001a0100402008020080200c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000034030080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x20000000000021072800000010c520a30d,0x800e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc21000000000000000000000000000000000000000000000000000000000000074210100800000000000000000000000000000000000000000000000000000370a80401008020080000000000000000000000000000000000000000000002fc1401004010080200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000d008020000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000002f8070080200000000000000000000000000000000000000000000000000000002f40d0340200000000000000000000000000000000000000000000000000000002f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0xc62400000000841892ce,0x370a80400000000000000000000000000000000000000000000000000000002ec370740402008000000000000000000000000000000000000000000000000ba05004010040200802008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000000001c020080000000000000000000000000000000000000000000000000000000b901c020080000000000000000000000000000000000000000000000000000000b80000000000000000000000000000000000000000000000000000000000002dc00000000000000000000000000000000,10⟩,
  ⟨[14,13],0x418828d,0x2d8070080200000000000000000000000000000000000000000000000000000002d4070080200000000000000000000000000000000000000000000000000000002d007008020000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000b3000000000000000000000000000000,11⟩,
  ⟨[14,14],0x314724b,0xb201c020000000000000000000000000000000000000000000000000000000000b101c020080000000000000000000000000000000000000000000000000000000b001c02008000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,6],0x210600000000210620a30000004314724c34f,0x401800000000000000000000000000000000000000000000000000000000000004018060180000000000000000000000000000000000000000000000000000000040180601806c1b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc08000000000000000000000000000000000000000000000000000000000000050080200800000000000000000000000000000000000000000000000000000002bc30020080300c000000000000000000000000000000000000000000000000002b81a020080300c0300c0000000000000000000000000000000000000000000002b444020080300c0300c0380e00000000000000000000000000000000000000002b020080080300c0300c0380e0380e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000002ac03000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0xc50000000010c51c92c000000214724b30e,0x1006018000000000000000000000000000000000000000000000000000000000010060180601b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000033020080000000000000000000000000000000000000000000000000000000000210c0080200c00000000000000000000000000000000000000000000000000000aa084080200c0300c000000000000000000000000000000000000000000000000a9110080200c0300c0300e0000000000000000000000000000000000000000000a8080080200c0300c0300e0380e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a7000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000300c000000000000000000000000000000000000000000000000000000000000a600c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0xc51c92cd,0x20000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0xc51c92cd,0xd008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x8418828c,0x80200000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000008020000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x418828c,0x294020080000000000000000000000000000000000000000000000000000000002900200800000000000000000000000000000000000000000000000000000000028c0200800000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000288000000000000000000000000000,10⟩,
  ⟨[15,13],0x314724b,0x7008020000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000700802000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[15,14],0x10624c,0x1c0200800000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000284000000000000000000000000000,12⟩,
  ⟨[15,15],0x10620b,0x1c020080200000000000000000000000000000000000000000000000000000002800700802000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000030000000000000000000000000,13⟩]
def gateData4 : Array RowGate := #[
  ⟨[16,6],0x10620a30e,0x80000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[16,7],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[16,8],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[16,9],0xc51c92cd,0x2000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x418828c,0x340200000000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x314724b,0x70080000000000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[16,13],0x314724b,0x9f01c0200000000000000000000000000000000000000000000000000000000009e01c0200000000000000000000000000000000000000000000000000000000009d00802000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[16,14],0x10620a,0x2700700800000000000000000000000000000000000000000000000000000000026c02008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[16,15],0x10620a,0x1c020080200000000000000000000000000000000000000000000000000000002680700802000000000000000000000000000000000000000000000000000000001c0200000000000000000000000000000000000000000000000000000000000000c0000000000000000000000,13⟩,
  ⟨[16,16],0x451ca,0x700000000000000000000000000000000000000000000000000000000009901c0200800000000000000000000000000000000000000000000000000000000700800000000000000000000000000000000000000000000000000000000000c0000000000000000000000,14⟩,
  ⟨[17,5],0x10620a30e,0x80000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c030000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[17,6],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[17,7],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[17,8],0x418828c,0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[17,9],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,10],0x418828c,0x8020000000000000000000000000000000000000000000000000000000000000080200000000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000260000000000000000000000000000,8⟩,
  ⟨[17,11],0x314724b,0x2008000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000000000000000200800000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,9⟩,
  ⟨[17,12],0x10620a,0x80200000000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[17,13],0x10620a,0x1c0200800000000000000000000000000000000000000000000000000000000001c02008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[17,14],0x10620a,0x25c0700802000000000000000000000000000000000000000000000000000000025807008020000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[17,15],0x8,0x0,13⟩,
  ⟨[17,16],0x8,0x0,14⟩,
  ⟨[17,17],0x8,0x0,15⟩,
  ⟨[18,5],0xc51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[18,6],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000300800000000000000000000000000000000000000000000000000000000000003000000000000000000000000000000,4⟩,
  ⟨[18,7],0x418828c,0xc0000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000,5⟩,
  ⟨[18,8],0x418828c,0xc00000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000,6⟩,
  ⟨[18,9],0x418828c,0x8000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[18,10],0x14724b,0x20000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[18,11],0x9,0x0,9⟩,
  ⟨[18,12],0x9,0x0,10⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,13],0x8,0x0,11⟩,
  ⟨[18,14],0x8,0x0,12⟩,
  ⟨[18,15],0x8,0x0,13⟩,
  ⟨[18,16],0x8,0x0,14⟩,
  ⟨[18,17],0x7,0x0,15⟩,
  ⟨[18,18],0x7,0x0,16⟩,
  ⟨[19,5],0x51c92cd,0x30000000000000000000000000000000000000000000000000000000000000000300c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[19,6],0x418828c,0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[19,7],0xa,0x0,5⟩,
  ⟨[19,8],0xa,0x0,6⟩,
  ⟨[19,9],0x9,0x0,7⟩,
  ⟨[19,10],0x9,0x0,8⟩,
  ⟨[19,11],0x9,0x0,9⟩,
  ⟨[19,12],0x8,0x0,10⟩,
  ⟨[19,13],0x8,0x0,11⟩,
  ⟨[19,14],0x8,0x0,12⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,15],0x8,0x0,13⟩,
  ⟨[19,16],0x7,0x0,14⟩,
  ⟨[19,17],0x7,0x0,15⟩,
  ⟨[19,18],0x7,0x0,16⟩,
  ⟨[19,19],0x6,0x0,17⟩,
  ⟨[20,5],0xa,0x0,3⟩,
  ⟨[20,6],0xa,0x0,4⟩,
  ⟨[20,7],0xa,0x0,5⟩,
  ⟨[20,8],0x9,0x0,6⟩,
  ⟨[20,9],0x9,0x0,7⟩,
  ⟨[20,10],0x9,0x0,8⟩,
  ⟨[20,11],0x8,0x0,9⟩,
  ⟨[20,12],0x8,0x0,10⟩,
  ⟨[20,13],0x8,0x0,11⟩,
  ⟨[20,14],0x8,0x0,12⟩,
  ⟨[20,15],0x7,0x0,13⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,16],0x7,0x0,14⟩,
  ⟨[20,17],0x7,0x0,15⟩,
  ⟨[20,18],0x6,0x0,16⟩,
  ⟨[20,19],0x6,0x0,17⟩,
  ⟨[20,20],0x6,0x0,18⟩,
  ⟨[21,4],0xa,0x0,2⟩,
  ⟨[21,5],0xa,0x0,3⟩,
  ⟨[21,6],0xa,0x0,4⟩,
  ⟨[21,7],0x9,0x0,5⟩,
  ⟨[21,8],0x9,0x0,6⟩,
  ⟨[21,9],0x9,0x0,7⟩,
  ⟨[21,10],0x8,0x0,8⟩,
  ⟨[21,11],0x8,0x0,9⟩,
  ⟨[21,12],0x8,0x0,10⟩,
  ⟨[21,13],0x8,0x0,11⟩,
  ⟨[21,14],0x7,0x0,12⟩]
def gateData9 : Array RowGate := #[
  ⟨[21,15],0x7,0x0,13⟩,
  ⟨[21,16],0x7,0x0,14⟩,
  ⟨[21,17],0x6,0x0,15⟩,
  ⟨[21,18],0x6,0x0,16⟩,
  ⟨[21,19],0x6,0x0,17⟩,
  ⟨[22,4],0xa,0x0,2⟩,
  ⟨[22,5],0xa,0x0,3⟩,
  ⟨[22,6],0x9,0x0,4⟩,
  ⟨[22,7],0x9,0x0,5⟩,
  ⟨[22,8],0x9,0x0,6⟩,
  ⟨[22,9],0x8,0x0,7⟩,
  ⟨[22,10],0x8,0x0,8⟩,
  ⟨[22,11],0x8,0x0,9⟩,
  ⟨[22,12],0x8,0x0,10⟩,
  ⟨[22,13],0x7,0x0,11⟩,
  ⟨[22,14],0x7,0x0,12⟩]
def gateData10 : Array RowGate := #[
  ⟨[22,15],0x7,0x0,13⟩,
  ⟨[22,16],0x6,0x0,14⟩,
  ⟨[23,4],0xa,0x0,2⟩,
  ⟨[23,5],0x9,0x0,3⟩,
  ⟨[23,6],0x9,0x0,4⟩,
  ⟨[23,7],0x9,0x0,5⟩,
  ⟨[23,8],0x8,0x0,6⟩,
  ⟨[23,9],0x8,0x0,7⟩,
  ⟨[23,10],0x8,0x0,8⟩,
  ⟨[23,11],0x8,0x0,9⟩,
  ⟨[23,12],0x7,0x0,10⟩,
  ⟨[23,13],0x7,0x0,11⟩,
  ⟨[24,4],0x9,0x0,2⟩,
  ⟨[24,5],0x9,0x0,3⟩,
  ⟨[24,6],0x9,0x0,4⟩,
  ⟨[24,7],0x8,0x0,5⟩]
def gateData11 : Array RowGate := #[
  ⟨[24,8],0x8,0x0,6⟩,
  ⟨[24,9],0x8,0x0,7⟩,
  ⟨[24,10],0x8,0x0,8⟩,
  ⟨[25,4],0x9,0x0,2⟩,
  ⟨[25,5],0x9,0x0,3⟩,
  ⟨[25,6],0x8,0x0,4⟩,
  ⟨[25,7],0x8,0x0,5⟩,
  ⟨[26,4],0x9,0x0,2⟩,
  ⟨[10,10,9],0x4418828d,0x2000000000000000000000000000000000000000000000000000000000000254020080200000000000000000000000000000000000000000000000000000002500200802008000000000000000000000000000000000000000000000000000024c0200800000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000092000000000000000000000000000000,26⟩,
  ⟨[10,10,10],0x314828d,0x7034020000000000000000000000000000000000000000000000000000000000070080200802000000000000000000000000000000000000000000000000002440700802008000000000000000000000000000000000000000000000000000003402008000000000000000000000000000000000000000000000000000000000240000000000000000000000000000,27⟩,
  ⟨[11,10,9],0x4314828c,0x70000000000000000000000000000000000000000000000000000000000000000701c0700000000000000000000000000000000000000000000000000000000000701c02008020000000000000000000000000000000000000000000000000023c0200800000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[11,10,10],0x314724b,0x701c0700000000000000000000000000000000000000000000000000000000000701c0701c02000000000000000000000000000000000000000000000000000000700802008000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[11,11,8],0x4318828d,0x70000000000000000000000000000000000000000000000000000000000000000701c07000000000000000000000000000000000000000000000000000000001c0701c02008020000000000000000000000000000000000000000000000000001c020080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000008e000000000000000000000000000000,28⟩,
  ⟨[11,11,9],0x210728c,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000700802000000000000000000000000000000000000000000000000000000023402000000000000000000000000000000000000000000000000000000000000230000000000000000000000000000,29⟩,
  ⟨[11,11,10],0x210724b,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c07000000000000000000000000000000000000000000000000000000701c0200800000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[11,11,11],0x10c520b,0x8b0000000000000000000000000000000000000000000000000000000000000000701c070000000000000000000000000000000000000000000000000000000000070080d0000000000000000000000000000000000000000000000000000000034020000000000000000000000000000000000000000000000000000000000030000000000000000000000000,31⟩]
def gateData12 : Array RowGate := #[
  ⟨[12,10,9],0x314724b,0x8a01c0700000000000000000000000000000000000000000000000000000000008901c020080200000000000000000000000000000000000000000000000000000880080200000000000000000000000000000000000000000000000000000000000d008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[12,10,10],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000001c0200800000000000000000000000000000000000000000000000000000000000c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[12,11,8],0x314824a,0x5701c0700000000000000000000000000000000000000000000000000000000000701c02008020000000000000000000000000000000000000000000000000021c070080200000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[12,11,9],0x210620a,0x2180700000000000000000000000000000000000000000000000000000000000001c0701c02000000000000000000000000000000000000000000000000000000001c02008000000000000000000000000000000000000000000000000000000000034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[12,11,10],0x1106209,0x70000000000000000000000000000000000000000000000000000000000002140701c07000000000000000000000000000000000000000000000000000000001c0d00802000000000000000000000000000000000000000000000000000000000c030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[12,11,11],0xc520a,0x8401c0700000000000000000000000000000000000000000000000000000000008301c0d0080000000000000000000000000000000000000000000000000000034030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[12,12,7],0x314724b,0x5701c0200000000000000000000000000000000000000000000000000000000008201c0200802000000000000000000000000000000000000000000000000000000700802000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[12,12,8],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000001c02008000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[12,12,9],0x1106209,0x70000000000000000000000000000000000000000000000000000000000002040701c0700000000000000000000000000000000000000000000000000000002000d00802000000000000000000000000000000000000000000000000000000001c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[12,12,10],0xc520a,0x7f01c07000000000000000000000000000000000000000000000000000000000007034020080000000000000000000000000000000000000000000000000000034030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[12,12,11],0x84189,0x1f80700000000000000000000000000000000000000000000000000000000000001c0703402000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[12,12,12],0x4189,0x1f47c01c0700000000000000000000000000000000000000000000000000000000340300800000000000000000000000000000000000000000000000000000000300000000000000000000,37⟩,
  ⟨[13,10,9],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0703402000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[13,10,10],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[13,11,8],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0703402000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[13,11,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩]
def gateData13 : Array RowGate := #[
  ⟨[13,11,10],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[13,11,11],0x84189,0x1c0700000000000000000000000000000000000000000000000000000000000001c070080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000300000000000000000000,31⟩,
  ⟨[13,12,7],0x210620a,0x1c0700000000000000000000000000000000000000000000000000000000000001c0700802000000000000000000000000000000000000000000000000000000000802000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[13,12,8],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[13,12,9],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[13,12,10],0xc51c9,0x7b01c0700000000000000000000000000000000000000000000000000000000000701c0200800000000000000000000000000000000000000000000000000000000d0080000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[13,12,11],0x84188,0x1e8790000000000000000000000000000000000000000000000000000000000001e00703402000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[13,12,12],0x3189,0x771d80700000000000000000000000000000000000000000000000000000000340300800000000000000000000000000000000000000000000000000000007500c03000000000000000,37⟩,
  ⟨[13,13,7],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[13,13,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[13,13,9],0x84189,0x1c0700000000000000000000000000000000000000000000000000000000000001c0d0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[13,13,10],0x84188,0x1d00700000000000000000000000000000000000000000000000000000000000001c0d00800000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[13,13,11],0x4189,0x1cc7201c0200000000000000000000000000000000000000000000000000000000340300000000000000000000000000000000000000000000000000000000000000c00000000000000000,42⟩,
  ⟨[13,13,12],0x3147,0x711c00700000000000000000000000000000000000000000000000000000000000d00c00000000000000000000000000000000000000000000000000000000000003000000000000000,43⟩,
  ⟨[13,13,13],0x3147,0x6f1b86d00000000000000000000000000000000000000000000000000000000000703402000000000000000000000000000000000000000000000000000000000000000000000000000,44⟩,
  ⟨[14,10,9],0xc51c9,0x703402000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩]
def gateData14 : Array RowGate := #[
  ⟨[14,10,10],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000d034020000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000000000000000000000000,27⟩,
  ⟨[14,11,8],0xc51c9,0x703402000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[14,11,9],0xc51c9,0x701c0700000000000000000000000000000000000000000000000000000000000d008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,29⟩,
  ⟨[14,11,10],0xc51c9,0x5601c070000000000000000000000000000000000000000000000000000000000070340200800000000000000000000000000000000000000000000000000000000300c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,30⟩,
  ⟨[14,11,11],0x84188,0x1c0700000000000000000000000000000000000000000000000000000000000001c070080200000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[14,12,7],0xc51c9,0x700802000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[14,12,8],0xc51c9,0x701c0200000000000000000000000000000000000000000000000000000000000d008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[14,12,9],0xc51c9,0x6c01c0700000000000000000000000000000000000000000000000000000000006b034020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[14,12,10],0x84188,0x1c0700000000000000000000000000000000000000000000000000000000000001c0d0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[14,12,11],0x4188,0x1a80701c0200000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000000000000000000000,36⟩,
  ⟨[14,12,12],0x3147,0x691a00700000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000003000000000000000,37⟩,
  ⟨[14,13,7],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[14,13,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007034020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[14,13,9],0x84188,0x1c0700000000000000000000000000000000000000000000000000000000000001c0d0080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[14,13,10],0x4188,0x1c070340200000000000000000000000000000000000000000000000000000000340200000000000000000000000000000000000000000000000000000000000000000000000000000000,41⟩,
  ⟨[14,13,11],0x3147,0x6701c0700000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000000000000000000000000000000000000000000000000,42⟩]
def gateData15 : Array RowGate := #[
  ⟨[14,13,12],0x3147,0x661946400000000000000000000000000000000000000000000000000000000000703400000000000000000000000000000000000000000000000000000000000003000000000000000,43⟩,
  ⟨[14,13,13],0x1107,0x5500000000000000000000000000000000000000000000000000000000000001c02000000000000000000000000000000000000000000000000000000000003000000000000000,44⟩,
  ⟨[14,14,6],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[14,14,7],0xc51c9,0x5601c0700000000000000000000000000000000000000000000000000000000006301c020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩,
  ⟨[14,14,8],0x84188,0x1c0700000000000000000000000000000000000000000000000000000000000001c0d0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[14,14,9],0x4188,0x1c070340200000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,48⟩,
  ⟨[14,14,10],0x3147,0x701c0200000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000,49⟩,
  ⟨[14,14,11],0x3147,0x621840700000000000000000000000000000000000000000000000000000000000d00800000000000000000000000000000000000000000000000000000000000000000000000000000,50⟩,
  ⟨[14,14,12],0x1107,0x5500000000000000000000000000000000000000000000000000000000000000c02000000000000000000000000000000000000000000000000000000000003000000000000000,51⟩,
  ⟨[14,14,13],0x6,0xc000000000000,52⟩,
  ⟨[14,14,14],0x5,0x0,53⟩,
  ⟨[15,10,9],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,26⟩,
  ⟨[15,10,10],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007034020000000000000000000000000000000000000000000000000000000000030080000000000000000000000000000000000000000000000000000000000000300000000000000000000,27⟩,
  ⟨[15,11,8],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,28⟩,
  ⟨[15,11,9],0xc51c9,0x701c070000000000000000000000000000000000000000000000000000000000070080200000000000000000000000000000000000000000000000000000000000d0000000000000000000000000000000000000000000000000000000000000000300000000000000000000,29⟩,
  ⟨[15,11,10],0x4188,0x1c0200800000000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000c00000000000000000,30⟩]
def gateData16 : Array RowGate := #[
  ⟨[15,11,11],0x4188,0x1800700802000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,31⟩,
  ⟨[15,12,7],0xc51c9,0x701c02000000000000000000000000000000000000000000000000000000000002008000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,32⟩,
  ⟨[15,12,8],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,33⟩,
  ⟨[15,12,9],0x4188,0x1c020000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000,34⟩,
  ⟨[15,12,10],0x4188,0x1c0d00800000000000000000000000000000000000000000000000000000000000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000,35⟩,
  ⟨[15,12,11],0x6,0x0,36⟩,
  ⟨[15,12,12],0x6,0x0,37⟩,
  ⟨[15,13,7],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,38⟩,
  ⟨[15,13,8],0x4188,0x1c020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,39⟩,
  ⟨[15,13,9],0x4188,0x1c0d00800000000000000000000000000000000000000000000000000000000001c0000000000000000000000000000000000000000000000000000000000000000000000000000000000,40⟩,
  ⟨[15,13,10],0x6,0x0,41⟩,
  ⟨[15,13,11],0x6,0x0,42⟩,
  ⟨[15,13,12],0x6,0x0,43⟩,
  ⟨[15,13,13],0x6,0x0,44⟩,
  ⟨[15,14,6],0xc51c9,0x701c07000000000000000000000000000000000000000000000000000000000007008020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000,45⟩,
  ⟨[15,14,7],0x4188,0x1c020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,46⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,14,8],0x4188,0x1c0d0080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,47⟩,
  ⟨[15,14,9],0x6,0x0,48⟩,
  ⟨[15,14,10],0x6,0x0,49⟩,
  ⟨[15,14,11],0x6,0x0,50⟩,
  ⟨[15,14,12],0x6,0x0,51⟩,
  ⟨[15,14,13],0x5,0x0,52⟩,
  ⟨[15,14,14],0x5,0x0,53⟩,
  ⟨[15,15,6],0x4188,0x1c020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,54⟩,
  ⟨[15,15,7],0x4188,0x17c070080200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,55⟩,
  ⟨[15,15,8],0x6,0x0,56⟩,
  ⟨[15,15,9],0x6,0x0,57⟩,
  ⟨[15,15,10],0x6,0x0,58⟩,
  ⟨[15,15,11],0x6,0x0,59⟩,
  ⟨[15,15,12],0x5,0x0,60⟩,
  ⟨[15,15,13],0x5,0x0,61⟩,
  ⟨[15,15,14],0x5,0x30000000000,62⟩]
def gateData18 : Array RowGate := #[
  ⟨[15,15,15],0x5,0x30000000000,63⟩,
  ⟨[16,10,9],0x7,0x0,26⟩,
  ⟨[16,10,10],0x7,0x0,27⟩,
  ⟨[16,11,8],0x7,0x0,28⟩,
  ⟨[16,11,9],0x7,0x0,29⟩,
  ⟨[16,11,10],0x7,0x0,30⟩,
  ⟨[16,11,11],0x6,0x0,31⟩,
  ⟨[16,12,7],0x7,0x0,32⟩,
  ⟨[16,12,8],0x7,0x0,33⟩,
  ⟨[16,12,9],0x7,0x0,34⟩,
  ⟨[16,12,10],0x6,0x0,35⟩,
  ⟨[16,12,11],0x6,0x0,36⟩,
  ⟨[16,12,12],0x6,0x0,37⟩,
  ⟨[16,13,7],0x7,0x0,38⟩,
  ⟨[16,13,8],0x7,0x0,39⟩,
  ⟨[16,13,9],0x6,0x0,40⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,13,10],0x6,0x0,41⟩,
  ⟨[16,13,11],0x6,0x0,42⟩,
  ⟨[16,13,12],0x6,0xc000000000000,43⟩,
  ⟨[16,13,13],0x5,0x0,44⟩,
  ⟨[16,14,6],0x7,0x0,45⟩,
  ⟨[16,14,7],0x7,0x0,46⟩,
  ⟨[16,14,8],0x6,0x0,47⟩,
  ⟨[16,14,9],0x6,0x0,48⟩,
  ⟨[16,14,10],0x6,0x0,49⟩,
  ⟨[16,14,11],0x6,0x0,50⟩,
  ⟨[16,14,12],0x5,0x0,51⟩,
  ⟨[16,14,13],0x5,0x0,52⟩,
  ⟨[16,14,14],0x5,0x0,53⟩,
  ⟨[16,15,6],0x7,0x0,54⟩,
  ⟨[16,15,7],0x6,0x0,55⟩,
  ⟨[16,15,8],0x6,0x0,56⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,15,9],0x6,0x0,57⟩,
  ⟨[16,15,10],0x6,0x0,58⟩,
  ⟨[16,15,11],0x5,0x0,59⟩,
  ⟨[16,15,12],0x5,0x0,60⟩,
  ⟨[16,15,13],0x5,0x0,61⟩,
  ⟨[16,15,14],0x5,0x30000000000,62⟩,
  ⟨[16,15,15],0x4,0x0,63⟩,
  ⟨[16,16,6],0x6,0x0,64⟩,
  ⟨[16,16,7],0x6,0x0,65⟩,
  ⟨[16,16,8],0x6,0x0,66⟩,
  ⟨[16,16,9],0x6,0x0,67⟩,
  ⟨[16,16,10],0x5,0x0,68⟩,
  ⟨[16,16,11],0x5,0x0,69⟩,
  ⟨[16,16,12],0x5,0x0,70⟩,
  ⟨[16,16,13],0x5,0x0,71⟩,
  ⟨[16,16,14],0x4,0x0,72⟩]
def gateData21 : Array RowGate := #[
  ⟨[16,16,15],0x4,0x0,73⟩,
  ⟨[16,16,16],0x4,0xc0000000,74⟩,
  ⟨[17,10,9],0x7,0x0,26⟩,
  ⟨[17,10,10],0x7,0x0,27⟩,
  ⟨[17,11,8],0x7,0x0,28⟩,
  ⟨[17,11,9],0x7,0x0,29⟩,
  ⟨[17,11,10],0x6,0x0,30⟩,
  ⟨[17,11,11],0x6,0x0,31⟩,
  ⟨[17,12,7],0x7,0x0,32⟩,
  ⟨[17,12,8],0x7,0x0,33⟩,
  ⟨[17,12,9],0x6,0x0,34⟩,
  ⟨[17,12,10],0x6,0x0,35⟩,
  ⟨[17,12,11],0x6,0x0,36⟩,
  ⟨[17,12,12],0x6,0x0,37⟩,
  ⟨[17,13,7],0x7,0x0,38⟩,
  ⟨[17,13,8],0x6,0x0,39⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,13,9],0x6,0x0,40⟩,
  ⟨[17,13,10],0x6,0x0,41⟩,
  ⟨[17,13,11],0x6,0x0,42⟩,
  ⟨[17,13,12],0x5,0x0,43⟩,
  ⟨[17,13,13],0x5,0x0,44⟩,
  ⟨[17,14,6],0x7,0x0,45⟩,
  ⟨[17,14,7],0x6,0x0,46⟩,
  ⟨[17,14,8],0x6,0x0,47⟩,
  ⟨[17,14,9],0x6,0x0,48⟩,
  ⟨[17,14,10],0x6,0x0,49⟩,
  ⟨[17,14,11],0x5,0x0,50⟩,
  ⟨[17,14,12],0x5,0x0,51⟩,
  ⟨[17,14,13],0x5,0x0,52⟩,
  ⟨[17,14,14],0x5,0x0,53⟩,
  ⟨[17,15,6],0x6,0x0,54⟩,
  ⟨[17,15,7],0x6,0x0,55⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,15,8],0x6,0x0,56⟩,
  ⟨[17,15,9],0x6,0x0,57⟩,
  ⟨[17,15,10],0x5,0x0,58⟩,
  ⟨[17,15,11],0x5,0x0,59⟩,
  ⟨[17,15,12],0x5,0x0,60⟩,
  ⟨[17,15,13],0x5,0x0,61⟩,
  ⟨[17,15,14],0x4,0x0,62⟩,
  ⟨[17,15,15],0x4,0x0,63⟩,
  ⟨[17,16,6],0x6,0x0,64⟩,
  ⟨[17,16,7],0x6,0x0,65⟩,
  ⟨[17,16,8],0x6,0x0,66⟩,
  ⟨[17,16,9],0x5,0x0,67⟩,
  ⟨[17,16,10],0x5,0x0,68⟩,
  ⟨[17,16,11],0x5,0x0,69⟩,
  ⟨[17,16,12],0x5,0x0,70⟩,
  ⟨[17,16,13],0x4,0x0,71⟩]
def gateData24 : Array RowGate := #[
  ⟨[17,16,14],0x4,0x0,72⟩,
  ⟨[17,16,15],0x4,0x0,73⟩,
  ⟨[17,17,5],0x6,0x0,75⟩,
  ⟨[17,17,6],0x6,0x0,76⟩,
  ⟨[17,17,7],0x6,0x0,77⟩,
  ⟨[17,17,8],0x5,0x0,78⟩,
  ⟨[17,17,9],0x5,0x0,79⟩,
  ⟨[17,17,10],0x5,0x0,80⟩,
  ⟨[17,17,11],0x5,0x0,81⟩,
  ⟨[17,17,12],0x4,0x0,82⟩,
  ⟨[17,17,13],0x4,0x0,83⟩,
  ⟨[17,17,14],0x4,0x0,84⟩,
  ⟨[18,10,9],0x7,0x0,26⟩,
  ⟨[18,10,10],0x6,0x0,27⟩,
  ⟨[18,11,8],0x7,0x0,28⟩,
  ⟨[18,11,9],0x6,0x0,29⟩]
def gateData25 : Array RowGate := #[
  ⟨[18,11,10],0x6,0x0,30⟩,
  ⟨[18,11,11],0x6,0x0,31⟩,
  ⟨[18,12,7],0x7,0x0,32⟩,
  ⟨[18,12,8],0x6,0x0,33⟩,
  ⟨[18,12,9],0x6,0x0,34⟩,
  ⟨[18,12,10],0x6,0x0,35⟩,
  ⟨[18,12,11],0x6,0x0,36⟩,
  ⟨[18,12,12],0x5,0x0,37⟩,
  ⟨[18,13,7],0x6,0x0,38⟩,
  ⟨[18,13,8],0x6,0x0,39⟩,
  ⟨[18,13,9],0x6,0x0,40⟩,
  ⟨[18,13,10],0x6,0x0,41⟩,
  ⟨[18,13,11],0x5,0x0,42⟩,
  ⟨[18,13,12],0x5,0x0,43⟩,
  ⟨[18,13,13],0x5,0x0,44⟩,
  ⟨[18,14,6],0x6,0x0,45⟩]
def gateData26 : Array RowGate := #[
  ⟨[18,14,7],0x6,0x0,46⟩,
  ⟨[18,14,8],0x6,0x0,47⟩,
  ⟨[18,14,9],0x6,0x0,48⟩,
  ⟨[18,14,10],0x5,0x0,49⟩,
  ⟨[18,14,11],0x5,0x0,50⟩,
  ⟨[18,14,12],0x5,0x0,51⟩,
  ⟨[18,14,13],0x5,0x0,52⟩,
  ⟨[18,14,14],0x4,0x0,53⟩,
  ⟨[18,15,6],0x6,0x0,54⟩,
  ⟨[18,15,7],0x6,0x0,55⟩,
  ⟨[18,15,8],0x6,0x0,56⟩,
  ⟨[18,15,9],0x5,0x0,57⟩,
  ⟨[18,15,10],0x5,0x0,58⟩,
  ⟨[18,15,11],0x5,0x0,59⟩,
  ⟨[18,15,12],0x5,0x0,60⟩,
  ⟨[18,15,13],0x4,0x0,61⟩]
def gateData27 : Array RowGate := #[
  ⟨[18,16,6],0x6,0x0,64⟩,
  ⟨[18,16,7],0x6,0x0,65⟩,
  ⟨[18,16,8],0x5,0x0,66⟩,
  ⟨[18,16,9],0x5,0x0,67⟩,
  ⟨[18,16,10],0x5,0x0,68⟩,
  ⟨[18,16,11],0x5,0x0,69⟩,
  ⟨[18,16,12],0x4,0x0,70⟩,
  ⟨[18,17,5],0x6,0x0,75⟩,
  ⟨[18,17,6],0x6,0x0,76⟩,
  ⟨[18,17,7],0x5,0x0,77⟩,
  ⟨[18,17,8],0x5,0x0,78⟩,
  ⟨[18,17,9],0x5,0x0,79⟩,
  ⟨[18,17,10],0x5,0x0,80⟩,
  ⟨[18,17,11],0x4,0x0,81⟩,
  ⟨[18,18,5],0x6,0x0,88⟩,
  ⟨[18,18,6],0x5,0x0,89⟩]
def gateData28 : Array RowGate := #[
  ⟨[18,18,7],0x5,0x0,90⟩,
  ⟨[18,18,8],0x5,0x0,91⟩,
  ⟨[18,18,9],0x5,0x0,92⟩,
  ⟨[18,18,10],0x4,0x0,93⟩,
  ⟨[19,10,9],0x6,0x0,26⟩,
  ⟨[19,10,10],0x6,0x0,27⟩,
  ⟨[19,11,8],0x6,0x0,28⟩,
  ⟨[19,11,9],0x6,0x0,29⟩,
  ⟨[19,11,10],0x6,0x0,30⟩,
  ⟨[19,11,11],0x6,0x0,31⟩,
  ⟨[19,12,7],0x6,0x0,32⟩,
  ⟨[19,12,8],0x6,0x0,33⟩,
  ⟨[19,12,9],0x6,0x0,34⟩,
  ⟨[19,12,10],0x6,0x0,35⟩,
  ⟨[19,12,11],0x5,0x0,36⟩,
  ⟨[19,12,12],0x5,0x0,37⟩]
def gateData29 : Array RowGate := #[
  ⟨[19,13,7],0x6,0x0,38⟩,
  ⟨[19,13,8],0x6,0x0,39⟩,
  ⟨[19,13,9],0x6,0x0,40⟩,
  ⟨[19,13,10],0x5,0x0,41⟩,
  ⟨[19,13,11],0x5,0x0,42⟩,
  ⟨[19,13,12],0x5,0x0,43⟩,
  ⟨[19,14,6],0x6,0x0,45⟩,
  ⟨[19,14,7],0x6,0x0,46⟩,
  ⟨[19,14,8],0x6,0x0,47⟩,
  ⟨[19,14,9],0x5,0x0,48⟩,
  ⟨[19,14,10],0x5,0x0,49⟩,
  ⟨[19,14,11],0x5,0x0,50⟩,
  ⟨[19,15,6],0x6,0x0,54⟩,
  ⟨[19,15,7],0x6,0x0,55⟩,
  ⟨[19,15,8],0x5,0x0,56⟩,
  ⟨[19,15,9],0x5,0x0,57⟩]
def gateData30 : Array RowGate := #[
  ⟨[19,15,10],0x5,0x0,58⟩,
  ⟨[19,16,6],0x6,0x0,64⟩,
  ⟨[19,16,7],0x5,0x0,65⟩,
  ⟨[19,16,8],0x5,0x0,66⟩,
  ⟨[19,16,9],0x5,0x0,67⟩,
  ⟨[19,17,5],0x6,0x0,75⟩,
  ⟨[19,17,6],0x5,0x0,76⟩,
  ⟨[19,17,7],0x5,0x0,77⟩,
  ⟨[19,17,8],0x5,0x0,78⟩,
  ⟨[19,18,5],0x5,0x0,88⟩,
  ⟨[19,18,6],0x5,0x0,89⟩,
  ⟨[19,18,7],0x5,0x0,90⟩,
  ⟨[19,19,5],0x5,0x0,102⟩,
  ⟨[19,19,6],0x5,0x0,103⟩,
  ⟨[20,10,9],0x6,0x0,26⟩,
  ⟨[20,10,10],0x6,0x0,27⟩]
def gateData31 : Array RowGate := #[
  ⟨[20,11,8],0x6,0x0,28⟩,
  ⟨[20,11,9],0x6,0x0,29⟩,
  ⟨[20,11,10],0x6,0x0,30⟩,
  ⟨[20,11,11],0x5,0x0,31⟩,
  ⟨[20,12,7],0x6,0x0,32⟩,
  ⟨[20,12,8],0x6,0x0,33⟩,
  ⟨[20,12,9],0x6,0x0,34⟩,
  ⟨[20,12,10],0x5,0x0,35⟩,
  ⟨[20,13,7],0x6,0x0,38⟩,
  ⟨[20,13,8],0x6,0x0,39⟩,
  ⟨[20,13,9],0x5,0x0,40⟩,
  ⟨[20,14,6],0x6,0x0,45⟩,
  ⟨[20,14,7],0x6,0x0,46⟩,
  ⟨[20,14,8],0x5,0x0,47⟩,
  ⟨[20,15,6],0x6,0x0,54⟩,
  ⟨[20,15,7],0x5,0x0,55⟩]
def gateData32 : Array RowGate := #[
  ⟨[20,16,6],0x5,0x0,64⟩,
  ⟨[20,17,5],0x5,0x0,75⟩,
  ⟨[21,10,9],0x6,0x0,26⟩,
  ⟨[21,11,8],0x6,0x0,28⟩,
  ⟨[21,12,7],0x6,0x0,32⟩,
  ⟨[10,10,10,9],0x3148,0x110441100000000000000000000000000000000000000000000000000000000003604411044110000000000000000000000000000000000000000000000000000401004010040100401,184⟩,
  ⟨[10,10,10,10],0x3147,0x360441100000000000000000000000000000000000000000000000000000000003604411044110000000000000000000000000000000000000000000000000000001004010040100401,185⟩,
  ⟨[11,10,10,9],0x2107,0x581600000000000000000000000000000000000000000000000000000000000004411044160000000000000000000000000000000000000000000000000000001004010040100401,184⟩,
  ⟨[11,10,10,10],0x2107,0xf41600000000000000000000000000000000000000000000000000000000000004411044110000000000000000000000000000000000000000000000000000001004010040100401,185⟩,
  ⟨[11,11,10,9],0x2107,0xf41600000000000000000000000000000000000000000000000000000000000004411044110000000000000000000000000000000000000000000000000000001004010040100401,186⟩,
  ⟨[11,11,10,10],0x1107,0x1600000000000000000000000000000000000000000000000000000000000004411044110000000000000000000000000000000000000000000000000000001004010040100401,187⟩,
  ⟨[11,11,11,8],0x2107,0x581600000000000000000000000000000000000000000000000000000000000004411044110000000000000000000000000000000000000000000000000000001004010040100401,188⟩,
  ⟨[11,11,11,9],0x1107,0x160000000000000000000000000000000000000000000000000000000000000d811044110000000000000000000000000000000000000000000000000000013004010040100401,189⟩,
  ⟨[11,11,11,10],0x1107,0x160000000000000000000000000000000000000000000000000000000000000d811044110000000000000000000000000000000000000000000000000000054004010040100401,190⟩,
  ⟨[11,11,11,11],0xc6,0x3604411000000000000000000000000000000000000000000000000000000004c010040100401,191⟩,
  ⟨[12,10,10,9],0x1107,0x3b00000000000000000000000000000000000000000000000000000000000005816058160000000000000000000000000000000000000000000000000000013004010040100401,184⟩]
def gateData33 : Array RowGate := #[
  ⟨[12,10,10,10],0x1107,0x3b0000000000000000000000000000000000000000000000000000000000000441605816000000000000000000000000000000000000000000000000000000104c010040100401,185⟩,
  ⟨[12,11,10,9],0x1107,0x3b00000000000000000000000000000000000000000000000000000000000004416058160000000000000000000000000000000000000000000000000000001004010040100401,186⟩,
  ⟨[12,11,10,10],0x1107,0x1600000000000000000000000000000000000000000000000000000000000004411058160000000000000000000000000000000000000000000000000000001004010040100401,187⟩,
  ⟨[12,11,11,8],0x2106,0x583b00000000000000000000000000000000000000000000000000000000000004416058160000000000000000000000000000000000000000000000000000000004010040100401,188⟩,
  ⟨[12,11,11,9],0x1107,0x160000000000000000000000000000000000000000000000000000000000000f411058160000000000000000000000000000000000000000000000000000013004010040100401,189⟩,
  ⟨[12,11,11,10],0xc6,0x11044160000000000000000000000000000000000000000000000000000000004010040100401,190⟩,
  ⟨[12,11,11,11],0xc5,0x36044110000000000000000000000000000000000000000000000000000000000010040100401,191⟩,
  ⟨[12,12,10,9],0x1107,0x1600000000000000000000000000000000000000000000000000000000000004411058160000000000000000000000000000000000000000000000000000001004010040100401,192⟩,
  ⟨[12,12,10,10],0xc6,0x11044160000000000000000000000000000000000000000000000000000000004010040100401,193⟩,
  ⟨[12,12,11,8],0x2106,0xf41600000000000000000000000000000000000000000000000000000000000004411058160000000000000000000000000000000000000000000000000000000004010040100401,194⟩,
  ⟨[12,12,11,9],0xc6,0x11044160000000000000000000000000000000000000000000000000000000004010040100401,195⟩,
  ⟨[12,12,11,10],0xc5,0x11044110000000000000000000000000000000000000000000000000000000000010040100401,196⟩,
  ⟨[12,12,11,11],0xc5,0x36044110000000000000000000000000000000000000000000000000000000000130040100401,197⟩,
  ⟨[12,12,12,7],0x1107,0x1600000000000000000000000000000000000000000000000000000000000004411058160000000000000000000000000000000000000000000000000000001004010040100401,198⟩,
  ⟨[12,12,12,8],0xc6,0x11044160000000000000000000000000000000000000000000000000000000004010040100401,199⟩,
  ⟨[12,12,12,9],0xc5,0x11044110000000000000000000000000000000000000000000000000000000000010040100401,200⟩]
def gateData34 : Array RowGate := #[
  ⟨[12,12,12,10],0xc5,0x36044110000000000000000000000000000000000000000000000000000000000130040100401,201⟩,
  ⟨[12,12,12,11],0x4,0x40100401,202⟩,
  ⟨[12,12,12,12],0x4,0x4c0100401,203⟩,
  ⟨[13,10,10,9],0x1107,0x3b00000000000000000000000000000000000000000000000000000000000005816058160000000000000000000000000000000000000000000000000000013004010040100401,184⟩,
  ⟨[13,10,10,10],0x1107,0x3b0000000000000000000000000000000000000000000000000000000000000f41605816000000000000000000000000000000000000000000000000000001304c010040100401,185⟩,
  ⟨[13,11,10,9],0x1107,0x3b0000000000000000000000000000000000000000000000000000000000000f416058160000000000000000000000000000000000000000000000000000054004010040100401,186⟩,
  ⟨[13,11,10,10],0x5,0x10040100401,187⟩,
  ⟨[13,11,11,8],0x1107,0x3b0000000000000000000000000000000000000000000000000000000000000f416058160000000000000000000000000000000000000000000000000000013004010040100401,188⟩,
  ⟨[13,11,11,9],0x5,0x10040100401,189⟩,
  ⟨[13,11,11,10],0x5,0x10040100401,190⟩,
  ⟨[13,11,11,11],0x4,0x40100401,191⟩,
  ⟨[13,12,10,9],0x5,0x10040100401,192⟩,
  ⟨[13,12,10,10],0x5,0x10040100401,193⟩,
  ⟨[13,12,11,8],0x5,0x10040100401,194⟩,
  ⟨[13,12,11,9],0x5,0x10040100401,195⟩,
  ⟨[13,12,11,10],0x4,0x40100401,196⟩]
def gateData35 : Array RowGate := #[
  ⟨[13,12,11,11],0x4,0x40100401,197⟩,
  ⟨[13,12,12,7],0x5,0x10040100401,198⟩,
  ⟨[13,12,12,8],0x5,0x10040100401,199⟩,
  ⟨[13,12,12,9],0x4,0x40100401,200⟩,
  ⟨[13,12,12,10],0x4,0x40100401,201⟩,
  ⟨[13,12,12,11],0x4,0x40100401,202⟩,
  ⟨[13,12,12,12],0x4,0x4c0100401,203⟩,
  ⟨[13,13,10,9],0x5,0x10040100401,204⟩,
  ⟨[13,13,10,10],0x4,0x40100401,205⟩,
  ⟨[13,13,11,8],0x5,0x10040100401,206⟩,
  ⟨[13,13,11,9],0x4,0x40100401,207⟩,
  ⟨[13,13,11,10],0x4,0x40100401,208⟩,
  ⟨[13,13,11,11],0x4,0x40100401,209⟩,
  ⟨[13,13,12,7],0x5,0x10040100401,210⟩,
  ⟨[13,13,12,8],0x4,0x40100401,211⟩,
  ⟨[13,13,12,9],0x4,0x40100401,212⟩]
def gateData36 : Array RowGate := #[
  ⟨[13,13,12,10],0x4,0x40100401,213⟩,
  ⟨[13,13,12,11],0x4,0x40100401,214⟩,
  ⟨[13,13,12,12],0x4,0x4c0100401,215⟩,
  ⟨[13,13,13,7],0x4,0x40100401,216⟩,
  ⟨[13,13,13,8],0x4,0x40100401,217⟩,
  ⟨[13,13,13,9],0x4,0x40100401,218⟩,
  ⟨[13,13,13,10],0x4,0x40100401,219⟩,
  ⟨[13,13,13,11],0x4,0x4c0100401,220⟩,
  ⟨[13,13,13,12],0x3,0x100401,221⟩,
  ⟨[13,13,13,13],0x3,0x100401,222⟩,
  ⟨[14,10,10,9],0x5,0x10040100401,184⟩,
  ⟨[14,10,10,10],0x5,0x10040100401,185⟩,
  ⟨[14,11,10,9],0x5,0x10040100401,186⟩,
  ⟨[14,11,10,10],0x5,0x10040100401,187⟩,
  ⟨[14,11,11,8],0x5,0x10040100401,188⟩,
  ⟨[14,11,11,9],0x5,0x10040100401,189⟩]
def gateData37 : Array RowGate := #[
  ⟨[14,11,11,10],0x4,0x40100401,190⟩,
  ⟨[14,11,11,11],0x4,0x40100401,191⟩,
  ⟨[14,12,10,9],0x5,0x10040100401,192⟩,
  ⟨[14,12,10,10],0x4,0x40100401,193⟩,
  ⟨[14,12,11,8],0x5,0x10040100401,194⟩,
  ⟨[14,12,11,9],0x4,0x40100401,195⟩,
  ⟨[14,12,11,10],0x4,0x40100401,196⟩,
  ⟨[14,12,11,11],0x4,0x40100401,197⟩,
  ⟨[14,12,12,7],0x5,0x10040100401,198⟩,
  ⟨[14,12,12,8],0x4,0x40100401,199⟩,
  ⟨[14,12,12,9],0x4,0x40100401,200⟩,
  ⟨[14,12,12,10],0x4,0x40100401,201⟩,
  ⟨[14,12,12,11],0x4,0x4c0100401,202⟩,
  ⟨[14,12,12,12],0x4,0x4c0100401,203⟩,
  ⟨[14,13,10,9],0x4,0x40100401,204⟩,
  ⟨[14,13,10,10],0x4,0x40100401,205⟩]
def gateData38 : Array RowGate := #[
  ⟨[14,13,11,8],0x4,0x40100401,206⟩,
  ⟨[14,13,11,9],0x4,0x40100401,207⟩,
  ⟨[14,13,11,10],0x4,0x40100401,208⟩,
  ⟨[14,13,11,11],0x4,0x4c0100401,209⟩,
  ⟨[14,13,12,7],0x4,0x40100401,210⟩,
  ⟨[14,13,12,8],0x4,0x40100401,211⟩,
  ⟨[14,13,12,9],0x4,0x40100401,212⟩,
  ⟨[14,13,12,10],0x4,0x40100401,213⟩,
  ⟨[14,13,12,11],0x4,0x40100401,214⟩,
  ⟨[14,13,12,12],0x3,0x100401,215⟩,
  ⟨[14,13,13,7],0x4,0x40100401,216⟩,
  ⟨[14,13,13,8],0x4,0x40100401,217⟩,
  ⟨[14,13,13,9],0x4,0x4c0100401,218⟩,
  ⟨[14,13,13,10],0x4,0x40100401,219⟩,
  ⟨[14,13,13,11],0x3,0x100401,220⟩,
  ⟨[14,13,13,12],0x3,0x100401,221⟩]
def gateData39 : Array RowGate := #[
  ⟨[14,13,13,13],0x3,0x100401,222⟩,
  ⟨[14,14,10,9],0x4,0x40100401,223⟩,
  ⟨[14,14,10,10],0x4,0x40100401,224⟩,
  ⟨[14,14,11,8],0x4,0x40100401,225⟩,
  ⟨[14,14,11,9],0x4,0x40100401,226⟩,
  ⟨[14,14,11,10],0x4,0x40100401,227⟩,
  ⟨[14,14,11,11],0x4,0x40100401,228⟩,
  ⟨[14,14,12,7],0x4,0x40100401,229⟩,
  ⟨[14,14,12,8],0x4,0x40100401,230⟩,
  ⟨[14,14,12,9],0x4,0x40100401,231⟩,
  ⟨[14,14,12,10],0x4,0x40100401,232⟩,
  ⟨[14,14,12,11],0x3,0x100401,233⟩,
  ⟨[14,14,12,12],0x3,0x100401,234⟩,
  ⟨[14,14,13,7],0x4,0x40100401,235⟩,
  ⟨[14,14,13,8],0x4,0x40100401,236⟩,
  ⟨[14,14,13,9],0x4,0x40100401,237⟩]
def gateData40 : Array RowGate := #[
  ⟨[14,14,13,10],0x3,0x100401,238⟩,
  ⟨[14,14,13,11],0x3,0x100401,239⟩,
  ⟨[14,14,13,12],0x3,0x100401,240⟩,
  ⟨[14,14,13,13],0x3,0x1300401,241⟩,
  ⟨[14,14,14,6],0x4,0x40100401,242⟩,
  ⟨[14,14,14,7],0x4,0x40100401,243⟩,
  ⟨[14,14,14,8],0x4,0x40100401,244⟩,
  ⟨[14,14,14,9],0x3,0x100401,245⟩,
  ⟨[14,14,14,10],0x3,0x100401,246⟩,
  ⟨[14,14,14,11],0x3,0x100401,247⟩,
  ⟨[14,14,14,12],0x3,0x1300401,248⟩,
  ⟨[15,10,10,9],0x5,0x10040100401,184⟩,
  ⟨[15,10,10,10],0x5,0x10040100401,185⟩,
  ⟨[15,11,10,9],0x5,0x10040100401,186⟩,
  ⟨[15,11,10,10],0x4,0x40100401,187⟩,
  ⟨[15,11,11,8],0x5,0x10040100401,188⟩]
def gateData41 : Array RowGate := #[
  ⟨[15,11,11,9],0x4,0x40100401,189⟩,
  ⟨[15,11,11,10],0x4,0x40100401,190⟩,
  ⟨[15,11,11,11],0x4,0x40100401,191⟩,
  ⟨[15,12,10,9],0x4,0x40100401,192⟩,
  ⟨[15,12,10,10],0x4,0x40100401,193⟩,
  ⟨[15,12,11,8],0x4,0x40100401,194⟩,
  ⟨[15,12,11,9],0x4,0x40100401,195⟩,
  ⟨[15,12,11,10],0x4,0x40100401,196⟩,
  ⟨[15,12,11,11],0x4,0x40100401,197⟩,
  ⟨[15,12,12,7],0x4,0x40100401,198⟩,
  ⟨[15,12,12,8],0x4,0x40100401,199⟩,
  ⟨[15,12,12,9],0x4,0x40100401,200⟩,
  ⟨[15,12,12,10],0x4,0x40100401,201⟩,
  ⟨[15,12,12,11],0x4,0x4c0100401,202⟩,
  ⟨[15,12,12,12],0x3,0x100401,203⟩,
  ⟨[15,13,10,9],0x4,0x40100401,204⟩]
def gateData42 : Array RowGate := #[
  ⟨[15,13,10,10],0x4,0x40100401,205⟩,
  ⟨[15,13,11,8],0x4,0x40100401,206⟩,
  ⟨[15,13,11,9],0x4,0x40100401,207⟩,
  ⟨[15,13,11,10],0x4,0x40100401,208⟩,
  ⟨[15,13,11,11],0x4,0x4c0100401,209⟩,
  ⟨[15,13,12,7],0x4,0x40100401,210⟩,
  ⟨[15,13,12,8],0x4,0x40100401,211⟩,
  ⟨[15,13,12,9],0x4,0x40100401,212⟩,
  ⟨[15,13,12,10],0x4,0x40100401,213⟩,
  ⟨[15,13,12,11],0x3,0x100401,214⟩,
  ⟨[15,13,12,12],0x3,0x1300401,215⟩,
  ⟨[15,13,13,7],0x4,0x40100401,216⟩,
  ⟨[15,13,13,8],0x4,0x40100401,217⟩,
  ⟨[15,13,13,9],0x4,0x4c0100401,218⟩,
  ⟨[15,13,13,10],0x3,0x100401,219⟩,
  ⟨[15,13,13,11],0x3,0x100401,220⟩]
def gateData43 : Array RowGate := #[
  ⟨[15,14,10,9],0x4,0x40100401,223⟩,
  ⟨[15,14,10,10],0x4,0x40100401,224⟩,
  ⟨[15,14,11,8],0x4,0x40100401,225⟩,
  ⟨[15,14,11,9],0x4,0x40100401,226⟩,
  ⟨[15,14,11,10],0x4,0x40100401,227⟩,
  ⟨[15,14,11,11],0x3,0x100401,228⟩,
  ⟨[15,14,12,7],0x4,0x40100401,229⟩,
  ⟨[15,14,12,8],0x4,0x40100401,230⟩,
  ⟨[15,14,12,9],0x4,0x40100401,231⟩,
  ⟨[15,14,12,10],0x3,0x100401,232⟩,
  ⟨[15,14,12,11],0x3,0x100401,233⟩,
  ⟨[15,14,13,7],0x4,0x40100401,235⟩,
  ⟨[15,14,13,8],0x4,0x40100401,236⟩,
  ⟨[15,14,13,9],0x3,0x100401,237⟩,
  ⟨[15,14,13,10],0x3,0x100401,238⟩,
  ⟨[15,14,14,6],0x4,0x40100401,242⟩]
def gateData44 : Array RowGate := #[
  ⟨[15,14,14,7],0x4,0x40100401,243⟩,
  ⟨[15,14,14,8],0x3,0x100401,244⟩,
  ⟨[15,14,14,9],0x3,0x100401,245⟩,
  ⟨[15,15,10,9],0x4,0x40100401,251⟩,
  ⟨[15,15,10,10],0x4,0x40100401,252⟩,
  ⟨[15,15,11,8],0x4,0x40100401,253⟩,
  ⟨[15,15,11,9],0x4,0x40100401,254⟩,
  ⟨[15,15,11,10],0x3,0x100401,255⟩,
  ⟨[15,15,11,11],0x3,0x100401,256⟩,
  ⟨[15,15,12,7],0x4,0x40100401,257⟩,
  ⟨[15,15,12,8],0x4,0x40100401,258⟩,
  ⟨[15,15,12,9],0x3,0x100401,259⟩,
  ⟨[15,15,12,10],0x3,0x100401,260⟩,
  ⟨[15,15,13,7],0x4,0x40100401,263⟩,
  ⟨[15,15,13,8],0x3,0x100401,264⟩,
  ⟨[15,15,13,9],0x3,0x100401,265⟩]
def gateData45 : Array RowGate := #[
  ⟨[15,15,14,6],0x4,0x40100401,270⟩,
  ⟨[15,15,14,7],0x3,0x100401,271⟩,
  ⟨[15,15,14,8],0x3,0x100401,272⟩,
  ⟨[15,15,15,6],0x3,0x100401,279⟩,
  ⟨[15,15,15,7],0x3,0x100401,280⟩,
  ⟨[16,10,10,9],0x5,0x10040100401,184⟩,
  ⟨[16,10,10,10],0x4,0x40100401,185⟩,
  ⟨[16,11,10,9],0x4,0x40100401,186⟩,
  ⟨[16,11,10,10],0x4,0x40100401,187⟩,
  ⟨[16,11,11,8],0x4,0x40100401,188⟩,
  ⟨[16,11,11,9],0x4,0x40100401,189⟩,
  ⟨[16,11,11,10],0x4,0x40100401,190⟩,
  ⟨[16,11,11,11],0x4,0x40100401,191⟩,
  ⟨[16,12,10,9],0x4,0x40100401,192⟩,
  ⟨[16,12,10,10],0x4,0x40100401,193⟩,
  ⟨[16,12,11,8],0x4,0x40100401,194⟩]
def gateData46 : Array RowGate := #[
  ⟨[16,12,11,9],0x4,0x40100401,195⟩,
  ⟨[16,12,11,10],0x4,0x40100401,196⟩,
  ⟨[16,12,11,11],0x4,0x40100401,197⟩,
  ⟨[16,12,12,7],0x4,0x40100401,198⟩,
  ⟨[16,12,12,8],0x4,0x40100401,199⟩,
  ⟨[16,12,12,9],0x4,0x40100401,200⟩,
  ⟨[16,12,12,10],0x4,0x40100401,201⟩,
  ⟨[16,13,10,9],0x4,0x40100401,204⟩,
  ⟨[16,13,10,10],0x4,0x40100401,205⟩,
  ⟨[16,13,11,8],0x4,0x40100401,206⟩,
  ⟨[16,13,11,9],0x4,0x40100401,207⟩,
  ⟨[16,13,11,10],0x4,0x40100401,208⟩,
  ⟨[16,13,12,7],0x4,0x40100401,210⟩,
  ⟨[16,13,12,8],0x4,0x40100401,211⟩,
  ⟨[16,13,12,9],0x4,0x40100401,212⟩,
  ⟨[16,13,13,7],0x4,0x40100401,216⟩]
def gateData47 : Array RowGate := #[
  ⟨[16,13,13,8],0x4,0x40100401,217⟩,
  ⟨[16,14,10,9],0x4,0x40100401,223⟩,
  ⟨[16,14,10,10],0x4,0x40100401,224⟩,
  ⟨[16,14,11,8],0x4,0x40100401,225⟩,
  ⟨[16,14,11,9],0x4,0x40100401,226⟩,
  ⟨[16,14,12,7],0x4,0x40100401,229⟩,
  ⟨[16,14,12,8],0x4,0x40100401,230⟩,
  ⟨[16,14,13,7],0x4,0x40100401,235⟩,
  ⟨[16,14,14,6],0x4,0x40100401,242⟩,
  ⟨[16,15,10,9],0x4,0x40100401,251⟩,
  ⟨[16,15,11,8],0x4,0x40100401,253⟩,
  ⟨[16,15,12,7],0x4,0x40100401,257⟩,
  ⟨[17,10,10,9],0x4,0x40100401,184⟩,
  ⟨[17,10,10,10],0x4,0x40100401,185⟩,
  ⟨[17,11,10,9],0x4,0x40100401,186⟩,
  ⟨[17,11,10,10],0x4,0x40100401,187⟩]
def gateData48 : Array RowGate := #[
  ⟨[17,11,11,8],0x4,0x40100401,188⟩,
  ⟨[17,11,11,9],0x4,0x40100401,189⟩,
  ⟨[17,12,10,9],0x4,0x40100401,192⟩,
  ⟨[17,12,11,8],0x4,0x40100401,194⟩,
  ⟨[17,12,12,7],0x4,0x40100401,198⟩,
  ⟨[10,10,10,10,9],0x44,0x5300000000000000000000000000000000000000000000000000000000000004c0100401,517⟩,
  ⟨[10,10,10,10,10],0x84,0x1785300000000000000000000000000000000000000000000000000000000000004c0100401,518⟩,
  ⟨[11,10,10,10,9],0x4,0x4c0100401,517⟩,
  ⟨[11,10,10,10,10],0x3,0x100401,518⟩,
  ⟨[11,11,10,10,9],0x3,0x100401,519⟩,
  ⟨[11,11,10,10,10],0x3,0x100401,520⟩,
  ⟨[11,11,11,10,9],0x3,0x100401,521⟩,
  ⟨[11,11,11,10,10],0x3,0x1300401,522⟩,
  ⟨[11,11,11,11,8],0x3,0x100401,523⟩,
  ⟨[11,11,11,11,9],0x3,0x1300401,524⟩,
  ⟨[11,11,11,11,10],0x3,0x1300401,525⟩]
def gateData49 : Array RowGate := #[
  ⟨[11,11,11,11,11],0x3,0x1300401,526⟩,
  ⟨[12,10,10,10,9],0x3,0x100401,517⟩,
  ⟨[12,10,10,10,10],0x3,0x100401,518⟩,
  ⟨[12,11,10,10,9],0x3,0x1300401,519⟩,
  ⟨[12,11,10,10,10],0x3,0x100401,520⟩,
  ⟨[12,11,11,10,9],0x3,0x100401,521⟩,
  ⟨[12,11,11,10,10],0x3,0x1300401,522⟩,
  ⟨[12,11,11,11,8],0x3,0x100401,523⟩,
  ⟨[12,11,11,11,9],0x3,0x1300401,524⟩,
  ⟨[12,11,11,11,10],0x3,0x1300401,525⟩,
  ⟨[12,11,11,11,11],0x3,0x1300401,526⟩,
  ⟨[12,12,10,10,9],0x3,0x1300401,527⟩,
  ⟨[12,12,10,10,10],0x3,0x1300401,528⟩,
  ⟨[12,12,11,10,9],0x3,0x1300401,529⟩,
  ⟨[12,12,11,10,10],0x3,0x1300401,530⟩,
  ⟨[12,12,11,11,8],0x3,0x100401,531⟩]
def gateData50 : Array RowGate := #[
  ⟨[12,12,11,11,9],0x3,0x1300401,532⟩,
  ⟨[12,12,11,11,10],0x3,0x1300401,533⟩,
  ⟨[12,12,11,11,11],0x2,0x401,534⟩,
  ⟨[12,12,12,10,9],0x3,0x1300401,535⟩,
  ⟨[12,12,12,10,10],0x3,0x1300401,536⟩,
  ⟨[12,12,12,11,8],0x3,0x100401,537⟩,
  ⟨[12,12,12,11,9],0x3,0x1300401,538⟩,
  ⟨[12,12,12,11,10],0x2,0x401,539⟩,
  ⟨[12,12,12,11,11],0x2,0x401,540⟩,
  ⟨[12,12,12,12,7],0x3,0x1300401,541⟩,
  ⟨[12,12,12,12,8],0x3,0x1300401,542⟩,
  ⟨[12,12,12,12,9],0x2,0x401,543⟩,
  ⟨[12,12,12,12,10],0x2,0x401,544⟩,
  ⟨[13,10,10,10,9],0x3,0x100401,517⟩,
  ⟨[13,10,10,10,10],0x3,0x100401,518⟩,
  ⟨[13,11,10,10,9],0x3,0x1300401,519⟩]
def gateData51 : Array RowGate := #[
  ⟨[13,11,10,10,10],0x3,0x1300401,520⟩,
  ⟨[13,11,11,10,9],0x3,0x1300401,521⟩,
  ⟨[13,11,11,10,10],0x3,0x1300401,522⟩,
  ⟨[13,11,11,11,8],0x3,0x1300401,523⟩,
  ⟨[13,11,11,11,9],0x3,0x1300401,524⟩,
  ⟨[13,11,11,11,10],0x3,0x1300401,525⟩,
  ⟨[13,12,10,10,9],0x3,0x1300401,527⟩,
  ⟨[13,12,10,10,10],0x3,0x1300401,528⟩,
  ⟨[13,12,11,10,9],0x3,0x1300401,529⟩,
  ⟨[13,12,11,10,10],0x3,0x1300401,530⟩,
  ⟨[13,12,11,11,8],0x3,0x100401,531⟩,
  ⟨[13,12,11,11,9],0x3,0x1300401,532⟩,
  ⟨[13,12,12,10,9],0x3,0x1300401,535⟩,
  ⟨[13,12,12,11,8],0x3,0x100401,537⟩,
  ⟨[13,12,12,12,7],0x3,0x1300401,541⟩,
  ⟨[13,13,10,10,9],0x3,0x1300401,547⟩]
def gateData52 : Array RowGate := #[
  ⟨[13,13,10,10,10],0x3,0x1300401,548⟩,
  ⟨[13,13,11,10,9],0x3,0x1300401,549⟩,
  ⟨[13,13,11,11,8],0x3,0x1300401,551⟩,
  ⟨[14,10,10,10,9],0x3,0x100401,517⟩,
  ⟨[14,10,10,10,10],0x3,0x100401,518⟩,
  ⟨[14,11,10,10,9],0x3,0x1300401,519⟩,
  ⟨[10,10,10,10,10,9],0x2,0x4c01,773⟩,
  ⟨[10,10,10,10,10,10],0x2,0x401,774⟩,
  ⟨[11,10,10,10,10,9],0x2,0x4c01,773⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39,gateData40,gateData41,gateData42,gateData43,gateData44,gateData45,gateData46,gateData47,gateData48,gateData49,gateData50,gateData51,gateData52]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 841
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [133,133,133,133,133,133,133,133,2,149,149,149,149,149,149,149,2,162,162,162,162,162,2,172,172,172,172,2,179,179,2,183,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [386,386,386,386,386,75,439,439,439,439,75,485,485,75,513,75,75,75,75,75,75,75,75,75,75,75,3,446,446,446,88,489,489,88,88,88,88,88,88,88,88,88,88,88,3,492,102,102,102,102,102,102,102,102,102,102,102,3,117,117,117,117,117,117,117,117,117,3,134,134,134,134,134,134,134,134,3,150,150,150,150,150,150,3,163,163,163,163,163,3,173,173,173,3,180,180,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [644,644,644,644,242,703,703,242,760,242,242,242,242,242,242,242,242,242,45,720,720,270,270,270,270,270,270,270,270,270,45,308,308,308,308,308,308,308,308,45,357,357,357,357,357,357,45,415,415,415,415,415,45,470,470,470,45,507,507,45,45,45,45,45,45,45,45,45,45,45,45,4,723,279,279,279,279,279,279,279,279,279,54,317,317,317,317,317,317,317,54,366,366,366,366,366,366,54,424,424,424,424,54,476,476,476,54,510,54,54,54,54,54,54,54,54,54,54,54,4,327,327,327,327,327,327,327,64,376,376,376,376,376,64,432,432,432,432,64,481,481,64,512,64,64,64,64,64,64,64,64,64,64,64,4,387,387,387,387,387,76,440,440,440,76,486,486,76,76,76,76,76,76,76,76,76,76,76,4,447,447,447,89,490,89,89,89,89,89,89,89,89,89,89,89,4,493,103,103,103,103,103,103,103,103,103,103,4,118,118,118,118,118,118,118,118,118,4,135,135,135,135,135,135,135,4,151,151,151,151,151,151,4,164,164,164,164,4,174,174,174,4,181,4,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [809,809,541,830,541,541,541,541,541,541,541,198,561,561,561,561,561,561,561,198,600,600,600,600,600,198,665,665,665,665,198,739,739,198,772,198,198,198,198,198,198,198,198,198,32,573,573,573,573,573,573,210,612,612,612,612,612,210,677,677,677,210,748,748,210,210,210,210,210,210,210,210,210,210,32,631,631,631,631,229,694,694,694,229,757,229,229,229,229,229,229,229,229,229,32,713,713,257,763,257,257,257,257,257,257,257,257,257,32,295,295,295,295,295,295,295,295,32,344,344,344,344,344,344,344,32,402,402,402,402,402,32,458,458,458,458,32,500,500,32,516,32,32,32,32,32,32,32,32,32,32,32,5,579,579,579,579,579,579,216,618,618,618,618,216,683,683,683,216,751,216,216,216,216,216,216,216,216,216,38,637,637,637,637,235,699,699,235,759,235,235,235,235,235,235,235,235,235,38,717,717,263,263,263,263,263,263,263,263,263,38,301,301,301,301,301,301,301,301,38,350,350,350,350,350,350,38,408,408,408,408,408,38,464,464,464,38,504,504,38,38,38,38,38,38,38,38,38,38,38,38,5,645,645,645,243,704,704,243,243,243,243,243,243,243,243,243,46,721,271,271,271,271,271,271,271,271,271,46,309,309,309,309,309,309,309,46,358,358,358,358,358,358,46,416,416,416,416,46,471,471,471,46,508,46,46,46,46,46,46,46,46,46,46,46,5,724,280,280,280,280,280,280,280,280,55,318,318,318,318,318,318,318,55,367,367,367,367,367,55,425,425,425,425,55,477,477,55,511,55,55,55,55,55,55,55,55,55,55,55,5,328,328,328,328,328,328,65,377,377,377,377,377,65,433,433,433,65,482,482,65,65,65,65,65,65,65,65,65,65,65,5,388,388,388,388,77,441,441,441,77,487,77,77,77,77,77,77,77,77,77,77,77,5,448,448,90,491,90,90,90,90,90,90,90,90,90,90,5,104,104,104,104,104,104,104,104,104,104,5,119,119,119,119,119,119,119,119,5,136,136,136,136,136,136,136,5,152,152,152,152,152,5,165,165,165,165,5,175,175,5,182,5,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [781,781,781,781,781,523,791,791,791,523,819,819,523,523,523,523,523,523,523,523,188,799,799,799,531,826,531,531,531,531,531,531,531,531,188,834,551,551,551,551,551,551,551,188,590,590,590,590,590,590,188,655,655,655,655,188,729,729,729,188,768,188,188,188,188,188,188,188,188,188,188,28,805,805,537,829,537,537,537,537,537,537,537,194,557,557,557,557,557,557,557,194,596,596,596,596,596,194,661,661,661,661,194,735,735,194,771,194,194,194,194,194,194,194,194,194,28,569,569,569,569,569,569,206,608,608,608,608,608,206,673,673,673,206,745,745,206,206,206,206,206,206,206,206,206,206,28,627,627,627,627,225,690,690,690,225,755,225,225,225,225,225,225,225,225,225,28,709,709,253,762,253,253,253,253,253,253,253,253,253,28,291,291,291,291,291,291,291,291,28,340,340,340,340,340,340,340,28,398,398,398,398,398,28,454,454,454,454,28,496,496,28,515,28,28,28,28,28,28,28,28,28,28,28,6,810,810,542,542,542,542,542,542,542,542,199,562,562,562,562,562,562,199,601,601,601,601,601,199,666,666,666,199,740,740,199,199,199,199,199,199,199,199,199,199,33,574,574,574,574,574,574,211,613,613,613,613,211,678,678,678,211,749,211,211,211,211,211,211,211,211,211,33,632,632,632,632,230,695,695,230,758,230,230,230,230,230,230,230,230,230,33,714,714,258,258,258,258,258,258,258,258,258,33,296,296,296,296,296,296,296,296,33,345,345,345,345,345,345,33,403,403,403,403,403,33,459,459,459,33,501,501,33,33,33,33,33,33,33,33,33,33,33,33,6,580,580,580,580,580,217,619,619,619,619,217,684,684,217,752,217,217,217,217,217,217,217,217,217,39,638,638,638,236,700,700,236,236,236,236,236,236,236,236,236,39,718,264,264,264,264,264,264,264,264,264,39,302,302,302,302,302,302,302,39,351,351,351,351,351,351,39,409,409,409,409,39,465,465,465,39,505,39,39,39,39,39,39,39,39,39,39,39,6,646,646,646,244,705,244,244,244,244,244,244,244,244,244,47,722,272,272,272,272,272,272,272,272,47,310,310,310,310,310,310,310,47,359,359,359,359,359,47,417,417,417,417,47,472,472,47,509,47,47,47,47,47,47,47,47,47,47,47,6,281,281,281,281,281,281,281,281,56,319,319,319,319,319,319,56,368,368,368,368,368,56,426,426,426,56,478,478,56,56,56,56,56,56,56,56,56,56,56,6,329,329,329,329,329,329,66,378,378,378,378,66,434,434,434,66,483,66,66,66,66,66,66,66,66,66,66,66,6,389,389,389,389,78,442,442,78,488,78,78,78,78,78,78,78,78,78,78,6,449,449,91,91,91,91,91,91,91,91,91,91,91,6,105,105,105,105,105,105,105,105,105,6,120,120,120,120,120,120,120,120,6,137,137,137,137,137,137,6,153,153,153,153,153,6,166,166,166,6,176,176,6,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [838,838,773,840,773,773,773,773,773,773,517,775,775,775,775,775,775,517,785,785,785,785,517,813,813,813,517,835,517,517,517,517,517,517,517,517,184,777,777,777,777,777,519,787,787,787,787,519,815,815,519,837,519,519,519,519,519,519,519,519,184,795,795,795,527,822,822,527,527,527,527,527,527,527,527,184,831,547,547,547,547,547,547,547,547,184,586,586,586,586,586,586,184,651,651,651,651,651,184,725,725,725,184,764,764,184,184,184,184,184,184,184,184,184,184,26,779,779,779,779,779,521,789,789,789,521,817,817,521,521,521,521,521,521,521,521,186,797,797,797,529,824,529,529,529,529,529,529,529,529,186,833,549,549,549,549,549,549,549,186,588,588,588,588,588,588,186,653,653,653,653,186,727,727,727,186,766,186,186,186,186,186,186,186,186,186,186,26,803,803,535,828,535,535,535,535,535,535,535,192,555,555,555,555,555,555,555,192,594,594,594,594,594,192,659,659,659,659,192,733,733,192,770,192,192,192,192,192,192,192,192,192,26,567,567,567,567,567,567,204,606,606,606,606,606,204,671,671,671,204,743,743,204,204,204,204,204,204,204,204,204,204,26,625,625,625,625,223,688,688,688,223,753,223,223,223,223,223,223,223,223,223,26,707,707,251,761,251,251,251,251,251,251,251,251,251,26,289,289,289,289,289,289,289,289,26,338,338,338,338,338,338,338,26,396,396,396,396,396,26,452,452,452,452,26,494,494,26,514,26,26,26,26,26,26,26,26,26,26,26,7,782,782,782,782,524,792,792,792,524,820,524,524,524,524,524,524,524,524,189,800,800,532,827,532,532,532,532,532,532,532,189,552,552,552,552,552,552,552,189,591,591,591,591,591,189,656,656,656,656,189,730,730,189,769,189,189,189,189,189,189,189,189,189,29,806,806,538,538,538,538,538,538,538,538,195,558,558,558,558,558,558,195,597,597,597,597,597,195,662,662,662,195,736,736,195,195,195,195,195,195,195,195,195,195,29,570,570,570,570,570,570,207,609,609,609,609,207,674,674,674,207,746,207,207,207,207,207,207,207,207,207,29,628,628,628,628,226,691,691,226,756,226,226,226,226,226,226,226,226,226,29,710,710,254,254,254,254,254,254,254,254,254,29,292,292,292,292,292,292,292,292,29,341,341,341,341,341,341,29,399,399,399,399,399,29,455,455,455,29,497,497,29,29,29,29,29,29,29,29,29,29,29,29,7,811,543,543,543,543,543,543,543,200,563,563,563,563,563,563,200,602,602,602,602,200,667,667,667,200,741,200,200,200,200,200,200,200,200,200,34,575,575,575,575,575,212,614,614,614,614,212,679,679,212,750,212,212,212,212,212,212,212,212,212,34,633,633,633,231,696,696,231,231,231,231,231,231,231,231,231,34,715,259,259,259,259,259,259,259,259,259,34,297,297,297,297,297,297,297,34,346,346,346,346,346,346,34,404,404,404,404,34,460,460,460,34,502,34,34,34,34,34,34,34,34,34,34,34,7,581,581,581,581,581,218,620,620,620,218,685,685,218,218,218,218,218,218,218,218,218,40,639,639,639,237,701,237,237,237,237,237,237,237,237,237,40,719,265,265,265,265,265,265,265,265,40,303,303,303,303,303,303,303,40,352,352,352,352,352,40,410,410,410,410,40,466,466,40,506,40,40,40,40,40,40,40,40,40,40,40,7,647,647,245,706,245,245,245,245,245,245,245,245,48,273,273,273,273,273,273,273,273,48,311,311,311,311,311,311,48,360,360,360,360,360,48,418,418,418,48,473,473,48,48,48,48,48,48,48,48,48,48,48,7,282,282,282,282,282,282,282,57,320,320,320,320,320,320,57,369,369,369,369,57,427,427,427,57,479,57,57,57,57,57,57,57,57,57,57,57,7,330,330,330,330,330,67,379,379,379,379,67,435,435,67,484,67,67,67,67,67,67,67,67,67,67,7,390,390,390,79,443,443,79,79,79,79,79,79,79,79,79,79,79,7,450,92,92,92,92,92,92,92,92,92,92,7,106,106,106,106,106,106,106,106,106,7,121,121,121,121,121,121,121,7,138,138,138,138,138,138,7,154,154,154,154,7,167,167,167,7,177,7,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [839,839,774,774,774,774,774,774,774,518,776,776,776,776,776,518,786,786,786,786,518,814,814,518,836,518,518,518,518,518,518,518,518,185,778,778,778,778,778,520,788,788,788,520,816,816,520,520,520,520,520,520,520,520,185,796,796,796,528,823,528,528,528,528,528,528,528,528,185,832,548,548,548,548,548,548,548,185,587,587,587,587,587,587,185,652,652,652,652,185,726,726,726,185,765,185,185,185,185,185,185,185,185,185,185,27,780,780,780,780,522,790,790,790,522,818,522,522,522,522,522,522,522,522,187,798,798,530,825,530,530,530,530,530,530,530,187,550,550,550,550,550,550,550,187,589,589,589,589,589,187,654,654,654,654,187,728,728,187,767,187,187,187,187,187,187,187,187,187,27,804,804,536,536,536,536,536,536,536,536,193,556,556,556,556,556,556,193,595,595,595,595,595,193,660,660,660,193,734,734,193,193,193,193,193,193,193,193,193,193,27,568,568,568,568,568,568,205,607,607,607,607,205,672,672,672,205,744,205,205,205,205,205,205,205,205,205,27,626,626,626,626,224,689,689,224,754,224,224,224,224,224,224,224,224,224,27,708,708,252,252,252,252,252,252,252,252,252,27,290,290,290,290,290,290,290,290,27,339,339,339,339,339,339,27,397,397,397,397,397,27,453,453,453,27,495,495,27,27,27,27,27,27,27,27,27,27,27,27,8,783,783,783,783,525,793,793,525,821,525,525,525,525,525,525,525,190,801,801,533,533,533,533,533,533,533,533,190,553,553,553,553,553,553,190,592,592,592,592,592,190,657,657,657,190,731,731,190,190,190,190,190,190,190,190,190,190,30,807,539,539,539,539,539,539,539,196,559,559,559,559,559,559,196,598,598,598,598,196,663,663,663,196,737,196,196,196,196,196,196,196,196,196,30,571,571,571,571,571,208,610,610,610,610,208,675,675,208,747,208,208,208,208,208,208,208,208,208,30,629,629,629,227,692,692,227,227,227,227,227,227,227,227,227,30,711,255,255,255,255,255,255,255,255,255,30,293,293,293,293,293,293,293,30,342,342,342,342,342,342,30,400,400,400,400,30,456,456,456,30,498,30,30,30,30,30,30,30,30,30,30,30,8,812,544,544,544,544,544,544,544,201,564,564,564,564,564,201,603,603,603,603,201,668,668,201,742,201,201,201,201,201,201,201,201,201,35,576,576,576,576,576,213,615,615,615,213,680,680,213,213,213,213,213,213,213,213,213,35,634,634,634,232,697,232,232,232,232,232,232,232,232,232,35,716,260,260,260,260,260,260,260,260,35,298,298,298,298,298,298,298,35,347,347,347,347,347,35,405,405,405,405,35,461,461,35,503,35,35,35,35,35,35,35,35,35,35,35,8,582,582,582,582,219,621,621,621,219,686,219,219,219,219,219,219,219,219,219,41,640,640,238,702,238,238,238,238,238,238,238,238,41,266,266,266,266,266,266,266,266,41,304,304,304,304,304,304,41,353,353,353,353,353,41,411,411,411,41,467,467,41,41,41,41,41,41,41,41,41,41,41,8,648,648,246,246,246,246,246,246,246,246,246,49,274,274,274,274,274,274,274,49,312,312,312,312,312,312,49,361,361,361,361,49,419,419,419,49,474,49,49,49,49,49,49,49,49,49,49,49,8,283,283,283,283,283,283,283,58,321,321,321,321,321,58,370,370,370,370,58,428,428,58,480,58,58,58,58,58,58,58,58,58,58,8,331,331,331,331,331,68,380,380,380,68,436,436,68,68,68,68,68,68,68,68,68,68,68,8,391,391,391,80,444,80,80,80,80,80,80,80,80,80,80,8,451,93,93,93,93,93,93,93,93,93,93,8,107,107,107,107,107,107,107,107,8,122,122,122,122,122,122,122,8,139,139,139,139,139,8,155,155,155,155,8,168,168,8,178,8,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [784,784,784,526,794,794,526,526,526,526,526,526,526,526,191,802,534,534,534,534,534,534,534,191,554,554,554,554,554,554,191,593,593,593,593,191,658,658,658,191,732,191,191,191,191,191,191,191,191,191,31,808,540,540,540,540,540,540,540,197,560,560,560,560,560,197,599,599,599,599,197,664,664,197,738,197,197,197,197,197,197,197,197,197,31,572,572,572,572,572,209,611,611,611,209,676,676,209,209,209,209,209,209,209,209,209,31,630,630,630,228,693,228,228,228,228,228,228,228,228,228,31,712,256,256,256,256,256,256,256,256,31,294,294,294,294,294,294,294,31,343,343,343,343,343,31,401,401,401,401,31,457,457,31,499,31,31,31,31,31,31,31,31,31,31,31,9,545,545,545,545,545,545,202,565,565,565,565,565,202,604,604,604,202,669,669,202,202,202,202,202,202,202,202,202,36,577,577,577,577,214,616,616,616,214,681,214,214,214,214,214,214,214,214,214,36,635,635,233,698,233,233,233,233,233,233,233,233,36,261,261,261,261,261,261,261,261,36,299,299,299,299,299,299,36,348,348,348,348,348,36,406,406,406,36,462,462,36,36,36,36,36,36,36,36,36,36,36,9,583,583,583,583,220,622,622,220,687,220,220,220,220,220,220,220,220,42,641,641,239,239,239,239,239,239,239,239,239,42,267,267,267,267,267,267,267,42,305,305,305,305,305,305,42,354,354,354,354,42,412,412,412,42,468,42,42,42,42,42,42,42,42,42,42,42,9,649,247,247,247,247,247,247,247,247,50,275,275,275,275,275,275,275,50,313,313,313,313,313,50,362,362,362,362,50,420,420,50,475,50,50,50,50,50,50,50,50,50,50,9,284,284,284,284,284,284,59,322,322,322,322,322,59,371,371,371,59,429,429,59,59,59,59,59,59,59,59,59,59,59,9,332,332,332,332,69,381,381,381,69,437,69,69,69,69,69,69,69,69,69,69,9,392,392,81,445,81,81,81,81,81,81,81,81,81,81,9,94,94,94,94,94,94,94,94,94,9,108,108,108,108,108,108,108,108,9,123,123,123,123,123,123,9,140,140,140,140,140,9,156,156,156,9,169,169,9,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [546,546,546,546,546,546,203,566,566,566,566,203,605,605,605,203,670,203,203,203,203,203,203,203,203,203,37,578,578,578,578,215,617,617,215,682,215,215,215,215,215,215,215,215,37,636,636,234,234,234,234,234,234,234,234,234,37,262,262,262,262,262,262,262,37,300,300,300,300,300,300,37,349,349,349,349,37,407,407,407,37,463,37,37,37,37,37,37,37,37,37,37,37,10,584,584,584,221,623,623,221,221,221,221,221,221,221,221,221,43,642,240,240,240,240,240,240,240,240,43,268,268,268,268,268,268,268,43,306,306,306,306,306,43,355,355,355,355,43,413,413,43,469,43,43,43,43,43,43,43,43,43,43,10,650,248,248,248,248,248,248,248,248,51,276,276,276,276,276,276,51,314,314,314,314,314,51,363,363,363,51,421,421,51,51,51,51,51,51,51,51,51,51,51,10,285,285,285,285,285,285,60,323,323,323,323,60,372,372,372,60,430,60,60,60,60,60,60,60,60,60,60,10,333,333,333,333,70,382,382,70,438,70,70,70,70,70,70,70,70,70,70,10,393,393,82,82,82,82,82,82,82,82,82,82,10,95,95,95,95,95,95,95,95,95,10,109,109,109,109,109,109,109,10,124,124,124,124,124,124,10,141,141,141,141,10,157,157,157,10,170,10,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [585,585,585,222,624,222,222,222,222,222,222,222,222,44,643,241,241,241,241,241,241,241,241,44,269,269,269,269,269,269,44,307,307,307,307,307,44,356,356,356,44,414,414,44,44,44,44,44,44,44,44,44,44,44,11,249,249,249,249,249,249,249,52,277,277,277,277,277,277,52,315,315,315,315,52,364,364,364,52,422,52,52,52,52,52,52,52,52,52,52,11,286,286,286,286,286,61,324,324,324,324,61,373,373,61,431,61,61,61,61,61,61,61,61,61,61,11,334,334,334,71,383,383,71,71,71,71,71,71,71,71,71,71,11,394,83,83,83,83,83,83,83,83,83,83,11,96,96,96,96,96,96,96,96,11,110,110,110,110,110,110,110,11,125,125,125,125,125,11,142,142,142,142,11,158,158,11,171,11,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [250,250,250,250,250,250,250,53,278,278,278,278,278,53,316,316,316,316,53,365,365,53,423,53,53,53,53,53,53,53,53,53,53,12,287,287,287,287,287,62,325,325,325,62,374,374,62,62,62,62,62,62,62,62,62,62,12,335,335,335,72,384,72,72,72,72,72,72,72,72,72,72,12,395,84,84,84,84,84,84,84,84,84,12,97,97,97,97,97,97,97,97,12,111,111,111,111,111,111,12,126,126,126,126,126,12,143,143,143,12,159,159,12,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [288,288,288,288,63,326,326,326,63,375,63,63,63,63,63,63,63,63,63,63,13,336,336,73,385,73,73,73,73,73,73,73,73,73,13,85,85,85,85,85,85,85,85,85,13,98,98,98,98,98,98,98,13,112,112,112,112,112,112,13,127,127,127,127,13,144,144,144,13,160,13,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [337,337,74,74,74,74,74,74,74,74,74,74,14,86,86,86,86,86,86,86,86,14,99,99,99,99,99,99,99,14,113,113,113,113,113,14,128,128,128,128,14,145,145,14,161,14,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [87,87,87,87,87,87,87,87,15,100,100,100,100,100,100,15,114,114,114,114,114,15,129,129,129,15,146,146,15,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [101,101,101,101,101,101,16,115,115,115,115,16,130,130,130,16,147,16,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [116,116,116,116,17,131,131,17,148,17,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [132,132,18,18,18,18,18,18,18,18,18,18,18,18,0]
  | 21 => [19,19,19,19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,21,21,21,0]
  | 24 => [22,22,22,22,22,22,0]
  | 25 => [23,23,23,23,0]
  | 26 => [24,24,24,0]
  | 27 => [25,0]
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
  | 41 => [0]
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
  | 80 => []
  | 81 => []
  | 82 => [0]
  | _ => []


end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 8).all (fun j=> if 8*b+j < gateCount then gateOK gateData coeffId (8*b+j) else true)


end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem gateBlock0 : gateBlock 0=true := by decide +kernel
end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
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
end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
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
end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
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
end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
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
end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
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

private theorem gateBlocks_39_53 (b : ℕ) (low : 39 ≤ b) (high : b < 53) : gateBlock b=true := by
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
  · exact gateBlock52

private theorem gateBlocks_26_53 (b : ℕ) (low : 26 ≤ b) (high : b < 53) : gateBlock b=true := by
  by_cases bound : b < 39
  · exact gateBlocks_26_39 b low bound
  · exact gateBlocks_39_53 b (by omega) high

private theorem gateBlocks_0_53 (b : ℕ) (low : 0 ≤ b) (high : b < 53) : gateBlock b=true := by
  by_cases bound : b < 26
  · exact gateBlocks_0_26 b low bound
  · exact gateBlocks_26_53 b (by omega) high

private theorem gateBlocks_53_66 (b : ℕ) (low : 53 ≤ b) (high : b < 66) : gateBlock b=true := by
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
  · exact gateBlock64
  · exact gateBlock65

private theorem gateBlocks_66_79 (b : ℕ) (low : 66 ≤ b) (high : b < 79) : gateBlock b=true := by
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

private theorem gateBlocks_53_79 (b : ℕ) (low : 53 ≤ b) (high : b < 79) : gateBlock b=true := by
  by_cases bound : b < 66
  · exact gateBlocks_53_66 b low bound
  · exact gateBlocks_66_79 b (by omega) high

private theorem gateBlocks_79_92 (b : ℕ) (low : 79 ≤ b) (high : b < 92) : gateBlock b=true := by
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

private theorem gateBlocks_92_106 (b : ℕ) (low : 92 ≤ b) (high : b < 106) : gateBlock b=true := by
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
  · exact gateBlock101
  · exact gateBlock102
  · exact gateBlock103
  · exact gateBlock104
  · exact gateBlock105

private theorem gateBlocks_79_106 (b : ℕ) (low : 79 ≤ b) (high : b < 106) : gateBlock b=true := by
  by_cases bound : b < 92
  · exact gateBlocks_79_92 b low bound
  · exact gateBlocks_92_106 b (by omega) high

private theorem gateBlocks_53_106 (b : ℕ) (low : 53 ≤ b) (high : b < 106) : gateBlock b=true := by
  by_cases bound : b < 79
  · exact gateBlocks_53_79 b low bound
  · exact gateBlocks_79_106 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 106) : gateBlock b=true := by
  by_cases bound : b < 53
  · exact gateBlocks_0_53 b low bound
  · exact gateBlocks_53_106 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 841:=hi
  have group:=gateBlocks (i/8) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%8) (List.mem_range.mpr (by omega))
  rw [show 8*(i/8)+i%8=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 82 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 41 2 0 82

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 82 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 82 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=82) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 82 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 41 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
open ToroidalSide82Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 82)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=82 ∧ b*a/82 < width (gateData id).cap 0 0)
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
  (enum 40 b b (82-b)).map (b::·)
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

private theorem byFirst_32_42 (b : ℕ) (low : 32 ≤ b) (high : b < 42) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_22_42 (b : ℕ) (low : 22 ≤ b) (high : b < 42) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 32
  · exact byFirst_22_32 b low bound
  · exact byFirst_32_42 b (by omega) high

private theorem byFirst_2_42 (b : ℕ) (low : 2 ≤ b) (high : b < 42) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 22
  · exact byFirst_2_22 b low bound
  · exact byFirst_22_42 b (by omega) high

private theorem byFirst_42_52 (b : ℕ) (low : 42 ≤ b) (high : b < 52) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47
  · exact first48
  · exact first49
  · exact first50
  · exact first51

private theorem byFirst_52_62 (b : ℕ) (low : 52 ≤ b) (high : b < 62) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_42_62 (b : ℕ) (low : 42 ≤ b) (high : b < 62) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 52
  · exact byFirst_42_52 b low bound
  · exact byFirst_52_62 b (by omega) high

private theorem byFirst_62_72 (b : ℕ) (low : 62 ≤ b) (high : b < 72) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66
  · exact first67
  · exact first68
  · exact first69
  · exact first70
  · exact first71

private theorem byFirst_72_83 (b : ℕ) (low : 72 ≤ b) (high : b < 83) : cover (initial b) (origins b) = true := by
  interval_cases b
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

private theorem byFirst_62_83 (b : ℕ) (low : 62 ≤ b) (high : b < 83) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 72
  · exact byFirst_62_72 b low bound
  · exact byFirst_72_83 b (by omega) high

private theorem byFirst_42_83 (b : ℕ) (low : 42 ≤ b) (high : b < 83) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 62
  · exact byFirst_42_62 b low bound
  · exact byFirst_62_83 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 83) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 42
  · exact byFirst_2_42 b low bound
  · exact byFirst_42_83 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [82,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 82 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=82 ∧
      b*a/82 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide82Irreducible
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
namespace ToroidalSide82Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 82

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

end ToroidalSide82Strong
end

section
namespace ToroidalSide82Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 82 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [82,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[82,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [82,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide82Strong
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
namespace ToroidalSide82Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide82Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→82 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 82 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [82,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=82)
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
  change c.sum=82 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 82 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=82)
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

end ToroidalSide82Irreducible
end

section
namespace ToroidalSide82Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide82Strong
theorem shape82 (A : K→Finset K) (mass : (∑i,(A i).card)=82)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide82Irreducible
end
end ToroidalR8Vertical82

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalR8Vertical82.ToroidalSide82Irreducible.shape82
