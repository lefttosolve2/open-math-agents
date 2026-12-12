import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate columns of a 76 by 76 board to meet the bounds for rows of size two to four.
The first two columns overlap in at most their mean number of marks.
The table checks all later moves, including the last shifts that may hit triple rows. At each step some offset costs no more than the mean.
All offsets satisfying this bound lead to certified states.
Credit: @Katsurado
-/

namespace ToroidalR8Vertical76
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
namespace ToroidalSide76Strong
open Finset ToroidalSide35Empty

/-- Entries correspond to the levels 0 through d, in order. -/
abbrev State := List ℕ

def tab (d : ℕ) (f : ℕ → ℕ) : State := (List.range (d+1)).map f

def next (d : ℕ) (u h : State) : State :=
  tab d (fun j => u.getD j 0 - h.getD j 0 + if j=0 then 0 else h.getD (j-1) 0)

def score (d a : ℕ) (u h : State) (w : List ℤ) : ℤ :=
  ∑ j∈range (d+1), w.getD j 0 * (76*(h.getD j 0 : ℤ)-(a : ℤ)*(u.getD j 0 : ℤ))

def permitted (p t q : ℕ) : Prop := 16*q ≤ 76+15 ∧ 3*(3*t+4*q) ≤ 76+8 ∧ 3*p+2*(3*t+4*q) ≤ 76+1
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

end ToroidalSide76Strong
end

section
namespace ToroidalSide76Irreducible
open ToroidalSide76Strong

structure RowGate where
  order : List ℕ
  cap : ℕ
  coeff : ℕ
  tailId : ℕ
deriving Inhabited

/-- Each cell contains the exclusive bound on the number of pairs for
a given number of triples and quadruples. Use only the cells needed. -/
def spanCells (word : ℕ) : ℕ :=
  if word < 64 then 1 else if word < 1152921504606846976 then 10 else 76

def width (word t q : ℕ) : ℕ :=
  if t < 10 ∧ t+10*q < spanCells word then (word >>> (6*(t+10*q)))%64 else 0

def shape (r p t q : ℕ) : State :=
  let y:=76-r-2*p-3*t-4*q
  [76-(y+p+t+q),y,p,t,q]

def smallMove (r a p t q : ℕ) (prices : ℕ×ℕ×ℕ×ℕ) (nextCap : ℕ) : Bool :=
  let y:=76-r-2*p-3*t-4*q
  let (b,c,d,u):=prices
  let bound:=a*(b*y+c*p+d*t+u*q)
  decide (r+2*p+3*t+4*q ≤ 76 ∧ (q=0 ∨ bound < 76*u)) &&
    (List.range (min t a+1)).all (fun k =>
      decide (bound < 76*(d*k)) ||
      (List.range (min p (a-k)+1)).all (fun g =>
        let first:=width nextCap (t-k+g) (q+k)-(p-g)
        decide (min (a-k-g) y < first ∨ bound < 76*(b*first+c*g+d*k))))

private theorem expand_score (a x y p t q e f g k l b c d u : ℕ) :
    score 4 a [x,y,p,t,q] [e,f,g,k,l] [0,b,c,d,u] =
      ((76*(b*f+c*g+d*k+u*l):ℕ):ℤ) - ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by
  simp only [score,Finset.sum_range_succ,Finset.sum_range_zero]
  change 0+0*(76*(e:ℤ)-a*x)+(b:ℤ)*(76*f-a*y)+(c:ℤ)*(76*g-a*p)+(d:ℤ)*(76*k-a*t)+(u:ℤ)*(76*l-a*q)=_
  push_cast
  ring

private theorem move_wins (a : ℕ) (rest : List ℕ) (p t q b c d u nextCap : ℕ)
    (check : smallMove (a+rest.sum) a p t q (b,c,d,u) nextCap=true)
    (after : ∀p' t' q', p' < width nextCap t' q' → Wins rest (shape rest.sum p' t' q')) :
    Wins (a::rest) (shape (a+rest.sum) p t q) := by
  let y:=76-(a+rest.sum)-2*p-3*t-4*q
  let x:=76-(y+p+t+q)
  let bound:=a*(b*y+c*p+d*t+u*q)
  obtain ⟨ok,all⟩:=Bool.and_eq_true_iff.mp check
  have input : a+rest.sum+2*p+3*t+4*q ≤ 76 ∧ (q=0 ∨ bound < 76*u) := of_decide_eq_true ok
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
  have sc : 76*(b*f+c*g+d*k+u*l) ≤ bound := by
    have z : ((76*(b*f+c*g+d*k+u*l):ℕ):ℤ) ≤ ((a*(b*y+c*p+d*t+u*q):ℕ):ℤ) := by omega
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
      bound < 76*(b*(width nextCap (t-k+g) (q+k)-(p-g))+c*g+d*k) := by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all k ik) with high|rows
    · have bad : bound < 76*(d*k) := of_decide_eq_true high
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
    (later : Wins rest [76-a,a,0,0,0]) : Wins (a::rest) [76,0,0,0,0] := by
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
  change Wins rest [76-a,0+a,0,0,0]
  rw [Nat.zero_add]
  exact later

theorem twoStart (a b : ℕ) (tail : List ℕ) (total : a+b+tail.sum=76)
    (later : ∀ f : ℕ, f ≤ b*a/76 → Wins tail (shape tail.sum f 0 0)) :
    Wins (a::b::tail) [76,0,0,0,0] := by
  apply firstStart
  refine ⟨[0,1,0,0,0],?_⟩
  intro h len mass cap scoreOK
  obtain ⟨e,f,g,k,l,rfl⟩ := hitsFive h len
  have hx : e ≤ 76-a := cap 0 (by decide)
  have hy : f ≤ a := cap 1 (by decide)
  have hg : g = 0 := le_antisymm (cap 2 (by decide)) (Nat.zero_le _)
  have hk : k = 0 := le_antisymm (cap 3 (by decide)) (Nat.zero_le _)
  have hl : l = 0 := le_antisymm (cap 4 (by decide)) (Nat.zero_le _)
  subst g; subst k; subst l
  change e+f = b at mass
  have limit : 76*f ≤ b*a := by
    change score 4 b [76-a,a,0,0,0] [e,f,0,0,0] [0,↑(1:ℕ),↑(0:ℕ),↑(0:ℕ),↑(0:ℕ)] ≤ 0 at scoreOK
    rw [expand_score] at scoreOK
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at scoreOK
    have z : (((76*f:ℕ):ℤ)) ≤ ((b*a:ℕ):ℤ) := by omega
    exact_mod_cast z
  have ready := later f (by omega)
  have eq : [76-a-e,a-f+e,0+f,0,0] = shape tail.sum f 0 0 := by
    simp only [shape, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add,
      List.cons.injEq, and_true]
    omega
  refine ⟨rfl, ?_⟩
  change Wins tail [76-a-e,a-f+e,0+f,0,0]
  rw [eq]
  exact ready

theorem oneStart : Wins [76] [76,0,0,0,0] := by
  apply firstStart
  exact (by decide : terminal [0,76,0,0,0] = true)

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
        smallMove (a+tail.sum) a p t q (prices ((row.coeff >>> (9*(p+26*(t+10*q))))%512)) child.cap)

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
      let vec:=prices (((get i).coeff >>> (9*(p+26*(t+10*q))))%512)
      apply move_wins a tail p t q vec.1 vec.2.1 vec.2.2.1 vec.2.2.2 (get (get i).tailId).cap step
      intro pp tt qq h
      simpa only [correct] using ih _ smaller (lt_trans smaller inside) pp tt qq h
end ToroidalSide76Irreducible

end

section
namespace ToroidalSide76Irreducible
def coeffs : Array (ℕ×ℕ×ℕ×ℕ) := #[(1,1,1,0),(1,1,0,0),(1,2,0,0),(1,2,1,0),(1,1,2,0),(1,1,1,5),(1,1,8,0),(1,1,1,6),(1,1,9,0),(1,1,1,7),(1,1,7,0),(1,1,1,8),(1,1,1,9),(1,1,1,4),(1,1,1,10),(1,2,2,0),(1,1,1,11),(1,1,1,12),(1,1,1,13),(1,1,10,0),(1,1,6,0),(1,2,3,0),(1,2,1,8),(1,1,1,14),(1,2,1,9),(1,2,1,7),(1,2,1,10),(1,2,1,11),(1,1,1,15),(1,2,1,6),(1,2,1,12),(1,1,2,6),(1,2,1,5),(1,2,8,0),(1,3,2,0),(1,2,7,0),(1,1,1,17),(1,1,1,16),(1,1,2,7),(1,2,2,6),(1,3,0,0),(1,1,11,0),(1,1,2,8),(1,1,2,5),(1,3,6,0),(1,2,6,0),(1,2,1,13),(1,2,2,7),(1,2,3,5),(1,3,2,5),(1,1,2,9),(1,2,2,8),(1,2,2,5),(1,3,2,8),(1,1,1,18),(1,1,2,10),(1,3,2,10),(1,2,9,0),(1,2,3,12),(1,2,3,10),(1,3,2,6),(1,1,5,0),(1,1,1,20),(1,2,3,9),(1,2,3,8),(1,3,3,6),(1,2,1,4),(2,3,14,0),(2,3,16,0),(1,2,1,14),(1,1,1,21),(1,2,3,11),(1,2,11,0),(1,1,12,0),(1,2,10,0),(2,3,18,0),(1,2,2,10),(1,3,2,13),(1,3,2,11),(1,3,3,9),(1,3,2,7),(1,3,7,0),(1,2,5,0),(1,2,3,13),(1,3,2,9),(1,1,0,5),(1,3,3,8),(1,1,4,0),(1,3,4,0),(3,4,0,0),(3,4,21,0),(47,65,1,0),(109,150,351,0),(70,118,233,0),(366,432,1,0),(618,718,2146,0),(554,530,1947,0),(272,534,1360,0),(356,414,1021,0),(348,516,1128,0),(234,338,883,0),(334,368,960,0),(118,246,418,0),(100,138,259,0),(223,283,142,0),(412,488,440,0),(709,1006,669,0),(157,219,417,0),(1049,1523,2206,0),(120,254,314,0),(995,1350,1344,0),(977,1218,916,0),(1129,1545,1426,0),(270,374,447,0),(445,619,790,0),(545,659,614,0),(625,862,819,0),(466,564,939,0),(1229,1457,1298,0),(645,860,622,0),(1246,1998,1325,0),(49,63,1,0),(23,48,91,0),(38,61,136,0),(146,211,449,0),(105,157,315,0),(85,134,62,0),(164,213,444,0),(44,66,107,0),(50,86,125,0),(99,165,117,0),(243,323,486,0),(110,152,136,0),(239,308,433,0),(201,306,346,0),(79,93,91,0),(102,163,105,0),(234,396,334,0),(80,110,130,0),(289,406,754,0),(456,532,1,0),(407,551,384,0),(162,170,1,0),(570,684,570,0),(456,608,684,0),(222,312,446,0),(602,750,602,0),(469,615,761,0),(537,742,916,0),(228,380,380,0),(670,794,897,0),(902,1206,1096,0),(622,892,892,0),(106,151,54,0),(266,342,304,0),(142,213,301,0),(228,380,570,0),(90,112,90,0),(181,227,250,0),(100,133,200,0),(59,72,59,0),(122,180,188,0),(483,758,842,0),(386,410,467,0),(60,82,122,0),(238,356,475,0),(40,56,1,0),(380,494,1,0),(117,221,54,0),(270,478,1,0),(45,50,24,0),(1826,2520,1573,0),(1710,2071,589,0),(1022,1389,682,0),(1413,3619,845,0),(441,1079,807,0),(1,2,1,15),(17263,29524,61,229666),(1,2,2,14),(5978,61,17507,83266),(1,1,1,24),(380,483,256,0),(717,834,468,0),(335,335,166,0),(124,188,112,0),(784,1024,456,0),(11036,17174,62,132371),(14694,18910,62,164053),(3348,4030,62,36023),(17112,25420,21390,197471),(9362,17112,9052,111105),(17050,39370,17050,206151),(1,2,2,13),(1,2,3,14),(12214,9920,31248,150599),(1384,1490,714,0),(2042,2456,1336,0),(597,672,462,0),(1844,2804,1126,0),(2145,4049,1603,0),(834,2085,1371,0),(35721,47628,63,375922),(68040,109683,83916,729730),(1,1,2,11),(12726,37422,15120,145783),(22365,31122,51534,250615),(19845,63,47628,226864),(1,3,2,17),(1,1,1,26),(210,211,104,0),(456,515,151,0),(368,400,272,0),(184,184,122,0),(96,128,52,0),(274,440,216,0),(67,150,100,0),(38,114,57,0),(13440,16640,12160,122881),(1,3,2,12),(17472,39296,24256,179521),(1,3,2,15),(520,52,1768,6913),(948,1402,701,0),(2052,2356,1292,0),(1672,2356,1140,0),(989,2171,1592,0),(714,1422,949,0),(325,1817,554,0),(58890,76895,65130,494066),(29900,78975,60255,296726),(22555,90090,45175,225226),(12610,65,30550,121551),(15012,22896,54,159787),(5346,9720,4860,58213),(1,2,2,12),(1,3,2,16),(1032,43,5246,15643),(239,239,119,0),(680,680,450,0),(531,666,466,0),(379,379,248,0),(592,878,334,0),(318,867,462,0),(1,3,3,0),(27,128,44,0),(26928,35640,27852,201301),(3828,6666,4224,30361),(9174,21648,17622,81181),(1914,6864,3828,17161),(3248,4480,56,29681),(1904,2576,56,17081),(5432,8232,896,49281),(9968,24920,7112,95481),(276,46,1196,3481),(2484,2484,10166,30391),(468,36,3996,7941),(815,897,438,0),(275,485,490,0),(254,632,316,0),(612,2752,1031,0),(13065,14941,15343,84421),(52930,76179,61908,359992),(17980,19604,58,134155),(23548,26912,58,174871),(10034,14036,9048,78301),(10904,17516,11252,87175),(14732,31900,9744,121105),(9280,40600,25810,93961),(980,49,3430,10171),(490,1960,1813,5320),(5292,4067,24892,56035),(1813,49,6370,19000),(2480,5080,15160,30277),(2480,40,16240,32419),(2480,2480,15880,31699),(31,31,589,568),(270,311,123,0),(87,346,115,0),(107,453,146,0),(6800,7888,7956,38625),(1836,10200,8500,17057),(1860,2700,3420,12961),(4500,6300,4500,30001),(2280,4020,2280,15841),(2400,6360,4800,18961),(1260,6720,3360,10921),(1768,2288,52,13313),(3224,5044,572,24649),(1,2,2,9),(1404,4940,4940,13417),(396,44,2068,4065),(396,396,2024,3977),(396,1320,2508,4417),(352,44,1936,3809),(36,180,36,457),(252,36,3276,3249),(252,252,3204,3177),(423,517,470,0),(750,1328,664,0),(89,1,295,0),(51612,79626,65343,275794),(28221,37467,28083,140071),(7797,46092,20838,52697),(3588,34500,17250,33811),(6072,29877,10005,39607),(897,69,19872,19860),(43524,61442,25854,238267),(31496,66712,50654,199641),(11470,50096,20460,77253),(10602,41292,24180,75517),(1,2,3,7),(186,12834,4278,5209),(3685,4895,1760,22716),(15125,17930,2200,88551),(12760,55275,33660,97791),(1375,55,5445,10816),(8928,12384,48,61825),(3936,48,15840,31599),(3936,3936,15504,30927),(8832,16416,43728,72927),(9792,32160,48240,86689),(3600,48,14832,29590),(2064,10656,12144,19510),(3895,11808,41,35330),(3608,11234,41,33615),(697,41,6642,6609),(697,1394,6642,6609),(369,2993,7093,4880),(1107,41,12382,12356),(80,109,52,0),(233,610,266,0),(43,322,161,0),(6440,26670,8820,34861),(770,70,8890,8869),(70,2030,1540,1471),(7296,9152,8704,33601),(4608,7744,5760,22657),(1472,10880,4608,9409),(64,1792,1024,1153),(14036,18328,8584,68209),(58,58,232,379),(2146,17632,8816,15487),(2860,3120,52,14821),(4316,7020,3692,24337),(1196,52,3796,7501),(52,2392,364,637),(2496,4628,8788,15769),(1040,4680,4940,7801),(988,3328,4004,7021),(936,4472,4836,7801),(2236,52,7072,14059),(2964,8944,13624,20455),(1924,9100,9100,14353),(52,52,520,493),(920,46,6532,6493),(184,920,1426,1387),(1564,6532,13846,12283),(1426,6716,13432,12007),(782,46,6118,6085),(46,1334,1012,691),(97,572,286,0),(87,522,232,0),(92,456,228,0),(2201,71,15336,15306),(1846,18176,17253,16331),(497,9656,9656,8166),(1,1,0,4),(10098,55638,18546,45541),(9108,47124,15708,42571),(2706,17226,5742,14521),(1769,15982,7991,10676),(4697,31842,15921,27146),(2016,56,12096,12061),(1736,14616,14616,12881),(1173,51,6171,6126),(51,2346,561,516),(2091,7038,16167,11986),(561,4131,8262,4336),(459,2703,7242,3571),(2091,51,11526,11486),(1836,13311,12393,11476),(1581,13056,13056,11476),(27,116,46,0),(25,120,60,0)]
def coeffId (i : ℕ) : ℕ×ℕ×ℕ×ℕ := coeffs[i]?.getD (0,0,0,0)

def gateData0 : Array RowGate := #[
  ⟨[],0x92cd00000000828c39000000020a30e4120000092cd3d14d500828c39049459820a30e41251661a,0x0,0⟩,
  ⟨[3],0x12,0x0,0⟩,
  ⟨[4],0xc51c92cd3d14d5,0x17fbf01000000000000000000000000000000000000000000000000030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[5],0x314700000000210620a0000000c51c92cc00000418828c39100314724b34f49410620a30e413556,0x5f6f97b000000000000000000000000000000000000000000000005eaf378bbdd80000000000000000000000000000000000000000000743a1d0e8140a0700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002eb74000000000000000000000000000000000000000000000000008241180c00000000000000000000000000000000000000000000006030180c06030000000000000000000000000000000000000000004020100805605028140000000000000000000000000000000000000a05028140a05028140a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000173b90c00000000000000000000000000000000000000000000000031188c4562b0000000000000000000000000000000000000000000341a0d0682b158ac000000000000000000000000000000000000000d068804020028140a0500000000000000000000000000000000000d068140a05028140a05028140000000000000000000000000000000068140a05028140a05028140a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8dc2de2b000000000000000000000000000000000000000000000188c46231068ac00000000000000000000000000000000000000001a0d068341a0ac562b000000000000000000000000000000000000068341a0d06db80a05028140000000000000000000000000000000068341a0d068140a05028140a05000000000000000000000000000068341a0d068140a05028140a0502814000000000000000000000d068341a0d068140a05028140a05028140a05000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005b6d96b000000000000000000000000000000000000000000000000c46231180340000000000000000000000000000000000000000001088442211081a0d000000000000000000000000000000000000000341a0d068341a0d068140000000000000000000000000000000000341a0d068341a0d068140a05000000000000000000000000000000341a0d068341a0d068140a05028140000000000000000000000000341a0d068341a0d068140a05028140a05000000000000000000068341a0d068341a0d068140a05028140a05028140000000000000068341a0d068341a0d068140a05028140a05028140a0500000000000000000000000000000000000000000000000002d569b405400000000000000000000000000000000000000000000006030180c08000000000000000000000000000000000000000000006030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[6],0x21060000000010c624b0000000841ca30e0000031892cd3d100214728c39049408624b34f453557,0x2cf6600000000000000000000000000000000000000000000000002cb64b1d880000000000000000000000000000000000000000000006a35280241209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000161000000000000000000000000000000000000000000000000000160afd78000000000000000000000000000000000000000000002bb5cadd6ab3580000000000000000000000000000000000000055c32190c86432070382400000000000000000000000000000000055832190c8643207038241209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aad5000000000000000000000000000000000000000000000000001e0f04e1f0000000000000000000000000000000000000000000271389c4e1f0f87c000000000000000000000000000000000002a61d0e8743a1d0f81c0e07000000000000000000000000000000000a0502814aa1d0e81c0e070381c0000000000000000000000000000a05028140e070381c0e070381c0e090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054aa21f0000000000000000000000000000000000000000000001e0f0783c0f87c00000000000000000000000000000000000001501389c4e271387c3e1f00000000000000000000000000000000014f0e8743a1d0e8740a070381c0000000000000000000000000000005028140a05028140a070381c0e07000000000000000000000000005028140a05028140a070381c0e070381c0000000000000000000005028140a05028140a070381c0e070381c0e07000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029d4d0000000000000000000000000000000000000000000000053082412087c0000000000000000000000000000000000000000000804020100800a05000000000000000000000000000000000000100804020100805605028140000000000000000000000000000000028140a05028140a05028140a05000000000000000000000000000028140a05028140a05028140a050381c0000000000000000000000028140a05028140a05028140a050381c0e07000000000000000000028140a05028140a05028140a050381c0e070381c0000000000000028140a05028140a05028140a050381c0e070381c0e07000000000000000000000000000000000000000000000000000000a585400000000000000000000000000000000000000000000294221108808000000000000000000000000000000000000000052406030180c06040000000000000000000000000000000000000000000000180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[7],0x10c60000000000841ca0000000431482cd00000210728c39000110628c39049404520a30e412516,0x148000000000000000000000000000000000000000000000000000147a351400000000000000000000000000000000000000000000289432a030180c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a15040000000000000000000000000000000000000000000000000a04fe7d3d000000000000000000000000000000000000000000033198cc660b0582c00000000000000000000000000000000000278160b0582c0b0582c160b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ec0000000000000000000000000000000000000000000000000004e8804000000000000000000000000000000000000000000000000158ac402010000000000000000000000000000000000000000000c86432191302412090000000000000000000000000000000001399c0582c160b02412090482c00000000000000000000000000000070381c2c160b05812090482c160b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f36000000000000000000000000000000000000000000000000026b34130980000000000000000000000000000000000000000004cc6a50280984c260000000000000000000000000000000000009906432190c8640e070482400000000000000000000000000000002a86432190c86432070482412090000000000000000000000000000381c0e070381c0e070482412090482400000000000000000000000381c0e070381c0e0704824120904824120900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013100000000000000000000000000000000000000000000000002612f9707c0000000000000000000000000000000000000000000004e271389c3e1f00000000000000000000000000000000000096cb05e2f178bc5e1f0f8980000000000000000000000000000000028140a050e8743a1f0381c0e07000000000000000000000000000028140a050381c0e070381c0e070381c0000000000000000000000028140a050381c0e070381c0e070381c1209000000000000000000028140a050381c0e070381c0e070381c1209048240000000000000028140a050381c0e070381c0e070381c1209048241209000000000000000000000000000000000000000000000000000000004ac0000000000000000000000000000000000000000000000022110881e000000000000000000000000000000000000000000254030180c06040000000000000000000000000000000000000000252030180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[8],0x8400000000004314800000000210624b0000010c624b34f00008520b34f4530041c930e412515,0x9449c000000000000000000000000000000000000000000000000093040201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000494000000000000000000000000000000000000000000000000000492472200000000000000000000000000000000000000000000000138700c0603800000000000000000000000000000000000000000d068340c060381c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009e3f00000000000000000000000000000000000000000000000002423f1f8fc00000000000000000000000000000000000000000000070549002c160c0000000000000000000000000000000000000047c30180c02c160c0603000000000000000000000000000000000047830180c060160c06030180c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f00000000000000000000000000000000000000000000000000011d198a8000000000000000000000000000000000000000000002384f1a8a8542a0000000000000000000000000000000000000046c2c160b05854090582c0000000000000000000000000000000004682c160b0582c090582c160b000000000000000000000000000004642c160b0582c160582c160b0582c00000000000000000000000002412090482412090c02c160b0582c160c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c09800000000000000000000000000000000000000000000000351a8d44c26000000000000000000000000000000000000000005e2f178bc5e261309800000000000000000000000000000000045c32190c86432190482412090000000000000000000000000000001c0e070381c32191302412090482400000000000000000000000001c0e070381c120904824120904824120b0000000000000000000001c0e070381c120904824120904824120b0582c00000000000000001c0e070381c120904824120904824120b0582c160b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b4542a040000000000000000000000000000000000000000000030180c06030000000000000000000000000000000000000000000030180c06030200000000000000000000000000000000000000001140180c0603018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[9],0x430000000000021060000000010c51c90000000841ca30f0000441ca30e4120031882cd3d14d5,0x44c00000000000000000000000000000000000000000000000000005c2e17000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022511000000000000000000000000000000000000000000000000022010080440000000000000000000000000000000000000000000009a1008044221100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f00000000000000000000000000000000000000000000000000010e86c30000000000000000000000000000000000000000000000004e260381c0e00000000000000000000000000000000000000000001a0d0381c0e07038000000000000000000000000000000000000001b0d86c1c0e070381c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d8ec0000000000000000000000000000000000000000000000000858ec763b00000000000000000000000000000000000000000010a1c0e0640b0603000000000000000000000000000000000000212180c060300b06030180c0000000000000000000000000000000210180c060301806030180c060300000000000000000000000000260f060d068341a0d030180c060301c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a80000000000000000000000000000000000000000000000000278d4542a000000000000000000000000000000000000000000033198cc662a150a80000000000000000000000000000000000020a160b0582c160482c160b0000000000000000000000000000000208160b0582c160b02c160b0582c0000000000000000000000000001209048241209048a8160b0582c160b0000000000000000000000012090482412090482c160b0582c160b0603000000000000000000012090482412090482c160b0582c160b06030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040c2a0400000000000000000000000000000000000000000000081088440f0201000000000000000000000000000000000000000008083c1e0f0201008040000000000000000000000000000000001000180c06030181000000000000000000000000000000000000000000000000030180c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[10],0x20000000000010c500000000008418800000004318828d0000431892ce41200314728d3d14d4,0x6c360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000000000000000000000000000000000000000000000000000120b85c00000000000000000000000000000000000000000000000120b85c2e170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f3f400000000000000000000000000000000000000000000000001d04020100000000000000000000000000000000000000000000002684020100884400000000000000000000000000000000000000000f07820100884422110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011c00000000000000000000000000000000000000000000000000011c8e470000000000000000000000000000000000000000000007e138980c0703800000000000000000000000000000000000000000d068340c070381c0e0000000000000000000000000000000000007d86c361b070381c0e0704000000000000000000000000000000fa7c86c361b0d8381c0e070402010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec0000000000000000000000000000000000000000000000000003e064320000000000000000000000000000000000000000000007b8e07032190c800000000000000000000000000000000000000f60c06030181902c180c0000000000000000000000000000000000f50c06030180c02c180c0603000000000000000000000000000012090c06030180c060180c06030180c0000000000000000000000012090582c160b0582c640c06030180c0603800000000000000000012090582c160b0582c180c06030180c060381c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d1e604000000000000000000000000000000000000000000000003c8440f0201000000000000000000000000000000000000000000003c1e0f0781008040000000000000000000000000000000000007880c06030181000000000000000000000000000000000000000f07780c06030180c00000000000000000000000000000000000000ee0000000000000000000000000000000000000000000000000000ed000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[11],0x8400000000004314700000000210624b00004314724c3d100210728c390494,0x128900000000000000000000000000000000000000000000000000128904824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b000000000000000000000000000000000000000000000000000004824120000000000000000000000000000000000000000000000004824120905c0000000000000000000000000000000000000000003ac24120905c2e1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000743a00000000000000000000000000000000000000000000000001d40e080400000000000000000000000000000000000000000000009a0e080402010000000000000000000000000000000000000003a43c1e080402010088440000000000000000000000000000000003a03c1e0f04020100884422110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039c00000000000000000000000000000000000000000000000000039898370000000000000000000000000000000000000000000000039470371b8dc00000000000000000000000000000000000000000006030181b830180c00000000000000000000000000000000000000068341a0d030180c07038000000000000000000000000000000072068341a0d068180c070381c0e00000000000000000000000000b0582c341a0d068640c070381c0e07038000000000000000000000b0582c180c06030180c070381c0e07038201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c60400000000000000000000000000000000000000000000000000441502010000000000000000000000000000000000000000000389c2220781008040000000000000000000000000000000000007000c06030180c00000000000000000000000000000000000000006fb7806030180c08000000000000000000000000000000000000000000000030180c0600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[12],0x30000000000021060000000010c51c90000010c620a35000110624b390453,0xf88c4600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000381c00000000000000000000000000000000000000000000000000381c0e094000000000000000000000000000000000000000000000381c0e0944a250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd0000000000000000000000000000000000000000000000000000110884400000000000000000000000000000000000000000000000110884422120000000000000000000000000000000000000000000dc08844221209048000000000000000000000000000000000000002e17044221209048241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003a0000000000000000000000000000000000000000000000000000371d0e8000000000000000000000000000000000000000000001b6da1b8381c0e00000000000000000000000000000000000000000361b0d8381c0e07040000000000000000000000000000000000000361b0d86c1c0e07040201000000000000000000000000000000364361b0d86c360e07040201008040000000000000000000000006030181e0f0783c0e07040201008040221100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000001b02202010000000000000000000000000000000000000000000001ae220781008040000000000000000000000000000000000000035806030180c08000000000000000000000000000000000000000035406030180c08000000000000000000000000000000000000006a34da4030180c0604000000000000000000000000000000000000688000000000000603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[13],0x10000000000010c50000000000c51880000010c520a2cd0010c520a34e3d1,0xd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000000024120d80000000000000000000000000000000000000000000000024120d86c36000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012090480000000000000000000000000000000000000000000000012090482e17000000000000000000000000000000000000000000000090482e170b85c0000000000000000000000000000000000000000678482e170b85c381c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce0000000000000000000000000000000000000000000000000000cd2994c00000000000000000000000000000000000000000000000cc65840201000000000000000000000000000000000000000000361b0d840201008040000000000000000000000000000000000001941e0f078201008040221100000000000000000000000000000000001e0f0783c100804022110884400000000000000000000000000000c9170b85c100804022110884422120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000220201000000000000000000000000000000000000000000000000c8078100804000000000000000000000000000000000000000018e030180c0800000000000000000000000000000000000000000018c030180c06000000000000000000000000000000000000000031588030180c06040000000000000000000000000000000000000000000c30180c0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[14],0x840000000000841870000000841892ce0000841c930f412,0x1f0f800000000000000000000000000000000000000000000000001f0f88c460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b87000000000000000000000000000000000000000000000000000b870381c0000000000000000000000000000000000000000000000b870381c0e094000000000000000000000000000000000000000000070381c0e0944a250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006130400000000000000000000000000000000000000000000000006004022110000000000000000000000000000000000000000000005f84022110884400000000000000000000000000000000000000be170b822110884422120000000000000000000000000000000000bd170b85c110884422120904800000000000000000000000000178bb5d1148a110884422120904824170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000001101008040000000000000000000000000000000000000000000030180c08000000000000000000000000000000000000000000000030180c06000000000000000000000000000000000000000000172b80180c0604000000000000000000000000000000000000002dd6cb50180c0603020000000000000000000000000000000000000000000000000203018000000000000000000000000000000000000000000000000000000000000000000000000000000,0⟩,
  ⟨[15],0x100000000000010600000004314724b0000841882cd3d1,0xb4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a25120900000000000000000000000000000000000000000000004a25120904836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc0000000000000000000000000000000000000000000000000000442212000000000000000000000000000000000000000000000000442212090480000000000000000000000000000000000000000002c82212090482417000000000000000000000000000000000000001148a120904824170b85c0000000000000000000000000000000002c560120904824170b85c2e1c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000005781008040000000000000000000000000000000000000000000005703c08000000000000000000000000000000000000000000000000180c06000000000000000000000000000000000000000000000ad0180c06030000000000000000000000000000000000000000000ac5580c06030200000000000000000000000000000000000000000000080c06030180000000000000000000000000000000000000000000000000000000c0000000000000000000000,0⟩,
  ⟨[16],0x314724b34f,0x1008040000000000000000000000000000000000000000000000003c08000000000000000000000000000000000000000000000000000c06000000000000000000000000000000000000000000000000000c06030000000000000000000000000000000000000000000000000c0603020000000000000000000000000000000000000000000002a806030180000000000000000000000000000000000000000000000000030180c0000000000000000000000,0⟩,
  ⟨[17],0x10620a30e,0x8000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000006030000000000000000000000000000000000000000000000000006030180000000000000000000000000000000000000000000000006030180000000000000000000000000000000000000000000000152030180c0000000000000000000000,0⟩]
def gateData1 : Array RowGate := #[
  ⟨[18],0x10620a30e,0x800000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000603000000000000000000000000000000000000000000000000000603018000000000000000000000000000000000000000000000015003018000000000000000000000000000000000000000000000014e030180c0000000000000000000000,0⟩,
  ⟨[19],0x51c92cd,0x30000000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000030180000000000000000000000000000000000000000000000000a60180c0000000000000000000000,0⟩,
  ⟨[20],0xb,0xc0000000000000000000000,0⟩,
  ⟨[21],0xa,0x0,0⟩,
  ⟨[22],0xa,0x0,0⟩,
  ⟨[23],0xa,0x0,0⟩,
  ⟨[24],0x9,0x0,0⟩,
  ⟨[25],0x9,0x0,0⟩,
  ⟨[9,9],0x214828c3d1,0x8000000000000000000000000000000000000000000000000003c08000000000000000000000000000000000000000000000005283c1e000000000000000000000000000000000000000000000005203c0800000000000000000000000000000000000000000000000518100000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,8],0x4318828c3d0,0x1000000000000000000000000000000000000000000000000000003c00040000000000000000000000000000000000000000000000783c00000000000000000000000000000000000000000000000005103c06000000000000000000000000000000000000000000000005083c00030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[10,9],0x214724c390,0x8000000000000000000000000000000000000000000000000003c1e000000000000000000000000000000000000000000000000003c1e000000000000000000000000000000000000000000000000027c1e000000000000000000000000000000000000000000000004f01000000000000000000000000000000000000000000000000004e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[10,10],0x110624b38f,0x4000000000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000002701e0f0000000000000000000000000000000000000000000000026c08000000000000000000000000000000000000000000000004d2640000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[11,7],0x4314828c3d0,0x1000000000000000000000000000000000000000000000000000003c08040000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000004c00c06000000000000000000000000000000000000000000000004b80c06000000000000000000000000000000000000000000000004b0000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[11,8],0x314728c38f,0x25408040000000000000000000000000000000000000000000000003c1e000000000000000000000000000000000000000000000000003c1e000000000000000000000000000000000000000000000004a03c1e030000000000000000000000000000000000000000000004983c0000000000000000000000000000000000000000000000000490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[11,9],0x110624b34f,0x4000000000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000002441e0f0000000000000000000000000000000000000000000000024006040000000000000000000000000000000000000000000000023c0000000000000000000000000000000000000000000000000002380000000000000000000000000000000,7⟩,
  ⟨[11,10],0xc620a34f,0x4020000000000000000000000000000000000000000000000002a04020000000000000000000000000000000000000000000000002a0f020000000000000000000000000000000000000000000000001e04020000000000000000000000000000000000000000000002340600000000000000000000000000000000000000000000000000011800000000000000000000000000000,8⟩]
def gateData2 : Array RowGate := #[
  ⟨[11,11],0xc51ca2cd,0x15020100000000000000000000000000000000000000000000000015020100000000000000000000000000000000000000000000000015020100000000000000000000000000000000000000000000011615020100000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,7],0x314724c34f,0x22808040000000000000000000000000000000000000000000000022400000000000000000000000000000000000000000000000000000c0600000000000000000000000000000000000000000000000002200603000000000000000000000000000000000000000000000438000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[12,8],0x210724b30e,0x804000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000002181e00000000000000000000000000000000000000000000000002141e03000000000000000000000000000000000000000000000002100000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[12,9],0x10c520a2cd,0x400000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000f00000000000000000000000000000000000000000000000001060f000000000000000000000000000000000000000000000000010403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[12,10],0xc520a2cd,0xf02000000000000000000000000000000000000000000000000000f020000000000000000000000000000000000000000000000010215020000000000000000000000000000000000000000000000010004018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[12,11],0x841892cc,0xa81000000000000000000000000000000000000000000000000000a810000000000000000000000000000000000000000000000000007810000000000000000000000000000000000000000000000007f02010000000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[12,12],0x4418928d,0x5400000000000000000000000000000000000000000000000003e85408000000000000000000000000000000000000000000000003e054080000000000000000000000000000000000000000000007b3d0100800000000000000000000000000000000000000000000000020100000000000000000000000000000000000000000000000079000000000000000000000000000,10⟩,
  ⟨[13,6],0x314828c34f,0x3c08040000000000000000000000000000000000000000000000003c00000000000000000000000000000000000000000000000003c00c06000000000000000000000000000000000000000000000003b80c06000000000000000000000000000000000000000000000003b1d40600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[13,7],0x210624b30e,0x804000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000001d00603000000000000000000000000000000000000000000000001cc0603000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[13,8],0x110624b30d,0x4000000000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000000001e0f000000000000000000000000000000000000000000000001c81e0f000000000000000000000000000000000000000000000001c4e00301800000000000000000000000000000000000000000000000de00000000000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[13,9],0x851ca2cc,0x2000000000000000000000000000000000000000000000000000f02000000000000000000000000000000000000000000000000000f02000000000000000000000000000000000000000000000000dc03018000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[13,10],0x851c92cc,0x7810000000000000000000000000000000000000000000000006d02010000000000000000000000000000000000000000000000006c02010000000000000000000000000000000000000000000000000f078100000000000000000000000000000000000000000000000003020000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[13,11],0x8418928c,0xa85400000000000000000000000000000000000000000000000000a81008000000000000000000000000000000000000000000000000a810080000000000000000000000000000000000000000000006b0a8100800000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000018000000000000000000000000,9⟩,
  ⟨[13,12],0x314724b,0x5408040000000000000000000000000000000000000000000000005408040000000000000000000000000000000000000000000000005408040000000000000000000000000000000000000000000000000c0800000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[13,13],0x210620b,0x804000000000000000000000000000000000000000000000000002a04020000000000000000000000000000000000000000000000002a04020000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,6],0x210624c30e,0x804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000000000000000000000000000000000001a80603000000000000000000000000000000000000000000000349a00603000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩]
def gateData3 : Array RowGate := #[
  ⟨[14,7],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000003018000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[14,8],0x8418828c,0x18000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[14,9],0x8418828c,0x20000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000078000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[14,10],0x314724b,0x100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[14,11],0x314724b,0x5408000000000000000000000000000000000000000000000000003c0800000000000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[14,12],0x210620b,0x2a04000000000000000000000000000000000000000000000000002a04000000000000000000000000000000000000000000000000000804000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[14,13],0x210620a,0xce0400000000000000000000000000000000000000000000000000cc1502000000000000000000000000000000000000000000000000ca04020000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000,11⟩,
  ⟨[14,14],0x10620a,0x2a0402010000000000000000000000000000000000000000000000c815020100000000000000000000000000000000000000000000001e04000000000000000000000000000000000000000000000000000600000000000000000000,12⟩,
  ⟨[15,6],0xc51c92cd,0x3000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000,4⟩,
  ⟨[15,7],0x8418828c,0x18000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000,5⟩,
  ⟨[15,8],0x418828c,0x200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000180c0000000000000000000000000000000000000000000000000000000000000000000000000000,6⟩,
  ⟨[15,9],0x314724b,0x1000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[15,10],0x314724b,0x1008000000000000000000000000000000000000000000000000001008000000000000000000000000000000000000000000000000001008000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[15,11],0x314724b,0x540804000000000000000000000000000000000000000000000000540804000000000000000000000000000000000000000000000000540804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[15,12],0x10620a,0x2a04020000000000000000000000000000000000000000000000002a04020000000000000000000000000000000000000000000000000604000000000000000000000000000000000000000000000000000000000000000000000000,10⟩,
  ⟨[15,13],0x10620a,0xc61502010000000000000000000000000000000000000000000000c415020100000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000,11⟩]
def gateData4 : Array RowGate := #[
  ⟨[15,14],0xc51c9,0x150201000000000000000000000000000000000000000000000000610a8100800000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000,12⟩,
  ⟨[15,15],0x441ca,0x54000000000000000000000000000000000000000000000000030054080400000000000000000000000000000000000000000005f02000000000000000000000000000000000000000000000000bc00000000000000000000,13⟩,
  ⟨[16,5],0xc51c92cd,0x4000000000000000000000000000000000000000000000000000003020000000000000000000000000000000000000000000000000001018000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[16,6],0x418828c,0x18000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000018000000000000000000000000,4⟩,
  ⟨[16,7],0x418828c,0x180000000000000000000000000000000000000000000000000000180400000000000000000000000000000000000000000000000000000c0000000000000000000000,5⟩,
  ⟨[16,8],0x314724b,0xc0000000000000000000000000000000000000000000000000000000600000000000000000000,6⟩,
  ⟨[16,9],0x314724b,0x1000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000c0000000000000000000000000000000000000000000000000000000000000000000000000000,7⟩,
  ⟨[16,10],0x10620a,0x800000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,8⟩,
  ⟨[16,11],0x10620a,0x1e04000000000000000000000000000000000000000000000000000804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,9⟩,
  ⟨[16,12],0x10620a,0xba1502000000000000000000000000000000000000000000000000b80402000000000000000000000000000000000000000000000000060400000000000000000000000000000000000000000000000000b600000000000000000000,10⟩,
  ⟨[16,13],0x8,0x0,11⟩,
  ⟨[16,14],0x7,0x0,12⟩,
  ⟨[16,15],0x7,0x0,13⟩,
  ⟨[16,16],0x7,0x0,14⟩,
  ⟨[17,5],0x418828c,0x20000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000,3⟩,
  ⟨[17,6],0x418828c,0x18000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000018000000000000000000000000,4⟩]
def gateData5 : Array RowGate := #[
  ⟨[17,7],0x314724b,0xc00000000000000000000000000000000000000000000000000000c0000000000000000000000,5⟩,
  ⟨[17,8],0x10620a,0x600000000000000000000,6⟩,
  ⟨[17,9],0x9,0x0,7⟩,
  ⟨[17,10],0x8,0x0,8⟩,
  ⟨[17,11],0x8,0x0,9⟩,
  ⟨[17,12],0x8,0x0,10⟩,
  ⟨[17,13],0x7,0x0,11⟩,
  ⟨[17,14],0x7,0x0,12⟩,
  ⟨[17,15],0x7,0x0,13⟩,
  ⟨[17,16],0x7,0x0,14⟩,
  ⟨[17,17],0x6,0x0,15⟩,
  ⟨[18,5],0xa,0x0,3⟩,
  ⟨[18,6],0x9,0x0,4⟩,
  ⟨[18,7],0x9,0x0,5⟩,
  ⟨[18,8],0x9,0x0,6⟩,
  ⟨[18,9],0x8,0x0,7⟩]
def gateData6 : Array RowGate := #[
  ⟨[18,10],0x8,0x0,8⟩,
  ⟨[18,11],0x8,0x0,9⟩,
  ⟨[18,12],0x7,0x0,10⟩,
  ⟨[18,13],0x7,0x0,11⟩,
  ⟨[18,14],0x7,0x0,12⟩,
  ⟨[18,15],0x7,0x0,13⟩,
  ⟨[18,16],0x6,0x0,14⟩,
  ⟨[18,17],0x6,0x0,15⟩,
  ⟨[18,18],0x6,0x0,16⟩,
  ⟨[19,4],0xa,0x0,2⟩,
  ⟨[19,5],0x9,0x0,3⟩,
  ⟨[19,6],0x9,0x0,4⟩,
  ⟨[19,7],0x9,0x0,5⟩,
  ⟨[19,8],0x8,0x0,6⟩,
  ⟨[19,9],0x8,0x0,7⟩,
  ⟨[19,10],0x8,0x0,8⟩]
def gateData7 : Array RowGate := #[
  ⟨[19,11],0x7,0x0,9⟩,
  ⟨[19,12],0x7,0x0,10⟩,
  ⟨[19,13],0x7,0x0,11⟩,
  ⟨[19,14],0x7,0x0,12⟩,
  ⟨[19,15],0x6,0x0,13⟩,
  ⟨[19,16],0x6,0x0,14⟩,
  ⟨[19,17],0x6,0x0,15⟩,
  ⟨[19,18],0x6,0x0,16⟩,
  ⟨[19,19],0x5,0x0,17⟩,
  ⟨[20,4],0x9,0x0,2⟩,
  ⟨[20,5],0x9,0x0,3⟩,
  ⟨[20,6],0x9,0x0,4⟩,
  ⟨[20,7],0x8,0x0,5⟩,
  ⟨[20,8],0x8,0x0,6⟩,
  ⟨[20,9],0x8,0x0,7⟩,
  ⟨[20,10],0x7,0x0,8⟩]
def gateData8 : Array RowGate := #[
  ⟨[20,11],0x7,0x0,9⟩,
  ⟨[20,12],0x7,0x0,10⟩,
  ⟨[20,13],0x7,0x0,11⟩,
  ⟨[20,14],0x6,0x0,12⟩,
  ⟨[20,15],0x6,0x0,13⟩,
  ⟨[20,16],0x6,0x0,14⟩,
  ⟨[21,4],0x9,0x0,2⟩,
  ⟨[21,5],0x9,0x0,3⟩,
  ⟨[21,6],0x8,0x0,4⟩,
  ⟨[21,7],0x8,0x0,5⟩,
  ⟨[21,8],0x8,0x0,6⟩,
  ⟨[21,9],0x7,0x0,7⟩,
  ⟨[21,10],0x7,0x0,8⟩,
  ⟨[21,11],0x7,0x0,9⟩,
  ⟨[21,12],0x7,0x0,10⟩,
  ⟨[21,13],0x6,0x0,11⟩]
def gateData9 : Array RowGate := #[
  ⟨[22,4],0x9,0x0,2⟩,
  ⟨[22,5],0x8,0x0,3⟩,
  ⟨[22,6],0x8,0x0,4⟩,
  ⟨[22,7],0x8,0x0,5⟩,
  ⟨[22,8],0x7,0x0,6⟩,
  ⟨[22,9],0x7,0x0,7⟩,
  ⟨[22,10],0x7,0x0,8⟩,
  ⟨[23,4],0x8,0x0,2⟩,
  ⟨[23,5],0x8,0x0,3⟩,
  ⟨[23,6],0x8,0x0,4⟩,
  ⟨[23,7],0x7,0x0,5⟩,
  ⟨[24,4],0x8,0x0,2⟩,
  ⟨[9,9,9],0xc624c,0xa03018000000000000000000000000000000000000000000000462305028140a0000000000000000000000000000000000000008c46140a0502814050280000000000000000000000000000000008040201008040201008040201,24⟩,
  ⟨[10,9,9],0x8524c,0x40200000000000000000000000000000000000000000000000021050180c060000000000000000000000000000000000000008c461405028140a050280000000000000000000000000000000008080201008040201008040201,24⟩,
  ⟨[10,10,8],0x8624c,0x4020000000000000000000000000000000000000000000000b40a050180c060000000000000000000000000000000000000008c281405028140a050280000000000000000000000000000000008040201008040201008040201,25⟩,
  ⟨[10,10,9],0x4520b,0x200000000000000000000000000000000000000000000000021050280c060000000000000000000000000000000000000000046140a028140a050280000000000000000000000000000000000040201008040201008040201,26⟩]
def gateData10 : Array RowGate := #[
  ⟨[10,10,10],0x4520a,0x2000000000000000000000000000000000000000000000000430502814060000000000000000000000000000000000000000046230a050140a050280000000000000000000000000000000000000201008040201008040201,27⟩,
  ⟨[11,9,9],0x4520b,0x4c0000000000000000000000000000000000000000000000044030181008000000000000000000000000000000000000000004221050281406030180000000000000000000000000000000000080201008040201008040201,24⟩,
  ⟨[11,10,8],0x4520b,0x4c000000000000000000000000000000000000000000000004403018100800000000000000000000000000000000000000000420a050281406030180000000000000000000000000000000000040201008040201008040201,25⟩,
  ⟨[11,10,9],0x420a,0x30180c0800000000000000000000000000000000000000000862105028140a030180000000000000000000000000000000000000201008040201008040201,26⟩,
  ⟨[11,10,10],0x41c9,0x108180c0600000000000000000000000000000000000000000002110828140a050180000000000000000000000000000000000000001008040201008040201,27⟩,
  ⟨[11,11,7],0x4520b,0x4c000000000000000000000000000000000000000000000004403018100800000000000000000000000000000000000000000420a050281406030180000000000000000000000000000000001640201008040201008040201,28⟩,
  ⟨[11,11,8],0x4520a,0x4c0000000000000000000000000000000000000000000000044030180c0800000000000000000000000000000000000000000862105028140a030180000000000000000000000000000000000000201008040201008040201,29⟩,
  ⟨[11,11,9],0x41c9,0x108180c0600000000000000000000000000000000000000000004310828140a050180000000000000000000000000000000000000001008040201008040201,30⟩,
  ⟨[11,11,10],0x31c9,0x180c0600000000000000000000000000000000000000000002311828140a050280000000000000000000000000000000000000002008040201008040201,31⟩,
  ⟨[11,11,11],0x3148,0x840c0600000000000000000000000000000000000000000000000028140a050280000000000000000000000000000000000000000008040201008040201,32⟩,
  ⟨[12,9,9],0x418a,0x2582026130000000000000000000000000000000000000000000001c8180c06030200000000000000000000000000000000000000202008040201008040201,24⟩,
  ⟨[12,10,8],0x418a,0x40202613000000000000000000000000000000000000000000000030180c06030200000000000000000000000000000000000000201008040201008040201,25⟩,
  ⟨[12,10,9],0x3189,0x201013000000000000000000000000000000000000000000000050180c06030180000000000000000000000000000000000000001008040201008040201,26⟩,
  ⟨[12,10,10],0x3189,0xe41008000000000000000000000000000000000000000000000108280c06030180000000000000000000000000000000000000001008040201008040201,27⟩,
  ⟨[12,11,7],0x418a,0x258202613000000000000000000000000000000000000000000000030180c06030200000000000000000000000000000000000000201008040201008040201,28⟩,
  ⟨[12,11,8],0x4189,0x258201013000000000000000000000000000000000000000000000050180c06030180000000000000000000000000000000000000001008040201008040201,29⟩]
def gateData11 : Array RowGate := #[
  ⟨[12,11,9],0x3189,0xe41008000000000000000000000000000000000000000000000108280c06030180000000000000000000000000000000000000001008040201008040201,30⟩,
  ⟨[12,11,10],0x2148,0x1008000000000000000000000000000000000000000000000000281406030180000000000000000000000000000000000000000008040201008040201,31⟩,
  ⟨[12,11,11],0x2148,0x720800000000000000000000000000000000000000000000000028140a030180000000000000000000000000000000000000000008040201008040201,32⟩,
  ⟨[12,12,7],0x3189,0x201013000000000000000000000000000000000000000000000050180c06030180000000000000000000000000000000000000001008040201008040201,33⟩,
  ⟨[12,12,8],0x3189,0x201008000000000000000000000000000000000000000000000050280c06030180000000000000000000000000000000000000001008040201008040201,34⟩,
  ⟨[12,12,9],0x2148,0x1008000000000000000000000000000000000000000000000000281406030180000000000000000000000000000000000000000008040201008040201,35⟩,
  ⟨[12,12,10],0x2148,0x100800000000000000000000000000000000000000000000000028140a030180000000000000000000000000000000000000000008040201008040201,36⟩,
  ⟨[12,12,11],0x1107,0x800000000000000000000000000000000000000000000000000140a050180000000000000000000000000000000000000000000040201008040201,37⟩,
  ⟨[12,12,12],0x1107,0x600000000000000000000000000000000000000000000000000140a050280000000000000000000000000000000000000000000080201008040201,38⟩,
  ⟨[13,9,9],0x3189,0x4c26290000000000000000000000000000000000000000000001c8181008040200000000000000000000000000000000000000002008040201008040201,24⟩,
  ⟨[13,10,8],0x3189,0x4c2629000000000000000000000000000000000000000000000030181008040200000000000000000000000000000000000000001008040201008040201,25⟩,
  ⟨[13,10,9],0x3189,0x12826130000000000000000000000000000000000000000000001c8180c08040200000000000000000000000000000000000000002008040201008040201,26⟩,
  ⟨[13,10,10],0x2148,0x2613000000000000000000000000000000000000000000000000180c06040200000000000000000000000000000000000000000010040201008040201,27⟩,
  ⟨[13,11,7],0x3189,0x4c2629000000000000000000000000000000000000000000000030181008040200000000000000000000000000000000000000001008040201008040201,28⟩,
  ⟨[13,11,8],0x3189,0x1282613000000000000000000000000000000000000000000000030180c08040200000000000000000000000000000000000000001008040201008040201,29⟩,
  ⟨[13,11,9],0x2148,0x2613000000000000000000000000000000000000000000000000180c06040200000000000000000000000000000000000000000010040201008040201,30⟩]
def gateData12 : Array RowGate := #[
  ⟨[13,11,10],0x1108,0x13000000000000000000000000000000000000000000000000000c06030200000000000000000000000000000000000000000008080201008040201,31⟩,
  ⟨[13,11,11],0x1107,0x13000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000040201008040201,32⟩,
  ⟨[13,12,7],0x3189,0x1282613000000000000000000000000000000000000000000000030180c08040200000000000000000000000000000000000000001008040201008040201,33⟩,
  ⟨[13,12,8],0x2148,0x2613000000000000000000000000000000000000000000000000180c06040200000000000000000000000000000000000000000008040201008040201,34⟩,
  ⟨[13,12,9],0x1108,0x13000000000000000000000000000000000000000000000000000c06030200000000000000000000000000000000000000000008040201008040201,35⟩,
  ⟨[13,12,10],0x1107,0x13000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000040201008040201,36⟩,
  ⟨[13,12,11],0x1107,0x8000000000000000000000000000000000000000000000000004206030180000000000000000000000000000000000000000000040201008040201,37⟩,
  ⟨[13,12,12],0x1107,0x8000000000000000000000000000000000000000000000000001406030180000000000000000000000000000000000000000000080201008040201,38⟩,
  ⟨[13,13,6],0x3189,0x4c2613000000000000000000000000000000000000000000000030180c08040200000000000000000000000000000000000000001008040201008040201,39⟩,
  ⟨[13,13,7],0x2148,0x2613000000000000000000000000000000000000000000000000180c06040200000000000000000000000000000000000000000008040201008040201,40⟩,
  ⟨[13,13,8],0x2148,0x2613000000000000000000000000000000000000000000000000180c06030200000000000000000000000000000000000000000008040201008040201,41⟩,
  ⟨[13,13,9],0x1107,0x13000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000040201008040201,42⟩,
  ⟨[13,13,10],0x1107,0x8000000000000000000000000000000000000000000000000000c06030180000000000000000000000000000000000000000000040201008040201,43⟩,
  ⟨[13,13,11],0x1107,0x8000000000000000000000000000000000000000000000000001406030180000000000000000000000000000000000000000000040201008040201,44⟩,
  ⟨[13,13,12],0x5,0x1008040201,45⟩,
  ⟨[13,13,13],0x5,0x1008040201,46⟩]
def gateData13 : Array RowGate := #[
  ⟨[14,9,9],0x2148,0x52490000000000000000000000000000000000000000000000002010080984c0000000000000000000000000000000000000000008040201008040201,24⟩,
  ⟨[14,10,8],0x2148,0x52490000000000000000000000000000000000000000000000002010080984c0000000000000000000000000000000000000000008040201008040201,25⟩,
  ⟨[14,10,9],0x2148,0x90290000000000000000000000000000000000000000000000002010080404c0000000000000000000000000000000000000000008040201008040201,26⟩,
  ⟨[14,10,10],0x108,0x1008040200000000000000000000000000000000000000000010040201008040201,27⟩,
  ⟨[14,11,7],0x2148,0x52490000000000000000000000000000000000000000000000002010080984c0000000000000000000000000000000000000000008040201008040201,28⟩,
  ⟨[14,11,8],0x2148,0x52290000000000000000000000000000000000000000000000002010080404c0000000000000000000000000000000000000000008040201008040201,29⟩,
  ⟨[14,11,9],0x108,0x1008040200000000000000000000000000000000000000000010040201008040201,30⟩,
  ⟨[14,11,10],0x6,0x201008040201,31⟩,
  ⟨[14,11,11],0x6,0x201008040201,32⟩,
  ⟨[14,12,7],0x2148,0x90290000000000000000000000000000000000000000000000002010080404c0000000000000000000000000000000000000000008040201008040201,33⟩,
  ⟨[14,12,8],0x108,0x1008040200000000000000000000000000000000000000000008040201008040201,34⟩,
  ⟨[14,12,9],0x6,0x201008040201,35⟩,
  ⟨[14,12,10],0x6,0x201008040201,36⟩,
  ⟨[14,12,11],0x6,0x201008040201,37⟩,
  ⟨[14,12,12],0x5,0x1008040201,38⟩,
  ⟨[14,13,6],0x2148,0x52290000000000000000000000000000000000000000000000002010080404c0000000000000000000000000000000000000000008040201008040201,39⟩]
def gateData14 : Array RowGate := #[
  ⟨[14,13,7],0x108,0x1008040200000000000000000000000000000000000000000008040201008040201,40⟩,
  ⟨[14,13,8],0x6,0x201008040201,41⟩,
  ⟨[14,13,9],0x6,0x201008040201,42⟩,
  ⟨[14,13,10],0x6,0x201008040201,43⟩,
  ⟨[14,13,11],0x5,0x1008040201,44⟩,
  ⟨[14,13,12],0x5,0x1008040201,45⟩,
  ⟨[14,13,13],0x5,0x1008040201,46⟩,
  ⟨[14,14,6],0x2148,0x9029000000000000000000000000000000000000000000000000181008040200000000000000000000000000000000000000000008040201008040201,47⟩,
  ⟨[14,14,7],0x6,0x201008040201,48⟩,
  ⟨[14,14,8],0x6,0x201008040201,49⟩,
  ⟨[14,14,9],0x6,0x201008040201,50⟩,
  ⟨[14,14,10],0x5,0x1008040201,51⟩,
  ⟨[14,14,11],0x5,0x1008040201,52⟩,
  ⟨[14,14,12],0x5,0x1008040201,53⟩,
  ⟨[14,14,13],0x5,0x1008040201,54⟩,
  ⟨[14,14,14],0x4,0x8040201,55⟩]
def gateData15 : Array RowGate := #[
  ⟨[15,9,9],0x7,0x40201008040201,24⟩,
  ⟨[15,10,8],0x7,0x40201008040201,25⟩,
  ⟨[15,10,9],0x6,0x201008040201,26⟩,
  ⟨[15,10,10],0x6,0x201008040201,27⟩,
  ⟨[15,11,7],0x7,0x40201008040201,28⟩,
  ⟨[15,11,8],0x6,0x201008040201,29⟩,
  ⟨[15,11,9],0x6,0x201008040201,30⟩,
  ⟨[15,11,10],0x6,0x201008040201,31⟩,
  ⟨[15,11,11],0x6,0x201008040201,32⟩,
  ⟨[15,12,7],0x6,0x201008040201,33⟩,
  ⟨[15,12,8],0x6,0x201008040201,34⟩,
  ⟨[15,12,9],0x6,0x201008040201,35⟩,
  ⟨[15,12,10],0x6,0x201008040201,36⟩,
  ⟨[15,12,11],0x5,0x1008040201,37⟩,
  ⟨[15,12,12],0x5,0x1008040201,38⟩,
  ⟨[15,13,6],0x6,0x201008040201,39⟩]
def gateData16 : Array RowGate := #[
  ⟨[15,13,7],0x6,0x201008040201,40⟩,
  ⟨[15,13,8],0x6,0x201008040201,41⟩,
  ⟨[15,13,9],0x6,0x201008040201,42⟩,
  ⟨[15,13,10],0x5,0x1008040201,43⟩,
  ⟨[15,13,11],0x5,0x1008040201,44⟩,
  ⟨[15,13,12],0x5,0x1008040201,45⟩,
  ⟨[15,13,13],0x5,0x2008040201,46⟩,
  ⟨[15,14,6],0x6,0x201008040201,47⟩,
  ⟨[15,14,7],0x6,0x201008040201,48⟩,
  ⟨[15,14,8],0x6,0x201008040201,49⟩,
  ⟨[15,14,9],0x5,0x1008040201,50⟩,
  ⟨[15,14,10],0x5,0x1008040201,51⟩,
  ⟨[15,14,11],0x5,0x1008040201,52⟩,
  ⟨[15,14,12],0x5,0x2008040201,53⟩,
  ⟨[15,14,13],0x4,0x8040201,54⟩,
  ⟨[15,14,14],0x4,0x8040201,55⟩]
def gateData17 : Array RowGate := #[
  ⟨[15,15,6],0x6,0x201008040201,56⟩,
  ⟨[15,15,7],0x6,0x201008040201,57⟩,
  ⟨[15,15,8],0x5,0x1008040201,58⟩,
  ⟨[15,15,9],0x5,0x1008040201,59⟩,
  ⟨[15,15,10],0x5,0x1008040201,60⟩,
  ⟨[15,15,11],0x5,0x1008040201,61⟩,
  ⟨[15,15,12],0x4,0x8040201,62⟩,
  ⟨[15,15,13],0x4,0x8040201,63⟩,
  ⟨[15,15,14],0x4,0x8040201,64⟩,
  ⟨[15,15,15],0x4,0x10040201,65⟩,
  ⟨[16,9,9],0x6,0x201008040201,24⟩,
  ⟨[16,10,8],0x6,0x201008040201,25⟩,
  ⟨[16,10,9],0x6,0x201008040201,26⟩,
  ⟨[16,10,10],0x6,0x201008040201,27⟩,
  ⟨[16,11,7],0x6,0x201008040201,28⟩,
  ⟨[16,11,8],0x6,0x201008040201,29⟩]
def gateData18 : Array RowGate := #[
  ⟨[16,11,9],0x6,0x201008040201,30⟩,
  ⟨[16,11,10],0x6,0x201008040201,31⟩,
  ⟨[16,11,11],0x5,0x1008040201,32⟩,
  ⟨[16,12,7],0x6,0x201008040201,33⟩,
  ⟨[16,12,8],0x6,0x201008040201,34⟩,
  ⟨[16,12,9],0x6,0x201008040201,35⟩,
  ⟨[16,12,10],0x5,0x1008040201,36⟩,
  ⟨[16,12,11],0x5,0x1008040201,37⟩,
  ⟨[16,12,12],0x5,0x1008040201,38⟩,
  ⟨[16,13,6],0x6,0x201008040201,39⟩,
  ⟨[16,13,7],0x6,0x201008040201,40⟩,
  ⟨[16,13,8],0x6,0x201008040201,41⟩,
  ⟨[16,13,9],0x5,0x1008040201,42⟩,
  ⟨[16,13,10],0x5,0x1008040201,43⟩,
  ⟨[16,13,11],0x5,0x1008040201,44⟩,
  ⟨[16,13,12],0x5,0x1008040201,45⟩]
def gateData19 : Array RowGate := #[
  ⟨[16,13,13],0x4,0x8040201,46⟩,
  ⟨[16,14,6],0x6,0x201008040201,47⟩,
  ⟨[16,14,7],0x6,0x201008040201,48⟩,
  ⟨[16,14,8],0x5,0x1008040201,49⟩,
  ⟨[16,14,9],0x5,0x1008040201,50⟩,
  ⟨[16,14,10],0x5,0x1008040201,51⟩,
  ⟨[16,14,11],0x5,0x1008040201,52⟩,
  ⟨[16,14,12],0x4,0x8040201,53⟩,
  ⟨[16,14,13],0x4,0x8040201,54⟩,
  ⟨[16,14,14],0x4,0x8040201,55⟩,
  ⟨[16,15,6],0x6,0x201008040201,56⟩,
  ⟨[16,15,7],0x5,0x1008040201,57⟩,
  ⟨[16,15,8],0x5,0x1008040201,58⟩,
  ⟨[16,15,9],0x5,0x1008040201,59⟩,
  ⟨[16,15,10],0x5,0x1008040201,60⟩,
  ⟨[16,15,11],0x4,0x8040201,61⟩]
def gateData20 : Array RowGate := #[
  ⟨[16,15,12],0x4,0x8040201,62⟩,
  ⟨[16,15,13],0x4,0x8040201,63⟩,
  ⟨[16,16,5],0x6,0x201008040201,66⟩,
  ⟨[16,16,6],0x5,0x1008040201,67⟩,
  ⟨[16,16,7],0x5,0x1008040201,68⟩,
  ⟨[16,16,8],0x5,0x1008040201,69⟩,
  ⟨[16,16,9],0x5,0x1008040201,70⟩,
  ⟨[16,16,10],0x4,0x8040201,71⟩,
  ⟨[16,16,11],0x4,0x8040201,72⟩,
  ⟨[16,16,12],0x4,0x8040201,73⟩,
  ⟨[17,9,9],0x6,0x201008040201,24⟩,
  ⟨[17,10,8],0x6,0x201008040201,25⟩,
  ⟨[17,10,9],0x6,0x201008040201,26⟩,
  ⟨[17,10,10],0x6,0x201008040201,27⟩,
  ⟨[17,11,7],0x6,0x201008040201,28⟩,
  ⟨[17,11,8],0x6,0x201008040201,29⟩]
def gateData21 : Array RowGate := #[
  ⟨[17,11,9],0x6,0x201008040201,30⟩,
  ⟨[17,11,10],0x5,0x1008040201,31⟩,
  ⟨[17,11,11],0x5,0x1008040201,32⟩,
  ⟨[17,12,7],0x6,0x201008040201,33⟩,
  ⟨[17,12,8],0x6,0x201008040201,34⟩,
  ⟨[17,12,9],0x5,0x1008040201,35⟩,
  ⟨[17,12,10],0x5,0x1008040201,36⟩,
  ⟨[17,12,11],0x5,0x1008040201,37⟩,
  ⟨[17,12,12],0x5,0x1008040201,38⟩,
  ⟨[17,13,6],0x6,0x201008040201,39⟩,
  ⟨[17,13,7],0x6,0x201008040201,40⟩,
  ⟨[17,13,8],0x5,0x1008040201,41⟩,
  ⟨[17,13,9],0x5,0x1008040201,42⟩,
  ⟨[17,13,10],0x5,0x1008040201,43⟩,
  ⟨[17,13,11],0x5,0x1008040201,44⟩,
  ⟨[17,13,12],0x4,0x8040201,45⟩]
def gateData22 : Array RowGate := #[
  ⟨[17,14,6],0x6,0x201008040201,47⟩,
  ⟨[17,14,7],0x5,0x1008040201,48⟩,
  ⟨[17,14,8],0x5,0x1008040201,49⟩,
  ⟨[17,14,9],0x5,0x1008040201,50⟩,
  ⟨[17,14,10],0x5,0x1008040201,51⟩,
  ⟨[17,14,11],0x4,0x8040201,52⟩,
  ⟨[17,15,6],0x5,0x1008040201,56⟩,
  ⟨[17,15,7],0x5,0x1008040201,57⟩,
  ⟨[17,15,8],0x5,0x1008040201,58⟩,
  ⟨[17,15,9],0x5,0x1008040201,59⟩,
  ⟨[17,15,10],0x4,0x8040201,60⟩,
  ⟨[17,16,5],0x5,0x1008040201,66⟩,
  ⟨[17,16,6],0x5,0x1008040201,67⟩,
  ⟨[17,16,7],0x5,0x1008040201,68⟩,
  ⟨[17,16,8],0x5,0x1008040201,69⟩,
  ⟨[17,16,9],0x4,0x8040201,70⟩]
def gateData23 : Array RowGate := #[
  ⟨[17,17,5],0x5,0x1008040201,78⟩,
  ⟨[17,17,6],0x5,0x1008040201,79⟩,
  ⟨[17,17,7],0x5,0x1008040201,80⟩,
  ⟨[17,17,8],0x4,0x8040201,81⟩,
  ⟨[18,9,9],0x6,0x201008040201,24⟩,
  ⟨[18,10,8],0x6,0x201008040201,25⟩,
  ⟨[18,10,9],0x6,0x201008040201,26⟩,
  ⟨[18,10,10],0x5,0x1008040201,27⟩,
  ⟨[18,11,7],0x6,0x201008040201,28⟩,
  ⟨[18,11,8],0x6,0x201008040201,29⟩,
  ⟨[18,11,9],0x5,0x1008040201,30⟩,
  ⟨[18,11,10],0x5,0x1008040201,31⟩,
  ⟨[18,11,11],0x5,0x1008040201,32⟩,
  ⟨[18,12,7],0x6,0x201008040201,33⟩,
  ⟨[18,12,8],0x5,0x1008040201,34⟩,
  ⟨[18,12,9],0x5,0x1008040201,35⟩]
def gateData24 : Array RowGate := #[
  ⟨[18,12,10],0x5,0x1008040201,36⟩,
  ⟨[18,13,6],0x6,0x201008040201,39⟩,
  ⟨[18,13,7],0x5,0x1008040201,40⟩,
  ⟨[18,13,8],0x5,0x1008040201,41⟩,
  ⟨[18,13,9],0x5,0x1008040201,42⟩,
  ⟨[18,14,6],0x5,0x1008040201,47⟩,
  ⟨[18,14,7],0x5,0x1008040201,48⟩,
  ⟨[18,14,8],0x5,0x1008040201,49⟩,
  ⟨[18,15,6],0x5,0x1008040201,56⟩,
  ⟨[18,15,7],0x5,0x1008040201,57⟩,
  ⟨[18,16,5],0x5,0x1008040201,66⟩,
  ⟨[18,16,6],0x5,0x1008040201,67⟩,
  ⟨[18,17,5],0x5,0x1008040201,78⟩,
  ⟨[19,9,9],0x6,0x201008040201,24⟩,
  ⟨[19,10,8],0x6,0x201008040201,25⟩,
  ⟨[19,10,9],0x5,0x1008040201,26⟩]
def gateData25 : Array RowGate := #[
  ⟨[19,11,7],0x6,0x201008040201,28⟩,
  ⟨[19,11,8],0x5,0x1008040201,29⟩,
  ⟨[19,12,7],0x5,0x1008040201,33⟩,
  ⟨[19,13,6],0x5,0x1008040201,39⟩,
  ⟨[9,9,9,9],0x1147,0x1400000000000000000000000000000000000000000000000148a43d1e8f40000000000000000000000000000000000000000000080402008040201,156⟩,
  ⟨[10,9,9,9],0x1107,0x14000000000000000000000000000000000000000000000000005a2d0a0500000000000000000000000000000000000000000000080402008040201,156⟩,
  ⟨[10,10,9,9],0xc7,0x2d0a0500000000000000000000000000000000000000000000a00402008040201,157⟩,
  ⟨[10,10,10,8],0x1107,0x1400000000000000000000000000000000000000000000000000582d0a0500000000000000000000000000000000000000000000080402008040201,158⟩,
  ⟨[10,10,10,9],0xc6,0x2c0a0500000000000000000000000000000000000000000000000402010040201,159⟩,
  ⟨[10,10,10,10],0xc6,0x2c1e8500000000000000000000000000000000000000000000000402010040201,160⟩,
  ⟨[11,9,9,9],0xc7,0x2d0a0500000000000000000000000000000000000000000000080402008040201,156⟩,
  ⟨[11,10,9,9],0xc6,0x2d0a0500000000000000000000000000000000000000000000000402008040201,157⟩,
  ⟨[11,10,10,8],0xc6,0x2d0a0500000000000000000000000000000000000000000000000402008040201,158⟩,
  ⟨[11,10,10,9],0xc6,0x2c0a0500000000000000000000000000000000000000000000000402010040201,159⟩,
  ⟨[11,10,10,10],0xc5,0x2c0a0500000000000000000000000000000000000000000000000002010040201,160⟩,
  ⟨[11,11,9,9],0xc6,0x2c0a0500000000000000000000000000000000000000000000000402010040201,161⟩]
def gateData26 : Array RowGate := #[
  ⟨[11,11,10,8],0xc6,0x2c0a0500000000000000000000000000000000000000000000000402010040201,162⟩,
  ⟨[11,11,10,9],0xc5,0x2c168500000000000000000000000000000000000000000000000002010040201,163⟩,
  ⟨[11,11,10,10],0x85,0x168500000000000000000000000000000000000000000000000002010040201,164⟩,
  ⟨[11,11,11,7],0xc6,0x2c0a0500000000000000000000000000000000000000000000000402010040201,165⟩,
  ⟨[11,11,11,8],0xc5,0x2c0a0500000000000000000000000000000000000000000000000002010040201,166⟩,
  ⟨[11,11,11,9],0x85,0x168500000000000000000000000000000000000000000000000002010040201,167⟩,
  ⟨[11,11,11,10],0x85,0x160500000000000000000000000000000000000000000000000002010040201,168⟩,
  ⟨[11,11,11,11],0x4,0x10040201,169⟩,
  ⟨[12,9,9,9],0xc6,0x23050280000000000000000000000000000000000000000000000402008040201,156⟩,
  ⟨[12,10,9,9],0xc5,0x51118280000000000000000000000000000000000000000000000002010040201,157⟩,
  ⟨[12,10,10,8],0xc5,0x51050280000000000000000000000000000000000000000000000002010040201,158⟩,
  ⟨[12,10,10,9],0x5,0x2010040201,159⟩,
  ⟨[12,10,10,10],0x4,0x10040201,160⟩,
  ⟨[12,11,9,9],0x5,0x2010040201,161⟩,
  ⟨[12,11,10,8],0x5,0x2010040201,162⟩,
  ⟨[12,11,10,9],0x4,0x10040201,163⟩]
def gateData27 : Array RowGate := #[
  ⟨[12,11,10,10],0x4,0x10040201,164⟩,
  ⟨[12,11,11,7],0x5,0x2010040201,165⟩,
  ⟨[12,11,11,8],0x4,0x10040201,166⟩,
  ⟨[12,11,11,9],0x4,0x10040201,167⟩,
  ⟨[12,11,11,10],0x4,0x10040201,168⟩,
  ⟨[12,11,11,11],0x4,0x10040201,169⟩,
  ⟨[12,12,9,9],0x4,0x10040201,170⟩,
  ⟨[12,12,10,8],0x4,0x10040201,171⟩,
  ⟨[12,12,10,9],0x4,0x10040201,172⟩,
  ⟨[12,12,10,10],0x4,0x10040201,173⟩,
  ⟨[12,12,11,7],0x4,0x10040201,174⟩,
  ⟨[12,12,11,8],0x4,0x10040201,175⟩,
  ⟨[12,12,11,9],0x4,0x10040201,176⟩,
  ⟨[12,12,11,10],0x4,0x10080201,177⟩,
  ⟨[12,12,11,11],0x3,0x80201,178⟩,
  ⟨[12,12,12,7],0x4,0x10040201,179⟩]
def gateData28 : Array RowGate := #[
  ⟨[12,12,12,8],0x4,0x10040201,180⟩,
  ⟨[12,12,12,9],0x4,0x10080201,181⟩,
  ⟨[12,12,12,10],0x3,0x80201,182⟩,
  ⟨[12,12,12,11],0x3,0x80201,183⟩,
  ⟨[12,12,12,12],0x3,0x80201,184⟩,
  ⟨[13,9,9,9],0x5,0x2008040201,156⟩,
  ⟨[13,10,9,9],0x5,0x2010040201,157⟩,
  ⟨[13,10,10,8],0x5,0x2010040201,158⟩,
  ⟨[13,10,10,9],0x4,0x10040201,159⟩,
  ⟨[13,10,10,10],0x4,0x10040201,160⟩,
  ⟨[13,11,9,9],0x4,0x10040201,161⟩,
  ⟨[13,11,10,8],0x4,0x10040201,162⟩,
  ⟨[13,11,10,9],0x4,0x10040201,163⟩,
  ⟨[13,11,10,10],0x4,0x10040201,164⟩,
  ⟨[13,11,11,7],0x4,0x10040201,165⟩,
  ⟨[13,11,11,8],0x4,0x10040201,166⟩]
def gateData29 : Array RowGate := #[
  ⟨[13,11,11,9],0x4,0x10040201,167⟩,
  ⟨[13,11,11,10],0x4,0x10040201,168⟩,
  ⟨[13,11,11,11],0x3,0x40201,169⟩,
  ⟨[13,12,9,9],0x4,0x10040201,170⟩,
  ⟨[13,12,10,8],0x4,0x10040201,171⟩,
  ⟨[13,12,10,9],0x4,0x10080201,172⟩,
  ⟨[13,12,10,10],0x4,0x10040201,173⟩,
  ⟨[13,12,11,7],0x4,0x10040201,174⟩,
  ⟨[13,12,11,8],0x4,0x10040201,175⟩,
  ⟨[13,12,11,9],0x4,0x10040201,176⟩,
  ⟨[13,12,11,10],0x3,0x80201,177⟩,
  ⟨[13,12,11,11],0x3,0x80201,178⟩,
  ⟨[13,12,12,7],0x4,0x10080201,179⟩,
  ⟨[13,12,12,8],0x4,0x10040201,180⟩,
  ⟨[13,12,12,9],0x3,0x80201,181⟩,
  ⟨[13,12,12,10],0x3,0x80201,182⟩]
def gateData30 : Array RowGate := #[
  ⟨[13,12,12,11],0x3,0x80201,183⟩,
  ⟨[13,12,12,12],0x3,0x80201,184⟩,
  ⟨[13,13,9,9],0x4,0x10080201,185⟩,
  ⟨[13,13,10,8],0x4,0x10080201,186⟩,
  ⟨[13,13,10,9],0x4,0x10040201,187⟩,
  ⟨[13,13,10,10],0x3,0x80201,188⟩,
  ⟨[13,13,11,7],0x4,0x10080201,189⟩,
  ⟨[13,13,11,8],0x4,0x10040201,190⟩,
  ⟨[13,13,11,9],0x3,0x80201,191⟩,
  ⟨[13,13,11,10],0x3,0x80201,192⟩,
  ⟨[13,13,11,11],0x3,0x80201,193⟩,
  ⟨[13,13,12,7],0x4,0x10040201,194⟩,
  ⟨[13,13,12,8],0x3,0x80201,195⟩,
  ⟨[13,13,12,9],0x3,0x80201,196⟩,
  ⟨[13,13,12,10],0x3,0x80201,197⟩,
  ⟨[13,13,12,11],0x3,0x80201,198⟩]
def gateData31 : Array RowGate := #[
  ⟨[13,13,12,12],0x3,0x80201,199⟩,
  ⟨[13,13,13,6],0x4,0x10040201,200⟩,
  ⟨[13,13,13,7],0x3,0x80201,201⟩,
  ⟨[13,13,13,8],0x3,0x80201,202⟩,
  ⟨[13,13,13,9],0x3,0x80201,203⟩,
  ⟨[13,13,13,10],0x3,0x80201,204⟩,
  ⟨[13,13,13,11],0x3,0x80201,205⟩,
  ⟨[14,9,9,9],0x5,0x2008040201,156⟩,
  ⟨[14,10,9,9],0x4,0x10040201,157⟩,
  ⟨[14,10,10,8],0x4,0x10040201,158⟩,
  ⟨[14,10,10,9],0x4,0x10040201,159⟩,
  ⟨[14,10,10,10],0x4,0x10040201,160⟩,
  ⟨[14,11,9,9],0x4,0x10040201,161⟩,
  ⟨[14,11,10,8],0x4,0x10040201,162⟩,
  ⟨[14,11,10,9],0x4,0x10040201,163⟩,
  ⟨[14,11,10,10],0x4,0x10040201,164⟩]
def gateData32 : Array RowGate := #[
  ⟨[14,11,11,7],0x4,0x10040201,165⟩,
  ⟨[14,11,11,8],0x4,0x10040201,166⟩,
  ⟨[14,11,11,9],0x4,0x10040201,167⟩,
  ⟨[14,11,11,10],0x3,0x80201,168⟩,
  ⟨[14,11,11,11],0x3,0x40201,169⟩,
  ⟨[14,12,9,9],0x4,0x10040201,170⟩,
  ⟨[14,12,10,8],0x4,0x10040201,171⟩,
  ⟨[14,12,10,9],0x4,0x10080201,172⟩,
  ⟨[14,12,10,10],0x3,0x80201,173⟩,
  ⟨[14,12,11,7],0x4,0x10040201,174⟩,
  ⟨[14,12,11,8],0x4,0x10040201,175⟩,
  ⟨[14,12,11,9],0x3,0x80201,176⟩,
  ⟨[14,12,11,10],0x3,0x80201,177⟩,
  ⟨[14,12,11,11],0x3,0x80201,178⟩,
  ⟨[14,12,12,7],0x4,0x10080201,179⟩,
  ⟨[14,12,12,8],0x3,0x80201,180⟩]
def gateData33 : Array RowGate := #[
  ⟨[14,12,12,9],0x3,0x80201,181⟩,
  ⟨[14,12,12,10],0x3,0x80201,182⟩,
  ⟨[14,13,9,9],0x4,0x10080201,185⟩,
  ⟨[14,13,10,8],0x4,0x10080201,186⟩,
  ⟨[14,13,10,9],0x3,0x80201,187⟩,
  ⟨[14,13,10,10],0x3,0x80201,188⟩,
  ⟨[14,13,11,7],0x4,0x10080201,189⟩,
  ⟨[14,13,11,8],0x3,0x80201,190⟩,
  ⟨[14,13,11,9],0x3,0x80201,191⟩,
  ⟨[14,13,11,10],0x3,0xa00201,192⟩,
  ⟨[14,13,12,7],0x3,0x80201,194⟩,
  ⟨[14,13,12,8],0x3,0x80201,195⟩,
  ⟨[14,13,12,9],0x3,0xa00201,196⟩,
  ⟨[14,13,13,6],0x3,0x80201,200⟩,
  ⟨[14,13,13,7],0x3,0x80201,201⟩,
  ⟨[14,13,13,8],0x3,0x80201,202⟩]
def gateData34 : Array RowGate := #[
  ⟨[14,14,9,9],0x3,0x80201,208⟩,
  ⟨[14,14,10,8],0x3,0x80201,209⟩,
  ⟨[14,14,10,9],0x3,0x80201,210⟩,
  ⟨[14,14,10,10],0x3,0xa00201,211⟩,
  ⟨[14,14,11,7],0x3,0x80201,212⟩,
  ⟨[14,14,11,8],0x3,0x80201,213⟩,
  ⟨[14,14,11,9],0x3,0xa00201,214⟩,
  ⟨[14,14,12,7],0x3,0x80201,217⟩,
  ⟨[14,14,12,8],0x3,0xa00201,218⟩,
  ⟨[14,14,13,6],0x3,0x80201,223⟩,
  ⟨[14,14,13,7],0x3,0xa00201,224⟩,
  ⟨[14,14,14,6],0x3,0x80201,231⟩,
  ⟨[15,9,9,9],0x4,0x10040201,156⟩,
  ⟨[15,10,9,9],0x4,0x10040201,157⟩,
  ⟨[15,10,10,8],0x4,0x10040201,158⟩,
  ⟨[15,10,10,9],0x4,0x10040201,159⟩]
def gateData35 : Array RowGate := #[
  ⟨[15,10,10,10],0x4,0x10040201,160⟩,
  ⟨[15,11,9,9],0x4,0x10040201,161⟩,
  ⟨[15,11,10,8],0x4,0x10040201,162⟩,
  ⟨[15,11,10,9],0x4,0x140040201,163⟩,
  ⟨[15,11,10,10],0x3,0x40201,164⟩,
  ⟨[15,11,11,7],0x4,0x10040201,165⟩,
  ⟨[15,11,11,8],0x4,0x10040201,166⟩,
  ⟨[15,11,11,9],0x3,0x40201,167⟩,
  ⟨[15,12,9,9],0x4,0x140040201,170⟩,
  ⟨[15,12,10,8],0x4,0x140040201,171⟩,
  ⟨[15,12,10,9],0x3,0x80201,172⟩,
  ⟨[15,12,11,7],0x4,0x140040201,174⟩,
  ⟨[15,12,11,8],0x3,0x40201,175⟩,
  ⟨[15,12,12,7],0x3,0x80201,179⟩,
  ⟨[15,13,9,9],0x3,0x80201,185⟩,
  ⟨[15,13,10,8],0x3,0x80201,186⟩]
def gateData36 : Array RowGate := #[
  ⟨[15,13,11,7],0x3,0x80201,189⟩,
  ⟨[16,9,9,9],0x4,0x10040201,156⟩,
  ⟨[16,10,9,9],0x4,0x10040201,157⟩,
  ⟨[16,10,10,8],0x4,0x10040201,158⟩,
  ⟨[9,9,9,9,9],0x84,0x2c15c0000000000000000000000000000000000000000000000000010080201,404⟩,
  ⟨[10,9,9,9,9],0x44,0xf40000000000000000000000000000000000000000000000000010080201,404⟩,
  ⟨[10,10,9,9,9],0x3,0x80201,405⟩,
  ⟨[10,10,10,9,9],0x3,0x80201,406⟩,
  ⟨[10,10,10,10,8],0x3,0x80201,407⟩,
  ⟨[10,10,10,10,9],0x3,0x80201,408⟩,
  ⟨[10,10,10,10,10],0x3,0x80201,409⟩,
  ⟨[11,9,9,9,9],0x3,0x80201,404⟩,
  ⟨[11,10,9,9,9],0x3,0x80201,405⟩,
  ⟨[11,10,10,9,9],0x3,0x80201,406⟩,
  ⟨[11,10,10,10,8],0x3,0x80201,407⟩,
  ⟨[11,10,10,10,9],0x3,0x80201,408⟩]
def gateData37 : Array RowGate := #[
  ⟨[11,10,10,10,10],0x3,0x80201,409⟩,
  ⟨[11,11,9,9,9],0x3,0x80201,410⟩,
  ⟨[11,11,10,9,9],0x3,0x80201,411⟩,
  ⟨[11,11,10,10,8],0x3,0x80201,412⟩,
  ⟨[11,11,10,10,9],0x3,0x80201,413⟩,
  ⟨[11,11,10,10,10],0x2,0x201,414⟩,
  ⟨[11,11,11,9,9],0x3,0x80201,415⟩,
  ⟨[11,11,11,10,8],0x3,0x80201,416⟩,
  ⟨[11,11,11,10,9],0x2,0x201,417⟩,
  ⟨[11,11,11,10,10],0x2,0x401,418⟩,
  ⟨[11,11,11,11,7],0x3,0x80201,419⟩,
  ⟨[11,11,11,11,8],0x2,0x201,420⟩,
  ⟨[11,11,11,11,9],0x2,0x401,421⟩,
  ⟨[11,11,11,11,10],0x2,0x401,422⟩,
  ⟨[12,9,9,9,9],0x3,0x80201,404⟩,
  ⟨[12,10,9,9,9],0x3,0x80201,405⟩]
def gateData38 : Array RowGate := #[
  ⟨[12,10,10,9,9],0x3,0xa00201,406⟩,
  ⟨[12,10,10,10,8],0x3,0x80201,407⟩,
  ⟨[12,10,10,10,9],0x3,0x80201,408⟩,
  ⟨[12,10,10,10,10],0x2,0x201,409⟩,
  ⟨[12,11,9,9,9],0x3,0xa00201,410⟩,
  ⟨[12,11,10,9,9],0x3,0x80201,411⟩,
  ⟨[12,11,10,10,8],0x3,0x80201,412⟩,
  ⟨[12,11,10,10,9],0x2,0x201,413⟩,
  ⟨[12,11,11,9,9],0x2,0x201,415⟩,
  ⟨[12,11,11,10,8],0x2,0x201,416⟩,
  ⟨[12,11,11,11,7],0x2,0x201,419⟩,
  ⟨[12,12,9,9,9],0x3,0x80201,424⟩,
  ⟨[12,12,10,9,9],0x2,0x201,425⟩,
  ⟨[12,12,10,10,8],0x2,0x201,426⟩,
  ⟨[13,9,9,9,9],0x3,0x80201,404⟩,
  ⟨[13,10,9,9,9],0x3,0x80201,405⟩]
def gateData39 : Array RowGate := #[
  ⟨[9,9,9,9,9,9],0x2,0x201,580⟩,
  ⟨[10,9,9,9,9,9],0x2,0x201,580⟩,
  ⟨[10,10,9,9,9,9],0x2,0x401,581⟩]
def buckets : Array (Array RowGate) := #[gateData0,gateData1,gateData2,gateData3,gateData4,gateData5,gateData6,gateData7,gateData8,gateData9,gateData10,gateData11,gateData12,gateData13,gateData14,gateData15,gateData16,gateData17,gateData18,gateData19,gateData20,gateData21,gateData22,gateData23,gateData24,gateData25,gateData26,gateData27,gateData28,gateData29,gateData30,gateData31,gateData32,gateData33,gateData34,gateData35,gateData36,gateData37,gateData38,gateData39]
def gateData (i : ℕ) : RowGate :=
  ((buckets[i/16]?).getD #[])[i%16]?.getD default
def gateCount : ℕ := 627
def origins : ℕ → List ℕ
  | 2 => [0]
  | 3 => [1,1,1,1,1,1,1,1,1,1,1,0]
  | 4 => [105,105,105,105,105,105,105,105,2,121,121,121,121,121,121,121,2,134,134,134,134,134,2,144,144,144,144,2,151,151,2,155,2,2,2,2,2,2,2,2,2,2,2,2,2,0]
  | 5 => [322,322,322,322,66,363,363,363,66,394,66,66,66,66,66,66,66,66,66,66,3,368,368,78,396,78,78,78,78,78,78,78,78,78,78,3,91,91,91,91,91,91,91,91,91,3,106,106,106,106,106,106,106,106,3,122,122,122,122,122,122,3,135,135,135,135,135,3,145,145,145,3,152,152,3,3,3,3,3,3,3,3,3,3,3,3,3,0]
  | 6 => [497,497,497,200,541,541,200,200,200,200,200,200,200,200,200,39,553,223,223,223,223,223,223,223,223,39,255,255,255,255,255,255,255,39,297,297,297,297,297,39,345,345,345,345,39,385,385,39,403,39,39,39,39,39,39,39,39,39,39,4,555,231,231,231,231,231,231,231,231,47,263,263,263,263,263,263,47,305,305,305,305,305,47,352,352,352,47,389,389,47,47,47,47,47,47,47,47,47,47,47,4,272,272,272,272,272,272,56,314,314,314,314,56,358,358,358,56,392,56,56,56,56,56,56,56,56,56,56,4,323,323,323,323,67,364,364,67,395,67,67,67,67,67,67,67,67,67,67,4,369,369,79,79,79,79,79,79,79,79,79,79,4,92,92,92,92,92,92,92,92,92,4,107,107,107,107,107,107,107,4,123,123,123,123,123,123,4,136,136,136,136,4,146,146,146,4,153,4,4,4,4,4,4,4,4,4,4,4,4,4,0]
  | 7 => [602,602,419,618,419,419,419,419,419,419,419,165,433,433,433,433,433,433,165,462,462,462,462,462,165,512,512,512,165,565,565,165,165,165,165,165,165,165,165,165,28,442,442,442,442,442,442,174,471,471,471,471,174,521,521,521,174,571,174,174,174,174,174,174,174,174,174,28,486,486,486,486,189,534,534,189,576,189,189,189,189,189,189,189,189,28,548,548,212,212,212,212,212,212,212,212,212,28,244,244,244,244,244,244,244,28,286,286,286,286,286,286,28,334,334,334,334,28,376,376,376,28,400,28,28,28,28,28,28,28,28,28,28,28,5,447,447,447,447,447,179,476,476,476,476,179,526,526,179,573,179,179,179,179,179,179,179,179,33,491,491,491,194,538,538,194,194,194,194,194,194,194,194,194,33,551,217,217,217,217,217,217,217,217,33,249,249,249,249,249,249,249,33,291,291,291,291,291,33,339,339,339,339,33,381,381,33,402,33,33,33,33,33,33,33,33,33,33,5,498,498,498,201,542,201,201,201,201,201,201,201,201,40,554,224,224,224,224,224,224,224,224,40,256,256,256,256,256,256,40,298,298,298,298,298,40,346,346,346,40,386,386,40,40,40,40,40,40,40,40,40,40,40,5,232,232,232,232,232,232,232,48,264,264,264,264,264,264,48,306,306,306,306,48,353,353,353,48,390,48,48,48,48,48,48,48,48,48,48,5,273,273,273,273,273,57,315,315,315,315,57,359,359,57,393,57,57,57,57,57,57,57,57,57,57,5,324,324,324,68,365,365,68,68,68,68,68,68,68,68,68,68,5,370,80,80,80,80,80,80,80,80,80,80,5,93,93,93,93,93,93,93,93,5,108,108,108,108,108,108,108,5,124,124,124,124,124,5,137,137,137,137,5,147,147,5,154,5,5,5,5,5,5,5,5,5,5,5,5,0]
  | 8 => [584,584,584,584,584,407,590,590,590,407,609,609,407,407,407,407,407,407,407,407,158,595,595,595,412,614,412,412,412,412,412,412,412,158,621,426,426,426,426,426,426,426,158,455,455,455,455,455,158,505,505,505,505,158,558,558,158,579,158,158,158,158,158,158,158,158,158,25,599,599,416,617,416,416,416,416,416,416,416,162,430,430,430,430,430,430,162,459,459,459,459,459,162,509,509,509,162,562,562,162,162,162,162,162,162,162,162,162,25,439,439,439,439,439,439,171,468,468,468,468,171,518,518,518,171,569,171,171,171,171,171,171,171,171,171,25,483,483,483,483,186,531,531,186,575,186,186,186,186,186,186,186,186,25,545,545,209,209,209,209,209,209,209,209,209,25,241,241,241,241,241,241,241,25,283,283,283,283,283,283,25,331,331,331,331,25,373,373,373,25,398,25,25,25,25,25,25,25,25,25,25,25,6,603,603,420,420,420,420,420,420,420,166,434,434,434,434,434,434,166,463,463,463,463,166,513,513,513,166,566,166,166,166,166,166,166,166,166,166,29,443,443,443,443,443,175,472,472,472,472,175,522,522,175,572,175,175,175,175,175,175,175,175,29,487,487,487,190,535,535,190,190,190,190,190,190,190,190,190,29,549,213,213,213,213,213,213,213,213,29,245,245,245,245,245,245,245,29,287,287,287,287,287,29,335,335,335,335,29,377,377,29,401,29,29,29,29,29,29,29,29,29,29,6,448,448,448,448,448,180,477,477,477,180,527,527,180,180,180,180,180,180,180,180,180,34,492,492,492,195,539,195,195,195,195,195,195,195,195,34,552,218,218,218,218,218,218,218,218,34,250,250,250,250,250,250,34,292,292,292,292,292,34,340,340,340,34,382,382,34,34,34,34,34,34,34,34,34,34,34,6,499,499,202,543,202,202,202,202,202,202,202,202,41,225,225,225,225,225,225,225,41,257,257,257,257,257,257,41,299,299,299,299,41,347,347,347,41,387,41,41,41,41,41,41,41,41,41,41,6,233,233,233,233,233,233,233,49,265,265,265,265,265,49,307,307,307,307,49,354,354,49,391,49,49,49,49,49,49,49,49,49,49,6,274,274,274,274,274,58,316,316,316,58,360,360,58,58,58,58,58,58,58,58,58,58,6,325,325,325,69,366,69,69,69,69,69,69,69,69,69,69,6,371,81,81,81,81,81,81,81,81,81,6,94,94,94,94,94,94,94,94,6,109,109,109,109,109,109,6,125,125,125,125,125,6,138,138,138,6,148,148,6,6,6,6,6,6,6,6,6,6,6,6,6,0]
  | 9 => [624,624,624,580,625,580,580,580,580,580,580,404,626,581,581,581,581,581,581,404,587,587,587,587,404,606,606,606,404,622,404,404,404,404,404,404,404,404,156,582,582,582,582,582,405,588,588,588,588,405,607,607,405,623,405,405,405,405,405,405,405,156,593,593,593,410,612,612,410,410,410,410,410,410,410,410,156,619,424,424,424,424,424,424,424,156,453,453,453,453,453,453,156,503,503,503,503,156,556,556,556,156,577,156,156,156,156,156,156,156,156,156,24,583,583,583,583,583,406,589,589,589,406,608,608,406,406,406,406,406,406,406,406,157,594,594,594,411,613,411,411,411,411,411,411,411,157,620,425,425,425,425,425,425,425,157,454,454,454,454,454,157,504,504,504,504,157,557,557,157,578,157,157,157,157,157,157,157,157,157,24,598,598,415,616,415,415,415,415,415,415,415,161,429,429,429,429,429,429,161,458,458,458,458,458,161,508,508,508,161,561,561,161,161,161,161,161,161,161,161,161,24,438,438,438,438,438,438,170,467,467,467,467,170,517,517,517,170,568,170,170,170,170,170,170,170,170,170,24,482,482,482,482,185,530,530,185,574,185,185,185,185,185,185,185,185,24,544,544,208,208,208,208,208,208,208,208,208,24,240,240,240,240,240,240,240,24,282,282,282,282,282,282,24,330,330,330,330,24,372,372,372,24,397,24,24,24,24,24,24,24,24,24,24,24,7,585,585,585,585,408,591,591,591,408,610,408,408,408,408,408,408,408,159,596,596,413,615,413,413,413,413,413,413,413,159,427,427,427,427,427,427,159,456,456,456,456,456,159,506,506,506,159,559,559,159,159,159,159,159,159,159,159,159,26,600,600,417,417,417,417,417,417,417,163,431,431,431,431,431,431,163,460,460,460,460,163,510,510,510,163,563,163,163,163,163,163,163,163,163,163,26,440,440,440,440,440,172,469,469,469,469,172,519,519,172,570,172,172,172,172,172,172,172,172,26,484,484,484,187,532,532,187,187,187,187,187,187,187,187,187,26,546,210,210,210,210,210,210,210,210,26,242,242,242,242,242,242,242,26,284,284,284,284,284,26,332,332,332,332,26,374,374,26,399,26,26,26,26,26,26,26,26,26,26,7,604,421,421,421,421,421,421,421,167,435,435,435,435,435,167,464,464,464,464,167,514,514,167,567,167,167,167,167,167,167,167,167,30,444,444,444,444,444,176,473,473,473,176,523,523,176,176,176,176,176,176,176,176,176,30,488,488,488,191,536,191,191,191,191,191,191,191,191,30,550,214,214,214,214,214,214,214,214,30,246,246,246,246,246,246,30,288,288,288,288,288,30,336,336,336,30,378,378,30,30,30,30,30,30,30,30,30,30,30,7,449,449,449,449,181,478,478,478,181,528,181,181,181,181,181,181,181,181,35,493,493,196,540,196,196,196,196,196,196,196,196,35,219,219,219,219,219,219,219,35,251,251,251,251,251,251,35,293,293,293,293,35,341,341,341,35,383,35,35,35,35,35,35,35,35,35,35,7,500,500,203,203,203,203,203,203,203,203,42,226,226,226,226,226,226,226,42,258,258,258,258,258,42,300,300,300,300,42,348,348,42,388,42,42,42,42,42,42,42,42,42,42,7,234,234,234,234,234,234,50,266,266,266,266,266,50,308,308,308,50,355,355,50,50,50,50,50,50,50,50,50,50,7,275,275,275,275,59,317,317,317,59,361,59,59,59,59,59,59,59,59,59,59,7,326,326,70,367,70,70,70,70,70,70,70,70,70,7,82,82,82,82,82,82,82,82,82,7,95,95,95,95,95,95,95,7,110,110,110,110,110,110,7,126,126,126,126,7,139,139,139,7,149,7,7,7,7,7,7,7,7,7,7,7,7,0]
  | 10 => [586,586,586,586,409,592,592,409,611,409,409,409,409,409,409,409,160,597,597,414,414,414,414,414,414,414,160,428,428,428,428,428,428,160,457,457,457,457,160,507,507,507,160,560,160,160,160,160,160,160,160,160,160,27,601,418,418,418,418,418,418,418,164,432,432,432,432,432,164,461,461,461,461,164,511,511,164,564,164,164,164,164,164,164,164,164,27,441,441,441,441,441,173,470,470,470,173,520,520,173,173,173,173,173,173,173,173,173,27,485,485,485,188,533,188,188,188,188,188,188,188,188,27,547,211,211,211,211,211,211,211,211,27,243,243,243,243,243,243,27,285,285,285,285,285,27,333,333,333,27,375,375,27,27,27,27,27,27,27,27,27,27,27,8,605,422,422,422,422,422,422,168,436,436,436,436,436,168,465,465,465,168,515,515,168,168,168,168,168,168,168,168,168,31,445,445,445,445,177,474,474,474,177,524,177,177,177,177,177,177,177,177,31,489,489,192,537,192,192,192,192,192,192,192,192,31,215,215,215,215,215,215,215,31,247,247,247,247,247,247,31,289,289,289,289,31,337,337,337,31,379,31,31,31,31,31,31,31,31,31,31,8,450,450,450,450,182,479,479,182,529,182,182,182,182,182,182,182,182,36,494,494,197,197,197,197,197,197,197,197,36,220,220,220,220,220,220,220,36,252,252,252,252,252,36,294,294,294,294,36,342,342,36,384,36,36,36,36,36,36,36,36,36,36,8,501,204,204,204,204,204,204,204,204,43,227,227,227,227,227,227,43,259,259,259,259,259,43,301,301,301,43,349,349,43,43,43,43,43,43,43,43,43,43,8,235,235,235,235,235,235,51,267,267,267,267,51,309,309,309,51,356,51,51,51,51,51,51,51,51,51,51,8,276,276,276,276,60,318,318,60,362,60,60,60,60,60,60,60,60,60,8,327,327,71,71,71,71,71,71,71,71,71,71,8,83,83,83,83,83,83,83,83,8,96,96,96,96,96,96,96,8,111,111,111,111,111,8,127,127,127,127,8,140,140,8,150,8,8,8,8,8,8,8,8,8,8,8,8,0]
  | 11 => [423,423,423,423,423,423,169,437,437,437,437,169,466,466,466,169,516,169,169,169,169,169,169,169,169,32,446,446,446,446,178,475,475,178,525,178,178,178,178,178,178,178,178,32,490,490,193,193,193,193,193,193,193,193,32,216,216,216,216,216,216,216,32,248,248,248,248,248,32,290,290,290,290,32,338,338,32,380,32,32,32,32,32,32,32,32,32,32,9,451,451,451,183,480,480,183,183,183,183,183,183,183,183,37,495,198,198,198,198,198,198,198,198,37,221,221,221,221,221,221,37,253,253,253,253,253,37,295,295,295,37,343,343,37,37,37,37,37,37,37,37,37,37,9,502,205,205,205,205,205,205,205,44,228,228,228,228,228,228,44,260,260,260,260,44,302,302,302,44,350,44,44,44,44,44,44,44,44,44,44,9,236,236,236,236,236,52,268,268,268,268,52,310,310,52,357,52,52,52,52,52,52,52,52,52,9,277,277,277,61,319,319,61,61,61,61,61,61,61,61,61,61,9,328,72,72,72,72,72,72,72,72,72,9,84,84,84,84,84,84,84,84,9,97,97,97,97,97,97,9,112,112,112,112,112,9,128,128,128,9,141,141,9,9,9,9,9,9,9,9,9,9,9,9,0]
  | 12 => [452,452,452,184,481,184,184,184,184,184,184,184,184,38,496,199,199,199,199,199,199,199,38,222,222,222,222,222,222,38,254,254,254,254,38,296,296,296,38,344,38,38,38,38,38,38,38,38,38,38,10,206,206,206,206,206,206,206,45,229,229,229,229,229,45,261,261,261,261,45,303,303,45,351,45,45,45,45,45,45,45,45,45,10,237,237,237,237,237,53,269,269,269,53,311,311,53,53,53,53,53,53,53,53,53,53,10,278,278,278,62,320,62,62,62,62,62,62,62,62,62,10,329,73,73,73,73,73,73,73,73,73,10,85,85,85,85,85,85,85,10,98,98,98,98,98,98,10,113,113,113,113,10,129,129,129,10,142,10,10,10,10,10,10,10,10,10,10,10,10,0]
  | 13 => [207,207,207,207,207,207,46,230,230,230,230,230,46,262,262,262,46,304,304,46,46,46,46,46,46,46,46,46,46,11,238,238,238,238,54,270,270,270,54,312,54,54,54,54,54,54,54,54,54,11,279,279,63,321,63,63,63,63,63,63,63,63,63,11,74,74,74,74,74,74,74,74,11,86,86,86,86,86,86,86,11,99,99,99,99,99,11,114,114,114,114,11,130,130,11,143,11,11,11,11,11,11,11,11,11,11,11,0]
  | 14 => [239,239,239,239,55,271,271,55,313,55,55,55,55,55,55,55,55,55,12,280,280,64,64,64,64,64,64,64,64,64,12,75,75,75,75,75,75,75,75,12,87,87,87,87,87,87,12,100,100,100,100,100,12,115,115,115,12,131,131,12,12,12,12,12,12,12,12,12,12,12,12,0]
  | 15 => [281,65,65,65,65,65,65,65,65,65,13,76,76,76,76,76,76,76,13,88,88,88,88,88,88,13,101,101,101,101,13,116,116,116,13,132,13,13,13,13,13,13,13,13,13,13,13,0]
  | 16 => [77,77,77,77,77,77,77,14,89,89,89,89,89,14,102,102,102,102,14,117,117,14,133,14,14,14,14,14,14,14,14,14,14,14,0]
  | 17 => [90,90,90,90,90,15,103,103,103,15,118,118,15,15,15,15,15,15,15,15,15,15,15,0]
  | 18 => [104,104,104,16,119,16,16,16,16,16,16,16,16,16,16,16,0]
  | 19 => [120,17,17,17,17,17,17,17,17,17,17,0]
  | 20 => [18,18,18,18,18,18,18,18,18,0]
  | 21 => [19,19,19,19,19,19,19,0]
  | 22 => [20,20,20,20,20,20,0]
  | 23 => [21,21,21,21,0]
  | 24 => [22,22,22,0]
  | 25 => [23,0]
  | 26 => [0]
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
  | 39 => []
  | 40 => []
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
  | 76 => [0]
  | _ => []


end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible
def gateBlock (b : ℕ) : Bool := (List.range 16).all (fun j=> if 16*b+j < gateCount then gateOK gateData coeffId (16*b+j) else true)


end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible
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
end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible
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

private theorem gateBlocks_10_20 (b : ℕ) (low : 10 ≤ b) (high : b < 20) : gateBlock b=true := by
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

private theorem gateBlocks_0_20 (b : ℕ) (low : 0 ≤ b) (high : b < 20) : gateBlock b=true := by
  by_cases bound : b < 10
  · exact gateBlocks_0_10 b low bound
  · exact gateBlocks_10_20 b (by omega) high

private theorem gateBlocks_20_30 (b : ℕ) (low : 20 ≤ b) (high : b < 30) : gateBlock b=true := by
  interval_cases b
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

private theorem gateBlocks_30_40 (b : ℕ) (low : 30 ≤ b) (high : b < 40) : gateBlock b=true := by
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

private theorem gateBlocks_20_40 (b : ℕ) (low : 20 ≤ b) (high : b < 40) : gateBlock b=true := by
  by_cases bound : b < 30
  · exact gateBlocks_20_30 b low bound
  · exact gateBlocks_30_40 b (by omega) high

private theorem gateBlocks (b : ℕ) (low : 0 ≤ b) (high : b < 40) : gateBlock b=true := by
  by_cases bound : b < 20
  · exact gateBlocks_0_20 b low bound
  · exact gateBlocks_20_40 b (by omega) high

theorem checkedGate (i:ℕ) (hi:i < gateCount) : gateOK gateData coeffId i=true := by
  have lim : i < 627:=hi
  have group:=gateBlocks (i/16) (Nat.zero_le _) (by omega)
  have bit:=List.all_eq_true.mp group (i%16) (List.mem_range.mpr (by omega))
  rw [show 16*(i/16)+i%16=i by omega,if_pos hi] at bit
  exact bit

end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible

/-- Ascending lists with a given sum. The lower bound on each adjacent
product restricts the enumeration to irreducible column populations. -/
def enum : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0,_,_,n => if n=0 then [[]] else []
  | fuel+1,lo,prev,n => if n=0 then [[]] else
      ((List.range (n+1)).filter (fun x=> decide (lo ≤ x ∧ (prev=0 ∨ 76 ≤ prev*x)))).flatMap
        (fun x=>(enum fuel x x (n-x)).map (x::·))

def profiles := enum 38 2 0 76

private theorem member_enum (fuel : ℕ) (s : List ℕ) (lo prev : ℕ)
    (len : s.length ≤ fuel) (bounds : ∀x∈s,lo ≤ x ∧ (prev=0 ∨ 76 ≤ prev*x))
    (low : 0 < lo) (sort : s.Pairwise (·≤·))
    (large : s.Pairwise (fun x y=> 76 ≤ x*y)) : s∈enum fuel lo prev s.sum := by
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

theorem listed (s : List ℕ) (sum : s.sum=76) (two : ∀x∈s,2 ≤ x) (sort : s.Pairwise (·≤·))
    (pairs : s.Pairwise (fun x y=> 76 ≤ x*y)) : s∈profiles := by
  have bound := mass_length s two
  have m := member_enum 38 s 2 0 (by omega) (fun x hx=>⟨two x hx,Or.inl rfl⟩) (by decide) sort pairs
  simpa only [profiles,sum] using m

end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible
open ToroidalSide76Strong

def canStart : List ℕ → ℕ → Bool
  | [a],_ => decide (a = 76)
  | a::b::rest,id => decide (id < gateCount ∧ (gateData id).order = rest ∧
      a+b+rest.sum=76 ∧ b*a/76 < width (gateData id).cap 0 0)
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
  (enum 37 b b (76-b)).map (b::·)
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

private theorem byFirst_11_20 (b : ℕ) (low : 11 ≤ b) (high : b < 20) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_2_20 (b : ℕ) (low : 2 ≤ b) (high : b < 20) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 11
  · exact byFirst_2_11 b low bound
  · exact byFirst_11_20 b (by omega) high

private theorem byFirst_20_29 (b : ℕ) (low : 20 ≤ b) (high : b < 29) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first20
  · exact first21
  · exact first22
  · exact first23
  · exact first24
  · exact first25
  · exact first26
  · exact first27
  · exact first28

private theorem byFirst_29_39 (b : ℕ) (low : 29 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first29
  · exact first30
  · exact first31
  · exact first32
  · exact first33
  · exact first34
  · exact first35
  · exact first36
  · exact first37
  · exact first38

private theorem byFirst_20_39 (b : ℕ) (low : 20 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 29
  · exact byFirst_20_29 b low bound
  · exact byFirst_29_39 b (by omega) high

private theorem byFirst_2_39 (b : ℕ) (low : 2 ≤ b) (high : b < 39) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 20
  · exact byFirst_2_20 b low bound
  · exact byFirst_20_39 b (by omega) high

private theorem byFirst_39_48 (b : ℕ) (low : 39 ≤ b) (high : b < 48) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first39
  · exact first40
  · exact first41
  · exact first42
  · exact first43
  · exact first44
  · exact first45
  · exact first46
  · exact first47

private theorem byFirst_48_58 (b : ℕ) (low : 48 ≤ b) (high : b < 58) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_39_58 (b : ℕ) (low : 39 ≤ b) (high : b < 58) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 48
  · exact byFirst_39_48 b low bound
  · exact byFirst_48_58 b (by omega) high

private theorem byFirst_58_67 (b : ℕ) (low : 58 ≤ b) (high : b < 67) : cover (initial b) (origins b) = true := by
  interval_cases b
  · exact first58
  · exact first59
  · exact first60
  · exact first61
  · exact first62
  · exact first63
  · exact first64
  · exact first65
  · exact first66

private theorem byFirst_67_77 (b : ℕ) (low : 67 ≤ b) (high : b < 77) : cover (initial b) (origins b) = true := by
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

private theorem byFirst_58_77 (b : ℕ) (low : 58 ≤ b) (high : b < 77) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 67
  · exact byFirst_58_67 b low bound
  · exact byFirst_67_77 b (by omega) high

private theorem byFirst_39_77 (b : ℕ) (low : 39 ≤ b) (high : b < 77) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 58
  · exact byFirst_39_58 b low bound
  · exact byFirst_58_77 b (by omega) high

private theorem byFirst (b : ℕ) (low : 2 ≤ b) (high : b < 77) : cover (initial b) (origins b) = true := by
  by_cases bound : b < 39
  · exact byFirst_2_39 b low bound
  · exact byFirst_39_77 b (by omega) high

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
    ∃w,w.Perm s ∧ Wins w [76,0,0,0,0] := by
  obtain ⟨id,h⟩:=launch s mem
  refine ⟨s.reverse,List.reverse_perm s,?_⟩
  unfold rootOK at h
  generalize s.reverse = w at h ⊢
  rcases w with _|⟨a,_|⟨b,rest⟩⟩
  · simp [canStart] at h
  · have eq : a = 76 := of_decide_eq_true h
    subst a
    exact oneStart
  have facts : id < gateCount ∧ (gateData id).order = rest ∧ a+b+rest.sum=76 ∧
      b*a/76 < width (gateData id).cap 0 0 := of_decide_eq_true h
  obtain ⟨inside,rfl,total,low⟩:=facts
  apply twoStart a b _ total
  intro p bound
  exact gates_win gateData coeffId gateCount checkedGate id inside p 0 0 (lt_of_le_of_lt bound low)

end ToroidalSide76Irreducible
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
namespace ToroidalSide76Strong
open Finset ToroidalSide40Reshift ToroidalSide40Incidence
abbrev K := Fin 76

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

end ToroidalSide76Strong
end

section
namespace ToroidalSide76Strong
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

theorem hist_initial (d : ℕ) : hist d (fun _ => 0) = 76 :: List.replicate d 0 := by
  simp only [hist,tab,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp [Function.comp_def,level,K]

theorem play (A : K→Finset K) (cols : List K) (nd : cols.Nodup)
    (cover : ∀i,(A i).Nonempty → i∈cols)
    (win : Wins (cols.map (fun i=>(A i).card)) [76,0,0,0,0]) :
    ∃v : K→K, Reached (load A v) := by
  have initial : hist 4 (fun _=> 0)=[76,0,0,0,0] := hist_initial 4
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
    (win : Wins sizes [76,0,0,0,0]) : ∃v : K→K, Reached (load A v) := by
  let size := fun i=>(A i).card
  have lift : Relation.Comp (fun vals ids=> vals=List.map size ids) List.Perm sizes support.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  exact play A cols (perm.nodup_iff.mpr support.nodup_toList)
    (fun i h=> perm.mem_iff.mpr (mem_toList.mpr (cover i h))) (ord ▸ win)

end ToroidalSide76Strong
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
namespace ToroidalSide76Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide76Strong

private theorem sizes_pairwise (f : K→ℕ) (xs : List K) (nd : xs.Nodup)
    (pairs : ∀i∈xs,∀j∈xs,i≠j→76 ≤ f i*f j) : (xs.map f).Pairwise (fun x y=> 76 ≤ x*y) := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih rest (fun a ha b hb=> pairs a (by simp [ha]) b (by simp [hb]))⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hx
    exact pairs i (by simp) j (by simp [hj]) (fun e=> fresh (e ▸ hj))

def Winner := ∀s∈profiles,∃w,w.Perm s ∧ Wins w [76,0,0,0,0]

theorem attained (winner : Winner)
    (A : K→Finset K) (mass : (∑i,(A i).card)=76)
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
  change c.sum=76 ∧ ∀k∈c,2 ≤ k at data
  have lift : Relation.Comp (fun vals ids=> vals=List.map f ids) List.Perm s C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨xs,eq,p⟩:=lift
  have on (i : K) (hi:i∈xs) : (B i).Nonempty := (mem_filter.mp (mem_toList.mp (p.mem_iff.mp hi))).2
  have large : s.Pairwise (fun x y=> 76 ≤ x*y) := by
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
    (A : K→Finset K) (mass : (∑i,(A i).card)=76)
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

end ToroidalSide76Irreducible
end

section
namespace ToroidalSide76Irreducible
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide76Strong
theorem shape76 (A : K→Finset K) (mass : (∑i,(A i).card)=76)
    (two : ∀i,(A i).Nonempty→2 ≤ (A i).card) :
    ∃v : K→K, ∃r : List ℕ,
      r.Perm ((univ.filter (fun y=> 2 ≤ load A v y)).toList.map (load A v)) ∧
      (∀k∈r,k=2 ∨ k=3 ∨ k=4) ∧ permitted (r.count 2) (r.count 3) (r.count 4) :=
  shape_of_wins winner A mass two
end ToroidalSide76Irreducible
end
end ToroidalR8Vertical76

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Vertical76.ToroidalSide76Irreducible.shape76
